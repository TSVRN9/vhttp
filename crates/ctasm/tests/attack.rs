//! CTASM-ATTACK (adversarial review of the CT-ASM statement): fixtures the checker used to accept although the code
//! is not constant time on real hardware, one per statement gap. CTASM-STMT closed the gaps, so each test now asserts
//! the rejection (and, where useful, a constant-time control's acceptance). Sanity checks only (rule 10): the
//! guarantee is the proved statement; each gap's RCA is in docs/rca/2026-12-18-ctasm-stmt-*.md.
use ctasm::elf::{Image, Seg, Sym};
use ctasm::infer::infer;
use ctasm::seed::Seed;

fn code_seg(code: Vec<u8>) -> Seg {
    let n = code.len() as u64;
    Seg { vaddr: 0x1000, data: code, memsz: n, r: true, w: false, x: true }
}

fn sym(name: &str, value: u64, size: u64) -> Sym {
    Sym { name: name.as_bytes().to_vec(), value, size, global: false, default_vis: true }
}

/// Every input secret: no public scalar, no view.
fn all_secret() -> Seed {
    Seed { pub_bytes: vec![], views: vec![], stack_args: 0, term_ar: vec![] }
}

/// `infer` then `check_cert`: true iff the verified checker accepts the root (`cert_ok`, so `ct_asm` holds).
fn accepts(img: &Image, at: u64, seed: &Seed) -> bool {
    match infer(img, at, seed, 10_000_000) {
        Ok(c) => ctasm::judge::check_cert(img, at, seed, &c),
        Err(_) => false,
    }
}

/// GAP-STATIC, closed (docs/rca/2026-12-18-ctasm-stmt-writable-image.md): `entry_ok`'s `loaded` fixes only image
/// bytes that are not writable once loaded, and `pub_eq` equates only those; `.data`/`.bss` bytes are secret. A root
/// that branches on a `.bss` word is rejected; the same code reading a read-only segment is accepted. A root's store
/// into the image stays rejected.
fn static_img(w: bool) -> Image {
    let code = vec![
        // 0x1000 reader: mov 0xff9(%rip),%rax (= [0x2000]); test %rax,%rax; je +1; nop; ret
        0x48, 0x8b, 0x05, 0xf9, 0x0f, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x74, 0x01, 0x90, 0xc3, 0x90, 0x90,
        // 0x1010 writer: mov %rdi,0xfe9(%rip) (= [0x2000]); ret
        0x48, 0x89, 0x3d, 0xe9, 0x0f, 0x00, 0x00, 0xc3,
    ];
    let data = Seg { vaddr: 0x2000, data: vec![0; 8], memsz: 8, r: true, w, x: false };
    Image { segs: vec![code_seg(code), data], syms: vec![], rels: vec![], relro_lo: 0, relro_hi: 0 }
}

#[test]
fn writable_static_is_secret() {
    assert!(!accepts(&static_img(true), 0x1000, &all_secret()), "a branch on a .bss word");
    assert!(accepts(&static_img(false), 0x1000, &all_secret()), "control: the same word read-only");
    assert!(!accepts(&static_img(true), 0x1010, &all_secret()), "a root's store into the image");
}

/// GAP-DECLASS-WIDTH, closed (docs/rca/2026-12-18-ctasm-stmt-declass-width.md): `step` emits `Declass` of `rdi`'s
/// low `w` bytes, `w` the shim instance's argument width read from its v0 name, and the judge makes only those lanes
/// public. The root's secret `rdi` goes to `crypto::ct::declassify::<u32>`; a branch on `rdi >> 32`, never
/// declassified, is rejected, and a branch on `edi`, the declassified u32, is accepted.
fn declass_img(shim_name: &str, high: bool) -> Image {
    let mut code = vec![0xe8, 0x0b, 0x00, 0x00, 0x00]; // 0x1000 call 0x1010
    code.extend(if high { vec![0x48, 0xc1, 0xef, 0x20] } else { vec![0x90, 0x90, 0x90, 0x90] }); // shr $32,%rdi | nops
    code.extend([
        0x85, 0xff, // 0x1009 test %edi,%edi
        0x74, 0x01, // 0x100b je 0x100e
        0x90, // 0x100d nop
        0xc3, // 0x100e ret
        0x90, // pad
        0x89, 0xf8, 0xc3, // 0x1010 shim: mov %edi,%eax; ret (the u32 identity)
    ]);
    Image { segs: vec![code_seg(code)], syms: vec![sym(shim_name, 0x1010, 3)], rels: vec![], relro_lo: 0, relro_hi: 0 }
}

/// `crypto::ct::declassify::<u32>` (v0: `I` path, generic arg `m` = u32).
const SHIM_U32: &str = "_RINvNtCs32c5NL6ze1P_6crypto2ct10declassifymEB2_";

#[test]
fn declass_releases_only_its_width() {
    assert!(!accepts(&declass_img("_RINvNtCs32c5NL6ze1P_6crypto2ct10declassifxmEB2_", false), 0x1000, &all_secret()),
        "control: no declassify, the branch on secret edi is rejected");
    assert!(accepts(&declass_img(SHIM_U32, false), 0x1000, &all_secret()), "the u32 shim releases edi");
    assert!(!accepts(&declass_img(SHIM_U32, true), 0x1000, &all_secret()), "rdi's high half stays secret");
    // a declassify name without a known basic-type argument releases nothing
    assert!(!accepts(&declass_img("_RNvNtCs32c5NL6ze1P_6crypto2ct10declassify", false), 0x1000, &all_secret()));
}

/// GAP-TERMINAL, closed (docs/rca/2026-12-18-ctasm-stmt-terminal-args.md): a direct call to a `terminal_paths` entry
/// halts leaking its argument registers `rdi, rsi, rdx, rcx, r8, r9` (`sem::term_args`), and the judge wants them
/// public. A root passing its secret `rdi` to `panic_bounds_check` is rejected; one that clears the six first passes.
fn terminal_img(clear: bool) -> Image {
    terminal_img_k(if clear { 6 } else { 0 })
}

/// `terminal_img` with only the first `k` argument registers cleared.
fn terminal_img_k(k: usize) -> Image {
    // xor %edi,%edi; xor %esi,%esi; xor %edx,%edx; xor %ecx,%ecx; xor %r8d,%r8d; xor %r9d,%r9d
    let xors: [&[u8]; 6] = [&[0x31, 0xff], &[0x31, 0xf6], &[0x31, 0xd2], &[0x31, 0xc9], &[0x45, 0x31, 0xc0], &[0x45, 0x31, 0xc9]];
    let mut code: Vec<u8> = xors[..k].concat();
    code.resize(14, 0x90);
    code.extend([0xe8, 0x0d, 0x00, 0x00, 0x00]); // 0x100e call 0x1020 (panic_bounds_check)
    code.extend([0xc3; 13]); // 0x1013 ret; pad to 0x1020
    code.extend([0x0f, 0x0b]); // 0x1020 ud2 (std's body is not analysed)
    Image {
        segs: vec![code_seg(code)],
        syms: vec![sym("_RNvNtCs32c5NL6ze1P_4core9panicking18panic_bounds_check", 0x1020, 2)],
        rels: vec![], relro_lo: 0, relro_hi: 0,
    }
}

#[test]
fn terminal_args_must_be_public() {
    assert!(!accepts(&terminal_img(false), 0x1000, &all_secret()), "secret rdi handed to panic_bounds_check");
    assert!(accepts(&terminal_img(true), 0x1000, &all_secret()), "argument registers cleared first");
}

/// The arity half (CTASM-STMT2): the halt leaks only the registers the callee's dumped FnAbi takes (`term_rows`).
/// With a row giving `panic_bounds_check` 3 words, secret `rcx, r8, r9` pass; with no row, or 4 words, they do not.
#[test]
fn terminal_args_follow_the_callee_arity() {
    let row = |n: u64| Seed { term_ar: vec![(b"_RNvNtCs32c5NL6ze1P_4core9panicking18panic_bounds_check".to_vec(), n)], ..all_secret() };
    assert!(accepts(&terminal_img_k(3), 0x1000, &row(3)), "rdi, rsi, rdx cleared; the callee takes 3");
    assert!(!accepts(&terminal_img_k(3), 0x1000, &row(4)), "rcx secret; the callee takes 4");
    assert!(!accepts(&terminal_img_k(3), 0x1000, &all_secret()), "no row: all six observed");
    assert!(!accepts(&terminal_img_k(2), 0x1000, &row(3)), "rdx secret; the callee takes 3");
}

/// GAP-JCC-SAMEPC, closed (docs/rca/2026-12-18-ctasm-stmt-jcc-direction.md): a `Jcc` leaks its direction as its
/// data operand (`sem_data::jcc_dir`), so `je .+2` on a secret differs between runs even though both reach the same
/// `Pc`. The judge's public-condition rule rejects it.
#[test]
fn jcc_to_fallthrough_rejected() {
    let code = vec![0x48, 0x85, 0xff, 0x74, 0x00, 0xc3]; // test %rdi,%rdi; je .+2; ret
    let img = Image { segs: vec![code_seg(code)], syms: vec![], rels: vec![], relro_lo: 0, relro_hi: 0 };
    assert!(!accepts(&img, 0x1000, &all_secret()));
}

/// GAP-BIND, closed (CTASM-STMT2, docs/rca/2026-12-18-ctasm-stmt-declass-binding.md): every direct call to a
/// declassify shim must lie in the one symbol of a dumped fn whose MIR calls a shim (`decl_bind::decl_bound`). With
/// no dumps, a call to a known-width shim is unbound; a shim of no known width releases nothing and needs no binding.
#[test]
fn declass_call_needs_a_reviewed_fn() {
    let pol = ctmir::policy::Policy {
        roots: vec![], cost_roots: vec![], labels: vec![], internal_crates: vec![], translate_crates: vec![],
        declassify: vec![b"crypto::ct::declassify".to_vec()], ghost_unit: vec![],
    };
    assert!(!ctasm::decl_bind::decl_bound_x(&declass_img(SHIM_U32, false), &vec![], &pol));
    assert!(ctasm::decl_bind::decl_bound_x(&declass_img("_RNvNtCs32c5NL6ze1P_6crypto2ct10declassify", false), &vec![], &pol));
}

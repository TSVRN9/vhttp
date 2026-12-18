//! CTASM-ATTACK (adversarial review of the CT-ASM statement): fixtures that the verified checker accepts although the
//! code is not constant time on real hardware, each naming the statement gap that lets it through. Every test is
//! `#[ignore]` so the gates stay green; run with `cargo test -p ctasm --test attack -- --ignored`. A passing test is a
//! live gap. Sanity checks only (rule 10): the gaps themselves are argued in the CTASM-ATTACK report.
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
    Seed { pub_bytes: vec![], views: vec![], stack_args: 0 }
}

/// `infer` then `check_cert`: true iff the verified checker accepts the root (`cert_ok`, so `ct_asm` holds).
fn accepts(img: &Image, at: u64, seed: &Seed) -> bool {
    match infer(img, at, seed, 10_000_000) {
        Ok(c) => ctasm::judge::check_cert(img, at, seed, &c),
        Err(_) => false,
    }
}

/// GAP-STATIC (seed gap): `entry_ok`'s `loaded` pins every image byte to its ELF value, writable `.data`/`.bss`
/// included, and `pub_eq` makes all of them public. A root that branches on a `.bss` word is accepted, whatever code
/// outside the root (the shell, std, a non-root fn) stored there at run time. (A root cannot store there itself: the
/// writer at 0x1010 is rejected.) In a real process std has written `.bss` before any root runs, so no real entry
/// state meets `entry_ok`: the theorem applies to no real run without an unstated frame argument.
fn static_img() -> Image {
    let code = vec![
        // 0x1000 reader: mov 0xff9(%rip),%rax (= [0x2000]); test %rax,%rax; je +1; nop; ret
        0x48, 0x8b, 0x05, 0xf9, 0x0f, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x74, 0x01, 0x90, 0xc3, 0x90, 0x90,
        // 0x1010 writer: mov %rdi,0xfe9(%rip) (= [0x2000]); ret
        0x48, 0x89, 0x3d, 0xe9, 0x0f, 0x00, 0x00, 0xc3,
    ];
    let bss = Seg { vaddr: 0x2000, data: vec![], memsz: 8, r: true, w: true, x: false };
    Image { segs: vec![code_seg(code), bss], syms: vec![], rels: vec![], relro_lo: 0, relro_hi: 0 }
}

#[test]
#[ignore]
fn gap_static_reader_public() {
    let img = static_img();
    assert!(accepts(&img, 0x1000, &all_secret()), "reader: branches on the .bss word");
    assert!(!accepts(&img, 0x1010, &all_secret()), "writer: a root's store into the image is rejected");
}

/// GAP-DECLASS-WIDTH (observation gap): `step` emits `Declass(rdi)`, all 64 bits, whatever the shim instance's type.
/// For `declassify::<u32>` (and `u8`/`u16`/`bool`) the bits of `rdi` above the type are not part of the declassified
/// value (psABI: undefined; LLVM passes a truncation `x as u32` in the untruncated register), yet the statement
/// releases them, and the judge marks the whole of `rdi` public. Here the root's secret `rdi` goes to the u32 shim and
/// then the root branches on `rdi >> 32`, a part never declassified. Control: the same code with the shim renamed is
/// rejected.
fn declass_img(shim_name: &str) -> Image {
    let code = vec![
        0xe8, 0x0b, 0x00, 0x00, 0x00, // 0x1000 call 0x1010
        0x48, 0xc1, 0xef, 0x20, // 0x1005 shr $32,%rdi
        0x85, 0xff, // 0x1009 test %edi,%edi
        0x74, 0x01, // 0x100b je 0x100e
        0x90, // 0x100d nop
        0xc3, // 0x100e ret
        0x90, // pad
        0x89, 0xf8, 0xc3, // 0x1010 shim: mov %edi,%eax; ret (the u32 identity)
    ];
    Image { segs: vec![code_seg(code)], syms: vec![sym(shim_name, 0x1010, 3)], rels: vec![], relro_lo: 0, relro_hi: 0 }
}

/// `crypto::ct::declassify::<u32>` (v0: `I` path, generic arg `m` = u32).
const SHIM_U32: &str = "_RINvNtCs32c5NL6ze1P_6crypto2ct10declassifymEB2_";

#[test]
#[ignore]
fn gap_declass_releases_all_of_rdi() {
    assert!(!accepts(&declass_img("_RINvNtCs32c5NL6ze1P_6crypto2ct10declassifxmEB2_"), 0x1000, &all_secret()),
        "control: no declassify, the branch on secret rdi is rejected");
    assert!(accepts(&declass_img(SHIM_U32), 0x1000, &all_secret()), "the u32 shim releases rdi's high half");
}

/// GAP-TERMINAL (observation gap): a direct call to a `terminal_paths` entry halts with only `Pc` in the trace; the
/// arguments it is given are not observed. `panic_bounds_check(index, len)` formats `index` in decimal (time depends
/// on its digits) and writes it to stderr; under the shipped `panic_unwind` the unwind also runs the root's landing
/// pads, which no run of the statement reaches. Here the root passes its secret `rdi` straight to it.
#[test]
#[ignore]
fn gap_terminal_args_unobserved() {
    let code = vec![
        0xe8, 0x0b, 0x00, 0x00, 0x00, // 0x1000 call 0x1010 (panic_bounds_check, rdi = the secret)
        0xc3, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, // 0x1005 ret; pad
        0x0f, 0x0b, // 0x1010 ud2 (std's body is not analysed)
    ];
    let img = Image {
        segs: vec![code_seg(code)],
        syms: vec![sym("_RNvNtCs32c5NL6ze1P_4core9panicking18panic_bounds_check", 0x1010, 2)],
        rels: vec![], relro_lo: 0, relro_hi: 0,
    };
    assert!(accepts(&img, 0x1000, &all_secret()));
}

/// GAP-JCC-SAMEPC (observation gap, statement only): `Jcc` leaks its direction only through the next `Pc`, so a
/// conditional jump whose target is the fall-through (`je .+2`) leaks nothing in the model, while the branch
/// predictor still records (and mispredicts on) the secret direction. `ct_asm` holds for this root (both runs' traces
/// are `Pc 0x1000, Pc 0x1003, Pc 0x1005, Rd(rsp, 8)`), so only the judge's extra strictness rejects it today: a judge
/// refinement could accept it with every proof intact. Tripwire: fails if the checker starts accepting it.
#[test]
#[ignore]
fn statement_admits_jcc_to_fallthrough() {
    let code = vec![0x48, 0x85, 0xff, 0x74, 0x00, 0xc3]; // test %rdi,%rdi; je .+2; ret
    let img = Image { segs: vec![code_seg(code)], syms: vec![], rels: vec![], relro_lo: 0, relro_hi: 0 };
    assert!(!accepts(&img, 0x1000, &all_secret()));
}

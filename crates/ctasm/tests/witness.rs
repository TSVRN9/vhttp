//! Non-vacuity witnesses for the gdom checker's rules (COORD-CT63 policy): each rule gets a small fixture root that
//! `infer` certifies and `check_cert` accepts through that rule, beside a control that differs only in what the rule
//! needs and is rejected. Sanity checks (rule 10), not a guarantee: the guarantee is each rule's soundness lemma.
//! The fixtures' bytes are GNU as output of the AT&T listings beside them.
use ctasm::elf::{Image, Seg, Sym};
use ctasm::infer::infer;
use ctasm::isa::Gpr;
use ctasm::gdom::EdgeWit;
use ctasm::seed::{ArgView, Loc, Seed, ViewLen};
use ctasm::taint::Cert;

const BASE: u64 = 0x1000;

fn img(code: &[u8]) -> Image {
    Image {
        segs: vec![Seg { vaddr: BASE, data: code.to_vec(), memsz: code.len() as u64, r: true, w: false, x: true }],
        syms: vec![Sym { name: b"f".to_vec(), value: BASE, size: code.len() as u64, global: true, default_vis: true }],
        rels: vec![],
        relro_lo: 0,
        relro_hi: 0,
    }
}

/// The certificate `infer` finds for the root at `BASE`, when `check_cert` accepts it.
fn cert(code: &[u8], seed: &Seed) -> Option<Cert> {
    let i = img(code);
    match infer(&i, BASE, seed, 1_000_000) {
        Ok(c) => if ctasm::judge::check_cert(&i, BASE, seed, &c) { Some(c) } else { None },
        Err(e) => {
            eprintln!("infer: {}", String::from_utf8_lossy(&e));
            None
        },
    }
}

fn accepts(code: &[u8], seed: &Seed) -> bool {
    cert(code, seed).is_some()
}

/// Accepted through the gdom checker: `ginfer`'s certificate carries a gdom part, which `check_cert` then checks.
fn accepts_g(code: &[u8], seed: &Seed) -> bool {
    let i = img(code);
    match ctasm::infer_g::ginfer(&i, BASE, seed, 1_000_000) {
        Ok(c) => !c.g.is_empty() && ctasm::judge::check_cert(&i, BASE, seed, &c),
        Err(e) => {
            eprintln!("ginfer: {}", String::from_utf8_lossy(&e));
            false
        },
    }
}

fn view(ptr: Gpr, len: ViewLen) -> ArgView {
    ArgView { ptr: Loc::Reg(ptr), len, secret: false, writable: false }
}

/// The views, with each view's count register public (as `seed_of` makes a slice's length word).
fn seed(views: Vec<ArgView>) -> Seed {
    seed_p(views, &[])
}

/// `seed`, with the registers `pubs` public numbers besides.
fn seed_p(views: Vec<ArgView>, pubs: &[Gpr]) -> Seed {
    let mut pub_bytes: Vec<(Loc, u8)> =
        views.iter().filter_map(|v| match v.len { ViewLen::At(l, _) => Some((l, 8u8)), _ => None }).collect();
    pub_bytes.extend(pubs.iter().map(|r| (Loc::Reg(*r), 8u8)));
    Seed { pub_bytes, views, stack_args: 0, term_ar: vec![] }
}

fn fixed(n: u64) -> Vec<ArgView> {
    vec![view(Gpr::Rdi, ViewLen::Fixed(n))]
}

fn bytes_at_rsi() -> Vec<ArgView> {
    vec![view(Gpr::Rdi, ViewLen::At(Loc::Reg(Gpr::Rsi), 1))]
}

/// C5: a `&[(u64, u64)]` (rdi, count rsi) summed element by element. The element read `(%rdi, 16·i)` needs
/// `16·i + 16 <= L` from `i < rsi` and the seed's link `16·rsi == L` (over Post variables, seeded by `infer`).
/// Control: the same code over a byte view (`At(rsi, 1)`) has no such link.
#[test]
fn c5_scaled_link() {
    // xor %eax,%eax; xor %ecx,%ecx
    // 1: cmp %rsi,%rcx; jae 2f; mov %rcx,%rdx; shl $4,%rdx; add (%rdi,%rdx,1),%rax; add 8(%rdi,%rdx,1),%rax
    //    inc %rcx; jmp 1b
    // 2: ret
    let code = [
        0x31, 0xc0, 0x31, 0xc9, 0x48, 0x39, 0xf1, 0x73, 0x15, 0x48, 0x89, 0xca, 0x48, 0xc1, 0xe2, 0x04, 0x48, 0x03, 0x04,
        0x17, 0x48, 0x03, 0x44, 0x17, 0x08, 0x48, 0xff, 0xc1, 0xeb, 0xe6, 0xc3,
    ];
    assert!(accepts_g(&code, &seed(vec![view(Gpr::Rdi, ViewLen::At(Loc::Reg(Gpr::Rsi), 16))])));
    assert!(!accepts(&code, &seed(vec![view(Gpr::Rdi, ViewLen::At(Loc::Reg(Gpr::Rsi), 1))])));
}

/// C1 CMOV: `cmovb` after `cmp` makes `rax = min(rsi, 63)` (L7's cmov relation and the judge's refinement), which
/// bounds the read. Control: `cmova` (a max) bounds nothing.
#[test]
fn c1_cmov() {
    // mov $63,%eax; cmp %rax,%rsi; cmovb %rsi,%rax; movzbl (%rdi,%rax,1),%eax; ret
    let code = [0xb8, 0x3f, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc6, 0x48, 0x0f, 0x42, 0xc6, 0x0f, 0xb6, 0x04, 0x07, 0xc3];
    // control: mov $63,%eax; cmp %rax,%rsi; cmova %rsi,%rax; movzbl (%rdi,%rax,1),%eax; ret
    let ctl = [0xb8, 0x3f, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc6, 0x48, 0x0f, 0x47, 0xc6, 0x0f, 0xb6, 0x04, 0x07, 0xc3];
    let sd = seed_p(fixed(64), &[Gpr::Rsi]);
    assert!(accepts_g(&code, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// C1 `Car`: the no-carry edge of a 64-bit `add %rdx, %rax` gives `rax >= rdx`, so `rax <= 63` bounds the read at
/// `rdx`. Control: the `jb` replaced by a 2-byte nop: the sum may have wrapped.
#[test]
fn c1_car() {
    // mov %rsi,%rax; add %rdx,%rax; jb 1f; cmp $63,%rax; ja 1f; movzbl (%rdi,%rdx,1),%eax; 1: ret
    let code = [0x48, 0x89, 0xf0, 0x48, 0x01, 0xd0, 0x72, 0x0a, 0x48, 0x83, 0xf8, 0x3f, 0x77, 0x04, 0x0f, 0xb6, 0x04, 0x17, 0xc3];
    // control: mov %rsi,%rax; add %rdx,%rax; xchg %ax,%ax; cmp $63,%rax; ja 1f; movzbl (%rdi,%rdx,1),%eax; 1: ret
    let ctl = [0x48, 0x89, 0xf0, 0x48, 0x01, 0xd0, 0x66, 0x90, 0x48, 0x83, 0xf8, 0x3f, 0x77, 0x04, 0x0f, 0xb6, 0x04, 0x17, 0xc3];
    let sd = seed_p(fixed(64), &[Gpr::Rsi, Gpr::Rdx]);
    assert!(accepts_g(&code, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// C3: `add %rsi, %rdi` of a view pointer and its length is a pointer at offset `L` (`alu_res`), so `-1(%rdi)` reads
/// the last byte. Control: a public number added instead of the length.
#[test]
fn c3_ptr_plus_len() {
    // test %rsi,%rsi; je 1f; add %rsi,%rdi; movzbl -1(%rdi),%eax; 1: ret
    let code = [0x48, 0x85, 0xf6, 0x74, 0x07, 0x48, 0x01, 0xf7, 0x0f, 0xb6, 0x47, 0xff, 0xc3];
    // control: test %rsi,%rsi; je 1f; add %rdx,%rdi; movzbl -1(%rdi),%eax; 1: ret
    let ctl = [0x48, 0x85, 0xf6, 0x74, 0x07, 0x48, 0x01, 0xd7, 0x0f, 0xb6, 0x47, 0xff, 0xc3];
    let sd = seed_p(bytes_at_rsi(), &[Gpr::Rdx]);
    assert!(accepts_g(&code, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// C4: `push $0x100` (`68 id`) then `pop %rcx` makes `rcx = 256`. Control: a 256-byte view, which the read leaves.
#[test]
fn c4_push_imm32() {
    // push $0x100; pop %rcx; movzbl (%rdi,%rcx,1),%eax; ret
    let code = [0x68, 0x00, 0x01, 0x00, 0x00, 0x59, 0x0f, 0xb6, 0x04, 0x0f, 0xc3];
    let sd = seed(fixed(0x101));
    assert!(accepts_g(&code, &sd));
    assert!(!accepts(&code, &seed(fixed(0x100))));
}

/// C7: the xor of two numbers below 16 is below 16. Control: one operand masked to 31.
#[test]
fn c7_xor_hi() {
    // and $15,%esi; and $15,%edx; xor %rdx,%rsi; movzbl (%rdi,%rsi,1),%eax; ret
    let code = [0x83, 0xe6, 0x0f, 0x83, 0xe2, 0x0f, 0x48, 0x31, 0xd6, 0x0f, 0xb6, 0x04, 0x37, 0xc3];
    // control: and $15,%esi; and $31,%edx; xor %rdx,%rsi; movzbl (%rdi,%rsi,1),%eax; ret
    let ctl = [0x83, 0xe6, 0x0f, 0x83, 0xe2, 0x1f, 0x48, 0x31, 0xd6, 0x0f, 0xb6, 0x04, 0x37, 0xc3];
    let sd = seed_p(fixed(16), &[Gpr::Rsi, Gpr::Rdx]);
    assert!(accepts_g(&code, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// J: the counter `rcx += 4` from 0 is `≡ 0 (mod 4)`; on the back edge `rcx != 256` and `rcx <= 256` snap to
/// `rcx <= 252` (`Snap`), and the loop head's window narrows to it (`Narrow`), which the 4-byte read needs. The
/// certificate must carry both. Control: a step of 3 never meets 256 and runs past the view.
#[test]
fn j_snap_narrow() {
    // xor %ecx,%ecx; 1: mov (%rdi,%rcx,1),%eax; add $4,%rcx; cmp $256,%rcx; jne 1b; ret
    let code = [0x31, 0xc9, 0x8b, 0x04, 0x0f, 0x48, 0x83, 0xc1, 0x04, 0x48, 0x81, 0xf9, 0x00, 0x01, 0x00, 0x00, 0x75, 0xf0, 0xc3];
    // control: xor %ecx,%ecx; 1: mov (%rdi,%rcx,1),%eax; add $3,%rcx; cmp $256,%rcx; jne 1b; ret
    let ctl = [0x31, 0xc9, 0x8b, 0x04, 0x0f, 0x48, 0x83, 0xc1, 0x03, 0x48, 0x81, 0xf9, 0x00, 0x01, 0x00, 0x00, 0x75, 0xf0, 0xc3];
    let sd = seed(fixed(256));
    let c = cert(&code, &sd).expect("accepted");
    let wits = || c.g.iter().flat_map(|e| e.wit.iter());
    assert!(wits().any(|w| match w { EdgeWit::To { js, .. } | EdgeWit::Dead { js, .. } => !js.is_empty() }), "a Snap");
    assert!(wits().any(|w| match w { EdgeWit::To { ws, .. } => !ws.is_empty(), _ => false }), "a Narrow");
    assert!(!accepts(&ctl, &sd));
}

/// PTR-NARROW: after `cmp $7,%rdx; ja` the edge's premises bound `rcx = rdi + rsi` (with `rsi = rdx <= 7`) to
/// `[0, 7]`. Control: the bound 8, one byte past the view.
#[test]
fn ptr_narrow() {
    // mov %rsi,%rdx; lea (%rdi,%rsi,1),%rcx; cmp $7,%rdx; ja 1f; movzbl (%rcx),%eax; 1: ret
    let code = [0x48, 0x89, 0xf2, 0x48, 0x8d, 0x0c, 0x37, 0x48, 0x83, 0xfa, 0x07, 0x77, 0x03, 0x0f, 0xb6, 0x01, 0xc3];
    // control: cmp $8,%rdx
    let ctl = [0x48, 0x89, 0xf2, 0x48, 0x8d, 0x0c, 0x37, 0x48, 0x83, 0xfa, 0x08, 0x77, 0x03, 0x0f, 0xb6, 0x01, 0xc3];
    let sd = seed_p(fixed(8), &[Gpr::Rsi]);
    assert!(accepts_g(&code, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// exr (L5 by entailment): `rax = rsi - rcx` with `rcx = min(rsi, 16)`; the windows allow a wrap, the fact
/// `rcx <= rsi` rules it out, so `rax <= 40` bounds `rsi`. Control: `cmova` (`rcx >= rsi`).
#[test]
fn exr_no_wrap_by_fact() {
    // mov $16,%ecx; cmp %rcx,%rsi; cmovb %rsi,%rcx; mov %rsi,%rax; sub %rcx,%rax; cmp $40,%rax; ja 1f; movzbl (%rdi,%rsi,1),%eax; 1: ret
    let code = [0xb9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x39, 0xce, 0x48, 0x0f, 0x42, 0xce, 0x48, 0x89, 0xf0, 0x48, 0x29, 0xc8, 0x48, 0x83, 0xf8, 0x28, 0x77, 0x04, 0x0f, 0xb6, 0x04, 0x37, 0xc3];
    // control: mov $16,%ecx; cmp %rcx,%rsi; cmova %rsi,%rcx; mov %rsi,%rax; sub %rcx,%rax; cmp $40,%rax; ja 1f; movzbl (%rdi,%rsi,1),%eax; 1: ret
    let ctl = [0xb9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x39, 0xce, 0x48, 0x0f, 0x47, 0xce, 0x48, 0x89, 0xf0, 0x48, 0x29, 0xc8, 0x48, 0x83, 0xf8, 0x28, 0x77, 0x04, 0x0f, 0xb6, 0x04, 0x37, 0xc3];
    let sd = seed_p(fixed(64), &[Gpr::Rsi]);
    assert!(accepts_g(&code, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// L7 `Res`: `test %rsi; je` leaves `rsi != 0` on the fallthrough, so `-1(%rdi, %rsi)` is in the view. Control: the
/// test reads another register.
#[test]
fn l7_test_res() {
    // test %rsi,%rsi; je 1f; movzbl -1(%rdi,%rsi,1),%eax; 1: ret
    let code = [0x48, 0x85, 0xf6, 0x74, 0x05, 0x0f, 0xb6, 0x44, 0x37, 0xff, 0xc3];
    // control: test %rdx,%rdx; je 1f; movzbl -1(%rdi,%rsi,1),%eax; 1: ret
    let ctl = [0x48, 0x85, 0xd2, 0x74, 0x05, 0x0f, 0xb6, 0x44, 0x37, 0xff, 0xc3];
    let sd = seed_p(bytes_at_rsi(), &[Gpr::Rdx]);
    assert!(accepts_g(&code, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// L7 Sh-as-Res: a `shr $3` by a constant sets ZF from its result, so `je` leaves `rax = rsi >> 3` in `[1, 63]` and
/// `-1(%rdi, %rax)` is in the view. Control: the `je` replaced by a 2-byte nop.
#[test]
fn l7_shift_res() {
    // and $511,%esi; mov %rsi,%rax; shr $3,%rax; je 1f; movzbl -1(%rdi,%rax,1),%eax; 1: ret
    let code = [0x81, 0xe6, 0xff, 0x01, 0x00, 0x00, 0x48, 0x89, 0xf0, 0x48, 0xc1, 0xe8, 0x03, 0x74, 0x05, 0x0f, 0xb6, 0x44, 0x07, 0xff, 0xc3];
    // control: and $511,%esi; mov %rsi,%rax; shr $3,%rax; xchg %ax,%ax; movzbl -1(%rdi,%rax,1),%eax; 1: ret
    let ctl = [0x81, 0xe6, 0xff, 0x01, 0x00, 0x00, 0x48, 0x89, 0xf0, 0x48, 0xc1, 0xe8, 0x03, 0x66, 0x90, 0x0f, 0xb6, 0x44, 0x07, 0xff, 0xc3];
    let sd = seed_p(fixed(63), &[Gpr::Rsi]);
    assert!(accepts_g(&code, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// j2: `rdx <= rsi` and `rdx != rsi` give `rdx + 1 <= rsi` (the `!=` gap). Control: the `je` replaced by a nop.
#[test]
fn j2_ne_gap() {
    // cmp %rsi,%rdx; ja 1f; cmp %rsi,%rdx; je 1f; movzbl (%rdi,%rdx,1),%eax; 1: ret
    let code = [0x48, 0x39, 0xf2, 0x77, 0x09, 0x48, 0x39, 0xf2, 0x74, 0x04, 0x0f, 0xb6, 0x04, 0x17, 0xc3];
    // control: cmp %rsi,%rdx; ja 1f; cmp %rsi,%rdx; xchg %ax,%ax; movzbl (%rdi,%rdx,1),%eax; 1: ret
    let ctl = [0x48, 0x39, 0xf2, 0x77, 0x09, 0x48, 0x39, 0xf2, 0x66, 0x90, 0x0f, 0xb6, 0x04, 0x17, 0xc3];
    let sd = seed_p(bytes_at_rsi(), &[Gpr::Rdx]);
    assert!(accepts_g(&code, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// C1 `Car`, immediate form: `add $16` to a full window gives the full unsigned window (`win8u`), so the carry edge's
/// `rax < 16` holds and bounds the read in a 16-byte view. Control: the `jae` replaced by a 2-byte nop.
#[test]
fn c1_car_imm() {
    // mov %rsi,%rax; add $16,%rax; jae 1f; movzbl (%rdi,%rax,1),%eax; 1: ret
    let code = [0x48, 0x89, 0xf0, 0x48, 0x83, 0xc0, 0x10, 0x73, 0x04, 0x0f, 0xb6, 0x04, 0x07, 0xc3];
    // control: mov %rsi,%rax; add $16,%rax; xchg %ax,%ax; movzbl (%rdi,%rax,1),%eax; ret
    let ctl = [0x48, 0x89, 0xf0, 0x48, 0x83, 0xc0, 0x10, 0x66, 0x90, 0x0f, 0xb6, 0x04, 0x07, 0xc3];
    let sd = seed_p(fixed(16), &[Gpr::Rsi]);
    assert!(accepts_g(&code, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// span_rel's lower bound from a fact (`span_lo_fact`), with C1 `Car`'s no-carry edge: after `add $16` that does not
/// carry, `rax >= 16`, a fact (the window stays `[0, 64]`), so the read at `rax - 16` starts inside the view.
/// Control: the `jb` replaced by a 2-byte nop.
#[test]
fn span_lo_car_nocarry() {
    // mov %rsi,%rax; add $16,%rax; jb 1f; cmp $64,%rax; ja 1f; movzbl -16(%rdi,%rax,1),%eax; 1: ret
    let code = [
        0x48, 0x89, 0xf0, 0x48, 0x83, 0xc0, 0x10, 0x72, 0x0b, 0x48, 0x83, 0xf8, 0x40, 0x77, 0x05, 0x0f, 0xb6, 0x44, 0x07,
        0xf0, 0xc3,
    ];
    // control: mov %rsi,%rax; add $16,%rax; xchg %ax,%ax; cmp $64,%rax; ja 1f; movzbl -16(%rdi,%rax,1),%eax; 1: ret
    let ctl = [
        0x48, 0x89, 0xf0, 0x48, 0x83, 0xc0, 0x10, 0x66, 0x90, 0x48, 0x83, 0xf8, 0x40, 0x77, 0x05, 0x0f, 0xb6, 0x44, 0x07,
        0xf0, 0xc3,
    ];
    let sd = seed_p(fixed(64), &[Gpr::Rsi]);
    assert!(accepts_g(&code, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// span_rel's lower bound from a fact: `rsi >> 3 != 0` and L9's `8·(rsi >> 3) <= rsi` give `rsi >= 8`, a fact (the
/// window stays `[0, 71]`), so the read at `rsi - 8` starts inside the view. Control: `shr $2` (`rsi >= 4` only).
#[test]
fn span_lo_shift() {
    // cmp $71,%rsi; ja 1f; mov %rsi,%rax; shr $3,%rax; je 1f; movzbl -8(%rdi,%rsi,1),%eax; 1: ret
    let code = [
        0x48, 0x83, 0xfe, 0x47, 0x77, 0x0e, 0x48, 0x89, 0xf0, 0x48, 0xc1, 0xe8, 0x03, 0x74, 0x05, 0x0f, 0xb6, 0x44, 0x37,
        0xf8, 0xc3,
    ];
    // control: the same with shr $2
    let ctl = [
        0x48, 0x83, 0xfe, 0x47, 0x77, 0x0e, 0x48, 0x89, 0xf0, 0x48, 0xc1, 0xe8, 0x02, 0x74, 0x05, 0x0f, 0xb6, 0x44, 0x37,
        0xf8, 0xc3,
    ];
    let sd = seed_p(fixed(64), &[Gpr::Rsi]);
    assert!(accepts_g(&code, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// Infer keeps a loop counter's relation to its bound when the counter's window is a point on the edge (the first
/// trip) and its register is overwritten: the relation moves to the copy by Fourier-Motzkin, not through a point
/// equality pivoted away (docs/rca/2026-12-18-ctasm-point-pivot.md; pem_shape_into's shape, the length in a slot).
/// Control: the slot holds `r8` instead of the length.
#[test]
fn infer_point_pivot() {
    // sub $8,%rsp; mov %rsi,(%rsp); xor %ecx,%ecx; 1: cmp %rcx,(%rsp); je 2f; mov %rcx,%rdx; xor %ecx,%ecx
    // mov %rdx,%rcx; movzbl (%rdi,%rcx,1),%eax; inc %rcx; jmp 1b; 2: add $8,%rsp; ret
    let code = [
        0x48, 0x83, 0xec, 0x08, 0x48, 0x89, 0x34, 0x24, 0x31, 0xc9, 0x48, 0x39, 0x0c, 0x24, 0x74, 0x11, 0x48, 0x89, 0xca,
        0x31, 0xc9, 0x48, 0x89, 0xd1, 0x0f, 0xb6, 0x04, 0x0f, 0x48, 0xff, 0xc1, 0xeb, 0xe9, 0x48, 0x83, 0xc4, 0x08, 0xc3,
    ];
    // control: mov %r8,(%rsp)
    let mut ctl = code;
    ctl[4] = 0x4c;
    ctl[6] = 0x04;
    let sd = seed_p(bytes_at_rsi(), &[Gpr::R8]);
    assert!(accepts_g(&code, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// Narrow on a signed window (NUMB2, memcpy's `rep movsq` count): `rdx - min(rdx, r8)` has the window `[-7, 64]`, the
/// facts give it `>= 0`, so the edge narrows it to `[0, 64]` and `shr $3` bounds the index by 8. Control: no `cmovb`
/// (`r8` may exceed `rdx`, so the difference wraps).
#[test]
fn narrow_signed_win() {
    // cmp $64,%rdx; ja 1f; mov %esi,%r8d; neg %r8d; and $7,%r8d; cmp %r8,%rdx; cmovb %rdx,%r8; sub %r8,%rdx
    // mov %rdx,%rcx; shr $3,%rcx; movzbl (%rdi,%rcx,1),%eax; 1: ret
    let code = [
        0x48, 0x83, 0xfa, 0x40, 0x77, 0x1f, 0x41, 0x89, 0xf0, 0x41, 0xf7, 0xd8, 0x41, 0x83, 0xe0, 0x07, 0x4c, 0x39, 0xc2,
        0x4c, 0x0f, 0x42, 0xc2, 0x4c, 0x29, 0xc2, 0x48, 0x89, 0xd1, 0x48, 0xc1, 0xe9, 0x03, 0x0f, 0xb6, 0x04, 0x0f, 0xc3,
    ];
    // control: nopl 0(%rax) for the cmovb
    let mut ctl = code;
    ctl[19..23].copy_from_slice(&[0x0f, 0x1f, 0x40, 0x00]);
    let sd = seed_p(fixed(9), &[Gpr::Rdx, Gpr::Rsi]);
    assert!(accepts_g(&code, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// `add_range`: a point summand keeps the other's `lt` when it has none of its own (b64_dec_into's `-2(%rax,%r8)`,
/// `rax` a view's start and `r8 = 2 < L`). After `cmp $1000,%rsi` the length word is a number (`rsi < L + 1`, the
/// length range not cut), and `r9 = 12 < rsi` bounds the read `-2(%r9,%rdi)` at offset 10 only through `r9`'s `lt`
/// (a number base: no relational span). Control: the read `-2(%rdx,%rdi)` through `rdx = 12`, which no compare bounds.
#[test]
fn add_range_point_lt() {
    // cmp $1000,%rsi; ja 1f; mov $12,%edx; mov $12,%r9d; cmp %rsi,%r9; jae 1f; movzbl -2(%r9,%rdi,1),%eax; 1: ret
    let code = [0x48, 0x81, 0xfe, 0xe8, 0x03, 0x00, 0x00, 0x77, 0x16, 0xba, 0x0c, 0x00, 0x00, 0x00, 0x41, 0xb9, 0x0c, 0x00,
        0x00, 0x00, 0x49, 0x39, 0xf1, 0x73, 0x06, 0x41, 0x0f, 0xb6, 0x44, 0x39, 0xfe, 0xc3];
    // control: ... movzbl -2(%rdx,%rdi,1),%eax
    let mut ctl = code;
    ctl[25] = 0x40;
    ctl[29] = 0x3a;
    let sd = seed(bytes_at_rsi());
    assert!(accepts(&code, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// memcpy's tail (NUMB3): after `rep movsq` moved `8·(rdx >> 3)` bytes, `and $7,%edx` is the rest, so the last
/// `rep movsb` ends at `dst + n`. Control: `and $15` (up to 8 bytes past the end).
/// The certificate narrows the pointer `rsi`'s window (PTR-NARROW, `nar_ok`'s pointer case); `check_cert` rejects it with
/// that window one byte tighter than the premises give.
#[test]
fn memcpy_tail() {
    // cmp $64,%rdx; ja 1f; mov %rdi,%rax; mov %eax,%r8d; neg %r8d; and $7,%r8d; cmp %r8,%rdx; cmovb %rdx,%r8
    // mov %r8,%rcx; rep movsb; sub %r8,%rdx; mov %rdx,%rcx; shr $3,%rcx; rep movsq; and $7,%edx; mov %rdx,%rcx
    // rep movsb; 1: ret
    let code = [
        0x48, 0x83, 0xfa, 0x40, 0x77, 0x2e, 0x48, 0x89, 0xf8, 0x41, 0x89, 0xc0, 0x41, 0xf7, 0xd8, 0x41, 0x83, 0xe0, 0x07,
        0x4c, 0x39, 0xc2, 0x4c, 0x0f, 0x42, 0xc2, 0x4c, 0x89, 0xc1, 0xf3, 0xa4, 0x4c, 0x29, 0xc2, 0x48, 0x89, 0xd1, 0x48,
        0xc1, 0xe9, 0x03, 0xf3, 0x48, 0xa5, 0x83, 0xe2, 0x07, 0x48, 0x89, 0xd1, 0xf3, 0xa4, 0xc3,
    ];
    let mut ctl = code;
    ctl[46] = 0x0f;
    let vs = vec![
        ArgView { ptr: Loc::Reg(Gpr::Rdi), len: ViewLen::Fixed(64), secret: false, writable: true },
        view(Gpr::Rsi, ViewLen::Fixed(64)),
    ];
    let sd = seed_p(vs, &[Gpr::Rdx]);
    let i = img(&code);
    let mut c = ctasm::infer_g::ginfer(&i, BASE, &sd, 1_000_000).expect("accepted");
    assert!(ctasm::judge::check_cert(&i, BASE, &sd, &c));
    let mut hit = false;
    for e in c.g.iter_mut() {
        for w in e.wit.iter_mut() {
            if let EdgeWit::To { ws, .. } = w {
                for n in ws.iter_mut() {
                    if n.r == Gpr::Rsi && !hit { hit = true; n.hi -= 1; }
                }
            }
        }
    }
    assert!(hit, "a Narrow of the pointer rsi");
    assert!(!ctasm::judge::check_cert(&i, BASE, &sd, &c), "a window tighter than the premises");
    assert!(!accepts(&ctl, &sd));
}

/// NUMB5: key_cert_fill_into's loop over `fx: &[(u64, u64)]` (rdi, rsi elements of 16) writing `es: &mut [u16]` (rdx,
/// rcx): the index `r8 = 2j` steps by 2 and leaves at `r8 == 2m`, so `r8 + 2 <= 2m` at the head needs the parity of
/// `2m - r8` besides `r8 != 2m`.
#[test]
fn elem_pair_loop() {
    // test rsi,rsi; je 9f; mov r12,rdi; lea r15,[rsi+rsi]; lea rsi,[rcx+rcx]; xor r8d,r8d
    // 1: mov rax,[r12+r8*8]; mov rcx,[r12+r8*8+8]; cmp rsi,r8; je 9f; mov [rdx+r8],ax; add r8,2; cmp r15,r8; jne 1b
    // 9: ret
    let code = [
        0x48, 0x85, 0xf6, 0x74, 0x2a, 0x49, 0x89, 0xfc, 0x4c, 0x8d, 0x3c, 0x36, 0x48, 0x8d, 0x34, 0x09, 0x45, 0x31, 0xc0,
        0x4b, 0x8b, 0x04, 0xc4, 0x4b, 0x8b, 0x4c, 0xc4, 0x08, 0x4c, 0x39, 0xc6, 0x74, 0x0e, 0x66, 0x42, 0x89, 0x04, 0x02,
        0x49, 0x83, 0xc0, 0x02, 0x4d, 0x39, 0xc7, 0x75, 0xe4, 0xc3,
    ];
    let vs = vec![
        view(Gpr::Rdi, ViewLen::At(Loc::Reg(Gpr::Rsi), 16)),
        ArgView { ptr: Loc::Reg(Gpr::Rdx), len: ViewLen::At(Loc::Reg(Gpr::Rcx), 2), secret: false, writable: true },
    ];
    let sd = seed(vs);
    assert!(accepts_g(&code, &sd));
}

/// NUMB5 (C5 on the stack): a `&mut [u16]` passed on the stack (pointer at `[rsp+8]`, count at `[rsp+16]`) stores its
/// last element; only the seed's link `2·S(16) == L(0)` bounds `2·count - 2 + 2 <= L(0)`. Control: one past the end.
#[test]
fn stack_len_link() {
    // mov rcx,[rsp+16]; mov rdx,[rsp+8]; test rcx,rcx; je 1f; mov word [rdx+rcx*2-2],0; 1: ret
    let code = [
        0x48, 0x8b, 0x4c, 0x24, 0x10, 0x48, 0x8b, 0x54, 0x24, 0x08, 0x48, 0x85, 0xc9, 0x74, 0x07, 0x66, 0xc7, 0x44, 0x4a,
        0xfe, 0x00, 0x00, 0xc3,
    ];
    // the same, storing at [rdx+rcx*2]
    let ctl = [
        0x48, 0x8b, 0x4c, 0x24, 0x10, 0x48, 0x8b, 0x54, 0x24, 0x08, 0x48, 0x85, 0xc9, 0x74, 0x06, 0x66, 0xc7, 0x04, 0x4a,
        0x00, 0x00, 0xc3,
    ];
    let vs = vec![ArgView { ptr: Loc::Stack(8), len: ViewLen::At(Loc::Stack(16), 2), secret: false, writable: true }];
    let mut sd = seed(vs);
    sd.stack_args = 2;
    assert!(accepts_g(&code, &sd));
    assert!(!accepts_g(&ctl, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// NUMB5: a `rep stos` into a view keeps the caller's stack slots, so the stack-passed count's link `2·S(16) == L(1)`
/// still bounds the store after it (memcpy's `rep movsb` in key_cert_fill_into). Control: the `rep stos` writes the
/// count's own slot first, and the store goes out of bounds.
#[test]
fn rep_keeps_slots() {
    // xor ecx,ecx; rep stosb; mov rcx,[rsp+16]; mov rdx,[rsp+8]; test rcx,rcx; je 1f; mov word [rdx+rcx*2-2],0; 1: ret
    let code = [
        0x31, 0xc9, 0xf3, 0xaa, 0x48, 0x8b, 0x4c, 0x24, 0x10, 0x48, 0x8b, 0x54, 0x24, 0x08, 0x48, 0x85, 0xc9, 0x74, 0x07,
        0x66, 0xc7, 0x44, 0x4a, 0xfe, 0x00, 0x00, 0xc3,
    ];
    // lea rdi,[rsp+16]; mov ecx,8; rep stosb; then the same
    let ctl = [
        0x48, 0x8d, 0x7c, 0x24, 0x10, 0xb9, 0x08, 0x00, 0x00, 0x00, 0xf3, 0xaa, 0x48, 0x8b, 0x4c, 0x24, 0x10, 0x48, 0x8b,
        0x54, 0x24, 0x08, 0x48, 0x85, 0xc9, 0x74, 0x07, 0x66, 0xc7, 0x44, 0x4a, 0xfe, 0x00, 0x00, 0xc3,
    ];
    let vs = vec![
        ArgView { ptr: Loc::Reg(Gpr::Rdi), len: ViewLen::At(Loc::Reg(Gpr::Rsi), 1), secret: false, writable: true },
        ArgView { ptr: Loc::Stack(8), len: ViewLen::At(Loc::Stack(16), 2), secret: false, writable: true },
    ];
    let mut sd = seed(vs);
    sd.stack_args = 2;
    assert!(accepts_g(&code, &sd));
    assert!(!accepts_g(&ctl, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// NUMC (CMOV-MIN through infer): memcpy's head `min(-dst & 7, n)` with `n = 176`, into a red-zone buffer at
/// `rsp - 64`. NUM joins both operands, so `rcx` is `[0, 176]` and the `rep movsb` may reach the stack arguments
/// (REP-FRAME's kill window); the `cmovcc` facts (`Post(r8) <= Pre(r8) <= 7`) narrow it (`infer_g::cmov_num`,
/// `nar_ok`), so the stack-passed count's link `2·S(16) == L(1)` still bounds the store after it (hp_mask's
/// expand_key, aa036). Control: `cmova` (`r8 = 176`).
#[test]
fn cmov_min_narrow() {
    // lea -64(%rsp),%rdi; mov $176,%edx; mov %rdi,%rax; mov %eax,%r8d; neg %r8d; and $7,%r8d; cmp %r8,%rdx
    // cmovb %rdx,%r8; mov %r8,%rcx; rep movsb; mov 16(%rsp),%rcx; mov 8(%rsp),%rdx; test %rcx,%rcx; je 1f
    // movw $0,-2(%rdx,%rcx,2); 1: ret
    let code = [
        0x48, 0x8d, 0x7c, 0x24, 0xc0, 0xba, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x89, 0xf8, 0x41, 0x89, 0xc0, 0x41, 0xf7, 0xd8,
        0x41, 0x83, 0xe0, 0x07, 0x4c, 0x39, 0xc2, 0x4c, 0x0f, 0x42, 0xc2, 0x4c, 0x89, 0xc1, 0xf3, 0xa4, 0x48, 0x8b, 0x4c,
        0x24, 0x10, 0x48, 0x8b, 0x54, 0x24, 0x08, 0x48, 0x85, 0xc9, 0x74, 0x07, 0x66, 0xc7, 0x44, 0x4a, 0xfe, 0x00, 0x00,
        0xc3,
    ];
    let mut ctl = code;
    ctl[28] = 0x47;
    let vs = vec![
        view(Gpr::Rsi, ViewLen::Fixed(176)),
        ArgView { ptr: Loc::Stack(8), len: ViewLen::At(Loc::Stack(16), 2), secret: false, writable: true },
    ];
    let mut sd = seed(vs);
    sd.stack_args = 2;
    assert!(accepts_g(&code, &sd));
    assert!(!accepts_g(&ctl, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// NUMC AND-EFF (`gdom_prem::rem_and`, `gdom_edge_and::lemma_edge_and`): pkcs8_fill_into's 4-byte copy, `r9 = mask &
/// rsi` with the constant `mask = 0x7ffffffffffffffc` in a register, then 4-byte stores at `rax = 0, 4, ..` until
/// `rax == r9`. The store needs `rax + 4 <= L` from `r9 <= rsi` and `r9 ≡ 0 (mod 4)` (with `rax ≡ 0`, j2 on
/// `rax != r9`). Control: the mask `0x7ffffffffffffffe` (`r9 ≡ 0 mod 2` only).
#[test]
fn and_mask_loop() {
    // movabs $0x7ffffffffffffffc,%r10; mov %r10,%r9; and %rsi,%r9; xor %eax,%eax; test %r9,%r9; je 2f
    // 1: movl $0,(%rdi,%rax,1); add $4,%rax; cmp %rax,%r9; jne 1b; 2: ret
    let code = [
        0x49, 0xba, 0xfc, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f, 0x4d, 0x89, 0xd1, 0x49, 0x21, 0xf1, 0x31, 0xc0, 0x4d,
        0x85, 0xc9, 0x74, 0x10, 0xc7, 0x04, 0x07, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xc0, 0x04, 0x49, 0x39, 0xc1, 0x75,
        0xf0, 0xc3,
    ];
    let mut ctl = code;
    ctl[2] = 0xfe;
    let vs = vec![ArgView { ptr: Loc::Reg(Gpr::Rdi), len: ViewLen::At(Loc::Reg(Gpr::Rsi), 1), secret: false, writable: true }];
    let sd = seed(vs);
    assert!(accepts_g(&code, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// AND-IMM (`gdom_prem::andk`): `rdx = rsi & -32`, 32-byte strides up to it. Control: `& -16`, whose last stride passes.
#[test]
fn and_imm_neg() {
    // mov %rsi,%rdx; and $-32,%rdx; je 2f; xor %eax,%eax; 1: movb $0,31(%rdi,%rax,1); add $32,%rax; cmp %rax,%rdx; jne 1b;
    // 2: ret
    let code = [
        0x48, 0x89, 0xf2, 0x48, 0x83, 0xe2, 0xe0, 0x74, 0x10, 0x31, 0xc0, 0xc6, 0x44, 0x07, 0x1f, 0x00, 0x48, 0x83, 0xc0, 0x20,
        0x48, 0x39, 0xc2, 0x75, 0xf2, 0xc3,
    ];
    let mut ctl = code;
    ctl[6] = 0xf0;
    let vs = vec![ArgView { ptr: Loc::Reg(Gpr::Rdi), len: ViewLen::At(Loc::Reg(Gpr::Rsi), 1), secret: false, writable: true }];
    let sd = seed(vs);
    assert!(accepts_g(&code, &sd));
    assert!(!accepts_g(&ctl, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// AND-32 (`gdom_prem::andk`, `low32`): the same loop as LLVM narrows it for a length below 2^32. Control: the mask 0x7f0.
#[test]
fn and32_mask_loop() {
    // cmp $0x600,%rsi; ja 2f; mov %esi,%edx; and $0x7e0,%edx; je 2f; the loop of `and_imm_neg`; 2: ret
    let code = [
        0x48, 0x81, 0xfe, 0x00, 0x06, 0x00, 0x00, 0x77, 0x1a, 0x89, 0xf2, 0x81, 0xe2, 0xe0, 0x07, 0x00, 0x00, 0x74, 0x10, 0x31,
        0xc0, 0xc6, 0x44, 0x07, 0x1f, 0x00, 0x48, 0x83, 0xc0, 0x20, 0x48, 0x39, 0xc2, 0x75, 0xf2, 0xc3,
    ];
    let mut ctl = code;
    ctl[13] = 0xf0;
    let vs = vec![ArgView { ptr: Loc::Reg(Gpr::Rdi), len: ViewLen::At(Loc::Reg(Gpr::Rsi), 1), secret: false, writable: true }];
    let sd = seed(vs);
    assert!(accepts_g(&code, &sd));
    assert!(!accepts_g(&ctl, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// AND-32's `mov`: a 32-bit copy of a number below 2^32 is the number, so `rsi - rdx` is 0. Control: no bound on `rsi`
/// (the `ja` a 2-byte nop), where the copy drops its high half.
#[test]
fn mov32_copy() {
    // cmp $0x600,%rsi; ja 1f; mov %esi,%edx; sub %rdx,%rsi; movzbl (%rdi,%rsi,1),%eax; 1: ret
    let code = [0x48, 0x81, 0xfe, 0x00, 0x06, 0x00, 0x00, 0x77, 0x09, 0x89, 0xf2, 0x48, 0x29, 0xd6, 0x0f, 0xb6, 0x04, 0x37, 0xc3];
    let mut ctl = code;
    (ctl[7], ctl[8]) = (0x66, 0x90);
    let sd = seed_p(fixed(1), &[Gpr::Rsi]);
    assert!(accepts_g(&code, &sd));
    assert!(!accepts_g(&ctl, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// PUSH-MEM (`rel_mem::eq_mem`): `push` of a named slot copies its number, so `rcx = rdx`, bounded after the copy.
/// Control: the push reads the return address's slot.
#[test]
fn push_mem_copy() {
    // sub $8,%rsp; mov %rdx,(%rsp); pushq 0(%rsp); pop %rcx; cmp %rsi,%rdx; ja 2f; xor %eax,%eax;
    // 1: cmp %rcx,%rax; jae 2f; movzbl (%rdi,%rax,1),%edx; inc %rax; jmp 1b; 2: add $8,%rsp; ret
    let code = [
        0x48, 0x83, 0xec, 0x08, 0x48, 0x89, 0x14, 0x24, 0xff, 0x74, 0x24, 0x00, 0x59, 0x48, 0x39, 0xf2, 0x77, 0x10, 0x31, 0xc0,
        0x48, 0x39, 0xc8, 0x73, 0x09, 0x0f, 0xb6, 0x14, 0x07, 0x48, 0xff, 0xc0, 0xeb, 0xf2, 0x48, 0x83, 0xc4, 0x08, 0xc3,
    ];
    let mut ctl = code;
    ctl[11] = 0x08;
    let sd = seed_p(bytes_at_rsi(), &[Gpr::Rdx]);
    assert!(accepts_g(&code, &sd));
    assert!(!accepts_g(&ctl, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// NUM-C `infer_g::win_dead`: `r8 = rdx`, `rdx = 0` on the `jne` fallthrough, so `test %r8,%r8; je`'s fallthrough
/// (`r8 >= 1`) is dead by the rows `r8' <= rdx'`, `rdx' <= 0`; the store through the unknown `rax` sits on it. The
/// control's `jne` makes that path `r8 == 0`, feasible.
#[test]
fn rel_dead_edge() {
    // mov %rdx,%r8; test %rdx,%rdx; jne 1f; test %r8,%r8; je 1f; movb $0,(%rax); 1: ret
    let code = [0x49, 0x89, 0xd0, 0x48, 0x85, 0xd2, 0x75, 0x08, 0x4d, 0x85, 0xc0, 0x74, 0x03, 0xc6, 0x00, 0x00, 0xc3];
    let mut ctl = code;
    ctl[11] = 0x75;
    let sd = seed_p(Vec::new(), &[Gpr::Rdx]);
    assert!(accepts_g(&code, &sd));
    assert!(!accepts_g(&ctl, &sd));
}

/// NE-PT: a one-trip loop, `cmp %rcx, %rdx; jne` with both registers the point 1: the back edge's cut windows are empty,
/// so the byte read stays at 0 of a 1-byte view. Control: the constant 2.
#[test]
fn ne_point() {
    // mov $1,%edx; xor %ecx,%ecx; 1: movzbl (%rdi,%rcx,1),%eax; inc %rcx; cmp %rcx,%rdx; jne 1b; ret
    let code = [0xba, 0x01, 0x00, 0x00, 0x00, 0x31, 0xc9, 0x0f, 0xb6, 0x04, 0x0f, 0x48, 0xff, 0xc1, 0x48, 0x39, 0xca, 0x75, 0xf4, 0xc3];
    let mut ctl = code;
    ctl[1] = 0x02;
    let sd = seed(fixed(1));
    assert!(accepts(&code, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// CAR-LEN and SPAN-LENIDX: the no-borrow edge of `sub $1` from a slice's length gives `len - 1 >= 0`, the low bound of
/// the last byte's read at index `len - 1`. Control: the `jb` replaced by a 2-byte nop (an empty slice reads at -1).
#[test]
fn car_len_last_byte() {
    // mov %rsi,%rax; sub $1,%rax; jb 1f; movzbl (%rdi,%rax,1),%eax; 1: ret
    let code = [0x48, 0x89, 0xf0, 0x48, 0x83, 0xe8, 0x01, 0x72, 0x04, 0x0f, 0xb6, 0x04, 0x07, 0xc3];
    let mut ctl = code;
    (ctl[7], ctl[8]) = (0x66, 0x90);
    let sd = seed(bytes_at_rsi());
    assert!(accepts_g(&code, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// SPAN-LENIDX: `buf[info.len() + 32]`, the index register another view's length. Control: the read one byte past the
/// checked index.
#[test]
fn span_len_index() {
    // lea 32(%rsi),%rax; cmp %rdx,%rax; jae 1f; movzbl 32(%rdi,%rsi,1),%eax; 1: ret
    let code = [0x48, 0x8d, 0x46, 0x20, 0x48, 0x39, 0xd0, 0x73, 0x05, 0x0f, 0xb6, 0x44, 0x37, 0x20, 0xc3];
    let mut ctl = code;
    ctl[13] = 0x21;
    let sd = seed(vec![view(Gpr::Rdi, ViewLen::At(Loc::Reg(Gpr::Rdx), 1)), view(Gpr::Rcx, ViewLen::At(Loc::Reg(Gpr::Rsi), 1))]);
    assert!(accepts_g(&code, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// REP-END: a pointer spilled right above a 16-byte buffer that two `rep stosb` zero (`k <= 7` bytes, then `16 - k`, as
/// memset's head and tail): the second's window ends 7 bytes into the spill, the fact `rdi + rcx = top` ends it at the
/// buffer's end, so the reloaded pointer is still the view. Control: 17 bytes, the last one the spill's.
#[test]
fn rep_end_spill() {
    // push %rdi; sub $16,%rsp; mov %rsi,%rcx; and $7,%ecx; mov $16,%edx; sub %rcx,%rdx; mov %rsp,%rdi; xor %eax,%eax;
    // rep stosb; mov %rdx,%rcx; rep stosb; add $16,%rsp; pop %rdi; movzbl (%rdi),%eax; ret
    let code = [0x57, 0x48, 0x83, 0xec, 0x10, 0x48, 0x89, 0xf1, 0x83, 0xe1, 0x07, 0xba, 0x10, 0x00, 0x00, 0x00, 0x48, 0x29, 0xca, 0x48, 0x89, 0xe7, 0x31, 0xc0, 0xf3, 0xaa, 0x48, 0x89, 0xd1, 0xf3, 0xaa, 0x48, 0x83, 0xc4, 0x10, 0x5f, 0x0f, 0xb6, 0x07, 0xc3];
    let mut ctl = code;
    ctl[12] = 0x11;
    let sd = seed_p(fixed(1), &[Gpr::Rsi]);
    assert!(accepts_g(&code, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// SUB-NB (`infer_g::pair_snap`): `n = b - a` with no borrow and `b <= len`: the slice `[a..b]`'s last byte is in bounds
/// as `n + a = b`, the only multiple of 2^64 left (J). Control: the byte after the last.
#[test]
fn sub_noborrow_slice() {
    // mov %rcx,%rax; sub %rdx,%rax; jb 1f; cmp %rsi,%rcx; ja 1f; test %rax,%rax; je 1f; add %rdx,%rdi;
    // movzbl -1(%rdi,%rax,1),%eax; 1: ret
    let code = [0x48, 0x89, 0xc8, 0x48, 0x29, 0xd0, 0x72, 0x12, 0x48, 0x39, 0xf1, 0x77, 0x0d, 0x48, 0x85, 0xc0, 0x74, 0x08, 0x48, 0x01, 0xd7, 0x0f, 0xb6, 0x44, 0x07, 0xff, 0xc3];
    let mut ctl = code;
    ctl[25] = 0x00;
    let sd = seed_p(bytes_at_rsi(), &[Gpr::Rcx, Gpr::Rdx]);
    assert!(accepts_g(&code, &sd));
    assert!(!accepts_g(&ctl, &sd));
}

/// LEN-NUM (`rel::len_num`): copy_run's loop, whose store is checked against the slice's length inside the loop while the
/// loop ends at another count (`rdx`). The length register is a length on the way into the head and a number on the back
/// edge (the check cuts it), and the head keeps `rsi = len` for the number. Control: the check's `jae` replaced by a nop.
#[test]
fn len_num_loop() {
    // xor %ecx,%ecx; test %rdx,%rdx; je 2f; 1: cmp %rsi,%rcx; jae 2f; movzbl (%rdi,%rcx,1),%eax; inc %rcx; cmp %rcx,%rdx;
    // jne 1b; 2: ret
    let code = [0x31, 0xc9, 0x48, 0x85, 0xd2, 0x74, 0x11, 0x48, 0x39, 0xf1, 0x73, 0x0c, 0x0f, 0xb6, 0x04, 0x0f, 0x48, 0xff, 0xc1, 0x48, 0x39, 0xca, 0x75, 0xef, 0xc3];
    let mut ctl = code;
    (ctl[10], ctl[11]) = (0x66, 0x90);
    let sd = seed_p(bytes_at_rsi(), &[Gpr::Rdx]);
    assert!(accepts_g(&code, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// `SlotImm`: a length left in its stack slot and compared there with an immediate (`cmpq $0, len; je`, seal_ct_into's
/// frames) bounds the view, so the fall-through reads byte 0, and `cmpq $2, len; jb` byte 1. Controls: the branch turned
/// round (the empty slice is read), and a read one byte past what each compare gives.
#[test]
fn slot_imm() {
    // mov 8(%rsp),%rdx; cmpq $0,16(%rsp); je 1f; movzbl (%rdx),%eax; nop; 1: ret
    let code = [
        0x48, 0x8b, 0x54, 0x24, 0x08, 0x48, 0x83, 0x7c, 0x24, 0x10, 0x00, 0x74, 0x04, 0x0f, 0xb6, 0x02, 0x90, 0xc3,
    ];
    // the same with jne
    let mut turned = code;
    turned[11] = 0x75;
    // the same reading 1(%rdx)
    let mut past = code;
    past[15..17].copy_from_slice(&[0x42, 0x01]);
    // cmpq $2,16(%rsp); jb 1f; movzbl 1(%rdx),%eax
    let mut two = past;
    two[10] = 0x02;
    two[11] = 0x72;
    // the same reading 2(%rdx)
    let mut two_past = two;
    two_past[16] = 0x02;
    let mut sd = seed(vec![ArgView { ptr: Loc::Stack(8), len: ViewLen::At(Loc::Stack(16), 1), secret: false, writable: false }]);
    sd.stack_args = 2;
    assert!(accepts(&code, &sd));
    assert!(accepts(&two, &sd));
    assert!(!accepts(&turned, &sd));
    assert!(!accepts(&past, &sd));
    assert!(!accepts(&two_past, &sd));
}

/// ADD-SLOT: `rax = rdx + (%rsp)` exactly, so `rax <= 63` bounds the read at `rdx`. Control: `xor` for the `add`.
#[test]
fn add_slot() {
    // mov %edx,%edx; mov %ecx,%ecx; push %rcx; mov %rdx,%rax; add (%rsp),%rax; pop %rcx; cmp $63,%rax; ja 1f; movzbl
    // (%rdi,%rdx,1),%eax; 1: ret
    let code = [
        0x89, 0xd2, 0x89, 0xc9, 0x51, 0x48, 0x89, 0xd0, 0x48, 0x03, 0x04, 0x24, 0x59, 0x48, 0x83, 0xf8, 0x3f, 0x77,
        0x04, 0x0f, 0xb6, 0x04, 0x17, 0xc3,
    ];
    // control: xor (%rsp)
    let ctl = [
        0x89, 0xd2, 0x89, 0xc9, 0x51, 0x48, 0x89, 0xd0, 0x48, 0x33, 0x04, 0x24, 0x59, 0x48, 0x83, 0xf8, 0x3f, 0x77,
        0x04, 0x0f, 0xb6, 0x04, 0x17, 0xc3,
    ];
    let sd = seed_p(fixed(64), &[Gpr::Rdx, Gpr::Rcx]);
    assert!(accepts_g(&code, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// RMW-KEEP: `add %rcx, (%rsp)` keeps `rax = 3·rdx`, which bounds the read at `rdx`. Control: the addition is to
/// `rax`.
#[test]
fn rmw_keep() {
    // mov %edx,%edx; lea (%rdx,%rdx,2),%rax; push %rcx; add %rcx,(%rsp); pop %rcx; cmp $191,%rax; ja 1f; movzbl
    // (%rdi,%rdx,1),%eax; 1: ret
    let code = [
        0x89, 0xd2, 0x48, 0x8d, 0x04, 0x52, 0x51, 0x48, 0x01, 0x0c, 0x24, 0x59, 0x48, 0x3d, 0xbf, 0x00, 0x00, 0x00,
        0x77, 0x04, 0x0f, 0xb6, 0x04, 0x17, 0xc3,
    ];
    // control: add %rcx,%rax; nop
    let ctl = [
        0x89, 0xd2, 0x48, 0x8d, 0x04, 0x52, 0x51, 0x48, 0x01, 0xc8, 0x90, 0x59, 0x48, 0x3d, 0xbf, 0x00, 0x00, 0x00,
        0x77, 0x04, 0x0f, 0xb6, 0x04, 0x17, 0xc3,
    ];
    let sd = seed_p(fixed(64), &[Gpr::Rdx, Gpr::Rcx]);
    assert!(accepts_g(&code, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// CMP-KEEP, an immediate: a counter run down from 0 (window `[-512, 0]`) keeps the window past a `cmp $100; je` that
/// cuts nothing. Control: a view one byte short.
#[test]
fn cmp_keep_imm() {
    // xor %ecx,%ecx; xor %r8d,%r8d; 1: cmp $100,%rcx; je 2f; mov 512(%rdi,%rcx,1),%eax; sub $4,%rcx; inc %r8; cmp
    // $129,%r8; jne 1b; 2: ret
    let code = [
        0x31, 0xc9, 0x45, 0x31, 0xc0, 0x48, 0x83, 0xf9, 0x64, 0x74, 0x17, 0x8b, 0x84, 0x0f, 0x00, 0x02, 0x00, 0x00,
        0x48, 0x83, 0xe9, 0x04, 0x49, 0xff, 0xc0, 0x49, 0x81, 0xf8, 0x81, 0x00, 0x00, 0x00, 0x75, 0xe3, 0xc3,
    ];
    let sd = seed(fixed(516));
    assert!(accepts_g(&code, &sd));
    assert!(!accepts(&code, &seed(fixed(515))));
}

/// CMP-KEEP, a register.
#[test]
fn cmp_keep_reg() {
    // mov $100,%edx; xor %ecx,%ecx; xor %r8d,%r8d; 1: cmp %rdx,%rcx; je 2f; mov 512(%rdi,%rcx,1),%eax; sub $4,%rcx;
    // inc %r8; cmp $129,%r8; jne 1b; 2: ret
    let code = [
        0xba, 0x64, 0x00, 0x00, 0x00, 0x31, 0xc9, 0x45, 0x31, 0xc0, 0x48, 0x39, 0xd1, 0x74, 0x17, 0x8b, 0x84, 0x0f,
        0x00, 0x02, 0x00, 0x00, 0x48, 0x83, 0xe9, 0x04, 0x49, 0xff, 0xc0, 0x49, 0x81, 0xf8, 0x81, 0x00, 0x00, 0x00,
        0x75, 0xe4, 0xc3,
    ];
    let sd = seed(fixed(516));
    assert!(accepts_g(&code, &sd));
    assert!(!accepts(&code, &seed(fixed(515))));
}

/// CMP-KEEP, a stack slot.
#[test]
fn cmp_keep_slot() {
    // mov $100,%edx; push %rdx; xor %ecx,%ecx; xor %r8d,%r8d; 1: cmp (%rsp),%rcx; je 2f; mov 512(%rdi,%rcx,1),%eax;
    // sub $4,%rcx; inc %r8; cmp $129,%r8; jne 1b; 2: pop %rdx; ret
    let code = [
        0xba, 0x64, 0x00, 0x00, 0x00, 0x52, 0x31, 0xc9, 0x45, 0x31, 0xc0, 0x48, 0x3b, 0x0c, 0x24, 0x74, 0x17, 0x8b,
        0x84, 0x0f, 0x00, 0x02, 0x00, 0x00, 0x48, 0x83, 0xe9, 0x04, 0x49, 0xff, 0xc0, 0x49, 0x81, 0xf8, 0x81, 0x00,
        0x00, 0x00, 0x75, 0xe3, 0x5a, 0xc3,
    ];
    let sd = seed(fixed(516));
    assert!(accepts_g(&code, &sd));
    assert!(!accepts(&code, &seed(fixed(515))));
}

/// NUMB5, CONG-MOD and BND-SIGNED: the counter runs down from 0 by 4, `rcx = 0 (mod 4)` over its signed window, with
/// `rcx = -4·r8`. Control: one step more.
#[test]
fn numb5_down() {
    // xor %ecx,%ecx; xor %r8d,%r8d; 1: mov 512(%rdi,%rcx,1),%eax; sub $4,%rcx; inc %r8; cmp $129,%r8; jne 1b; ret
    let code = [
        0x31, 0xc9, 0x45, 0x31, 0xc0, 0x8b, 0x84, 0x0f, 0x00, 0x02, 0x00, 0x00, 0x48, 0x83, 0xe9, 0x04, 0x49, 0xff,
        0xc0, 0x49, 0x81, 0xf8, 0x81, 0x00, 0x00, 0x00, 0x75, 0xe9, 0xc3,
    ];
    // control: $130
    let ctl = [
        0x31, 0xc9, 0x45, 0x31, 0xc0, 0x8b, 0x84, 0x0f, 0x00, 0x02, 0x00, 0x00, 0x48, 0x83, 0xe9, 0x04, 0x49, 0xff,
        0xc0, 0x49, 0x81, 0xf8, 0x82, 0x00, 0x00, 0x00, 0x75, 0xe9, 0xc3,
    ];
    let sd = seed(fixed(516));
    assert!(accepts_g(&code, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// ADD-MOD: `rdx + rcx - rcx` is `rdx` though the sum may wrap. Control: another number taken off.
#[test]
fn add_mod_wrap() {
    // mov %rdx,%rax; add %rcx,%rax; sub %rcx,%rax; cmp %rsi,%rax; jae 1f; movzbl (%rdi,%rdx,1),%eax; 1: ret
    let code = [
        0x48, 0x89, 0xd0, 0x48, 0x01, 0xc8, 0x48, 0x29, 0xc8, 0x48, 0x39, 0xf0, 0x73, 0x04, 0x0f, 0xb6, 0x04, 0x17,
        0xc3,
    ];
    // control: sub %r8
    let ctl = [
        0x48, 0x89, 0xd0, 0x48, 0x01, 0xc8, 0x4c, 0x29, 0xc0, 0x48, 0x39, 0xf0, 0x73, 0x04, 0x0f, 0xb6, 0x04, 0x17,
        0xc3,
    ];
    let sd = seed_p(bytes_at_rsi(), &[Gpr::Rdx, Gpr::Rcx, Gpr::R8]);
    assert!(accepts_g(&code, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// BORROW: no borrow from `rax = len - 8` less `rdx` gives `rdx + 8 <= len`. Control: the `jb` a nop.
#[test]
fn borrow_sign() {
    // mov %edx,%edx; mov %rsi,%rax; sub $8,%rax; jb 1f; sub %rdx,%rax; jb 1f; movzbl 7(%rdi,%rdx,1),%eax; 1: ret
    let code = [
        0x89, 0xd2, 0x48, 0x89, 0xf0, 0x48, 0x83, 0xe8, 0x08, 0x72, 0x0a, 0x48, 0x29, 0xd0, 0x72, 0x05, 0x0f, 0xb6,
        0x44, 0x17, 0x07, 0xc3,
    ];
    // control: sub %rdx,%rax; xchg %ax,%ax
    let ctl = [
        0x89, 0xd2, 0x48, 0x89, 0xf0, 0x48, 0x83, 0xe8, 0x08, 0x72, 0x0a, 0x48, 0x29, 0xd0, 0x66, 0x90, 0x0f, 0xb6,
        0x44, 0x17, 0x07, 0xc3,
    ];
    let sd = seed_p(bytes_at_rsi(), &[Gpr::Rdx]);
    assert!(accepts_g(&code, &sd));
    assert!(!accepts(&ctl, &sd));
}

/// Dead with a J2: `rcx = rdx`, so the edge where they differ is dead; the store through the unknown `rax` sits on
/// it. Control: `jne`.
#[test]
fn dead_ne() {
    // lea 1(%rdx),%rcx; sub $1,%rcx; cmp %rcx,%rdx; je 1f; movb $0,(%rax); 1: ret
    let code = [
        0x48, 0x8d, 0x4a, 0x01, 0x48, 0x83, 0xe9, 0x01, 0x48, 0x39, 0xca, 0x74, 0x03, 0xc6, 0x00, 0x00, 0xc3,
    ];
    // control: jne 1f
    let ctl = [
        0x48, 0x8d, 0x4a, 0x01, 0x48, 0x83, 0xe9, 0x01, 0x48, 0x39, 0xca, 0x75, 0x03, 0xc6, 0x00, 0x00, 0xc3,
    ];
    let sd = seed_p(Vec::new(), &[Gpr::Rdx]);
    assert!(accepts_g(&code, &sd));
    assert!(!accepts(&ctl, &sd));
}

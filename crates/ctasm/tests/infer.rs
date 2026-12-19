//! Sanity check (rule 10, not a guarantee): by hand, `CT_SYM=<mangled substring> cargo test -p ctasm --test infer --
//! --ignored` on the 38e02b07 build (CT_BINARY overrides the path): the root's slice argument (rdi, length rsi) secret
//! makes `infer` give `Err` naming pc 0x8773f (the fixture's `jae` on the `bt`-set flag).
use ctasm::elf::read_elf;
use ctasm::infer::infer;
use ctasm::isa::Gpr;
use ctasm::seed::{ArgView, Loc, Seed, ViewLen};

#[test]
#[ignore]
fn fixture_rejects() {
    let path = std::env::var("CT_BINARY")
        .unwrap_or_else(|_| format!("{}/../../target/ct-binary/release/server", env!("CARGO_MANIFEST_DIR")));
    let img = read_elf(&std::fs::read(&path).expect("server binary")).expect("elf");
    let want = std::env::var("CT_SYM").expect("CT_SYM");
    let sym = img.syms.iter().find(|s| String::from_utf8_lossy(&s.name).contains(&want)).expect("symbol").value;
    let seed = Seed {
        pub_bytes: vec![],
        views: vec![ArgView { ptr: Loc::Reg(Gpr::Rdi), len: ViewLen::At(Loc::Reg(Gpr::Rsi), 1), secret: true, writable: false }],
        stack_args: 0,
    };
    let e = infer(&img, sym, &seed, 10_000_000).err().expect("must reject");
    let m = String::from_utf8_lossy(&e).to_string();
    assert!(m.contains("000000000008773f"), "{m}");
}

/// Widening thresholds (NUM-T): the constants of a function's `cmp $K`, and a widened bound pulled to the nearest.
#[test]
fn widen_thresholds() {
    use ctasm::elf::{Image, Seg};
    use ctasm::infer::{cmp_consts, thr_range};
    use ctasm::taint::Range;
    // inc rax; cmp rax, 0x2d; cmp rax, -1; ret
    let code = vec![0x48, 0xff, 0xc0, 0x48, 0x83, 0xf8, 0x2d, 0x48, 0x83, 0xf8, 0xff, 0xc3];
    let img = Image {
        segs: vec![Seg { vaddr: 0x1000, data: code, memsz: 12, r: true, w: false, x: true }],
        syms: vec![], rels: vec![], relro_lo: 0, relro_hi: 0,
    };
    let ts = cmp_consts(&img, 0x1000, 0x100c);
    assert_eq!(ts, vec![-1, 0x2d, 0x2c, 0x2e, 0xffff_ffff_ffff_ffff, 0xffff_ffff_ffff_fffe]);
    let r = |lo, hi| Range { lo, hi, lt: None };
    let max = 0xffff_ffff_ffff_ffffi128;
    assert_eq!(thr_range(&ts, r(0, 10), r(0, max)).hi, 0x2c); // jumps to the threshold above the join
    assert_eq!(thr_range(&ts, r(0, 0x2f), r(0, max)).hi, max - 1); // next
    assert_eq!(thr_range(&ts, r(0, max), r(0, max)).hi, max); // none between: the extreme
    assert_eq!(thr_range(&ts, r(0, 10), r(0, 10)).hi, 10); // unmoved bound stays
    assert_eq!(thr_range(&ts, r(-16, -15), r(-16, max)).hi, -1); // C8: a negative counter's head stops at -1
}

/// NUM-I's closure: one Fourier-Motzkin round adds the combination `check_cert` accepts (`rel_x::comb_x`), and a
/// successor's facts past `got_x`'s 64 give none.
#[test]
fn close_one_round() {
    use ctasm::infer_norm::close_x;
    use ctasm::rel::{Fact, NumRel, Term, Var};
    use ctasm::rel_x::comb_x;
    let t = |v: Var, a: i64| Term { v, a };
    let z = t(Var::L(0), 0);
    let (x, y) = (Var::G(Gpr::Rcx), Var::G(Gpr::Rdx));
    let f1 = Fact { t0: t(x, 1), t1: t(y, -1), t2: z, c: 1 }; // x < y
    let f2 = Fact { t0: t(y, 2), t1: t(Var::L(0), -2), t2: z, c: 0 }; // 2y <= 2 len0
    let c = close_x(&NumRel { facts: vec![f1, f2], cong: vec![] });
    let g = Fact { t0: t(x, 2), t1: t(Var::L(0), -2), t2: z, c: 2 }; // 2x + 2 <= 2 len0
    assert!(c.facts.len() == 3 && c.facts[2] == g);
    assert!(comb_x(f1, f2, g) == Some((2, 1)));
    let f1b = Fact { t2: t(Var::G(Gpr::Rax), 0), ..f1 }; // f1 up to an unused term
    assert!(close_x(&NumRel { facts: vec![f1, f1b], cong: vec![] }).facts.len() == 1);
    let many = NumRel { facts: vec![f1; 65], cong: vec![] };
    assert!(close_x(&many).facts.is_empty());
}

/// NUM-W's R-W5 in infer: a joined window `2^64` or wider is re-normalised to the unsigned range.
#[test]
fn wide_renormalised() {
    use ctasm::infer_norm::wide_x;
    use ctasm::rel::NumRel;
    use ctasm::taint::{AbsState, AbsVal, Kind, Range};
    let v = |lo: i128, hi: i128| AbsVal { sec: 0, kind: Kind::Num, range: Range { lo, hi, lt: None } };
    let mut gpr = vec![v(0, 5); 16];
    gpr[1] = v(-1, 0xffff_ffff_ffff_ffff);
    gpr[2] = v(-1, 0xffff_ffff_ffff_fffe);
    let s = AbsState { gpr, flags: vec![], xmm: vec![], mem: vec![], stk: vec![(8, v(-3, 0xffff_ffff_ffff_ffff))], cmp: None, depth: 0,
        lens: vec![], rel: NumRel { facts: vec![], cong: vec![] } };
    let w = wide_x(s);
    assert!(w.gpr[1].range == Range { lo: 0, hi: 0xffff_ffff_ffff_ffff, lt: None });
    assert!(w.gpr[2].range.lo == -1 && w.gpr[0].range.hi == 5);
    assert!(w.stk[0].1.range.lo == 0);
}

/// A frameless leaf that writes its red zone (`mov %rdi,-0x8(%rsp); ret`) needs the 128-byte red zone below its entry
/// `rsp` (docs/rca/2026-12-17-ctasm-red-zone-depth.md): depth 0 there made the judge reject the store.
#[test]
fn red_zone_leaf_depth() {
    use ctasm::elf::{Image, Seg};
    let img = Image {
        segs: vec![Seg { vaddr: 0x1000, data: vec![0x48, 0x89, 0x7c, 0x24, 0xf8, 0xc3], memsz: 6, r: true, w: false, x: true }],
        syms: vec![],
        rels: vec![],
        relro_lo: 0,
        relro_hi: 0,
    };
    let seed = Seed { pub_bytes: vec![], views: vec![], stack_args: 0 };
    let c = infer(&img, 0x1000, &seed, 100_000).ok().expect("infers");
    assert_eq!(c.depth, 128);
    assert!(ctasm::judge::check_cert(&img, 0x1000, &seed, &c));
}

/// L7-IMM (docs/rca/2026-12-18-ctasm-dangling-empty-prefix.md's class): `cmp $0x40,%rdx; jne` with `rdx` exactly 0
/// makes the fall-through edge dead, so its load through the number `rdx` is never judged.
#[test]
fn imm_compare_kills_edge() {
    use ctasm::elf::{Image, Seg};
    // xor %edx,%edx; cmp $0x40,%rdx; jne +2; mov (%rdx),%al; ret
    let code = vec![0x31, 0xd2, 0x48, 0x83, 0xfa, 0x40, 0x75, 0x02, 0x8a, 0x02, 0xc3];
    let n = code.len() as u64;
    let img = Image { segs: vec![Seg { vaddr: 0x1000, data: code, memsz: n, r: true, w: false, x: true }], syms: vec![], rels: vec![], relro_lo: 0, relro_hi: 0 };
    let seed = Seed { pub_bytes: vec![], views: vec![], stack_args: 0 };
    let c = infer(&img, 0x1000, &seed, 1_000_000).unwrap_or_else(|e| panic!("{}", String::from_utf8_lossy(&e)));
    assert!(ctasm::judge::check_cert(&img, 0x1000, &seed, &c));
}

/// EMPTY (COORD-CT65, non-vacuity): `test %rdx,%rdx; jne` with `rdx` exactly 0 leaves the taken edge's window of `rdx`
/// empty (`[1, 0]`); no compare fact covers a 64-bit `!=`, so only the window's `1 <= 0` makes the edge dead.
#[test]
fn empty_window_kills_edge() {
    use ctasm::elf::{Image, Seg};
    // xor %edx,%edx; test %rdx,%rdx; jne +1; ret; mov (%rdx),%al; ret
    let code = vec![0x31, 0xd2, 0x48, 0x85, 0xd2, 0x75, 0x01, 0xc3, 0x8a, 0x02, 0xc3];
    let n = code.len() as u64;
    let img = Image { segs: vec![Seg { vaddr: 0x1000, data: code, memsz: n, r: true, w: false, x: true }], syms: vec![], rels: vec![], relro_lo: 0, relro_hi: 0 };
    let seed = Seed { pub_bytes: vec![], views: vec![], stack_args: 0 };
    let c = infer(&img, 0x1000, &seed, 1_000_000).unwrap_or_else(|e| panic!("{}", String::from_utf8_lossy(&e)));
    assert!(ctasm::judge::check_cert(&img, 0x1000, &seed, &c));
}

/// WRAP-NE (COORD-CT65, non-vacuity at the rule): over the premises `E <= 0`, `E > -2^64`, `|d| < 2^64` and
/// `d ≡ E (mod 2^64)` (`d = rax - 1`, `E = rcx - rsi - 1`), the exec checker adds `E + 1 <= 0`. No inferred cert reaches
/// the rule yet: infer does not carry `rax ≡ rcx - rsi` from the `sub` to the `cmp $1; jne` entry (report).
#[test]
fn wrap_ne_rule_fires() {
    use ctasm::gdom::{CWit, FWit, LCX, LFX, PremX, Wr, EV, J2};
    use ctasm::rel::Var;
    let (a, i, l) = (EV::Post(Var::G(Gpr::Rax)), EV::Post(Var::G(Gpr::Rcx)), EV::Post(Var::G(Gpr::Rsi)));
    let m: i128 = 1 << 64;
    let lf = |ts: Vec<(EV, i128)>, c: i128| LFX { ts, c };
    let one = |k: u64| FWit { li: vec![(k, 1)], le: vec![], mu: 1 };
    let p = PremX {
        pi: vec![lf(vec![(i, 1), (l, -1)], -1), lf(vec![(i, -1), (l, 1)], 2 - m), lf(vec![(a, 1)], -m), lf(vec![(a, -1)], 2 - m)],
        pe: vec![],
        pc: vec![LCX { ts: vec![(a, 1), (i, -1), (l, 1)], t: 64, r: 0 }],
    };
    let d = Some(lf(vec![(a, 1)], -1));
    let wr = Wr { e: vec![(i, 1), (l, -1)], ec: -1, lo: one(1), dh: one(2), dl: one(3) };
    let w = Some(J2 { t: 64, swap: false, le: one(0), cg: CWit { kc: vec![(0, 1)], ke: vec![] }, wr: Some(wr) });
    let q = ctasm::gdom_check_x::j2_prem_x(p, &d, &w).expect("WRAP-NE accepted");
    assert_eq!(q.pi.len(), 5);
    assert_eq!(q.pi[4].c, 0);
}

/// LENREL2's non-vacuity witness: `rax = len0`; `test; je` makes `rax` a number (`Len(0)` to `Num`, so L6's `compat` case
/// drops it). Its window's `lt` gives `rax <= len0`; only L6's `len_keep` case gives `len0 <= rax`. With both, the
/// `rsi != rax` edge of `cmp %rax,%rsi; je` is dead, and the out-of-bounds store `(%rdi,%rsi)` behind it is unreachable.
#[test]
fn len_to_num_frame() {
    use ctasm::elf::{Image, Seg};
    // mov %rsi,%rax; test %rax,%rax; je ret; cmp %rax,%rsi; je ret; mov %cl,(%rdi,%rsi,1); ret
    let code = vec![0x48, 0x89, 0xf0, 0x48, 0x85, 0xc0, 0x74, 0x08, 0x48, 0x39, 0xc6, 0x74, 0x03, 0x88, 0x0c, 0x37, 0xc3];
    let img = Image {
        segs: vec![Seg { vaddr: 0x1000, data: code, memsz: 17, r: true, w: false, x: true }],
        syms: vec![], rels: vec![], relro_lo: 0, relro_hi: 0,
    };
    let seed = Seed {
        pub_bytes: vec![],
        views: vec![ArgView { ptr: Loc::Reg(Gpr::Rdi), len: ViewLen::At(Loc::Reg(Gpr::Rsi), 1), secret: false, writable: true }],
        stack_args: 0,
    };
    let c = match infer(&img, 0x1000, &seed, 100_000) { Ok(c) => c, Err(e) => panic!("{}", String::from_utf8_lossy(&e)) };
    assert!(!c.g.is_empty()); // the gdom carries it
    assert!(ctasm::judge::check_cert(&img, 0x1000, &seed, &c));
}

/// CMOV-MIN's non-vacuity witness: `rax = min(len0, len1)` by `cmp %rax,%rcx; cmovb %rcx,%rax`. The join drops
/// `rax`'s `lt` (two views), and the compare's own fact bounds it by `rcx <= len1` only; the store into view 0 at
/// `rdi + rax - 1` needs `rax <= len0`, which only the cmov edge's `Post(rax) <= Pre(rax)` gives.
#[test]
fn cmov_min_frame() {
    use ctasm::elf::{Image, Seg};
    // test %rsi,%rsi; je ret; test %rcx,%rcx; je ret; mov %rsi,%rax; cmp %rax,%rcx; cmovb %rcx,%rax;
    // mov %bl,-0x1(%rdi,%rax,1); mov %bl,-0x1(%rdx,%rax,1); ret
    let code = vec![0x48, 0x85, 0xf6, 0x74, 0x17, 0x48, 0x85, 0xc9, 0x74, 0x12, 0x48, 0x89, 0xf0, 0x48, 0x39, 0xc1, 0x48, 0x0f, 0x42,
        0xc1, 0x88, 0x5c, 0x07, 0xff, 0x88, 0x5c, 0x02, 0xff, 0xc3];
    let img = Image {
        segs: vec![Seg { vaddr: 0x1000, data: code, memsz: 29, r: true, w: false, x: true }],
        syms: vec![], rels: vec![], relro_lo: 0, relro_hi: 0,
    };
    let seed = Seed {
        pub_bytes: vec![],
        views: vec![
            ArgView { ptr: Loc::Reg(Gpr::Rdi), len: ViewLen::At(Loc::Reg(Gpr::Rsi), 1), secret: false, writable: true },
            ArgView { ptr: Loc::Reg(Gpr::Rdx), len: ViewLen::At(Loc::Reg(Gpr::Rcx), 1), secret: false, writable: true },
        ],
        stack_args: 0,
    };
    let c = match infer(&img, 0x1000, &seed, 100_000) { Ok(c) => c, Err(e) => panic!("{}", String::from_utf8_lossy(&e)) };
    assert!(!c.g.is_empty()); // the gdom carries it
    assert!(ctasm::judge::check_cert(&img, 0x1000, &seed, &c));
}

/// REP-FRAME's non-vacuity witness (COORD-CT80): `rdx + 16 <= len0` (the `lea`/`jb`/`ja` checks) is spilled to a slot,
/// `rdx` is cleared, and `rep stosq` zeroes the two words below the slot; the store at `r8 + rdx + 15` after the reload
/// needs the slot's fact, which survives only because `kill_keep` spares the slots outside `rep`'s written window.
/// `count` 3 (the control) writes the slot too, and the root is rejected.
fn rep_frame_fixture(count: u8) -> Result<bool, Vec<u8>> {
    use ctasm::elf::{Image, Seg};
    // lea 0x10(%rdx),%rax; cmp %rdx,%rax; jb ret; cmp %rsi,%rax; ja ret; mov %rdi,%r8; push %rdx; sub $0x10,%rsp;
    // xor %edx,%edx; mov %rsp,%rdi; mov $count,%ecx; xor %eax,%eax; rep stosq; add $0x10,%rsp; pop %rdx;
    // mov %al,0xf(%r8,%rdx,1); ret
    let code = vec![0x48, 0x8d, 0x42, 0x10, 0x48, 0x39, 0xd0, 0x72, 0x26, 0x48, 0x39, 0xf0, 0x77, 0x21, 0x49, 0x89, 0xf8, 0x52,
        0x48, 0x83, 0xec, 0x10, 0x31, 0xd2, 0x48, 0x89, 0xe7, 0xb9, count, 0x00, 0x00, 0x00, 0x31, 0xc0, 0xf3, 0x48, 0xab, 0x48,
        0x83, 0xc4, 0x10, 0x5a, 0x41, 0x88, 0x44, 0x10, 0x0f, 0xc3];
    let n = code.len() as u64;
    let img = Image {
        segs: vec![Seg { vaddr: 0x1000, data: code, memsz: n, r: true, w: false, x: true }],
        syms: vec![], rels: vec![], relro_lo: 0, relro_hi: 0,
    };
    let seed = Seed {
        pub_bytes: vec![(Loc::Reg(Gpr::Rsi), 8), (Loc::Reg(Gpr::Rdx), 8)],
        views: vec![ArgView { ptr: Loc::Reg(Gpr::Rdi), len: ViewLen::At(Loc::Reg(Gpr::Rsi), 1), secret: false, writable: true }],
        stack_args: 0,
    };
    infer(&img, 0x1000, &seed, 100_000).map(|c| ctasm::judge::check_cert(&img, 0x1000, &seed, &c))
}

#[test]
fn rep_frame() {
    match rep_frame_fixture(2) { Ok(ok) => assert!(ok), Err(e) => panic!("{}", String::from_utf8_lossy(&e)) }
}

#[test]
fn rep_frame_control() {
    let e = rep_frame_fixture(3).err().expect("the slot is written: rejected");
    assert!(String::from_utf8_lossy(&e).contains("000000000000102a")); // at the store after the reload
}

/// INF-6 (CJ2's target, open_ct_into's encrypt_rk at a98aa): `r13` runs 16, 32, .. by `add $16; cmp $k; jne` across a
/// call to `f`, which saves `r13` and calls `g`, which saves and clobbers it. The load `(r14,r13)` of 16 bytes from a
/// view of `rsi >= 160` bytes needs `r13 <= 144` at the head: the congruence `r13 ≡ 0 (mod 16)` must survive both
/// callees' push and pop (on the slots meanwhile: `cong_link`, the slot join), `g`'s widening of its caller's
/// caller's spill needs the loop's `cmp` constant, and `f`'s `pop` must narrow `r13`'s NUM window to the facts' 144
/// (CONG3's `uns_narrows`). With `k = 160` j2 turns `r13 + 16 <= 160`, `!= 160` into `<= 144`; with `k = 168` (control)
/// the loop never exits there.
fn cj2_fixture(k: u8) -> Result<bool, Vec<u8>> {
    use ctasm::elf::{Image, Seg, Sym};
    let sym = |n: &[u8], value, size| Sym { name: n.to_vec(), value, size, global: true, default_vis: true };
    let code = vec![
        0x48, 0x81, 0xfe, 0xa0, 0x00, 0x00, 0x00, // cmp $0xa0,%rsi
        0x72, 0x2a, // jb ret
        0x41, 0x55, 0x41, 0x56, // push %r13; push %r14
        0x49, 0x89, 0xfe, // mov %rdi,%r14
        0x41, 0xbd, 0x10, 0x00, 0x00, 0x00, // mov $0x10,%r13d
        0x90, // 1016: nop (the loop head, as encrypt_rk's a96d0)
        0xe8, 0x18, 0x00, 0x00, 0x00, // 1017: call f
        0xf3, 0x43, 0x0f, 0x6f, 0x04, 0x2e, // 101c: movdqu (%r14,%r13,1),%xmm0
        0x49, 0x83, 0xc5, 0x10, // add $0x10,%r13
        0x49, 0x81, 0xfd, k, 0x00, 0x00, 0x00, // cmp $k,%r13
        0x75, 0xe7, // jne 1016
        0x41, 0x5e, 0x41, 0x5d, 0xc3, // pop %r14; pop %r13; ret
        0x41, 0x55, 0xe8, 0x03, 0x00, 0x00, 0x00, 0x41, 0x5d, 0xc3, // f: push %r13; call g; pop %r13; ret
        0x41, 0x55, 0x41, 0xbd, 0x05, 0x00, 0x00, 0x00, 0x41, 0x5d, 0xc3, // g: push %r13; mov $5,%r13d; pop %r13; ret
    ];
    let n = code.len() as u64;
    let img = Image {
        segs: vec![Seg { vaddr: 0x1000, data: code, memsz: n, r: true, w: false, x: true }],
        syms: vec![sym(b"r", 0x1000, 0x34), sym(b"f", 0x1034, 10), sym(b"g", 0x103e, 11)], rels: vec![], relro_lo: 0, relro_hi: 0,
    };
    let seed = Seed {
        pub_bytes: vec![(Loc::Reg(Gpr::Rsi), 8)],
        views: vec![ArgView { ptr: Loc::Reg(Gpr::Rdi), len: ViewLen::At(Loc::Reg(Gpr::Rsi), 1), secret: false, writable: false }],
        stack_args: 0,
    };
    infer(&img, 0x1000, &seed, 10_000_000).map(|c| ctasm::judge::check_cert(&img, 0x1000, &seed, &c))
}

#[test]
fn cj2_loop() {
    match cj2_fixture(0xa0) { Ok(ok) => assert!(ok), Err(e) => panic!("{}", String::from_utf8_lossy(&e)) }
}

#[test]
fn cj2_loop_control() {
    let e = cj2_fixture(0xa8).err().expect("no exit at 168: rejected");
    assert!(String::from_utf8_lossy(&e).contains("000000000000101c")); // at the load
}

/// WRAP-NE at cert level (COORD-CT68), der_shape_into's strength-reduced loop exit: `1 <= i <= 256`, `i <= L + 1`
/// (`L` the view's length register), `rax = -L + i` by `neg` and `add` (mod 2^64 only: `-L` is no window) and
/// `cmp $k,%rax; je`. With `k = 1`, `i - L - 1 <= 0`, `(i - L - 1) mod 2^64 != 0` and WRAP-NE give `i <= L`, so the store
/// `-1(%rdi,%rcx)` is in the view; with `k = 2` (WRAP-NE's control) nothing bounds `i` by `L`. With `not` for `neg`
/// (the `neg` congruence's control, `rel_alu::aff`) `rax` has no congruence.
fn wrap_img(k: u8, neg: bool) -> ctasm::elf::Image {
    use ctasm::elf::{Image, Seg};
    let code = vec![
        0x0f, 0xb6, 0xca, // movzbl %dl,%ecx
        0x48, 0xff, 0xc1, // inc %rcx
        0x48, 0x8d, 0x56, 0x01, // lea 0x1(%rsi),%rdx
        0x48, 0x39, 0xd1, // cmp %rdx,%rcx
        0x77, 0x13, // ja ret
        0x48, 0x89, 0xf0, // mov %rsi,%rax
        0x48, 0xf7, if neg { 0xd8 } else { 0xd0 }, // neg %rax (not %rax)
        0x48, 0x01, 0xc8, // add %rcx,%rax
        0x48, 0x83, 0xf8, k, // cmp $k,%rax
        0x74, 0x04, // je ret
        0x88, 0x44, 0x0f, 0xff, // mov %al,-0x1(%rdi,%rcx,1)
        0xc3, // ret
    ];
    let n = code.len() as u64;
    Image { segs: vec![Seg { vaddr: 0x1000, data: code, memsz: n, r: true, w: false, x: true }], syms: vec![], rels: vec![], relro_lo: 0, relro_hi: 0 }
}

fn wrap_seed() -> Seed {
    Seed {
        pub_bytes: vec![(Loc::Reg(Gpr::Rdx), 8)],
        views: vec![ArgView { ptr: Loc::Reg(Gpr::Rdi), len: ViewLen::At(Loc::Reg(Gpr::Rsi), 1), secret: false, writable: true }],
        stack_args: 0,
    }
}

#[test]
fn wrap_ne_cert() {
    let (img, seed) = (wrap_img(1, true), wrap_seed());
    let mut c = infer(&img, 0x1000, &seed, 10_000_000).unwrap_or_else(|e| panic!("{}", String::from_utf8_lossy(&e)));
    assert!(ctasm::judge::check_cert(&img, 0x1000, &seed, &c));
    assert!(infer(&wrap_img(2, true), 0x1000, &seed, 10_000_000).is_err(), "control: no WRAP-NE, no bound");
    assert!(infer(&wrap_img(1, false), 0x1000, &seed, 10_000_000).is_err(), "control: `not` has no congruence");
    // the cert holds through WRAP-NE only: without its `Wr` witnesses `check_cert` rejects it
    let mut n = 0;
    for e in c.g.iter_mut() {
        for w in e.wit.iter_mut() {
            if let ctasm::gdom::EdgeWit::To { j2: Some(x), .. } = w {
                if x.wr.is_some() { x.wr = None; n += 1; }
            }
        }
    }
    assert!(n >= 1);
    assert!(!ctasm::judge::check_cert(&img, 0x1000, &seed, &c));
}

/// INF-5's pass-through (infer_gprune::prune) runs to a fixpoint (RCA 2026-12-19-ctasm-prune-pass-closure): an entry
/// fact that does not pass makes its variables live, so a fact sharing one must not pass either. Here `r8 <= s` names
/// the live `r8` (another premise bounds `r8'`), so `s <= rdx` must reach the projection too; one round let it pass,
/// and rsa_arith_ok's `r8 <= s <= rdx = 0` never met `r8' >= 1` on a `r8 != 0` edge.
#[test]
fn prune_pass_closed() {
    use ctasm::gdom::{LCX, LFX, PremX, EV};
    use ctasm::rel::{NumRel, Var};
    use ctasm::taint::{AbsState, AbsVal, Kind, Range};
    let (r8, s, rdx) = (Var::G(Gpr::R8), Var::S(-8), Var::G(Gpr::Rdx));
    let f = |ts: Vec<(EV, i128)>, c: i128| LFX { ts, c };
    let pi = vec![
        f(vec![(EV::Pre(r8), 1), (EV::Pre(s), -1)], 0),   // entry fact: r8 <= s
        f(vec![(EV::Pre(s), 1), (EV::Pre(rdx), -1)], 0),  // entry fact: s <= rdx
        f(vec![(EV::Post(r8), -1)], 1),                   // the edge: r8' >= 1
    ];
    let pe = vec![
        f(vec![(EV::Post(r8), 1), (EV::Pre(r8), -1)], 0),
        f(vec![(EV::Post(s), 1), (EV::Pre(s), -1)], 0),
        f(vec![(EV::Post(rdx), 1), (EV::Pre(rdx), -1)], 0),
    ];
    let p = PremX { pi, pe, pc: Vec::<LCX>::new() };
    let v = AbsVal { sec: 0, kind: Kind::Num, range: Range { lo: 0, hi: 5, lt: None } };
    let st = AbsState { gpr: vec![v; 16], flags: vec![], xmm: vec![], mem: vec![], stk: vec![], cmp: None, depth: 0, lens: vec![],
        rel: NumRel { facts: vec![], cong: vec![] } };
    let (skip, _, pass) = ctasm::infer_gprune::prune(&p, &st, &st, 3, 3, &None, 2);
    assert!(!pass[0] && !pass[1], "a fact sharing a variable with a non-passing fact passed");
    assert!(!skip[0] && !skip[1]);
}

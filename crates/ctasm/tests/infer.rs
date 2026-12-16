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
/// successor's facts past `got_x`'s 128 give none; a one-term fact its register's window implies is not kept (NUM-A).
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
    let top = || ctasm::taint::AbsVal { sec: 0xff, kind: ctasm::taint::Kind::Num, range: ctasm::taint::Range { lo: 0, hi: 0xffff_ffff_ffff_ffff, lt: None } };
    let mut g: Vec<_> = (0..16).map(|_| top()).collect();
    let e = NumRel { facts: vec![], cong: vec![] };
    let c = close_x(&NumRel { facts: vec![f1, f2], cong: vec![] }, &e, &g);
    let g = Fact { t0: t(x, 2), t1: t(Var::L(0), -2), t2: z, c: 2 }; // 2x + 2 <= 2 len0
    assert!(c.facts.len() == 3 && c.facts[2] == g);
    assert!(comb_x(f1, f2, g) == Some((2, 1)));
    let f1b = Fact { t2: t(Var::G(Gpr::Rax), 0), ..f1 }; // f1 up to an unused term
    assert!(close_x(&NumRel { facts: vec![f1, f1b], cong: vec![] }, &e, &g).facts.len() == 1);
    let many = NumRel { facts: vec![f1; 129], cong: vec![] };
    assert!(close_x(&many, &e, &g).facts.is_empty());
    let u = Fact { t0: t(x, 1), t1: z, t2: z, c: -7 }; // rcx <= 7
    g[1].range = ctasm::taint::Range { lo: 0, hi: 7, lt: None };
    assert!(close_x(&NumRel { facts: vec![u], cong: vec![] }, &e, &g).facts.is_empty());
    g[1].range = ctasm::taint::Range { lo: 0, hi: 8, lt: None };
    assert!(close_x(&NumRel { facts: vec![u], cong: vec![] }, &e, &g).facts.len() == 1);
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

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
    assert_eq!(ts, vec![0x2d, 0x2c, 0x2e, 0xffff_ffff_ffff_ffff, 0xffff_ffff_ffff_fffe]);
    let r = |lo, hi| Range { lo, hi, lt: None };
    let max = 0xffff_ffff_ffff_ffffi128;
    assert_eq!(thr_range(&ts, r(0, 10), r(0, max)).hi, 0x2c); // jumps to the threshold above the join
    assert_eq!(thr_range(&ts, r(0, 0x2f), r(0, max)).hi, max - 1); // next
    assert_eq!(thr_range(&ts, r(0, max), r(0, max)).hi, max); // none between: the extreme
    assert_eq!(thr_range(&ts, r(0, 10), r(0, 10)).hi, 10); // unmoved bound stays
}

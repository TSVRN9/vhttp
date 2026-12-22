//! Whole rows of small functions (tests/data/rows.rs) under `tv`: the code rustc makes is accepted from the checker's own entry, and changes
//! of it that mean something else are refused.
use ctmir::eval_tab::{t_inst_body, tabs, Tabs};
use ctmir::json::parse;
use ctmir::mir::*;
use ctmir::policy::{parse_manifests, Policy};
use ctmir::schema::decode;
use x86::mem::MemTab;
use x86::tv_cut::Cut;
use x86::tv_entry::entry_of;
use x86::tv_mir::sym_entry;
use x86::tv_mt::Mx;
use x86::tv_run::{no_gh, Cx, Sig};
use x86::tv_seg::segment;
use x86::tv_sym::*;
use x86::tv_term::*;

/// No byte routine is at these addresses.
static NOMEM: MemTab = MemTab { memcpy: u64::MAX, memmove: u64::MAX, memset: u64::MAX, bcmp: u64::MAX };

const SYM: u64 = 0x1000;

struct In { m: MirCrate, tb: Tabs, pol: Policy }

fn load() -> In {
    let m = decode(parse(include_bytes!("data/rows.json")).expect("parse")).expect("decode");
    let tb = tabs(&m).expect("tabs");
    let pol = parse_manifests(&vec![b"".to_vec()]).ok().expect("policy");
    In { m, tb, pol }
}

fn inst(x: &In, name: &str) -> usize { x.m.insts.iter().position(|y| y.name == format!("rows::{name}").as_bytes()).expect("no such function") }

/// The head of the function `name` at `sym`, which needs `stk` bytes of stack: its entry cut and what it returns.
fn sig(x: &In, name: &str, sym: u64, stk: u64) -> Sig {
    let i = inst(x, name);
    let en = entry_of(&x.m, &x.tb, i).expect("signature");
    let mut a = en.a;
    let f = sym_entry(&x.m, &x.tb, i, &a, en.args, en.sls).expect("entry frame");
    let g = (0..16).map(|k| intern(&mut a, Node::Var(if k == 4 { 3 } else { 4 + k }))).collect();
    let m = MS { g, fl: SFl { cf: None, zf: None, sf: None, of: None, lt: None }, stk: vec![], pc: sym, log: vec![], x: vec![] };
    let c = Cut { a, m, f, bb: 0, facts: en.facts, src: vec![], fl: (0..20).map(|k| k < 4).collect() };
    Sig { inst: i, sym, stk, cuts: vec![c], rk: en.rk, ends: en.ends, gs: en.gs }
}

/// Whether the function `name` is accepted as `code`, from the entry `entry_of` gives.
fn ok(x: &In, name: &str, code: &[u8]) -> bool { ok_with(x, name, code, vec![]) }

/// The same when it may call the rows `sigs`.
fn ok_with(x: &In, name: &str, code: &[u8], sigs: Vec<Sig>) -> bool { ok_in(x, name, code, sigs, &NOMEM, vec![]) }

/// The same with the byte routines at `mt` and the words `roms` of the image.
fn ok_in(x: &In, name: &str, code: &[u8], sigs: Vec<Sig>, mt: &MemTab, roms: Vec<Rg>) -> bool {
    let mut g = sig(x, name, SYM, 64);
    g.gs.extend(roms);
    let i = g.inst;
    let mut code = code.to_vec();
    code.extend([0xcc; 15]);
    let (stops, rows, pbs) = (vec![0], sigs.iter().map(|s| s.inst).collect(), vec![]);
    let mx = Mx { m: &x.m, tb: &x.tb, pol: &x.pol, rows: &rows };
    let b = t_inst_body(&x.m, &x.tb, i).expect("body");
    let cx = Cx { code, sym: SYM, stk: 64, rk: &g.rk, en: &g.ends, gs: g.gs, x: &mx, bi: i, b, stops: &stops, sigs: &sigs, pbs: &pbs, mt, gh: no_gh() };
    segment(&cx, &g.cuts, 0).is_some()
}

const PUT: [u8; 10] = [0x48, 0x8b, 0x07, 0x48, 0x89, 0x37, 0xff, 0x47, 0x08, 0xc3];
const TWO: [u8; 14] = [0x48, 0x8b, 0x07, 0x48, 0x89, 0x06, 0x48, 0x85, 0xc0, 0x0f, 0x94, 0x47, 0x0c, 0xc3];
const SWAP: [u8; 15] = [0x48, 0x8b, 0x07, 0x48, 0x8b, 0x4f, 0x08, 0x48, 0x89, 0x0f, 0x48, 0x89, 0x47, 0x08, 0xc3];
const COND: [u8; 13] = [0x3b, 0x77, 0x08, 0x76, 0x07, 0x89, 0x77, 0x08, 0xc6, 0x47, 0x0c, 0x01, 0xc3];
const ADDS: [u8; 11] = [0x48, 0x8b, 0x07, 0x48, 0x01, 0x06, 0x0f, 0x94, 0x47, 0x0c, 0xc3];
const SET: [u8; 10] = [0x48, 0x83, 0xfe, 0x10, 0x73, 0x03, 0x88, 0x14, 0x37, 0xc3];

/// The changes of one bit of `code` that are accepted, as (byte, bit).
fn passed(x: &In, name: &str, code: &[u8]) -> Vec<(usize, u32)> { passed_with(x, name, code, &|| vec![]) }

fn passed_with(x: &In, name: &str, code: &[u8], sigs: &dyn Fn() -> Vec<Sig>) -> Vec<(usize, u32)> {
    (0..code.len()).flat_map(|k| (0..8).map(move |b| (k, b))).filter(|&(k, b)| {
        let mut c = code.to_vec();
        c[k] ^= 1 << b;
        ok_with(x, name, &c, sigs())
    }).collect()
}

/// `&mut` parameters: their fields written, reborrowed, exchanged, and written on one side of a branch only. The changes accepted mean the
/// same: REX.X without an index, the unused reg field of SETE, and in `cond` a jump to `or al, 1; ret` in a function without a result.
#[test]
fn mut_parameters() {
    let x = load();
    let rows: [(&str, &[u8], &[(usize, u32)]); 5] = [
        ("put", &PUT, &[(0, 1), (3, 1)]),
        ("two", &TWO, &[(0, 1), (3, 1), (6, 1), (10, 1), (11, 3), (11, 4), (11, 5)]),
        ("swap", &SWAP, &[(0, 1), (3, 1), (7, 1), (10, 1)]),
        ("cond", &COND, &[(4, 1)]),
        ("adds", &ADDS, &[(0, 1), (3, 1), (8, 3), (8, 4), (8, 5)]),
    ];
    for (name, code, same) in rows {
        assert!(ok(&x, name, code), "{name} refused");
        assert_eq!(passed(&x, name, code), same, "{name}: changes accepted");
    }
}

// rustc's `call *f@GOTPCREL(%rip)` is here a CALL to CALLEE and a NOP, of the same length.
const CALLEE: u64 = 0x2000;
const VIA: [u8; 15] = [0x53, 0x48, 0x89, 0xfb, 0xe8, 0xf7, 0x0f, 0, 0, 0x90, 0x48, 0x33, 0x03, 0x5b, 0xc3];
const LOCAL: [u8; 40] = [0x48, 0x83, 0xec, 0x18, 0x48, 0x89, 0x7c, 0x24, 0x08, 0x48, 0x89, 0x74, 0x24, 0x10, 0x48, 0x8d, 0x7c, 0x24, 0x08, 0xe8, 0xe8, 0x0f, 0, 0, 0x90,
    0x48, 0x8b, 0x44, 0x24, 0x08, 0x48, 0x2b, 0x44, 0x24, 0x10, 0x48, 0x83, 0xc4, 0x18, 0xc3];
const BOTH: [u8; 34] = [0x53, 0x48, 0x83, 0xec, 0x10, 0x48, 0x89, 0xfb, 0x48, 0x8d, 0x74, 0x24, 0x08, 0xe8, 0xee, 0x0f, 0, 0, 0x90, 0x0f, 0xb6, 0x43, 0x0c,
    0x48, 0x33, 0x44, 0x24, 0x08, 0x48, 0x83, 0xc4, 0x10, 0x5b, 0xc3];
const BOTH2: [u8; 39] = [0x53, 0x48, 0x83, 0xec, 0x10, 0x48, 0x89, 0xfb, 0x48, 0x89, 0x74, 0x24, 0x08, 0x48, 0x8d, 0x74, 0x24, 0x08, 0xe8, 0xe9, 0x0f, 0, 0, 0x90,
    0x0f, 0xb6, 0x43, 0x0c, 0x48, 0x33, 0x44, 0x24, 0x08, 0x48, 0x83, 0xc4, 0x10, 0x5b, 0xc3];

/// Calls of rows with `&mut` parameters: a caller that passes its own on (`via`), one that passes a local on its stack (`local`), one that
/// does both (`both2`). What the callee left is what the caller's MIR reads. Without the callee's row, or with another row at that address,
/// the caller is refused. The changes accepted mean the same:
/// REX bits and SIB scales nothing uses, MOVSX of a `bool` (25, 3), ADC after an XOR (35, 4).
#[test]
fn mut_calls() {
    let x = load();
    let calls: [(&str, &[u8], &str, &[(usize, u32)]); 3] = [
        ("via", &VIA, "put", &[(1, 1), (10, 1)]),
        ("local", &LOCAL, "swap", &[(0, 1), (0, 2), (7, 6), (7, 7), (12, 6), (12, 7), (17, 6), (17, 7), (28, 6), (28, 7), (33, 6), (33, 7), (35, 1), (35, 2)]),
        ("both2", &BOTH2, "adds", &[(1, 1), (1, 2), (5, 1), (11, 6), (11, 7), (16, 6), (16, 7), (25, 3), (31, 6), (31, 7), (33, 1), (33, 2), (35, 4)]),
    ];
    for (name, code, callee, same) in calls {
        let row = || vec![sig(&x, callee, CALLEE, 0)];
        assert!(ok_with(&x, name, code, row()), "{name} refused");
        assert!(!ok(&x, name, code), "{name} accepted without its callee's row");
        for other in ["put", "swap", "two", "cond", "adds"] {
            assert!(other == callee || !ok_with(&x, name, code, vec![sig(&x, other, CALLEE, 0)]), "{name} accepted with {other} for {callee}");
        }
        assert!(!ok_with(&x, name, code, vec![sig(&x, callee, CALLEE, 64)]), "{name}: too little stack for {callee}");
        assert_eq!(passed_with(&x, name, code, &row), same, "{name}: changes accepted");
    }
}

/// Refused though right: `two` overwrites `*q` unread, so rustc leaves out the caller's store of it, and `two` is entered with another value
/// than MIR gives it.
#[test]
fn unread_pointee() {
    let x = load();
    assert!(!ok_with(&x, "both", &BOTH, vec![sig(&x, "two", CALLEE, 0)]));
}

/// Refused though right: a store at an index the facts only bound.
#[test]
fn symbolic_index() {
    let x = load();
    assert!(!ok(&x, "set", &SET));
    assert_eq!(passed(&x, "set", &SET), &[]);
}

/// `code` with a CALL of `to` and a NOP for the `call *f@GOTPCREL(%rip)` at `at`.
fn direct(code: &[u8], at: usize, to: u64) -> Vec<u8> {
    let mut c = code.to_vec();
    let d = (to as i64 - (SYM as i64 + at as i64 + 5)) as i32;
    c[at] = 0xe8;
    c[at + 1..at + 5].copy_from_slice(&d.to_le_bytes());
    c[at + 5] = 0x90;
    c
}

/// `code` with the slot of the call at `at` at image offset `SLOT`.
fn slotted(code: &[u8], at: usize) -> Vec<u8> {
    let mut c = code.to_vec();
    c[at + 2..at + 6].copy_from_slice(&((SLOT - (SYM + at as u64 + 6)) as i32).to_le_bytes());
    c
}

const SLOT: u64 = 0x3000;
const CPY: MemTab = MemTab { memcpy: CALLEE, memmove: CALLEE, memset: 0x2100, bcmp: 0x2200 };
const COPY: [u8; 92] = [0x41, 0x57, 0x41, 0x56, 0x53, 0x48, 0x89, 0xf3, 0x49, 0x89, 0xfe, 0x48, 0x8b, 0x06, 0x48, 0x89, 0x07, 0x8b, 0x86, 0xa8, 0, 0, 0,
    0x89, 0x87, 0xa8, 0, 0, 0, 0x0f, 0xb6, 0x86, 0xac, 0, 0, 0, 0x88, 0x87, 0xac, 0, 0, 0, 0x4c, 0x8b, 0x7e, 0x08, 0x4c, 0x89, 0x7f, 0x08,
    0x48, 0x83, 0xc6, 0x10, 0x48, 0x83, 0xc7, 0x10, 0xba, 0x90, 0, 0, 0, 0xff, 0x15, 0, 0, 0, 0, 0x48, 0x8b, 0x83, 0xa0, 0, 0, 0,
    0x49, 0x89, 0x86, 0xa0, 0, 0, 0, 0x4c, 0x89, 0xf8, 0x5b, 0x41, 0x5e, 0x41, 0x5f, 0xc3];
const ZERO: [u8; 18] = [0x50, 0xba, 0x40, 0x01, 0, 0, 0x31, 0xf6, 0xff, 0x15, 0, 0, 0, 0, 0x31, 0xc0, 0x59, 0xc3];
const COPY_A: [u8; 21] = [0x53, 0x48, 0x89, 0xfb, 0xba, 0x40, 0x01, 0, 0, 0xff, 0x15, 0, 0, 0, 0, 0x48, 0x8b, 0x43, 0x18, 0x5b, 0xc3];

/// `memcpy` and `memset`, which MIR has no call of: a copy between two references with the fields around it moved by the function itself, a
/// fill, a whole array; by a direct CALL and through a slot of the image. The changes accepted mean the same: unused REX bits, another register pushed for alignment, the
/// other encoding of XOR; in `copy` two bytes loaded of which the lowest is stored (30, 0), padding written too (36, 0) and up to 8 bytes more, which are the field `f` that the function writes again (59);
/// in `copy_a` the element read from the source, which is the one just copied (3, 3).
#[test]
fn byte_routines() {
    let x = load();
    let slot = |to: u64| vec![Rg { arg: 0, p: 16, len: RLen::Rom { at: SLOT, v: to, rel: true, al: false }, w: 8, x: false }];
    let rows: [(&str, &[u8], usize, u64, &[(usize, u32)]); 3] =
        [("copy", &COPY, 0x3f, CPY.memcpy, &[(0, 1), (0, 2), (2, 1), (2, 2), (5, 1), (8, 1), (11, 1), (14, 1), (30, 0), (36, 0), (42, 1), (46, 1), (50, 1), (50, 2), (54, 1), (54, 2),
            (59, 0), (59, 1), (59, 2), (59, 3), (69, 1), (76, 1), (83, 1), (87, 1), (87, 2), (89, 1), (89, 2)]), ("zero", &ZERO, 8, CPY.memset, &[(0, 0), (0, 1), (0, 2), (6, 1), (14, 1)]), ("copy_a", &COPY_A, 9, CPY.memcpy, &[(1, 1), (3, 3), (15, 1)])];
    for (name, code, at, to, same) in rows {
        let c = direct(code, at, to);
        assert!(ok_in(&x, name, &c, vec![], &CPY, vec![]), "{name} refused");
        assert!(!ok(&x, name, &c), "{name} accepted without the routine");
        let other = if to == CPY.memset { CPY.memcpy } else { CPY.memset };
        assert!(!ok_in(&x, name, &direct(code, at, other), vec![], &CPY, vec![]), "{name} accepted with the other routine");
        assert!(!ok_in(&x, name, &direct(code, at, CPY.bcmp), vec![], &CPY, vec![]), "{name} accepted with bcmp");
        let v = slotted(code, at);
        assert!(ok_in(&x, name, &v, vec![], &CPY, slot(to)), "{name} refused through a slot");
        assert!(!ok_in(&x, name, &v, vec![], &CPY, slot(other)), "{name} accepted with the other routine in the slot");
        assert!(!ok_in(&x, name, &v, vec![], &CPY, vec![]), "{name} accepted with an unknown slot");
        let got: Vec<(usize, u32)> = (0..c.len()).flat_map(|k| (0..8).map(move |b| (k, b))).filter(|&(k, b)| {
            let mut d = c.clone();
            d[k] ^= 1 << b;
            ok_in(&x, name, &d, vec![], &CPY, vec![])
        }).collect();
        assert_eq!(got, same, "{name}: changes accepted");
    }
}

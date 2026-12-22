//! Whole rows of small functions (tests/data/rows.rs) under `tv`: the code rustc makes is accepted from the checker's own entry, and changes
//! of it that mean something else are refused.
use ctmir::eval_tab::{t_inst_body, tabs, Tabs};
use ctmir::json::parse;
use ctmir::mir::*;
use ctmir::policy::{parse_manifests, Policy};
use ctmir::schema::decode;
use x86::tv_cut::Cut;
use x86::tv_entry::entry_of;
use x86::tv_mir::sym_entry;
use x86::tv_mt::Mx;
use x86::tv_run::{no_gh, Cx};
use x86::tv_seg::segment;
use x86::tv_sym::*;
use x86::tv_term::*;

const SYM: u64 = 0x1000;

struct In { m: MirCrate, tb: Tabs, pol: Policy }

fn load() -> In {
    let m = decode(parse(include_bytes!("data/rows.json")).expect("parse")).expect("decode");
    let tb = tabs(&m).expect("tabs");
    let pol = parse_manifests(&vec![b"".to_vec()]).ok().expect("policy");
    In { m, tb, pol }
}

/// Whether the function `name` is accepted as `code`, from the entry `entry_of` gives.
fn ok(x: &In, name: &str, code: &[u8]) -> bool {
    let i = x.m.insts.iter().position(|y| y.name == format!("rows::{name}").as_bytes()).expect("no such function");
    let en = entry_of(&x.m, &x.tb, i).expect("signature");
    let mut a = en.a;
    let f = sym_entry(&x.m, &x.tb, i, &a, en.args, en.sls).expect("entry frame");
    let g = (0..16).map(|k| intern(&mut a, Node::Var(if k == 4 { 3 } else { 4 + k }))).collect();
    let m = MS { g, fl: SFl { cf: None, zf: None, sf: None, of: None, lt: None }, stk: vec![], pc: SYM, log: vec![], x: vec![] };
    let c = Cut { a, m, f, bb: 0, facts: en.facts, src: vec![], fl: (0..20).map(|k| k < 4).collect() };
    let mut code = code.to_vec();
    code.extend([0xcc; 15]);
    let (stops, rows, sigs, pbs) = (vec![0], vec![], vec![], vec![]);
    let mx = Mx { m: &x.m, tb: &x.tb, pol: &x.pol, rows: &rows };
    let b = t_inst_body(&x.m, &x.tb, i).expect("body");
    let cx = Cx { code, sym: SYM, stk: 64, rk: &en.rk, en: &en.ends, gs: en.gs, x: &mx, bi: i, b, stops: &stops, sigs: &sigs, pbs: &pbs, gh: no_gh() };
    segment(&cx, &vec![c], 0).is_some()
}

const PUT: [u8; 10] = [0x48, 0x8b, 0x07, 0x48, 0x89, 0x37, 0xff, 0x47, 0x08, 0xc3];
const TWO: [u8; 14] = [0x48, 0x8b, 0x07, 0x48, 0x89, 0x06, 0x48, 0x85, 0xc0, 0x0f, 0x94, 0x47, 0x0c, 0xc3];
const SWAP: [u8; 15] = [0x48, 0x8b, 0x07, 0x48, 0x8b, 0x4f, 0x08, 0x48, 0x89, 0x0f, 0x48, 0x89, 0x47, 0x08, 0xc3];
const COND: [u8; 13] = [0x3b, 0x77, 0x08, 0x76, 0x07, 0x89, 0x77, 0x08, 0xc6, 0x47, 0x0c, 0x01, 0xc3];
const SET: [u8; 10] = [0x48, 0x83, 0xfe, 0x10, 0x73, 0x03, 0x88, 0x14, 0x37, 0xc3];

/// The changes of one bit of `code` that are accepted, as (byte, bit).
fn passed(x: &In, name: &str, code: &[u8]) -> Vec<(usize, u32)> {
    (0..code.len()).flat_map(|k| (0..8).map(move |b| (k, b))).filter(|&(k, b)| {
        let mut c = code.to_vec();
        c[k] ^= 1 << b;
        ok(x, name, &c)
    }).collect()
}

/// `&mut` parameters: their fields written, reborrowed, exchanged, and written on one side of a branch only. The changes accepted mean the
/// same: REX.X without an index, the unused reg field of SETE, and in `cond` a jump to `or al, 1; ret` in a function without a result.
#[test]
fn mut_parameters() {
    let x = load();
    let rows: [(&str, &[u8], &[(usize, u32)]); 4] = [
        ("put", &PUT, &[(0, 1), (3, 1)]),
        ("two", &TWO, &[(0, 1), (3, 1), (6, 1), (10, 1), (11, 3), (11, 4), (11, 5)]),
        ("swap", &SWAP, &[(0, 1), (3, 1), (7, 1), (10, 1)]),
        ("cond", &COND, &[(4, 1)]),
    ];
    for (name, code, same) in rows {
        assert!(ok(&x, name, code), "{name} refused");
        assert_eq!(passed(&x, name, code), same, "{name}: changes accepted");
    }
}

/// Refused though right: a store at an index the facts only bound.
#[test]
fn symbolic_index() {
    let x = load();
    assert!(!ok(&x, "set", &SET));
    assert_eq!(passed(&x, "set", &SET), &[]);
}

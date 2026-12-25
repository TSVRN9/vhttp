//! The checks of a call of a leaf (docs/x86/calls.md §2.5) on a call written by hand. That what they accept is right is proved; that they accept a call at all is not, and is tested here.
//!
//! The function: `push rbx; mov edi, 24; mov esi, 8; call __rust_alloc`. Its MIR block writes the result to a local of eight bytes and goes to block 2.
use vstd::prelude::Ghost;
use x86::ef_act::Fun;
use x86::ef_arrive::joins_x;
use x86::ef_callee::SV;
use x86::ef_cut::Stop;
use x86::ef_dest_x::{dest_x, lands_x};
use x86::ef_left_x::comes_back_x;
use x86::ef_routine_x::{rou_x, Rou};
use x86::ef_seg_leaf::{leaf_x, Back};
use x86::ef_toleaf::LCall;
use x86::ef_state::{Ob, SFr, SPl, SSt, LK};
use x86::ef_val::{Ck, CK, PK};
use x86::tv_glue::Gl;
use x86::tv_sym::*;
use x86::tv_term::*;

const K: u64 = 16;
const BACK: u64 = 0x2010;

fn var(a: &mut Arena, k: usize) -> usize { intern(a, Node::Var(k)) }
fn add(a: &mut Arena, x: usize, c: u64) -> usize { let c = konst(a, c); intern(a, Node::Bin(Op::Add, x, c)) }
fn fun() -> Fun { Fun { inst: 0, g: Gl { code: vec![], sym: 0x2000, stk: 64, up: 0, gs: vec![], stops: vec![] }, hs: vec![], need: 128, rec: 0, area: None, sees: false, never: false, still: false, keeps: false, raws: vec![], res: vec![] } }
fn mir(bb: usize, cs: Vec<Ck>) -> SSt {
    SSt { frs: vec![SFr { inst: 0, bb, locs: vec![LK::Priv(0)], out: true, dest: None, next: None }], obs: vec![Ob { cs, live: true, al: 8, pos: 0 }], log: vec![], mark: (1, 1), hint: vec![] }
}
fn mac(g: Vec<usize>, stk: Vec<Slot>, pc: u64) -> MS { MS { g, fl: SFl { cf: None, zf: None, sf: None, of: None, lt: None }, stk, pc, log: vec![], x: vec![], hs: vec![] } }

/// Where the machine is at the routine's first instruction and MIR at the call.
fn enter() -> Stop {
    let mut a = Arena { ns: vec![] };
    let mut g: Vec<usize> = (0..16).map(|r| var(&mut a, V_GPR + r)).collect();
    let (sp, rbx) = (var(&mut a, V_RSP), g[3]);
    let base = var(&mut a, V_BASE);
    g[4] = add(&mut a, sp, K.wrapping_neg());
    g[7] = konst(&mut a, 24);
    g[6] = konst(&mut a, 8);
    let ret = add(&mut a, base, BACK);
    Stop { f: 0, a, facts: vec![], m: mac(g, vec![Slot { off: 8, n: 8, t: rbx }, Slot { off: K, n: 8, t: ret }], 0x1000), st: mir(1, vec![Ck { n: 8, k: CK::Un }]), nv: 0, cans: vec![] }
}

/// After the return: nine registers are new variables, rax the first. `done`: the result is written, and MIR in its next block.
fn back(done: bool) -> Stop {
    let mut a = Arena { ns: vec![] };
    let mut g = vec![];
    for r in 0..16 { let k = match r { 0..=2 => V_CUT + r, 6..=11 => V_CUT + r - 3, _ => V_GPR + r }; g.push(var(&mut a, k)); }
    let sp = var(&mut a, V_RSP);
    g[4] = add(&mut a, sp, (K - 8).wrapping_neg());
    let (rax, rbx) = (g[0], g[3]);
    let st = if done { mir(2, vec![Ck { n: 8, k: CK::Word(rax) }]) } else { mir(1, vec![Ck { n: 8, k: CK::Un }]) };
    Stop { f: 0, a, facts: vec![], m: mac(g, vec![Slot { off: 8, n: 8, t: rbx }], BACK), st, nv: 9, cans: vec![] }
}

fn comes(c0: &Stop, c1: &Stop) -> bool { comes_back_x(Ghost::assume_new(), &fun(), c0, c1, K, 0, Ghost::assume_new()) }

fn place(a: &mut Arena, ob: usize) -> SPl { SPl { p: PK::Own { ob, off: konst(a, 0) }, meta: None, ty: 0, var: None } }

#[test]
fn a_return_is_accepted() { assert!(comes(&enter(), &back(false))); }

#[test]
fn a_wrong_return_is_refused() {
    // the wrong return address, rsp not one word up, a register that is not rbx's, MIR's object with other bytes
    let c = back(false);
    assert!(!comes(&enter(), &Stop { m: MS { pc: BACK + 1, ..c.m }, ..c }));
    let mut c = back(false);
    let sp = var(&mut c.a, V_RSP);
    c.m.g[4] = sp;
    assert!(!comes(&enter(), &c));
    let mut c = back(false);
    c.m.g[3] = c.m.g[5];
    assert!(!comes(&enter(), &c));
    // the object's bytes are rbx's: they are not rax's after the return, and still rbx's
    let (mut b, mut c) = (enter(), back(false));
    b.st.obs[0].cs = vec![Ck { n: 8, k: CK::Int(b.m.g[3]) }];
    c.st.obs[0].cs = vec![Ck { n: 8, k: CK::Int(c.m.g[0]) }];
    assert!(!comes(&b, &c));
    c.st.obs[0].cs = vec![Ck { n: 8, k: CK::Int(c.m.g[3]) }];
    assert!(comes(&b, &c));
}

#[test]
fn the_arguments_are_the_registers() {
    let mut c = enter();
    let (n, al, other) = (konst(&mut c.a, 24), konst(&mut c.a, 8), konst(&mut c.a, 32));
    let sv = |t| SV { ty: 0, cs: vec![Ck { n: 8, k: CK::Int(t) }] };
    let ask = |c: &Stop, args: Vec<SV>| rou_x(&c.a, &c.facts, Ghost::assume_new(), &c.m, &args, K, Rou::Alloc);
    assert!(ask(&c, vec![sv(n), sv(al)]));
    assert!(!ask(&c, vec![sv(other), sv(al)]));
    assert!(!ask(&c, vec![sv(al), sv(n)]));
    c.m.g[6] = n;
    assert!(!ask(&c, vec![sv(n), sv(n)])); // 24 is no power of two
}

#[test]
fn an_alignment_that_is_a_term() {
    let mut c = enter();
    let (n, al) = (konst(&mut c.a, 24), var(&mut c.a, V_GPR + 6));
    c.m.g[6] = al;
    let sv = |t| SV { ty: 0, cs: vec![Ck { n: 8, k: CK::Int(t) }] };
    let ask = |c: &Stop| rou_x(&c.a, &c.facts, Ghost::assume_new(), &c.m, &vec![sv(n), sv(al)], K, Rou::Alloc);
    assert!(!ask(&c));
    let one = x86::ef_pow::lone(&mut c.a, al);
    let no = bin_c(&mut c.a, Op::Eq, al, 0, 8);
    c.facts.push(Fact { t: one, v: 0 });
    assert!(!ask(&c)); // it may be 0
    c.facts.push(Fact { t: no, v: 0 });
    assert!(ask(&c));
    c.facts[0].v = 8;
    assert!(!ask(&c));
}

#[test]
fn the_way_to_the_next_cut() {
    // the node at the call is the cut `c0`, whose variables are the entry's
    let (mut n, c0) = (enter(), enter());
    let bs: Vec<usize> = (0..V_CUT).map(|k| var(&mut n.a, k)).collect();
    assert!(joins_x(Ghost::assume_new(), &fun(), &c0, &bs, &mut n.a, &n.facts, Ghost::assume_new(), &n.m, &n.st, &vec![], &vec![0]));
    let mut c1 = back(false);
    let (d, d1, no) = (place(&mut n.a, 0), place(&mut c1.a, 0), place(&mut c1.a, 1));
    assert!(dest_x(&c1, &bs, &mut n.a, &n.facts, &vec![], &vec![0], &d, &d1));
    assert!(!dest_x(&c1, &bs, &mut n.a, &n.facts, &vec![], &vec![0], &d, &no));
    let go = |k: usize, r: usize| {
        let mut c1 = back(false);
        let d1 = place(&mut c1.a, 0);
        let bs: Vec<usize> = (0..V_CUT).map(|k| var(&mut c1.a, k)).collect();
        let ids: Vec<usize> = (0..9).map(|k| var(&mut c1.a, V_CUT + k)).collect();
        let cs = vec![Ck { n: 8, k: CK::Word(c1.m.g[r]) }];
        lands_x(Ghost::assume_new(), &fun(), &c1, &back(true), &d1, &cs, 8, k, &bs, &ids, &vec![0]).is_some()
    };
    assert!(go(2, 0));
    assert!(!go(3, 0)); // another block of MIR
    assert!(!go(2, 1)); // the result is not rcx
}

/// The whole check, `leaf_x`, on a program that has a type of eight bytes.
fn whole(edit: impl Fn(&mut LCall, &mut Rou, &mut u64, &mut Stop, &mut Back, &mut Stop)) -> bool {
    let m = ctmir::schema::decode(ctmir::json::parse(include_bytes!("../../ctmir/tests/data/tiny.json")).unwrap()).unwrap();
    let cx = ctmir::sem_eff_xt::x_cx(&m, ctmir::sem_eff_xm::XEnv { globs: vec![], base: 0, lim: 0, script: vec![], strict: false, num: true }).unwrap();
    let ty = m.tys.iter().map(|t| t.id).find(|t| matches!(ctmir::sem_eff_xt::x_szal(&cx, *t), Some((8, _)))).unwrap();
    let (mut n, mut c0, mut c1) = (enter(), enter(), back(false));
    let bs: Vec<usize> = (0..V_CUT).map(|k| var(&mut n.a, k)).collect();
    let sv = |t| SV { ty, cs: vec![Ck { n: 8, k: CK::Int(t) }] };
    let mut c = LCall { args: vec![sv(n.m.g[7]), sv(n.m.g[6])], d: SPl { ty, ..place(&mut n.a, 0) }, k: Some(2) };
    let d1 = SPl { ty, ..place(&mut c1.a, 0) };
    let (b1, ids) = ((0..V_CUT).map(|k| var(&mut c1.a, k)).collect(), (0..9).map(|k| var(&mut c1.a, V_CUT + k)).collect());
    let mut y = Back { c1, d1, bs: b1, ids, ps: vec![0] };
    let (mut r, mut k, mut c2) = (Rou::Alloc, K, back(true));
    edit(&mut c, &mut r, &mut k, &mut c0, &mut y, &mut c2);
    leaf_x(Ghost::assume_new(), &fun(), &cx, &n.a, &n.facts, &n.m, &n.st, &bs, &c, r, k, &c0, &vec![], &vec![0], &y, &c2).is_some()
}

#[test]
fn the_whole_check() {
    assert!(whole(|_, _, _, _, _, _| {}));
    assert!(!whole(|c, _, _, _, _, _| c.k = None));
    assert!(!whole(|c, _, _, _, _, _| c.args.truncate(1)));
    assert!(!whole(|_, r, _, _, _, _| *r = Rou::Dealloc));
    assert!(!whole(|_, _, k, _, _, _| *k = 24)); // the return address is not there, and rsp would not be aligned
    assert!(!whole(|_, _, _, c0, _, _| c0.m.pc = 0x1001)); // not where the machine is
    assert!(!whole(|_, _, _, _, _, c2| c2.m.pc += 1));
    assert!(!whole(|_, _, _, _, y, _| y.ids[0] = y.ids[1]));
    assert!(!whole(|_, _, _, _, y, _| y.ps = vec![]));
}

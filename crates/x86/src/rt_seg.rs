//! Pieces of compiled code without a MIR body, between two cuts (docs/x86/runtime.md §6): `tv_glue`'s walk from every state that a short
//! description fits to one that another fits. The descriptions name the values that a register or a stack slot holds, so a function
//! with calls is walked call by call and the callees' contracts go between (`rt_row`). The run it is part of may end at any
//! `rsp` above the function's, as the server's one long run does.
use crate::abi::Layout;
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::elf::{code_of, loaded};
#[cfg(verus_keep_ghost)]
use crate::mem_img::{holds, lemma_holds};
use crate::mem_img::img_ok;
#[cfg(verus_keep_ghost)]
use crate::mem_run::*;
use crate::rt_glue_at::code_of_x;
#[cfg(verus_keep_ghost)]
use crate::rt_glue_at::vq;
#[cfg(verus_keep_ghost)]
use crate::rt_glue_end::lemma_still_loaded;
use crate::state::*;
use crate::tv_case::decide;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
use crate::tv_glue::*;
use crate::tv_mx::{add_fact, simp};
#[cfg(verus_keep_ghost)]
use crate::tv_rom::{grown, lemma_roms};
use crate::tv_seg::arena_clone;
use crate::tv_step_opnd::resolve;
#[cfg(verus_keep_ghost)]
use crate::tv_step_rg::lemma_wrap_id;
use crate::tv_step_ro::off_base;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

// ---- cuts ----

/// A known value: one of the run's named values, a constant, or the lesser of two named ones.
#[derive(Clone, Copy)]
pub enum Kn { V(u8), C(u64), Min(u8, u8) }

/// What is known at a cut: the instruction, or that the function has returned; how far `rsp` is below its value at entry; values of registers and of
/// the 8 bytes at a distance below that; whether a named value is 0.
pub struct Ct { pub pc: u64, pub ret: bool, pub down: u64, pub g: Vec<(u8, Kn)>, pub stk: Vec<(u64, Kn)>, pub z: Option<(u8, bool)> }

pub open spec fn kn(v: Seq<u64>, k: Kn) -> u64 {
    match k { Kn::V(i) => v[i as int], Kn::C(c) => c, Kn::Min(i, j) => if v[i as int] < v[j as int] { v[i as int] } else { v[j as int] } }
}

pub open spec fn regs_at(g: Seq<(u8, Kn)>, v: Seq<u64>, s: MState) -> bool { forall|i: int| 0 <= i < g.len() ==> s.gpr[(#[trigger] g[i]).0 as int] == kn(v, g[i].1) }

pub open spec fn slots_at(k: Seq<(u64, Kn)>, top: u64, v: Seq<u64>, s: MState) -> bool {
    forall|i: int| 0 <= i < k.len() ==> le_bytes(s.mem, (top - (#[trigger] k[i]).0) as u64, 8) == kn(v, k[i].1)
}

/// `s` is at the cut `c` of a function entered with `rsp == top`, the named values being `v`.
pub open spec fn at_ct(c: Ct, top: u64, v: Seq<u64>, s: MState) -> bool {
    &&& if c.ret { s.rip == le_bytes(s.mem, top, 8) && s.gpr[4] == top + 8 } else { s.rip == c.pc && s.gpr[4] == top - c.down }
    &&& regs_at(c.g@, v, s) && slots_at(c.stk@, top, v, s)
    &&& c.z matches Some((i, b)) ==> (v[i as int] == 0) == b
}

/// The function may run in `s`: the image is in place, `stk` bytes below `top` are its own, and the whole run `z` does not end before it returns.
pub open spec fn on(img: Image, stk: u64, z: Fix, top: u64, s: MState) -> bool {
    &&& z.ctx.code == code_of(img, 0) && z.rsp0 >= top && z.rsp0 + 8 <= u64::MAX
    &&& loaded(img, 0, s) && state_ok(s) && !s.df && stk <= top && top % 16 == 8 && top + 8 <= u64::MAX
    &&& forall|a: u64| top - stk <= a < top ==> #[trigger] s.mem.dom().contains(a) && s.wr.contains(a)
    &&& forall|a: u64| top <= a < top + 8 ==> #[trigger] s.mem.dom().contains(a)
}

/// Only the function's own stack differs.
pub open spec fn low(stk: u64, top: u64, s: MState, u: MState) -> bool {
    u.mem.dom() == s.mem.dom() && u.wr == s.wr && forall|a: u64| !(top - stk <= a < top) ==> #[trigger] u.mem[a] == s.mem[a]
}

pub open spec fn comes(img: Image, stk: u64, d: Ct, z: Fix, top: u64, v: Seq<u64>, s: MState, u: MState, tr: Seq<Leak>, n: nat) -> bool {
    goes(z, s, u, tr, n) && at_ct(d, top, v, u) && on(img, stk, z, top, u) && low(stk, top, s, u)
}

pub open spec fn reaches(img: Image, stk: u64, ds: Seq<Ct>, z: Fix, top: u64, v: Seq<u64>, s: MState) -> bool {
    exists|k: int, u: MState, tr: Seq<Leak>, n: nat| 0 <= k < ds.len() && #[trigger] comes(img, stk, ds[k], z, top, v, s, u, tr, n)
}

/// **A segment**: from every state at `c` the run comes to one of `ds`, with no system call.
#[verifier::opaque]
pub open spec fn seg(img: Image, stk: u64, nv: nat, c: Ct, ds: Seq<Ct>) -> bool {
    forall|z: Fix, top: u64, v: Seq<u64>, s: MState| #[trigger] on(img, stk, z, top, s) && #[trigger] at_ct(c, top, v, s) && v.len() == nv ==> reaches(img, stk, ds, z, top, v, s)
}

// ---- values as terms ----

/// The valuations of such a run.
pub open spec fn vals_ok(q: Rho, nv: nat) -> bool { q.vars.len() == V_CUT + nv && q.vars[0] == 0 }

/// The term `t` is `k` wherever `fs` hold.
pub open spec fn kn_is(ns: Seq<Node>, fs: Seq<Fact>, t: usize, k: Kn, nv: nat) -> bool {
    t < ns.len() && forall|q: Rho| vals_ok(q, nv) && facts_ok(ns, q, fs) ==> #[trigger] val(ns, q, t) == kn(q.vars.skip(V_CUT as int), k)
}

proof fn lemma_kn_ext(a: Arena, b: Arena, t: usize, k: Kn, nv: nat)
    requires ext(a, b), a.wf(), b.wf(), kn_is(a.ns@, seq![], t, k, nv),
    ensures kn_is(b.ns@, seq![], t, k, nv),
{
    assert forall|q: Rho| vals_ok(q, nv) && facts_ok(b.ns@, q, seq![]) implies #[trigger] val(b.ns@, q, t) == kn(q.vars.skip(V_CUT as int), k) by {
        lemma_ext_val(a, b, q, t);
        assert(facts_ok(a.ns@, q, seq![]));
    }
}

/// The term of a value.
fn kn_term(a: &mut Arena, k: Kn, nv: u8) -> (r: Option<usize>)
    requires old(a).wf(),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(t) ==> kn_is(final(a).ns@, seq![], t, k, nv as nat),
{
    proof { lemma_ext(*a, *a); }
    match k {
        Kn::V(i) => {
            if i >= nv { return None; }
            let t = intern(a, Node::Var(V_CUT + i as usize));
            Some(t)
        },
        Kn::C(c) => Some(konst(a, c)),
        Kn::Min(_, _) => None,
    }
}

// ---- the state at the first cut ----

pub open spec fn reg_ct(ns: Seq<Node>, c: Ct, nv: nat, i: int, t: usize) -> bool {
    &&& t < ns.len()
    &&& if i == 4 { forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(ns, q, t) == wrap(q.vars[3] - c.down) } else {
        ns[t as int] == Node::Var((V_GPR + i) as usize) || exists|j: int| 0 <= j < c.g@.len() && (#[trigger] c.g@[j]).0 == i && kn_is(ns, seq![], t, c.g@[j].1, nv)
    }
}

pub open spec fn slot_ct(ns: Seq<Node>, c: Ct, nv: nat, stk: u64, j: int, x: Slot) -> bool { slot_in(ns, stk, x) && x.n == 8 && x.off == c.stk@[j].0 && kn_is(ns, seq![], x.t, c.stk@[j].1, nv) }

pub open spec fn m_ct(ns: Seq<Node>, m: MS, c: Ct, nv: nat, stk: u64) -> bool {
    &&& !c.ret && m.pc == c.pc && m.fl == (SFl { cf: None, zf: None, sf: None, of: None, lt: None }) && m.log@.len() == 0 && m.x@.len() == 0 && ms_in(ns, stk, m)
    &&& forall|i: int| 0 <= i < 16 ==> reg_ct(ns, c, nv, i, #[trigger] m.g@[i])
    &&& forall|j: int| 0 <= j < m.stk@.len() ==> j < c.stk@.len() && slot_ct(ns, c, nv, stk, j, #[trigger] m.stk@[j])
}

proof fn lemma_reg_ext(a: Arena, b: Arena, c: Ct, nv: nat, i: int, t: usize)
    requires ext(a, b), a.wf(), b.wf(), reg_ct(a.ns@, c, nv, i, t),
    ensures reg_ct(b.ns@, c, nv, i, t),
{
    if i == 4 {
        assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(b.ns@, q, t) == wrap(q.vars[3] - c.down) by { lemma_ext_val(a, b, q, t); }
    } else if a.ns@[t as int] != Node::Var((V_GPR + i) as usize) {
        let j = choose|j: int| 0 <= j < c.g@.len() && (#[trigger] c.g@[j]).0 == i && kn_is(a.ns@, seq![], t, c.g@[j].1, nv);
        lemma_kn_ext(a, b, t, c.g@[j].1, nv);
        assert(c.g@[j].0 == i);
    }
}

/// Register `i` at the cut.
fn reg_x(a: &mut Arena, c: &Ct, nv: u8, i: usize) -> (r: Option<usize>)
    requires old(a).wf(), i < 16,
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(t) ==> reg_ct(final(a).ns@, *c, nv as nat, i as int, t),
{
    proof { lemma_ext(*a, *a); }
    if i == 4 {
        let x = intern(a, Node::Var(V_RSP));
        let ghost a1 = *a;
        let d = konst(a, 0u64.wrapping_sub(c.down));
        proof { lemma_ext_val_all(a1, *a, x); lemma_ext_trans(*old(a), a1, *a); }
        let ghost a2 = *a;
        let t = bin(a, Op::Add, x, d, 4);
        proof {
            lemma_ext_trans(*old(a), a2, *a);
            assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(a.ns@, q, t) == wrap(q.vars[3] - c.down) by {
                assert(val(a2.ns@, q, x) == val(a1.ns@, q, x));
                assert(val(a1.ns@, q, x) == q.vars[3]);
            }
        }
        return Some(t);
    }
    let mut j: usize = 0;
    while j < c.g.len()
        invariant *a == *old(a), a.wf(), ext(*old(a), *a), i < 16, i != 4,
        decreases c.g@.len() - j,
    {
        if c.g[j].0 as usize == i {
            let t = kn_term(a, c.g[j].1, nv)?;
            proof { assert(c.g@[j as int].0 == i); }
            return Some(t);
        }
        j += 1;
    }
    Some(intern(a, Node::Var(V_GPR + i)))
}

proof fn lemma_ext_val_all(a: Arena, b: Arena, t: usize)
    requires ext(a, b), a.wf(), b.wf(), a.has(t),
    ensures forall|q: Rho| #[trigger] val(b.ns@, q, t) == val(a.ns@, q, t),
{
    assert forall|q: Rho| #[trigger] val(b.ns@, q, t) == val(a.ns@, q, t) by { lemma_ext_val(a, b, q, t); }
}

#[verifier::spinoff_prover]
fn start_x(c: &Ct, nv: u8, stk: u64) -> (r: Option<(Arena, MS)>)
    ensures r matches Some((a, m)) ==> a.wf() && m_ct(a.ns@, m, *c, nv as nat, stk),
{
    hide(kn_is);
    if c.ret { return None; }
    let mut a = Arena { ns: Vec::new() };
    let mut g: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < 16
        invariant i <= 16, g@.len() == i, a.wf(), forall|k: int| 0 <= k < i ==> reg_ct(a.ns@, *c, nv as nat, k, #[trigger] g@[k]),
        decreases 16 - i,
    {
        let ghost a1 = a;
        let t = reg_x(&mut a, c, nv, i)?;
        proof { assert forall|k: int| 0 <= k < i implies reg_ct(a.ns@, *c, nv as nat, k, #[trigger] g@[k]) by { lemma_reg_ext(a1, a, *c, nv as nat, k, g@[k]); } }
        g.push(t);
        i += 1;
    }
    let mut ks: Vec<Slot> = Vec::new();
    let mut j: usize = 0;
    while j < c.stk.len()
        invariant
            j <= c.stk@.len(), g@.len() == 16, a.wf(), ks@.len() == j, forall|k: int| 0 <= k < 16 ==> reg_ct(a.ns@, *c, nv as nat, k, #[trigger] g@[k]),
            forall|k: int| 0 <= k < j ==> slot_ct(a.ns@, *c, nv as nat, stk, k, #[trigger] ks@[k]),
        decreases c.stk@.len() - j,
    {
        let ghost a1 = a;
        let (off, k) = c.stk[j];
        if off < 8 || off > stk { return None; }
        let t = kn_term(&mut a, k, nv)?;
        proof {
            assert forall|k: int| 0 <= k < 16 implies reg_ct(a.ns@, *c, nv as nat, k, #[trigger] g@[k]) by { lemma_reg_ext(a1, a, *c, nv as nat, k, g@[k]); }
            assert forall|k: int| 0 <= k < j implies slot_ct(a.ns@, *c, nv as nat, stk, k, #[trigger] ks@[k]) by { lemma_kn_ext(a1, a, ks@[k].t, c.stk@[k].1, nv as nat); }
            assert(t < a.ns@.len()) by { reveal(kn_is); }
        }
        ks.push(Slot { off, n: 8, t });
        j += 1;
    }
    let m = MS { g, fl: SFl { cf: None, zf: None, sf: None, of: None, lt: None }, stk: ks, pc: c.pc, log: Vec::new(), x: Vec::new() };
    Some((a, m))
}

/// The call the walk is given.
pub open spec fn lay_ct(z: Fix, stk: u64, top: u64, s: MState) -> Layout { Layout { base: 0, fs: z.ctx.fs, ret: le_bytes(s.mem, top, 8) as u64, rsp: top, stk, ptrs: seq![] } }

pub open spec fn fix_ct(g: Gl, z: Fix) -> Fix { Fix { at: g.sym, bs: g.code@, ..z } }

pub open spec fn gl_ok(img: Image, g: Gl, stk: u64) -> bool { holds(img, g.sym, g.code@) && g.up == 0 && g.stk == stk && grown(img, seq![], g.gs@) }

/// What a slot or a register holds under the valuation of the run.
proof fn lemma_kn_at(ns: Seq<Node>, fs: Seq<Fact>, t: usize, k: Kn, q: Rho, v: Seq<u64>)
    requires kn_is(ns, fs, t, k, v.len()), facts_ok(ns, q, fs), vals_ok(q, v.len()), q.vars.skip(V_CUT as int) == v,
    ensures val(ns, q, t) == kn(v, k),
{
}

proof fn lemma_vq(gs: Seq<Rg>, lay: Layout, s: MState, v: Seq<u64>)
    requires state_ok(s), lay.base == 0,
    ensures vals_ok(vq(gs, lay, s, v), v.len()), vq(gs, lay, s, v).vars.skip(V_CUT as int) == v, pinv(vq(gs, lay, s, v), lay, s),
{
    let q = vq(gs, lay, s, v);
    assert(q.vars.skip(V_CUT as int) =~= v);
    assert forall|i: int| 0 <= i < 16 implies #[trigger] q.vars[V_GPR + i] == s.gpr[i] by {}
}

/// **At the first cut** the walk's state describes the machine.
#[verifier::spinoff_prover]
proof fn lemma_start(img: Image, g: Gl, ns: Seq<Node>, m: MS, c: Ct, stk: u64, z: Fix, top: u64, v: Seq<u64>, s: MState)
    requires gl_ok(img, g, stk), m_ct(ns, m, c, v.len(), stk), on(img, stk, z, top, s), at_ct(c, top, v, s),
    ensures here(g, fix_ct(g, z), ns, vq(g.gs@, lay_ct(z, stk, top, s), s, v), lay_ct(z, stk, top, s), s, seq![], m, seq![], s, s, 0),
{
    hide(loaded);
    hide(holds);
    hide(kn_is);
    let lay = lay_ct(z, stk, top, s);
    let q = vq(g.gs@, lay, s, v);
    let y = fix_ct(g, z);
    crate::xops::lemma_le_bound(s.mem, top, 8);
    assert(vstd::arithmetic::power2::pow2(64) == 0x1_0000_0000_0000_0000) by { vstd::arithmetic::power2::lemma2_to64(); }
    lemma_wrap_id(g.sym);
    lemma_holds(img, g.sym, y, 0, s);
    reveal(grown);
    assert(rgs_ok(seq![], lay, s));
    assert(g.gs@.take(0) =~= seq![]);
    lemma_roms(img, seq![], g.gs@, lay, s);
    lemma_vq(g.gs@, lay, s, v);
    assert(writable(s, (top - stk) as u64, stk as nat)) by {
        assert forall|k: int| 0 <= k < stk implies s.wr.contains(#[trigger] wrap((top - stk) as u64 + k)) by {
            let x = (top - stk + k) as u64;
            lemma_wrap_id(x);
            assert(s.mem.dom().contains(x));
        }
    }
    assert(lmem(ns, q, m.log@) == s.mem);
    assert forall|i: int| 0 <= i < 16 implies s.gpr[i] == val(ns, q, #[trigger] m.g@[i]) by {
        let t = m.g@[i];
        assert(reg_ct(ns, c, v.len(), i, t));
        if i == 4 { lemma_wrap_id((top - c.down) as u64); } else if ns[t as int] == Node::Var((V_GPR + i) as usize) { assert(q.vars[V_GPR + i] == s.gpr[i]); } else {
            let j = choose|j: int| 0 <= j < c.g@.len() && (#[trigger] c.g@[j]).0 == i && kn_is(ns, seq![], t, c.g@[j].1, v.len());
            lemma_kn_at(ns, seq![], t, c.g@[j].1, q, v);
        }
    }
    assert forall|i: int| 0 <= i < m.stk@.len() implies le_bytes(s.mem, (lay.rsp - (#[trigger] m.stk@[i]).off) as u64, m.stk@[i].n as nat) == val(ns, q, m.stk@[i].t) by {
        assert(slot_ct(ns, c, v.len(), stk, i, m.stk@[i]));
        lemma_kn_at(ns, seq![], m.stk@[i].t, c.stk@[i].1, q, v);
        let _ = c.stk@[i];
    }
    assert(mrel(ns, q, lay, s, m, s));
    lemma_wrap_id(m.pc);
    lemma_goes_refl(y, s);
    assert(sl_vals(ns, q, seq![]) =~= seq![]);
}

// ---- reading a way's end ----

/// The two terms agree wherever `fs` hold.
fn same_x(b: &mut Arena, fs: &Vec<Fact>, t: usize, x: usize) -> (r: bool)
    requires old(b).wf(), old(b).has(t), old(b).has(x), facts_in(old(b).ns@, fs@),
    ensures r ==> forall|q: Rho| facts_ok(old(b).ns@, q, fs@) ==> #[trigger] val(old(b).ns@, q, t) == val(old(b).ns@, q, x),
{
    if t == x { return true; }
    let ghost b0 = *b;
    let u = simp(b, fs, t, 32);
    let ghost b1 = *b;
    proof { lemma_facts_ext(b0, b1, fs@); lemma_ext_val_all(b0, b1, x); }
    let w = simp(b, fs, x, 32);
    proof {
        lemma_ext_val_all(b1, *b, u);
        if u == w {
            assert forall|q: Rho| facts_ok(b0.ns@, q, fs@) implies #[trigger] val(b0.ns@, q, t) == val(b0.ns@, q, x) by {
                assert(val(b1.ns@, q, u) == val(b0.ns@, q, t));
                assert(val(b.ns@, q, w) == val(b1.ns@, q, x));
                assert(val(b.ns@, q, u) == val(b1.ns@, q, u));
            }
        }
    }
    u == w
}

/// The term is the constant `c`, or the load base, which is 0, and `c`.
fn const_x(a: &Arena, fs: &Vec<Fact>, t: usize, c: u64) -> (r: bool)
    requires a.wf(), a.has(t), facts_in(a.ns@, fs@),
    ensures r ==> forall|q: Rho| q.vars.len() >= V_CUT && q.vars[0] == 0 && facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, t) == c,
{
    let mut b = arena_clone(a);
    let u = simp(&mut b, fs, t, 32);
    let r = match as_const(&b, u) {
        Some(v) => { proof { lemma_node_const(b, u, v); } v == c },
        None => match off_base(&b, u) { Some(v) => v == c, None => false },
    };
    proof {
        if r {
            assert forall|q: Rho| q.vars.len() >= V_CUT && q.vars[0] == 0 && facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, t) == c by {
                lemma_wrap_id(c);
                assert(val(b.ns@, q, u) == val(a.ns@, q, t));
            }
        }
    }
    r
}

#[verifier::spinoff_prover]
fn kn_x(a: &Arena, fs: &Vec<Fact>, t: usize, k: Kn, nv: u8) -> (r: bool)
    requires a.wf(), facts_in(a.ns@, fs@),
    ensures r ==> kn_is(a.ns@, fs@, t, k, nv as nat),
{
    if t >= a.ns.len() { return false; }
    match k {
        Kn::C(c) => const_x(a, fs, t, c),
        Kn::V(i) => {
            if i >= nv { return false; }
            let mut b = arena_clone(a);
            let ghost b0 = b;
            let x = intern(&mut b, Node::Var(V_CUT + i as usize));
            proof { lemma_facts_ext(b0, b, fs@); lemma_ext_val_all(b0, b, t); }
            let ghost b1 = b;
            let r = same_x(&mut b, fs, t, x);
            proof {
                if r {
                    assert forall|q: Rho| vals_ok(q, nv as nat) && facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, t) == kn(q.vars.skip(V_CUT as int), k) by {
                        assert(facts_ok(b1.ns@, q, fs@));
                        assert(val(b1.ns@, q, t) == val(a.ns@, q, t));
                        assert(val(b1.ns@, q, x) == q.vars[V_CUT + i]);
                    }
                }
            }
            r
        },
        Kn::Min(i, j) => {
            if i >= nv || j >= nv { return false; }
            let mut b = arena_clone(a);
            let ghost b0 = b;
            let x = intern(&mut b, Node::Var(V_CUT + i as usize));
            let ghost b1 = b;
            let y = intern(&mut b, Node::Var(V_CUT + j as usize));
            let ghost b2 = b;
            let c = bin(&mut b, Op::Lt, x, y, 4);
            proof {
                lemma_ext_trans(b0, b1, b2);
                lemma_ext_trans(b0, b2, b);
                lemma_ext_trans(b1, b2, b);
                lemma_facts_ext(b0, b, fs@);
                lemma_ext_val_all(b0, b, t);
                lemma_ext_val_all(b1, b, x);
                lemma_ext_val_all(b2, b, y);
                lemma_ext_val_all(b1, b2, x);
            }
            let ghost b3 = b;
            let (mut f1, mut f0) = (facts_clone(fs), facts_clone(fs));
            add_fact(&b, &mut f1, c, 1);
            add_fact(&b, &mut f0, c, 0);
            let mut e = arena_clone(&b);
            let r = same_x(&mut b, &f1, t, x) && same_x(&mut e, &f0, t, y);
            proof {
                if r {
                    assert forall|q: Rho| vals_ok(q, nv as nat) && facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, t) == kn(q.vars.skip(V_CUT as int), k) by {
                        let (p, o) = (q.vars[V_CUT + i], q.vars[V_CUT + j]);
                        assert(val(b3.ns@, q, x) == p && val(b3.ns@, q, y) == o);
                        assert(val(b3.ns@, q, c) == b2u(p < o));
                        assert(facts_ok(b3.ns@, q, fs@));
                        if p < o { assert(facts_ok(b3.ns@, q, f1@)); } else { assert(facts_ok(b3.ns@, q, f0@)); }
                        assert(val(b3.ns@, q, t) == val(a.ns@, q, t));
                    }
                }
            }
            r
        },
    }
}

/// What is known of a value's being 0.
pub open spec fn zero_is(ns: Seq<Node>, fs: Seq<Fact>, z: Option<(u8, bool)>, nv: nat) -> bool {
    z matches Some((i, b)) ==> i < nv && forall|q: Rho| vals_ok(q, nv) && #[trigger] facts_ok(ns, q, fs) ==> (q.vars[V_CUT + i] == 0) == b
}

fn zero_x(a: &Arena, fs: &Vec<Fact>, z: Option<(u8, bool)>, nv: u8) -> (r: bool)
    requires a.wf(), facts_in(a.ns@, fs@),
    ensures r ==> zero_is(a.ns@, fs@, z, nv as nat),
{
    match z {
        None => true,
        Some((i, b)) => {
            if i >= nv { return false; }
            let mut e = arena_clone(a);
            let ghost e0 = e;
            let x = intern(&mut e, Node::Var(V_CUT + i as usize));
            let ghost e1 = e;
            let o = konst(&mut e, 0);
            let ghost e2 = e;
            let c = bin(&mut e, Op::Eq, x, o, 4);
            proof {
                lemma_ext_trans(e0, e1, e2);
                lemma_ext_trans(e0, e2, e);
                lemma_facts_ext(e0, e, fs@);
                lemma_ext_val_all(e1, e2, x);
            }
            let ghost e3 = e;
            let want: u64 = if b { 1 } else { 0 };
            let r = match decide(&mut e, fs, c) { Some(v) => v == want, None => false };
            proof {
                if r {
                    assert forall|q: Rho| vals_ok(q, nv as nat) && #[trigger] facts_ok(a.ns@, q, fs@) implies (q.vars[V_CUT + i] == 0) == b by {
                        assert(facts_ok(e3.ns@, q, fs@));
                        assert(val(e1.ns@, q, x) == q.vars[V_CUT + i]);
                        assert(val(e3.ns@, q, c) == b2u(q.vars[V_CUT + i] == 0));
                    }
                }
            }
            r
        },
    }
}

pub open spec fn slot_has(ns: Seq<Node>, fs: Seq<Fact>, m: MS, off: u64, k: Kn, nv: nat, i: int) -> bool { m.stk@[i].off == off && m.stk@[i].n == 8 && kn_is(ns, fs, m.stk@[i].t, k, nv) }

/// The way `w` ends at the cut `d`.
pub open spec fn way_ct(ns: Seq<Node>, w: Way, d: Ct, nv: nat, stk: u64) -> bool {
    &&& w.ret == d.ret && w.m.log@.len() == 0 && zero_is(ns, w.facts@, d.z, nv)
    &&& !d.ret ==> w.m.pc == d.pc && d.down <= stk && forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(ns, q, w.m.g@[4]) == wrap(q.vars[3] - d.down)
    &&& forall|j: int| 0 <= j < d.g@.len() ==> (#[trigger] d.g@[j]).0 < 16 && kn_is(ns, w.facts@, w.m.g@[d.g@[j].0 as int], d.g@[j].1, nv)
    &&& forall|j: int| 0 <= j < d.stk@.len() ==> slot_among(ns, w, #[trigger] d.stk@[j], nv)
}

fn slot_x(a: &Arena, w: &Way, off: u64, k: Kn, nv: u8) -> (r: bool)
    requires a.wf(), facts_in(a.ns@, w.facts@),
    ensures r ==> exists|i: int| 0 <= i < w.m.stk@.len() && #[trigger] slot_has(a.ns@, w.facts@, w.m, off, k, nv as nat, i),
{
    let mut i: usize = 0;
    while i < w.m.stk.len()
        invariant a.wf(), facts_in(a.ns@, w.facts@),
        decreases w.m.stk@.len() - i,
    {
        let x = w.m.stk[i];
        if x.off == off && x.n == 8 && kn_x(a, &w.facts, x.t, k, nv) { proof { assert(slot_has(a.ns@, w.facts@, w.m, off, k, nv as nat, i as int)); } return true; }
        i += 1;
    }
    false
}

fn regs_ok_x(a: &Arena, w: &Way, d: &Ct, nv: u8, Ghost(stk): Ghost<u64>) -> (r: bool)
    requires a.wf(), way_in(a.ns@, stk, *w),
    ensures r ==> forall|k: int| 0 <= k < d.g@.len() ==> (#[trigger] d.g@[k]).0 < 16 && kn_is(a.ns@, w.facts@, w.m.g@[d.g@[k].0 as int], d.g@[k].1, nv as nat),
{
    hide(kn_is);
    let mut j: usize = 0;
    while j < d.g.len()
        invariant
            j <= d.g@.len(), a.wf(), way_in(a.ns@, stk, *w),
            forall|k: int| 0 <= k < j ==> (#[trigger] d.g@[k]).0 < 16 && kn_is(a.ns@, w.facts@, w.m.g@[d.g@[k].0 as int], d.g@[k].1, nv as nat),
        decreases d.g@.len() - j,
    {
        let (r, k) = d.g[j];
        if r >= 16 || !kn_x(a, &w.facts, w.m.g[r as usize], k, nv) { return false; }
        j += 1;
    }
    true
}

pub open spec fn slot_among(ns: Seq<Node>, w: Way, x: (u64, Kn), nv: nat) -> bool { exists|i: int| 0 <= i < w.m.stk@.len() && #[trigger] slot_has(ns, w.facts@, w.m, x.0, x.1, nv, i) }

fn slots_ok_x(a: &Arena, w: &Way, d: &Ct, nv: u8, Ghost(stk): Ghost<u64>) -> (r: bool)
    requires a.wf(), way_in(a.ns@, stk, *w),
    ensures r ==> forall|k: int| 0 <= k < d.stk@.len() ==> slot_among(a.ns@, *w, #[trigger] d.stk@[k], nv as nat),
{
    hide(slot_has);
    let mut j: usize = 0;
    while j < d.stk.len()
        invariant j <= d.stk@.len(), a.wf(), way_in(a.ns@, stk, *w), forall|k: int| 0 <= k < j ==> slot_among(a.ns@, *w, #[trigger] d.stk@[k], nv as nat),
        decreases d.stk@.len() - j,
    {
        let (off, k) = d.stk[j];
        if !slot_x(a, w, off, k, nv) { return false; }
        proof { assert(d.stk@[j as int] == (off, k)); }
        j += 1;
    }
    true
}

fn way_x(a: &Arena, w: &Way, d: &Ct, nv: u8, stk: u64) -> (r: bool)
    requires a.wf(), way_in(a.ns@, stk, *w),
    ensures r ==> way_ct(a.ns@, *w, *d, nv as nat, stk),
{
    hide(kn_is);
    if w.ret != d.ret || w.m.log.len() != 0 || !zero_x(a, &w.facts, d.z, nv) { return false; }
    if !d.ret {
        if w.m.pc != d.pc || d.down > stk { return false; }
        let t = w.m.g[4];
        match resolve(a, t) { Some(c) => if c != 0u64.wrapping_sub(d.down) { return false; }, None => return false }
        proof {
            assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(a.ns@, q, t) == wrap(q.vars[3] - d.down) by { assert(val(a.ns@, q, t) == wrap(q.vars[3] + 0u64.wrapping_sub(d.down))); }
        }
    }
    regs_ok_x(a, w, d, nv, Ghost(stk)) && slots_ok_x(a, w, d, nv, Ghost(stk))
}

/// The machine at the end of such a way.
#[verifier::spinoff_prover]
proof fn lemma_end(img: Image, g: Gl, ns: Seq<Node>, w: Way, d: Ct, stk: u64, z: Fix, top: u64, v: Seq<u64>, s: MState, u: MState)
    requires
        gl_ok(img, g, stk), way_ct(ns, w, d, v.len(), stk), way_in(ns, stk, w), on(img, stk, z, top, s),
        came(g, ns, vq(g.gs@, lay_ct(z, stk, top, s), s, v), lay_ct(z, stk, top, s), s, w, u),
    ensures at_ct(d, top, v, u), on(img, stk, z, top, u), low(stk, top, s, u),
{
    hide(loaded);
    hide(holds);
    hide(kn_is);
    let lay = lay_ct(z, stk, top, s);
    let q = vq(g.gs@, lay, s, v);
    lemma_vq(g.gs@, lay, s, v);
    crate::xops::lemma_le_bound(s.mem, top, 8);
    assert(vstd::arithmetic::power2::pow2(64) == 0x1_0000_0000_0000_0000) by { vstd::arithmetic::power2::lemma2_to64(); }
    assert forall|a: u64| !(top - stk <= a < top) implies #[trigger] u.mem[a] == s.mem[a] by { assert(!own(lay, a)); assert(lmem(ns, q, w.m.log@) == s.mem); }
    assert forall|a: u64| !s.wr.contains(a) implies #[trigger] u.mem[a] == s.mem[a] by { if top - stk <= a < top { assert(s.mem.dom().contains(a)); } }
    lemma_still_loaded(img, 0, s, u);
    if d.ret {
        lemma_wrap_id((top + 8) as u64);
        lemma_le_same(s.mem, u.mem, top, 8);
    } else {
        lemma_wrap_id((top - d.down) as u64);
        lemma_wrap_id(d.pc);
        let _ = w.m.g@[4];
    }
    assert forall|j: int| 0 <= j < d.g@.len() implies u.gpr[(#[trigger] d.g@[j]).0 as int] == kn(v, d.g@[j].1) by {
        lemma_kn_at(ns, w.facts@, w.m.g@[d.g@[j].0 as int], d.g@[j].1, q, v);
    }
    assert forall|j: int| 0 <= j < d.stk@.len() implies le_bytes(u.mem, (top - (#[trigger] d.stk@[j]).0) as u64, 8) == kn(v, d.stk@[j].1) by {
        let i = choose|i: int| 0 <= i < w.m.stk@.len() && #[trigger] slot_has(ns, w.facts@, w.m, d.stk@[j].0, d.stk@[j].1, v.len(), i);
        lemma_kn_at(ns, w.facts@, w.m.stk@[i].t, d.stk@[j].1, q, v);
    }
    if let Some((i, b)) = d.z { assert(q.vars[V_CUT + i] == v[i as int]); }
}

// ---- the check ----

pub open spec fn all_ways(ns: Seq<Node>, ws: Seq<Way>, ds: Seq<Ct>, nv: nat, stk: u64) -> bool {
    forall|k: int| 0 <= k < ws.len() ==> way_in(ns, stk, #[trigger] ws[k]) && exists|j: int| 0 <= j < ds.len() && way_ct(ns, ws[k], #[trigger] ds[j], nv, stk)
}

#[verifier::spinoff_prover]
proof fn lemma_seg(img: Image, g: Gl, n0: Seq<Node>, m: MS, n1: Seq<Node>, ws: Seq<Way>, stk: u64, nv: nat, c: Ct, ds: Seq<Ct>)
    requires gl_ok(img, g, stk), m_ct(n0, m, c, nv, stk), walked(g, n0, seq![], m, seq![], n1, ws), all_ways(n1, ws, ds, nv, stk),
    ensures seg(img, stk, nv, c, ds),
{
    hide(gl_ok);
    hide(m_ct);
    hide(on);
    hide(at_ct);
    hide(low);
    hide(here);
    hide(came);
    hide(way_ct);
    hide(way_in);
    reveal(seg);
    reveal(walked);
    assert forall|z: Fix, top: u64, v: Seq<u64>, s: MState| #[trigger] on(img, stk, z, top, s) && #[trigger] at_ct(c, top, v, s) && v.len() == nv implies reaches(img, stk, ds, z, top, v, s) by {
        lemma_start(img, g, n0, m, c, stk, z, top, v, s);
        let (y, lay) = (fix_ct(g, z), lay_ct(z, stk, top, s));
        let q = vq(g.gs@, lay, s, v);
        let (k, u, n) = choose|k: int, u: MState, n: nat| 0 <= k < ws.len() && #[trigger] ends(g, y, n1, q, lay, s, ws[k], s, u, n);
        let _ = ws[k];
        let j = choose|j: int| 0 <= j < ds.len() && way_ct(n1, ws[k], #[trigger] ds[j], nv, stk);
        lemma_end(img, g, n1, ws[k], ds[j], stk, z, top, v, s, u);
        let tr = sl_vals(n1, q, ws[k].ls@);
        crate::rt_glue_end::lemma_goes_as(y, z, s, u, tr, n);
        assert(comes(img, stk, ds[j], z, top, v, s, u, tr, n));
    }
}

/// **Walks the function at `sym` from the cut `c`**: every way ends at one of `ds`.
#[verifier::spinoff_prover]
pub fn check_seg(img: &Image, sym: u64, stk: u64, nv: u8, c: &Ct, ds: &Vec<Ct>) -> (r: bool)
    requires img_ok(*img),
    ensures r ==> seg(*img, stk, nv as nat, *c, ds@),
{
    hide(way_ct);
    hide(m_ct);
    hide(holds);
    let mut stops: Vec<u64> = Vec::new();
    let mut i: usize = 0;
    while i < ds.len()
        decreases ds@.len() - i,
    {
        if !ds[i].ret { stops.push(ds[i].pc); }
        i += 1;
    }
    proof { assert(crate::tv_rom::segs_apart(*img)); }
    let none: Vec<Rg> = Vec::new();
    proof { assert(none@ =~= seq![]); }
    let g = match code_of_x(img, sym, stk, 0, none, stops) { Some(g) => g, None => return false };
    let (mut a, m) = match start_x(c, nv, stk) { Some(x) => x, None => return false };
    let ghost (n0, m0) = (a.ns@, m);
    let mut ws: Vec<Way> = Vec::new();
    let (fs, ls): (Vec<Fact>, Vec<SL>) = (Vec::new(), Vec::new());
    proof { assert(fs@ =~= seq![] && ls@ =~= seq![]); assert(ms_in(a.ns@, stk, m)) by { reveal(m_ct); } }
    if !walk(&g, &mut a, fs, m, ls, &mut ws, 200) { return false; }
    let mut k: usize = 0;
    while k < ws.len()
        invariant k <= ws@.len(), a.wf(), ways_in(a.ns@, stk, ws@), all_ways(a.ns@, ws@.take(k as int), ds@, nv as nat, stk),
        decreases ws@.len() - k,
    {
        let mut j: usize = 0;
        let mut found = false;
        proof { assert(way_in(a.ns@, stk, ws@[k as int])); }
        while j < ds.len() && !found
            invariant j <= ds@.len(), k < ws@.len(), a.wf(), way_in(a.ns@, stk, ws@[k as int]), found ==> exists|i: int| 0 <= i < ds@.len() && way_ct(a.ns@, ws@[k as int], #[trigger] ds@[i], nv as nat, stk),
            decreases ds@.len() - j + (if found { 0int } else { 1 }),
        {
            if way_x(&a, &ws[k], &ds[j], nv, stk) { found = true; } else { j += 1; }
        }
        if !found { return false; }
        proof {
            assert forall|i: int| 0 <= i < k + 1 implies way_in(a.ns@, stk, #[trigger] ws@.take(k + 1)[i]) && exists|j: int| 0 <= j < ds@.len() && way_ct(a.ns@, ws@.take(k + 1)[i], #[trigger] ds@[j], nv as nat, stk) by {
                if i < k { assert(ws@.take(k as int)[i] == ws@[i]); }
            }
        }
        k += 1;
    }
    proof { assert(ws@.take(k as int) =~= ws@); lemma_seg(*img, g, n0, m0, a.ns@, ws@, stk, nv as nat, *c, ds@); }
    true
}

/// The return address that the function has pushed at `off` when it comes from `c` to `to`: a guess, which `check_seg` then has to confirm.
pub fn guess_ret(img: &Image, sym: u64, stk: u64, nv: u8, c: &Ct, to: u64, off: u64) -> (r: u64)
    requires img_ok(*img),
{
    hide(holds);
    let mut stops: Vec<u64> = Vec::new();
    stops.push(to);
    proof { assert(crate::tv_rom::segs_apart(*img)); }
    let g = match code_of_x(img, sym, stk, 0, Vec::new(), stops) { Some(g) => g, None => return 0 };
    let (mut a, m) = match start_x(c, nv, stk) { Some(x) => x, None => return 0 };
    let mut ws: Vec<Way> = Vec::new();
    if !walk(&g, &mut a, Vec::new(), m, Vec::new(), &mut ws, 200) { return 0; }
    let mut k: usize = 0;
    while k < ws.len()
        invariant a.wf(), ways_in(a.ns@, stk, ws@),
        decreases ws@.len() - k,
    {
        let w = &ws[k];
        proof { assert(way_in(a.ns@, stk, ws@[k as int])); }
        let mut i: usize = 0;
        while !w.ret && i < w.m.stk.len()
            invariant a.wf(), way_in(a.ns@, stk, *w),
            decreases w.m.stk@.len() - i,
        {
            let x = w.m.stk[i];
            if x.off == off {
                if let Some(v) = as_const(&a, x.t) { return v; }
                if let Some(v) = off_base(&a, x.t) { return v; }
            }
            i += 1;
        }
        k += 1;
    }
    0
}

} // verus!

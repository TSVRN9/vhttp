//! **A call** (docs/x86/calls.md §2.4): a piece ends at the entry of a function that the code called. CALL is a step of the machine like any other (`tv_step_call::sym_call`), and so
//! is MIR's call, which puts an activation on the stack. The end of the piece is then a pair of two states: that of the caller, which waits from now on (`Site`), and that of the
//! callee's entry (`Stop`). The mark of `SSt` divides MIR's activations and private objects into theirs.
#[cfg(verus_keep_ghost)]
use crate::ef_bare::{argc, args_in};
#[cfg(verus_keep_ghost)]
use crate::ef_place::lemma_owned;
#[cfg(verus_keep_ghost)]
use crate::abi::high;
use crate::abi::Layout;
use crate::ef_act::*;
use crate::ef_cut::*;
#[cfg(verus_keep_ghost)]
use crate::ef_mem::private;
#[cfg(verus_keep_ghost)]
use crate::ef_ours::{ours, ours_same};
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
use crate::ef_sim::*;
use crate::ef_state::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{mem_rep, seen};
#[cfg(verus_keep_ghost)]
use crate::eff_abi::full;
use crate::eff_abi::{Known, Lie};
#[cfg(verus_keep_ghost)]
use crate::mem_run::lemma_le_same;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, wrap};
#[cfg(verus_keep_ghost)]
use crate::tv_glue::put;
#[cfg(verus_keep_ghost)]
use crate::tv_leak::{next_vars, valn};
#[cfg(verus_keep_ghost)]
use crate::tv_mem::*;
use crate::tv_sym::*;
use crate::tv_term::*;
use ctmir::sem_eff::{EFr, Mem, Pl};
#[cfg(verus_keep_ghost)]
use crate::ef_cans::{now, rds_off, rds_ok};
#[cfg(verus_keep_ghost)]
use crate::eff_abi::is_block;
#[cfg(verus_keep_ghost)]
use crate::abi::ctx_of;
#[cfg(verus_keep_ghost)]
use crate::ef_one::lone_below;
use vstd::prelude::*;

verus! {

/// Where the callee's result area is: in the caller's frame, `o` bytes below the return address, or `e` bytes into the area that the caller itself was given.
pub enum Place { Frame(u64), Lent(u64) }

/// What the check of a call found: the site; the caller's variables and private objects, as terms and objects of the node, and the callee's; the callee's `rsp` is `d` bytes below the
/// caller's return address; `args`: the terms of the callee's argument words on the stack.
pub struct Ent { pub args: Vec<usize>, pub t: usize, pub ids: Vec<usize>, pub ps: Vec<usize>, pub ids2: Vec<usize>, pub ps2: Vec<usize>, pub d: u64, pub ar: Place }

/// The variables of the callee's entry: those that `V_GPR` and below name, then the terms `ids`.
pub open spec fn entry_vars(ns: Seq<Node>, q: Rho, m: MS, ret: u64, args: Seq<usize>, ids: Seq<usize>) -> Seq<u64> {
    Seq::new(V_CUT as nat, |i: int| if i == V_BASE { q.vars[V_BASE as int] } else if i == V_FS { q.vars[V_FS as int] } else if i == V_RET { ret } else if i == V_RSP { val(ns, q, m.g@[4]) } else if i < V_ARG { val(ns, q, m.g@[i - V_GPR]) } else if i - V_ARG < args.len() { val(ns, q, args[i - V_ARG]) }
        else { q.vars[V_BASE as int] }) + valn(ns, q, ids)
}

/// What the callee's return address is when the caller goes on at `pc`.
pub open spec fn ret_val(q: Rho, pc: u64) -> u64 { if pc == OUT { q.vars[V_RET as int] } else { wrap(q.vars[V_BASE as int] + pc) } }

/// The area lent is there.
pub open spec fn area_at(ar: Place, q: Rho, y: u64) -> bool {
    match ar { Place::Frame(o) => y == wrap(q.vars[V_RSP as int] - o), Place::Lent(e) => y == wrap(q.vars[V_GPR + 7] + e) }
}

/// It is in the caller's frame above the callee's, or in the area that the caller was given.
pub open spec fn area_in(u: Fun, d: u64, ar: Place, k: u64) -> bool {
    match ar { Place::Frame(o) => k <= o && o + 8 <= d, Place::Lent(e) => !u.sees && (u.area matches Some(k0) && e + k <= k0) }
}

/// No object that others may see has a byte in the area lent from the frame: it is in no hole, or beside all locals that have a place there (LLVM gives locals that never live at once the
/// same bytes, so a result may be made where a borrowed local is to be).
#[verifier::opaque]
pub open spec fn lends(ns: Seq<Node>, q: Rho, u: Fun, u2: Fun, x: Ent, st: SSt) -> bool { exists|fs: Seq<Fact>| #[trigger] facts_ok(ns, q, fs) && lends_by(ns, fs, u, u2, x, st) }

/// The same by the facts `fs`.
pub open spec fn lends_by(ns: Seq<Node>, fs: Seq<Fact>, u: Fun, u2: Fun, x: Ent, st: SSt) -> bool {
    u2.area matches Some(k) ==> (x.ar matches Place::Frame(o) ==> inside(u, x.d, o, k) || (k as usize as u64 == k && crate::ef_sight::pubs_off(ns, spot(o, k, fs), u.g.stk, st)))
}

pub open spec fn spot(o: u64, k: u64, fs: Seq<Fact>) -> crate::ef_sight::Sp { crate::ef_sight::Sp { o: 0, n: k as usize, pos: o, x: 0, fs: Ghost(fs) } }

/// The two states are those of the node, the caller's over `r1`, the callee's over `r2`.
pub open spec fn parts(t: Tab, c: Stop, x: Ent, ns: Seq<Node>, q: Rho, m: MS, st: SSt) -> bool {
    let s = t.sites[x.t as int];
    let (u, u2, sa, ca) = (t.funs[s.f as int], t.funs[s.to as int], s.a.ns@, c.a.ns@);
    let r1 = vars_at(ns, q, x.ids@);
    let r2 = q_of(entry_vars(ns, q, m, ret_val(q, s.m.pc), x.args@, x.ids2@));
    let (sp, n) = (val(ns, q, m.g@[4]), s.st.frs@.len() as int);
    &&& facts_ok(sa, r1, s.facts@) && facts_ok(ca, r2, c.facts@) && logs(ns, q, m.log@, st.log@, but(u))
    // the caller's frame
    &&& sp == wrap(q.vars[V_RSP as int] - x.d) && val(sa, r1, s.m.g@[4]) == wrap(sp + 8)
    &&& forall|r: int| 0 <= r < 16 && saved(r) ==> val(sa, r1, #[trigger] s.m.g@[r]) == val(ns, q, m.g@[r])
    &&& forall|k: int| 0 <= k < s.m.stk@.len() ==> #[trigger] slot_same(sa, r1, s.m.stk@[k], ns, q, m.stk@)
    &&& forall|k: int| 0 <= k < s.kept@.len() ==> kept_same(sa, r1, #[trigger] s.kept@[k], ns, q, m.log@)
    &&& bares_are(sa, r1, s, u, ns, q, m, st)
    &&& s.m.pc != OUT ==> exists|j: int| 0 <= j < m.stk@.len() && (#[trigger] m.stk@[j]).off == x.d && m.stk@[j].n == 8 && val(ns, q, m.stk@[j].t) == wrap(q.vars[V_BASE as int] + s.m.pc)
    &&& u2.area is Some ==> val(sa, r1, s.area) == val(ns, q, m.g@[7]) && area_at(x.ar, q, val(ns, q, m.g@[7]))
    &&& lends(ns, q, u, u2, x, st)
    // what may be read
    &&& rds_ok(sa, r1, s.cans@, now(ns, q, m.log@)) && rds_ok(ca, r2, c.cans@, now(ns, q, m.log@))
    // the callee's registers
    &&& forall|r: int| 0 <= r < 16 ==> val(ca, r2, #[trigger] c.m.g@[r]) == val(ns, q, m.g@[r])
    // MIR
    &&& forall|i: int| 0 <= i < n ==> fr_same(sa, r1, #[trigger] s.st.frs@[i], ns, q, st.frs@[i], x.ps@)
    &&& forall|i: int| 0 <= i < s.st.obs@.len() ==> ob_same(sa, r1, #[trigger] s.st.obs@[i], ns, q, st.obs@[x.ps@[i] as int], x.ps@)
    &&& to_same(sa, r1, s.dest, ns, q, st.frs@[n].dest, x.ps@)
    &&& forall|i: int| 0 <= i < c.st.frs@.len() ==> fr_same(ca, r2, #[trigger] c.st.frs@[i], ns, q, st.frs@[n + i], x.ps2@)
    &&& forall|i: int| 0 <= i < c.st.obs@.len() ==> ob_same(ca, r2, #[trigger] c.st.obs@[i], ns, q, st.obs@[x.ps2@[i] as int], x.ps2@)
}

/// The bytes `[-off, -off + n)` from the return address are in the caller's frame above the callee's, and in no hole.
pub open spec fn inside(u: Fun, d: u64, off: u64, n: u64) -> bool {
    n <= off && off + 8 <= d && forall|j: int| 0 <= j < u.hs@.len() ==> off - n >= (#[trigger] u.hs@[j]).off || u.hs@[j].off - u.hs@[j].n >= off
}

/// What the caller wrote to its area is in it, and apart from what it lends on.
pub open spec fn kept_sizes(u: Fun, u2: Fun, s: Site, x: Ent) -> bool {
    forall|i: int| 0 <= i < s.kept@.len() ==> kept_size(u, u2, x, #[trigger] s.kept@[i])
}

pub open spec fn kept_size(u: Fun, u2: Fun, x: Ent, k: Slot) -> bool {
    n_ok(k.n) && !u.sees && (u.area matches Some(z) && k.off + k.n <= z) && ((u2.area matches Some(n) && x.ar matches Place::Lent(e)) ==> x.ar->Lent_0 + u2.area->Some_0 <= k.off || k.off + k.n <= x.ar->Lent_0)
}

/// What it wrote to holes of its frame is above the callee's, each in one hole, and not lent.
pub open spec fn bare_sizes(u: Fun, u2: Fun, s: Site, x: Ent) -> bool { forall|i: int| 0 <= i < s.bare@.len() ==> bare_size(u, u2, x, #[trigger] s.bare@[i]) }

pub open spec fn bare_size(u: Fun, u2: Fun, x: Ent, k: Slot) -> bool {
    n_ok(k.n) && k.n <= k.off && k.off + 8 <= x.d && (exists|j: int| 0 <= j < u.hs@.len() && k.off <= (#[trigger] u.hs@[j]).off && u.hs@[j].off - u.hs@[j].n <= k.off - k.n)
        && ((u2.area matches Some(n) && x.ar matches Place::Frame(o)) ==> x.ar->Frame_0 - u2.area->Some_0 >= k.off || k.off - k.n >= x.ar->Frame_0)
}

/// The machine's memory has there what the site says, and every local of MIR's that others may see lies beside.
#[verifier::opaque]
pub open spec fn bares_are(sa: Seq<Node>, r1: Rho, s: Site, u: Fun, ns: Seq<Node>, q: Rho, m: MS, st: SSt) -> bool {
    &&& forall|i: int| 0 <= i < s.bare@.len() ==> bare_same(sa, r1, #[trigger] s.bare@[i], ns, q, m.log@)
    &&& exists|fs: Seq<Fact>| #[trigger] facts_ok(ns, q, fs) && bares_off(ns, fs, s, u, st)
}

pub open spec fn bare_same(sa: Seq<Node>, r1: Rho, k: Slot, ns: Seq<Node>, q: Rho, log: Seq<Wr>) -> bool {
    le_bytes(lmem(ns, q, log), wrap(q.vars[V_RSP as int] - k.off), k.n as nat) == val(sa, r1, k.t)
}

pub open spec fn bares_off(ns: Seq<Node>, fs: Seq<Fact>, s: Site, u: Fun, st: SSt) -> bool {
    forall|i: int| 0 <= i < s.bare@.len() ==> crate::ef_sight::pubs_off(ns, spot((#[trigger] s.bare@[i]).off, s.bare@[i].n as u64, fs), u.g.stk, st)
}

/// The machine's memory after `log` has there what the site says.
pub open spec fn kept_same(sa: Seq<Node>, r1: Rho, k: Slot, ns: Seq<Node>, q: Rho, log: Seq<Wr>) -> bool {
    le_bytes(lmem(ns, q, log), wrap(q.vars[V_GPR + 7] + k.off), k.n as nat) == val(sa, r1, k.t)
}

/// A still function calls only such, and so does a site that says what is in memory; the same of those that give no block back, and a site that says what is held.
pub open spec fn still_calls(u: Fun, u2: Fun, s: Site, m: MS) -> bool { (u.still ==> m.log@.len() == 0) && (has_old(s.cans@) || u.still ==> u2.still) && (has_held(s.cans@) || u.keeps ==> u2.keeps) }

/// A function that has an area and does not see it holds nothing there to be alive, but what it calls may: so what it says of memory it says of what is alive.
pub open spec fn sure(u: Fun, c: Stop) -> bool { u.sees || u.area is None || crate::ef_act::olds_held(c.cans@) }

/// The area that the callee is given and does not see is in no hole of the caller's frame, if the entry says that something is alive: that may be there.
pub open spec fn clear(u: Fun, u2: Fun, c: Stop, x: Ent) -> bool { !u2.sees && has_held(c.cans@) ==> (u2.area matches Some(k) ==> (x.ar matches Place::Frame(o) ==> inside(u, x.d, o, k))) }

/// The callee's argument words on the stack are slots of the node, of which `x.args` are the terms, and of the cut after the call. A tail jump passes none.
pub open spec fn args_sent(u2: Fun, s: Site, x: Ent, m: MS) -> bool {
    &&& x.args@.len() == argc(u2.g.gs@) && (s.m.pc == OUT ==> x.args@.len() == 0)
    &&& forall|k: int| 0 <= k < x.args@.len() ==> #[trigger] arg_there(s, x, m, k)
}

pub open spec fn arg_there(s: Site, x: Ent, m: MS, k: int) -> bool {
    (exists|j: int| #[trigger] arg_slot(s.m.stk@, x.d as int, k, j)) && exists|j: int| #[trigger] arg_slot(m.stk@, x.d as int, k, j) && m.stk@[j].t == x.args@[k]
}

/// The part of the check that is about numbers.
pub open spec fn sizes(t: Tab, c: Stop, x: Ent, m: MS, st: SSt) -> bool {
    let s = t.sites[x.t as int];
    let (u, u2, n) = (t.funs[s.f as int], t.funs[s.to as int], s.st.frs@.len() as int);
    &&& x.t < t.sites.len() && s.f < t.funs.len() && s.to < t.funs.len() && c.f == s.to && plain(s.a.ns@) && plain(c.a.ns@) && x.ids@.len() == s.nv && x.ids2@.len() == c.nv
    &&& fun_ok(u) && fun_ok(u2) && c.m.pc == m.pc && c.m.hs@ == u2.hs@ && m.hs@ == u.hs@
    &&& c.m.fl == (SFl { cf: None, zf: None, sf: None, of: None, lt: None }) && c.m.x@.len() == 0 && c.m.log@.len() == 0 && c.m.stk@.len() == 0 && c.m.g@.len() == 16
    &&& m.g@.len() == 16 && s.m.g@.len() == 16
    // the stack
    &&& (if s.m.pc == OUT { x.d == 0 } else { 8 <= x.d }) && c.m.pc != OUT && x.d <= u.g.stk && x.d % 16 == 0 && has_left(u, u2, s.to == s.f, x.d) && forall|j: int| 0 <= j < u.hs@.len() ==> (#[trigger] u.hs@[j]).off + 8 <= x.d
    &&& forall|k: int| 0 <= k < s.m.stk@.len() ==> n_ok((#[trigger] s.m.stk@[k]).n) && inside(u, x.d, s.m.stk@[k].off, s.m.stk@[k].n as u64)
    &&& kept_sizes(u, u2, s, x) && bare_sizes(u, u2, s, x) && still_calls(u, u2, s, m) && args_sent(u2, s, x, m) && sure(u, c) && clear(u, u2, c, x)
    &&& u2.area matches Some(k) ==> area_in(u, x.d, x.ar, k)
        && (x.ar matches Place::Frame(o) ==> forall|j: int| 0 <= j < s.m.stk@.len() ==> o - k >= (#[trigger] s.m.stk@[j]).off || s.m.stk@[j].off - s.m.stk@[j].n >= o)
    // MIR
    &&& st.mark.0 == n && n < st.frs@.len() && st.frs@.len() == n + c.st.frs@.len() && !st.frs@[n].out && st.frs@[n].next == s.next && n > 0
    &&& c.st.log@.len() == 0 && c.st.mark.1 == c.st.obs@.len() && c.st.frs@.len() > 0 && c.st.frs@[0].out && c.st.frs@[0].inst == u2.inst && s.st.frs@[0].inst == u.inst
    &&& st.mark.1 < st.obs@.len() && x.ps@.len() == s.st.obs@.len() && x.ps2@.len() == c.st.obs@.len() && picks(x.ps@, st.mark.1 as nat) && picks(x.ps2@, st.obs@.len())
    &&& forall|i: int| 0 <= i < x.ps2@.len() ==> #[trigger] x.ps2@[i] >= st.mark.1
}

/// **What the check of a call shows**: the node is the site of the call and the callee's entry.
#[verifier::opaque]
pub open spec fn calls(t: Tab, c: Stop, x: Ent, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt) -> bool {
    sizes(t, c, x, m, st) && forall|q: Rho| sane(t.funs[t.sites[x.t as int].f as int], q) && #[trigger] facts_ok(ns, q, facts) ==> parts(t, c, x, ns, q, m, st)
}

// ---- the new pair ----

/// The caller, from now on waiting.
pub open spec fn act_of(x: Ent, ns: Seq<Node>, st: SSt, b: Bk, v: Vw) -> Act {
    Act { t: x.t as nat, lay: b.lay, vs: next_vars(ns, b.q, x.ids@), ob: v_next(v, x.ps@).ob, lo: b.low.len(), len: v.ob[st.mark.1 as int], from: b.since, given: b.lent, c: times(b.low, st.frs@[0].inst as nat) }
}

/// The callee's frame.
pub open spec fn lay_in(t: Tab, x: Ent, ns: Seq<Node>, b: Bk) -> Layout {
    let s = t.sites[x.t as int];
    Layout { ret: ret_to(b.lay, s.m.pc), rsp: (b.lay.rsp - x.d) as u64, stk: t.funs[s.to as int].g.stk, args: valn(ns, b.q, x.args@), ..b.lay }
}

pub open spec fn b_in(t: Tab, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt) -> Bk {
    let s = t.sites[x.t as int];
    let (u2, a, lay, lo) = (t.funs[s.to as int], act_of(x, ns, st, b, v), lay_in(t, x, ns, b), b.low.len() + s.st.frs@.len());
    let b1 = Bk {
        z: fix_of(t, b, s.to as int), lay, s0: p.s, low: p.c.stk.take(lo as int), mem0: v.mem, l0: v.l, rest: ISet::new(|k: nat| b.rest.contains(k) || a.ob.contains(k)),
        since: a.len, lent: ISet::new(|x: u64| lent(t, a, x)), sees: u2.sees, back: back_of(p.c.stk, lo), ..b
    };
    Bk { q: Rho { vars: entry_vars(ns, b.q, m, lay.ret, x.args@, x.ids2@), mem: p.s.mem, may: may_next(b1, u2.hs@, v), lv: crate::ef_cut::lv_next(b1, u2.hs@), gs: u2.g.gs@, ..b.q }, ..b1 }
}

/// Everything known at the end of the piece.
pub open spec fn enters(t: Tab, we: We, w: Side, c: Stop, x: Ent, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt) -> bool {
    let f = t.sites[x.t as int].f as nat;
    ended(t, we, w, f, ns, facts, m, st, b, v, p) && calls(t, c, x, ns, facts, m, st) && !sunk(p.c.stk)
}

/// The same, unfolded.
pub open spec fn enters_x(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt) -> bool {
    let f = t.sites[x.t as int].f as nat;
    &&& sizes(t, c, x, m, st) && parts(t, c, x, ns, b.q, m, st) && footing(t, we, f, b) && mir_ok(ns, st, b, v, p) && !sunk(p.c.stk) && msim(ns, b.q, b.lay, b.s0, m, p.s)
    &&& val(ns, b.q, m.g@[4]) == b.lay.rsp - x.d && b.q.vars[V_RSP as int] == b.lay.rsp && b.q.vars[V_BASE as int] == b.lay.base && b.q.vars[V_FS as int] == b.lay.fs && b.q.vars[V_RET as int] == b.lay.ret
    &&& forall|i: int| 0 <= i < V_CUT ==> #[trigger] next_vars(ns, b.q, x.ids@)[i] == b.q.vars[i]
    &&& b.lay.stk == t.funs[f as int].g.stk && we.floor + x.d + t.funs[c.f as int].g.stk <= b.lay.rsp && b.lay.rsp + 8 <= we.top && deeper(t, we, x, b, p)
}

/// The callee's activation has the stack that it may take.
pub open spec fn deeper(t: Tab, we: We, x: Ent, b: Bk, p: Pt) -> bool {
    let (s, c) = (t.sites[x.t as int], times(b.low, t.funs[t.sites[x.t as int].f as int].inst as nat));
    let (u2, low) = (t.funs[s.to as int], p.c.stk.take((b.low.len() + s.st.frs@.len()) as int));
    let c2 = times(low, u2.inst as nat);
    c < LEVELS && c2 < LEVELS && we.floor + x.d + down(u2, c2) <= b.lay.rsp && we.floor + x.d + u2.need <= b.lay.rsp
}

proof fn lemma_deeper(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires sizes(t, c, x, m, st), parts(t, c, x, ns, b.q, m, st), footing(t, we, t.sites[x.t as int].f as nat, b), mir_ok(ns, st, b, v, p), !sunk(p.c.stk),
    ensures deeper(t, we, x, b, p),
{
    let s = t.sites[x.t as int];
    let (u, u2, stk, lo) = (t.funs[s.f as int], t.funs[s.to as int], p.c.stk, b.low.len() as int);
    let (n, i, i2) = (s.st.frs@.len() as int, u.inst as nat, u2.inst as nat);
    let (c1, c2) = (times(b.low, i), times(stk.take(lo + n), i2));
    assert(c1 < LEVELS && we.floor + down(u, c1) <= b.lay.rsp) by { reveal(stands); }
    assert(stk.take(lo) == b.low && stk.len() == lo + st.frs@.len());
    assert(fr_ok(v, ns, b.q, st.frs@[0], stk[lo + 0]) && fr_ok(v, ns, b.q, st.frs@[n], stk[lo + n]));
    assert(st.frs@[0].inst == s.st.frs@[0].inst && st.frs@[n + 0].inst == c.st.frs@[0].inst);
    assert(times(stk, i2) <= LEVELS);
    assert(stk.take(stk.len() as int) =~= stk);
    lemma_times(stk, lo + n, stk.len() as int, i2);
    lemma_times(stk, lo, lo + n, i);
    lemma_down(u, u2, s.to == s.f, x.d, c1, c2);
    lemma_down_need(u2, c2);
}

proof fn lemma_known(t: Tab, c: Stop, x: Ent, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, q: Rho)
    requires calls(t, c, x, ns, facts, m, st), sane(t.funs[t.sites[x.t as int].f as int], q), facts_ok(ns, q, facts),
    ensures sizes(t, c, x, m, st), parts(t, c, x, ns, q, m, st),
{
    reveal(calls);
}

proof fn lemma_sp(t: Tab, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, q: Rho)
    requires sizes(t, c, x, m, st), parts(t, c, x, ns, q, m, st), t.funs[t.sites[x.t as int].f as int].g.stk <= q.vars[V_RSP as int],
    ensures val(ns, q, m.g@[4]) == q.vars[V_RSP as int] - x.d,
{
}

proof fn lemma_unfold(t: Tab, we: We, w: Side, c: Stop, x: Ent, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters(t, we, w, c, x, ns, facts, m, st, b, v, p),
    ensures enters_x(t, we, c, x, ns, m, st, b, v, p),
{
    assert(footing(t, we, t.sites[x.t as int].f as nat, b)) by { reveal(begun); }
    lemma_sane(t, we, w, t.sites[x.t as int].f as nat, ns, m, b, p);
    lemma_known(t, c, x, ns, facts, m, st, b.q);
    assert(mir_ok(ns, st, b, v, p));
    lemma_deeper(t, we, c, x, ns, m, st, b, v, p);
    assert(b.lay.stk == t.funs[t.sites[x.t as int].f as int].g.stk && we.floor + x.d + t.funs[c.f as int].g.stk <= b.lay.rsp && b.lay.rsp + 8 <= we.top) by { reveal(stands); reveal(sizes); }
    assert(b.q.vars[V_RSP as int] == b.lay.rsp && b.lay.stk <= b.lay.rsp);
    lemma_sp(t, c, x, ns, m, st, b.q);
    assert forall|i: int| 0 <= i < V_CUT implies #[trigger] next_vars(ns, b.q, x.ids@)[i] == b.q.vars[i] by { assert(b.q.vars.take(V_CUT as int)[i] == b.q.vars[i]); }
}

/// What `lemma_area` says of the area `[ar, ar + k)`.
pub open spec fn area_right(u: Fun, x: Ent, b: Bk, ar: u64, k: u64) -> bool {
    &&& ar + k <= u64::MAX
    &&& match x.ar { Place::Frame(o) => ar == b.lay.rsp - o, Place::Lent(e) => ar == b.q.vars[V_GPR + 7] + e }
    &&& forall|y: u64| ar <= y < ar + k ==> #[trigger] lent_right(u, x, b, y)
}

pub open spec fn lent_right(u: Fun, x: Ent, b: Bk, y: u64) -> bool {
    (x.ar is Frame && b.lay.rsp - x.d + 8 <= y < b.lay.rsp) || (x.ar is Lent && b.lent.contains(y) && !b.sees && y >= b.lay.rsp + 8)
}

proof fn lemma_area_in(u: Fun, x: Ent, b: Bk, ar: u64, k: u64)
    requires
        area_in(u, x.d, x.ar, k), area_at(x.ar, b.q, ar), x.d <= u.g.stk <= b.lay.stk, b.lay.stk <= b.lay.rsp, b.lay.rsp + 8 <= u64::MAX, b.q.vars[V_RSP as int] == b.lay.rsp, b.sees == u.sees,
        u.area matches Some(n) ==> b.q.vars[V_GPR + 7] + n <= u64::MAX,
        forall|x: u64| #[trigger] b.lent.contains(x) <==> (u.area matches Some(n) && b.q.vars[V_GPR + 7] <= x < b.q.vars[V_GPR + 7] + n), forall|x: u64| #[trigger] b.lent.contains(x) ==> x >= b.lay.rsp + 8,
    ensures area_right(u, x, b, ar, k),
{
    assert forall|y: u64| ar <= y < ar + k implies #[trigger] lent_right(u, x, b, y) by { if x.ar is Lent { assert(b.lent.contains(y)); } }
}

proof fn lemma_area_parts(t: Tab, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, q: Rho)
    requires sizes(t, c, x, m, st), parts(t, c, x, ns, q, m, st),
    ensures ({
        let (s, u) = (t.sites[x.t as int], t.funs[t.sites[x.t as int].f as int]);
        &&& fun_ok(u) && x.d <= u.g.stk && c.f == s.to && val(s.a.ns@, vars_at(ns, q, x.ids@), s.m.g@[4]) == wrap(val(ns, q, m.g@[4]) + 8)
        &&& t.funs[c.f as int].area matches Some(k) ==> area_in(u, x.d, x.ar, k) && area_at(x.ar, q, val(ns, q, m.g@[7])) && val(s.a.ns@, vars_at(ns, q, x.ids@), s.area) == val(ns, q, m.g@[7])
    }),
{
}

/// The area lent to the caller lies above its return address.
proof fn lemma_area_top(t: Tab, we: We, f: nat, b: Bk)
    requires footing(t, we, f, b),
    ensures ({
        let u = t.funs[f as int];
        &&& b.lay.stk == u.g.stk && b.lay.stk <= b.lay.rsp && b.lay.rsp + 8 <= u64::MAX && b.sees == u.sees && (u.area matches Some(n) ==> b.q.vars[V_GPR + 7] + n <= u64::MAX)
        &&& forall|x: u64| #[trigger] b.lent.contains(x) <==> (u.area matches Some(n) && b.q.vars[V_GPR + 7] <= x < b.q.vars[V_GPR + 7] + n)
        &&& forall|x: u64| #[trigger] b.lent.contains(x) ==> x >= b.lay.rsp + 8
    }),
{
    reveal(stands);
}

/// The bytes lent: where the check says.
pub proof fn lemma_area(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p),
    ensures ({
        let a = act_of(x, ns, st, b, v);
        let ar = val(ns, b.q, m.g@[7]);
        &&& sp_of(t, a) == b.lay.rsp - x.d + 8
        &&& t.funs[c.f as int].area matches Some(k) ==> tv(t, a, site(t, a).area) == ar && area_right(fun(t, a), x, b, ar, k)
    }),
{
    let vs = next_vars(ns, b.q, x.ids@);
    lemma_area_vals(t, we, c, x, ns, m, st, b);
    assert(vars_at(ns, b.q, x.ids@) == q_of(vs));
}

proof fn lemma_area_vals(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk)
    requires
        sizes(t, c, x, m, st), parts(t, c, x, ns, b.q, m, st), footing(t, we, t.sites[x.t as int].f as nat, b), val(ns, b.q, m.g@[4]) == b.lay.rsp - x.d, b.q.vars[V_RSP as int] == b.lay.rsp,
    ensures ({
        let (s, u, ar) = (t.sites[x.t as int], t.funs[t.sites[x.t as int].f as int], val(ns, b.q, m.g@[7]));
        &&& val(s.a.ns@, vars_at(ns, b.q, x.ids@), s.m.g@[4]) == b.lay.rsp - x.d + 8 && c.f == s.to
        &&& t.funs[c.f as int].area matches Some(k) ==> val(s.a.ns@, vars_at(ns, b.q, x.ids@), s.area) == ar && area_right(u, x, b, ar, k)
    }),
{
    hide(sizes);
    hide(parts);
    hide(footing);
    hide(area_right);
    lemma_area_parts(t, c, x, ns, m, st, b.q);
    lemma_area_top(t, we, t.sites[x.t as int].f as nat, b);
    if let Some(k) = t.funs[c.f as int].area { lemma_area_in(t.funs[t.sites[x.t as int].f as int], x, b, val(ns, b.q, m.g@[7]), k); }
}

/// A byte lent.
proof fn lemma_lent(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p),
    ensures
        sp_of(t, act_of(x, ns, st, b, v)) == b.lay.rsp - x.d + 8,
        forall|y: u64| #[trigger] lent(t, act_of(x, ns, st, b, v), y) ==> lent_right(t.funs[t.sites[x.t as int].f as int], x, b, y),
{
    let a = act_of(x, ns, st, b, v);
    lemma_area(t, we, c, x, ns, m, st, b, v, p);
    assert forall|y: u64| #[trigger] lent(t, a, y) implies lent_right(t.funs[t.sites[x.t as int].f as int], x, b, y) by {
        let ar = val(ns, b.q, m.g@[7]);
        assert(ar <= y < ar + t.funs[c.f as int].area->Some_0);
    }
}

/// Its slots are its own.
proof fn lemma_act_slots(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p),
    ensures ({ let a = act_of(x, ns, st, b, v); forall|i: int| 0 <= i < site(t, a).m.stk@.len() ==> slot_apart(t, a, #[trigger] site(t, a).m.stk@[i]) }),
{
    let a = act_of(x, ns, st, b, v);
    lemma_lent(t, we, c, x, ns, m, st, b, v, p);
    lemma_area(t, we, c, x, ns, m, st, b, v, p);
    assert forall|i: int| 0 <= i < site(t, a).m.stk@.len() implies slot_apart(t, a, #[trigger] site(t, a).m.stk@[i]) by {}
}

/// The area is where the function's own is, and that is lent to it.
proof fn lemma_act_area(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p),
    ensures ({
        let a = act_of(x, ns, st, b, v);
        a.vs[V_GPR + 7] == b.q.vars[V_GPR + 7] && forall|i: int| 0 <= i < site(t, a).kept@.len() ==> kept_size(t.funs[t.sites[x.t as int].f as int], t.funs[c.f as int], x, #[trigger] site(t, a).kept@[i])
    }),
{
    assert(next_vars(ns, b.q, x.ids@)[V_GPR + 7] == b.q.vars[V_GPR + 7]);
}

/// One of the slots.
proof fn lemma_kept_one(t: Tab, we: We, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, k: Slot)
    requires ({
        let a = act_of(x, ns, st, b, v);
        let (u, u2, ar, r7) = (t.funs[t.sites[x.t as int].f as int], t.funs[t.sites[x.t as int].to as int], val(ns, b.q, m.g@[7]), b.q.vars[V_GPR + 7]);
        &&& sp_of(t, a) == b.lay.rsp - x.d + 8 && b.lay.rsp + 8 <= u64::MAX && a.vs[V_GPR + 7] == r7 && kept_size(u, u2, x, k)
        &&& u2.area matches Some(k) ==> tv(t, a, site(t, a).area) == ar && area_right(fun(t, a), x, b, ar, k)
        &&& forall|y: u64| #[trigger] lent(t, a, y) ==> lent_right(u, x, b, y)
        &&& u.area matches Some(n) ==> r7 + n <= u64::MAX
        &&& forall|x: u64| #[trigger] b.lent.contains(x) <==> (u.area matches Some(n) && r7 <= x < r7 + n)
        &&& forall|x: u64| #[trigger] b.lent.contains(x) ==> x >= b.lay.rsp + 8
    }),
    ensures kept_apart(t, act_of(x, ns, st, b, v), k),
{
    let a = act_of(x, ns, st, b, v);
    assert forall|y: u64| kept_at(a, k) <= y < kept_at(a, k) + k.n implies !#[trigger] lent(t, a, y) by {
        assert(b.lent.contains(y));
        if lent(t, a, y) { assert(lent_right(t.funs[t.sites[x.t as int].f as int], x, b, y)); }
    }
}

/// What it wrote to its area is its own.
proof fn lemma_act_kept(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p),
    ensures ({ let a = act_of(x, ns, st, b, v); forall|i: int| 0 <= i < site(t, a).kept@.len() ==> kept_apart(t, a, #[trigger] site(t, a).kept@[i]) }),
{
    let (a, f) = (act_of(x, ns, st, b, v), t.sites[x.t as int].f as nat);
    lemma_lent(t, we, c, x, ns, m, st, b, v, p);
    lemma_area(t, we, c, x, ns, m, st, b, v, p);
    lemma_area_top(t, we, f, b);
    lemma_act_area(t, we, c, x, ns, m, st, b, v, p);
    assert forall|i: int| 0 <= i < site(t, a).kept@.len() implies kept_apart(t, a, #[trigger] site(t, a).kept@[i]) by {
        lemma_kept_one(t, we, x, ns, m, st, b, v, site(t, a).kept@[i]);
    }
}

/// The bytes of the area are where the machine's writes put them.
pub proof fn lemma_area_bytes(t: Tab, we: We, f: nat, ns: Seq<Node>, b: Bk, m: MS, s: MState, o: int, n: nat)
    requires
        begun(t, we, f, b), mem_now(ns, b.q, b.lay, b.s0, m.log@, s), t.funs[f as int].area matches Some(z) && 0 <= o && o + n <= z,
    ensures le_bytes(lmem(ns, b.q, m.log@), wrap(b.q.vars[V_GPR + 7] + o), n) == le_bytes(s.mem, wrap(b.q.vars[V_GPR + 7] + o), n),
{
    assert(footing(t, we, f, b)) by { reveal(begun); }
    reveal(stands);
    let p = wrap(b.q.vars[V_GPR + 7] + o);
    assert forall|k: int| 0 <= k < n implies lmem(ns, b.q, m.log@)[#[trigger] wrap(p + k)] == s.mem[wrap(p + k)] by {
        let x = wrap(p + k);
        assert(x == b.q.vars[V_GPR + 7] + o + k);
        assert(b.lent.contains(x));
    }
    crate::mem_run::lemma_le_same(lmem(ns, b.q, m.log@), s.mem, p, n);
}

/// The machine's memory has it.
pub open spec fn kept_now(t: Tab, x: Ent, ns: Seq<Node>, st: SSt, b: Bk, v: Vw, mem: Map<u64, u8>) -> bool {
    let a = act_of(x, ns, st, b, v);
    &&& forall|i: int| 0 <= i < site(t, a).kept@.len() ==> kept_held(t, a, mem, #[trigger] site(t, a).kept@[i])
    &&& forall|i: int| 0 <= i < site(t, a).bare@.len() ==> bare_held(t, a, mem, #[trigger] site(t, a).bare@[i])
}

proof fn lemma_kept_now(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p), begun(t, we, t.sites[x.t as int].f as nat, b), mem_now(ns, b.q, b.lay, b.s0, m.log@, p.s),
    ensures kept_now(t, x, ns, st, b, v, p.s.mem),
{
    let (a, f) = (act_of(x, ns, st, b, v), t.sites[x.t as int].f as nat);
    assert(a.vs[V_GPR + 7] == b.q.vars[V_GPR + 7]) by { assert(next_vars(ns, b.q, x.ids@)[V_GPR + 7] == b.q.vars[V_GPR + 7]); }
    assert forall|i: int| 0 <= i < site(t, a).kept@.len() implies kept_held(t, a, p.s.mem, #[trigger] site(t, a).kept@[i]) by {
        let k = site(t, a).kept@[i];
        assert(kept_size(t.funs[f as int], t.funs[c.f as int], x, k));
        assert(kept_same(site(t, a).a.ns@, vars_at(ns, b.q, x.ids@), k, ns, b.q, m.log@));
        lemma_area_bytes(t, we, f, ns, b, m, p.s, k.off as int, k.n as nat);
    }
    crate::ef_bared::lemma_bare_now(t, we, c, x, ns, m, st, b, v, p);
}

/// The caller waits as the table says.
proof fn lemma_act(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p),
    ensures act_ok(t, act_of(x, ns, st, b, v)),
{
    reveal(act_ok);
    let a = act_of(x, ns, st, b, v);
    lemma_lent(t, we, c, x, ns, m, st, b, v, p);
    assert(mark_ok(v, st, p.c.stk, b.low.len()));
    lemma_act_slots(t, we, c, x, ns, m, st, b, v, p);
    lemma_act_kept(t, we, c, x, ns, m, st, b, v, p);
    crate::ef_bared::lemma_act_bare(t, we, c, x, ns, m, st, b, v, p);
    assert forall|i: int| 0 <= i < a.ob.len() implies a.from <= #[trigger] a.ob[i] < a.len by { assert(x.ps@[i] < st.mark.1); assert(v.ob[x.ps@[i] as int] >= b.since); }
}

/// What the caller may read is in words that are mapped whole.
proof fn lemma_reads_full(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt, y: u64)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p), b.q.may.contains((y, false)),
    ensures p.s.mem.dom().contains(y), full(p.s.mem.dom(), y),
{
    hide(footing);
    hide(mir_ok);
    let f = t.sites[x.t as int].f as nat;
    assert(mem_rel(b.lay, b.s0, p.s));
    crate::ef_cut::lemma_reads(t, we, f, b, y);
}

/// Its frame holds what the site says.
proof fn lemma_act_mem(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p), le_bytes(p.s.mem, b.lay.rsp, 8) == b.lay.ret, kept_now(t, x, ns, st, b, v, p.s.mem),
    ensures act_mem(t, act_of(x, ns, st, b, v), p.s.mem),
{
    reveal(act_mem);
    let (a, s) = (act_of(x, ns, st, b, v), t.sites[x.t as int]);
    assert forall|i: int| 0 <= i < s.m.stk@.len() implies {
        let k = #[trigger] s.m.stk@[i];
        le_bytes(p.s.mem, (a.lay.rsp - k.off) as u64, k.n as nat) == tv(t, a, k.t)
    } by { assert(slot_same(s.a.ns@, vars_at(ns, b.q, x.ids@), s.m.stk@[i], ns, b.q, m.stk@)); }
    assert forall|i: int| 0 <= i < s.cans@.len() implies mapped(p.s.mem, tv(t, a, (#[trigger] s.cans@[i]).t), s.cans@[i].n) by {
        assert(crate::ef_cans::rd_ok(s.a.ns@, vars_at(ns, b.q, x.ids@), s.cans@[i], now(ns, b.q, m.log@)));
        let z = tv(t, a, s.cans@[i].t);
        assert forall|y: u64| z <= y < z + s.cans@[i].n implies #[trigger] p.s.mem.dom().contains(y) && full(p.s.mem.dom(), y) by { lemma_reads_full(t, we, c, x, ns, m, st, b, v, p, y); }
    }
}

/// Its activations of MIR and its private objects are as the site says, and the result goes where the site says.
proof fn lemma_act_mir(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p),
    ensures ({
        let a = act_of(x, ns, st, b, v);
        act_mir(t, a, b.kn, v.mem, v.l, p.c.stk) && act_dest(t, a, b.kn, v.mem, v.l, back_of(p.c.stk, b.low.len() + site(t, a).st.frs@.len()))
    }),
{
    reveal(act_mir);
    let (a, s) = (act_of(x, ns, st, b, v), t.sites[x.t as int]);
    let (sa, r1, n, lo) = (s.a.ns@, vars_at(ns, b.q, x.ids@), s.st.frs@.len() as int, b.low.len());
    assert forall|i: int, z: int| 0 <= i < a.lo && 0 <= z < p.c.stk[i].locs.len() implies #[trigger] p.c.stk[i].locs[z] < a.from by { assert(p.c.stk.take(lo as int)[i] == b.low[i]); }
    assert(vals_same(sa, r1, r1));
    assert(a.vs == r1.vars);
    assert(vw(b.kn, v.mem, v.l, a) == v_next(v, x.ps@));
    assert forall|i: int| 0 <= i < n implies a.lo + i < p.c.stk.len() && fr_ok(v_next(v, x.ps@), sa, r1, #[trigger] s.st.frs@[i], p.c.stk[a.lo + i]) by {
        assert(fr_ok(v, ns, b.q, st.frs@[i], p.c.stk[lo + i]) && fr_same(sa, r1, s.st.frs@[i], ns, b.q, st.frs@[i], x.ps@));
        lemma_fr_next(v, x.ps@, sa, r1, r1, s.st.frs@[i], ns, b.q, st.frs@[i], p.c.stk[lo + i]);
    }
    lemma_obs_next(v, x.ps@, sa, r1, r1, s.st, ns, b.q, st);
    lemma_owned(v, v_next(v, x.ps@));
    assert(fr_ok(v, ns, b.q, st.frs@[n], p.c.stk[lo + n]));
}

/// No object that others may see has a byte in the places of `Site::bare`.
pub open spec fn bare_free(t: Tab, a: Act, mem: Mem, l: Lie) -> bool { forall|k: nat, y: u64| #[trigger] on_obj(mem, l, k, y) ==> !bared(t, a, y) }

/// What others may write of its frame.
proof fn lemma_act_clear(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires
        enters_x(t, we, c, x, ns, m, st, b, v, p), bare_free(t, act_of(x, ns, st, b, v), v.mem, v.l),
        forall|k: nat, y: u64| #[trigger] on_obj(v.mem, v.l, k, y) && we.floor <= y < b.lay.rsp + 8 ==> k >= b.since && y < b.lay.rsp,
    ensures act_clear(t, act_of(x, ns, st, b, v), v.mem, v.l),
{
    let (a, u) = (act_of(x, ns, st, b, v), t.funs[t.sites[x.t as int].f as int]);
    assert(m.hs@ == u.hs@) by { reveal(sizes); }
    assert(x.d <= u.g.stk && we.floor + x.d <= b.lay.rsp) by { reveal(sizes); reveal(stands); }
    lemma_lent(t, we, c, x, ns, m, st, b, v, p);
    assert forall|k: nat, y: u64| #[trigger] on_obj(v.mem, v.l, k, y) implies
        (zone(t, a, y) ==> k >= a.from && on_zone(t, a, v.mem, k, y)) && (a.given.contains(y) ==> k >= a.from && (fun(t, a).sees || (k >= a.len && lent(t, a, y)))) && !bared(t, a, y) by {
        assert(b.q.may.contains((y, false)));
        if v.mem.objs[k as int].wr { assert(b.q.may.contains((y, true))); }
        if zone(t, a, y) && y < b.lay.rsp { assert(own(b.lay, y)); }
    }
    reveal(act_clear);
}

// ---- the callee ----

/// The callee's variables.
proof fn lemma_vars_in(ns: Seq<Node>, q: Rho, m: MS, ret: u64, args: Seq<usize>, ids: Seq<usize>)
    ensures ({
        let vs = entry_vars(ns, q, m, ret, args, ids);
        &&& vs.len() == V_CUT + ids.len() && vs[V_BASE as int] == q.vars[V_BASE as int] && vs[V_FS as int] == q.vars[V_FS as int] && vs[V_RET as int] == ret && vs[V_RSP as int] == val(ns, q, m.g@[4])
        &&& forall|r: int| 0 <= r < 16 ==> #[trigger] vs[V_GPR + r] == val(ns, q, m.g@[r])
        &&& forall|k: int| 0 <= k < V_CUT - V_ARG && k < args.len() ==> #[trigger] vs[V_ARG + k] == val(ns, q, args[k])
    }),
{
}

/// The callee's arguments on the stack are words of the caller's frame, below its return address.
proof fn lemma_args_low(u: Fun, u2: Fun, s: Site, x: Ent, m: MS)
    requires args_sent(u2, s, x, m), forall|k: int| 0 <= k < s.m.stk@.len() ==> n_ok((#[trigger] s.m.stk@[k]).n) && inside(u, x.d, s.m.stk@[k].off, s.m.stk@[k].n as u64),
    ensures x.args@.len() > 0 ==> 8 + 8 * x.args@.len() <= x.d,
{
    if x.args@.len() > 0 {
        let k = x.args@.len() - 1;
        assert(arg_there(s, x, m, k));
        let j = choose|j: int| #[trigger] arg_slot(s.m.stk@, x.d as int, k, j);
        assert(n_ok(s.m.stk@[j].n));
    }
}

/// One of them is what the site has in a slot.
proof fn lemma_arg_link(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt, k: int)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p), 0 <= k < x.args@.len(),
    ensures arg_kept(t, act_of(x, ns, st, b, v), lay_in(t, x, ns, b).args, k),
{
    let (s, r1) = (t.sites[x.t as int], vars_at(ns, b.q, x.ids@));
    lemma_arg_open(t, we, c, x, ns, m, st, b, v, p, k);
    assert(held(ns, b.q, m, b.lay.rsp, p.s.mem)) by { lemma_held(ns, b.q, b.lay, b.s0, m, p.s); }
    lemma_arg_slot(s, x, ns, b.q, r1, m, b.lay.rsp, p.s.mem, k);
    lemma_arg_at(t, x, ns, m, st, b, v, k);
}

proof fn lemma_arg_open(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt, k: int)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p), 0 <= k < x.args@.len(),
    ensures ({
        let (s, r1) = (t.sites[x.t as int], vars_at(ns, b.q, x.ids@));
        &&& arg_there(s, x, m, k) && val(s.a.ns@, r1, s.m.g@[4]) == b.lay.rsp - x.d + 8 && msim(ns, b.q, b.lay, b.s0, m, p.s)
        &&& forall|j: int| 0 <= j < s.m.stk@.len() ==> #[trigger] slot_same(s.a.ns@, r1, s.m.stk@[j], ns, b.q, m.stk@)
    }),
{
    hide(footing);
    hide(mir_ok);
    hide(deeper);
    hide(msim);
}

proof fn lemma_held(ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, m: MS, s: MState)
    requires msim(ns, q, lay, s0, m, s),
    ensures held(ns, q, m, lay.rsp, s.mem),
{
}

proof fn lemma_arg_at(t: Tab, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, k: int)
    requires
        0 <= k < x.args@.len(), val(t.sites[x.t as int].a.ns@, vars_at(ns, b.q, x.ids@), t.sites[x.t as int].m.g@[4]) == b.lay.rsp - x.d + 8,
        exists|j: int| #[trigger] arg_slot(t.sites[x.t as int].m.stk@, x.d as int, k, j) && val(t.sites[x.t as int].a.ns@, vars_at(ns, b.q, x.ids@), t.sites[x.t as int].m.stk@[j].t) == val(ns, b.q, x.args@[k]),
    ensures arg_kept(t, act_of(x, ns, st, b, v), lay_in(t, x, ns, b).args, k),
{
    let (a, s, r1) = (act_of(x, ns, st, b, v), t.sites[x.t as int], vars_at(ns, b.q, x.ids@));
    let j = choose|j: int| #[trigger] arg_slot(s.m.stk@, x.d as int, k, j) && val(s.a.ns@, r1, s.m.stk@[j].t) == val(ns, b.q, x.args@[k]);
    assert(tv(t, a, s.m.stk@[j].t) == lay_in(t, x, ns, b).args[k]);
    assert(arg_slot(site(t, a).m.stk@, a.lay.rsp - sp_of(t, a) + 8, k, j));
}

/// The slots of the node are what the memory has.
spec fn held(ns: Seq<Node>, q: Rho, m: MS, rsp: u64, mem: Map<u64, u8>) -> bool {
    forall|i: int| 0 <= i < m.stk@.len() ==> le_bytes(mem, (rsp - (#[trigger] m.stk@[i]).off) as u64, m.stk@[i].n as nat) == val(ns, q, m.stk@[i].t)
}

proof fn lemma_arg_slot(s: Site, x: Ent, ns: Seq<Node>, q: Rho, r1: Rho, m: MS, rsp: u64, mem: Map<u64, u8>, k: int)
    requires arg_there(s, x, m, k), held(ns, q, m, rsp, mem), forall|j: int| 0 <= j < s.m.stk@.len() ==> #[trigger] slot_same(s.a.ns@, r1, s.m.stk@[j], ns, q, m.stk@),
    ensures exists|j: int| #[trigger] arg_slot(s.m.stk@, x.d as int, k, j) && val(s.a.ns@, r1, s.m.stk@[j].t) == val(ns, q, x.args@[k]),
{
    let j = choose|j: int| #[trigger] arg_slot(s.m.stk@, x.d as int, k, j);
    let i = choose|i: int| #[trigger] arg_slot(m.stk@, x.d as int, k, i) && m.stk@[i].t == x.args@[k];
    let kj = s.m.stk@[j];
    assert(slot_same(s.a.ns@, r1, kj, ns, q, m.stk@));
    let h = choose|h: int| 0 <= h < m.stk@.len() && (#[trigger] m.stk@[h]).off == kj.off && m.stk@[h].n == kj.n && val(ns, q, m.stk@[h].t) == val(s.a.ns@, r1, kj.t);
    assert(m.stk@[i].off == m.stk@[h].off);
}

/// They are what the site has in its slots.
proof fn lemma_args_link(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p),
    ensures ({
        let args = lay_in(t, x, ns, b).args;
        args.len() == argc(t.funs[c.f as int].g.gs@) && forall|k: int| 0 <= k < args.len() ==> #[trigger] arg_kept(t, act_of(x, ns, st, b, v), args, k)
    }),
{
    let args = lay_in(t, x, ns, b).args;
    assert forall|k: int| 0 <= k < args.len() implies #[trigger] arg_kept(t, act_of(x, ns, st, b, v), args, k) by { lemma_arg_link(t, we, c, x, ns, m, st, b, v, p, k); }
}

/// The caller waits for the callee.
proof fn lemma_link(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p),
    ensures link(t, act_of(x, ns, st, b, v), me(c.f as nat, b_in(t, x, ns, m, st, b, v, p))),
{
    reveal(link);
    let (a, s, b2) = (act_of(x, ns, st, b, v), t.sites[x.t as int], b_in(t, x, ns, m, st, b, v, p));
    lemma_vars_in(ns, b.q, m, b2.lay.ret, x.args@, x.ids2@);
    lemma_area(t, we, c, x, ns, m, st, b, v, p);
    lemma_args_link(t, we, c, x, ns, m, st, b, v, p);
    assert(b2.low.len() == b.low.len() + s.st.frs@.len());
    assert forall|r: int| 0 <= r < 16 && saved(r) implies b2.q.vars[V_GPR + r] == tv(t, a, #[trigger] s.m.g@[r]) by {}
}

proof fn lemma_rooted_in(t: Tab, acts: Seq<Act>, a: Act, u: Up, u2: Up)
    requires chain(t, acts, u), site(t, a).f == u.f, a.lo == u.lo, a.lay == u.lay, since_ok(acts, a.from), a.given == lent_of(t, acts),
    ensures rooted(t, acts.push(a), u2),
{
    let all = acts.push(a);
    assert(rooted(t, acts, u)) by { reveal(chain); }
    reveal(rooted);
    assert(above(t, all, u2, -1).f == above(t, acts, u, -1).f && above(t, all, u2, -1).lo == above(t, acts, u, -1).lo);
    assert forall|i: int| 0 <= i < all.len() implies since_ok(all.take(i), (#[trigger] all[i]).from) && all[i].given == lent_of(t, all.take(i)) by {
        if i < acts.len() { assert(all[i] == acts[i]); assert(all.take(i) =~= acts.take(i)); } else { assert(all.take(i) =~= acts); }
    }
}

/// The chain with the caller.
proof fn lemma_chain_in(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt, acts: Seq<Act>)
    requires
        enters_x(t, we, c, x, ns, m, st, b, v, p), chain(t, acts, me(t.sites[x.t as int].f as nat, b)), b.lent == lent_of(t, acts), since_ok(acts, b.since),
        forall|i: int, y: u64| 0 <= i < acts.len() && #[trigger] acts[i].given.contains(y) ==> acts[i].lay.rsp + 8 <= y,
    ensures chain(t, acts.push(act_of(x, ns, st, b, v)), me(c.f as nat, b_in(t, x, ns, m, st, b, v, p))),
{
    let (a, u, u2) = (act_of(x, ns, st, b, v), me(t.sites[x.t as int].f as nat, b), me(c.f as nat, b_in(t, x, ns, m, st, b, v, p)));
    let (n, all) = (acts.len() as int, acts.push(a));
    lemma_act(t, we, c, x, ns, m, st, b, v, p);
    lemma_link(t, we, c, x, ns, m, st, b, v, p);
    lemma_lent(t, we, c, x, ns, m, st, b, v, p);
    lemma_same_link(t, acts, u, up_of(t, a));
    assert(a.len >= b.since) by { assert(v.ob[st.mark.1 as int] >= b.since); }
    if n > 0 { lemma_below(t, acts, u); }
    lemma_rooted_in(t, acts, a, u, u2);
    reveal(chain);
    assert forall|i: int| 0 <= i < all.len() implies #[trigger] act_ok(t, all[i]) && link(t, all[i], above(t, all, u2, i)) by {
        if i < n { assert(linked(t, acts, up_of(t, a), i)); assert(above(t, all, u2, i) == above(t, acts, up_of(t, a), i)); }
    }
    assert forall|i: int, j: int| 0 <= i < j < all.len() implies (#[trigger] all[i]).len <= (#[trigger] all[j]).len && all[j].lay.rsp + 8 <= sp_of(t, all[i]) by {
        if j == n { assert(i == n - 1 || (acts[i].len <= acts[n - 1].len && acts[n - 1].lay.rsp + 8 <= sp_of(t, acts[i]))); }
    }
    lemma_lent_on(t, x, b, acts, a, u);
}

/// What the caller lends lies in its own frame, or was lent to it.
proof fn lemma_lent_on(t: Tab, x: Ent, b: Bk, acts: Seq<Act>, a: Act, u: Up)
    requires
        chain(t, acts, u), u.lay == b.lay, b.lent == lent_of(t, acts), a.lay == b.lay, a.given == b.lent, forall|y: u64| #[trigger] lent(t, a, y) ==> lent_right(fun(t, a), x, b, y),
        forall|i: int| 0 <= i < acts.len() ==> b.lay.rsp + 8 <= sp_of(t, #[trigger] acts[i]), forall|i: int, y: u64| 0 <= i < acts.len() && #[trigger] acts[i].given.contains(y) ==> acts[i].lay.rsp + 8 <= y,
    ensures
        forall|i: int, j: int, y: u64| 0 <= i < j < acts.len() + 1 && #[trigger] lent(t, acts.push(a)[j], y) && #[trigger] zone(t, acts.push(a)[i], y) ==> lent(t, acts.push(a)[i], y),
        forall|i: int, j: int, y: u64| 0 <= i < j < acts.len() + 1 && #[trigger] lent(t, acts.push(a)[j], y) && #[trigger] acts.push(a)[i].given.contains(y) ==> lent(t, acts.push(a)[i], y),
{
    let (n, all) = (acts.len() as int, acts.push(a));
    reveal(chain);
    assert forall|i: int, j: int, y: u64| 0 <= i < j < all.len() && #[trigger] lent(t, all[j], y) && #[trigger] zone(t, all[i], y) implies lent(t, all[i], y) by {
        if j == n {
            assert(lent_right(fun(t, a), x, b, y));
            assert(b.lay.rsp + 8 <= sp_of(t, acts[i]));
            assert(b.lent.contains(y));
            assert(lent(t, acts[n - 1], y));
            if i < n - 1 { assert(lent(t, acts[i], y)); }
        }
    }
    assert forall|i: int, j: int, y: u64| 0 <= i < j < all.len() && #[trigger] lent(t, all[j], y) && #[trigger] all[i].given.contains(y) implies lent(t, all[i], y) by {
        if j == n {
            assert(lent_right(fun(t, a), x, b, y));
            assert(b.lay.rsp + 8 <= sp_of(t, acts[i]) && sp_of(t, acts[i]) <= acts[i].lay.rsp + 8) by { lemma_zones(t, acts, u, i); }
            assert(b.lent.contains(y));
            assert(lent(t, acts[n - 1], y));
            if i < n - 1 { assert(lent(t, acts[i], y)); }
        }
    }
}

spec fn linked(t: Tab, acts: Seq<Act>, u: Up, i: int) -> bool { act_ok(t, acts[i]) && link(t, acts[i], above(t, acts, u, i)) }

/// Every link of the chain, with `u2` in the place of `u`.
proof fn lemma_same_link(t: Tab, acts: Seq<Act>, u: Up, u2: Up)
    requires chain(t, acts, u), u2 == (Up { vs: u2.vs, ..u }), forall|i: int| 0 <= i < V_CUT ==> #[trigger] u2.vs[i] == u.vs[i],
    ensures forall|i: int| 0 <= i < acts.len() ==> #[trigger] linked(t, acts, u2, i),
{
    reveal(chain);
    assert forall|i: int| 0 <= i < acts.len() implies #[trigger] linked(t, acts, u2, i) by {
        assert(act_ok(t, acts[i]));
        assert(link(t, acts[i], above(t, acts, u, i)));
        lemma_link_up(t, acts[i], u, u2);
    }
}

/// The frame of `u` lies below all of the chain.
proof fn lemma_below(t: Tab, acts: Seq<Act>, u: Up)
    requires chain(t, acts, u), acts.len() > 0,
    ensures forall|i: int| 0 <= i < acts.len() ==> u.lay.rsp + 8 <= sp_of(t, #[trigger] acts[i]),
{
    assert forall|i: int| 0 <= i < acts.len() implies u.lay.rsp + 8 <= sp_of(t, #[trigger] acts[i]) by { lemma_zones(t, acts, u, i); }
}

/// All that wait wait in the memories at the end of the piece.
proof fn lemma_waits_in(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt, acts: Seq<Act>)
    requires
        enters_x(t, we, c, x, ns, m, st, b, v, p), waits(t, acts, me(t.sites[x.t as int].f as nat, b), b.kn, v.mem, v.l, p.c.stk, p.s.mem), le_bytes(p.s.mem, b.lay.rsp, 8) == b.lay.ret,
        kept_now(t, x, ns, st, b, v, p.s.mem), bare_free(t, act_of(x, ns, st, b, v), v.mem, v.l),
        forall|k: nat, y: u64| #[trigger] on_obj(v.mem, v.l, k, y) && we.floor <= y < b.lay.rsp + 8 ==> k >= b.since && y < b.lay.rsp,
    ensures waits(t, acts.push(act_of(x, ns, st, b, v)), me(c.f as nat, b_in(t, x, ns, m, st, b, v, p)), b.kn, v.mem, v.l, p.c.stk, p.s.mem),
{
    let (a, u, u2) = (act_of(x, ns, st, b, v), me(t.sites[x.t as int].f as nat, b), me(c.f as nat, b_in(t, x, ns, m, st, b, v, p)));
    let all = acts.push(a);
    lemma_act_mem(t, we, c, x, ns, m, st, b, v, p);
    lemma_act_mir(t, we, c, x, ns, m, st, b, v, p);
    lemma_act_clear(t, we, c, x, ns, m, st, b, v, p);
    reveal(waits);
    assert forall|i: int| 0 <= i < all.len() implies {
        let a = #[trigger] all[i];
        act_mem(t, a, p.s.mem) && act_mir(t, a, b.kn, v.mem, v.l, p.c.stk) && act_clear(t, a, v.mem, v.l) && act_dest(t, a, b.kn, v.mem, v.l, back_of(p.c.stk, above(t, all, u2, i).lo))
    } by {
        if i < acts.len() { assert(all[i] == acts[i]); assert(above(t, all, u2, i).lo == above(t, acts, u, i).lo); } else { assert(above(t, all, u2, i).lo == b.low.len() + site(t, a).st.frs@.len()); }
    }
}

/// No seen object is below the caller's frame as it is during the call.
proof fn lemma_none_low(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt, k: nat, y: u64)
    requires
        enters_x(t, we, c, x, ns, m, st, b, v, p), on_obj(v.mem, v.l, k, y), we.floor <= y < b.lay.rsp - x.d + 8,
        forall|k: nat, y: u64| #[trigger] on_obj(v.mem, v.l, k, y) && we.floor <= y < b.lay.rsp + 8 ==> b.lay.rsp - b.lay.stk <= y < b.lay.rsp,
    ensures false,
{
    assert(b.q.may.contains((y, false)));
    assert(own(b.lay, y));
    assert(in_hole(m.hs@, b.lay, y));
}

/// The code is in place.
proof fn lemma_texts_in(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p),
    ensures texts(t, b_in(t, x, ns, m, st, b, v, p)),
{
    let b2 = b_in(t, x, ns, m, st, b, v, p);
    assert forall|j: int| 0 <= j < t.funs.len() implies #[trigger] text(t, b2, j) by {
        assert(text(t, b, j));
        crate::tv_mx::lemma_code(b.q.gs, b.q.may, fix_of(t, b, j), b.lay, b.s0, p.s);
        assert(fix_of(t, b2, j) == fix_of(t, b, j));
    }
}

/// The locals below are older than the callee's private objects.
proof fn lemma_old_in(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p),
    ensures ({
        let b2 = b_in(t, x, ns, m, st, b, v, p);
        &&& b2.since >= b.since && b2.low.len() == b.low.len() + t.sites[x.t as int].st.frs@.len()
        &&& forall|i: int, z: int| 0 <= i < b2.low.len() && 0 <= z < b2.low[i].locs.len() ==> #[trigger] b2.low[i].locs[z] < b2.since
    }),
{
    let (b2, s) = (b_in(t, x, ns, m, st, b, v, p), t.sites[x.t as int]);
    assert(v.ob[st.mark.1 as int] >= b.since);
    assert forall|i: int, z: int| 0 <= i < b2.low.len() && 0 <= z < b2.low[i].locs.len() implies #[trigger] b2.low[i].locs[z] < b2.since by {
        if i < b.low.len() { assert(p.c.stk.take(b.low.len() as int)[i] == b.low[i]); } else { assert(b2.low[i] == p.c.stk[b.low.len() + (i - b.low.len())]); }
    }
}

/// The callee stands.
proof fn lemma_stands_in(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p),
    ensures ({ let b2 = b_in(t, x, ns, m, st, b, v, p); stands(t, we, c.f as nat, b2.lay, b2.q.vars, b2.lent, b2.since, times(b2.low, t.funs[c.f as int].inst as nat)) }),
{
    reveal(stands);
    let (a, b2, s) = (act_of(x, ns, st, b, v), b_in(t, x, ns, m, st, b, v, p), t.sites[x.t as int]);
    lemma_area(t, we, c, x, ns, m, st, b, v, p);
    lemma_lent(t, we, c, x, ns, m, st, b, v, p);
    lemma_vars_in(ns, b.q, m, b2.lay.ret, x.args@, x.ids2@);
    lemma_args_low(t.funs[s.f as int], t.funs[c.f as int], s, x, m);
    assert forall|y: u64| #[trigger] b2.lent.contains(y) implies b2.lay.rsp + 8 <= y < we.top by { assert(lent_right(t.funs[s.f as int], x, b, y)); }
}

/// So do all that wait, the caller among them.
proof fn lemma_stood_in(t: Tab, we: We, acts: Seq<Act>, a: Act)
    requires all_stood(t, we, acts), stands(t, we, site(t, a).f as nat, a.lay, a.vs, a.given, a.from, a.c), rds_off(t, we, a),
    ensures all_stood(t, we, acts.push(a)),
{
    let all = acts.push(a);
    assert forall|i: int| 0 <= i < all.len() implies #[trigger] stood(t, we, all, i) by {
        if i < acts.len() { assert(stood(t, we, acts, i)); assert(all.take(i) =~= acts.take(i)); } else { assert(all.take(i) =~= acts); }
    }
}

/// No seen object is on the callee's stack.
proof fn lemma_deep_in(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires
        enters_x(t, we, c, x, ns, m, st, b, v, p),
        forall|k: nat, y: u64| #[trigger] on_obj(v.mem, v.l, k, y) && we.floor <= y < b.lay.rsp + 8 ==> b.lay.rsp - b.lay.stk <= y < b.lay.rsp,
    ensures deep(we, b_in(t, x, ns, m, st, b, v, p)),
{
    let b2 = b_in(t, x, ns, m, st, b, v, p);
    assert forall|k: nat, y: u64| #[trigger] on_obj(b2.mem0, b2.l0, k, y) && we.floor <= y < b2.lay.rsp + 8 implies k >= b2.since && b2.lay.rsp - b2.lay.stk <= y < b2.lay.rsp by {
        lemma_none_low(t, we, c, x, ns, m, st, b, v, p, k, y);
    }
}

/// The callee's stack is there, and what it begins with is the caller's.
proof fn lemma_there_facts(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p), mem_rep(b.kn, v.mem, v.l, p.s),
    ensures ({
        let b2 = b_in(t, x, ns, m, st, b, v, p);
        let hs = t.funs[t.sites[x.t as int].to as int].hs@;
        &&& we.floor % 8 == 0 && we.top % 8 == 0 && we.floor <= b2.lay.rsp <= we.top && b2.floor == we.floor && b2.mem0 == v.mem && b2.l0 == v.l
        &&& b2.s0 == p.s && b2.lay == lay_in(t, x, ns, b) && c.m.hs@ == hs
        &&& b2.q.may == crate::ef_cut::may_next(b2, hs, v) && b2.q.lv == crate::ef_cut::lv_next(b2, hs) && mem_rep(v.kn, v.mem, v.l, b2.s0)
        &&& forall|y: u64| #[trigger] b2.lent.contains(y) ==> b2.lay.rsp + 8 <= y < we.top
        &&& crate::ef_cut::stack_there(we, b2.s0)
    }),
{
    hide(mem_rep);
    hide(mir_ok);
    let (b2, s) = (b_in(t, x, ns, m, st, b, v, p), t.sites[x.t as int]);
    assert(b.kn == v.kn) by { reveal(mir_ok); }
    assert(mem_rel(b.lay, b.s0, p.s));
    lemma_area(t, we, c, x, ns, m, st, b, v, p);
    lemma_stands_in(t, we, c, x, ns, m, st, b, v, p);
    assert(we.floor % 8 == 0 && we.top % 8 == 0 && forall|y: u64| #[trigger] b2.lent.contains(y) ==> b2.lay.rsp + 8 <= y < we.top) by { reveal(stands); }
    assert forall|y: u64| we.floor <= y < we.top implies #[trigger] b2.s0.wr.contains(y) && b2.s0.mem.dom().contains(y) by { assert(b.s0.wr.contains(y)); }
}

/// Nothing that others may see is where the callee's arguments are, and it is not lent.
pub open spec fn lone_in(t: Tab, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt) -> bool {
    let b2 = b_in(t, x, ns, m, st, b, v, p);
    &&& forall|y: u64| sent(b2.lay, y as int) ==> !#[trigger] b2.lent.contains(y)
    &&& forall|k: nat, y: u64| #[trigger] on_obj(v.mem, v.l, k, y) ==> !sent(b2.lay, y as int)
}

/// The callee's arguments on the stack are in place, and apart from what others may see.
proof fn lemma_args_up(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires
        enters_x(t, we, c, x, ns, m, st, b, v, p), le_bytes(p.s.mem, b.lay.rsp, 8) == b.lay.ret, kept_now(t, x, ns, st, b, v, p.s.mem), bare_free(t, act_of(x, ns, st, b, v), v.mem, v.l),
        forall|k: nat, y: u64| #[trigger] on_obj(v.mem, v.l, k, y) && we.floor <= y < b.lay.rsp + 8 ==> k >= b.since && y < b.lay.rsp,
    ensures args_in(lay_in(t, x, ns, b), p.s), lone_in(t, x, ns, m, st, b, v, p),
{
    let (a, b2) = (act_of(x, ns, st, b, v), b_in(t, x, ns, m, st, b, v, p));
    let u2 = me(c.f as nat, b2);
    lemma_act(t, we, c, x, ns, m, st, b, v, p);
    lemma_link(t, we, c, x, ns, m, st, b, v, p);
    lemma_act_mem(t, we, c, x, ns, m, st, b, v, p);
    lemma_act_clear(t, we, c, x, ns, m, st, b, v, p);
    lemma_zone_there(t, we, c, x, ns, m, st, b, v, p);
    lemma_sent(t, a, u2, p.s);
    lemma_sent_lone(t, a, u2, v.mem, v.l);
}

proof fn lemma_zone_there(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p),
    ensures forall|y: u64| #[trigger] zone(t, act_of(x, ns, st, b, v), y) ==> p.s.mem.dom().contains(y),
{
    hide(enters_x);
    let a = act_of(x, ns, st, b, v);
    lemma_sp_out(t, we, c, x, ns, m, st, b, v, p);
    lemma_stack_mem(t, we, c, x, ns, m, st, b, v, p);
    assert forall|y: u64| #[trigger] zone(t, a, y) implies p.s.mem.dom().contains(y) by { assert(we.floor <= y < we.top); }
}

/// How deep the call is, and what of the stack is the run's.
proof fn lemma_room(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, p: Pt)
    requires sizes(t, c, x, m, st), footing(t, we, t.sites[x.t as int].f as nat, b), we.floor + x.d + t.funs[c.f as int].g.stk <= b.lay.rsp, b.lay.rsp + 8 <= we.top,
    ensures t.sites[x.t as int].to == c.f, x.d % 16 == 0, forall|y: u64| we.floor <= y < we.top ==> #[trigger] b.s0.wr.contains(y) && b.s0.mem.dom().contains(y),
{
}

proof fn lemma_sp_at(sa: Seq<Node>, r1: Rho, g: usize, rsp: u64, d: u64, sp: u64)
    requires sp == wrap(rsp - d), sp == rsp - d, rsp + 8 <= u64::MAX, val(sa, r1, g) == wrap(sp + 8),
    ensures val(sa, r1, g) == rsp - d + 8,
{
}

/// `rsp` at the callee's return address.
proof fn lemma_sp_out(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p),
    ensures sp_of(t, act_of(x, ns, st, b, v)) == b.lay.rsp - x.d + 8, we.floor + x.d <= b.lay.rsp, b.lay.rsp + 8 <= we.top,
{
    hide(footing);
    hide(mir_ok);
    hide(msim);
    hide(deeper);
    hide(sizes);
    let s = t.sites[x.t as int];
    lemma_sp_at(s.a.ns@, vars_at(ns, b.q, x.ids@), s.m.g@[4], b.lay.rsp, x.d, val(ns, b.q, m.g@[4]));
}

/// The stack is mapped.
proof fn lemma_stack_mem(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p),
    ensures forall|y: u64| we.floor <= y < we.top ==> #[trigger] p.s.mem.dom().contains(y),
{
    hide(mir_ok);
    hide(sizes);
    hide(parts);
    hide(deeper);
    assert forall|y: u64| we.floor <= y < we.top implies #[trigger] p.s.mem.dom().contains(y) by { assert(b.s0.wr.contains(y)); }
}

/// What the callee may read is free or in its holes.
proof fn lemma_may_there(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires
        enters_x(t, we, c, x, ns, m, st, b, v, p), mem_rep(b.kn, v.mem, v.l, p.s),
        forall|k: nat, y: u64| #[trigger] on_obj(v.mem, v.l, k, y) && we.floor <= y < b.lay.rsp + 8 ==> b.lay.rsp - b.lay.stk <= y < b.lay.rsp,
        lone_in(t, x, ns, m, st, b, v, p),
    ensures may_has(b_in(t, x, ns, m, st, b, v, p), t.funs[t.sites[x.t as int].to as int].hs@),
{
    hide(mem_rep);
    hide(enters_x);
    hide(b_in);
    hide(crate::ef_cut::stack_there);
    let (b2, s) = (b_in(t, x, ns, m, st, b, v, p), t.sites[x.t as int]);
    lemma_there_facts(t, we, c, x, ns, m, st, b, v, p);
    let hs = t.funs[s.to as int].hs@;
    lemma_deep_in(t, we, c, x, ns, m, st, b, v, p);
    lemma_stands_in(t, we, c, x, ns, m, st, b, v, p);
    lemma_may_in(t, we, c, x, ns, m, st, b, v, p);
    crate::ef_cut::lemma_may_free(we, b2, hs, v);
}

/// What of it is the run's.
proof fn lemma_foot_run(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p),
    ensures ({
        let b2 = b_in(t, x, ns, m, st, b, v, p);
        &&& t.sites[x.t as int].to == c.f && c.f < t.funs.len() && b2.kn == we.kn && b2.f == we.f && b2.floor == we.floor && b2.sees == t.funs[c.f as int].sees && b2.s0.mem == b2.q.mem
        &&& we.top == b2.z.rsp0 + 8 && crate::elf::loaded(we.img, b2.lay.base, b2.s0) && b2.z.ctx == ctx_of(we.img, b2.lay) && b2.lay.base == we.base && b2.l0.heap == we.heap
        &&& lv_in(b2, t.funs[c.f as int].hs@) && lv_has(b2) && b2.q.gs == t.funs[c.f as int].g.gs@ && all_words(t, we)
    }),
{
    crate::tv_callee::lemma_loaded(we.img, b.q.gs, b.q.may, b.lay, b.s0, p.s);
}

/// The stack is there to be written.
proof fn lemma_foot_wr(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p),
    ensures ({
        let b2 = b_in(t, x, ns, m, st, b, v, p);
        &&& forall|x: u64| we.floor <= x < we.top ==> #[trigger] b2.s0.wr.contains(x) && b2.s0.mem.dom().contains(x)
    }),
{
}

/// The memory as the piece leaves it.
proof fn lemma_foot_mem(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p), mem_rep(b.kn, v.mem, v.l, p.s),
    ensures ({
        let b2 = b_in(t, x, ns, m, st, b, v, p);
        &&& lone_below(b2.mem0, b2.f)
        &&& mem_rep(b2.kn, b2.mem0, b2.l0, b2.s0) && anchored(we.kn, b2.mem0, we.glob)
        &&& !we.heap ==> cold(we, b2.mem0, b2.l0)
    }),
{
    assert(calm(b, v)) by { reveal(mir_ok); }
    crate::ef_one::lemma_lone_calm(b, v, b.f);
    crate::ef_cut::lemma_anchored(b, v, we.glob);
    if !we.heap { assert(b.since >= we.f) by { reveal(stands); } crate::ef_cut::lemma_cold(we, b, v); }
}

/// The function's own stack and what is lent to it.
proof fn lemma_foot_in(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires
        enters_x(t, we, c, x, ns, m, st, b, v, p), mem_rep(b.kn, v.mem, v.l, p.s),
        forall|k: nat, y: u64| #[trigger] on_obj(v.mem, v.l, k, y) && we.floor <= y < b.lay.rsp + 8 ==> b.lay.rsp - b.lay.stk <= y < b.lay.rsp,
        lone_in(t, x, ns, m, st, b, v, p),
        b.l0.heap ==> forall|y: u64| #[trigger] on_stack(we, y) ==> !crate::alloc_rep::own(p.s, b.kn.recs, y as int) && !areas(p.s, b.kn.recs, y as int),
    ensures footing(t, we, c.f as nat, b_in(t, x, ns, m, st, b, v, p)),
{
    let (a, b2, s) = (act_of(x, ns, st, b, v), b_in(t, x, ns, m, st, b, v, p), t.sites[x.t as int]);
    let (u, u2, f2) = (t.funs[s.f as int], t.funs[s.to as int], c.f as nat);
    lemma_area(t, we, c, x, ns, m, st, b, v, p);
    lemma_lent(t, we, c, x, ns, m, st, b, v, p);
    lemma_vars_in(ns, b.q, m, b2.lay.ret, x.args@, x.ids2@);
    lemma_texts_in(t, we, c, x, ns, m, st, b, v, p);
    lemma_old_in(t, we, c, x, ns, m, st, b, v, p);
    lemma_deep_in(t, we, c, x, ns, m, st, b, v, p);
    lemma_stands_in(t, we, c, x, ns, m, st, b, v, p);
    lemma_may_there(t, we, c, x, ns, m, st, b, v, p);
    lemma_foot_run(t, we, c, x, ns, m, st, b, v, p);
    lemma_foot_wr(t, we, c, x, ns, m, st, b, v, p);
    lemma_foot_mem(t, we, c, x, ns, m, st, b, v, p);
}

/// Why a byte is in the callee's `may`.
pub open spec fn why(b2: Bk, hs: Seq<Hole>, v: Vw, y: u64, wr: bool, k: nat, a: nat) -> bool {
    ||| on_obj(v.mem, v.l, k, y) && (wr ==> v.mem.objs[k as int].wr)
    ||| b2.lent.contains(y) || in_hole(hs, b2.lay, y)
    ||| !wr && on_copy(v.kn, v.mem, k, a, y)
    ||| !wr && free(b2, y)
}

pub proof fn lemma_why(b2: Bk, b1: Bk, hs: Seq<Hole>, v: Vw, y: u64, wr: bool) -> (r: (nat, nat))
    requires may_next(b1, hs, v).contains((y, wr)), b1.lay == b2.lay, b1.lent == b2.lent, b1.floor == b2.floor, b1.s0.mem == b2.s0.mem,
    ensures why(b2, hs, v, y, wr, r.0, r.1),
{
    if exists|k: nat| #[trigger] on_obj(v.mem, v.l, k, y) && (wr ==> v.mem.objs[k as int].wr) { (choose|k: nat| #[trigger] on_obj(v.mem, v.l, k, y) && (wr ==> v.mem.objs[k as int].wr), 0) }
    else if b2.lent.contains(y) || in_hole(hs, b2.lay, y) { (0, 0) }
    else if !wr && free(b2, y) { (0, 0) }
    else { choose|k: nat, a: nat| #[trigger] on_copy(v.kn, v.mem, k, a, y) }
}

/// Such a byte is the program's, and if it may be written, not of the return address nor of an argument.
proof fn lemma_may_byte(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt, y: u64, wr: bool, k: nat, a: nat)
    requires
        enters_x(t, we, c, x, ns, m, st, b, v, p), mem_rep(b.kn, v.mem, v.l, p.s), why(b_in(t, x, ns, m, st, b, v, p), c.m.hs@, v, y, wr, k, a),
        forall|k: nat, y: u64| #[trigger] on_obj(v.mem, v.l, k, y) && we.floor <= y < b.lay.rsp + 8 ==> b.lay.rsp - b.lay.stk <= y < b.lay.rsp,
        lone_in(t, x, ns, m, st, b, v, p),
    ensures ({
        let b2 = b_in(t, x, ns, m, st, b, v, p);
        &&& p.s.mem.dom().contains(y) && (wr ==> p.s.wr.contains(y) && !(b2.lay.rsp <= y < high(b2.lay)))
        &&& own(b2.lay, y) ==> in_hole(c.m.hs@, b2.lay, y)
    }),
{
    let (b2, hs, s) = (b_in(t, x, ns, m, st, b, v, p), c.m.hs@, t.sites[x.t as int]);
    assert(b2.lay.rsp == b.lay.rsp - x.d && we.floor <= b2.lay.rsp - b2.lay.stk);
    if !wr && free(b2, y) { return; }
    if on_obj(v.mem, v.l, k, y) && (wr ==> v.mem.objs[k as int].wr) {
        assert(b.q.may.contains((y, false)) && (wr ==> b.q.may.contains((y, true))));
        if we.floor <= y < b2.lay.rsp + 8 { lemma_none_low(t, we, c, x, ns, m, st, b, v, p, k, y); }
    } else if b2.lent.contains(y) {
        lemma_lent(t, we, c, x, ns, m, st, b, v, p);
        assert(lent_right(t.funs[s.f as int], x, b, y));
        if x.ar is Frame { assert(we.floor <= y < b.lay.rsp); assert(b.s0.wr.contains(y)); } else { assert(b.q.may.contains((y, true))); }
    } else if in_hole(hs, b2.lay, y) {
        assert(we.floor <= y < b2.lay.rsp);
        assert(b.s0.wr.contains(y));
    } else {
        assert(b.q.may.contains((y, false)));
        if own(b2.lay, y) {
            assert(b.s0.wr.contains(y));
            lemma_copy_ro(b.kn, v.mem, v.l, p.s, k, a, y);
        }
    }
}

/// Nothing may write a copy of a constant.
pub proof fn lemma_copy_ro(kn: Known, mem: Mem, l: Lie, s: MState, k: nat, a: nat, y: u64)
    requires mem_rep(kn, mem, l, s), on_copy(kn, mem, k, a, y),
    ensures !s.wr.contains(y),
{
    assert(wrap(a + (y - a)) == y);
}

/// What the callee may write, and where.
#[verifier::spinoff_prover]
proof fn lemma_may_in(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires
        enters_x(t, we, c, x, ns, m, st, b, v, p), mem_rep(b.kn, v.mem, v.l, p.s),
        forall|k: nat, y: u64| #[trigger] on_obj(v.mem, v.l, k, y) && we.floor <= y < b.lay.rsp + 8 ==> b.lay.rsp - b.lay.stk <= y < b.lay.rsp,
        lone_in(t, x, ns, m, st, b, v, p),
    ensures may_ok(b_in(t, x, ns, m, st, b, v, p).q.may, lay_in(t, x, ns, b), p.s), holes_ok(c.m.hs@, b_in(t, x, ns, m, st, b, v, p).q.may, lay_in(t, x, ns, b)),
{
    let (b2, hs) = (b_in(t, x, ns, m, st, b, v, p), c.m.hs@);
    assert(hs == t.funs[t.sites[x.t as int].to as int].hs@);
    assert forall|y: u64, wr: bool| #[trigger] b2.q.may.contains((y, wr)) implies p.s.mem.dom().contains(y) && b2.q.may.contains((y, false)) && (wr ==> p.s.wr.contains(y) && !(b2.lay.rsp <= y < high(b2.lay))) by {
        let (k, a) = lemma_why(b2, b2, hs, v, y, wr);
        lemma_may_byte(t, we, c, x, ns, m, st, b, v, p, y, wr, k, a);
    }
    assert forall|y: u64| own(b2.lay, y) && #[trigger] b2.q.may.contains((y, false)) implies in_hole(hs, b2.lay, y) by {
        let (k, a) = lemma_why(b2, b2, hs, v, y, false);
        lemma_may_byte(t, we, c, x, ns, m, st, b, v, p, y, false, k, a);
    }
}

/// The return address is where the callee looks for it.
proof fn lemma_ret_in(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p), le_bytes(p.s.mem, b.lay.rsp, 8) == b.lay.ret,
    ensures lay_in(t, x, ns, b).ret == le_bytes(p.s.mem, lay_in(t, x, ns, b).rsp, 8),
{
}

proof fn lemma_even(r: u64, d: u64)
    requires d % 16 == 0, d <= r,
    ensures (r - d) % 16 == r % 16,
{
}

proof fn lemma_stack_at(we: We, lay: Layout, s0: MState, s: MState)
    requires
        s.wr == s0.wr, forall|y: u64| we.floor <= y < we.top ==> #[trigger] s.mem.dom().contains(y), forall|y: u64| we.floor <= y < we.top ==> #[trigger] s0.wr.contains(y),
        we.floor + lay.stk <= lay.rsp, lay.rsp + 8 <= we.top, lay.rsp % 16 == 8, lay.ret == le_bytes(s.mem, lay.rsp, 8),
    ensures mem_rel(lay, s, s),
{
    let lo = (lay.rsp - lay.stk) as u64;
    assert forall|k: int| 0 <= k < lay.stk implies s.wr.contains(#[trigger] wrap(lo + k)) by { assert(wrap(lo + k) == lo + k); assert(s0.wr.contains((lo + k) as u64)); }
}

/// The callee's stack is there.
proof fn lemma_stack_in(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p), le_bytes(p.s.mem, b.lay.rsp, 8) == b.lay.ret,
    ensures mem_rel(lay_in(t, x, ns, b), p.s, p.s),
{
    lemma_ret_in(t, we, c, x, ns, m, st, b, v, p);
    lemma_stack_mem(t, we, c, x, ns, m, st, b, v, p);
    lemma_room(t, we, c, x, ns, m, st, b, p);
    lemma_even(b.lay.rsp, x.d);
    lemma_stack_at(we, lay_in(t, x, ns, b), b.s0, p.s);
}

/// The callee's code and valuation.
proof fn lemma_put_in(t: Tab, we: We, w: Side, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p), mac_ok(w, t.funs[t.sites[x.t as int].f as int].g, ns, m, b, p),
    ensures ({
        let b2 = b_in(t, x, ns, m, st, b, v, p);
        put(t.funs[c.f as int].g, b2.q, b2.z, b2.lay, p.s) && pinv(b2.q, b2.lay, p.s) && b2.q.gs == t.funs[c.f as int].g.gs@
    }),
{
    let b2 = b_in(t, x, ns, m, st, b, v, p);
    let g = t.funs[c.f as int].g;
    lemma_vars_in(ns, b.q, m, b2.lay.ret, x.args@, x.ids2@);
    lemma_texts_in(t, we, c, x, ns, m, st, b, v, p);
    assert(text(t, b2, c.f as int));
    assert(b2.q.gs =~= g.gs@);
    assert(b.z.rsp0 >= b.lay.rsp && b.z.rsp0 + 8 <= u64::MAX);
    assert forall|i: int| 0 <= i < 16 implies #[trigger] b2.q.vars[V_GPR + i] == p.s.gpr[i] by { assert(p.s.gpr[i] == val(ns, b.q, m.g@[i])); }
}

/// The machine is at the callee's entry.
proof fn lemma_mac_in(t: Tab, we: We, w: Side, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires
        enters_x(t, we, c, x, ns, m, st, b, v, p), mac_ok(w, t.funs[t.sites[x.t as int].f as int].g, ns, m, b, p), le_bytes(p.s.mem, b.lay.rsp, 8) == b.lay.ret,
        may_ok(b_in(t, x, ns, m, st, b, v, p).q.may, lay_in(t, x, ns, b), p.s), holes_ok(c.m.hs@, b_in(t, x, ns, m, st, b, v, p).q.may, lay_in(t, x, ns, b)), args_in(lay_in(t, x, ns, b), p.s),
    ensures mac_ok(w, t.funs[c.f as int].g, c.a.ns@, c.m, b_in(t, x, ns, m, st, b, v, p), p),
{
    let b2 = b_in(t, x, ns, m, st, b, v, p);
    let (lay, ca, r2) = (b2.lay, c.a.ns@, q_of(b2.q.vars));
    lemma_put_in(t, we, w, c, x, ns, m, st, b, v, p);
    crate::tv_callee::lemma_loaded(we.img, b.q.gs, b.q.may, b.lay, b.s0, p.s);
    crate::ef_cut::lemma_at_hand(t, we, c.f as int, lay, p.s);
    lemma_stack_in(t, we, c, x, ns, m, st, b, v, p);
    assert forall|i: usize| #[trigger] val(ca, b2.q, i) == val(ca, r2, i) by { lemma_plain(ca, b2.q, r2, i); }
    assert forall|i: int| 0 <= i < 16 implies p.s.gpr[i] == val(ca, b2.q, #[trigger] c.m.g@[i]) by { assert(p.s.gpr[i] == val(ns, b.q, m.g@[i])); }
    assert(mrel(ca, b2.q, lay, p.s, c.m, p.s));
}

/// MIR is at the callee's first block.
proof fn lemma_mir_in(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p), mem_rep(b.kn, v.mem, v.l, p.s), told(v, p.ch.nu, p.s.mem), pinned(b_in(t, x, ns, m, st, b, v, p)),
        b.l0.heap ==> forall|y: u64| #[trigger] on_stack(we, y) ==> !areas(p.s, b.kn.recs, y as int),
    ensures mir_ok(c.a.ns@, c.st, b_in(t, x, ns, m, st, b, v, p), v_next(v, x.ps2@), p), facts_ok(c.a.ns@, b_in(t, x, ns, m, st, b, v, p).q, c.facts@),
{
    let (b2, v2, ca) = (b_in(t, x, ns, m, st, b, v, p), v_next(v, x.ps2@), c.a.ns@);
    let (r2, n, lo) = (q_of(b2.q.vars), t.sites[x.t as int].st.frs@.len() as int, b.low.len());
    assert(r2 == q_of(entry_vars(ns, b.q, m, ret_val(b.q, t.sites[x.t as int].m.pc), x.args@, x.ids2@)));
    assert(vals_same(ca, b2.q, r2)) by { assert forall|i: usize| #[trigger] val(ca, b2.q, i) == val(ca, r2, i) by { lemma_plain(ca, b2.q, r2, i); } }
    lemma_obs_next(v, x.ps2@, ca, b2.q, r2, c.st, ns, b.q, st);
    crate::ef_told::lemma_own_next(v, x.ps2@, ca, b2.q, r2, c.st, ns, b.q, st, p.ch.nu);
    lemma_old_in(t, we, c, x, ns, m, st, b, v, p);
    assert forall|i: int| 0 <= i < c.st.frs@.len() implies fr_ok(v2, ca, b2.q, #[trigger] c.st.frs@[i], p.c.stk[b2.low.len() + i]) by {
        assert(fr_ok(v, ns, b.q, st.frs@[n + i], p.c.stk[lo + (n + i)]) && fr_same(ca, r2, c.st.frs@[i], ns, b.q, st.frs@[n + i], x.ps2@));
        lemma_fr_next(v, x.ps2@, ca, b2.q, r2, c.st.frs@[i], ns, b.q, st.frs@[n + i], p.c.stk[lo + (n + i)]);
    }
    assert(virt(cx_of(b2, v2), ca, b2.q, c.st.log@) == p.s);
    assert(st_ok(cx_of(b2, v2), ca, b2.q, c.st, p.c));
    lemma_calm_in(t, we, c, x, ns, m, st, b, v, p);
    lemma_reach_in(t, we, c, x, ns, m, st, b, v, p);
}

/// The objects of those that wait are not the callee's.
proof fn lemma_calm_in(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p),
    ensures calm(b_in(t, x, ns, m, st, b, v, p), v_next(v, x.ps2@)),
{
    let (b2, v2, a) = (b_in(t, x, ns, m, st, b, v, p), v_next(v, x.ps2@), act_of(x, ns, st, b, v));
    crate::ef_seg::lemma_lows_same(b2.low, v.mem, v.mem);
    let o = st.mark.1 as int;
    assert forall|i: int| 0 <= i < v2.ob.len() implies #[trigger] v2.ob[i] >= b2.since && v.ob.contains(v2.ob[i]) by { assert(v2.ob[i] == v.ob[x.ps2@[i] as int] && x.ps2@[i] >= o); }
    lemma_owned(v, v2);
    assert forall|k: nat| #[trigger] b2.rest.contains(k) implies k < v.mem.objs.len() && private(v.mem, v.l, k) && !v2.ob.contains(k) by {
        if a.ob.contains(k) {
            let i = choose|i: int| 0 <= i < a.ob.len() && a.ob[i] == k;
            assert(a.ob[i] == v.ob[x.ps@[i] as int] && x.ps@[i] < o);
            assert(private(v.mem, v.l, v.ob[x.ps@[i] as int]));
        } else { assert(b.rest.contains(k)); }
    }
}

/// Where a byte lent from the frame is.
proof fn lemma_lent_spot(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt, y: u64)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p), x.ar is Frame, lent(t, act_of(x, ns, st, b, v), y),
    ensures ({
        let (u, z, o) = (t.funs[t.sites[x.t as int].f as int], t.funs[c.f as int].area, x.ar->Frame_0);
        &&& z is Some && z->Some_0 <= o <= u.g.stk && b.lay.rsp - o <= y < b.lay.rsp - o + z->Some_0 && we.floor <= y < b.lay.rsp && lends(ns, b.q, u, t.funs[c.f as int], x, st) && own(b.lay, y)
        &&& holes_ok(u.hs@, b.q.may, b.lay) && u.g.stk <= b.lay.rsp && we.top >= b.lay.rsp + 8 && b.q.vars.len() > V_RSP
    }),
{
    hide(mir_ok);
    lemma_area(t, we, c, x, ns, m, st, b, v, p);
}

/// A seen object has no byte in the area lent from the frame.
proof fn lemma_lends(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt, k: nat, y: u64)
    requires
        enters_x(t, we, c, x, ns, m, st, b, v, p), mem_rep(b.kn, v.mem, v.l, p.s), b.l0.heap ==> forall|y: u64| #[trigger] on_stack(we, y) ==> !areas(p.s, b.kn.recs, y as int),
        x.ar is Frame, on_obj(v.mem, v.l, k, y), lent(t, act_of(x, ns, st, b, v), y),
    ensures false,
{
    lemma_lent_spot(t, we, c, x, ns, m, st, b, v, p, y);
    lemma_lends_at(t, we, t.sites[x.t as int].f as nat, c.f as int, x, ns, st, b, v, p, k, y);
}

/// The same, of the numbers alone.
proof fn lemma_lends_at(t: Tab, we: We, f: nat, g: int, x: Ent, ns: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt, k: nat, y: u64)
    requires
        mir_ok(ns, st, b, v, p), footing(t, we, f, b), b.q.vars[V_RSP as int] == b.lay.rsp, b.q.vars.len() > V_RSP, holes_ok(t.funs[f as int].hs@, b.q.may, b.lay),
        mem_rep(b.kn, v.mem, v.l, p.s), b.l0.heap ==> forall|y: u64| #[trigger] on_stack(we, y) ==> !areas(p.s, b.kn.recs, y as int),
        x.ar is Frame, on_obj(v.mem, v.l, k, y), lends(ns, b.q, t.funs[f as int], t.funs[g], x, st), own(b.lay, y), t.funs[f as int].g.stk <= b.lay.rsp, we.floor <= y < b.lay.rsp, we.top >= b.lay.rsp + 8,
        t.funs[g].area matches Some(z) && z <= x.ar->Frame_0 && x.ar->Frame_0 <= t.funs[f as int].g.stk && b.lay.rsp - x.ar->Frame_0 <= y < b.lay.rsp - x.ar->Frame_0 + z,
    ensures false,
{
    hide(mem_rep);
    hide(mir_ok);
    hide(footing);
    let (u, o, z) = (t.funs[f as int], x.ar->Frame_0, t.funs[g].area->Some_0);
    reveal(lends);
    let fs = choose|fs: Seq<Fact>| #[trigger] facts_ok(ns, b.q, fs) && lends_by(ns, fs, u, t.funs[g], x, st);
    if inside(u, x.d, o, z) { lemma_lends_off(ns, st, b, v, p, u.hs@, o, z, k, y); } else if is_block(v.mem, v.l, k) {
        lemma_lends_block(we, ns, st, b, v, p, k, y);
    } else {
        crate::ef_sight::lemma_local_off(t, we, f, ns, spot(o, z, fs), st, b, v, p, k, y);
    }
}

proof fn lemma_lends_off(ns: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt, hs: Seq<Hole>, o: u64, z: u64, k: nat, y: u64)
    requires
        mir_ok(ns, st, b, v, p), on_obj(v.mem, v.l, k, y), own(b.lay, y), holes_ok(hs, b.q.may, b.lay), b.lay.rsp - o <= y < b.lay.rsp - o + z, z <= o <= b.lay.rsp,
        forall|j: int| 0 <= j < hs.len() ==> o - z >= (#[trigger] hs[j]).off || hs[j].off - hs[j].n >= o,
    ensures false,
{
    assert(reach(b, v)) by { reveal(mir_ok); }
    assert(b.q.may.contains((y, false)));
    assert(in_hole(hs, b.lay, y));
}

pub proof fn lemma_lends_block(we: We, ns: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt, k: nat, y: u64)
    requires
        mir_ok(ns, st, b, v, p), on_obj(v.mem, v.l, k, y), is_block(v.mem, v.l, k), mem_rep(b.kn, v.mem, v.l, p.s), on_stack(we, y),
        b.l0.heap ==> forall|y: u64| #[trigger] on_stack(we, y) ==> !areas(p.s, b.kn.recs, y as int),
    ensures false,
{
    hide(mem_rep);
    assert(calm(b, v) && b.kn == v.kn) by { reveal(mir_ok); }
    crate::ef_leaf::lemma_extent(v.kn, v.mem, v.l, p.s, k);
    crate::ef_cut::lemma_in_area(v.kn, v.mem, v.l, p.s, k, y as int);
}

/// No copy of a constant is in the area lent, which may be written.
proof fn lemma_copies_in(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p), mem_rep(b.kn, v.mem, v.l, p.s),
    ensures forall|k: nat, a: nat, y: u64| #[trigger] on_copy(v.kn, v.mem, k, a, y) ==> !b_in(t, x, ns, m, st, b, v, p).lent.contains(y),
{
    let b2 = b_in(t, x, ns, m, st, b, v, p);
    lemma_there_facts(t, we, c, x, ns, m, st, b, v, p);
    assert forall|k: nat, a: nat, y: u64| #[trigger] on_copy(v.kn, v.mem, k, a, y) implies !b2.lent.contains(y) by {
        lemma_copy_ro(v.kn, v.mem, v.l, b2.s0, k, a, y);
        if b2.lent.contains(y) { assert(b2.s0.wr.contains(y)); }
    }
}

/// No seen object is in the area lent.
proof fn lemma_reach_in(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires
        enters_x(t, we, c, x, ns, m, st, b, v, p), mem_rep(b.kn, v.mem, v.l, p.s), b.l0.heap ==> forall|y: u64| #[trigger] on_stack(we, y) ==> !areas(p.s, b.kn.recs, y as int),
    ensures reach(b_in(t, x, ns, m, st, b, v, p), v_next(v, x.ps2@)),
{
    hide(mem_rep);
    let (b2, v2, s) = (b_in(t, x, ns, m, st, b, v, p), v_next(v, x.ps2@), t.sites[x.t as int]);
    lemma_lent(t, we, c, x, ns, m, st, b, v, p);
    lemma_copies_in(t, we, c, x, ns, m, st, b, v, p);
    crate::ef_ours::lemma_ours_objs(b.kn, v.mem, v.l, p.s);
    assert forall|k: nat, y: u64| #[trigger] on_obj(v2.mem, v2.l, k, y) implies !b2.lent.contains(y) by {
        if b2.lent.contains(y) {
            assert(on_obj(v.mem, v.l, k, y) && b.q.may.contains((y, false)));
            assert(lent_right(t.funs[s.f as int], x, b, y));
            if x.ar is Frame { lemma_lends(t, we, c, x, ns, m, st, b, v, p, k, y); }
        }
    }
}

/// The caller stands, and the entry is one.
proof fn lemma_lies(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt, acts: Seq<Act>, stk: Seq<EFr>)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p), starts(t, acts, me(t.sites[x.t as int].f as nat, b), t.funs[t.sites[x.t as int].f as int].hs@, b, stk),
    ensures ({
        let (a, b2) = (act_of(x, ns, st, b, v), b_in(t, x, ns, m, st, b, v, p));
        stands(t, we, site(t, a).f as nat, a.lay, a.vs, a.given, a.from, a.c) && c.f < t.funs.len() && b2.q.vars.len() == V_CUT + c.nv
    }),
{
    let a = act_of(x, ns, st, b, v);
    assert(a.vs[V_GPR + 7] == b.q.vars[V_GPR + 7]) by { assert(next_vars(ns, b.q, x.ids@)[V_GPR + 7] == b.q.vars[V_GPR + 7]); }
    reveal(stands);
}

/// The places of the site are off the caller's private stack.
proof fn lemma_cans_off(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p),
    ensures rds_off(t, we, act_of(x, ns, st, b, v)),
{
    let (a, s) = (act_of(x, ns, st, b, v), t.sites[x.t as int]);
    reveal(rds_off);
    assert forall|i: int, y: u64| 0 <= i < site(t, a).cans@.len() && crate::ef_cans::rd_has(t, a, i, y) implies #[trigger] crate::ef_cans::rd_off(t, we, a, i, y) by {
        assert(crate::ef_cans::rd_ok(s.a.ns@, vars_at(ns, b.q, x.ids@), s.cans@[i], now(ns, b.q, m.log@)));
        assert(b.q.may.contains((y, false)));
        assert(free(b, y) || in_hole(fun(t, a).hs@, b.lay, y));
    }
}

/// What the caller may read and may be alive in the callee was so in the caller: neither the callee's holes nor what is lent from the caller's frame may be read.
proof fn lemma_flows_in(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires forall|y: u64| !hid(b, y), ours_same(b.kn, b.l0.heap, b.s0.mem, p.s.mem), enters_x(t, we, c, x, ns, m, st, b, v, p), footing(t, we, c.f as nat, b_in(t, x, ns, m, st, b, v, p)),
    ensures crate::ef_cans::flows(now(ns, b.q, m.log@), b_in(t, x, ns, m, st, b, v, p).q),
{
    let b2 = b_in(t, x, ns, m, st, b, v, p);
    crate::ef_olds::lemma_lv_ours(t, we, c.f as nat, b2);
    assert forall|y: u64| #[trigger] b2.q.lv.contains(y) && b.q.may.contains((y, false)) implies !hid(b, y) && (b.q.lv.contains(y) || ours(b.kn, b.l0.heap, p.s.mem, y)) by { assert(b2.kn == b.kn && b2.l0.heap == b.l0.heap); }
    crate::ef_olds::lemma_flows(t, we, t.sites[x.t as int].f as nat, ns, b, m.log@, p.s, b2.q);
}

/// What is lent of the caller's frame off its holes may not be read.
proof fn lemma_unread(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt, y: u64)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p), has_held(c.cans@), hid(b_in(t, x, ns, m, st, b, v, p), y), b.q.may.contains((y, false)),
    ensures hid(b, y),
{
    hide(parts);
    hide(mir_ok);
    let (a, u) = (act_of(x, ns, st, b, v), t.funs[t.sites[x.t as int].f as int]);
    lemma_lent(t, we, c, x, ns, m, st, b, v, p);
    assert(lent(t, a, y));
    assert(lent_right(u, x, b, y));
    assert(free(b, y) || in_hole(u.hs@, b.lay, y));
    lemma_area(t, we, c, x, ns, m, st, b, v, p);
}

/// What is none of the allocator's in the caller is so in the callee, with its bytes: what the callee does not see of the caller's frame may not be read.
proof fn lemma_keeps_in(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires has_held(c.cans@), ours_same(b.kn, b.l0.heap, b.s0.mem, p.s.mem), enters_x(t, we, c, x, ns, m, st, b, v, p), footing(t, we, c.f as nat, b_in(t, x, ns, m, st, b, v, p)),
    ensures crate::ef_cans::keeps(now(ns, b.q, m.log@), b_in(t, x, ns, m, st, b, v, p).q),
{
    hide(parts);
    hide(mir_ok);
    let (b2, s) = (b_in(t, x, ns, m, st, b, v, p), t.sites[x.t as int]);
    crate::ef_olds::lemma_lv_ours(t, we, c.f as nat, b2);
    assert forall|y: u64| #[trigger] ours(b.kn, b.l0.heap, b.s0.mem, y) && !hid(b, y) && b.q.may.contains((y, false)) implies b2.q.lv.contains(y) by {
        assert(ours(b.kn, b.l0.heap, p.s.mem, y));
        if hid(b2, y) { lemma_unread(t, we, c, x, ns, m, st, b, v, p, y); }
    }
    crate::ef_olds::lemma_keeps_on(t, we, s.f as nat, ns, b, m.log@, p.s, b2.q);
}

/// What the caller may read the callee may.
proof fn lemma_byte_in(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt, y: u64)
    requires enters_x(t, we, c, x, ns, m, st, b, v, p), footing(t, we, c.f as nat, b_in(t, x, ns, m, st, b, v, p)), p.s.mem.dom() == b.s0.mem.dom(), b.q.may.contains((y, false)),
    ensures b_in(t, x, ns, m, st, b, v, p).q.may.contains((y, false)),
{
    hide(parts);
    hide(mir_ok);
    let (b2, u) = (b_in(t, x, ns, m, st, b, v, p), t.funs[t.sites[x.t as int].f as int]);
    assert(free(b, y) || in_hole(u.hs@, b.lay, y));
    assert(b2.lay.rsp <= b.lay.rsp);
    if in_hole(u.hs@, b.lay, y) { assert(y >= b2.lay.rsp); assert(b.s0.mem.dom().contains(y)); }
    lemma_reads_full(t, we, c, x, ns, m, st, b, v, p, y);
    assert(free(b2, y));
}

/// What the entry says of memory is so by what the caller knows: `lemma_flows_in` if the caller has no area that it does not see, else only what is held.
proof fn lemma_says_in(u: Fun, c: Stop, r2: Rho, q: Rho, q2: Rho, i: int)
    requires
        0 <= i < c.cans@.len(), plain(c.a.ns@), q2.vars == r2.vars, sure(u, c), crate::ef_cans::rd_ok(c.a.ns@, r2, c.cans@[i], q), u.sees || u.area is None ==> crate::ef_cans::flows(q, q2),
        has_held(c.cans@) ==> crate::ef_cans::keeps(q, q2), may_at(q2.may, val(c.a.ns@, r2, c.cans@[i].t), c.cans@[i].n, false),
    ensures crate::ef_cans::rd_ok(c.a.ns@, q2, c.cans@[i], q2),
{
    let (cs, e) = (c.a.ns@, c.cans@[i]);
    lemma_plain(cs, r2, q2, e.t);
    if let Some(o) = e.w { lemma_plain(cs, r2, q2, o.t); }
    if e.h > 0 { assert(has_held(c.cans@)); }
    if u.sees || u.area is None { crate::ef_cans::lemma_rd_to(cs, r2, e, q, cs, q2, e, q2); } else {
        assert(crate::ef_act::old_held(e));
        if e.h > 0 { crate::ef_cans::lemma_rd_kept(cs, r2, e, q, cs, q2, e, q2); } else { crate::ef_cans::lemma_rd_to(cs, r2, e, q, cs, q2, Rd { w: None, ..e }, q2); }
    }
}

/// The places of the entry, if the callee's frame is below the caller's holes.
proof fn lemma_cans_in(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires ours_same(b.kn, b.l0.heap, b.s0.mem, p.s.mem), enters_x(t, we, c, x, ns, m, st, b, v, p), footing(t, we, c.f as nat, b_in(t, x, ns, m, st, b, v, p)), p.s.mem.dom() == b.s0.mem.dom(),
    ensures rds_ok(c.a.ns@, b_in(t, x, ns, m, st, b, v, p).q, c.cans@, b_in(t, x, ns, m, st, b, v, p).q),
{
    hide(mir_ok);
    let (b2, s) = (b_in(t, x, ns, m, st, b, v, p), t.sites[x.t as int]);
    let (u, r2, q) = (t.funs[s.f as int], q_of(b2.q.vars), now(ns, b.q, m.log@));
    if u.sees || u.area is None {
        assert(forall|y: u64| !hid(b, y)) by { reveal(stands); }
        lemma_flows_in(t, we, c, x, ns, m, st, b, v, p);
    }
    if has_held(c.cans@) { lemma_keeps_in(t, we, c, x, ns, m, st, b, v, p); }
    assert(rds_ok(c.a.ns@, r2, c.cans@, q));
    assert forall|i: int| 0 <= i < c.cans@.len() implies crate::ef_cans::rd_ok(c.a.ns@, b2.q, #[trigger] c.cans@[i], b2.q) by {
        let e = c.cans@[i];
        assert(crate::ef_cans::rd_ok(c.a.ns@, r2, e, q));
        let z = val(c.a.ns@, r2, e.t);
        assert forall|y: u64| z <= y < z + e.n implies #[trigger] b2.q.may.contains((y, false)) by {
            assert(b.q.may.contains((y, false)));
            lemma_byte_in(t, we, c, x, ns, m, st, b, v, p, y);
        }
        lemma_says_in(u, c, r2, q, b2.q, i);
    }
}

/// **Where the check of a call holds, the pair is at the callee's entry**, and the caller waits.
pub proof fn thm_enter(t: Tab, we: We, w: Side, c: Stop, x: Ent, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires enters(t, we, w, c, x, ns, facts, m, st, b, v, p),
    ensures at(t, we, w, c, b_in(t, x, ns, m, st, b, v, p), v_next(v, x.ps2@), p),
{
    let f = t.sites[x.t as int].f as nat;
    let (b2, v2, f2, hs, a) = (b_in(t, x, ns, m, st, b, v, p), v_next(v, x.ps2@), c.f as nat, t.funs[f as int].hs@, act_of(x, ns, st, b, v));
    lemma_unfold(t, we, w, c, x, ns, facts, m, st, b, v, p);
    lemma_mem_next(t, we, w, f, ns, facts, m, st, b, v, p, p.s);
    assert(calm(b, v) && reach(b, v)) by { reveal(enters_x); reveal(mir_ok); }
    lemma_deep_next(t, we, f, b, v);
    lemma_wrote(t, we, w, f, ns, facts, m, st, b, v, p);
    lemma_kept_now(t, we, c, x, ns, m, st, b, v, p);
    crate::ef_bared::lemma_bare_free(t, we, c, x, ns, m, st, b, v, p);
    lemma_args_up(t, we, c, x, ns, m, st, b, v, p);
    lemma_foot_in(t, we, c, x, ns, m, st, b, v, p);
    lemma_may_in(t, we, c, x, ns, m, st, b, v, p);
    lemma_mac_in(t, we, w, c, x, ns, m, st, b, v, p);
    lemma_pinned(w, t.funs[c.f as int].g, c.a.ns@, c.m, b2, p);
    lemma_mir_in(t, we, c, x, ns, m, st, b, v, p);
    let (acts, stk) = choose|acts: Seq<Act>, stk: Seq<EFr>| #[trigger] starts(t, acts, me(f, b), hs, b, stk) && all_stood(t, we, acts);
    assert(starts(t, acts, me(f, b), hs, b, stk) && all_stood(t, we, acts)) by { reveal(begun); }
    lemma_starts_in(t, we, w, c, x, ns, facts, m, st, b, v, p, acts, stk);
    lemma_lies(t, we, c, x, ns, m, st, b, v, p, acts, stk);
    lemma_cans_off(t, we, c, x, ns, m, st, b, v, p);
    lemma_stood_in(t, we, acts, a);
    assert(begun(t, we, f2, b2)) by { reveal(begun); }
    lemma_cans_in(t, we, c, x, ns, m, st, b, v, p);
}

/// The private objects of all that wait, the caller among them.
proof fn lemma_rest_in(acts: Seq<Act>, a: Act)
    ensures rest_of(acts.push(a)) == ISet::new(|k: nat| rest_of(acts).contains(k) || a.ob.contains(k)),
{
    let all = acts.push(a);
    let r = ISet::new(|k: nat| rest_of(acts).contains(k) || a.ob.contains(k));
    assert forall|k: nat| #[trigger] r.contains(k) == rest_of(all).contains(k) by {
        if rest_of(acts).contains(k) { let i = choose|i: int| 0 <= i < acts.len() && (#[trigger] acts[i]).ob.contains(k); assert(all[i].ob.contains(k)); }
        if a.ob.contains(k) { assert(all[acts.len() as int].ob.contains(k)); }
        if rest_of(all).contains(k) { let i = choose|i: int| 0 <= i < all.len() && (#[trigger] all[i]).ob.contains(k); if i < acts.len() { assert(acts[i].ob.contains(k)); } }
    }
    assert(rest_of(all) =~= r);
}

/// `may_next` is made of nothing else.
pub proof fn lemma_may_made(b1: Bk, hs: Seq<Hole>, v: Vw)
    ensures may_is(may_next(b1, hs, v), hs, b1.lay, v.kn, v.mem, v.l, b1.lent),
{
    assert forall|y: u64, wr: bool| #[trigger] may_next(b1, hs, v).contains((y, wr)) implies (exists|k: nat| #[trigger] on_obj(v.mem, v.l, k, y) && (wr ==> v.mem.objs[k as int].wr))
        || !wr || b1.lent.contains(y) || in_hole(hs, b1.lay, y) by { if wr { let _ = lemma_why(b1, b1, hs, v, y, wr); } }
}

/// What the site says of the memory is so while it waits.
proof fn lemma_act_olds(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt, i: int)
    requires ours_same(b.kn, b.l0.heap, b.s0.mem, p.s.mem), enters_x(t, we, c, x, ns, m, st, b, v, p), 0 <= i < t.sites[x.t as int].cans@.len(),
    ensures ({ let a = act_of(x, ns, st, b, v); old_waits(t, a, site(t, a).cans@[i], lv_of(t, a, b.kn, b.l0.heap, p.s.mem), p.s.mem) }),
{
    let (a, s) = (act_of(x, ns, st, b, v), t.sites[x.t as int]);
    let (e, q, lb) = (s.cans@[i], now(ns, b.q, m.log@), lv_of(t, a, b.kn, b.l0.heap, p.s.mem));
    assert(crate::ef_cans::rd_ok(s.a.ns@, vars_at(ns, b.q, x.ids@), e, q));
    if e.h > 0 {
        let at = tv(t, a, e.t);
        crate::ef_olds::lemma_lv_ours(t, we, s.f as nat, b);
        assert forall|y: u64| at <= y < at + e.h implies #[trigger] lb.contains(y) by { assert(q.lv.contains(y)); assert(ours(b.kn, b.l0.heap, p.s.mem, y)); }
    }
    if let Some(o) = e.w {
        let at = tv(t, a, e.t);
        let q2 = Rho { mem: p.s.mem, lv: lb, ..b.q };
        assert forall|y: u64| #[trigger] q2.lv.contains(y) && b.q.may.contains((y, false)) implies !hid(b, y) && (b.q.lv.contains(y) || ours(b.kn, b.l0.heap, p.s.mem, y)) by { if !ours(b.kn, b.l0.heap, p.s.mem, y) { let _ = b.lent.contains(y); } }
        crate::ef_olds::lemma_flows(t, we, s.f as nat, ns, b, m.log@, p.s, q2);
        assert forall|y: u64| at <= y < at + o.n && #[trigger] lb.contains(y) implies q.lv.contains(y) && p.s.mem[y] == q.mem[y] by { assert(q2.lv.contains(y)); assert(q.may.contains((y, false))); }
        crate::ef_cans::lemma_old_to(q.lv, q.mem, lb, p.s.mem, at, o.n, tv(t, a, o.t));
    }
}

proof fn lemma_olds_in(t: Tab, we: We, c: Stop, x: Ent, ns: Seq<Node>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt, acts: Seq<Act>)
    requires ours_same(b.kn, b.l0.heap, b.s0.mem, p.s.mem), enters_x(t, we, c, x, ns, m, st, b, v, p), olds_wait(t, acts, b.kn, b.l0.heap, p.s.mem),
    ensures olds_wait(t, acts.push(act_of(x, ns, st, b, v)), b.kn, b.l0.heap, p.s.mem),
{
    let a = act_of(x, ns, st, b, v);
    let all = acts.push(a);
    reveal(olds_wait);
    assert forall|i: int, j: int| 0 <= i < all.len() && 0 <= j < site(t, all[i]).cans@.len() implies old_waits(t, all[i], #[trigger] site(t, #[trigger] all[i]).cans@[j], lv_of(t, all[i], b.kn, b.l0.heap, p.s.mem), p.s.mem) by {
        if i < acts.len() { assert(all[i] == acts[i]); assert(old_waits(t, acts[i], site(t, acts[i]).cans@[j], lv_of(t, acts[i], b.kn, b.l0.heap, p.s.mem), p.s.mem)); } else { lemma_act_olds(t, we, c, x, ns, m, st, b, v, p, j); }
    }
}

/// The chain that the callee begins with.
proof fn lemma_starts_in(t: Tab, we: We, w: Side, c: Stop, x: Ent, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt, acts: Seq<Act>, stk: Seq<EFr>)
    requires
        enters_x(t, we, c, x, ns, m, st, b, v, p), ended(t, we, w, t.sites[x.t as int].f as nat, ns, facts, m, st, b, v, p),
        starts(t, acts, me(t.sites[x.t as int].f as nat, b), t.funs[t.sites[x.t as int].f as int].hs@, b, stk), all_stood(t, we, acts), b.floor == we.floor,
    ensures starts(t, acts.push(act_of(x, ns, st, b, v)), me(c.f as nat, b_in(t, x, ns, m, st, b, v, p)), t.funs[c.f as int].hs@, b_in(t, x, ns, m, st, b, v, p), p.c.stk),
{
    let f = t.sites[x.t as int].f as nat;
    let (b2, a, hs, hs2) = (b_in(t, x, ns, m, st, b, v, p), act_of(x, ns, st, b, v), t.funs[f as int].hs@, t.funs[c.f as int].hs@);
    let all = acts.push(a);
    lemma_wrote(t, we, w, f, ns, facts, m, st, b, v, p);
    lemma_reach_up(b, v);
    thm_chain(t, acts, me(f, b), hs, b, stk, v, p.c.stk, p.s.mem);
    if t.funs[f as int].still { crate::ef_olds::lemma_idle(t, we, w, f, ns, facts, m, st, b, v, p); }
    lemma_mem_next(t, we, w, f, ns, facts, m, st, b, v, p, p.s);
    crate::ef_olds::thm_olds(t, we, acts, me(f, b), hs, b, stk, p.s.mem);
    lemma_olds_in(t, we, c, x, ns, m, st, b, v, p, acts);
    lemma_deep_next(t, we, f, b, v);
    lemma_kept_now(t, we, c, x, ns, m, st, b, v, p);
    crate::ef_bared::lemma_bare_free(t, we, c, x, ns, m, st, b, v, p);
    lemma_waits_in(t, we, c, x, ns, m, st, b, v, p, acts);
    lemma_chain_in(t, we, c, x, ns, m, st, b, v, p, acts);
    lemma_rest_in(acts, a);
    assert(all.last() == a);
    assert(b2.lent == lent_of(t, all)) by { assert(b2.lent =~= lent_of(t, all)); }
    lemma_old_in(t, we, c, x, ns, m, st, b, v, p);
    lemma_may_made(b2, hs2, v);
    assert(b2.q.may == may_next(b2, hs2, v)) by { reveal(may_next); }
    assert(below(all, b.z.rsp0 + 8)) by {
        assert(footing(t, we, f, b)) by { reveal(begun); }
        reveal(stands);
        assert forall|i: int| 0 <= i < all.len() implies (#[trigger] all[i]).lay.rsp + 8 <= b.z.rsp0 + 8 && forall|x: u64| #[trigger] all[i].given.contains(x) ==> all[i].lay.rsp + 8 <= x < b.z.rsp0 + 8 by { if i < acts.len() { assert(all[i] == acts[i]); } }
    }
}

} // verus!

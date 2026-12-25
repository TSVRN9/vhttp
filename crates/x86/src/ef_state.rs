//! The symbolic MIR state inside a piece (docs/x86/bytes.md §2): what `ctmir::sem_eff::Cfg` is on terms, between two cuts.
//!
//! MIR's memory is not written down as a whole. A private object is its chunks. The seen ones are the memory of the machine **at the cut** with MIR's own
//! writes on it, `log`: `eff_abi::mem_rep` between MIR's memory and that state (`virt`), which no machine need be in before the next cut.
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::whole_objs;
#[cfg(verus_keep_ghost)]
use crate::ef_mem::private;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::mem_rep;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::tv_mem::{lmem, log_in};
use crate::tv_mem::Wr;
use crate::tv_term::*;
use ctmir::mir::{Body, Ty};
use ctmir::sem_eff::{Cfg, EFr, Io, Pl, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{EV, Er};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::loc_pl;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::Obj;
#[cfg(verus_keep_ghost)]
use crate::tv_sym::V_RSP;
use vstd::prelude::*;

verus! {

/// Where a local is: in private object `Priv`, or at the machine address `Pub` (a term).
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum LK { Priv(usize), Pub(usize, usize, bool) }

/// A private object: its bytes, and whether it lives. `pos`: it may get a place in the machine that many bytes below the return address (`ef_see`), 0: it gets none; MIR's address
/// is chosen for that when it is made (`lies`).
pub struct Ob { pub cs: Vec<Ck>, pub live: bool, pub al: u64, pub pos: u64 }

/// A hint for the walk, which nothing trusts: in the code of the function of instance `root`, local `loc` of an activation of `inst` that was entered from block `up` of its caller (0 for the
/// first) may get a place `pos` bytes below the return address.
#[derive(Clone, Copy)]
pub struct Spot { pub root: usize, pub up: usize, pub inst: usize, pub loc: usize, pub pos: u64 }

/// The place of a local, 0 if there is no hint: of the last activation.
pub fn spot_of(ts: &Vec<Spot>, st: &SSt, loc: usize) -> (r: u64) {
    let n = st.frs.len();
    if n == 0 { return 0; }
    let up = if n > 1 { st.frs[n - 2].bb } else { 0 };
    let (root, inst) = (st.frs[0].inst, st.frs[n - 1].inst);
    let mut i: usize = 0;
    while i < ts.len()
        decreases ts.len() - i,
    {
        let t = ts[i];
        if t.root == root && t.up == up && t.inst == inst && t.loc == loc { return t.pos; }
        i += 1;
    }
    0
}

/// Those of the `n` locals of an activation of `inst` that the last one of `st` calls.
pub fn spots_in(ts: &Vec<Spot>, st: &SSt, inst: usize, n: usize) -> (r: Vec<u64>) {
    let mut v: Vec<u64> = Vec::new();
    let mut j: usize = 0;
    while j < n
        invariant v@.len() == j, j <= n,
        decreases n - j,
    {
        v.push(0);
        j += 1;
    }
    let d = st.frs.len();
    if d == 0 { return v; }
    let (root, up) = (st.frs[0].inst, st.frs[d - 1].bb);
    let mut i: usize = 0;
    while i < ts.len()
        invariant v@.len() == n,
        decreases ts.len() - i,
    {
        let t = ts[i];
        if t.root == root && t.up == up && t.inst == inst && t.loc < n { v.set(t.loc, t.pos); }
        i += 1;
    }
    v
}

/// A place: `sem_eff::Pl`.
#[derive(Clone, Copy)]
pub struct SPl { pub p: PK, pub meta: Option<PK>, pub ty: Ty, pub var: Option<usize> }

/// An activation: `sem_eff::EFr`, whose `muts` only `strict` reads. `out`: the machine's activation begins with this one, so where its result goes and what
/// runs after it is known to the caller's code only (`ef_act::Site`).
pub struct SFr { pub inst: usize, pub bb: usize, pub locs: Vec<LK>, pub out: bool, pub dest: Option<SPl>, pub next: Option<usize> }

/// The activation that the cut is in and those entered since (the last runs), the private objects, and the writes to seen ones since the cut, the oldest first.
/// `mark`: how many activations and private objects there were before the last call, which sets it.
pub struct SSt { pub frs: Vec<SFr>, pub obs: Vec<Ob>, pub log: Vec<Wr>, pub mark: (usize, usize), pub hint: Vec<Wr> }

/// What a symbolic state is read against, beside `Vw`: the machine's state at the cut, the activations below, and the exchanges so far.
pub struct Cx { pub v: Vw, pub s0: MState, pub low: Seq<EFr>, pub io: Io }

pub open spec fn virt(x: Cx, ns: Seq<Node>, q: Rho, log: Seq<Wr>) -> MState { MState { mem: lmem(ns, q, log), ..x.s0 } }

pub open spec fn pk_in(ns: Seq<Node>, k: PK) -> bool { match k { PK::Word(t) => t < ns.len(), PK::Own { off, .. } => off < ns.len() } }

pub open spec fn pl_in(ns: Seq<Node>, p: SPl) -> bool { pk_in(ns, p.p) && (p.meta matches Some(d) ==> pk_in(ns, d)) }

pub open spec fn fr_in(ns: Seq<Node>, f: SFr) -> bool {
    (forall|i: int| 0 <= i < f.locs@.len() ==> ((#[trigger] f.locs@[i]) matches LK::Pub(t, _, _) ==> t < ns.len())) && (f.dest matches Some(p) ==> pl_in(ns, p))
}

/// Every term is in the arena.
pub open spec fn st_in(ns: Seq<Node>, st: SSt) -> bool {
    &&& forall|i: int| 0 <= i < st.frs@.len() ==> fr_in(ns, #[trigger] st.frs@[i])
    &&& forall|i: int| 0 <= i < st.obs@.len() ==> cks_in(ns, (#[trigger] st.obs@[i]).cs@)
    &&& log_in(ns, st.log@)
}

pub open spec fn opt_nat(a: Option<usize>, b: Option<nat>) -> bool { match (a, b) { (Some(x), Some(y)) => x == y, (None, None) => true, _ => false } }

pub open spec fn pl_ok(v: Vw, ns: Seq<Node>, q: Rho, a: SPl, p: Pl) -> bool {
    &&& pk_ok(v, ns, q, a.p, p.p) && a.ty == p.ty && opt_nat(a.var, p.var)
    &&& match (a.meta, p.meta) { (Some(d), Some(e)) => pk_ok(v, ns, q, d, e), (None, None) => true, _ => false }
}

/// Where the result of a call goes: nowhere, if the call is that of a drop's glue.
pub open spec fn to_ok(v: Vw, ns: Seq<Node>, q: Rho, a: Option<SPl>, p: Option<Pl>) -> bool { match (a, p) { (Some(d), Some(p)) => pl_ok(v, ns, q, d, p), (None, None) => true, _ => false } }

pub open spec fn to_in(ns: Seq<Node>, a: Option<SPl>) -> bool { a matches Some(d) ==> pl_in(ns, d) }

/// Object `id` is where `k` says. A dead one that was public may be anywhere; its word is still not 0, so that a pointer to it has one (`eff_abi::ptr_rep`).
pub open spec fn loc_ok(v: Vw, ns: Seq<Node>, q: Rho, k: LK, id: nat) -> bool {
    id < v.mem.objs.len() && match k {
        LK::Priv(ob) => ob < v.ob.len() && v.ob[ob as int] == id,
        LK::Pub(t, n, h) => v.mem.objs[id as int].kind is Stack && val(ns, q, t) > 0 && (h ==> v.mem.objs[id as int].live && v.mem.objs[id as int].size == n) && (v.mem.objs[id as int].live ==> v.mem.objs[id as int].size <= n && (v.l.at)(id) == Some(val(ns, q, t) as nat)),
    }
}

/// Where the result goes and what runs next.
pub open spec fn back_ok(v: Vw, ns: Seq<Node>, q: Rho, a: SFr, f: EFr) -> bool {
    opt_nat(a.next, f.next) && match (a.dest, f.dest) { (Some(d), Some(p)) => pl_ok(v, ns, q, d, p), (None, None) => true, _ => false }
}

pub open spec fn fr_ok(v: Vw, ns: Seq<Node>, q: Rho, a: SFr, f: EFr) -> bool {
    &&& a.inst == f.inst && a.bb == f.bb && a.locs@.len() == f.locs.len()
    &&& forall|i: int| 0 <= i < f.locs.len() ==> loc_ok(v, ns, q, #[trigger] a.locs@[i], f.locs[i])
    &&& a.out || back_ok(v, ns, q, a, f)
}

/// `rsp` at the entry of the function.
pub open spec fn sp0(q: Rho) -> u64 { if V_RSP < q.vars.len() { q.vars[V_RSP as int] } else { 0 } }

/// The address `pos` bytes below `rsp`.
pub open spec fn down_by(rsp: u64, pos: u64) -> u64 { wrap(rsp - pos) }

/// The place in a page for an object aligned to `al` that may get the machine's place `pos`.
pub open spec fn page_at(rsp: u64, al: nat, pos: u64) -> nat { if pos > 0 && al > 0 && down_by(rsp, pos) as nat % al == 0 { down_by(rsp, pos) as nat % 4096 } else { 0 } }

/// MIR's address of `o` is, modulo a page, that of the machine's place `pos`, if this is aligned as `o` is.
pub open spec fn lies(rsp: u64, o: Obj, pos: u64) -> bool { pos > 0 && o.align > 0 && down_by(rsp, pos) as nat % o.align == 0 ==> o.addr % 4096 == down_by(rsp, pos) as nat % 4096 }

/// The machine's places that the private objects are to get.
pub open spec fn spots_of(q: Rho, obs: Seq<Ob>) -> Seq<u64> { Seq::new(obs.len(), |i: int| if obs[i].pos == 0 { 0 } else { down_by(sp0(q), obs[i].pos) }) }

/// Both name one place.
pub open spec fn pos_same(r2: u64, c: u64, r: u64, k: u64) -> bool { c == 0 || (k > 0 && down_by(r2, c) == down_by(r, k)) }

/// The private objects are different objects that the machine does not have, with these bytes.
pub open spec fn obs_ok(v: Vw, ns: Seq<Node>, q: Rho, obs: Seq<Ob>) -> bool {
    &&& v.ob.len() == obs.len()
    &&& forall|i: int, j: int| 0 <= i < j < v.ob.len() ==> #[trigger] v.ob[i] != #[trigger] v.ob[j]
    &&& forall|i: int| 0 <= i < obs.len() ==> private(v.mem, v.l, #[trigger] v.ob[i]) && (obs[i].live ==> v.mem.objs[v.ob[i] as int].live) && v.mem.objs[v.ob[i] as int].align == obs[i].al
        && (obs[i].live ==> cks_ok(v, ns, q, obs[i].cs@, v.mem.objs[v.ob[i] as int].bytes))
    &&& forall|i: int| 0 <= i < obs.len() ==> lies(sp0(q), v.mem.objs[#[trigger] v.ob[i] as int], obs[i].pos)
}

/// The private objects from the mark on were made after those before it, and after the locals of the activations before it. Says nothing if there are none from the mark on.
pub open spec fn mark_ok(v: Vw, st: SSt, stk: Seq<EFr>, lo: nat) -> bool {
    let (n, o) = (st.mark.0 as int, st.mark.1 as int);
    o < v.ob.len() ==> {
        &&& forall|i: int| 0 <= i < o ==> #[trigger] v.ob[i] < v.ob[o]
        &&& forall|i: int| o <= i < v.ob.len() ==> #[trigger] v.ob[i] >= v.ob[o]
        &&& forall|i: int, x: int| 0 <= i < n && lo + i < stk.len() && 0 <= x < stk[lo + i].locs.len() ==> #[trigger] stk[lo + i].locs[x] < v.ob[o]
    }
}

/// **The configuration `c` is the symbolic state `st`.**
pub open spec fn st_ok(x: Cx, ns: Seq<Node>, q: Rho, st: SSt, c: Cfg) -> bool {
    &&& c.mem == x.v.mem && c.io == x.io && whole_objs(c.mem) && mem_rep(x.v.kn, x.v.mem, x.v.l, virt(x, ns, q, st.log@))
    &&& c.stk.len() == x.low.len() + st.frs@.len() && c.stk.take(x.low.len() as int) == x.low
    &&& forall|i: int| 0 <= i < st.frs@.len() ==> fr_ok(x.v, ns, q, #[trigger] st.frs@[i], c.stk[x.low.len() + i])
    &&& obs_ok(x.v, ns, q, st.obs@) && mark_ok(x.v, st, c.stk, x.low.len())
}

/// The place of local `n`, dead or alive: `sem_eff_ev::loc_pl`.
pub fn local(a: &mut Arena, st: &SSt, f: usize, b: &Body, n: usize) -> (r: Option<SPl>)
    requires old(a).wf(), st_in(old(a).ns@, *st), f < st.frs@.len(),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(p) ==> pl_in(final(a).ns@, p) && n < st.frs@[f as int].locs@.len() && forall|v: Vw, q: Rho, fr: EFr|
            #[trigger] fr_ok(v, old(a).ns@, q, st.frs@[f as int], fr) && crate::ef_place::seats(v.kn, v.mem, v.l) ==> (loc_pl(*b, v.mem, fr, n as nat) matches Ok(pl) && pl_ok(v, final(a).ns@, q, p, pl)),
{
    let ghost a0 = *a;
    assert(fr_in(a0.ns@, st.frs@[f as int]));
    let ls = &st.frs[f].locs;
    if n >= ls.len() || n >= b.locals.len() { return None; }
    let k = ls[n];
    let z = konst(a, 0);
    proof { lemma_ext(a0, *a); }
    let p = match k { LK::Priv(ob) => PK::Own { ob, off: z }, LK::Pub(t, _, _) => PK::Word(t) };
    let r = SPl { p, meta: None, ty: b.locals[n].ty, var: None };
    proof {
        assert forall|v: Vw, q: Rho, fr: EFr| #[trigger] fr_ok(v, a0.ns@, q, st.frs@[f as int], fr) && crate::ef_place::seats(v.kn, v.mem, v.l) implies (loc_pl(*b, v.mem, fr, n as nat) matches Ok(pl) && pl_ok(v, a.ns@, q, r, pl)) by {
            assert(loc_ok(v, a0.ns@, q, k, fr.locs[n as int]));
            reveal(crate::ef_place::seats);
            assert(v.mem.objs[fr.locs[n as int] as int].live && k is Pub ==> crate::eff_abi::seen(v.mem, v.l, fr.locs[n as int]));
            if let LK::Pub(t, _, _) = k { vstd::arithmetic::div_mod::lemma_small_mod(val(a0.ns@, q, t) as nat, 0x1_0000_0000_0000_0000); }
        }
    }
    Some(r)
}

} // verus!

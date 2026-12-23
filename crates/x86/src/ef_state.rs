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
use vstd::prelude::*;

verus! {

/// Where a local is: in private object `Priv`, or at the machine address `Pub` (a term).
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum LK { Priv(usize), Pub(usize) }

/// A private object: its bytes, and whether it lives.
pub struct Ob { pub cs: Vec<Ck>, pub live: bool }

/// A place: `sem_eff::Pl`.
#[derive(Clone, Copy)]
pub struct SPl { pub p: PK, pub meta: Option<PK>, pub ty: Ty, pub var: Option<usize> }

/// An activation: `sem_eff::EFr`, whose `muts` only `strict` reads. `out`: the machine's activation begins with this one, so where its result goes and what
/// runs after it is known to the caller's code only (`ef_act::Site`).
pub struct SFr { pub inst: usize, pub bb: usize, pub locs: Vec<LK>, pub out: bool, pub dest: Option<SPl>, pub next: Option<usize> }

/// The activation that the cut is in and those entered since (the last runs), the private objects, and the writes to seen ones since the cut, the oldest first.
/// `mark`: how many activations and private objects there were before the last call, which sets it.
pub struct SSt { pub frs: Vec<SFr>, pub obs: Vec<Ob>, pub log: Vec<Wr>, pub mark: (usize, usize) }

/// What a symbolic state is read against, beside `Vw`: the machine's state at the cut, the activations below, and the exchanges so far.
pub struct Cx { pub v: Vw, pub s0: MState, pub low: Seq<EFr>, pub io: Io }

pub open spec fn virt(x: Cx, ns: Seq<Node>, q: Rho, log: Seq<Wr>) -> MState { MState { mem: lmem(ns, q, log), ..x.s0 } }

pub open spec fn pk_in(ns: Seq<Node>, k: PK) -> bool { match k { PK::Word(t) => t < ns.len(), PK::Own { off, .. } => off < ns.len() } }

pub open spec fn pl_in(ns: Seq<Node>, p: SPl) -> bool { pk_in(ns, p.p) && (p.meta matches Some(d) ==> pk_in(ns, d)) }

pub open spec fn fr_in(ns: Seq<Node>, f: SFr) -> bool {
    (forall|i: int| 0 <= i < f.locs@.len() ==> ((#[trigger] f.locs@[i]) matches LK::Pub(t) ==> t < ns.len())) && (f.dest matches Some(p) ==> pl_in(ns, p))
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

/// Object `id` is where `k` says. A dead one that was public may be anywhere.
pub open spec fn loc_ok(v: Vw, ns: Seq<Node>, q: Rho, k: LK, id: nat) -> bool {
    id < v.mem.objs.len() && match k {
        LK::Priv(ob) => ob < v.ob.len() && v.ob[ob as int] == id,
        LK::Pub(t) => v.mem.objs[id as int].live ==> (v.l.at)(id) == Some(val(ns, q, t) as nat),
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

/// The private objects are different objects that the machine does not have, with these bytes.
pub open spec fn obs_ok(v: Vw, ns: Seq<Node>, q: Rho, obs: Seq<Ob>) -> bool {
    &&& v.ob.len() == obs.len()
    &&& forall|i: int, j: int| 0 <= i < j < v.ob.len() ==> #[trigger] v.ob[i] != #[trigger] v.ob[j]
    &&& forall|i: int| 0 <= i < obs.len() ==> private(v.mem, v.l, #[trigger] v.ob[i]) && obs[i].live == v.mem.objs[v.ob[i] as int].live
        && (obs[i].live ==> cks_ok(v, ns, q, obs[i].cs@, v.mem.objs[v.ob[i] as int].bytes))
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

/// The place of local `n`: `sem_eff_ev::loc_pl`. A dead public one has none here; MIR's may be named, and no access to it is defined.
pub fn local(a: &mut Arena, st: &SSt, f: usize, b: &Body, n: usize) -> (r: Option<SPl>)
    requires old(a).wf(), st_in(old(a).ns@, *st), f < st.frs@.len(),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(p) ==> pl_in(final(a).ns@, p) && n < st.frs@[f as int].locs@.len() && forall|v: Vw, q: Rho, fr: EFr|
            #[trigger] fr_ok(v, old(a).ns@, q, st.frs@[f as int], fr) && v.mem.objs[fr.locs[n as int] as int].live && (forall|k: nat| (#[trigger] (v.l.at)(k)) is Some ==> !crate::eff_abi::frozen(v.mem, k))
                && crate::ef_place::seats(v.kn, v.mem, v.l) ==> (loc_pl(*b, v.mem, fr, n as nat) matches Ok(pl) && pl_ok(v, final(a).ns@, q, p, pl)),
{
    let ghost a0 = *a;
    assert(fr_in(a0.ns@, st.frs@[f as int]));
    let ls = &st.frs[f].locs;
    if n >= ls.len() || n >= b.locals.len() { return None; }
    let k = ls[n];
    let z = konst(a, 0);
    proof { lemma_ext(a0, *a); }
    let p = match k { LK::Priv(ob) => PK::Own { ob, off: z }, LK::Pub(t) => PK::Word(t) };
    let r = SPl { p, meta: None, ty: b.locals[n].ty, var: None };
    proof {
        assert forall|v: Vw, q: Rho, fr: EFr| #[trigger] fr_ok(v, a0.ns@, q, st.frs@[f as int], fr) && v.mem.objs[fr.locs[n as int] as int].live
            && (forall|k: nat| (#[trigger] (v.l.at)(k)) is Some ==> !crate::eff_abi::frozen(v.mem, k)) && crate::ef_place::seats(v.kn, v.mem, v.l)
            implies (loc_pl(*b, v.mem, fr, n as nat) matches Ok(pl) && pl_ok(v, a.ns@, q, r, pl)) by {
            assert(loc_ok(v, a0.ns@, q, k, fr.locs[n as int]));
            reveal(crate::ef_place::seats);
            assert(k is Pub ==> crate::eff_abi::seen(v.mem, v.l, fr.locs[n as int]));
            if let LK::Pub(t) = k { vstd::arithmetic::div_mod::lemma_small_mod(val(a0.ns@, q, t) as nat, 0x1_0000_0000_0000_0000); }
        }
    }
    Some(r)
}

} // verus!

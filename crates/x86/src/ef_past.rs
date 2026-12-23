//! **Memories of the past.** `Ch::nu` holds the numbers that a run has settled for the bytes of pointers, by the memory they were read in. Every step of MIR that changes its memory
//! leads to one that no earlier read was made in: writes, objects and mappings only become more, and what is dead stays dead.
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{kill, put_bytes};
use ctmir::sem_eff::{Mem, Obj, AB, PV};
use vstd::prelude::*;

verus! {

/// The memory `a` was before `b`, or is `b`.
pub open spec fn before(a: Mem, b: Mem) -> bool {
    &&& a.log.len() <= b.log.len() && a.maps.len() <= b.maps.len() && a.objs.len() <= b.objs.len()
    &&& forall|k: int| 0 <= k < a.objs.len() ==> ((#[trigger] b.objs[k]).live ==> a.objs[k].live)
}

/// Every number settled was read in `mem` or before.
pub open spec fn all_past(nu: Map<(Mem, PV), Seq<u8>>, mem: Mem) -> bool { forall|m: Mem, p: PV| #[trigger] nu.contains_key((m, p)) ==> before(m, mem) }

/// **After a step that changed the memory no number is settled for the new one**, and all are of the past still.
pub proof fn lemma_new(nu: Map<(Mem, PV), Seq<u8>>, a: Mem, b: Mem)
    requires all_past(nu, a), before(a, b), !before(b, a),
    ensures all_past(nu, b), forall|p: PV| !#[trigger] nu.contains_key((b, p)),
{
    assert forall|m: Mem, p: PV| #[trigger] nu.contains_key((m, p)) implies before(m, b) by {
        assert(before(m, a));
        assert forall|k: int| 0 <= k < m.objs.len() && (#[trigger] b.objs[k]).live implies m.objs[k].live by { assert(a.objs[k].live); }
    }
}

// ---- the steps ----

/// A write.
pub proof fn lemma_new_put(mem: Mem, id: nat, off: nat, bs: Seq<AB>)
    requires id < mem.objs.len(),
    ensures before(mem, put_bytes(mem, id, off, bs)), !before(put_bytes(mem, id, off, bs), mem),
{
}

/// The death of a live object.
pub proof fn lemma_new_kill(mem: Mem, id: nat)
    requires id < mem.objs.len(), mem.objs[id as int].live,
    ensures before(mem, kill(mem, id)), !before(kill(mem, id), mem),
{
    assert(!kill(mem, id).objs[id as int].live);
}

/// One more object.
pub proof fn lemma_new_more(mem: Mem, o: Obj)
    ensures before(mem, Mem { objs: mem.objs.push(o), ..mem }), !before(Mem { objs: mem.objs.push(o), ..mem }, mem),
{
}

/// One more mapping.
pub proof fn lemma_new_map(mem: Mem, x: (nat, nat))
    ensures before(mem, Mem { maps: mem.maps.push(x), ..mem }), !before(Mem { maps: mem.maps.push(x), ..mem }, mem),
{
}

} // verus!

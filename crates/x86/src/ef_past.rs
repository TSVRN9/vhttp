//! **Memories of the past.** `Ch::nu` holds the numbers that a run has settled for the bytes of pointers, by the memory they were read in. A step that changes MIR's memory leads to
//! one that no earlier read was made in: `older` is an order in which each step goes up, so a memory that is above another is not below it too.
#[cfg(verus_keep_ghost)]
use crate::refine::prefix;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{kill, put_bytes};
use ctmir::sem_eff::{Mem, Obj, AB, PV};
use vstd::prelude::*;

verus! {

/// Object `o` of `a` is `u` in `b`: only dead perhaps, or, if `b` has more writes (`!same`), with other bytes.
pub open spec fn aged(o: Obj, u: Obj, same: bool) -> bool {
    u.addr == o.addr && u.size == o.size && u.align == o.align && u.kind == o.kind && u.wr == o.wr && (u.live ==> o.live) && (same ==> u.bytes == o.bytes)
}

/// `b` is `a`, or a later memory of the same run.
#[verifier::opaque]
pub open spec fn older(a: Mem, b: Mem) -> bool {
    prefix(a.log, b.log) && prefix(a.maps, b.maps) && a.objs.len() <= b.objs.len() && forall|k: int| 0 <= k < a.objs.len() ==> aged(#[trigger] a.objs[k], b.objs[k], a.log.len() == b.log.len())
}

/// Every number settled was read in `mem` or before.
pub open spec fn all_past(nu: Map<(Mem, PV), Seq<u8>>, mem: Mem) -> bool { forall|k: (Mem, PV)| #[trigger] nu.contains_key(k) ==> older(k.0, mem) }

pub proof fn lemma_older_refl(a: Mem)
    ensures older(a, a),
{
    reveal(older);
    assert(a.log =~= a.log.take(a.log.len() as int));
    assert(a.maps =~= a.maps.take(a.maps.len() as int));
}

pub proof fn lemma_older_trans(a: Mem, b: Mem, c: Mem)
    requires older(a, b), older(b, c),
    ensures older(a, c),
{
    reveal(older);
    assert(a.log =~= c.log.take(a.log.len() as int));
    assert(a.maps =~= c.maps.take(a.maps.len() as int));
    assert forall|k: int| 0 <= k < a.objs.len() implies aged(#[trigger] a.objs[k], c.objs[k], a.log.len() == c.log.len()) by { assert(aged(b.objs[k], c.objs[k], b.log.len() == c.log.len())); }
}

/// Neither of two different memories is older than the other and younger.
pub proof fn lemma_older_anti(a: Mem, b: Mem)
    requires older(a, b), older(b, a),
    ensures a == b,
{
    reveal(older);
    assert(a.log =~= b.log);
    assert(a.maps =~= b.maps);
    assert(a.objs =~= b.objs) by {
        assert forall|k: int| 0 <= k < a.objs.len() implies a.objs[k] == b.objs[k] by { assert(aged(b.objs[k], a.objs[k], true)); }
    }
}

/// **After a step that changed the memory no number is settled for the new one**, and all are of the past still.
pub proof fn lemma_new(nu: Map<(Mem, PV), Seq<u8>>, a: Mem, b: Mem)
    requires all_past(nu, a), older(a, b),
    ensures all_past(nu, b), a != b ==> forall|p: PV| !#[trigger] nu.contains_key((b, p)),
{
    assert forall|k: (Mem, PV)| #[trigger] nu.contains_key(k) implies older(k.0, b) by { lemma_older_trans(k.0, a, b); }
    if a != b {
        assert forall|p: PV| !#[trigger] nu.contains_key((b, p)) by { if nu.contains_key((b, p)) { lemma_older_anti(a, b); } }
    }
}

// ---- the steps ----

/// A write.
pub proof fn lemma_older_put(mem: Mem, id: nat, off: nat, bs: Seq<AB>)
    requires id < mem.objs.len(),
    ensures older(mem, put_bytes(mem, id, off, bs)), mem != put_bytes(mem, id, off, bs),
{
    reveal(older);
    let m2 = put_bytes(mem, id, off, bs);
    assert(m2.log.len() == mem.log.len() + 1);
    assert(mem.log =~= m2.log.take(mem.log.len() as int));
    assert(mem.maps =~= m2.maps.take(mem.maps.len() as int));
}

/// The death of a live object.
pub proof fn lemma_older_kill(mem: Mem, id: nat)
    ensures older(mem, kill(mem, id)), id < mem.objs.len() && mem.objs[id as int].live ==> mem != kill(mem, id),
{
    reveal(older);
    let m2 = kill(mem, id);
    assert(mem.log =~= m2.log.take(mem.log.len() as int));
    assert(mem.maps =~= m2.maps.take(mem.maps.len() as int));
    if id < mem.objs.len() { assert(!m2.objs[id as int].live); }
}

/// One more object.
pub proof fn lemma_older_more(mem: Mem, m2: Mem, o: Obj)
    requires m2 == (Mem { objs: mem.objs.push(o), ..mem }),
    ensures older(mem, m2), mem != m2,
{
    reveal(older);
    assert(m2.objs.len() == mem.objs.len() + 1);
    assert(mem.log =~= m2.log.take(mem.log.len() as int));
    assert(mem.maps =~= m2.maps.take(mem.maps.len() as int));
}

/// One more mapping.
pub proof fn lemma_older_map(mem: Mem, m2: Mem, x: (nat, nat))
    requires m2 == (Mem { maps: mem.maps.push(x), ..mem }),
    ensures older(mem, m2), mem != m2,
{
    reveal(older);
    assert(m2.maps.len() == mem.maps.len() + 1);
    assert(mem.log =~= m2.log.take(mem.log.len() as int));
    assert(mem.maps =~= m2.maps.take(mem.maps.len() as int));
}

} // verus!

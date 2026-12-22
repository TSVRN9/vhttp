//! Receive: an ACK frame's step on a space's records, exact at the store (ruling P6ACK-R2; RFC 9002 A.7
//! `DetectAndRemoveAckedPackets`): `ack_exact`, `rs_on_ack`'s completeness, and the lemmas that carry it through the
//! ranges and the loss pass.
use super::sizes::Ents;
use super::*;
use crate::api_spec::conn_api::{SpecRecBatch, SpecRecord};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::recovery::sp;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::sent_store::rec_view;

verus! {

/// The record `q` but for D10's mark, which a range acknowledged just below it sets.
pub open spec fn same_rec(p: SpecRecord, q: SpecRecord) -> bool {
    p == (SpecRecord { acked_before: p.acked_before, ..q })
}

/// `e` holds the record `r`.
pub open spec fn held(e: Ents, r: SpecRecord) -> bool {
    exists|m: int| 0 <= m < e.len() && (#[trigger] e[m]).0 == r.pn && same_rec(r, rec_view(e[m].1))
}

/// Record `r` is in a batch of space `k` pushed from `base` on, as lost or as acknowledged.
pub open spec fn batched(b: Seq<SpecRecBatch>, base: nat, lost: bool, k: PacketKind, r: SpecRecord) -> bool {
    exists|i: int, j: int|
        base <= i < b.len() && b[i].lost == lost && b[i].space == sp(k) && 0 <= j < b[i].records.len() && same_rec(
            r,
            #[trigger] b[i].records[j],
        )
}

/// Every record of `e1` is one of `e0`'s.
pub open spec fn all_held(e0: Ents, e1: Ents) -> bool {
    forall|m: int| 0 <= m < e1.len() ==> held(e0, rec_view((#[trigger] e1[m]).1)) && e1[m].0 == e1[m].1.pn
}

/// One step on space `k`'s store, `m` to `n`: the records that left, all numbered in `[lo, hi]`, are the ones in the
/// batches it pushed from `base` on.
#[verifier::opaque]
pub open spec fn moved_to(m: Ents, n: Ents, b: Seq<SpecRecBatch>, base: nat, k: PacketKind, lost: bool, lo: u64, hi: u64) -> bool {
    &&& all_held(m, n)
    &&& forall|x: int| 0 <= x < m.len() ==> held(n, rec_view((#[trigger] m[x]).1)) || lo <= m[x].0 <= hi && batched(
        b,
        base,
        lost,
        k,
        rec_view(m[x].1),
    )
    &&& forall|i: int, j: int| base <= i < b.len() && 0 <= j < b[i].records.len() ==> held(m, #[trigger] b[i].records[j])
        && lo <= b[i].records[j].pn <= hi && b[i].lost == lost && b[i].space == sp(k)
}

/// Space `k`'s records `e0`, split by an ACK frame `a`: each is still in the store `n`, or in a batch pushed from `base`
/// on, acknowledged if `a` acknowledges it and lost if not; and the store and those batches hold no other record.
#[verifier::opaque]
pub open spec fn ack_split(e0: Ents, n: Ents, b: Seq<SpecRecBatch>, base: nat, k: PacketKind, a: SpecAck) -> bool {
    &&& all_held(e0, n)
    &&& forall|x: int| 0 <= x < e0.len() ==> (#[trigger] e0[x]).0 == e0[x].1.pn && (held(n, rec_view(e0[x].1)) || batched(
        b,
        base,
        !ack_contains(a, e0[x].0),
        k,
        rec_view(e0[x].1),
    ))
    &&& forall|i: int, j: int| base <= i < b.len() && 0 <= j < b[i].records.len() ==> held(e0, #[trigger] b[i].records[j])
        && b[i].lost == !ack_contains(a, b[i].records[j].pn) && b[i].space == sp(k)
}

/// No record of `s` is one `a` acknowledges.
pub open spec fn none_acked(s: Ents, a: SpecAck) -> bool {
    forall|x: int| 0 <= x < s.len() ==> !ack_contains(a, #[trigger] s[x].0)
}

/// What an ACK frame `a` of space `k` does to the records of `o` (ruling P6ACK-R2): every packet in flight that `a`
/// acknowledges leaves the store, into an acknowledged batch; no other packet is acknowledged, and one that leaves is
/// declared lost (§6.1); no record appears; the other spaces' stores are untouched.
#[verifier::opaque]
pub open spec fn ack_exact(o: RecSpaces, n: RecSpaces, k: PacketKind, a: SpecAck) -> bool {
    &&& none_acked(n.store(k).ents(), a)
    &&& ack_split(o.store(k).ents(), n.store(k).ents(), n.view().backlog, o.view().backlog.len(), k, a)
    &&& forall|k2: PacketKind| k2 != k ==> #[trigger] n.store(k2) == o.store(k2)
}

/// `b1` is `b` with batches pushed.
pub open spec fn grown(b: Seq<SpecRecBatch>, b1: Seq<SpecRecBatch>) -> bool {
    &&& b.len() <= b1.len()
    &&& forall|y: int| 0 <= y < b.len() ==> #[trigger] b1[y] == b[y]
}

pub(super) proof fn lemma_split_start(e: Ents, b: Seq<SpecRecBatch>, k: PacketKind, a: SpecAck)
    requires
        forall|x: int| 0 <= x < e.len() ==> (#[trigger] e[x]).0 == e[x].1.pn,
    ensures
        ack_split(e, e, b, b.len(), k, a),
{
    reveal(ack_split);
    assert forall|x: int| 0 <= x < e.len() implies held(e, rec_view((#[trigger] e[x]).1)) by {}
}

/// Records `i..j` of `m` leave, all numbered in `[lo, hi]`, as one batch if there are any; the rest stay in order.
pub(super) proof fn lemma_moved(
    m: Ents,
    n: Ents,
    b: Seq<SpecRecBatch>,
    b1: Seq<SpecRecBatch>,
    c: SpecRecBatch,
    k: PacketKind,
    lo: u64,
    hi: u64,
    i: int,
    j: int,
)
    requires
        0 <= i <= j <= m.len(),
        n.len() == m.len() - (j - i),
        forall|x: int| 0 <= x < m.len() ==> (#[trigger] m[x]).0 == m[x].1.pn,
        forall|y: int| 0 <= y < i ==> #[trigger] n[y] == m[y],
        forall|y: int| i <= y < n.len() ==> (#[trigger] n[y]).0 == m[y + j - i].0 && same_rec(
            rec_view(n[y].1),
            rec_view(m[y + j - i].1),
        ),
        forall|x: int| i <= x < j ==> lo <= (#[trigger] m[x]).0 <= hi,
        b1 == if i < j { b.push(c) } else { b },
        c.space == sp(k),
        c.records == crate::sent_store::recs_view(m.subrange(i, j)),
    ensures
        moved_to(m, n, b1, b.len(), k, c.lost, lo, hi),
        grown(b, b1),
{
    reveal(moved_to);
    let s = m.subrange(i, j);
    assert forall|y: int| 0 <= y < n.len() implies held(m, rec_view((#[trigger] n[y]).1)) && n[y].0 == n[y].1.pn by {
        let x = if y < i { y } else { y + j - i };
        assert(m[x].0 == n[y].0);
    }
    assert forall|x: int| 0 <= x < m.len() implies held(n, rec_view((#[trigger] m[x]).1)) || lo <= m[x].0 <= hi && batched(
        b1,
        b.len(),
        c.lost,
        k,
        rec_view(m[x].1),
    ) by {
        if x < i {
            assert(n[x] == m[x]);
        } else if x < j {
            assert(s[x - i] == m[x]);
            assert(b1[b.len() as int].records[x - i] == rec_view(m[x].1));
        } else {
            let y = x - (j - i);
            assert(n[y].0 == m[y + j - i].0);
        }
    }
    assert forall|p: int, q: int| b.len() <= p < b1.len() && 0 <= q < b1[p].records.len() implies held(
        m,
        #[trigger] b1[p].records[q],
    ) && lo <= b1[p].records[q].pn <= hi && b1[p].lost == c.lost && b1[p].space == sp(k) by {
        assert(b1[p] == c);
        assert(s[q] == m[i + q]);
        assert(c.records[q] == rec_view(m[i + q].1));
    }
}

/// `held` through a store whose every record `e` holds.
proof fn lemma_held_trans(e: Ents, m: Ents, r: SpecRecord)
    requires
        all_held(e, m),
        held(m, r),
    ensures
        held(e, r),
{
    let y = choose|y: int| 0 <= y < m.len() && (#[trigger] m[y]).0 == r.pn && same_rec(r, rec_view(m[y].1));
    let q = rec_view(m[y].1);
    let x = choose|x: int| 0 <= x < e.len() && (#[trigger] e[x]).0 == q.pn && same_rec(q, rec_view(e[x].1));
    assert(e[x].0 == r.pn && same_rec(r, rec_view(e[x].1)));
}

/// A batch stays pushed as the backlog grows, and holds a record that is `r` but for the mark.
proof fn lemma_batched_grown(b: Seq<SpecRecBatch>, b1: Seq<SpecRecBatch>, base: nat, base1: nat, lost: bool, k: PacketKind, q: SpecRecord, r: SpecRecord)
    requires
        batched(b, base1, lost, k, q),
        grown(b, b1),
        base <= base1,
        same_rec(r, q),
    ensures
        batched(b1, base, lost, k, r),
{
    let (i, j) = choose|i: int, j: int|
        base1 <= i < b.len() && b[i].lost == lost && b[i].space == sp(k) && 0 <= j < b[i].records.len() && same_rec(
            q,
            #[trigger] b[i].records[j],
        );
    assert(b1[i] == b[i]);
    assert(same_rec(r, b1[i].records[j]));
}

/// A step after `ack_split`: what it moved is acknowledged or lost as `a` has it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_ack_split_step(
    e: Ents,
    m: Ents,
    n: Ents,
    b: Seq<SpecRecBatch>,
    b1: Seq<SpecRecBatch>,
    base: nat,
    k: PacketKind,
    a: SpecAck,
    lost: bool,
    lo: u64,
    hi: u64,
)
    requires
        ack_split(e, m, b, base, k, a),
        moved_to(m, n, b1, b.len(), k, lost, lo, hi),
        grown(b, b1),
        base <= b.len(),
        forall|x: int| 0 <= x < m.len() && lo <= (#[trigger] m[x]).0 <= hi ==> ack_contains(a, m[x].0) == !lost,
    ensures
        ack_split(e, n, b1, base, k, a),
{
    hide(ack_contains);
    reveal(ack_split);
    reveal(moved_to);
    assert forall|y: int| 0 <= y < n.len() implies held(e, rec_view((#[trigger] n[y]).1)) && n[y].0 == n[y].1.pn by {
        lemma_held_trans(e, m, rec_view(n[y].1));
    }
    assert forall|x: int| 0 <= x < e.len() implies (#[trigger] e[x]).0 == e[x].1.pn && (held(n, rec_view(e[x].1)) || batched(
        b1,
        base,
        !ack_contains(a, e[x].0),
        k,
        rec_view(e[x].1),
    )) by {
        let r = rec_view(e[x].1);
        if held(m, r) {
            let y = choose|y: int| 0 <= y < m.len() && (#[trigger] m[y]).0 == r.pn && same_rec(r, rec_view(m[y].1));
            let q = rec_view(m[y].1);
            if held(n, q) {
                let z = choose|z: int| 0 <= z < n.len() && (#[trigger] n[z]).0 == q.pn && same_rec(q, rec_view(n[z].1));
                assert(n[z].0 == r.pn && same_rec(r, rec_view(n[z].1)));
            } else {
                lemma_batched_grown(b1, b1, base, b.len(), lost, k, q, r);
                assert(m[y].0 == e[x].0);
            }
        } else {
            lemma_batched_grown(b, b1, base, base, !ack_contains(a, e[x].0), k, r, r);
        }
    }
    assert forall|i: int, j: int| base <= i < b1.len() && 0 <= j < b1[i].records.len() implies held(
        e,
        #[trigger] b1[i].records[j],
    ) && b1[i].lost == !ack_contains(a, b1[i].records[j].pn) && b1[i].space == sp(k) by {
        let r = b1[i].records[j];
        if i < b.len() {
            assert(b1[i] == b[i]);
            assert(b[i].records[j] == r);
        } else {
            let y = choose|y: int| 0 <= y < m.len() && (#[trigger] m[y]).0 == r.pn && same_rec(r, rec_view(m[y].1));
            assert(ack_contains(a, m[y].0) == !lost);
            lemma_held_trans(e, m, r);
        }
    }
}

/// Range `idx` of `a`, `[lo, hi]`, after `ack_split`.
pub(super) proof fn lemma_split_range(
    e: Ents,
    m: Ents,
    n: Ents,
    b: Seq<SpecRecBatch>,
    b1: Seq<SpecRecBatch>,
    base: nat,
    k: PacketKind,
    a: SpecAck,
    idx: int,
    lo: u64,
    hi: u64,
)
    requires
        ack_split(e, m, b, base, k, a),
        moved_to(m, n, b1, b.len(), k, false, lo, hi),
        grown(b, b1),
        base <= b.len(),
        -1 <= idx < a.ranges.len(),
        crate::ack::ack_range(a, idx) == (lo as int, hi as int),
    ensures
        ack_split(e, n, b1, base, k, a),
{
    assert forall|x: int| 0 <= x < m.len() && lo <= (#[trigger] m[x]).0 <= hi implies ack_contains(a, m[x].0) by {
        assert(crate::ack::ack_range(a, idx).0 <= m[x].0 <= crate::ack::ack_range(a, idx).1);
    }
    lemma_ack_split_step(e, m, n, b, b1, base, k, a, false, lo, hi);
}

/// The loss pass after the ranges: it finds no acknowledged record, so all it moves is lost, unacknowledged.
pub(super) proof fn lemma_split_lost(
    e: Ents,
    m: Ents,
    n: Ents,
    b: Seq<SpecRecBatch>,
    b1: Seq<SpecRecBatch>,
    base: nat,
    k: PacketKind,
    a: SpecAck,
)
    requires
        ack_split(e, m, b, base, k, a),
        none_acked(m, a),
        moved_to(m, n, b1, b.len(), k, true, 0, u64::MAX),
        grown(b, b1),
        base <= b.len(),
    ensures
        ack_split(e, n, b1, base, k, a),
        none_acked(n, a),
{
    hide(ack_contains);
    lemma_ack_split_step(e, m, n, b, b1, base, k, a, true, 0, u64::MAX);
    reveal(moved_to);
    assert forall|y: int| 0 <= y < n.len() implies !ack_contains(a, #[trigger] n[y].0) by {
        let q = rec_view(n[y].1);
        let x = choose|x: int| 0 <= x < m.len() && (#[trigger] m[x]).0 == q.pn && same_rec(q, rec_view(m[x].1));
        assert(m[x].0 == n[y].0);
    }
}

} // verus!

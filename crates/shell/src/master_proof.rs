//! The proofs of the master statement's clauses (`master.rs`), as far as they go: F, memory (`mem_bounded`), and G, time
//! (`cost_ok`).
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::master::*;
#[allow(unused_imports)]
use crate::theorem::*;
#[allow(unused_imports)]
use quic::route::{ConnId, MAX_CONNS};

verus! {

// =====================================================================================================================
// F. Memory
// =====================================================================================================================

/// The bytes each slot holds, in the order `slots_mem` sums them.
pub open spec fn slot_bytes(m: Map<ConnId, SpecSlot>) -> Seq<nat>
    decreases m.dom().len(),
    via slot_bytes_decreases
{
    if m.dom().finite() && m.dom().len() > 0 {
        let c = m.dom().choose();
        slot_bytes(m.remove(c)).push(m[c].mem)
    } else {
        Seq::empty()
    }
}

#[via_fn]
proof fn slot_bytes_decreases(m: Map<ConnId, SpecSlot>) {
    if m.dom().finite() && m.dom().len() > 0 {
        let c = m.dom().choose();
        assert(m.dom().contains(c));
        assert(m.remove(c).dom() =~= m.dom().remove(c));
    }
}

proof fn lemma_slot_bytes(m: Map<ConnId, SpecSlot>, cap: nat)
    requires
        m.dom().finite(),
        forall|c: ConnId| #[trigger] m.contains_key(c) ==> m[c].mem <= cap,
    ensures
        slot_bytes(m).len() == m.dom().len(),
        forall|i: int| 0 <= i < slot_bytes(m).len() ==> #[trigger] slot_bytes(m)[i] <= cap,
        slot_bytes(m).fold_left(0nat, |s: nat, x: nat| s + x) == slots_mem(m),
    decreases m.dom().len(),
{
    let f = |s: nat, x: nat| s + x;
    if m.dom().len() > 0 {
        let c = m.dom().choose();
        assert(m.dom().contains(c));
        assert(m.contains_key(c));
        assert(m.remove(c).dom() =~= m.dom().remove(c));
        lemma_slot_bytes(m.remove(c), cap);
        let r = slot_bytes(m.remove(c));
        assert(slot_bytes(m) == r.push(m[c].mem));
        assert(slot_bytes(m).drop_last() =~= r);
        assert(slot_bytes(m).fold_left(0nat, f) == f(r.fold_left(0nat, f), m[c].mem));
    } else {
        assert(slot_bytes(m).fold_left(0nat, f) == 0);
    }
}

/// F, from the unit layer's sum (`Units::lemma_wf`).
pub proof fn lemma_mem_bounded(s: SpecServer, mem: nat, tables: nat, steps: Seq<nat>)
    requires
        crate::theorem::mem_ok(s),
        s.slots.dom().finite(),
        mem == slots_mem(s.slots) + tables,
        tables <= mem_tables(),
        mem <= MEM_TOTAL(),
    ensures
        mem_bounded(Res { conns: slot_bytes(s.slots), mem, steps }),
{
    lemma_slot_bytes(s.slots, mem_conn());
}

// =====================================================================================================================
// G. Time
// =====================================================================================================================

/// No clock is read in `h` from `n` on: the clock reads are `h.take(n)`'s.
proof fn lemma_clocks_rest(h: Seq<Ev>, n: int)
    requires
        0 <= n <= h.len(),
        forall|i: int| n <= i < h.len() ==> !(#[trigger] h[i] is Clock),
    ensures
        clocks(h) == clocks(h.take(n)),
    decreases h.len(),
{
    if n == h.len() {
        assert(h.take(n) =~= h);
    } else {
        let p = h.drop_last();
        assert(!(h[h.len() - 1] is Clock));
        assert forall|i: int| n <= i < p.len() implies !(#[trigger] p[i] is Clock) by {
            assert(p[i] == h[i]);
        }
        lemma_clocks_rest(p, n);
        assert(p.take(n) =~= h.take(n));
    }
}

/// The clock reads are positions of `h`, in order.
pub proof fn lemma_clocks_in(h: Seq<Ev>)
    ensures
        forall|i: int| 0 <= i < clocks(h).len() ==> 0 <= #[trigger] clocks(h)[i] < h.len() && h[clocks(h)[i]] is Clock,
        forall|i: int, j: int| 0 <= i < j < clocks(h).len() ==> #[trigger] clocks(h)[i] < #[trigger] clocks(h)[j],
    decreases h.len(),
{
    if h.len() > 0 {
        let p = h.drop_last();
        lemma_clocks_in(p);
        assert forall|i: int| 0 <= i < clocks(h).len() implies 0 <= #[trigger] clocks(h)[i] < h.len() && h[clocks(h)[i]] is Clock by {
            if i < clocks(p).len() {
                assert(clocks(h)[i] == clocks(p)[i]);
                assert(p[clocks(p)[i]] == h[clocks(p)[i]]);
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < clocks(h).len() implies #[trigger] clocks(h)[i] < #[trigger] clocks(h)[j] by {
            assert(clocks(h)[i] == clocks(p)[i]);
            if j < clocks(p).len() {
                assert(clocks(h)[j] == clocks(p)[j]);
            }
        }
    }
}

/// A turn reads the clock once, first.
pub proof fn lemma_turn_clocks(h0: Seq<Ev>, h1: Seq<Ev>, last_now: u64)
    requires
        turn_events_ok(h0, h1, last_now),
    ensures
        clocks(h1) == clocks(h0).push(h0.len() as int),
{
    let n = h0.len() as int;
    assert forall|i: int| n + 1 <= i < h1.len() implies !(#[trigger] h1[i] is Clock) by {}
    lemma_clocks_rest(h1, n + 1);
    let q = h1.take(n + 1);
    assert(q.last() == h1[n]);
    assert(q.drop_last() =~= h1.take(n));
}

/// G for a history a turn extended.
pub proof fn lemma_cost_turn(h0: Seq<Ev>, h1: Seq<Ev>, last_now: u64, r0: Res, r1: Res, used: nat)
    requires
        cost_ok(h0, r0),
        turn_events_ok(h0, h1, last_now),
        used <= x_turn(turn_in(h0, h1), turn_out(h0, h1), n_max()),
        r1.steps == r0.steps.push(used),
    ensures
        cost_ok(h1, r1),
{
    let n = h0.len() as int;
    let c0 = clocks(h0);
    let c1 = clocks(h1);
    lemma_turn_clocks(h0, h1, last_now);
    lemma_clocks_in(h0);
    assert forall|i: int| 0 <= i < r1.steps.len() implies #[trigger] r1.steps[i] <= x_turn(
        recv_bytes(turn_of(h1, i)),
        sent_bytes(turn_of(h1, i)),
        n_max(),
    ) by {
        if i < c0.len() {
            assert(r1.steps[i] == r0.steps[i]);
            assert(0 <= c0[i] < n);
            assert(c1[i] == c0[i]);
            if i + 1 < c0.len() {
                assert(0 <= c0[i + 1] < n);
                assert(c1[i + 1] == c0[i + 1]);
                assert(c0[i] < c0[i + 1]);
                assert(h1.take(n).subrange(c0[i], c0[i + 1]) =~= h1.subrange(c0[i], c0[i + 1]));
            } else {
                assert(h1.take(n).subrange(c0[i], n) =~= h1.subrange(c0[i], n));
            }
            assert(turn_of(h1, i) == turn_of(h0, i));
        } else {
            assert(turn_of(h1, i) == h1.subrange(n, h1.len() as int));
        }
    }
}

/// A history with no clock read has had no turn.
pub proof fn lemma_cost_boot(h: Seq<Ev>, r: Res)
    requires
        forall|i: int| 0 <= i < h.len() ==> !(#[trigger] h[i] is Clock),
        r.steps.len() == 0,
    ensures
        cost_ok(h, r),
{
    lemma_clocks_rest(h, 0);
    assert(h.take(0) =~= Seq::<Ev>::empty());
}

} // verus!

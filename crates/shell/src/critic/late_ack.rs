//! What excuses a wait for the client ends by itself: an acknowledgement or a loss is still to come. A packet declared lost and acknowledged
//! afterwards (RFC 9000 §13.3) brings neither (MM-200), and a few bytes of the connection's credit left are no reason to wait (MM-201).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::debt::{free, lemma_one_stream_holds_all_rejects};
#[cfg(verus_keep_ghost)]
use crate::critic::held::{lemma_none_in_flight_rejects, new_due};
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::ranges::FLOOR;

verus! {

/// Every packet sent with a STREAM frame was acknowledged or declared lost: nothing of a stream is in flight.
pub open spec fn none_flies(h: Seq<Ev>, a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < frames_out(h, a).len() && (#[trigger] frames_out(h, a)[i]).f is Stream ==> is_acked(a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn)
        || is_lost(a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn)
}

/// The client's credit lets something new go: some of the connection's is left, and some of each stream's that has bytes to send.
pub open spec fn credit_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    let ev = tls(h, cfg, l, a).1;
    let (s, g) = (frames_out(h, a), frames_in(h, a));
    &&& high_all(s) < may_send_all(ev, g)
    &&& forall|j: u64| #[trigger] l.out.contains_key(j) && high(s, j) < l.out[j].len() ==> high(s, j) < may_send(ev, g, j)
}

proof fn lemma_none_way(h: Seq<Ev>, a: Seq<Act>)
    requires
        none_flies(h, a),
    ensures
        forall|j: u64, o: nat| !#[trigger] on_way(h, a, j, o),
        forall|j: u64| !#[trigger] airborne(h, a, j),
{
    let fo = frames_out(h, a);
    assert forall|j: u64, o: nat| !#[trigger] on_way(h, a, j, o) by {
        if on_way(h, a, j, o) {
            let i = choose|i: int| 0 <= i < fo.len() && (|x: Fr| covers(x, j, o))(#[trigger] fo[i]) && !is_acked(a, fo[i].k, fo[i].pn) && !is_lost(
                a,
                fo[i].k,
                fo[i].pn,
            );
            assert(fo[i].f is Stream);
        }
    }
}

proof fn lemma_none_busy(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        none_flies(h, a),
        credit_left(h, cfg, l, a),
    ensures
        forall|j: u64| !#[trigger] stuck(h, l, a, j),
        forall|j: u64| !#[trigger] busy(h, cfg, l, a, j),
{
    lemma_none_way(h, a);
}

/// Nothing of any stream is in flight and there is credit: a server that sleeps on a new byte is refused, however many streams have bytes to
/// send, however few bytes the credit lets go, and whatever the client acknowledged late. Its premises are facts of the run alone.
pub proof fn lemma_nothing_to_come_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, n: nat, until: Option<u64>)
    requires
        new_due(h, cfg, l, a, id, n),
        none_flies(h, a),
        credit_left(h, cfg, l, a),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    lemma_none_way(h, a);
    lemma_none_busy(h, cfg, l, a);
    assert forall|js: Seq<u64>| !#[trigger] ten_busy(h, cfg, l, a, js, id) by {
        if ten_busy(h, cfg, l, a, js, id) {
            assert(busy(h, cfg, l, a, js[0]));
        }
    }
    lemma_none_in_flight_rejects(h, cfg, l, a, id, n, until);
}

/// MM-200 (fixed): byte `o` of the stream was in the `i`-th frame, whose packet was declared lost and then acknowledged. It was on its way by the
/// old clause (some packet not `missing` had it, and none acknowledged in time) and stayed so for ever: each excuse that rests on a byte on its
/// way (`short_run`, `gap_run`, `queue_out`) had no end.
pub proof fn lemma_late_ack_on_way_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, o: nat, i: int, n: nat, until: Option<u64>)
    requires
        new_due(h, cfg, l, a, id, n),
        none_flies(h, a),
        credit_left(h, cfg, l, a),
        0 <= i < frames_out(h, a).len() && covers(frames_out(h, a)[i], id, o),
        is_lost(a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn) && ack_got(h, a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn),
        !byte_reached(h, a, id, o),
    ensures
        carried_by(h, a, |x: Fr| covers(x, id, o)) && !byte_reached(h, a, id, o),
        !on_way(h, a, id, o),
        !asleep_ok(h, cfg, l, a, until),
{
    lemma_none_way(h, a);
    lemma_nothing_to_come_rejects(h, cfg, l, a, id, n, until);
    let p = |x: Fr| covers(x, id, o);
    assert(p(frames_out(h, a)[i]));
}

/// MM-201 (fixed): fewer than `FLOOR` bytes of the connection's credit are left, and nothing is in flight. By the old clause that alone made every
/// stream with bytes to send `unfunded`, so eleven of them, each excused by the ten others, slept for ever.
pub proof fn lemma_last_credit_excuses_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, n: nat, until: Option<u64>)
    requires
        new_due(h, cfg, l, a, id, n),
        none_flies(h, a),
        credit_left(h, cfg, l, a),
        may_send_all(tls(h, cfg, l, a).1, frames_in(h, a)) - high_all(frames_out(h, a)) < FLOOR,
    ensures
        forall|j: u64| l.out.contains_key(j) && high(frames_out(h, a), j) < l.out[j].len() ==> !#[trigger] unfunded(h, cfg, l, a, j),
        !asleep_ok(h, cfg, l, a, until),
{
    lemma_none_busy(h, cfg, l, a);
    lemma_nothing_to_come_rejects(h, cfg, l, a, id, n, until);
}

/// An ACK named a packet with byte `o` of stream `id`, or its end there.
pub open spec fn byte_late(h: Seq<Ev>, a: Seq<Act>, id: u64, o: nat) -> bool {
    acked_late(h, a, |x: Fr| covers(x, id, o))
}

/// The client acknowledged each byte of stream `id` up to its end at `e`, in time or after its packet was declared lost, and has nothing of the stream
/// still on its way to it; and its own side is over.
pub open spec fn told_late(h: Seq<Ev>, a: Seq<Act>, id: u64, e: nat) -> bool {
    let g = frames_in(h, a);
    &&& reset_by(g, id) || exists|n: nat| #[trigger] ended_at(g, id, n) && bytes_in(g, id).len() == n
    &&& ended_at(frames_out(h, a), id, e) && !reset_by(frames_out(h, a), id)
    &&& forall|o: nat| o <= e ==> #[trigger] byte_late(h, a, id, o)
}

proof fn lemma_late_over(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, e: nat)
    requires
        none_flies(h, a),
        told_late(h, a, id, e),
    ensures
        stream_over(h, cfg, l, a, id),
{
    lemma_none_way(h, a);
    let fo = frames_out(h, a);
    assert forall|o: nat| o <= e implies #[trigger] byte_there(h, a, id, o) by {
        let p = |x: Fr| covers(x, id, o);
        assert(byte_late(h, a, id, o));
        if flies_with(h, a, p) && !reached_them(h, a, p) {
            assert(on_way(h, a, id, o));
        }
    }
}

/// MM-200's other half: a stream whose end the client acknowledged late was never over, so a server that gave no more request streams once all
/// but one of them were so could sleep for ever.
pub proof fn lemma_late_end_never_over_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, n: u64, x: int, e: spec_fn(int) -> nat)
    requires
        free(h, cfg, l, a),
        none_flies(h, a),
        cfg.params@.initial_max_streams_bidi >= 100,
        n == max_streams(kept_out(h, a), true, cfg.params@.initial_max_streams_bidi) && 0 < n < vstd::arithmetic::power2::pow2(60),
        opened_up_to(frames_in(h, a), (4 * (n - 1)) as u64),
        forall|k: int| 0 <= k < n && k != x ==> told_late(h, a, (4 * k) as u64, #[trigger] e(k)),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    assert forall|k: int| 0 <= k < n && k != x implies #[trigger] stream_over(h, cfg, l, a, (4 * k) as u64) by {
        lemma_late_over(h, cfg, l, a, (4 * k) as u64, e(k));
    }
    lemma_one_stream_holds_all_rejects(h, cfg, l, a, until, n, x);
}

} // verus!

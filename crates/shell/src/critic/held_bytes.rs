//! New bytes that a lawful server keeps back, and a table of packets sent that is full (MM-101, MM-102): the statement took both for debts
//! left unpaid. And the breach nearest to each, which it still refuses.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::debt::{free, lemma_debt, lemma_drip_not_owed, lemma_stream_owed, owing};
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::MAX_RECORDS;
#[cfg(verus_keep_ghost)]
use quic::ranges::{FLOOR, MAX_FLUSH};
#[cfg(verus_keep_ghost)]
use quic::send_stream::MAX_SEND_RANGES;

verus! {

/// MM-101 (fixed), which was too strict: the client gives credit a few bytes at a time and acknowledges none of the `MAX_FLUSH` small pieces
/// that went; the server had to send a piece more for each grant.
pub proof fn lemma_piece_for_each_grant_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, o: nat, until: Option<u64>)
    requires
        high(frames_out(h, a), id) <= o && high(frames_out(h, a), id) < l.out[id].len(),
        new_ready(h, cfg, l, a, id) < FLOOR,
        short_open(h, a, id, frames_out(h, a).len()) >= MAX_FLUSH,
    ensures
        !owing(h, cfg, l, a, until, Duty::Stream(id, o)),
{
    reveal(dripping);
    lemma_drip_not_owed(h, cfg, l, a, id, o, until);
}

/// The breach: `FLOOR` new bytes or more may go, or fewer small pieces than `MAX_FLUSH` wait for their acknowledgment, and the server sleeps on them.
pub proof fn lemma_sits_on_bytes_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, o: nat, until: Option<u64>)
    requires
        free(h, cfg, l, a),
        owes_stream(h, cfg, a, l, id, o),
        has_credit(h, cfg, l, a, id, o),
        new_ready(h, cfg, l, a, id) >= FLOOR || short_open(h, a, id, frames_out(h, a).len()) < MAX_FLUSH,
        acked_apart(h, a, id, high(frames_out(h, a), id)) < MAX_SEND_RANGES,
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    reveal(dripping);
    lemma_stream_owed(h, cfg, l, a, id, o, until);
    lemma_debt(h, cfg, l, a, until, Duty::Stream(id, o));
}

/// A server that keeps bytes back though the client acknowledged all that went of the stream is refused: a client that answers is served.
pub proof fn lemma_waits_for_nothing_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, o: nat, until: Option<u64>)
    requires
        free(h, cfg, l, a),
        owes_stream(h, cfg, a, l, id, o),
        has_credit(h, cfg, l, a, id, o),
        forall|x: nat| x < high(frames_out(h, a), id) ==> #[trigger] byte_acked(h, a, id, x),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    let s = frames_out(h, a);
    lemma_none_open(h, a, id, s.len());
    lemma_none_apart(h, a, id, high(s, id));
    lemma_sits_on_bytes_rejects(h, cfg, l, a, id, o, until);
}

proof fn lemma_high_up(s: Seq<Fr>, id: u64, n: int)
    requires
        0 <= n <= s.len(),
    ensures
        high(s.take(n), id) <= high(s, id),
    decreases s.len(),
{
    if n < s.len() {
        lemma_high_up(s.drop_last(), id, n);
        assert(s.drop_last().take(n) =~= s.take(n));
    } else {
        assert(s.take(n) =~= s);
    }
}

proof fn lemma_none_open(h: Seq<Ev>, a: Seq<Act>, id: u64, n: nat)
    requires
        forall|x: nat| x < high(frames_out(h, a), id) ==> #[trigger] byte_acked(h, a, id, x),
    ensures
        short_open(h, a, id, n) == 0,
    decreases n,
{
    hide(byte_acked);
    let s = frames_out(h, a);
    if 0 < n <= s.len() {
        lemma_none_open(h, a, id, (n - 1) as nat);
        lemma_high_up(s, id, n as int);
    }
}

proof fn lemma_none_apart(h: Seq<Ev>, a: Seq<Act>, id: u64, n: nat)
    requires
        forall|x: nat| x < n ==> #[trigger] byte_acked(h, a, id, x),
    ensures
        acked_apart(h, a, id, n) == 0,
    decreases n,
{
    hide(byte_acked);
    if n > 1 {
        lemma_none_apart(h, a, id, (n - 1) as nat);
        assert(byte_acked(h, a, id, (n - 2) as nat));
    }
}

/// MM-102 (fixed), which was too strict: a client that acknowledges nothing of many small packets, which the congestion window has room for,
/// had to be sent more of them, and each remembered. The number is the server's own to choose: no RFC gives one.
pub proof fn lemma_remember_without_end_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        sent_unsettled(h, cfg, l, a, pkts(h, a)) >= MAX_RECORDS,
    ensures
        !may_go(h, cfg, l, a),
{
}

/// The breach: a challenge waits for its answer, which the window lets go, and the server sleeps for want of room to remember it. RFC 9000 §8.2.2
/// has congestion control as the only ground to delay a PATH_RESPONSE.
pub proof fn lemma_echo_waits_for_table_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Seq<u8>, until: Option<u64>)
    requires
        debt(h, cfg, l, a, until, Duty::Echo(n, x)),
        may_fly(h, cfg, l, a),
        may_reach(h, cfg, l, a, ev_peer(h[a[n]->Opened_at])),
        sent_unsettled(h, cfg, l, a, pkts(h, a)) >= MAX_RECORDS,
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    hide(debt);
    assert(owes(h, cfg, l, a, until, Duty::Echo(n, x)));
}

/// The breach: with nothing in flight there is room, so a server that holds back then is refused as before.
pub proof fn lemma_none_in_flight_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        may_fly(h, cfg, l, a),
        forall|i: int| 0 <= i < pkts(h, a).len() ==> !flies(h, cfg, l, a, #[trigger] pkts(h, a)[i]),
    ensures
        may_go(h, cfg, l, a),
{
    lemma_none_remembered(h, cfg, l, a, pkts(h, a));
}

proof fn lemma_none_remembered(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, xs: Seq<Pkt>)
    requires
        forall|i: int| 0 <= i < xs.len() ==> !flies(h, cfg, l, a, #[trigger] xs[i]),
    ensures
        sent_unsettled(h, cfg, l, a, xs) == 0,
    decreases xs.len(),
{
    hide(flies);
    if xs.len() > 0 {
        assert(!flies(h, cfg, l, a, xs[xs.len() - 1]));
        assert forall|i: int| 0 <= i < xs.drop_last().len() implies !flies(h, cfg, l, a, #[trigger] xs.drop_last()[i]) by {
            assert(xs.drop_last()[i] == xs[i]);
        }
        lemma_none_remembered(h, cfg, l, a, xs.drop_last());
    }
}

} // verus!

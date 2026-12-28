//! How far two excuses to wait go, beside critic/held.rs (MM-101, MM-102): what waits for the client's acknowledgement waits for one that may come,
//! and a full table of packets sent keeps back neither a PATH_RESPONSE nor a HANDSHAKE_DONE.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::debt::free;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::N_DATA;

verus! {

/// The end of any frame of stream `id` is no further than the highest.
proof fn lemma_end_under(s: Seq<Fr>, id: u64, i: int)
    requires
        0 <= i < s.len(),
    ensures
        end_on(s[i].f, id) <= high(s, id),
    decreases s.len(),
{
    if i < s.len() - 1 {
        lemma_end_under(s.drop_last(), id, i);
        assert(s.drop_last()[i] == s[i]);
    }
}

/// A server that keeps new bytes back though the client acknowledged all that went of the stream is refused: a client that answers is served.
pub proof fn lemma_waits_for_nothing_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, n: nat, until: Option<u64>)
    requires
        crate::critic::held::new_due(h, cfg, l, a, id, n),
        forall|x: nat| x < high(frames_out(h, a), id) ==> #[trigger] byte_reached(h, a, id, x),
        may_send_all(tls(h, cfg, l, a).1, frames_in(h, a)) - high_all(frames_out(h, a)) >= quic::ranges::FLOOR || forall|j: u64|
            !#[trigger] stuck(h, l, a, j),
        forall|js: Seq<u64>| !#[trigger] ten_busy(h, cfg, l, a, js, id),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    hide(byte_reached);
    reveal(kept_back);
    let f = frames_out(h, a);
    assert forall|s: Seq<int>, o: nat| !#[trigger] short_run(h, a, id, s, o) by {
        if short_run(h, a, id, s, o) {
            assert(o < end_on(f[s[0]].f, id));
            lemma_end_under(f, id, s[0]);
            assert(byte_reached(h, a, id, o));
        }
    }
    assert forall|s: Seq<nat>, o: nat| !#[trigger] gap_run(h, a, id, s, o) by {
        if gap_run(h, a, id, s, o) {
            assert(o < s[0]);
            assert(byte_reached(h, a, id, o));
        }
    }
    assert forall|o: nat| !#[trigger] queue_out(h, a, id, o) by {
        if queue_out(h, a, id, o) {
            assert(byte_reached(h, a, id, o));
        }
    }
    crate::critic::held::lemma_not_held(h, cfg, l, a, id);
    crate::critic::held::lemma_new_owed(h, cfg, l, a, id, n, until);
}

/// The breach: a challenge waits for its answer, which the window lets go, and the server sleeps for want of room to remember it. RFC 9000 §8.2.2
/// has congestion control as the only ground to delay a PATH_RESPONSE.
#[verifier::spinoff_prover]
pub proof fn lemma_echo_waits_for_table_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Seq<u8>, until: Option<u64>)
    requires
        debt(h, cfg, l, a, until, Duty::Echo(n, x)),
        may_reach(h, cfg, l, a, ev_peer(h[a[n]->Opened_at])),
        !spent(h, cfg, l, a),
        tracked(h, cfg, l, a) >= N_DATA,
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    hide(debt);
    assert(owes(h, cfg, l, a, until, Duty::Echo(n, x)));
}

/// The breach: the handshake is complete, the window lets HANDSHAKE_DONE go, and the server sleeps for want of room to remember it (RFC 9001
/// §4.1.2: "as soon as").
#[verifier::spinoff_prover]
pub proof fn lemma_done_waits_for_table_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>)
    requires
        debt(h, cfg, l, a, until, Duty::Done),
        may_fly(h, cfg, l, a),
        !spent(h, cfg, l, a),
        tracked(h, cfg, l, a) >= N_DATA,
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    crate::critic::debt::lemma_owing(h, cfg, l, a, until, Duty::Done);
    crate::critic::debt::lemma_debt(h, cfg, l, a, until, Duty::Done);
}

/// The room of a datagram, and one place left in the table, is all these wait for.
#[verifier::spinoff_prover]
proof fn lemma_room_able(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Duty)
    requires
        d is Crypto || d is Retire || d is Stop || d is NewId || d is Data || d is StreamData || d is Streams,
        may_fly(h, cfg, l, a),
        !spent(h, cfg, l, a),
        tracked(h, cfg, l, a) == N_DATA - 1,
    ensures
        able(h, cfg, l, a, d),
{
    hide(tls);
    hide(spent);
}

#[verifier::spinoff_prover]
proof fn lemma_room_reset(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64)
    requires
        may_fly(h, cfg, l, a),
        !spent(h, cfg, l, a),
        tracked(h, cfg, l, a) == N_DATA - 1,
        stream_reset_due(h, a, id) || !clogged(h, l, a) && !all_busy(h, cfg, l, a),
    ensures
        able(h, cfg, l, a, Duty::Reset(id)),
{
    hide(tls);
    hide(spent);
    hide(clogged);
}

/// The breach: one place that is not a probe's is left in the table, and a server that says it is full is refused.
#[verifier::spinoff_prover]
pub proof fn lemma_table_with_room_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Duty, until: Option<u64>)
    requires
        debt(h, cfg, l, a, until, d),
        d is Crypto || d is Reset || d is Retire || d is Stop || d is NewId || d is Data || d is StreamData || d is Streams,
        may_fly(h, cfg, l, a),
        !spent(h, cfg, l, a),
        tracked(h, cfg, l, a) == N_DATA - 1,
        d matches Duty::Reset(id) ==> stream_reset_due(h, a, id) || !clogged(h, l, a) && !all_busy(h, cfg, l, a),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    if let Duty::Reset(id) = d {
        lemma_room_reset(h, cfg, l, a, id);
    } else {
        lemma_room_able(h, cfg, l, a, d);
    }
    crate::critic::debt::lemma_owing(h, cfg, l, a, until, d);
    crate::critic::debt::lemma_debt(h, cfg, l, a, until, d);
}

} // verus!

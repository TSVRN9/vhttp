//! Lawful runs of our own server that `master::act_ok` refuses (each is a fault of the statement, not of the server).
//! Their common cause: a server that closes the connection for a frame reads no further, and one that cannot send its close says nothing,
//! while the acts have the whole packet and only the closes that went. The runs: crates/quic/tests/closing_packet.rs. A finding is fixed when its
//! lemma no longer verifies.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::hs_deadline;
#[cfg(verus_keep_ghost)]
use quic::codes::PROTOCOL_VIOLATION;
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecOutPacket;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9000#section-19.15
//# If an endpoint receives a NEW_CONNECTION_ID frame that repeats a
//# previously issued connection ID with a different Stateless Reset
//# Token field value or a different Sequence Number field value, or if a
//# sequence number is used for different connection IDs, the endpoint
//# MAY treat that receipt as a connection error of type
//# PROTOCOL_VIOLATION.
/// Row mm-may-close-settled. The client's frames `i` and `j` give two IDs one number, and an ACK frame behind them acknowledges the packet `y`. The
/// server may close, does so at frame `j` and does not take the ACK. Its close, or the clock read before it, is refused: `y` is not
/// `Acked`, and an error that a server may, but need not, close for makes no connection `ending`.
pub proof fn lemma_may_close_before_ack_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, j: int, n: int, x: Act)
    requires
        a.len() > 0,
        0 <= i < j < frames_in(h, a).len(),
        ids_clash(frames_in(h, a)[i].f, frames_in(h, a)[j].f),
        !ending(h, cfg, l, a),
        0 <= n < pkts(h, a).len(),
        pkts(h, a)[n].counts,
        outstanding(h, cfg, l, a, pkts(h, a)[n]),
        fated(h, cfg, l, a, pkts(h, a)[n]) == Some(false),
        x is Sent || x is Tick,
    ensures
        may_close(h, cfg, l, a, false, PROTOCOL_VIOLATION),
        !act_ok(h, cfg, l, a, x),
{
    assert(!settled(h, cfg, l, a));
}

/// No beginning of `a` ends the connection.
#[verifier::opaque]
spec fn none_ends(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|n: int| 0 < n <= a.len() ==> !ending(h, cfg, l, #[trigger] a.take(n))
}

proof fn lemma_none_ends(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        none_ends(h, cfg, l, a),
        a.len() > 0,
    ensures
        none_ends(h, cfg, l, a.drop_last()),
        !ending(h, cfg, l, a),
{
    hide(ending);
    reveal(none_ends);
    let b = a.drop_last();
    assert forall|n: int| 0 < n <= b.len() implies !ending(h, cfg, l, #[trigger] b.take(n)) by {
        assert(b.take(n) =~= a.take(n));
    }
    assert(a.take(a.len() as int) =~= a);
}

/// So its end has no time.
proof fn lemma_no_end(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        none_ends(h, cfg, l, a),
    ensures
        end_at(h, cfg, l, a, false) is None,
    decreases a.len(),
{
    hide(ending);
    hide(end_at);
    if a.len() == 0 {
        lemma_no_end_yet(h, cfg, l, a);
    } else {
        lemma_none_ends(h, cfg, l, a);
        lemma_no_end(h, cfg, l, a.drop_last());
        lemma_no_end_here(h, cfg, l, a);
    }
}

proof fn lemma_no_end_yet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        a.len() == 0,
    ensures
        end_at(h, cfg, l, a, false) is None,
{
}

proof fn lemma_no_end_here(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        a.len() > 0,
        end_at(h, cfg, l, a.drop_last(), false) is None,
        !ending(h, cfg, l, a),
    ensures
        end_at(h, cfg, l, a, false) is None,
{
}

proof fn lemma_not_spent(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        !ending(h, cfg, l, a),
    ensures
        !spent(h, cfg, l, a),
{
}

/// None of the grounds of `gone_ok`: nothing ended the connection, and neither the idle timeout nor the handshake's deadline has passed.
proof fn lemma_no_ground(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        end_at(h, cfg, l, a, false) is None,
        !spent(h, cfg, l, a),
        !hs_complete(h, cfg, l, a),
        time_of(h, a) < hs_deadline(time_of(h, a.take(1))),
        idle_at(h, cfg, l, a, false) matches Some(t) ==> time_of(h, a) < t,
    ensures
        !gone_ok(h, cfg, l, a),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
//# Prior to validating the client address, servers MUST NOT send more
//# than three times as many bytes as the number of bytes they have
//# received.
/// Row mm-stop-no-budget. A server that is asked to stop closes a handshake (H3_NO_ERROR, `app_may`), but the client's address was sent all it may
/// be sent: the close cannot go, now or in the three PTOs that the state is kept (§10.2). Its end is refused: nothing the client did ends the
/// connection and no close is among the acts, so by these the state is due only at the idle timeout or the handshake's deadline.
pub proof fn lemma_silent_stop_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int)
    requires
        a.len() > 0,
        forall|n: int| 0 < n <= a.len() ==> !ending(h, cfg, l, #[trigger] a.take(n)),
        !hs_complete(h, cfg, l, a),
        time_of(h, a) < hs_deadline(time_of(h, a.take(1))),
        idle_at(h, cfg, l, a, false) matches Some(t) ==> time_of(h, a) < t,
    ensures
        !act_ok(h, cfg, l, a, Act::Gone { at }),
{
    assert(none_ends(h, cfg, l, a)) by {
        reveal(none_ends);
    }
    lemma_no_end(h, cfg, l, a);
    assert(a.take(a.len() as int) =~= a);
    lemma_not_spent(h, cfg, l, a);
    lemma_no_ground(h, cfg, l, a);
    crate::critic::clauses::lemma_gone_must(h, cfg, l, a, at);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3
//# An endpoint only changes the address to which it sends packets in
//# response to the highest-numbered non-probing packet.
/// (Fixed by MM-210; the statement refused this.) The client left the validated address `x` for another, came back, and is silent; the challenge that `x` got meanwhile had
/// no answer in time. The clock moves nobody: the acts have the connection at `x`, where the server stays.
pub proof fn lemma_come_back_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr)
    requires
        a.len() > 0,
        a.last() is Tick || a.last() is Lapsed,
        current_path(h, cfg, l, a.drop_last()) == x,
    ensures
        current_path(h, cfg, l, a) == x,
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.2
//# To protect the connection from failing due to such a spurious
//# migration, an endpoint MUST revert to using the last validated peer
//# address when validation of a new peer address fails.
/// (Fixed by MM-210; the statement refused this.) The client left `x`, the last address validated (act `n`), for `y`, which it never showed that it is at, and is silent: the
/// validations of both have just failed (`of`). The server goes back to `x`, given up or not, and the statement lets it.
pub proof fn lemma_back_to_the_last_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, y: Addr, n: int, of: ISet<Addr>)
    requires
        a.len() > 0,
        a.last() == (Act::Lapsed { of }),
        of.contains(x) && of.contains(y),
        x != y && on_path(h, a) == y,
        !proven_sure(h, a, y),
        proves_at(h, a, n, x) && usable_at(h, a, x),
        forall|m: int, z: Addr| n < m && #[trigger] proves_sure(h, a, m, z) ==> z == x,
    ensures
        path_ok(h, cfg, l, a, x),
{
    reveal(path_ok);
    reveal(may_leave);
}

} // verus!

//! Lawful runs of our own server that `master::act_ok` once refused (each was a fault of the statement, not of the server), and next to each the near
//! cases that it refuses still. Their common causes: a server that closes the connection for a frame reads no further, and one that cannot send its
//! close says nothing, while the acts have the whole packet and only the closes that went; and a path that the server leaves by its state, not by
//! the clock. The runs: crates/quic/tests/closing_packet.rs, path_given_up.rs.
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
use quic::conn::CLOSE_DATAGRAM_MAX;
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecOutPacket;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

verus! {

/// The client's frames `i` and `j` give two IDs one number, and an ACK frame behind them acknowledges the packet `n`. The server may close, does so at
/// frame `j` and does not take the ACK (RFC 9000 §19.15). What it does next is not refused for that, if it only closes from here on (`shuts`).
pub proof fn lemma_may_close_before_ack(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, j: int, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        a.len() > 0 && !(a.last() is Gone),
        0 <= i < j < frames_in(h, a).len(),
        ids_clash(frames_in(h, a)[i].f, frames_in(h, a)[j].f),
        only_closes(ps),
        quits(l.acts, a.len() as int) && !works_on(l.acts, a.len() as int),
        sent_allowed(h, cfg, l, a, at, ps, gens),
    ensures
        act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
        forall|t: int| 0 <= t < h.len() && h[t] is Clock ==> #[trigger] act_ok(h, cfg, l, a, Act::Tick { at: t }),
{
    hide(sent_allowed);
    lemma_clash_may_close(h, cfg, l, a, i, j);
    lemma_shuts(h, cfg, l, a, Act::Sent { at, ps, gens });
    assert forall|t: int| 0 <= t < h.len() && h[t] is Clock implies #[trigger] act_ok(h, cfg, l, a, Act::Tick { at: t }) by {
        lemma_shuts(h, cfg, l, a, Act::Tick { at: t });
    }
}

proof fn lemma_shuts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    requires
        may_close(h, cfg, l, a, false, PROTOCOL_VIOLATION),
        x is Tick || (x matches Act::Sent { ps, .. } && only_closes(ps)),
        quits(l.acts, a.len() as int) && !works_on(l.acts, a.len() as int),
    ensures
        shuts(h, cfg, l, a, x),
{
    reveal(shuts);
    assert(a.take(a.len() as int) =~= a);
    assert(close_known(h, cfg, l, a.take(a.len() as int), PacketKind::OneRtt, false, PROTOCOL_VIOLATION));
    assert(shut_from(h, cfg, l, a, a.len() as int));
}

proof fn lemma_clash_may_close(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, j: int)
    requires
        0 <= i < j < frames_in(h, a).len(),
        ids_clash(frames_in(h, a)[i].f, frames_in(h, a)[j].f),
    ensures
        may_close(h, cfg, l, a, false, PROTOCOL_VIOLATION),
{
}

/// The near cases, whatever error the server may close for. Packet `n` is acknowledged and not `Acked`, and nothing ended the connection. Then no
/// packet is opened, nothing is sent but a close, and not even the clock is read if the life goes on after (act `m`).
pub proof fn lemma_may_close_goes_on_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, m: int, x: Act)
    requires
        !ending(h, cfg, l, a),
        0 <= n < pkts(h, a).len(),
        pkts(h, a)[n].counts,
        outstanding(h, cfg, l, a, pkts(h, a)[n]),
        fated(h, cfg, l, a, pkts(h, a)[n]) == Some(false),
        live_act(x) || (x is Tick || x is Sent) && a.len() <= m < l.acts.len() && live_act(l.acts[m]),
    ensures
        !act_ok(h, cfg, l, a, x),
{
    reveal(shuts);
    assert(!settled(h, cfg, l, a));
}

/// The packet of act `n` is the first from the client's new address, no probe, and its frame `i` breaks a rule. The server permits no migration for it
/// (RFC 9000 §9.3): it closes, and the close may go to `to`, the address it was at.
pub proof fn lemma_close_stays(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, ps: Seq<SpecOutPacket>, n: int, i: int, c: u64)
    requires
        0 < n,
        frame_closed(h, cfg, l, a, n, i, c),
        !works_on(a, n + 1),
        to == current_path(h, cfg, l, a.take(n)),
        only_closes(ps) && closes_with(ps, c),
    ensures
        stays_to_close(h, cfg, l, a, to, ps),
{
    reveal(stays_to_close);
}

/// The near cases, each a datagram that is no probe and goes elsewhere than where the client is. It holds more than closes; or the packet that moved the
/// connection, act `n`, the last to be opened, broke no rule that the server closes for, so the close is for something else; or it goes to an address
/// that the connection was not at when that packet came.
#[verifier::spinoff_prover]
pub proof fn lemma_close_astray_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, k: int, n: int)
    requires
        ev_peer(h[at]) != current_path(h, cfg, l, a),
        0 <= k < ps.len() && !probing(ps[k].frames),
        0 <= n < a.len() && a[n] is Opened && forall|m: int| n < m < a.len() ==> !((#[trigger] a[m]) is Opened),
        !only_closes(ps) || (forall|i: int, c: u64| !#[trigger] frame_closed(h, cfg, l, a, n, i, c)) || ev_peer(h[at]) != current_path(h, cfg, l, a.take(n)),
        // nor is it the revert of a close (`reverts_to_close`)
        !only_closes(ps) || Some(ev_peer(h[at])) != last_valid(h, cfg, l, a, a.len()),
    ensures
        !act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
{
    let to = ev_peer(h[at]);
    assert(!stays_to_close(h, cfg, l, a, to, ps)) by {
        reveal(stays_to_close);
        if stays_to_close(h, cfg, l, a, to, ps) {
            let (m, i, c) = choose|m: int, i: int, c: u64| #[trigger] frame_closed(h, cfg, l, a, m, i, c) && 0 < m && !works_on(a, m + 1) && to == current_path(h, cfg, l, a.take(m))
                && closes_with(ps, c);
            if m < n {
                assert(live_act(a[n]));
            }
            assert(m == n);
        }
    }
    assert(!reverts_to_close(h, cfg, l, a, to, ps)) by {
        reveal(reverts_to_close);
    }
    crate::critic::clauses::lemma_off_path_rejects(h, cfg, l, a, at, ps, gens, k);
}

/// No beginning of `a` ends the connection: its end has no time.
proof fn lemma_no_end(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        forall|n: int| 0 < n <= a.len() ==> !ending(h, cfg, l, #[trigger] a.take(n)),
    ensures
        end_at(h, cfg, l, a, false) is None,
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        assert forall|n: int| 0 < n <= b.len() implies !ending(h, cfg, l, #[trigger] b.take(n)) by {
            assert(b.take(n) =~= a.take(n));
        }
        lemma_no_end(h, cfg, l, b);
        assert(a.take(a.len() as int) =~= a);
        lemma_no_end_here(h, cfg, l, a);
    }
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
        forall|n: int| !#[trigger] shut_unsaid(h, cfg, l, a, n),
    ensures
        !gone_ok(h, cfg, l, a),
{
}

/// A server that is asked to stop closes a handshake (H3_NO_ERROR, `app_may`), but the client's address was sent all it may be sent
/// (RFC 9000 §8.1): the close cannot go, after act `n - 1`, the clock read `t` at which it was asked, or in the three PTOs that the state is kept
/// (§10.2): none either at the first clock read past them. Then the state goes, though no act shows an end.
pub proof fn lemma_silent_stop(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, t: int)
    requires
        0 < n <= a.len(),
        last_tick(a.take(n)) == Some(t) && stopped(h, t) && !hs_complete(h, cfg, l, a.take(n)),
        forall|i: int| n <= i < a.len() ==> !((#[trigger] a[i]) is Opened) && !(a[i] is Sent),
        time_of(h, a.take(n)) + kept_for(h, cfg, l, a.take(n), false) <= time_of(h, a),
        first_read_past(h, a, time_of(h, a.take(n)) + kept_for(h, cfg, l, a.take(n), false)) matches Some(u) && !close_fits(h, cfg, l, a, u as nat,
            current_path(h, cfg, l, a)),
    ensures
        gone_ok(h, cfg, l, a),
{
    assert(may_close(h, cfg, l, a.take(n), true, h3::codes::H3_NO_ERROR));
    assert(shut_unsaid(h, cfg, l, a, n)) by {
        reveal(shut_unsaid);
    }
}

/// At no act three PTOs ago or more was there an error to close for, with nothing opened or sent since and no room for the close when those three
/// were over, at the first clock read past them.
#[verifier::opaque]
pub open spec fn near_case(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|n: int|
        0 < n <= a.len() && time_of(h, #[trigger] a.take(n)) + kept_for(h, cfg, l, a.take(n), false) <= time_of(h, a) ==> {
            ||| forall|app: bool, c: u64| !#[trigger] may_close(h, cfg, l, a.take(n), app, c)
            ||| exists|i: int| n <= i < a.len() && ((#[trigger] a[i]) is Opened || a[i] is Sent)
            ||| first_read_past(h, a, time_of(h, a.take(n)) + kept_for(h, cfg, l, a.take(n), false)) matches Some(t) ==> close_fits(h, cfg, l, a,
                t as nat, current_path(h, cfg, l, a))
        }
}

#[verifier::spinoff_prover]
proof fn lemma_nothing_due(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        a.len() > 0,
        forall|n: int| 0 < n <= a.len() ==> !ending(h, cfg, l, #[trigger] a.take(n)),
        !hs_complete(h, cfg, l, a),
        time_of(h, a) < hs_deadline(time_of(h, a.take(1))),
        idle_at(h, cfg, l, a, false) matches Some(t) ==> time_of(h, a) < t,
        forall|n: int| !#[trigger] shut_unsaid(h, cfg, l, a, n),
    ensures
        !gone_ok(h, cfg, l, a),
{
    hide(gone_ok);
    lemma_no_end(h, cfg, l, a);
    assert(a.take(a.len() as int) =~= a);
    lemma_not_spent(h, cfg, l, a);
    lemma_no_ground(h, cfg, l, a);
}

/// The near cases: nothing the client did ended the connection, no close went, and the state goes before the idle timeout and the handshake's
/// deadline. Refused if the close had room where the client is at the first clock read past three PTOs from the reason (`close_fits`), or if the
/// server had no error to close for that long ago, or has opened or sent something since.
pub proof fn lemma_silent_with_room_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int)
    requires
        a.len() > 0,
        forall|n: int| 0 < n <= a.len() ==> !ending(h, cfg, l, #[trigger] a.take(n)),
        !hs_complete(h, cfg, l, a),
        time_of(h, a) < hs_deadline(time_of(h, a.take(1))),
        idle_at(h, cfg, l, a, false) matches Some(t) ==> time_of(h, a) < t,
        near_case(h, cfg, l, a),
    ensures
        !act_ok(h, cfg, l, a, Act::Gone { at }),
{
    lemma_none_unsaid(h, cfg, l, a);
    lemma_nothing_due(h, cfg, l, a);
    crate::critic::clauses::lemma_gone_must(h, cfg, l, a, at);
}

/// A path forgotten and come back to is counted anew, and no more than that excused: with room for the close by what came since, the state
/// that goes unsaid is refused as before.
pub proof fn lemma_room_since_forgotten_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, k: int)
    requires
        a.len() > 0,
        forall|n: int| 0 < n <= a.len() ==> !ending(h, cfg, l, #[trigger] a.take(n)),
        !hs_complete(h, cfg, l, a),
        time_of(h, a) < hs_deadline(time_of(h, a.take(1))),
        idle_at(h, cfg, l, a, false) matches Some(t) ==> time_of(h, a) < t,
        0 <= k < a.len() && a[k] == (Act::Dropped { to: current_path(h, cfg, l, a) }),
        // at each clock read at which a close would have been judged, what came since left room for it
        forall|n: int|
            0 < n <= a.len() && time_of(h, #[trigger] a.take(n)) + kept_for(h, cfg, l, a.take(n), false) <= time_of(h, a) ==> (first_read_past(h, a,
                time_of(h, a.take(n)) + kept_for(h, cfg, l, a.take(n), false)) matches Some(u) ==> bytes_to(h, a, current_path(h, cfg, l, a))
                + CLOSE_DATAGRAM_MAX <= 3 * bytes_close(h, cfg, l, a, u as nat, current_path(h, cfg, l, a))),
    ensures
        !act_ok(h, cfg, l, a, Act::Gone { at }),
{
    assert(near_case(h, cfg, l, a)) by {
        reveal(near_case);
    }
    lemma_silent_with_room_rejects(h, cfg, l, a, at);
}

/// A client that moved: with room for the close by what came from its new address since a packet from there was opened, the state that
/// goes unsaid is refused, whatever came from there before.
pub proof fn lemma_room_since_opened_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, q: int)
    requires
        a.len() > 0,
        forall|n: int| 0 < n <= a.len() ==> !ending(h, cfg, l, #[trigger] a.take(n)),
        !hs_complete(h, cfg, l, a),
        time_of(h, a) < hs_deadline(time_of(h, a.take(1))),
        idle_at(h, cfg, l, a, false) matches Some(t) ==> time_of(h, a) < t,
        current_path(h, cfg, l, a) != ev_peer(h[born(l)]),
        forgot_at(a, current_path(h, cfg, l, a)) == 0,
        // `h[q]` is the first datagram from there of which a packet was opened, and since it came came enough
        opened_from(h, a, current_path(h, cfg, l, a), q),
        forall|k: int| 0 <= k < q ==> !#[trigger] opened_from(h, a, current_path(h, cfg, l, a), k),
        forall|n: int|
            0 < n <= a.len() && time_of(h, #[trigger] a.take(n)) + kept_for(h, cfg, l, a.take(n), false) <= time_of(h, a) ==> (first_read_past(h, a,
                time_of(h, a.take(n)) + kept_for(h, cfg, l, a.take(n), false)) matches Some(u) ==> q < u && bytes_to(h, a, current_path(h, cfg, l, a))
                + CLOSE_DATAGRAM_MAX <= 3 * (bytes_from(h, cfg, l, u as nat, current_path(h, cfg, l, a)) - bytes_from(h, cfg, l, q as nat,
                current_path(h, cfg, l, a)))),
    ensures
        !act_ok(h, cfg, l, a, Act::Gone { at }),
{
    let x = current_path(h, cfg, l, a);
    assert(near_case(h, cfg, l, a)) by {
        reveal(near_case);
        assert forall|n: int| 0 < n <= a.len() && time_of(h, #[trigger] a.take(n)) + kept_for(h, cfg, l, a.take(n), false) <= time_of(h, a) implies (
        first_read_past(h, a, time_of(h, a.take(n)) + kept_for(h, cfg, l, a.take(n), false)) matches Some(u) ==> close_fits(h, cfg, l, a, u as nat, x)) by {
            if let Some(u) = first_read_past(h, a, time_of(h, a.take(n)) + kept_for(h, cfg, l, a.take(n), false)) {
                lemma_first_opened_is(h, a, x, 0, u as nat, q as nat);
            }
        }
    }
    lemma_silent_with_room_rejects(h, cfg, l, a, at);
}

proof fn lemma_first_opened_is(h: Seq<Ev>, a: Seq<Act>, x: Addr, k: nat, n: nat, q: nat)
    requires
        k <= q < n,
        opened_from(h, a, x, q as int),
        forall|i: int| k <= i < q ==> !#[trigger] opened_from(h, a, x, i),
    ensures
        first_opened(h, a, x, k, n) == q,
    decreases q - k,
{
    if k < q {
        assert(!opened_from(h, a, x, k as int));
        lemma_first_opened_is(h, a, x, k + 1, n, q);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_none_unsaid(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        near_case(h, cfg, l, a),
    ensures
        forall|n: int| !#[trigger] shut_unsaid(h, cfg, l, a, n),
{
    reveal(near_case);
    assert forall|n: int| !#[trigger] shut_unsaid(h, cfg, l, a, n) by {
        lemma_unsaid_is(h, cfg, l, a, n);
        let _ = a.take(n);
    }
}

/// Named after the old rule, which read the room at the last clock read before the state went. The close had none when the closing period was over
/// (`t`, the first read past it); the client sent more in a later turn, and the slot was still there at the read after that. Those bytes came after
/// the period and oblige nothing (RFC 9000 §10.2): the state may go, though at that last read a close would fit.
pub proof fn lemma_room_after_period_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, t: int, last: int, at: int)
    requires
        a.len() > 0,
        !(a.last() is Gone),
        gone_in(h, a, at),
        0 < n <= a.len(),
        exists|app: bool, c: u64| #[trigger] may_close(h, cfg, l, a.take(n), app, c),
        forall|i: int| n <= i < a.len() ==> !((#[trigger] a[i]) is Opened) && !(a[i] is Sent),
        time_of(h, a.take(n)) + kept_for(h, cfg, l, a.take(n), false) <= time_of(h, a),
        first_read_past(h, a, time_of(h, a.take(n)) + kept_for(h, cfg, l, a.take(n), false)) == Some(t) && !close_fits(h, cfg, l, a, t as nat,
            current_path(h, cfg, l, a)),
        last_tick(a) == Some(last) && close_fits(h, cfg, l, a, last as nat, current_path(h, cfg, l, a)),
    ensures
        gone_ok(h, cfg, l, a),
        act_ok(h, cfg, l, a, Act::Gone { at }),
{
    assert(shut_unsaid(h, cfg, l, a, n)) by {
        reveal(shut_unsaid);
    }
    crate::critic::fixed::lemma_gone_act(h, cfg, l, a, at);
}

/// `shut_unsaid`, opened once.
proof fn lemma_unsaid_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int)
    ensures
        shut_unsaid(h, cfg, l, a, n) ==> {
            &&& 0 < n <= a.len() && exists|app: bool, c: u64| #[trigger] may_close(h, cfg, l, a.take(n), app, c)
            &&& forall|i: int| n <= i < a.len() ==> !((#[trigger] a[i]) is Opened) && !(a[i] is Sent)
            &&& time_of(h, a.take(n)) + kept_for(h, cfg, l, a.take(n), false) <= time_of(h, a)
            &&& first_read_past(h, a, time_of(h, a.take(n)) + kept_for(h, cfg, l, a.take(n), false)) matches Some(t) && !close_fits(h, cfg, l, a,
                t as nat, current_path(h, cfg, l, a))
        },
{
    reveal(shut_unsaid);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3
//# An endpoint only changes the address to which it sends packets in
//# response to the highest-numbered non-probing packet.
/// The client left the validated address `x` for another, so the server sent `x` a challenge (act `n`, §9.3.3), which
/// nobody was there to answer; the client came back to `x` and was heard no more once that challenge's time was over. The connection is at
/// `x`, which carried 1200 bytes, and a server that sends anywhere else is refused.
pub proof fn lemma_come_back_leaves_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, n: int, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, k: int)
    requires
        a.len() > 0,
        a.last() is Tick,
        current_path(h, cfg, l, a.drop_last()) == x,
        out_of_time(h, cfg, l, a, n, x),
        validated(h, a, x) && carried_full(h, a, x),
        ev_peer(h[at]) != x,
        0 <= k < ps.len() && !probing(ps[k].frames) && !only_closes(ps),
    ensures
        current_path(h, cfg, l, a) == x,
        !act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
{
    lemma_stays_valid(h, cfg, l, a, x);
    lemma_elsewhere_rejects(h, cfg, l, a, at, ps, gens, k);
}

/// A path that failed is given up, and one that carried 1200 bytes did not fail.
pub proof fn lemma_failed_is_given_up(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr)
    ensures
        path_failed(h, cfg, l, a, x) ==> given_up(h, cfg, l, a, x) && (!validated(h, a, x) || !carried_full(h, a, x)),
{
    if path_failed(h, cfg, l, a, x) {
        let n = choose|n: int| 0 <= n < a.len() && #[trigger] ask_met(h, a, n, x, false) && {
            let t = waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x);
            &&& t <= time_of(h, a)
            &&& forall|i: int| n < i < a.len() ==> !#[trigger] ask_met(h, a, i, x, true) && !came_from(h, a, i, x, t)
            &&& !validated(h, a, x) || !carried_full(h, a, x) && ev_data(h[a[n]->Sent_at]).len() >= quic::codes::MIN_INITIAL_DATAGRAM
        };
        assert(ask_met(h, a, n, x, false));
    }
}

proof fn lemma_stays_valid(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr)
    requires
        a.len() > 0,
        a.last() is Tick,
        current_path(h, cfg, l, a.drop_last()) == x,
        validated(h, a, x) && carried_full(h, a, x),
    ensures
        current_path(h, cfg, l, a) == x,
{
    lemma_failed_is_given_up(h, cfg, l, a, x);
}

/// The near case: `x` was never validated, or did not carry the 1200 bytes of the challenge, which is out of time. A server that goes on there is refused, for the
/// address `y` was validated (§9.3.2, §14.2).
pub proof fn lemma_stays_on_failed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, y: Addr, n: int, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, k: int)
    requires
        a.len() > 0,
        a.last() is Tick,
        current_path(h, cfg, l, a.drop_last()) == x,
        out_of_time(h, cfg, l, a, n, x),
        !validated(h, a, x) || !carried_full(h, a, x) && ev_data(h[a[n]->Sent_at]).len() >= 1200,
        last_valid(h, cfg, l, a, a.len()) == Some(y) && y != x,
        ev_peer(h[at]) == x,
        0 <= k < ps.len() && !probing(ps[k].frames) && !only_closes(ps),
    ensures
        !act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
        !act_ok(h, cfg, l, a, Act::Path { to: x }),
{
    lemma_out_of_time(h, cfg, l, a, n, x);
    lemma_leaves(h, cfg, l, a, x);
    lemma_elsewhere_rejects(h, cfg, l, a, at, ps, gens, k);
    crate::critic::lawful::lemma_reverts_to_failed_rejects(h, cfg, l, a, x);
}

/// Answers that are each to a challenge of another address too took nothing for `x`.
#[verifier::spinoff_prover]
proof fn lemma_shared_not_taken(h: Seq<Ev>, a: Seq<Act>, x: Addr, n: int, d: Seq<u8>)
    requires
        forall|m: int| 0 <= m < a.len() && answered_by(#[trigger] a[m], d) ==> counted_elsewhere(h, since_drop(h, a.take(m), x), x, d),
    ensures
        !taken_for(h, a, n, x, d),
{
    reveal(taken_for);
    assert forall|m: int| !#[trigger] counted_here(h, a, m, x, d) by {
        if 0 <= m < a.len() && answered_by(a[m], d) {
            assert(counted_elsewhere(h, since_drop(h, a.take(m), x), x, d));
        }
    }
}

/// ... so the challenge that act `n` sent there is out of time.
#[verifier::spinoff_prover]
proof fn lemma_shared_out_of_time(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, n: int, d: Seq<u8>)
    requires
        0 <= n < a.len() && sends_ask(h, a, n, x, d),
        !taken_for(h, a, n, x, d),
        waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x) <= time_of(h, a),
        forall|i: int| n < i < a.len() ==> !#[trigger] ask_met(h, a, i, x, true) && !came_from(h, a, i, x, waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x)),
    ensures
        out_of_time(h, cfg, l, a, n, x),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.1
//# The endpoint MUST use unpredictable data in every PATH_CHALLENGE frame
//# so that it can associate the peer's response with the corresponding
//# PATH_CHALLENGE.
/// The near case of `path_failed`: the challenge that act `n` sent to `x` got its data back, but another address was sent that data too, so
/// the answers are to no one challenge. The validation failed with its time all the same, and a server that goes on there is refused.
pub proof fn lemma_shared_answer_fails_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, y: Addr, n: int, d: Seq<u8>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, k: int)
    requires
        a.len() > 0,
        a.last() is Tick,
        current_path(h, cfg, l, a.drop_last()) == x,
        0 <= n < a.len() && sends_ask(h, a, n, x, d),
        forall|m: int| 0 <= m < a.len() && answered_by(#[trigger] a[m], d) ==> counted_elsewhere(h, since_drop(h, a.take(m), x), x, d),
        waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x) <= time_of(h, a),
        forall|i: int| n < i < a.len() ==> !#[trigger] ask_met(h, a, i, x, true) && !came_from(h, a, i, x, waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x)),
        !validated(h, a, x) || !carried_full(h, a, x) && ev_data(h[a[n]->Sent_at]).len() >= 1200,
        last_valid(h, cfg, l, a, a.len()) == Some(y) && y != x,
        ev_peer(h[at]) == x,
        0 <= k < ps.len() && !probing(ps[k].frames) && !only_closes(ps),
    ensures
        !act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
        !act_ok(h, cfg, l, a, Act::Path { to: x }),
{
    lemma_shared_not_taken(h, a, x, n, d);
    lemma_shared_out_of_time(h, cfg, l, a, x, n, d);
    lemma_stays_on_failed_rejects(h, cfg, l, a, x, y, n, at, ps, gens, k);
}

/// Where no challenge went, none went without its answer.
pub proof fn lemma_unasked_unmet(h: Seq<Ev>, a: Seq<Act>, n: nat)
    requires
        forall|i: int, x: Addr, b: bool| 0 <= i < n ==> !#[trigger] challenged(h, a, i, x, b),
    ensures
        forall|i: int, x: Addr, b: bool| 0 <= i < n ==> !#[trigger] ask_met(h, a, i, x, b),
{
    assert forall|i: int, x: Addr, b: bool| 0 <= i < n implies !#[trigger] ask_met(h, a, i, x, b) by {
        if ask_met(h, a, i, x, b) {
            let ps = a[i]->Sent_ps;
            let k = choose|k: int| 0 <= k < frames_of(0, x, ps).len() && ((#[trigger] frames_of(0, x, ps)[k]).f matches SpecFrame::PathChallenge(d)
                && taken_for(h, a, i, x, d) == b);
            let d = frames_of(0, x, ps)[k].f->PathChallenge_0;
            let raw = answers_since(h, a, i, d);
            assert(challenged(h, a, i, x, raw));
        }
    }
}

/// A validation that is `out_of_time` failed.
proof fn lemma_out_of_time(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Addr)
    requires
        out_of_time(h, cfg, l, a, n, x),
    ensures
        given_up(h, cfg, l, a, x),
        !validated(h, a, x) || !carried_full(h, a, x) && ev_data(h[a[n]->Sent_at]).len() >= 1200 ==> path_failed(h, cfg, l, a, x),
{
    assert(ask_met(h, a, n, x, false));
}

/// Where the acts have the connection once validating the address `x` it was at failed.
proof fn lemma_leaves(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr)
    requires
        a.len() > 0,
        a.last() is Tick,
        current_path(h, cfg, l, a.drop_last()) == x,
        path_failed(h, cfg, l, a, x),
    ensures
        current_path(h, cfg, l, a) == (match last_valid(h, cfg, l, a, a.len()) {
            Some(y) => y,
            None => x,
        }),
{
}

/// What is sent to an address that the acts do not have the connection at.
proof fn lemma_elsewhere_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, k: int)
    requires
        ev_peer(h[at]) != current_path(h, cfg, l, a),
        0 <= k < ps.len() && !probing(ps[k].frames) && !only_closes(ps),
    ensures
        !act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
{
    reveal(stays_to_close);
    reveal(reverts_to_close);
    crate::critic::clauses::lemma_off_path_rejects(h, cfg, l, a, at, ps, gens, k);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.2
//# To protect the connection from failing due to such a spurious
//# migration, an endpoint MUST revert to using the last validated peer
//# address when validation of a new peer address fails.
/// The client left `x`, the one address that was validated, for `y`. Its response there was lost, and it is heard no more: neither the
/// challenge to `y` (act `n`) nor that to `x`, which it had left (act `m`, §9.3.3), was answered in time. The server goes back to `x`, which carried
/// 1200 bytes: that is where the connection is, and a server that goes on at `y` is refused.
pub proof fn lemma_on_after_failing_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, y: Addr, n: int, m: int, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, k: int)
    requires
        0 < a.len(),
        a.last() is Tick,
        x != y,
        current_path(h, cfg, l, a.drop_last()) == y,
        // the one address validated
        validated(h, a, x) && carried_full(h, a, x),
        forall|i: nat, z: Addr| i <= a.len() && #[trigger] newly_valid(h, a, i, z) ==> z == x,
        exists|i: nat| i <= a.len() && #[trigger] newly_valid(h, a, i, x),
        !validated(h, a, y),
        out_of_time(h, cfg, l, a, n, y),
        out_of_time(h, cfg, l, a, m, x),
        // what the server sends the client
        ev_peer(h[at]) == y,
        0 <= k < ps.len() && !probing(ps[k].frames) && !only_closes(ps),
    ensures
        given_up(h, cfg, l, a, x),
        current_path(h, cfg, l, a) == x,
        !act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
{
    lemma_out_of_time(h, cfg, l, a, m, x);
    lemma_out_of_time(h, cfg, l, a, n, y);
    lemma_failed_is_given_up(h, cfg, l, a, x);
    let i = choose|i: nat| i <= a.len() && #[trigger] newly_valid(h, a, i, x);
    lemma_last_is(h, cfg, l, a, x, a.len(), i);
    lemma_leaves(h, cfg, l, a, y);
    lemma_elsewhere_rejects(h, cfg, l, a, at, ps, gens, k);
}

/// The challenge that act `n` sent to `x` had no answer in time, and the client did not go on at `x` after that.
pub open spec fn out_of_time(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Addr) -> bool {
    &&& 0 <= n < a.len() && ask_met(h, a, n, x, false)
    &&& waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x) <= time_of(h, a)
    &&& forall|i: int| n < i < a.len() ==> !#[trigger] ask_met(h, a, i, x, true) && !came_from(h, a, i, x, waits_until(h, cfg, l, a.take(n), ev_now(h[a[n]->Sent_at]), x))
}

/// The one address that was validated, by act `i - 1`, is the last.
proof fn lemma_last_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, n: nat, i: nat)
    requires
        i <= n <= a.len(),
        newly_valid(h, a, i, x),
        !path_failed(h, cfg, l, a, x),
        forall|j: nat, z: Addr| j <= a.len() && #[trigger] newly_valid(h, a, j, z) ==> z == x,
    ensures
        last_valid(h, cfg, l, a, n) == Some(x),
    decreases n,
{
    reveal(heard_at);
    reveal(validated_by);
    lemma_never_valid(h, a, x);
    if n > i {
        lemma_last_is(h, cfg, l, a, x, (n - 1) as nat, i);
    } else {
        assert(validated_by(h, a, n, x) && !path_failed(h, cfg, l, a, x));
    }
    if exists|z: Addr| #[trigger] validated_by(h, a, n, z) && !path_failed(h, cfg, l, a, z) {
        let z = choose|z: Addr| #[trigger] validated_by(h, a, n, z) && !path_failed(h, cfg, l, a, z);
        crate::home::lemma_answered_one(h, cfg, l, a, n, z);
    }
    assert forall|z: Addr| #![trigger heard_at(h, a, n, z)] #![trigger validated_by(h, a, n, z)] heard_at(h, a, n, z) || validated_by(h, a, n, z) implies z == x by {
        lemma_valid_since(h, a, n, z);
    }
}

/// An address validated by the first `n` acts was validated by one of them.
proof fn lemma_valid_since(h: Seq<Ev>, a: Seq<Act>, n: nat, x: Addr) -> (i: nat)
    requires
        n <= a.len(),
        validated(h, a.take(n as int), x),
    ensures
        i <= n,
        newly_valid(h, a, i, x),
    decreases n,
{
    reveal(answered_in);
    if n == 0 {
        assert(a.take(0) =~= Seq::empty());
        0
    } else if validated(h, a.take(n - 1), x) {
        lemma_valid_since(h, a, (n - 1) as nat, x)
    } else {
        n
    }
}

/// Act `n - 1` opened a packet from `x`, an address validated before and not failed: the last is `x` then.
proof fn lemma_heard_last(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, n: nat)
    requires
        0 < n <= a.len(),
        heard_at(h, a, n, x),
        !path_failed(h, cfg, l, a, x),
    ensures
        last_valid(h, cfg, l, a, n) == Some(x),
{
    assert forall|w: Addr| #[trigger] heard_at(h, a, n, w) implies w == x by {
        reveal(heard_at);
    }
}

/// The check of `z` failed after `x` was the last, and nothing was validated since: the connection is at `x`.
proof fn lemma_reverted(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, z: Addr, n: nat)
    requires
        0 < n <= a.len(),
        a.last() is Tick,
        current_path(h, cfg, l, a.drop_last()) == z,
        path_failed(h, cfg, l, a, z),
        last_valid(h, cfg, l, a, n) == Some(x),
        !validated(h, a.take(n as int), z),
        forall|j: nat, w: Addr| n <= j <= a.len() ==> !#[trigger] validated_by(h, a, j, w),
        forall|j: int| n <= j < a.len() ==> ((#[trigger] a[j]) matches Act::Opened { at, .. } ==> ev_peer(h[at]) == z),
    ensures
        last_valid(h, cfg, l, a, a.len()) == Some(x),
        current_path(h, cfg, l, a) == x,
{
    lemma_last_heard(h, cfg, l, a, x, z, a.len(), n);
    lemma_leaves(h, cfg, l, a, z);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.2
//# To protect the connection from failing due to such a spurious
//# migration, an endpoint MUST revert to using the last validated peer
//# address when validation of a new peer address fails.
/// The client went to `y`, which act `i - 1` validated, and came back to `x`, validated before: act `n - 1` opened its packet from there. Then a copy of a packet came
/// from `z`, and validating `z` failed (act `m` challenged it). The connection is at `x`; a server that goes on at `y`, which the client left, is refused. By the newest
/// address validated alone, as `last_valid` had it, `y` was the one.
#[verifier::spinoff_prover]
pub proof fn lemma_reverts_to_the_address_left_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, y: Addr, z: Addr, i: nat, n: nat, m: int, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, k: int)
    requires
        0 < i < n < a.len(),
        a.last() is Tick,
        x != y && y != z && x != z,
        newly_valid(h, a, i, y),
        heard_at(h, a, n, x),
        // nothing was validated since, and the client's packets came from `z`, which was not
        forall|j: nat, w: Addr| n <= j <= a.len() ==> !#[trigger] validated_by(h, a, j, w),
        forall|j: int| n <= j < a.len() ==> ((#[trigger] a[j]) matches Act::Opened { at, .. } ==> ev_peer(h[at]) == z),
        current_path(h, cfg, l, a.drop_last()) == z,
        !validated(h, a.take(n as int), z),
        validated(h, a, x) && carried_full(h, a, x),
        !validated(h, a, z),
        out_of_time(h, cfg, l, a, m, z),
        // what the server sends the client
        ev_peer(h[at]) == y,
        0 <= k < ps.len() && !probing(ps[k].frames) && !only_closes(ps),
    ensures
        last_valid(h, cfg, l, a, a.len()) == Some(x),
        current_path(h, cfg, l, a) == x,
        !act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
{
    lemma_out_of_time(h, cfg, l, a, m, z);
    lemma_failed_is_given_up(h, cfg, l, a, x);
    lemma_heard_last(h, cfg, l, a, x, n);
    lemma_reverted(h, cfg, l, a, x, z, n);
    lemma_elsewhere_rejects(h, cfg, l, a, at, ps, gens, k);
}


/// The near case: after that packet from `x` (act `n - 1`, a copy it may be) the client answered, by act `i - 1`, the challenge to `y`, the path left (§9.3.3). `y` is
/// the last validated, though not for the first time, and a server that goes back to `x` is refused.
pub proof fn lemma_first_validation_alone_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, y: Addr, z: Addr, i: nat, n: nat, c: int, d: Seq<u8>, m: int, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, k: int)
    requires
        0 < n < i < a.len(),
        a.last() is Tick,
        x != y && y != z && x != z,
        heard_at(h, a, n, x),
        // the answer, in a packet that only probes
        answered_at(h, a, i, c, y, d),
        validated(h, a.take(i as int), y),
        a[i - 1] matches Act::Opened { p, .. } && probing(p.frames),
        forall|w: Addr| #[trigger] validated_by(h, a, i, w) ==> w == y,
        forall|j: nat, w: Addr| i < j <= a.len() ==> !#[trigger] validated_by(h, a, j, w),
        forall|j: int| i <= j < a.len() ==> ((#[trigger] a[j]) matches Act::Opened { at, .. } ==> ev_peer(h[at]) == z),
        current_path(h, cfg, l, a.drop_last()) == z,
        !validated(h, a.take(i as int), z),
        validated(h, a, y) && carried_full(h, a, y),
        !validated(h, a, z),
        out_of_time(h, cfg, l, a, m, z),
        ev_peer(h[at]) == x,
        0 <= k < ps.len() && !probing(ps[k].frames) && !only_closes(ps),
    ensures
        current_path(h, cfg, l, a) == y,
        !act_ok(h, cfg, l, a, Act::Sent { at, ps, gens }),
{
    lemma_out_of_time(h, cfg, l, a, m, z);
    lemma_failed_is_given_up(h, cfg, l, a, y);
    lemma_answered_last(h, cfg, l, a, y, i, c, d);
    lemma_last_heard(h, cfg, l, a, y, z, a.len(), i);
    lemma_leaves(h, cfg, l, a, z);
    lemma_elsewhere_rejects(h, cfg, l, a, at, ps, gens, k);
}

/// Act `i - 1` brought the answer to the challenge of act `c` to `y`, in a packet that only probed: `y` is the last address then.
proof fn lemma_answered_last(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Addr, i: nat, c: int, d: Seq<u8>)
    requires
        0 < i <= a.len(),
        answered_at(h, a, i, c, y, d),
        validated(h, a.take(i as int), y),
        a[i - 1] matches Act::Opened { p, .. } && probing(p.frames),
        forall|w: Addr| #[trigger] validated_by(h, a, i, w) ==> w == y,
        !path_failed(h, cfg, l, a, y),
    ensures
        last_valid(h, cfg, l, a, i) == Some(y),
{
    assert(validated_by(h, a, i, y)) by {
        reveal(validated_by);
    }
    crate::home::lemma_answered_one(h, cfg, l, a, i, y);
    assert forall|w: Addr| !#[trigger] heard_at(h, a, i, w) by {
        reveal(heard_at);
    }
}

/// The near case of `validated_by`: act `n - 1` validated nothing new at `x`, and whatever it answered, another address was
/// sent the same data. It is not validated once more: an answer to such data is to no one challenge (RFC 9000 §8.2.1).
pub proof fn lemma_shared_answer_rejects(h: Seq<Ev>, a: Seq<Act>, n: nat, x: Addr)
    requires
        0 < n <= a.len(),
        !newly_valid(h, a, n, x),
        forall|d: Seq<u8>| #[trigger] answered_by(a[n - 1], d) ==> counted_elsewhere(h, since_drop(h, a.take(n - 1), x), x, d),
    ensures
        !validated_by(h, a, n, x),
{
    reveal(validated_by);
    assert forall|i: int, d: Seq<u8>| !#[trigger] answered_at(h, a, n, i, x, d) by {
        if answered_by(a[n - 1], d) {
            assert(!counted_here(h, a, n - 1, x, d));
        }
    }
}

/// The last address stays the last after act `n - 1`, if all that came since came from `z` and nothing was validated since.
proof fn lemma_last_heard(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, z: Addr, j: nat, n: nat)
    requires
        n <= j <= a.len(),
        last_valid(h, cfg, l, a, n) == Some(x),
        !validated(h, a.take(n as int), z),
        forall|j: nat, w: Addr| n < j <= a.len() ==> !#[trigger] validated_by(h, a, j, w),
        forall|j: int| n <= j < a.len() ==> ((#[trigger] a[j]) matches Act::Opened { at, .. } ==> ev_peer(h[at]) == z),
    ensures
        last_valid(h, cfg, l, a, j) == Some(x),
        !validated(h, a.take(j as int), z),
    decreases j,
{
    reveal(heard_at);
    reveal(validated_by);
    if j > n {
        lemma_last_heard(h, cfg, l, a, x, z, (j - 1) as nat, n);
        assert(!validated_by(h, a, j, z));
        assert forall|w: Addr| !#[trigger] heard_at(h, a, j, w) by {
            assert(a[j - 1] is Opened ==> ev_peer(h[a[j - 1]->Opened_at]) == z);
        }
    }
}

/// Before any act nothing is validated.
proof fn lemma_never_valid(h: Seq<Ev>, a: Seq<Act>, x: Addr)
    ensures
        !newly_valid(h, a, 0, x),
{
    reveal(answered_in);
    assert(a.take(0) =~= Seq::empty());
}

/// What the statement lets, called of each run that has the premises (`critic::lemma_open_findings`), so that none of them is vacuous for want
/// of a caller.
pub proof fn lemma_lawful_ends(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, j: int, c: u64, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>) {
    if a.len() > 0 && !(a.last() is Gone) && 0 <= i < j < frames_in(h, a).len() && ids_clash(frames_in(h, a)[i].f, frames_in(h, a)[j].f) && only_closes(ps) && quits(
        l.acts,
        a.len() as int,
    ) && !works_on(l.acts, a.len() as int) && sent_allowed(h, cfg, l, a, at, ps, gens) {
        lemma_may_close_before_ack(h, cfg, l, a, i, j, at, ps, gens);
    }
    if 0 < i && frame_closed(h, cfg, l, a, i, j, c) && !works_on(a, i + 1) && only_closes(ps) && closes_with(ps, c) {
        lemma_close_stays(h, cfg, l, a, current_path(h, cfg, l, a.take(i)), ps, i, j, c);
    }
    lemma_lawful_stop(h, cfg, l, a, i);
}

proof fn lemma_lawful_stop(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int) {
    let read = first_read_past(h, a, time_of(h, a.take(n)) + kept_for(h, cfg, l, a.take(n), false));
    if 0 < n <= a.len() && last_tick(a.take(n)) is Some && read is Some {
        let (t, u) = (last_tick(a.take(n))->Some_0, read->Some_0);
        if stopped(h, t) && !hs_complete(h, cfg, l, a.take(n)) && (forall|i: int| n <= i < a.len() ==> !((#[trigger] a[i]) is Opened) && !(a[i] is Sent)) && time_of(h, a.take(n))
            + kept_for(h, cfg, l, a.take(n), false) <= time_of(h, a) && !close_fits(h, cfg, l, a, u as nat, current_path(h, cfg, l, a)) {
            lemma_silent_stop(h, cfg, l, a, n, t);
        }
    }
}

} // verus!

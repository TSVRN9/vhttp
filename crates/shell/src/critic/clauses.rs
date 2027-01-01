//! A bad history for each sub-clause of `master.rs` that no other file here refuses (docs/areas/cl-witness.md has the whole map).
//! Each lemma's premise is the breach alone, so the clause it names is what refuses it.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_refused::rfc_h3_abort;
#[cfg(verus_keep_ghost)]
use h3::conn::spec_control::ctrl_preamble;
#[cfg(verus_keep_ghost)]
use h3::request::{rfc_request_stream, ReqError};
#[cfg(verus_keep_ghost)]
use quic::api::recovery::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::conf_limit;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::SpecPathRtt;
#[cfg(verus_keep_ghost)]
use quic::codes::*;
#[cfg(verus_keep_ghost)]
use quic::datagram::*;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use tls::flight::Level;

verus! {

/// What is found by its kind and number has them.
proof fn lemma_find_names(xs: Seq<Pkt>, k: PacketKind, pn: u64)
    ensures
        find_pkt(xs, k, pn) matches Some(y) ==> y.k == k && y.pn == pn,
    decreases xs.len(),
{
    if xs.len() > 0 {
        lemma_find_names(xs.drop_last(), k, pn);
    }
}

// ---------------------------------------------------------------------------------------------------------------------
// `act_ok`
// ---------------------------------------------------------------------------------------------------------------------

/// Something is done for a connection whose state is gone.
pub proof fn lemma_after_gone_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    requires
        a.len() > 0 && a.last() is Gone,
    ensures
        !act_ok(h, cfg, l, a, x),
{
}

/// The next packet is taken, or one sent, before what the last one acknowledged is counted (RFC 9002 §A.7).
pub proof fn lemma_unsettled_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    requires
        x is Tick || x is Opened || x is Sent,
        !settled(h, cfg, l, a) && !ending(h, cfg, l, a) && !shuts(h, cfg, l, a, x),
    ensures
        !act_ok(h, cfg, l, a, x),
{
}

/// A second packet of a life is refused, though the first ended the connection.
pub proof fn lemma_second_refused_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, x: Act)
    requires
        0 <= i < a.len(),
        a[i] is Refused,
        x is Refused,
    ensures
        !act_ok(h, cfg, l, a, x),
{
}

/// A packet is refused after the client's close, or after what had to end the connection, that came in a datagram before (`k` acts, then the
/// clock was read): the connection was over.
pub proof fn lemma_over_refused_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: int, x: Act)
    requires
        0 <= k < a.len(),
        a[k] is Tick,
        x is Refused,
        forall|n: int| k < n <= a.len() ==> closed_by_them(h, #[trigger] a.take(n)) || must_close(h, cfg, l, a.take(n)),
    ensures
        !act_ok(h, cfg, l, a, x),
{
    hide(must_close);
    let b = a.push(x);
    assert(b[k] is Tick && takes_in(b[a.len() as int]));
}

/// A packet is refused behind one that carried the client's close, be it of the same datagram (RFC 9000 §10.2.2).
pub proof fn lemma_refused_behind_close_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    requires
        closed_by_them(h, a),
        x is Refused,
    ensures
        !act_ok(h, cfg, l, a, x),
{
}

/// A turn begins where no clock was read.
pub proof fn lemma_tick_no_clock_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int)
    requires
        !(0 <= at < h.len() && h[at] is Clock),
    ensures
        !act_ok(h, cfg, l, a, Act::Tick { at }),
{
}

/// TLS is given bytes of a level it has left (RFC 9001 §4.1.3).
pub proof fn lemma_level_over_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, lv: Level, data: Seq<u8>, rand: int)
    requires
        level_over(h, cfg, l, a, lv),
    ensures
        !act_ok(h, cfg, l, a, Act::Tls { level: lv, data, rand }),
{
}

/// TLS takes its secrets from something not drawn, or from the draw that made the server's own keys.
pub proof fn lemma_tls_undrawn_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, level: Level, data: Seq<u8>, rand: int)
    requires
        !(0 <= rand < h.len() && h[rand] is Rand) || tick_of(h, rand) == 0,
    ensures
        !act_ok(h, cfg, l, a, Act::Tls { level, data, rand }),
{
}

/// More of a stream is read than came in order.
pub proof fn lemma_read_ahead_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, n: nat, fin: bool)
    requires
        n > bytes_in(frames_in(h, a), id).len(),
    ensures
        !act_ok(h, cfg, l, a, Act::Read { id, n, fin }),
{
}

/// A request is taken for whole that the client did not end (RFC 9114 §4.1).
pub proof fn lemma_end_invented_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, n: nat)
    requires
        !ended_at(frames_in(h, a), id, n),
    ensures
        !act_ok(h, cfg, l, a, Act::Read { id, n, fin: true }),
{
}

/// A stream is read again that was read to its end.
pub proof fn lemma_read_after_end_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, n: nat, fin: bool)
    requires
        h3_read(a, id).1,
    ensures
        !act_ok(h, cfg, l, a, Act::Read { id, n, fin }),
{
}

/// One request is answered twice.
pub proof fn lemma_answered_twice_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64)
    requires
        was_replied(a, id),
    ensures
        !act_ok(h, cfg, l, a, Act::Reply { id }),
{
}

/// A request is answered that is not whole, or is none.
pub proof fn lemma_reply_unasked_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64)
    requires
        owed_reply(h, cfg, a, id) is None,
    ensures
        !act_ok(h, cfg, l, a, Act::Reply { id }),
{
}

/// A packet is counted as acknowledged that the packet last opened does not acknowledge.
pub proof fn lemma_ack_invented_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64)
    requires
        find_pkt(pkts(h, a), k, pn) matches Some(y) ==> fated(h, cfg, l, a, y) != Some(false),
    ensures
        !act_ok(h, cfg, l, a, Act::Acked { k, pn }),
{
}

/// A packet is declared lost though nothing sent after it was acknowledged, and no probe timeout expired (RFC 9002 §6.1).
pub proof fn lemma_loss_invented_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64)
    requires
        forall|j: PacketKind| !#[trigger] unprobed(h, cfg, l, a, j),
        find_pkt(pkts(h, a), k, pn) matches Some(x) ==> fated(h, cfg, l, a, x) is None && !overtaken(
            x,
            top_named(frames_in(h, a), k),
            time_of(h, a),
            loss_delay_spec(rtt(h, cfg, l, a, current_path(h, cfg, l, a))),
        ),
    ensures
        forall|est: SpecPathRtt, mad: u64| !#[trigger] act_ok(h, cfg, l, a, Act::Lost { k, pn, est, mad }),
{
}

/// A packet acknowledged already is declared lost.
pub proof fn lemma_loss_of_acked_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64)
    requires
        is_acked(a, k, pn),
    ensures
        forall|est: SpecPathRtt, mad: u64| !#[trigger] act_ok(h, cfg, l, a, Act::Lost { k, pn, est, mad }),
{
    lemma_find_names(pkts(h, a), k, pn);
}

/// One acknowledgement opens the window twice (RFC 9002 §7.3).
pub proof fn lemma_counted_twice_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64, grow: bool)
    requires
        is_counted(a, k, pn),
    ensures
        !act_ok(h, cfg, l, a, Act::Counted { k, pn, grow }),
{
    lemma_find_names(pkts(h, a), k, pn);
}

/// The controller takes a packet that nothing decided, of a space whose keys went.
pub proof fn lemma_counted_undecided_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64, grow: bool)
    requires
        !is_acked(a, k, pn),
        !is_lost(a, k, pn),
    ensures
        !act_ok(h, cfg, l, a, Act::Counted { k, pn, grow }),
{
    lemma_find_names(pkts(h, a), k, pn);
}

/// The window grows for a packet of a space whose keys went (RFC 9002 §6.4).
pub proof fn lemma_grows_gone_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64)
    requires
        discarded(h, cfg, l, a, k),
    ensures
        !act_ok(h, cfg, l, a, Act::Counted { k, pn, grow: true }),
{
    lemma_find_names(pkts(h, a), k, pn);
}

/// A loss opens the window.
pub proof fn lemma_loss_grows_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64)
    requires
        !is_acked(a, k, pn),
    ensures
        !act_ok(h, cfg, l, a, Act::Counted { k, pn, grow: true }),
{
}

/// The server forgets an address that is validated, or the one in use, or one it has room for: what it sent there no longer counts.
pub proof fn lemma_forgets_address_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr)
    requires
        validated(h, a, to) || to == current_path(h, cfg, l, a) || addrs(h, a).len() < quic::path::MAX_PATHS,
    ensures
        !act_ok(h, cfg, l, a, Act::Dropped { to }),
{
}

/// MM-115 (fixed): a server that forgot a path has room for another, so it takes the client's next address, and may forget no second path
/// for want of room. Forgotten addresses counted for ever: past `MAX_PATHS` of them a client that moved was lost.
pub proof fn lemma_forgotten_makes_room(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, x: Addr, y: Addr)
    requires
        addrs(h, a).len() == quic::path::MAX_PATHS && addrs(h, a).contains(to),
        at_home(h, a, x),
    ensures
        takes_from(h, a.push(Act::Dropped { to }), x),
        !act_ok(h, cfg, l, a.push(Act::Dropped { to }), Act::Dropped { to: y }),
{
    reveal(answered_in);
    let b = a.push(Act::Dropped { to });
    assert(b.drop_last() =~= a);
    lemma_addrs_finite(h, a);
    assert(addrs(h, b) == addrs(h, a).remove(to));
}

proof fn lemma_addrs_finite(h: Seq<Ev>, a: Seq<Act>)
    ensures
        addrs(h, a).finite(),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_addrs_finite(h, a.drop_last());
    }
}

/// Persistent congestion is declared with none (RFC 9002 §7.6).
pub proof fn lemma_persist_invented_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr)
    requires
        forall|i: int, j: int| !#[trigger] persistent_loss(h, cfg, l, a, to, i, j),
    ensures
        !act_ok(h, cfg, l, a, Act::Persist { to }),
{
    assert(!lasts_anew(h, cfg, l, a, to)) by {
        reveal(lasts_anew);
    }
    lemma_persist_must(h, cfg, l, a, to);
}

#[verifier::spinoff_prover]
pub proof fn lemma_persist_must(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr)
    requires
        !lasts_anew(h, cfg, l, a, to),
    ensures
        !act_ok(h, cfg, l, a, Act::Persist { to }),
{
}

/// A datagram without a reset token the client gave ends the connection (RFC 9000 §10.3.1).
#[verifier::spinoff_prover]
pub proof fn lemma_reset_invented_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int)
    requires
        forall|to: Addr| !#[trigger] is_reset_to(h, a, ev_data(h[at]), to),
        // nor one of an ID that a connection that had ended still looked for (`reset_shut_ok`)
        forall|to: Addr| !#[trigger] is_held_to(h, a, ev_data(h[at]), to),
    ensures
        !act_ok(h, cfg, l, a, Act::Reset { at }),
{
}

/// The state goes while the connection lives: no end, no idle timeout, a path left, and a handshake that is done.
pub proof fn lemma_gone_alive_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int)
    requires
        end_at(h, cfg, l, a, false) matches Some(t) ==> time_of(h, a) < t,
        idle_at(h, cfg, l, a, false) matches Some(t) ==> time_of(h, a) < t,
        !spent(h, cfg, l, a) && !no_path(h, cfg, l, a) && hs_complete(h, cfg, l, a),
        forall|n: int| !#[trigger] shut_unsaid(h, cfg, l, a, n),
    ensures
        !act_ok(h, cfg, l, a, Act::Gone { at }),
{
    lemma_gone_must(h, cfg, l, a, at);
}

/// Each ID that may go to a validated address still waited for went only further along a chain (`counts_for`; RFC 9000 §9.5: "Similarly,
/// an endpoint MUST NOT reuse a connection ID when sending to more than one destination address", but for packets "with the same
/// Destination Connection ID field value"): the state may go.
pub proof fn lemma_gone_unjoined_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int)
    requires
        hs_complete(h, cfg, l, a),
        forall|x: Addr, c: Seq<u8>| validated(h, a, x) && !given_up(h, cfg, l, a, x) && #[trigger] cid_for(h, a, c, x) ==> !counts_for(h, a, c, x),
    ensures
        gone_ok(h, cfg, l, a),
{
    assert(no_path(h, cfg, l, a));
}

/// Each validated address still waited for carries no 1200 bytes (RFC 9000 §14.2): whatever ID it holds, the state may go.
pub proof fn lemma_gone_small_path_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int)
    requires
        hs_complete(h, cfg, l, a),
        forall|x: Addr| #[trigger] validated(h, a, x) && !given_up(h, cfg, l, a, x) ==> too_small(h, cfg, l, a, x),
    ensures
        gone_ok(h, cfg, l, a),
{
    assert(no_path(h, cfg, l, a));
}

/// Each ID that counts for a validated address still waited for was given twice and last went elsewhere (`given_again`; RFC 9000
/// §19.15 MAY, §9.5): the state may go. Run on the server: quic tests/stranded.rs
/// `an_id_given_again_under_a_second_number_is_no_path_elsewhere`.
pub proof fn lemma_gone_given_again_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int)
    requires
        hs_complete(h, cfg, l, a),
        forall|x: Addr, c: Seq<u8>| validated(h, a, x) && !given_up(h, cfg, l, a, x) && #[trigger] cid_for(h, a, c, x) ==> !counts_for(h, a, c, x)
            || given_again(h, a, c, x),
    ensures
        gone_ok(h, cfg, l, a),
{
    assert(no_path(h, cfg, l, a));
}

/// The breach: one ID that may go to a validated address still waited for, and not found too small, counts for it (unused, sent there, or sent to an address
/// joined to it directly) and is not `given_again`, and nothing else lets the state go.
pub proof fn lemma_gone_behind_id_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, x: Addr, c: Seq<u8>)
    requires
        end_at(h, cfg, l, a, false) matches Some(t) ==> time_of(h, a) < t,
        idle_at(h, cfg, l, a, false) matches Some(t) ==> time_of(h, a) < t,
        !spent(h, cfg, l, a) && hs_complete(h, cfg, l, a),
        validated(h, a, x) && !given_up(h, cfg, l, a, x) && !too_small(h, cfg, l, a, x),
        cid_for(h, a, c, x) && counts_for(h, a, c, x) && !given_again(h, a, c, x),
        forall|n: int| !#[trigger] shut_unsaid(h, cfg, l, a, n),
    ensures
        !act_ok(h, cfg, l, a, Act::Gone { at }),
{
    assert(!no_path(h, cfg, l, a));
    lemma_gone_alive_rejects(h, cfg, l, a, at);
}

/// The near case `given_again` leaves out: an ID given twice that went nowhere, or to `x` last, keeps the state.
pub proof fn lemma_gone_given_twice_here_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, x: Addr, c: Seq<u8>)
    requires
        end_at(h, cfg, l, a, false) matches Some(t) ==> time_of(h, a) < t,
        idle_at(h, cfg, l, a, false) matches Some(t) ==> time_of(h, a) < t,
        !spent(h, cfg, l, a) && hs_complete(h, cfg, l, a),
        validated(h, a, x) && !given_up(h, cfg, l, a, x) && !too_small(h, cfg, l, a, x),
        cid_for(h, a, c, x) && twice_given(h, a, c),
        forall|n: int, y: Addr| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], c, y) && last_with(h, a, n, c) ==> y == x,
        forall|n: int| !#[trigger] shut_unsaid(h, cfg, l, a, n),
    ensures
        !act_ok(h, cfg, l, a, Act::Gone { at }),
{
    assert(counts_for(h, a, c, x));
    lemma_gone_behind_id_rejects(h, cfg, l, a, at, x, c);
}

pub proof fn lemma_gone_must(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int)
    requires
        !gone_ok(h, cfg, l, a),
    ensures
        !act_ok(h, cfg, l, a, Act::Gone { at }),
{
    hide(gone_ok);
}

// ---------------------------------------------------------------------------------------------------------------------
// `sent_allowed`
// ---------------------------------------------------------------------------------------------------------------------

/// A datagram of no packet.
pub proof fn lemma_no_packet_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        ps.len() == 0,
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
}

/// A datagram rests on something that comes after it.
pub proof fn lemma_rests_on_later_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, i: int)
    requires
        0 <= i < a.len(),
        !before(a[i], at),
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
}

/// A datagram is larger than the client takes (RFC 9000 §18.2, max_udp_payload_size).
pub proof fn lemma_too_large_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        ev_data(h[at]).len() > their_tp(tls(h, cfg, l, a).1).max_udp_payload_size,
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
}

/// An Initial packet that elicits an acknowledgement goes out in a small datagram (RFC 9000 §14.1).
pub proof fn lemma_small_initial_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, i: int)
    requires
        0 <= i < ps.len() && ps[i].kind is Initial && eliciting(ps[i].frames),
        ev_data(h[at]).len() < MIN_INITIAL_DATAGRAM,
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
}

/// A datagram goes to an address that nothing taken up came from.
pub proof fn lemma_to_a_stranger_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { at: b, .. } ==> ev_peer(h[b]) != ev_peer(h[at])) && (a[i] is Refused ==> ev_peer(h[a[i]->Refused_at]) != ev_peer(h[at])),
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
}

/// More than probes goes to an address that is not the path in use (RFC 9000 §9.3).
pub proof fn lemma_off_path_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, i: int)
    requires
        ev_peer(h[at]) != current_path(h, cfg, l, a),
        !stays_to_close(h, cfg, l, a, ev_peer(h[at]), ps),
        !reverts_to_close(h, cfg, l, a, ev_peer(h[at]), ps),
        0 <= i < ps.len() && !probing(ps[i].frames),
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
}

/// A datagram goes past the congestion window, with no probe due (RFC 9002 §7).
pub proof fn lemma_past_window_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, i: int)
    requires
        0 <= i < ps.len() && pkt_of(ev_now(h[at]), ev_peer(h[at]), ps[i]).counts,
        probes(h, a) == 0,
        flight_bytes(h, cfg, l, a, ev_peer(h[at])) + ps_flight(ps) > cc(h, a, ev_peer(h[at])).cwnd,
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
}

/// A lost packet is hidden: more is sent before the window heard of it (RFC 9002 §7.3.2).
pub proof fn lemma_loss_uncounted_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, i: int)
    requires
        0 <= i < ps.len() && pkt_of(ev_now(h[at]), ev_peer(h[at]), ps[i]).counts,
        probes(h, a) == 0,
        !losses_counted(h, cfg, l, a),
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
}

/// The rule was "a client that closed is never answered twice". It refused this lawful server: a packet has a frame in error and, behind it,
/// the client's CONNECTION_CLOSE; the server closes for the error (RFC 9000 §11), so it is closing and not draining, and sends that close
/// again when more comes (§10.2.1).
pub proof fn lemma_answered_but_once_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>)
    requires
        closed_by_them(h, a) && closed_by_us(h, a) is Some,
        in_error(ps) && ours_first(h, cfg, l, a, ps),
    ensures
        after_theirs(h, cfg, l, a, ps),
        !(closed_by_them(h, a) ==> closed_by_us(h, a) is None),
{
}

/// A client that closed is answered with a second close that tells of no error (RFC 9000 §10.2.2).
pub proof fn lemma_drains_aloud_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        closed_by_them(h, a) && closed_by_us(h, a) is Some && !in_error(ps),
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
}

/// Anything is sent after a Stateless Reset came (RFC 9000 §10.3.1), or over the limit of the keys.
pub proof fn lemma_after_reset_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        was_reset(a) || spent(h, cfg, l, a),
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
}

/// The Source Connection ID of a long header was not drawn.
pub proof fn lemma_id_undrawn_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, i: int)
    requires
        0 <= i < ps.len() && !(ps[i].kind is OneRtt),
        !was_drawn(h, at, Use::Id, ps[i].scid),
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
    assert(!fresh_ok(h, cfg, l, at, ps[i]));
}

// ---------------------------------------------------------------------------------------------------------------------
// `packet_allowed`
// ---------------------------------------------------------------------------------------------------------------------

/// A packet is protected with keys that are to be discarded (RFC 9001 §4.9).
pub proof fn lemma_discarded_keys_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int)
    requires
        discarded(h, cfg, l, a, ps[j].kind),
    ensures
        !packet_allowed(h, cfg, l, a, now, to, ps, gens, j),
{
}

/// Nor with the Handshake keys once the handshake was complete, though TLS refused a message since (RFC 9001 §4.9.2). It passed
/// while the clause read TLS's state as it is now (`discarded`), which a refusal takes back.
pub proof fn lemma_keys_back_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int)
    requires
        tls_over(h, cfg, l, a),
        !(ps[j].kind is OneRtt),
    ensures
        !packet_allowed(h, cfg, l, a, now, to, ps, gens, j),
{
}

/// The close for that message goes in a 1-RTT packet (RFC 9000 §10.2.3), and is owed there.
pub proof fn lemma_failed_after_silent_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>)
    requires
        !(end_at(h, cfg, l, a, false) matches Some(t) && t <= time_of(h, a)),
        must_close(h, cfg, l, a),
        !closed_by_them(h, a) && !spent(h, cfg, l, a) && may_answer(h, cfg, l, a),
        tls_over(h, cfg, l, a) && !close_in(a, PacketKind::OneRtt) && keys_of(h, cfg, l, a, PacketKind::OneRtt, 0) is Some,
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    crate::critic::debt::lemma_close_debt(h, cfg, l, a, until, PacketKind::OneRtt);
    crate::critic::debt::lemma_debt(h, cfg, l, a, until, Duty::Close(PacketKind::OneRtt));
}

/// Our key phase runs ahead: two updates with no acknowledgement between (RFC 9001 §6.1), or one before the handshake is complete.
pub proof fn lemma_keys_ahead_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int)
    requires
        ps[j].kind is OneRtt,
        ps[j].kind is OneRtt ==> gens[j] > (if gen_got(a) > gen_sent(a) { gen_got(a) } else { gen_sent(a) }),
        !hs_complete(h, cfg, l, a) || !gen_acked(h, a, if gen_got(a) > gen_sent(a) { gen_got(a) } else { gen_sent(a) }),
        forall|at: int, off: nat, seen: nat| !#[trigger] authentic(h, cfg, l, a, at, off, seen, gens[j]),
    ensures
        !packet_allowed(h, cfg, l, a, now, to, ps, gens, j),
{
}

/// Or falls back to old keys.
pub proof fn lemma_keys_behind_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int)
    requires
        ps[j].kind is OneRtt,
        gens[j] < gen_sent(a),
    ensures
        !packet_allowed(h, cfg, l, a, now, to, ps, gens, j),
{
}

/// One key protects more packets than AES-GCM bears (RFC 9001 §6.6).
pub proof fn lemma_past_confidentiality_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int)
    requires
        sealed(a, ps[j].kind, gens[j]) >= conf_limit(),
    ensures
        !packet_allowed(h, cfg, l, a, now, to, ps, gens, j),
{
}

/// Two packets of one datagram go to two connection IDs (RFC 9000 §12.2).
pub proof fn lemma_two_ids_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int, i: int)
    requires
        0 <= i < j && ps[i].dcid != ps[j].dcid,
    ensures
        !packet_allowed(h, cfg, l, a, now, to, ps, gens, j),
{
}

/// The handshake goes out from an ID that our transport parameters do not name (RFC 9000 §7.3).
pub proof fn lemma_params_other_id_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int)
    requires
        !(ps[j].kind is OneRtt) && !tp_ok(h, cfg, l, ps[j].scid),
    ensures
        !packet_allowed(h, cfg, l, a, now, to, ps, gens, j),
{
}

// ---------------------------------------------------------------------------------------------------------------------
// `frame_ok`
// ---------------------------------------------------------------------------------------------------------------------

/// The control stream is ended (RFC 9114 §6.2.1).
pub proof fn lemma_control_ended_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, offset: u64, data: Seq<u8>)
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::Stream { stream_id: 3, offset, data, fin: true }),
{
}

/// A response is ended before its last byte.
pub proof fn lemma_ended_short_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, stream_id: u64, offset: u64, data: Seq<u8>)
    requires
        offset + data.len() < l.out[stream_id].len(),
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::Stream { stream_id, offset, data, fin: true }),
{
}

/// The streams together go past what the client allows the connection (RFC 9000 §4.1).
pub proof fn lemma_past_all_credit_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, stream_id: u64, offset: u64, data: Seq<u8>, fin: bool)
    requires
        high_all(s.push(Fr { k, pn, now: 0, peer: arbitrary(), f: SpecFrame::Stream { stream_id, offset, data, fin } })) > may_send_all(tls(h, cfg, l, a).1, frames_in(h, a)),
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::Stream { stream_id, offset, data, fin }),
{
}

/// A stream of ours is opened past the client's limit (RFC 9000 §4.6).
pub proof fn lemma_past_streams_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, stream_id: u64, offset: u64, data: Seq<u8>, fin: bool)
    requires
        stream_id % 4 == 3,
        stream_id / 4 >= max_streams(frames_in(h, a), false, their_tp(tls(h, cfg, l, a).1).initial_max_streams_uni),
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::Stream { stream_id, offset, data, fin }),
{
}

/// The GOAWAY goes out though nobody asked the server to stop.
pub proof fn lemma_goaway_unasked_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, offset: u64, data: Seq<u8>, fin: bool)
    requires
        offset + data.len() > ctrl_preamble().len(),
        last_tick(a) matches Some(t) ==> !stopped(h, t),
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::Stream { stream_id: 3, offset, data, fin }),
{
}

/// A reset lies about the final size (RFC 9000 §4.5).
pub proof fn lemma_final_size_wrong_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, stream_id: u64, error_code: u64, final_size: u64)
    requires
        final_size != high(s, stream_id),
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::ResetStream { stream_id, error_code, final_size }),
{
}

/// A response is given up with no reason: no error in the request, no stop, and room for it.
pub proof fn lemma_reset_groundless_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, stream_id: u64, error_code: u64, final_size: u64)
    requires
        !echoes_stop(frames_in(h, a), stream_id, error_code),
        !(error_code == h3::codes::H3_REQUEST_REJECTED && turns_away(h, l, a, stream_id)),
        !rfc_h3_abort(h3_seen(h, l, a), stream_id, h3_read(a, stream_id).1, error_code),
        !reset_by(frames_in(h, a), stream_id),
        was_replied(a, stream_id) || !over_their_limit(h, cfg, l, a, stream_id),
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::ResetStream { stream_id, error_code, final_size }),
{
}

//= https://www.rfc-editor.org/rfc/rfc9110#section-5.4
//# A server that receives a request header field line, field value, or set of fields larger than it wishes to
//# process MUST respond with an appropriate 4xx (Client Error) status code.
/// The breach the old clause took: a head HTTP/3 answers itself (431, 421, 501) is a reason to stop reading with H3_NO_ERROR, and it was one to reset the
/// stream instead of answering.
pub proof fn lemma_owed_answer_reset_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, stream_id: u64, final_size: u64)
    requires
        rfc_h3_abort(h3_seen(h, l, a), stream_id, h3_read(a, stream_id).1, h3::codes::H3_NO_ERROR),
        times_in(frames_in(h, a), SpecFrame::StopSending { stream_id, error_code: h3::codes::H3_NO_ERROR }) == 0,
        rfc_request_stream(h3_seen(h, l, a).req[stream_id], h3_read(a, stream_id).1).1 != Some(ReqError::Stream(h3::codes::H3_NO_ERROR)),
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::ResetStream { stream_id, error_code: h3::codes::H3_NO_ERROR, final_size }),
{
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1.1
//# Servers MUST NOT use the H3_REQUEST_REJECTED error code for requests
//# that were partially or fully processed.
/// So was H3_REQUEST_REJECTED for such a head, when the answer was written, or the client's SETTINGS allow it: without the client's own STOP_SENDING
/// of that code or a GOAWAY that excluded the request, neither is taken now.
pub proof fn lemma_answer_rejected_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, stream_id: u64, final_size: u64)
    requires
        was_replied(a, stream_id) || !over_their_limit(h, cfg, l, a, stream_id),
        times_in(frames_in(h, a), SpecFrame::StopSending { stream_id, error_code: h3::codes::H3_REQUEST_REJECTED }) == 0,
        !turns_away(h, l, a, stream_id),
        h3_seen(h, l, a).goaways.len() == 0 || stream_id < h3_seen(h, l, a).goaways.last(),
        rfc_request_stream(h3_seen(h, l, a).req[stream_id], h3_read(a, stream_id).1).1 != Some(ReqError::Stream(h3::codes::H3_REQUEST_REJECTED)),
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::ResetStream { stream_id, error_code: h3::codes::H3_REQUEST_REJECTED, final_size }),
{
}

/// The near case is taken: the client's SETTINGS have no room for the answer to such a head, and none was written.
pub proof fn lemma_rejected_with_no_room_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, stream_id: u64)
    requires
        stream_id % 4 == 0 && read_ids(a).contains(stream_id),
        !all_through(h, a, stream_id) && !reset_by(s, stream_id),
        high(s, stream_id) <= u64::MAX,
        rfc_h3_abort(h3_seen(h, l, a), stream_id, h3_read(a, stream_id).1, h3::codes::H3_REQUEST_REJECTED),
        !was_replied(a, stream_id),
        over_their_limit(h, cfg, l, a, stream_id),
    ensures
        frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::ResetStream { stream_id, error_code: h3::codes::H3_REQUEST_REJECTED, final_size: high(s, stream_id) as u64 }),
{
}

/// A request is refused before it is answered, with no reason.
pub proof fn lemma_stop_groundless_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, stream_id: u64, error_code: u64)
    requires
        !answered(h, cfg, l, a, stream_id),
        !(error_code == h3::codes::H3_REQUEST_REJECTED && turns_away(h, l, a, stream_id)),
        !rfc_h3_abort(h3_seen(h, l, a), stream_id, h3_read(a, stream_id).1, error_code),
        was_replied(a, stream_id) || !over_their_limit(h, cfg, l, a, stream_id),
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::StopSending { stream_id, error_code }),
{
}

/// The control stream of the client, or its QPACK streams, are stopped (RFC 9114 §6.2.1).
pub proof fn lemma_stop_of_control_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, stream_id: u64, error_code: u64)
    requires
        stream_id % 4 != 0,
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::StopSending { stream_id, error_code }),
{
}

/// Credit is taken back: for the connection (RFC 9000 §4.1),
pub proof fn lemma_credit_back_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, m: u64)
    requires
        m < max_data(s, cfg.params@.initial_max_data),
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::MaxData(m)),
{
}

/// for a stream,
pub proof fn lemma_stream_credit_back_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, stream_id: u64, max: u64)
    requires
        max < max_stream_data(s, stream_id, 0),
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::MaxStreamData { stream_id, max }),
{
}

/// or for streams (§4.6).
pub proof fn lemma_streams_back_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, max: u64)
    requires
        max < max_streams(s, true, cfg.params@.initial_max_streams_bidi),
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::MaxStreams { bidi: true, max }),
{
}

/// The server says it is held back by a limit that is not the client's.
pub proof fn lemma_blocked_elsewhere_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, m: u64)
    requires
        m != may_send_all(tls(h, cfg, l, a).1, frames_in(h, a)),
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::DataBlocked(m)),
{
}

/// Or that it would open a bidirectional stream, which HTTP/3 has none of (RFC 9114 §6.1).
pub proof fn lemma_blocked_bidi_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, max: u64)
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::StreamsBlocked { bidi: true, max }),
{
}

/// More connection IDs are given than the client keeps (RFC 9000 §5.1.1).
pub proof fn lemma_too_many_ids_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, seq: u64, retire_prior_to: u64, cid: Seq<u8>, reset_token: Seq<u8>)
    requires
        our_seqs(s, frames_in(h, a)).insert(seq).filter(|q: u64| q >= retire_prior_to).len() > their_tp(tls(h, cfg, l, a).1).active_connection_id_limit,
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::NewConnectionId { seq, retire_prior_to, cid, reset_token }),
{
}

/// An ID is retired that the client never gave (RFC 9000 §19.16).
pub proof fn lemma_retires_unknown_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, q: u64)
    requires
        q != 0 && !told_to_retire(frames_in(h, a), q),
        forall|i: int| 0 <= i < frames_in(h, a).len() ==> ((#[trigger] frames_in(h, a)[i]).f matches SpecFrame::NewConnectionId { seq, .. } ==> seq != q),
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::RetireConnectionId(q)),
{
}

/// A challenge is sent again as it was (RFC 9000 §8.2.1, §13.3): its data was drawn for that address once.
pub proof fn lemma_challenge_again_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int, i: int,
    x: Seq<u8>, d: (int, int))
    requires
        0 <= j < ps.len() && 0 <= i < ps[j].frames.len(),
        ps[j].frames[i] == SpecFrame::PathChallenge(x),
        times_at(sent_before(h, a, ev_now(h[at]), ev_peer(h[at]), ps, j, i), SpecFrame::PathChallenge(x), ev_peer(h[at])) > 0,
        forall|e: (int, int)| #[trigger] l.chals.contains_pair(e, ev_peer(h[at])) && drawn_at(h, at, Use::Challenge, x, e.0, e.1) ==> e == d,
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
    let to = ev_peer(h[at]);
    let n = times_at(sent_before(h, a, ev_now(h[at]), to, ps, j, i), SpecFrame::PathChallenge(x), to);
    if sent_allowed(h, cfg, l, a, at, ps, gens) {
        assert(asks_anew(h, l, a, at, ps));
        assert(ps[j].frames[i] is PathChallenge);
        assert(drawn_past(h, l, at, x, to, n));
        let ds = choose|ds: Seq<(int, int)>| #[trigger] draws_for(h, l, at, x, to, ds) && ds.len() > n;
        assert(ds[0] == d && ds[1] == d);
    }
}

/// A response comes with no challenge left for it (RFC 9000 §8.2.2).
pub proof fn lemma_response_twice_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, x: Seq<u8>)
    requires
        times_at(s, SpecFrame::PathResponse(x), to) >= times_at(frames_in(h, a), SpecFrame::PathChallenge(x), to),
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::PathResponse(x)),
{
}

// ---------------------------------------------------------------------------------------------------------------------
// `close_ok`
// ---------------------------------------------------------------------------------------------------------------------

/// An application's error is told in the clear, before the client has 1-RTT keys (RFC 9000 §10.2.3).
pub proof fn lemma_app_close_in_clear_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, c: u64)
    requires
        !(k is OneRtt),
    ensures
        !close_ok(h, cfg, l, a, k, true, c),
{
}

/// A second close gives another reason than the first (RFC 9000 §10.2).
pub proof fn lemma_close_changes_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, c: u64, d: u64)
    requires
        closed_by_us(h, a) == Some((false, d)),
        d != c && d != APPLICATION_ERROR,
        k is OneRtt,
    ensures
        !close_ok(h, cfg, l, a, k, false, c),
{
}

/// A violation is closed for with the code of another, by a server that went on with the connection for a while (RFC 9000 §11).
pub proof fn lemma_close_misnamed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, c: u64)
    requires
        k is OneRtt && must_close(h, cfg, l, a) && !closed_by_them(h, a),
        !broken(h, cfg, l, a, false, c),
        !closed_promptly(h, cfg, l, a) && closed_by_us(h, a) is None,
    ensures
        !close_ok(h, cfg, l, a, k, false, c),
{
}

// ---------------------------------------------------------------------------------------------------------------------
// `life_ok`, `accounts` and `received_ok`
// ---------------------------------------------------------------------------------------------------------------------

/// The server sleeps while anything is owed, whatever it is.
pub proof fn lemma_sleeps_on_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty)
    requires
        owes(h, cfg, l, a, until, d),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
}

/// Two connections that live have one ID in use: the client of one is heard as the other's.
pub proof fn lemma_id_shared_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, k: int, c: Seq<u8>)
    requires
        0 <= j < k < ls.len(),
        !(ls[j].acts.last() is Gone) && !(ls[k].acts.last() is Gone),
        in_use(h, cfg, ls[j], ls[j].acts, c) && in_use(h, cfg, ls[k], ls[k].acts, c),
    ensures
        !accounts(h, cfg, ls),
{
    assert(!ids_apart(h, cfg, ls[j], ls[k]));
}

/// One datagram is taken by two connections, or sent by two.
pub proof fn lemma_owned_twice_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, k: int, i: int, m: int, at: int)
    requires
        0 <= j < ls.len() && 0 <= k < ls.len() && j != k,
        0 <= i < ls[j].acts.len() && 0 <= m < ls[k].acts.len(),
        takes(ls[j].acts[i], at) && takes(ls[k].acts[m], at),
    ensures
        !accounts_proved(h, cfg, ls),
{
}

/// The client's Stateless Reset, in a datagram no packet of which opened, is passed over (RFC 9000 §10.3.1).
pub proof fn lemma_reset_ignored_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: int, b: Seq<Act>, at: int)
    requires
        !over_by(h, cfg, l, b, at),
        had_all_by(l, at, m),
        is_reset_uncontradicted(h, l.acts.take(m), ev_data(h[at]), ev_peer(h[at])) && !ending(h, cfg, l, b),
        forall|i: int| 0 <= i < b.len() ==> !((#[trigger] b[i]) matches Act::Opened { at: n, .. } && n == at),
    ensures
        !reset_seen(h, cfg, l, b, at),
{
}

/// So the statement refuses the whole account: no connection opened a packet of that datagram.
pub proof fn lemma_reset_ignored_by_all_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, a: Seq<Act>, m: int, at: int)
    requires
        !over_by(h, cfg, ls[j], in_turn(h, ls[j], at), at),
        0 <= j < ls.len() && until_tick(ls[j], tick_of(h, at)) == Some(a),
        !gone_by(ls[j], at) && takes_from(h, a, ev_peer(h[at])),
        had_all_by(ls[j], at, m),
        is_reset_uncontradicted(h, ls[j].acts.take(m), ev_data(h[at]), ev_peer(h[at])),
        !given_to_another(h, ls, at, j),
        !ending(h, cfg, ls[j], in_turn(h, ls[j], at)),
        in_turn(h, ls[j], at).is_prefix_of(ls[j].acts),
        !opened_by_one(ls, at),
        forall|r: int| tick_of(h, at) < r < at ==> !#[trigger] unlucky(h, ls, r),
    ensures
        !received_ok(h, cfg, ls, at),
{
    let b = in_turn(h, ls[j], at);
    assert forall|i: int| 0 <= i < b.len() implies !((#[trigger] b[i]) matches Act::Opened { at: n, .. } && n == at) by {
        assert(b[i] == ls[j].acts[i]);
    }
    lemma_reset_ignored_rejects(h, cfg, ls[j], m, b, at);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3
//# However, endpoints MUST treat any packet ending in a
//# valid stateless reset token as a Stateless Reset, as other QUIC
//# versions might allow the use of a long header.
/// What lets a datagram's packets be left unread is a token of the address it came from. A datagram whose tail is none such (no connection
/// there had sent to that address with the ID of it, whatever it had sent elsewhere) is read: a server that leaves a packet of it unopened,
/// or one in error unanswered, is refused.
#[verifier::spinoff_prover]
pub proof fn lemma_unknown_tail_unread_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, a: Seq<Act>, at: int)
    requires
        0 <= j < ls.len() && until_tick(ls[j], tick_of(h, at)) == Some(a),
        !gone_by(ls[j], at) && takes_from(h, a, ev_peer(h[at])),
        forall|i: int, m: int| #[trigger] had_by(ls[i], at, m) && alive(h, ls, at).contains(i) ==> !is_reset_to(
            h,
            ls[i].acts.take(m),
            ev_data(h[at]),
            ev_peer(h[at]),
        ),
        !all_opened(h, cfg, ls[j], a.push(Act::Tick { at: tick_of(h, at) }), in_turn(h, ls[j], at), at)
            || !errors_seen(h, cfg, ls[j], a.push(Act::Tick { at: tick_of(h, at) }), in_turn(h, ls[j], at), at),
        forall|r: int| tick_of(h, at) < r < at ==> !#[trigger] unlucky(h, ls, r),
    ensures
        !received_ok(h, cfg, ls, at),
{
    assert(!ends_in_ended_token(h, cfg, ls, at));
}

/// A token of the address alone lets nothing be left unread: the datagram ends in one that connection `k` was given, but it reset no
/// connection that was given it, and none of those was over. A server that reads nothing of it for connection `j` is refused.
#[verifier::spinoff_prover]
pub proof fn lemma_unended_token_unread_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, a: Seq<Act>, k: int, n: int, at: int)
    requires
        0 <= j < ls.len() && until_tick(ls[j], tick_of(h, at)) == Some(a),
        !gone_by(ls[j], at) && takes_from(h, a, ev_peer(h[at])),
        had_by(ls[k], at, n) && alive(h, ls, at).contains(k),
        is_reset_to(h, ls[k].acts.take(n), ev_data(h[at]), ev_peer(h[at])),
        forall|i: int, m: int| #[trigger] had_by(ls[i], at, m) && alive(h, ls, at).contains(i) && is_reset_to(
            h,
            ls[i].acts.take(m),
            ev_data(h[at]),
            ev_peer(h[at]),
        ) ==> !over_by(h, cfg, ls[i], in_turn(h, ls[i], at), at) && forall|e: int| 0 <= e < ls[i].acts.len() ==> #[trigger] ls[i].acts[e] != (
        Act::Reset { at }),
        !all_opened(h, cfg, ls[j], a.push(Act::Tick { at: tick_of(h, at) }), in_turn(h, ls[j], at), at)
            || !errors_seen(h, cfg, ls[j], a.push(Act::Tick { at: tick_of(h, at) }), in_turn(h, ls[j], at), at),
        forall|r: int| tick_of(h, at) < r < at ==> !#[trigger] unlucky(h, ls, r),
    ensures
        !received_ok(h, cfg, ls, at),
{
    assert(!ends_in_ended_token(h, cfg, ls, at));
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.2
//# The same stateless reset token MUST NOT be used for multiple
//# connection IDs.
/// A token that one connection alone was given, and once (no other frame of its client's has its number, ID or token, unless it says the
/// same), is still its client's Stateless Reset: a server that passes over it is refused.
#[verifier::spinoff_prover]
pub proof fn lemma_token_given_once_ignored_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, a: Seq<Act>, m: int, at: int, k: int, n: int)
    requires
        !over_by(h, cfg, ls[j], in_turn(h, ls[j], at), at),
        0 <= j < ls.len() && until_tick(ls[j], tick_of(h, at)) == Some(a),
        !gone_by(ls[j], at) && takes_from(h, a, ev_peer(h[at])),
        had_all_by(ls[j], at, m),
        ({
            let a1 = ls[j].acts.take(m);
            let g = frames_in(h, a1);
            let d = ev_data(h[at]);
            &&& d.len() >= 21
            &&& 0 <= k < g.len()
            &&& g[k].f matches SpecFrame::NewConnectionId { seq, cid, reset_token, .. } && reset_token == d.skip(d.len() - 16) && !we_retired(h, a1, seq)
                && 0 <= n < a1.len() && sent_with(h, a1[n], cid, ev_peer(h[at])) && seq != 0 && cid != first_scid(a1) && forall|i: int|
                0 <= i < g.len() ==> ((#[trigger] g[i]).f matches SpecFrame::NewConnectionId { seq: s0, cid: c0, reset_token: t0, .. } ==> (if s0 == seq {
                    c0 == cid && t0 == reset_token
                } else {
                    c0 != cid && t0 != reset_token
                }))
        }),
        forall|i: int, m: int, f: int| 0 <= i < ls.len() && i != j ==> !#[trigger] token_given_at(h, ls[i], at, m, f),
        !ending(h, cfg, ls[j], in_turn(h, ls[j], at)),
        in_turn(h, ls[j], at).is_prefix_of(ls[j].acts),
        !opened_by_one(ls, at),
        forall|r: int| tick_of(h, at) < r < at ==> !#[trigger] unlucky(h, ls, r),
    ensures
        !received_ok(h, cfg, ls, at),
{
    let a1 = ls[j].acts.take(m);
    let g = frames_in(h, a1);
    let bare = g.map_values(|x: Fr| x.f);
    let f = g[k].f;
    let (s, c, t) = (f->NewConnectionId_seq, f->NewConnectionId_cid, f->reset_token);
    assert(!quic::rfc_cids::contradicts(first_scid(a1), bare, s, c, t)) by {
        assert forall|s0: u64, c0: Seq<u8>, t0: Option<Seq<u8>>| #[trigger] quic::rfc_cids::gave(first_scid(a1), bare, s0, c0, t0) implies if s0 == s {
            c0 == c && t0 == Some(t)
        } else {
            c0 != c && t0 != Some(t)
        } by {
            if !(s0 == 0 && c0 == first_scid(a1) && t0 is None) {
                let i = choose|i: int| 0 <= i < bare.len() && t0 is Some && quic::rfc_cids::gives(#[trigger] bare[i], s0, c0, t0->0);
                assert(bare[i] == g[i].f);
            }
        }
    }
    assert(is_reset_uncontradicted(h, a1, ev_data(h[at]), ev_peer(h[at])));
    assert(!given_to_another(h, ls, at, j));
    lemma_reset_ignored_by_all_rejects(h, cfg, ls, j, a, m, at);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# An endpoint MUST NOT check for any stateless reset tokens associated
//# with connection IDs it has not used or for connection IDs that have
//# been retired.
/// The old clause judged the token at the turn's clock read, and asked the server to take that of an ID it retired after the read and before
/// the datagram came. Every ID that the token was given with is retired by then: nothing is asked.
#[verifier::spinoff_prover]
pub proof fn lemma_reset_retired_owed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: int, b: Seq<Act>, at: int)
    requires
        had_all_by(l, at, m),
        forall|i: int| 0 <= i < frames_in(h, l.acts.take(m)).len() ==> ((#[trigger] frames_in(h, l.acts.take(m))[i]).f matches
            SpecFrame::NewConnectionId { seq, reset_token, .. } ==> reset_token == ev_data(h[at]).skip(ev_data(h[at]).len() - 16) ==> we_retired(
            h,
            l.acts.take(m),
            seq,
        )),
    ensures
        reset_seen(h, cfg, l, b, at),
{
    assert forall|k: int| #[trigger] had_all_by(l, at, k) implies k == m by {
        if k < m {
            assert(before(l.acts[k], at) || l.acts[k] is Tls);
        }
        if m < k {
            assert(before(l.acts[m], at) || l.acts[m] is Tls);
        }
    }
}

/// MM-112 (fixed), which was too strict: a client ends a datagram for one of its connections, `k`, which opens a packet of it, with the
/// reset token it gave another, `j`. That one had to end; ours looks no further than the connection that opened it. So too where the packet broke
/// the protocol there.
pub proof fn lemma_token_beside_a_packet_unowed(ls: Seq<Life>, k: int, i: int, at: int)
    requires
        0 <= k < ls.len() && 0 <= i < ls[k].acts.len(),
        ls[k].acts[i] is Opened && ls[k].acts[i]->Opened_at == at || ls[k].acts[i] is Refused && ls[k].acts[i]->Refused_at == at,
    ensures
        opened_by_one(ls, at),
{
}

/// The server starts again in the middle of its history.
pub proof fn lemma_starts_again_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        0 < at < h.len() && h[at] is Start,
    ensures
        !accounts_proved(h, cfg, ls),
{
    assert(!clock_ok(h, at));
}

/// MM-118: a server asked to stop (`Ev::Stop`) takes a new connection, so it may never end. That it takes none was said of the
/// statement and in no clause of it.
pub proof fn lemma_born_after_the_stop_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        l.acts.len() > 0,
        stopped(h, born(l)),
    ensures
        !life_ok(h, cfg, l),
{
    if life_ok(h, cfg, l) {
        assert(act_ok(h, cfg, l, l.acts.take(0), l.acts[0]));
    }
}

/// MM-119: a client's first Initial comes a second time, late, when the handshake is over and the Initial keys are gone. A server that
/// still knows whose it is drops it, and was held to begin a second connection, or send a Retry, for a client that has one.
pub proof fn lemma_late_first_initial_unowed(h: Seq<Ev>, ls: Seq<Life>, at: int, j: int)
    requires
        0 <= j < ls.len(),
        born(ls[j]) < at && !gone_by(ls[j], at),
        dcid_of(ev_data(h[at])) == Some(ls[j].odcid),
    ensures
        remembered(h, ls, at),
{
    assert(alive(h, ls, at).contains(j));
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.4
//# Endpoints SHOULD abandon path validation based on a timer.
/// A server that takes the answer to a challenge with `MAX_PAST` + 1 later ones to the same address, one step further than a kept one, to
/// validate it, or with `full` to show that 1200 bytes go there; with `full`, too, the answer to one that went in less.
pub proof fn lemma_forgotten_answer_rejects(h: Seq<Ev>, a: Seq<Act>, x: Act, to: Addr, d: Seq<u8>, full: bool)
    requires
        forall|i: int, e: Seq<u8>| 0 <= i < a.len() ==> !#[trigger] answered_by(a[i], e),
        forall|e: Seq<u8>| #[trigger] answered_by(x, e) ==> e == d,
        forall|k: int| 0 <= k < asks_sent_to(h, a, to).len() && (#[trigger] asks_sent_to(h, a, to)[k]).0 == d ==> k < asks_sent_to(h, a, to).len() - 1
            - quic::path::MAX_PAST || full && !asks_sent_to(h, a, to)[k].1,
    ensures
        !answered_in(h, a.push(x), to, full),
{
    reveal(answered_in);
    let b = a.push(x);
    assert forall|i: int, e: Seq<u8>| 0 <= i < b.len() && #[trigger] answered_by(b[i], e) implies !answer_counts(h, b.take(i), to, e, full) by {
        if i < a.len() {
            assert(b[i] == a[i]);
        } else {
            assert(b.take(i) =~= a);
        }
    }
}

/// And one of the newest, or of the `MAX_PAST` before it, counts where no other address was sent its data (RFC 9000 §8.2.1).
pub proof fn lemma_kept_answer_counts(h: Seq<Ev>, a: Seq<Act>, x: Act, to: Addr, d: Seq<u8>, full: bool, k: int)
    requires
        answered_by(x, d),
        0 <= k < asks_sent_to(h, a, to).len(),
        asks_sent_to(h, a, to).len() - 1 - quic::path::MAX_PAST <= k,
        asks_sent_to(h, a, to)[k].0 == d,
        full ==> asks_sent_to(h, a, to)[k].1,
        forall|y: Addr| y != to ==> !#[trigger] counted_at(h, since_drop(h, a, y), y, d, false),
    ensures
        answered_in(h, a.push(x), to, full),
{
    reveal(answered_in);
    let b = a.push(x);
    assert(b.take(a.len() as int) =~= a);
    assert(answered_by(b[a.len() as int], d));
    assert(answer_counts(h, a, to, d, full)) by {
        reveal(counted_elsewhere);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.2
//# To protect the connection from failing due to such a spurious
//# migration, an endpoint MUST revert to using the last validated peer
//# address when validation of a new peer address fails.
/// One step past the revert: more than a close goes back; or it goes to another address than the one validated last; or no close went to an address
/// whose validation has failed.
pub proof fn lemma_revert_astray_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, k: int)
    requires
        ev_peer(h[at]) != current_path(h, cfg, l, a),
        !stays_to_close(h, cfg, l, a, ev_peer(h[at]), ps),
        0 <= k < ps.len() && !probing(ps[k].frames),
        !only_closes(ps) || Some(ev_peer(h[at])) != last_valid(h, cfg, l, a, a.len()) || forall|m: int|
            0 <= m < a.len() ==> ((#[trigger] a[m]) matches Act::Sent { at: b, ps: qs, .. } ==> (only_closes(qs) ==> !path_failed(h, cfg, l, a, ev_peer(h[b])))),
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
    reveal(reverts_to_close);
    lemma_off_path_rejects(h, cfg, l, a, at, ps, gens, k);
}

/// Its witness: the close said again where it must go once the address the first went to has failed.
pub proof fn lemma_revert_allowed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, ps: Seq<SpecOutPacket>, m: int)
    requires
        only_closes(ps),
        Some(to) == last_valid(h, cfg, l, a, a.len()),
        0 <= m < a.len(),
        a[m] matches Act::Sent { at, ps: qs, .. } && only_closes(qs) && path_failed(h, cfg, l, a, ev_peer(h[at])),
    ensures
        reverts_to_close(h, cfg, l, a, to, ps),
{
    reveal(reverts_to_close);
}

/// A close of a full table of sent packets is allowed, before the handshake's keys are dropped and after.
#[verifier::spinoff_prover]
proof fn lemma_table_witnesses(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    ensures
        full_table(h, cfg, l, crate::critic::table_close::brim()),
        may_close(h, cfg, l, crate::critic::table_close::brim(), false, INTERNAL_ERROR),
        hs_complete(h, cfg, l, crate::critic::table_close::dropped_brim()) ==> may_close(h, cfg, l, crate::critic::table_close::dropped_brim(),
            false, INTERNAL_ERROR),
{
    crate::critic::table_close::lemma_brim_close_witness(h, cfg, l);
    crate::critic::table_close::lemma_done_close_witness(h, cfg, l);
}

/// The witnesses together: what a late answer, a close said again on the last validated address (above) and a close of a full table of
/// sent packets (`table_close`) are allowed.
#[verifier::spinoff_prover]
pub proof fn lemma_clause_witnesses(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, to: Addr, d: Seq<u8>, full: bool, k: int,
    ps: Seq<SpecOutPacket>, m: int)
    requires
        answered_by(x, d),
        0 <= k < asks_sent_to(h, a, to).len(),
        asks_sent_to(h, a, to).len() - 1 - quic::path::MAX_PAST <= k,
        asks_sent_to(h, a, to)[k].0 == d,
        full ==> asks_sent_to(h, a, to)[k].1,
        forall|y: Addr| y != to ==> !#[trigger] counted_at(h, since_drop(h, a, y), y, d, false),
        only_closes(ps),
        Some(to) == last_valid(h, cfg, l, a, a.len()),
        0 <= m < a.len(),
        a[m] matches Act::Sent { at, ps: qs, .. } && only_closes(qs) && path_failed(h, cfg, l, a, ev_peer(h[at])),
    ensures
        answered_in(h, a.push(x), to, full),
        reverts_to_close(h, cfg, l, a, to, ps),
        full_table(h, cfg, l, crate::critic::table_close::brim()),
        may_close(h, cfg, l, crate::critic::table_close::brim(), false, INTERNAL_ERROR),
        hs_complete(h, cfg, l, crate::critic::table_close::dropped_brim()) ==> may_close(h, cfg, l, crate::critic::table_close::dropped_brim(),
            false, INTERNAL_ERROR),
{
    assert(answered_in(h, a.push(x), to, full)) by {
        lemma_kept_answer_counts(h, a, x, to, d, full, k);
    }
    assert(reverts_to_close(h, cfg, l, a, to, ps)) by {
        lemma_revert_allowed(h, cfg, l, a, to, ps, m);
    }
    lemma_table_witnesses(h, cfg, l);
}

} // verus!

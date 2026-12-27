//! One bad step per clause of the master statement, after a client has connected (docs/areas, mastercheck): `act_ok` rejects
//! each, whatever the connection's account `a` was before it.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::heard::*;
#[cfg(verus_keep_ghost)]
use crate::heard_fold::{lemma_norm_len, lemma_norm_take};
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::ack::{ack_contains, SpecAck};
#[cfg(verus_keep_ghost)]
use quic::datagram::{SpecOutPacket, SpecPlain};
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quictls::glue::TlsCall;
#[cfg(verus_keep_ghost)]
use tls::config::SpecCertChain;

verus! {

/// Frame `i` of packet `j` of a datagram that may be sent is allowed after the frames before it.
pub open spec fn framed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, j: int, i: int) -> bool {
    frame_ok(
        h,
        cfg,
        l,
        a,
        frames_out(h, a) + frames_of(ev_now(h[at]), ev_peer(h[at]), ps.take(j)) + frs(
            ps[j].kind,
            ps[j].pn,
            ev_now(h[at]),
            ev_peer(h[at]),
            ps[j].frames.take(i),
        ),
        ps[j].kind,
        ps[j].pn,
        ev_peer(h[at]),
        ps[j].frames[i],
    )
}

/// What `sent_allowed` says of one packet.
proof fn lemma_packet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int)
    requires
        sent_allowed(h, cfg, l, a, at, ps, gens),
        0 <= j < ps.len(),
    ensures
        packet_allowed(h, cfg, l, a, ev_now(h[at]), ev_peer(h[at]), ps, gens, j),
{
    assert(packet_allowed(h, cfg, l, a, ev_now(h[at]), ev_peer(h[at]), ps, gens_at(gens, j), j));
}

proof fn lemma_frame(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int, i: int)
    requires
        sent_allowed(h, cfg, l, a, at, ps, gens),
        0 <= j < ps.len(),
        0 <= i < ps[j].frames.len(),
    ensures
        framed(h, cfg, l, a, at, ps, j, i),
{
    lemma_packet(h, cfg, l, a, at, ps, gens, j);
}

// ---------------------------------------------------------------------------------------------------------------------
// B. The wire
// ---------------------------------------------------------------------------------------------------------------------

/// A replayed packet is opened twice (RFC 9000 §12.3).
pub proof fn lemma_replay_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain)
    requires
        was_opened(a, p.kind, p.pn),
    ensures
        !opened_ok(h, cfg, l, a, at, off, gen, seen, p),
{
}

/// What a packet taken up says of the turn it came in: no clock was read since, and the keys of its kind were there.
#[verifier::spinoff_prover]
proof fn lemma_taken_turn(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain)
    requires
        taken_ok(h, cfg, l, a, at, off, gen, seen, p),
    ensures
        seen <= a.len(),
        forall|i: int| seen <= i < a.len() ==> !((#[trigger] a[i]) is Tick),
        !discarded(h, cfg, l, a.take(seen as int), p.kind),
{
}

/// No turn began after `seen`, and `a` ends with one that did: `seen` is all of it.
#[verifier::spinoff_prover]
proof fn lemma_turn_over(a: Seq<Act>, seen: nat)
    requires
        a.len() > 0,
        a.last() is Tick,
        seen <= a.len(),
        forall|i: int| seen <= i < a.len() ==> !((#[trigger] a[i]) is Tick),
    ensures
        a.take(seen as int) == a,
{
    if seen < a.len() {
        assert(a[a.len() - 1] is Tick);
    }
    assert(a.take(a.len() as int) =~= a);
}

/// MM-95 (fixed): the datagram of an entry was "taken up" before the last clock read, in a turn that was over: `seen` was free, so a
/// packet could be opened with keys that an act of an earlier turn made the server discard (RFC 9001 §4.9.2). What was discarded when
/// the turn began opens nothing.
#[verifier::spinoff_prover]
pub proof fn lemma_keys_of_an_earlier_turn_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat,
    p: SpecPlain)
    requires
        a.len() > 0,
        a.last() is Tick,
        discarded(h, cfg, l, a, p.kind),
    ensures
        !taken_ok(h, cfg, l, a, at, off, gen, seen, p),
{
    hide(discarded);
    hide(hs_complete);
    if taken_ok(h, cfg, l, a, at, off, gen, seen, p) {
        lemma_taken_turn(h, cfg, l, a, at, off, gen, seen, p);
        lemma_turn_over(a, seen);
    }
}

/// A packet that is all `acts_heard` asks, but went to an ID not ours, came in a small datagram or under keys too old (`taken_rest`).
pub proof fn lemma_taken_rest_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain, code: u64)
    requires
        !taken_rest(h, l, a, at, gen, p),
    ensures
        !opened_ok(h, cfg, l, a, at, off, gen, seen, p),
        !refused_ok(h, cfg, l, a, at, off, gen, seen, p, code),
{
    lemma_heard_rest(h, cfg, l, a, at, off, gen, seen, p, code);
}

/// A life with fewer packets and calls of TLS than its connection logged is no account of it, up to any act (`conn_told`).
pub proof fn lemma_hidden_packet_rejects(h: Seq<Ev>, chains: Seq<SpecCertChain>, l: Life, log: Seq<TlsCall>, n: int)
    requires
        0 <= n <= l.acts.len(),
        count(raw(h, l.acts)) < count(log),
    ensures
        !told_by(h, chains, crate::outs::upto(l, n), log),
{
    reveal(told_by);
    let x = raw(h, l.acts);
    assert(raw(h, l.acts.take(n)) =~= x.take(n));
    lemma_norm_take(x, n);
    lemma_norm_len(x.take(n));
    lemma_norm_len(log);
}

/// A packet number is used twice in a space (RFC 9000 §12.3), so a nonce is (RFC 9001 §5.3): what MC-19 allowed.
pub proof fn lemma_pn_reuse_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int, i: int)
    requires
        0 <= j < ps.len(),
        0 <= i < pkts(h, a).len(),
        pkts(h, a)[i].k == ps[j].kind,
        pkts(h, a)[i].pn >= ps[j].pn,
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
    if sent_allowed(h, cfg, l, a, at, ps, gens) {
        lemma_packet(h, cfg, l, a, at, ps, gens, j);
    }
}

/// More than three times what came from an address not validated goes to it (RFC 9000 §8.1).
pub proof fn lemma_amplification_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        !validated(h, a, ev_peer(h[at])) && !token_from(h, cfg, l, ev_peer(h[at])),
        bytes_to(h, a, ev_peer(h[at])) + ev_data(h[at]).len() > 3 * bytes_for(h, l, at as nat, ev_peer(h[at])),
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
}

/// The bytes sent are not the packets' protection under the handshake's keys (RFC 9001 §5): what MC-16 and MC-17 allowed.
pub proof fn lemma_wrong_bytes_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        ev_data(h[at]) != wire(h, cfg, l, a, ps, gens),
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
}

/// A packet never opened is acknowledged (RFC 9000 §13.1).
pub proof fn lemma_false_ack_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int,
    i: int, x: SpecAck, n: u64)
    requires
        0 <= j < ps.len(),
        0 <= i < ps[j].frames.len(),
        ps[j].frames[i] == SpecFrame::Ack(x),
        ack_contains(x, n),
        !was_opened(a, ps[j].kind, n),
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
    if sent_allowed(h, cfg, l, a, at, ps, gens) {
        lemma_frame(h, cfg, l, a, at, ps, gens, j, i);
    }
}

// ---------------------------------------------------------------------------------------------------------------------
// A. HTTP
// ---------------------------------------------------------------------------------------------------------------------

/// Data is sent on a request stream whose request has not come (RFC 9114 §4.1).
pub proof fn lemma_unasked_response_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>,
    j: int, i: int)
    requires
        0 <= j < ps.len(),
        0 <= i < ps[j].frames.len(),
        ps[j].frames[i] matches SpecFrame::Stream { stream_id, .. } && stream_id % 4 == 0 && owed_reply(h, cfg, a, stream_id) is None,
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
    if sent_allowed(h, cfg, l, a, at, ps, gens) {
        lemma_frame(h, cfg, l, a, at, ps, gens, j, i);
    }
}

/// A STREAM frame carries other bytes than its stream holds there: what MC-29 allowed (RFC 9000 §2.2).
pub proof fn lemma_other_bytes_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int,
    i: int)
    requires
        0 <= j < ps.len(),
        0 <= i < ps[j].frames.len(),
        ps[j].frames[i] matches SpecFrame::Stream { stream_id, offset, data, .. } && !is_piece(data, l.out[stream_id], offset),
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
    if sent_allowed(h, cfg, l, a, at, ps, gens) {
        lemma_frame(h, cfg, l, a, at, ps, gens, j, i);
    }
}

/// Data goes past the client's limit for its stream (RFC 9000 §4.1).
pub proof fn lemma_past_credit_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int,
    i: int)
    requires
        0 <= j < ps.len(),
        0 <= i < ps[j].frames.len(),
        ps[j].frames[i] matches SpecFrame::Stream { stream_id, offset, data, .. } && offset + data.len() > may_send(
            tls(h, cfg, l, a).1,
            frames_in(h, a),
            stream_id,
        ),
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
    if sent_allowed(h, cfg, l, a, at, ps, gens) {
        lemma_frame(h, cfg, l, a, at, ps, gens, j, i);
    }
}

// ---------------------------------------------------------------------------------------------------------------------
// C. The handshake
// ---------------------------------------------------------------------------------------------------------------------

/// A HANDSHAKE_DONE that may be sent finds the handshake complete, whatever was sent before it.
#[verifier::spinoff_prover]
proof fn lemma_done_complete(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, f: SpecFrame)
    requires
        f is HandshakeDone,
        frame_ok(h, cfg, l, a, s, k, pn, to, f),
    ensures
        hs_complete(h, cfg, l, a),
{
}

/// HANDSHAKE_DONE is sent before the handshake is complete (RFC 9001 §4.1.2).
#[verifier::spinoff_prover]
pub proof fn lemma_early_done_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>, j: int,
    i: int)
    requires
        0 <= j < ps.len(),
        0 <= i < ps[j].frames.len(),
        ps[j].frames[i] is HandshakeDone,
        !hs_complete(h, cfg, l, a),
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
    hide(sent_allowed);
    if sent_allowed(h, cfg, l, a, at, ps, gens) {
        lemma_frame(h, cfg, l, a, at, ps, gens, j, i);
        let (now, to) = (ev_now(h[at]), ev_peer(h[at]));
        let s = frames_out(h, a) + frames_of(now, to, ps.take(j)) + frs(ps[j].kind, ps[j].pn, now, to, ps[j].frames.take(i));
        lemma_done_complete(h, cfg, l, a, s, ps[j].kind, ps[j].pn, to, ps[j].frames[i]);
    }
}

/// A CRYPTO frame carries bytes TLS did not write (RFC 9001 §4.1.3).
pub proof fn lemma_other_handshake_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>,
    j: int, i: int)
    requires
        0 <= j < ps.len(),
        0 <= i < ps[j].frames.len(),
        ps[j].frames[i] matches SpecFrame::Crypto { offset, data } && !is_piece(
            data,
            tls_messages(tls(h, cfg, l, a).1, level_of(ps[j].kind)),
            offset,
        ),
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
    if sent_allowed(h, cfg, l, a, at, ps, gens) {
        lemma_frame(h, cfg, l, a, at, ps, gens, j, i);
    }
}

// ---------------------------------------------------------------------------------------------------------------------
// D. Errors
// ---------------------------------------------------------------------------------------------------------------------

/// Anything but a CONNECTION_CLOSE is sent after the end began (RFC 9000 §10.2).
pub proof fn lemma_talks_after_close_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>,
    gens: Seq<nat>, j: int, i: int)
    requires
        ending(h, cfg, l, a),
        0 <= j < ps.len(),
        0 <= i < ps[j].frames.len(),
        !(ps[j].frames[i] is ConnectionClose),
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
}

/// A transport close whose code no rule gives, with no violation and no close from the client.
pub proof fn lemma_groundless_close_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, c: u64)
    requires
        !broken(h, cfg, l, a, false, c),
        !may_close(h, cfg, l, a, false, c),
        !closed_by_them(h, a),
    ensures
        !close_ok(h, cfg, l, a, PacketKind::OneRtt, false, c),
{
}

// ---------------------------------------------------------------------------------------------------------------------
// E. Progress
// ---------------------------------------------------------------------------------------------------------------------

/// The server sleeps with a request it has read and not answered (RFC 9114 §4.1).
pub proof fn lemma_sleeps_on_request_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        !ending(h, cfg, l, a),
        owed_reply(h, cfg, a, id) is Some,
        !stream_stopped(h, a, id),
        !reset_by(frames_in(h, a), id),
        !answered(h, cfg, l, a, id),
        !clogged(h, l, a),
        !over_their_limit(h, cfg, l, a, id) && !turned_away(h, l, a, id) && !turns_away(h, l, a, id) && !stream_error(h, a, id),
        !no_path(h, cfg, l, a),
        !lapsed(h, cfg, l, a),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    crate::critic::debt::lemma_reply_debt(h, cfg, l, a, until, id);
    crate::critic::debt::lemma_debt(h, cfg, l, a, until, Duty::Reply(id));
}

/// The server sleeps past a time at which it must act.
pub proof fn lemma_oversleeps_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, t: int)
    requires
        due_at(h, cfg, l, a, t),
        until matches Some(u) ==> u > t,
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    crate::critic::debt::lemma_wake_debt(h, cfg, l, a, until, t);
    crate::critic::debt::lemma_debt(h, cfg, l, a, until, Duty::Wake(t));
}

} // verus!

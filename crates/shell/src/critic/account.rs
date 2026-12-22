//! Findings against the master statement (`master.rs`; docs/areas, mastercheck). Each takes an account the statement
//! accepts, or a step of one, to a worse one it accepts too; the last forbids what an RFC asks for.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use h3::conn::nonincreasing;
#[cfg(verus_keep_ghost)]
use h3::conn::spec_control::{ctrl_preamble, goaway_frames};
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecOutPacket;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

verus! {

/// MM-5: SETTINGS may still never be sent (RFC 9114 §6.2.1): a complete handshake asks that the witness have a stream 3, not
/// what it holds. With anything there but the preamble, `answered` fails, so nothing of it is owed, nor may be sent.
pub proof fn lemma_settings_not_owed(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, l: Life)
    requires
        l.out.contains_key(3),
        l.out[3].len() == 0,
    ensures
        forall|o: nat| !#[trigger] owes_stream(h, cfg, a, l, 3, o),
{
    assert(!answered(h, cfg, l, a, 3)) by {
        if answered(h, cfg, l, a, 3) {
            let gs = choose|gs: Seq<u64>| #[trigger] nonincreasing(gs) && l.out[3] == ctrl_preamble() + goaway_frames(gs);
            assert(ctrl_preamble().len() >= 1);
            assert(l.out[3].len() == ctrl_preamble().len() + goaway_frames(gs).len());
        }
    }
}

/// MM-10: `master`'s measurements are anyone's: all zeros meets F and G whatever the server holds and does.
pub proof fn lemma_free_measurements(h: Seq<Ev>)
    ensures
        ({
            let r = Res { conns: Seq::empty(), mem: 0, steps: Seq::new(clocks(h).len(), |i: int| 0nat) };
            mem_bounded(r) && cost_ok(h, r)
        }),
{
}

/// The client issued no connection ID but its first, and was sent to at both `x` and `y`: a NAT gave it a new address.
pub open spec fn rebound(h: Seq<Ev>, a: Seq<Act>, m: int, n: int, x: Addr, y: Addr) -> bool {
    &&& x != y && 0 <= m < a.len() && 0 <= n < a.len()
    &&& sent_with(h, a[m], first_scid(a), x) && sent_with(h, a[n], first_scid(a), y)
    &&& forall|i: int| 0 <= i < frames_in(h, a).len() ==> !((#[trigger] frames_in(h, a)[i]).f is NewConnectionId)
}

proof fn lemma_rebound_no_cid(h: Seq<Ev>, a: Seq<Act>, m: int, n: int, x: Addr, y: Addr, c: Seq<u8>, z: Addr)
    requires
        rebound(h, a, m, n, x, y),
    ensures
        !cid_for(h, a, c, z),
{
    if cid_for(h, a, c, z) {
        assert(c == first_scid(a));
        assert(sent_with(h, a[m], c, x) && sent_with(h, a[n], c, y));
    }
}

/// MM-16: after a NAT rebinding the server owes the client nothing more. `cid_for` holds an ID that was sent to at two
/// addresses unusable at either, so `no_path` holds, both addresses validated or not: the connection may be dropped at
/// once, and until then `asleep_ok` asks for no response, acknowledgement or retransmission. RFC 9000 §9.5: with the same
/// ID from a new address the endpoint "MAY continue to use the current connection ID with the new remote address".
pub proof fn lemma_rebound_forsaken(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, m: int, n: int, x: Addr, y: Addr, until: Option<u64>)
    requires
        rebound(h, a, m, n, x, y),
        hs_complete(h, cfg, l, a),
        !must_close(h, cfg, l, a),
        forall|t: int| #[trigger] due_at(h, cfg, l, a, t) ==> (until matches Some(u) && u <= t),
    ensures
        gone_ok(h, cfg, l, a),
        asleep_ok(h, cfg, l, a, until),
{
    assert forall|z: Addr| #[trigger] validated(h, a, z) implies given_up(h, cfg, l, a, z) || forall|c: Seq<u8>|
        !#[trigger] cid_for(h, a, c, z) by {
        assert forall|c: Seq<u8>| !#[trigger] cid_for(h, a, c, z) by {
            lemma_rebound_no_cid(h, a, m, n, x, y, c, z);
        }
    }
    assert(no_path(h, cfg, l, a));
}

/// MM-17: one draw may be the data of every PATH_CHALLENGE, to every address and on every connection: `was_drawn` holds of
/// it for ever (RFC 9000 §8.2.1: "unpredictable data in every PATH_CHALLENGE frame"). Sent to `x` and to `y`, one answer
/// validates both, so a client that spoofs `y` lifts the amplification limit there.
pub proof fn lemma_challenge_twice(h: Seq<Ev>, at: int, later: int, d: Seq<u8>, a: Seq<Act>, i: int, j: int, r: int)
    requires
        was_drawn(h, at, Use::Challenge, d),
        at <= later,
        0 <= i < frames_out(h, a).len(),
        0 <= j < frames_out(h, a).len(),
        0 <= r < frames_in(h, a).len(),
        frames_out(h, a)[i].f == SpecFrame::PathChallenge(d),
        frames_out(h, a)[j].f == SpecFrame::PathChallenge(d),
        frames_in(h, a)[r].f == SpecFrame::PathResponse(d),
    ensures
        was_drawn(h, later, Use::Challenge, d),
        validated(h, a, frames_out(h, a)[i].peer),
        validated(h, a, frames_out(h, a)[j].peer),
{
    let (q, o) = choose|q: int, o: int| #[trigger] drawn_at(h, at, Use::Challenge, d, q, o);
    assert(drawn_at(h, later, Use::Challenge, d, q, o));
}

/// MM-18: stream data may follow the RESET_STREAM of its stream, past the final size it gave too (RFC 9000 §3.1: "A sender
/// MUST NOT send a STREAM or STREAM_DATA_BLOCKED frame for a stream in the "Reset Sent" state").
pub proof fn lemma_data_after_reset(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, id: u64,
    offset: u64, data: Seq<u8>, fin: bool, x: Fr)
    requires
        frame_ok(h, cfg, l, a, s, k, pn, SpecFrame::Stream { stream_id: id, offset, data, fin }),
        x.f matches SpecFrame::ResetStream { stream_id, final_size, .. } && stream_id == id && final_size == high(s, id),
    ensures
        frame_ok(h, cfg, l, a, s.push(x), k, pn, SpecFrame::Stream { stream_id: id, offset, data, fin }),
{
    let f = Fr { k, pn, now: 0, peer: arbitrary(), f: SpecFrame::Stream { stream_id: id, offset, data, fin } };
    lemma_reset_adds_none(s, x, id);
    lemma_high_push(s, f, id);
    lemma_high_push(s.push(x), f, id);
}

proof fn lemma_high_push(s: Seq<Fr>, f: Fr, id: u64)
    requires
        stream_of(f.f) == Some(id),
    ensures
        high(s.push(f), id) == if end_on(f.f, id) > high(s, id) { end_on(f.f, id) } else { high(s, id) },
        high_all(s.push(f)) == high_all(s) + (high(s.push(f), id) - high(s, id)),
{
    assert(s.push(f).drop_last() =~= s);
}

proof fn lemma_reset_adds_none(s: Seq<Fr>, x: Fr, id: u64)
    requires
        x.f matches SpecFrame::ResetStream { stream_id, final_size, .. } && stream_id == id && final_size == high(s, id),
    ensures
        high(s.push(x), id) == high(s, id),
        high_all(s.push(x)) == high_all(s),
{
    lemma_high_push(s, x, id);
}

/// MM-19: a connection ID the client told us to retire may still be sent to: `theirs` asks only that it was issued (RFC 9000
/// §5.1.2: "the peer MUST stop using the corresponding connection IDs").
pub proof fn lemma_retired_cid_used(h: Seq<Ev>, a: Seq<Act>, i: int, j: int)
    requires
        0 <= i < frames_in(h, a).len(),
        0 <= j < frames_in(h, a).len(),
        frames_in(h, a)[i].f is NewConnectionId,
        frames_in(h, a)[j].f matches SpecFrame::NewConnectionId { retire_prior_to, .. } && frames_in(h, a)[i].f->NewConnectionId_seq
            < retire_prior_to,
    ensures
        we_retired(h, a, frames_in(h, a)[i].f->NewConnectionId_seq),
        theirs(frames_in(h, a), a, frames_in(h, a)[i].f->NewConnectionId_cid),
{
}

/// MM-20: the first NEW_CONNECTION_ID may bear any sequence number, 0 among them, which names the ID of our first packets
/// already (RFC 9000 §5.1.1: "The sequence number of the initial connection ID is 0", and each new one "MUST increase by
/// 1"). A client must end the connection for it (§19.15).
pub proof fn lemma_any_sequence_number(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, seq: u64,
    retire_prior_to: u64, cid: Seq<u8>, reset_token: Seq<u8>)
    requires
        forall|i: int| 0 <= i < s.len() ==> !((#[trigger] s[i]).f is NewConnectionId),
        their_tp(tls(h, cfg, l, a).1).active_connection_id_limit >= 2,
    ensures
        frame_ok(h, cfg, l, a, s, k, pn, SpecFrame::NewConnectionId { seq, retire_prior_to, cid, reset_token }),
{
    lemma_none_issued(s);
    let g = frames_in(h, a);
    assert(our_seqs(s, g).insert(seq).subset_of(set![0u64, seq]));
    vstd::set_lib::lemma_len_subset(our_seqs(s, g).insert(seq), set![0u64, seq]);
    assert(set![0u64, seq].len() <= 2);
}

proof fn lemma_none_issued(s: Seq<Fr>)
    requires
        forall|i: int| 0 <= i < s.len() ==> !((#[trigger] s[i]).f is NewConnectionId),
    ensures
        seqs_issued(s) == set![0u64],
    decreases s.len(),
{
    if s.len() > 0 {
        assert(!(s[s.len() - 1].f is NewConnectionId));
        assert forall|i: int| 0 <= i < s.drop_last().len() implies !((#[trigger] s.drop_last()[i]).f is NewConnectionId) by {
            assert(s.drop_last()[i] == s[i]);
        }
        lemma_none_issued(s.drop_last());
    }
}

/// MM-21: a PATH_RESPONSE may go to any address, the challenge's or not: `frame_ok` is not told where the packet goes (RFC 9000
/// §8.2.2: "MUST be sent on the network path where the PATH_CHALLENGE frame was received"). With MM-22 (read): nor must a
/// datagram with a challenge or its answer be 1200 bytes long (§8.2.1, §8.2.2).
pub proof fn lemma_response_elsewhere(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, x: Addr, y: Addr, k: PacketKind, pn: u64,
    d: Seq<u8>)
    requires
        frame_ok(h, cfg, l, a, frames_out(h, a) + frs(k, pn, now, x, Seq::empty()), k, pn, SpecFrame::PathResponse(d)),
    ensures
        frame_ok(h, cfg, l, a, frames_out(h, a) + frs(k, pn, now, y, Seq::empty()), k, pn, SpecFrame::PathResponse(d)),
{
    assert(frs(k, pn, now, x, Seq::empty()) =~= frs(k, pn, now, y, Seq::empty()));
}

/// MM-23, too strict: a connection whose first packet is refused (`act_ok` lets a life begin so) cannot send its close to a
/// client whose connection ID is not empty: `first_scid` is empty for it (RFC 9000 §7.2 has the server use the client's
/// Source Connection ID; §12.4 has the error be a connection error).
pub proof fn lemma_refused_birth_mute(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Act, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        x is Refused,
        sent_allowed(h, cfg, l, Seq::empty().push(x), at, ps, gens),
    ensures
        ps[0].dcid.len() == 0,
{
    let a = Seq::<Act>::empty().push(x);
    assert(packet_allowed(h, cfg, l, a, ev_now(h[at]), ev_peer(h[at]), ps, gens_at(gens, 0), 0));
    assert(a.drop_last() =~= Seq::<Act>::empty());
    assert(frames_in(h, a).len() == 0) by {
        assert(frames_in(h, a.drop_last()).len() == 0);
    }
}

/// What the findings are told, for `critic::lemma_open_findings`.
pub proof fn lemma_account_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: (int, int, int), n: (u64, u64, u64),
    s: Seq<Fr>, p: SpecOutPacket, r: (Seq<u8>, Seq<u8>), x: Fr, u: Option<u64>)
{
    if l.out.contains_key(3) && l.out[3].len() == 0 {
        lemma_settings_not_owed(h, cfg, a, l);
    }
    lemma_free_measurements(h);
    lemma_path_findings(h, cfg, l, a, at, n, p, r, u);
    if frame_ok(h, cfg, l, a, s, p.kind, p.pn, SpecFrame::Stream { stream_id: n.0, offset: n.1, data: r.0, fin: true }) && (x.f matches
        SpecFrame::ResetStream { stream_id, final_size, .. } && stream_id == n.0 && final_size == high(s, n.0)) {
        lemma_data_after_reset(h, cfg, l, a, s, p.kind, p.pn, n.0, n.1, r.0, true, x);
    }
    let g = frames_in(h, a);
    if 0 <= at.0 < g.len() && 0 <= at.1 < g.len() && g[at.0].f is NewConnectionId && (g[at.1].f matches SpecFrame::NewConnectionId {
        retire_prior_to,
        ..
    } && g[at.0].f->NewConnectionId_seq < retire_prior_to) {
        lemma_retired_cid_used(h, a, at.0, at.1);
    }
    if (forall|i: int| 0 <= i < s.len() ==> !((#[trigger] s[i]).f is NewConnectionId)) && their_tp(tls(h, cfg, l, a).1).active_connection_id_limit
        >= 2 {
        lemma_any_sequence_number(h, cfg, l, a, s, p.kind, p.pn, n.0, n.1, r.0, r.1);
    }
    if sent_allowed(h, cfg, l, Seq::empty().push(l.acts[0]), at.0, Seq::empty().push(p), Seq::empty().push(0)) && l.acts[0] is Refused {
        lemma_refused_birth_mute(h, cfg, l, l.acts[0], at.0, Seq::empty().push(p), Seq::empty().push(0));
    }
    crate::critic::acts::lemma_act_findings(h, cfg, l, a, at.0, l.acts[at.1]);
}

/// Of those, the ones about addresses.
proof fn lemma_path_findings(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: (int, int, int), n: (u64, u64, u64), p: SpecOutPacket,
    r: (Seq<u8>, Seq<u8>), u: Option<u64>)
{
    let (x, y) = (ev_peer(h[at.0]), ev_peer(h[at.1]));
    if rebound(h, a, at.0, at.1, x, y) && hs_complete(h, cfg, l, a) && !must_close(h, cfg, l, a) && (forall|t: int| #[trigger]
        due_at(h, cfg, l, a, t) ==> (u matches Some(v) && v <= t)) {
        lemma_rebound_forsaken(h, cfg, l, a, at.0, at.1, x, y, u);
    }
    let s = frames_out(h, a);
    let g = frames_in(h, a);
    if was_drawn(h, at.0, Use::Challenge, r.0) && 0 <= at.0 < s.len() && 0 <= at.1 < s.len() && 0 <= at.2 < g.len() && s[at.0].f
        == SpecFrame::PathChallenge(r.0) && s[at.1].f == SpecFrame::PathChallenge(r.0) && g[at.2].f == SpecFrame::PathResponse(r.0) {
        lemma_challenge_twice(h, at.0, at.0 + 1, r.0, a, at.0, at.1, at.2);
    }
    if frame_ok(h, cfg, l, a, s + frs(p.kind, p.pn, n.0, x, Seq::empty()), p.kind, p.pn, SpecFrame::PathResponse(r.0)) {
        lemma_response_elsewhere(h, cfg, l, a, n.0, x, y, p.kind, p.pn, r.0);
    }
}

} // verus!

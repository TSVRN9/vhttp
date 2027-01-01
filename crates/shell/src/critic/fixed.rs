//! The findings the master statement has closed (docs/areas, mastercheck): the bad history each one showed accepted is
//! rejected.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::debt::*;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::ack::SpecAck;
#[cfg(verus_keep_ghost)]
use quic::ack_track::ack_delay_field;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::hs_deadline;
#[cfg(verus_keep_ghost)]
use quic::codes::*;
#[cfg(verus_keep_ghost)]
use quic::datagram::{SpecOutPacket, SpecPlain};
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

verus! {

/// MM-1: the server hangs up on a client that did nothing wrong, in an Initial packet before the handshake is complete.
pub proof fn lemma_hang_up_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        forall|app: bool, c: u64| !#[trigger] broken(h, cfg, l, a, app, c),
        forall|app: bool, c: u64| !#[trigger] may_close(h, cfg, l, a, app, c),
        !closed_by_them(h, a),
    ensures
        !close_ok(h, cfg, l, a, PacketKind::OneRtt, true, h3::codes::H3_NO_ERROR),
        !close_ok(h, cfg, l, a, PacketKind::Initial, false, APPLICATION_ERROR),
{
}

/// MM-2: a life that is over left out the clock read `h[b]` it lived through.
pub proof fn lemma_deaf_life_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, b: int)
    requires
        l.acts.len() == 3,
        l.acts[0] is Opened,
        l.acts[1] == (Act::Tick { at }),
        l.acts[2] is Gone,
        born(l) < b < at,
        b < h.len(),
        h[b] is Clock,
    ensures
        !life_ok(h, cfg, l),
{
    assert(until_tick(l, b) is None);
    assert(last_tick(l.acts) == Some(at)) by {
        assert(l.acts.drop_last().last() == l.acts[1]);
        reveal_with_fuel(last_tick, 3);
    }
}

/// MM-3: reading nothing counts as something done.
pub proof fn lemma_idle_act_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64)
    ensures
        !act_ok(h, cfg, l, a, Act::Read { id, n: h3_read(a, id).0, fin: false }),
{
}

/// MM-4: the probe timeout expired and the server sleeps without a probe.
pub proof fn lemma_no_probe_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, until: Option<u64>)
    requires
        a.len() > 0,
        a.last() == (Act::Pto { k }),
        !discarded(h, cfg, l, a, k),
        may_answer(h, cfg, l, a) && !too_small(h, cfg, l, a, current_path(h, cfg, l, a)),
        !spent(h, cfg, l, a),
        !ending(h, cfg, l, a),
        !no_path(h, cfg, l, a),
        !lapsed(h, cfg, l, a),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    lemma_probe_debt(h, cfg, l, a, until, k);
    lemma_debt(h, cfg, l, a, until, Duty::Probe(k, ptos(a, k)));
}

/// MM-6: a violation is met by silence.
pub proof fn lemma_silent_violation_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, k: PacketKind)
    requires
        !(end_at(h, cfg, l, a, false) matches Some(t) && t <= time_of(h, a)),
        must_close(h, cfg, l, a),
        !close_in(a, k) && keys_of(h, cfg, l, a, k, 0) is Some && !space_done(h, cfg, l, a, k),
        k is OneRtt ==> hs_complete(h, cfg, l, a),
        !closed_by_them(h, a),
        !spent(h, cfg, l, a),
        may_answer(h, cfg, l, a),
        k is Handshake ==> hs_offered(h, cfg, l, a),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    lemma_close_debt(h, cfg, l, a, until, k);
    lemma_debt(h, cfg, l, a, until, Duty::Close(k));
}

/// MM-6: a packet that opens to a connection error is passed over.
pub proof fn lemma_error_ignored_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, g: nat, p: SpecPlain, c: u64)
    requires
        !over_then(h, cfg, l, b, at),
        refused_read(h, cfg, l, a, at, off, g, p, c) && addressed(h, cfg, l, at, p),
        tries_gen(h, cfg, l, a, at, p.kind, g, p.pn),
        !was_opened(b, p.kind, p.pn),
        !forgotten(a, p.kind, p.pn),
        !ending(h, cfg, l, b),
        !passed_over(h, cfg, l, a, b, at, off, p),
    ensures
        !errors_seen(h, cfg, l, a, b, at),
{
}

/// The rule before MM-175: a packet in error ended the connection though another with its number was opened.
pub open spec fn twins_judged(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int) -> bool {
    forall|off: nat, g: nat, p: SpecPlain, c: u64| #[trigger] refused_read(h, cfg, l, a, at, off, g, p, c) && addressed(h, cfg, l, at, p) && tries_gen(h, cfg, l, a, at, p.kind, g, p.pn) ==> forgotten(a, p.kind, p.pn) || ending(h, cfg, l, b) || passed_over(h, cfg, l, a, b, at, off, p)
}

/// MM-175: one datagram holds a good packet and one in error with the same number. The server opens the first and discards the second (RFC 9000 §12.3).
/// The old rule had it close the connection; the clause does not, if that is the only packet in error.
pub proof fn lemma_twins_judged_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, g: nat, p: SpecPlain, c: u64)
    requires
        refused_read(h, cfg, l, a, at, off, g, p, c) && addressed(h, cfg, l, at, p),
        tries_gen(h, cfg, l, a, at, p.kind, g, p.pn),
        was_opened(b, p.kind, p.pn),
        !forgotten(a, p.kind, p.pn),
        !ending(h, cfg, l, b),
        !passed_over(h, cfg, l, a, b, at, off, p),
        forall|x: nat, n: nat, q: SpecPlain, e: u64| #[trigger] refused_read(h, cfg, l, a, at, x, n, q, e) ==> q == p,
    ensures
        !twins_judged(h, cfg, l, a, b, at),
        errors_seen(h, cfg, l, a, b, at),
{
}

/// MM-7: a connection ID or a challenge has a byte TLS uses, of the first pool of a draw or the second (`z`): of its
/// ServerHello random, or of what it makes its secrets from.
pub proof fn lemma_secret_on_the_wire_rejects(h: Seq<Ev>, at: int, u: Use, x: Seq<u8>, q: int, z: int, o: int)
    requires
        z == 0 || z == crate::io::RAND_POOL,
        (o + x.len() > z + 3 * quic::conn::RAND_LEN && o < z + SPARE_OFF) || (o + x.len() > z + crate::io::OPEN_LEN && o < z
            + crate::io::RAND_POOL),
    ensures
        !drawn_at(h, at, u, x, q, o),
{
}

/// MM-117 (O4): the bytes `h[q]` drew at `o`, no spare ones, are the connection ID of one connection and, once that is gone, of
/// another (RFC 9000 §10.3.2). The place each life gives for its ID did not have to be the ID's own, so any two would do.
pub proof fn lemma_id_reused_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, k: int, m: u64, n: u64, c: Seq<u8>, q: int, o: int)
    requires
        0 <= j < k < ls.len(),
        id_given(h, ls[j], m, c) && id_given(h, ls[k], n, c),
        forall|p: int, r: int| #[trigger] drawn_at(h, h.len() as int, Use::Id, c, p, r) ==> p == q && r == o,
        forall|x: int| !#[trigger] spare_for(x, o),
    ensures
        !accounts(h, cfg, ls),
{
    if accounts(h, cfg, ls) {
        let (x, y) = (ls[j], ls[k]);
        assert(life_ok(h, cfg, x) && life_ok(h, cfg, y));
        assert(rand_apart(x, y));
        assert(id_made_at(h, c, x.ids[m]) && id_made_at(h, c, y.ids[n]));
        assert(x.ids[m] == (q, o) && y.ids[n] == (q, o));
    }
}

/// MM-7b: two connections were given connection IDs made at one place of a draw. (A reset token is the MAC of its ID, so two that
/// are equal come from equal IDs, or the MAC gave two one value.)
pub proof fn lemma_id_twice_rejects(x: Life, y: Life, m: u64, n: u64)
    requires
        x.ids.contains_key(m),
        y.ids.contains_key(n),
        x.ids[m] == y.ids[n],
    ensures
        !rand_apart(x, y),
{
}

/// MM-12: a reset token in our transport parameters, or a NEW_CONNECTION_ID frame, is not the one our static key gives its ID.
pub proof fn lemma_any_reset_token_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, cid: Seq<u8>, x: Seq<u8>)
    requires
        token_given(h, l, cid, x),
        x != quic::stateless::rfc_reset_token(cfg.reset_key, cid),
    ensures
        !life_ok(h, cfg, l),
{
}

/// MM-8: a close tells something in its reason, or names a frame type.
pub proof fn lemma_any_reason_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, app: bool,
    error_code: u64, frame_type: u64, reason: Seq<u8>)
    requires
        frame_type != 0 || reason.len() > 0,
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::ConnectionClose { app, error_code, frame_type, reason }),
{
}

/// MM-8: an ACK's delay is not the one that was.
pub proof fn lemma_any_ack_delay_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, x: SpecAck)
    requires
        k is OneRtt,
        x.delay != ack_delay_field(time_of(h, a), opened_time(h, a, k, x.largest), cfg.params@.ack_delay_exponent),
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::Ack(x)),
{
}

/// MM-8: the window grows by a packet sent while it was not in use.
pub proof fn lemma_unused_window_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64)
    requires
        !window_met(h, cfg, l, a, k, pn),
    ensures
        !act_ok(h, cfg, l, a, Act::Counted { k, pn, grow: true }),
{
}

/// MM-9: a stop the client asked for is not answered with a reset.
pub proof fn lemma_no_reset_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, until: Option<u64>)
    requires
        hs_complete(h, cfg, l, a),
        owes_reset(h, cfg, l, a, id),
        // the client asked for it: it waits for no other output
        stopped_by(frames_in(h, a), id),
        may_go(h, cfg, l, a),
        !spent(h, cfg, l, a),
        !ending(h, cfg, l, a),
        !no_path(h, cfg, l, a),
        !lapsed(h, cfg, l, a),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    crate::critic::debt::lemma_free(h, cfg, l, a);
    lemma_reset_owed(h, cfg, l, a, id, until);
    lemma_debt(h, cfg, l, a, until, Duty::Reset(id));
}

/// Of an act that drops the state, `gone_ok` is what is left to say.
pub(crate) proof fn lemma_gone_act(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int)
    requires
        a.len() > 0,
        !(a.last() is Gone),
        gone_in(h, a, at),
    ensures
        act_ok(h, cfg, l, a, Act::Gone { at }) == gone_ok(h, cfg, l, a),
{
    hide(gone_ok);
}

/// Of a handshake not complete the deadline is the only ground left.
proof fn lemma_early_ground(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        !hs_complete(h, cfg, l, a),
        end_at(h, cfg, l, a, false) is None,
        !spent(h, cfg, l, a),
        idle_at(h, cfg, l, a, false) matches Some(t) ==> time_of(h, a) < t,
        forall|n: int| !#[trigger] shut_unsaid(h, cfg, l, a, n),
    ensures
        gone_ok(h, cfg, l, a) == (hs_deadline(time_of(h, a.take(1))) <= time_of(h, a)),
{
}

/// MM-11, which was too strict: the server may drop a handshake not complete by its deadline.
pub proof fn lemma_early_drop_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int)
    requires
        a.len() > 0,
        !(a.last() is Gone),
        !hs_complete(h, cfg, l, a),
        end_at(h, cfg, l, a, false) is None,
        !spent(h, cfg, l, a),
        idle_at(h, cfg, l, a, false) matches Some(t) ==> time_of(h, a) < t,
        forall|n: int| !#[trigger] shut_unsaid(h, cfg, l, a, n),
        gone_in(h, a, at),
    ensures
        act_ok(h, cfg, l, a, Act::Gone { at }) == (hs_deadline(time_of(h, a.take(1))) <= time_of(h, a)),
{
    lemma_early_ground(h, cfg, l, a);
    lemma_gone_act(h, cfg, l, a, at);
}

/// The last act counted no packet.
proof fn lemma_counted_before(a: Seq<Act>, k: PacketKind, pn: u64)
    requires
        a.len() > 0 && !(a.last() is Counted),
        is_counted(a, k, pn),
    ensures
        is_counted(a.take(a.len() - 1), k, pn),
{
    let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Counted { k: k2, pn: n, .. } && k2 == k && n == pn);
    assert(a.take(a.len() - 1)[i] == a[i]);
}

/// MM-13: persistent congestion is counted again for the same lost packets.
pub proof fn lemma_persist_again_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr)
    requires
        a.len() > 0,
        a.last() == (Act::Persist { to }),
    ensures
        !act_ok(h, cfg, l, a, Act::Persist { to }),
{
    assert(pkts(h, a) == pkts(h, a.drop_last())) by {
        assert(pkts(h, a) =~= pkts(h, a.drop_last()));
    }
    assert(a.take(a.len() - 1) =~= a.drop_last());
    assert forall|i: int, j: int| #[trigger] persistent_loss(h, cfg, l, a, to, i, j) implies !persist_new(h, a, to, i, j) by {
        let xs = pkts(h, a);
        if persist_new(h, a, to, i, j) {
            assert(a[a.len() - 1] == (Act::Persist { to }));
            lemma_counted_before(a, xs[i].k, xs[i].pn);
            lemma_counted_before(a, xs[j].k, xs[j].pn);
        }
    }
    assert(!lasts_anew(h, cfg, l, a, to)) by {
        reveal(lasts_anew);
    }
    crate::critic::clauses::lemma_persist_must(h, cfg, l, a, to);
}

/// MM-5: the server sleeps after the handshake with its SETTINGS neither sent nor in what it will send.
pub proof fn lemma_no_settings_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>)
    requires
        hs_complete(h, cfg, l, a),
        !answered(h, cfg, l, a, 3),
        !ending(h, cfg, l, a),
        !no_path(h, cfg, l, a),
        !lapsed(h, cfg, l, a),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    lemma_control_debt(h, cfg, l, a, until);
    lemma_debt(h, cfg, l, a, until, Duty::Control);
}

/// An ID that was sent under was sent under last somewhere.
proof fn lemma_sent_last(h: Seq<Ev>, a: Seq<Act>, c: Seq<u8>, n: int, y: Addr)
    requires
        0 <= n < a.len(),
        sent_with(h, a[n], c, y),
    ensures
        exists|m: int, z: Addr| 0 <= m < a.len() && #[trigger] sent_with(h, a[m], c, z) && last_with(h, a, m, c),
    decreases a.len() - n,
{
    if !last_with(h, a, n, c) {
        let (m, z) = choose|m: int, z: Addr| n < m < a.len() && #[trigger] sent_with(h, a[m], c, z);
        lemma_sent_last(h, a, c, m, z);
    }
}

/// MM-16: a client that a NAT gave a new address, with one ID of ours before and after and the first of its own, is reached at
/// both: the ID serves for `x`.
pub proof fn lemma_rebound_unreached_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr)
    requires
        !we_retired(h, a, 0),
        validated(h, a, x),
        !given_up(h, cfg, l, a, x),
        !too_small(h, cfg, l, a, x),
        forall|n: int, y: Addr| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], first_scid(a), y) ==> y == x || one_id(h, a, x, y),
    ensures
        !no_path(h, cfg, l, a),
{
    let c = first_scid(a);
    if exists|n: int, y: Addr| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], c, y) {
        let (n, y) = choose|n: int, y: Addr| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], c, y);
        lemma_sent_last(h, a, c, n, y);
        let (m, z) = choose|m: int, z: Addr| 0 <= m < a.len() && #[trigger] sent_with(h, a[m], c, z) && last_with(h, a, m, c);
        assert(z == x || one_id(h, a, x, z));
    }
    assert(counts_for(h, a, c, x));
    assert forall|n: int, y: Addr| 0 <= n < a.len() && #[trigger] sent_with(h, a[n], c, y) && y != x implies same_id(h, a, x, y) by {
        let s = seq![x].push(y);
        assert(id_chain(h, a, s));
    }
    assert(cid_for(h, a, c, x));
}

/// MM-17: one draw is the challenge of two addresses.
pub proof fn lemma_challenge_twice_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, p: SpecOutPacket, i: int, d: Seq<u8>)
    requires
        0 <= i < p.frames.len(),
        p.frames[i] == SpecFrame::PathChallenge(d),
        forall|q: int, o: int| #[trigger] drawn_at(h, at, Use::Challenge, d, q, o) ==> l.chals.contains_key((q, o)) && l.chals[(q, o)]
            != ev_peer(h[at]),
    ensures
        !fresh_ok(h, cfg, l, at, p),
{
}

/// MM-18: stream data follows the RESET_STREAM of its stream.
pub proof fn lemma_data_after_reset_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr,
    id: u64, offset: u64, data: Seq<u8>, fin: bool)
    requires
        reset_by(s, id),
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::Stream { stream_id: id, offset, data, fin }),
{
}

/// MM-19: an ID the client had us retire serves for no address.
pub proof fn lemma_retired_cid_rejects(h: Seq<Ev>, a: Seq<Act>, c: Seq<u8>, x: Addr)
    requires
        c != first_scid(a) || we_retired(h, a, 0),
        forall|i: int| 0 <= i < frames_in(h, a).len() ==> ((#[trigger] frames_in(h, a)[i]).f matches SpecFrame::NewConnectionId { seq, cid, .. }
            ==> cid != c || we_retired(h, a, seq)),
    ensures
        !cid_for(h, a, c, x),
{
}

/// MM-21: a PATH_RESPONSE goes to an address no such challenge came from.
pub proof fn lemma_response_elsewhere_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr,
    x: Seq<u8>)
    requires
        times_at(frames_in(h, a), SpecFrame::PathChallenge(x), to) == 0,
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::PathResponse(x)),
{
}

/// MM-22: a challenge goes out in a small datagram though a full one may go.
pub proof fn lemma_small_challenge_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>,
    i: int, j: int)
    requires
        0 <= i < ps.len(),
        0 <= j < ps[i].frames.len(),
        ps[i].frames[j] is PathChallenge || ps[i].frames[j] is PathResponse,
        ev_data(h[at]).len() < MIN_INITIAL_DATAGRAM,
        validated(h, a, ev_peer(h[at])) || full_fits(h, a, at as nat, ev_peer(h[at])),
    ensures
        !sent_allowed(h, cfg, l, a, at, ps, gens),
{
}

} // verus!

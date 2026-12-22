//! Findings against the connection's relations (docs/areas, mastercheck; the shell's are in `shell::critic`): each
//! lemma turns a step `ConnApi` may take into one RFC 9000 forbids that the same relation accepts. A child of the
//! vocabulary module for the reason `sat` is one: its proofs see the closed bodies. Proofs only.
use vstd::prelude::*;

use super::super::conn_view::*;
use super::*;
use crate::api_spec::conn_step::*;
use crate::datagram::*;
use crate::frame::*;
use crate::payload::{spec_frames_bytes, PacketKind};
use crate::lifecycle::{Lifecycle, Phase};

verus! {

/// `c` with another lifecycle: its phase, its close and its deadline.
pub open spec fn relived(c: SpecConn, lc: Lifecycle) -> SpecConn {
    SpecConn { lc: SpecLifecycle { lc, ..c.lc }, ..c }
}

/// `c` with other 1-RTT packet numbers sent.
pub open spec fn renumbered(c: SpecConn, sent_1: SpecPns) -> SpecConn {
    SpecConn { spaces: SpecSpaces { sent_1, ..c.spaces }, ..c }
}

/// MC-18: `poll_transmit` with nothing to send may close the connection for no reason and tell nobody (RFC 9000 §10:
/// idle timeout, immediate close and stateless reset are the ways a connection ends): `lc` is in no frame.
/// Of an open connection: `conn_close_kept` holds what a closing one recorded.
pub proof fn lemma_poll_closes_silently(old: SpecConn, new: SpecConn, now: u64, lc: Lifecycle)
    requires
        conn_step_poll_transmit(old, new, now, None),
        lc.phase_spec() is Closed,
        old.v_phase_spec() is Open,
    ensures
        conn_step_poll_transmit(old, relived(new, lc), now, None),
        relived(new, lc).v_phase_spec() is Closed,
{
}

/// `n`, which differs from `m` in its lifecycle and its 1-RTT send numbers only, asks the recovery for the same events.
proof fn lemma_same_req(old: SpecConn, m: SpecConn, n: SpecConn, path: PathId)
    requires
        m.spaces.recv_i == n.spaces.recv_i,
        m.spaces.recv_h == n.spaces.recv_h,
        m.spaces.recv_1 == n.spaces.recv_1,
        m.paths == n.paths,
        m.live == n.live,
    ensures
        m.v_rx_rec_req(old, path) == n.v_rx_rec_req(old, path),
{
    let (a, b) = (m.v_rx_rec_req(old, path), n.v_rx_rec_req(old, path));
    assert forall|k: PacketKind| m.v_recv(k) == n.v_recv(k) by {}
    assert(a.recorded =~= b.recorded);
    assert(a.validated =~= b.validated);
}

/// Which packets a datagram's step processed does not read the send numbers.
proof fn lemma_same_took(old: SpecConn, m: SpecConn, n: SpecConn, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        m.v_dgram_took(old, path, ps, took),
        m.spaces.recv_i == n.spaces.recv_i,
        m.spaces.recv_h == n.spaces.recv_h,
        m.spaces.recv_1 == n.spaces.recv_1,
        m.paths == n.paths,
    ensures
        n.v_dgram_took(old, path, ps, took),
{
    reveal(SpecConn::v_dgram_took);
    assert forall|k: PacketKind| m.v_recv(k) == n.v_recv(k) by {}
}

/// MC-19: any datagram may set the next 1-RTT packet number to any value, one already used among them (RFC 9000 §12.3:
/// "A QUIC endpoint MUST NOT reuse a packet number within the same packet number space in one connection"; under RFC
/// 9001 §5.3 that reuses the AEAD nonce): `spaces` is in no frame.
pub proof fn lemma_datagram_rewinds_numbers(
    old: SpecConn,
    new: SpecConn,
    path: PathId,
    len: usize,
    packets: Seq<SpecPlain>,
    error: Option<(u64, SpecPlain)>,
    now: u64,
    rand: Seq<u8>,
    sent_1: SpecPns,
)
    requires
        conn_step_on_datagram(old, new, path, len, packets, error, now, rand),
    ensures
        conn_step_on_datagram(old, renumbered(new, sent_1), path, len, packets, error, now, rand),
        renumbered(new, sent_1).v_sent(PacketKind::OneRtt) == sent_1,
{
    let c2 = renumbered(new, sent_1);
    lemma_same_req(old, new, c2, path);
    reveal(crate::conn::conn_rec_kept);
    if new.v_phase_spec() is Open {
        let took = choose|took: Seq<bool>| took.len() == packets.len() && #[trigger] new.v_dgram_took(old, path, packets, took);
        lemma_same_took(old, new, c2, path, packets, took);
        assert(c2.v_dgram_took(old, path, packets, took));
    }
}

/// MC-20: any datagram with a packet that authenticated may close an open connection, with any code or none.
pub proof fn lemma_datagram_closes(
    old: SpecConn,
    new: SpecConn,
    path: PathId,
    len: usize,
    packets: Seq<SpecPlain>,
    error: Option<(u64, SpecPlain)>,
    now: u64,
    rand: Seq<u8>,
    lc: Lifecycle,
)
    requires
        conn_step_on_datagram(old, new, path, len, packets, error, now, rand),
        packets.len() > 0,
        old.v_phase_spec() is Open,
        !(lc.phase_spec() is Open),
    ensures
        conn_step_on_datagram(old, relived(new, lc), path, len, packets, error, now, rand),
{
    lemma_same_req(old, new, relived(new, lc), path);
    reveal(crate::conn::conn_rec_kept);
}

/// STREAM frame `f` with other bytes: the stream, the offset, the length and the FIN stay.
pub open spec fn retold(f: SpecFrame, x: Seq<u8>) -> SpecFrame {
    match f {
        SpecFrame::Stream { stream_id, offset, data, fin } => SpecFrame::Stream { stream_id, offset, data: x, fin },
        _ => f,
    }
}

/// `f` carries STREAM data as long as `x`.
pub open spec fn tells(f: SpecFrame, x: Seq<u8>) -> bool {
    f matches SpecFrame::Stream { data, .. } && data.len() == x.len()
}

/// Packet `p` with frame `n` retold.
pub open spec fn retold_packet(p: SpecOutPacket, n: int, x: Seq<u8>) -> SpecOutPacket {
    SpecOutPacket { frames: p.frames.update(n, retold(p.frames[n], x)), ..p }
}

/// Datagram `d` with frame `n` of packet `m` retold.
pub open spec fn retold_datagram(d: SpecOutDatagram, m: int, n: int, x: Seq<u8>) -> SpecOutDatagram {
    SpecOutDatagram { packets: d.packets.update(m, retold_packet(d.packets[m], n, x)), ..d }
}

proof fn lemma_retold_bytes(fs: Seq<SpecFrame>, n: int, x: Seq<u8>)
    requires
        0 <= n < fs.len(),
        tells(fs[n], x),
    ensures
        spec_frames_bytes(fs.update(n, retold(fs[n], x))).len() == spec_frames_bytes(fs).len(),
    decreases fs.len(),
{
    let gs = fs.update(n, retold(fs[n], x));
    if n > 0 {
        assert(gs.skip(1) =~= fs.skip(1).update(n - 1, retold(fs[n], x)));
        lemma_retold_bytes(fs.skip(1), n - 1, x);
    } else {
        assert(gs.skip(1) =~= fs.skip(1));
    }
}

/// Two datagrams alike but for STREAM data: packet by packet the same header, frame by frame the same type.
spec fn alike(d: SpecOutDatagram, e: SpecOutDatagram) -> bool {
    &&& e.path == d.path
    &&& e.packets.len() == d.packets.len()
    &&& forall|i: int| 0 <= i < d.packets.len() ==> packet_alike(d.packets[i], #[trigger] e.packets[i])
}

spec fn packet_alike(p: SpecOutPacket, q: SpecOutPacket) -> bool {
    &&& q == (SpecOutPacket { frames: q.frames, ..p })
    &&& q.frames.len() == p.frames.len()
    &&& plaintext_len(q) == plaintext_len(p)
    &&& forall|j: int| 0 <= j < p.frames.len() ==> frame_alike(p.frames[j], #[trigger] q.frames[j])
}

spec fn frame_alike(f: SpecFrame, g: SpecFrame) -> bool {
    f == g || (f is Stream && g is Stream && spec_frame_type(f) == spec_frame_type(g) && (frame_wf(f) ==> frame_wf(g)))
}

proof fn lemma_retold_packets(s: Seq<SpecOutPacket>, m: int, p: SpecOutPacket)
    requires
        0 <= m < s.len(),
        out_packet_len(p) == out_packet_len(s[m]),
        p.kind == s[m].kind,
        p.pn == s[m].pn,
    ensures
        packets_len(s.update(m, p)) == packets_len(s),
        forall|k: PacketKind| #[trigger] packets_pns(s.update(m, p), k) == packets_pns(s, k),
    decreases s.len(),
{
    let t = s.update(m, p);
    if m < s.len() - 1 {
        assert(t.drop_last() =~= s.drop_last().update(m, p));
        lemma_retold_packets(s.drop_last(), m, p);
    } else {
        assert(t.drop_last() =~= s.drop_last());
    }
    assert forall|k: PacketKind| #[trigger] packets_pns(t, k) == packets_pns(s, k) by {
        assert(packets_pns(t.drop_last(), k) == packets_pns(s.drop_last(), k));
    }
}

/// `c` after sending `d` in place of its last datagram, the frames it polled forgotten.
pub open spec fn retelling(c: SpecConn, d: SpecOutDatagram) -> SpecConn {
    SpecConn { out_log: c.out_log.drop_last().push(d), polled: Seq::empty(), ..c }
}

proof fn lemma_alike(d: SpecOutDatagram, m: int, n: int, x: Seq<u8>)
    requires
        0 <= m < d.packets.len(),
        0 <= n < d.packets[m].frames.len(),
        tells(d.packets[m].frames[n], x),
    ensures
        alike(d, retold_datagram(d, m, n, x)),
{
    lemma_retold_bytes(d.packets[m].frames, n, x);
}

/// `v_transmit_ok` does not tell alike datagrams apart.
proof fn lemma_alike_transmit(old: SpecConn, new: SpecConn, c2: SpecConn, d: SpecOutDatagram, e: SpecOutDatagram)
    requires
        v_transmit_ok(old, new, d),
        alike(d, e),
        packets_len(e.packets) == packets_len(d.packets),
        forall|k: PacketKind| #[trigger] packets_pns(e.packets, k) == packets_pns(d.packets, k),
        c2.spaces == new.spaces,
        c2.live == new.live,
    ensures
        v_transmit_ok(old, c2, e),
{
    assert forall|i: int| 0 <= i < e.packets.len() implies out_packet_wf(
        #[trigger] e.packets[i],
        c2.v_sent(e.packets[i].kind).largest_acked_spec(),
    ) && old.v_sent(e.packets[i].kind).next_pn_spec() <= e.packets[i].pn by {
        let (p, q) = (d.packets[i], e.packets[i]);
        assert(packet_alike(p, q));
        assert(out_packet_wf(p, new.v_sent(p.kind).largest_acked_spec()));
        assert forall|j: int| 0 <= j < q.frames.len() implies frame_wf(#[trigger] q.frames[j]) && frame_permitted(
            spec_frame_type(q.frames[j]),
            q.kind,
        ) by {
            assert(frame_alike(p.frames[j], q.frames[j]));
        }
    }
    assert forall|k: PacketKind| #[trigger] pns_ok(packets_pns(e.packets, k), c2.v_sent(k).next_pn_spec()) by {
        assert(pns_ok(packets_pns(d.packets, k), new.v_sent(k).next_pn_spec()));
    }
    assert forall|i: int, j: int| 0 <= i < e.packets.len() && 0 <= j < e.packets[i].frames.len() implies (
    #[trigger] e.packets[i].frames[j] matches SpecFrame::Ack(a) ==> forall|pn: u64| #[trigger]
        ack_contains(a, pn) ==> c2.v_recv(e.packets[i].kind).seen().contains(pn)) by {
        assert(packet_alike(d.packets[i], e.packets[i]));
        assert(frame_alike(d.packets[i].frames[j], e.packets[i].frames[j]));
    }
    assert forall|i: int, j: int| 0 <= i < e.packets.len() && 0 <= j < e.packets[i].frames.len()
        && #[trigger] e.packets[i].frames[j] is HandshakeDone implies c2.v_live(PacketKind::OneRtt) by {
        assert(packet_alike(d.packets[i], e.packets[i]));
        assert(frame_alike(d.packets[i].frames[j], e.packets[i].frames[j]));
    }
}

/// Nor do the clauses on particular frames.
proof fn lemma_alike_frames(old: SpecConn, new: SpecConn, c2: SpecConn, d: SpecOutDatagram, e: SpecOutDatagram)
    requires
        alike(d, e),
        packets_len(e.packets) == packets_len(d.packets),
        c2.paths == new.paths,
        c2.cids == new.cids,
        c2.lc == new.lc,
    ensures
        initial_padded(d) ==> initial_padded(e),
        v_only_close(d) ==> v_only_close(e),
        v_same_dcid(d) ==> v_same_dcid(e),
        v_mtu_failed_frames(d) ==> v_mtu_failed_frames(e),
        new.v_responses_echoed(old, d) ==> c2.v_responses_echoed(old, e),
        old.v_challenges_recorded(d) ==> old.v_challenges_recorded(e),
        path_expanded(d, old.v_budget_at(d.path)) ==> path_expanded(e, old.v_budget_at(e.path)),
        new.v_dcid_unshared(d) ==> c2.v_dcid_unshared(e),
{
    assert forall|i: int, j: int| 0 <= i < e.packets.len() && 0 <= j < e.packets[i].frames.len() implies frame_alike(
        d.packets[i].frames[j],
        #[trigger] e.packets[i].frames[j],
    ) by {
        assert(packet_alike(d.packets[i], e.packets[i]));
    }
}

/// Nor does HANDSHAKE_DONE's clause.
proof fn lemma_alike_done(old: SpecConn, new: SpecConn, c2: SpecConn, d: SpecOutDatagram, e: SpecOutDatagram)
    requires
        alike(d, e),
        c2.hs == new.hs,
        new.v_done_polled(old, d),
    ensures
        c2.v_done_polled(old, e),
{
    reveal(crate::conn::done_in);
    let (ps, qs) = (d.packets, e.packets);
    if crate::conn::done_in(ps) {
        let i = choose|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is OneRtt && crate::conn::has_done(ps[i].frames);
        assert(packet_alike(ps[i], qs[i]));
        lemma_alike_has_done(ps[i], qs[i]);
    }
}

proof fn lemma_alike_has_done(p: SpecOutPacket, q: SpecOutPacket)
    requires
        packet_alike(p, q),
        crate::conn::has_done(p.frames),
    ensures
        crate::conn::has_done(q.frames),
{
    reveal(crate::conn::has_done);
    let (fs, gs) = (p.frames, q.frames);
    let j = choose|j: int| 0 <= j < fs.len() && #[trigger] fs[j] is HandshakeDone;
    assert(frame_alike(fs[j], gs[j]));
    assert(gs[j] is HandshakeDone);
}

/// What `conn_step_poll_transmit` asks of the state after it does not read the log, nor the frames polled.
proof fn lemma_retelling_state(old: SpecConn, new: SpecConn, now: u64, e: SpecOutDatagram, n: nat)
    ensures
        ({
            let c2 = retelling(new, e);
            &&& c2.v_phase_spec() == new.v_phase_spec()
            &&& c2.v_close_sent(old, n) == new.v_close_sent(old, n)
            &&& c2.v_timers_later(now) == new.v_timers_later(now)
            &&& c2.v_now_spec() == new.v_now_spec()
            &&& c2.v_poll_left() == new.v_poll_left()
            &&& c2.v_burst_live() == new.v_burst_live()
            &&& c2.v_crypto_kept(old) == new.v_crypto_kept(old)
            &&& v_drained_kept(c2, old) == v_drained_kept(new, old)
            &&& c2.v_out_log() == new.out_log.drop_last().push(e)
            &&& c2.v_polled() == Seq::<SpecFrame>::empty()
        }),
{
    let c2 = retelling(new, e);
    assert(c2.v_idle_term() == new.v_idle_term());
    assert(c2.v_hs_term() == new.v_hs_term());
    assert(c2.v_pto_spec() == new.v_pto_spec());
    assert forall|k: PacketKind| #[trigger] c2.v_rs_term(k) == new.v_rs_term(k) by {}
    if c2.v_timers_later(now) {
        assert forall|k: PacketKind| later(#[trigger] new.v_rs_term(k), now) || !(new.v_phase_spec() is Open) by {
            assert(c2.v_rs_term(k) == new.v_rs_term(k));
        }
        assert(new.v_timers_later(now));
    }
}

/// The clauses of `conn_step_poll_transmit` that read neither the log nor the frames polled.
#[verifier::opaque]
spec fn poll_rest(old: SpecConn, new: SpecConn) -> bool {
    &&& frame_poll_transmit(old, new)
    &&& conn_peer_step(old, new)
    &&& conn_paths_kept(old, new)
}

/// The clauses of `conn_step_poll_transmit` on the datagram's packets, those `alike` keeps.
#[verifier::opaque]
spec fn poll_sent(old: SpecConn, new: SpecConn, d: SpecOutDatagram) -> bool {
    &&& v_transmit_ok(old, new, d)
    &&& initial_padded(d)
    &&& v_same_dcid(d)
    &&& new.v_responses_echoed(old, d)
    &&& old.v_challenges_recorded(d)
    &&& path_expanded(d, old.v_budget_at(d.path))
    &&& new.v_dcid_unshared(d)
    &&& new.v_done_polled(old, d)
    &&& forall|i: int| 0 <= i < d.packets.len() ==> (#[trigger] d.packets[i]).pn < PN_MAX
}

proof fn lemma_rest_retold(old: SpecConn, new: SpecConn, e: SpecOutDatagram)
    ensures
        poll_rest(old, retelling(new, e)) == poll_rest(old, new),
{
    reveal(poll_rest);
}

/// The clauses of `conn_step_poll_transmit` on the datagram itself, for `lemma_poll_sends_other_bytes`.
#[verifier::spinoff_prover]
proof fn lemma_retold_sent(
    old: SpecConn,
    new: SpecConn,
    d: SpecOutDatagram,
    m: int,
    n: int,
    x: Seq<u8>,
)
    requires
        poll_sent(old, new, d),
        0 <= m < d.packets.len(),
        0 <= n < d.packets[m].frames.len(),
        tells(d.packets[m].frames[n], x),
    ensures
        ({
            let d2 = retold_datagram(d, m, n, x);
            let c2 = retelling(new, d2);
            &&& d2.path == d.path
            &&& out_datagram_len(d2) == out_datagram_len(d)
            &&& poll_sent(old, c2, d2)
            &&& v_only_close(d) ==> v_only_close(d2)
            &&& v_mtu_failed_frames(d) ==> v_mtu_failed_frames(d2)
        }),
{
    reveal(poll_sent);
    let d2 = retold_datagram(d, m, n, x);
    let c2 = retelling(new, d2);
    lemma_alike(d, m, n, x);
    assert(packet_alike(d.packets[m], d2.packets[m])) by {
        reveal(alike);
    }
    lemma_retold_packets(d.packets, m, d2.packets[m]);
    lemma_alike_transmit(old, new, c2, d, d2);
    lemma_alike_frames(old, new, c2, d, d2);
    lemma_alike_done(old, new, c2, d, d2);
    assert forall|i: int| 0 <= i < d2.packets.len() implies (#[trigger] d2.packets[i]).pn < PN_MAX by {
        reveal(alike);
        assert(packet_alike(d.packets[i], d2.packets[i]));
        assert(d.packets[i].pn < PN_MAX);
    }
}

/// The clauses of `conn_step_poll_transmit` on the states before and after, for a datagram sent on `path` by a connection that
/// is not closing.
#[verifier::opaque]
spec fn poll_state(old: SpecConn, new: SpecConn, now: u64, path: PathId) -> bool {
    &&& !(old.v_phase_spec() is Draining || old.v_phase_spec() is Closed)
    &&& !(old.v_phase_spec() is Open && exists|k: PacketKind| #[trigger] old.v_live(k) && old.v_sent(k).next_pn_spec() == PN_MAX)
    &&& now < u64::MAX && old.v_timers_later(now) ==> new.v_timers_later(now)
    &&& new.v_phase_spec() is Open ==> now <= new.v_now_spec()
    &&& new.v_poll_left() < old.v_poll_left()
    &&& old.v_burst_live() ==> new.v_burst_live()
    &&& new.v_crypto_kept(old)
    &&& v_drained_kept(new, old)
    &&& old.paths.paths.has(path)
}

/// What `conn_step_poll_transmit` asks when it sends `d`, in parts whose bodies stay closed.
#[verifier::spinoff_prover]
proof fn lemma_poll_parts(old: SpecConn, new: SpecConn, now: u64, d: SpecOutDatagram)
    requires
        conn_step_poll_transmit(old, new, now, Some(d)),
    ensures
        new.out_log == old.out_log.push(d),
        poll_state(old, new, now, d.path),
        poll_sent(old, new, d),
        poll_rest(old, new),
        old.v_phase_spec() is Closing ==> v_only_close(d),
        old.v_mtu_failed_at(d.path) ==> v_mtu_failed_frames(d),
{
    reveal(poll_state);
    reveal(poll_sent);
    reveal(poll_rest);
}

/// And back, for a connection that is not closing.
#[verifier::spinoff_prover]
proof fn lemma_poll_whole(old: SpecConn, new: SpecConn, now: u64, d: SpecOutDatagram)
    requires
        new.out_log == old.out_log.push(d),
        polled_placed(new.v_polled(), d),
        poll_state(old, new, now, d.path),
        poll_sent(old, new, d),
        poll_rest(old, new),
        !(old.v_phase_spec() is Closing),
        old.v_mtu_failed_at(d.path) ==> v_mtu_failed_frames(d),
    ensures
        conn_step_poll_transmit(old, new, now, Some(d)),
{
    reveal(poll_state);
    reveal(poll_sent);
    reveal(poll_rest);
}

/// A closing connection sends no STREAM frame.
proof fn lemma_not_closing(old: SpecConn, new: SpecConn, d: SpecOutDatagram, m: int, n: int, x: Seq<u8>)
    requires
        old.v_phase_spec() is Closing ==> v_only_close(d),
        0 <= m < d.packets.len(),
        0 <= n < d.packets[m].frames.len(),
        tells(d.packets[m].frames[n], x),
    ensures
        !(old.v_phase_spec() is Closing),
{
}

proof fn lemma_state_retold(old: SpecConn, new: SpecConn, now: u64, e: SpecOutDatagram)
    ensures
        poll_state(old, retelling(new, e), now, e.path) == poll_state(old, new, now, e.path),
{
    lemma_retelling_state(old, new, now, e, 0);
    reveal(poll_state);
}

/// MC-29: the bytes of any STREAM frame sent may be any others of the same length: a client that asked for a page may get
/// anything in its place, and a retransmission may differ from what was sent first (RFC 9000 §2.2: "The data at a given
/// offset MUST NOT change if it is sent multiple times"). `conn_step_poll_transmit` speaks of a frame's kind, place and
/// size, never of STREAM data.
#[verifier::spinoff_prover]
pub proof fn lemma_poll_sends_other_bytes(
    old: SpecConn,
    new: SpecConn,
    now: u64,
    d: SpecOutDatagram,
    m: int,
    n: int,
    x: Seq<u8>,
)
    requires
        conn_step_poll_transmit(old, new, now, Some(d)),
        0 <= m < d.packets.len(),
        0 <= n < d.packets[m].frames.len(),
        tells(d.packets[m].frames[n], x),
    ensures
        ({
            let d2 = retold_datagram(d, m, n, x);
            conn_step_poll_transmit(old, retelling(new, d2), now, Some(d2))
        }),
{
    let d2 = retold_datagram(d, m, n, x);
    let c2 = retelling(new, d2);
    lemma_poll_parts(old, new, now, d);
    lemma_not_closing(old, new, d, m, n, x);
    lemma_retold_sent(old, new, d, m, n, x);
    lemma_rest_retold(old, new, d2);
    lemma_state_retold(old, new, now, d2);
    assert(c2.out_log =~= old.out_log.push(d2));
    assert(polled_placed(c2.v_polled(), d2)) by {
        reveal(polled_placed);
    }
    lemma_poll_whole(old, c2, now, d2);
}

/// The CRYPTO frame of RFC 9001 Appendix A.2 takes 245 bytes, whatever its 241 bytes of data (for the shell's critic).
pub proof fn lemma_a_crypto_len(ch: Seq<u8>)
    requires
        ch.len() == 241,
    ensures
        crate::frame::spec_frame_bytes(SpecFrame::Crypto { offset: 0, data: ch }).len() == 245,
{
    wire::varint::theorem_serialize_matches_rfc(6);
    wire::varint::theorem_serialize_matches_rfc(0);
    wire::varint::theorem_serialize_matches_rfc(241);
}

/// The length of the frame the good run's close is (`critic::alert`).
pub proof fn lemma_a_close_len(c: u64)
    requires
        c <= wire::varint::VARINT_MAX,
    ensures
        4 <= crate::frame::spec_frame_bytes(
            SpecFrame::ConnectionClose { app: false, error_code: c, frame_type: 0, reason: Seq::empty() },
        ).len() <= 18,
{
    wire::varint::theorem_serialize_matches_rfc(crate::codes::FRAME_CONNECTION_CLOSE);
    wire::varint::theorem_serialize_matches_rfc(c);
    wire::varint::theorem_serialize_matches_rfc(0);
}

} // verus!

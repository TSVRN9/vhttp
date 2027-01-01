//! QS-4 (ruling L-H3S-R3): the connection's half of h3's stream-count fact (ruling G1), over `Connection` and over its
//! view `SpecConn`, for the glue (H3-4) to discharge `H3Api::on_stream_data`'s requires without a runtime check.
//!
//! - (a) `lemma_v_peer_open_le_limit`: per peer stream type, the streams open (and the room the peer has under the
//!   MAX_STREAMS we sent) number at most our `initial_max_streams_*`, at most `local_streams_max(b)`, which is h3's
//!   `H3_MAX_PEER_STREAMS` and `H3_MAX_PEER_UNI` (RFC 9000 §4.6; RFC 9114 §6.2).
//! - (b) `conn_peer_step`, the history form: an op appends events to `events`, each stream's receive history grows by
//!   exactly its events among them, and a removed stream's receiving part is terminal, so it left the open set only
//!   after its terminal event (FIN data or Reset, RFC 9000 §3.2) was appended. Every appended receive event names a
//!   stream under the peer limit at the op's start.
//!
//! The glue's pigeonhole, per op, from its start state `s0`, per type b:
//! - a stream h3 starts tracking is in `s0.peer_room(b)` (`push_ok`; its history was empty, so it was not removed);
//! - |`s0.peer_room(b)`| <= `local_streams_max(b)`: `H3_MAX_PEER_STREAMS`, `H3_MAX_PEER_UNI`;
//! - every stream h3 already tracks must also be in `s0.peer_room(b)`, i.e. not transport-removed. For a
//!   unidirectional stream this follows from (b): its removal follows its terminal event, which h3 untracks on. For a
//!   bidirectional (request) stream it does NOT follow from (b) alone: h3 keeps a request until its own send side
//!   closes, after the receive side's terminal event, and the transport may remove the stream once both parts are
//!   terminal. That clause is not h3-visible (a STOP_SENDING can open a stream h3 does not know yet, RCA
//!   h3s-contract-gaps §1). H34-R1 replaces it: a peer stream is removed only after the application released it
//!   (`stream_release`, `conn_release_step`; `conn_peer_inv`: removed ==> released), and no other op releases one.
//!
//! A close moves the streams to `dead` (RFC 9000 §10: the connection's streams end with it): the open set empties with
//! no terminal events, the events already appended stay in `events`, and no event is appended after (`conn_peer_step`'s
//! `None` arms). Ops on `Connection` state `conn_peer_step` once their owners add it (QS-4-report.md, proposals).
use super::*;
#[allow(unused_imports)]
use crate::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_api::{SpecRecord, SpecRecovery};
#[cfg(verus_keep_ghost)]
use crate::sent::RecFrame;
#[cfg(verus_keep_ghost)]
use super::rec_view::v_rec_measure;

verus! {

/// Freshly opened streams (`Streams::new`): no receive history, nothing removed, no sending part ended (QS-4b).
pub open spec fn streams_fresh(s: Streams) -> bool {
    &&& s.wf()
    &&& forall|x: u64| #[trigger] s.rx_spec(x).events.len() == 0 && !s.is_removed(x)
    &&& forall|x: u64| !#[trigger] s.send_ended(x)
    // H34F-R9: nothing released yet (`Streams::new`), so `rel_ok` (released ==> receive side ended) holds of them.
    &&& forall|x: u64| !#[trigger] s.is_released(x)
    // Master clause A: nothing received, nothing written.
    &&& hist_fresh(s)
    // Nothing sent.
    &&& s.marks_spec() == crate::streams::Marks::none()
    &&& tidy(s)
}

/// The frames of a datagram's 1-RTT packets.
pub open spec fn packets_frames(ps: Seq<SpecPlain>) -> ISet<SpecFrame> {
    ISet::new(|f: SpecFrame| exists|i: int, j: int|
        0 <= i < ps.len() && 0 <= j < ps[i].frames.len() && #[trigger] ps[i].frames[j] == f && ps[i].kind is OneRtt)
}

/// Master clause A: what one connection op does to the byte histories an application depends on (streams/hist.rs), while
/// it has streams: it receives only frames of `src`, and writes only `w`. Streams it creates have neither.
pub open spec fn conn_hist_step(old: SpecConn, new: SpecConn, src: ISet<SpecFrame>, w: Option<(u64, Seq<u8>)>) -> bool {
    conn_hist_sent(old, new, src, w, ISet::empty())
}

/// `conn_hist_step` of an op that sends: `out` are the frames the streams gave it (`poll_transmit`'s polled frames).
pub open spec fn conn_hist_sent(old: SpecConn, new: SpecConn, src: ISet<SpecFrame>, w: Option<(u64, Seq<u8>)>, out: ISet<SpecFrame>) -> bool {
    conn_hist_by(old, new, src, w, out, None)
}

/// `conn_hist_sent` of an op that may stop reading stream `stp` (`stream_stop_sending`; no other op stops one).
pub open spec fn conn_hist_by(
    old: SpecConn,
    new: SpecConn,
    src: ISet<SpecFrame>,
    w: Option<(u64, Seq<u8>)>,
    out: ISet<SpecFrame>,
    stp: Option<u64>,
) -> bool {
    match new.streams.streams {
        Some(s1) => match old.streams.streams {
            Some(s0) => hist_core(s0, s1, src, w, out, stp),
            None => hist_fresh(s1),
        },
        None => true,
    }
}

/// E6 (streams/turns.rs): what waits to be read is no further from it, while the connection has streams.
pub open spec fn conn_turn(old: SpecConn, new: SpecConn) -> bool {
    old.streams.streams matches Some(s0) ==> (new.streams.streams matches Some(s1) ==> turn_by(s0, s1))
}

/// `conn_turn` of the call that serves the queue: what waits is nearer.
pub open spec fn conn_turn_served(old: SpecConn, new: SpecConn) -> bool {
    old.streams.streams matches Some(s0) ==> (new.streams.streams matches Some(s1) ==> turn_served(s0, s1))
}

/// The transmit chain's step on the streams' history: the frames `polled` gained from `p0` to `p1` are what they sent.
pub open spec fn polled_sent(s0: Streams, s1: Streams, p0: Seq<SpecFrame>, p1: Seq<SpecFrame>) -> bool {
    &&& p0.len() <= p1.len()
    &&& p1.subrange(0, p0.len() as int) == p0
    &&& hist_sent(s0, s1, ISet::empty(), None, frame_set(p1.skip(p0.len() as int)))
    &&& s0.marks_spec().heard.subset_of(s1.marks_spec().heard)
}

/// `polled` as it was, or with the HANDSHAKE_DONE placed: nothing of the streams'.
pub open spec fn polled_more(p0: Seq<SpecFrame>, p1: Seq<SpecFrame>) -> bool {
    p1 == p0 || p1 == p0.push(SpecFrame::HandshakeDone)
}

proof fn lemma_polled_sent_none(s: Streams, p0: Seq<SpecFrame>, p1: Seq<SpecFrame>)
    requires
        s.wf(),
        polled_more(p0, p1),
    ensures
        polled_sent(s, s, p0, p1),
{
    let t = p1.skip(p0.len() as int);
    assert(p1.subrange(0, p0.len() as int) =~= p0);
    assert forall|f: SpecFrame| #[trigger] frame_set(t).contains(f) implies !(f is Stream) by {
        let i = choose|i: int| 0 <= i < t.len() && t[i] == f;
        assert(t[i] == p1[p0.len() + i]);
    }
    lemma_sent_none(s, frame_set(t));
}

proof fn lemma_polled_sent_trans(s0: Streams, s1: Streams, s2: Streams, p0: Seq<SpecFrame>, p1: Seq<SpecFrame>, p2: Seq<SpecFrame>)
    requires
        polled_sent(s0, s1, p0, p1),
        polled_sent(s1, s2, p1, p2),
    ensures
        polled_sent(s0, s2, p0, p2),
{
    let n = p0.len() as int;
    let (a, b) = (p1.skip(n), p2.skip(p1.len() as int));
    assert forall|i: int| 0 <= i < p1.len() implies p2[i] == p1[i] by {
        assert(p2.subrange(0, p1.len() as int)[i] == p2[i]);
    }
    assert forall|i: int| 0 <= i < p0.len() implies p1[i] == p0[i] by {
        assert(p1.subrange(0, n)[i] == p1[i]);
    }
    assert(p2.subrange(0, n) =~= p0);
    assert(p2.skip(n) =~= a + b);
    lemma_frame_set_add(a, b);
    let e = ISet::<SpecFrame>::empty();
    lemma_sent_trans(s0, s1, s2, e, e, e, None, None, frame_set(a), frame_set(b));
}

/// The bytes a `stream_write` that returned `r` wrote.
pub open spec fn write_of(id: u64, data: Seq<u8>, r: Result<usize, ()>) -> Option<(u64, Seq<u8>)> {
    match r {
        Ok(n) => Some((id, data.take(n as int))),
        Err(_) => None,
    }
}

/// A `stream_write` that wrote bytes or a FIN on stream `id` wrote on one not reset (RFC 9000 §3.1: nothing is
/// sent after the reset).
pub open spec fn write_open(s: Option<Streams>, id: u64, len: nat, fin: bool, r: Result<usize, ()>) -> bool {
    (r matches Ok(n) && (n > 0 || (fin && n == len))) ==> match s {
        Some(s0) => !s0.send_reset(id),
        None => true,
    }
}

/// What `ConnApi::wf` gives of the view's streams (`conn_inv`'s conjunct): `Connection::wf`'s `wf_streams`, which
/// ties the windows to `local_tp`, so the peer stream limits never fall below our advertised `initial_max_streams_*`
/// (QS4-R3) and the STREAM_LIMIT_ERROR `rfc_stream_frame_check` raises at `peer_limit` is never stricter than RFC 9000
/// §4.6 allows.
pub open spec fn conn_peer_inv(v: SpecConn) -> bool {
    v.streams.streams matches Some(s) ==> {
        &&& s.wf()
        &&& s.peer_limit(true) >= v.hs.local_tp@.initial_max_streams_bidi
        &&& s.peer_limit(false) >= v.hs.local_tp@.initial_max_streams_uni
        // H34-R1: a peer stream's credit returned only after the application released it.
        &&& forall|x: u64| #[trigger] s.is_removed(x) ==> s.is_released(x)
        // §4: what we may send starts from the client's transport parameters.
        &&& v.hs.peer_tp matches Some(p) && grants_from(s.grants_spec(), p@)
    }
}

/// The view's open peer streams of type `b` (none once the connection has left Open).
pub open spec fn v_peer_open(v: SpecConn, b: bool) -> Set<u64> {
    match v.streams.streams {
        Some(s) => s.peer_open(b),
        None => Set::empty(),
    }
}

/// The view's room for peer streams of type `b`: open, or still openable under the MAX_STREAMS we sent.
pub open spec fn v_peer_room(v: SpecConn, b: bool) -> Set<u64> {
    match v.streams.streams {
        Some(s) => s.peer_room(b),
        None => Set::empty(),
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.1
//# An endpoint in the closing
//# state sends a packet containing a CONNECTION_CLOSE frame in response
//# to any incoming packet that it attributes to the connection.
/// The first error wins (RFC 9000 §10.2, §11.1): a connection out of Open never returns to it, and keeps the close it
/// recorded, so every CONNECTION_CLOSE it sends (`close_tx_ok`) carries the code it closed with; and one that drains or
/// is over sends none (§10.2.2): it is never Closing again. The closes sent are counted on (`v_closes`).
pub open spec fn conn_close_kept(old: SpecConn, new: SpecConn) -> bool {
    !(old.v_phase_spec() is Open) ==> !(new.v_phase_spec() is Open) && new.v_close_spec() == old.v_close_spec() && old.v_closes() <= new.v_closes() && (
    new.v_phase_spec() is Closing ==> old.v_phase_spec() is Closing)
}

/// The packets processed from `old` to `new` came after the datagrams `old` had sent, and before those that `new` has not.
pub open spec fn rx_between(old: SpecConn, new: SpecConn) -> bool {
    &&& old.rx_log.len() <= new.rx_log.len() && old.out_log.len() <= new.out_log.len()
    &&& forall|j: int| 0 <= j < new.rx_log.len() ==> if j < old.rx_log.len() {
        #[trigger] new.rx_log[j] == old.rx_log[j]
    } else {
        old.out_log.len() <= new.rx_log[j].sent <= new.out_log.len()
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.1
//# An endpoint restarts its idle timer when a packet from its peer is
//# received and processed successfully.
/// While a connection stays open and sends nothing, its idle timer moves only with the packets processed: it runs from when the last
/// of them came. What a send does to it is `conn_sent_counted`'s.
pub open spec fn idle_went(old: SpecConn, new: SpecConn) -> bool {
    new.v_phase_spec() is Open && new.out_log.len() == old.out_log.len() ==> new.lc.idle == if new.rx_log.len() == old.rx_log.len() {
        old.lc.idle
    } else {
        IdleTimer { last: new.rx_log.last().now, eliciting_since_rx: false }
    }
}

/// `idle_went` composes.
pub proof fn lemma_idle_trans(a: SpecConn, b: SpecConn, c: SpecConn)
    requires
        conn_why_kept(a, b),
        conn_why_kept(b, c),
    ensures
        idle_went(a, c),
{
    let n = b.rx_log.len() as int;
    if n > 0 {
        assert(c.rx_log[n - 1] == b.rx_log[n - 1]);
    }
}

/// `conn_close_kept`, and what the connection closed for stands (`rfc_conn::frame_ended`): it processes no packet more, and is judged by
/// the same transport parameters of ours and connection ID of the client's.
pub open spec fn conn_why_kept(old: SpecConn, new: SpecConn) -> bool {
    &&& conn_close_kept(old, new)
    &&& rx_between(old, new)
    &&& idle_went(old, new)
    &&& new.hs.local_tp == old.hs.local_tp && new.hs.ids@.client_scid == old.hs.ids@.client_scid
    &&& new.hs.hs_path == old.hs.hs_path
    &&& !(old.v_phase_spec() is Open) ==> new.rx_log == old.rx_log
    &&& keys_shown(old) ==> keys_shown(new)
    // RFC 9000 §7.4: and it takes no transport parameters of the client's any more
    &&& !(old.v_phase_spec() is Open) ==> new.hs.peer_tp == old.hs.peer_tp
}

/// TLS wrote its Handshake flight, so the Handshake keys have shown (`SpecConn::v_hs_keyed` while the space is in use). It stays
/// so, as the bytes written stay.
pub open spec fn keys_shown(c: SpecConn) -> bool {
    c.tls_out.h.len() > 0
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10
//# An endpoint MAY discard connection state if it does not have a
//# validated path on which it can send packets; see Section 8.2.
/// No path but the active one may be sent on under a connection ID the peer has not retired, and none it issued is
/// unused (§9.5): the connection has nowhere to go when the active path's ID is retired.
pub open spec fn conn_stranded(c: SpecConn) -> bool {
    let e = c.cids.peer_cids.entries();
    let ps = c.paths.paths;
    &&& forall|i: int| 0 <= i < e.len() ==> (#[trigger] e[i]).3
    &&& forall|q: PathId| #[trigger] ps.has(q) && q != ps.active_spec() ==> !(crate::path::usable(ps.path(q)) && (ps.path(q).dcid
        matches Some(d) && crate::cid::peer_has_cid(e, d)))
    &&& conn_two_paths(c)
    &&& c.lc.lc.phase_spec() is Closed ==> crate::api_spec::p10a::all_held(ps, e, c.cids.peer_cids.received_cids())
    &&& c.lc.lc.phase_spec() is Closed ==> crate::api_spec::p10a::records_but(ps, ps.active_spec())
}

/// The connection has two paths at least.
pub open spec fn conn_two_paths(c: SpecConn) -> bool {
    exists|p: PathId, q: PathId| #[trigger] c.paths.paths.has(p) && #[trigger] c.paths.paths.has(q) && p != q
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.3
//# If the packet number for sending
//# reaches 2^62-1, the sender MUST close the connection without sending
//# a CONNECTION_CLOSE frame or any further packets; an endpoint MAY send
//# a Stateless Reset (Section 10.3) in response to further packets that
//# it receives.
/// Live space `k` can number no packet more: its numbers are used up (`pn_end`: 2^62 - 1 for 1-RTT; for Initial and
/// Handshake their one key's AEAD limit, RFC 9001 §6.6), or four bytes no longer tell the next one from those the peer has
/// not acknowledged (§17.1).
pub open spec fn conn_pn_spent(c: SpecConn, k: PacketKind) -> bool {
    let s = c.v_sent(k);
    c.v_tx_live(k) && (s.next_pn_spec() >= pn_end(k) || !crate::pn::pn_len_ok(s.next_pn_spec(), s.largest_acked_spec(), 4))
}

/// A Closed connection stays Closed, and what is left to free of it (`backlog_step`'s measure) never grows, so the pumps
/// that free it are bounded and its slot goes (RFC 9000 §10: an ended connection's state is discarded).
pub open spec fn conn_ended_less(old: SpecConn, new: SpecConn) -> bool {
    &&& shut_went(old.v_phase_spec(), old.lc.lc.deadline_spec(), old.now, old.v_pto_spec(), old.v_closes(), old.lc.lc.choice_spec(), new.v_phase_spec(),
        new.lc.lc.deadline_spec(), new.now, new.v_pto_spec(), new.v_closes(), new.lc.lc.choice_spec())
    &&& old.v_phase_spec() is Closed ==> {
        &&& new.v_phase_spec() is Closed
        &&& new.v_rx_measure() <= old.v_rx_measure()
        &&& new.v_crypto_backlog() <= old.v_crypto_backlog()
        &&& v_rec_measure(new) <= v_rec_measure(old)
        // A retired one stays retired: no stream, CRYPTO byte or undelivered event comes back.
        &&& old.v_closed_retired() ==> new.v_closed_retired()
        // Closed teardown: 1-RTT records moved to the teardown do not come back.
        &&& !crate::conn::rec_view::v_rec_left(old) ==> !crate::conn::rec_view::v_rec_left(new)
    }
}

/// The closing or draining period that this call began ends after the call's own time, and at least three times the PTO after it. A closing
/// connection that it drained ends when it would have.
pub open spec fn conn_shut_now(old: SpecConn, new: SpecConn) -> bool {
    shut_now(old.v_phase_spec(), old.lc.lc.deadline_spec(), new.v_phase_spec(), new.lc.lc.deadline_spec(), new.now, new.v_pto_spec())
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.1
//# An endpoint in the closing
//# state sends a packet containing a CONNECTION_CLOSE frame in response
//# to any incoming packet that it attributes to the connection.
/// A connection that was closing comes to owe its close again by no other call than a datagram's (`conn_frames_judged`). Transitive.
pub open spec fn conn_owed_kept(old: SpecConn, new: SpecConn) -> bool {
    &&& crate::lifecycle::phase_le(old.v_phase_spec(), new.v_phase_spec())
    &&& old.v_phase_spec() is Closing && new.v_phase_spec() is Closing && new.lc.lc.owed_spec() ==> old.lc.lc.owed_spec()
}

/// `conn_owed_kept` of a poll that sends nothing (`none`).
pub open spec fn conn_owed_unsent(old: SpecConn, new: SpecConn, none: bool) -> bool {
    none ==> conn_owed_kept(old, new)
}

/// The ground of a silent end off the timers, for every op but `poll_transmit` and `on_timeout` (`v_timed_out`): a
/// connection it Closed is `conn_stranded`. It composes, as a Closed connection keeps its paths and the peer's IDs.
pub open spec fn conn_rx_ended(old: SpecConn, new: SpecConn) -> bool {
    &&& conn_tail_ended(old, new)
    // §10.2.2: a closing connection hears no packet's CONNECTION_CLOSE; only a reset token still drains it.
    &&& new.v_phase_spec() is Draining ==> old.v_phase_spec() is Draining || old.v_phase_spec() is Open
}

/// `conn_rx_ended` less its last part: what a call that takes a reset token (§10.3.1) keeps too.
pub open spec fn conn_tail_ended(old: SpecConn, new: SpecConn) -> bool {
    &&& conn_ended_less(old, new)
    // §10.2: only `poll_transmit` sends a close.
    &&& new.v_phase_spec() is Open || new.v_phase_spec() is Closing ==> new.v_closes() == old.v_closes()
    &&& new.v_phase_spec() is Closed && (old.v_phase_spec() is Closed ==> conn_stranded(old)) ==> conn_stranded(new)
    // §10.2: the closing and the draining period end by the timers, or when no packet number is left.
    &&& new.v_phase_spec() is Closed ==> old.v_phase_spec() is Closed || old.v_phase_spec() is Open
}

/// The same for `poll_transmit`: a connection it Closed had a live space that can number no packet.
pub open spec fn conn_tx_ended(old: SpecConn, new: SpecConn) -> bool {
    &&& conn_ended_less(old, new)
    &&& new.v_phase_spec() is Closed && !(old.v_phase_spec() is Closed) ==> exists|k: PacketKind| #[trigger] conn_pn_spent(new, k)
    // a closing one is never closed for its numbers: it keeps its closing period (RFC 9000 §10.2)
    &&& new.v_phase_spec() is Closed && !(old.v_phase_spec() is Closed) ==> old.v_phase_spec() is Open
}

/// H34F-R7 (no revival, RFC 9000 §10: a closed connection's streams end with it): the phase never returns to Open,
/// streams that go away leave the phase out of Open (a close), and streams appear only while Open. The phase is the
/// marker, not `dead`: the teardown reaps `dead` to `None` (`drop_dead`, from `backlog_step` and `free_teardown`), so
/// `dead` does not stay `Some` after a close (ruling H34F-R10).
pub open spec fn conn_no_revival(old: SpecConn, new: SpecConn) -> bool {
    &&& new.v_phase_spec() is Open ==> old.v_phase_spec() is Open
    &&& old.streams.streams is Some && new.streams.streams is None ==> !(new.v_phase_spec() is Open)
    &&& old.streams.streams is None && new.streams.streams is Some ==> old.v_phase_spec() is Open
    &&& conn_close_kept(old, new)
}

/// §4.1, §4.6 (T4): `poll_transmit` moves the limits enforced on the peer exactly to what the stream frames it polled
/// advertise, and nothing else received frames are judged by; each stream of ours they open is created.
pub open spec fn conn_credits_sent(old: SpecConn, new: SpecConn) -> bool {
    match (old.streams.streams, new.streams.streams) {
        (Some(s0), Some(s1)) => credits_sent(s0, s1, new.polled) && own_seen_made(new.polled, s1),
        (None, None) => plain_frames(new.polled),
        (Some(_), None) => true,
        (None, Some(_)) => false,
    }
}

/// A poll that sends nothing and leaves the view.
pub proof fn lemma_credits_view_same(z: SpecConn)
    requires
        z.polled.len() == 0,
    ensures
        conn_credits_sent(z, z),
{
    assert(z.polled =~= Seq::<SpecFrame>::empty());
    if let Some(s) = z.streams.streams {
        lemma_tidy_refl(s);
        lemma_credits_sent_none(s, s);
    }
}

/// QS-4's relation for one connection op from `old` to `new` (every op but `poll_stream_events`, whose own relation
/// moves `events` out with the streams unchanged): `events` grows by appending, and the streams take a `peer_step`
/// with what was appended. Streams first created (`on_peer_params`) start fresh with nothing appended; streams closed
/// (moved to `dead`) took a step to some state first; with no streams nothing is appended.
pub open spec fn conn_peer_step(old: SpecConn, new: SpecConn) -> bool {
    let n = ev_pushed(old.streams.events, new.streams.events);
    &&& ev_appended(old.streams.events, new.streams.events)
    &&& conn_no_revival(old, new)
    &&& match old.streams.streams {
        Some(s0) => match new.streams.streams {
            Some(s1) => peer_step(s0, s1, n),
            None => exists|s1: Streams| s1.wf() && #[trigger] peer_step(s0, s1, n),
        },
        None => match new.streams.streams {
            Some(s1) => exists|s: Streams|
                streams_fresh(s) && peer_limits_kept(s, s1) && #[trigger] peer_step(s, s1, n),
            None => n.len() == 0,
        },
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-3.1
//# From any state that is one of "Ready", "Send", or "Data Sent", an
//# application can signal that it wishes to abandon transmission of
//# stream data.  Alternatively, an endpoint might receive a STOP_SENDING
//# frame from its peer.  In either case, the endpoint sends a
//# RESET_STREAM frame, which causes the stream to enter the "Reset Sent"
//# state.
/// Ruling RSF-R1 (`stream_reset`): our reset of stream `id` from Ready, Send or Data Sent leaves a RESET_STREAM pending
/// for it (RFC 9000 §19.4), carrying `code` and the final size, the bytes sent (§4.5). From any other state the part
/// was already reset or finished, and the call changes nothing of it (`conn_peer_step_by`).
pub open spec fn conn_reset_queued(old: SpecConn, new: SpecConn, id: u64, code: u64) -> bool {
    old.streams.streams matches Some(s0) ==> match s0.tx_part(id) {
        Some(p) => p.state() is Ready || p.state() is Send || p.state() is DataSent ==> (new.streams.streams matches Some(
            s1,
        ) && s1.reset_pending(id) == Some((code, p.sent_end_spec()))),
        None => true,
    }
}

/// The reset of stream `id` goes on record with `code`, as our application's (`reset_ours`), unless its sending part had
/// already ended.
pub open spec fn conn_reset_recorded(old: SpecConn, new: SpecConn, id: u64, code: u64) -> bool {
    (old.streams.streams, new.streams.streams) matches (Some(s0), Some(s1)) ==> s1.reset_rec(id) == s0.reset_rec(id)
        || s1.reset_rec(id) == Some((code, true))
}

/// Our stop of stream `id` goes on record with `code`, unless one already was, or its receiving part had ended.
pub open spec fn conn_stop_recorded(old: SpecConn, new: SpecConn, id: u64, code: u64) -> bool {
    (old.streams.streams, new.streams.streams) matches (Some(s0), Some(s1)) ==> s1.rx_spec(id).stop == s0.rx_spec(id).stop
        || s0.rx_spec(id).stop is None && s1.rx_spec(id).stop == Some(code)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-3.5
//# If an application is no longer interested in the data it is
//# receiving on a stream, it can abort reading the stream and specify an
//# application error code.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-3.5
//# STOP_SENDING SHOULD only be sent for a stream that has not been reset
//# by the peer.
/// Ruling RSF-R1 (`stream_stop_sending`): our first stop of peer stream `id` while data may still arrive ("Recv" or
/// "Size Known") leaves a STOP_SENDING pending for it with `code` (RFC 9000 §19.5).
pub open spec fn conn_stop_queued(old: SpecConn, new: SpecConn, id: u64, code: u64) -> bool {
    old.streams.streams matches Some(s0) ==> (s0.rx_live(id) && (s0.rx_spec(id).state is Recv || s0.rx_spec(
        id,
    ).state is SizeKnown) && !s0.rx_spec(id).stopped ==> (new.streams.streams matches Some(s1) && s1.stop_pending(id)
        == Some(code)))
}

/// Ruling RSF-R2 (`stream_stop_sending`): the stop loses no RESET_STREAM pending (RFC 9000 §3.1: only an ACK of it
/// ends the sending part's wait) and no other stream's STOP_SENDING. Own stream `id`'s own is `conn_stop_queued`'s.
pub open spec fn conn_stop_kept(old: SpecConn, new: SpecConn, id: u64) -> bool {
    match old.streams.streams {
        Some(s0) => match new.streams.streams {
            Some(s1) => {
                &&& forall|j: u64| #[trigger] s1.reset_pending(j) == s0.reset_pending(j)
                &&& forall|j: u64| j != id ==> #[trigger] s1.stop_pending(j) == s0.stop_pending(j)
            },
            None => false,
        },
        None => true,
    }
}

/// QS-4b: `conn_peer_step` for an op that may end stream `fin`'s sending part with our FIN, or stream `rst`'s with our
/// reset (`stream_write`, `stream_reset`): its streams take a `peer_step_by`.
pub open spec fn conn_peer_step_by(old: SpecConn, new: SpecConn, fin: Option<u64>, rst: Option<u64>) -> bool {
    let n = ev_pushed(old.streams.events, new.streams.events);
    &&& ev_appended(old.streams.events, new.streams.events)
    &&& conn_no_revival(old, new)
    &&& match old.streams.streams {
        Some(s0) => match new.streams.streams {
            Some(s1) => peer_step_by(s0, s1, n, fin, rst),
            None => exists|s1: Streams| s1.wf() && #[trigger] peer_step_by(s0, s1, n, fin, rst),
        },
        None => match new.streams.streams {
            Some(s1) => exists|s: Streams|
                streams_fresh(s) && peer_limits_kept(s, s1) && #[trigger] peer_step_by(s, s1, n, fin, rst),
            None => n.len() == 0,
        },
    }
}

/// `stream_write`'s FIN: the stream whose FIN it wrote, when it took `fin` with all `len` bytes.
pub open spec fn write_fin(id: u64, len: nat, fin: bool, r: Result<usize, ()>) -> Option<u64> {
    if fin && (r matches Ok(n) && n == len) {
        Some(id)
    } else {
        None
    }
}

/// QS-4b: stream `x`'s sending part ended in the view's streams (our FIN or a reset, `Streams::send_ended`).
pub open spec fn v_send_ended(v: SpecConn, x: u64) -> bool {
    v.streams.streams matches Some(s) && s.send_ended(x)
}

/// The peer limits as in `old` while the streams exist (every op but `poll_transmit`'s MAX_STREAMS commit).
pub open spec fn conn_limits_kept(old: SpecConn, new: SpecConn) -> bool {
    // Not `a matches Some(s0) && b matches Some(s1) ==> ..`: Verus scopes the second `matches` over the `==>`, which
    // makes that a conjunction requiring `old` to have streams (docs/rca/2026-12-07-conn-limits-kept-matches-scope.md).
    match (old.streams.streams, new.streams.streams) {
        (Some(s0), Some(s1)) => peer_limits_kept(s0, s1),
        _ => true,
    }
}

/// What a received frame is judged by stands while the streams exist (`judges_kept`): every op but `on_datagram`, whose
/// frames move it (`conn_frames_judged`), and `poll_transmit`, whose limits sent do (`conn_credits_sent`). Streams it
/// makes judge as if nothing was received or sent (`streams_tied`).
pub open spec fn conn_judges_kept(old: SpecConn, new: SpecConn) -> bool {
    conn_judged(old, new) && streams_told(old.streams.streams, new.streams.streams)
}

/// RFC 9000 §13.3: no more of the streams' frames counts as sent or acknowledged, nor less: every op but `poll_transmit` and the
/// report of a packet lost or acknowledged (`backlog_step`).
pub open spec fn streams_told(o: Option<Streams>, c: Option<Streams>) -> bool {
    match (o, c) {
        (Some(s0), Some(s1)) => crate::streams::told_same(s0, s1) && tidy_kept(s0, s1),
        (None, Some(s)) => s.marks_spec() == crate::streams::Marks::none() && tidy(s),
        _ => true,
    }
}

/// An op's step gives it.
pub proof fn lemma_streams_tidy(o: SpecConn, c: SpecConn)
    requires
        conn_peer_step(o, c),
        conn_limits_kept(o, c),
    ensures
        streams_tidy(o.streams.streams, c.streams.streams),
{
    if let (None, Some(s1)) = (o.streams.streams, c.streams.streams) {
        let n = ev_pushed(o.streams.events, c.streams.events);
        let s = choose|s: Streams| streams_fresh(s) && peer_limits_kept(s, s1) && #[trigger] peer_step(s, s1, n);
        lemma_tidy_on(s, s1);
    }
}

/// RFC 9000 §4.6: no stream that is over stays behind.
pub open spec fn streams_tidy(o: Option<Streams>, c: Option<Streams>) -> bool {
    match (o, c) {
        (Some(s0), Some(s1)) => tidy_kept(s0, s1),
        (None, Some(s)) => tidy(s),
        _ => true,
    }
}

/// `conn_judges_kept` but for what was told.
pub open spec fn conn_judged(old: SpecConn, new: SpecConn) -> bool {
    match (old.streams.streams, new.streams.streams) {
        (Some(s0), Some(s1)) => judges_kept(s0, s1),
        (None, Some(s)) => crate::rfc_close::streams_tied(new.hs.local_tp@, Seq::empty(), Seq::empty(), s),
        _ => true,
    }
}

/// H34-R1's relation for `stream_release`: no streams stay none, else a `release_step` (the events and every other
/// field are the frame's).
pub open spec fn conn_release_step(old: SpecConn, new: SpecConn, id: u64) -> bool {
    match (old.streams.streams, new.streams.streams) {
        (None, None) => true,
        (Some(s0), Some(s1)) => release_step(s0, s1, id),
        _ => false,
    }
}

/// H34F-R15's relation for `poll_stream_events`: no streams stay none, else the streams take a `poll_steps` over the
/// events handed over (each taken event returns its bytes' credit and lets its stream deliver again).
pub open spec fn conn_poll_step(old: SpecConn, new: SpecConn) -> bool {
    match (old.streams.streams, new.streams.streams) {
        (None, None) => true,
        (Some(s0), Some(s1)) => poll_steps(s0, s1, event_views(old.streams.events)),
        _ => false,
    }
}

/// What a received connection ID frame is judged by stands: the NEW_CONNECTION_IDs sent, our handshake connection ID,
/// and what the client gave and told us to retire (not which of its IDs we use).
pub open spec fn conn_ids_kept(old: SpecConn, new: SpecConn) -> bool {
    &&& new.cids.local_cids.sent_spec() == old.cids.local_cids.sent_spec()
    &&& new.cids.issued_g.len() > 0 && new.cids.issued_g[0] == old.cids.issued_g[0]
    &&& crate::cid::ids_stay(old.cids.local_cids, new.cids.local_cids)
    &&& peer_ids_held(old.cids.peer_cids, new.cids.peer_cids)
    &&& crate::api_spec::conn_marks::local_marks(old.cids.local_cids, new.cids.local_cids)
}

/// The same of a step that reports a packet acknowledged or lost (`ids_report` says which).
pub open spec fn conn_ids_left(old: SpecConn, new: SpecConn) -> bool {
    &&& new.cids.local_cids.sent_spec() == old.cids.local_cids.sent_spec()
    &&& new.cids.issued_g.len() > 0 && new.cids.issued_g[0] == old.cids.issued_g[0]
    &&& crate::cid::ids_stay(old.cids.local_cids, new.cids.local_cids)
    &&& peer_ids_left(old.cids.peer_cids, new.cids.peer_cids)
    &&& rets_kept(old.cids.peer_cids, new.cids.peer_cids)
}

/// Both records of connection IDs are well formed, and `issued_g` is ours; and the records of packet numbers refuse what they say
/// (`recs_plain`).
pub open spec fn conn_cids_ok(v: SpecConn) -> bool {
    &&& v.cids.local_cids.wf()
    &&& v.cids.peer_cids.wf()
    &&& v.cids.local_cids.issued() == v.cids.issued_g
    &&& v.cids.issued_g.len() > 0
    &&& crate::api_spec::refusals::recs_plain(v)
}

/// `poll_transmit`'s: the NEW_CONNECTION_IDs sent grow by the datagram's, and of the RETIRE_CONNECTION_IDs owed none leaves but in it.
pub open spec fn conn_ids_sent(old: SpecConn, new: SpecConn, r: Option<SpecOutDatagram>) -> bool {
    &&& new.cids.local_cids.sent_spec() == old.cids.local_cids.sent_spec() + match r {
        Some(d) => ids_of(sent_frames(d.packets)),
        None => Seq::empty(),
    }
    // Each of an ID in use (`cid::lemma_stale_none`).
    &&& crate::cid::ids_stale(new.cids.local_cids.sent_spec(), new.cids.local_cids.active_spec())
        == crate::cid::ids_stale(old.cids.local_cids.sent_spec(), old.cids.local_cids.active_spec())
    &&& new.cids.local_cids.active_spec() == old.cids.local_cids.active_spec()
    &&& new.cids.issued_g == old.cids.issued_g
    &&& crate::cid::ids_stay(old.cids.local_cids, new.cids.local_cids)
    &&& peer_ids_left(old.cids.peer_cids, new.cids.peer_cids)
    // A retirement counts as acknowledged only by a record acknowledged that carried it.
    &&& rets_acked(old.rs, old.cids.peer_cids, new.cids.peer_cids)
    &&& new.lc.lc.phase_spec() is Open ==> rets_sent(old.cids.peer_cids, new.cids.peer_cids, r)
}

/// We owe the client a RETIRE_CONNECTION_ID for `s`, one of `p`, or it is among the frames `f` (RFC 9000 §19.15).
pub open spec fn retire_due(p: Seq<u64>, f: Seq<SpecFrame>, s: u64) -> bool {
    p.contains(s) || f.contains(SpecFrame::RetireConnectionId(s))
}

/// Those owed went from `p0` to `p1` and the frames from `f0` to `f1`: one owed is owed still, or in a frame.
#[verifier::opaque]
pub open spec fn rets_out(p0: Seq<u64>, f0: Seq<SpecFrame>, p1: Seq<u64>, f1: Seq<SpecFrame>) -> bool {
    forall|s: u64| #[trigger] retire_due(p0, f0, s) ==> retire_due(p1, f1, s)
}

/// `rets_out` of a poll that returns `r`.
pub open spec fn rets_sent(o: PeerCids, c: PeerCids, r: Option<SpecOutDatagram>) -> bool {
    rets_out(o.retire_pending_spec(), Seq::empty(), c.retire_pending_spec(), match r {
        Some(d) => sent_frames(d.packets),
        None => Seq::empty(),
    })
}

/// Each RETIRE_CONNECTION_ID owed for an ID the client told us to retire is owed still.
pub open spec fn rets_kept(o: PeerCids, c: PeerCids) -> bool {
    forall|s: u64| #[trigger] o.retire_pending_spec().contains(s) ==> c.retire_pending_spec().contains(s)
}

/// The frames `fs` of a record hold a RETIRE_CONNECTION_ID for `s`.
pub open spec fn rec_retires(fs: Seq<RecFrame>, s: u64) -> bool {
    exists|i: int| 0 <= i < fs.len() && #[trigger] fs[i] == RecFrame::RetireConnectionId(s)
}

/// They hold our NEW_CONNECTION_ID numbered `s`.
pub open spec fn rec_gives(fs: Seq<RecFrame>, s: u64) -> bool {
    exists|i: int| 0 <= i < fs.len() && #[trigger] fs[i] == (RecFrame::NewConnectionId { seq: s })
}

/// Recovery `v` holds a record acknowledged and not yet reported that carried the RETIRE_CONNECTION_ID for `s`.
#[verifier::opaque]
pub open spec fn acked_ret(v: Option<SpecRecovery>, s: u64) -> bool {
    v matches Some(v) && exists|i: int, j: int|
        0 <= i < v.backlog.len() && !v.backlog[i].lost && v.backlog[i].next <= j < v.backlog[i].records.len()
            && rec_retires((#[trigger] v.backlog[i].records[j]).frames, s)
}

/// Of the client's connection IDs, none's retirement counts as acknowledged since `o` but by such a record.
#[verifier::opaque]
pub open spec fn rets_acked(v: Option<SpecRecovery>, o: PeerCids, c: PeerCids) -> bool {
    forall|s: u64| #[trigger] c.acked().contains(s) ==> o.acked().contains(s) || acked_ret(v, s)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
//# *  New connection IDs are sent in NEW_CONNECTION_ID frames and
//# retransmitted if the packet containing them is lost.
//# Retransmissions of this frame carry the same sequence number value.
//# Likewise, retired connection IDs are sent in RETIRE_CONNECTION_ID
//# frames and retransmitted if the packet containing them is lost.
/// What the recovery's report of record `r` (lost or acknowledged; none) does to both sides' connection IDs: lost, each
/// retirement it carried that waits for its acknowledgment is owed again, and each of our IDs it carried that is in use;
/// and no retirement counts as acknowledged but one an acknowledged record carried.
#[verifier::opaque]
pub open spec fn ids_report(p: PeerCids, l: LocalCids, r: Option<(bool, SpecRecord)>, p2: PeerCids, l2: LocalCids) -> bool {
    &&& forall|s: u64| #[trigger] p2.retire_unacked_spec().contains(s) ==> p.retire_unacked_spec().contains(s)
        && !(r matches Some((_, rec)) && rec_retires(rec.frames, s))
    // no ID of ours leaves the queue by a report
    &&& crate::api_spec::conn_marks::local_marks(l, l2)
    &&& match r {
        Some((true, rec)) => {
            &&& p2.acked() == p.acked()
            &&& forall|s: u64| #[trigger] rec_retires(rec.frames, s) && p.retire_unacked_spec().contains(s) ==> p2.retire_pending_spec().contains(s)
            &&& forall|s: u64| #[trigger] rec_gives(rec.frames, s) && s != 0 && crate::cid::local_has_seq(l.active_spec(), s) ==> l2.pending_spec().contains(s)
        },
        Some((false, rec)) => forall|s: u64| #[trigger] p2.acked().contains(s) ==> p.acked().contains(s) || rec_retires(rec.frames, s),
        None => p2.acked() == p.acked(),
    }
}

/// A lost record's frame `f` handled: `ids_report`'s part of it, and what the next one needs.
#[verifier::opaque]
pub open spec fn ids_lost_one(p: PeerCids, l: LocalCids, f: RecFrame, p2: PeerCids, l2: LocalCids) -> bool {
    &&& forall|s: u64| #[trigger] p2.retire_unacked_spec().contains(s) ==> p.retire_unacked_spec().contains(s)
        && f != RecFrame::RetireConnectionId(s)
    &&& p2.acked() == p.acked()
    &&& l2.active_spec() == l.active_spec()
    &&& forall|s: u64| #[trigger] p.retire_pending_spec().contains(s) ==> p2.retire_pending_spec().contains(s)
    &&& forall|s: u64| #[trigger] l.pending_spec().contains(s) ==> l2.pending_spec().contains(s)
    &&& forall|s: u64| #[trigger] p.retire_unacked_spec().contains(s) ==> p2.retire_queued(s)
    &&& f matches RecFrame::RetireConnectionId(s) ==> p.retire_unacked_spec().contains(s) ==> p2.retire_pending_spec().contains(s)
    &&& f matches RecFrame::NewConnectionId { seq } ==> seq != 0 && crate::cid::local_has_seq(l.active_spec(), seq) ==> l2.pending_spec().contains(seq)
}

/// The first `j` frames of a lost record handled.
#[verifier::opaque]
pub(super) open(super) spec fn ids_lost_to(p: PeerCids, l: LocalCids, fs: Seq<RecFrame>, j: int, p2: PeerCids, l2: LocalCids) -> bool {
    &&& forall|s: u64| #[trigger] p2.retire_unacked_spec().contains(s) ==> p.retire_unacked_spec().contains(s)
        && !(exists|i: int| 0 <= i < j && #[trigger] fs[i] == RecFrame::RetireConnectionId(s))
    &&& p2.acked() == p.acked()
    &&& l2.active_spec() == l.active_spec()
    &&& forall|s: u64| #[trigger] l.pending_spec().contains(s) ==> l2.pending_spec().contains(s)
    &&& forall|s: u64| #[trigger] p.retire_pending_spec().contains(s) ==> p2.retire_pending_spec().contains(s)
    &&& forall|s: u64| #[trigger] p.retire_unacked_spec().contains(s) ==> p2.retire_queued(s)
    &&& forall|i: int, s: u64| 0 <= i < j && #[trigger] fs[i] == RecFrame::RetireConnectionId(s) && #[trigger] p.retire_unacked_spec().contains(s)
        ==> p2.retire_pending_spec().contains(s)
    &&& forall|i: int| 0 <= i < j ==> ((#[trigger] fs[i]) matches RecFrame::NewConnectionId { seq } ==> seq != 0 && crate::cid::local_has_seq(l.active_spec(), seq)
        ==> l2.pending_spec().contains(seq))
}

/// The first `j` frames of an acknowledged record handled.
#[verifier::opaque]
pub(super) open(super) spec fn ids_acked_to(p: PeerCids, fs: Seq<RecFrame>, j: int, p2: PeerCids) -> bool {
    &&& forall|s: u64| #[trigger] p2.retire_unacked_spec().contains(s) ==> p.retire_unacked_spec().contains(s)
        && !(exists|i: int| 0 <= i < j && #[trigger] fs[i] == RecFrame::RetireConnectionId(s))
    &&& forall|s: u64| #[trigger] p2.acked().contains(s) ==> p.acked().contains(s) || exists|i: int| 0 <= i < j && #[trigger] fs[i] == RecFrame::RetireConnectionId(s)
}

/// An acknowledged record's frame `f` handled.
#[verifier::opaque]
pub open spec fn ids_acked_one(p: PeerCids, f: RecFrame, p2: PeerCids) -> bool {
    &&& forall|s: u64| #[trigger] p2.retire_unacked_spec().contains(s) ==> p.retire_unacked_spec().contains(s)
        && f != RecFrame::RetireConnectionId(s)
    &&& forall|s: u64| #[trigger] p2.acked().contains(s) ==> p.acked().contains(s) || f == RecFrame::RetireConnectionId(s)
}

/// No frame handled yet.
pub(super) proof fn lemma_reported_none(p: PeerCids, l: LocalCids, fs: Seq<RecFrame>)
    ensures
        ids_lost_to(p, l, fs, 0, p, l),
        ids_acked_to(p, fs, 0, p),
{
    reveal(ids_lost_to);
    reveal(ids_acked_to);
}

/// One more frame of a lost record.
pub(super) proof fn lemma_ids_lost_step(p: PeerCids, l: LocalCids, fs: Seq<RecFrame>, j: int, p1: PeerCids, l1: LocalCids, p2: PeerCids, l2: LocalCids)
    requires
        0 <= j < fs.len(),
        ids_lost_to(p, l, fs, j, p1, l1),
        ids_lost_one(p1, l1, fs[j], p2, l2),
    ensures
        ids_lost_to(p, l, fs, j + 1, p2, l2),
{
    reveal(ids_lost_to);
    reveal(ids_lost_one);
    assert forall|s: u64| #[trigger] p2.retire_unacked_spec().contains(s) implies p.retire_unacked_spec().contains(s)
        && !(exists|i: int| 0 <= i < j + 1 && #[trigger] fs[i] == RecFrame::RetireConnectionId(s)) by {
        assert(p1.retire_unacked_spec().contains(s) && fs[j] != RecFrame::RetireConnectionId(s));
    }
    assert forall|s: u64| #[trigger] p.retire_unacked_spec().contains(s) implies p2.retire_queued(s) by {
        assert(p1.retire_queued(s));
    }
    assert forall|i: int, s: u64| 0 <= i < j + 1 && #[trigger] fs[i] == RecFrame::RetireConnectionId(s) && #[trigger] p.retire_unacked_spec().contains(s)
        implies p2.retire_pending_spec().contains(s) by {
        assert(p1.retire_queued(s));
        if i < j {
            assert(p1.retire_pending_spec().contains(s));
        }
    }
}

/// One more of an acknowledged one.
pub(super) proof fn lemma_ids_acked_step(p: PeerCids, fs: Seq<RecFrame>, j: int, p1: PeerCids, p2: PeerCids)
    requires
        0 <= j < fs.len(),
        ids_acked_to(p, fs, j, p1),
        ids_acked_one(p1, fs[j], p2),
    ensures
        ids_acked_to(p, fs, j + 1, p2),
{
    reveal(ids_acked_to);
    reveal(ids_acked_one);
    assert forall|s: u64| #[trigger] p2.retire_unacked_spec().contains(s) implies p.retire_unacked_spec().contains(s)
        && !(exists|i: int| 0 <= i < j + 1 && #[trigger] fs[i] == RecFrame::RetireConnectionId(s)) by {
        assert(p1.retire_unacked_spec().contains(s) && fs[j] != RecFrame::RetireConnectionId(s));
    }
    assert forall|s: u64| #[trigger] p2.acked().contains(s) && !p.acked().contains(s) implies exists|i: int|
        0 <= i < j + 1 && #[trigger] fs[i] == RecFrame::RetireConnectionId(s) by {
        if p1.acked().contains(s) {
            let i = choose|i: int| 0 <= i < j && #[trigger] fs[i] == RecFrame::RetireConnectionId(s);
            assert(fs[i] == RecFrame::RetireConnectionId(s));
        } else {
            assert(fs[j] == RecFrame::RetireConnectionId(s));
        }
    }
}

/// The whole record handled is its report.
pub(super) proof fn lemma_ids_report(p: PeerCids, l: LocalCids, r: Option<(bool, SpecRecord)>, p2: PeerCids, l2: LocalCids)
    requires
        !(r matches Some((true, _))) ==> crate::api_spec::conn_marks::local_marks(l, l2),
        r is None ==> p2.acked() == p.acked() && forall|s: u64| #[trigger] p2.retire_unacked_spec().contains(s) ==> p.retire_unacked_spec().contains(s),
        r matches Some((lost, rec)) ==> if lost {
            ids_lost_to(p, l, rec.frames, rec.frames.len() as int, p2, l2)
        } else {
            ids_acked_to(p, rec.frames, rec.frames.len() as int, p2)
        },
    ensures
        ids_report(p, l, r, p2, l2),
{
    reveal(ids_report);
    reveal(ids_lost_to);
    reveal(ids_acked_to);
    if let Some((lost, rec)) = r {
        let fs = rec.frames;
        if lost {
            assert forall|s: u64| #[trigger] rec_retires(fs, s) && p.retire_unacked_spec().contains(s) implies p2.retire_pending_spec().contains(s) by {
                let i = choose|i: int| 0 <= i < fs.len() && #[trigger] fs[i] == RecFrame::RetireConnectionId(s);
                assert(fs[i] == RecFrame::RetireConnectionId(s));
            }
            assert forall|s: u64| #[trigger] rec_gives(fs, s) && s != 0 && crate::cid::local_has_seq(l.active_spec(), s) implies l2.pending_spec().contains(s) by {
                let i = choose|i: int| 0 <= i < fs.len() && #[trigger] fs[i] == (RecFrame::NewConnectionId { seq: s });
                assert(fs[i] == (RecFrame::NewConnectionId { seq: s }));
            }
        } else {
            assert forall|s: u64| #[trigger] p2.acked().contains(s) && !p.acked().contains(s) implies rec_retires(fs, s) by {
                let i = choose|i: int| 0 <= i < fs.len() && #[trigger] fs[i] == RecFrame::RetireConnectionId(s);
                assert(fs[i] == RecFrame::RetireConnectionId(s));
            }
        }
    }
}

/// Record `j` of batch `i` is an `acked_ret`.
pub(super) proof fn lemma_acked_ret_at(v: SpecRecovery, i: int, j: int, s: u64)
    requires
        0 <= i < v.backlog.len(),
        !v.backlog[i].lost,
        v.backlog[i].next <= j < v.backlog[i].records.len(),
        rec_retires(v.backlog[i].records[j].frames, s),
    ensures
        acked_ret(Some(v), s),
{
    reveal(acked_ret);
    let w = Some(v);
    assert(w->Some_0.backlog[i].records[j] == v.backlog[i].records[j]);
}

/// The batch and record of an `acked_ret`.
pub(super) proof fn lemma_acked_ret_where(v: SpecRecovery, s: u64) -> (r: (int, int))
    requires
        acked_ret(Some(v), s),
    ensures
        0 <= r.0 < v.backlog.len(),
        !v.backlog[r.0].lost,
        v.backlog[r.0].next <= r.1 < v.backlog[r.0].records.len(),
        rec_retires(v.backlog[r.0].records[r.1].frames, s),
{
    reveal(acked_ret);
    choose|i: int, j: int|
        0 <= i < v.backlog.len() && !v.backlog[i].lost && v.backlog[i].next <= j < v.backlog[i].records.len()
            && rec_retires((#[trigger] v.backlog[i].records[j]).frames, s)
}

/// `rets_acked` over two steps, the second out of a recovery that holds no more acknowledged ones.
pub(super) proof fn lemma_rets_acked_trans(v: Option<SpecRecovery>, w: Option<SpecRecovery>, a: PeerCids, b: PeerCids, c: PeerCids)
    requires
        rets_acked(v, a, b),
        rets_acked(w, b, c),
        forall|s: u64| #[trigger] acked_ret(w, s) ==> acked_ret(v, s),
    ensures
        rets_acked(v, a, c),
{
    reveal(rets_acked);
}

/// No retirement acknowledged.
pub(super) proof fn lemma_rets_acked_same(v: Option<SpecRecovery>, a: PeerCids, b: PeerCids)
    requires
        b.acked() == a.acked(),
    ensures
        rets_acked(v, a, b),
{
    reveal(rets_acked);
}

/// A step that leaves the connection IDs alone: sent `r`, or told of a record that carried nothing.
pub proof fn lemma_ids_idle(v: Option<SpecRecovery>, p: PeerCids, l: LocalCids, r: Option<SpecOutDatagram>)
    ensures
        rets_acked(v, p, p),
        rets_sent(p, p, r),
        forall|q: Option<(bool, SpecRecord)>| (q matches Some((_, rec)) ==> rec.frames.len() == 0) ==> #[trigger] ids_report(p, l, q, p, l),
{
    reveal(rets_acked);
    reveal(rets_out);
    reveal(ids_report);
    let f = match r {
        Some(d) => sent_frames(d.packets),
        None => Seq::empty(),
    };
    assert forall|s: u64| #[trigger] retire_due(p.retire_pending_spec(), Seq::empty(), s) implies retire_due(p.retire_pending_spec(), f, s) by {}
}

/// Critic: a lost RETIRE_CONNECTION_ID that is not owed again.
proof fn lemma_ret_dropped_rejects(p: PeerCids, l: LocalCids, rec: SpecRecord, s: u64, p2: PeerCids, l2: LocalCids)
    requires
        rec_retires(rec.frames, s),
        p.retire_unacked_spec().contains(s),
        !p2.retire_pending_spec().contains(s),
    ensures
        !ids_report(p, l, Some((true, rec)), p2, l2),
{
    reveal(ids_report);
    let r = Some((true, rec));
    assert(r->Some_0.1.frames == rec.frames);
    if ids_report(p, l, r, p2, l2) {
        assert(rec_retires(rec.frames, s));
    }
}

/// Critic: a lost NEW_CONNECTION_ID of an ID in use that is not owed again.
proof fn lemma_new_id_dropped_rejects(p: PeerCids, l: LocalCids, rec: SpecRecord, s: u64, p2: PeerCids, l2: LocalCids)
    requires
        rec_gives(rec.frames, s),
        s != 0,
        crate::cid::local_has_seq(l.active_spec(), s),
        !l2.pending_spec().contains(s),
    ensures
        !ids_report(p, l, Some((true, rec)), p2, l2),
{
    reveal(ids_report);
    let r = Some((true, rec));
    assert(r->Some_0.1.frames == rec.frames);
    if ids_report(p, l, r, p2, l2) {
        assert(rec_gives(rec.frames, s));
    }
}

/// Critic: a retirement that counts as acknowledged with no acknowledged record.
proof fn lemma_ret_unproved_rejects(v: SpecRecovery, p: PeerCids, s: u64, p2: PeerCids)
    requires
        v.backlog.len() == 0,
        p2.acked().contains(s),
        !p.acked().contains(s),
    ensures
        !rets_acked(Some(v), p, p2),
{
    reveal(rets_acked);
    if acked_ret(Some(v), s) {
        let w = lemma_acked_ret_where(v, s);
    }
}

/// `peer_ids_same` of a step that sends nothing.
pub open spec fn peer_ids_held(o: PeerCids, c: PeerCids) -> bool {
    // and none new waits for its acknowledgment (a send may add one: `dues_out`)
    peer_ids_same(o, c) && rets_kept(o, c) && c.retire_unacked_spec() == o.retire_unacked_spec()
}

/// What the client gave and told us to retire is as it was, and no retirement was acknowledged.
pub open spec fn peer_ids_same(o: PeerCids, c: PeerCids) -> bool {
    peer_ids_left(o, c) && c.acked() == o.acked()
}

/// What the client gave and told us to retire is as it was, and what was sent with is marked still.
pub open spec fn peer_ids_left(o: PeerCids, c: PeerCids) -> bool {
    &&& c.zero_len_spec() == o.zero_len_spec()
    &&& c.largest_rpt_spec() == o.largest_rpt_spec()
    &&& c.received_cids() == o.received_cids()
    // None retired with its path (`evict_cid`).
    &&& forall|s: u64| s >= c.largest_rpt_spec() ==> #[trigger] c.evicted(s) == o.evicted(s)
    // One sent with stays marked so (RFC 9000 §10.3.1).
    &&& forall|s: u64| crate::cid_went::went(o.entries(), s) ==> #[trigger] crate::cid_went::went(c.entries(), s)
    &&& forall|s: u64, p: u64| #![trigger crate::cid_went::went_on(c.entries(), s, p)] crate::cid_went::went_on(o.entries(), s, p) ==> crate::cid_went::went_on(c.entries(), s, p)
}

/// The events polled: no frame is judged otherwise.
pub proof fn lemma_poll_judges(old: SpecConn, new: SpecConn)
    requires
        conn_poll_step(old, new),
    ensures
        conn_judges_kept(old, new),
{
}

/// Of one type: what `lemma_v_peer_open_le_limit` says of both.
proof fn lemma_v_peer_open_at(v: SpecConn, b: bool)
    requires
        conn_peer_inv(v),
    ensures
        v_peer_room(v, b).len() <= local_streams_max(b),
        v_peer_open(v, b).subset_of(v_peer_room(v, b)),
        v_peer_open(v, b).len() <= v_peer_room(v, b).len(),
{
    if let Some(s) = v.streams.streams {
        s.lemma_peer_room();
        assert(s.peer_room(b).len() <= s.init_max_streams(b));
    } else {
        assert(v_peer_open(v, b) =~= Set::<u64>::empty());
        assert(v_peer_room(v, b) =~= Set::<u64>::empty());
    }
}

/// (a) over the view: per type, open <= room <= our `initial_max_streams_*` <= `local_streams_max(b)`:
/// `H3_MAX_PEER_STREAMS`, `H3_MAX_PEER_UNI` (RFC 9000 §4.6, RFC 9114 §6.2).
pub proof fn lemma_v_peer_open_le_limit(v: SpecConn)
    requires
        conn_peer_inv(v),
    ensures
        forall|b: bool|
            {
                &&& #[trigger] v_peer_room(v, b).len() <= local_streams_max(b)
                &&& v_peer_open(v, b).subset_of(v_peer_room(v, b))
                &&& v_peer_open(v, b).len() <= v_peer_room(v, b).len()
            },
        MAX_LOCAL_STREAMS == h3::limits::H3_MAX_PEER_STREAMS,
        MAX_LOCAL_UNI == h3::limits::H3_MAX_PEER_UNI,
{
    crate::h3_server_compose::lemma_h3_peer_streams();
    lemma_v_peer_open_at(v, true);
    lemma_v_peer_open_at(v, false);
}

/// Two ops in a row are one. The peer limits are kept across the first while it has streams, and across the
/// second when the first created them; streams the first creates are not closed by the second (the `None` to `None`
/// arm appends nothing, and the first may have). Streams never come back after a close (RFC 9000 §10):
/// `conn_no_revival` gives it.
pub proof fn lemma_conn_peer_step_trans(a: SpecConn, b: SpecConn, c: SpecConn)
    requires
        conn_peer_step(a, b),
        conn_peer_step(b, c),
        conn_limits_kept(a, b),
        a.streams.streams is None ==> conn_limits_kept(b, c),
        a.streams.streams is None && b.streams.streams is Some ==> c.streams.streams is Some,
    ensures
        conn_peer_step(a, c),
{
    let ea = a.streams.events;
    let eb = b.streams.events;
    let ec = c.streams.events;
    let n1 = ev_pushed(ea, eb);
    let n2 = ev_pushed(eb, ec);
    assert(event_views(ea).len() == ea.len());
    assert(event_views(eb).len() == eb.len());
    assert(event_views(ec) =~= event_views(ea) + (n1 + n2));
    assert(ev_pushed(ea, ec) =~= n1 + n2);
    assert(ev_appended(ea, ec));
    if b.streams.streams is Some {
        let s1 = b.streams.streams->0;
        // The step into `b`, from `a`'s streams or from fresh ones.
        let s0 = if a.streams.streams is Some {
            a.streams.streams->0
        } else {
            choose|s: Streams| streams_fresh(s) && peer_limits_kept(s, s1) && #[trigger] peer_step(s, s1, n1)
        };
        assert(peer_step(s0, s1, n1) && peer_limits_kept(s0, s1));
        if c.streams.streams is Some {
            let s2 = c.streams.streams->0;
            lemma_peer_step_trans(s0, s1, s2, n1, n2);
            lemma_tidy_after(s0, s1, s2);
            if a.streams.streams is None {
                assert(streams_fresh(s0) && peer_limits_kept(s0, s2) && peer_step(s0, s2, n1 + n2));
            }
        } else {
            let s2 = choose|s2: Streams| s2.wf() && #[trigger] peer_step(s1, s2, n2);
            lemma_peer_step_trans(s0, s1, s2, n1, n2);
            if a.streams.streams is Some {
                assert(s2.wf() && peer_step(s0, s2, n1 + n2));
            }
        }
    } else {
        if a.streams.streams is Some {
            let s0 = a.streams.streams->0;
            assert(n2.len() == 0);
            assert(n1 + n2 =~= n1);
            let s1 = choose|s1: Streams| s1.wf() && #[trigger] peer_step(s0, s1, n1);
            assert(s1.wf() && peer_step(s0, s1, n1 + n2));
        } else {
            assert(n1.len() == 0);
            assert(n1 + n2 =~= n2);
            if c.streams.streams is Some {
                let s2 = c.streams.streams->0;
                let s = choose|s: Streams| streams_fresh(s) && peer_limits_kept(s, s2) && #[trigger] peer_step(s, s2, n2);
                assert(streams_fresh(s) && peer_limits_kept(s, s2) && peer_step(s, s2, n1 + n2));
            } else {
                assert(n2.len() == 0);
            }
        }
    }
}

/// `on_peer_params`' streams, fresh, with nothing appended: the `None` to `Some` arm.
pub proof fn lemma_conn_peer_step_open(old: SpecConn, new: SpecConn)
    requires
        conn_no_revival(old, new),
        old.streams.streams is None,
        new.streams.streams matches Some(s1) && streams_fresh(s1),
        new.streams.events == old.streams.events,
    ensures
        conn_peer_step(old, new),
{
    let s1 = new.streams.streams->0;
    let e = old.streams.events;
    assert(ev_pushed(e, e) =~= Seq::<SpecStreamEvent>::empty());
    assert(event_views(e) + ev_pushed(e, e) =~= event_views(e));
    assert forall|x: u64| #[trigger] s1.rx_spec(x).events == s1.rx_spec(x).events by {}
    lemma_peer_step_same_rx(s1, s1);
    lemma_tidy_refl(s1);
    assert(streams_fresh(s1) && peer_limits_kept(s1, s1) && peer_step(s1, s1, ev_pushed(e, e)));
}

/// An op that ends no sending part of its own may be stated as one that may (`conn_peer_step_by`, any `fin`, `rst`).
pub proof fn lemma_conn_peer_step_by(old: SpecConn, new: SpecConn, fin: Option<u64>, rst: Option<u64>)
    requires
        conn_peer_step(old, new),
    ensures
        conn_peer_step_by(old, new, fin, rst),
{
    let n = ev_pushed(old.streams.events, new.streams.events);
    if let Some(s0) = old.streams.streams {
        if let Some(s1) = new.streams.streams {
            lemma_peer_step_by(s0, s1, n, fin, rst);
        } else {
            let s1 = choose|s1: Streams| s1.wf() && #[trigger] peer_step(s0, s1, n);
            lemma_peer_step_by(s0, s1, n, fin, rst);
            assert(s1.wf() && peer_step_by(s0, s1, n, fin, rst));
        }
    } else if let Some(s1) = new.streams.streams {
        let s = choose|s: Streams| streams_fresh(s) && peer_limits_kept(s, s1) && #[trigger] peer_step(s, s1, n);
        lemma_peer_step_by(s, s1, n, fin, rst);
        assert(streams_fresh(s) && peer_limits_kept(s, s1) && peer_step_by(s, s1, n, fin, rst));
    }
}

/// Streams unchanged and nothing appended is a step (an op that leaves the streams alone).
pub proof fn lemma_conn_peer_step_same(old: SpecConn, new: SpecConn)
    requires
        conn_no_revival(old, new),
        conn_peer_inv(old),
        new.streams.streams == old.streams.streams,
        new.streams.events == old.streams.events,
    ensures
        conn_peer_step(old, new),
        conn_judges_kept(old, new),
{
    let e = old.streams.events;
    assert(ev_pushed(e, e) =~= Seq::<SpecStreamEvent>::empty());
    assert(event_views(e) + ev_pushed(e, e) =~= event_views(e));
    if let Some(s) = old.streams.streams {
        lemma_peer_step_refl(s, ev_pushed(e, e));
    }
}

/// Streams that took a step (`peer_step`, nothing appended) and then were closed (moved to `dead`, RFC 9000 §10).
pub proof fn lemma_conn_peer_step_close(old: SpecConn, new: SpecConn)
    requires
        conn_no_revival(old, new),
        conn_peer_inv(old),
        new.streams.streams is None,
        new.streams.events == old.streams.events,
    ensures
        conn_peer_step(old, new),
        conn_judges_kept(old, new),
{
    let e = old.streams.events;
    assert(ev_pushed(e, e) =~= Seq::<SpecStreamEvent>::empty());
    assert(event_views(e) + ev_pushed(e, e) =~= event_views(e));
    if let Some(s) = old.streams.streams {
        lemma_peer_step_refl(s, ev_pushed(e, e));
        assert(s.wf() && peer_step(s, s, ev_pushed(e, e)));
    }
}

/// QS-4b, for H3-4 (G1 for request streams): a peer bidirectional stream in the room before an op that keeps the
/// streams, whose sending part had not ended and that this op does not end (no FIN or reset of ours on it, no
/// `StopSending` event for it appended), is still in the room after, its sending part still not ended. This alone does
/// not bound h3's table: a STOP_SENDING can end the send side of a stream h3 does not know yet (RCA h3s-contract-gaps
/// §1). The glue's bound is H34-R1's: h3 tracks only unreleased streams, and an unreleased stream is never removed
/// (`conn_peer_inv`), so it stays in the room `lemma_v_peer_open_le_limit` bounds by `H3_MAX_PEER_STREAMS` (RFC 9000
/// §4.6; RFC 9114 §6.2).
pub proof fn lemma_request_stream_in_room(old: SpecConn, new: SpecConn, fin: Option<u64>, rst: Option<u64>, x: u64)
    requires
        conn_peer_step_by(old, new, fin, rst),
        new.streams.streams is Some,
        x % 4 == 0,
        v_peer_room(old, true).contains(x),
        !v_send_ended(old, x),
        fin != Some(x),
        rst != Some(x),
        !stop_in(ev_pushed(old.streams.events, new.streams.events), x),
    ensures
        v_peer_room(new, true).contains(x),
        !v_send_ended(new, x),
{
    let s0 = old.streams.streams->0;
    let s1 = new.streams.streams->0;
    lemma_room_kept(s0, s1, ev_pushed(old.streams.events, new.streams.events), fin, rst, x);
}

impl Connection {
    /// The connection's streams while Open (moved to `dead` by a close).
    pub open(super) spec fn streams_view(&self) -> Option<Streams> {
        self.streams
    }

    /// A closed connection's streams, until the teardown reaps them (`drop_dead`).
    pub open(super) spec fn dead_view(&self) -> Option<DeadStreams> {
        self.dead
    }

    /// H34F-R7 at the connection (`conn_no_revival` over the view): the phase never returns to Open, and streams that
    /// go away leave the phase out of Open (a close, RFC 9000 §10); the recorded close stays (`conn_close_kept`).
    pub open(super) spec fn no_revival(o: Connection, c: Connection) -> bool {
        &&& c.phase_spec() is Open ==> o.phase_spec() is Open
        &&& o.streams is Some && c.streams is None ==> !(c.phase_spec() is Open)
        &&& !(o.phase_spec() is Open) ==> c.close_spec() == o.close_spec() && o.closes() <= c.closes() && (c.phase_spec() is Closing ==> o.phase_spec() is Closing)
    }

    /// `rx_ended` over the view.
    pub(super) proof fn lemma_conn_rx_ended(o: Connection, c: Connection)
        ensures
            Connection::rx_ended(o, c) <==> conn_rx_ended(o.view_spec(), c.view_spec()),
            Connection::tail_ended(o, c) <==> conn_tail_ended(o.view_spec(), c.view_spec()),
            c.owed_kept(o) <==> conn_owed_kept(o.view_spec(), c.view_spec()),
    {
        super::bridge::lemma_bridge_closes();
        super::bridge::lemma_bridge_phase_spec();
        Connection::lemma_ended_less_view(o, c);
        Connection::lemma_stranded_view(o);
        Connection::lemma_stranded_view(c);
    }

    /// `ended_less` over the view.
    pub(super) proof fn lemma_ended_less_view(o: Connection, c: Connection)
        ensures
            Connection::ended_less(o, c) <==> conn_ended_less(o.view_spec(), c.view_spec()),
            c.owed_kept(o) <==> conn_owed_kept(o.view_spec(), c.view_spec()),
    {
        super::bridge::lemma_bridge_closes();
        super::bridge::lemma_bridge_phase_spec();
        super::bridge::lemma_bridge_rx_measure();
        super::bridge::lemma_bridge_crypto_backlog();
        super::bridge::lemma_bridge_closed_retired();
        super::bridge::lemma_bridge_pto_spec();
        o.lemma_rec_view();
        c.lemma_rec_view();
        o.lemma_rec_parts();
        c.lemma_rec_parts();
    }

    proof fn lemma_stranded_view(c: Connection)
        ensures
            c.stranded() <==> conn_stranded(c.view_spec()),
    {
        let v = c.view_spec();
        assert(v.paths.paths == c.paths && v.cids.peer_cids == c.peer_cids);
        assert(forall|q: PathId| #[trigger] c.is_home(q) == (crate::path::usable(c.paths.path(q)) && (c.paths.path(q).dcid
            matches Some(d) && crate::cid::peer_has_cid(c.peer_cids.entries(), d))));
        if conn_stranded(v) {
            assert forall|q: PathId| #[trigger] c.paths.has(q) && q != c.paths.active_spec() implies !c.is_home(q) by {
                assert(v.paths.paths.has(q));
            }
        }
        if c.stranded() {
            assert forall|q: PathId| #[trigger] v.paths.paths.has(q) && q != v.paths.paths.active_spec() implies !(crate::path::usable(
                v.paths.paths.path(q)) && (v.paths.paths.path(q).dcid matches Some(d) && crate::cid::peer_has_cid(v.cids.peer_cids.entries(), d))) by {
                assert(c.paths.has(q) && !c.is_home(q));
            }
        }
    }

    /// `tx_ended` over the view.
    pub(super) proof fn lemma_conn_tx_ended(o: Connection, c: Connection)
        requires
            Connection::tx_ended(o, c),
        ensures
            conn_tx_ended(o.view_spec(), c.view_spec()),
    {
        reveal(Connection::pn_out);
        super::bridge::lemma_bridge_phase_spec();
        super::bridge::lemma_bridge_tx_live();
        super::bridge::lemma_bridge_sent();
        super::bridge::lemma_bridge_closed_retired();
        Connection::lemma_ended_less_view(o, c);
        if c.phase_spec() is Closed && !(o.phase_spec() is Closed) {
            let k = choose|k: PacketKind| #[trigger] c.tx_live(k) && c.pn_spent(k);
            assert(conn_pn_spent(c.view_spec(), k)) by {
                match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
            }
        }
    }

    /// An op that closes nothing silently, and keeps the paths and the peer's IDs.
    pub(super) proof fn lemma_rx_ended_kept(o: Connection, c: Connection)
        requires
            c.phase_spec() is Closed ==> o.phase_spec() is Closed && c.paths == o.paths && c.peer_cids.entries() == o.peer_cids.entries()
                && c.peer_cids.received_cids() == o.peer_cids.received_cids(),
            c.phase_spec() is Open || c.phase_spec() is Closing ==> c.closes() == o.closes(),
            Connection::ended_less(o, c),
        ensures
            conn_tail_ended(o.view_spec(), c.view_spec()),
            (c.phase_spec() is Draining ==> o.phase_spec() is Draining || o.phase_spec() is Open) ==> conn_rx_ended(o.view_spec(), c.view_spec()),
            c.owed_kept(o) ==> conn_owed_kept(o.view_spec(), c.view_spec()),
    {
        assert(c.phase_spec() is Closed ==> forall|q: PathId| #[trigger] c.is_home(q) == o.is_home(q));
        Connection::lemma_conn_rx_ended(o, c);
    }

    /// `no_revival` is `conn_no_revival` over the view: streams appear only while Open (`wf_streams`).
    pub(super) proof fn lemma_no_revival(o: Connection, c: Connection)
        requires
            c.wf(),
            Connection::no_revival(o, c),
        ensures
            conn_no_revival(o.view_spec(), c.view_spec()),
    {
        reveal(parts::wf_streams);
        assert(c.wf_streams());
        super::bridge::lemma_bridge_phase_spec();
        super::bridge::lemma_bridge_close_spec();
        super::bridge::lemma_bridge_closes();
    }

    /// `ConnApi`'s `conn_peer_inv` from `wf` (`wf_streams`).
    pub proof fn lemma_conn_peer_inv(&self)
        requires
            self.wf(),
        ensures
            conn_peer_inv(self.view_spec()),
    {
        reveal(parts::wf_streams);
        assert(self.wf_streams());
        if let Some(s) = self.streams {
            s.lemma_limit_floor();
            s.lemma_removed_released();
        }
    }

    /// QS-4b: an application op's streams (`stream_write`, `stream_reset`): kept, or a `peer_app` step that may end
    /// stream `fin`'s sending part with our FIN or stream `rst`'s with our reset; none created or dropped.
    pub open(super) spec fn streams_app(o: Connection, c: Connection, fin: Option<u64>, rst: Option<u64>, w: Option<(u64, Seq<u8>)>) -> bool {
        &&& o.streams is None ==> c.streams is None
        &&& o.streams matches Some(s0) ==> (c.streams matches Some(s1) && (s1 == s0 && (w matches Some(d) ==> d.1.len() == 0) || peer_app(
            s0,
            s1,
            fin,
            rst,
            w,
        )))
    }

    /// QS-4b: an op's streams that end no sending part (`stream_stop_sending`, a flush): kept, or a `peer_quiet` step.
    pub open(super) spec fn streams_quiet(o: Connection, c: Connection) -> bool {
        &&& o.streams is None ==> c.streams is None
        &&& o.streams matches Some(s0) ==> (c.streams matches Some(s1) && (s1 == s0 || peer_quiet(s0, s1)))
    }

    /// `stream_stop_sending`'s streams: `streams_quiet`, but stream `id` may be stopped.
    pub open(super) spec fn streams_stopped(o: Connection, c: Connection, id: u64) -> bool {
        &&& o.streams is None ==> c.streams is None
        &&& o.streams matches Some(s0) ==> (c.streams matches Some(s1) && peer_stopped(s0, s1, id))
    }

    /// H34-R1: `stream_release`'s streams: none stay none, else a `release_step`.
    pub open(super) spec fn streams_released(o: Connection, c: Connection, id: u64) -> bool {
        &&& o.streams is None ==> c.streams is None
        &&& o.streams matches Some(s0) ==> (c.streams matches Some(s1) && release_step(s0, s1, id))
    }

    /// `streams_released` over the view.
    pub(super) proof fn lemma_conn_released(o: Connection, c: Connection, id: u64)
        requires
            Connection::streams_released(o, c, id),
        ensures
            conn_release_step(o.view_spec(), c.view_spec(), id),
            conn_hist_step(o.view_spec(), c.view_spec(), ISet::empty(), None),
            conn_turn(o.view_spec(), c.view_spec()),
            conn_judges_kept(o.view_spec(), c.view_spec()),
    {
    }

    /// QS-4b: `backlog_step`'s streams: a `deliver_some` step that appended its events, or none and nothing appended.
    pub open(super) spec fn streams_delivered(o: Connection, c: Connection) -> bool {
        &&& o.streams is None ==> c.streams is None && c.events@ == o.events@
        &&& o.streams matches Some(s0) ==> (c.streams matches Some(s1) && hist_served(s0, s1) && turn_served(s0, s1) && peer_step(
            s0,
            s1,
            ev_pushed(o.events@, c.events@),
        ) && ev_appended(o.events@, c.events@) && judges_kept(s0, s1))
    }

    /// QS-4b: `on_peer_params`' streams: kept, dropped by a close, or created fresh where there were none; nothing
    /// appended.
    pub open(super) spec fn streams_opened(o: Connection, c: Connection) -> bool {
        &&& c.events@ == o.events@
        &&& Connection::no_revival(o, c)
        &&& c.local_tp == o.local_tp
        &&& {
            ||| c.streams == o.streams
            ||| c.streams is None
            ||| o.streams is None && (c.streams matches Some(s) && streams_fresh(s) && crate::rfc_close::streams_tied(
                c.local_tp@,
                Seq::empty(),
                Seq::empty(),
                s,
            ))
        }
    }

    /// QS4-R2: the receive chain's streams (`on_datagram_b`): Streams ops that appended their events, each a
    /// `peer_step` keeping the peer limits and receiving only frames of `src`, then at most a close (to `dead`), after which nothing is appended.
    pub open(super) spec fn streams_rx(o: Connection, c: Connection, src: ISet<SpecFrame>) -> bool {
        let n = ev_pushed(o.events@, c.events@);
        &&& ev_appended(o.events@, c.events@)
        &&& Connection::no_revival(o, c)
        // RFC 9000 §10: a silent end has its ground (cids.rs).
        &&& Connection::rx_ended(o, c)
        &&& match o.streams {
            Some(s0) => match c.streams {
                Some(s1) => peer_step(s0, s1, n) && peer_limits_kept(s0, s1) && hist_step(s0, s1, src, None),
                None => exists|s1: Streams| s1.wf() && #[trigger] peer_step(s0, s1, n),
            },
            None => c.streams is None && n.len() == 0,
        }
    }

    /// H34F-R14: the load of the events `c` appended to `o`'s (`h3s_events_load`, what h3 is fed at the next pump).
    pub open(super) spec fn ev_load(o: Connection, c: Connection) -> nat {
        h3s_events_load(ev_pushed(o.events@, c.events@))
    }

    /// `streams_left`, and no NEW_CONNECTION_ID sent.
    pub open(super) spec fn streams_cut(o: Connection, c: Connection) -> bool {
        &&& Connection::streams_left(o, c)
        &&& c.local_cids.sent_spec() == o.local_cids.sent_spec()
    }

    /// QS4-R2: an op that leaves the streams alone or closes them (to `dead`), appending nothing.
    pub open(super) spec fn streams_left(o: Connection, c: Connection) -> bool {
        &&& c.events == o.events
        &&& Connection::no_revival(o, c)
        &&& (c.streams == o.streams || c.streams is None)
    }

    /// `streams_cut` is `streams_rx`.
    pub(super) proof fn lemma_rx_cut(o: Connection, c: Connection)
        requires
            o.wf(),
            Connection::streams_left(o, c),
            Connection::rx_ended(o, c),
        ensures
            forall|src: ISet<SpecFrame>| #[trigger] Connection::streams_rx(o, c, src),
            Connection::ev_load(o, c) == 0,
    {
        reveal(parts::wf_streams);
        assert(o.wf_streams());
        let e = o.events@;
        lemma_ev_load_none(e);
        assert(ev_pushed(e, e) =~= Seq::<SpecStreamEvent>::empty());
        assert(event_views(e) + ev_pushed(e, e) =~= event_views(e));
        if let Some(s0) = o.streams {
            lemma_peer_step_refl(s0, ev_pushed(e, e));
            assert(s0.wf() && peer_step(s0, s0, ev_pushed(e, e)));
            assert forall|src: ISet<SpecFrame>| #[trigger] hist_step(s0, s0, src, None) by {
                lemma_hist_refl(s0, src);
            }
        }
    }

    /// `streams_quiet` composes.
    pub(super) proof fn lemma_quiet_trans(a: Connection, b: Connection, c: Connection)
        requires
            Connection::streams_quiet(a, b),
            Connection::streams_quiet(b, c),
        ensures
            Connection::streams_quiet(a, c),
    {
        if let Some(s0) = a.streams {
            let s1 = b.streams->0;
            let s2 = c.streams->0;
            if s0 != s1 && s1 != s2 {
                let e = Seq::<SpecStreamEvent>::empty();
                lemma_peer_quiet(s0, s1);
                lemma_peer_quiet(s1, s2);
                lemma_peer_step_trans(s0, s1, s2, e, e);
                lemma_hist_quiet_trans(s0, s1, s2);
                assert(e + e =~= e);
                lemma_tidy_trans(s0, s1, s2);
                reveal(peer_quiet);
            }
        }
    }

    /// A delivery, then a quiet step with the events as they were, is a delivery.
    pub(super) proof fn lemma_delivered_quiet(o: Connection, c1: Connection, c2: Connection)
        requires
            Connection::streams_delivered(o, c1),
            Connection::streams_quiet(c1, c2),
            c2.events == c1.events,
        ensures
            Connection::streams_delivered(o, c2),
    {
        if let Some(s0) = o.streams {
            let s1 = c1.streams->0;
            let s2 = c2.streams->0;
            if s1 != s2 {
                lemma_peer_quiet(s1, s2);
                lemma_peer_step_trans_empty(s0, s1, s2, ev_pushed(o.events@, c1.events@));
                lemma_hist_served_quiet(s0, s1, s2);
                lemma_tidy_after(s0, s1, s2);
                assert(crate::streams::got_kept(s0, s2));
            }
        }
    }

    /// The events of two appends are one append, the first's then the second's.
    pub(super) proof fn lemma_appended_cat(a: Connection, b: Connection, c: Connection)
        requires
            ev_appended(a.events@, b.events@),
            ev_appended(b.events@, c.events@),
        ensures
            ev_appended(a.events@, c.events@),
            ev_pushed(a.events@, c.events@) == ev_pushed(a.events@, b.events@) + ev_pushed(b.events@, c.events@),
            Connection::ev_load(a, c) == Connection::ev_load(a, b) + Connection::ev_load(b, c),
    {
        let ea = a.events@;
        let eb = b.events@;
        let ec = c.events@;
        let n1 = ev_pushed(ea, eb);
        let n2 = ev_pushed(eb, ec);
        assert(event_views(ea).len() == ea.len());
        assert(event_views(eb).len() == eb.len());
        assert(event_views(ec) =~= event_views(ea) + (n1 + n2));
        assert(ev_pushed(ea, ec) =~= n1 + n2);
        lemma_events_load_cat(n1, n2);
    }

    /// `streams_rx` composes. Alone in its query, the events' sequences in `lemma_appended_cat`: beside the module's other
    /// facts it took 640k on four seeds and 12M on the fifth.
    #[verifier::spinoff_prover]
    pub(super) proof fn lemma_rx_trans(a: Connection, b: Connection, c: Connection, src: ISet<SpecFrame>)
        requires
            b.wf(),
            Connection::streams_rx(a, b, src),
            Connection::streams_rx(b, c, src),
        ensures
            Connection::streams_rx(a, c, src),
            Connection::ev_load(a, c) == Connection::ev_load(a, b) + Connection::ev_load(b, c),
    {
        reveal(parts::wf_streams);
        assert(b.wf_streams());
        let n1 = ev_pushed(a.events@, b.events@);
        let n2 = ev_pushed(b.events@, c.events@);
        Connection::lemma_appended_cat(a, b, c);
        if let Some(s0) = a.streams {
            if let Some(s1) = b.streams {
                if let Some(s2) = c.streams {
                    lemma_peer_step_trans(s0, s1, s2, n1, n2);
                    lemma_tidy_trans(s0, s1, s2);
                    lemma_hist_trans(s0, s1, s2, src, src, src, None, None);
                } else {
                    let s2 = choose|s2: Streams| s2.wf() && #[trigger] peer_step(s1, s2, n2);
                    lemma_peer_step_trans(s0, s1, s2, n1, n2);
                    assert(s2.wf() && peer_step(s0, s2, n1 + n2));
                }
            } else {
                assert(n1 + n2 =~= n1);
                let s1 = choose|s1: Streams| s1.wf() && #[trigger] peer_step(s0, s1, n1);
                assert(s1.wf() && peer_step(s0, s1, n1 + n2));
            }
        } else {
            assert(n1 + n2 =~= n2);
        }
    }

    /// `streams_rx` is `conn_peer_step` and `conn_limits_kept` over the view.
    pub(super) proof fn lemma_conn_rx(o: Connection, c: Connection, src: ISet<SpecFrame>)
        requires
            c.wf(),
            Connection::streams_rx(o, c, src),
        ensures
            conn_peer_step(o.view_spec(), c.view_spec()),
            conn_limits_kept(o.view_spec(), c.view_spec()),
            conn_hist_step(o.view_spec(), c.view_spec(), src, None),
            conn_turn(o.view_spec(), c.view_spec()),
    {
        Connection::lemma_no_revival(o, c);
        let n = ev_pushed(o.events@, c.events@);
        let (ov, cv) = (o.view_spec(), c.view_spec());
        assert(ov.streams.streams == o.streams && cv.streams.streams == c.streams);
        assert(ev_pushed(ov.streams.events, cv.streams.events) == n);
        assert(conn_no_revival(ov, cv));
        if let Some(s0) = o.streams {
            if c.streams is None {
                let s1 = choose|s1: Streams| s1.wf() && #[trigger] peer_step(s0, s1, n);
                assert(s1.wf() && peer_step(s0, s1, n));
            }
        }
        assert(conn_peer_step(ov, cv));
    }

    /// QS4-R2: the transmit chain's streams (`poll_transmit_b`): nothing appended, the streams kept, stepped without a
    /// receive event (`poll_frames` may raise the peer limits) or closed (to `dead`); none created.
    pub open(super) spec fn streams_tx(o: Connection, c: Connection) -> bool {
        &&& Connection::streams_tx_in(o, c)
        &&& Connection::tx_ended(o, c)
    }

    /// `streams_tx` within a poll: recording a datagram whose poll has just Closed the connection adds its records.
    pub open(super) spec fn streams_tx_in(o: Connection, c: Connection) -> bool {
        &&& c.events == o.events
        &&& Connection::no_revival(o, c)
        &&& Connection::tx_ground(o, c)
        &&& Connection::shut_on(o, c)
        &&& match o.streams {
            Some(s0) => match c.streams {
                Some(s1) => {
                    &&& peer_step(s0, s1, Seq::<SpecStreamEvent>::empty())
                    &&& polled_sent(s0, s1, o.polled@, c.polled@)
                    &&& polled_credits(s0, s1, o.polled@, c.polled@)
                },
                None => exists|s1: Streams| s1.wf() && #[trigger] peer_step(s0, s1, Seq::<SpecStreamEvent>::empty()),
            },
            None => c.streams is None && (plain_frames(o.polled@) ==> plain_frames(c.polled@)),
        }
        // The polled RESET_STREAMs' Final Sizes are the most sent.
        &&& frames_held(o.streams, o.polled@) ==> frames_held(c.streams, c.polled@)
    }

    /// The connection as a transmit starts: nothing polled yet.
    pub open(super) spec fn unpolled(o: Connection) -> Connection {
        Connection { polled: Ghost(Seq::empty()), ..o }
    }

    /// `tx_ended` does not read `polled`.
    pub(super) proof fn lemma_unpolled_ended(o: Connection, c: Connection)
        ensures
            Connection::tx_ended(Connection::unpolled(o), c) == Connection::tx_ended(o, c),
    {
        reveal(Connection::pn_out);
        let u = Connection::unpolled(o);
        assert forall|k: PacketKind| #[trigger] u.tx_live(k) == o.tx_live(k) && u.pn_spent(k) == o.pn_spent(k) by {}
        assert forall|k: PacketKind| #[trigger] o.tx_live(k) == u.tx_live(k) && u.pn_spent(k) == o.pn_spent(k) by {}
        assert(u.pn_out() == o.pn_out());
        Connection::lemma_retired_same(o, u);
        Connection::lemma_retired_same(u, o);
        assert forall|k: PacketKind| #[trigger] u.crypto_held(k) == o.crypto_held(k) by {}
    }

    /// `lemma_stx_cut` where `polled` starts over.
    pub(super) proof fn lemma_stx_start(o: Connection, c: Connection)
        requires
            o.wf(),
            Connection::streams_left(o, c),
            Connection::tx_ended(o, c),
            c.polled@.len() == 0,
        ensures
            Connection::streams_tx(Connection::unpolled(o), c),
    {
        reveal(parts::wf_streams);
        assert(o.wf_streams());
        Connection::lemma_unpolled_ended(o, c);
        if let Some(s0) = o.streams {
            lemma_peer_step_refl(s0, Seq::<SpecStreamEvent>::empty());
            if c.streams is Some {
                assert(c.polled@ =~= Seq::<SpecFrame>::empty());
                lemma_polled_sent_none(s0, Seq::empty(), c.polled@);
                lemma_polled_same(s0, s0, Seq::empty());
            }
        }
    }

    /// `streams_cut` is `streams_tx`.
    pub(super) proof fn lemma_stx_cut(o: Connection, c: Connection)
        requires
            o.wf(),
            Connection::streams_left(o, c),
            Connection::tx_ground(o, c),
            Connection::shut_on(o, c),
            if c.streams == o.streams { polled_more(o.polled@, c.polled@) } else { c.polled@.len() == 0 },
        ensures
            Connection::streams_tx_in(o, c),
            Connection::tx_ended(o, c) ==> Connection::streams_tx(o, c),
    {
        reveal(parts::wf_streams);
        assert(o.wf_streams());
        if let Some(s0) = o.streams {
            lemma_peer_step_refl(s0, Seq::<SpecStreamEvent>::empty());
            if c.streams is Some {
                lemma_polled_sent_none(s0, o.polled@, c.polled@);
                if c.polled@ == o.polled@ {
                    lemma_polled_same(s0, s0, o.polled@);
                } else {
                    lemma_polled_done(s0, o.polled@);
                }
            }
        }
        assert(frames_held(o.streams, o.polled@) ==> frames_held(c.streams, c.polled@)) by {
            assert forall|i: int| 0 <= i < c.polled@.len() && frames_held(o.streams, o.polled@) implies frame_held(
                c.streams,
                #[trigger] c.polled@[i],
            ) by {
                if i < o.polled@.len() {
                    assert(c.polled@[i] == o.polled@[i]);
                }
            }
        }
    }

    /// `streams_tx` composes.
    pub(super) proof fn lemma_stx_trans(a: Connection, b: Connection, c: Connection)
        requires
            Connection::streams_tx(a, b),
            Connection::streams_tx(b, c),
        ensures
            Connection::streams_tx(a, c),
    {
        Connection::lemma_stx_in_trans(a, b, c);
    }

    /// `streams_tx_in` composes, to `streams_tx` for a connection not yet Closed.
    pub(super) proof fn lemma_stx_in_trans(a: Connection, b: Connection, c: Connection)
        requires
            Connection::streams_tx_in(a, b),
            Connection::streams_tx_in(b, c),
        ensures
            Connection::streams_tx_in(a, c),
            !(a.phase_spec() is Closed) ==> Connection::streams_tx(a, c),
    {
        let e = Seq::<SpecStreamEvent>::empty();
        if let Some(s0) = a.streams {
            if let Some(s1) = b.streams {
                if let Some(s2) = c.streams {
                    lemma_peer_step_trans_empty(s0, s1, s2, e);
                    lemma_polled_sent_trans(s0, s1, s2, a.polled@, b.polled@, c.polled@);
                    lemma_polled_trans(s0, s1, s2, a.polled@, b.polled@, c.polled@);
                } else {
                    let s2 = choose|s2: Streams| s2.wf() && #[trigger] peer_step(s1, s2, e);
                    lemma_peer_step_trans_empty(s0, s1, s2, e);
                }
            }
        }
    }

    /// A send writes nothing on a stream.
    pub(super) proof fn lemma_stx_writes(o: Connection, c: Connection)
        requires
            Connection::streams_tx_in(o, c),
        ensures
            writes_kept(o.streams, c.streams),
    {
        if o.streams is Some && c.streams is Some {
            let (s0, s1) = (o.streams->0, c.streams->0);
            let out = frame_set(c.polled@.skip(o.polled@.len() as int));
            lemma_sent_writes(s0, s1, out);
            lemma_sent_codes(s0, s1, out);
        }
    }

    /// `streams_tx` from nothing polled is `conn_peer_step` and `conn_credits_sent` over the view.
    pub(super) proof fn lemma_conn_tx(o: Connection, c: Connection)
        requires
            c.wf(),
            Connection::streams_tx(Connection::unpolled(o), c),
        ensures
            conn_peer_step(o.view_spec(), c.view_spec()),
            conn_hist_sent(o.view_spec(), c.view_spec(), ISet::empty(), None, frame_set(c.polled@)),
            conn_turn(o.view_spec(), c.view_spec()),
            frames_held(c.view_spec().streams.streams, c.polled@),
            conn_credits_sent(o.view_spec(), c.view_spec()),
    {
        Connection::lemma_no_revival(o, c);
        assert(c.polled@.skip(0) =~= c.polled@);
        let ev = o.events@;
        assert(ev_pushed(ev, ev) =~= Seq::<SpecStreamEvent>::empty());
        assert(event_views(ev) + ev_pushed(ev, ev) =~= event_views(ev));
        // The view's events, said apart: in the whole crate the solver missed that they are these.
        let (vo, vc) = (o.view_spec(), c.view_spec());
        assert(vo.streams.events == ev && vc.streams.events == ev);
        assert(ev_appended(vo.streams.events, vc.streams.events));
        assert(ev_pushed(vo.streams.events, vc.streams.events) =~= Seq::<SpecStreamEvent>::empty());
        assert(vo.streams.streams == o.streams && vc.streams.streams == c.streams);
        assert(conn_no_revival(vo, vc));
        if let Some(s0) = o.streams {
            let e = Seq::<SpecStreamEvent>::empty();
            if c.streams is None {
                let s1 = choose|s1: Streams| s1.wf() && #[trigger] peer_step(s0, s1, e);
                assert(s1.wf() && peer_step(s0, s1, e));
            } else {
                assert(peer_step(s0, c.streams->0, e));
            }
        }
        reveal(polled_credits);
        assert(c.polled@.skip(Seq::<SpecFrame>::empty().len() as int) =~= c.polled@);
    }

    /// A quiet op leaves no stream that is over behind.
    pub(super) proof fn lemma_quiet_tidy(o: Connection, c: Connection)
        requires
            Connection::streams_quiet(o, c),
        ensures
            streams_tidy(o.streams, c.streams),
    {
        if let (Some(s0), Some(s1)) = (o.streams, c.streams) {
            lemma_tidy_refl(s0);
            if s0 != s1 {
                lemma_peer_quiet(s0, s1);
            }
        }
    }

    /// An application op followed by a quiet one (`stream_write`'s write, then its flush).
    pub(super) proof fn lemma_app_then_quiet(a: Connection, b: Connection, c: Connection, fin: Option<u64>, rst: Option<u64>, w: Option<(u64, Seq<u8>)>)
        requires
            Connection::streams_app(a, b, fin, rst, w),
            Connection::streams_quiet(b, c),
            streams_told(b.streams, c.streams),
        ensures
            Connection::streams_app(a, c, fin, rst, w),
    {
        if let Some(s0) = a.streams {
            let s1 = b.streams->0;
            let s2 = c.streams->0;
            if s2 != s1 && !peer_app(s0, s1, fin, rst, w) {
                lemma_quiet_app(s0, s2, fin, rst, w);
            } else if s2 != s1 {
                lemma_peer_app_quiet(s0, s1, s2, fin, rst, w);
            }
        }
    }

    /// `streams_app` with the events unchanged is `conn_peer_step_by` over the view.
    pub(super) proof fn lemma_conn_app(o: Connection, c: Connection, fin: Option<u64>, rst: Option<u64>, w: Option<(u64, Seq<u8>)>)
        requires
            o.wf(),
            c.wf(),
            Connection::streams_app(o, c, fin, rst, w),
            c.events@ == o.events@,
            Connection::no_revival(o, c),
        ensures
            conn_peer_step_by(o.view_spec(), c.view_spec(), fin, rst),
            conn_hist_step(o.view_spec(), c.view_spec(), ISet::empty(), w),
            conn_turn(o.view_spec(), c.view_spec()),
            conn_judges_kept(o.view_spec(), c.view_spec()),
    {
        Connection::lemma_no_revival(o, c);
        reveal(parts::wf_streams);
        assert(o.wf_streams());
        o.lemma_conn_peer_inv();
        let e = o.events@;
        assert(ev_pushed(e, e) =~= Seq::<SpecStreamEvent>::empty());
        assert(event_views(e) + ev_pushed(e, e) =~= event_views(e));
        if let Some(s0) = o.streams {
            let s1 = c.streams->0;
            if !peer_app(s0, s1, fin, rst, w) {
                lemma_peer_step_refl(s0, ev_pushed(e, e));
                lemma_peer_step_by(s0, s0, ev_pushed(e, e), fin, rst);
                assert forall|x: u64| #[trigger] s0.wrote(x) == s0.wrote(x) + write_on(w, x) by {
                    assert(s0.wrote(x) + write_on(w, x) =~= s0.wrote(x));
                }
                lemma_tops_id(s0);
                lemma_turn_refl(s0);
                lemma_hist_app(s0, s0, w);
            } else {
                lemma_peer_app(s0, s1, fin, rst, w);
            }
        }
    }

    /// `streams_quiet` with the events unchanged, over the view: nothing received, nothing delivered.
    pub(super) proof fn lemma_conn_quiet(o: Connection, c: Connection)
        requires
            o.wf(),
            c.wf(),
            Connection::streams_quiet(o, c),
            c.events@ == o.events@,
            Connection::no_revival(o, c),
        ensures
            conn_peer_step(o.view_spec(), c.view_spec()),
            conn_hist_step(o.view_spec(), c.view_spec(), ISet::empty(), None),
            conn_turn(o.view_spec(), c.view_spec()),
            conn_judged(o.view_spec(), c.view_spec()),
    {
        Connection::lemma_no_revival(o, c);
        reveal(parts::wf_streams);
        assert(o.wf_streams());
        o.lemma_conn_peer_inv();
        let e = o.events@;
        assert(ev_pushed(e, e) =~= Seq::<SpecStreamEvent>::empty());
        assert(event_views(e) + ev_pushed(e, e) =~= event_views(e));
        if let Some(s0) = o.streams {
            let s1 = c.streams->0;
            if s1 == s0 {
                lemma_peer_step_refl(s0, ev_pushed(e, e));
                lemma_tops_id(s0);
                lemma_turn_refl(s0);
                lemma_hist_same(s0, s0, ISet::empty());
            } else {
                lemma_peer_quiet(s0, s1);
            }
        }
    }

    /// `streams_stopped` with the events unchanged is `conn_peer_step` over the view.
    pub(super) proof fn lemma_conn_stopped(o: Connection, c: Connection, id: u64)
        requires
            o.wf(),
            c.wf(),
            Connection::streams_stopped(o, c, id),
            c.events@ == o.events@,
            Connection::no_revival(o, c),
        ensures
            conn_peer_step(o.view_spec(), c.view_spec()),
            conn_hist_by(o.view_spec(), c.view_spec(), ISet::empty(), None, ISet::empty(), Some(id)),
            conn_turn(o.view_spec(), c.view_spec()),
            conn_judges_kept(o.view_spec(), c.view_spec()),
    {
        Connection::lemma_no_revival(o, c);
        reveal(parts::wf_streams);
        assert(o.wf_streams());
        o.lemma_conn_peer_inv();
        let e = o.events@;
        assert(ev_pushed(e, e) =~= Seq::<SpecStreamEvent>::empty());
        assert(event_views(e) + ev_pushed(e, e) =~= event_views(e));
        if let Some(s0) = o.streams {
            let s1 = c.streams->0;
            lemma_peer_stopped(s0, s1, id);
        }
    }

    /// `streams_delivered` is `conn_peer_step` over the view.
    pub(super) proof fn lemma_conn_delivered(o: Connection, c: Connection)
        requires
            c.wf(),
            Connection::streams_delivered(o, c),
            Connection::no_revival(o, c),
        ensures
            conn_peer_step(o.view_spec(), c.view_spec()),
            conn_hist_step(o.view_spec(), c.view_spec(), ISet::empty(), None),
            conn_turn_served(o.view_spec(), c.view_spec()),
            conn_judged(o.view_spec(), c.view_spec()),
    {
        Connection::lemma_no_revival(o, c);
        if o.streams is None {
            let e = o.events@;
            assert(ev_pushed(e, e) =~= Seq::<SpecStreamEvent>::empty());
            assert(event_views(e) + ev_pushed(e, e) =~= event_views(e));
        }
    }

    /// `streams_opened` is `conn_peer_step` over the view (a close's `Some` to `None` arm, `on_peer_params`' `None` to
    /// `Some`).
    pub(super) proof fn lemma_conn_opened(o: Connection, c: Connection)
        requires
            o.wf(),
            c.wf(),
            Connection::streams_opened(o, c),
        ensures
            conn_peer_step(o.view_spec(), c.view_spec()),
            conn_hist_step(o.view_spec(), c.view_spec(), ISet::empty(), None),
            conn_turn(o.view_spec(), c.view_spec()),
            conn_judges_kept(o.view_spec(), c.view_spec()),
    {
        Connection::lemma_no_revival(o, c);
        reveal(parts::wf_streams);
        assert(o.wf_streams());
        o.lemma_conn_peer_inv();
        if c.streams == o.streams {
            lemma_conn_peer_step_same(o.view_spec(), c.view_spec());
            if let Some(s) = o.streams {
                lemma_hist_refl(s, ISet::empty());
            }
        } else if c.streams is None {
            lemma_conn_peer_step_close(o.view_spec(), c.view_spec());
        } else {
            lemma_conn_peer_step_open(o.view_spec(), c.view_spec());
        }
    }

}

} // verus!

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

verus! {

/// Freshly opened streams (`Streams::new`): no receive history, nothing removed, no sending part ended (QS-4b).
pub open spec fn streams_fresh(s: Streams) -> bool {
    &&& s.wf()
    &&& forall|x: u64| #[trigger] s.rx_spec(x).events.len() == 0 && !s.is_removed(x)
    &&& forall|x: u64| !#[trigger] s.send_ended(x)
    // H34F-R9: nothing released yet (`Streams::new`), so `rel_ok` (released ==> receive side ended) holds of them.
    &&& forall|x: u64| !#[trigger] s.is_released(x)
    // No credit frame yet, and nothing sent.
    &&& s.grants_spec().fs.len() == 0
    &&& s.ends_spec() == Map::<u64, nat>::empty()
    // Master clause A: nothing received, nothing written.
    &&& hist_fresh(s)
}

/// The frames of a datagram's 1-RTT packets.
pub open spec fn one_rtt_frames(ps: Seq<SpecPlain>) -> ISet<SpecFrame> {
    ISet::new(|f: SpecFrame| exists|i: int, j: int|
        0 <= i < ps.len() && 0 <= j < ps[i].frames.len() && #[trigger] ps[i].frames[j] == f && ps[i].kind is OneRtt)
}

/// Master clause A: what one connection op does to the byte histories an application depends on (streams/hist.rs), while
/// it has streams: it receives only frames of `src`, and writes only `w`. Streams it creates have neither.
pub open spec fn conn_hist_step(old: SpecConn, new: SpecConn, src: ISet<SpecFrame>, w: Option<(u64, Seq<u8>)>) -> bool {
    match new.streams.streams {
        Some(s1) => match old.streams.streams {
            Some(s0) => hist_step(s0, s1, src, w),
            None => hist_fresh(s1),
        },
        None => true,
    }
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
        // §4: what we may send starts from the client's transport parameters.
        &&& v.hs.peer_tp matches Some(p) && grants_from(s.grants_spec(), p@)
        // H34-R1: a peer stream's credit returned only after the application released it.
        &&& forall|x: u64| #[trigger] s.is_removed(x) ==> s.is_released(x)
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
/// recorded, so every CONNECTION_CLOSE it sends (`close_tx_ok`) carries the code it closed with.
pub open spec fn conn_close_kept(old: SpecConn, new: SpecConn) -> bool {
    !(old.v_phase_spec() is Open) ==> !(new.v_phase_spec() is Open) && new.v_close_spec() == old.v_close_spec()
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
    c.v_live(k) && (s.next_pn_spec() >= pn_end(k) || !crate::pn::pn_len_ok(s.next_pn_spec(), s.largest_acked_spec(), 4))
}

/// The ground of a silent end off the timers, for every op but `poll_transmit` and `on_timeout` (`v_timed_out`): a
/// connection it Closed is `conn_stranded`. It composes, as a Closed connection keeps its paths and the peer's IDs.
pub open spec fn conn_rx_ended(old: SpecConn, new: SpecConn) -> bool {
    new.v_phase_spec() is Closed && (old.v_phase_spec() is Closed ==> conn_stranded(old)) ==> conn_stranded(new)
}

/// The same for `poll_transmit`: a connection it Closed had a live space that can number no packet.
pub open spec fn conn_tx_ended(old: SpecConn, new: SpecConn) -> bool {
    new.v_phase_spec() is Closed && !(old.v_phase_spec() is Closed) ==> exists|k: PacketKind| #[trigger] conn_pn_spent(new, k)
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
        (None, None) => new.polled.len() == 0,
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

/// No credit frame came in between, and no byte sent is forgotten (every op but `on_datagram`, whose frames `dgram_fx`
/// chains). Streams that appear have neither.
pub open spec fn conn_credit_kept(old: SpecConn, new: SpecConn) -> bool {
    match (old.streams.streams, new.streams.streams) {
        (Some(s0), Some(s1)) => grants_kept(s0, s1),
        (None, Some(s1)) => s1.grants_spec().fs.len() == 0 && s1.ends_spec() == Map::<u64, nat>::empty(),
        _ => true,
    }
}

/// The client's transport parameters, once known, stand: what it lets us send starts from them (§18.2).
pub open spec fn conn_tp_kept(old: SpecConn, new: SpecConn) -> bool {
    old.hs.peer_tp is Some ==> new.hs.peer_tp == old.hs.peer_tp
}

/// What a received frame is judged by stands while the streams exist (`judges_kept`): every op but `on_datagram`, whose
/// frames move it (`conn_frames_judged`), and `poll_transmit`, whose limits sent do (`conn_credits_sent`). Streams it
/// makes judge as if nothing was received or sent (`streams_tied`).
pub open spec fn conn_judges_kept(old: SpecConn, new: SpecConn) -> bool {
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
    &&& peer_ids_same(old.cids.peer_cids, new.cids.peer_cids)
}

/// Both records of connection IDs are well formed, and `issued_g` is ours.
pub open spec fn conn_cids_ok(v: SpecConn) -> bool {
    &&& v.cids.local_cids.wf()
    &&& v.cids.peer_cids.wf()
    &&& v.cids.peer_cids.holds_all()
    &&& v.cids.local_cids.draws() == v.cids.issued_g
    &&& v.cids.issued_g.len() > 0
}

/// `poll_transmit`'s: the NEW_CONNECTION_IDs sent grow by the datagram's.
pub open spec fn conn_ids_sent(old: SpecConn, new: SpecConn, r: Option<SpecOutDatagram>) -> bool {
    &&& new.cids.local_cids.sent_spec() == old.cids.local_cids.sent_spec() + match r {
        Some(d) => ids_of(packets_frames(d.packets)),
        None => Seq::empty(),
    }
    &&& new.cids.issued_g == old.cids.issued_g
    &&& peer_ids_same(old.cids.peer_cids, new.cids.peer_cids)
}

pub open spec fn peer_ids_same(o: PeerCids, c: PeerCids) -> bool {
    &&& c.zero_len_spec() == o.zero_len_spec()
    &&& c.largest_rpt_spec() == o.largest_rpt_spec()
    &&& c.received_cids() == o.received_cids()
}

/// The events polled: no frame is judged otherwise.
pub proof fn lemma_poll_judges(old: SpecConn, new: SpecConn)
    requires
        conn_poll_step(old, new),
    ensures
        conn_judges_kept(old, new),
{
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
    assert forall|b: bool|
        {
            &&& #[trigger] v_peer_room(v, b).len() <= local_streams_max(b)
            &&& v_peer_open(v, b).subset_of(v_peer_room(v, b))
            &&& v_peer_open(v, b).len() <= v_peer_room(v, b).len()
        } by {
        if let Some(s) = v.streams.streams {
            s.lemma_peer_room();
            assert(s.peer_room(b).len() <= s.init_max_streams(b));
        } else {
            assert(v_peer_open(v, b) =~= Set::<u64>::empty());
            assert(v_peer_room(v, b) =~= Set::<u64>::empty());
        }
    }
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
        &&& !(o.phase_spec() is Open) ==> c.close_spec() == o.close_spec()
    }

    /// `rx_ended` over the view.
    pub(super) proof fn lemma_conn_rx_ended(o: Connection, c: Connection)
        ensures
            Connection::rx_ended(o, c) <==> conn_rx_ended(o.view_spec(), c.view_spec()),
    {
        super::bridge::lemma_bridge_phase_spec();
        Connection::lemma_stranded_view(o);
        Connection::lemma_stranded_view(c);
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
        reveal(Connection::no_pn);
        super::bridge::lemma_bridge_phase_spec();
        super::bridge::lemma_bridge_live();
        super::bridge::lemma_bridge_sent();
        if c.phase_spec() is Closed && !(o.phase_spec() is Closed) {
            let k = choose|k: PacketKind| #[trigger] c.live(k) && c.no_pn(k);
            assert(conn_pn_spent(c.view_spec(), k)) by {
                match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
            }
        }
    }

    /// An op that closes nothing silently, and keeps the paths and the peer's IDs.
    pub(super) proof fn lemma_rx_ended_kept(o: Connection, c: Connection)
        requires
            c.phase_spec() is Closed ==> o.phase_spec() is Closed && c.paths == o.paths && c.peer_cids.entries() == o.peer_cids.entries(),
        ensures
            conn_rx_ended(o.view_spec(), c.view_spec()),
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
            conn_judges_kept(o.view_spec(), c.view_spec()),
            conn_credit_kept(o.view_spec(), c.view_spec()),
            conn_hist_step(o.view_spec(), c.view_spec(), ISet::empty(), None),
    {
    }

    /// QS-4b: `backlog_step`'s streams: a `deliver_some` step that appended its events, or none and nothing appended.
    pub open(super) spec fn streams_delivered(o: Connection, c: Connection) -> bool {
        &&& o.streams is None ==> c.streams is None && c.events@ == o.events@
        &&& o.streams matches Some(s0) ==> (c.streams matches Some(s1) && hist_quiet(s0, s1) && peer_step(
            s0,
            s1,
            ev_pushed(o.events@, c.events@),
        ) && ev_appended(o.events@, c.events@) && judges_kept(s0, s1) && grants_kept(s0, s1))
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
                lemma_hist_same(s0, s0, src);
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
                lemma_grants_trans(s0, s1, s2);
                lemma_hist_quiet_trans(s0, s1, s2);
                assert(e + e =~= e);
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
                lemma_grants_trans(s0, s1, s2);
                lemma_hist_quiet_trans(s0, s1, s2);
            }
        }
    }

    /// `streams_rx` composes.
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
        if let Some(s0) = a.streams {
            if let Some(s1) = b.streams {
                if let Some(s2) = c.streams {
                    lemma_peer_step_trans(s0, s1, s2, n1, n2);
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
    {
        Connection::lemma_no_revival(o, c);
        let n = ev_pushed(o.events@, c.events@);
        if let Some(s0) = o.streams {
            if c.streams is None {
                let s1 = choose|s1: Streams| s1.wf() && #[trigger] peer_step(s0, s1, n);
                assert(s1.wf() && peer_step(s0, s1, n));
            }
        }
    }

    /// QS4-R2: the transmit chain's streams (`poll_transmit_b`): nothing appended, the streams kept, stepped without a
    /// receive event (`poll_frames` may raise the peer limits) or closed (to `dead`); none created.
    pub open(super) spec fn streams_tx(o: Connection, c: Connection) -> bool {
        &&& c.events == o.events
        &&& Connection::no_revival(o, c)
        &&& Connection::tx_ended(o, c)
        &&& match o.streams {
            Some(s0) => match c.streams {
                Some(s1) => {
                    &&& peer_step(s0, s1, Seq::<SpecStreamEvent>::empty())
                    &&& hist_quiet(s0, s1)
                    &&& grants_kept(s0, s1)
                    &&& polled_credits(s0, s1, o.polled@, c.polled@)
                },
                None => exists|s1: Streams| s1.wf() && #[trigger] peer_step(s0, s1, Seq::<SpecStreamEvent>::empty()),
            },
            None => c.streams is None && (o.polled@.len() == 0 ==> c.polled@.len() == 0),
        }
    }

    /// `streams_cut` is `streams_tx`.
    pub(super) proof fn lemma_stx_cut(o: Connection, c: Connection)
        requires
            o.wf(),
            c.streams is Some || o.streams is None ==> c.polled@ == o.polled@,
            Connection::streams_left(o, c),
            Connection::tx_ended(o, c),
        ensures
            Connection::streams_tx(o, c),
    {
        reveal(parts::wf_streams);
        assert(o.wf_streams());
        if let Some(s0) = o.streams {
            lemma_peer_step_refl(s0, Seq::<SpecStreamEvent>::empty());
            lemma_polled_same(s0, s0, o.polled@);
            lemma_hist_same(s0, s0, ISet::empty());
        }
    }

    /// `poll_transmit`'s streams: `streams_tx` from no frame polled, so the frames polled are the datagram's (T4).
    pub open(super) spec fn streams_send(o: Connection, c: Connection) -> bool {
        Connection::streams_tx(Connection { polled: Ghost(Seq::empty()), ..o }, c)
    }

    /// `tx_ended` reads no frame polled.
    pub(super) proof fn lemma_send_ended(o: Connection, c: Connection)
        ensures
            Connection::tx_ended(Connection { polled: Ghost(Seq::empty()), ..o }, c) == Connection::tx_ended(o, c),
    {
        let z = Connection { polled: Ghost(Seq::empty()), ..o };
        Connection::lemma_pn_out_same(o, z);
    }

    /// The start of a poll: the streams as they were or closed, nothing polled.
    pub(super) proof fn lemma_send_cut(o: Connection, c: Connection)
        requires
            o.wf(),
            c.streams is Some || o.streams is None ==> c.polled@.len() == 0,
            Connection::streams_left(o, c),
            Connection::tx_ended(o, c),
        ensures
            Connection::streams_send(o, c),
    {
        reveal(parts::wf_streams);
        Connection::lemma_send_ended(o, c);
        assert(o.wf_streams());
        if let Some(s0) = o.streams {
            lemma_peer_step_refl(s0, Seq::<SpecStreamEvent>::empty());
            lemma_polled_same(s0, s0, Seq::empty());
            crate::streams::lemma_hist_same(s0, s0, ISet::empty());
            assert(c.streams is Some ==> c.polled@ =~= Seq::<SpecFrame>::empty());
        }
    }

    /// The rest of the poll.
    pub(super) proof fn lemma_send_trans(a: Connection, b: Connection, c: Connection)
        requires
            Connection::streams_send(a, b),
            Connection::streams_tx(b, c),
        ensures
            Connection::streams_send(a, c),
    {
        Connection::lemma_stx_trans(Connection { polled: Ghost(Seq::empty()), ..a }, b, c);
    }

    /// `streams_tx` composes.
    pub(super) proof fn lemma_stx_trans(a: Connection, b: Connection, c: Connection)
        requires
            Connection::streams_tx(a, b),
            Connection::streams_tx(b, c),
        ensures
            Connection::streams_tx(a, c),
    {
        let e = Seq::<SpecStreamEvent>::empty();
        if let Some(s0) = a.streams {
            if let Some(s1) = b.streams {
                if let Some(s2) = c.streams {
                    lemma_peer_step_trans_empty(s0, s1, s2, e);
                    lemma_grants_trans(s0, s1, s2);
                    lemma_polled_trans(s0, s1, s2, a.polled@, b.polled@, c.polled@);
                    lemma_hist_quiet_trans(s0, s1, s2);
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
            Connection::streams_tx(o, c),
        ensures
            writes_kept(o.streams, c.streams),
    {
        if o.streams is Some && c.streams is Some {
            lemma_quiet_writes(o.streams->0, c.streams->0);
        }
    }

    /// `streams_send` is `conn_peer_step` and `conn_credits_sent` over the view.
    pub(super) proof fn lemma_conn_tx(o: Connection, c: Connection)
        requires
            c.wf(),
            Connection::streams_send(o, c),
        ensures
            conn_peer_step(o.view_spec(), c.view_spec()),
            conn_credit_kept(o.view_spec(), c.view_spec()),
            conn_credits_sent(o.view_spec(), c.view_spec()),
            conn_hist_step(o.view_spec(), c.view_spec(), ISet::empty(), None),
    {
        Connection::lemma_no_revival(o, c);
        let ev = o.events@;
        assert(ev_pushed(ev, ev) =~= Seq::<SpecStreamEvent>::empty());
        assert(event_views(ev) + ev_pushed(ev, ev) =~= event_views(ev));
        reveal(polled_credits);
        assert(c.polled@.skip(Seq::<SpecFrame>::empty().len() as int) =~= c.polled@);
    }

    /// An application op followed by a quiet one (`stream_write`'s write, then its flush).
    pub(super) proof fn lemma_app_then_quiet(a: Connection, b: Connection, c: Connection, fin: Option<u64>, rst: Option<u64>, w: Option<(u64, Seq<u8>)>)
        requires
            Connection::streams_app(a, b, fin, rst, w),
            Connection::streams_quiet(b, c),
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
            conn_judges_kept(o.view_spec(), c.view_spec()),
            conn_credit_kept(o.view_spec(), c.view_spec()),
            conn_hist_step(o.view_spec(), c.view_spec(), ISet::empty(), w),
    {
        Connection::lemma_no_revival(o, c);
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
                lemma_hist_app(s0, s0, w);
            } else {
                lemma_peer_app(s0, s1, fin, rst, w);
            }
        }
    }

    /// `streams_quiet` with the events unchanged is `conn_peer_step` over the view.
    pub(super) proof fn lemma_conn_quiet(o: Connection, c: Connection)
        requires
            o.wf(),
            c.wf(),
            Connection::streams_quiet(o, c),
            c.events@ == o.events@,
            Connection::no_revival(o, c),
        ensures
            conn_peer_step(o.view_spec(), c.view_spec()),
            conn_judges_kept(o.view_spec(), c.view_spec()),
            conn_credit_kept(o.view_spec(), c.view_spec()),
            conn_hist_step(o.view_spec(), c.view_spec(), ISet::empty(), None),
    {
        Connection::lemma_no_revival(o, c);
        o.lemma_conn_peer_inv();
        let e = o.events@;
        assert(ev_pushed(e, e) =~= Seq::<SpecStreamEvent>::empty());
        assert(event_views(e) + ev_pushed(e, e) =~= event_views(e));
        if let Some(s0) = o.streams {
            let s1 = c.streams->0;
            if s1 == s0 {
                lemma_peer_step_refl(s0, ev_pushed(e, e));
                lemma_hist_same(s0, s0, ISet::empty());
            } else {
                lemma_peer_quiet(s0, s1);
            }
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
            conn_judges_kept(o.view_spec(), c.view_spec()),
            conn_credit_kept(o.view_spec(), c.view_spec()),
            conn_hist_step(o.view_spec(), c.view_spec(), ISet::empty(), None),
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
            conn_judges_kept(o.view_spec(), c.view_spec()),
            conn_credit_kept(o.view_spec(), c.view_spec()),
            conn_hist_step(o.view_spec(), c.view_spec(), ISet::empty(), None),
    {
        Connection::lemma_no_revival(o, c);
        o.lemma_conn_peer_inv();
        if c.streams == o.streams {
            lemma_conn_peer_step_same(o.view_spec(), c.view_spec());
            if let Some(s) = o.streams {
                lemma_hist_same(s, s, ISet::empty());
            }
        } else if c.streams is None {
            lemma_conn_peer_step_close(o.view_spec(), c.view_spec());
        } else {
            lemma_conn_peer_step_open(o.view_spec(), c.view_spec());
        }
    }

}

} // verus!

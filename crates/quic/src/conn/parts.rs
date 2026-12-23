//! `Connection::wf`'s parts (design §8.1 form C, spike S2): each a free spec fn of exactly the fields it constrains,
//! `#[verifier::opaque]`, so no fn's context holds a part's body unless it reveals that part, and an op that leaves a
//! part's fields alone keeps the part by argument equality, with no reveal and no lemma. Definitions only: the proofs
//! that reveal a part live with the code that changes its fields.
use vstd::prelude::*;

use super::*;
#[cfg(verus_keep_ghost)]
use crate::rfc_conn::log_frames;
#[cfg(verus_keep_ghost)]
use crate::api_spec::grants::{on_stream, rfc_high};
#[cfg(verus_keep_ghost)]
use crate::api_spec::sent_log::{acks_sound, resets_ok, unblocked};

verus! {

#[verifier::opaque]
pub(crate) open spec fn wf_parts(
    ids: HandshakeIds,
    paths: Paths,
    lc: Lifecycle,
    recv_i: RecvPns,
    recv_h: RecvPns,
    recv_1: RecvPns,
    crx_i: CryptoStream,
    crx_h: CryptoStream,
    crx_1: CryptoStream,
    live_i: bool,
    live_h: bool,
    complete: bool,
    ctx_i: SendStream,
    ctx_h: SendStream,
    tls_left: nat,
    local_cids: LocalCids,
    peer_cids: PeerCids,
    local_tp: TransportParams,
    peer_tp: Option<TransportParams>,
    streams: Option<Streams>,
    chal_used: usize,
    hs_path: PathId,
    cid_updates: Seq<CidUpdate>,
    issued_g: Seq<Seq<u8>>,
) -> bool {
    &&& ids.wf()
    &&& paths.wf()
    &&& lc.wf()
    &&& recv_i.wf() && recv_i.kind_spec() is Initial
    &&& recv_h.wf() && recv_h.kind_spec() is Handshake
    &&& recv_1.wf() && recv_1.kind_spec() is OneRtt
    // A live space's receive state was never discarded, so a packet it accepts is new to its history (§12.3).
    &&& live_i ==> recv_i.whole()
    &&& live_h ==> recv_h.whole()
    // RFC 9001 §4.9.1: the first Handshake packet processed discarded the Initial space.
    &&& live_i ==> recv_h.received_pns() == Set::<u64>::empty()
    &&& !(lc.phase_spec() is Closed) ==> recv_1.whole()
    &&& crate::crx::crx_ok(crx_i, crx_h, crx_1, live_i, live_h, complete, lc.phase_spec() is Open)
    &&& ctx_i.wf()
    &&& ctx_h.wf()
    &&& ctxs_done(ctx_i, live_i, ctx_h, live_h, tls_left)
    &&& local_cids.wf()
    &&& peer_cids.wf()
    &&& peer_cids.holds_all()
    &&& local_tp_ok(local_tp@)
    &&& server_tp_wf(local_tp@)
    &&& peer_tp matches Some(t) ==> peer_tp_wf(t@)
    &&& complete ==> (peer_tp is Some && streams is Some) || !(lc.phase_spec() is Open)
    &&& complete ==> !live_i && !live_h
    &&& chal_used <= 4
    &&& paths.has(hs_path)
    &&& cids_only(cid_updates)
    // N9: the ghost mirror of the CIDs issued, each with its reset token; the first is the one our long headers carry.
    &&& local_cids.draws() == issued_g
    &&& ids@.local_scid == issued_g[0].subrange(0, 8)
}

/// `cid_updates` holds at most `cid_upd_room` (at most `CID_UPDATES_CAP`) updates, each payload
/// within `MAX_CID_LEN`. Its own part (rlimit): only the ops that push to the queue or move its room reveal it.
#[verifier::opaque]
pub(crate) open spec fn wf_cidq(
    cid_updates: Seq<CidUpdate>,
    live_i: bool,
    local_cids: LocalCids,
    issued_g: Seq<Seq<u8>>,
    add_mark: nat,
    od_add: Seq<Seq<u8>>,
    routed_g: Set<Seq<u8>>,
    dirty_g: nat,
    ids: HandshakeIds,
) -> bool {
    &&& cid_updates.len() <= cid_upd_room(live_i, local_cids)
    // N11: the log applied to the routed CIDs gives those in use (cid_route.rs).
    &&& super::cid_route::routed_inv(routed_g, dirty_g == 0, cid_updates, super::cid_route::routed_seq(live_i, ids@.odcid, local_cids.active_spec()))
    &&& cid_payloads_ok(cid_updates)
    // N9: the log's `Add`s are the unpolled original DCID's, then the issued CIDs from `add_mark` on.
    &&& add_mark <= issued_g.len()
    &&& adds_of(cid_updates) == od_add + cids_of(issued_g).subrange(add_mark as int, issued_g.len() as int)
}

/// `Streams` is never called after an `Err`. Closing moves it whole to `dead` in O(1) (`bury_streams`), whose
/// rings, queues and trees `backlog_step` frees a bounded step at a time (D13; 9b2 Task 10b); the shell drops the
/// connection only once Closed and `!has_backlog()`, so `dead` is empty by then (crates/server `service`). The
/// connection's own drop at removal (packet records, paths, CID and ACK tables) is uncharged: cat-C15-semantic-cost
/// (9b4).
/// QS-4b (QS4-R3): the streams' MAX_STREAMS windows (`Streams::init_max_streams`, which no op changes) are our
/// advertised `initial_max_streams_*`, so the limits `on_peer_stream` enforces, never below them
/// (`Streams::lemma_limit_floor`), are never stricter than what the peer was told (RFC 9000 §4.6). What we may send
/// starts from the peer's own (`grants_from`).
#[verifier::opaque]
pub(crate) open spec fn wf_streams(
    streams: Option<Streams>,
    dead: Option<DeadStreams>,
    lc: Lifecycle,
    local_tp: TransportParams,
    peer_tp: Option<TransportParams>,
) -> bool {
    &&& streams matches Some(s) ==> s.wf() && !s.failed_spec() && lc.phase_spec() is Open
        && s.init_max_streams(true) == local_tp@.initial_max_streams_bidi
        && s.init_max_streams(false) == local_tp@.initial_max_streams_uni
        && (peer_tp matches Some(p) && grants_from(s.grants_spec(), p@))
    &&& !(lc.phase_spec() is Open) ==> streams is None
    &&& dead matches Some(d) ==> d.wf() && !(lc.phase_spec() is Open)
}

/// T7: a closed connection's streams and the events it still queues fit `STREAMS_MEM_CAP` together, as they did open:
/// a received byte is in a ring or in an event, never both (`Streams::lemma_heap_ev_bytes`).
pub(crate) open spec fn dead_ev_ok(dead: Option<DeadStreams>, events: Seq<StreamEvent>) -> bool {
    dead matches Some(d) ==> d.heap_bytes() + ev_bytes(events) <= STREAMS_MEM_CAP as nat
}

/// H34F-R15 (rule 7): the event queue is exactly the streams' pending events (`ev_match`), so it holds at most
/// `EV_CAP` of them (`lemma_ev_bound`); the bound carries once the streams close. No event before the peer's transport
/// parameters (no streams yet).
#[verifier::opaque]
pub(crate) open spec fn wf_ev(
    streams: Option<Streams>,
    dead: Option<DeadStreams>,
    events: Seq<StreamEvent>,
    no_peer_tp: bool,
) -> bool {
    &&& dead_ev_ok(dead, events)
    &&& events.len() <= EV_CAP
    // T7 (CONN-MEM): the payloads' bytes, within the window while matched (`lemma_ev_bytes_match`), carried past close.
    &&& ev_bytes(events) <= EV_DATA_CAP as nat
    &&& streams matches Some(s) ==> ev_match(s, event_views(events))
    &&& no_peer_tp ==> events.len() == 0 && streams is None && dead is None
}

/// §4.1: on every stream, the bytes logged as sent end within what the streams count (`Streams::ends_spec`, removed streams
/// included), which `Streams::lemma_send_limits` holds within the client's credit; and every stream sent on is one they
/// count (§4.6). None before there are streams.
#[verifier::opaque]
pub(crate) open spec fn wf_ends(streams: Option<Streams>, out_log: Seq<SpecOutDatagram>, no_peer_tp: bool) -> bool {
    streams is Some || no_peer_tp ==> {
        &&& forall|id: u64| #[trigger] rfc_high(log_frames(out_log), id) <= sent_on(streams, id)
        &&& forall|id: u64| #[trigger] on_stream(log_frames(out_log), id) ==> sent_known(streams, id)
    }
}

/// §4.5, §19.4: what a datagram sent says of a stream's end is exact. `owe` holds the frames polled that `out_log` does not
/// yet carry: with them, the frames sent reach as far on each stream as it counts; every RESET_STREAM sent is of a stream
/// reset; and `resets_ok` and `unblocked`, of the log alone.
#[verifier::opaque]
pub(crate) open spec fn wf_sent(
    streams: Option<Streams>,
    out_log: Seq<SpecOutDatagram>,
    polled: Seq<SpecFrame>,
    owe: Seq<SpecFrame>,
    no_peer_tp: bool,
) -> bool {
    let fs = log_frames(out_log);
    &&& forall|i: int| 0 <= i < owe.len() ==> polled.contains(#[trigger] owe[i])
    &&& streams matches Some(s) ==> forall|j: u64| #[trigger] sent_up_to(s, j) <= rfc_high(fs, j) || data_to(owe, j, sent_up_to(s, j))
    &&& streams is Some || no_peer_tp ==> resets_of(streams, fs)
    &&& resets_ok(fs)
    &&& unblocked(fs)
}

/// `acks_sound`: every ACK ever sent is for packets received, `i`, `h` and `o` the spaces' received histories; and, but
/// within a datagram (`open`), those are of packets in the log `l` of what was received, the 1-RTT ones at the times `t`.
#[verifier::opaque]
pub(crate) open spec fn wf_acks(out_log: Seq<SpecOutDatagram>, l: Seq<RxPkt>, open: bool, i: Set<u64>, h: Set<u64>, o: Set<u64>, q: PeerCids, t: Map<u64, u64>, exp: u64) -> bool {
    &&& acks_sound(out_log, i, h, o)
    &&& crate::api_spec::sent_log::retires_sound(out_log, q)
    &&& crate::api_spec::sent_log::delays_sound(out_log, t, exp)
    &&& !open ==> crate::rfc_acks::got_in(l, i, h, o) && crate::rfc_acks::at_in(l, t)
}

/// §8.1, per path there ever was: the budget's `Sent` entries are exactly the logged datagrams, and PATH_RESPONSE datagrams, sent or
/// owed, number at most the datagrams received.
#[verifier::opaque]
pub(crate) open spec fn wf_amp(paths: Paths, out_log: Seq<SpecOutDatagram>) -> bool {
    forall|q: PathId|
        #[trigger] paths.ever(q) ==> amp_ok(paths.amp_trace(q)) && sent_entries(paths.amp_trace(q)) == log_sends(
            out_log,
            q,
        ) && crate::api_spec::p6::resp_ok(out_log, paths.path(q), q)
}

/// §12.3: each space's store allocates its packet numbers (`RecSpaces::take_pn_at`), never going back, so every packet
/// number the log holds is below its space's next. A live space's recovery state was never discarded (RFC 9002 §6.4:
/// discarded once, with the keys; what `discard_b` requires).
#[verifier::opaque]
pub(crate) open spec fn wf_pn(
    out_log: Seq<SpecOutDatagram>,
    r: RecSpaces,
    live_i: bool,
    live_h: bool,
    complete: bool,
    path_ids: Seq<PathId>,
) -> bool {
    &&& pns_ok(log_pns(out_log, PacketKind::Initial), r.store(PacketKind::Initial).next_pn_spec())
    &&& pns_ok(log_pns(out_log, PacketKind::Handshake), r.store(PacketKind::Handshake).next_pn_spec())
    &&& pns_ok(log_pns(out_log, PacketKind::OneRtt), r.store(PacketKind::OneRtt).next_pn_spec())
    // RFC 9001 §5.3: the keys below 1-RTT seal at most the confidentiality limit.
    &&& r.store(PacketKind::Initial).next_pn_spec() <= pn_end(PacketKind::Initial)
    &&& r.store(PacketKind::Handshake).next_pn_spec() <= pn_end(PacketKind::Handshake)
    &&& r.wf()
    &&& live_i ==> r.view().space_gen[crate::api::recovery::sp(PacketKind::Initial)] == 0
    &&& live_h ==> r.view().space_gen[crate::api::recovery::sp(PacketKind::Handshake)] == 0
    // Records are in flight in live spaces only (§6.4; 1-RTT once the handshake completes), so each has its timer.
    &&& !live_i ==> r.store(PacketKind::Initial).ents().len() == 0
    &&& !live_h ==> r.store(PacketKind::Handshake).ents().len() == 0
    &&& !complete ==> r.store(PacketKind::OneRtt).ents().len() == 0
    // QC-6a2 (QC6A2-R4): every path has its slot (`path_slot`) in the recovery and no other has (the slots are added
    // as the paths are, `ensure_path`), so `add_path` has room whenever `Paths::insert` does.
    &&& (forall|s: PathId| #[trigger] slots(path_ids).contains(s) <==> r.view().cc.contains_key(s))
    &&& r.view().cc.dom().len() == path_ids.len()
    // No loss time without a record in its store.
    &&& super::timers::lt_ok(r)
    // COORD-CT121: every record whose packet is logged has that packet's length.
    &&& sizes_ok(out_log, r)
}

/// Sent sizes (docs/rca/2026-12-20-sent-size-before-padding.md): every record of store `k` (`e`) whose number a
/// logged kind-`k` packet carries has that packet's length, so `bytes_in_flight` counts every byte sent (RFC 9002 §2).
#[verifier::opaque]
pub(crate) open spec fn wf_size(out_log: Seq<SpecOutDatagram>, k: PacketKind, e: Seq<(u64, SentRecord)>) -> bool {
    forall|i: int| #![trigger out_log[i]] 0 <= i < out_log.len() ==> super::sizes::sizes_k(out_log[i].packets, k, e)
}

pub(crate) open spec fn sizes_ok(out_log: Seq<SpecOutDatagram>, r: RecSpaces) -> bool {
    &&& wf_size(out_log, PacketKind::Initial, r.store(PacketKind::Initial).ents())
    &&& wf_size(out_log, PacketKind::Handshake, r.store(PacketKind::Handshake).ents())
    &&& wf_size(out_log, PacketKind::OneRtt, r.store(PacketKind::OneRtt).ents())
}


//= https://www.rfc-editor.org/rfc/rfc9000#section-9.4
//# On confirming a peer's ownership of its new address, an endpoint MUST
//# immediately reset the congestion controller and round-trip time
//# estimator for the new path to initial values
/// QC6CUT6-R7 (O4): a path's recovery slot has had at most `epoch_cap` resets, so its validation's
/// (`rec_step_validated`, epoch + 1) never wraps: only a path's first validation and its eviction reset its slot, and
/// `Validated` is absorbing.
#[verifier::opaque]
pub(crate) open spec fn wf_epoch(r: RecSpaces, paths: Paths) -> bool {
    forall|q: PathId| #[trigger] paths.has(q) && r.view().cc.contains_key(path_slot(q))
        ==> r.view().cc[path_slot(q)].epoch <= epoch_cap(q, paths.state_spec(q) is Validated)
}

/// What lets `Paths::insert` add an id whose filtered log is empty: every datagram went to a path in the table or
/// evicted from it, and no such path's ID is fresh.
#[verifier::opaque]
pub(crate) open spec fn wf_log_paths(out_log: Seq<SpecOutDatagram>, paths: Paths) -> bool {
    &&& forall|i: int| 0 <= i < out_log.len() ==> #[trigger] paths.ever(out_log[i].path)
    // §9.5: every packet went under a CID its path was given.
    &&& forall|i: int| 0 <= i < out_log.len() ==> super::hist::dgram_held(paths, #[trigger] out_log[i])
}

/// §9.5 over the history of sends: the paths that ever held one CID, issued once by the peer, are joined
/// by the peer's own reuse of ours (`cid_joined`), the handshake path was given the client's Source Connection ID, and
/// while the connection may send (not `closed`) every DCID in use is in its path's history (`hist_open`).
#[verifier::opaque]
pub(crate) open spec fn wf_hist(
    paths: Paths,
    entries: Seq<crate::cid::PeerEntry>,
    received: super::hist::CidRec,
    closed: bool,
    hs_path: PathId,
    client_scid: Seq<u8>,
) -> bool {
    &&& crate::api_spec::cid_hist::cid_held(paths, hs_path, client_scid)
    &&& forall|c: Seq<u8>| crate::api_spec::cid_hist::cid_once(received, c) ==> #[trigger] crate::api_spec::cid_hist::cid_joined(paths, c)
    &&& !closed ==> super::hist::hist_open(paths, entries, received)
}

/// Before the handshake completes the only path is the handshake's: the long-header packets, all under the client's
/// Source Connection ID, go nowhere else.
#[verifier::opaque]
pub(crate) open spec fn wf_solo(ids: Seq<PathId>, complete: bool, hs_path: PathId) -> bool {
    !complete ==> forall|i: int| 0 <= i < ids.len() ==> #[trigger] ids[i] == hs_path
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
//# Similarly, an endpoint MUST NOT reuse a connection ID when sending to
//# more than one destination address.
/// The active path has a DCID, every DCID is active (§5.1.2 "MUST stop using") and used, and
/// §9.5: two paths share a DCID only if the peer used the same CID on both (its MAY: the
/// peer used the same CID from a new address, NAT rebinding).
#[verifier::opaque]
pub(crate) open spec fn wf_dcids(paths: Paths, peer_cids: PeerCids) -> bool {
    &&& paths.path(paths.active_spec()).dcid is Some
    &&& forall|q: PathId| #[trigger]
        paths.has(q) ==> (paths.path(q).dcid matches Some(c) ==> used_cid(peer_cids.entries(), c))
    &&& forall|q1: PathId, q2: PathId|
        #[trigger] paths.has(q1) && #[trigger] paths.has(q2) && q1 != q2 && paths.path(q1).dcid is Some
            && paths.path(q1).dcid == paths.path(q2).dcid ==> paths.path(q1).peer_used == paths.path(q2).peer_used
}

/// RFC 9001 §4, §4.9: each send context was written exactly what TLS wrote at its level, and every CRYPTO
/// frame logged is its level's bytes (api_spec/crypto_log.rs).
#[verifier::opaque]
pub(crate) open spec fn wf_written(log: Seq<SpecOutDatagram>, w: SpecTlsOut, i: Seq<u8>, h: Seq<u8>) -> bool {
    &&& w == SpecTlsOut { i, h }
    &&& log_crypto(log, w)
}

/// D10 (b): the records' pieces and `pend`'s are the pieces in flight, per space, each once.
#[verifier::opaque]
pub(crate) open spec fn wf_pieces(
    ctx_i: SendStream,
    ctx_h: SendStream,
    streams: Option<Streams>,
    peer_tp: Option<TransportParams>,
    pend: PendPieces,
) -> bool {
    // QC-6b: the records are the recovery's (`rs_pend`, in `pend`); the connection keeps none of its own.
    pieces_ok(
        Seq::empty(),
        Seq::empty(),
        Seq::empty(),
        ctx_i.flight_spec(),
        ctx_h.flight_spec(),
        tx_view_of(streams),
        peer_tp is None,
        pend,
    )
}

} // verus!

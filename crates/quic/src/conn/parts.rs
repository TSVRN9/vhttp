//! `Connection::wf`'s parts (design §8.1 form C, spike S2): each a free spec fn of exactly the fields it constrains,
//! `#[verifier::opaque]`, so no fn's context holds a part's body unless it reveals that part, and an op that leaves a
//! part's fields alone keeps the part by argument equality, with no reveal and no lemma. Definitions only: the proofs
//! that reveal a part live with the code that changes its fields.
use vstd::prelude::*;

use super::*;

verus! {

#[verifier::opaque]
pub(crate) open spec fn wf_parts(
    ids: HandshakeIds,
    paths: Paths,
    lc: Lifecycle,
    recovery: Recovery,
    recv_i: RecvPns,
    recv_h: RecvPns,
    recv_1: RecvPns,
    sent_i: SentPackets,
    sent_h: SentPackets,
    sent_1: SentPackets,
    crx_i: CryptoStream,
    crx_h: CryptoStream,
    crx_1: CryptoStream,
    live_i: bool,
    live_h: bool,
    complete: bool,
    ctx_i: SendStream,
    ctx_h: SendStream,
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
    &&& recovery.wf()
    &&& recv_i.wf() && recv_i.kind_spec() is Initial
    &&& recv_h.wf() && recv_h.kind_spec() is Handshake
    &&& recv_1.wf() && recv_1.kind_spec() is OneRtt
    &&& sent_i.wf()
    &&& sent_h.wf()
    &&& sent_1.wf()
    &&& crate::crx::crx_ok(crx_i, crx_h, crx_1, live_i, live_h, complete, lc.phase_spec() is Open)
    &&& ctx_i.wf()
    &&& ctx_h.wf()
    &&& ctxs_done(ctx_i, live_i, ctx_h, live_h)
    &&& local_cids.wf()
    &&& peer_cids.wf()
    &&& local_tp_ok(local_tp@)
    &&& server_tp_wf(local_tp@)
    &&& peer_tp matches Some(t) ==> peer_tp_wf(t@)
    &&& complete ==> (peer_tp is Some && streams is Some) || !(lc.phase_spec() is Open)
    &&& complete ==> !live_i && !live_h
    &&& chal_used <= 4
    &&& sent_i.inflight_spec().len() + sent_h.inflight_spec().len() + sent_1.inflight_spec().len() <= MAX_INFLIGHT
    &&& paths.has(hs_path)
    &&& cids_only(cid_updates)
    // N9: the ghost mirror of the CIDs issued.
    &&& local_cids.issued() == issued_g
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
    &&& adds_of(cid_updates) == od_add + issued_g.subrange(add_mark as int, issued_g.len() as int)
}

/// `Streams` is never called after an `Err`. Closing moves it whole to `dead` in O(1) (`bury_streams`), whose
/// rings, queues and trees `backlog_step` frees a bounded step at a time (D13; 9b2 Task 10b); the shell drops the
/// connection only once Closed and `!has_backlog()`, so `dead` is empty by then (crates/server `service`). The
/// connection's own drop at removal (packet records, paths, CID and ACK tables) is uncharged: cat-C15-semantic-cost
/// (9b4).
/// QS-4b (QS4-R3): the streams' MAX_STREAMS windows (`Streams::init_max_streams`, which no op changes) are our
/// advertised `initial_max_streams_*`, so the limits `on_peer_stream` enforces, never below them
/// (`Streams::lemma_limit_floor`), are never stricter than what the peer was told (RFC 9000 §4.6).
#[verifier::opaque]
pub(crate) open spec fn wf_streams(
    streams: Option<Streams>,
    dead: Option<DeadStreams>,
    lc: Lifecycle,
    local_tp: TransportParams,
) -> bool {
    &&& streams matches Some(s) ==> s.wf() && !s.failed_spec() && lc.phase_spec() is Open
        && s.init_max_streams(true) == local_tp@.initial_max_streams_bidi
        && s.init_max_streams(false) == local_tp@.initial_max_streams_uni
    &&& !(lc.phase_spec() is Open) ==> streams is None
    &&& dead matches Some(d) ==> d.wf() && !(lc.phase_spec() is Open)
}

/// H34F-R15 (rule 7): the event queue is exactly the streams' pending events (`ev_match`), so it holds at most
/// `EV_CAP` of them (`lemma_ev_bound`); the bound carries once the streams close. No event before the peer's transport
/// parameters (no streams yet).
#[verifier::opaque]
pub(crate) open spec fn wf_ev(streams: Option<Streams>, events: Seq<StreamEvent>, no_peer_tp: bool) -> bool {
    &&& events.len() <= EV_CAP
    // T7 (CONN-MEM): the payloads' bytes, within the window while matched (`lemma_ev_bytes_match`), carried past close.
    &&& ev_bytes(events) <= EV_DATA_CAP as nat
    &&& streams matches Some(s) ==> ev_match(s, event_views(events))
    &&& no_peer_tp ==> events.len() == 0 && streams is None
}

/// §8.1, per path: the budget's `Sent` entries are exactly the logged datagrams.
#[verifier::opaque]
pub(crate) open spec fn wf_amp(paths: Paths, out_log: Seq<SpecOutDatagram>) -> bool {
    forall|q: PathId|
        #[trigger] paths.has(q) ==> amp_ok(paths.amp_trace(q)) && sent_entries(paths.amp_trace(q)) == log_sends(
            out_log,
            q,
        )
}

/// §12.3: `sent(k)` is drained on discard, never replaced, so `next_pn` never goes back. It is the one packet number
/// allocator of both chains (QC-6a1, ruling QC6A1-R1): the budgeted chain's recovery (`rs`, well formed) records only
/// numbers it handed out (`RecSpaces::take_pn_at`), so each store's next number is at most its space's. A live space's
/// recovery state was never discarded (RFC 9002 §6.4: discarded once, with the keys; what `discard_b` requires).
#[verifier::opaque]
pub(crate) open spec fn wf_pn(
    out_log: Seq<SpecOutDatagram>,
    sent_i: SentPackets,
    sent_h: SentPackets,
    sent_1: SentPackets,
    rs: Option<RecSpaces>,
    live_i: bool,
    live_h: bool,
    path_ids: Seq<PathId>,
) -> bool {
    &&& pns_ok(log_pns(out_log, PacketKind::Initial), sent_i.next_pn_spec())
    &&& pns_ok(log_pns(out_log, PacketKind::Handshake), sent_h.next_pn_spec())
    &&& pns_ok(log_pns(out_log, PacketKind::OneRtt), sent_1.next_pn_spec())
    &&& rs matches Some(r) ==> {
        &&& r.wf()
        &&& r.store(PacketKind::Initial).next_pn_spec() == sent_i.next_pn_spec()
        &&& r.store(PacketKind::Handshake).next_pn_spec() == sent_h.next_pn_spec()
        &&& r.store(PacketKind::OneRtt).next_pn_spec() == sent_1.next_pn_spec()
        &&& live_i ==> r.view().space_gen[crate::api::recovery::sp(PacketKind::Initial)] == 0
        &&& live_h ==> r.view().space_gen[crate::api::recovery::sp(PacketKind::Handshake)] == 0
        // QC-6a2 (QC6A2-R4): every path has its slot in the recovery and no other has (the slots are added as the
        // paths are, `ensure_path`; paths never evict), so `add_path` has room whenever `Paths::insert` does.
        &&& (forall|q: PathId| #[trigger] path_ids.contains(q) <==> r.view().cc.contains_key(q))
        &&& r.view().cc.dom().len() == path_ids.len()
        // QC6-CUT5 (QC6CUT4-R5): the mirrors keep no record, and their largest acknowledged is the store's, which
        // `pn_encode_len` reads (RFC 9000 §17.1); no loss time without a record in its store.
        &&& sent_i.inflight_spec().len() == 0 && sent_i.largest_acked_spec() == r.store(PacketKind::Initial).largest_acked_spec()
        &&& sent_h.inflight_spec().len() == 0 && sent_h.largest_acked_spec() == r.store(PacketKind::Handshake).largest_acked_spec()
        &&& sent_1.inflight_spec().len() == 0 && sent_1.largest_acked_spec() == r.store(PacketKind::OneRtt).largest_acked_spec()
        &&& super::timers::lt_ok(r)
    }
}


//= https://www.rfc-editor.org/rfc/rfc9000#section-9.4
//# On confirming a peer's ownership of its new address, an endpoint MUST
//# immediately reset the congestion controller and round-trip time
//# estimator for the new path to initial values
/// QC6CUT6-R7 (O4): a path not yet validated has its recovery slot in its first epoch, so its validation's reset
/// (`rec_step_validated`, epoch + 1) never wraps. A path's `Validated` is absorbing and only that reset moves an epoch.
#[verifier::opaque]
pub(crate) open spec fn wf_epoch(rs: Option<RecSpaces>, paths: Paths) -> bool {
    rs matches Some(r) ==> forall|q: PathId| #[trigger] r.view().cc.contains_key(q) && !(paths.state_spec(q) is Validated)
        ==> r.view().cc[q].epoch == 0
}

/// What lets `Paths::insert` add an id whose filtered log is empty.
#[verifier::opaque]
pub(crate) open spec fn wf_log_paths(out_log: Seq<SpecOutDatagram>, paths: Paths) -> bool {
    forall|i: int| 0 <= i < out_log.len() ==> #[trigger] paths.index_spec(out_log[i].path) is Some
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

/// D10 (b): the records' pieces and `pend`'s are the pieces in flight, per space, each once.
#[verifier::opaque]
pub(crate) open spec fn wf_pieces(
    sent_i: SentPackets,
    sent_h: SentPackets,
    sent_1: SentPackets,
    ctx_i: SendStream,
    ctx_h: SendStream,
    streams: Option<Streams>,
    peer_tp: Option<TransportParams>,
    pend: PendPieces,
) -> bool {
    pieces_ok(
        sent_i.inflight_spec(),
        sent_h.inflight_spec(),
        sent_1.inflight_spec(),
        ctx_i.flight_spec(),
        ctx_h.flight_spec(),
        tx_view_of(streams),
        peer_tp is None,
        pend,
    )
}

} // verus!

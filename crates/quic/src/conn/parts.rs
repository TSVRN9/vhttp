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
    &&& local_tp_ok(local_tp@)
    &&& server_tp_wf(local_tp@)
    &&& peer_tp matches Some(t) ==> peer_tp_wf(t@)
    &&& complete ==> peer_tp is Some || !(lc.phase_spec() is Open)
    &&& peer_tp is Some ==> streams is Some || !(lc.phase_spec() is Open)
    &&& complete ==> !live_i && !live_h
    &&& chal_used <= 4
    &&& paths.has(hs_path)
    &&& cids_only(cid_updates)
    // N9: the ghost mirror of the CIDs issued; the first is the one our long headers carry.
    &&& local_cids.issued() == issued_g
    &&& ids@.local_scid == issued_g[0]
    // RFC 9000 §5.1.1: the client holds no more of them than it allows.
    &&& crate::api_spec::ids_held::ids_allowed(local_cids, peer_tp)
}

/// `cid_updates` holds at most `cid_upd_room` (at most `CID_UPDATES_CAP`) updates, each payload
/// within `MAX_CID_LEN`. Its own part (rlimit): only the ops that push to the queue or move its room reveal it.
#[verifier::opaque]
pub(crate) open spec fn wf_cidq(
    cid_updates: Seq<CidUpdate>,
    od_used: bool,
    local_cids: LocalCids,
    issued_g: Seq<Seq<u8>>,
    add_mark: nat,
    od_add: Seq<Seq<u8>>,
    routed_g: Set<Seq<u8>>,
    dirty_g: nat,
    ids: HandshakeIds,
) -> bool {
    &&& cid_updates.len() <= cid_upd_room(od_used, local_cids)
    // N11: the log applied to the routed CIDs gives those in use (cid_route.rs).
    &&& super::cid_route::routed_inv(routed_g, dirty_g == 0, cid_updates, super::cid_route::routed_seq(od_used, ids@.odcid, issued_g))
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
    tx_open: bool,
    path_ids: Seq<PathId>,
) -> bool {
    &&& pns_ok(log_pns(out_log, PacketKind::Initial), r.store(PacketKind::Initial).next_pn_spec())
    &&& pns_ok(log_pns(out_log, PacketKind::Handshake), r.store(PacketKind::Handshake).next_pn_spec())
    &&& pns_ok(log_pns(out_log, PacketKind::OneRtt), r.store(PacketKind::OneRtt).next_pn_spec())
    // RFC 9001 §6.6: a space's packets, one a number, stay within its key's limit.
    &&& forall|k: PacketKind| #[trigger] r.store(k).next_pn_spec() <= pn_end(k)
    &&& r.wf()
    // RFC 9002 §6.4: a space's recovery state goes with its keys, and not before.
    &&& live_i == (r.view().space_gen[crate::api::recovery::sp(PacketKind::Initial)] == 0)
    &&& live_h == (r.view().space_gen[crate::api::recovery::sp(PacketKind::Handshake)] == 0)
    // Records are in flight only in spaces that may send (§6.4; 1-RTT from our flight on, `tx_open`).
    &&& !live_i ==> r.store(PacketKind::Initial).ents().len() == 0
    &&& !live_h ==> r.store(PacketKind::Handshake).ents().len() == 0
    &&& !tx_open ==> r.store(PacketKind::OneRtt).ents().len() == 0
    // and only there are packets numbered: the 1-RTT numbers start with `tx_open`.
    &&& !tx_open ==> r.store(PacketKind::OneRtt).next_pn_spec() == 0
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
/// `Validated` is absorbing. RFC 9000 §8.1: a Handshake packet processed (`seen`) validated the address of the handshake's path, and
/// showed that it takes 1200 bytes (§14.2).
#[verifier::opaque]
pub(crate) open spec fn wf_epoch(r: RecSpaces, paths: Paths, seen: bool, hs_path: PathId) -> bool {
    &&& seen ==> paths.state_spec(hs_path) is Validated && paths.path(hs_path).mtu_ok
    &&& forall|q: PathId| #[trigger] paths.has(q) && r.view().cc.contains_key(path_slot(q))
        ==> r.view().cc[path_slot(q)].epoch <= epoch_cap(q, paths.state_spec(q) is Validated)
}

/// What lets `Paths::insert` add an id whose filtered log is empty: every datagram went to a path in the table or
/// evicted from it, and no such path's ID is fresh.
#[verifier::opaque]
pub(crate) open spec fn wf_log_paths(out_log: Seq<SpecOutDatagram>, paths: Paths) -> bool {
    &&& forall|i: int| 0 <= i < out_log.len() ==> #[trigger] paths.ever(out_log[i].path)
    // §9.5: every packet went under a CID its path was given.
    &&& forall|i: int| 0 <= i < out_log.len() ==> super::hist::dgram_held(paths, #[trigger] out_log[i])
    // None went under an ID a path holds alone and has sent nothing on, so it may be given to another.
    &&& forall|i: int| 0 <= i < out_log.len() ==> super::hist::dgram_spent(paths, #[trigger] out_log[i])
}

/// §9.5 over the history of sends: the paths that ever held one CID, issued once by the peer and not the zero-length one, are joined
/// by the peer's own reuse of ours (`cid_joined`), the handshake path was given the client's Source Connection ID, and
/// while the connection may send (not `closed`) every DCID in use is in its path's history (`hist_open`), and the IDs of the
/// handshake's path stay with proven paths (`home_ids`).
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
    &&& forall|c: Seq<u8>| crate::api_spec::cid_hist::cid_tied(received, c) ==> #[trigger] crate::api_spec::cid_hist::cid_joined(paths, c)
    &&& !closed ==> super::hist::hist_open(paths, entries, received) && crate::api_spec::home_ids::home_ids(paths, entries, received, hs_path)
}

/// While the connection may send, an ID of the peer's marked used was given to a path, but for the current one, which
/// `fix_current` marks with no path to take it, and `spare`, one just marked and not yet given.
pub(crate) open spec fn used_held(paths: Paths, e: Seq<crate::cid::PeerEntry>, cur: u64, closed: bool, spare: Option<Seq<u8>>) -> bool {
    closed || used_all(paths, e, cur, spare)
}

#[verifier::opaque]
pub(crate) open spec fn used_all(paths: Paths, e: Seq<crate::cid::PeerEntry>, cur: u64, spare: Option<Seq<u8>>) -> bool {
    forall|i: int| 0 <= i < e.len() && (#[trigger] e[i]).3 && e[i].0 != cur && spare != Some(e[i].1@) ==> crate::api_spec::p10a::given_once(paths, e[i].1@)
}

/// Each ID marked as sent with has a datagram in the log (cid_went.rs): only its reset token is looked for (RFC 9000 §10.3.1).
#[verifier::opaque]
pub(crate) open spec fn wf_went(entries: Seq<crate::cid::PeerEntry>, log: Seq<SpecOutDatagram>, spin: bool) -> bool {
    &&& forall|i: int| 0 <= i < entries.len() && (#[trigger] entries[i]).4 != 0 ==> crate::cid_went::gone_under(log, entries[i].1@)
    &&& forall|i: int, p: u64| 0 <= i < entries.len() && #[trigger] crate::cid::sent_on(entries[i].4, p) ==> crate::cid_went::gone_on(log, entries[i].1@, p)
    &&& super::log_spun(log, spin)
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
/// §9.5: two paths share a DCID that is not the zero-length one (§5.1.1) only if the peer used the same CID on both (its MAY: the
/// peer used the same CID from a new address, NAT rebinding).
/// But `stranding` (`PendPieces::stranding`): the active path alone may then hold one the peer has retired.
#[verifier::opaque]
pub(crate) open spec fn wf_dcids(paths: Paths, peer_cids: PeerCids, stranding: bool) -> bool {
    &&& paths.path(paths.active_spec()).dcid is Some
    &&& forall|q: PathId| #[trigger]
        paths.has(q) ==> (paths.path(q).dcid matches Some(c) ==> used_cid(peer_cids.entries(), c)
        || stranding && q == paths.active_spec() && !peer_has_cid(peer_cids.entries(), c))
}

/// RFC 9001 §4, §4.9: each send context was written exactly what TLS wrote at its level, and every CRYPTO
/// frame logged is its level's bytes; every NEW_CONNECTION_ID frame logged has the token of its ID under the static
/// `key`; and none has a HANDSHAKE_DONE frame before the handshake is complete, `done`; and no Handshake CRYPTO frame logged goes past
/// `sent_h`, what that context counts as sent (api_spec/crypto_log.rs).
#[verifier::opaque]
pub(crate) open spec fn wf_written(log: Seq<SpecOutDatagram>, w: SpecTlsOut, i: Seq<u8>, h: Seq<u8>, key: Seq<u8>, done: bool, sent_h: u64) -> bool {
    &&& w == SpecTlsOut { i, h, key }
    &&& log_crypto(log, w)
    &&& crate::api_spec::crypto_log::log_done(log, done)
    &&& crate::api_spec::crypto_log::crypto_below(log, sent_h as nat)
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

//! The end-to-end theorem's specs (design §5.3, §9.9, §9.10; SC-3): the history `Ev`, the server's view
//! `SpecServer`, the units' relations (`dispatch_ok`, `admitted_ok`, `sent_ok`, `units_frame`), `turn_events_ok`, the
//! conjuncts T1-T6 and `server_ok`, the turn's cost `x_turn` with `X_TURN`, and `MEM_TOTAL`.
//!
//! A history alone does not say which connection a datagram reached: routing depends on the CID table, which
//! evolves with each connection's CID updates, and a peer may migrate (RFC 9000 §9), so no projection by address is
//! sound. `server_ok(h, cfg)` therefore asks for a *run* explaining `h`: the server's views before and after each unit
//! of work, related by the units' relations, ending in a view whose history is `h`. T1-T6 are stated over that run
//! (S19 ruling); each conjunct is opened only by its own reveal lemma (S8 finding 4, S7's question per conjunct).
#[cfg(verus_keep_ghost)]
use crate::units_g::costs::{lemma_x_drain_bound, x_drain};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api::conn::conn_droppable;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api::{qs_count_step, qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_at, qs_reset_step, qs_retire_step, qs_told};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::closes::{closes_ok, lemma_closes};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api::route::{route_step_apply, route_step_remove_conn};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p10a::{
    admission_spec, hs_deadline, initial_of, retry_stamp, retry_token, retry_ttl_us, rfc_retry_packet, token_check, tp_for,
};
#[allow(unused_imports)]
use quic::api_spec::p10a::{Admission, Token};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api::{accept_kept, hs_open, key_carried};
#[allow(unused_imports)]
use quic::conn::MAX_POLL_DGRAMS;
#[allow(unused_imports)]
use quic::datagram::{PathId, MAX_DATAGRAM};
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::tp::rfc_transport_params;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use quic::handshake::local_tp_ok;
use quic::h3_server_api::SendError;
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::{h3s_held_ok, h3s_next_req};
use quic::h3s_event::AppEvent;
use quic::path::MAX_PATHS;
use quic::payload::PacketKind;
use quic::route::{CidUpdate, ConnId, SpecRoute, SpecTable, MAX_CONNS};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::route::find_key;
#[cfg(verus_keep_ghost)]
use quic::route::{header_owner, opens_connection, rfc_past_token};
use quic::codes::MIN_SHORT_PACKET;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::header::{rfc_long_header, LongType, SpecHeader};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::refusal::refusal_of;
#[cfg(verus_keep_ghost)]
use quic::refusal::refusal_code;
use quic::conn::RAND_LEN;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::stateless::{RESET_KEY_LEN, rfc_reset_answer, rfc_reset_dcid};
use quictls::api_spec::qs_step::*;
use quic::api_spec::h3s_view::SpecH3Server;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use tls::config::SpecCertChain;
use h3::message::{SpecRequest, SpecRequestHead, SpecResponse};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::conn::spec_control::{ctrl_preamble, goaway_frames, nonincreasing};
#[cfg(verus_keep_ghost)]
use h3::conn::spec_responses::{empty_response, response_wire};
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use h3::message::http_scheme;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::api_spec::h3_own::rfc_own_status;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use h3::req_head::rfc_request_head;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use h3::request::rfc_request_stream;
#[allow(unused_imports)]
use h3::request::{ReqError, SpecReqEvent};
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use quictls::talked::{all_refused_so, answered, said};
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::handler::spec_answer;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::draws::*;
#[cfg(verus_keep_ghost)]  // a spec and a proof fn: erased in a plain build
use crate::goaway::{goaways_ok, lemma_goaways_ok};
#[cfg(verus_keep_ghost)]
use crate::resets::{lemma_resets_sent, resets_sent};
#[cfg(verus_keep_ghost)]
use crate::said::{lemma_wire_ok, wire_ok};

verus! {

// =====================================================================================================================
// The history (§5.3)
// =====================================================================================================================

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use loader::load::names::spec_names;
/// Where a datagram came from and to (RFC 9000 §9: a path is both): the peer (`b`: family 4 or 6, address with IPv4 mapped,
/// port), the server's own address the peer used, and the link an IPv6 link-local peer is on (0: none). An answer leaves
/// from that address on that link: a client drops one that comes from another.
#[derive(Clone, Copy)]
pub struct Addr {
    pub b: [u8; 19],
    pub local: [u8; 16],
    pub link: [u8; 4],
}

/// What the server runs with: the certificate chains `build_config` checked, our transport parameters (what each
/// accepted connection gets, `tp_for`), their encoding (what TLS sends; `SpecTls::cfg`/`tp`), the Retry token key,
/// and the static key of the stateless reset tokens (`Server::boot` draws both; every unit keeps them, `units_frame`).
pub struct SpecConfig {
    pub chains: Seq<SpecCertChain>,
    pub params: quic::tp::TransportParams,
    pub tp: Seq<u8>,
    pub retry_key: Seq<u8>,
    pub reset_key: Seq<u8>,
}

/// Every `Io` call appends exactly what it saw (§5.3).
pub enum Ev {
    Recv { now: u64, from: Addr, bytes: Seq<u8> },
    Sent { now: u64, to: Addr, bytes: Seq<u8>, ok: bool },
    /// A turn's clock read. `slept`: the turn waited for a datagram first, at most until the time given (`Some(None)`: with
    /// no limit); `None`: it did not wait.
    Clock { read: u64, now: u64, slept: Option<Option<u64>> },
    Rand { bytes: Seq<u8> },
    Start { cfg: SpecConfig },
    DfRequested { ok: bool },
    /// The operator's request to stop (SIGTERM or SIGINT, `shell::host`).
    Stop,
}

/// The most bytes one `recv` returns, and the most datagrams one `transmit` unit sends (its polls end sooner: `polled_out`).
pub const MAX_RECV: usize = 65535;

pub const MAX_POLLS: usize = 1024;

/// The handshakes in progress at which a client Initial with a valid Retry token is refused (`allowed_refuse_err`,
/// RFC 9000 §5.2.2); one without is sent a Retry from `retry_hs_at()` on (`initial_ok`).
pub const RETRY_THRESHOLD: usize = 64;

// =====================================================================================================================
// The server's view
// =====================================================================================================================

/// One connection slot: its view, its `mem_len`, the peer addresses of its paths, and the time it was accepted.
pub struct SpecSlot {
    pub q: SpecQuicServer,
    pub mem: nat,
    pub addrs: Map<PathId, Addr>,
    pub started: u64,
}

/// The server's view (`Units::view`): the slots by connection id, the route table, the timer index (each slot's
/// deadline), the backlog ring, the clock, the history, and `size()` (T8's `n`).
pub struct SpecServer {
    pub cfg: SpecConfig,
    pub slots: Map<ConnId, SpecSlot>,
    pub route: SpecTable,
    pub timers: Map<ConnId, u64>,
    pub backlog: Seq<ConnId>,
    pub last_now: u64,
    pub hist: Seq<Ev>,
    pub size: nat,
    /// The operator asked the server to stop (`Ev::Stop`): from then on no connection is accepted (`admitted_ok`).
    pub stop: bool,
}

/// A unit of work `turn` dispatches (§9.2's `Units` methods).
pub enum Unit {
    Datagram { d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand },
    Timer { now: u64, rnd: SpecRand },
    Pump { now: u64, rnd: SpecRand },
    Transmit { slot: ConnId, now: u64 },
    /// An `Io` observation `turn` or `boot` records (`Clock`, `Rand`, `DfRequested`): only the history and the clock
    /// move (`observe_ok`).
    Observe { e: Ev },
    /// One of the shell's own calls on slot `c` after a unit's main step (`slot_step`): CID updates polled, a
    /// response or body piece sent, the connection retired, or the slot removed once droppable (teardown). The
    /// history does not move.
    Slot { c: ConnId },
    /// A due timer or a backlog step `turn` left for a later turn because its pool held no fresh CIDs to draw
    /// (SCT-R10, `starved`), or the redraw its work's unit armed, left due because the part of the pool it would draw
    /// from holds a bad candidate (`spare_bad`, `server::serve_again`): nothing moves.
    Deferred { pool: Seq<u8> },
    /// A datagram dropped for that reason (UDP loss, RFC 9000 §12.2's datagrams carry no delivery promise): its
    /// receipt is recorded, nothing else moves.
    Dropped { d: Seq<u8>, from: Addr, now: u64, pool: Seq<u8> },
    /// A server asked to stop parts with slot `c`'s client (`part_step`): it says so (`end` false: h3's GOAWAY) or ends
    /// the connection.
    Part { c: ConnId, end: bool, now: u64 },
    /// Connection `c` is told that the datagram `d` is a Stateless Reset of its own, though its first bytes named another
    /// connection, whose unit took none of it (RFC 9000 §10.3.1; `told_token`). The history does not move: `d`'s receipt is
    /// that unit's.
    Told { c: ConnId, d: Seq<u8>, from: Addr, now: u64 },
}

/// The connection is told that the server is stopping (RFC 9114 §5.2), or ended (H3_NO_ERROR): with `end`, or when its h3
/// has not started, so that no request of its was taken, it is ended. One that is over already is only that: it gets no GOAWAY.
/// It is ended only after it was told.
pub open spec fn part_step(a: SpecQuicServer, end: bool, now: u64, b: SpecQuicServer) -> bool {
    ||| !end && a.h3s.started && conn_open(a) && exists|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(a, b, ev)
    ||| (end || !a.h3s.started || !conn_open(a)) && (end ==> qs_told(a)) && qs_end_step(a, b, now)
}

pub open spec fn conn_open(q: SpecQuicServer) -> bool {
    q.v_conn_spec().v_phase_spec() is Open
}

/// What a server asked to stop keeps from view `a` to `b`: it still is, it has no new connection, a client that was told
/// stays told, and a connection that ended stays ended. And of any server, that no more is left of one that ended
/// (`dropped::left_kept`).
#[verifier::opaque]
pub open spec fn told_kept(a: SpecServer, b: SpecServer) -> bool {
    &&& crate::dropped::left_kept(a, b)
    &&& a.stop ==> b.stop && forall|c: ConnId| #[trigger] b.slots.contains_key(c) ==> {
        &&& a.slots.contains_key(c)
        &&& qs_told(a.slots[c].q) ==> qs_told(b.slots[c].q)
        &&& !conn_open(a.slots[c].q) ==> !conn_open(b.slots[c].q)
    }
}

/// The server was asked to stop, and no connection is left open.
pub open spec fn all_ended(s: SpecServer) -> bool {
    s.stop && forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> !conn_open(s.slots[c].q)
}

/// One recorded `Io` observation (§5.3: every `Io` call appends exactly what it saw; §5.5 item 4 for the DF
/// request): a clock read moves `last_now` to the monotone `max(last_now, read)`, which is its `now`; a random pool or
/// the DF request's result changes nothing else. Every other part of the view is unchanged. A clock read after a wait says so, and
/// the server waited only with nothing to do (`requests::at_rest`, clause E2), every connection's own invariants kept.
pub open spec fn observe_ok(old: SpecServer, e: Ev, new: SpecServer) -> bool {
    &&& match e {
        Ev::Clock { read, now, slept } => read < crate::io::CLOCK_END && now == (if read > old.last_now { read } else { old.last_now }) && new.last_now == now && (slept
            is Some ==> crate::requests::at_rest(old) && crate::dropped::slots_sound(old)),
        Ev::Rand { .. } => new.last_now == old.last_now,
        Ev::DfRequested { .. } => new.last_now == old.last_now,
        Ev::Stop => new.last_now == old.last_now,
        _ => false,
    }
    &&& new == SpecServer { hist: old.hist.push(e), last_now: new.last_now, stop: old.stop || e is Stop, ..old }
}

/// The two rings hold the same slots but for `slot`.
#[verifier::opaque]
pub open spec fn backlog_kept(a: Seq<ConnId>, b: Seq<ConnId>, slot: Option<ConnId>) -> bool {
    forall|c: ConnId| slot != Some(c) ==> (#[trigger] b.contains(c) <==> a.contains(c))
}

/// The frame of a unit touching `slot` (Review Focus 2): every other slot keeps its view, `mem_len`, addresses,
/// timer and place in the backlog; with `None`, every slot does. The clock and the configuration stay.
pub open spec fn units_frame(old: SpecServer, new: SpecServer, slot: Option<ConnId>) -> bool {
    &&& forall|c: ConnId| slot != Some(c) ==> (#[trigger] new.slots.contains_key(c) <==> old.slots.contains_key(c))
    &&& forall|c: ConnId|
        slot != Some(c) && #[trigger] old.slots.contains_key(c) ==> new.slots[c] == old.slots[c]
    &&& forall|c: ConnId| slot != Some(c) ==> (#[trigger] new.timers.contains_key(c) <==> old.timers.contains_key(c))
    &&& forall|c: ConnId| slot != Some(c) && #[trigger] old.timers.contains_key(c) ==> new.timers[c] == old.timers[c]
    &&& new.backlog == old.backlog || backlog_kept(old.backlog, new.backlog, slot)
    &&& new.cfg == old.cfg
    &&& new.last_now == old.last_now
    &&& new.stop == old.stop
}

/// Handshakes in progress: slots whose connection has not completed.
pub open spec fn handshakes(s: SpecServer) -> Set<ConnId> {
    s.slots.dom().filter(|c: ConnId| slot_in_handshake(s.slots, c))  // rfc-quantity: s.slots: the server's connections; RFC 9000 §5.2.2 lets a server refuse a new one on any ground, its load among them
}

/// Slot `c`'s connection is in its handshake.
pub open spec fn slot_in_handshake(m: Map<ConnId, SpecSlot>, c: ConnId) -> bool {
    in_handshake(
        m[  // rfc-quantity: m[ c] .q: connection c of the server's (RFC 9000 §5.2.2 lets a server refuse a new connection on any ground: its load is its own measure)
        c]  // rfc-quantity: c: one of the server's connections (RFC 9000 §5.2.2: the load is the server's own measure)
        .q,
    )
}

/// The connection's handshake is not confirmed: its 1-RTT keys are not live (RFC 9001 §4.1.1).
pub open spec fn in_handshake(q: SpecQuicServer) -> bool {
    !SpecQuicServer::v_conn_spec(
        &q,  // rfc-quantity: q: the connection's QUIC state (RFC 9001 §4.1.1: its 1-RTT keys mark the handshake's completion)
    ).v_live(PacketKind::OneRtt)  // rfc-quantity: (..).v_live(PacketKind::OneRtt): 1-RTT keys installed, which RFC 9001 §4.1.1 ties to the handshake's completion
}

/// The path `from` takes on slot `c`: one it already has, or a free one (aud-s6: at most MAX_PATHS). Its address is held iff
/// the path is the connection's after the step: a datagram no packet of which opened leaves no trace here (RFC 9000 §9;
/// docs/rca/2026-12-24-slot-before-open.md; `slot_paths::lemma_slots_on_paths`). None, if the datagram came to another address of
/// the server's than the connection's (`elsewhere`).
pub open spec fn path_of(old: SpecSlot, from: Addr, path: PathId, new: SpecSlot) -> bool {
    &&& path < MAX_PATHS
    &&& !elsewhere(old, from)
    &&& old.addrs.contains_key(path) ==> old.addrs[path] == from
    &&& !old.addrs.contains_key(path) ==> forall|q: PathId| #[trigger] old.addrs.contains_key(q) ==> old.addrs[q] != from
    &&& new.addrs == if quic::api_spec::conn_paths::conn_paths(new.q.v_conn_spec()).contains(path) {
        old.addrs.insert(path, from)
    } else {
        old.addrs
    }
}

/// Every path of slot `s` is taken by an address other than `from` (aud-s6): a datagram from a further address has
/// no path to take, and is dropped.
pub open spec fn paths_full(s: SpecSlot, from: Addr) -> bool {
    forall|p: PathId| p < MAX_PATHS ==> #[trigger] s.addrs.contains_key(p) && s.addrs[p] != from
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.6
//# Migrating a connection to a new server address mid-connection is not
//# supported by the version of QUIC specified in this document.
/// The datagram came to another address of the server's than the one slot `s`'s connection began at (path 0). An answer leaves from
/// where the datagram came to, so taking it would move the connection's packets to a new local address (master clause `stays_home`).
pub open spec fn elsewhere(s: SpecSlot, from: Addr) -> bool {
    s.addrs.contains_key(0) && s.addrs[0].local != from.local
}

/// Slot `s` has no path for a datagram from `from`, which is dropped.
pub open spec fn shut_out(s: SpecSlot, from: Addr) -> bool {
    elsewhere(s, from) || paths_full(s, from)
}

/// The Destination Connection ID of datagram `d`, by which the table routed it to connection `q`, is `q`'s own: a draw of its, or the
/// client's first while the connection keeps that (`quictls::drawn::own_id`).
#[verifier::opaque]
pub open spec fn names_own(q: SpecQuicServer, d: Seq<u8>) -> bool {
    match quic::header::rfc_header(d, quic::cid::LOCAL_CID_LEN as nat) {
        Some(quic::header::SpecHeader::Long { dcid, .. }) => quictls::drawn::own_id(q, dcid),
        Some(quic::header::SpecHeader::Short { dcid, .. }) => quictls::drawn::own_id(q, dcid),
        _ => false,
    }
}

/// `c` keeps the datagram for later as `stash_after` says, but where the datagram bears another connection's token: that one
/// is checked for, and `c` keeps none (RFC 9000 §10.3.1: the check is due when the datagram cannot be decrypted; RFC 9001
/// §5.7: keeping it is optional).
#[verifier::opaque]
pub open spec fn kept_unless_told(old: SpecServer, c: ConnId, d: Seq<u8>, from: Addr, path: PathId, now: u64, rnd: SpecRand,
    new: SpecQuicServer, ev: Seq<AppEvent>) -> bool {
    if crate::told_token::told_pair(old, d, from) is Some {
        new.stash is None
    } else {
        quictls::api_spec::qs_step::stash_kept(old.slots[c].q, d, path, now, rnd, new, ev)
    }
}

/// The datagram unit's slot step when the route names existing connection `c` (RFC 9000 §5.2): `receive` on its
/// path; the slot's timer may move; every other slot is framed.
pub open spec fn delivered(old: SpecServer, c: ConnId, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer) -> bool {
    &&& old.slots.contains_key(c) && new.slots.contains_key(c)
    &&& exists|path: PathId, ev: Seq<AppEvent>|
        path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(
            old.slots[c].q,
            d,
            path,
            now,
            rnd,
            new.slots[c].q,
            ev,
        )
            && kept_unless_told(old, c, d, from, path, now, rnd, new.slots[c].q, ev)
    &&& names_own(old.slots[c].q, d)
    &&& new.slots[c].started == old.slots[c].started
    &&& units_frame(old, new, Some(c))
}

/// What the token of client Initial `d` from `from` is at time `t` (`token_check`).
pub open spec fn token_of(s: SpecServer, d: Seq<u8>, from: Addr, t: u64) -> Token<Seq<u8>> {
    token_check(s.cfg.retry_key, initial_of(d)->Some_0.2, from.b@, t)
}

/// The original DCID a valid token carries (`token_of`).
pub open spec fn token_od(s: SpecServer, d: Seq<u8>, from: Addr, t: u64) -> Option<Seq<u8>> {
    match token_of(s, d, from, t) {
        Token::Valid(o) => Some(o),
        _ => None,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1.3
//# When a server receives an Initial packet with an address validation
//# token, it MUST attempt to validate the token, unless it has already
//# completed address validation.
/// What `AdmissionApi::decide` answers for client Initial `d` (`admission_spec`): on the handshakes in progress, the
/// slots in use, and what its token is (`token_of`). A token that is not ours counts as none (§8.1.3).
pub open spec fn initial_adm(s: SpecServer, d: Seq<u8>, from: Addr, now: u64) -> Admission {
    admission_spec(handshakes(s).len(), s.slots.dom().len(), MAX_CONNS as nat, token_of(s, d, from, now))
}

/// The Source Connection ID of a Retry sent with random input `rnd`: its first CID range (`cand(pool, 0)`).
pub open spec fn retry_scid(rnd: SpecRand) -> Seq<u8> {
    rnd.conn.subrange(0, 8)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-17.2.5.1
//# This value MUST NOT be equal to the Destination
//# Connection ID field of the packet sent by the client.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-17.2.5.1
//# A server MUST NOT send more than one Retry
//# packet in response to a single UDP datagram.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
//# Prior to validating the client address, servers MUST NOT send more
//# than three times as many bytes as the number of bytes they have
//# received.
/// A Retry in answer to client Initial `d`: no state kept, one datagram sent to `from`, the Retry packet
/// (`rfc_retry_packet`) to the client's SCID from our new `retry_scid`, its token bound to `from` and the client's DCID
/// under the server's key. The new SCID is not the client's DCID and no connection of ours has it, so the Initial that
/// answers the Retry comes back here; the packet is no longer than `d`. The client's DCID is no ID that a connection of ours issued.
pub open spec fn retry_sent(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer) -> bool {
    let recv = old.hist.push(Ev::Recv { now, from, bytes: d });
    let (dcid, scid, _) = initial_of(d)->Some_0;
    let e = (retry_stamp(now) + retry_ttl_us()) as u64;
    &&& units_frame(old, new, None) && new.slots == old.slots
    &&& unissued(old, dcid)
    &&& retry_scid(rnd) != dcid && find_key(old.route.cids, retry_scid(rnd)) is None && unissued(old, retry_scid(rnd))
    &&& new.hist.len() == recv.len() + 1 && new.hist.take(recv.len() as int) == recv
    &&& new.hist.last() matches Ev::Sent { now: t, to, bytes, .. } && t == now && to == from && bytes == rfc_retry_packet(
        scid,
        retry_scid(rnd),
        retry_token(old.cfg.retry_key, e, from.b@, dcid),
        dcid,
    ) && bytes.len() <= d.len()
}

/// The random input `accept` is given: the draw, with the server's reset key in the bytes the connection takes its own
/// from (`quictls::api::lemma_accept_kept`; no CID range is among them). So every connection makes its tokens with the
/// one static key, and the token of a connection ID outlives its connection (RFC 9000 §10.3.2).
pub open spec fn rand_keyed(rnd: SpecRand, key: Seq<u8>) -> SpecRand {
    SpecRand {
        conn: Seq::new(
            RAND_LEN as nat,
            |i: int|
                if 8 <= i < 24 {
                    key[i - 8]
                } else {
                    rnd.conn[i]
                },
        ),
        ..rnd
    }
}

/// The key the connection takes is `key`.
pub proof fn lemma_rand_keyed(rnd: SpecRand, key: Seq<u8>)
    requires
        key.len() == RESET_KEY_LEN,
    ensures
        rand_keyed(rnd, key).conn.subrange(8, 24) == key,
{
    assert(rand_keyed(rnd, key).conn.subrange(8, 24) =~= key);
}

/// A new slot for client Initial `d` on path 0, its connection `accept`'s; after a Retry its transport parameters name
/// the original DCID the token carried (`tp_for`, RFC 9000 §7.3).
pub open spec fn accepted(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer) -> bool {
    &&& new.hist == old.hist.push(Ev::Recv { now, from, bytes: d })
    &&& old.cfg.reset_key.len() == RESET_KEY_LEN
    &&& exists|c: ConnId, tp: quic::tp::TransportParams, ev: Seq<AppEvent>|
        new.slots.contains_key(c) && !old.slots.contains_key(c) && tp_for(tp, old.cfg.params, token_od(old, d, from, now))
            && #[trigger] accepted_ok(d, 0, now, rand_keyed(rnd, old.cfg.reset_key), tp, Some(new.slots[c].q), ev)
            && new.slots[c].q.tls.cfg == old.cfg.chains && new.slots[c].addrs
            == Map::empty().insert(0, from) && new.slots[c].started == now && units_frame(old, new, Some(c))
}

/// The connection refused `d` (`accept` returned none: `allowed_accept_err`), and not for the server's own transport
/// parameters, which are ones it can run.
pub open spec fn accept_refused(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand) -> bool {
    exists|tp: quic::tp::TransportParams, ev: Seq<AppEvent>|
        tp_for(tp, old.cfg.params, token_od(old, d, from, now)) && local_tp_ok(tp@) && #[trigger] accepted_ok(
            d,
            0,
            now,
            rand_keyed(rnd, old.cfg.reset_key),
            tp,
            None,
            ev,
        )
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1.2
//# In response to processing an Initial packet containing a token that
//# was provided in a Retry packet, a server cannot send another Retry
//# packet; it can only refuse the connection or permit it to proceed.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1.4
//# If the client IP address has changed, the
//# server MUST adhere to the anti-amplification limit; see Section 8.
/// Client Initial `d` answered with a close and no connection: no state kept, one datagram sent to `from`, the
/// CONNECTION_CLOSE of `refusal_of` (INVALID_TOKEN for a token of ours that is no longer good, else CONNECTION_REFUSED),
/// no longer than `d`.
pub open spec fn refused_sent(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, new: SpecServer) -> bool {
    let recv = old.hist.push(Ev::Recv { now, from, bytes: d });
    &&& units_frame(old, new, None) && new.slots == old.slots
    &&& new.hist.len() == recv.len() + 1 && new.hist.take(recv.len() as int) == recv
    &&& new.hist.last() is Sent && refused_close(old, d, from, now, new.hist.last())
}

/// `e` is the close that `refused_sent` sends.
#[verifier::opaque]
pub open spec fn refused_close(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, e: Ev) -> bool {
    &&& unissued(old, initial_of(d)->Some_0.0)
    &&& e matches Ev::Sent { now: t, to, bytes, .. } && t == now && to == from && bytes == refusal_of(
        d,
        token_of(old, d, from, now) is Stale,
    ) && bytes.len() <= d.len()
}

/// `dispatch_ok`'s clause for a client Initial that matches no connection, decided by `initial_adm` before any
/// connection is made: refused with a close (`refused_sent`: the table full, or a token of ours that has expired or was
/// sent to another address), answered with a Retry, or a new slot (or refused, under `allowed_refuse_err` with a close,
/// or by the connection with nothing). A stopping server refuses every one with a close.
pub open spec fn initial_ok(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer) -> bool {
    let quiet = units_frame(old, new, None) && new.slots == old.slots && new.hist == old.hist.push(
        Ev::Recv { now, from, bytes: d },
    );
    if old.stop {
        refused_sent(old, d, from, now, new)
    } else {
        match initial_adm(old, d, from, now) {
            Admission::Refuse => refused_sent(old, d, from, now, new) && (allowed_refuse_err(old) || token_of(old, d, from, now) is Stale),
            Admission::Retry => retry_sent(old, d, from, now, rnd, new),
            Admission::New => accepted(old, d, from, now, rnd, new) || refused_sent(old, d, from, now, new) && allowed_refuse_err(old)
                || quiet && accept_refused(old, d, from, now, rnd),
        }
    }
}

/// Connection `q` answers to the ID `x`: `x` is one of those it keeps, or of its draws, which are what the datagrams it sent give the client
/// (`quic::conn::packet_drawn`), or the client's own first choice while that names it.
pub open spec fn holds_id(q: SpecQuicServer, x: Seq<u8>) -> bool {
    ||| quictls::api::qs_issued(q).contains(x)
    ||| quictls::drawn::draws_of(q).contains(x)
    ||| quictls::drawn::first_held(q, x)
}

/// No connection of the server's has the connection ID `x`.
pub open spec fn unissued(s: SpecServer, x: Seq<u8>) -> bool {
    forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> !holds_id(s.slots[c].q, x)
}

/// No two connections have one ID.
#[verifier::opaque]
pub open spec fn ids_own(s: SpecServer) -> bool {
    forall|c: ConnId, d: ConnId, x: Seq<u8>| #![trigger holds_id(s.slots[c].q, x), holds_id(s.slots[d].q, x)]
        s.slots.contains_key(c) && s.slots.contains_key(d) && c != d && holds_id(s.slots[c].q, x) ==> !holds_id(s.slots[d].q, x)
}

/// Each ID a connection has leads to it: a datagram that names a connection by any of them reaches it (RFC 9000 §5.2).
#[verifier::opaque]
pub open spec fn routes_held(s: SpecServer) -> bool {
    forall|c: ConnId, x: Seq<u8>| s.slots.contains_key(c) && #[trigger] holds_id(s.slots[c].q, x) ==> find_key(s.route.cids, x) == Some(c)
}

/// Each connection has given the table the reset token of every ID of its client's that it has sent with and not retired, and of no other: none waits
/// for a poll of its updates (docs/rca/2026-12-25-token-before-use.md).
#[verifier::opaque]
pub open spec fn tokens_synced(s: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> s.slots[c].q.v_conn_spec().v_tokens_in_sync()
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3
//# An endpoint that receives packets that it cannot process sends a
//# packet in the following layout (see Section 1.3):
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-11
//# A stateless reset MUST NOT be used by an endpoint
//# that has the state necessary to send a frame on the connection.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-21.11
//# More generally, servers MUST NOT generate a stateless
//# reset if a connection with the corresponding connection ID could be
//# active on any endpoint using the same static key.
/// `dispatch_ok`'s clause for a datagram that names no connection and opens none. A Stateless Reset goes out exactly
/// when the datagram has a short header and at least 22 bytes (`rfc_reset_answer`; what it is, `theorem_reset_answer`):
/// one datagram to `from`, whose token is the one the static key gives the datagram's Destination Connection ID; no
/// connection of the server's has issued that ID, retired ones included, and no other process has the key. No state
/// moves. Its unpredictable bits are `rnd.tls`, bytes `Io::random` gave this turn for its work (`unit_turn`, `lemma_reset_drawn`).
pub open spec fn unmatched_ok(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer) -> bool {
    let recv = old.hist.push(Ev::Recv { now, from, bytes: d });
    &&& units_frame(old, new, None) && new.slots == old.slots
    &&& match rfc_reset_answer(old.cfg.reset_key, d, rnd.tls) {
        Some(p) => {
            &&& unissued(old, rfc_reset_dcid(d)->Some_0)
            &&& new.hist.len() == recv.len() + 1 && new.hist.take(recv.len() as int) == recv
            &&& new.hist.last() matches Ev::Sent { now: t, to, bytes, .. } && t == now && to == from && bytes == p
        },
        None => new.hist == recv,
    }
}

/// A client knows the token of a reset it is sent: when `q`, a connection of the server's (`slot_from`), had issued the
/// connection ID the datagram names, its `i`th, the reset's last 16 bytes are the token that ID was issued with.
pub proof fn theorem_reset_known(q: SpecQuicServer, key: Seq<u8>, d: Seq<u8>, r: Seq<u8>, i: int)
    requires
        quictls::api::qs_resets_with(q, key),
    ensures
        issued_tail(q, d, rfc_reset_answer(key, d, r), i),
{
    if let Some(p) = rfc_reset_answer(key, d, r) {
        let e = q.v_conn_spec().cids.local_cids.ever_spec();
        if 0 <= i < e.len() {
            quictls::api::lemma_issued_token(q, key, i);
            quic::stateless::lemma_reset_token_len(key, rfc_reset_dcid(d)->Some_0);
            assert(p.subrange(p.len() - 16, p.len() as int) =~= quic::stateless::rfc_reset_token(
                key,
                rfc_reset_dcid(d)->Some_0,
            ));
        }
    }
}

/// `theorem_reset_known`'s statement for the reset `a` answering `d`.
pub open spec fn issued_tail(q: SpecQuicServer, d: Seq<u8>, a: Option<Seq<u8>>, i: int) -> bool {
    let e = q.v_conn_spec().cids.local_cids.ever_spec();
    a matches Some(p) ==> 0 <= i < e.len() && e[i].0@ == rfc_reset_dcid(d)->Some_0 ==> p.subrange(
        p.len() - 16,
        p.len() as int,
    ) == e[i].1@
}

/// A path of slot `s` has the address `from`: the client of its connection was seen there.
#[verifier::opaque]
pub open spec fn holds_addr(s: SpecSlot, from: Addr) -> bool {
    exists|p: PathId| #[trigger] s.addrs.contains_key(p) && s.addrs[p] == from
}

/// Datagram `d` from `from` is a Stateless Reset for the connection of slot `s`: its last 16 bytes are the token of an ID that the
/// connection sent with on a path whose address is `from` (RFC 9000 §10.3.1).
#[verifier::opaque]
pub open spec fn takes_token(s: SpecSlot, d: Seq<u8>, from: Addr) -> bool {
    exists|p: PathId| #[trigger] s.addrs.contains_key(p) && s.addrs[p] == from && s.q.h3s.conn.v_reset_matches_on(
        d.subrange(d.len() - 16, d.len() as int),
        p,
    )
}

/// Slot `j` holds a connection that takes `d` from `from` as its Stateless Reset.
pub open spec fn taker(old: SpecServer, d: Seq<u8>, from: Addr, j: ConnId) -> bool {
    old.slots.contains_key(j) && takes_token(old.slots[j], d, from)
}

/// ... and no slot before it does.
pub open spec fn first_taker(old: SpecServer, d: Seq<u8>, from: Addr, j: ConnId) -> bool {
    taker(old, d, from, j) && forall|i: ConnId| i < j ==> !#[trigger] taker(old, d, from, i)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# The endpoint
//# identifies a received datagram as a Stateless Reset by comparing the
//# last 16 bytes of the datagram with all stateless reset tokens
//# associated with the remote address on which the datagram was
//# received.
/// Where the shell takes datagram `d` from `from`: as the table says (`route_spec`), but a reset token counts only for the address
/// that the ID of it was sent to (`takes_token`). Where the datagram names no connection ID of ours and the table's connection does
/// not take it, or the table has no connection for its end, the first connection that takes it gets it (`token_owner`: two clients
/// may give one token, and the table keeps one of them, and only until that one retires it or ends); with none, the datagram goes on
/// past the token's rule: a new connection, Version Negotiation or nobody's (`rfc_past_token`).
pub open spec fn shell_route(old: SpecServer, d: Seq<u8>, from: Addr) -> SpecRoute {
    match route_spec(old.route, d) {
        SpecRoute::Existing(c) => SpecRoute::Existing(c),
        SpecRoute::Reset(c) if !old.slots.contains_key(c) || takes_token(old.slots[c], d, from) => SpecRoute::Reset(c),
        _ => match token_owner(old, d, from) {
            Some(j) if d.len() >= MIN_SHORT_PACKET && old.slots.contains_key(j) => SpecRoute::Reset(j),
            _ => rfc_past_token(d),
        },
    }
}

/// The first slot that takes `d` from `from` as its Stateless Reset, if one does.
#[verifier::opaque]
pub open spec fn token_owner(old: SpecServer, d: Seq<u8>, from: Addr) -> Option<ConnId> {
    if exists|j: ConnId| first_taker(old, d, from, j) {
        Some(choose|j: ConnId| first_taker(old, d, from, j))
    } else {
        None
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.1
//# The endpoint
//# identifies a received datagram as a Stateless Reset by comparing the
//# last 16 bytes of the datagram with all stateless reset tokens
//# associated with the remote address on which the datagram was
//# received.
/// The candidate's step was taken on the path of slot `s` that has the address it came from, so it was compared with the tokens of
/// that path's IDs alone (`qs_reset_at`).
pub open spec fn reset_on_path(s: SpecSlot, from: Addr, tail: Seq<u8>, now: u64, q: SpecQuicServer, ev: Seq<AppEvent>) -> bool {
    exists|path: PathId| #[trigger] s.addrs.contains_key(path) && s.addrs[path] == from && qs_reset_at(s.q, tail, path, now, q, ev)
}

/// T1's per-datagram clause (`dispatch_ok`): the route spec over the table as it was decides the branch (`shell_route`).
/// - Existing(c): delivered to `c` (a CID that names no slot is dropped: the table and slots move together).
/// - NewInitial: by its admission (`initial_ok`): a new slot, a Retry, a close, or nothing.
/// - VersionNegotiation(v): no state; the answer `v` goes out in the same unit (`Sent` with `v`'s bytes).
/// - Reset(c): the candidate goes to `c` (`on_reset_candidate`, RFC 9000 §10.3.1), if a path of `c`'s has the address it came from.
/// - Drop: a Stateless Reset, or nothing (`unmatched_ok`).
pub open spec fn dispatch_ok(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer) -> bool {
    let recv = old.hist.push(Ev::Recv { now, from, bytes: d });
    // (a): the main step leaves the table; only the shell's CID polls and removals move it (`slot_step`)
    &&& new.route == old.route
    &&& match shell_route(old, d, from) {
        // the table names only slots there are, and the datagram's own unit frees none
        SpecRoute::Existing(c) => new.hist == recv && old.slots.contains_key(c) && new.slots.contains_key(c)
            && (delivered(old, c, d, from, now, rnd, new) || (shut_out(old.slots[c], from) && units_frame(old, new, None)
            && new.slots == old.slots)),
        SpecRoute::NewInitial => initial_ok(old, d, from, now, rnd, new),
        SpecRoute::VersionNegotiation(v) => units_frame(old, new, None) && new.slots == old.slots && new.hist.len()
            == recv.len() + 1 && new.hist.take(recv.len() as int) == recv && (new.hist.last() matches Ev::Sent {
            now: t,
            to,
            bytes,
            ..
        } && t == now && to == from && bytes == v),
        SpecRoute::Reset(c) => new.hist == recv && if old.slots.contains_key(c) {
            new.slots.contains_key(c) && units_frame(old, new, Some(c)) && new.slots[c].addrs == old.slots[c].addrs
                && new.slots[c].started == old.slots[c].started && exists|ev: Seq<AppEvent>| #[trigger]
                qs_reset_step(
                old.slots[c].q,
                d.subrange(d.len() - 16, d.len() as int),
                now,
                new.slots[c].q,
                ev,
            ) && h3s_held_ok(
                new.slots[c].q.h3s,
            ) && accept_kept(old.slots[c].q, new.slots[c].q) && key_carried(old.slots[c].q, new.slots[c].q) && reset_on_path(
                old.slots[c],
                from,
                d.subrange(d.len() - 16, d.len() as int),
                now,
                new.slots[c].q,
                ev,
            )
        } else {
            units_frame(old, new, None) && new.slots == old.slots
        },
        SpecRoute::Drop => unmatched_ok(old, d, from, now, rnd, new),
    }
}

/// A refusal is `initial_ok`'s: the server stops, its admission refuses, or `allowed_refuse_err`.
#[verifier::spinoff_prover]
proof fn lemma_refused_initial(v0: SpecServer, s1: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand)
    requires
        refused_sent(v0, d, from, now, s1),
        v0.stop || initial_adm(v0, d, from, now) is Refuse && (allowed_refuse_err(v0) || token_of(v0, d, from, now) is Stale)
            || initial_adm(v0, d, from, now) is New && allowed_refuse_err(v0),
    ensures
        initial_ok(v0, d, from, now, rnd, s1),
{
    hide(initial_adm);
    hide(token_of);
    hide(accept_refused);
    hide(accepted);
    hide(retry_sent);
    hide(allowed_refuse_err);
    reveal(refused_close);
}

/// The shell takes a datagram for a new connection only where its DCID is nobody's and it is an Initial that may open one.
pub proof fn lemma_new_initial(s: SpecServer, d: Seq<u8>, from: Addr)
    requires
        shell_route(s, d, from) == SpecRoute::NewInitial,
    ensures
        fresh_initial(d, s.route),
{
}

/// An Initial that may open a connection, whose DCID is nobody's.
pub open spec fn fresh_initial(d: Seq<u8>, t: SpecTable) -> bool {
    let h = quic::header::rfc_header(d, quic::cid::LOCAL_CID_LEN as nat);
    header_owner(h, t) is None && opens_connection(d, h)
}

/// A datagram routed as a new connection is an Initial, with IDs of at most 20 bytes.
#[verifier::spinoff_prover]
pub proof fn lemma_initial_ids(d: Seq<u8>, t: SpecTable)
    requires
        fresh_initial(d, t),
    ensures
        initial_of(d) matches Some((dcid, scid, _)) && dcid.len() <= 20 && scid.len() <= 20,
        d.len() >= quic::codes::MIN_INITIAL_DATAGRAM,
{
    let h = quic::header::rfc_header(d, quic::cid::LOCAL_CID_LEN as nat);
    assert(d.len() > 0 && d[0] & 0x80u8 != 0);
    assert(h == quic::header::rfc_long_header(d));
    quic::protect::lemma_header_bounds(d);
    crate::units_g::routes::lemma_od_fresh(d, t);
}

/// A Retry is no refusing close: their first bytes differ.
#[verifier::spinoff_prover]
pub proof fn lemma_retry_not_refused(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer)
    requires
        shell_route(old, d, from) == quic::route::SpecRoute::NewInitial,
        retry_sent(old, d, from, now, rnd, new),
    ensures
        !refused_sent(old, d, from, now, new),
{
    hide(route_spec);
    reveal(refused_close);
    lemma_new_initial(old, d, from);
    lemma_initial_ids(d, old.route);
    let (dcid, scid, _) = initial_of(d)->Some_0;
    let e = (retry_stamp(now) + retry_ttl_us()) as u64;
    let x = rfc_retry_packet(scid, retry_scid(rnd), retry_token(old.cfg.retry_key, e, from.b@, dcid), dcid);
    assert(x[0] == 0xf0u8);
    crate::refusal::lemma_rfc_refusal_first(dcid, scid, refusal_code(token_of(old, d, from, now) is Stale));
    assert(0xf0u8 & 0xf0u8 != 0xc0u8) by (bit_vector);
}

/// A new connection's Retry goes to a datagram without a token of ours: every other answer of `initial_ok`'s is a close,
/// which a Retry is not, or nothing, or a connection.
#[verifier::spinoff_prover]
pub proof fn lemma_retry_token(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer)
    requires
        initial_ok(old, d, from, now, rnd, new),
        retry_sent(old, d, from, now, rnd, new),
        !refused_sent(old, d, from, now, new),
    ensures
        token_of(old, d, from, now) is NotOurs,
{
    hide(accept_refused);
    let recv = old.hist.push(Ev::Recv { now, from, bytes: d });
    assert(new.hist.len() == recv.len() + 1);
}

/// What became of a client's Initial (`initial_ok`): nothing, a connection, a close, or a Retry.
#[verifier::spinoff_prover]
pub proof fn lemma_initial_cases(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer)
    requires
        initial_ok(old, d, from, now, rnd, new),
    ensures
        new.hist == old.hist.push(Ev::Recv { now, from, bytes: d }) && new.slots == old.slots && units_frame(old, new, None)
            || accepted(old, d, from, now, rnd, new) || refused_sent(old, d, from, now, new) || retry_sent(old, d, from, now, rnd, new),
        new.last_now == old.last_now,
{
    hide(accept_refused);
    hide(initial_adm);
    hide(token_of);
    hide(allowed_refuse_err);
    reveal(refused_close);
}

/// No slot made: `admitted_ok`.
proof fn lemma_refused_admitted(v0: SpecServer, s1: SpecServer)
    requires
        s1.slots == v0.slots,
        v0.slots.dom().len() <= MAX_CONNS,
    ensures
        admitted_ok(v0, s1),
{
}

/// A new connection's `initial_ok` with the table kept is `dispatch_ok`.
#[verifier::spinoff_prover]
proof fn lemma_new_dispatch(v0: SpecServer, s1: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand)
    requires
        shell_route(v0, d, from) == quic::route::SpecRoute::NewInitial,
        s1.route == v0.route,
        initial_ok(v0, d, from, now, rnd, s1),
    ensures
        dispatch_ok(v0, d, from, now, rnd, s1),
{
    hide(initial_ok);
    hide(route_spec);
    hide(delivered);
    hide(unmatched_ok);
}

/// The close's step is `dispatch_ok` and `admitted_ok`: the datagram, the close, and no slot made.
#[verifier::spinoff_prover]
pub proof fn lemma_refused_dispatch(v0: SpecServer, s1: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand)
    requires
        shell_route(v0, d, from) == quic::route::SpecRoute::NewInitial,
        s1.route == v0.route,
        v0.slots.dom().len() <= MAX_CONNS,
        refused_sent(v0, d, from, now, s1),
        v0.stop || initial_adm(v0, d, from, now) is Refuse && (allowed_refuse_err(v0) || token_of(v0, d, from, now) is Stale)
            || initial_adm(v0, d, from, now) is New && allowed_refuse_err(v0),
    ensures
        dispatch_ok(v0, d, from, now, rnd, s1),
        admitted_ok(v0, s1),
{
    hide(initial_ok);
    hide(initial_adm);
    hide(token_of);
    hide(route_spec);
    hide(allowed_refuse_err);
    hide(dispatch_ok);
    hide(admitted_ok);
    reveal(refused_close);
    lemma_refused_initial(v0, s1, d, from, now, rnd);
    lemma_new_dispatch(v0, s1, d, from, now, rnd);
    lemma_refused_admitted(v0, s1);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.2.2
//# If a server refuses to accept a new connection, it SHOULD send an
//# Initial packet containing a CONNECTION_CLOSE frame with error code
//# CONNECTION_REFUSED.
/// (c) When the shell may refuse a client Initial on its own account (rule 5): every slot is taken (T7's
/// reservation, `MAX_CONNS`), or the handshakes in progress are at `RETRY_THRESHOLD` (§9.11; RFC 9000 §8.1 lets a
/// server under load validate or refuse). The connection's own refusals are `accepted_ok(.., None, ..)`, the
/// provider's clause (`dispatch_ok`); a server asked to stop refuses every one (`dispatch_ok`'s `old.stop`; RFC 9114
/// §5.2 ends the connections it has).
pub open spec fn allowed_refuse_err(old: SpecServer) -> bool {
    ||| old.slots.dom().len() >= MAX_CONNS  // rfc-quantity: old.slots: the server's connections; RFC 9000 §5.2.2 lets a server refuse a new one on any ground, its capacity among them
    ||| handshakes(old).len() >= RETRY_THRESHOLD
}

/// Non-vacuity of (c): a server with no slot refuses nothing on its own account.
pub proof fn lemma_allowed_refuse_err_rejects(s: SpecServer)
    requires
        s.slots == Map::<ConnId, SpecSlot>::empty(),
    ensures
        !allowed_refuse_err(s),
{
    assert(s.slots.dom() =~= Set::<ConnId>::empty());
    assert(handshakes(s) =~= Set::<ConnId>::empty());
}

/// T6 per datagram (`admitted_ok`): at most `MAX_CONNS` slots; a slot is created only while handshakes are under
/// `RETRY_THRESHOLD` (from `retry_hs_at()` on, only for a valid Retry token: `initial_ok`); nothing else grows the slots.
pub open spec fn admitted_ok(old: SpecServer, new: SpecServer) -> bool {
    &&& new.slots.dom().len() <= MAX_CONNS
    &&& forall|c: ConnId| #[trigger] new.slots.contains_key(c) && !old.slots.contains_key(c) ==> handshakes(old).len()
        < RETRY_THRESHOLD && !old.stop
}

/// No record waits in the connection's recovery queue (`quic::conn::v_has_records`).
pub open spec fn none_waiting(q: SpecQuicServer) -> bool {
    !quic::conn::v_has_records(q.v_conn_spec())
}

/// `transmit` on `slot`: at most `MAX_POLLS` datagrams, each `transmit_step`'s bytes sent to its
/// path's address and recorded with the result `send` gave; nothing else moves.
pub open spec fn sent_ok(old: SpecServer, slot: ConnId, now: u64, new: SpecServer) -> bool {
    &&& old.slots.contains_key(slot) && new.slots.contains_key(slot)
    // RFC 9002 §6, §7: what was found acknowledged or lost is all taken in before the sends, and the sends leave it so.
    &&& none_waiting(old.slots[slot].q) && none_waiting(new.slots[slot].q)
    &&& units_frame(old, new, Some(slot))
    &&& new.route == old.route
    &&& new.hist.len() >= old.hist.len()
    &&& new.hist.take(old.hist.len() as int) == old.hist
    &&& new.hist.len() - old.hist.len() <= MAX_POLLS
    &&& exists|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths)
}

/// Send `i` of a transmit unit (`sends_chain`): the history's record `n0 + i` is that datagram, sent at `now` to its
/// path's address in slot `s0`, `transmit_step`'s bytes between chain states `i` and `i + 1`.
pub open spec fn sent_at(
    h: Seq<Ev>,
    n0: int,
    s0: SpecSlot,
    now: u64,
    paths: Seq<PathId>,
    chain: Seq<SpecQuicServer>,
    i: int,
) -> bool {
    let e = h[n0 + i];
    &&& e matches Ev::Sent { now: t, to, bytes, .. } && t == now && s0.addrs.contains_key(paths[i]) && to
        == s0.addrs[paths[i]] && bytes.len() <= MAX_DATAGRAM && transmit_step(chain[i], now, chain[i + 1], Some(paths[i]), bytes)
}

/// The states `transmit` passes through: `chain[0]` is the slot before, each send one `transmit_step`, then the call
/// that found nothing to send (a `transmit_step` with no datagram, which may still move the connection's ACK timers;
/// `Units::transmit` always makes it: `polled_out`; a run's step of one send leaves it to a later step), the last the slot after; the k-th send's event carries its bytes, to its
/// path's address.
pub open spec fn sends_chain(
    old: SpecServer,
    slot: ConnId,
    now: u64,
    new: SpecServer,
    chain: Seq<SpecQuicServer>,
    paths: Seq<PathId>,
) -> bool {
    let k = new.hist.len() - old.hist.len();
    &&& chain.len() == k + 2 && paths.len() == k
    &&& chain[0] == old.slots[slot].q && chain.last() == new.slots[slot].q
    &&& forall|i: int| 0 <= i < k ==> #[trigger] sent_at(new.hist, old.hist.len() as int, old.slots[slot], now, paths, chain, i)
    &&& k > 0 && chain[k + 1] == chain[k] || transmit_step(chain[k], now, chain[k + 1], None, Seq::empty())
    &&& new.slots[slot].addrs == old.slots[slot].addrs
    &&& new.slots[slot].started == old.slots[slot].started
    &&& crate::order::chain_ready(chain, now)
}

/// A transmit unit on `slot` ends only once the connection has nothing to send at `now`: its last call, from the state its
/// sends left (`sends_chain`), returned no datagram and left the slot as it is. The poll loop has no cap: `v_poll_left` falls with every
/// datagram, from at most `MAX_POLL_DGRAMS` (quic's conn/poll_term.rs), under `MAX_POLLS`.
pub open spec fn polled_out(old: SpecServer, slot: ConnId, now: u64, new: SpecServer) -> bool {
    exists|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths)
        && transmit_step(chain[chain.len() - 2], now, chain.last(), None, Seq::empty())
}

/// One unit, as `turn` dispatches it: the datagram unit (T1), a due timer, a backlog step, or a transmit; every unit
/// ensures `admitted_ok` (T6; only the datagram unit can create a slot).
pub open spec fn unit_ok(old: SpecServer, u: Unit, new: SpecServer) -> bool {
    &&& admitted_ok(old, new)
    &&& unit_step(old, u, new)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3
//# The remainder of the first byte
//# and an arbitrary number of bytes following it are set to values that
//# SHOULD be indistinguishable from random.
/// The TLS bytes of a pool, its ServerHello random and then its secrets: a reset takes its unpredictable bits from the first,
/// which are public (`unmatched_ok`, `lemma_reset_open`).
pub open spec fn tls_part(pool: Seq<u8>) -> Seq<u8> {
    crate::io::rand_of(pool).tls
}

/// A reset has no byte of `r` past the first 27: random bytes that begin alike give one answer. So it is made from the
/// ServerHello random of the pool, 32 bytes, and none of the pool's secrets is in it.
pub proof fn lemma_reset_open(key: Seq<u8>, d: Seq<u8>, hello: Seq<u8>, rest: Seq<u8>)
    requires
        hello.len() >= quic::stateless::RESET_MAX - quic::stateless::RESET_TOKEN,
    ensures
        rfc_reset_answer(key, d, hello + rest) == rfc_reset_answer(key, d, hello),
{
    if rfc_reset_dcid(d) is Some {
        let n = quic::stateless::rfc_reset_len(d.len());
        let r = hello + rest;
        assert(r[0] == hello[0]);
        assert(r.subrange(1, n - quic::stateless::RESET_TOKEN) =~= hello.subrange(1, n - quic::stateless::RESET_TOKEN));
    }
}

/// The TLS bytes of `rnd` are those of the pool the turn drew for its work (`work_pool`), as `Io::random` gave them: no redraw
/// touches them, and no other unit takes them (`draws_once`). So no draw serves two datagrams, and a reset's unpredictable bits
/// are recorded ones.
pub open spec fn bits_drawn(h: Seq<Ev>, rnd: SpecRand) -> bool {
    exists|pool: Seq<u8>| #[trigger] work_pool(h, pool) && rnd.tls == tls_part(pool)
}

/// A datagram's unit (`unit_turn`) has them.
pub proof fn lemma_reset_drawn(h: Seq<Ev>, q: int, rnd: SpecRand)
    requires
        work_took(h, q, rnd),
    ensures
        bits_drawn(h, rnd),
{
    let (bytes, p) = choose|bytes: Seq<u8>, p: Seq<u8>| half_at(h, q, false, bytes) && #[trigger] rest_kept(p, bytes) && rnd == crate::io::rand_of(p);
    let a = 3 * RAND_LEN as int;
    assert forall|j: int| 0 <= j < N_RANGES implies #[trigger] range_off(j) + 8 <= a by {
        assert(j / 4 <= 2 && j % 4 <= 3);
        assert(RAND_LEN as int * (j / 4) <= RAND_LEN as int * 2) by (nonlinear_arith)
            requires
                j / 4 <= 2,
        ;
    }
    assert forall|i: int| a <= i < p.len() implies p[i] == bytes[i] by {
        assert(!in_ranges(i));
    }
    assert(tls_part(p) =~= tls_part(bytes));
    assert(work_pool(h, bytes));
}

pub open spec fn unit_step(old: SpecServer, u: Unit, new: SpecServer) -> bool {
    match u {
        Unit::Datagram { d, from, now, rnd } => d.len() <= MAX_RECV && dispatch_ok(
            old,
            d,
            from,
            now,
            rnd,
            new,
        ),
        Unit::Timer { now, rnd } => exists|c: ConnId, ev: Seq<AppEvent>| old.timers.contains_key(c)
            && old.timers[c] <= now && old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] timeout_step(
            old.slots[c].q,
            now,
            rnd.conn,
            new.slots[c].q,
            ev,
        ) && units_frame(old, new, Some(c)) && new.hist == old.hist && new.route == old.route
            && new.slots[c].started == old.slots[c].started && new.slots[c].addrs == old.slots[c].addrs
            // RFC 9000 §5.1.1: with its part of the draw fresh, an ID still short was refused a real repeat, or its redraw is not due
            && (conn_fresh(old.route, rnd.conn) && new.slots[c].q.h3s.conn.v_phase_spec() is Open ==> quic::api_spec::conn_paths::v_short_refused(
            old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn, rnd.conn))
            // and with it not fresh, none is issued
            && (!conn_fresh(old.route, rnd.conn) ==> new.slots[c].q.h3s.conn.cids.issued_g == old.slots[c].q.h3s.conn.cids.issued_g),
        Unit::Pump { now, rnd } => exists|c: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
            old.backlog.contains(c) && old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] pump_step(
            old.slots[c].q,
            now,
            rnd,
            new.slots[c].q,
            ev,
            prog,
        ) && units_frame(old, new, Some(c)) && new.hist == old.hist && new.route == old.route
            && new.slots[c].started == old.slots[c].started && new.slots[c].addrs == old.slots[c].addrs,
        Unit::Transmit { slot, now } => sent_ok(old, slot, now, new),
        Unit::Observe { e } => observe_ok(old, e, new) && (e matches Ev::Clock { slept, .. } ==> crate::settled::clocked_ok(old, slept)),
        Unit::Slot { c } => slot_step(old, c, new),
        Unit::Deferred { pool } => (starved(pool, old.route, None) || spare_bad(pool, old.route)) && new == old,
        Unit::Dropped { d, from, now, pool } => d.len() <= MAX_RECV && shell_route(old, d, from)
            is NewInitial && starved(pool, old.route, draw_od(old.route, d)) && new == (
        SpecServer { hist: old.hist.push(Ev::Recv { now, from, bytes: d }), ..old }),
        Unit::Part { c, end, now } => old.stop && old.slots.contains_key(c) && new.slots.contains_key(c) && part_step(
            old.slots[c].q,
            end,
            now,
            new.slots[c].q,
        ) && units_frame(old, new, Some(c)) && new.hist == old.hist && new.route == old.route && new.slots[c].addrs
            == old.slots[c].addrs && new.slots[c].started == old.slots[c].started,
        Unit::Told { c, d, from, now } => d.len() <= MAX_RECV && crate::told_token::told_step(old, c, d, from, now, new),
    }
}

/// The calls the shell makes on a connection on its own account (`Unit::Slot`): its CID updates polled (for the
/// route table, RFC 9000 §5.1), a response sent (the handler's), or a Closed connection retired
/// (9b4 D9).
pub open spec fn shell_moved(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    ||| exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out)
    ||| qs_retire_step(a, b)
    ||| qs_count_step(a, b)
    ||| shell_answered(a, b)
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-4.1
//# A server
//# sends zero or more interim HTTP responses on the same stream as the
//# request, followed by a single final HTTP response, as detailed below.
/// A response the shell sends, and the order: the request answered is the next one (`h3s_next_req`: of those held, the
/// least stream ID, taken only while no earlier output waits), and `send_response` is never refused `Busy`. So while
/// output waits for send room the shell answers no request, whichever stream it is on: it stops at the first that
/// would be `Busy` and leaves that one and every later one held (C34).
pub open spec fn shell_answered(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    exists|id: u64, resp: h3::message::SpecResponse, fin: bool, ev: Seq<AppEvent>, r: Result<(), SendError>|
        #[trigger] respond_step(a, id, resp, fin, b, ev, r) && h3s_next_req(a.h3s, id) && r != Err::<(), SendError>(
            SendError::Busy,
        )
}

/// A connection the shell may drop (teardown, rule 7): what `QuicServerApi::drop_empty` requires, nothing
/// backlogged and the connection `conn_droppable` (Closed, so its close was sent by its relations, T4; retired; its
/// collections empty).
pub open spec fn slot_droppable(q: SpecQuicServer) -> bool {
    &&& !q.v_has_backlog_spec()
    &&& conn_droppable(q.v_conn_spec())
}

/// The table after `route` applied connection `c`'s updates `out` in order (RFC 9000 §5.1: each issued or retired CID
/// and each peer reset token learned or dropped), each with the result the table gives (`route_step_apply`). Every CID
/// update succeeds (SCT-R10): the table never refuses a CID its connection issued, nor a retirement of one it holds,
/// whatever the random draws; with the table's unique keys, no two connections share a CID.
pub open spec fn route_applied(t0: SpecTable, c: ConnId, out: Seq<CidUpdate>, t1: SpecTable) -> bool {
    exists|ts: Seq<SpecTable>, oks: Seq<bool>| #[trigger] route_chain(t0, c, out, t1, ts, oks)
}

pub open spec fn route_chain(
    t0: SpecTable,
    c: ConnId,
    out: Seq<CidUpdate>,
    t1: SpecTable,
    ts: Seq<SpecTable>,
    oks: Seq<bool>,
) -> bool {
    &&& ts.len() == out.len() + 1 && oks.len() == out.len()
    &&& ts[0] == t0 && ts.last() == t1
    &&& forall|i: int| 0 <= i < out.len() ==> #[trigger] route_step_apply(ts[i], ts[i + 1], c, out[i], oks[i])
    &&& forall|i: int| 0 <= i < out.len() && (out[i] is Add || out[i] is Remove) ==> #[trigger] oks[i]
}

/// T1's table clause (a): in a `Unit::Slot` step on `c` the table moves only by a CID poll, whose updates are applied
/// in order as `c`'s (`route_applied`); the shell's other calls (a retire, a record counted, a response) leave it.
pub open spec fn route_by_poll(a: SpecQuicServer, b: SpecQuicServer, c: ConnId, t0: SpecTable, t1: SpecTable) -> bool {
    ||| exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out) && route_applied(t0, c, out, t1)
    ||| t1 == t0 && shell_sent(a, b)
}

/// The shell's calls on a connection other than the CID poll: a retire, a record of loss recovery counted, a response.
pub open spec fn shell_sent(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    ||| qs_retire_step(a, b)
    ||| qs_count_step(a, b)
    ||| shell_answered(a, b)
}

/// The names of the certificate the server proves itself with (`loader::load::names`).
pub open spec fn cert_names(cfg: SpecConfig) -> Seq<Seq<u8>> {
    spec_names(cfg.chains[0].der[0])
}

/// The shell answers a request: the next one held (`h3s_next_req`), with exactly the response `spec_answer` gives it,
/// whole (the stream ends with it), and never refused `Busy`. A request whose authority `names` do not cover is
/// answered 421 (RFC 9110 §7.4, §15.5.20).
pub open spec fn request_answered(names: Seq<Seq<u8>>, a: SpecQuicServer, b: SpecQuicServer) -> bool {
    exists|id: u64, ev: Seq<AppEvent>, r: Result<(), SendError>|
        #[trigger] respond_step(a, id, spec_answer(names, a.h3s.held[id]), true, b, ev, r) && h3s_next_req(a.h3s, id) && r
            != Err::<(), SendError>(SendError::Busy)
}

/// The shell's own call from `a` to `b`: the CID poll, the retire, or a request answered (`request_answered`).
pub open spec fn authority_judged(names: Seq<Seq<u8>>, a: SpecQuicServer, b: SpecQuicServer) -> bool {
    ||| exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out)
    ||| qs_retire_step(a, b)
    ||| qs_count_step(a, b)
    ||| request_answered(names, a, b)
}

/// `Unit::Slot { c }`: slot `c` moved by one of the shell's own calls, its paths and start kept, the table by its CID
/// poll (`route_by_poll`); or removed, only when droppable, with its timer and its table entries
/// (`route_step_remove_conn`). Every other slot is framed; the history does not move.
pub open spec fn slot_step(old: SpecServer, c: ConnId, new: SpecServer) -> bool {
    &&& old.slots.contains_key(c)
    &&& new.hist == old.hist
    &&& units_frame(old, new, Some(c))
    &&& if new.slots.contains_key(c) {
        &&& new.slots[c].addrs == old.slots[c].addrs
        &&& new.slots[c].started == old.slots[c].started
        &&& shell_moved(old.slots[c].q, new.slots[c].q)
        &&& authority_judged(cert_names(old.cfg), old.slots[c].q, new.slots[c].q)
        &&& route_by_poll(old.slots[c].q, new.slots[c].q, c, old.route, new.route)
    } else {
        &&& slot_droppable(old.slots[c].q)
        &&& !new.timers.contains_key(c)
        &&& route_step_remove_conn(old.route, new.route, c)
    }
}

/// The turn's history (§5.3's `turn_events_ok`): exactly one clock read first, its `now` the monotone
/// `max(last_now, read)`, then at most one `Rand`, at most one `Recv`, and sends.
pub open spec fn turn_events_ok(h0: Seq<Ev>, h1: Seq<Ev>, last_now: u64) -> bool {
    &&& h1.len() > h0.len()
    &&& h1.take(h0.len() as int) == h0
    &&& h1[h0.len() as int] matches Ev::Clock { read, now, .. } && now == if read > last_now { read } else { last_now }
    &&& forall|i: int, j: int|
        h0.len() < i < j < h1.len() && #[trigger] h1[i] is Recv && #[trigger] h1[j] is Recv ==> false
    &&& forall|i: int, j: int|
        h0.len() < i < j < h1.len() && #[trigger] h1[i] is Rand && #[trigger] h1[j] is Rand ==> false
    &&& forall|i: int| h0.len() < i < h1.len() ==> !(#[trigger] h1[i] is Clock) && !(h1[i] is Start)
}

// =====================================================================================================================
// The run, and T1-T6
// =====================================================================================================================

/// The view boot builds: no connection, no timer, no backlog, an empty table, the clock at 0, nobody asked it to stop.
pub open spec fn first_view(s: SpecServer) -> bool {
    &&& s.slots == Map::<ConnId, SpecSlot>::empty()
    &&& s.timers == Map::<ConnId, u64>::empty()
    &&& s.backlog == Seq::<ConnId>::empty()
    &&& s.route == quic::api::route::route_empty()
    &&& s.last_now == 0
    // nobody asked it to stop before it began: one that says so refuses every client (`has_room`)
    &&& !s.stop
}

/// Loss recovery's history is one, and no acknowledged packet waits in its queue: all that wait were given up as lost.
pub open spec fn queue_counted(q: SpecQuicServer) -> bool {
    let w = quic::api_spec::ld_fold::waiting(q.h3s.conn.ld.now_state().v.backlog);
    &&& quic::api_spec::ld_run::ld_ok(q.h3s.conn.ld)
    &&& forall|x: int| 0 <= x < w.len() ==> (#[trigger] w[x]).lost
}

pub open spec fn unit_turn(old: SpecServer, u: Unit) -> bool {
    match u {
        Unit::Datagram { now, .. } | Unit::Timer { now, .. } => now == old.last_now && clock_read(old.hist) && crate::dropped::slots_sound(old)
            && (u matches Unit::Timer { .. } ==> routes_held(old))
            && (u matches Unit::Datagram { d, rnd, .. } ==> routes_held(old) && tokens_synced(old) && rnd_taken(old, d, rnd))
            && exists|at: (int, int)| #[trigger] drew_at(old.hist, u, at),
        Unit::Pump { now, .. } => now == old.last_now && clock_read(old.hist) && crate::dropped::slots_sound(old)
            && exists|at: (int, int)| #[trigger] drew_at(old.hist, u, at),
        // RFC 9000 §3.3: nothing waits in loss recovery's queue, so every acknowledgment taken in is counted before a frame is written
        Unit::Transmit { slot, now } => now == old.last_now && clock_read(old.hist) && (old.slots.contains_key(slot) && old.slots[slot].q.h3s.conn.v_phase_spec() is Open ==> queue_counted(
            old.slots[slot].q)),
        // a client is told of the stop, or its connection ended, only in a turn that began after the stop was asked for
        Unit::Part { now, .. } => now == old.last_now && clock_read(old.hist) && stop_read(old.hist),
        Unit::Dropped { now, pool, .. } => now == old.last_now && clock_read(old.hist) && work_pool(old.hist, pool)
            && routes_held(old),
        Unit::Deferred { pool } => pool_drawn(old.hist, pool),
        // the receipt of the datagram is the last thing that happened: the unit that took it up sent nothing
        Unit::Told { d, from, now, .. } => now == old.last_now && clock_read(old.hist) && old.hist.len() > 0 && old.hist.last()
            == (Ev::Recv { now, from, bytes: d }) && crate::dropped::slots_sound(old),
        Unit::Observe { .. } => true,
        Unit::Slot { .. } => true,
    }
}

/// The four connection IDs that a timer's step may issue from its part `conn` of a draw are new to table `t` and no two alike
/// (`units::part_fresh` of the pool whose first part it is; RFC 9000 §5.1.1).
pub open spec fn conn_fresh(t: SpecTable, conn: Seq<u8>) -> bool {
    &&& forall|j: int| 0 <= j < 4 ==> find_key(t.cids, #[trigger] conn.subrange(24 * j, 24 * j + 8)) is None
    &&& forall|i: int, j: int| 0 <= i < j < 4 ==> #[trigger] conn.subrange(24 * i, 24 * i + 8) != #[trigger] conn.subrange(24 * j, 24 * j + 8)
}

/// The operator asked the server to stop, and the clock was read since.
pub open spec fn stop_clocked(h: Seq<Ev>) -> bool {
    exists|i: int, k: int| 0 <= i < k < h.len() && #[trigger] h[i] is Stop && #[trigger] h[k] is Clock
}

/// The clock was read in `h`.
pub open spec fn clock_read(h: Seq<Ev>) -> bool {
    exists|i: int| 0 <= i < h.len() && #[trigger] h[i] is Clock
}

/// The operator asked the server to stop, and then came the turn that `h` ends in: its clock read and its draw.
pub open spec fn stop_read(h: Seq<Ev>) -> bool {
    let n = h.len() - 2;
    &&& n >= 0 && h[n] is Clock && h[n + 1] is Rand
    &&& exists|i: int| 0 <= i < n && #[trigger] h[i] is Stop
}

/// `h[q]` is the turn's draw: right after the turn's clock read, and since then neither another draw nor another turn.
pub open spec fn turn_draw(h: Seq<Ev>, q: int) -> bool {
    &&& 0 <= q < h.len() && h[q] is Rand && h[q]->Rand_bytes.len() == crate::io::RAND_DRAW
    &&& q > 0 && h[q - 1] is Clock
    &&& forall|i: int| q < i < h.len() ==> !(#[trigger] h[i] is Rand) && !(h[i] is Clock)
}

/// No datagram was taken since the turn's draw `h[q]`: the turn's one unit of work is still to come.
pub open spec fn work_free(h: Seq<Ev>, q: int) -> bool {
    forall|i: int| q < i < h.len() ==> !(#[trigger] h[i] is Recv)
}

/// `pool` is the first (`first`) or the second pool of the turn's draw `h[q]`; the second is the work's.
pub open spec fn half_at(h: Seq<Ev>, q: int, first: bool, pool: Seq<u8>) -> bool {
    turn_draw(h, q) && (first || work_free(h, q)) && pool == if first {
        crate::io::first_of(h[q]->Rand_bytes)
    } else {
        crate::io::second_of(h[q]->Rand_bytes)
    }
}

/// `pool` is one of the two the turn drew.
pub open spec fn pool_drawn(h: Seq<Ev>, pool: Seq<u8>) -> bool {
    exists|q: int, first: bool| #[trigger] half_at(h, q, first, pool)
}

/// `pool` is the second, of a turn whose work is still to come.
pub open spec fn work_pool(h: Seq<Ev>, pool: Seq<u8>) -> bool {
    exists|q: int| #[trigger] half_at(h, q, false, pool)
}

/// The random input `rnd` of the turn's work is the second pool of `h[q]`.
pub open spec fn work_drew(h: Seq<Ev>, q: int, rnd: SpecRand) -> bool {
    exists|p: Seq<u8>, p2: Seq<u8>| half_at(h, q, false, p) && #[trigger] drawn_pool(p2, p) && rnd == crate::io::rand_of(p2)
}

/// It is that pool in every byte but those of its connection IDs.
pub open spec fn work_took(h: Seq<Ev>, q: int, rnd: SpecRand) -> bool {
    exists|p: Seq<u8>, p2: Seq<u8>| half_at(h, q, false, p) && #[trigger] rest_kept(p2, p) && rnd == crate::io::rand_of(p2)
}

/// The random input `rnd` of a datagram's unit or of a backlog step (`drew_at`).
pub proof fn lemma_drew_took(h: Seq<Ev>, u: Unit, at: (int, int), rnd: SpecRand)
    requires
        drew_at(h, u, at),
        u is Datagram && u->Datagram_rnd == rnd || u is Pump && u->Pump_rnd == rnd,
    ensures
        work_took(h, at.0, rnd),
{
    if u is Pump {
        let (p, p2) = choose|p: Seq<u8>, p2: Seq<u8>| half_at(h, at.0, false, p) && #[trigger] drawn_pool(p2, p) && rnd == crate::io::rand_of(p2);
        assert(rest_kept(p2, p));
    }
}

/// The random input `rnd` of datagram `d` for a connection there, in a turn whose pool gave no fresh connection IDs: the pool's, with IDs
/// the connection has already in the place of new ones (`lent_to`).
pub open spec fn rnd_lent(old: SpecServer, d: Seq<u8>, q: int, rnd: SpecRand) -> bool {
    exists|p: Seq<u8>, p2: Seq<u8>| half_at(old.hist, q, false, p) && #[trigger] lent_to(old, d, p, p2) && rnd == crate::io::rand_of(p2)
}

/// Where the random input of a datagram's unit comes from.
pub open spec fn rnd_taken(old: SpecServer, d: Seq<u8>, rnd: SpecRand) -> bool {
    (exists|q: int| #[trigger] work_drew(old.hist, q, rnd)) || (exists|q: int| #[trigger] rnd_lent(old, d, q, rnd))
}

/// Where the connection's part of a timer's random input begins in the first pool, by the part of the draw (`drew_at`).
pub open spec fn timer_off(j: int) -> int {
    if j == 2 {
        quic::conn::RAND_LEN as int
    } else if j == 3 {
        2 * quic::conn::RAND_LEN as int
    } else {
        0
    }
}

/// The random input `conn` of a timer's step is of the first pool of `h[q]`: its first `RAND_LEN` bytes, for a timer served a
/// second time in the turn (`j == 2`) the next, and for one served ahead of the turn's work (`j == 3`) the ones after those.
pub open spec fn timer_drew(h: Seq<Ev>, q: int, j: int, conn: Seq<u8>) -> bool {
    let o = timer_off(j);
    exists|p: Seq<u8>, p2: Seq<u8>| half_at(h, q, true, p) && #[trigger] drawn_pool(p2, p) && conn == p2.subrange(
        o,
        o + quic::conn::RAND_LEN,
    )
}

/// Unit `u` took part `at.1` of the draw `h[at.0]`: 0, a due timer's; 1, the work's; 2, the same timer's served again; 3, the timer
/// of the work's connection served ahead of it (`rank` puts it before the work). A datagram dropped
/// for its part of the draw (`starved`) took it too: no other unit had it, so what was found known there was known before.
pub open spec fn drew_at(h: Seq<Ev>, u: Unit, at: (int, int)) -> bool {
    match u {
        Unit::Datagram { rnd, .. } => at.1 == 1 && work_took(h, at.0, rnd),
        Unit::Pump { rnd, .. } => at.1 == 1 && work_drew(h, at.0, rnd),
        Unit::Timer { rnd, .. } => (at.1 == 0 || at.1 == 2 || at.1 == 3) && timer_drew(h, at.0, at.1, rnd.conn),
        Unit::Dropped { pool, .. } => at.1 == 1 && half_at(h, at.0, false, pool),
        _ => false,
    }
}

/// Where part `j` comes among the parts of one draw: a turn takes them in the order 0, 3, 1, 2.
pub open spec fn part_ord(j: int) -> int {
    if j == 0 {
        0
    } else if j == 3 {
        1
    } else {
        j + 1
    }
}

/// The order in which the parts of the draws are taken.
pub open spec fn rank(at: (int, int)) -> int {
    4 * at.0 + part_ord(at.1)
}

/// `run` (the server's views, `run.len() == units.len() + 1`) explains `h`: it starts booted with `cfg` (history
/// `[Start { cfg }]`, no slot), each step is one unit, run at the server's clock, and the last view's history is `h`.
pub open spec fn run_ok(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    &&& run.len() == units.len() + 1
    &&& run[0].hist == seq![Ev::Start { cfg }]
    &&& run[0].cfg == cfg
    &&& first_view(run[0])
    &&& forall|i: int| 0 <= i < units.len() ==> unit_turn(run[i], #[trigger] units[i])
    &&& forall|i: int| 0 <= i < units.len() ==> crate::wake::worked_run(run[i], #[trigger] units[i], run[i + 1])
    &&& forall|i: int| 0 <= i < units.len() ==> unit_ok(run[i], #[trigger] units[i], run[i + 1])
    &&& forall|i: int| 0 <= i < units.len() ==> (#[trigger] run[i + 1]).hist.take(run[i].hist.len() as int)
        == run[i].hist
    &&& forall|i: int| 0 <= i < units.len() ==> run[i].hist.len() <= (#[trigger] run[i + 1]).hist.len()
    // no two units take the same random draw
    &&& draws_once(run, units)
    // a connection is told of a datagram that named another only right after that one's unit left it due
    &&& crate::told_token::all_follow(run, units)
    &&& run.last().hist == h
}

/// T1, routing: every received datagram has the one outcome `route_spec` gives over the table as it was (each unit's
/// `dispatch_ok`). The table itself moves only by the shell's CID polls, their updates applied in order, and by a
/// dropped slot's removal (`unit_step`: every other unit leaves it; `slot_step`'s `route_by_poll`).
#[verifier::opaque]
pub open spec fn route_ok(run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|i: int|
        #![trigger units[i]]
        0 <= i < units.len() ==> (units[i] matches Unit::Datagram { d, from, now, rnd } ==> dispatch_ok(
            run[i],
            d,
            from,
            now,
            rnd,
            run[i + 1],
        ))
}

/// One connection's step between consecutive views of the run: unchanged, or one of `QuicServerApi`'s relations; a
/// response sent is the one the request asks for (`request_answered`, `names` the certificate's).
pub open spec fn conn_moved(names: Seq<Seq<u8>>, a: SpecQuicServer, b: SpecQuicServer) -> bool {
    ||| a == b
    ||| exists|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>| #[trigger] receive_step(
        a,
        d,
        path,
        now,
        r,
        b,
        ev,
    )
    ||| exists|now: u64, r: Option<PathId>, out: Seq<u8>| #[trigger] transmit_step(a, now, b, r, out)
    ||| exists|now: u64, rand: Seq<u8>, ev: Seq<AppEvent>| #[trigger] timeout_step(a, now, rand, b, ev)
    ||| exists|now: u64, r: SpecRand, ev: Seq<AppEvent>, p: (nat, nat, nat)| #[trigger] pump_step(a, now, r, b, ev, p)
    ||| request_answered(names, a, b)
    ||| exists|tail: Seq<u8>, now: u64, ev: Seq<AppEvent>| #[trigger]
        qs_reset_step(a, tail, now, b, ev)
        && h3s_held_ok(b.h3s) && accept_kept(a, b) && key_carried(a, b)
    ||| exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out)
    ||| qs_retire_step(a, b)
    ||| qs_count_step(a, b)
    ||| exists|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(a, b, ev)
    ||| exists|now: u64| #[trigger] qs_end_step(a, b, now)
}

/// T2-T5 for connection `c` (§9.10): its projection of the run is a run of the step relations. It starts by
/// `accepted_ok` (checked in its creating unit, T1), and every later change is one relation. The relations carry T3
/// (their `allowed_*` clauses), T4 (the close triple; for each MUST-close the trigger implies the close) and T5
/// (recovery's), so they follow per connection with no reasoning about the others (`units_frame`).
#[verifier::opaque]
pub open spec fn conn_ok(run: Seq<SpecServer>, c: ConnId) -> bool {
    forall|i: int|
        #![trigger run[i].slots.contains_key(c), run[i + 1]]
        0 <= i < run.len() - 1 && run[i].slots.contains_key(c) && run[i + 1].slots.contains_key(c) ==> conn_moved(
            cert_names(run[i].cfg),
            run[i].slots[c].q,
            run[i + 1].slots[c].q,
        )
}

/// T6, admission: never more than `MAX_CONNS` slots, a slot created only under `RETRY_THRESHOLD` handshakes (each
/// unit ensures it, `unit_ok`).
/// (Every handshake ending by its deadline is `handshakes_ok`; unauthenticated input growing only gated tables is the
/// fills SH-*'s, not stated here.)
#[verifier::opaque]
pub open spec fn admission_ok(run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|i: int| 0 <= i < units.len() ==> #[trigger] admitted_ok(run[i], run[i + 1])
}

/// The theorem's statement over a history (§5.3): some run explains `h`, and T1-T6 hold of it.
pub closed spec fn server_ok(h: Seq<Ev>, cfg: SpecConfig) -> bool {
    exists|run: Seq<SpecServer>, units: Seq<Unit>| #[trigger] server_ok_run(h, cfg, run, units)
}

pub open spec fn server_ok_run(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    &&& run_ok(h, cfg, run, units)
    &&& route_ok(run, units)  // T1
    &&& forall|c: ConnId| #[trigger] conn_ok(run, c)  // T2-T5
    &&& admission_ok(run, units)  // T6
    &&& requests_ok(run)  // C34
    &&& answers_ok(run)  // every byte given to a stream
    &&& crate::reads::reads_ok(run, units)  // every byte read of a stream, and why each RESET_STREAM and STOP_SENDING was sent
    &&& wire_ok(run, units)  // every STREAM frame sent
    &&& goaways_ok(run)  // what each GOAWAY promises
    &&& resets_sent(run)  // a RESET_STREAM ends what is sent of its stream
    &&& handshakes_ok(run, units)  // the handshake deadline, the reset tokens
    &&& crate::phases::keys_ok(run)  // the 1-RTT keys
    &&& resets_known(run, units)  // RFC 9000 §10.3
    &&& closes_ok(run, units)  // T4, what is sent after a close (closes.rs)
    &&& crate::share::share_ok(run, units)  // what clients that have proved nothing hold
    &&& crate::order::timers_first(run, units)  // no timer unit after a transmit that left a due timer (order.rs)
}

/// The resets over the run: whatever connection the server has had, at any earlier view, a reset for a connection ID it
/// issued ends in the token it issued with that ID, so the client can tell it (RFC 9000 §10.3.1): the token every frame
/// and the transport parameters it sent carry for that ID (`tokens_sent`). And its other bits are ones `Io::random` gave
/// just before the datagram (`bits_drawn`).
#[verifier::opaque]
pub open spec fn resets_known(run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    &&& forall|i: int, j: int, c: ConnId, k: int|
        #![trigger run[i].slots.contains_key(c), reset_unit(run, units, j, k)]
        0 <= i <= j < units.len() && run[i].slots.contains_key(c) ==> (reset_unit(run, units, j, k) matches Some((d, a))
            ==> issued_tail(run[i].slots[c].q, d, a, k))
    &&& forall|i: int, c: ConnId|
        0 <= i < run.len() && #[trigger] run[i].slots.contains_key(c) ==> tokens_sent(run[i].slots[c].q, run[i].cfg.reset_key)
    &&& forall|j: int|
        #![trigger units[j]]
        0 <= j < units.len() ==> (units[j] matches Unit::Datagram { rnd, .. } ==> bits_drawn(run[j].hist, rnd))
}

/// The `j`th unit's datagram and the reset it gets if it names no connection (`unmatched_ok`); `k` only names the entry.
pub open spec fn reset_unit(run: Seq<SpecServer>, units: Seq<Unit>, j: int, k: int) -> Option<(Seq<u8>, Option<Seq<u8>>)> {
    match units[j] {
        Unit::Datagram { d, rnd, .. } => Some((d, rfc_reset_answer(run[j].cfg.reset_key, d, rnd.tls))),
        _ => None,
    }
}

/// C34 (ruling COORD-R6), per view: every request a connection's h3 lets the application answer is held for it
/// (`QuicServerApi::next_request`, `h3s_held_ok`; RFC 9114 §4.1: the server answers each request on its own stream).
/// An answered request is no longer answerable: its response head went out, or `send_response` refused it and the
/// glue cancelled it with H3_REQUEST_CANCELLED (ruling REJ-R1, RFC 9114 §4.1.1), so none is left owed.
pub open spec fn slots_held(s: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> h3s_held_ok(s.slots[c].q.h3s)
}

/// C34 over the run: no request is lost at any view (the class of the second-request drop,
/// docs/rca/2026-12-13-second-request-dropped.md).
#[verifier::opaque]
pub open spec fn requests_ok(run: Seq<SpecServer>) -> bool {
    forall|i: int| 0 <= i < run.len() ==> #[trigger] slots_held(run[i])
}

//= https://www.rfc-editor.org/rfc/rfc9110#section-15.5.20
//# The 421 (Misdirected Request) status code indicates that the request
//# was directed at a server that is unable or unwilling to produce an
//# authoritative response for the target URI.
/// The response of a server of configuration `cfg` to a request head: 501 to a CONNECT, 421 for a scheme it does not answer
/// for or an authority its certificate does not name, else the handler's (`spec_answer`, `static_response`).
pub open spec fn reply(cfg: SpecConfig, q: SpecRequestHead) -> SpecResponse {
    match q {
        SpecRequestHead::Connect { .. } => empty_response(501),
        SpecRequestHead::Request(r) => if http_scheme(r.scheme) {
            spec_answer(cert_names(cfg), r)
        } else {
            empty_response(421)
        },
    }
}

/// The response the bytes `b` of a request stream are owed: `reply` to the request head they carry, 431 when its header
/// section is larger than this server takes (RFC 6585 §5), none while neither is known.
pub open spec fn reply_to(cfg: SpecConfig, b: Seq<u8>) -> Option<SpecResponse> {
    let r = rfc_request_stream(b, false);
    if r.0.len() > 0 {
        match r.0[0] {
            SpecReqEvent::Head(q) => Some(reply(cfg, q)),
            _ => None,
        }
    } else if r.1 == Some(ReqError::HeadTooLarge) {
        Some(empty_response(431))
    } else {
        None
    }
}

/// What a server of configuration `cfg` has said, `em`, on a request stream where it heard `hd`: nothing yet, or exactly the
/// one response those bytes are owed, whole.
pub open spec fn replied(cfg: SpecConfig, hd: Seq<u8>, em: Seq<u8>) -> bool {
    em.len() == 0 || (reply_to(cfg, hd) matches Some(r) && response_wire(em, r))
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-7.2.4
//# A SETTINGS frame MUST be sent as the first frame of each control
//# stream (see Section 6.2.1) by each peer, and it MUST NOT be sent
//# subsequently.
/// The bytes `em` of our control stream (stream 3, the server's first unidirectional stream): nothing yet, or its type and
/// our SETTINGS frame, then GOAWAY frames only, whose identifiers never increase (RFC 9114 §5.2).
pub open spec fn control_ok(em: Seq<u8>) -> bool {
    em.len() == 0 || exists|gs: Seq<u64>| #[trigger] nonincreasing(gs) && em == ctrl_preamble() + goaway_frames(gs)
}

/// Every byte a connection said on a stream that is no request's is on our control stream, in its form; and once HTTP/3
/// started, our SETTINGS are there.
#[verifier::opaque]
pub open spec fn conn_own_ok(v: SpecH3Server) -> bool {
    &&& control_ok(v.v_emitted(3))
    &&& v.started ==> v.v_emitted(3).len() > 0
    &&& forall|x: u64| x % 4 != 0 && x != 3 ==> (#[trigger] v.v_emitted(x)).len() == 0
}

/// `conn_own_ok`, from the glue's (`answered`, `h3s_held_ok`).
pub proof fn lemma_conn_own(cfg: SpecConfig, v: SpecH3Server)
    requires
        conn_replied(cfg, v),
        h3s_held_ok(v),
    ensures
        conn_own_ok(v),
{
    reveal(conn_replied);
    reveal(quic::api_spec::h3s_ensures::h3s_own_at);
    reveal(h3::api::h3_ctrl_ok);
    reveal(conn_own_ok);
    assert(nonincreasing(v.h3.v_goaways()));
    assert forall|x: u64| x % 4 != 0 && x != 3 implies (#[trigger] v.v_emitted(x)).len() == 0 by {
        assert((v.emitted)(x).len() == 0);
    }
}

/// `replied` of every request stream of a connection; and on our own streams h3's own ledger of them (what `conn_own_ok`
/// follows from).
#[verifier::opaque]
pub open spec fn conn_replied(cfg: SpecConfig, v: SpecH3Server) -> bool {
    &&& forall|id: u64| id % 4 == 0 ==> #[trigger] replied(cfg, v.v_heard(id), v.v_emitted(id))
    &&& quic::api_spec::h3s_ensures::h3s_own_ok(v)
    // A request was cancelled for a response refused only if that response is the one it is owed.
    &&& all_refused_so(the_answer(cfg), v)
    // Each response was given to HTTP/3 whole.
    &&& v.parts == Set::<u64>::empty()
}

/// Every connection of `s` has said on every request stream only what the bytes it heard there are owed, whatever else the
/// peer or the network did; and on the other streams only our SETTINGS and GOAWAY frames, on the control stream.
pub open spec fn slots_answered(s: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> conn_replied(s.cfg, s.slots[c].q.h3s) && conn_own_ok(
        s.slots[c].q.h3s,
    )
}

/// The two sides of `lemma_replied`, over the first event and the error of a request stream's bytes.
#[verifier::spinoff_prover]
pub proof fn lemma_reply_cases(cfg: SpecConfig, hd: Seq<u8>)
    ensures
        reply_to(cfg, hd) == match rfc_own_status(hd) {
            Some(s) => Some(empty_response(s)),
            None => match rfc_request_head(hd) {
                Some(q) => Some(spec_answer(cert_names(cfg), q)),
                None => None,
            },
        },
        !(rfc_own_status(hd) is Some && rfc_request_head(hd) is Some),
{
    hide(rfc_request_stream);
    hide(empty_response);
    hide(spec_answer);
    reveal(rfc_own_status);
    reveal(rfc_request_head);
}

/// The glue's `said` is `replied`: h3 answers a CONNECT, a foreign scheme and too large a header section itself, and hands
/// the application every other request.
#[verifier::spinoff_prover]
proof fn lemma_replied(cfg: SpecConfig, hd: Seq<u8>, em: Seq<u8>)
    ensures
        replied(cfg, hd, em) == said(the_answer(cfg), hd, em),
{
    hide(reply_to);
    hide(response_wire);
    hide(empty_response);
    hide(spec_answer);
    lemma_reply_cases(cfg, hd);
}

pub proof fn lemma_conn_replied(cfg: SpecConfig, v: SpecH3Server)
    ensures
        conn_replied(cfg, v) == answered(the_answer(cfg), v),
{
    hide(replied);
    hide(said);
    reveal(answered);
    reveal(conn_replied);
    let ans = the_answer(cfg);
    if conn_replied(cfg, v) {
        assert forall|id: u64| id % 4 == 0 implies #[trigger] said(ans, v.v_heard(id), v.v_emitted(id)) by {
            lemma_replied(cfg, v.v_heard(id), v.v_emitted(id));
        }
    }
    if answered(ans, v) {
        assert forall|id: u64| id % 4 == 0 implies #[trigger] replied(cfg, v.v_heard(id), v.v_emitted(id)) by {
            lemma_replied(cfg, v.v_heard(id), v.v_emitted(id));
        }
    }
}

/// The response of a server of configuration `cfg` to a request for its handler (RFC 9110).
pub open spec fn the_answer(cfg: SpecConfig) -> spec_fn(SpecRequest) -> SpecResponse {
    |q: SpecRequest| spec_answer(cert_names(cfg), q)
}

/// `slots_answered` at every view of the run.
#[verifier::opaque]
pub open spec fn answers_ok(run: Seq<SpecServer>) -> bool {
    forall|i: int| 0 <= i < run.len() ==> #[trigger] slots_answered(run[i])
}

/// Every slot's handshake deadline is `hs_deadline` of the time the slot was made (`started`), whatever its client sent
/// since: no packet refreshes it. And every connection ID it has issued went out, in the transport parameters or a
/// NEW_CONNECTION_ID frame, with the token the server's static key gives it (`tokens_sent`).
pub open spec fn slots_at(s: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> slot_from(s.cfg.reset_key, s.slots[c])
}

/// What a slot keeps from the time it was made: its handshake deadline, and the key of its reset tokens
/// (`theorem_reset_known`).
pub open spec fn slot_from(key: Seq<u8>, s: SpecSlot) -> bool {
    &&& hs_at(s)
    &&& quictls::api::qs_resets_with(s.q, key)
}

pub open spec fn hs_at(s: SpecSlot) -> bool {
    s.q.v_conn_spec().v_hs_dl_spec() == hs_deadline(s.started)
}

/// The reset tokens `q` has on the wire: every NEW_CONNECTION_ID frame of every datagram it ever sent, and the transport
/// parameters its TLS sends as a client reads them, give a connection ID the token `key` makes of it, the one a Stateless
/// Reset for that ID ends in (`unmatched_ok`, `theorem_reset_answer`).
#[verifier::opaque]
pub open spec fn tokens_sent(q: SpecQuicServer, key: Seq<u8>) -> bool {
    let log = q.v_conn_spec().out_log;
    &&& forall|n: int, a: int, j: int|
        0 <= n < log.len() && 0 <= a < log[n].packets.len() && 0 <= j < log[n].packets[a].frames.len()
            ==> (#[trigger] log[n].packets[a].frames[j] matches SpecFrame::NewConnectionId { cid, reset_token, .. }
            ==> reset_token == quic::stateless::rfc_reset_token(key, cid))
    &&& rfc_transport_params(q.tls.tp, false) matches Ok(p) && quictls::api::tp_token(p, key)
}

/// A slot's connection (`slot_from`) meets it.
pub proof fn lemma_tokens_sent(q: SpecQuicServer, key: Seq<u8>)
    requires
        quictls::api::qs_resets_with(q, key),
    ensures
        tokens_sent(q, key),
{
    reveal(tokens_sent);
    let log = q.v_conn_spec().out_log;
    assert forall|n: int, a: int, j: int|
        0 <= n < log.len() && 0 <= a < log[n].packets.len() && 0 <= j < log[n].packets[a].frames.len() implies (
    #[trigger] log[n].packets[a].frames[j] matches SpecFrame::NewConnectionId { cid, reset_token, .. } ==> reset_token
        == quic::stateless::rfc_reset_token(key, cid)) by {
        quictls::api::lemma_sent_token(q, key, n, a, j);
    }
}

/// A timer step at `now` ends the connection it serves if its handshake is unfinished at `hs_deadline` of its slot's
/// start: the connection leaves Open, so its slot is torn down.
pub open spec fn hs_ended(old: SpecServer, now: u64, rnd: SpecRand, new: SpecServer) -> bool {
    forall|c: ConnId, ev: Seq<AppEvent>|
        old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] timeout_step(
            old.slots[c].q,
            now,
            rnd.conn,
            new.slots[c].q,
            ev,
        ) && hs_open(old.slots[c].q) && now >= hs_deadline(old.slots[c].started) ==> !(
        new.slots[c].q.v_conn_spec().v_phase_spec() is Open)
}

/// The handshake deadline over the run: a client cannot hold a slot by sending packets without finishing the handshake
/// (docs/rca/2026-12-22-handshake-no-deadline.md). That the timer is set by then is `units_inv`'s `slots_inv`.
#[verifier::opaque]
pub open spec fn handshakes_ok(run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    &&& forall|i: int| 0 <= i < run.len() ==> #[trigger] slots_at(run[i])
    &&& forall|i: int|
        #![trigger units[i]]
        0 <= i < units.len() ==> (units[i] matches Unit::Timer { now, rnd } ==> hs_ended(
            run[i],
            now,
            rnd,
            run[i + 1],
        ))
}

/// The reveal of `server_ok` (each conjunct stays opaque until its own reveal).
pub broadcast proof fn reveal_server_ok(h: Seq<Ev>, cfg: SpecConfig)
    ensures
        #[trigger] server_ok(h, cfg) <==> exists|run: Seq<SpecServer>, units: Seq<Unit>| #[trigger]
            server_ok_run(h, cfg, run, units),
{
}

/// `server_ok` holds of the history `boot` leaves (`[Start { cfg }]`), with the one-view run and no unit: `run_ok`
/// and T1-T6 are satisfiable where Task 22's `boot` and Task 23's induction start.
pub proof fn lemma_server_ok_boot(cfg: SpecConfig, s0: SpecServer)
    requires
        s0.hist == seq![Ev::Start { cfg }],
        s0.cfg == cfg,
        first_view(s0),
    ensures
        server_ok(seq![Ev::Start { cfg }], cfg),
{
    let run = seq![s0];
    let units = Seq::<Unit>::empty();
    reveal(route_ok);
    reveal(conn_ok);
    reveal(admission_ok);
    reveal(requests_ok);
    assert(slots_held(s0));
    reveal(answers_ok);
    assert(slots_answered(s0));
    crate::reads::lemma_reads_boot(s0);
    reveal(handshakes_ok);
    reveal(resets_known);
    assert(slots_at(s0));
    lemma_draws_none(run);
    assert(run_ok(seq![Ev::Start { cfg }], cfg, run, units));
    lemma_wire_ok(run, units);
    crate::phases::lemma_keys_boot(s0);
    lemma_goaways_ok(run, units);
    lemma_resets_sent(run);
    lemma_closes(seq![Ev::Start { cfg }], cfg, run, units);
    crate::share::lemma_share(seq![Ev::Start { cfg }], cfg, run, units);
    crate::order::lemma_order_boot(run);
    assert(server_ok_run(seq![Ev::Start { cfg }], cfg, run, units));
}

/// The assembling lemma: a run whose units each meet `unit_ok` meets T1 and T6 (T2-T5 are per connection, from the
/// units' frames and relations: `lemma_turn_preserves`, Task 23).
pub proof fn lemma_server_ok_t1_t6(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        run_ok(h, cfg, run, units),
    ensures
        route_ok(run, units),
        admission_ok(run, units),
{
    reveal(route_ok);
    reveal(admission_ok);
    assert forall|i: int| #![trigger units[i]] 0 <= i < units.len() implies (units[i] matches Unit::Datagram {
        d,
        from,
        now,
        rnd,
    } ==> dispatch_ok(run[i], d, from, now, rnd, run[i + 1])) by {
        assert(unit_ok(run[i], units[i], run[i + 1]));
    }
    assert forall|i: int| 0 <= i < units.len() implies #[trigger] admitted_ok(run[i], run[i + 1]) by {
        assert(unit_ok(run[i], units[i], run[i + 1]));
    }
}

/// The one-view run of a booted server (no unit) meets T1-T6.
pub proof fn lemma_boot_run(cfg: SpecConfig, s0: SpecServer)
    requires
        s0.hist == seq![Ev::Start { cfg }],
        s0.cfg == cfg,
        first_view(s0),
    ensures
        server_ok_run(s0.hist, cfg, seq![s0], Seq::<Unit>::empty()),
{
    reveal(route_ok);
    reveal(conn_ok);
    reveal(admission_ok);
    reveal(requests_ok);
    assert(slots_held(s0));
    reveal(answers_ok);
    assert(slots_answered(s0));
    crate::reads::lemma_reads_boot(s0);
    reveal(handshakes_ok);
    reveal(resets_known);
    assert(slots_at(s0));
    lemma_draws_none(seq![s0]);
    assert(run_ok(s0.hist, cfg, seq![s0], Seq::<Unit>::empty()));
    crate::order::lemma_order_boot(seq![s0]);
    lemma_wire_ok(seq![s0], Seq::<Unit>::empty());
    crate::phases::lemma_keys_boot(s0);
    lemma_goaways_ok(seq![s0], Seq::<Unit>::empty());
    lemma_resets_sent(seq![s0]);
    lemma_closes(s0.hist, cfg, seq![s0], Seq::<Unit>::empty());
    crate::share::lemma_share(s0.hist, cfg, seq![s0], Seq::<Unit>::empty());
}

/// `handshakes_ok` after one step, from the step's own clauses.
pub proof fn lemma_handshakes_push(run: Seq<SpecServer>, units: Seq<Unit>, u: Unit, new: SpecServer)
    requires
        run.len() == units.len() + 1,
        handshakes_ok(run, units),
        slots_at(run.last()) ==> slots_at(new),
        slots_at(run.last()) ==> (u matches Unit::Timer { now, rnd } ==> hs_ended(run.last(), now, rnd, new)),
    ensures
        handshakes_ok(run.push(new), units.push(u)),
{
    reveal(handshakes_ok);
    let run2 = run.push(new);
    let units2 = units.push(u);
    let n = units.len() as int;
    assert(slots_at(run[n]));
    assert forall|i: int| 0 <= i < run2.len() implies #[trigger] slots_at(run2[i]) by {
        if i <= n {
            assert(run2[i] == run[i]);
        }
    }
    assert forall|i: int| #![trigger units2[i]] 0 <= i < units2.len() implies (units2[i] matches Unit::Timer {
        now,
        rnd,
    } ==> hs_ended(run2[i], now, rnd, run2[i + 1])) by {
        if i < n {
            assert(run2[i] == run[i] && run2[i + 1] == run[i + 1] && units2[i] == units[i]);
        }
    }
}

/// `resets_known` after an observed `Io` event: no datagram is read, and no connection moves.
proof fn lemma_resets_observe(run: Seq<SpecServer>, units: Seq<Unit>, e: Ev, new: SpecServer)
    requires
        run.len() == units.len() + 1,
        new.slots == run.last().slots,
        new.cfg == run.last().cfg,
        resets_known(run, units),
    ensures
        resets_known(run.push(new), units.push(Unit::Observe { e })),
{
    reveal(resets_known);
    let run2 = run.push(new);
    let units2 = units.push(Unit::Observe { e });
    assert forall|i: int, j: int, c: ConnId, k: int|
        #![trigger run2[i].slots.contains_key(c), reset_unit(run2, units2, j, k)]
        0 <= i <= j < units2.len() && run2[i].slots.contains_key(c) implies (reset_unit(run2, units2, j, k) matches Some(
        (d, a),
    ) ==> issued_tail(run2[i].slots[c].q, d, a, k)) by {
        assert(run2[i] == run[i] && run2[j] == run[j]);
        if j < units.len() {
            assert(units2[j] == units[j]);
            assert(run[i].slots.contains_key(c));
            assert(reset_unit(run2, units2, j, k) == reset_unit(run, units, j, k));
        }
    }
    assert forall|i: int, c: ConnId| 0 <= i < run2.len() && #[trigger] run2[i].slots.contains_key(c) implies tokens_sent(
        run2[i].slots[c].q,
        run2[i].cfg.reset_key,
    ) by {
        let o = if i < run.len() { i } else { run.len() - 1 };
        assert(run[o].slots.contains_key(c));
        assert(run2[i].slots == run[o].slots && run2[i].cfg == run[o].cfg);
    }
    assert forall|j: int| #![trigger units2[j]] 0 <= j < units2.len() implies (units2[j] matches Unit::Datagram { rnd, .. }
        ==> bits_drawn(run2[j].hist, rnd)) by {
        if j < units.len() {
            assert(units2[j] == units[j] && run2[j] == run[j]);
        }
    }
}

/// An observed `Io` event (`Unit::Observe`) extends a run meeting T1-T6 to one that still does: it routes nothing
/// (T1), changes no slot (T2-T5: `conn_moved` by equality) and admits nothing (T6).
pub proof fn lemma_run_observe(
    h: Seq<Ev>,
    cfg: SpecConfig,
    run: Seq<SpecServer>,
    units: Seq<Unit>,
    e: Ev,
    new: SpecServer,
)
    requires
        server_ok_run(h, cfg, run, units),
        observe_ok(run.last(), e, new),
        e matches Ev::Clock { slept, .. } ==> crate::settled::clocked_ok(run.last(), slept),
    ensures
        server_ok_run(new.hist, cfg, run.push(new), units.push(Unit::Observe { e })),
{
    let run2 = run.push(new);
    let units2 = units.push(Unit::Observe { e });
    let n = units.len() as int;
    let last = run[n];
    reveal(route_ok);
    reveal(conn_ok);
    reveal(admission_ok);
    assert(last.slots.dom().len() <= MAX_CONNS) by {
        if n == 0 {
            assert(last.slots.dom() =~= Set::<ConnId>::empty());
        } else {
            let i = n - 1;
            assert(admitted_ok(run[i], run[i + 1]));
        }
    }
    assert(new.slots == last.slots);
    assert(unit_ok(last, Unit::Observe { e }, new));
    assert forall|i: int| 0 <= i < units2.len() implies unit_ok(run2[i], #[trigger] units2[i], run2[i + 1]) by {
        if i < n {
            assert(run2[i] == run[i] && run2[i + 1] == run[i + 1] && units2[i] == units[i]);
        } else {
            assert(run2[i] == last && run2[i + 1] == new);
        }
    }
    assert forall|i: int| 0 <= i < units2.len() implies (#[trigger] run2[i + 1]).hist.take(run2[i].hist.len() as int)
        == run2[i].hist by {
        if i < n {
            assert(run2[i] == run[i] && run2[i + 1] == run[i + 1]);
            assert(run[i + 1].hist.take(run[i].hist.len() as int) == run[i].hist);
        } else {
            assert(run2[i] == last && run2[i + 1] == new);
            assert(new.hist.take(last.hist.len() as int) =~= last.hist);
        }
    }
    assert forall|i: int| 0 <= i < units2.len() implies unit_turn(run2[i], #[trigger] units2[i]) by {
        if i < n {
            assert(run2[i] == run[i] && units2[i] == units[i]);
        }
    }
    assert forall|i: int| 0 <= i < units2.len() implies crate::wake::worked_run(run2[i], #[trigger] units2[i], run2[i + 1]) by {
        if i < n {
            assert(run2[i] == run[i] && run2[i + 1] == run[i + 1] && units2[i] == units[i]);
        }
    }
    crate::draws::lemma_taken_rest(run, units, Unit::Observe { e }, new);
    let b = choose|b: int| crate::draws::taken(run, units, b);
    crate::draws::lemma_none_drew(run, units, run2, units2, b);
    assert forall|i: int| 0 <= i < units2.len() implies run2[i].hist.len() <= (#[trigger] run2[i + 1]).hist.len() by {
        if i < n {
            assert(run2[i] == run[i] && run2[i + 1] == run[i + 1]);
        }
    }
    assert(run_ok(new.hist, cfg, run2, units2)) by {
        crate::told_token::lemma_follows_push(run, units, Unit::Observe { e }, new);
    }
    lemma_resets_observe(run, units, e, new);
    assert forall|i: int| #![trigger units2[i]] 0 <= i < units2.len() implies (units2[i] matches Unit::Datagram {
        d,
        from,
        now,
        rnd,
    } ==> dispatch_ok(run2[i], d, from, now, rnd, run2[i + 1])) by {
        if i < n {
            assert(run2[i] == run[i] && run2[i + 1] == run[i + 1] && units2[i] == units[i]);
            assert(units[i] matches Unit::Datagram { d, from, now, rnd } ==> dispatch_ok(
                run[i],
                d,
                from,
                now,
                rnd,
                run[i + 1],
            ));
        }
    }
    assert forall|c: ConnId| #[trigger] conn_ok(run2, c) by {
        assert(conn_ok(run, c));
        assert forall|i: int|
            0 <= i < run2.len() - 1 && #[trigger] run2[i].slots.contains_key(c) && run2[i + 1].slots.contains_key(
                c,
            ) implies conn_moved(cert_names(run2[i].cfg), run2[i].slots[c].q, run2[i + 1].slots[c].q) by {
            if i < n {
                assert(run2[i] == run[i] && run2[i + 1] == run[i + 1]);
                assert(run[i].slots.contains_key(c) && run[i + 1].slots.contains_key(c));
            } else {
                assert(run2[i] == last && run2[i + 1] == new);
            }
        }
    }
    assert forall|i: int| 0 <= i < units2.len() implies #[trigger] admitted_ok(run2[i], run2[i + 1]) by {
        if i < n {
            assert(run2[i] == run[i] && run2[i + 1] == run[i + 1]);
            assert(admitted_ok(run[i], run[i + 1]));
        } else {
            assert(run2[i] == last && run2[i + 1] == new);
        }
    }
    reveal(requests_ok);
    assert(slots_held(last));
    assert forall|i: int| 0 <= i < run2.len() implies #[trigger] slots_held(run2[i]) by {
        if i <= n {
            assert(run2[i] == run[i]);
        }
    }
    reveal(answers_ok);
    assert(slots_answered(last));
    assert forall|i: int| 0 <= i < run2.len() implies #[trigger] slots_answered(run2[i]) by {
        if i <= n {
            assert(run2[i] == run[i]);
        }
    }
    lemma_wire_ok(run2, units2);
    crate::phases::lemma_keys_same(run, new);
    lemma_goaways_ok(run2, units2);
    lemma_resets_sent(run2);
    lemma_handshakes_push(run, units, Unit::Observe { e }, new);
    crate::reads::lemma_run_push_reads(run, units, Unit::Observe { e }, new);
    lemma_closes(new.hist, cfg, run2, units2);
    crate::share::lemma_share(new.hist, cfg, run2, units2);
    crate::order::lemma_order_push(run, units, Unit::Observe { e }, new);
}

/// `server_ok` holds after boot's history and one observation (the DF request's result, a clock read).
pub proof fn lemma_server_ok_boot_observe(cfg: SpecConfig, s0: SpecServer, e: Ev, s1: SpecServer)
    requires
        s0.hist == seq![Ev::Start { cfg }],
        s0.cfg == cfg,
        first_view(s0),
        observe_ok(s0, e, s1),
        e matches Ev::Clock { slept, .. } ==> crate::settled::clocked_ok(s0, slept),
    ensures
        server_ok(s1.hist, cfg),
{
    lemma_boot_run(cfg, s0);
    lemma_run_observe(s0.hist, cfg, seq![s0], Seq::<Unit>::empty(), e, s1);
    assert(server_ok_run(s1.hist, cfg, seq![s0].push(s1), Seq::<Unit>::empty().push(Unit::Observe { e })));
    reveal(server_ok);
}

/// Non-vacuity of `turn`'s statement (§5.3): `server_ok` before and after, with `turn_events_ok` between, is
/// satisfiable: boot's history, then a turn that reads the clock. (Before `Unit::Observe`, no run explained a `Clock`
/// event, so `server_ok` and `turn_events_ok` could not hold together: docs/rca/2026-12-03-turn-unsatisfiable.md.)
pub proof fn lemma_turn_satisfiable(cfg: SpecConfig, s0: SpecServer)
    requires
        s0.hist == seq![Ev::Start { cfg }],
        s0.cfg == cfg,
        first_view(s0),
    ensures
        server_ok(seq![Ev::Start { cfg }], cfg),
        server_ok(seq![Ev::Start { cfg }, Ev::Clock { read: 0, now: 0, slept: None }], cfg),
        turn_events_ok(seq![Ev::Start { cfg }], seq![Ev::Start { cfg }, Ev::Clock { read: 0, now: 0, slept: None }], 0),
{
    let e = Ev::Clock { read: 0, now: 0, slept: None };
    let s1 = SpecServer { hist: s0.hist.push(e), last_now: 0, ..s0 };
    lemma_server_ok_boot(cfg, s0);
    crate::settled::lemma_clocked_empty(s0, None);
    lemma_server_ok_boot_observe(cfg, s0, e, s1);
    assert(s1.hist =~= seq![Ev::Start { cfg }, e]);
    assert(s1.hist.take(1) =~= seq![Ev::Start { cfg }]);
}

// =====================================================================================================================
// T7 and T8's Verus half
// =====================================================================================================================

/// `floor(log2(n))`, 0 for n <= 1: the trees' height term of the O(d + log n) cost (rule 7).
pub open spec fn log2(n: nat) -> nat
    decreases n,
{
    if n <= 1 {
        0
    } else {
        1 + log2(n / 2)
    }
}

/// Per received or sent byte, per unit, and per tree level: set with headroom (§7.5): a fill may lower one, never
/// raise it without a ruling. Raised by the coordinator's ruling (b) of 2026-12-03 (RCA C23,
/// docs/rca/2026-12-03-turn-cost-below-callee-costs.md) so one turn covers the calls it makes: `lemma_unit_covers` (in
/// `units_g::costs`) proves each unit's share at least the callees' bounds.
pub closed spec fn c_turn_byte() -> nat {
    0x800_0000
}

pub closed spec fn c_turn_unit() -> nat {
    0x8000_0000_0000
}

pub closed spec fn c_turn_level() -> nat {
    0x1_0000
}

/// Per datagram a transmit may poll for: `c_poll_share()` and, for the height the two units before it may add, twelve
/// levels' share.
pub closed spec fn c_turn_poll() -> nat {
    0x40_0003_0000
}

/// T8's Verus half: the units one turn may tick, for `d_in` bytes received, `d_out` sent, and a server of size `n`.
pub open spec fn x_turn(d_in: nat, d_out: nat, n: nat) -> nat {
    c_turn_byte() * (d_in + d_out + 1) + 3 * (c_turn_unit() + c_turn_level() * (log2(n) + 1)) + 2 * MAX_POLLS as nat * (
    c_turn_poll() + c_turn_level() * (log2(n) + 1))
}

/// The largest size `n` a server reaches: the slots and the trees' caps.
pub closed spec fn n_max() -> nat {
    0x100_0000
}

/// `x_turn` at the caps (`d_in <= MAX_RECV`, `d_out <= MAX_POLLS * MAX_DATAGRAM`, `n <= n_max()`), a constant.
#[allow(non_snake_case)]
pub open spec fn X_TURN() -> nat {
    x_turn(MAX_RECV as nat, (MAX_POLLS * MAX_DATAGRAM) as nat, n_max())
}

proof fn lemma_log2_mono(a: nat, b: nat)
    requires
        a <= b,
    ensures
        log2(a) <= log2(b),
    decreases b,
{
    if a > 1 {
        lemma_log2_mono(a / 2, b / 2);
    }
}

/// `x_turn` at the largest size.
pub proof fn lemma_x_turn_size(d_in: nat, d_out: nat, n: nat)
    requires
        n <= n_max(),
    ensures
        x_turn(d_in, d_out, n) <= x_turn(d_in, d_out, n_max()),
{
    lemma_log2_mono(n, n_max());
    let b = c_turn_level();
    assert(b * (log2(n) + 1) <= b * (log2(n_max()) + 1)) by (nonlinear_arith)
        requires
            log2(n) <= log2(n_max()),
    ;
    lemma_turn_terms(log2(n), log2(n_max()));
}

/// `x_turn`'s two level terms at a larger height cost no less.
proof fn lemma_turn_terms(l: nat, k: nat)
    requires
        l <= k,
    ensures
        3 * (c_turn_unit() + c_turn_level() * (l + 1)) <= 3 * (c_turn_unit() + c_turn_level() * (k + 1)),
        2 * MAX_POLLS as nat * (c_turn_poll() + c_turn_level() * (l + 1)) <= 2 * MAX_POLLS as nat * (c_turn_poll()
            + c_turn_level() * (k + 1)),
{
    let b = c_turn_level();
    assert(b * (l + 1) <= b * (k + 1)) by (nonlinear_arith)
        requires
            l <= k,
    ;
    let q = 2 * MAX_POLLS as nat;
    let (x, y) = (c_turn_poll() + b * (l + 1), c_turn_poll() + b * (k + 1));
    assert(q * x <= q * y) by (nonlinear_arith)
        requires
            x <= y,
    ;
}

pub proof fn lemma_x_turn_max(d_in: nat, d_out: nat, n: nat)
    requires
        d_in <= MAX_RECV,
        d_out <= MAX_POLLS * MAX_DATAGRAM,
        n <= n_max(),
    ensures
        x_turn(d_in, d_out, n) <= X_TURN(),
{
    lemma_log2_mono(n, n_max());
    let a = c_turn_byte();
    assert(a * (d_in + d_out + 1) <= a * (MAX_RECV + MAX_POLLS * MAX_DATAGRAM + 1)) by (nonlinear_arith)
        requires
            d_in + d_out + 1 <= MAX_RECV + MAX_POLLS * MAX_DATAGRAM + 1,
    ;
    lemma_turn_terms(log2(n), log2(n_max()));
}

// The units' shares of `x_turn` (Task 22): `turn` runs a due timer and then a datagram or a backlog step, each
// with `transmit` on the slot it touched (`x_two` sums them). A unit's per-call bound is in its own `size()` (rule 7), and a unit may grow the
// size by `size_step()`, so `transmit` runs at most at `log2(n + size_step()) <= log2(n) + 11`; the shares are set so
// that both units and `turn`'s own work fit `x_turn` at the turn's starting size (`lemma_units_fit_turn`).

/// The most one unit grows `size()`: an accepted slot with its CIDs, its timer and backlog entries, or a transmit's
/// newly issued CIDs (2^10, with headroom).
pub open spec fn size_step() -> nat {
    0x400
}

/// A unit's own per-unit and per-level shares: half of `c_turn_unit()` and a quarter of `c_turn_level()`. The unit share
/// is derived, not chosen: the least power of two over a backlog unit's fixed calls (about 3.94e13 at N4's
/// `EV_DATA_CAP` and N5's 34 updates; `units_g::costs::lemma_unit_covers`).
pub closed spec fn c_unit_share() -> nat {
    0x4000_0000_0000
}

pub closed spec fn c_level_share() -> nat {
    0x4000
}

/// One poll of a transmit: the least power of two over one `QuicServerApi::transmit` call (`units_g::transmit::lemma_tx_room`).
pub closed spec fn c_poll_share() -> nat {
    0x40_0000_0000
}

/// One poll's work at size `n`, bytes aside.
pub open spec fn x_poll(n: nat) -> nat {
    c_poll_share() + c_level_share() * (log2(n) + 1)
}

/// A transmit's work at size `n`, bytes aside: its bookkeeping (a unit) and at most `MAX_POLLS` polls.
pub open spec fn x_polls(n: nat) -> nat {
    x_unit(n) + MAX_POLLS as nat * x_poll(n)
}

/// One unit's work at size `n`, bytes aside; also `turn`'s own work (clock, deadline, records, dispatch).
pub open spec fn x_unit(n: nat) -> nat {
    c_unit_share() + c_level_share() * (log2(n) + 1)
}

/// `Units::on_datagram` for `d` received bytes (the answer it may send, Version Negotiation, is one
/// datagram of bounded size, within the unit term).
pub open spec fn x_datagram(d: nat, n: nat) -> nat {
    c_turn_byte() * (d + 1) + x_unit(n)
}

/// `Units::on_timer`: one due slot.
pub open spec fn x_timer(n: nat) -> nat {
    x_unit(n)
}

/// `Units::pump`: one backlog step.
pub open spec fn x_pump(n: nat) -> nat {
    x_unit(n)
}

/// `Units::transmit` for `d_out` bytes sent in at most `MAX_POLLS` datagrams.
pub open spec fn x_transmit(d_out: nat, n: nat) -> nat {
    c_turn_byte() * d_out + x_polls(n)
}

/// Looking for one of a pool's four ranges among another pool's candidates (`units_g::draw::clash`).
pub open spec fn x_clash() -> nat {
    0x10_0000
}

/// The look at whether a slot's spare part of the pool is fresh (`Units::spare`): four table lookups.
pub open spec fn x_spare() -> nat {
    0x200_0000
}

/// A turn's units and their transmits, summed, each transmit after a drain (`x_drain`): with a timer due, its unit, the look at its pool (`x_clash`) and its transmit
/// first (`Units::on_timer`, `Units::transmit`), then the look at which connection the work is for (`Units::aim`), a datagram's or a
/// backlog's unit, one timer unit (`Units::on_timer_of`: ahead of the work, on its connection, or after it, on the one due again; each
/// after a look at its pool), and a transmit, each at the largest size the ones before it leave. `d_out` is what both transmits send. Below `x_turn` (`lemma_two_fit`).
pub open spec fn x_two(due: bool, d_in: nat, d_out: nat, n: nat) -> nat {
    if due {
        x_timer(n) + x_clash() + x_drain() + x_transmit(0, n + size_step()) + x_datagram(d_in, n + 3 * size_step()) + 3 * x_spare() + x_timer(
            n + 3 * size_step(),
        ) + x_drain() + x_transmit(d_out, n + 4 * size_step())
    } else {
        x_datagram(d_in, n + size_step()) + 3 * x_spare() + x_timer(n + size_step()) + x_drain() + x_transmit(d_out, n + 2 * size_step())
    }
}

/// The most bytes one transmit sends: quic's most datagrams in one wake (`MAX_POLL_DGRAMS`), each at most `MAX_DATAGRAM`.
pub open spec fn out_max() -> nat {
    MAX_POLL_DGRAMS as nat * MAX_DATAGRAM as nat
}

/// What a turn's second half may need: a unit on the longest datagram, a timer's, then a drain and a transmit, at any size a
/// server reaches.
pub open spec fn x_half_max() -> nat {
    x_datagram(MAX_RECV as nat, n_max()) + x_spare() + x_timer(n_max()) + x_drain() + x_transmit(out_max(), n_max())
}

/// The bytes the `Recv` events of `h` carry (T8's `d_in` over a stretch of the history).
pub open spec fn recv_bytes(h: Seq<Ev>) -> nat
    decreases h.len(),
{
    if h.len() == 0 {
        0
    } else {
        recv_bytes(h.drop_last()) + match h.last() {
            Ev::Recv { bytes, .. } => bytes.len(),
            _ => 0,
        }
    }
}

/// T8's `d_in` and `d_out` for a turn from history `h0` to `h1`: the bytes of the events it appended.
pub open spec fn turn_in(h0: Seq<Ev>, h1: Seq<Ev>) -> nat {
    recv_bytes(h1.subrange(h0.len() as int, h1.len() as int))
}

pub open spec fn turn_out(h0: Seq<Ev>, h1: Seq<Ev>) -> nat {
    sent_bytes(h1.subrange(h0.len() as int, h1.len() as int))
}

/// The bytes the `Sent` events of `h` carry (T8's `d_out` over a stretch of the history).
pub open spec fn sent_bytes(h: Seq<Ev>) -> nat
    decreases h.len(),
{
    if h.len() == 0 {
        0
    } else {
        sent_bytes(h.drop_last()) + match h.last() {
            Ev::Sent { bytes, .. } => bytes.len(),
            _ => 0,
        }
    }
}

proof fn lemma_log2_double(n: nat)
    requires
        n >= 1,
    ensures
        log2(2 * n) == 1 + log2(n),
{
    assert(2 * n / 2 == n);
}

/// A unit's growth adds at most 11 to the trees' height term.
pub proof fn lemma_log2_step(n: nat)
    ensures
        log2(n + size_step()) <= log2(n) + 11,
{
    if n >= size_step() {
        lemma_log2_mono(n + size_step(), 2 * n);
        lemma_log2_double(n);
    } else {
        lemma_log2_mono(n + size_step(), 2047);
        assert(log2(2047) == 10) by (compute);
    }
}

/// One unit at size `n0` (a datagram of `d_in` bytes; a timer or pump unit is `d_in == 0`'s case, since
/// `x_timer(n) == x_pump(n) <= x_datagram(0, n)`), then `transmit` at the size the unit left (`n1`), then `turn`'s own
/// work, fit `x_turn(d_in, d_out, n0)`.
pub proof fn lemma_units_fit_turn(d_in: nat, d_out: nat, n0: nat, n1: nat)
    requires
        n1 <= n0 + size_step(),
    ensures
        x_datagram(d_in, n0) + x_transmit(d_out, n1) + x_unit(n0) <= x_turn(d_in, d_out, n0),
        x_timer(n0) <= x_datagram(0, n0),
        x_pump(n0) <= x_datagram(0, n0),
{
    lemma_log2_step(n0);
    lemma_log2_mono(n1, n0 + size_step());
    lemma_shares();
    let l0 = log2(n0);
    let l1 = log2(n1);
    let cu = c_turn_unit();
    let cl = c_turn_level();
    let su = c_unit_share();
    let sl = c_level_share();
    assert(sl * (l1 + 1) <= sl * (l0 + 12)) by (nonlinear_arith)
        requires
            l1 <= l0 + 11,
    ;
    assert(su + sl * (l0 + 12) <= cu + cl * (l0 + 1)) by (nonlinear_arith)
        requires
            cu == 2 * su,
            cl == 4 * sl,
            8 * sl <= su,
    ;
    let t = cu + cl * (l0 + 1);
    assert(x_unit(n0) <= t) by (nonlinear_arith)
        requires
            x_unit(n0) == su + sl * (l0 + 1),
            su + sl * (l0 + 12) <= t,
    ;
    assert(x_unit(n1) <= t);
    let tp = c_turn_poll() + cl * (l0 + 1);
    assert(sl * (l0 + 12) <= 12 * sl + cl * (l0 + 1)) by (nonlinear_arith)
        requires
            cl == 4 * sl,
    ;
    assert(x_poll(n1) <= tp);
    let p = MAX_POLLS as nat;
    assert(p * x_poll(n1) <= 2 * p * tp) by (nonlinear_arith)
        requires
            x_poll(n1) <= tp,
    ;
    assert(c_turn_byte() * (d_in + 1) + c_turn_byte() * d_out == c_turn_byte() * (d_in + d_out + 1)) by (
    nonlinear_arith);
}

/// A unit costs no less at a larger size.
pub proof fn lemma_x_mono(a: nat, b: nat)
    requires
        a <= b,
    ensures
        x_unit(a) <= x_unit(b),
        forall|d: nat| #[trigger] x_datagram(d, a) <= x_datagram(d, b),
        forall|d: nat| #[trigger] x_transmit(d, a) <= x_transmit(d, b),
        x_poll(a) <= x_poll(b),
        x_polls(a) <= x_polls(b),
{
    lemma_log2_mono(a, b);
    let sl = c_level_share();
    assert(sl * (log2(a) + 1) <= sl * (log2(b) + 1)) by (nonlinear_arith)
        requires
            log2(a) <= log2(b),
    ;
    assert(MAX_POLLS as nat * x_poll(a) <= MAX_POLLS as nat * x_poll(b)) by (nonlinear_arith)
        requires
            x_poll(a) <= x_poll(b),
    ;
}

/// More bytes cost no less.
pub proof fn lemma_bytes_mono(a: nat, b: nat, n: nat)
    requires
        a <= b,
    ensures
        x_datagram(a, n) <= x_datagram(b, n),
        x_transmit(a, n) <= x_transmit(b, n),
{
    let c = c_turn_byte();
    assert(c * (a + 1) <= c * (b + 1) && c * a <= c * b) by (nonlinear_arith)
        requires
            a <= b,
    ;
}

/// Four units' growth adds at most 12 to the trees' height term.
proof fn lemma_log2_four(n: nat)
    ensures
        log2(n + 4 * size_step()) <= log2(n) + 12,
{
    if n >= 4 * size_step() {
        lemma_log2_mono(n + 4 * size_step(), 2 * n);
        lemma_log2_double(n);
    } else {
        lemma_log2_mono(n + 4 * size_step(), 8191);
        assert(log2(8191) == 12) by (compute);
    }
}

/// The two units and their transmits fit `x_turn` of the turn's own bytes at its starting size: `x_turn` has six unit
/// shares for the halves' five units and the look at a pool, and a poll's share for each poll of the two transmits.
pub proof fn lemma_two_fit(due: bool, d_in: nat, d_out: nat, n: nat)
    ensures
        x_two(due, d_in, d_out, n) <= x_turn(d_in, d_out, n),
{
    lemma_log2_four(n);
    let m = n + 4 * size_step();
    lemma_x_mono(n, m);
    lemma_x_mono(n + size_step(), m);
    lemma_x_mono(n + 2 * size_step(), m);
    lemma_x_mono(n + 3 * size_step(), m);
    let (l, k) = (log2(n), log2(m));
    let u = x_unit(m);
    let q = x_poll(m);
    let p = MAX_POLLS as nat;
    let c = c_turn_byte();
    assert(c * (d_in + 1) + c * d_out == c * (d_in + d_out + 1)) by (nonlinear_arith);
    lemma_x_drain_bound();
    assert(x_two(due, d_in, d_out, n) <= c * (d_in + d_out + 1) + 5 * u + 2 * p * q + x_clash() + 3 * x_spare() + 2 * x_drain()) by {
        assert(x_transmit(0, m) == u + p * q) by (nonlinear_arith)
            requires
                x_transmit(0, m) == c * 0 + (u + p * q),
        ;
        assert(2 * p * q == p * q + p * q) by (nonlinear_arith);
        assert(x_transmit(d_out, m) == c * d_out + (u + p * q));
    }
    let (su, sl) = (c_unit_share(), c_level_share());
    lemma_turn_values();
    assert(sl * (k + 1) <= sl * (l + 13)) by (nonlinear_arith)
        requires
            k <= l + 12,
    ;
    let y = sl * (l + 1);
    assert(sl * (l + 13) == y + 12 * sl) by (nonlinear_arith)
        requires
            y == sl * (l + 1),
    ;
    let t = c_turn_unit() + c_turn_level() * (l + 1);
    let tp = c_turn_poll() + c_turn_level() * (l + 1);
    assert(c_turn_level() * (l + 1) == 4 * y) by (nonlinear_arith)
        requires
            c_turn_level() == 4 * sl,
            y == sl * (l + 1),
    ;
    assert(5 * u + x_clash() + 3 * x_spare() <= 3 * t);
    assert(q <= tp);
    assert(2 * p * q <= 2 * p * tp) by (nonlinear_arith)
        requires
            q <= tp,
    ;
}

/// A turn's budget covers its second half once a timer's unit and its transmit of `out` bytes are paid.
pub proof fn lemma_half_left(n0: nat, n1: nat, out: nat)
    requires
        n0 <= n_max(),
        n1 <= n_max(),
        out <= out_max(),
    ensures
        x_timer(n0) + x_clash() + x_drain() + x_transmit(out, n1) + x_half_max() + 2 * x_spare() <= X_TURN(),
{
    lemma_x_mono(n0, n_max());
    lemma_x_mono(n1, n_max());
    lemma_bytes_mono(out, out_max(), n_max());
    assert(log2(n_max()) == 24) by (compute);
    lemma_turn_values();
    let (c, p, u, q) = (c_turn_byte(), MAX_POLLS as nat, x_unit(n_max()), x_poll(n_max()));
    let full = (MAX_POLLS * MAX_DATAGRAM) as nat;
    let t = c_turn_unit() + c_turn_level() * 25;
    let tp = c_turn_poll() + c_turn_level() * 25;
    assert(X_TURN() == c * (MAX_RECV as nat + full + 1) + 3 * t + 2 * p * tp);
    assert(u == c_unit_share() + c_level_share() * 25);
    assert(x_timer(n_max()) == u);
    assert(x_transmit(out_max(), n_max()) == c * out_max() + (u + p * q));
    lemma_x_drain_bound();
    assert(x_half_max() == c * (MAX_RECV as nat + 1) + 2 * u + x_drain() + (c * out_max() + (u + p * q)) + x_spare());
    assert(x_transmit(out, n1) <= x_transmit(out, n_max()));
    assert(x_timer(n0) <= u);
    assert(u == 0x4000_0000_0000 + 0x4000 * 25);
    assert(q == 0x40_0000_0000 + 0x4000 * 25);
    assert(p == 1024);
    assert(full == 1024 * 1200 && out_max() == 673 * 1200);
    assert(t == 0x8000_0000_0000 + 0x1_0000 * 25);
    assert(tp == 0x40_0003_0000 + 0x1_0000 * 25);
    assert(c == 0x800_0000);
    assert(x_timer(n1) == x_unit(n1));
    assert(c * (MAX_RECV as nat + full + 1) == c * (MAX_RECV as nat + 1) + c * full) by (nonlinear_arith);
    assert(p * q <= p * tp) by (nonlinear_arith)
        requires
            q <= tp,
    ;
    assert(2 * p * tp == p * tp + p * tp) by (nonlinear_arith);
    assert(5 * u + x_clash() + 3 * x_spare() + 2 * x_drain() + 2 * (c * out_max()) <= 3 * t + c * full);
    assert(x_transmit(out_max(), n_max()) + x_drain() + x_half_max() + 2 * x_spare() + u + x_clash() <= X_TURN());
}

/// The halves' costs, each at the size it ran at, sum to at most `x_two`; `n2`: the size after the first half, `n4` at the
/// last transmit.
pub proof fn lemma_two_sum(due: bool, d_in: nat, o1: nat, o2: nat, n0: nat, n1: nat, n2: nat, n4: nat)
    requires
        due ==> n1 <= n0 + size_step() && n2 <= n1 + size_step() && n4 <= n2 + 2 * size_step(),
        !due ==> n2 == n0 && o1 == 0 && n4 <= n2 + 2 * size_step(),
    ensures
        (if due { x_timer(n0) + x_clash() + x_drain() + x_transmit(o1, n1) } else { 0 }) + x_datagram(d_in, n2 + size_step()) + 3 * x_spare()
            + x_timer(n2 + size_step()) + x_drain() + x_transmit(o2, n4) <= x_two(due, d_in, o1 + o2, n0),
{
    let c = c_turn_byte();
    assert(c * o1 + c * o2 == c * (o1 + o2)) by (nonlinear_arith);
    let s = size_step();
    if due {
        lemma_x_mono(n1, n0 + s);
        lemma_x_mono(n2 + s, n0 + 3 * s);
        lemma_x_mono(n4, n0 + 4 * s);
        assert(x_transmit(o1, n0 + s) == c * o1 + x_polls(n0 + s));
        assert(x_transmit(0, n0 + s) == x_polls(n0 + s)) by (nonlinear_arith)
            requires
                x_transmit(0, n0 + s) == c * 0 + x_polls(n0 + s),
        ;
    } else {
        lemma_x_mono(n4, n0 + 2 * s);
        lemma_x_mono(n2 + s, n0 + s);
    }
}

/// The shares' relation to the turn's constants: half the per-unit, a quarter of the per-level, and the per-level
/// share at most an eighth of the per-unit share (what `lemma_units_fit_turn` needs for a unit's growth of the tree
/// height term, `lemma_log2_step`).
pub proof fn lemma_shares()
    ensures
        c_turn_unit() == 2 * c_unit_share(),
        c_turn_level() == 4 * c_level_share(),
        8 * c_level_share() <= c_unit_share(),
        c_turn_poll() == c_poll_share() + 12 * c_level_share(),
{
}

/// T7: the memory reserved per connection at accept (its fixed buffers and tree caps), and the server's own tables.
/// The per-slot cap is derived, not chosen (coordinator's ruling (c), 2026-12-03): `QuicServerApi`'s cap, itself the
/// sum of the glue's, TLS's and its own (`quictls::compose::lemma_qs_mem_parts`), down to the connection's and h3's
/// (`quic::h3_server_compose::lemma_h3s_mem_parts`, and the connection's `Connection::lemma_mem`, crates/quic/src/conn/mem.rs).
pub closed spec fn mem_conn() -> nat {
    quictls::api::mem_qs()
}

pub closed spec fn mem_tables() -> nat {
    0xab_0000
}

#[allow(non_snake_case)]
pub open spec fn MEM_TOTAL() -> nat {
    MAX_CONNS as nat * mem_conn() + mem_tables()
}

/// The closed constants' values, for `compose` (T7's and T8's sums).
pub proof fn lemma_theorem_mem_values()
    ensures
        mem_tables() == 0xab_0000,
        mem_conn() == quictls::api::mem_qs(),
        n_max() == 0x100_0000,
{
}

pub proof fn lemma_turn_values()
    ensures
        c_turn_byte() == 0x800_0000,
        c_turn_unit() == 0x8000_0000_0000,
        c_turn_level() == 0x1_0000,
        c_unit_share() == 0x4000_0000_0000,
        c_level_share() == 0x4000,
        c_turn_poll() == 0x40_0003_0000,
        c_poll_share() == 0x40_0000_0000,
{
}

/// The memory the slots hold: the sum of their `mem` (each its `QuicServerApi::mem_len`).
pub open spec fn slots_mem(m: Map<ConnId, SpecSlot>) -> nat
    decreases m.dom().len(),
    via slots_mem_decreases
{
    if m.dom().finite() && m.dom().len() > 0 {
        let c = m.dom().choose();
        m[c].mem + slots_mem(m.remove(c))
    } else {
        0
    }
}

#[via_fn]
proof fn slots_mem_decreases(m: Map<ConnId, SpecSlot>) {
    if m.dom().finite() && m.dom().len() > 0 {
        let c = m.dom().choose();
        assert(m.dom().contains(c));
        assert(m.remove(c).dom() =~= m.dom().remove(c));
    }
}

/// T7 of a view: every slot within its reservation, and their sum with the tables within `MEM_TOTAL`.
pub open spec fn mem_ok(s: SpecServer) -> bool {
    &&& s.slots.dom().len() <= MAX_CONNS
    &&& forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> s.slots[c].mem <= mem_conn()
}

// =====================================================================================================================
// Fresh CIDs (SCT-R10, quinn's `new_cid` loop): a unit that hands the connection random bytes first redraws every
// CID range of them that collides, from the pool's spares
// =====================================================================================================================

/// The spares one unit may redraw a colliding CID range from (SCT-R10's K): one per range.
pub const DRAW_K: usize = 12;

/// The CID ranges of a pool (N9): the first 8 bytes of each of the four 24-byte slices that open the connection's,
/// the refeed's and the completion's parts (`rand_of`).
pub const N_RANGES: usize = 12;

/// Where the spares start: after the public parts `rand_of` takes, the last of them the 32-byte ServerHello random.
pub const SPARE_OFF: usize = 3 * RAND_LEN + 32;

/// Range `j`'s offset in the pool.
pub open spec fn range_off(j: int) -> int {
    RAND_LEN as int * (j / 4) + 24 * (j % 4)
}

/// Candidate `c`'s offset: range `c`, or spare `c - N_RANGES`.
pub open spec fn cand_off(c: int) -> int {
    if c < N_RANGES {
        range_off(c)
    } else {
        SPARE_OFF + 8 * (c - N_RANGES)
    }
}

pub open spec fn cand(p: Seq<u8>, c: int) -> Seq<u8> {
    p.subrange(cand_off(c), cand_off(c) + 8)
}

pub open spec fn n_cands() -> int {
    N_RANGES + DRAW_K
}

/// The client's DCID a datagram's `accept` registers besides the drawn CIDs (`initial_dcid`), when the datagram may open a
/// connection (`shell_route`: the table's own route, or past a token of another address).
pub open spec fn draw_od(t: SpecTable, d: Seq<u8>) -> Option<Seq<u8>> {
    if fresh_initial(d, t) {
        initial_od(d)
    } else {
        None
    }
}

/// A client Initial's DCID (`quic::header::initial_dcid`).
pub open spec fn initial_od(d: Seq<u8>) -> Option<Seq<u8>> {
    match rfc_long_header(d) {
        Some(SpecHeader::Long { ty: LongType::Initial, dcid, .. }) => Some(dcid),
        _ => None,
    }
}

/// Candidate `c` of pool `p` cannot be a fresh CID: the table holds it, it is the client's DCID `od`, or another
/// candidate equals it.
pub open spec fn bad_cand(p: Seq<u8>, t: SpecTable, od: Option<Seq<u8>>, c: int) -> bool {
    ||| find_key(t.cids, cand(p, c)) is Some
    ||| od == Some(cand(p, c))
    ||| exists|c2: int| 0 <= c2 < n_cands() && c2 != c && #[trigger] cand(p, c2) == cand(p, c)
}

/// SCT-R10's deferral: more than `DRAW_K` of the pool's candidates are bad, so redrawing at most `DRAW_K` ranges is not
/// sure to give distinct CIDs new to the table and to `od`.
pub open spec fn starved(p: Seq<u8>, t: SpecTable, od: Option<Seq<u8>>) -> bool {
    vstd::set_lib::set_int_range(0, n_cands()).filter(|c: int| bad_cand(p, t, od, c)).len() > DRAW_K
}

/// One of the second part's candidates (the four a second run of a turn draws from) is bad for the table: in it already, or
/// another candidate too. The first part's four a timer of the turn may itself have put there.
pub open spec fn spare_bad(p: Seq<u8>, t: SpecTable) -> bool {
    exists|c: int| 4 <= c < 8 && #[trigger] bad_cand(p, t, None, c)
}

/// Byte `i` of a pool lies in a CID range.
pub open spec fn in_ranges(i: int) -> bool {
    exists|j: int| 0 <= j < N_RANGES && #[trigger] range_off(j) <= i < range_off(j) + 8
}

/// The two pools have a candidate connection ID, 8 random bytes, in common.
pub open spec fn pools_clash(p: Seq<u8>, q: Seq<u8>) -> bool {
    exists|a: int, c: int| 0 <= a < n_cands() && 0 <= c < n_cands() && #[trigger] cand(p, a) == #[trigger] cand(q, c)
}

/// `p2` is pool `p` in every byte outside the CID ranges.
pub open spec fn rest_kept(p2: Seq<u8>, p: Seq<u8>) -> bool {
    &&& p.len() == crate::io::RAND_POOL && p2.len() == crate::io::RAND_POOL
    &&& forall|i: int| 0 <= i < crate::io::RAND_POOL && !in_ranges(i) ==> p2[i] == p[i]
}

/// Every CID range of `p2` is one of the IDs `g`.
pub open spec fn own_ranges(p2: Seq<u8>, g: Seq<Seq<u8>>) -> bool {
    forall|j: int| 0 <= j < N_RANGES ==> g.contains(#[trigger] cand(p2, j))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
//# For the purposes of
//# avoiding amplification prior to address validation, servers MUST
//# count all of the payload bytes received in datagrams that are
//# uniquely attributed to a single connection.
/// `p2` is what datagram `d` is received with when pool `p` has no fresh connection IDs to give (`starved`): every other byte of `p`, and in
/// each CID range an ID that `d`'s connection issued before, which it never issues again. So the datagram is received and counted, and no ID is new.
pub open spec fn lent_to(old: SpecServer, d: Seq<u8>, p: Seq<u8>, p2: Seq<u8>) -> bool {
    &&& route_spec(old.route, d) matches SpecRoute::Existing(c) && old.slots.contains_key(c) && own_ranges(p2, quictls::drawn::draws_of(old.slots[c].q))
    &&& starved(p, old.route, None)
    &&& rest_kept(p2, p)
}

/// `p2` is pool `p` with some CID ranges redrawn: every other byte kept, each range the original or one of the spares.
pub open spec fn drawn_pool(p2: Seq<u8>, p: Seq<u8>) -> bool {
    &&& p.len() == crate::io::RAND_POOL && p2.len() == crate::io::RAND_POOL
    &&& forall|i: int| 0 <= i < crate::io::RAND_POOL && !in_ranges(i) ==> p2[i] == p[i]
    &&& forall|j: int| 0 <= j < N_RANGES ==> #[trigger] spared(p, j, cand(p2, j))
    // no candidate of `p` serves twice: two ranges hold the same bytes only where two candidates of `p` do
    &&& forall|j: int, c: int|
        0 <= j < c < N_RANGES && #[trigger] cand(p2, j) == #[trigger] cand(p2, c) ==> pool_repeats(p, cand(p2, j))
}

/// Two candidates of `p` hold `x`.
pub open spec fn pool_repeats(p: Seq<u8>, x: Seq<u8>) -> bool {
    exists|a: int, b: int| 0 <= a < n_cands() && 0 <= b < n_cands() && a != b && #[trigger] cand(p, a) == x && #[trigger] cand(p, b) == x
}

/// `x` is range `j` of pool `p` or one of its spares.
pub open spec fn spared(p: Seq<u8>, j: int, x: Seq<u8>) -> bool {
    exists|c: int| (c == j || N_RANGES <= c < n_cands()) && #[trigger] cand(p, c) == x
}

// The other half of the two rules below. A new connection ID is no live connection's, retired ones included (`fresh_pool`: none
// is in the table, and every issued one is, `unissued`). That it is no dropped connection's either is not proved: the server
// keeps no list of them, so it rests on `Io::random` not giving the same 8 bytes again (docs/carryovers.tsv sc-reset-cid-reuse).
// Nor is it proved that the ID's token was never revealed: a reset answers any 8 bytes no connection has, ours or not, so a
// peer that asks for M IDs holds M tokens, and an ID drawn later is one of them with chance M/2^64, about N*M/2^64 over N IDs
// (docs/carryovers.tsv sc-reset-foreign-id).
//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.2
//= type=exception
//= reason=Proved against every live connection (fresh_pool). Against a dropped one, and against an ID nobody was given whose token a reset revealed, it rests on the draw of 8 random bytes.
//# This method for
//# choosing the stateless reset token means that the combination of
//# connection ID and static key MUST NOT be used for another connection.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-10.3.2
//= type=exception
//= reason=No list of reset connection IDs is kept, and a reset answers IDs we never issued too. A new one is 8 random bytes, so after M resets it is one of theirs with chance M/2^64.
//# A connection ID from a connection
//# that is reset by revealing the stateless reset token MUST NOT be
//# reused for new connections at nodes that share a static key.
/// The ranges of `p` are fresh: new to the table, not `od`, and pairwise distinct.
pub open spec fn fresh_pool(p: Seq<u8>, t: SpecTable, od: Option<Seq<u8>>) -> bool {
    forall|j: int|
        0 <= j < N_RANGES ==> {
            &&& find_key(t.cids, #[trigger] cand(p, j)) is None
            &&& od != Some(cand(p, j))
            &&& forall|i: int| 0 <= i < j ==> cand(p, i) != cand(p, j)
        }
}

} // verus!

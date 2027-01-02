//! The server's QUIC connection (RFC 9000): one `Connection` joins the packet number spaces,
//! CRYPTO streams, `Streams`, connection IDs, paths and lifecycle. Sans-IO: the shell hands in
//! decrypted packets, datagram sizes, times and randomness, and the TLS calls below.
//!
//! Caller obligations, which `Connection` cannot state as `requires`:
//! - Drain `poll_stream_events` to let the streams go on: a stream delivers nothing more while one of its events is
//!   queued, and its bytes return their flow-control credit only when polled (ruling H34F-R15). The queue itself is
//!   bounded by proof (`wf_ev`: at most `EV_CAP` events, reserved once at `accept`), so a caller that polls late
//!   stalls its streams but never grows memory. `H3Server::pump` polls after every input.
//! - After `on_timeout(now)`, poll `poll_transmit` to None before sleeping until `next_timeout`:
//!   `settled_later` proves that timer is then later than `now`, so the sleep cannot spin. The poll loop
//!   ends: every datagram lowers `poll_left`, at most `MAX_POLL_DGRAMS` in any state (conn/poll_term.rs).
//! - Apply each `poll_cid_updates` output to the `CidTable`, in order, before routing the next
//!   datagram. Then the table holds only tokens of CIDs we have used and never those of retired
//!   CIDs (§10.3.1), each connection registers at most `PEER_CID_CAP` tokens, and
//!   `CidTable::apply(AddToken)` never fails at `MAX_TOKENS`. `tokens_registered` can lag
//!   `used_tokens()` between polls (a retirement in `on_new_cid` shrinks the latter), so that is
//!   an ensures of `poll_cid_updates` and not part of `wf`.
//!
//! Registration: every active local CID, and `odcid` until a Handshake packet is processed, goes
//! through `cid_updates`. Each `issue` pushes its `Add`, each retirement its `Remove`,
//! `record_packet` of the first Handshake packet the `Remove(odcid)`, and a `Remove` is queued before its replacement `Add`.
//! So at every prefix of a poll a connection owns at most `ISSUE_CAP_ACTIVE` active CIDs plus
//! `odcid`, `PER_CONN` table entries, and `apply(Add)` fails only on a key collision.
use vstd::prelude::*;
use vstd::slice::{slice_subrange, slice_to_vec};
use crate::mem::exact_copy;
// Used only in ghost code, which a plain `cargo build` erases.
#[allow(unused_imports)]
use vstd::multiset::Multiset;

use crate::ack::*;
#[cfg(verus_keep_ghost)]
use crate::ask::{m_cid, node_bytes, slot_bytes};
use crate::ack_track::*;
use crate::cid::*;
use crate::codes::*;
use byteq::capvec::CapVec;
use byteq::budget::{tick, Budget};
use byteq::queue::MAX_QUEUE;
use crate::crypto_stream::*;
#[allow(unused_imports)]
use crate::crypto_count::*;
use crate::datagram::*;
use crate::frame::*;
use crate::handshake::*;
use crate::lifecycle::*;
use crate::path::*;
use crate::payload::*;
use crate::pn::*;
use crate::recovery::*;
use crate::recovery::spaces::RecSpaces;
#[allow(unused_imports)]
use crate::api_spec::conn_view::RxPkt;
#[allow(unused_imports)]
use crate::api_spec::conn_view::SpecPns;
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use crate::api_spec::conn_view::pns_of;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api_spec::acks::{frames_retire, frames_timed, packet_says, retires_other, told_same};
#[allow(unused_imports)]
use crate::api_spec::crypto_log::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::ld_run::lemma_grew_refl;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_crypt::{conn_crypt, crypt, lemma_crypt_ack, lemma_crypt_did, lemma_crypt_none, lemma_crypt_on, lemma_crypt_ran, lemma_crypt_step, lemma_crypt_took, lemma_rec_piece, lemma_report_took, piece_heard, rec_heard};
use crate::api_spec::evict::*;
use crate::recv_stream::*;
use crate::route::*;
use crate::send_stream::*;
use crate::sent::*;
use crate::streams::*;
// Used only in contracts, which a plain `cargo build` erases.
#[allow(unused_imports)]
use crate::idq::IDQ_CAP;
#[allow(unused_imports)]
use crate::ring::*;
use crate::tp::*;
// Used only in ghost code, which a plain `cargo build` erases.
#[allow(unused_imports)]
use crate::amp::*;
#[allow(unused_imports)]
use wire::varint::*;

mod open_road;
mod parts;
// COORD-CT121: records' sizes against the logged packets.
mod sizes;
mod log;
// C8: the wire trace, the refusals stated over it (docs/design/rfcq-verus.md).
mod rfcq;
#[allow(unused_imports)]
pub use rfcq::*;
mod frame_stop;
pub use frame_stop::*;
mod cid_log;
mod cid_route;
#[allow(unused_imports)]
pub use cid_log::*;
pub use cid_route::*;
mod pieces;
#[allow(unused_imports)]
pub use log::*;
#[allow(unused_imports)]
pub use pieces::*;
// RFC 9114 §7.2.4.2: the send-only 1-RTT level before the handshake completes (docs/design/half-rtt.md).
mod half_rtt;
mod crypto_out;
mod came;
pub use came::*;
mod took;
pub use took::*;
#[cfg(verus_keep_ghost)]
pub use crypto_out::{crypto_carried, crypto_step};
#[cfg(verus_keep_ghost)]
use half_rtt::{hd_ok, lone_early};
#[cfg(verus_keep_ghost)]
mod dues;
mod told_rep;
pub use told_rep::*;
#[cfg(verus_keep_ghost)]
pub use dues::*;
mod tx_spec;
pub use tx_spec::*;
mod tx_collect;
mod tx_commit;
mod tx_record;
pub use tx_record::*;
mod tx_build;
mod tx_close;
mod getters;
mod helpers;
pub(crate) use helpers::copy_tp;
mod behind;
mod rx;
mod rx_frames;
mod cids;
pub use cids::*;
mod hist;
mod close;
pub use close::*;
mod tls;
mod app;
mod poll;
// QS-4: the connection's half of h3's stream-count fact (ruling L-H3S-R3).
mod stream_count;
mod ev;
mod ended;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
pub use ended::*;
#[allow(unused_imports)]
pub use stream_count::*;
mod timers;
mod moved;
mod accept;
mod mem;
// CONN-IF (QC6A2-R10): the budgeted chain's recovery over the view (`conn_has_backlog`, `backlog_step`).
mod rec_view;
// `count_record`'s bridge, by hand.
mod counted;
mod rec_pump;
mod rec_room;
mod tx_probe;
pub use tx_probe::*;
mod tx_limited;
mod tx_went;
mod stuck;
pub use stuck::*;
#[cfg(verus_keep_ghost)]
pub use tx_went::sent_marked;
mod poll_term;
pub use poll_term::*;
mod rec_ack;
#[cfg(verus_keep_ghost)]
pub use rec_ack::{c_rs_ack, c_rs_fixed, c_rs_range, c_rs_ranges};
mod ack_exact;
#[cfg(verus_keep_ghost)]
pub use rec_pump::{c_bstep, c_pump_rec, lemma_bstep_fits, rec_ask};
#[cfg(verus_keep_ghost)]
pub use mem::{m_conn_new, m_events, m_local_cids, m_paths, m_peer_cids, m_pns, m_updates};
#[allow(unused_imports)]
pub use rec_view::*;
/// N7 (COORD-R3): the paths held, over the view.
#[allow(unused_imports)]
pub use crate::api_spec::conn_paths::*;
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
pub use crate::api_spec::p9c::{close_carries_at, close_frame_spec, close_tx_ok, top_live};
/// The view `view_spec` and the vocabulary bridge (generated by tools/sc_conn_view.py; T24C-3, QC-9).
pub mod bridge;
/// `ConnApi`'s view facts over `view_spec` (QC-9): `conn_inv`.
pub mod api_lemmas;
mod asks;
mod api_impl;
mod rx_cost;
#[cfg(verus_keep_ghost)]
pub use rx_cost::*;
mod rx_rec;
pub use rx_rec::*;
/// The threading of `on_datagram`'s recovery events through rx.rs (QC6-LIFT, CONN-ACK).
mod rx_ev;
mod rx_gone;
mod rx_paths;
pub use rx_paths::*;
#[allow(unused_imports)]
pub use helpers::*;
#[allow(unused_imports)]
pub use timers::*;
#[cfg(verus_keep_ghost)]
pub(crate) use helpers::covers;  // crate-visible: api_spec names it (S19), and it shadows a clashing glob
#[cfg(feature = "test-support")]
mod test_support;

#[cfg(verus_keep_ghost)]
use crate::recovery::riding::rides;

verus! {

broadcast use {crate::crx::lemma_crx_ok_closed, crate::conn::hist::lemma_hist_closed, crate::api_spec::ld_run::group_ld_grew, crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

/// The randomness each call that needs it takes: `rand[0..96]` is four 24-byte slices, each led by the 8 bytes of a CID
/// (its reset token is made from it, `stateless::reset_token`, so the 16 bytes after it are unused, but for the first
/// slice's at `accept`: they are the server's static reset key, put there by the shell), `rand[96..128]` four 8-byte PATH_CHALLENGE slices, `rand[128]` the connection's spin bit, drawn at `accept` (`spin_for`).
pub const RAND_LEN: usize = 129;

pub const H3_ALPN: [u8; 2] = *b"h3";

/// The budget one `pump_backlog` call gives each kind of backlog, each charged at its kind's rate: CRYPTO bytes handed
/// to TLS, STREAM bytes delivered from the queue's head, that head's send-side teardown slot reaped, and the teardown
/// slots freed (`backlog_step`: `B_PUMP + c_dsome()` in all). A stream's window of 64 KiB takes eight visits: with 4096 bytes a visit
/// the other streams could keep a byte waiting longer than the clause allows (docs/master-theorem.md E6; `streams::TURNS_MOST`).
pub const B_PUMP: u64 = 8192;

/// The most any kind of frame costs per unit of its load (`crypto_count::plains_load`: one per packet and per frame, plus
/// each CRYPTO or STREAM data byte and ACK Range, at most the datagram's length), the streams it opens apart
/// (`rx_cost::lemma_dgram_load`). A CRYPTO frame's fixed part sets it (`c_crypto`, `14·d + 17,084`); a STREAM frame costs
/// at most `26·d + 12,100` (`streams::lemma_srx_stream`), an ACK 2,434 a range and at most 6,900 more. `on_datagram_b`
/// itself is bounded by each kind's own cost (`rx_cost::c_dgram`), not by this.
pub open spec fn c_unit() -> nat {
    18_000
}

/// What `on_datagram` frees of what it is handed (9b2 Task 10d fix round 2: frees are charged where the values are
/// dropped): per packet its four buffers (`dcid`, `scid`, `token`, the `frames` vector) and two per frame (its one
/// heap buffer, at most: CRYPTO or STREAM data, an ACK's ranges, a CID, a close reason, and one spare). At most four
/// per unit of load (`lemma_pdrop`).
pub open spec fn c_pdrop(ps: Seq<SpecPlain>) -> nat
    decreases ps.len(),
{
    if ps.len() == 0 {
        0
    } else {
        c_pdrop(ps.drop_last()) + 4 + 2 * ps.last().frames.len()
    }
}

/// `on_datagram`'s fixed drops and copy when it is handed a packet or an error header (with neither, it frees and
/// copies nothing): the `packets` vector, the error header's four buffers, and the first packet's DCID (`first`: at
/// most `MAX_CID_LEN` = 20 bytes copied into one buffer, allocated and freed).
pub open spec fn c_dgfix() -> nat {
    1 + 4 + 22
}

/// A packet drops at most four per unit of its load: it loads one, and each frame at least one.
proof fn lemma_pdrop(ps: Seq<SpecPlain>)
    ensures
        c_pdrop(ps) <= 4 * plains_load(ps),
    decreases ps.len(),
{
    if ps.len() > 0 {
        lemma_pdrop(ps.drop_last());
        lemma_frames_load_ge(ps.last().frames);
    }
}

/// Each frame loads at least one.
proof fn lemma_frames_load_ge(fs: Seq<SpecFrame>)
    ensures
        fs.len() <= frames_load(fs),
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_frames_load_ge(fs.drop_last());
    }
}

/// The receive pipeline's bound for a datagram of `n` bytes: `c_unit() + 4` per byte, `c_dgfix()`, `c_gate()`, and twice the streams
/// a datagram may open (`c_open()`): what they cost, and the room one frame's opening needs in hand. Closed, so callers
/// outside this module reason with `lemma_pipe_le` only (a product with `c_unit()` slows their proofs).
pub closed spec fn c_pipe(n: nat) -> nat {
    c_unit() * n + 4 * n + c_dgfix() + c_gate() + 2 * c_open()
}

/// `on_datagram_b`'s budget for packets of a load within `n` bytes is within `c_pipe(n)`.
pub proof fn lemma_pipe_le(ps: Seq<SpecPlain>, n: nat)
    requires
        plains_load(ps) <= n,
    ensures
        c_dgram(ps) + c_open() <= c_pipe(n),
{
    lemma_dgram_load(ps);
    let load = plains_load(ps);
    assert(c_unit() * load + 4 * load <= c_unit() * n + 4 * n) by (nonlinear_arith)
        requires
            load <= n,
    ;
}

/// `backlog_step`'s STREAM half (`Streams::deliver_some` with `B_PUMP`): the delivery, the reaping of the head's
/// sending part's teardown slot (its own `B_PUMP`, D10 (e)), the id lookup and the entry's removal, and its buffers
/// freed.
pub open spec fn c_dsome() -> nat {
    c_rd() * (B_PUMP as nat + B_PUMP as nat / (PAGE as nat) + 2) + B_PUMP as nat + c_dmap() + c_rempty()
        + c_sfree()
}

/// The most `Connection::rx_measure` reaches (`lemma_rx_measure`): a full stream queue of windows, every sending part's
/// weighted nodes (live or dead), the open weight, and the CRYPTO send contexts' nodes under the queue's bound.
pub open spec fn rx_cap() -> nat {
    rx_cap_q() + rx_cap_d() + max_entries() + 1 + 2 * rx_cap_c()
}

/// A full stream queue, and every entry's delivery weight (EVCAP-R4b: two windows, a FIN and two queued events).
pub open spec fn rx_cap_q() -> nat {
    (IDQ_CAP * (2 * MAX_RECV_WINDOW + 4)) as nat
}

/// The dead streams' measure (`DeadStreams::lemma_measure`), which bounds the live parts' weight too.
pub open spec fn rx_cap_d() -> nat {
    (max_entries() * (1 + 2058 * kw()) + 1) as nat
}

/// A CRYPTO send context's weighted nodes (`SendStream::lemma_weight_max`).
pub open spec fn rx_cap_c() -> nat {
    3 * ((byteq::queue::MAX_QUEUE as nat) / (crate::ranges::FLOOR as nat) + crate::ranges::MAX_FLUSH as nat)
}

pub open spec fn space_idx(k: PacketKind) -> int {
    match k {
        PacketKind::Initial => 0,
        PacketKind::Handshake => 1,
        PacketKind::OneRtt => 2,
    }
}

/// HANDSHAKE_DONE (§19.20): not due, not due with the send-only 1-RTT level open (half_rtt.rs), owed, sent and
/// unacknowledged, or acknowledged.
pub enum HsDone {
    No,
    Early,
    Pending,
    Sent,
    Acked,
}

// =============================================================================
// The connection
// =============================================================================

/// One server connection.
pub struct Connection {
    now: u64,
    hs_path: PathId,
    ids: HandshakeIds,
    local_tp: TransportParams,
    peer_tp: Option<TransportParams>,
    paths: Paths,
    lc: Lifecycle,
    idle: IdleTimer,
    /// When an unfinished handshake ends (`hs_deadline` of the accept time). `accept` sets it and nothing
    /// writes it after, so no packet refreshes it.
    hs_dl: u64,
    recv_i: RecvPns,
    recv_h: RecvPns,
    recv_1: RecvPns,
    live_i: bool,
    live_h: bool,
    /// 1-RTT is live iff `complete`.
    complete: bool,
    crx_i: CryptoStream,
    crx_h: CryptoStream,
    /// Post-handshake CRYPTO: the 4c glue reads it, and any byte is unexpected_message (0x10a).
    crx_1: CryptoStream,
    ctx_i: SendStream,
    ctx_h: SendStream,
    /// The CRYPTO bytes TLS may still write, both levels together: `CRYPTO_SEND_CAP` at
    /// `accept`, spent by `crypto_write` alone, so a write within it always fits its queue (`ctxs_done`).
    tls_left: Ghost<nat>,
    streams: Option<Streams>,
    /// A closed connection's streams, freed a bounded step per `backlog_step` (D13).
    dead: Option<DeadStreams>,
    events: Vec<StreamEvent>,
    local_cids: LocalCids,
    peer_cids: PeerCids,
    cid_updates: Vec<CidUpdate>,
    /// Made with its `PEER_CID_CAP` slots, as is each that replaces it (`used_tokens`).
    tokens_registered: CapVec<[u8; 16]>,
    /// N9 (cid_log.rs): the CIDs issued (`local_cids.issued()`), written by `issue_cids` only; how many of them a
    /// poll has taken; the original DCID while its `Add` is unpolled.
    issued_g: Ghost<Seq<Seq<u8>>>,
    /// The timer that redraws a connection ID still owed (cids.rs): the clock at the last datagram that left the connection
    /// short of one; `u64::MAX`: none. `issue_cids` clears it, so each datagram arms it at most once.
    redraw_at: u64,
    add_mark: Ghost<nat>,
    od_add: Ghost<Seq<Seq<u8>>>,
    /// N11 (cid_route.rs): the CIDs the last poll left routed, written by `poll_cid_updates` only; how many polls
    /// took a log that was not fresh (a nat, not a bool: a bool field costs every `Connection` proof half again).
    routed_g: Ghost<Set<Seq<u8>>>,
    dirty_g: Ghost<nat>,
    hs_done: HsDone,
    spin: bool,
    /// Challenge slices of `rand` used in this call; every pub fn that draws one resets it.
    chal_used: usize,
    /// Only `wf` and `out_log()` read it, which a plain `cargo build` erases.
    #[allow(dead_code)]
    out_log: Ghost<Seq<SpecOutDatagram>>,
    /// Every packet processed (`SpecConn::rx_log`), written by `on_datagram_b` only.
    #[allow(dead_code)]
    rx_log: Ghost<Seq<RxPkt>>,
    /// The frames the latest `poll_transmit` took from `Streams::poll_frames` (P8).
    #[allow(dead_code)]
    polled: Ghost<Seq<SpecFrame>>,
    /// The bytes TLS wrote per encryption level (api_spec/crypto_log.rs): `crypto_write` alone moves it.
    #[allow(dead_code)]
    tls_out: Ghost<SpecTlsOut>,
    /// The recovery (ruling T24C-R1, QC6A-R2): RFC 9002 loss detection and congestion control, and per space the sent
    /// records and the packet number allocator (RFC 9000 §12.3; QC-6b: the connection's one chain).
    rs: RecSpaces,
    /// D10 (b): per space, the pieces polled and not yet recorded, or taken and not yet reported (`pieces_ok`);
    /// empty at every pub call's start and end (`settled`).
    #[allow(dead_code)]
    pend: Ghost<PendPieces>,
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-8.1
//# When using ALPN, endpoints MUST immediately close a connection (see
//# Section 10.2 of [QUIC-TRANSPORT]) with a no_application_protocol TLS
//# alert (QUIC error code 0x0178; see Section 4.8) if an application
//# protocol is not negotiated.
//= https://www.rfc-editor.org/rfc/rfc9000#section-20.1
//# INTERNAL_ERROR (0x01):  The endpoint encountered an internal error
//# and cannot continue with the connection.
/// `on_handshake_complete`'s forward clause (P5): an open, not yet complete connection it closes, it closes with 0x0178
/// because the ALPN is not `h3`, or (ALPN `h3`) with INTERNAL_ERROR because the peer's transport parameters or
/// the stream table they install are missing (our own state: TLS completes only after it delivered them).
pub open spec fn complete_close_ok(old: Connection, new: Connection, alpn: Seq<u8>) -> bool {
    old.phase_spec() is Open && !(new.phase_spec() is Open) ==> !old.live(PacketKind::OneRtt) && new.phase_spec() is Closing && {
        ||| alpn != seq![0x68u8, 0x33u8] && new.close_spec() == Some(
            (false, (CRYPTO_ERROR_BASE + 0x78) as u64, Seq::<u8>::empty()),
        )
        ||| alpn == seq![0x68u8, 0x33u8] && !(old.peer_tp_known_spec() && old.streams_known_spec())
            && new.close_spec() == Some((false, INTERNAL_ERROR, Seq::<u8>::empty()))
    }
}

impl Connection {
    /// The bytes TLS wrote per encryption level (`crypto_write`).
    pub closed spec fn tls_out(&self) -> SpecTlsOut {
        self.tls_out@
    }

    /// Our connection IDs as they were drawn, by sequence number.
    pub closed spec fn draws_spec(&self) -> Seq<Seq<u8>> {
        self.issued_g@
    }

    /// Every datagram `poll_transmit` has returned, in order.
    pub closed spec fn out_log(&self) -> Seq<SpecOutDatagram> {
        self.out_log@
    }

    pub closed spec fn recv(&self, k: PacketKind) -> RecvPns {
        match k {
            PacketKind::Initial => self.recv_i,
            PacketKind::Handshake => self.recv_h,
            PacketKind::OneRtt => self.recv_1,
        }
    }

    /// How many packet numbers space `k` has processed, ever: the server reads it before and after a datagram
    /// (RFC 9000 §10.3.1: a datagram none of whose packets was processed may be a stateless reset).
    pub fn packets_taken(&self, k: PacketKind) -> (r: u64)
        ensures
            r == self.view_spec().v_recv(k).taken_spec(),
    {
        proof { crate::api_spec::conn_vocab::unfold::lemma_unfold_v_recv(self.view_spec(), k); }
        match k {
            PacketKind::Initial => self.recv_i.taken(),
            PacketKind::Handshake => self.recv_h.taken(),
            PacketKind::OneRtt => self.recv_1.taken(),
        }
    }

    /// Space `k`'s packet numbers: the next to send and the largest acknowledged, its store's (QC-6b).
    pub closed spec fn sent(&self, k: PacketKind) -> SpecPns {
        match k {
            PacketKind::Initial => pns_of(self.rs.store(PacketKind::Initial)),
            PacketKind::Handshake => pns_of(self.rs.store(PacketKind::Handshake)),
            PacketKind::OneRtt => pns_of(self.rs.store(PacketKind::OneRtt)),
        }
    }

    /// Space `k` can number no packet more: its numbers are used up (`pn_end`), or four bytes no longer tell the next one
    /// from those the peer has not acknowledged (§17.1).
    #[verifier::opaque]
    pub open spec fn no_pn(&self, k: PacketKind) -> bool {
        self.sent(k).next_pn_spec() >= pn_end(k) || !crate::pn::pn_len_ok(self.sent(k).next_pn_spec(), self.sent(k).largest_acked_spec(), 4)
    }

    /// Some space in use can number no packet more.
    pub open spec fn no_pn_left(&self) -> bool {
        exists|k: PacketKind| #[trigger] self.tx_live(k) && self.no_pn(k)
    }

    /// Some space in use, in `o` or by the end of the call (which may open the 1-RTT one, conn/half_rtt.rs), could
    /// number no packet more in `o`.
    pub open spec fn no_pn_for(&self, o: Connection) -> bool {
        exists|k: PacketKind| (o.tx_live(k) || self.tx_live(k)) && #[trigger] o.no_pn(k)
    }

    /// The spaces took no packet number since `o`.
    pub open spec fn tx_pns_same(&self, o: Connection) -> bool {
        forall|k: PacketKind| #[trigger] self.sent(k).next_pn_spec() == o.sent(k).next_pn_spec()
    }

    /// `self` after `poll_transmit` on the open connection `o`, `sent` if it returned a datagram: open, with packet
    /// numbers taken only for a datagram, or closed because none is left.
    pub open spec fn send_ends(&self, o: Connection, sent: bool) -> bool {
        if self.phase_spec() is Open {
            sent || self.tx_pns_same(o)
        } else {
            !sent && self.phase_spec() is Closed && self.no_pn_for(o)
        }
    }

    pub closed spec fn live(&self, k: PacketKind) -> bool {
        match k {
            PacketKind::Initial => self.live_i,
            PacketKind::Handshake => self.live_h,
            PacketKind::OneRtt => self.complete,
        }
    }

    /// The end of the received CRYPTO data at level `k` (RFC 9001 §4.1.3), kept for Initial
    /// across its discard.
    pub closed spec fn crypto_end_spec(&self, k: PacketKind) -> nat {
        let s = match k {
            PacketKind::Initial => self.crx_i,
            PacketKind::Handshake => self.crx_h,
            PacketKind::OneRtt => self.crx_1,
        };
        (s.base_spec() + s.buf_len_spec()) as nat
    }

    /// Level `k`'s CRYPTO stream.
    pub closed spec fn crx_spec(&self, k: PacketKind) -> CryptoStream {
        match k {
            PacketKind::Initial => self.crx_i,
            PacketKind::Handshake => self.crx_h,
            PacketKind::OneRtt => self.crx_1,
        }
    }

    /// How far level `k`'s CRYPTO data has been read (`crypto_read`).
    pub closed spec fn crypto_base_spec(&self, k: PacketKind) -> nat {
        match k {
            PacketKind::Initial => self.crx_i.base_spec(),
            PacketKind::Handshake => self.crx_h.base_spec(),
            PacketKind::OneRtt => self.crx_1.base_spec(),
        }
    }

    /// The positions level `k` holds: unread in-order and out-of-order CRYPTO bytes.
    pub closed spec fn crypto_held(&self, k: PacketKind) -> nat {
        self.crx_spec(k).held_spec()
    }

    /// The nodes in level `k`'s teardown slot.
    pub closed spec fn crypto_td(&self, k: PacketKind) -> nat {
        self.crx_spec(k).td_nodes()
    }

    /// Level `k`'s positions held plus its slot's nodes.
    pub closed spec fn crypto_load(&self, k: PacketKind) -> nat {
        self.crx_spec(k).load()
    }

    /// The positions held and the teardown slots' nodes, over the three levels: what `pump_backlog` works off.
    pub closed spec fn crypto_backlog(&self) -> nat {
        backlog3(self.crx_i, self.crx_h, self.crx_1)
    }

    /// D13's measure off the CRYPTO receive levels: the streams' (`Streams::measure`: the delivery backlog and the
    /// sending parts' weighted nodes), a closed connection's dead streams', `max_entries() + 1` while Open (what a
    /// close moves to `dead`, so a close never raises it), and the CRYPTO send contexts' nodes, those in their sets
    /// twice (a key discard's `retire` moves them to the slot).
    pub closed spec fn rx_measure(&self) -> nat {
        self.streams_measure() + self.dead_measure() + self.open_weight() + self.ctx_weight()
    }

    pub closed spec fn streams_measure(&self) -> nat {
        match self.streams {
            Some(s) => s.measure(),
            None => 0,
        }
    }

    pub closed spec fn dead_measure(&self) -> nat {
        match self.dead {
            Some(d) => d.measure(),
            None => 0,
        }
    }

    pub closed spec fn open_weight(&self) -> nat {
        if self.lc.phase_spec() is Open {
            max_entries() + 1
        } else {
            0
        }
    }

    pub closed spec fn ctx_weight(&self) -> nat {
        2 * self.ctx_i.ranges_held() + self.ctx_i.td_nodes() + 2 * self.ctx_h.ranges_held() + self.ctx_h.td_nodes()
    }

    /// CIFM-R1: what an acknowledged or lost frame's handler may change of `rx_measure`: the streams (their measure not
    /// rising), the CRYPTO send contexts (their set nodes not rising, the teardown nodes kept); the dead streams and the
    /// phase are as they were. So no handler raises `rx_measure` (K = 1 for a record's frames).
    proof fn lemma_rx_measure_le(o: Connection, n: Connection)
        requires
            n.dead == o.dead,
            n.lc == o.lc,
            n.streams == o.streams || (o.streams is Some && n.streams is Some && n.streams->0.measure()
                <= o.streams->0.measure()),
            n.ctx_i == o.ctx_i || (n.ctx_i.ranges_held() <= o.ctx_i.ranges_held() && n.ctx_i.td_nodes()
                == o.ctx_i.td_nodes()),
            n.ctx_h == o.ctx_h || (n.ctx_h.ranges_held() <= o.ctx_h.ranges_held() && n.ctx_h.td_nodes()
                == o.ctx_h.td_nodes()),
        ensures
            n.rx_measure() <= o.rx_measure(),
    {
    }

    /// What could hold a stream, store or tree outside a teardown slot is empty: no streams, no CRYPTO byte held at any
    /// level, both Initial and Handshake spaces discarded and so their send contexts' sets moved to their slots
    /// (`ctx_done`). With `!td_pending()`, the connection then holds none of them at all (9b2 Task 10b, D13). N8 (RFC
    /// 9000 §10.2): the 1-RTT receive ranges and the undelivered stream events are gone too (`retire_one_rtt`).
    pub closed spec fn closed_retired(&self) -> bool {
        &&& self.streams is None
        &&& forall|k: PacketKind| #[trigger] self.crypto_held(k) == 0
        &&& !self.live_i && !self.live_h
        &&& self.ctx_i.ranges_held() == 0
        &&& self.ctx_h.ranges_held() == 0
        &&& self.recv_1.range_count() == 0
        &&& self.events@.len() == 0
    }

    /// A teardown slot holds something: a CRYPTO level's, a CRYPTO send context's, or a closed connection's streams.
    pub closed spec fn td_pending(&self) -> bool {
        ||| self.crypto_td_total() > 0
        ||| self.ctx_i.td_nodes() > 0
        ||| self.ctx_h.td_nodes() > 0
        ||| self.dead is Some
    }

    /// The streams, dead streams and CRYPTO send contexts are as in `o`. Opaque, so `read_open` states it as one atom
    /// (rlimit).
    #[verifier::opaque]
    spec fn same_streams(&self, o: Connection) -> bool {
        &&& self.streams == o.streams
        &&& self.dead == o.dead
        &&& self.ctx_i == o.ctx_i
        &&& self.ctx_h == o.ctx_h
    }

    /// The streams with an entry, 0 once the streams are gone: an ACK's removals are charged against them (9b2 Task
    /// 10d item 5).
    pub closed spec fn n_live(&self) -> nat {
        match self.streams {
            Some(s) => s.n_entries(),
            None => 0,
        }
    }

    /// At most `max_entries()` streams have an entry.
    proof fn lemma_n_live(&self)
        requires
            self.wf(),
        ensures
            self.n_live() <= max_entries(),
    {
        reveal(parts::wf_streams);
        if let Some(s) = self.streams {
            assert(self.wf_streams());
            s.lemma_n_entries();
        }
    }

    /// Some stream has bytes or the FIN left to deliver (D13).
    pub closed spec fn stream_backlog(&self) -> bool {
        match self.streams {
            Some(s) => s.stream_backlog_spec(),
            None => false,
        }
    }

    /// The measure: bounded (`rx_cap`), positive while any stream is queued, and stream backlog only while open.
    pub proof fn lemma_rx_measure(&self)
        requires
            self.wf(),
        ensures
            self.rx_measure() <= rx_cap(),
            self.stream_backlog() ==> self.rx_measure() > 0,
            self.stream_backlog() ==> self.phase_spec() is Open,
    {
        reveal(parts::wf_streams); reveal(parts::wf_parts);
        let cap_q = rx_cap_q();
        let cap_d = rx_cap_d();
        assert(max_entries() * (2058 * kw()) <= max_entries() * (1 + 2058 * kw()) + 1) by (nonlinear_arith);
        assert(max_entries() * (1 + 2058 * kw()) + 1 >= 0) by (nonlinear_arith);
        if let Some(s) = self.streams {
            Streams::lemma_measure(&s);
            assert(self.dead is None);
            assert(self.streams_measure() + self.dead_measure() <= cap_q + cap_d);
        } else if let Some(d) = self.dead {
            DeadStreams::lemma_measure(&d);
            assert(self.streams_measure() + self.dead_measure() <= cap_q + cap_d);
        }
        self.ctx_i.lemma_weight_max();
        self.ctx_h.lemma_weight_max();
        assert(self.ctx_weight() <= 2 * rx_cap_c());
        assert(self.open_weight() <= max_entries() + 1);
        assert(self.streams_measure() + self.dead_measure() <= cap_q + cap_d);
    }

    /// `stream_backlog`. O(1).
    pub fn has_stream_backlog(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == self.stream_backlog(),
    {
        proof { reveal(parts::wf_streams); }
        match &self.streams {
            Some(s) => s.stream_backlog(),
            None => false,
        }
    }

    /// The nodes in the three teardown slots.
    pub closed spec fn crypto_td_total(&self) -> nat {
        self.crx_i.td_nodes() + self.crx_h.td_nodes() + self.crx_1.td_nodes()
    }

    /// The teardown steps left at most, unweighted: each `free_teardown_body_b` with any pending takes one or more.
    pub closed spec fn td_units(&self) -> nat {
        self.crypto_td_total() + self.ctx_i.td_nodes() + self.ctx_h.td_nodes() + match self.dead {
            Some(d) => d.units(),
            None => 0,
        }
    }

    /// The end of level `k`'s in-order CRYPTO data (`crypto_contiguous`).
    pub closed spec fn crypto_contiguous_spec(&self, k: PacketKind) -> nat {
        match k {
            PacketKind::Initial => crypto_contiguous(self.crx_i),
            PacketKind::Handshake => crypto_contiguous(self.crx_h),
            PacketKind::OneRtt => crypto_contiguous(self.crx_1),
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.3
    //# *  If the packet is from a previously installed encryption level, it
    //# MUST NOT contain data that extends past the end of previously
    //# received data in that flow.
    /// Byte `p` of level `k`'s CRYPTO stream arrived in a CRYPTO frame. The Initial record
    /// survives the space's discard (`CryptoStream::restart`).
    pub closed spec fn crypto_received(&self, k: PacketKind, p: nat) -> bool {
        match k {
            PacketKind::Initial => self.crx_i.received(p),
            PacketKind::Handshake => self.crx_h.received(p),
            PacketKind::OneRtt => self.crx_1.received(p),
        }
    }

    /// The CRYPTO frames that arrived at level `k`, in order: offset and data, whatever was discarded since.
    pub closed spec fn crypto_frames(&self, k: PacketKind) -> Seq<(nat, Seq<u8>)> {
        self.crx_spec(k).history()
    }

    /// The Initial CRYPTO read offset has not gone back since `o`: with `crypto_read`'s drain,
    /// what quictls reads when TLS leaves Initial stays read (RFC 9001 §4.1.3). Nor has the
    /// handshake's completion been undone. Nor have the peer's transport parameters appeared:
    /// only `on_peer_params` sets them (it ensures `crypto_kept_base`).
    pub closed spec fn crypto_kept(&self, o: Connection) -> bool {
        self.crypto_kept_g(o, 0) && self.pns_keyed(o) && self.rx_log == o.rx_log
    }

    /// While open or closing, nothing that needs a level's keys began since `o`, itself open or closing: no space came back, no Handshake packet was
    /// processed, so none took the Initial space, a closing connection did not complete the handshake, and the closes sent were counted on (RFC 9001 §4.9, §6.6).
    pub closed spec fn keyed_same(&self, o: Connection) -> bool {
        self.lc.phase_spec() is Open || self.lc.phase_spec() is Closing ==> {
            &&& o.lc.phase_spec() is Open || o.lc.phase_spec() is Closing && self.lc.phase_spec() is Closing
            &&& self.recv_h.received_pns() == o.recv_h.received_pns()
            &&& self.live_i ==> o.live_i
            &&& self.live_h ==> o.live_h
            &&& self.live_h && !self.live_i ==> !o.live_i
            &&& self.lc.phase_spec() is Closing && o.lc.phase_spec() is Closing ==> (self.complete ==> o.complete) && o.closes() <= self.closes()
        }
    }

    /// No packet was processed since `o`: the packet numbers received are the same, and, while open, when the
    /// largest 1-RTT one was. Nor did the client's first connection IDs change, which its Initial packets name. No number is refused
    /// or waits for an ACK that was not (`holds_as`).
    pub closed spec fn pns_same(&self, o: Connection) -> bool {
        &&& self.ids@.odcid == o.ids@.odcid && self.ids@.client_scid == o.ids@.client_scid
        &&& self.recv_i.received_pns() == o.recv_i.received_pns()
        &&& self.recv_h.received_pns() == o.recv_h.received_pns()
        &&& self.recv_1.received_pns() == o.recv_1.received_pns()
        &&& self.lc.phase_spec() is Open ==> self.recv_1.top() == o.recv_1.top()
        &&& self.lc.phase_spec() is Open ==> self.recv_i.holds_as(o.recv_i) && self.recv_h.holds_as(o.recv_h) && self.recv_1.holds_as(o.recv_1)
    }

    /// `pns_same`, and what keys a connection open or closing needs did not grow either.
    pub open spec fn pns_keyed(&self, o: Connection) -> bool {
        self.pns_same(o) && self.keyed_same(o)
    }

    /// What packet `p`, sent since `o`, says of the client's packets and connection IDs (`packet_says`).
    pub closed spec fn packet_said(&self, o: Connection, p: SpecOutPacket) -> bool {
        packet_says(p, self.recv(p.kind), self.now, self.local_tp@.ack_delay_exponent, o.peer_cids)
    }

    /// `crypto_kept`, but the positions held may grow by `g` at each level and in all (a datagram's CRYPTO
    /// frames, `g` their bytes).
    pub closed spec fn crypto_kept_g(&self, o: Connection, g: nat) -> bool {
        &&& self.crypto_kept_bg(o, None, g)
        &&& self.peer_tp is Some ==> o.peer_tp is Some
        &&& self.tp_same(o)
    }

    /// Ruling FLOOR-R3: while open, every level has room for `g` more CRYPTO positions within `MAX_CRYPTO_HELD`
    /// (`on_datagram_b` requires it for its packets' CRYPTO bytes, so a refusal is §7.5's: `lemma_crypto_floor_held`).
    pub closed spec fn crypto_room(&self, g: nat) -> bool {
        self.phase_spec() is Open ==> forall|k: PacketKind| #[trigger] self.crypto_held(k) + g
            <= crate::crypto_stream::MAX_CRYPTO_HELD
    }

    /// The room left after a step that held at most `g1` more: `g` less `g1`.
    pub proof fn lemma_room_kept(o: Connection, c: Connection, g1: nat, g2: nat, g: nat)
        requires
            c.crypto_kept_g(o, g1),
            o.crypto_room(g),
            g1 + g2 <= g,
        ensures
            c.crypto_room(g2),
    {
        if c.phase_spec() is Open {
            assert forall|k: PacketKind| #[trigger] c.crypto_held(k) + g2 <= crate::crypto_stream::MAX_CRYPTO_HELD by {
                assert(o.crypto_held(k) + g <= crate::crypto_stream::MAX_CRYPTO_HELD);
            }
        }
    }

    /// Room from the positions held.
    pub proof fn lemma_room_held(c: Connection, g: nat)
        requires
            forall|k: PacketKind| #[trigger] c.crypto_held(k) + g <= crate::crypto_stream::MAX_CRYPTO_HELD,
        ensures
            c.crypto_room(g),
    {
    }

    /// Room for `g` is room for a level's frame of `g` bytes.
    pub proof fn lemma_room_level(c: Connection, k: PacketKind, g: nat)
        requires
            c.crypto_room(g),
            c.phase_spec() is Open,
        ensures
            c.crx_spec(k).held_spec() + g <= crate::crypto_stream::MAX_CRYPTO_HELD,
    {
        assert(c.crypto_held(k) + g <= crate::crypto_stream::MAX_CRYPTO_HELD);
    }

    /// The view's room is the connection's.
    pub proof fn lemma_room_view(c: Connection, g: nat)
        ensures
            c.crypto_room(g) == crate::api_spec::conn_vocab::trans::v_crypto_room(c.view_spec(), g),
    {
        bridge::lemma_bridge_crypto_held();
        bridge::lemma_bridge_phase_spec();
    }

    /// `crypto_kept` without the transport-parameters frame.
    pub closed spec fn crypto_kept_base(&self, o: Connection) -> bool {
        self.crypto_kept_but(o, None)
    }

    /// The frame of `crypto_kept_base`, but level `skip`'s read offset may move (`crypto_read`):
    /// the Initial offset and end do not go back, the Initial history only grows, completion is
    /// not undone, the connection does not reopen, no space comes back, and while open the read
    /// offset of a live Initial or Handshake space other than `skip` stays where it was.
    pub closed spec fn crypto_kept_but(&self, o: Connection, skip: Option<PacketKind>) -> bool {
        self.crypto_kept_bg(o, skip, 0) && self.pns_keyed(o) && self.rx_log == o.rx_log
    }

    /// `crypto_kept_but`, the positions held growing by at most `g` at each level, and the positions held plus
    /// the teardown slots' nodes by at most `g` in all.
    pub closed spec fn crypto_kept_bg(&self, o: Connection, skip: Option<PacketKind>, g: nat) -> bool {
        &&& self.crypto_recv_kept(o, skip, g)
        &&& self.tls_left_spec() >= o.tls_left_spec()
        &&& self.written_same(o)
        // Only `crypto_write` moves what TLS wrote.
        &&& self.tls_out() == o.tls_out()
    }

    /// The transport parameters, ours and the peer's, are `o`'s.
    pub closed spec fn tp_same(&self, o: Connection) -> bool {
        &&& self.local_tp == o.local_tp
        &&& self.peer_tp == o.peer_tp
    }

    //= https://www.rfc-editor.org/rfc/rfc9001#section-8.2
    //# The quic_transport_parameters extension is carried in the ClientHello
    //# and the EncryptedExtensions messages during the handshake.
    /// The peer's transport parameters are `o`'s or, taken now, `tp`; ours are `o`'s.
    pub closed spec fn tp_by(&self, o: Connection, tp: crate::tp::SpecTp) -> bool {
        &&& self.local_tp == o.local_tp
        &&& self.peer_tp matches Some(t) ==> o.peer_tp == Some(t) || t@ == tp
    }

    /// The CRYPTO bytes TLS may still write.
    pub closed spec fn tls_left_spec(&self) -> nat {
        self.tls_left@
    }

    /// Every byte ever queued for level `k`'s CRYPTO stream, in order (RFC 9000 §19.6); 1-RTT's queues none.
    pub closed spec fn crypto_written_spec(&self, k: PacketKind) -> Seq<u8> {
        match k {
            PacketKind::Initial => self.ctx_i.all_written(),
            PacketKind::Handshake => self.ctx_h.all_written(),
            PacketKind::OneRtt => Seq::empty(),
        }
    }

    /// `crypto_kept` past a write (`crypto_write`): all of it but the bytes TLS may still write, which a write spends.
    pub closed spec fn crypto_kept_sent(&self, o: Connection) -> bool {
        &&& self.pns_keyed(o)
        &&& self.rx_log == o.rx_log
        &&& self.crypto_recv_kept(o, None, 0)
        &&& self.peer_tp is Some ==> o.peer_tp is Some
        &&& self.tp_same(o)
        &&& crypt(o.ctx_i, o.ctx_h, o.ld_run()) ==> crypt(self.ctx_i, self.ctx_h, self.ld_run())
    }

    /// Every level's CRYPTO frames of `o`, and later ones.
    pub closed spec fn frames_kept_in(&self, o: Connection) -> bool {
        &&& crate::reassembly::frames_grown(o.crx_i.history(), self.crx_i.history())
        &&& crate::reassembly::frames_grown(o.crx_h.history(), self.crx_h.history())
        &&& crate::reassembly::frames_grown(o.crx_1.history(), self.crx_1.history())
    }

    /// `crypto_kept_bg` of the receive side, the phase and the live spaces.
    pub closed spec fn crypto_recv_kept(&self, o: Connection, skip: Option<PacketKind>, g: nat) -> bool {
        &&& self.crx_i.held_spec() <= o.crx_i.held_spec() + g
        &&& self.crx_h.held_spec() <= o.crx_h.held_spec() + g
        &&& self.crx_1.held_spec() <= o.crx_1.held_spec() + g
        &&& self.crypto_backlog() <= o.crypto_backlog() + g
        // Per level, positions held plus slot nodes grow by at most `g`, and only where frames still arrive
        // (`crypto_open_level`).
        &&& self.crx_i.load() <= o.crx_i.load() + g
        &&& self.crx_h.load() <= o.crx_h.load() + g
        &&& self.crx_1.load() <= o.crx_1.load() + g
        &&& g > 0 && !(o.lc.phase_spec() is Open && o.live_i) ==> self.crx_i.load() <= o.crx_i.load()
        &&& g > 0 && !(o.lc.phase_spec() is Open && o.live_h) ==> self.crx_h.load() <= o.crx_h.load()
        &&& g > 0 && !(o.lc.phase_spec() is Open) ==> self.crx_1.load() <= o.crx_1.load()
        &&& self.crypto_base_spec(PacketKind::Initial) >= o.crypto_base_spec(PacketKind::Initial)
        &&& self.crypto_end_spec(PacketKind::Initial) >= o.crypto_end_spec(PacketKind::Initial)
        &&& o.complete ==> self.complete
        &&& forall|p: nat| #[trigger] o.crx_i.received(p) ==> self.crx_i.received(p)
        &&& self.frames_kept_in(o)
        &&& g == 0 ==> self.frames_same(o)
        // No byte that arrived is lost or changed, at any level, through a discard too (RFC 9000 §19.6).
        &&& crate::crypto_stream::arrived_kept(self.crx_i, o.crx_i)
        &&& crate::crypto_stream::arrived_kept(self.crx_h, o.crx_h)
        &&& crate::crypto_stream::arrived_kept(self.crx_1, o.crx_1)
        // And none is new, but at a level still open, in a step that takes CRYPTO frames (`g`).
        &&& !(g > 0 && o.lc.phase_spec() is Open && o.live_i) ==> crate::crypto_stream::arrived_kept(o.crx_i, self.crx_i)
        &&& !(g > 0 && o.lc.phase_spec() is Open && o.live_h) ==> crate::crypto_stream::arrived_kept(o.crx_h, self.crx_h)
        &&& self.lc.phase_spec() is Open ==> o.lc.phase_spec() is Open
        &&& self.lc.phase_spec() is Closing ==> o.lc.phase_spec() is Open || o.lc.phase_spec() is Closing
        &&& self.live_i ==> o.live_i
        &&& self.live_h ==> o.live_h
        &&& skip != Some(PacketKind::Initial) && self.lc.phase_spec() is Open && self.live_i ==> self.crx_i.base_spec()
            == o.crx_i.base_spec()
        &&& skip != Some(PacketKind::Handshake) && self.lc.phase_spec() is Open && self.live_h ==> self.crx_h.base_spec()
            == o.crx_h.base_spec()
        &&& skip != Some(PacketKind::OneRtt) && self.lc.phase_spec() is Open ==> self.crx_1.base_spec() == o.crx_1.base_spec()
    }

    /// The three CRYPTO streams, and the handshake's completion, are as in `o`; no transport
    /// parameters appeared.
    pub closed spec fn crypto_same(&self, o: Connection) -> bool {
        &&& self.crx_i == o.crx_i
        &&& self.crx_h == o.crx_h
        &&& self.crx_1 == o.crx_1
        &&& self.complete == o.complete
        &&& self.hs_dl == o.hs_dl
        &&& self.tls_left == o.tls_left
        &&& self.written_same(o)
        &&& self.tls_out == o.tls_out
        &&& self.peer_tp is Some ==> o.peer_tp is Some
        &&& self.tp_same(o)
        &&& self.live_i == o.live_i
        &&& self.live_h == o.live_h
        &&& self.lc.phase_spec() is Open ==> o.lc.phase_spec() is Open
        &&& self.lc.phase_spec() is Closing ==> o.lc.phase_spec() is Open || o.lc.phase_spec() is Closing
    }

    /// A level whose space is discarded or not yet live holds no unread in-order byte: its packets
    /// never reach `on_crypto_frame`. After completion Initial and Handshake are discarded.
    pub proof fn lemma_dead_drained(c: Connection)
        requires
            c.wf(),
        ensures
            forall|k: PacketKind| !c.live(k) ==> #[trigger] crypto_drained(c, k),
            c.live(PacketKind::OneRtt) ==> !c.live(PacketKind::Initial) && !c.live(PacketKind::Handshake),
            // A discarded Initial space buffers nothing: its read offset is its end.
            !c.live(PacketKind::Initial) ==> c.crypto_base_spec(PacketKind::Initial) == c.crypto_end_spec(PacketKind::Initial),
            // RFC 9001 §4.9.1: the first Handshake packet processed discarded it.
            c.live(PacketKind::Initial) ==> c.recv(PacketKind::Handshake).received_pns() == Set::<u64>::empty(),
    {
        reveal(parts::wf_parts);
        reveal(crate::crx::crx_ok);
    }

    pub proof fn lemma_crypto_kept_refl(c: Connection)
        ensures
            c.crypto_kept(c),
    {
    }

    pub proof fn lemma_crypto_kept_trans(a: Connection, b: Connection, c: Connection)
        requires
            b.crypto_kept(a),
            c.crypto_kept(b),
        ensures
            c.crypto_kept(a),
    {
    }

    /// N8: `retire_one_rtt`'s frame (only the 1-RTT receive ranges and the events move) keeps everything
    /// `discard_closed`'s ensures read of the CRYPTO levels, the spaces, the phase, the measures and the log.
    proof fn lemma_one_rtt_retired(o: Connection, c: Connection)
        requires
            !(o.phase_spec() is Open),
            c == (Connection { recv_1: c.recv_1, events: c.events, ..o }),
            c.recv_1.received_pns() == o.recv_1.received_pns(),
        ensures
            c.crypto_kept(o),
            drained_kept(c, o),
            c.rx_measure() == o.rx_measure(),
            c.out_log() == o.out_log(),
            c.phase_spec() == o.phase_spec(),
            c.close_spec() == o.close_spec() && c.closes() == o.closes(),
            c.td_pending() == o.td_pending(),
            Connection::rs_kept(o, c),
            forall|k: PacketKind| #[trigger] c.live(k) == o.live(k),
            forall|k: PacketKind| #[trigger] c.crypto_held(k) == o.crypto_held(k),
            forall|k: PacketKind| #[trigger] c.crypto_end_spec(k) == o.crypto_end_spec(k),
    {
    }

    /// `crypto_kept` is `crypto_kept_g` with no growth, and no packet processed.
    pub proof fn lemma_crypto_kept_g_zero(c: Connection, o: Connection)
        ensures
            c.crypto_kept(o) ==> c.crypto_kept_g(o, 0),
    {
    }

    pub proof fn lemma_crypto_kept_g_refl(c: Connection, g: nat)
        ensures
            c.crypto_kept_g(c, g),
    {
    }

    /// `crypto_kept_g` composes, the growths adding up.
    pub proof fn lemma_crypto_kept_g_trans(a: Connection, b: Connection, c: Connection, g1: nat, g2: nat)
        requires
            b.crypto_kept_g(a, g1),
            c.crypto_kept_g(b, g2),
        ensures
            c.crypto_kept_g(a, g1 + g2),
    {
    }

    /// `crypto_kept_g` for a larger growth.
    pub proof fn lemma_crypto_kept_g_mono(c: Connection, o: Connection, g1: nat, g2: nat)
        requires
            c.crypto_kept_g(o, g1),
            g1 <= g2,
        ensures
            c.crypto_kept_g(o, g2),
    {
    }

    /// `CryptoStream::wf`'s memory bound per level: the read offset is at most the contiguous end, and a level holds
    /// at most `MAX_CRYPTO_BUFFER` positions past its unread in-order bytes, so a drained one at most that.
    pub proof fn lemma_held_facts(c: Connection)
        requires
            c.wf(),
        ensures
            forall|k: PacketKind| #[trigger] c.crypto_base_spec(k) <= c.crypto_contiguous_spec(k),
            forall|k: PacketKind|
                c.crypto_contiguous_spec(k) - c.crypto_base_spec(k) <= #[trigger] c.crypto_held(k) <= c.crypto_contiguous_spec(k)
                    - c.crypto_base_spec(k) + MAX_CRYPTO_BUFFER,
            forall|k: PacketKind| crypto_drained(c, k) ==> #[trigger] c.crypto_held(k) <= MAX_CRYPTO_BUFFER,
            // CMEM-R2b: every level holds at most `MAX_CRYPTO_HELD` positions, unread in-order ones included.
            forall|k: PacketKind| #[trigger] c.crypto_held(k) <= crate::crypto_stream::MAX_CRYPTO_HELD,
            // D6's slot rule: a level still taking frames has an empty slot; a non-empty slot, an empty store.
            forall|k: PacketKind| #[trigger] crypto_open_level(c, k) ==> c.crypto_td(k) == 0,
            forall|k: PacketKind| #[trigger] c.crypto_td(k) > 0 ==> c.crypto_held(k) == 0,
            forall|k: PacketKind| #[trigger] c.crypto_load(k) == c.crypto_held(k) + c.crypto_td(k),
    {
        reveal(parts::wf_parts);
        reveal(crate::crx::crx_ok);
        c.crx_i.lemma_load();
        c.crx_h.lemma_load();
        c.crx_1.lemma_load();
        assert forall|k: PacketKind| #[trigger] crypto_open_level(c, k) implies c.crypto_td(k) == 0 by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        assert forall|k: PacketKind| #[trigger] c.crypto_td(k) > 0 implies c.crypto_held(k) == 0 by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        assert forall|k: PacketKind| #[trigger] c.crypto_load(k) == c.crypto_held(k) + c.crypto_td(k) by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        c.crx_i.lemma_wf();
        c.crx_h.lemma_wf();
        c.crx_1.lemma_wf();
        assert forall|k: PacketKind|
            c.crypto_contiguous_spec(k) - c.crypto_base_spec(k) <= #[trigger] c.crypto_held(k) <= c.crypto_contiguous_spec(k)
                - c.crypto_base_spec(k) + MAX_CRYPTO_BUFFER by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        assert forall|k: PacketKind| #[trigger] c.crypto_held(k) <= crate::crypto_stream::MAX_CRYPTO_HELD by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        assert forall|k: PacketKind| #[trigger] c.crypto_base_spec(k) <= c.crypto_contiguous_spec(k) by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
    }

    /// Each level holds at most what the levels hold with their slots.
    pub proof fn lemma_held_le_backlog(c: Connection)
        ensures
            forall|k: PacketKind| #[trigger] c.crypto_held(k) <= c.crypto_backlog(),
            forall|k: PacketKind| #[trigger] c.crypto_load(k) <= c.crypto_backlog(),
    {
        lemma_backlog3(c.crx_i, c.crx_h, c.crx_1);
        c.crx_i.lemma_load();
        c.crx_h.lemma_load();
        c.crx_1.lemma_load();
        assert forall|k: PacketKind| #[trigger] c.crypto_load(k) <= c.crypto_backlog() by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
    }

    /// What `crypto_kept_g` says, in terms quictls can read: `crypto_kept_elim`'s frame, the positions held
    /// growing by at most `g` at each level and, with the teardown slots, in all.
    pub proof fn lemma_crypto_kept_g_elim(c: Connection, o: Connection, g: nat)
        requires
            c.crypto_kept_g(o, g),
        ensures
            forall|k: PacketKind| #[trigger] c.crypto_load(k) <= o.crypto_load(k) + (if crypto_open_level(o, k) {
                g
            } else {
                0
            }),
            forall|k: PacketKind| #[trigger] c.crypto_held(k) <= o.crypto_held(k) + g,
            c.crypto_backlog() <= o.crypto_backlog() + g,
            c.crypto_base_spec(PacketKind::Initial) >= o.crypto_base_spec(PacketKind::Initial),
            o.live(PacketKind::OneRtt) ==> c.live(PacketKind::OneRtt),
            c.peer_tp_known_spec() ==> o.peer_tp_known_spec(),
            forall|p: nat| #[trigger] o.crypto_received(PacketKind::Initial, p) ==> c.crypto_received(PacketKind::Initial, p),
            c.crypto_end_spec(PacketKind::Initial) >= o.crypto_end_spec(PacketKind::Initial),
            c.phase_spec() is Open ==> o.phase_spec() is Open,
            c.live(PacketKind::Initial) ==> o.live(PacketKind::Initial),
            c.live(PacketKind::Handshake) ==> o.live(PacketKind::Handshake),
            c.phase_spec() is Open && c.live(PacketKind::Initial) ==> c.crypto_base_spec(PacketKind::Initial) == o.crypto_base_spec(
                PacketKind::Initial,
            ),
            c.phase_spec() is Open && c.live(PacketKind::Handshake) ==> c.crypto_base_spec(PacketKind::Handshake)
                == o.crypto_base_spec(PacketKind::Handshake),
            c.phase_spec() is Open ==> c.crypto_base_spec(PacketKind::OneRtt) == o.crypto_base_spec(PacketKind::OneRtt),
    {
        assert forall|k: PacketKind| #[trigger] c.crypto_load(k) <= o.crypto_load(k) + (if crypto_open_level(o, k) {
            g
        } else {
            0
        }) by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
    }

    pub proof fn lemma_crypto_kept_elim(c: Connection, o: Connection)
        requires
            c.crypto_kept(o),
        ensures
            forall|k: PacketKind| #[trigger] c.crypto_load(k) <= o.crypto_load(k),
            forall|k: PacketKind| #[trigger] c.crypto_held(k) <= o.crypto_held(k),
            c.crypto_backlog() <= o.crypto_backlog(),
            c.crypto_base_spec(PacketKind::Initial) >= o.crypto_base_spec(PacketKind::Initial),
            o.live(PacketKind::OneRtt) ==> c.live(PacketKind::OneRtt),
            c.peer_tp_known_spec() ==> o.peer_tp_known_spec(),
            // RFC 9001 §4.1.3's "previously received data" only grows.
            forall|p: nat| #[trigger] o.crypto_received(PacketKind::Initial, p) ==> c.crypto_received(PacketKind::Initial, p),
            c.crypto_end_spec(PacketKind::Initial) >= o.crypto_end_spec(PacketKind::Initial),
            c.phase_spec() is Open ==> o.phase_spec() is Open,
            c.live(PacketKind::Initial) ==> o.live(PacketKind::Initial),
            c.live(PacketKind::Handshake) ==> o.live(PacketKind::Handshake),
            c.phase_spec() is Open && c.live(PacketKind::Initial) ==> c.crypto_base_spec(PacketKind::Initial) == o.crypto_base_spec(
                PacketKind::Initial,
            ),
            c.phase_spec() is Open && c.live(PacketKind::Handshake) ==> c.crypto_base_spec(PacketKind::Handshake)
                == o.crypto_base_spec(PacketKind::Handshake),
            c.phase_spec() is Open ==> c.crypto_base_spec(PacketKind::OneRtt) == o.crypto_base_spec(PacketKind::OneRtt),
    {
        assert forall|k: PacketKind| #[trigger] c.crypto_load(k) <= o.crypto_load(k) by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
    }

    /// The client's original Destination Connection ID.
    pub closed spec fn odcid_spec(&self) -> Seq<u8> {
        self.ids@.odcid
    }

    pub closed spec fn phase_spec(&self) -> Phase {
        self.lc.phase_spec()
    }

    /// The close being sent: application or transport, code, reason.
    pub closed spec fn close_spec(&self) -> Option<(bool, u64, Seq<u8>)> {
        self.lc.close_spec()
    }

    /// The closes sent (RFC 9000 §10.2.1): none while open, at most `CLOSES_MAX`.
    pub closed spec fn closes(&self) -> nat {
        self.lc.closes_spec()
    }

    /// The next poll owes a CONNECTION_CLOSE (RFC 9000 §10.2.1).
    pub closed spec fn owes_close(&self) -> bool {
        self.lc.owed_spec()
    }

    /// A Handshake packet may be sealed: the space is live, and TLS has given its keys. That it has is seen from here by
    /// either thing that needs them: TLS wrote bytes at the level (RFC 9001 §4.1.4), or a Handshake packet was opened, which
    /// alone discards the Initial space (§4.9.1).
    #[verifier::opaque]
    pub closed spec fn hs_keyed(&self) -> bool {
        self.live_h && (self.tls_out@.h.len() > 0 || !self.live_i)
    }

    /// A Closing connection's `poll_transmit` that sends nothing: it had no close to send, or the path's limit (§8.1) holds
    /// it back, or a space in use can number no packet more (§12.3: nothing further may be sent). The first close is owed from the start, so
    /// it is not sent only for one of those two.
    pub closed spec fn close_out(&self) -> bool {
        self.phase_spec() is Closing && !self.pn_out() ==> {
            &&& self.lc.may_send_spec(CLOSE_DATAGRAM_MAX) ==> self.budget_at(self.paths.active_spec()) < CLOSE_DATAGRAM_MAX
            &&& self.closes() == 0 ==> self.budget_at(self.paths.active_spec()) < CLOSE_DATAGRAM_MAX
            &&& self.complete && (self.close_spec() matches Some(c) && c.2.len() == 0) ==> {
                &&& self.lc.may_send_spec(CLOSE_BARE_MAX) ==> self.budget_at(self.paths.active_spec()) < CLOSE_BARE_MAX
                &&& self.closes() == 0 ==> self.budget_at(self.paths.active_spec()) < CLOSE_BARE_MAX
            }
        }
    }

    /// The Source Connection ID of the client's first Initial.
    pub closed spec fn client_scid_spec(&self) -> Seq<u8> {
        self.ids@.client_scid
    }

    /// TLS has delivered the client's transport parameters and they were accepted.
    pub closed spec fn peer_tp_known_spec(&self) -> bool {
        self.peer_tp is Some
    }

    /// The stream table exists (`on_peer_params` installs it with the peer's parameters).
    pub closed spec fn streams_known_spec(&self) -> bool {
        self.streams is Some
    }

    /// The client's Source Connection ID, both sides' transport parameters and whether the stream table exists
    /// are as in `o`.
    pub closed spec fn hs_known_same(&self, o: Connection) -> bool {
        &&& self.ids == o.ids
        &&& self.tp_same(o)
        &&& self.streams is Some <==> o.streams is Some
    }
    /// A CRYPTO read's frame: `hs_known_same`, completion, and every level's received positions as in `o`.
    #[verifier::opaque]
    pub closed spec fn read_same(&self, o: Connection) -> bool {
        &&& self.hs_known_same(o)
        &&& self.complete == o.complete
        &&& forall|k: PacketKind, p: nat| #[trigger] self.crypto_received(k, p) == o.crypto_received(k, p)
    }

    /// A completed, open connection has the peer's parameters and its stream table (`wf`).
    pub proof fn lemma_complete_known(c: Connection)
        requires
            c.wf(),
        ensures
            c.phase_spec() is Open && c.live(PacketKind::OneRtt) ==> c.peer_tp_known_spec() && c.streams_known_spec(),
            // RFC 9001 §4.9.2: between calls (`settled`, not `wf`) only the completion took the Handshake space.
            c.settled() && c.phase_spec() is Open && !c.live(PacketKind::Handshake) ==> c.live(PacketKind::OneRtt),
    {
        reveal(parts::wf_parts);
    }

    pub closed spec fn events_spec(&self) -> Seq<StreamEvent> {
        self.events@
    }

    pub closed spec fn updates_spec(&self) -> Seq<CidUpdate> {
        self.cid_updates@
    }

    pub closed spec fn registered(&self) -> Seq<[u8; 16]> {
        self.tokens_registered@
    }

    /// `tokens_registered`, as a set, is `peer_cids.used_tokens()` (none once Closed: N8, RFC 9000 §10.2, a Closed
    /// connection's reset tokens leave the shell with its state), and within the cap.
    pub closed spec fn tokens_in_sync(&self) -> bool {
        &&& self.tokens_registered@.len() <= PEER_CID_CAP
        &&& forall|t: [u8; 16]|
            #![trigger self.tokens_registered@.contains(t)]
            #![trigger reset_match(self.peer_cids.entries(), t@)]
            self.tokens_registered@.contains(t) <==> !(self.lc.phase_spec() is Closed) && reset_match(
                self.peer_cids.entries(),
                t@,
            )
    }

    /// `parts::wf_parts` of this state's fields.
    closed spec fn wf_parts(&self) -> bool {
        parts::wf_parts(
            self.ids,
            self.paths,
            self.lc,
            self.recv_i,
            self.recv_h,
            self.recv_1,
            self.crx_i,
            self.crx_h,
            self.crx_1,
            self.live_i,
            self.live_h,
            self.complete,
            self.ctx_i,
            self.ctx_h,
            self.tls_left@,
            self.local_cids,
            self.peer_cids,
            self.local_tp,
            self.peer_tp,
            self.streams,
            self.chal_used,
            self.hs_path,
            self.cid_updates@,
            self.issued_g@,
        )
    }

    closed spec fn wf_streams(&self) -> bool {
        parts::wf_streams(self.streams, self.dead, self.lc, self.local_tp, self.peer_tp)
    }

    closed spec fn wf_ev(&self) -> bool {
        parts::wf_ev(self.streams, self.dead, self.events@, self.peer_tp is None)
    }

    /// The client's first Destination Connection ID is in use: no Handshake packet was processed, with which the Initial keys go
    /// (RFC 9001 §4.9.1). However the connection ends, the ID stays its own until then.
    pub(super) closed spec fn od_used(&self) -> bool {
        self.recv_h.received_pns() == Set::<u64>::empty()
    }

    closed spec fn wf_cidq(&self) -> bool {
        &&& parts::wf_cidq(self.cid_updates@, self.od_used(), self.local_cids, self.issued_g@, self.add_mark@, self.od_add@,
            self.routed_g@, self.dirty_g@, self.ids)
        // `poll_cid_updates`' RemoveTokens are within `cid_poll_bound` (CONN-IMPL): the registered tokens are the
        // last poll's `used_tokens`, at most `PEER_CID_CAP`.
        &&& self.tokens_registered.wf() && self.tokens_registered.cap() == PEER_CID_CAP
        &&& self.tokens_registered@.len() <= PEER_CID_CAP
    }

    closed spec fn wf_amp(&self) -> bool {
        parts::wf_amp(self.paths, self.out_log@)
    }

    closed spec fn wf_pn(&self) -> bool {
        parts::wf_pn(self.out_log@, self.rs, self.live_i, self.live_h, self.tx_open(), self.paths.ids())
    }

    /// The pieces `rs` holds, per space, counted beside `pend` (QC6A-R2, D15).
    closed spec fn rs_pend(&self) -> PendPieces {
        rs_pend_of(self.rs)
    }

    closed spec fn wf_log_paths(&self) -> bool {
        parts::wf_log_paths(self.out_log@, self.paths)
    }

    /// A Handshake packet was processed.
    closed spec fn hs_seen(&self) -> bool {
        self.recv_h.received_pns() != Set::<u64>::empty()
    }

    closed spec fn wf_epoch(&self) -> bool {
        parts::wf_epoch(self.rs, self.paths, self.hs_seen(), self.hs_path)
    }

    closed spec fn wf_hist(&self) -> bool {
        parts::wf_hist(
            self.paths,
            self.peer_cids.entries(),
            self.peer_cids.received_cids(),
            self.lc.phase_spec() is Closed,
            self.hs_path,
            self.ids@.client_scid,
        ) && self.wf_used(None)
    }

    closed spec fn wf_used(&self, spare: Option<Seq<u8>>) -> bool {
        parts::used_held(self.paths, self.peer_cids.entries(), self.peer_cids.current_spec(), self.lc.phase_spec() is Closed, spare)
    }

    closed spec fn wf_hist_but(&self, spare: Option<Seq<u8>>) -> bool {
        parts::wf_hist(
            self.paths,
            self.peer_cids.entries(),
            self.peer_cids.received_cids(),
            self.lc.phase_spec() is Closed,
            self.hs_path,
            self.ids@.client_scid,
        ) && self.wf_used(spare)
    }

    closed spec fn wf_went(&self) -> bool {
        parts::wf_went(self.peer_cids.entries(), self.out_log@, self.spin)
    }

    /// RFC 9001 §4.9: the send contexts hold what TLS wrote, and the log only that.
    closed spec fn wf_written(&self) -> bool {
        parts::wf_written(self.out_log@, self.tls_out@, self.ctx_i.all_written(), self.ctx_h.all_written(),
            self.local_cids.reset_key_spec(), self.complete, self.ctx_h.sent_end_spec())
    }

    closed spec fn wf_solo(&self) -> bool {
        parts::wf_solo(self.paths.ids(), self.complete, self.hs_path)
    }

    closed spec fn wf_dcids(&self) -> bool {
        parts::wf_dcids(self.paths, self.peer_cids, self.pend@.stranding || self.lc.phase_spec() is Closed)
    }

    closed spec fn wf_pieces(&self) -> bool {
        self.pieces_with(self.pend@)
    }

    /// `pieces_ok` of this state's views with `pend` replaced by `p`.
    closed spec fn pieces_with(&self, p: PendPieces) -> bool {
        parts::wf_pieces(self.ctx_i, self.ctx_h, self.streams, self.peer_tp, padd(p, self.rs_pend()))
    }

    /// `wf` but for `pieces_ok`.
    closed spec fn wf_core(&self) -> bool {
        &&& self.wf_parts()
        &&& self.wf_streams()
        &&& self.wf_ev()
        &&& self.wf_cidq()
        &&& self.wf_amp()
        &&& self.wf_pn()
        &&& self.wf_log_paths()
        &&& self.wf_dcids()
        &&& self.wf_hist()
        &&& self.wf_went()
        &&& self.wf_solo()
        &&& self.wf_epoch()
        &&& self.wf_written()
    }

    /// QC6CUT6-R7: `wf_epoch` across an op that kept every validated path validated and left `rs` alone or kept its
    /// slots' epochs (`epochs_kept`).
    proof fn lemma_epoch_kept(o: Connection, c: Connection)
        requires
            o.wf_epoch(),
            forall|q: PathId| #[trigger] c.paths.has(q) ==> o.paths.has(q),
            forall|q: PathId| #[trigger] o.paths.state_spec(q) is Validated ==> c.paths.state_spec(q) is Validated,
            c.rs == o.rs || crate::recovery::spaces::epochs_kept(o.rs.view(), c.rs.view()),
            c.hs_path == o.hs_path,
            o.paths.path(o.hs_path).mtu_ok ==> c.paths.path(c.hs_path).mtu_ok,
            c.recv_h.received_pns() == o.recv_h.received_pns(),
        ensures
            c.wf_epoch(),
    {
        reveal(parts::wf_epoch);
        let (v, w) = (o.rs, c.rs);
        assert forall|q: PathId| #[trigger] c.paths.has(q) && w.view().cc.contains_key(path_slot(q))
            implies w.view().cc[path_slot(q)].epoch <= epoch_cap(q, c.paths.state_spec(q) is Validated) by {
            assert(o.paths.has(q));
            assert(v.view().cc.contains_key(path_slot(q)));
            assert(o.paths.state_spec(q) is Validated ==> c.paths.state_spec(q) is Validated);
        }
    }

    /// QC6CUT6-R7: `wf_epoch` across an op that kept `paths` and `rs`'s view.
    proof fn lemma_epoch_view(o: Connection, c: Connection)
        requires
            o.wf_epoch(),
            c.paths == o.paths,
            c.rs_view() == o.rs_view(),
            c.hs_path == o.hs_path,
            c.recv_h.received_pns() == o.recv_h.received_pns(),
        ensures
            c.wf_epoch(),
    {
        reveal(parts::wf_epoch);
        assert(c.rs.view() == o.rs.view());
    }

    /// QC6CUT2 L5a: the recovery pump stepped `rs` only (`RecSpaces::pump_b`: its stores, space generations and path
    /// slots as they were), and `pend` is to take the pieces the pump's report moved out of it: every part but `pend`
    /// holds, and `pieces_with` the new `pend` (the sum of the two pend sets is the same).
    proof fn lemma_pop_conn(c0: Connection, c1: Connection, np: PendPieces)
        requires
            c0.wf(),
            c1 == (Connection { rs: c1.rs, ..c0 }),
            c1.rs.wf(),
            forall|k: PacketKind| #[trigger] c1.rs.store(k) == c0.rs.store(k),
            c1.rs.view().space_gen == c0.rs.view().space_gen,
            c1.rs.view().cc.dom() == c0.rs.view().cc.dom(),
            c1.rs.view().loss_time == c0.rs.view().loss_time,
            padd(np, c1.rs_pend()) == padd(c0.pend@, c0.rs_pend()),
            crate::recovery::spaces::epochs_kept(c0.rs.view(), c1.rs.view()),
        ensures
            c1.wf_core(),
            c1.pieces_with(np),
    {
        Connection::lemma_epoch_kept(c0, c1);
        reveal(parts::wf_pn);
        reveal(parts::wf_pieces);
        assert(c0.wf_pn());
        let (r0, r1) = (c0.rs, c1.rs);
        assert(c1.wf_pn()) by {
            assert forall|q: PathId| #[trigger] slots(c1.paths.ids()).contains(q) <==> r1.view().cc.contains_key(q) by {
                assert(r0.view().cc.contains_key(q) == r1.view().cc.contains_key(q));
            }
            assert(r1.view().cc.dom().len() == r0.view().cc.dom().len());
        }
        assert(c0.pieces_with(c0.pend@));
    }

    /// QC6-CUT4: a step of `rs` that keeps its pieces, its stores' next numbers, its space generations and its path
    /// slots (an ACK, a loss pass, a loss time, a PTO), with the mirrors' largest acknowledged moved along with the
    /// stores' (QC6CUT4-R5): `wf` holds after.
    proof fn lemma_rs_conn(c0: Connection, c1: Connection)
        requires
            c0.wf(),
            c1 == (Connection { rs: c1.rs, ..c0 }),
            c1.rs.wf(),
            forall|k: PacketKind| #[trigger] c1.rs.store(k).next_pn_spec() == c0.rs.store(k).next_pn_spec(),
            forall|k: PacketKind| #[trigger] c1.rs.pieces(k) == c0.rs.pieces(k),
            // Nothing new in flight.
            forall|k: PacketKind| c0.rs.store(k).ents().len() == 0 ==> (#[trigger] c1.rs.store(k)).ents().len() == 0,
            c1.rs.view().space_gen == c0.rs.view().space_gen,
            c1.rs.view().cc.dom() == c0.rs.view().cc.dom(),
            timers::lt_ok(c1.rs),
            crate::recovery::spaces::epochs_kept(c0.rs.view(), c1.rs.view()),
            parts::sizes_ok(c1.out_log@, c1.rs),
        ensures
            c1.wf(),
    {
        Connection::lemma_epoch_kept(c0, c1);
        reveal(parts::wf_pn);
        reveal(parts::wf_pieces);
        reveal(parts::wf_parts);
        reveal(rs_pend_of);
        assert(c0.wf_pn());
        assert(c0.wf_parts());
        let (r0, r1) = (c0.rs, c1.rs);
        let (i, h, o) = (PacketKind::Initial, PacketKind::Handshake, PacketKind::OneRtt);
        assert(r1.store(i).next_pn_spec() == r0.store(i).next_pn_spec());
        assert(r1.store(h).next_pn_spec() == r0.store(h).next_pn_spec());
        assert(r1.store(o).next_pn_spec() == r0.store(o).next_pn_spec());
        assert(r1.pieces(i) == r0.pieces(i));
        assert(r1.pieces(h) == r0.pieces(h));
        assert(r1.pieces(o) == r0.pieces(o));
        assert(c1.wf_pn()) by {
            assert forall|q: PathId| #[trigger] slots(c1.paths.ids()).contains(q) <==> r1.view().cc.contains_key(q) by {
                assert(r0.view().cc.contains_key(q) == r1.view().cc.contains_key(q));
            }
            assert(r1.view().cc.dom().len() == r0.view().cc.dom().len());
        }
        assert(c1.rs_pend() == c0.rs_pend());
        assert(c0.pieces_with(c0.pend@));
    }

    /// Nothing polled waits for its record: each piece in flight is in one (`conn_flown::flown`).
    pub(super) proof fn lemma_flown(&self)
        requires
            self.wf(),
            self.settled(),
        ensures
            crate::api_spec::conn_flown::flown(self.view_spec()),
    {
        broadcast use vstd::multiset::group_multiset_axioms;
        reveal(crate::api_spec::conn_flown::flown);
        reveal(parts::wf_streams);
        reveal(parts::wf_parts);
        reveal(parts::wf_pn);
        reveal(parts::wf_pieces);
        reveal(pieces_ok);
        reveal(rec_pieces);
        reveal(rs_pend_of);
        assert(self.wf_pn());
        assert(self.pieces_with(self.pend@));
        let x = self.rs_pend();
        let (i, h, o) = (PacketKind::Initial, PacketKind::Handshake, PacketKind::OneRtt);
        lemma_padd(x, pend_empty(), i, Multiset::empty());
        assert(padd(pend_empty(), x) == x) by {
            reveal(padd);
            assert(msum(Multiset::empty(), x.i) =~= x.i);
            assert(msum(Multiset::empty(), x.h) =~= x.h);
            assert(msum(Multiset::empty(), x.o) =~= x.o);
        }
        let v = self.view_spec();
        if let Some(s) = self.streams {
            assert forall|id: u64, p: (u64, u64)| !s.send_reset(id) && #[trigger] s.tx_flight(id).contains(p) && p.0 < p.1 implies rides(
                v.ld.now_state(), 2, (Some(id), p)) by {
                assert(s.wf());
                s.lemma_let_go(id);
                assert(s.tx_view()(id) == s.tx_out(id));
                assert(rec_pieces(Seq::<SentPacket>::empty()).add(x.o).count((Some(id), p)) == 1);
                assert(rec_pieces(Seq::<SentPacket>::empty()).count((Some(id), p)) == 0);
                assert(self.rs.pieces(o).count((Some(id), p)) == 1);
                self.rs.lemma_rides(o, (Some(id), p));
            }
        }
        assert forall|p: (u64, u64)| #[trigger] self.ctx_i.flight_spec().contains(p) && p.0 < p.1 implies rides(v.ld.now_state(), 0, (None, p)) by {
            assert(rec_pieces(Seq::<SentPacket>::empty()).add(x.i).count((None, p)) == 1);
            assert(rec_pieces(Seq::<SentPacket>::empty()).count((None, p)) == 0);
            assert(self.rs.pieces(i).count((None, p)) == 1);
            self.rs.lemma_rides(i, (None, p));
        }
        assert forall|p: (u64, u64)| #[trigger] self.ctx_h.flight_spec().contains(p) && p.0 < p.1 implies rides(v.ld.now_state(), 1, (None, p)) by {
            assert(rec_pieces(Seq::<SentPacket>::empty()).add(x.h).count((None, p)) == 1);
            assert(rec_pieces(Seq::<SentPacket>::empty()).count((None, p)) == 0);
            assert(self.rs.pieces(h).count((None, p)) == 1);
            self.rs.lemma_rides(h, (None, p));
        }
    }

    /// QC6CUT6-R7: `rs` reset validated path `q`'s slot (RFC 9000 §9.4, `rec_step_validated`) and nothing else: `wf`
    /// holds after (`wf_epoch`: only a validated path's slot leaves its first epoch).
    proof fn lemma_validated_conn(c0: Connection, c1: Connection, q: PathId)
        requires
            c0.wf(),
            c1 == (Connection { rs: c1.rs, ..c0 }),
            c1.rs.wf(),
            c0.paths.has(q),
            c0.rs.view().cc.contains_key(path_slot(q)),
            c0.rs.view().cc[path_slot(q)].epoch <= epoch_cap(q, false),
            forall|k: PacketKind| #[trigger] c1.rs.store(k) == c0.rs.store(k),
            forall|k: PacketKind| #[trigger] c1.rs.pieces(k) == c0.rs.pieces(k),
            crate::api::recovery::rec_step_validated(c0.rs.view(), c1.rs.view(), path_slot(q)),
            c0.paths.state_spec(q) is Validated,
        ensures
            c1.wf(),
    {
        reveal(parts::wf_pn);
        reveal(parts::wf_pieces);
        reveal(parts::wf_parts);
        reveal(parts::wf_epoch);
        reveal(rs_pend_of);
        assert(c0.wf_pn());
        assert(c0.wf_parts());
        assert(c0.wf_epoch());
        let (r0, r1) = (c0.rs, c1.rs);
        let (v0, v1) = (r0.view(), r1.view());
        let (i, h, o) = (PacketKind::Initial, PacketKind::Handshake, PacketKind::OneRtt);
        assert(r1.store(i) == r0.store(i) && r1.store(h) == r0.store(h) && r1.store(o) == r0.store(o));
        assert(r1.pieces(i) == r0.pieces(i) && r1.pieces(h) == r0.pieces(h) && r1.pieces(o) == r0.pieces(o));
        assert(v1.cc.dom() =~= v0.cc.dom());
        assert(timers::lt_ok(r1)) by {
            assert forall|k: PacketKind| #[trigger] r1.store(k).ents().len() == 0 implies v1.loss_time[
                crate::api::recovery::sp(k)] is None by {
                assert(r1.store(k) == r0.store(k));
            }
        }
        assert(c1.wf_pn()) by {
            assert forall|p: PathId| #[trigger] slots(c1.paths.ids()).contains(p) <==> v1.cc.contains_key(p) by {
                assert(v0.cc.contains_key(p) == v1.cc.contains_key(p));
            }
            assert(v1.cc.dom().len() == v0.cc.dom().len());
        }
        assert(c1.wf_epoch()) by {
            c0.paths.lemma_wf();
            assert forall|p: PathId| #[trigger] c1.paths.has(p) && v1.cc.contains_key(path_slot(p))
                implies v1.cc[path_slot(p)].epoch <= epoch_cap(p, c1.paths.state_spec(p) is Validated) by {
                assert(c0.paths.has(p));
                assert(v0.cc.contains_key(path_slot(p)));
            }
        }
        assert(c1.rs_pend() == c0.rs_pend());
        assert(c0.pieces_with(c0.pend@));
    }

    /// QC6-CUT5: a send recorded on `rs` (`commit_record_b`): a record of space `k` joins its store (next numbers,
    /// largest acknowledged, generations, path slots and loss times kept) and `pend`'s pieces move to `rs`: `wf` holds
    /// after, with `pend`'s space `k` empty.
    proof fn lemma_sent_conn(c0: Connection, c1: Connection, k: PacketKind)
        requires
            c0.wf(),
            c0.tx_live(k),
            c1 == (Connection { rs: c1.rs, pend: c1.pend, idle: c1.idle, ..c0 }),
            c1.pend@ == pend_with(c0.pend@, k, Multiset::empty()),
            c1.rs.wf(),
            forall|j: PacketKind| #[trigger] c1.rs.store(j).next_pn_spec() == c0.rs.store(j).next_pn_spec(),
            forall|j: PacketKind| #[trigger] c1.rs.store(j).largest_acked_spec() == c0.rs.store(j).largest_acked_spec(),
            forall|j: PacketKind| crate::api::recovery::sp(j) != crate::api::recovery::sp(k) ==> #[trigger] c1.rs.store(j)
                == c0.rs.store(j),
            c1.rs.store(k).ents().len() > 0,
            c0.rs.store(k).ents().len() > 0 ==> c1.rs.store(k).ents()[0].0 == c0.rs.store(k).ents()[0].0,
            c1.rs.view().space_gen == c0.rs.view().space_gen,
            c1.rs.view().cc.dom() == c0.rs.view().cc.dom(),
            c1.rs.view().loss_time == c0.rs.view().loss_time,
            c1.rs.pieces(k) == msum(c0.rs.pieces(k), pend_of(c0.pend@, k)),
            forall|j: PacketKind| crate::api::recovery::sp(j) != crate::api::recovery::sp(k) ==> #[trigger] c1.rs.pieces(j)
                == c0.rs.pieces(j),
            crate::recovery::spaces::epochs_kept(c0.rs.view(), c1.rs.view()),
            parts::sizes_ok(c1.out_log@, c1.rs),
        ensures
            c1.wf(),
    {
        Connection::lemma_epoch_kept(c0, c1);
        reveal(parts::wf_pn);
        reveal(parts::wf_pieces);
        reveal(parts::wf_parts);
        assert(c0.wf_pn());
        assert(c0.wf_parts());
        let (r0, r1) = (c0.rs, c1.rs);
        lemma_sent_pend(r0, r1, c0.pend@, k);
        assert(c1.rs_pend() == rs_pend_of(r1));
        assert(c0.rs_pend() == rs_pend_of(r0));
        let (i, h, o) = (PacketKind::Initial, PacketKind::Handshake, PacketKind::OneRtt);
        assert(r1.store(i).next_pn_spec() == r0.store(i).next_pn_spec());
        assert(r1.store(h).next_pn_spec() == r0.store(h).next_pn_spec());
        assert(r1.store(o).next_pn_spec() == r0.store(o).next_pn_spec());
        assert(r1.store(i).largest_acked_spec() == r0.store(i).largest_acked_spec());
        assert(r1.store(h).largest_acked_spec() == r0.store(h).largest_acked_spec());
        assert(r1.store(o).largest_acked_spec() == r0.store(o).largest_acked_spec());
        assert(timers::lt_ok(r1)) by {
            assert forall|j: PacketKind| r1.view().loss_time[crate::api::recovery::sp(j)] is Some implies timers::lt_held(#[trigger] r1.store(j)) by {
                assert(timers::lt_held(r0.store(j)));
                if crate::api::recovery::sp(j) != crate::api::recovery::sp(k) {
                    assert(r1.store(j) == r0.store(j));
                } else {
                    assert(j == k) by {
                        match j { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                        match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                    }
                }
            }
        }
        assert(c1.wf_pn()) by {
            assert forall|q: PathId| #[trigger] slots(c1.paths.ids()).contains(q) <==> r1.view().cc.contains_key(q) by {
                assert(r0.view().cc.contains_key(q) == r1.view().cc.contains_key(q));
            }
            assert(r1.view().cc.dom().len() == r0.view().cc.dom().len());
            assert forall|j: PacketKind| !c0.tx_live(j) implies (#[trigger] r1.store(j)).ents().len() == 0 by {
                assert(crate::api::recovery::sp(j) != crate::api::recovery::sp(k)) by {
                    match j { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                    match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                }
                assert(r1.store(j) == r0.store(j));
                match j { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
            }
            assert(!c1.live_i ==> !c0.tx_live(i) && r1.store(i).ents().len() == 0);
            assert(!c1.live_h ==> !c0.tx_live(h) && r1.store(h).ents().len() == 0);
            assert(!c1.tx_open() ==> !c0.tx_live(o) && r1.store(o).ents().len() == 0);
        }
        assert(c0.pieces_with(c0.pend@));
        assert(c1.pieces_with(c1.pend@));
    }

    /// What is read of a connection does not read `pend` (said here, where the accessors are open).
    proof fn lemma_pend_blind(c: Connection, s: Connection)
        requires
            c == (Connection { pend: c.pend, ..s }),
        ensures
            forall|k: PacketKind| #[trigger] c.recv(k) == s.recv(k),
            forall|k: PacketKind| #[trigger] c.sent(k) == s.sent(k),
            forall|k: PacketKind| #[trigger] c.live(k) == s.live(k),
            forall|k: PacketKind| #[trigger] c.crypto_frames(k) == s.crypto_frames(k),
            c.out_log() == s.out_log(),
            c.phase_spec() == s.phase_spec(),
            c.close_spec() == s.close_spec(),
            c.closes() == s.closes(),
    {
    }

    /// Nor the table of paths.
    proof fn lemma_paths_blind(c: Connection, s: Connection)
        requires
            c == (Connection { paths: c.paths, ..s }),
        ensures
            forall|k: PacketKind| #[trigger] c.recv(k) == s.recv(k),
            forall|k: PacketKind| #[trigger] c.live(k) == s.live(k),
            forall|k: PacketKind| #[trigger] c.crypto_frames(k) == s.crypto_frames(k),
            c.phase_spec() == s.phase_spec(),
    {
    }

    proof fn lemma_settled_unmarked(&self)
        requires
            self.settled(),
        ensures
            !self.pend@.stranding,
    {
    }

    /// Sets `pend`, a step of a window: nothing else changes (split for the rlimit).
    fn set_pend(&mut self, Ghost(p): Ghost<PendPieces>)
        requires
            old(self).wf_core(),
            old(self).pieces_with(p),
            p.stranding == old(self).pend@.stranding,
        ensures
            *final(self) == (Connection { pend: Ghost(p), ..*old(self) }),
            final(self).wf(),
    {
        self.pend = Ghost(p);
    }

/// `crypto_frame`'s poll of space `k`: the context's flight and `pend` gained frame `g`'s piece.
    proof fn lemma_crypto_poll(c0: Connection, c1: Connection, k: PacketKind, g: SpecFrame, np: PendPieces)
        requires
            c0.wf_pieces(),
            !(k is OneRtt),
            c1.streams == c0.streams,
            c1.peer_tp == c0.peer_tp,
            k is Initial ==> c1.ctx_h == c0.ctx_h,
            k is Handshake ==> c1.ctx_i == c0.ctx_i,
            g matches SpecFrame::Crypto { offset, data } && offset + data.len() <= VARINT_MAX && ({
                let f0 = if k is Initial { c0.ctx_i.flight_spec() } else { c0.ctx_h.flight_spec() };
                let f1 = if k is Initial { c1.ctx_i.flight_spec() } else { c1.ctx_h.flight_spec() };
                &&& data.len() == 0 ==> f1 == f0
                &&& data.len() > 0 ==> f1 == f0.insert((offset, (offset + data.len()) as u64)) && !f0.contains(
                    (offset, (offset + data.len()) as u64),
                )
            }),
            c1.rs == c0.rs,
            c1.pend@ == c0.pend@,
            np == pend_with(c0.pend@, k, pend_of(c0.pend@, k).add(ms_of(piece_of(g)))),
        ensures
            c1.pieces_with(np),
    {
        reveal(parts::wf_pieces);
        if let SpecFrame::Crypto { offset, data } = g {
            if data.len() > 0 {
                lemma_pieces_poll(
                    Seq::<SentPacket>::empty(),
                    Seq::<SentPacket>::empty(),
                    Seq::<SentPacket>::empty(),
                    c0.ctx_i.flight_spec(),
                    c0.ctx_h.flight_spec(),
                    tx_view_of(c0.streams),
                    c0.peer_tp is None,
                    padd(c0.pend@, c0.rs_pend()),
                    k,
                    offset,
                    data.len(),
                );
                let x = c0.rs_pend();
                let m = pend_of(c0.pend@, k).add(ms_of(piece_of(g)));
                lemma_padd(c0.pend@, x, k, m);
                assert(msum(pend_of(c0.pend@, k), pend_of(x, k)).insert((None, (offset, (offset + data.len()) as u64)))
                    =~= msum(m, pend_of(x, k))) by {
                    broadcast use vstd::multiset::group_multiset_axioms;
                }
                match k {
                    PacketKind::Initial => {},
                    PacketKind::Handshake => {},
                    PacketKind::OneRtt => {},
                }
            } else {
                assert(ms_of(piece_of(g)) == Multiset::<PieceKey>::empty());
                assert(pend_of(c0.pend@, k).add(Multiset::<PieceKey>::empty()) =~= pend_of(c0.pend@, k)) by {
                    broadcast use vstd::multiset::group_multiset_axioms;
                }
                match k {
                    PacketKind::Initial => {},
                    PacketKind::Handshake => {},
                    PacketKind::OneRtt => {},
                }
            }
        }
    }

/// `stream_frames`' poll: the streams' flights and `pend` gained the pieces of `out1` past `out0`.
    proof fn lemma_stream_poll(c0: Connection, c1: Connection, out0: Seq<Frame>, out1: Seq<Frame>, np: PendPieces)
        requires
            c0.wf_pieces(),
            c0.streams is Some,
            c1.streams is Some,
            c1.ctx_i == c0.ctx_i,
            c1.ctx_h == c0.ctx_h,
            c1.peer_tp == c0.peer_tp,
            c1.rs == c0.rs,
            out0.len() <= out1.len(),
            out1.subrange(0, out0.len() as int) == out0,
            tx_gained(c0.streams->0, c1.streams->0, frames_view(out1.skip(out0.len() as int))),
            forall|j: u64| #[trigger] (c1.streams->0).send_reset(j) == (c0.streams->0).send_reset(j),
            np == pend_with(c0.pend@, PacketKind::OneRtt, c0.pend@.o.add(frame_pieces(frames_view(out1.skip(out0.len() as int))))),
        ensures
            c1.pieces_with(np),
            tracks(frames_view(out0), frames_view(out1), c0.pend@.o, np.o),
    {
        reveal(parts::wf_pieces);
        let new = frames_view(out1.skip(out0.len() as int));
        assert forall|i: int| 0 <= i < out0.len() implies #[trigger] out1[i] == out0[i] by {
            assert(out1.subrange(0, out0.len() as int)[i] == out1[i]);
        }
        assert(frames_view(out1) =~= frames_view(out0) + new);
        lemma_tracks_append(frames_view(out0), new, c0.pend@.o);
        lemma_pieces_poll_stream(
            Seq::<SentPacket>::empty(),
            Seq::<SentPacket>::empty(),
            Seq::<SentPacket>::empty(),
            c0.ctx_i.flight_spec(),
            c0.ctx_h.flight_spec(),
            c0.streams->0,
            c1.streams->0,
            c0.peer_tp is None,
            padd(c0.pend@, c0.rs_pend()),
            new,
        );
        let x = c0.rs_pend();
        lemma_padd(c0.pend@, x, PacketKind::OneRtt, c0.pend@.o.add(frame_pieces(new)));
        assert(msum(c0.pend@.o, x.o).add(frame_pieces(new)) =~= msum(c0.pend@.o.add(frame_pieces(new)), x.o)) by {
            broadcast use vstd::multiset::group_multiset_axioms;
        }
    }

/// `commit_record`: space `k`'s record of a packet whose frames' pieces were all of `pend`; nothing pending after.

/// Before reporting frame `f` of space `k`, which `pend` holds: its target's `requires`.
    proof fn lemma_report_held(c0: Connection, k: PacketKind, f: SpecFrame)
        requires
            c0.wf_parts(),
            c0.wf_pieces(),
            piece_of(f) matches Some(key) ==> pend_of(c0.pend@, k).count(key) > 0,
        ensures
            !(k is OneRtt) && crypto_piece_of(f) is Some ==> ({
                let x = if k is Initial { c0.ctx_i } else { c0.ctx_h };
                &&& x.in_flight(f->Crypto_offset, f->Crypto_data.len() as u64)
                &&& x.state() is Send || x.state() is DataSent
            }),
            c0.streams matches Some(a) ==> piece_in_flight(a, f),
    {
        reveal(parts::wf_pieces); reveal(parts::wf_parts);
        lemma_padd(c0.pend@, c0.rs_pend(), k, Multiset::empty());
        assert(piece_of(f) matches Some(key) ==> pend_of(padd(c0.pend@, c0.rs_pend()), k).count(key) > 0) by {
            broadcast use vstd::multiset::group_multiset_axioms;
        }
        lemma_pieces_held(
            Seq::<SentPacket>::empty(),
            Seq::<SentPacket>::empty(),
            Seq::<SentPacket>::empty(),
            c0.ctx_i.flight_spec(),
            c0.ctx_h.flight_spec(),
            c0.streams,
            c0.peer_tp is None,
            padd(c0.pend@, c0.rs_pend()),
            k,
            f,
        );
        if !(k is OneRtt) && crypto_piece_of(f) is Some {
            let x = if k is Initial { c0.ctx_i } else { c0.ctx_h };
            lemma_ctx_both(c0);
            x.lemma_wf();
            x.lemma_flight_idle();
            x.lemma_in_flight(f->Crypto_offset, f->Crypto_data.len() as u64);
        }
    }

    /// A reported frame `f` of space `k` left `pend`: `pieces_ok` with `np` (re-review F5's orphans included).
    proof fn lemma_report_conn(c0: Connection, c1: Connection, k: PacketKind, f: SpecFrame, np: PendPieces)
        requires
            c0.wf_pieces(),
            piece_of(f) matches Some(key) ==> pend_of(c0.pend@, k).count(key) > 0,
            c1.rs == c0.rs,
            c1.peer_tp == c0.peer_tp,
            k is Initial && crypto_piece_of(f) is Some ==> c1.ctx_i.flight_spec() == c0.ctx_i.flight_spec().remove(
                crypto_piece_of(f)->0,
            ),
            !(k is Initial && crypto_piece_of(f) is Some) ==> c1.ctx_i.flight_spec() == c0.ctx_i.flight_spec(),
            k is Handshake && crypto_piece_of(f) is Some ==> c1.ctx_h.flight_spec() == c0.ctx_h.flight_spec().remove(
                crypto_piece_of(f)->0,
            ),
            !(k is Handshake && crypto_piece_of(f) is Some) ==> c1.ctx_h.flight_spec() == c0.ctx_h.flight_spec(),
            (c0.streams is Some) == (c1.streams is Some),
            c0.streams matches Some(a) ==> tx_kept_but(a, c1.streams->0, piece_stream(f)) && piece_removed(
                a,
                c1.streams->0,
                f,
            ) && forall|j: u64| #[trigger] (c1.streams->0).send_reset(j) == a.send_reset(j),
            np == pend_with(c0.pend@, k, pend_of(c0.pend@, k).sub(ms_of(piece_of(f)))),
        ensures
            c1.pieces_with(np),
            c1.paths == c0.paths && c1.hs_path == c0.hs_path && c1.recv_h == c0.recv_h ==> c1.wf_epoch() == c0.wf_epoch(),
    {
        reveal(parts::wf_pieces);
        let x = c0.rs_pend();
        let pk = pend_of(c0.pend@, k);
        lemma_padd(c0.pend@, x, k, pk.sub(ms_of(piece_of(f))));
        assert(piece_of(f) matches Some(key) ==> pend_of(padd(c0.pend@, x), k).count(key) > 0) by {
            broadcast use vstd::multiset::group_multiset_axioms;
        }
        assert(msum(pk, pend_of(x, k)).sub(ms_of(piece_of(f))) =~= msum(pk.sub(ms_of(piece_of(f))), pend_of(x, k))) by {
            broadcast use vstd::multiset::group_multiset_axioms;
        }
        lemma_pieces_report(
            Seq::<SentPacket>::empty(),
            Seq::<SentPacket>::empty(),
            Seq::<SentPacket>::empty(),
            c0.ctx_i.flight_spec(),
            c0.ctx_h.flight_spec(),
            c0.streams,
            c0.peer_tp is None,
            padd(c0.pend@, x),
            k,
            f,
            c1.ctx_i.flight_spec(),
            c1.ctx_h.flight_spec(),
            c1.streams,
        );
    }

/// `discard` of space `k` at a settled point: its records and its context's flight both empty.
    /// N8: a Closed connection's 1-RTT recovery pieces dropped (`rs_dropped`): its streams are gone, so the 1-RTT
    /// pieces need only be no more than before.
    proof fn lemma_drop_one_rtt(c0: Connection, c1: Connection)
        requires
            c0.wf_pieces(),
            c0.settled(),
            c0.streams is None,
            c1 == (Connection { rs: c1.rs, ..c0 }),
            rs_dropped(c0.rs, c1.rs, PacketKind::OneRtt),
        ensures
            c1.wf_pieces(),
    {
        reveal(parts::wf_pieces);
        reveal(pieces_ok);
        reveal(rs_pend_of);
        let e = Multiset::<PieceKey>::empty();
        let (x0, x1, p) = (c0.rs_pend(), c1.rs_pend(), c0.pend@);
        assert(p == pend_empty());
        {
            let a = c0.rs;
            let b = c1.rs;
            assert(crate::api::recovery::sp(PacketKind::Initial) != crate::api::recovery::sp(PacketKind::OneRtt));
            assert(crate::api::recovery::sp(PacketKind::Handshake) != crate::api::recovery::sp(PacketKind::OneRtt));
            assert(b.pieces(PacketKind::Initial) == a.pieces(PacketKind::Initial));
            assert(b.pieces(PacketKind::Handshake) == a.pieces(PacketKind::Handshake));
            assert(b.pieces(PacketKind::OneRtt) == e);
            assert(x1.i == x0.i && x1.h == x0.h && x1.o == e);
        }
        broadcast use vstd::multiset::group_multiset_axioms;
        lemma_padd(p, x0, PacketKind::Initial, e);
        lemma_padd(p, x1, PacketKind::Initial, e);
        lemma_padd(p, x0, PacketKind::Handshake, e);
        lemma_padd(p, x1, PacketKind::Handshake, e);
        lemma_padd(p, x1, PacketKind::OneRtt, e);
        assert(msum(e, e) =~= e);
        let r1 = Seq::<SentPacket>::empty();
        let m0 = rec_pieces(r1).add(padd(p, x0).o);
        let m1 = rec_pieces(r1).add(padd(p, x1).o);
        assert(padd(p, x1).o =~= e);
        assert forall|x: PieceKey| #[trigger] m1.count(x) <= m0.count(x) by {}
        assert(tx_view_of(c0.streams) is None);
        assert(stream_exact(m1, tx_view_of(c1.streams), c1.peer_tp is None)) by {
            assert(stream_exact(m0, tx_view_of(c0.streams), c0.peer_tp is None));
            assert forall|k: Option<u64>| #[trigger] m1.count((k, bad_piece())) == 0 by {
                assert(m1.count((k, bad_piece())) <= m0.count((k, bad_piece())));
            }
            if c1.peer_tp is None {
                assert forall|id: u64, q: (u64, u64)| #[trigger] m1.count((Some(id), q)) == 0 by {
                    assert(m1.count((Some(id), q)) <= m0.count((Some(id), q)));
                }
            }
        }
        assert(padd(p, x1).i == padd(p, x0).i);
        assert(padd(p, x1).h == padd(p, x0).h);
    }

    proof fn lemma_drop_conn(c0: Connection, c1: Connection, k: PacketKind)
        requires
            c0.wf_pieces(),
            c0.pend@ == pend_empty(),
            !(k is OneRtt),
            k is Initial ==> c1.ctx_i.flight_spec() == Set::<(u64, u64)>::empty() && c1.ctx_h == c0.ctx_h,
            k is Handshake ==> c1.ctx_h.flight_spec() == Set::<(u64, u64)>::empty() && c1.ctx_i == c0.ctx_i,
            c1.streams == c0.streams,
            c1.peer_tp == c0.peer_tp,
            rs_dropped(c0.rs, c1.rs, k),
            c1.pend == c0.pend,
        ensures
            c1.wf_pieces(),
    {
        reveal(parts::wf_pieces);
        lemma_pieces_drop(
            Seq::<SentPacket>::empty(),
            Seq::<SentPacket>::empty(),
            Seq::<SentPacket>::empty(),
            c0.ctx_i.flight_spec(),
            c0.ctx_h.flight_spec(),
            tx_view_of(c0.streams),
            c0.peer_tp is None,
            padd(c0.pend@, c0.rs_pend()),
            k,
        );
        reveal(rs_pend_of);
        let (x0, x1, p) = (c0.rs_pend(), c1.rs_pend(), c0.pend@);
        let e = Multiset::<PieceKey>::empty();
        lemma_padd(p, x0, PacketKind::Initial, e);
        lemma_padd(p, x0, PacketKind::Handshake, e);
        lemma_padd(p, x0, PacketKind::OneRtt, e);
        lemma_padd(p, x1, PacketKind::Initial, e);
        lemma_padd(p, x1, PacketKind::Handshake, e);
        lemma_padd(p, x1, PacketKind::OneRtt, e);
        assert(msum(e, e) =~= e);
        {
            let a = c0.rs;
            let b = c1.rs;
            assert(crate::api::recovery::sp(PacketKind::Initial) != crate::api::recovery::sp(PacketKind::Handshake));
            assert(crate::api::recovery::sp(PacketKind::Initial) != crate::api::recovery::sp(PacketKind::OneRtt));
            assert(crate::api::recovery::sp(PacketKind::Handshake) != crate::api::recovery::sp(PacketKind::OneRtt));
            assert(b.pieces(PacketKind::OneRtt) == a.pieces(PacketKind::OneRtt));
        }
        assert(pend_of(x1, k) == e);
        assert(pend_with(padd(p, x0), k, e) == padd(p, x1)) by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        match k {
            PacketKind::Initial => {
            },
            PacketKind::Handshake => {
            },
            PacketKind::OneRtt => {},
        }
    }

/// `streams` dropped, or changed by a Streams call outside any window (`tx_kept_but(.., None)`); every other view
    /// equal (re-review F1).
    proof fn lemma_streams_conn(c0: Connection, c1: Connection)
        requires
            c0.wf_pieces(),
            c1.ctx_i.flight_spec() == c0.ctx_i.flight_spec(),
            c1.ctx_h.flight_spec() == c0.ctx_h.flight_spec(),
            c1.rs == c0.rs,
            c1.peer_tp == c0.peer_tp,
            c1.pend == c0.pend,
            c1.streams is None || (c0.streams is Some && c1.streams is Some && tx_kept_but(
                c0.streams->0,
                c1.streams->0,
                None,
            )),
        ensures
            c1.wf_pieces(),
    {
        reveal(parts::wf_pieces);
        let ri = Seq::<SentPacket>::empty();
        let rh = Seq::<SentPacket>::empty();
        let r1 = Seq::<SentPacket>::empty();
        let fi = c0.ctx_i.flight_spec();
        let fh = c0.ctx_h.flight_spec();
        if c1.streams is None {
            lemma_pieces_none(ri, rh, r1, fi, fh, tx_view_of(c0.streams), c0.peer_tp is None, padd(c0.pend@, c0.rs_pend()));
        } else {
            lemma_pieces_frame(ri, rh, r1, fi, fh, c0.streams->0, c1.streams->0, c0.peer_tp is None, padd(c0.pend@, c0.rs_pend()));
        }
    }

    /// `on_peer_params`: `streams` is a fresh `Streams` and `peer_tp` known, where both were `None` (re-review F3).
    proof fn lemma_new_conn(c0: Connection, c1: Connection)
        requires
            c0.wf_pieces(),
            c0.peer_tp is None,
            c1.peer_tp is Some,
            c1.streams matches Some(s) && (forall|id: u64| !#[trigger] s.let_go(id)) && (forall|id: u64|
                #[trigger] s.tx_flight(id) == Set::<(u64, u64)>::empty()),
            c1.ctx_i.flight_spec() == c0.ctx_i.flight_spec(),
            c1.ctx_h.flight_spec() == c0.ctx_h.flight_spec(),
            c1.rs == c0.rs,
            c1.pend == c0.pend,
        ensures
            c1.wf_pieces(),
            c0.streams is None,
    {
        reveal(parts::wf_pieces);
        lemma_pieces_new(
            Seq::<SentPacket>::empty(),
            Seq::<SentPacket>::empty(),
            Seq::<SentPacket>::empty(),
            c0.ctx_i.flight_spec(),
            c0.ctx_h.flight_spec(),
            tx_view_of(c0.streams),
            c1.streams->0,
            padd(c0.pend@, c0.rs_pend()),
        );
    }

    /// The conjunction of the opaque parts (design §8.1 form C): open to `conn` and its child modules, where an op that
    /// leaves a part's fields alone keeps it by argument equality; outside `conn` the fields are private, so it is closed.
    pub open(self) spec fn wf(&self) -> bool {
        &&& self.wf_parts()
        &&& self.wf_streams()
        &&& self.wf_ev()
        &&& self.wf_cidq()
        &&& self.wf_amp()
        &&& self.wf_pn()
        &&& self.wf_log_paths()
        &&& self.wf_dcids()
        &&& self.wf_hist()
        &&& self.wf_went()
        &&& self.wf_solo()
        &&& self.wf_epoch()
        &&& self.wf_written()
        &&& self.wf_pieces()
    }

    /// No piece pending: every poll recorded, every taken record's frames reported (D10 (b)). Not in `wf`, which
    /// the window fns need with `pend` non-empty; every pub fn requires and ensures it, and every holder of a
    /// `Connection` across calls carries it (`H3Server::wf`, pipeline.rs; re-review F4).
    pub closed spec fn settled(&self) -> bool {
        &&& self.pend@ == pend_empty()
        &&& self.initial_done()
    }

    /// RFC 9001 §4.9.1: a Handshake packet processed, the Initial space is not live, and nothing but that packet or the
    /// handshake's end takes a space from an open connection. Not in `wf`: `after_frames_b` discards the space just
    /// before it records the first one, and `on_complete_b` discards both just before it is complete.
    closed spec fn initial_done(&self) -> bool {
        &&& self.recv_h.received_pns() == Set::<u64>::empty() || !self.live_i
        &&& self.hs_proved()
        &&& self.spaces_kept()
    }

    /// RFC 9000 §8.1: once a Handshake packet is processed the handshake's path is validated, and it stays so.
    closed spec fn hs_proved(&self) -> bool {
        self.recv_h.received_pns() == Set::<u64>::empty() || self.paths.state_spec(self.hs_path) is Validated
    }

    /// An open or closing connection whose handshake is not complete has its Handshake space, and, open, its Initial space until a
    /// Handshake packet was processed (RFC 9001 §4.9.1, §4.9.2). One closing may have lost it to a Handshake packet that is not
    /// recorded: the one that closed it (`dgram_in` says so).
    closed spec fn spaces_kept(&self) -> bool {
        (self.lc.phase_spec() is Open || self.lc.phase_spec() is Closing) && !self.complete ==> self.live_h && (self.lc.phase_spec() is Open
            ==> self.live_i || self.recv_h.received_pns() != Set::<u64>::empty())
    }

    // -------------------------------------------------------------------------
    // Reading and re-establishing parts (design §8.1 form C): a part's body is in a fn's context only where that fn
    // reveals it or calls one of these.
    // -------------------------------------------------------------------------

    /// RFC 9000 §8.1, for row mm-rec-paths: a Handshake packet recorded, the handshake's path is validated.
    proof fn lemma_hs_seen_validated(c: Connection)
        requires
            c.wf(),
            c.recv(PacketKind::Handshake).received_pns() != Set::<u64>::empty(),
        ensures
            c.paths.state_spec(c.hs_path) is Validated,
            c.paths.path(c.hs_path).mtu_ok,
    {
        reveal(parts::wf_epoch);
    }

    /// `wf_parts`'s body, for the fns that read several of its conjuncts.
    proof fn lemma_parts_facts(c: Connection)
        requires
            c.wf_parts(),
        ensures
            c.ids.wf(),
            c.paths.wf(),
            c.lc.wf(),
            c.recv_i.wf() && c.recv_i.kind_spec() is Initial,
            c.recv_h.wf() && c.recv_h.kind_spec() is Handshake,
            c.recv_1.wf() && c.recv_1.kind_spec() is OneRtt,
            crate::crx::crx_ok(c.crx_i, c.crx_h, c.crx_1, c.live_i, c.live_h, c.complete, c.lc.phase_spec() is Open),
            c.ctx_i.wf(),
            c.ctx_h.wf(),
            ctxs_done(c.ctx_i, c.live_i, c.ctx_h, c.live_h, c.tls_left@),
            c.local_cids.wf(),
            c.peer_cids.wf(),
            local_tp_ok(c.local_tp@),
            server_tp_wf(c.local_tp@),
            c.peer_tp matches Some(t) ==> peer_tp_wf(t@),
            c.complete ==> (c.peer_tp is Some && c.streams is Some) || !(c.lc.phase_spec() is Open),
            c.complete ==> !c.live_i && !c.live_h,
            c.chal_used <= 4,
            c.paths.has(c.hs_path),
            cids_only(c.cid_updates@),
    {
        reveal(parts::wf_parts);
    }


    /// `wf_streams`'s body, for the ops that read it.
    proof fn lemma_streams_facts(c: Connection)
        requires
            c.wf_streams(),
        ensures
            c.streams matches Some(s) ==> s.wf() && !s.failed_spec() && c.lc.phase_spec() is Open,
            !(c.lc.phase_spec() is Open) ==> c.streams is None,
            c.dead matches Some(d) ==> d.wf() && !(c.lc.phase_spec() is Open),
    {
        reveal(parts::wf_streams);
    }

    /// `close`, `on_reset_candidate` and `poll_transmit`'s silent close: the phase leaves Open (or stays out of it),
    /// the streams go to `dead`.
    proof fn close_preserves_wf_parts(o: Connection, n: Connection)
        requires
            o.wf_parts(),
            n == (Connection { now: n.now, lc: n.lc, streams: None, dead: n.dead, polled: n.polled, ..o }),
            n.lc.wf(),
            !(n.lc.phase_spec() is Open),
            // Closed is final (§10.2).
            o.lc.phase_spec() is Closed ==> n.lc.phase_spec() is Closed,
        ensures
            n.wf_parts(),
    {
        reveal(parts::wf_parts);
    }

    proof fn close_preserves_wf_streams(o: Connection, n: Connection)
        requires
            o.wf_streams(),
            n.streams is None,
            n.dead == o.dead || (o.streams is Some && (n.dead matches Some(d) && d.wf())),
            !(n.lc.phase_spec() is Open),
        ensures
            n.wf_streams(),
    {
        reveal(parts::wf_streams);
    }

    /// A path edited (`take_path_frames`): `paths` still well formed and holding the handshake path.
    proof fn paths_edit_preserves_wf_parts(o: Connection, n: Connection)
        requires
            o.wf_parts(),
            n == (Connection { paths: n.paths, ..o }),
            n.paths.wf(),
            n.paths.has(n.hs_path),
        ensures
            n.wf_parts(),
    {
        reveal(parts::wf_parts);
    }

    /// `accept`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn accept_ensures(
        first: &PlainPacket,
        datagram_len: usize,
        path: PathId,
        now: u64,
        rand: &[u8; RAND_LEN],
        local_tp: &TransportParams,
        r: Option<Connection>,
    ) -> bool {
        &&& r is None <==> (!(first.kind is Initial) || datagram_len < MIN_INITIAL_DATAGRAM
            || first.dcid@.len() < 8 || first.dcid@.len() > MAX_CID_LEN || first.scid@.len()
            > MAX_CID_LEN || !local_tp_ok(local_tp@))
        &&& r matches Some(c) ==> c.wf() && c.out_log() == Seq::<SpecOutDatagram>::empty()
        &&& r matches Some(c) ==> c.settled()
        &&& r matches Some(c) ==> c.odcid_spec() == first.dcid@
        //= https://www.rfc-editor.org/rfc/rfc9000#section-7.3
        //# a mismatch between values received from a peer in these transport
        //# parameters and the value sent in the corresponding Destination or
        //# Source Connection ID fields of Initial packets.
        // The value `on_peer_params` checks initial_source_connection_id against: the Source
        // Connection ID field of the client's first Initial.
        &&& r matches Some(c) ==> c.client_scid_spec() == first.scid@
        // No transport parameters yet: TLS delivers them later (`on_peer_params`).
        &&& r matches Some(c) ==> !c.peer_tp_known_spec()
        &&& r matches Some(c) ==> c.crypto_base_spec(PacketKind::Initial) == 0 && c.crypto_base_spec(PacketKind::Handshake) == 0
            && c.crypto_base_spec(PacketKind::OneRtt) == 0
        &&& r matches Some(c) ==> c.crypto_backlog() == 0
        // H34F-R8: a fresh connection: no streams yet (`on_peer_params` creates them), none closed, no stream event.
        &&& r matches Some(c) ==> c.streams_view() is None && c.dead_view() is None && c.events_spec().len() == 0
        // TLS has written nothing yet: it may still write a whole queue's capacity.
        &&& r matches Some(c) ==> c.tls_left_spec() == crate::send_stream::CRYPTO_SEND_CAP
        &&& r matches Some(c) ==> forall|k: PacketKind| #[trigger] c.crypto_written_spec(k) == Seq::<u8>::empty()
        &&& r matches Some(c) ==> forall|k: PacketKind| #[trigger] c.crypto_frames(k) == Seq::<(nat, Seq<u8>)>::empty()
        // Open, and nothing processed yet (RFC 9000 §12.3).
        &&& r matches Some(c) ==> c.phase_spec() is Open
        &&& r matches Some(c) ==> forall|k: PacketKind| (#[trigger] c.recv(k)).received_pns() == Set::<u64>::empty() && c.recv(k).largest_spec() is None
        // The handshake's deadline, set here once (every other op's frame keeps it).
        &&& r matches Some(c) ==> c.hs_dl_spec() == crate::api_spec::p10a::hs_deadline(now) && !c.live(PacketKind::OneRtt)
    }

    /// `on_datagram`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn on_datagram_ensures(
        old: Connection,
        new: Connection,
        path: PathId,
        datagram_len: usize,
        packets: Vec<PlainPacket>,
        error: Option<(u64, PlainPacket)>,
        now: u64,
        rand: &[u8; RAND_LEN],
        r: Ghost<nat>,
        first: bool,
    ) -> bool {
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        // The pipeline half: each kind of frame's own cost (`rx_cost::c_frame`: the CRYPTO
        // stores' walks and inserts, the stream-layer frames' work, an ACK's ranges, a PATH_RESPONSE's reset), each
        // packet's gate and record (`c_record`: its new burst allowance, and a Handshake packet's discard), and once the
        // streams the datagram opens. The records an ACK acknowledges are reported by
        // `backlog_step`, one a call at `c_pump_rec`. Excluded, each a site of docs/rca/2026-11-12-cost-sweep.md owned by 9b4:
        // the path tables (Q17, Q18), the reset tokens' walks (Q26, Q27), the frame path's event
        // pushes (Q21), a close (`close_internal`, `close_on_error`; Class B). TLS's step is quictls's (D14, 9b5). The packets'
        // and frames' buffers it frees are charged here (`c_pdrop`, `c_dgfix`); their builders are the opening's (Q22-Q25).
        &&& r@ <= c_dgram(crate::protect::plains_view(packets@))
        // Nothing handed over: nothing freed, nothing done.
        &&& packets@.len() == 0 && error is None ==> r@ == 0
        // The positions held grow by at most the CRYPTO bytes of the packets, and not at all unless open.
        &&& new.crypto_kept_g(old, plains_crypto(crate::protect::plains_view(packets@)))
        &&& !(old.phase_spec() is Open) ==> new.crypto_kept(old)
        // §8.1: a datagram on a known path is counted by its first pass, and nothing after undoes the count.
        &&& first && old.has_path(path) && !(old.phase_spec() is Draining) && !(old.phase_spec() is Closed) ==> recv_counted(
            old.amp_trace(path),
            new.amp_trace(path),
            datagram_len as nat,
        )
        // An error alone: it closes the connection iff its header passes the gate.
        &&& (packets@.len() == 0 && old.phase_spec() is Open ==> (error matches Some((_, h)) && old.gate_spec(path, datagram_len, &h) && old.has_path(path) ==> new.phase_spec() is Closing))
        &&& packets@.len() == 0 && old.phase_spec() is Open ==> (!(error matches Some((_, h))
            && old.gate_spec(path, datagram_len, &h)) ==> new.phase_spec() is Open)
        &&& new.now_spec() == crate::api_spec::ld_run::clamped(now, old.now_spec())
        // QC6-LIFT (CIMPL-R1, CONN-ACK): the recovery's events, sound, in datagram order and complete (conn/rx_rec.rs).
        &&& rx_rec_steps(old.rs_view(), new.rs_view(), old.ld_run(), new.ld_run(), path, crate::protect::plains_view(packets@), new.now_spec(),
            old.peer_ack_tp_spec(), new.rx_rec_req(old, path), paths_in(new.rx_paths(old, datagram_len as nat, rand@), first))
        // RFC 9000 §19.6: the CRYPTO frames that arrived are the packets' (conn/came.rs).
        &&& new.crypto_came(old, crate::protect::plains_view(packets@))
        // RFC 9002 §7.7: a new burst allowance iff a packet that authenticated was processed (conn/rx_rec.rs).
        &&& rx_burst_step(old.rs_view(), new.rs_view(), new.rx_rec_req(old, path))
        // RFC 9000 §12.3, §5.2, §19.6 (conn/took.rs): the packets processed, and their CRYPTO bytes; §8.2.2, §8.2.3, §19.17
        // (conn/rx_paths.rs): their PATH frames.
        &&& exists|took: Seq<bool>| took.len() == packets@.len() && #[trigger] new.dgram_in(old,
            crate::protect::plains_view(packets@), took, crate::protect::error_view(error)) && (new.phase_spec() is Open ==> new.dgram_took(old, path,
            crate::protect::plains_view(packets@), took))
            // Which they are: each the gate passes, up to the one that ends the connection, and no other (rfc_conn.rs).
            && crate::rfc_conn::conn_took_logged(old.view_spec(), new.view_spec(), path, datagram_len, now, crate::protect::plains_view(packets@),
            crate::protect::error_view(error), took)
    }

    /// `poll_transmit`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    /// `lifecycle::sent_restarted`, of a call from `o` to here.
    pub closed spec fn close_restarted(&self, o: Connection) -> bool {
        crate::lifecycle::sent_restarted(o.closes(), self.closes(), self.lc.choice_spec(), self.phase_spec(), self.lc.deadline_spec(), self.now,
            self.pto_spec())
    }

    pub open spec fn poll_transmit_ensures(old: Connection, new: Connection, now: u64, r: Option<OutDatagram>) -> bool {
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == match r {
            Some(d) => old.out_log().push(d@),
            None => old.out_log(),
        }
        &&& r matches Some(d) ==> transmit_ok(old, new, d@)
        &&& new.polled().len() > 0 ==> r is Some
        &&& r matches Some(d) ==> polled_placed(new.polled(), d@)
        // P2.
        &&& r matches Some(d) ==> initial_padded(d@)
        // P3.
        &&& old.phase_spec() is Draining || old.phase_spec() is Closed ==> r is None
        // RFC 9000 §12.3, §10.2: a closing connection that can number no packet in some space sends nothing, and stays unable to.
        &&& old.phase_spec() is Closing && old.pn_out() ==> r is None && !(new.phase_spec() is Open) && (new.phase_spec() is Closing
            ==> new.pn_out())
        // §10.2: the first CONNECTION_CLOSE of choice restarts the closing period from this call.
        &&& new.close_restarted(old)
        &&& r matches Some(d) ==> (old.phase_spec() is Closing ==> only_close(d@) && new.close_sent(
            old,
            out_datagram_len(d@),
        ))
        // P6.
        &&& r matches Some(d) ==> same_dcid(d@)
        // P17.
        &&& r matches Some(d) ==> (old.mtu_failed_at(d@.path) ==> mtu_failed_frames(d@))
        // P12.
        &&& r matches Some(d) ==> new.responses_echoed(old, d@)
        // §8.2.1: challenge data is what was drawn for the path.
        &&& r matches Some(d) ==> old.challenges_recorded(d@)
        // P13.
        &&& r matches Some(d) ==> path_expanded(d@, old.budget_at(d@.path), old.sent_at(d@.path))
        // P14.
        &&& r matches Some(d) ==> new.dcid_unshared(d@)
        // MC-18: a connection with nothing to send stays open, but for want of a packet number.
        &&& old.phase_spec() is Open ==> new.send_ends(old, r is Some)
        // Nor does an ended one take a packet number but for a datagram, and it closes for good only when it sends none.
        &&& r is None && !(old.phase_spec() is Open) ==> new.tx_pns_same(old)
        &&& r is Some ==> !(new.phase_spec() is Closed)
        &&& new.phase_spec() is Draining ==> old.phase_spec() is Draining
        // §12.3; below 1-RTT the end is the AEAD's confidentiality limit (RFC 9001 §6.6, `pn_end`).
        &&& old.phase_spec() is Open ==> forall|k: PacketKind|
            #[trigger] old.live(k) && old.sent(k).next_pn_spec() == pn_end(k) ==> r is None
                && new.phase_spec() is Closed
        // Closed stays Closed.
        &&& old.phase_spec() is Closed ==> new.phase_spec() is Closed
        // A send moves no timer to `now` or before.
        &&& now < u64::MAX && old.timers_later(now) ==> new.timers_later(now)
        // The connection's clock: `now`, never back (its closing period and a key update start from it).
        &&& new.now_spec() == crate::api_spec::ld_run::clamped(now, old.now_spec())
        // §13.2.1: nothing more to send, so no ACK that could go is due.
        &&& r is None ==> new.acks_later(now)
        // §13.2.1: a call that sends nothing forgets no ACK owed, and owes none anew.
        &&& r is None && new.phase_spec() is Open ==> forall|k: PacketKind| #[trigger] new.recv(k) == old.recv(k)
        // QC6CUT5-R1 (RFC 9002 §6.2.4): nothing more to send, so no owed probe fits.
        &&& r is None ==> new.probes_out()
        // ruling POLLC-R1 (RFC 9000 §3.1, §3.5, §4, §13.3): nothing more to send, so no owed stream frame fits.
        &&& r is None ==> new.streams_out()
        // RFC 9114 §7.2.4.2: 1-RTT packets go from the first call after our flight, whatever the peer sent since.
        &&& new.half_opened(old)
        // RFC 8446 §4.3.1, RFC 9000 §13.3: nothing more to send, so no CRYPTO byte that fits is lost or was never sent.
        &&& r is None ==> new.crypto_out()
        // RFC 9000 §8.2, §9.3.3: nothing more to send, so no PATH_CHALLENGE or PATH_RESPONSE owed fits.
        &&& r is None ==> new.paths_out()
        // RFC 9000 §10.2, §10.3: nothing more to send, so no CONNECTION_CLOSE owed fits.
        &&& r is None ==> new.close_out()
        // §10.2.1: a close counts as sent only in the datagram.
        &&& r is None && old.phase_spec() is Closing ==> new.closes() == old.closes()
        // ... and a call that sends none owes none anew.
        &&& r is None ==> new.owed_kept(old)
        // RFC 9000 §13.3: an owed HANDSHAKE_DONE counts as sent only in the datagram.
        &&& r matches Some(d) ==> done_sent(old.done_state(), new.done_state(), d@)
        &&& r is None ==> done_kept(old.done_state(), new.done_state())
        &&& r matches Some(d) ==> done_polled(old.rs_view(), old.done_state(), new.done_state(), d@)
        &&& r is None ==> done_moved(old.rs_view(), old.done_state(), new.done_state())
        // §13.3: a RETIRE_CONNECTION_ID counts as acknowledged only by an acknowledged packet that carried it.
        &&& rets_acked(old.rs_view(), old.peer_ids(), new.peer_ids())
        // Every datagram lowers `poll_left`, so polling until None ends.
        &&& r is Some ==> new.poll_left() < old.poll_left()
        // RFC 9002 §7.7: a send that spends the burst allowance leaves a record in flight.
        &&& old.burst_live() ==> new.burst_live()
        // The nonce's domain (3e `protect_ok`): every packet number is below 2^62 - 1.
        &&& r matches Some(d) ==> forall|i: int|
            0 <= i < d@.packets.len() ==> (#[trigger] d@.packets[i]).pn < pn_end(d@.packets[i].kind)
        &&& new.crypto_kept(old)
        &&& drained_kept(new, old)
    }

    /// `on_timeout`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn on_timeout_ensures(old: Connection, new: Connection, now: u64, rand: &[u8; RAND_LEN]) -> bool {
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        &&& new.timed_out(old, now)
        &&& new.timers_later(now)
        &&& new.now_spec() == crate::api_spec::ld_run::clamped(now, old.now_spec())
        &&& new.crypto_kept(old)
        &&& drained_kept(new, old)
        &&& new.burst_timed(old, now)
        &&& new.pto_timed(old, now)
    }

    /// `close`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn close_ensures(
        old: Connection,
        new: Connection,
        code: u64,
        app: bool,
        reason: &[u8],
        now: u64,
    ) -> bool {
        &&& new.paths_kept(old)
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        // The connection's clock: `now`, never back.
        &&& new.now_spec() == crate::api_spec::ld_run::clamped(now, old.now_spec())
        &&& old.phase_spec() is Open ==> new.phase_spec() is Closing
        &&& !(old.phase_spec() is Open) ==> new.phase_spec() == old.phase_spec()
        &&& old.phase_spec() is Open ==> new.close_spec() == Some((app, code, reason_cap(reason@)))
        &&& !(old.phase_spec() is Open) ==> new.close_spec() == old.close_spec() && new.closes() == old.closes()
        &&& new.events_spec() == old.events_spec()
        &&& new.keeps_later(old)
        // No timer moves to `now` or before, whatever the clock before: the closing period starts at the later of the two.
        &&& now < u64::MAX && old.timers_later(now) ==> new.timers_later(now)
        &&& new.crypto_same(old)
        // `poll_left` counts the close while the connection is open: a close between two polls adds no datagram.
        &&& new.poll_left() <= old.poll_left()
    }

    /// `discard_closed`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn discard_closed_ensures(old: Connection, new: Connection, r: Ghost<nat>) -> bool {
        &&& new.rx_measure() <= old.rx_measure()
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        &&& new.phase_spec() == old.phase_spec()
        &&& new.close_spec() == old.close_spec() && new.closes() == old.closes()
        &&& new.crypto_kept(old)
        &&& drained_kept(new, old)
        &&& new.live(PacketKind::OneRtt) == old.live(PacketKind::OneRtt)
        &&& !(old.phase_spec() is Closed) ==> new == old
        &&& old.phase_spec() is Closed ==> !new.live(PacketKind::Initial) && !new.live(
            PacketKind::Handshake,
        )
        &&& old.phase_spec() is Closed && (forall|k: PacketKind| #[trigger] old.crypto_held(k) == 0)
            ==> new.closed_retired()
        // N8 (RFC 9000 §10.2): a Closed connection's 1-RTT receive ranges and undelivered events are dropped, its
        // received history kept (`retire_one_rtt`).
        &&& old.phase_spec() is Closed ==> new.streams_view() is None && new.events_spec().len() == 0
            && new.recv(PacketKind::OneRtt).range_count() == 0
        // One already retired has no CID left to take out of use.
        &&& old.phase_spec() is Closed && old.closed_retired() ==> new.updates_spec() == old.updates_spec()
        &&& r@ <= 2 * (crate::avl::c_join2() * 127 + 1 + c_sfree()) + c_one_rtt_retire()
    }

    /// `backlog_step`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn backlog_step_ensures(old: Connection, new: Connection, r: Ghost<nat>) -> bool {
        &&& new.wf()
        &&& new.settled()
        &&& old.crypto_td_total() > 0 ==> new.crypto_backlog() < old.crypto_backlog()
        &&& old.crypto_td_total() > 0 ==> new.crypto_td_total() < old.crypto_td_total()
        &&& new.crypto_td_total() <= old.crypto_td_total()
        &&& new.crypto_kept(old)
        &&& drained_kept(new, old)
        &&& new.out_log() == old.out_log()
        &&& new.phase_spec() == old.phase_spec()
        &&& new.close_spec() == old.close_spec() && new.closes() == old.closes()
        &&& forall|k: PacketKind| #[trigger] new.crypto_end_spec(k) == old.crypto_end_spec(k)
        &&& forall|k: PacketKind| #[trigger] new.crypto_held(k) == old.crypto_held(k)
        &&& forall|k: PacketKind| #[trigger] new.crypto_contiguous_spec(k) == old.crypto_contiguous_spec(k)
        &&& forall|k: PacketKind| #[trigger] new.crypto_base_spec(k) == old.crypto_base_spec(k)
        &&& forall|k: PacketKind, p: nat| #[trigger] new.crypto_received(k, p) == old.crypto_received(k, p)
        &&& forall|k: PacketKind| #[trigger] new.live(k) == old.live(k)
        &&& new.peer_tp_known_spec() == old.peer_tp_known_spec()
        // The client's IDs are the same (`rx_followed`).
        &&& crate::api_spec::conn_paths::ids_stand(new.peer_ids(), old.peer_ids())
        &&& new.rx_measure() <= old.rx_measure()
        &&& old.stream_backlog() ==> new.rx_measure() < old.rx_measure()
        // The send side's teardown (D10 (e)): a CRYPTO send context's slot or a closed connection's streams.
        &&& old.crypto_td_total() == 0 && old.td_pending() ==> new.rx_measure() < old.rx_measure()
        &&& r@ <= B_PUMP + c_dsome()
        // RFC 9000 §13.3: the pump's reports owe a lost HANDSHAKE_DONE again until one is acknowledged.
        &&& done_kept(old.done_state(), new.done_state())
        // Exactly: the record this step reports, if it carried the frame, owes it again when lost, ends it when acknowledged.
        &&& old.rs_view() matches Some(v) ==> new.done_state() == done_report(old.done_state(), crate::api::recovery::pump_report(v))
        // The same of the connection IDs either side gives and retires (§13.3).
        &&& old.rs_view() matches Some(v) ==> ids_report(old.peer_ids(), old.local_ids(), crate::api::recovery::pump_report(v), new.peer_ids(), new.local_ids())
    }

    /// `free_teardown`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn free_teardown_ensures(old: Connection, new: Connection, r: Ghost<nat>) -> bool {
        &&& new.rx_measure() <= old.rx_measure()
        &&& old.crypto_td_total() == 0 && old.td_pending() ==> new.rx_measure() < old.rx_measure()
        &&& new.wf()
        &&& new.settled()
        &&& r@ <= B_PUMP
        &&& old.crypto_td_total() > 0 ==> new.crypto_backlog() < old.crypto_backlog()
        &&& old.crypto_td_total() > 0 ==> new.crypto_td_total() < old.crypto_td_total()
        &&& new.crypto_td_total() <= old.crypto_td_total()
        &&& new.crypto_kept(old)
        &&& drained_kept(new, old)
        &&& new.out_log() == old.out_log()
        &&& new.phase_spec() == old.phase_spec()
        &&& new.close_spec() == old.close_spec() && new.closes() == old.closes()
        &&& forall|k: PacketKind| #[trigger] new.crypto_end_spec(k) == old.crypto_end_spec(k)
        &&& forall|k: PacketKind| #[trigger] new.crypto_held(k) == old.crypto_held(k)
        &&& forall|k: PacketKind| #[trigger] new.crypto_contiguous_spec(k) == old.crypto_contiguous_spec(k)
        &&& forall|k: PacketKind| #[trigger] new.crypto_base_spec(k) == old.crypto_base_spec(k)
        &&& forall|k: PacketKind, p: nat| #[trigger] new.crypto_received(k, p) == old.crypto_received(k, p)
        &&& forall|k: PacketKind| #[trigger] new.live(k) == old.live(k)
        &&& new.peer_tp_known_spec() == old.peer_tp_known_spec()
    }

    /// `crypto_read`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn crypto_read_ensures(
        old: Connection,
        new: Connection,
        level: PacketKind,
        max: u64,
        old_out: CapVec<u8>,
        new_out: CapVec<u8>,
        r: Ghost<nat>,
    ) -> bool {
        &&& new.rx_measure() <= old.rx_measure()
        &&& new.wf()
        &&& new.settled()
        &&& new_out.wf()
        &&& new_out.cap() == old_out.cap()
        &&& new.out_log() == old.out_log()
        &&& new_out@.len() <= old.crypto_end_spec(level) - old.crypto_base_spec(level)
        &&& old.phase_spec() is Open ==> new_out@.len() == crypto_read_len(old, level, max)
        &&& old.phase_spec() is Open ==> new.crypto_base_spec(level) == old.crypto_base_spec(level)
            + new_out@.len()
        // A read of at least the unread bytes drains the level.
        &&& old.phase_spec() is Open && max >= old.crypto_contiguous_spec(level) - old.crypto_base_spec(
            level,
        ) ==> new.crypto_base_spec(level) == old.crypto_contiguous_spec(level)
        &&& old.phase_spec() is Open && max >= old.crypto_contiguous_spec(level) - old.crypto_base_spec(
            level,
        ) ==> crypto_drained(new, level)
        &&& old.crypto_end_spec(level) <= old.crypto_base_spec(level) ==> new_out@.len() == 0
        // QS-G (QSG-G2): the bytes are the level's received stream from the read offset on.
        &&& new_out@ == crypto_read_bytes(old, level, new_out@.len())
        &&& forall|p: nat| old.crypto_base_spec(level) <= p < old.crypto_base_spec(level) + new_out@.len()
            ==> #[trigger] old.crypto_received(level, p)
        // The read hands over exactly the bytes its offset passes; no other level's moves.
        &&& new.crypto_kept_but(old, Some(level))
        &&& new.peer_tp_known_spec() == old.peer_tp_known_spec()
        &&& new.read_same(old)
        &&& !(old.phase_spec() is Open) ==> new_out@.len() == 0
        &&& new.phase_spec() == old.phase_spec()
        &&& drained_kept(new, old)
        &&& new.crypto_held(level) + new_out@.len() == old.crypto_held(level)
        &&& new.crypto_backlog() + new_out@.len() == old.crypto_backlog()
        // The cost: linear in the bytes it may take (`CryptoStream::read`).
        &&& r@ <= 18 * crypto_read_len(old, level, max) + 5608
    }

    /// `crypto_write`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn crypto_write_ensures(old: Connection, new: Connection, level: PacketKind, data: &[u8]) -> bool {
        &&& new.rx_measure() <= old.rx_measure()
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        &&& new.crypto_kept_sent(old)
        &&& new.tls_left_spec() == old.tls_left_spec() - data@.len()
        // No silent drop: an open connection queues all of `data` on a live level. Otherwise nothing is queued and nothing
        // is owed: a closed connection sends CONNECTION_CLOSE alone (RFC 9000 §10.2) and a discarded level has no keys to
        // send CRYPTO with (RFC 9001 §4.9). The other level's bytes stay.
        &&& new.crypto_written_spec(level) == if old.phase_spec() is Open && old.live(level) {
            old.crypto_written_spec(level) + data@
        } else {
            old.crypto_written_spec(level)
        }
        &&& forall|k: PacketKind| k != level ==> #[trigger] new.crypto_written_spec(k) == old.crypto_written_spec(k)
        &&& new.crypto_end_spec(PacketKind::Initial) == old.crypto_end_spec(PacketKind::Initial)
        &&& new.phase_spec() == old.phase_spec()
        &&& drained_kept(new, old)
        &&& new.crypto_flushed(level)
        // RFC 9001 §4.9: so do TLS's bytes, in the same case, at their own level.
        &&& new.tls_out() == if old.phase_spec() is Open && old.live(level) {
            old.tls_out().wrote(level, data@)
        } else {
            old.tls_out()
        }
        // The handshake identities and the peer's parameters stay (the glue's acceptance reads them, QT-2).
        &&& new.hs_known_same(old)
    }

    /// `on_peer_params`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn on_peer_params_ensures(old: Connection, new: Connection, tp: &TransportParams, first: Option<u64>, now: u64) -> bool {
        &&& new.rx_measure() <= old.rx_measure()
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        // The clock stays while the connection is open: only a datagram, the timer and a poll read it then.
        &&& new.phase_spec() is Open ==> new.now_spec() == old.now_spec()
        &&& old.now_spec() <= new.now_spec() <= crate::api_spec::ld_run::clamped(now, old.now_spec())
        &&& old.phase_spec() is Open && !(new.phase_spec() is Open) ==> {
            &&& new.phase_spec() is Closing
            &&& new.close_spec() == Some((false, match first { Some(c) => c, None => TRANSPORT_PARAMETER_ERROR }, Seq::<u8>::empty()))
            &&& first is Some || tp@.initial_source_connection_id != Some(old.client_scid_spec())
        }
        &&& old.phase_spec() is Open && !old.peer_tp_known_spec() ==> (!(new.phase_spec() is Open)
            <==> first is Some || tp@.initial_source_connection_id != Some(old.client_scid_spec()))
        &&& old.phase_spec() is Open && !old.peer_tp_known_spec() && tp@.initial_source_connection_id is None && first is None
            ==> new.phase_spec() is Closing
            && new.close_spec() == Some((false, TRANSPORT_PARAMETER_ERROR, Seq::<u8>::empty()))
        // Accepted parameters are known, with the stream table they install (the glue's acceptance reads them, QT-2).
        &&& old.phase_spec() is Open && !old.peer_tp_known_spec() && new.phase_spec() is Open ==> new.peer_tp_known_spec()
            && new.streams_known_spec()
        &&& !(old.phase_spec() is Open) ==> new.phase_spec() == old.phase_spec()
            && new.close_spec() == old.close_spec() && new.closes() == old.closes()
        // The PTO is of the client's max_ack_delay, parameters refused too: the closing period is three PTOs (RFC 9000 §10.2).
        &&& old.phase_spec() is Open && !old.peer_tp_known_spec() ==> new.peer_tp_known_spec()
            && new.peer_mad_spec() == spec_ms_to_us(tp@.max_ack_delay)
        &&& new.tp_by(old, tp@)
        &&& new.crypto_kept_base(old)
        &&& new.crypto_end_spec(PacketKind::Initial) == old.crypto_end_spec(PacketKind::Initial)
        &&& drained_kept(new, old)
    }

    /// `on_handshake_complete`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn on_handshake_complete_ensures(
        old: Connection,
        new: Connection,
        alpn: &[u8],
        now: u64,
        rand: &[u8; RAND_LEN],
        r: Ghost<nat>,
    ) -> bool {
        &&& new.rx_measure() <= old.rx_measure()
        // §8.1: an open, not yet complete connection whose ALPN is not `h3` closes with 0x0178.
        &&& old.phase_spec() is Open && !old.live(PacketKind::OneRtt) && alpn@ != seq![0x68u8, 0x33u8]
            ==> new.phase_spec() is Closing
            && new.close_spec() == Some((false, (CRYPTO_ERROR_BASE + 0x78) as u64, Seq::<u8>::empty()))
        &&& complete_close_ok(old, new, alpn@)
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        // The clock stays while the connection is open: only a datagram, the timer and a poll read it then.
        &&& new.phase_spec() is Open ==> new.now_spec() == old.now_spec()
        &&& old.now_spec() <= new.now_spec() <= crate::api_spec::ld_run::clamped(now, old.now_spec())
        &&& new.crypto_kept(old)
        &&& new.crypto_end_spec(PacketKind::Initial) == old.crypto_end_spec(PacketKind::Initial)
        &&& new.phase_spec() is Open ==> old.phase_spec() is Open
        &&& drained_kept(new, old)
        &&& new.phase_spec() is Open ==> new.live(PacketKind::OneRtt)
        &&& new.live(PacketKind::OneRtt) ==> crypto_drained(new, PacketKind::Initial)
            && crypto_drained(new, PacketKind::Handshake)
        // RFC 9001 §4.1.2: the call that completes owes a HANDSHAKE_DONE; no other touches it.
        &&& new.done_state() == if !old.live(PacketKind::OneRtt) && new.live(PacketKind::OneRtt) { HsDone::Pending } else { old.done_state() }
        &&& !old.live(PacketKind::OneRtt) && new.live(PacketKind::OneRtt) ==> crate::api::recovery::rec_completed(
                old.rs_view()->0, new.rs_view()->0, old.live(PacketKind::Initial), old.live(PacketKind::Handshake))
        // Initial's and Handshake's retires, only in the call that completes. Excluded: `discard`'s own (above),
        // `issue_cids` and a close (`close_internal`): the cost sweep's other sites (9b4).
        &&& r@ <= (if !old.live(PacketKind::OneRtt) && new.live(PacketKind::OneRtt) {
            2 * (crate::avl::c_join2() * 127 + 1 + c_sfree())
        } else {
            0
        })
    }

    /// `on_tls_alert`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn on_tls_alert_ensures(old: Connection, new: Connection, alert: u8, now: u64) -> bool {
        &&& new.rx_measure() <= old.rx_measure()
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        // The connection's clock: `now`, never back.
        &&& new.now_spec() == crate::api_spec::ld_run::clamped(now, old.now_spec())
        &&& old.phase_spec() is Open ==> new.phase_spec() is Closing
            && new.close_spec() == Some((false, (CRYPTO_ERROR_BASE + alert as u64) as u64, Seq::<u8>::empty()))
        &&& !(old.phase_spec() is Open) ==> new.phase_spec() == old.phase_spec()
            && new.close_spec() == old.close_spec() && new.closes() == old.closes()
        &&& new.crypto_kept(old)
    }

    /// `stream_write`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn stream_write_ensures(
        old: Connection,
        new: Connection,
        id: u64,
        data: &[u8],
        fin: bool,
        r: Result<usize, ()>,
    ) -> bool {
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        &&& r matches Ok(n) ==> n <= data@.len() && (n < data@.len() ==> n == old.send_room_spec(id))
        &&& r matches Ok(n) ==> (n > 0 || data@.len() == 0 && fin) ==> new.fin_written(id) == (fin && n
            == data@.len())
        &&& (r matches Ok(n) && n == data@.len() ==> new.flushed(id))
        &&& new.events_spec() == old.events_spec()
        &&& new.keeps_later(old)
    }

    /// `stream_reset`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn stream_reset_ensures(old: Connection, new: Connection, id: u64, code: u64) -> bool {
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        &&& new.events_spec() == old.events_spec()
        &&& new.keeps_later(old)
    }

    /// `stream_stop_sending`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn stream_stop_sending_ensures(old: Connection, new: Connection, id: u64, code: u64) -> bool {
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        &&& new.events_spec() == old.events_spec()
        &&& new.keeps_later(old)
    }

    /// `stream_release`'s postcondition as a relation (design §8.1).
    pub open spec fn stream_release_ensures(old: Connection, new: Connection, id: u64) -> bool {
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        &&& new.events_spec() == old.events_spec()
        &&& new.keeps_later(old)
    }

    /// `on_reset_candidate`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn on_reset_candidate_ensures(old: Connection, new: Connection, tail: &[u8; 16], path: PathId, now: u64) -> bool {
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        // The clock is the call's, a match or none: a close that HTTP/3 makes after it starts its period then (§10.2).
        &&& new.now_spec() == crate::api_spec::ld_run::clamped(now, old.now_spec())
        &&& old.reset_matches_on(tail@, path) && old.phase_spec() is Open ==> new.phase_spec() is Draining
        // §10.3.1: one that was closing stops sending too.
        &&& old.reset_matches_on(tail@, path) && old.phase_spec() is Closing ==> new.phase_spec() is Draining
        &&& old.phase_spec() is Open && now < u64::MAX && old.timers_later(now) ==> new.timers_later(now)
        &&& old.reset_matches_on(tail@, path) ==> !(new.phase_spec() is Open)
        &&& !old.reset_matches_on(tail@, path) ==> new.phase_spec() == old.phase_spec()
        &&& !old.reset_matches(tail@) ==> new.phase_spec() == old.phase_spec()
        // It ends an open connection by draining it, and by nothing else (which token does so is `conn_reset_at`'s).
        &&& old.phase_spec() is Open && !(new.phase_spec() is Open) ==> new.phase_spec() is Draining
        &&& new.close_spec() == old.close_spec() && new.closes() == old.closes()
        &&& new.phase_spec() is Closing ==> old.phase_spec() is Closing
        &&& forall|q: PathId| #[trigger] new.amp_trace(q) == old.amp_trace(q)
        &&& new.crypto_kept(old)
        &&& drained_kept(new, old)
    }

    /// `poll_stream_events`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn poll_stream_events_ensures(
        old: Connection,
        new: Connection,
        old_out: Vec<StreamEvent>,
        new_out: Vec<StreamEvent>,
    ) -> bool {
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        &&& new_out@ == old_out@ + old.events_spec()
        &&& new.events_spec().len() == 0
        &&& new.keeps_later(old)
    }

    /// `poll_cid_updates`'s postcondition as a relation (design §8.1): its ensures, text unchanged.
    pub open spec fn poll_cid_updates_ensures(
        old: Connection,
        new: Connection,
        old_out: Vec<CidUpdate>,
        new_out: Vec<CidUpdate>,
    ) -> bool {
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        &&& new.updates_spec().len() == 0
        &&& new.tokens_in_sync()
        &&& new_out@.len() >= old_out@.len() + old.updates_spec().len()
        &&& forall|i: int|
            0 <= i < old.updates_spec().len() ==> #[trigger] new_out@[old_out@.len()
                + i] == old.updates_spec()[i]
        &&& removes_before_adds(new_out@.skip(old_out@.len() as int))
        &&& tokens_changed(
            new_out@.skip(old_out@.len() as int),
            old.registered(),
            new.registered(),
        )
        &&& tokens_covered(
            new_out@.skip(old_out@.len() as int),
            old.registered(),
            new.registered(),
        )
        &&& new.keeps_later(old)
    }

    /// §9.5: no path holds an unused peer CID, so `use_next()` never reuses a path's CID.
    proof fn lemma_unused_cid_unheld(&self, i: int, q: PathId)
        requires
            self.wf(),
            0 <= i < self.peer_cids.entries().len(),
            !self.peer_cids.entries()[i].3,
            self.paths.has(q),
        ensures
            self.paths.path(q).dcid != Some(self.peer_cids.entries()[i].1@),
    {
        reveal(parts::wf_dcids); reveal(parts::wf_parts);
        let e = self.peer_cids.entries();
        self.peer_cids.lemma_wf();
        if self.paths.path(q).dcid == Some(e[i].1@) {
            assert(peer_has_cid(e, e[i].1@));
            let j = choose|j: int| 0 <= j < e.len() && (#[trigger] e[j]).1@ == e[i].1@ && e[j].3;
            if j < i {
                assert(e[j].1@ != e[i].1@);
            } else {
                assert(e[i].1@ != e[j].1@);
            }
        }
    }

}

// ---- The budget forms (FD-7 lane conn, T17-template): twins of the cost carriers above.
impl Connection {
    /// `discard_closed_ensures` without its cost conjunct: the budgeted twin states the cost on the budget.
    pub open spec fn discard_closed_ensures_b(old: Connection, new: Connection) -> bool {
        &&& new.rx_measure() <= old.rx_measure()
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        &&& new.phase_spec() == old.phase_spec()
        &&& new.close_spec() == old.close_spec() && new.closes() == old.closes()
        &&& new.crypto_kept(old)
        &&& drained_kept(new, old)
        &&& new.live(PacketKind::OneRtt) == old.live(PacketKind::OneRtt)
        &&& !(old.phase_spec() is Closed) ==> new == old
        &&& old.phase_spec() is Closed ==> !new.live(PacketKind::Initial) && !new.live(
            PacketKind::Handshake,
        )
        &&& old.phase_spec() is Closed && (forall|k: PacketKind| #[trigger] old.crypto_held(k) == 0)
            ==> new.closed_retired()
        // N8 (RFC 9000 §10.2): a Closed connection's 1-RTT receive ranges and undelivered events are dropped, its
        // received history kept (`retire_one_rtt`).
        &&& old.phase_spec() is Closed ==> new.streams_view() is None && new.events_spec().len() == 0
            && new.recv(PacketKind::OneRtt).range_count() == 0
        // One already retired has no CID left to take out of use.
        &&& old.phase_spec() is Closed && old.closed_retired() ==> new.updates_spec() == old.updates_spec()
    }


    /// `backlog_step_ensures` without its cost conjunct: the budgeted twin states the cost on the budget.
    pub open spec fn backlog_step_ensures_b(old: Connection, new: Connection) -> bool {
        &&& new.wf()
        &&& new.settled()
        &&& old.crypto_td_total() > 0 ==> new.crypto_backlog() < old.crypto_backlog()
        &&& old.crypto_td_total() > 0 ==> new.crypto_td_total() < old.crypto_td_total()
        &&& new.crypto_td_total() <= old.crypto_td_total()
        &&& new.crypto_kept(old)
        &&& drained_kept(new, old)
        &&& new.out_log() == old.out_log()
        &&& new.phase_spec() == old.phase_spec()
        &&& new.close_spec() == old.close_spec() && new.closes() == old.closes()
        &&& forall|k: PacketKind| #[trigger] new.crypto_end_spec(k) == old.crypto_end_spec(k)
        &&& forall|k: PacketKind| #[trigger] new.crypto_held(k) == old.crypto_held(k)
        &&& forall|k: PacketKind| #[trigger] new.crypto_contiguous_spec(k) == old.crypto_contiguous_spec(k)
        &&& forall|k: PacketKind| #[trigger] new.crypto_base_spec(k) == old.crypto_base_spec(k)
        &&& forall|k: PacketKind, p: nat| #[trigger] new.crypto_received(k, p) == old.crypto_received(k, p)
        &&& forall|k: PacketKind| #[trigger] new.live(k) == old.live(k)
        &&& new.peer_tp_known_spec() == old.peer_tp_known_spec()
        &&& new.rx_measure() <= old.rx_measure()
        &&& old.stream_backlog() ==> new.rx_measure() < old.rx_measure()
        // The send side's teardown (D10 (e)): a CRYPTO send context's slot or a closed connection's streams.
        &&& old.crypto_td_total() == 0 && old.td_pending() ==> new.rx_measure() < old.rx_measure()
        // RFC 9000 §13.3: the pump's reports owe a lost HANDSHAKE_DONE again until one is acknowledged.
        &&& done_kept(old.done_state(), new.done_state())
        // Exactly: the record this step reports, if it carried the frame, owes it again when lost, ends it when acknowledged.
        &&& old.rs_view() matches Some(v) ==> new.done_state() == done_report(old.done_state(), crate::api::recovery::pump_report(v))
        // The same of the connection IDs either side gives and retires (§13.3).
        &&& old.rs_view() matches Some(v) ==> ids_report(old.peer_ids(), old.local_ids(), crate::api::recovery::pump_report(v), new.peer_ids(), new.local_ids())
    }

    /// `free_teardown_ensures` without its cost conjunct: the budgeted twin states the cost on the budget.
    pub open spec fn free_teardown_ensures_b(old: Connection, new: Connection) -> bool {
        &&& new.rx_measure() <= old.rx_measure()
        &&& old.crypto_td_total() == 0 && old.td_pending() ==> new.rx_measure() < old.rx_measure()
        &&& new.wf()
        &&& new.settled()
        &&& old.crypto_td_total() > 0 ==> new.crypto_backlog() < old.crypto_backlog()
        &&& old.crypto_td_total() > 0 ==> new.crypto_td_total() < old.crypto_td_total()
        &&& new.crypto_td_total() <= old.crypto_td_total()
        &&& new.crypto_kept(old)
        &&& drained_kept(new, old)
        &&& new.out_log() == old.out_log()
        &&& new.phase_spec() == old.phase_spec()
        &&& new.close_spec() == old.close_spec() && new.closes() == old.closes()
        &&& forall|k: PacketKind| #[trigger] new.crypto_end_spec(k) == old.crypto_end_spec(k)
        &&& forall|k: PacketKind| #[trigger] new.crypto_held(k) == old.crypto_held(k)
        &&& forall|k: PacketKind| #[trigger] new.crypto_contiguous_spec(k) == old.crypto_contiguous_spec(k)
        &&& forall|k: PacketKind| #[trigger] new.crypto_base_spec(k) == old.crypto_base_spec(k)
        &&& forall|k: PacketKind, p: nat| #[trigger] new.crypto_received(k, p) == old.crypto_received(k, p)
        &&& forall|k: PacketKind| #[trigger] new.live(k) == old.live(k)
        &&& new.peer_tp_known_spec() == old.peer_tp_known_spec()
    }


    /// `crypto_read_ensures` without its cost conjunct: the budgeted twin states the cost on the budget.
    pub open spec fn crypto_read_ensures_b(
        old: Connection,
        new: Connection,
        level: PacketKind,
        max: u64,
        old_out: CapVec<u8>,
        new_out: CapVec<u8>,
    ) -> bool {
        &&& new.rx_measure() <= old.rx_measure()
        &&& new.wf()
        &&& new.settled()
        &&& new_out.wf()
        &&& new_out.cap() == old_out.cap()
        &&& new.out_log() == old.out_log()
        &&& new_out@.len() <= old.crypto_end_spec(level) - old.crypto_base_spec(level)
        &&& old.phase_spec() is Open ==> new_out@.len() == crypto_read_len(old, level, max)
        &&& old.phase_spec() is Open ==> new.crypto_base_spec(level) == old.crypto_base_spec(level)
            + new_out@.len()
        // A read of at least the unread bytes drains the level.
        &&& old.phase_spec() is Open && max >= old.crypto_contiguous_spec(level) - old.crypto_base_spec(
            level,
        ) ==> new.crypto_base_spec(level) == old.crypto_contiguous_spec(level)
        &&& old.phase_spec() is Open && max >= old.crypto_contiguous_spec(level) - old.crypto_base_spec(
            level,
        ) ==> crypto_drained(new, level)
        &&& old.crypto_end_spec(level) <= old.crypto_base_spec(level) ==> new_out@.len() == 0
        // QS-G (QSG-G2): the bytes are the level's received stream from the read offset on.
        &&& new_out@ == crypto_read_bytes(old, level, new_out@.len())
        &&& forall|p: nat| old.crypto_base_spec(level) <= p < old.crypto_base_spec(level) + new_out@.len()
            ==> #[trigger] old.crypto_received(level, p)
        // The read hands over exactly the bytes its offset passes; no other level's moves.
        &&& new.crypto_kept_but(old, Some(level))
        &&& new.peer_tp_known_spec() == old.peer_tp_known_spec()
        &&& new.read_same(old)
        &&& !(old.phase_spec() is Open) ==> new_out@.len() == 0
        &&& new.phase_spec() == old.phase_spec()
        &&& drained_kept(new, old)
        &&& new.crypto_held(level) + new_out@.len() == old.crypto_held(level)
        &&& new.crypto_backlog() + new_out@.len() == old.crypto_backlog()
        // The cost: linear in the bytes it may take (`CryptoStream::read`).
    }


    /// `on_handshake_complete_ensures` without its cost conjunct: the budgeted twin states the cost on the budget.
    pub open spec fn on_handshake_complete_ensures_b(
        old: Connection,
        new: Connection,
        alpn: &[u8],
        now: u64,
        rand: &[u8; RAND_LEN],
    ) -> bool {
        &&& new.rx_measure() <= old.rx_measure()
        // §8.1: an open, not yet complete connection whose ALPN is not `h3` closes with 0x0178.
        &&& old.phase_spec() is Open && !old.live(PacketKind::OneRtt) && alpn@ != seq![0x68u8, 0x33u8]
            ==> new.phase_spec() is Closing
            && new.close_spec() == Some((false, (CRYPTO_ERROR_BASE + 0x78) as u64, Seq::<u8>::empty()))
        &&& complete_close_ok(old, new, alpn@)
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        // The clock stays while the connection is open: only a datagram, the timer and a poll read it then.
        &&& new.phase_spec() is Open ==> new.now_spec() == old.now_spec()
        &&& old.now_spec() <= new.now_spec() <= crate::api_spec::ld_run::clamped(now, old.now_spec())
        &&& new.crypto_kept(old)
        &&& new.crypto_end_spec(PacketKind::Initial) == old.crypto_end_spec(PacketKind::Initial)
        &&& new.phase_spec() is Open ==> old.phase_spec() is Open
        &&& drained_kept(new, old)
        &&& new.phase_spec() is Open ==> new.live(PacketKind::OneRtt)
        &&& new.live(PacketKind::OneRtt) ==> crypto_drained(new, PacketKind::Initial)
            && crypto_drained(new, PacketKind::Handshake)
        // RFC 9001 §4.1.2: the call that completes owes a HANDSHAKE_DONE; no other touches it.
        &&& new.done_state() == if !old.live(PacketKind::OneRtt) && new.live(PacketKind::OneRtt) { HsDone::Pending } else { old.done_state() }
        &&& !old.live(PacketKind::OneRtt) && new.live(PacketKind::OneRtt) ==> crate::api::recovery::rec_completed(
                old.rs_view()->0, new.rs_view()->0, old.live(PacketKind::Initial), old.live(PacketKind::Handshake))
        // A close (`close_internal`) is not charged: one of the cost sweep's other sites (9b4).
    }
    /// `on_datagram_ensures` without its cost conjunct: the budgeted twin states the cost on the budget.
    pub open spec fn on_datagram_ensures_b(
        old: Connection,
        new: Connection,
        path: PathId,
        datagram_len: usize,
        packets: Vec<PlainPacket>,
        error: Option<(u64, PlainPacket)>,
        now: u64,
        rand: &[u8; RAND_LEN],
        first: bool,
    ) -> bool {
        &&& new.wf()
        &&& new.settled()
        &&& new.out_log() == old.out_log()
        // The pipeline half: each kind of frame's own cost (`rx_cost::c_frame`: the CRYPTO
        // stores' walks and inserts, the stream-layer frames' work, an ACK's ranges, a PATH_RESPONSE's reset), each
        // packet's gate and record (`c_record`: its new burst allowance, and a Handshake packet's discard), and once the
        // streams the datagram opens. The records an ACK acknowledges are reported by
        // `backlog_step`, one a call at `c_pump_rec`. Excluded, each a site of docs/rca/2026-11-12-cost-sweep.md owned by 9b4:
        // the path tables (Q17, Q18), the reset tokens' walks (Q26, Q27), the frame path's event
        // pushes (Q21), a close (`close_internal`, `close_on_error`; Class B). TLS's step is quictls's (D14, 9b5). The packets'
        // and frames' buffers it frees are charged here (`c_pdrop`, `c_dgfix`); their builders are the opening's (Q22-Q25).
        // The positions held grow by at most the CRYPTO bytes of the packets, and not at all unless open.
        &&& new.crypto_kept_g(old, plains_crypto(crate::protect::plains_view(packets@)))
        &&& !(old.phase_spec() is Open) ==> new.crypto_kept(old)
        // §8.1: a datagram on a known path is counted by its first pass, and nothing after undoes the count.
        &&& first && old.has_path(path) && !(old.phase_spec() is Draining) && !(old.phase_spec() is Closed) ==> recv_counted(
            old.amp_trace(path),
            new.amp_trace(path),
            datagram_len as nat,
        )
        // An error alone: it closes the connection iff its header passes the gate.
        &&& (packets@.len() == 0 && old.phase_spec() is Open ==> (error matches Some((_, h)) && old.gate_spec(path, datagram_len, &h) && old.has_path(path) ==> new.phase_spec() is Closing))
        &&& packets@.len() == 0 && old.phase_spec() is Open ==> (!(error matches Some((_, h))
            && old.gate_spec(path, datagram_len, &h)) ==> new.phase_spec() is Open)
        &&& new.now_spec() == crate::api_spec::ld_run::clamped(now, old.now_spec())
        // QC6-LIFT (CIMPL-R1, CONN-ACK): the recovery's events, sound, in datagram order and complete (conn/rx_rec.rs).
        &&& rx_rec_steps(old.rs_view(), new.rs_view(), old.ld_run(), new.ld_run(), path, crate::protect::plains_view(packets@), new.now_spec(),
            old.peer_ack_tp_spec(), new.rx_rec_req(old, path), paths_in(new.rx_paths(old, datagram_len as nat, rand@), first))
        // RFC 9000 §19.6: the CRYPTO frames that arrived are the packets' (conn/came.rs).
        &&& new.crypto_came(old, crate::protect::plains_view(packets@))
        // RFC 9002 §7.7: a new burst allowance iff a packet that authenticated was processed (conn/rx_rec.rs).
        &&& rx_burst_step(old.rs_view(), new.rs_view(), new.rx_rec_req(old, path))
        // RFC 9000 §12.3, §5.2, §19.6 (conn/took.rs): the packets processed, and their CRYPTO bytes; §8.2.2, §8.2.3, §19.17
        // (conn/rx_paths.rs): their PATH frames.
        &&& exists|took: Seq<bool>| took.len() == packets@.len() && #[trigger] new.dgram_in(old,
            crate::protect::plains_view(packets@), took, crate::protect::error_view(error)) && (new.phase_spec() is Open ==> new.dgram_took(old, path,
            crate::protect::plains_view(packets@), took))
            // Which they are: each the gate passes, up to the one that ends the connection, and no other (rfc_conn.rs).
            && crate::rfc_conn::conn_took_logged(old.view_spec(), new.view_spec(), path, datagram_len, now, crate::protect::plains_view(packets@),
            crate::protect::error_view(error), took)
    }
}

} // verus!


//! `SpecConn`: a connection's view, one field per state domain (design §9.10). Each domain holds the values of the
//! `Connection` fields it groups (form C's field tuples, §8.1), Vec and Ghost fields by their views, so the view of
//! today's `Connection` is a field-by-field packing and "unchanged" on a domain is equality of that field. `pend` is
//! not in the view: `settled`, part of `ConnApi::wf`, empties it at every pub call's boundary.
use vstd::prelude::*;

use crate::cid::{LocalCids, PeerCids};
use crate::conn::HsDone;
use crate::crypto_stream::CryptoStream;
use crate::datagram::{PathId, SpecOutDatagram, SpecPlain};
use crate::frame::SpecFrame;
use crate::handshake::HandshakeIds;
use crate::lifecycle::{IdleTimer, Lifecycle};
use crate::path::Paths;
use crate::ack_track::RecvPns;
use super::conn_api::SpecRecovery;
use crate::recv_stream::StreamEvent;
use crate::route::CidUpdate;
use crate::send_stream::SendStream;
use crate::sent_store::SentStore;
use crate::streams::{DeadStreams, Streams};
use crate::tp::TransportParams;

verus! {

/// The handshake's identity and parameters: the handshake path, the CIDs it saw, both transport parameter sets,
/// HANDSHAKE_DONE's state.
pub struct SpecHs {
    pub hs_path: PathId,
    pub ids: HandshakeIds,
    pub local_tp: TransportParams,
    pub peer_tp: Option<TransportParams>,
    pub hs_done: HsDone,
    /// When an unfinished handshake ends (`p10a::hs_deadline` of the accept time), kept by every op's frame.
    pub hs_dl: u64,
}

/// The paths, with their amplification traces, challenges and DCIDs; the challenge draws used; the spin bit.
pub struct SpecPaths {
    pub paths: Paths,
    pub chal_used: usize,
    pub spin: bool,
}

/// The lifecycle: phase, close (`close_spec`: application or transport, code, reason) and the closing deadline; the
/// idle timer.
pub struct SpecLifecycle {
    pub lc: Lifecycle,
    pub idle: IdleTimer,
}

/// A space's sent packet numbers (RFC 9000 §12.3, §13.1): the next to send and the largest the peer acknowledged. The
/// recovery's store of the space holds them (`pns_of`; QC-6b: the connection's one packet number allocator).
pub struct SpecPns {
    pub next_pn: u64,
    pub largest_acked: Option<u64>,
}

impl SpecPns {
    pub open spec fn next_pn_spec(&self) -> u64 {
        self.next_pn
    }

    pub open spec fn largest_acked_spec(&self) -> Option<u64> {
        self.largest_acked
    }
}

/// A store's packet numbers.
pub open spec fn pns_of(s: SentStore) -> SpecPns {
    SpecPns { next_pn: s.next_pn_spec(), largest_acked: s.largest_acked_spec() }
}

/// The packet number spaces: received packet numbers (ACK state) and sent packet numbers.
pub struct SpecSpaces {
    pub recv_i: RecvPns,
    pub recv_h: RecvPns,
    pub recv_1: RecvPns,
    pub sent_i: SpecPns,
    pub sent_h: SpecPns,
    pub sent_1: SpecPns,
}

/// Which spaces are live; `complete` is the 1-RTT space's (the handshake completed).
pub struct SpecLive {
    pub live_i: bool,
    pub live_h: bool,
    pub complete: bool,
}

/// CRYPTO, per level: the receive streams and the Initial/Handshake send contexts.
pub struct SpecCrypto {
    pub crx_i: CryptoStream,
    pub crx_h: CryptoStream,
    pub crx_1: CryptoStream,
    pub ctx_i: SendStream,
    pub ctx_h: SendStream,
    /// The CRYPTO bytes TLS may still write, which only `crypto_write` lowers.
    pub tls_left: nat,
}

/// The application streams, a closed connection's dead streams, and the stream events not yet polled.
pub struct SpecStreams {
    pub streams: Option<Streams>,
    pub dead: Option<DeadStreams>,
    pub events: Seq<StreamEvent>,
}

/// Connection IDs: ours, the peer's, the routing updates not yet polled, the reset tokens registered.
pub struct SpecCids {
    pub local_cids: LocalCids,
    pub peer_cids: PeerCids,
    pub cid_updates: Seq<CidUpdate>,
    pub tokens_registered: Seq<[u8; 16]>,
    /// N9 (conn/cid_log.rs): the CIDs issued, how many a poll has taken, the unpolled original DCID.
    pub issued_g: Seq<Seq<u8>>,
    pub add_mark: nat,
    pub od_add: Seq<Seq<u8>>,
    /// N11 (conn/cid_route.rs): the CIDs the last poll left routed; how many polls took a log that was not fresh.
    pub routed_g: Set<Seq<u8>>,
    pub dirty_g: nat,
}

/// A packet processed: the path its datagram came on, the time given with it, how many datagrams had been sent
/// (`out_log`), and what it held.
pub ghost struct RxPkt {
    pub path: PathId,
    pub now: u64,
    pub sent: nat,
    pub p: SpecPlain,
}

/// A connection's view.
pub struct SpecConn {
    pub now: u64,
    pub hs: SpecHs,
    pub paths: SpecPaths,
    pub lc: SpecLifecycle,
    pub spaces: SpecSpaces,
    pub live: SpecLive,
    pub crypto: SpecCrypto,
    pub streams: SpecStreams,
    pub cids: SpecCids,
    /// Every datagram `poll_transmit` has returned, in order.
    pub out_log: Seq<SpecOutDatagram>,
    /// Every packet `on_datagram` processed, in order (`conn_rx_logged`): one the gate or its path's want of room
    /// dropped is not in it, one whose frame ended the connection is its last.
    pub rx_log: Seq<RxPkt>,
    /// The frames polled for the datagram being built (`polled_placed`).
    pub polled: Seq<SpecFrame>,
    /// The bytes TLS wrote per encryption level (`crypto_log`).
    pub tls_out: crate::api_spec::crypto_log::SpecTlsOut,
    /// The recovery by its D18 view (`RecSpaces::view`; CONN-IF, ruling QC6A2-R10: `conn_has_backlog` and
    /// `backlog_step`'s progress read its backlog). No frame names it. `Some` on every connection (QC-6b).
    pub rs: Option<SpecRecovery>,
    /// Every step loss recovery took (RFC 9002; `ld_run`), which led to `rs` (`conn_ld_ok`).
    pub ld: super::ld_run::LdRun,
    /// The clock at the datagram that armed the redraw of a connection ID still owed; `u64::MAX`: none armed.
    pub redraw_at: u64,
}

} // verus!

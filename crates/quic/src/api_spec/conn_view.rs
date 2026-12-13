//! `SpecConn`: a connection's view, one field per state domain (design §9.10). Each domain holds the values of the
//! `Connection` fields it groups (form C's field tuples, §8.1), Vec and Ghost fields by their views, so the view of
//! today's `Connection` is a field-by-field packing and "unchanged" on a domain is equality of that field. `pend` is
//! not in the view: `settled`, part of `ConnApi::wf`, empties it at every pub call's boundary.
use vstd::prelude::*;

use crate::cid::{LocalCids, PeerCids};
use crate::conn::HsDone;
use crate::crypto_stream::CryptoStream;
use crate::datagram::{PathId, SpecOutDatagram};
use crate::frame::SpecFrame;
use crate::handshake::HandshakeIds;
use crate::lifecycle::{IdleTimer, Lifecycle};
use crate::path::Paths;
use crate::ack_track::RecvPns;
use super::conn_api::SpecRecovery;
use crate::recovery::Recovery;
use crate::recv_stream::StreamEvent;
use crate::route::CidUpdate;
use crate::send_stream::SendStream;
use crate::sent::SentPackets;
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

/// The packet number spaces: received packet numbers (ACK state), sent-packet records, owed probes.
pub struct SpecSpaces {
    pub recv_i: RecvPns,
    pub recv_h: RecvPns,
    pub recv_1: RecvPns,
    pub sent_i: SentPackets,
    pub sent_h: SentPackets,
    pub sent_1: SentPackets,
    pub probe_i: bool,
    pub probe_h: bool,
    pub probe_1: bool,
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

/// A connection's view.
pub struct SpecConn {
    pub now: u64,
    pub hs: SpecHs,
    pub paths: SpecPaths,
    pub lc: SpecLifecycle,
    /// Today's placeholder `Recovery`; becomes `SpecRecovery` (wt-6 D1/D5) with fill QREC-1, by an interface ruling.
    pub rec: Recovery,
    pub spaces: SpecSpaces,
    pub live: SpecLive,
    pub crypto: SpecCrypto,
    pub streams: SpecStreams,
    pub cids: SpecCids,
    /// Every datagram `poll_transmit` has returned, in order.
    pub out_log: Seq<SpecOutDatagram>,
    /// The frames polled for the datagram being built (`polled_placed`).
    pub polled: Seq<SpecFrame>,
    /// The budgeted chain's recovery by its D18 view (`RecSpaces::view`), on a connection `accept_b` built (CONN-IF,
    /// ruling QC6A2-R10: `conn_has_backlog` and `backlog_step`'s progress read its backlog). No frame names it.
    pub rs: Option<SpecRecovery>,
}

} // verus!

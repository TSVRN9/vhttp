//! N7 (ruling COORD-R3): the paths a connection holds, over its view. `accept` holds its first path only,
//! `on_datagram` adds at most the path it was given, and every other op keeps them; a datagram goes out only on a path
//! held (RFC 9000 §9: a server sends only on a path it has received on, aud-s6). Paths are never removed (no op
//! abandons one: a failed validation falls back to another path and keeps the failed one, RFC 9000 §8.2.4, §9.3.2).
use vstd::prelude::*;

use super::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use super::evict::path_slot;
#[cfg(verus_keep_ghost)]
use crate::api::recovery::rec_limited;
use crate::datagram::{PathId, SpecOutDatagram};
#[cfg(verus_keep_ghost)]
use crate::handshake::{tp_odcid, tp_retry_scid};
#[cfg(verus_keep_ghost)]
use crate::tp::server_tp_wf;
use crate::tp::{SpecTp, TransportParams};

verus! {

/// The paths the connection holds.
pub open spec fn conn_paths(v: SpecConn) -> Set<PathId> {
    v.paths.paths.ids().to_set()
}

/// `conn_paths` holds exactly the paths `has` names.
pub proof fn lemma_conn_paths(v: SpecConn)
    ensures
        forall|q: PathId| #[trigger] conn_paths(v).contains(q) == v.paths.paths.has(q),
{
    v.paths.paths.ids().to_set_ensures();
}

/// A step keeps the paths held.
pub open spec fn conn_paths_kept(old: SpecConn, new: SpecConn) -> bool {
    forall|q: PathId| #[trigger] new.paths.paths.has(q) == old.paths.paths.has(q)
}

/// A step holds at most path `p` more.
pub open spec fn conn_paths_within(old: SpecConn, new: SpecConn, p: PathId) -> bool {
    forall|q: PathId| #[trigger] new.paths.paths.has(q) ==> old.paths.paths.has(q) || q == p
}

/// A datagram sent goes out on a path held before the send.
pub open spec fn conn_sent_held(old: SpecConn, r: Option<SpecOutDatagram>) -> bool {
    r matches Some(d) ==> old.paths.paths.has(d.path)
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.8
//# This can happen due to insufficient application data
//# or flow control limits.
/// A poll that sends nothing leaves the active path marked application limited iff its window is underutilized.
pub open spec fn conn_limited(new: SpecConn, r: Option<SpecOutDatagram>) -> bool {
    r is None && new.lc.lc.phase_spec() is Open ==> new.rs is Some && rec_limited(
        new.rs->0,
        path_slot(new.paths.paths.active_spec()),
    )
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-7.3
//# If it sends a Retry packet, a server also includes the
//# Source Connection ID field from the Retry packet in the
//# retry_source_connection_id transport parameter.
/// An accepted connection's transport parameters, for a client Initial with Destination Connection ID `dcid`: `tp` with
/// the connection IDs filled in (after a Retry `tp` names the original one, and `dcid` is the Retry's Source Connection
/// ID) and a reset token, every value one a server may send.
pub open spec fn conn_accept_tp(r: Option<SpecConn>, dcid: Seq<u8>, tp: TransportParams) -> bool {
    r matches Some(c) ==> local_tp_of(c.hs.local_tp@, tp, dcid, c.hs.ids@.local_scid)
}

/// `p` is what a server given the template `tp` sends a client whose first Initial went to `dcid`, from `scid`.
pub open spec fn local_tp_of(p: SpecTp, tp: TransportParams, dcid: Seq<u8>, scid: Seq<u8>) -> bool {
    &&& server_tp_wf(p)
    &&& p == (SpecTp {
        original_destination_connection_id: Some(tp_odcid(tp@, dcid)),
        initial_source_connection_id: Some(scid),
        stateless_reset_token: p.stateless_reset_token,
        retry_source_connection_id: tp_retry_scid(tp@, dcid),
        ..tp@
    })
}

/// An accepted connection holds its first path only, and has started no challenge.
pub open spec fn conn_accept_paths(r: Option<SpecConn>, p: PathId) -> bool {
    r matches Some(c) ==> {
        &&& forall|q: PathId| #[trigger] c.paths.paths.has(q) == (q == p)
        &&& c.paths.paths.drawn_spec() == Seq::<Seq<u8>>::empty()
    }
}

} // verus!

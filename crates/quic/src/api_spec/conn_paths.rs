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
#[cfg(verus_keep_ghost)]
use crate::conn::{chals_from, chals_same};
use crate::datagram::{PathId, SpecOutDatagram};
#[cfg(verus_keep_ghost)]
use crate::handshake::{tp_odcid, tp_retry_scid};
use crate::frame::SpecFrame;
use crate::tp::TransportParams;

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

/// A step keeps the paths held, and starts no challenge on them.
pub open spec fn conn_paths_kept(old: SpecConn, new: SpecConn) -> bool {
    &&& forall|q: PathId| #[trigger] new.paths.paths.has(q) == old.paths.paths.has(q)
    &&& conn_chals_kept(old, new)
}

/// A step holds at most path `p` more, and every path it held.
pub open spec fn conn_paths_within(old: SpecConn, new: SpecConn, p: PathId) -> bool {
    &&& forall|q: PathId| #[trigger] new.paths.paths.has(q) ==> old.paths.paths.has(q) || q == p
    &&& forall|q: PathId| #[trigger] old.paths.paths.has(q) ==> new.paths.paths.has(q)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
//# An endpoint that exhausts available connection IDs cannot probe new
//# paths or initiate migration, nor can it respond to probes or attempts
//# by its peer to migrate.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-14.2
//# If a QUIC endpoint determines that the PMTU between any pair of local
//# and remote IP addresses cannot support the smallest allowed maximum
//# datagram size of 1200 bytes, it MUST immediately cease sending QUIC
//# packets, except for those in PMTU probes or those containing
//# CONNECTION_CLOSE frames, on the affected path.
/// The connection could go on at path `q` of the table `c`: it has a connection ID of the peer's to send there with, or the peer chose the
/// zero-length one, which does for any path; and the path was not found too small.
pub open spec fn reaches(c: crate::path::Paths, q: PathId) -> bool {
    (c.path(q).dcid is Some || sends_empty(c)) && !c.path(q).mtu_failed
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.1
//# An endpoint that selects a zero-length connection ID during the
//# handshake cannot issue a new connection ID.  A zero-length
//# Destination Connection ID field is used in all packets sent toward
//# such an endpoint over any network path.
/// The peer chose the zero-length connection ID: the active path sends with it.
pub open spec fn sends_empty(c: crate::path::Paths) -> bool {
    c.path(c.active_spec()).dcid matches Some(d) && d.len() == 0
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.1
//# PATH_CHALLENGE, PATH_RESPONSE, NEW_CONNECTION_ID, and PADDING frames
//# are "probing frames", and all other frames are "non-probing frames".
pub open spec fn frames_probe(fs: Seq<SpecFrame>) -> bool {
    forall|i: int| 0 <= i < fs.len() ==> (#[trigger] fs[i]) is PathChallenge || fs[i] is PathResponse || fs[i] is NewConnectionId
        || fs[i] is Padding
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3
//# An endpoint only changes the address to which it sends packets in
//# response to the highest-numbered non-probing packet.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3
//# If the recipient permits the migration, it MUST send subsequent
//# packets to the new peer address and MUST initiate path validation
//# (Section 8.2) to verify the peer's ownership of the address if
//# validation is not already underway.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3
//# If the recipient has no unused
//# connection IDs from the peer, it will not be able to send anything on
//# the new path until the peer provides one; see Section 9.5.
/// The table `c` after the 1-RTT packet of frames `fs`, received on `path` with the highest number yet: unless it only probed, the
/// connection is on `path` now, or could not go there: the path was found too small, or has no connection ID, and of the peer's active ones `e`
/// none is left unused.
pub open spec fn path_followed(c: crate::path::Paths, e: Seq<crate::cid::PeerEntry>, path: PathId, fs: Seq<SpecFrame>) -> bool {
    frames_probe(fs) || c.active_spec() == path || !reaches(c, path) && (c.path(path).mtu_failed || ids_spent(e))
}

/// Each of the peer's active connection IDs `e` was given to a path.
pub open spec fn ids_spent(e: Seq<crate::cid::PeerEntry>) -> bool {
    forall|i: int| 0 <= i < e.len() ==> (#[trigger] e[i]).3
}

/// The connection is on the same path, and could go to the same ones; the others are too small, or not, as they were.
pub open spec fn paths_stand(a: crate::path::Paths, b: crate::path::Paths) -> bool {
    &&& a.active_spec() == b.active_spec()
    &&& forall|q: PathId| #[trigger] reaches(a, q) == reaches(b, q) && a.path(q).mtu_failed == b.path(q).mtu_failed
}

pub proof fn lemma_stand(b: crate::path::Paths, a: crate::path::Paths, z: crate::path::Paths)
    requires
        paths_stand(a, b),
        paths_stand(b, z),
    ensures
        paths_stand(a, z),
{
    assert forall|q: PathId| #[trigger] reaches(a, q) == reaches(z, q) && a.path(q).mtu_failed == z.path(q).mtu_failed by {
        assert(reaches(a, q) == reaches(b, q));
        assert(reaches(b, q) == reaches(z, q));
    }
}

/// A path a step adds is under an id the connection never had one with: its history begins there.
pub open spec fn conn_paths_fresh(old: SpecConn, new: SpecConn) -> bool {
    forall|q: PathId| #[trigger] new.paths.paths.has(q) ==> old.paths.paths.has(q) || !old.paths.paths.ever(q)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.3
//# In response to an apparent migration, endpoints MUST validate the
//# previously active path using a PATH_CHALLENGE frame.
//
//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3
//# If the recipient permits the migration, it MUST send subsequent
//# packets to the new peer address and MUST initiate path validation
//# (Section 8.2) to verify the peer's ownership of the address if
//# validation is not already underway.
/// The handshake's path (RFC 9000 §8.1, §9): the only one until the handshake is complete, then without Handshake keys; and once a Handshake
/// packet was processed it is validated, and carried 1200 bytes.
pub open spec fn hs_alone(v: SpecConn) -> bool {
    &&& !v.live.complete ==> forall|q: PathId| #[trigger] v.paths.paths.has(q) ==> q == v.hs.hs_path
    &&& v.live.complete ==> !v.live.live_h
    &&& v.spaces.recv_h.received_pns() == Set::<u64>::empty() || super::path_out::full_tr(super::path_heard::tr(v.paths.paths, v.hs.hs_path))
}

/// The table after a move from `before`: a challenge to it is owed, and the active path's validation is underway or done.
pub open spec fn paths_asked(c: crate::path::Paths, before: PathId) -> bool {
    &&& c.has(before) && c.path(before).owed && c.path(before).challenge is Some
    &&& !(c.path(c.active_spec()).state is Unvalidated)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9
//# An endpoint MUST NOT initiate connection migration before
//# the handshake is confirmed, as defined in Section 4.1.2 of [QUIC-TLS].
/// A datagram that moved the connection to another path, and left it open, left both paths asked; and none moves it before the handshake is
/// complete.
pub open spec fn conn_moved_asked(old: SpecConn, new: SpecConn) -> bool {
    &&& hs_alone(old) && hs_alone(new)
    &&& !new.live.complete ==> new.paths.paths.active_spec() == old.paths.paths.active_spec()
    &&& old.lc.lc.phase_spec() is Open && new.lc.lc.phase_spec() is Open && new.paths.paths.active_spec() != old.paths.paths.active_spec()
        ==> paths_asked(new.paths.paths, old.paths.paths.active_spec())
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.1
//# The endpoint MUST use unpredictable data in every PATH_CHALLENGE
//# frame so that it can associate the peer's response with the
//# corresponding PATH_CHALLENGE.
/// The challenges a step starts are distinct slices of `rand`, its random input.
pub open spec fn conn_chals_drawn(old: SpecConn, new: SpecConn, rand: Seq<u8>) -> bool {
    &&& new.paths.chal_used <= 4
    &&& chals_from(old.paths.paths, new.paths.paths, rand, 0, new.paths.chal_used as int)
}

/// A step starts no challenge.
pub open spec fn conn_chals_kept(old: SpecConn, new: SpecConn) -> bool {
    chals_same(old.paths.paths, new.paths.paths)
}

/// An accepted connection has started no challenge.
pub open spec fn conn_accept_chals(r: Option<SpecConn>) -> bool {
    r matches Some(c) ==> forall|q: PathId| #[trigger] c.paths.paths.chals(q) == Seq::<(int, Seq<u8>)>::empty()
}

/// Every PATH_CHALLENGE a datagram carries has the data of the latest challenge started on its path.
pub open spec fn conn_chals_sent(old: SpecConn, r: Option<SpecOutDatagram>) -> bool {
    r matches Some(d) ==> forall|i: int, j: int|
        0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() ==> (#[trigger] d.packets[i].frames[j] matches SpecFrame::PathChallenge(y)
            ==> old.paths.paths.chals(d.path).len() > 0 && old.paths.paths.chals(d.path).last().1 == y)
}

/// What a poll that sent `r` did to the paths' histories (`path_heard::paths_sent`): RFC 9000 §8.1's count, §8.2.2's
/// response to each challenge and §8.2.1's challenge, each as it went out.
pub open spec fn conn_paths_sent(old: SpecConn, new: SpecConn, r: Option<SpecOutDatagram>) -> bool {
    super::path_heard::paths_sent(old.paths.paths, new.paths.paths, r, new.now)
}

/// What the timer did to the paths' histories: it only abandoned validations, each at least three PTOs after its
/// challenge went out (`path_run`'s `Expired`; RFC 9000 §8.2.4).
pub open spec fn conn_paths_timed(old: SpecConn, new: SpecConn) -> bool {
    super::path_heard::paths_step(old.paths.paths, new.paths.paths, super::path_heard::PathWhy::Timer(old.v_pto_spec()), new.now, Seq::empty())
}

/// A datagram sent goes out on a path held before the send.
pub open spec fn conn_sent_held(old: SpecConn, r: Option<SpecOutDatagram>) -> bool {
    r matches Some(d) ==> old.paths.paths.has(d.path)
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.8
//# This can happen due to insufficient application data
//# or flow control limits.
/// A poll that sends nothing leaves the active path marked application limited iff its window is underutilized; and so its history says.
pub open spec fn conn_limited(new: SpecConn, r: Option<SpecOutDatagram>) -> bool {
    r is None && new.lc.lc.phase_spec() is Open ==> new.rs is Some && rec_limited(
        new.rs->0,
        path_slot(new.paths.paths.active_spec()),
    ) && new.ld.now_state().v == new.rs->0
}

/// `sent` are the parameters `tp`, but for the three connection IDs and the reset token, which are each connection's own.
pub open spec fn tp_rest(sent: crate::tp::SpecTp, tp: crate::tp::SpecTp) -> bool {
    sent == crate::tp::SpecTp {
        original_destination_connection_id: sent.original_destination_connection_id,
        retry_source_connection_id: sent.retry_source_connection_id,
        initial_source_connection_id: sent.initial_source_connection_id,
        stateless_reset_token: sent.stateless_reset_token,
        ..tp
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-7.3
//# If it sends a Retry packet, a server also includes the
//# Source Connection ID field from the Retry packet in the
//# retry_source_connection_id transport parameter.
/// The connection IDs an accepted connection's transport parameters name, for a client Initial with Destination
/// Connection ID `dcid`: after a Retry `tp` names the original one, and `dcid` is the Retry's Source Connection ID.
pub open spec fn conn_accept_tp(r: Option<SpecConn>, dcid: Seq<u8>, tp: TransportParams) -> bool {
    r matches Some(c) ==> {
        &&& c.hs.local_tp@.original_destination_connection_id == Some(tp_odcid(tp@, dcid))
        &&& c.hs.local_tp@.retry_source_connection_id == tp_retry_scid(tp@, dcid)
        // the source ID is the first the connection drew, which its long headers carry (`packet_drawn`); the rest is the caller's
        &&& c.cids.issued_g.len() > 0 && c.hs.local_tp@.initial_source_connection_id == Some(c.cids.issued_g[0])
        &&& tp_rest(c.hs.local_tp@, tp@)
    }
}

/// An accepted connection, on path `p`, has processed no packet yet: its first datagram's come next. Nothing the gate
/// (`v_gate_spec`) reads stands against the client's first Initial: its keys are held, on this path, no number is refused, no response owed. No close has gone.
pub open spec fn conn_accept_rx(r: Option<SpecConn>, p: PathId) -> bool {
    r matches Some(c) ==> {
        &&& c.rx_log.len() == 0
        &&& c.live.live_i
        &&& c.hs.hs_path == p
        &&& forall|pn: u64| !#[trigger] c.spaces.recv_i.is_duplicate_spec(pn)
        &&& c.paths.paths.path(p).responses.len() == 0
        &&& c.v_closes() == 0
    }
}

/// The records of packet numbers of an accepted connection are what its empty logs say, and refuse what they say.
pub open spec fn conn_accept_recs(r: Option<SpecConn>) -> bool {
    r matches Some(c) ==> crate::api_spec::refusals::rec_tied(c) && crate::api_spec::refusals::recs_plain(c)
}

/// An accepted connection holds its first path only, to which nothing has happened yet: its first datagram is
/// `on_datagram`'s to count.
pub open spec fn conn_accept_paths(r: Option<SpecConn>, p: PathId) -> bool {
    r matches Some(c) ==> {
        &&& forall|q: PathId| #[trigger] c.paths.paths.has(q) == (q == p)
        &&& forall|q: PathId| #[trigger] c.paths.paths.ever(q) == (q == p)
        &&& c.paths.paths.amp_trace(p).len() == 0
        // and it is on it
        &&& c.paths.paths.active_spec() == p && c.paths.paths.wf()
        // no PATH_CHALLENGE waits
        &&& c.paths.paths.path(p).challenge is None
    }
}

} // verus!

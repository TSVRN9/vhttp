//! aud-s6, sc-cf-path-evict: the evicting step over the connection's view (interface; spec only). `conn_evicts` is
//! what a full path table does to admit a new address: which path goes, and what the recovery, the peer's connection
//! IDs and the amplification counts become. No op ensures it yet: carryover sc-cf-path-evict lists the fills.
//!
//! The rule (RFC 9000 §9.3 leaves it to the server; the three stacks read 2026-12-22):
//! - ngtcp2 (`ngtcp2_dcidtr_bind_dcid`) drops its oldest bound path when the ring is full, and retires its peer CID;
//! - quiche (`make_room_for_new_path`) removes the first path that is unused, and refuses the new one if there is none;
//! - quinn keeps one path and at most one older one; a new address replaces an unvalidated one at once.
//! Ours is ngtcp2's order under quiche's refusal: the oldest path neither active nor validated goes (`first_evictable`),
//! validating or not. Only a packet that authenticates evicts, so an off-path attacker cannot. An on-path one, which
//! forwards the client's own packets, can push out a path a client is still validating; the client's next packet from
//! that address takes a slot again, where refusing the new address would shut the client out for good. A client that
//! has moved (a non-probing packet, §9.3) is on the active path, which is never evicted.
use vstd::prelude::*;

use super::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use super::p10a::first_evictable;
use crate::api_spec::conn_api::SpecRecovery;
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use crate::api::recovery::rec_step_validated;
use crate::cid::PeerCids;
use crate::datagram::PathId;
use crate::path::{Paths, MAX_PATHS};

verus! {

/// The slot path `q` takes, in the path table's peers: the recovery's slots and the shell's addresses. A path that
/// replaces an evicted one has its slot and a larger ID, so a `PathId` names one address for the connection's life.
pub open spec fn path_slot(q: PathId) -> PathId {
    q % (MAX_PATHS as u64)
}

/// The slot of each path of `ids`: the recovery's keys.
pub open spec fn slots(ids: Seq<PathId>) -> Seq<PathId> {
    ids.map_values(|q: PathId| path_slot(q))
}

/// A path's slot is one of the table's slots, and each of those is some path's.
pub proof fn lemma_slots(ids: Seq<PathId>)
    ensures
        forall|q: PathId| #[trigger] ids.contains(q) ==> slots(ids).contains(path_slot(q)),
        forall|s: PathId| #[trigger] slots(ids).contains(s) ==> exists|q: PathId| #[trigger] ids.contains(q) && path_slot(q) == s,
{
    assert forall|q: PathId| #[trigger] ids.contains(q) implies slots(ids).contains(path_slot(q)) by {
        let i = choose|i: int| 0 <= i < ids.len() && ids[i] == q;
        assert(slots(ids)[i] == path_slot(q));
    }
    assert forall|s: PathId| #[trigger] slots(ids).contains(s) implies exists|q: PathId| #[trigger] ids.contains(q) && path_slot(q) == s by {
        let i = choose|i: int| 0 <= i < slots(ids).len() && slots(ids)[i] == s;
        assert(ids.contains(ids[i]) && path_slot(ids[i]) == s);
    }
}

/// The recovery epoch of path `q`'s slot is at most this: two resets per path before it in the slot (its validation's,
/// its eviction's), and its own validation's once `valid`. Below `u32::MAX` for every ID.
pub open spec fn epoch_cap(q: PathId, valid: bool) -> int {
    2 * ((if q <= path_id_max() { q } else { path_id_max() }) as int / MAX_PATHS as int) + if valid { 1int } else { 0 }
}

/// `path_slot`, for the recovery's calls.
pub fn slot_of(q: PathId) -> (r: PathId)
    ensures
        r == path_slot(q),
{
    q % (MAX_PATHS as u64)
}

/// The largest path ID: a slot's recovery epoch moves at most twice per path in it (the eviction's and the
/// validation's resets), so below this bound it never wraps.
pub open spec fn path_id_max() -> PathId {
    0xffff_ffff
}

/// No live path has slot `s`.
pub open spec fn slot_free(ps: Paths, s: PathId) -> bool {
    forall|q: PathId| #[trigger] ps.has(q) ==> path_slot(q) != s
}

/// The least free slot from `s` on.
pub open spec fn first_free(ps: Paths, s: PathId) -> Option<PathId>
    decreases MAX_PATHS - s,
{
    if s >= MAX_PATHS {
        None
    } else if slot_free(ps, s) {
        Some(s)
    } else {
        first_free(ps, (s + 1) as u64)
    }
}

/// The ID a datagram from a new address is received under: a free slot's, else the victim's slot under its next ID;
/// none when every path is active or validated (the datagram is dropped and counted).
pub open spec fn next_path(ps: Paths) -> Option<PathId> {
    match first_free(ps, 0) {
        Some(s) => Some(s),
        None => match first_evictable(ps.ids(), ps) {
            Some(v) if v + MAX_PATHS <= path_id_max() => Some((v + MAX_PATHS) as u64),
            _ => None,
        },
    }
}

/// Path `v` leaves the table. Its record (amplification trace, §8.1; the CIDs it sent and received under, §9.5) stays
/// readable under its ID, so what is proved of every datagram ever sent still speaks of it.
pub open spec fn paths_evict(old: Paths, new: Paths, v: PathId) -> bool {
    &&& old.has(v) && new.ids() == old.ids().remove(old.ids().index_of(v))
    &&& new.active_spec() == old.active_spec()
    &&& new.hist_spec() == old.hist_spec()
    &&& forall|q: PathId| #[trigger] new.path(q) == old.path(q)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.4
//# Packets sent on the old path MUST NOT contribute to
//# congestion control or RTT estimation for the new path.
/// The victim's recovery slot at its initial values in a new epoch. Its bytes in flight stay counted there until each
/// record is acknowledged or declared lost, as after a validation: the records stay in their spaces, so their frames
/// are retransmitted, and being of an older epoch they move neither the window nor the RTT estimate. They are at most
/// three times what the victim received (§8.1), so they hold the next path back by no more than that.
pub open spec fn rec_evict(old: SpecRecovery, new: SpecRecovery, v: PathId) -> bool {
    rec_step_validated(old, new, path_slot(v))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
//# Similarly, an endpoint MUST NOT reuse a connection ID when sending to
//# more than one destination address.
/// The peer CID `c` the victim sent with is retired (a RETIRE_CONNECTION_ID owed for it, §5.1.2), unless another path
/// sends with it (`shared`, the peer's own reuse); every other CID is as it was.
pub open spec fn cids_evict(old: PeerCids, new: PeerCids, c: Option<Seq<u8>>, shared: bool) -> bool {
    match c {
        Some(c) if !shared => exists|i: int|
            0 <= i < old.entries().len() && (#[trigger] old.entries()[i]).1@ == c && new.entries() == old.entries().remove(i)
                && new.retire_queued(old.entries()[i].0) && new.received_cids() == old.received_cids(),
        _ => new == old,
    }
}

/// Some path but `v` sends with `v`'s peer CID.
pub open spec fn dcid_shared(ps: Paths, v: PathId) -> bool {
    exists|q: PathId| #[trigger] ps.has(q) && q != v && ps.path(q).dcid == ps.path(v).dcid
}

/// The evicting step: room for a new address in a full table, the victim `v` gone.
pub open spec fn conn_evicts(old: SpecConn, new: SpecConn, v: PathId) -> bool {
    let (p0, p1) = (old.paths.paths, new.paths.paths);
    &&& first_free(p0, 0) is None && next_path(p0) == Some((v + MAX_PATHS) as u64)
    &&& paths_evict(p0, p1, v)
    &&& old.rs matches Some(r0) && new.rs matches Some(r1) && rec_evict(r0, r1, v)
    &&& cids_evict(old.cids.peer_cids, new.cids.peer_cids, p0.path(v).dcid, dcid_shared(p0, v))
    &&& new == (SpecConn {
        paths: super::conn_view::SpecPaths { paths: p1, ..old.paths },
        cids: super::conn_view::SpecCids { peer_cids: new.cids.peer_cids, ..old.cids },
        rs: new.rs,
        ..old
    })
}

} // verus!

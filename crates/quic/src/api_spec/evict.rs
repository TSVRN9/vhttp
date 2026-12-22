//! aud-s6, sc-cf-path-evict: the evicting step over the connection's view (interface; spec only). `conn_evicts` is
//! what a full path table does to admit a new address, in one step: which path goes, the new path that takes its slot, and
//! what the recovery, the peer's connection IDs and the amplification counts become. No op ensures it yet: carryover sc-cf-path-evict lists the fills.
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
use super::p10a::{evict_ok, first_evictable};
use crate::api_spec::conn_api::SpecRecovery;
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use crate::api::recovery::{rec_inv, rec_step_add_path, rec_step_validated};
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use crate::api::recovery_inv::rec_acct;
#[cfg(verus_keep_ghost)]  // spec constant: erased in a plain build
use crate::cid::PEER_CID_CAP;
#[cfg(verus_keep_ghost)]  // read by the witness: erased in a plain build
use byteq::budget::Budget;
use crate::cid::PeerCids;
use crate::datagram::PathId;
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use crate::path::fresh_path;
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

/// The ID a datagram from a new address is received under, by the table alone: a free slot's, else the victim's slot
/// under its next ID; none when every path is active or validated.
pub open spec fn next_path(ps: Paths) -> Option<PathId> {
    match first_free(ps, 0) {
        Some(s) => Some(s),
        None => match first_evictable(ps.ids(), ps) {
            Some(v) if v + MAX_PATHS <= path_id_max() => Some((v + MAX_PATHS) as u64),
            _ => None,
        },
    }
}

/// `next_path`, or none when the victim's connection ID cannot be retired (`cid_room`). None: the datagram is dropped
/// and counted, and the connection is as it was.
pub open spec fn conn_next_path(c: SpecConn) -> Option<PathId> {
    let ps = c.paths.paths;
    match next_path(ps) {
        Some(q) if q >= MAX_PATHS ==> cid_room(c.cids.peer_cids, ps.path((q - MAX_PATHS) as u64).dcid,
            dcid_shared(ps, (q - MAX_PATHS) as u64)) => Some(q),
        _ => None,
    }
}

/// Path `v` leaves the table and the new path, `v + MAX_PATHS`, takes its slot: one step, so the slots in use and their
/// number never change. `v`'s record (amplification trace, §8.1; the CIDs it sent and received under, §9.5) stays
/// readable under its ID, so what is proved of every datagram ever sent still speaks of it.
pub open spec fn paths_replace(old: Paths, new: Paths, v: PathId) -> bool {
    let q = (v + MAX_PATHS) as u64;
    &&& old.has(v) && !old.ever(q)
    &&& new.ids() == old.ids().remove(old.ids().index_of(v)).push(q)
    &&& new.active_spec() == old.active_spec()
    &&& new.hist_spec() == old.hist_spec()
    &&& new.path(q) == fresh_path(q)
    &&& forall|p: PathId| p != q ==> #[trigger] new.path(p) == old.path(p)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.4
//# Packets sent on the old path MUST NOT contribute to
//# congestion control or RTT estimation for the new path.
/// Path `q`, new to the connection, gets its recovery slot. A free slot starts at initial values with nothing in
/// flight. An evicted path's goes back to initial values in a new epoch, its bytes in flight still counted there until
/// each record is acknowledged or declared lost, as after a validation: the records stay in their spaces, so their
/// frames are retransmitted, and being of an older epoch they move neither the window nor the RTT estimate. They are at
/// most three times what the victim received (§8.1), so they hold the new path back by no more than that.
pub open spec fn rec_path_in(old: SpecRecovery, new: SpecRecovery, q: PathId) -> bool {
    if old.cc.contains_key(path_slot(q)) {
        rec_step_validated(old, new, path_slot(q))
    } else {
        rec_step_add_path(old, new, path_slot(q))
    }
}

/// How many RETIRE_CONNECTION_IDs may be pending or unacknowledged for evicted paths. At the cap an eviction that would
/// retire a CID is refused; the peer's acknowledgments make room again.
pub open spec fn evict_retire_cap() -> nat {
    PEER_CID_CAP as nat
}

/// The retirements owed or unacknowledged that the peer's Retire Prior To did not ask for: an evicted path's.
pub open spec fn evict_owed(pc: PeerCids) -> nat {
    let up = |s: u64| s >= pc.largest_rpt_spec();
    pc.retire_pending_spec().filter(up).len() + pc.retire_unacked_spec().filter(up).len()
}

/// An eviction has nothing to retire, or room to.
pub open spec fn cid_room(pc: PeerCids, c: Option<Seq<u8>>, shared: bool) -> bool {
    c is None || shared || evict_owed(pc) < evict_retire_cap()
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.2
//# An endpoint MUST
//# NOT forget a connection ID without retiring it, though it MAY choose
//# to treat having connection IDs in need of retirement that exceed this
//# limit as a connection error of type CONNECTION_ID_LIMIT_ERROR.
/// Every NEW_CONNECTION_ID `old` takes within its limits, `new` takes too. We close the connection on one past them, so
/// without this whoever can force evictions (an on-path attacker with spoofed addresses) could make us close.
pub open spec fn rpt_room_kept(old: PeerCids, new: PeerCids) -> bool {
    &&& forall|seq: u64, rpt: u64, limit: u64| #[trigger] new.cid_limit_hit(seq, rpt, limit) ==> old.cid_limit_hit(seq, rpt, limit)
    &&& forall|rpt: u64, limit: u64| #[trigger] new.repeat_limit_hit(rpt, limit) ==> old.repeat_limit_hit(rpt, limit)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
//# Similarly, an endpoint MUST NOT reuse a connection ID when sending to
//# more than one destination address.
/// The peer CID `c` the victim sent with is retired (a RETIRE_CONNECTION_ID owed for it, §5.1.2), unless another path
/// sends with it (`shared`, the peer's own reuse); every other CID is as it was, and so is the peer's own room to
/// retire. `PeerCids::wf` has no retirement at or above Retire Prior To yet, so no op can do the first case until
/// `PeerCids` gets one (carryover sc-cf-path-evict).
pub open spec fn cids_evict(old: PeerCids, new: PeerCids, c: Option<Seq<u8>>, shared: bool) -> bool {
    &&& cid_room(old, c, shared)
    &&& match c {
        Some(c) if !shared => {
            &&& exists|i: int|
                0 <= i < old.entries().len() && (#[trigger] old.entries()[i]).1@ == c && new.entries() == old.entries().remove(i)
                    && new.retire_queued(old.entries()[i].0)
            &&& new.received_cids() == old.received_cids()
            &&& new.largest_rpt_spec() == old.largest_rpt_spec()
            &&& rpt_room_kept(old, new)
        },
        _ => new == old,
    }
}

/// Some path but `v` sends with `v`'s peer CID.
pub open spec fn dcid_shared(ps: Paths, v: PathId) -> bool {
    exists|q: PathId| #[trigger] ps.has(q) && q != v && ps.path(q).dcid == ps.path(v).dcid
}

/// The evicting step: in a full table the path `v + MAX_PATHS` of a new address replaces the victim `v`.
pub open spec fn conn_evicts(old: SpecConn, new: SpecConn, v: PathId) -> bool {
    let (p0, p1) = (old.paths.paths, new.paths.paths);
    &&& first_free(p0, 0) is None && v + MAX_PATHS <= path_id_max() && conn_next_path(old) == Some((v + MAX_PATHS) as u64)
    &&& paths_replace(p0, p1, v)
    &&& old.rs matches Some(r0) && new.rs matches Some(r1) && rec_path_in(r0, r1, (v + MAX_PATHS) as u64)
    &&& cids_evict(old.cids.peer_cids, new.cids.peer_cids, p0.path(v).dcid, dcid_shared(p0, v))
    &&& new == (SpecConn {
        paths: super::conn_view::SpecPaths { paths: p1, ..old.paths },
        cids: super::conn_view::SpecCids { peer_cids: new.cids.peer_cids, ..old.cids },
        rs: new.rs,
        ..old
    })
}

/// What `Connection::wf` ties between the paths and the recovery (`wf_pn`, `wf_epoch`), on the view: a slot per path and
/// no other, and each slot's epoch within its path's cap.
pub open spec fn slots_tied(ps: Paths, r: SpecRecovery) -> bool {
    &&& forall|s: PathId| #[trigger] slots(ps.ids()).contains(s) <==> r.cc.contains_key(s)
    &&& r.cc.dom().len() == ps.ids().len()
    &&& forall|q: PathId| #[trigger] ps.has(q) ==> r.cc[path_slot(q)].epoch <= epoch_cap(q, ps.state_spec(q) is Validated)
}

/// The step keeps `Connection::wf`'s ties and the recovery's own invariants, and no byte in flight is dropped.
pub proof fn lemma_conn_evicts(old: SpecConn, new: SpecConn, v: PathId)
    requires
        conn_evicts(old, new, v),
        old.paths.paths.wf(),
        slots_tied(old.paths.paths, old.rs->0),
        rec_inv(old.rs->0),
        rec_acct(old.rs->0),
    ensures
        slots_tied(new.paths.paths, new.rs->0),
        rec_inv(new.rs->0),
        rec_acct(new.rs->0),
        new.rs->0.cc.dom() == old.rs->0.cc.dom(),
        forall|s: PathId| #[trigger] old.rs->0.cc.contains_key(s) ==> new.rs->0.cc[s].bytes_in_flight == old.rs->0.cc[s].bytes_in_flight,
{
    let (p0, p1) = (old.paths.paths, new.paths.paths);
    let (r0, r1) = (old.rs->0, new.rs->0);
    let (i0, i1) = (p0.ids(), p1.ids());
    let q = (v + MAX_PATHS) as u64;
    let n = i0.index_of(v);
    p0.lemma_wf();
    lemma_slots(i0);
    assert(i0.contains(v) && i0[n] == v);
    let w = first_evictable(i0, p0)->0;
    assert(q == w + MAX_PATHS && w == v);
    lemma_victim(i0, p0);
    lemma_slot_next(v);
    lemma_replaced(i0, i1, n, q);
    assert(r0.cc.contains_key(path_slot(v)));
    assert(p0.has(v) && r0.cc[path_slot(v)].epoch <= epoch_cap(v, false));
    crate::api::recovery_inv::lemma_pres_validated(r0, r1, path_slot(v));
    assert(r1.cc.dom() =~= r0.cc.dom());
    assert forall|p: PathId| #[trigger] p1.has(p) implies r1.cc[path_slot(p)].epoch <= epoch_cap(p, p1.state_spec(p) is Validated) by {
        if p != q {
            assert(i0.contains(p) && p != v);
            assert(p0.has(p) && p0.has(v));
            assert(path_slot(p) != path_slot(v));
        }
    }
}

/// The next ID of `v`'s slot has that slot, and room for the eviction's reset.
pub proof fn lemma_slot_next(v: PathId)
    requires
        v + MAX_PATHS <= path_id_max(),
    ensures
        path_slot((v + MAX_PATHS) as u64) == path_slot(v),
        epoch_cap((v + MAX_PATHS) as u64, false) == epoch_cap(v, false) + 2,
        epoch_cap(v, false) + 1 < u32::MAX,
{
    assert((v + 4) % 4 == v % 4 && (v + 4) / 4 == v / 4 + 1) by (nonlinear_arith);
}

/// `i1` is `i0` with entry `n` gone and `q`, of the same slot, at the end: the same slots, and no other path.
proof fn lemma_replaced(i0: Seq<PathId>, i1: Seq<PathId>, n: int, q: PathId)
    requires
        0 <= n < i0.len(),
        i0.no_duplicates(),
        path_slot(q) == path_slot(i0[n]),
        i1 == i0.remove(n).push(q),
    ensures
        i1.len() == i0.len(),
        forall|s: PathId| #[trigger] slots(i1).contains(s) <==> slots(i0).contains(s),
        forall|p: PathId| #[trigger] i1.contains(p) ==> p == q || (i0.contains(p) && p != i0[n]),
{
    let l = i0.len() - 1;
    assert forall|j: int| 0 <= j < i1.len() implies #[trigger] i1[j] == if j < n { i0[j] } else if j < l { i0[j + 1] } else { q } by {}
    assert forall|s: PathId| #[trigger] slots(i1).contains(s) <==> slots(i0).contains(s) by {
        if slots(i1).contains(s) {
            let j = choose|j: int| 0 <= j < i1.len() && slots(i1)[j] == s;
            let k = if j < n { j } else if j < l { j + 1 } else { n };
            assert(slots(i0)[k] == s);
        }
        if slots(i0).contains(s) {
            let k = choose|k: int| 0 <= k < i0.len() && slots(i0)[k] == s;
            let j = if k < n { k } else if k > n { k - 1 } else { l };
            assert(slots(i1)[j] == s);
        }
    }
    assert forall|p: PathId| #[trigger] i1.contains(p) implies p == q || (i0.contains(p) && p != i0[n]) by {
        let j = choose|j: int| 0 <= j < i1.len() && i1[j] == p;
        if j < l {
            assert(i0[if j < n { j } else { j + 1 }] == p);
        }
    }
}

/// The victim is evictable.
pub proof fn lemma_victim(ids: Seq<PathId>, ps: Paths)
    ensures
        first_evictable(ids, ps) matches Some(v) ==> ids.contains(v) && evict_ok(ps, v),
    decreases ids.len(),
{
    if ids.len() > 0 && !evict_ok(ps, ids[0]) {
        lemma_victim(ids.drop_first(), ps);
        if let Some(v) = first_evictable(ids.drop_first(), ps) {
            let i = choose|i: int| 0 <= i < ids.drop_first().len() && ids.drop_first()[i] == v;
            assert(ids[i + 1] == v);
        }
    } else if ids.len() > 0 {
        assert(ids.contains(ids[0]));
    }
}

/// `r` with an empty slot for path `q` (`rec_step_add_path`).
pub open spec fn rec_with(r: SpecRecovery, q: PathId) -> SpecRecovery {
    SpecRecovery {
        rtt: r.rtt.insert(q, crate::api::recovery::rtt_init()),
        cc: r.cc.insert(q, crate::api::recovery::cc_init(0)),
        ..r
    }
}

/// The recovery of a full table on slots 0 to 3.
pub open spec fn sat_rec_full() -> SpecRecovery {
    rec_with(rec_with(rec_with(crate::api::recovery::rec_init(0), 1), 2), 3)
}

proof fn lemma_sat_rec_full()
    ensures
        rec_inv(sat_rec_full()),
        rec_acct(sat_rec_full()),
        sat_rec_full().cc.dom() =~= set![0u64, 1u64, 2u64, 3u64],
        sat_rec_full().cc.dom().len() == 4,
        forall|s: PathId| #[trigger] sat_rec_full().cc.contains_key(s) ==> sat_rec_full().cc[s].epoch == 0,
{
    let r0 = crate::api::recovery::rec_init(0);
    let (r1, r2) = (rec_with(r0, 1), rec_with(rec_with(r0, 1), 2));
    crate::api::recovery_inv::lemma_init_acct(0);
    assert(r0.cc.dom() =~= Set::<u64>::empty().insert(0));
    crate::api::recovery_inv::lemma_pres_add_path(r0, r1, 1);
    assert(r1.cc.dom() =~= r0.cc.dom().insert(1));
    crate::api::recovery_inv::lemma_pres_add_path(r1, r2, 2);
    assert(r2.cc.dom() =~= r1.cc.dom().insert(2));
    crate::api::recovery_inv::lemma_pres_add_path(r2, sat_rec_full(), 3);
    assert(sat_rec_full().cc.dom() =~= r2.cc.dom().insert(3));
}

/// `conn_evicts`' satisfiability witness (design §7.3; an exec fn as `sat_ConnApi` is, never called): the full table of
/// paths 0 (active) to 3 gives path 1's slot to path 5, by `Paths`' own ops. Before and after, the paths are `wf`, the
/// recovery keeps its invariants and the two are tied as `Connection::wf` ties them, so a step that contradicts one of
/// these fails here (the step moves nothing else of the connection).
#[cfg(verus_keep_ghost)]
pub fn sat_conn_evicts(Tracked(b): Tracked<&mut Budget>) -> (r: (Ghost<SpecConn>, Ghost<SpecConn>))
    requires
        old(b).n() >= crate::path::c_replace_path(),
    ensures
        conn_evicts(r.0@, r.1@, 1),
        r.0@.paths.paths.wf() && r.1@.paths.paths.wf(),
        slots_tied(r.0@.paths.paths, r.0@.rs->0) && slots_tied(r.1@.paths.paths, r.1@.rs->0),
        rec_inv(r.0@.rs->0) && rec_inv(r.1@.rs->0),
        rec_acct(r.0@.rs->0) && rec_acct(r.1@.rs->0),
{
    let (Ghost(z), Ghost(_zc), _tp, _tp_peer) = crate::api::conn::sat_ConnApi();
    let mut p = Paths::new(0);
    proof {
        assert(p.ids()[0] == 0);
        assert forall|q: PathId| #[trigger] p.has(q) implies q == 0 by {}
        assert(p.next_id(1) == 0 && p.next_id(2) == 0 && p.next_id(3) == 0);
    }
    let i1 = p.insert(1);
    assert(i1);
    assert(p.next_id(2) == 0 && p.next_id(3) == 0);
    let ghost p1 = p;
    let i2 = p.insert(2);
    assert(i2) by {
        assert forall|q: PathId| #[trigger] p1.has(q) implies q == 0 || q == 1 by {}
    }
    assert(p.next_id(3) == 0);
    let ghost p2 = p;
    let i3 = p.insert(3);
    assert(i3) by {
        assert forall|q: PathId| #[trigger] p2.has(q) implies q == 0 || q == 1 || q == 2 by {}
    }
    let ghost p0 = p;
    let ghost r0 = sat_rec_full();
    let ghost c0 = SpecConn { paths: super::conn_view::SpecPaths { paths: p0, ..z.paths }, rs: Some(r0), ..z };
    proof {
        p0.lemma_wf();
        lemma_sat_rec_full();
        assert(p0.ids() =~= seq![0u64, 1u64, 2u64, 3u64]);
        assert(p0.ids()[0] == 0 && p0.ids()[1] == 1 && p0.ids()[2] == 2 && p0.ids()[3] == 3);
        assert(p0.has(0) && p0.has(1) && p0.has(2) && p0.has(3));
        reveal_with_fuel(first_evictable, 3);
        reveal_with_fuel(first_free, 5);
        assert(first_evictable(p0.ids(), p0) == Some(1u64)) by {
            assert(p0.ids().drop_first()[0] == 1);
        }
        assert(slots(p0.ids()) =~= p0.ids());
    }
    p.replace_path(1, Tracked(b));
    let ghost r1 = SpecRecovery {
        rtt: r0.rtt.insert(1, crate::api::recovery::rtt_init()),
        cc: r0.cc.insert(1, crate::api_spec::conn_api::SpecPathCc {
            bytes_in_flight: r0.cc[1].bytes_in_flight,
            ..crate::api::recovery::cc_init(1)
        }),
        ..r0
    };
    let ghost c1 = SpecConn { paths: super::conn_view::SpecPaths { paths: p, ..z.paths }, rs: Some(r1), ..z };
    proof {
        lemma_conn_evicts(c0, c1, 1);
    }
    (Ghost(c0), Ghost(c1))
}

} // verus!

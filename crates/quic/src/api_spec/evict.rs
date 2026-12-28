//! aud-s6, sc-cf-path-evict: the evicting step over the connection's view (interface; spec only). `conn_evicts` is
//! what a full path table does to admit a new address, in one step: which path goes, the new path that takes its slot, and
//! what the recovery, the peer's connection IDs and the amplification counts become. No op ensures it yet: carryover sc-cf-path-evict lists the fills.
//!
//! The rule (RFC 9000 §9.3 leaves it to the server; the three stacks read 2026-12-22):
//! - ngtcp2 (`ngtcp2_dcidtr_bind_dcid`) drops its oldest bound path when the ring is full, and retires its peer CID;
//! - quiche (`make_room_for_new_path`) removes the first path that is unused, and refuses the new one if there is none;
//! - quinn keeps one path and at most one older one; a new address replaces an unvalidated one at once.
//! Ours is ngtcp2's order: the oldest path neither active nor the last one validated goes, one not validated before one
//! that is (`victim`). Only a packet that authenticates evicts, so an off-path attacker cannot. An on-path one, which
//! forwards the client's own packets, can push out a path a client is still validating; the client's next packet from
//! that address takes a slot again, where refusing the new address would shut the client out for good. A client that
//! has moved (a non-probing packet, §9.3) is on the active path, which is never evicted; the last validated one is its
//! fallback (§9.3.2). A full table always has a victim (`lemma_has_victim`).
use vstd::prelude::*;

use super::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use super::p10a::{evict_ok, first_evictable, first_unproved, victim};
use crate::api_spec::conn_api::SpecRecovery;
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use crate::api::recovery::{rec_inv, rec_step_add_path, rec_step_validated};
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use crate::api::recovery_inv::rec_acct;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::cid::{cid_evicted, rpt_room_kept};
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
/// under its next ID; none when there is no victim or its slot has no ID left.
pub open spec fn next_path(ps: Paths) -> Option<PathId> {
    match first_free(ps, 0) {
        Some(s) => Some(s),
        None => match victim(ps) {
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
    &&& new.hist_spec() == crate::path::hist_drop(old.hist_spec(), v)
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

/// An eviction has nothing to retire, or can (`PeerCids::evict_fits`). It cannot when `EVICT_RETIRE_CAP` retirements of
/// evicted paths' CIDs are pending or unacknowledged (the peer's acknowledgments make room again), when the sequence
/// numbers so retired are in too many pieces to remember, or when the CID is the latest the peer gave (the next one it
/// gives makes room).
pub open spec fn cid_room(pc: PeerCids, c: Option<Seq<u8>>, shared: bool) -> bool {
    c matches Some(c) ==> shared || pc.evict_fits(c)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
//# Similarly, an endpoint MUST NOT reuse a connection ID when sending to
//# more than one destination address.
/// The peer CID `c` the victim sent with is retired (a RETIRE_CONNECTION_ID owed for it, §5.1.2), unless another path
/// sends with it (`shared`, the peer's own reuse); every other CID is as it was (`PeerCids::evict_cid`), and so is the
/// peer's own room to retire (`lemma_evicted_room`).
pub open spec fn cids_evict(old: PeerCids, new: PeerCids, c: Option<Seq<u8>>, shared: bool) -> bool {
    &&& cid_room(old, c, shared)
    &&& rpt_room_kept(old, new)
    &&& match c {
        Some(c) if !shared => cid_evicted(old, new, c),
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
        ld: new.ld,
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
    lemma_victim(p0);
    lemma_slot_next(v);
    lemma_replaced(i0, i1, n, q);
    assert(r0.cc.contains_key(path_slot(v)));
    assert(p0.has(v) && r0.cc[path_slot(v)].epoch <= epoch_cap(v, false) + 1);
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
    assert(MAX_PATHS == 16);
    assert((v + 16) % 16 == v % 16 && (v + 16) / 16 == v / 16 + 1) by (nonlinear_arith);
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

/// The first evictable path of `ids` is one of them, and evictable; with none, no entry is.
pub proof fn lemma_first_evictable(ids: Seq<PathId>, ps: Paths)
    ensures
        first_evictable(ids, ps) matches Some(v) ==> ids.contains(v) && evict_ok(ps, v),
        first_evictable(ids, ps) is None ==> forall|i: int| 0 <= i < ids.len() ==> !evict_ok(ps, #[trigger] ids[i]),
    decreases ids.len(),
{
    if ids.len() > 0 && !evict_ok(ps, ids[0]) {
        lemma_first_evictable(ids.drop_first(), ps);
        if let Some(v) = first_evictable(ids.drop_first(), ps) {
            let i = choose|i: int| 0 <= i < ids.drop_first().len() && ids.drop_first()[i] == v;
            assert(ids[i + 1] == v);
        } else {
            assert forall|i: int| 0 <= i < ids.len() implies !evict_ok(ps, #[trigger] ids[i]) by {
                if i > 0 {
                    assert(ids.drop_first()[i - 1] == ids[i]);
                }
            }
        }
    } else if ids.len() > 0 {
        assert(ids.contains(ids[0]));
    }
}

/// The first unvalidated evictable path of `ids` is one of them, and evictable.
pub proof fn lemma_first_unproved(ids: Seq<PathId>, ps: Paths)
    ensures
        first_unproved(ids, ps) matches Some(v) ==> ids.contains(v) && evict_ok(ps, v),
    decreases ids.len(),
{
    if ids.len() > 0 && !(evict_ok(ps, ids[0]) && !(ps.state_spec(ids[0]) is Validated)) {
        lemma_first_unproved(ids.drop_first(), ps);
        if let Some(v) = first_unproved(ids.drop_first(), ps) {
            let i = choose|i: int| 0 <= i < ids.drop_first().len() && ids.drop_first()[i] == v;
            assert(ids[i + 1] == v);
        }
    } else if ids.len() > 0 {
        assert(ids.contains(ids[0]));
    }
}

/// The victim is evictable.
pub proof fn lemma_victim(ps: Paths)
    ensures
        victim(ps) matches Some(v) ==> ps.ids().contains(v) && evict_ok(ps, v),
{
    lemma_first_unproved(ps.ids(), ps);
    lemma_first_evictable(ps.ids(), ps);
}

/// A table of three paths or more has a victim: only the active path and the last one validated are spared.
pub proof fn lemma_has_victim(ps: Paths)
    requires
        ps.wf(),
        ps.ids().len() >= 3,
    ensures
        victim(ps) is Some,
{
    lemma_first_evictable(ps.ids(), ps);
    if first_evictable(ps.ids(), ps) is None {
        let ids = ps.ids();
        ps.lemma_wf();
        assert(!evict_ok(ps, ids[0]));
        assert(!evict_ok(ps, ids[1]));
        assert(!evict_ok(ps, ids[2]));
        assert(ids[0] != ids[1] && ids[0] != ids[2] && ids[1] != ids[2]);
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

/// The recovery of a table on slots 0 to `n`.
pub open spec fn sat_rec(n: nat) -> SpecRecovery
    decreases n,
{
    if n == 0 {
        crate::api::recovery::rec_init(0)
    } else {
        rec_with(sat_rec((n - 1) as nat), n as u64)
    }
}

/// The recovery on slots 0 to `n` keeps its invariants, and a table with the paths 0 to 15 has no free slot among its last `n + 1`: the two
/// facts of a full table, by one induction.
proof fn lemma_sat_rec_full(ps: Paths, n: nat)
    requires
        n < MAX_PATHS,
        forall|q: PathId| q < MAX_PATHS ==> #[trigger] ps.has(q),
    ensures
        first_free(ps, (MAX_PATHS - 1 - n) as u64) is None,
        rec_inv(sat_rec(n)),
        rec_acct(sat_rec(n)),
        forall|s: PathId| #[trigger] sat_rec(n).cc.contains_key(s) <==> s <= n,
        sat_rec(n).cc.dom().finite(),
        sat_rec(n).cc.dom().len() == n + 1,
        forall|s: PathId| #[trigger] sat_rec(n).cc.contains_key(s) ==> sat_rec(n).cc[s].epoch == 0,
    decreases n,
{
    let s = (MAX_PATHS - 1 - n) as u64;
    assert(ps.has(s) && path_slot(s) == s) by {
        vstd::arithmetic::div_mod::lemma_small_mod(s as nat, MAX_PATHS as nat);
    }
    if n == 0 {
        crate::api::recovery_inv::lemma_init_acct(0);
        assert(sat_rec(0).cc.dom() =~= Set::<u64>::empty().insert(0));
        assert(first_free(ps, (s + 1) as u64) is None);
    } else {
        let r = sat_rec((n - 1) as nat);
        lemma_sat_rec_full(ps, (n - 1) as nat);
        crate::api::recovery_inv::lemma_pres_add_path(r, sat_rec(n), n as u64);
        assert(sat_rec(n).cc.dom() =~= r.cc.dom().insert(n as u64));
    }
}

/// A full table: the paths 0 (active) to 15, each as it was added.
#[cfg(verus_keep_ghost)]
fn sat_paths_full() -> (p: Paths)
    ensures
        p.wf(),
        p.ids() == Seq::new(MAX_PATHS as nat, |j: int| j as u64),
        p.active_spec() == 0,
        p.path(0).dcid is None,
        forall|q: PathId| 1 <= q < MAX_PATHS ==> #[trigger] p.path(q) == crate::path::fresh_path(q),
{
    proof {
        assert forall|q: PathId| q < MAX_PATHS implies #[trigger] path_slot(q) == q by {
            vstd::arithmetic::div_mod::lemma_small_mod(q as nat, MAX_PATHS as nat);
        }
    }
    let mut p = Paths::new(0);
    let ghost p00 = p;
    proof {
        assert(p.ids()[0] == 0);
        assert(p.ids() =~= Seq::new(1, |j: int| j as u64));
    }
    let mut i: usize = 1;
    while i < MAX_PATHS
        invariant
            1 <= i <= MAX_PATHS,
            p.wf(),
            p.ids() == Seq::new(i as nat, |j: int| j as u64),
            p.active_spec() == p00.active_spec(),
            p.path(0) == p00.path(0),
            forall|q: PathId| 1 <= q < i ==> #[trigger] p.path(q) == crate::path::fresh_path(q),
            forall|q: PathId| q < MAX_PATHS ==> #[trigger] path_slot(q) == q,
            forall|s: PathId| i <= s < MAX_PATHS ==> #[trigger] p.next_id(s) == 0,
        decreases MAX_PATHS - i,
    {
        proof {
            assert forall|q: PathId| #[trigger] p.has(q) implies q < i by {}
            assert(path_slot(i as u64) == i);
        }
        let ghost ids = p.ids();
        let ok = p.insert(i as u64);
        assert(ok);
        assert(p.ids() =~= Seq::new((i + 1) as nat, |j: int| j as u64));
        i += 1;
    }
    p
}

/// `conn_evicts`' satisfiability witness (design §7.3; an exec fn as `sat_ConnApi` is, never called): the full table of
/// paths 0 (active) to 15 gives path 1's slot to path 17 and retires path 1's CID, by `Paths`' and `PeerCids`' own ops. Before and after, the paths are `wf`, the
/// recovery keeps its invariants and the two are tied as `Connection::wf` ties them, so a step that contradicts one of
/// these fails here (the step moves nothing else of the connection).
#[cfg(verus_keep_ghost)]
pub fn sat_conn_evicts(Tracked(b): Tracked<&mut Budget>) -> (r: (Ghost<SpecConn>, Ghost<SpecConn>))
    requires
        old(b).n() >= crate::cid::c_evict_cid() + crate::path::c_replace_path(),
    ensures
        conn_evicts(r.0@, r.1@, 1),
        r.0@.paths.paths.wf() && r.1@.paths.paths.wf(),
        slots_tied(r.0@.paths.paths, r.0@.rs->0) && slots_tied(r.1@.paths.paths, r.1@.rs->0),
        rec_inv(r.0@.rs->0) && rec_inv(r.1@.rs->0),
        rec_acct(r.0@.rs->0) && rec_acct(r.1@.rs->0),
        // The case with a CID to retire.
        r.0@.cids.peer_cids.wf() && r.1@.cids.peer_cids.wf(),
        r.0@.paths.paths.path(1).dcid is Some && r.1@.cids.peer_cids.entries().len() < r.0@.cids.peer_cids.entries().len(),
{
    let (Ghost(z), Ghost(_zc), _tp, _tp_peer) = crate::api::conn::sat_ConnApi();
    let mut p = sat_paths_full();
    let cid = [1u8; 1];
    let mut pc = crate::cid::sat_peer_cids(&cid);
    assert(p.has(1)) by {
        assert(p.ids()[1] == 1);
    }
    p.set_dcid(1, Some(cid.as_slice()), Ghost(true));
    let ghost p0 = p;
    let ghost pc0 = pc;
    let ghost r0 = sat_rec(15);
    let ghost c0 = SpecConn {
        paths: super::conn_view::SpecPaths { paths: p0, ..z.paths },
        cids: super::conn_view::SpecCids { peer_cids: pc0, ..z.cids },
        rs: Some(r0),
        ..z
    };
    proof {
        p0.lemma_wf();
        assert(p0.ids() =~= Seq::new(16, |j: int| j as u64));
        assert(p0.ids()[0] == 0 && p0.ids()[1] == 1);
        assert forall|q: PathId| q < 16 implies #[trigger] p0.has(q) by {
            assert(p0.ids()[q as int] == q);
        }
        reveal_with_fuel(first_unproved, 3);
        assert forall|q: PathId| q < MAX_PATHS implies #[trigger] path_slot(q) == q by {
            vstd::arithmetic::div_mod::lemma_small_mod(q as nat, MAX_PATHS as nat);
        }
        lemma_sat_rec_full(p0, 15);
        assert(victim(p0) == Some(1u64)) by {
            assert(p0.ids().drop_first()[0] == 1);
        }
        assert(slots(p0.ids()) =~= p0.ids());
        assert forall|s: PathId| #[trigger] slots(p0.ids()).contains(s) <==> r0.cc.contains_key(s) by {
            if s < 16 {
                assert(p0.ids()[s as int] == s);
            }
        }
        assert(slots_tied(p0, r0)) by {
            assert forall|q: PathId| #[trigger] p0.has(q) implies r0.cc[path_slot(q)].epoch <= epoch_cap(q, p0.state_spec(q) is Validated) by {
                assert(q < 16);
                assert(r0.cc.contains_key(q));
            }
        }
        assert(p0.path(1).dcid == Some(cid@));
        assert(!dcid_shared(p0, 1)) by {
            assert forall|q: PathId| #[trigger] p0.has(q) && q != 1 implies p0.path(q).dcid is None by {}
        }
    }
    let ok = pc.evict_cid(cid.as_slice(), Tracked(b));
    proof {
        assert(ok);
        crate::cid::lemma_evicted_room(pc0, pc, cid@);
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
    let ghost c1 = SpecConn {
        paths: super::conn_view::SpecPaths { paths: p, ..z.paths },
        cids: super::conn_view::SpecCids { peer_cids: pc, ..z.cids },
        rs: Some(r1),
        ..z
    };
    proof {
        lemma_conn_evicts(c0, c1, 1);
    }
    (Ghost(c0), Ghost(c1))
}

} // verus!

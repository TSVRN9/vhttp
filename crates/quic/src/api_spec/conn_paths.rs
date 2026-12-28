//! N7 (ruling COORD-R3): the paths a connection holds, over its view. `accept` holds its first path only,
//! `on_datagram` adds at most the path it was given, and every other op keeps them; a datagram goes out only on a path
//! held (RFC 9000 §9: a server sends only on a path it has received on, aud-s6). Paths are never removed (no op
//! abandons one: a failed validation falls back to another path and keeps the failed one, RFC 9000 §8.2.4, §9.3.2).
use vstd::prelude::*;

use super::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use super::evict::path_slot;
#[cfg(verus_keep_ghost)]
use super::path_heard::{tr, tr_grew};
#[cfg(verus_keep_ghost)]
use crate::amp::AmpEv;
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
/// The connection could go on at path `q` of the table `c`: it has a connection ID of the peer's to send there with, and the path was
/// not found too small.
pub open spec fn reaches(c: crate::path::Paths, q: PathId) -> bool {
    c.path(q).dcid is Some && !c.path(q).mtu_failed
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
/// The table `c` after the 1-RTT packet of frames `fs`, received on `path` with the highest number yet: unless it only probed, the
/// connection is on `path` now, or could not go there.
pub open spec fn path_followed(c: crate::path::Paths, path: PathId, fs: Seq<SpecFrame>, zero_len: bool) -> bool {
    frames_probe(fs) || c.active_spec() == path || !reaches(c, path) && (zero_len ==> has_dcid(c, path))
}

/// Path `q` has a connection ID of the peer's to send to (the empty one, if the peer's is empty).
pub open spec fn has_dcid(c: crate::path::Paths, q: PathId) -> bool {
    c.path(q).dcid is Some
}

/// What the clause refuses of a client with a zero-length connection ID: to stay away from a path of full size.
pub proof fn lemma_path_followed_rejects(c: crate::path::Paths, path: PathId, fs: Seq<SpecFrame>)
    requires
        !frames_probe(fs),
        c.active_spec() != path,
        !c.path(path).mtu_failed,
    ensures
        !path_followed(c, path, fs, true),
{
}

/// The history `t` went on to `u`, and a mark (`AmpEv::Small`) is what came since: the check for 1200 bytes was due.
pub open spec fn went_small(t: Seq<AmpEv>, u: Seq<AmpEv>) -> bool {
    exists|i: int| t.len() <= i < u.len() && (#[trigger] u[i]) is Small
}

/// The connection is on the same path from `b` to `a`, and could go to the same ones, but one whose check for 1200 bytes was due and that
/// was marked for it.
pub open spec fn paths_stand(a: crate::path::Paths, b: crate::path::Paths) -> bool {
    &&& a.active_spec() == b.active_spec()
    &&& forall|q: PathId| tr_grew(tr(b, q), #[trigger] tr(a, q))
    &&& forall|q: PathId| #[trigger] reaches(a, q) ==> reaches(b, q)
    &&& forall|q: PathId| #[trigger] reaches(b, q) && !reaches(a, q) ==> went_small(tr(b, q), tr(a, q))
    &&& forall|q: PathId| #[trigger] has_dcid(a, q) == has_dcid(b, q)
}

pub proof fn lemma_stand(b: crate::path::Paths, a: crate::path::Paths, z: crate::path::Paths)
    requires
        paths_stand(a, b),
        paths_stand(b, z),
    ensures
        paths_stand(a, z),
{
    assert forall|q: PathId| tr_grew(tr(z, q), #[trigger] tr(a, q)) by {
        lemma_grew_cat(tr(z, q), tr(b, q), tr(a, q));
    }
    assert forall|q: PathId| #[trigger] reaches(a, q) implies reaches(z, q) by {
        assert(reaches(b, q));
    }
    assert forall|q: PathId| #[trigger] reaches(z, q) && !reaches(a, q) implies went_small(tr(z, q), tr(a, q)) by {
        let (x, y, w) = (tr(z, q), tr(b, q), tr(a, q));
        assert(tr_grew(x, y) && tr_grew(y, w));
        if reaches(b, q) {
            let i = choose|i: int| y.len() <= i < w.len() && (#[trigger] w[i]) is Small;
            assert(w[i] is Small);
        } else {
            let i = choose|i: int| x.len() <= i < y.len() && (#[trigger] y[i]) is Small;
            assert(w[i] == y[i]);
        }
    }
    assert forall|q: PathId| #[trigger] has_dcid(a, q) == has_dcid(z, q) by {
        assert(has_dcid(b, q) == has_dcid(z, q));
    }
}

pub proof fn lemma_grew_cat(x: Seq<AmpEv>, y: Seq<AmpEv>, z: Seq<AmpEv>)
    requires
        tr_grew(x, y),
        tr_grew(y, z),
    ensures
        tr_grew(x, z),
{
    assert forall|i: int| 0 <= i < x.len() implies #[trigger] z[i] == x[i] by {
        assert(y[i] == x[i]);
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
/// The table at `now` after a move from `before`: a challenge to it is owed, or one sent there is out and its time not
/// over (RFC 9000 §8.2.4: `3·pto_us`), and the active path's validation is underway or done. One out is not replaced:
/// its answer would find no data (§8.2.3, docs/rca/2026-12-26-earlier-challenge-forgotten.md).
pub open spec fn paths_asked(c: crate::path::Paths, before: PathId, now: u64, pto_us: u64) -> bool {
    &&& c.has(before) && c.path(before).challenge is Some && !crate::path::expired(c.path(before), now, pto_us)
    &&& !(c.path(c.active_spec()).state is Unvalidated)
}

/// A datagram that moved the connection to another path, and left it open, left both paths asked.
pub open spec fn conn_moved_asked(old: SpecConn, new: SpecConn) -> bool {
    old.lc.lc.phase_spec() is Open && new.lc.lc.phase_spec() is Open && new.paths.paths.active_spec() != old.paths.paths.active_spec()
        ==> paths_asked(new.paths.paths, old.paths.paths.active_spec(), new.v_now_spec(), new.v_pto_spec())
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

/// `m` is `old`'s table as a poll at `now` finds it: while the connection is open, every path is marked whose check for 1200 bytes is due.
pub open spec fn conn_smalls(old: SpecConn, m: crate::path::Paths, now: u64) -> bool {
    &&& m.wf()
    &&& if old.lc.lc.phase_spec() is Open {
        crate::path::paths_marked(old.paths.paths, m, now, old.v_pto_spec())
    } else {
        m == old.paths.paths
    }
}

/// What a poll that sent `r` did to the paths' histories: first the marks (`conn_smalls`), then what the send did (`paths_sent`).
pub open spec fn conn_paths_polled(old: SpecConn, new: SpecConn, r: Option<SpecOutDatagram>) -> bool {
    exists|m: crate::path::Paths| #[trigger] conn_smalls(old, m, new.now) && super::path_heard::paths_sent(m, new.paths.paths, r, new.now)
}

/// Path `q` of an open connection was not marked too small, and its check for 1200 bytes is due at `now`.
pub open spec fn conn_small_due(c: SpecConn, q: PathId, now: u64) -> bool {
    c.lc.lc.phase_spec() is Open && c.paths.paths.has(q) && crate::path::small_due(c.paths.paths.path(q), now, c.v_pto_spec())
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-14.2
//# If a QUIC endpoint determines that the PMTU between any pair of local
//# and remote IP addresses cannot support the smallest allowed maximum
//# datagram size of 1200 bytes, it MUST immediately cease sending QUIC
//# packets, except for those in PMTU probes or those containing
//# CONNECTION_CLOSE frames, on the affected path.
/// A poll determines it before it sends: the paths marked too small after it are those marked before and those whose check was due as it
/// began, and what it sent on one of them is a probe or a close.
pub open spec fn conn_small_polled(old: SpecConn, new: SpecConn, r: Option<SpecOutDatagram>) -> bool {
    &&& forall|q: PathId| #[trigger] old.paths.paths.has(q) ==> new.paths.paths.path(q).mtu_failed == (old.paths.paths.path(q).mtu_failed
        || conn_small_due(old, q, new.now))
    &&& r matches Some(d) ==> new.paths.paths.path(d.path).mtu_failed ==> crate::conn::mtu_failed_frames(d)
}

/// The mark a datagram leaves on a path: its history holds the determination (`AmpEv::Small`), made at the call's time by the PTO that the
/// datagram's packets left. A path that a datagram moved the connection away from is marked so before it is asked anew (`ask_moved`).
pub open spec fn conn_small_heard(old: SpecConn, new: SpecConn) -> bool {
    forall|q: PathId| #[trigger] new.paths.paths.has(q) && new.paths.paths.path(q).mtu_failed && !(old.paths.paths.path(q).mtu_failed)
        ==> small_noted(tr(old.paths.paths, q), tr(new.paths.paths, q), new.now, new.v_pto_spec())
}

/// From the history `t` to `u` a path was found too small at `now`, by the PTO `pto_us`.
pub open spec fn small_noted(t: Seq<AmpEv>, u: Seq<AmpEv>, now: u64, pto_us: u64) -> bool {
    exists|i: int| t.len() <= i < u.len() && #[trigger] u[i] == (AmpEv::Small { now, pto_us })
}

/// The marks the timer leaves: on the paths marked before, and on those whose check for 1200 bytes was due as it was served.
pub open spec fn conn_small_timed(old: SpecConn, new: SpecConn) -> bool {
    forall|q: PathId| #[trigger] new.paths.paths.has(q) && new.paths.paths.path(q).mtu_failed ==> old.paths.paths.path(q).mtu_failed
        || crate::path::small_due(old.paths.paths.path(q), new.now, old.v_pto_spec())
}

/// `conn_small_polled` refuses a poll that sends a STREAM frame where the check was due, and one that leaves the path unmarked.
pub proof fn lemma_small_polled_rejects(old: SpecConn, new: SpecConn, d: SpecOutDatagram, j: int)
    requires
        old.paths.paths.has(d.path),
        conn_small_due(old, d.path, new.now),
        d.packets.len() > 0,
        0 <= j < d.packets[0].frames.len(),
        d.packets[0].frames[j] is Stream,
    ensures
        !conn_small_polled(old, new, Some(d)),
        !new.paths.paths.path(d.path).mtu_failed ==> !conn_small_polled(old, new, None),
{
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
        // no PATH_CHALLENGE waits
        &&& c.paths.paths.path(p).challenge is None
    }
}

/// Witnesses for both arms of `paths_asked`, built by `Paths`' own ops: a challenge owed; one sent whose time is not
/// over. When that time is over the path is not asked, and after the validation failed (§8.2.4) a new one is owed. Never
/// called; compiled only with `verus_keep_ghost`.
#[cfg(verus_keep_ghost)]
pub fn sat_paths_asked() -> (r: (Ghost<crate::path::Paths>, Ghost<crate::path::Paths>, Ghost<crate::path::Paths>, Ghost<crate::path::Paths>))
    ensures
        r.0@.path(0).owed && paths_asked(r.0@, 0, 0, 1000),
        !r.1@.path(0).owed && paths_asked(r.1@, 0, 2999, 1000),
        !paths_asked(r.1@, 0, 3000, 1000),
        !paths_asked(r.2@, 0, 3000, 1000),
        r.3@.path(0).owed && paths_asked(r.3@, 0, 3000, 1000),
{
    let mut paths = crate::path::Paths::new(0);
    proof {
        assert(paths.ids()[0] == 0u64);
    }
    paths.start_challenge(0, [1u8; 8], 0, Ghost(0int));
    let owed = Ghost(paths);
    proof {
        assert(paths.ids()[0] == 0u64);
    }
    let _ = paths.take_challenge(0, true, 0);
    let out = Ghost(paths);
    proof {
        assert(paths.ids()[0] == 0u64);
        assert(paths.has(0) && crate::path::expired(paths.path(0), 3000, 1000));
    }
    let failed = paths.on_timeout(3000, 1000);
    let over = Ghost(paths);
    proof {
        assert(failed is Some);
        assert(failed->0 == 0u64);
        assert(paths.ids()[0] == 0u64);
    }
    paths.start_challenge(0, [2u8; 8], 3000, Ghost(1int));
    (owed, out, over, Ghost(paths))
}

} // verus!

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
use crate::api_spec::conn_api::SpecRecovery;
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

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.1
//# To ensure that the path MTU is large enough, the endpoint
//# MUST perform a second path validation by sending a PATH_CHALLENGE
//# frame in a datagram of at least 1200 bytes.
/// The timer starts at most one challenge, from the first challenge slice of `rand`, and only on a path that its fall back moved the
/// connection to (docs/rca/2026-12-28-probe-owed-on-a-path-come-back-to.md).
pub open spec fn conn_timer_chals(old: SpecConn, new: SpecConn, rand: Seq<u8>) -> bool {
    &&& chals_from(old.paths.paths, new.paths.paths, rand, 0, 1)
    &&& forall|q: PathId| #[trigger] new.paths.paths.chals(q) != old.paths.paths.chals(q) ==> q == new.paths.paths.active_spec() && q
        != old.paths.paths.active_spec()
}

/// The timer keeps the paths held, and starts no challenge but that one.
pub open spec fn conn_paths_timer(old: SpecConn, new: SpecConn, rand: Seq<u8>) -> bool {
    &&& forall|q: PathId| #[trigger] new.paths.paths.has(q) == old.paths.paths.has(q)
    &&& conn_timer_chals(old, new, rand)
}

/// A step that started none is one the timer may take.
pub proof fn lemma_kept_timer(old: SpecConn, new: SpecConn, rand: Seq<u8>)
    requires
        conn_paths_kept(old, new),
    ensures
        conn_paths_timer(old, new, rand),
{
    crate::conn::lemma_chals_kept(old.paths.paths, new.paths.paths, rand, 0);
    crate::conn::lemma_chals_ext(old.paths.paths, new.paths.paths, old.paths.paths, new.paths.paths, rand, 0, 1);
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

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
//# Due to network changes outside
//# the control of its peer, an endpoint might receive packets from a new
//# source address with the same Destination Connection ID field value,
//# in which case it MAY continue to use the current connection ID with
//# the new remote address while still sending from the same local
//# address.
/// No path's DCID is `q`'s to share: on no other path that has one did the peer last use the CID of ours that it last used on `q`.
pub open spec fn none_to_share(c: crate::path::Paths, q: PathId) -> bool {
    forall|r: PathId| #[trigger] c.has(r) && r != q && c.path(q).peer_used is Some && c.path(r).peer_used == c.path(q).peer_used
        ==> c.path(r).dcid is None
}

/// `none_to_share` in use: a path on which the peer used the same CID, and which has a DCID, refutes it.
pub proof fn lemma_none_to_share_rejects(c: crate::path::Paths, q: PathId, r: PathId)
    requires
        c.has(r),
        r != q,
        c.path(q).peer_used is Some,
        c.path(r).peer_used == c.path(q).peer_used,
        c.path(r).dcid is Some,
    ensures
        !none_to_share(c, q),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.5
//# Due to network changes outside
//# the control of its peer, an endpoint might receive packets from a new
//# source address with the same Destination Connection ID field value,
//# in which case it MAY continue to use the current connection ID with
//# the new remote address while still sending from the same local
//# address.
/// Nor on any that the peer's reuse, at any time, joins to `q`: no other path that has a DCID heard an ID of ours that `q` heard.
/// `SpecPath::heard` records them (`Paths::lemma_rebound_heard`).
pub open spec fn none_heard_with(c: crate::path::Paths, q: PathId) -> bool {
    forall|r: PathId| #[trigger] c.has(r) && r != q && c.path(q).heard & c.path(r).heard != 0 ==> c.path(r).dcid is None
}

/// `none_heard_with` in use: a path that heard an ID that `q` heard, whatever either heard since, and has a DCID, refutes it.
pub proof fn lemma_none_heard_with_rejects(c: crate::path::Paths, q: PathId, r: PathId, x: Seq<u8>)
    requires
        c.wf(),
        c.has(q),
        c.has(r),
        r != q,
        c.path(q).peer_dcids.contains(x),
        c.path(r).peer_dcids.contains(x),
        x.len() == 8,
        !c.unrecorded(x),
        c.path(r).dcid is Some,
    ensures
        !none_heard_with(c, q),
{
    c.lemma_rebound_heard(q, r, x);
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
/// connection is on `path` now (`went_there`), or could not go there. That `path` has no connection ID is no excuse where the server took it: each ID
/// that the handshake's path `h` was given and the client has not retired (`ids`) stays with a path that is proven (`home_ids`). And a `path`
/// left without one is left so for want of an ID: each that the client issued once is some path's now (`all_held`).
pub open spec fn path_followed(c: crate::path::Paths, path: PathId, fs: Seq<SpecFrame>, ids: crate::cid::PeerCids, h: PathId) -> bool {
    frames_probe(fs) || went_there(c, path) || {
        &&& !reaches(c, path)
        &&& ids.zero_len_spec() ==> has_dcid(c, path)
        &&& path != c.active_spec() && !has_dcid(c, path) ==> crate::api_spec::p10a::all_held(c, ids.entries(), ids.received_cids())
        &&& super::home_ids::home_ids(c, ids.entries(), ids.received_cids(), h)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.2
//# To protect the connection from failing due to such a spurious
//# migration, an endpoint MUST revert to using the last validated peer
//# address when validation of a new peer address fails.
/// The connection is on path `q`, which its client was just heard on, and would revert to it: not to another that was validated since `q` was,
/// which the client has left (docs/rca/2026-12-28-reverts-to-the-path-left.md).
pub open spec fn went_there(c: crate::path::Paths, q: PathId) -> bool {
    c.active_spec() == q && newest_here(c, q)
}

/// Path `q`, if it is usable, is the newest of the validation history, which `p10a::fallback_target` goes back to.
pub open spec fn newest_here(c: crate::path::Paths, q: PathId) -> bool {
    crate::path::usable(c.path(q)) ==> c.last_validated_spec() == Some(q)
}

/// The client went from `path` to `other`, which was validated, and came back: the connection followed it, but would still revert to `other`.
pub proof fn lemma_reverts_to_the_path_left_rejects(c: crate::path::Paths, path: PathId, other: PathId, fs: Seq<SpecFrame>, ids: crate::cid::PeerCids, h: PathId)
    requires
        !frames_probe(fs),
        c.active_spec() == path,
        reaches(c, path),
        c.path(path).state is Validated,
        other != path,
        c.has(other) && crate::path::usable(c.path(other)),
        c.last_validated_spec() == Some(other),
    ensures
        crate::api_spec::p10a::fallback_target(c.hist_spec(), c) == Some(other),
        !path_followed(c, path, fs, ids, h),
{
    reveal_with_fuel(crate::api_spec::p10a::fallback_target, 1);
}

/// Path `q` has a connection ID of the peer's to send to (the empty one, if the peer's is empty).
pub open spec fn has_dcid(c: crate::path::Paths, q: PathId) -> bool {
    c.path(q).dcid is Some
}

/// What the clause refuses of a client with a zero-length connection ID: to stay away from a path of full size.
pub proof fn lemma_path_followed_rejects(c: crate::path::Paths, path: PathId, fs: Seq<SpecFrame>, ids: crate::cid::PeerCids, h: PathId)
    requires
        !frames_probe(fs),
        c.active_spec() != path,
        !c.path(path).mtu_failed,
        ids.zero_len_spec(),
    ensures
        !path_followed(c, path, fs, ids, h),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.1
//# An endpoint SHOULD ensure that its peer has a sufficient number of
//# available and unused connection IDs.
/// We may issue a connection ID more: the peer's limit and ours leave room for one.
pub open spec fn v_wants_id(v: SpecConn) -> bool {
    &&& v.live.complete
    &&& v.hs.peer_tp matches Some(t) && v.cids.local_cids.active_spec().len() < t.active_connection_id_limit
    &&& v.cids.local_cids.active_spec().len() < crate::cid::ISSUE_CAP_ACTIVE
    &&& v.cids.local_cids.ever_spec().len() < crate::cid::ISSUE_CAP_LIFETIME
}

/// Open and short of an ID only with the redraw armed (at the very end of the clock no wait can be added).
#[verifier::opaque]
pub open spec fn v_armed(v: SpecConn) -> bool {
    v.v_phase_spec() is Open && v_wants_id(v) && v.now < u64::MAX - crate::cid::REDRAW_WAIT ==> v.redraw_at < u64::MAX
}

/// A call that leaves every connection armed that was so before it: an implication of atoms, which a chain of calls
/// composes by itself.
pub open spec fn v_armed_kept(o: SpecConn, n: SpecConn) -> bool {
    v_armed(o) ==> v_armed(n)
}

/// When a redraw due at once is armed, at clock `now`: `u64::MAX` means none armed, so at the clock's last value one before it.
pub open spec fn v_at_once(now: u64) -> u64 {
    if now < u64::MAX {
        now
    } else {
        (u64::MAX - 1) as u64
    }
}

/// Open and short of an ID only with a redraw armed and due now.
#[verifier::opaque]
pub open spec fn v_due(v: SpecConn) -> bool {
    v.v_phase_spec() is Open && v_wants_id(v) ==> v.redraw_at <= v.now && v.redraw_at < u64::MAX
}

/// What every call but `on_timeout` keeps: it issues no connection ID, leaves a connection due that was so before it, and
/// leaves it due where it logged a packet. `on_timeout` claims neither: it draws, and a refused draw waits.
pub open spec fn v_due_kept(o: SpecConn, n: SpecConn) -> bool {
    &&& v_due(o) ==> v_due(n)
    &&& n.rx_log.len() > o.rx_log.len() ==> v_due(n)
    &&& n.cids.issued_g == o.cids.issued_g
}

/// An ID still short after `on_timeout`: where the redraw was due, one of `rand`'s draws was a real repeat
/// (`crate::cid::draw_repeated`), of an ID issued before `o` or of another draw of `rand`; where it was not, the ID was short before.
pub open spec fn v_short_refused(o: SpecConn, v: SpecConn, rand: Seq<u8>) -> bool {
    v_wants_id(v) ==> if o.redraw_at <= v.now || o.redraw_at == u64::MAX {
        crate::cid::draw_repeated(v.cids.local_cids, o.cids.local_cids.ever_spec().len() as int, rand)
    } else {
        v_wants_id(o)
    }
}

/// And of any client: to stay on `b`, which has proved nothing, for want of the ID that `b` was given in place of the handshake's
/// path `h`, where the packet came from.
pub proof fn lemma_path_followed_robbed_rejects(c: crate::path::Paths, h: PathId, fs: Seq<SpecFrame>, ids: crate::cid::PeerCids, b: PathId, i: int)
    requires
        !frames_probe(fs),
        c.active_spec() == b && b != h,
        super::home_ids::by_handshake(c, h),
        0 <= i < ids.entries().len(),
        super::cid_hist::cid_held(c, h, ids.entries()[i].1@),
        super::cid_hist::cid_once(ids.received_cids(), ids.entries()[i].1@),
        c.path(b).dcid == Some(ids.entries()[i].1@),
        !(c.path(b).state is Validated),
        forall|q: PathId| #[trigger] c.has(q) && q != b ==> c.path(q).dcid != Some(ids.entries()[i].1@),
    ensures
        !path_followed(c, h, fs, ids, h),
{
    super::home_ids::lemma_home_ids_rejects(c, ids.entries(), ids.received_cids(), h, b, i);
}

/// What `home_ids` reads of the paths is the same.
#[verifier::opaque]
pub open spec fn homes_stand(a: crate::path::Paths, b: crate::path::Paths) -> bool {
    forall|q: PathId| #![trigger a.path(q)] #![trigger b.path(q)] #![trigger a.has(q)] #![trigger b.has(q)] a.has(q) == b.has(q)
        && a.ever(q) == b.ever(q) && a.path(q).dcid == b.path(q).dcid && a.path(q).dcids == b.path(q).dcids
        && crate::path::proven(a.path(q)) == crate::path::proven(b.path(q))
        && super::home_ids::hs_in(a.amp_trace(q)) == super::home_ids::hs_in(b.amp_trace(q))
}

pub broadcast proof fn lemma_homes_refl(a: crate::path::Paths)
    ensures
        #[trigger] homes_stand(a, a),
{
    reveal(homes_stand);
}

/// `home_ids` follows it.
pub proof fn lemma_homes_stand(a: crate::path::Paths, b: crate::path::Paths, e: Seq<crate::cid::PeerEntry>, rc: super::home_ids::CidRec, h: PathId)
    requires
        homes_stand(a, b),
        super::home_ids::home_ids(b, e, rc, h),
    ensures
        super::home_ids::home_ids(a, e, rc, h),
{
    reveal(homes_stand);
    assert(a.has(h) == b.has(h));
    if super::home_ids::by_handshake(a, h) {
        assert forall|i: int| 0 <= i < e.len() && #[trigger] super::cid_hist::cid_held(a, h, e[i].1@) && super::cid_hist::cid_once(rc, e[i].1@)
            implies super::home_ids::with_proven(a, e[i].1@) by {
            assert(super::cid_hist::cid_held(b, h, e[i].1@));
            assert(super::home_ids::with_proven(b, e[i].1@));
            let r = choose|r: PathId| #[trigger] b.has(r) && crate::path::proven(b.path(r)) && b.path(r).dcid == Some(e[i].1@);
            assert(a.has(r));
        }
    }
}

/// The connection is on the same path, could go to the same ones, and would revert to the same one.
pub open spec fn paths_stand(a: crate::path::Paths, b: crate::path::Paths) -> bool {
    &&& a.active_spec() == b.active_spec()
    &&& forall|q: PathId| #[trigger] reaches(a, q) == reaches(b, q)
    &&& forall|q: PathId| #[trigger] has_dcid(a, q) == has_dcid(b, q)
    &&& homes_stand(a, b)
    &&& forall|q: PathId| #[trigger] newest_here(a, q) == newest_here(b, q)
}

pub proof fn lemma_stand(b: crate::path::Paths, a: crate::path::Paths, z: crate::path::Paths)
    requires
        paths_stand(a, b),
        paths_stand(b, z),
    ensures
        paths_stand(a, z),
{
    assert forall|q: PathId| #[trigger] reaches(a, q) == reaches(z, q) by {
        assert(reaches(b, q) == reaches(z, q));
    }
    assert forall|q: PathId| #[trigger] has_dcid(a, q) == has_dcid(z, q) by {
        assert(has_dcid(b, q) == has_dcid(z, q));
    }
    assert(homes_stand(a, z)) by {
        reveal(homes_stand);
        assert forall|q: PathId| #![trigger a.path(q)] #![trigger z.path(q)] #![trigger a.has(q)] #![trigger z.has(q)] a.has(q) == z.has(q)
            && a.ever(q) == z.ever(q) && a.path(q).dcid == z.path(q).dcid && a.path(q).dcids == z.path(q).dcids
            && crate::path::proven(a.path(q)) == crate::path::proven(z.path(q))
            && super::home_ids::hs_in(a.amp_trace(q)) == super::home_ids::hs_in(z.amp_trace(q)) by {
            assert(b.has(q) == z.has(q));
        }
    }
    assert forall|q: PathId| #[trigger] newest_here(a, q) == newest_here(z, q) by {
        assert(newest_here(b, q) == newest_here(z, q));
    }
}

/// The IDs of the entries `e`.
pub open spec fn id_seq(e: Seq<crate::cid::PeerEntry>) -> Seq<Seq<u8>> {
    e.map_values(|x: crate::cid::PeerEntry| x.1@)
}

/// The client's connection IDs are the same, but for which were used.
pub open spec fn ids_stand(a: crate::cid::PeerCids, b: crate::cid::PeerCids) -> bool {
    &&& a.zero_len_spec() == b.zero_len_spec()
    &&& a.received_cids() == b.received_cids()
    &&& id_seq(a.entries()) == id_seq(b.entries())
}

/// `all_held` follows the paths' IDs and the client's.
proof fn lemma_held_stand(a: crate::path::Paths, b: crate::path::Paths, x: crate::cid::PeerCids, y: crate::cid::PeerCids)
    requires
        homes_stand(a, b),
        ids_stand(x, y),
        crate::api_spec::p10a::all_held(b, y.entries(), y.received_cids()),
    ensures
        crate::api_spec::p10a::all_held(a, x.entries(), x.received_cids()),
{
    reveal(homes_stand);
    let (e, f, rc) = (x.entries(), y.entries(), y.received_cids());
    assert forall|i: int| 0 <= i < e.len() && super::cid_hist::cid_once(x.received_cids(), (#[trigger] e[i]).1@) implies exists|r: PathId| #[trigger] a.has(r)
        && a.path(r).dcid == Some(e[i].1@) by {
        assert(id_seq(e)[i] == e[i].1@ && id_seq(f).len() == f.len() && id_seq(e).len() == e.len());
        assert(id_seq(f)[i] == f[i].1@);
        let r = choose|r: PathId| #[trigger] b.has(r) && b.path(r).dcid == Some(f[i].1@);
        assert(a.has(r));
    }
}

/// `path_followed` lasts through a step that keeps the paths and the IDs.
pub proof fn lemma_followed_stand(a: crate::path::Paths, b: crate::path::Paths, path: PathId, fs: Seq<SpecFrame>, x: crate::cid::PeerCids,
    y: crate::cid::PeerCids, h: PathId)
    requires
        paths_stand(a, b),
        ids_stand(x, y),
        path_followed(b, path, fs, y, h),
    ensures
        path_followed(a, path, fs, x, h),
{
    if super::home_ids::home_ids(b, y.entries(), y.received_cids(), h) {
        lemma_homes_stand(a, b, y.entries(), y.received_cids(), h);
    }
    assert(reaches(a, path) == reaches(b, path) && has_dcid(a, path) == has_dcid(b, path));
    if path != a.active_spec() && !has_dcid(a, path) && path_followed(b, path, fs, y, h) && !(frames_probe(fs) || went_there(b, path)) {
        lemma_held_stand(a, b, x, y);
    }
    let (e, f, rc) = (x.entries(), y.entries(), y.received_cids());
    if super::home_ids::home_ids(a, f, rc, h) {
        assert(super::home_ids::home_ids(a, e, rc, h)) by {
            if super::home_ids::by_handshake(a, h) {
                assert forall|i: int| 0 <= i < e.len() && #[trigger] super::cid_hist::cid_held(a, h, e[i].1@) && super::cid_hist::cid_once(rc, e[i].1@)
                    implies super::home_ids::with_proven(a, e[i].1@) by {
                    assert(id_seq(e)[i] == e[i].1@ && id_seq(f).len() == f.len());
                    assert(id_seq(f)[i] == f[i].1@);
                    assert(super::cid_hist::cid_held(a, h, f[i].1@));
                }
            }
        }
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
/// over (RFC 9000 §8.2.4: its deadline, fixed as it went), and the active path's validation is underway or done. One out is not replaced:
/// its answer would find no data (§8.2.3, docs/rca/2026-12-26-earlier-challenge-forgotten.md).
pub open spec fn paths_asked(c: crate::path::Paths, before: PathId, now: u64) -> bool {
    &&& c.has(before) && c.path(before).challenge is Some && !crate::path::expired(c.path(before), now)
    &&& !(c.path(c.active_spec()).state is Unvalidated)
}

/// A datagram that moved the connection to another path, and left it open, left both paths asked.
pub open spec fn conn_moved_asked(old: SpecConn, new: SpecConn) -> bool {
    old.lc.lc.phase_spec() is Open && new.lc.lc.phase_spec() is Open && new.paths.paths.active_spec() != old.paths.paths.active_spec()
        ==> paths_asked(new.paths.paths, old.paths.paths.active_spec(), new.v_now_spec())
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.1
//# The endpoint MUST use unpredictable data in every PATH_CHALLENGE
//# frame so that it can associate the peer's response with the
//# corresponding PATH_CHALLENGE.
/// Path `q` waits for the second validation and none is underway or given up.
pub open spec fn path_unprobed(p: crate::path::Paths, q: PathId) -> bool {
    p.ever(q) && p.mtu_due(q) && !p.mtu_failed_spec(q)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.1
//# To ensure that the path MTU is large enough, the endpoint
//# MUST perform a second path validation by sending a PATH_CHALLENGE
//# frame in a datagram of at least 1200 bytes.
/// A datagram leaves a path newly without its second validation only when both of the draws its probes may use are spent
/// (the other two are the move's, §9.3.3), each on a challenge started (`conn_chals_drawn`). The probe is then owed with the
/// next packet on the path.
pub open spec fn conn_probes_kept(old: SpecConn, new: SpecConn) -> bool {
    forall|q: PathId| #[trigger] path_unprobed(new.paths.paths, q) && !path_unprobed(old.paths.paths, q) ==> new.paths.chal_used >= 2
}

/// The challenges a step starts are distinct slices of `rand`, its random input.
pub open spec fn conn_chals_drawn(old: SpecConn, new: SpecConn, rand: Seq<u8>) -> bool {
    &&& new.paths.chal_used <= 4
    &&& chals_from(old.paths.paths, new.paths.paths, rand, 0, new.paths.chal_used as int)
    &&& crate::conn::chals_all(old.paths.paths, new.paths.paths, 0, new.paths.chal_used as int)
}

/// So in one pass over a datagram: the first takes the slices from the start, a further one those behind the last pass's
/// (`api_spec::passes`; one `rand` for the whole datagram).
pub open spec fn conn_chals_in(old: SpecConn, new: SpecConn, rand: Seq<u8>, first: bool) -> bool {
    if first {
        conn_chals_drawn(old, new, rand)
    } else {
        &&& new.paths.chal_used <= 4
        &&& chals_from(old.paths.paths, new.paths.paths, rand, old.paths.chal_used as int, new.paths.chal_used as int)
    }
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

/// The PTO a challenge on path `q`, sent now, is waited for three times: the larger of the current path's and `q`'s, by the round trips held
/// now; a path not yet measured has kInitialRtt's (RFC 9000 §8.2.4).
pub open spec fn conn_chal_pto(s: SpecConn, q: PathId) -> u64 {
    let (v, mad) = (s.rs->0, s.v_peer_mad_spec());
    let a = crate::api::recovery::rtt_base(v.rtt[crate::api_spec::evict::path_slot(s.paths.paths.active_spec())], mad, crate::payload::PacketKind::OneRtt);
    let b = crate::api::recovery::rtt_base(v.rtt[crate::api_spec::evict::path_slot(q)], mad, crate::payload::PacketKind::OneRtt);
    if a < b {
        b
    } else {
        a
    }
}

/// What a poll that sent `r` did to the paths' histories (`path_heard::paths_sent`): RFC 9000 §8.1's count, §8.2.2's
/// response to each challenge and §8.2.1's challenge, each as it went out.
pub open spec fn conn_paths_sent(old: SpecConn, new: SpecConn, r: Option<SpecOutDatagram>) -> bool {
    &&& super::path_heard::paths_sent(old.paths.paths, new.paths.paths, r, new.now)
    // Each challenge it sent keeps the wait that its round trips gave as it went.
    &&& (r matches Some(d) ==> super::path_heard::asked_pto(old.paths.paths, new.paths.paths, d.path, conn_chal_pto(old, d.path)))
}

/// What the timer did to the paths' histories: it abandoned validations, each at least three PTOs after its
/// challenge went out (`path_run`'s `Expired`; RFC 9000 §8.2.4), and started at most the one of `conn_timer_chals`.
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
/// Every path's controller but `q`'s is marked application limited.
pub open spec fn others_limited(v: SpecRecovery, q: PathId) -> bool {
    forall|p: PathId| #[trigger] v.cc.contains_key(p) && p != q ==> v.cc[p].app_limited
}

pub open spec fn conn_limited(new: SpecConn, r: Option<SpecOutDatagram>) -> bool {
    r is None && new.lc.lc.phase_spec() is Open ==> new.rs is Some && rec_limited(
        new.rs->0,
        path_slot(new.paths.paths.active_spec()),
    ) && new.ld.now_state().v == new.rs->0 && others_limited(new.rs->0, path_slot(new.paths.paths.active_spec()))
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
        r.0@.path(0).owed && paths_asked(r.0@, 0, 0),
        !r.1@.path(0).owed && paths_asked(r.1@, 0, 2999),
        !paths_asked(r.1@, 0, 3000),
        !paths_asked(r.2@, 0, 3000),
        r.3@.path(0).owed && paths_asked(r.3@, 0, 3000),
{
    let mut paths = crate::path::Paths::new(0);
    // a second path: quic asks a lone one nothing before its handshake validated it (`Paths::may_ask`)
    proof {
        assert(paths.ids() =~= seq![0u64]);
        assert(crate::api_spec::evict::path_slot(0) == 0 && crate::api_spec::evict::path_slot(1) == 1);
        assert(paths.fresh_id(1)) by {
            assert forall|q: u64| #[trigger] paths.has(q) implies crate::api_spec::evict::path_slot(q) != 1 by {
                let i = choose|i: int| 0 <= i < paths.ids().len() && paths.ids()[i] == q;
                assert(q == 0u64);
            }
        }
    }
    let added = paths.insert(1);
    proof {
        assert(added && paths.has(0) && paths.has(1)) by {
            paths.lemma_wf();
            assert(paths.ids()[0] == 0u64 && paths.ids()[1] == 1u64);
        }
        paths.lemma_two_paths(0, 1);
    }
    paths.start_challenge(0, [1u8; 8], 0, Ghost(0int));
    let owed = Ghost(paths);
    proof {
        assert(paths.ids()[0] == 0u64);
    }
    let _ = paths.take_challenge(0, true, 0, 1000);
    let out = Ghost(paths);
    proof {
        assert(paths.ids()[0] == 0u64);
        assert(paths.has(0) && crate::path::expired(paths.path(0), 3000));
    }
    let failed = paths.on_timeout(3000, 1000);
    let over = Ghost(paths);
    proof {
        assert(failed is Some);
        assert(failed->0 == 0u64);
        assert(paths.ids()[0] == 0u64);
    }
    proof {
        paths.lemma_wf();
        assert(paths.ids()[1] == 1u64);
        assert(paths.has(1));
        paths.lemma_two_paths(0, 1);
    }
    paths.start_challenge(0, [2u8; 8], 3000, Ghost(1int));
    (owed, out, over, Ghost(paths))
}

} // verus!

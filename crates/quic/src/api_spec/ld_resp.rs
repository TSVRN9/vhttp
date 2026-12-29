//! What one PATH_RESPONSE makes of the path table and of loss recovery together (RFC 9000 §8.2.3, §9.4), and the frames of a
//! packet one by one with the path table between each two (row mm-rec-paths).
use super::ld_frames::{ld_frame, ld_idle};
use super::ld_heard::did_one;
use super::ld_run::{LdAct, LdRun};
use crate::api::recovery::AckTp;
use crate::frame::SpecFrame;
use crate::payload::PacketKind;
use super::evict::path_slot;
use crate::amp::{lemma_valid_grew, validated_in};
use crate::conn::{paths_idle, paths_took};
use crate::datagram::PathId;
use crate::path::{response_taken, PathState, Paths};
use vstd::prelude::*;

verus! {

/// Path `q` of the table `a` is validated in `b` and was not in `a`.
pub open spec fn newly(a: Paths, b: Paths, q: PathId) -> bool {
    a.has(q) && !(a.state_spec(q) is Validated) && b.state_spec(q) is Validated
}

/// The frame validated `q` and no other path, and recovery started `q`'s slot again, whose epoch can still grow.
pub open spec fn resp_reset(o: LdRun, n: LdRun, a: Paths, b: Paths, q: PathId) -> bool {
    &&& newly(a, b, q)
    &&& forall|q2: PathId| #[trigger] newly(a, b, q2) ==> q2 == q
    &&& did_one(o, n, LdAct::Reset { q: path_slot(q) })
    &&& o.now_state().v.cc.contains_key(path_slot(q))
    &&& o.now_state().v.cc[path_slot(q)].epoch < u32::MAX
}

/// A PATH_RESPONSE with the data `y`: it takes the paths from `a` to `b` and recovery's history from `o` to `n`. It validates what
/// held the challenge (`response_taken`), takes no challenge that was not held (`paths_idle`), and either validates no path and
/// leaves recovery, or does `Reset` for the one it validated.
pub open spec fn resp_step(o: LdRun, n: LdRun, a: Paths, b: Paths, y: Seq<u8>) -> bool {
    &&& response_taken(a, b, y)
    &&& paths_idle(a, b)
    &&& forall|q: PathId| #[trigger] a.has(q) && a.state_spec(q) is Validated ==> b.state_spec(q) is Validated
    &&& {
        ||| n == o && forall|q: PathId| !#[trigger] newly(a, b, q)
        ||| exists|q: PathId| #[trigger] resp_reset(o, n, a, b, q)
    }
}

/// A validated path stays so while each path's history only goes on.
pub proof fn lemma_stays_validated(a: Paths, b: Paths)
    requires
        a.wf(),
        b.wf(),
        super::path_reset::paths_grew(a, b),
        b.ids() == a.ids(),
    ensures
        forall|q: PathId| #[trigger] a.has(q) && a.state_spec(q) is Validated ==> b.state_spec(q) is Validated,
{
    a.lemma_wf();
    b.lemma_wf();
    assert forall|q: PathId| #[trigger] a.has(q) && a.state_spec(q) is Validated implies b.state_spec(q) is Validated by {
        assert(b.has(q));
        assert(a.ever(q) && b.ever(q));
        assert(crate::path::path_ok(a.path(q)) && crate::path::path_ok(b.path(q)));
        let (x, y) = (super::path_heard::tr(a, q), super::path_heard::tr(b, q));
        assert(super::path_heard::tr_grew(x, y));
        assert(validated_in(x));
        lemma_valid_grew(x, y);
    }
}

/// `resp_step` from what the two sides of a PATH_RESPONSE say.
pub proof fn lemma_resp_built(o: LdRun, n: LdRun, a: Paths, b: Paths, y: Seq<u8>, now: u64, rand: Seq<u8>)
    requires
        a.wf(),
        b.wf(),
        b.ids() == a.ids(),
        paths_idle(a, b),
        response_taken(a, b, y),
        exists|d: [u8; 8]| super::path_heard::paths_step(a, b, super::path_heard::PathWhy::Response(d), now, rand),
        forall|q: PathId| #[trigger] newly(a, b, q) ==> did_one(o, n, LdAct::Reset { q: path_slot(q) }) && o.now_state().v.cc.contains_key(path_slot(q))
            && o.now_state().v.cc[path_slot(q)].epoch < u32::MAX,
        (forall|q: PathId| !#[trigger] newly(a, b, q)) ==> n == o,
        forall|q1: PathId, q2: PathId| #[trigger] newly(a, b, q1) && #[trigger] newly(a, b, q2) ==> q1 == q2,
    ensures
        resp_step(o, n, a, b, y),
{
    reveal(super::path_heard::paths_step);
    assert(super::path_reset::paths_grew(a, b));
    lemma_stays_validated(a, b);
    if exists|q: PathId| #[trigger] newly(a, b, q) {
        let q = choose|q: PathId| #[trigger] newly(a, b, q);
        assert(resp_reset(o, n, a, b, q));
    }
}

/// One frame `x.1` of a packet of space `x.0`, taken: what recovery did (`ld_frames::ld_frame`) and what the path table did, the
/// ids kept. A PATH_RESPONSE moves both as `resp_step` says; another frame moves the table as `paths_took` says.
pub open spec fn frame_moved(o: LdRun, n: LdRun, a: Paths, b: Paths, hs: PathId, path: PathId, x: (PacketKind, SpecFrame), now: u64, tp: AckTp) -> bool {
    &&& ld_frame(o, n, x, now, tp)
    &&& b.ids() == a.ids()
    &&& forall|q: PathId| #[trigger] a.has(q) && a.state_spec(q) is Validated ==> b.state_spec(q) is Validated
    &&& match x.1 {
        SpecFrame::PathResponse(y) => resp_step(o, n, a, b, y),
        _ => paths_took(a, b, hs, path, seq![x.1]),
    }
}

/// The frames `fs` of a packet of space `k`, received on `path` and taken one by one, took recovery's history from `o` to `n` and
/// the path table from `a` to `b`, each frame as `frame_moved` says.
#[verifier::opaque]
pub open spec fn frames_moved(o: LdRun, n: LdRun, a: Paths, b: Paths, hs: PathId, path: PathId, k: PacketKind, fs: Seq<SpecFrame>, now: u64, tp: AckTp) -> bool
    decreases fs.len(),
{
    if fs.len() == 0 {
        n == o && b == a
    } else {
        exists|m: LdRun, p: Paths| frames_moved(o, m, a, p, hs, path, k, fs.drop_last(), now, tp) && #[trigger] frame_moved(m, n, p, b, hs, path, (k, fs.last()), now, tp)
    }
}

pub proof fn lemma_moved_nil(o: LdRun, a: Paths, hs: PathId, path: PathId, k: PacketKind, fs: Seq<SpecFrame>, now: u64, tp: AckTp)
    ensures
        frames_moved(o, o, a, a, hs, path, k, fs.take(0), now, tp),
{
    reveal(frames_moved);
}

pub proof fn lemma_moved_push(o: LdRun, m: LdRun, n: LdRun, a: Paths, p: Paths, b: Paths, hs: PathId, path: PathId, k: PacketKind, fs: Seq<SpecFrame>, x: int, now: u64, tp: AckTp)
    requires
        0 <= x < fs.len(),
        frames_moved(o, m, a, p, hs, path, k, fs.take(x), now, tp),
        frame_moved(m, n, p, b, hs, path, (k, fs[x]), now, tp),
    ensures
        frames_moved(o, n, a, b, hs, path, k, fs.take(x + 1), now, tp),
{
    reveal_with_fuel(frames_moved, 1);
    assert(fs.take(x + 1).drop_last() =~= fs.take(x));
    assert(fs.take(x + 1).last() == fs[x]);
}

/// The states a packet's frames passed through: `ts[j]`, recovery's history and the path table before frame `j`.
pub open spec fn moved_chain(ts: Seq<(LdRun, Paths)>, hs: PathId, path: PathId, k: PacketKind, fs: Seq<SpecFrame>, now: u64, tp: AckTp) -> bool {
    &&& ts.len() == fs.len() + 1
    &&& forall|j: int| 0 <= j < fs.len() ==> frame_moved(ts[j].0, (#[trigger] ts[j + 1]).0, ts[j].1, ts[j + 1].1, hs, path, (k, fs[j]), now, tp)
}

/// `frames_moved` passed through such states.
pub proof fn lemma_moved_chain(o: LdRun, n: LdRun, a: Paths, b: Paths, hs: PathId, path: PathId, k: PacketKind, fs: Seq<SpecFrame>, now: u64, tp: AckTp) -> (ts: Seq<(LdRun, Paths)>)
    requires
        frames_moved(o, n, a, b, hs, path, k, fs, now, tp),
    ensures
        moved_chain(ts, hs, path, k, fs, now, tp),
        ts[0] == (o, a),
        ts[fs.len() as int] == (n, b),
    decreases fs.len(),
{
    reveal_with_fuel(frames_moved, 1);
    if fs.len() == 0 {
        seq![(o, a)]
    } else {
        let (m, p) = choose|m: LdRun, p: Paths| frames_moved(o, m, a, p, hs, path, k, fs.drop_last(), now, tp) && #[trigger] frame_moved(m, n, p, b, hs, path, (k, fs.last()), now, tp);
        let r = lemma_moved_chain(o, m, a, p, hs, path, k, fs.drop_last(), now, tp);
        let ts = r.push((n, b));
        assert forall|j: int| 0 <= j < fs.len() implies frame_moved(ts[j].0, (#[trigger] ts[j + 1]).0, ts[j].1, ts[j + 1].1, hs, path, (k, fs[j]), now, tp) by {
            if j < fs.len() - 1 {
                assert(ts[j] == r[j] && ts[j + 1] == r[j + 1] && fs[j] == fs.drop_last()[j]);
            } else {
                assert(ts[j] == r[j] && ts[j + 1] == (n, b) && fs[j] == fs.last());
            }
        }
        ts
    }
}

/// A whole packet processed, its frames and then what its record does: the frames moved recovery and the paths one by one
/// (`frames_moved`), and after them recovery took only steps of no frame and the table only what a packet of no frames may
/// (`paths_took`: no path validated but the handshake's, no challenge answered for that was not).
#[verifier::opaque]
pub open spec fn pkt_moved(o: LdRun, n: LdRun, a: Paths, b: Paths, hs: PathId, path: PathId, k: PacketKind, fs: Seq<SpecFrame>, now: u64, tp: AckTp) -> bool {
    exists|m: LdRun, p: Paths| #[trigger] frames_moved(o, m, a, p, hs, path, k, fs, now, tp) && ld_idle(m, n) && paths_took(p, b, hs, path, Seq::empty()) && b.ids() == p.ids()
}

pub proof fn lemma_pkt_moved(o: LdRun, m: LdRun, n: LdRun, a: Paths, p: Paths, b: Paths, hs: PathId, path: PathId, k: PacketKind, fs: Seq<SpecFrame>, now: u64, tp: AckTp)
    requires
        frames_moved(o, m, a, p, hs, path, k, fs, now, tp),
        ld_idle(m, n),
        paths_took(p, b, hs, path, Seq::empty()),
        b.ids() == p.ids(),
    ensures
        pkt_moved(o, n, a, b, hs, path, k, fs, now, tp),
{
    reveal(pkt_moved);
}

} // verus!

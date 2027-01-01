//! What one PATH_RESPONSE makes of the path table and of loss recovery together (RFC 9000 §8.2.3, §9.4), and the frames of a
//! packet one by one with the path table between each two (row mm-rec-paths).
use super::ld_frames::{ld_frame, ld_frames, ld_idle, of_kind};
use super::ld_heard::did_one;
use super::ld_run::{LdAct, LdRun};
use crate::api::recovery::AckTp;
use crate::frame::SpecFrame;
use crate::payload::PacketKind;
use super::evict::path_slot;
use crate::amp::{lemma_valid_grew, validated_in};
use crate::conn::{paths_idle, paths_took};
use crate::datagram::{PathId, SpecPlain};
use crate::payload::frames_received;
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
    &&& a.wf() ==> b.wf()
    &&& forall|q: PathId| #[trigger] a.has(q) && a.state_spec(q) is Validated ==> b.state_spec(q) is Validated
    &&& crate::path::stays_home(a, b)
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

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3
//# An endpoint only changes the address to which it sends packets in
//# response to the highest-numbered non-probing packet.
/// `stays_home`, but that a packet of `fs` on `path` that did more than probe may have taken the connection there, usable or not.
pub open spec fn homed(a: Paths, b: Paths, path: PathId, k: PacketKind, fs: Seq<SpecFrame>) -> bool {
    b.active_spec() != a.active_spec() || crate::path::usable(a.path(a.active_spec())) ==> crate::path::usable(b.path(b.active_spec()))
        || b.active_spec() == path && k is OneRtt && !super::conn_paths::frames_probe(fs)
}

/// Frames taken move no path but to a usable one.
proof fn lemma_moved_stays(o: LdRun, n: LdRun, a: Paths, b: Paths, hs: PathId, path: PathId, k: PacketKind, fs: Seq<SpecFrame>, now: u64, tp: AckTp)
    requires
        frames_moved(o, n, a, b, hs, path, k, fs, now, tp),
    ensures
        crate::path::stays_home(a, b),
    decreases fs.len(),
{
    reveal_with_fuel(frames_moved, 1);
    if fs.len() > 0 {
        let (m, p) = choose|m: LdRun, p: Paths| frames_moved(o, m, a, p, hs, path, k, fs.drop_last(), now, tp) && #[trigger] frame_moved(m, n, p, b, hs, path, (k, fs.last()), now, tp);
        lemma_moved_stays(o, m, a, p, hs, path, k, fs.drop_last(), now, tp);
    }
}

/// So does a packet processed, but for the one way a packet moves the connection.
pub proof fn lemma_end_homed(o: LdRun, n: LdRun, a: Paths, b: Paths, hs: PathId, path: PathId, p: SpecPlain, now: u64, tp: AckTp)
    requires
        pkt_end(o, n, a, b, hs, path, p, true, now, tp),
    ensures
        homed(a, b, path, p.kind, p.frames),
{
    reveal(pkt_end);
    let (m, q) = choose|m: LdRun, q: Paths| gap(o, m, a, q, hs, path) && #[trigger] pkt_moved(m, n, q, b, hs, path, p.kind, p.frames, now, tp) && taken_facts(b, hs, path, p)
        && taken_left(n, b, path, p);
    reveal(pkt_moved);
    let (m2, q2) = choose|m2: LdRun, q2: Paths| #[trigger] frames_moved(m, m2, q, q2, hs, path, p.kind, p.frames, now, tp) && ld_idle(m2, n) && paths_took(q2, b, hs, path, Seq::empty())
        && b.ids() == q2.ids() && homed(q2, b, path, p.kind, p.frames);
    lemma_moved_stays(m, m2, q, q2, hs, path, p.kind, p.frames, now, tp);
}

/// A whole packet processed, its frames and then what its record does: the frames moved recovery and the paths one by one
/// (`frames_moved`), and after them recovery took only steps of no frame and the table only what a packet of no frames may
/// (`paths_took`: no path validated but the handshake's, no challenge answered for that was not).
#[verifier::opaque]
pub open spec fn pkt_moved(o: LdRun, n: LdRun, a: Paths, b: Paths, hs: PathId, path: PathId, k: PacketKind, fs: Seq<SpecFrame>, now: u64, tp: AckTp) -> bool {
    &&& a.wf() ==> b.wf()
    &&& exists|m: LdRun, p: Paths| #[trigger] frames_moved(o, m, a, p, hs, path, k, fs, now, tp) && ld_idle(m, n) && paths_took(p, b, hs, path, Seq::empty()) && b.ids() == p.ids() && homed(p, b, path, k, fs)
}

pub proof fn lemma_pkt_moved(o: LdRun, m: LdRun, n: LdRun, a: Paths, p: Paths, b: Paths, hs: PathId, path: PathId, k: PacketKind, fs: Seq<SpecFrame>, now: u64, tp: AckTp)
    requires
        frames_moved(o, m, a, p, hs, path, k, fs, now, tp),
        ld_idle(m, n),
        paths_took(p, b, hs, path, Seq::empty()),
        b.ids() == p.ids(),
        a.wf() ==> b.wf(),
        homed(p, b, path, k, fs),
    ensures
        pkt_moved(o, n, a, b, hs, path, k, fs, now, tp),
{
    reveal(pkt_moved);
}

// ---- A datagram, packet by packet ----------------------------------------------------------------------------------------

/// What a datagram does between the packets it processes (its path counted or added, a packet dropped, the validations started
/// after them): recovery takes only steps of no frame, the table what a packet of no frames may (`paths_took`), no path goes,
/// a datagram on a path the table has adds none, and recovery starts a path's estimator only for the one added (`gap_path`).
pub open spec fn gap(o: LdRun, n: LdRun, a: Paths, b: Paths, hs: PathId, path: PathId) -> bool {
    &&& ld_idle(o, n)
    &&& paths_took(a, b, hs, path, Seq::empty())
    &&& forall|q: PathId| #[trigger] a.has(q) ==> b.has(q)
    &&& a.has(path) ==> b.ids() == a.ids()
    &&& a.wf() ==> b.wf()
    &&& gap_path(o, n, a, b, path)
    // RFC 9000 §9.3.2: no move but to a usable path.
    &&& crate::path::stays_home(a, b)
}

/// RFC 9002 A.1, RFC 9000 §9.4: the only estimator the steps from `o` to `n` start is that of the datagram's path, when the
/// table takes that path, and then they do start it.
pub open spec fn gap_path(o: LdRun, n: LdRun, a: Paths, b: Paths, path: PathId) -> bool {
    &&& forall|i: int| o.steps.len() <= i < n.steps.len() && (#[trigger] n.steps[i]).act is Path ==> n.steps[i].act->Path_q == super::evict::path_slot(path)
        && !a.has(path) && b.has(path)
    &&& !a.has(path) && b.has(path) ==> exists|i: int| o.steps.len() <= i < n.steps.len() && (#[trigger] n.steps[i]).act == (LdAct::Path {
        q: super::evict::path_slot(path),
    })
}

/// Keys given up start no path's estimator.
pub proof fn lemma_shed_no_path(o: LdRun, n: LdRun, a: Paths, path: PathId)
    requires
        super::ld_frames::ld_shed(o, n),
    ensures
        gap_path(o, n, a, a, path),
{
    reveal(super::ld_frames::ld_shed);
}

pub proof fn lemma_gap_path_cat(o: LdRun, m: LdRun, n: LdRun, a: Paths, p: Paths, b: Paths, path: PathId)
    requires
        super::ld_frames::ld_idle(o, m),
        super::ld_frames::ld_idle(m, n),
        gap_path(o, m, a, p, path),
        gap_path(m, n, p, b, path),
        a.has(path) ==> p.has(path),
        p.has(path) ==> b.has(path),
    ensures
        gap_path(o, n, a, b, path),
{
    reveal(super::ld_frames::ld_idle);
    assert forall|i: int| o.steps.len() <= i < n.steps.len() && (#[trigger] n.steps[i]).act is Path implies n.steps[i].act->Path_q == super::evict::path_slot(path)
        && !a.has(path) && b.has(path) by {
        if i < m.steps.len() {
            assert(n.steps.take(m.steps.len() as int)[i] == m.steps[i]);
        }
    }
    if !a.has(path) && b.has(path) {
        let z = LdAct::Path { q: super::evict::path_slot(path) };
        if p.has(path) {
            let i = choose|i: int| o.steps.len() <= i < m.steps.len() && (#[trigger] m.steps[i]).act == z;
            assert(n.steps.take(m.steps.len() as int)[i] == m.steps[i]);
            assert(n.steps[i].act == z);
        } else {
            let i = choose|i: int| m.steps.len() <= i < n.steps.len() && (#[trigger] n.steps[i]).act == z;
            assert(n.steps[i].act == z);
        }
    }
}

/// What the gate and the record say of a packet processed: an Initial or Handshake packet came on the handshake's path, its
/// frames are those its space permits (RFC 9000 §12.4), and after a Handshake packet that path is validated (§8.1).
pub open spec fn taken_facts(b: Paths, hs: PathId, path: PathId, p: SpecPlain) -> bool {
    &&& !(p.kind is OneRtt) ==> path == hs
    &&& frames_received(p.frames, p.kind)
    &&& p.kind is Handshake ==> b.state_spec(hs) is Validated
}

/// After a packet `p` processed, the path table has its path, and loss recovery still has its space: nothing gives up an Initial or
/// Handshake space amid that space's own packet (RFC 9001 §4.9).
pub open spec fn taken_left(n: LdRun, b: Paths, path: PathId, p: SpecPlain) -> bool {
    &&& b.has(path)
    &&& !(p.kind is OneRtt) ==> n.now_state().v.space_gen[crate::api::recovery::sp(p.kind)] == 0
}

/// One packet `p` of a datagram, processed (`t`) or dropped: a gap, then what the packet did (`pkt_moved`).
#[verifier::opaque]
pub open spec fn pkt_end(o: LdRun, n: LdRun, a: Paths, b: Paths, hs: PathId, path: PathId, p: SpecPlain, t: bool, now: u64, tp: AckTp) -> bool {
    if t {
        exists|m: LdRun, q: Paths| gap(o, m, a, q, hs, path) && #[trigger] pkt_moved(m, n, q, b, hs, path, p.kind, p.frames, now, tp) && taken_facts(b, hs, path, p) && taken_left(n, b, path, p)
    } else {
        gap(o, n, a, b, hs, path)
    }
}

/// The packets `ps` that `took` marks, one after another.
#[verifier::opaque]
pub open spec fn dgram_chain(o: LdRun, n: LdRun, a: Paths, b: Paths, hs: PathId, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>, now: u64, tp: AckTp) -> bool
    decreases took.len(),
{
    if took.len() == 0 {
        n == o && b == a
    } else {
        exists|m: LdRun, q: Paths| dgram_chain(o, m, a, q, hs, path, ps, took.drop_last(), now, tp) && #[trigger] pkt_end(m, n, q, b, hs, path, ps[took.len() - 1], took.last(), now, tp)
    }
}

/// A datagram `ps` received on `path`, of whose packets `took` marks those processed: they moved recovery and the path table
/// one after another (`dgram_chain`), and a gap ends it.
#[verifier::opaque]
pub open spec fn dgram_moved(o: LdRun, n: LdRun, a: Paths, b: Paths, hs: PathId, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>, now: u64, tp: AckTp) -> bool {
    exists|m: LdRun, q: Paths| #[trigger] dgram_chain(o, m, a, q, hs, path, ps, took, now, tp) && gap(m, n, q, b, hs, path)
}

/// No path owes more responses than are kept: so of a well-formed table.
pub open spec fn bounded(a: Paths) -> bool {
    forall|q: PathId| #[trigger] a.has(q) ==> a.path(q).responses.len() <= crate::path::MAX_RESPONSES
}

pub proof fn lemma_bounded(a: Paths)
    requires
        a.wf(),
    ensures
        bounded(a),
{
    a.lemma_wf();
    assert forall|q: PathId| #[trigger] a.has(q) implies a.path(q).responses.len() <= crate::path::MAX_RESPONSES by {
        assert(crate::path::path_ok(a.path(q)));
    }
}

pub proof fn lemma_gap_refl(o: LdRun, a: Paths, hs: PathId, path: PathId)
    requires
        bounded(a),
    ensures
        gap(o, o, a, a, hs, path),
{
    super::ld_frames::lemma_idle_refl(o);
    crate::conn::lemma_took_idle_at(a, a, hs, path);
}

pub proof fn lemma_gap_cat(o: LdRun, m: LdRun, n: LdRun, a: Paths, p: Paths, b: Paths, hs: PathId, path: PathId)
    requires
        gap(o, m, a, p, hs, path),
        gap(m, n, p, b, hs, path),
    ensures
        gap(o, n, a, b, hs, path),
{
    super::ld_frames::lemma_idle_cat(o, m, n);
    let e = Seq::<SpecFrame>::empty();
    crate::conn::lemma_took_cat(a, p, b, hs, path, e, e);
    assert(e + e =~= e);
    lemma_gap_path_cat(o, m, n, a, p, b, path);
}

/// A gap before a packet is one with the packet's own.
pub proof fn lemma_end_before(o: LdRun, m: LdRun, n: LdRun, a: Paths, q: Paths, b: Paths, hs: PathId, path: PathId, p: SpecPlain, t: bool, now: u64, tp: AckTp)
    requires
        gap(o, m, a, q, hs, path),
        pkt_end(m, n, q, b, hs, path, p, t, now, tp),
    ensures
        pkt_end(o, n, a, b, hs, path, p, t, now, tp),
{
    reveal(pkt_end);
    if t {
        let (x, y) = choose|x: LdRun, y: Paths| gap(m, x, q, y, hs, path) && #[trigger] pkt_moved(x, n, y, b, hs, path, p.kind, p.frames, now, tp) && taken_facts(b, hs, path, p) && taken_left(n, b, path, p);
        lemma_gap_cat(o, m, x, a, q, y, hs, path);
    } else {
        lemma_gap_cat(o, m, n, a, q, b, hs, path);
    }
}

/// A packet processed with no gap before it, or one dropped that is a gap.
pub proof fn lemma_end_of(o: LdRun, n: LdRun, a: Paths, b: Paths, hs: PathId, path: PathId, p: SpecPlain, t: bool, now: u64, tp: AckTp)
    requires
        bounded(a),
        t ==> pkt_moved(o, n, a, b, hs, path, p.kind, p.frames, now, tp) && taken_facts(b, hs, path, p) && taken_left(n, b, path, p),
        !t ==> gap(o, n, a, b, hs, path),
    ensures
        pkt_end(o, n, a, b, hs, path, p, t, now, tp),
{
    reveal(pkt_end);
    if t {
        lemma_gap_refl(o, a, hs, path);
    }
}

/// A packet processed took steps of no frame, then those of its frames.
pub proof fn lemma_end_ld(o: LdRun, n: LdRun, a: Paths, b: Paths, hs: PathId, path: PathId, p: SpecPlain, now: u64, tp: AckTp) -> (m: LdRun)
    requires
        pkt_end(o, n, a, b, hs, path, p, true, now, tp),
    ensures
        ld_idle(o, m),
        ld_frames(m, n, of_kind(p.kind, p.frames), now, tp),
{
    reveal(pkt_end);
    let (m, q) = choose|m: LdRun, q: Paths| gap(o, m, a, q, hs, path) && #[trigger] pkt_moved(m, n, q, b, hs, path, p.kind, p.frames, now, tp) && taken_facts(b, hs, path, p)
        && taken_left(n, b, path, p);
    lemma_pkt_ld(m, n, q, b, hs, path, p.kind, p.frames, now, tp);
    m
}

/// Frames taken add no path and forget none.
proof fn lemma_moved_ids(o: LdRun, n: LdRun, a: Paths, b: Paths, hs: PathId, path: PathId, k: PacketKind, fs: Seq<SpecFrame>, now: u64, tp: AckTp)
    requires
        frames_moved(o, n, a, b, hs, path, k, fs, now, tp),
    ensures
        b.ids() == a.ids(),
    decreases fs.len(),
{
    reveal_with_fuel(frames_moved, 1);
    if fs.len() > 0 {
        let (m, p) = choose|m: LdRun, p: Paths| frames_moved(o, m, a, p, hs, path, k, fs.drop_last(), now, tp) && #[trigger] frame_moved(m, n, p, b, hs, path, (k, fs.last()), now, tp);
        lemma_moved_ids(o, m, a, p, hs, path, k, fs.drop_last(), now, tp);
    }
}

/// The state at which a packet processed begins: its gap ends there, and its frames' steps go on from it.
pub proof fn lemma_end_split(o: LdRun, n: LdRun, a: Paths, b: Paths, hs: PathId, path: PathId, p: SpecPlain, now: u64, tp: AckTp) -> (r: (LdRun, Paths))
    requires
        pkt_end(o, n, a, b, hs, path, p, true, now, tp),
    ensures
        gap(o, r.0, a, r.1, hs, path),
        pkt_end(r.0, n, r.1, b, hs, path, p, true, now, tp),
        ld_frames(r.0, n, of_kind(p.kind, p.frames), now, tp),
        r.1.ids() == b.ids(),
{
    reveal(pkt_end);
    let (m, q) = choose|m: LdRun, q: Paths| gap(o, m, a, q, hs, path) && #[trigger] pkt_moved(m, n, q, b, hs, path, p.kind, p.frames, now, tp) && taken_facts(b, hs, path, p)
        && taken_left(n, b, path, p);
    lemma_pkt_ld(m, n, q, b, hs, path, p.kind, p.frames, now, tp);
    assert(bounded(q)) by {
        reveal(crate::conn::paths_took);
        assert forall|x: PathId| #[trigger] q.has(x) implies q.path(x).responses.len() <= crate::path::MAX_RESPONSES by {
            assert(crate::conn::path_took(crate::conn::known_path(a, x), q.path(x), Seq::empty(), Seq::empty(), x == hs)) by {
                assert(crate::conn::challenges_in(Seq::<SpecFrame>::empty()) =~= Seq::<Seq<u8>>::empty());
            }
            assert(crate::conn::data_views(q.path(x).responses).len() == q.path(x).responses.len());
        }
    }
    assert(b.ids() == q.ids()) by {
        reveal(pkt_moved);
        let (y, z) = choose|y: LdRun, z: Paths| #[trigger] frames_moved(m, y, q, z, hs, path, p.kind, p.frames, now, tp) && ld_idle(y, n) && paths_took(z, b, hs, path, Seq::empty())
            && b.ids() == z.ids() && homed(z, b, path, p.kind, p.frames);
        lemma_moved_ids(m, y, q, z, hs, path, p.kind, p.frames, now, tp);
    }
    lemma_end_of(m, n, q, b, hs, path, p, true, now, tp);
    (m, q)
}

/// No packet of a datagram forgets a path, processed or dropped.
pub proof fn lemma_end_has(o: LdRun, n: LdRun, a: Paths, b: Paths, hs: PathId, path: PathId, p: SpecPlain, t: bool, now: u64, tp: AckTp, x: PathId)
    requires
        pkt_end(o, n, a, b, hs, path, p, t, now, tp),
        a.has(x),
    ensures
        b.has(x),
{
    reveal(pkt_end);
    if t {
        let (m, q) = choose|m: LdRun, q: Paths| gap(o, m, a, q, hs, path) && #[trigger] pkt_moved(m, n, q, b, hs, path, p.kind, p.frames, now, tp) && taken_facts(b, hs, path, p)
            && taken_left(n, b, path, p);
        reveal(pkt_moved);
        let (m2, q2) = choose|m2: LdRun, q2: Paths| #[trigger] frames_moved(m, m2, q, q2, hs, path, p.kind, p.frames, now, tp) && ld_idle(m2, n) && paths_took(q2, b, hs, path, Seq::empty())
            && b.ids() == q2.ids() && homed(q2, b, path, p.kind, p.frames);
        lemma_moved_ids(m, m2, q, q2, hs, path, p.kind, p.frames, now, tp);
        assert(q.has(x));
    }
}

/// The packets of one pass over a datagram, then those of the next.
pub proof fn lemma_dgram_cat(o: LdRun, m: LdRun, n: LdRun, a: Paths, p: Paths, b: Paths, hs: PathId, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>,
    more: Seq<SpecPlain>, took2: Seq<bool>, now: u64, tp: AckTp)
    requires
        took.len() == ps.len(),
        took2.len() <= more.len(),
        dgram_moved(o, m, a, p, hs, path, ps, took, now, tp),
        dgram_moved(m, n, p, b, hs, path, more, took2, now, tp),
    ensures
        dgram_moved(o, n, a, b, hs, path, ps + more, took + took2, now, tp),
{
    reveal(dgram_moved);
    let (x, q) = choose|x: LdRun, q: Paths| #[trigger] dgram_chain(o, x, a, q, hs, path, ps, took, now, tp) && gap(x, m, q, p, hs, path);
    lemma_dgram_before(x, m, n, q, p, b, hs, path, more, took2, now, tp);
    let (y, r) = choose|y: LdRun, r: Paths| #[trigger] dgram_chain(x, y, q, r, hs, path, more, took2, now, tp) && gap(y, n, r, b, hs, path);
    lemma_chain_cat(o, x, y, a, q, r, hs, path, ps, took, more, took2, now, tp);
}

proof fn lemma_chain_cat(o: LdRun, m: LdRun, n: LdRun, a: Paths, p: Paths, b: Paths, hs: PathId, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>,
    more: Seq<SpecPlain>, took2: Seq<bool>, now: u64, tp: AckTp)
    requires
        took.len() == ps.len(),
        took2.len() <= more.len(),
        dgram_chain(o, m, a, p, hs, path, ps, took, now, tp),
        dgram_chain(m, n, p, b, hs, path, more, took2, now, tp),
    ensures
        dgram_chain(o, n, a, b, hs, path, ps + more, took + took2, now, tp),
    decreases took2.len(),
{
    if took2.len() == 0 {
        reveal(dgram_chain);
        assert(took + took2 =~= took);
        lemma_chain_longer(o, m, a, p, hs, path, ps, took, more, now, tp);
    } else {
        reveal_with_fuel(dgram_chain, 1);
        let (x, q) = choose|x: LdRun, q: Paths| dgram_chain(m, x, p, q, hs, path, more, took2.drop_last(), now, tp) && #[trigger] pkt_end(x, n, q, b, hs, path, more[took2.len() - 1], took2.last(), now, tp);
        lemma_chain_cat(o, m, x, a, p, q, hs, path, ps, took, more, took2.drop_last(), now, tp);
        let w = took + took2;
        assert(w.drop_last() =~= took + took2.drop_last());
        assert((ps + more)[w.len() - 1] == more[took2.len() - 1]);
        assert(w.last() == took2.last());
        assert(pkt_end(x, n, q, b, hs, path, (ps + more)[w.len() - 1], w.last(), now, tp));
    }
}

proof fn lemma_chain_longer(o: LdRun, n: LdRun, a: Paths, b: Paths, hs: PathId, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>, more: Seq<SpecPlain>,
    now: u64, tp: AckTp)
    requires
        took.len() <= ps.len(),
        dgram_chain(o, n, a, b, hs, path, ps, took, now, tp),
    ensures
        dgram_chain(o, n, a, b, hs, path, ps + more, took, now, tp),
    decreases took.len(),
{
    reveal_with_fuel(dgram_chain, 1);
    if took.len() > 0 {
        let (m, q) = choose|m: LdRun, q: Paths| dgram_chain(o, m, a, q, hs, path, ps, took.drop_last(), now, tp) && #[trigger] pkt_end(m, n, q, b, hs, path, ps[took.len() - 1], took.last(), now, tp);
        lemma_chain_longer(o, m, a, q, hs, path, ps, took.drop_last(), more, now, tp);
        assert((ps + more)[took.len() - 1] == ps[took.len() - 1]);
        assert(pkt_end(m, n, q, b, hs, path, (ps + more)[took.len() - 1], took.last(), now, tp));
    }
}

/// A datagram of one packet, processed, with nothing before it.
pub proof fn lemma_dgram_one(o: LdRun, n: LdRun, a: Paths, b: Paths, hs: PathId, path: PathId, p: SpecPlain, now: u64, tp: AckTp)
    requires
        bounded(a),
        bounded(b),
        pkt_end(o, n, a, b, hs, path, p, true, now, tp),
    ensures
        dgram_moved(o, n, a, b, hs, path, seq![p], seq![true], now, tp),
{
    let e = Seq::<bool>::empty();
    lemma_gap_refl(o, a, hs, path);
    lemma_dgram_quiet(o, o, a, a, hs, path, seq![p], e, now, tp);
    lemma_dgram_step(o, o, n, a, a, b, hs, path, seq![p], e, true, now, tp);
    assert(e.push(true) =~= seq![true]);
}

/// A datagram of which nothing is processed: a gap.
pub proof fn lemma_dgram_quiet(o: LdRun, n: LdRun, a: Paths, b: Paths, hs: PathId, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>, now: u64, tp: AckTp)
    requires
        took.len() == 0,
        gap(o, n, a, b, hs, path),
    ensures
        dgram_moved(o, n, a, b, hs, path, ps, took, now, tp),
{
    reveal(dgram_moved);
    reveal(dgram_chain);
    assert(dgram_chain(o, o, a, a, hs, path, ps, took, now, tp));
}

/// The next packet.
pub proof fn lemma_dgram_step(o: LdRun, m: LdRun, n: LdRun, a: Paths, p: Paths, b: Paths, hs: PathId, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>, t: bool, now: u64, tp: AckTp)
    requires
        bounded(b),
        took.len() < ps.len(),
        dgram_moved(o, m, a, p, hs, path, ps, took, now, tp),
        pkt_end(m, n, p, b, hs, path, ps[took.len() as int], t, now, tp),
    ensures
        dgram_moved(o, n, a, b, hs, path, ps, took.push(t), now, tp),
{
    reveal(dgram_moved);
    let (x, q) = choose|x: LdRun, q: Paths| #[trigger] dgram_chain(o, x, a, q, hs, path, ps, took, now, tp) && gap(x, m, q, p, hs, path);
    lemma_end_before(x, m, n, q, p, b, hs, path, ps[took.len() as int], t, now, tp);
    let w = took.push(t);
    assert(w.drop_last() =~= took);
    assert(dgram_chain(o, n, a, b, hs, path, ps, w, now, tp)) by {
        reveal_with_fuel(dgram_chain, 1);
        assert(pkt_end(x, n, q, b, hs, path, ps[w.len() - 1], w.last(), now, tp));
    }
    lemma_gap_refl(n, b, hs, path);
}

/// A gap after them.
pub proof fn lemma_dgram_after(o: LdRun, m: LdRun, n: LdRun, a: Paths, p: Paths, b: Paths, hs: PathId, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>, now: u64, tp: AckTp)
    requires
        dgram_moved(o, m, a, p, hs, path, ps, took, now, tp),
        gap(m, n, p, b, hs, path),
    ensures
        dgram_moved(o, n, a, b, hs, path, ps, took, now, tp),
{
    reveal(dgram_moved);
    let (x, q) = choose|x: LdRun, q: Paths| #[trigger] dgram_chain(o, x, a, q, hs, path, ps, took, now, tp) && gap(x, m, q, p, hs, path);
    lemma_gap_cat(x, m, n, q, p, b, hs, path);
}

/// A gap before them.
pub proof fn lemma_dgram_before(o: LdRun, m: LdRun, n: LdRun, a: Paths, p: Paths, b: Paths, hs: PathId, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>, now: u64, tp: AckTp)
    requires
        gap(o, m, a, p, hs, path),
        dgram_moved(m, n, p, b, hs, path, ps, took, now, tp),
    ensures
        dgram_moved(o, n, a, b, hs, path, ps, took, now, tp),
{
    reveal(dgram_moved);
    let (x, q) = choose|x: LdRun, q: Paths| #[trigger] dgram_chain(m, x, p, q, hs, path, ps, took, now, tp) && gap(x, n, q, b, hs, path);
    if took.len() == 0 {
        reveal(dgram_chain);
        assert(x == m && q == p);
        lemma_gap_cat(o, m, n, a, p, b, hs, path);
        lemma_dgram_quiet(o, n, a, b, hs, path, ps, took, now, tp);
    } else {
        lemma_chain_before(o, m, x, a, p, q, hs, path, ps, took, now, tp);
    }
}

proof fn lemma_chain_before(o: LdRun, m: LdRun, n: LdRun, a: Paths, p: Paths, b: Paths, hs: PathId, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>, now: u64, tp: AckTp)
    requires
        took.len() > 0,
        gap(o, m, a, p, hs, path),
        dgram_chain(m, n, p, b, hs, path, ps, took, now, tp),
    ensures
        dgram_chain(o, n, a, b, hs, path, ps, took, now, tp),
    decreases took.len(),
{
    reveal_with_fuel(dgram_chain, 2);
    let (x, q) = choose|x: LdRun, q: Paths| dgram_chain(m, x, p, q, hs, path, ps, took.drop_last(), now, tp) && #[trigger] pkt_end(x, n, q, b, hs, path, ps[took.len() - 1], took.last(), now, tp);
    if took.len() == 1 {
        assert(x == m && q == p);
        lemma_end_before(o, m, n, a, p, b, hs, path, ps[0], took.last(), now, tp);
        assert(dgram_chain(o, o, a, a, hs, path, ps, took.drop_last(), now, tp));
        assert(pkt_end(o, n, a, b, hs, path, ps[took.len() - 1], took.last(), now, tp));
    } else {
        lemma_chain_before(o, m, x, a, p, q, hs, path, ps, took.drop_last(), now, tp);
        assert(pkt_end(x, n, q, b, hs, path, ps[took.len() - 1], took.last(), now, tp));
    }
}

/// A frame that is no PATH_RESPONSE and that both leave alone.
pub proof fn lemma_moved_still(o: LdRun, a: Paths, hs: PathId, path: PathId, k: PacketKind, f: SpecFrame, now: u64, tp: AckTp)
    requires
        !(f is PathResponse),
        ld_frame(o, o, (k, f), now, tp),
        paths_took(a, a, hs, path, seq![f]),
    ensures
        frames_moved(o, o, a, a, hs, path, k, seq![f], now, tp),
{
    let fs = seq![f];
    lemma_moved_nil(o, a, hs, path, k, fs, now, tp);
    assert(frame_moved(o, o, a, a, hs, path, (k, fs[0]), now, tp));
    lemma_moved_push(o, o, o, a, a, a, hs, path, k, fs, 0, now, tp);
    assert(fs.take(1) =~= fs);
}

/// `frames_moved` is `ld_frames` of its frames.
pub proof fn lemma_moved_ld(o: LdRun, n: LdRun, a: Paths, b: Paths, hs: PathId, path: PathId, k: PacketKind, fs: Seq<SpecFrame>, now: u64, tp: AckTp)
    requires
        frames_moved(o, n, a, b, hs, path, k, fs, now, tp),
    ensures
        ld_frames(o, n, of_kind(k, fs), now, tp),
    decreases fs.len(),
{
    reveal_with_fuel(frames_moved, 1);
    if fs.len() == 0 {
        super::ld_frames::lemma_idle_refl(o);
        assert(of_kind(k, fs) =~= Seq::<(PacketKind, SpecFrame)>::empty());
        super::ld_frames::lemma_frames_nil(o, n, of_kind(k, fs), now, tp);
    } else {
        let (m, p) = choose|m: LdRun, p: Paths| frames_moved(o, m, a, p, hs, path, k, fs.drop_last(), now, tp) && #[trigger] frame_moved(m, n, p, b, hs, path, (k, fs.last()), now, tp);
        lemma_moved_ld(o, m, a, p, hs, path, k, fs.drop_last(), now, tp);
        super::ld_frames::lemma_frames_one(m, n, (k, fs.last()), now, tp);
        super::ld_frames::lemma_frames_cat(o, m, n, of_kind(k, fs.drop_last()), seq![(k, fs.last())], now, tp);
        assert(of_kind(k, fs.drop_last()) + seq![(k, fs.last())] =~= of_kind(k, fs));
    }
}

/// ... and so of a whole packet.
pub proof fn lemma_pkt_ld(o: LdRun, n: LdRun, a: Paths, b: Paths, hs: PathId, path: PathId, k: PacketKind, fs: Seq<SpecFrame>, now: u64, tp: AckTp)
    requires
        pkt_moved(o, n, a, b, hs, path, k, fs, now, tp),
    ensures
        ld_frames(o, n, of_kind(k, fs), now, tp),
{
    reveal(pkt_moved);
    let (m, p) = choose|m: LdRun, p: Paths| #[trigger] frames_moved(o, m, a, p, hs, path, k, fs, now, tp) && ld_idle(m, n) && paths_took(p, b, hs, path, Seq::empty()) && b.ids() == p.ids();
    lemma_moved_ld(o, m, a, p, hs, path, k, fs, now, tp);
    let e = Seq::<(PacketKind, SpecFrame)>::empty();
    super::ld_frames::lemma_frames_nil(m, n, e, now, tp);
    super::ld_frames::lemma_frames_cat(o, m, n, of_kind(k, fs), e, now, tp);
    assert(of_kind(k, fs) + e =~= of_kind(k, fs));
}

} // verus!

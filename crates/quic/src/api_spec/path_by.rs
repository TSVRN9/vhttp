//! RFC 9000 §8.1, §8.2.3: the packets that validated a path. `paths_by`: each validation a step adds to a path's history is
//! a processed packet's. A Handshake packet's is on the path given; a PATH_RESPONSE's may be on any (§8.2.2).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::path_heard::{path_ev_ok, paths_heard, paths_step, tr, tr_grew, tr_same, why_ok, PathWhy};
#[cfg(verus_keep_ghost)]
use crate::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use crate::conn::{rx_frame, RxCx, RxRecEv};
#[cfg(verus_keep_ghost)]
use crate::datagram::{PathId, SpecPlain};
#[cfg(verus_keep_ghost)]
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::path::Paths;
#[cfg(verus_keep_ghost)]
use crate::payload::PacketKind;

verus! {

/// The packets of `ps` that `took` marks.
pub open spec fn taken_set(ps: Seq<SpecPlain>, took: Seq<bool>) -> ISet<SpecPlain> {
    ISet::new(|p: SpecPlain| exists|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i] == p)
}

/// One packet, if it was processed (`t`).
pub open spec fn one_if(p: SpecPlain, t: bool) -> ISet<SpecPlain> {
    ISet::new(|x: SpecPlain| t && x == p)
}

/// If event `e` of path `q` validates it, a packet of `src` did: a Handshake packet the handshake's path `hs`, or the
/// PATH_RESPONSE that answered. A PATH_CHALLENGE that arrived is a frame of one, and an ID of ours that was used is one's.
pub open spec fn ev_by(e: AmpEv, q: PathId, hs: PathId, src: ISet<SpecPlain>) -> bool {
    match e {
        AmpEv::Validated => q == hs && exists|p: SpecPlain| #[trigger] src.contains(p) && p.kind is Handshake,
        AmpEv::Answered(x) => exists|p: SpecPlain| #[trigger] src.contains(p) && p.frames.contains(SpecFrame::PathResponse(x@)),
        AmpEv::Challenged(x) => exists|p: SpecPlain| #[trigger] src.contains(p) && p.frames.contains(SpecFrame::PathChallenge(x@)),
        AmpEv::Used(x) => exists|p: SpecPlain| #[trigger] src.contains(p) && p.dcid == x,
        _ => true,
    }
}

/// From `a` to `b` the paths' histories only grew, each validation is by a packet of `src`, and a path that is new began with a datagram
/// received on it.
#[verifier::opaque]
pub open spec fn paths_by(a: Paths, b: Paths, hs: PathId, src: ISet<SpecPlain>) -> bool {
    &&& forall|q: PathId| tr_grew(tr(a, q), #[trigger] tr(b, q))
    &&& forall|q: PathId, n: int| tr(a, q).len() <= n < tr(b, q).len() ==> ev_by(#[trigger] tr(b, q)[n], q, hs, src)
    &&& forall|q: PathId| #[trigger] b.ever(q) && !a.ever(q) ==> tr(b, q).len() > 0 && tr(b, q)[0] is Recv
}

/// From `a` to `b`, by a datagram on `path`: the connection holds `path` if it did and if a packet was processed (`t`). It is new only if
/// one was, and is then held. So the packets processed came on paths held, no path is taken and given up unseen, and a datagram of which
/// none was processed takes none (RFC 9000 §9).
pub open spec fn path_held(a: Paths, b: Paths, path: PathId, t: bool) -> bool {
    &&& a.has(path) ==> b.has(path)
    &&& t ==> b.has(path)
    &&& b.ever(path) ==> a.ever(path) || t
}

pub proof fn lemma_held_step(a: Paths, b: Paths, path: PathId, w: PathWhy, now: u64, rand: Seq<u8>)
    requires
        paths_step(a, b, w, now, rand),
        a.has(path) ==> b.has(path),
    ensures
        path_held(a, b, path, false),
{
    reveal(paths_step);
}

pub proof fn lemma_by_same(a: Paths, b: Paths, hs: PathId, src: ISet<SpecPlain>)
    requires
        tr_same(a, b),
    ensures
        paths_by(a, b, hs, src),
{
    reveal(paths_by);
    reveal(tr_same);
}

pub proof fn lemma_by_self(a: Paths, hs: PathId, src: ISet<SpecPlain>)
    ensures
        paths_by(a, a, hs, src),
{
    super::path_heard::lemma_tr_refl(a);
    lemma_by_same(a, a, hs, src);
}

/// Event `e` more on `id`, or a path that begins with it.
pub proof fn lemma_by_one(a: Paths, b: Paths, id: PathId, e: AmpEv, hs: PathId, src: ISet<SpecPlain>)
    requires
        tr(b, id) == tr(a, id).push(e),
        forall|q: PathId| q != id ==> #[trigger] b.ever(q) == a.ever(q),
        forall|q: PathId| q != id && b.ever(q) ==> #[trigger] b.path(q) == a.path(q),
        ev_by(e, id, hs, src),
        a.ever(id) || e is Recv,
    ensures
        paths_by(a, b, hs, src),
{
    reveal(paths_by);
    assert forall|q: PathId| q != id implies #[trigger] tr(b, q) == tr(a, q) by {
        assert(b.ever(q) == a.ever(q));
    }
}

pub proof fn lemma_by_cat(a: Paths, b: Paths, c: Paths, hs: PathId, s1: ISet<SpecPlain>, s2: ISet<SpecPlain>, src: ISet<SpecPlain>)
    requires
        paths_by(a, b, hs, s1),
        paths_by(b, c, hs, s2),
        forall|p: SpecPlain| #[trigger] s1.contains(p) ==> src.contains(p),
        forall|p: SpecPlain| #[trigger] s2.contains(p) ==> src.contains(p),
    ensures
        paths_by(a, c, hs, src),
{
    reveal(paths_by);
    assert forall|q: PathId| tr_grew(tr(a, q), #[trigger] tr(c, q)) by {
        assert(tr_grew(tr(a, q), tr(b, q)));
        assert(tr_grew(tr(b, q), tr(c, q)));
        assert forall|i: int| 0 <= i < tr(a, q).len() implies #[trigger] tr(c, q)[i] == tr(a, q)[i] by {
            assert(tr(b, q)[i] == tr(a, q)[i]);
        }
    }
    assert forall|q: PathId, n: int| tr(a, q).len() <= n < tr(c, q).len() implies ev_by(#[trigger] tr(c, q)[n], q, hs, src) by {
        assert(tr_grew(tr(b, q), tr(c, q)));
        let e = tr(c, q)[n];
        if n < tr(b, q).len() {
            assert(e == tr(b, q)[n]);
            assert(ev_by(tr(b, q)[n], q, hs, s1));
        } else {
            assert(ev_by(e, q, hs, s2));
        }
    }
    assert forall|q: PathId| #[trigger] c.ever(q) && !a.ever(q) implies tr(c, q).len() > 0 && tr(c, q)[0] is Recv by {
        if b.ever(q) {
            assert(tr_grew(tr(b, q), tr(c, q)));
            assert(tr(c, q)[0] == tr(b, q)[0]);
        }
    }
}

/// A packet of `src` under the ID `x` came on `path`, and nothing else happened.
pub proof fn lemma_by_used(a: Paths, b: Paths, path: PathId, p: SpecPlain, hs: PathId, src: ISet<SpecPlain>)
    requires
        super::path_heard::used_on(a, b, path, p.dcid),
        src.contains(p),
        a.ever(path),
    ensures
        paths_by(a, b, hs, src),
{
    reveal(super::path_heard::used_on);
    reveal(paths_by);
    assert(ev_by(AmpEv::Used(p.dcid), path, hs, src));
    assert forall|q: PathId| tr_grew(tr(a, q), #[trigger] tr(b, q)) by {}
}

/// A step for a packet (`paths_step`): a PATH_RESPONSE's packet is one of `src`.
pub proof fn lemma_by_step(a: Paths, b: Paths, hs: PathId, w: PathWhy, now: u64, rand: Seq<u8>, p: SpecPlain, src: ISet<SpecPlain>)
    requires
        paths_step(a, b, w, now, rand),
        w matches PathWhy::Response(x) ==> src.contains(p) && p.frames.contains(SpecFrame::PathResponse(x@)),
    ensures
        paths_by(a, b, hs, src),
{
    reveal(paths_step);
    reveal(paths_by);
    assert forall|q: PathId, n: int| tr(a, q).len() <= n < tr(b, q).len() implies ev_by(#[trigger] tr(b, q)[n], q, hs, src) by {
        assert(why_ok(w, tr(b, q)[n], now, rand));
    }
}

/// The handshake's path is `path`, if a Handshake packet is in `src`.
pub proof fn lemma_by_on(a: Paths, b: Paths, hs: PathId, path: PathId, src: ISet<SpecPlain>)
    requires
        paths_by(a, b, hs, src),
        forall|p: SpecPlain| #[trigger] src.contains(p) && p.kind is Handshake ==> hs == path,
    ensures
        paths_by(a, b, path, src),
{
    reveal(paths_by);
    assert forall|q: PathId, n: int| tr(a, q).len() <= n < tr(b, q).len() implies ev_by(#[trigger] tr(b, q)[n], q, path, src) by {
        assert(ev_by(tr(b, q)[n], q, hs, src));
    }
}

/// A datagram with no packet validates nothing.
pub proof fn lemma_by_none(a: Paths, b: Paths, evs: Seq<RxRecEv>, hs: PathId, cx: RxCx, first: bool, asked: Option<PathId>, path: PathId, src: ISet<SpecPlain>)
    requires
        paths_heard(a, b, evs, hs, cx, first, asked),
        cx.packets.len() == 0,
        forall|q: PathId| #[trigger] b.ever(q) && !a.ever(q) ==> tr(b, q).len() > 0 && tr(b, q)[0] is Recv,
    ensures
        paths_by(a, b, path, src),
{
    reveal(paths_heard);
    reveal(paths_by);
    assert forall|q: PathId, n: int| tr(a, q).len() <= n < tr(b, q).len() implies ev_by(#[trigger] tr(b, q)[n], q, path, src) by {
        let e = tr(b, q)[n];
        assert(path_ev_ok(e, q, evs, hs, cx));
        if e is Challenged {
            super::chals_by::lemma_chals_nil(a, b, evs, hs, cx, first, asked, q, n);
        }
        if let AmpEv::Answered(x) = e {
            let (i, j) = choose|i: nat, j: nat| #[trigger] rx_frame(cx.packets, i, j) == Some(SpecFrame::PathResponse(x@));
            assert(rx_frame(cx.packets, i, j) is None);
        }
    }
}

/// One packet more, processed or not.
pub proof fn lemma_taken_push(ps: Seq<SpecPlain>, took: Seq<bool>, t: bool)
    requires
        took.len() < ps.len(),
    ensures
        forall|p: SpecPlain| #[trigger] taken_set(ps, took).contains(p) ==> taken_set(ps, took.push(t)).contains(p),
        forall|p: SpecPlain| #[trigger] one_if(ps[took.len() as int], t).contains(p) ==> taken_set(ps, took.push(t)).contains(p),
{
    let w = took.push(t);
    assert forall|p: SpecPlain| #[trigger] taken_set(ps, took).contains(p) implies taken_set(ps, w).contains(p) by {
        let i = choose|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i] == p;
        assert(w[i] && ps[i] == p);
    }
    if t {
        assert(w[took.len() as int]);
    }
}

pub proof fn lemma_taken_cat(ps: Seq<SpecPlain>, took: Seq<bool>, more: Seq<bool>)
    ensures
        forall|p: SpecPlain| #[trigger] taken_set(ps, took).contains(p) ==> taken_set(ps, took + more).contains(p),
{
    assert forall|p: SpecPlain| #[trigger] taken_set(ps, took).contains(p) implies taken_set(ps, took + more).contains(p) by {
        let i = choose|i: int| 0 <= i < took.len() && #[trigger] took[i] && ps[i] == p;
        assert((took + more)[i] && ps[i] == p);
    }
}

} // verus!

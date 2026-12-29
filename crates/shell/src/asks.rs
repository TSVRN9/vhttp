//! RFC 9000 §8.2.1, §13.3 over the lives (master clause B10, `master::asks_anew`): no PATH_CHALLENGE is sent again, for each has data drawn
//! for it alone. quic says it of each path's own history (`chals_by::lemma_poll_asks`), where a challenge started is one drawn
//! (`starts_kept`); `challenged.rs` has where each was drawn. Here the sends of a life to a path's address are the path's (`asks_told`,
//! kept over the run by `amps.rs`), and each datagram is read at the state that gave it. docs/areas/cl-actok.md.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::challenged::*;
use crate::echoes::*;
use crate::exact::*;
use crate::gens::{chain_acts, lemma_chain_is};
use crate::lives::*;
use crate::recovered::chain_of;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::qsg::sends::lemma_sent_transmit;
use crate::master::*;
use crate::outs::*;
#[cfg(verus_keep_ghost)]
use crate::recs::addrs_grew;
use crate::stand::*;
use crate::master_proof::lemma_tick_prefix;
use crate::theorem::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::chals_by::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_on::of_send;
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{path_frame, path_frames, paths_sent, tr, tr_grew};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_run::{drew_n, starts_kept, started_n};
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::*;
#[cfg(verus_keep_ghost)]
use quictls::chals::*;

verus! {

// =====================================================================================================================
// One connection
// =====================================================================================================================

/// The paths' histories against the life's acts `a`, by the paths' addresses `m`: a life sent to a path's address no PATH_CHALLENGE that
/// the path does not count, and none where there is no path.
#[verifier::opaque]
pub open spec fn asks_told(h: Seq<Ev>, a: Seq<Act>, c: SpecConn, m: Map<PathId, Addr>) -> bool {
    &&& forall|p: PathId, y: Seq<u8>| #![trigger asked_n(tr(c.paths.paths, p), y)]
        m.contains_key(p) ==> hits(frames_out(h, a), SpecFrame::PathChallenge(y), m[p]) <= asked_n(tr(c.paths.paths, p), y)
    &&& forall|x: Addr, y: Seq<u8>| (forall|p: PathId| #[trigger] m.contains_key(p) ==> m[p] != x) ==> #[trigger] hits(
        frames_out(h, a), SpecFrame::PathChallenge(y), x) == 0
    // and the data it sent there are the history's, in order
    &&& forall|p: PathId| m.contains_key(p) ==> asks_data(h, a, m[p]) == #[trigger] asked_data(tr(c.paths.paths, p))
    &&& forall|p: PathId| !m.contains_key(p) ==> (#[trigger] asked_data(tr(c.paths.paths, p))).len() == 0
}

/// The data of the challenges `a` sent `to`, oldest first.
pub open spec fn asks_data(h: Seq<Ev>, a: Seq<Act>, to: Addr) -> Seq<Seq<u8>> {
    asks_sent_to(h, a, to).map_values(|e: (Seq<u8>, bool)| e.0)
}

/// The data of `fs`, by what a datagram's frames are.
proof fn lemma_asks_in(k: PacketKind, pn: u64, now: u64, to: Addr, fs: Seq<SpecFrame>, full: bool)
    ensures
        asks_in(frs(k, pn, now, to, fs), full).map_values(|e: (Seq<u8>, bool)| e.0) == chal_datas(fs),
    decreases fs.len(),
{
    let g = frs(k, pn, now, to, fs);
    if fs.len() > 0 {
        lemma_asks_in(k, pn, now, to, fs.drop_last(), full);
        assert(g.drop_last() =~= frs(k, pn, now, to, fs.drop_last()));
        assert(g.last().f == fs.last());
    }
    assert(asks_in(g, full).map_values(|e: (Seq<u8>, bool)| e.0) =~= chal_datas(fs));
}

proof fn lemma_asks_in_none(fs: Seq<Fr>, full: bool)
    requires
        forall|i: int| 0 <= i < fs.len() ==> !((#[trigger] fs[i]).f is PathChallenge),
    ensures
        asks_in(fs, full).len() == 0,
    decreases fs.len(),
{
    if fs.len() > 0 {
        assert(!(fs[fs.len() - 1].f is PathChallenge));
        assert forall|i: int| 0 <= i < fs.drop_last().len() implies !((#[trigger] fs.drop_last()[i]).f is PathChallenge) by {
            assert(fs.drop_last()[i] == fs[i]);
        }
        lemma_asks_in_none(fs.drop_last(), full);
    }
}

/// An address that no challenge went to has no data.
proof fn lemma_asks_nowhere(h: Seq<Ev>, a: Seq<Act>, to: Addr)
    requires
        forall|y: Seq<u8>| #[trigger] hits(frames_out(h, a), SpecFrame::PathChallenge(y), to) == 0,
    ensures
        asks_sent_to(h, a, to).len() == 0,
    decreases a.len(),
{
    if a.len() > 0 {
        let q = a.drop_last();
        let e = match a.last() {
            Act::Sent { at, ps, .. } => frames_of(ev_now(h[at]), ev_peer(h[at]), ps),
            _ => Seq::empty(),
        };
        assert(frames_out(h, a) =~= frames_out(h, q) + e);
        assert forall|y: Seq<u8>| #[trigger] hits(frames_out(h, q), SpecFrame::PathChallenge(y), to) == 0 by {
            lemma_hits_cat(frames_out(h, q), e, SpecFrame::PathChallenge(y), to);
            assert(hits(frames_out(h, a), SpecFrame::PathChallenge(y), to) == 0);
        }
        lemma_asks_nowhere(h, q, to);
        if let Act::Sent { at, ps, .. } = a.last() {
            if ev_peer(h[at]) == to {
                assert forall|i: int| 0 <= i < e.len() implies !((#[trigger] e[i]).f is PathChallenge) by {
                    lemma_of_peer(ev_now(h[at]), to, ps, i);
                    if let SpecFrame::PathChallenge(y) = e[i].f {
                        lemma_hits_cat(frames_out(h, q), e, e[i].f, to);
                        lemma_hits_at(e, i);
                        assert(hits(frames_out(h, a), SpecFrame::PathChallenge(y), to) == 0);
                    }
                }
                lemma_asks_in_none(e, ev_data(h[at]).len() >= 1200);
            }
        }
    }
}

proof fn lemma_of_peer(now: u64, to: Addr, ps: Seq<SpecOutPacket>, i: int)
    requires
        0 <= i < frames_of(now, to, ps).len(),
    ensures
        frames_of(now, to, ps)[i].peer == to,
    decreases ps.len(),
{
    if ps.len() > 0 {
        let b = frames_of(now, to, ps.drop_last());
        if i < b.len() {
            lemma_of_peer(now, to, ps.drop_last(), i);
        }
    }
}

proof fn lemma_hits_at(fs: Seq<Fr>, i: int)
    requires
        0 <= i < fs.len(),
    ensures
        hits(fs, fs[i].f, fs[i].peer) > 0,
    decreases fs.len(),
{
    if i < fs.len() - 1 {
        lemma_hits_at(fs.drop_last(), i);
        assert(fs.drop_last()[i] == fs[i]);
    }
}

/// Acts that send nothing add no data.
pub proof fn lemma_asks_idle(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, to: Addr)
    requires
        a.is_prefix_of(b),
        forall|i: int| a.len() <= i < b.len() ==> !((#[trigger] b[i]) is Sent),
    ensures
        asks_sent_to(h, b, to) == asks_sent_to(h, a, to),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let q = b.drop_last();
        assert(!(b[b.len() - 1] is Sent));
        assert(a.is_prefix_of(q)) by {
            assert(q.take(a.len() as int) =~= b.take(a.len() as int));
        }
        assert forall|i: int| a.len() <= i < q.len() implies !((#[trigger] q[i]) is Sent) by {
            assert(b[i] == q[i]);
        }
        lemma_asks_idle(h, a, q, to);
        assert(asks_sent_to(h, b, to) =~= asks_sent_to(h, q, to));
    }
}

pub proof fn lemma_asks_none(h: Seq<Ev>, c: SpecConn, m: Map<PathId, Addr>)
    requires
        forall|p: PathId| (#[trigger] tr(c.paths.paths, p)).len() == 0,
    ensures
        asks_told(h, Seq::empty(), c, m),
{
    reveal(asks_told);
    assert forall|p: PathId| (#[trigger] asked_data(tr(c.paths.paths, p))).len() == 0 by {
        assert(tr(c.paths.paths, p).len() == 0);
    }
    assert forall|p: PathId| m.contains_key(p) implies asks_data(h, Seq::empty(), m[p]) == #[trigger] asked_data(tr(c.paths.paths, p)) by {
        assert(asks_data(h, Seq::empty(), m[p]) =~= asked_data(tr(c.paths.paths, p)));
    }
}

/// A step that sends nothing.
#[verifier::spinoff_prover]
pub proof fn lemma_asks_fed(h: Seq<Ev>, a: Seq<Act>, a2: Seq<Act>, c: SpecConn, c2: SpecConn, m: Map<PathId, Addr>, m2: Map<PathId, Addr>, path: Option<PathId>,
    len: nat)
    requires
        asks_told(h, a, c, m),
        conn_fed(c, c2, path, len),
        a.is_prefix_of(a2),
        forall|i: int| a.len() <= i < a2.len() ==> !((#[trigger] a2[i]) is Sent),
        addrs_grew(m, m2),
        forall|p: PathId, q: PathId| #[trigger] m2.contains_key(p) && #[trigger] m2.contains_key(q) && p != q ==> m2[p] != m2[q],
    ensures
        asks_told(h, a2, c2, m2),
{
    reveal(asks_told);
    reveal(conn_fed);
    lemma_out_still(h, a, a2);
    let (x, z) = (c.paths.paths, c2.paths.paths);
    assert forall|p: PathId| m.contains_key(p) implies m2.contains_key(p) && #[trigger] m[p] == m2[p] by {}
    assert forall|q: Addr, y: Seq<u8>| (forall|p: PathId| #[trigger] m2.contains_key(p) ==> m2[p] != q) implies #[trigger] hits(
        frames_out(h, a2), SpecFrame::PathChallenge(y), q) == 0 by {
        assert forall|p: PathId| #[trigger] m.contains_key(p) implies m[p] != q by {
            assert(m2.contains_key(p));
        }
        assert(hits(frames_out(h, a), SpecFrame::PathChallenge(y), q) == 0);
    }
    assert forall|p: PathId| m2.contains_key(p) implies asks_data(h, a2, m2[p]) == #[trigger] asked_data(tr(z, p)) by {
        assert(tr_grew(tr(x, p), tr(z, p)));
        assert forall|i: int| tr(x, p).len() <= i < tr(z, p).len() implies !(#[trigger] tr(z, p)[i] is Asked) by {
            assert(!of_send(tr(z, p)[i]));
        }
        lemma_asked_same(tr(x, p), tr(z, p));
        lemma_asks_idle(h, a, a2, m2[p]);
        if m.contains_key(p) {
            assert(asks_data(h, a, m[p]) == asked_data(tr(x, p)));
        } else {
            assert forall|q: PathId| #[trigger] m.contains_key(q) implies m[q] != m2[p] by {
                assert(m2.contains_key(q));
            }
            assert forall|y: Seq<u8>| #[trigger] hits(frames_out(h, a), SpecFrame::PathChallenge(y), m2[p]) == 0 by {}
            lemma_asks_nowhere(h, a, m2[p]);
            assert(asked_data(tr(x, p)).len() == 0);
            assert(asks_data(h, a2, m2[p]) =~= asked_data(tr(x, p)));
        }
    }
    assert forall|p: PathId| !m2.contains_key(p) implies (#[trigger] asked_data(tr(z, p))).len() == 0 by {
        assert(!m.contains_key(p));
        assert(tr_grew(tr(x, p), tr(z, p)));
        assert forall|i: int| tr(x, p).len() <= i < tr(z, p).len() implies !(#[trigger] tr(z, p)[i] is Asked) by {
            assert(!of_send(tr(z, p)[i]));
        }
        lemma_asked_same(tr(x, p), tr(z, p));
    }
    assert forall|p: PathId, y: Seq<u8>| m2.contains_key(p) implies hits(frames_out(h, a2), SpecFrame::PathChallenge(y), m2[p]) <= #[trigger] asked_n(
        tr(z, p), y) by {
        assert(tr_grew(tr(x, p), tr(z, p)));
        lemma_asked_quiet(tr(x, p), tr(z, p), y);
        if m.contains_key(p) {
            assert(hits(frames_out(h, a), SpecFrame::PathChallenge(y), m[p]) <= asked_n(tr(x, p), y));
        } else {
            assert forall|q: PathId| #[trigger] m.contains_key(q) implies m[q] != m2[p] by {
                assert(m2.contains_key(q));
            }
            assert(hits(frames_out(h, a), SpecFrame::PathChallenge(y), m2[p]) == 0);
        }
    }
}

/// Of the challenges `cs` started, more have the data of each PATH_CHALLENGE of the act `x`, after `a`, than went to its address before.
#[verifier::opaque]
pub open spec fn asks_let(h: Seq<Ev>, a: Seq<Act>, x: Act, cs: Seq<(int, Seq<u8>)>) -> bool {
    x matches Act::Sent { at, ps, .. } ==> forall|j: int, i: int|
        0 <= j < ps.len() && 0 <= i < ps[j].frames.len() ==> ((#[trigger] ps[j].frames[i]) matches SpecFrame::PathChallenge(y) ==> times_at(
            sent_before(h, a, ev_now(h[at]), ev_peer(h[at]), ps, j, i), SpecFrame::PathChallenge(y), ev_peer(h[at])) < drew_n(cs, y))
}

/// One datagram sent.
#[verifier::spinoff_prover]
pub proof fn lemma_asks_sent(h: Seq<Ev>, a: Seq<Act>, c: SpecConn, c2: SpecConn, m: Map<PathId, Addr>, dg: SpecOutDatagram, at: int, gens: Seq<nat>)
    requires
        asks_told(h, a, c, m),
        conn_polled(c, c2, Some(dg), c2.now),
        trs_lawful(c2),
        m.contains_key(dg.path),
        ev_peer(h[at]) == m[dg.path],
        forall|p: PathId, q: PathId| #[trigger] m.contains_key(p) && #[trigger] m.contains_key(q) && p != q ==> m[p] != m[q],
    ensures
        asks_told(h, a.push(Act::Sent { at, ps: dg.packets, gens }), c2, m),
        asks_let(h, a, Act::Sent { at, ps: dg.packets, gens }, c2.paths.paths.chals(dg.path)),
{
    reveal(asks_told);
    let x = Act::Sent { at, ps: dg.packets, gens };
    let (b, ps, p0, fs) = (a.push(x), dg.packets, dg.path, path_frames(dg));
    let (now, to) = (ev_now(h[at]), ev_peer(h[at]));
    let (u, z) = (c.paths.paths, c2.paths.paths);
    assert(b.drop_last() =~= a);
    assert(frames_out(h, b) == frames_out(h, a) + frames_of(now, to, ps));
    if fs.len() > 0 {
        assert(ps.drop_last() =~= Seq::empty() && ps.last() == ps[0] && ps.len() == 1 && ps[0].frames == fs) by {
            lemma_poll_echoes(c, c2, dg, c2.now, Seq::empty());
        }
        assert(frames_of(now, to, ps.drop_last()) =~= Seq::<Fr>::empty());
        assert(frames_of(now, to, ps) =~= frs(ps[0].kind, ps[0].pn, now, to, fs));
    } else {
        assert forall|i: int, j: int| 0 <= i < ps.len() && 0 <= j < ps[i].frames.len() implies !path_frame(#[trigger] ps[i].frames[j]) by {
            reveal(paths_sent);
        }
    }
    let n = |q: Addr, y: Seq<u8>| if fs.len() > 0 && q == to { chal_frames(fs, y) } else { 0 };
    assert forall|q: Addr, y: Seq<u8>| #[trigger] hits(frames_out(h, b), SpecFrame::PathChallenge(y), q) == hits(
        frames_out(h, a), SpecFrame::PathChallenge(y), q) + n(q, y) by {
        lemma_hits_cat(frames_out(h, a), frames_of(now, to, ps), SpecFrame::PathChallenge(y), q);
        if fs.len() > 0 {
            lemma_hits_frs(ps[0].kind, ps[0].pn, now, to, fs, q, y);
        } else {
            lemma_hits_none(now, to, ps, q, y);
        }
    }
    assert forall|p: PathId, y: Seq<u8>| m.contains_key(p) implies hits(frames_out(h, b), SpecFrame::PathChallenge(y), m[p]) <= #[trigger] asked_n(
        tr(z, p), y) by {
        assert(hits(frames_out(h, a), SpecFrame::PathChallenge(y), m[p]) <= asked_n(tr(u, p), y));
        if p == p0 && fs.len() > 0 {
            lemma_poll_asks(c, c2, dg, c2.now, y);
        } else {
            assert(tr_grew(tr(u, p), tr(z, p))) by {
                reveal(paths_sent);
            }
            lemma_asked_quiet(tr(u, p), tr(z, p), y);
        }
    }
    lemma_poll_asked_data(c, c2, dg, c2.now);
    assert forall|p: PathId| m.contains_key(p) implies asks_data(h, b, m[p]) == #[trigger] asked_data(tr(z, p)) by {
        assert(asks_data(h, a, m[p]) == asked_data(tr(u, p)));
        let e = if ev_peer(h[at]) == m[p] { asks_in(frames_of(now, to, ps), ev_data(h[at]).len() >= 1200) } else { Seq::empty() };
        assert(asks_sent_to(h, b, m[p]) =~= asks_sent_to(h, a, m[p]) + e);
        if p == p0 {
            if fs.len() > 0 {
                lemma_asks_in(ps[0].kind, ps[0].pn, now, to, fs, ev_data(h[at]).len() >= 1200);
            } else {
                assert forall|i: int, j: int| 0 <= i < ps.len() && 0 <= j < ps[i].frames.len() implies !path_frame(#[trigger] ps[i].frames[j]) by {
                    reveal(paths_sent);
                }
                assert forall|i: int| 0 <= i < frames_of(now, to, ps).len() implies !((#[trigger] frames_of(now, to, ps)[i]).f is PathChallenge) by {
                    lemma_of_peer(now, to, ps, i);
                    if let SpecFrame::PathChallenge(y) = frames_of(now, to, ps)[i].f {
                        lemma_hits_at(frames_of(now, to, ps), i);
                        lemma_hits_none(now, to, ps, to, y);
                    }
                }
                lemma_asks_in_none(frames_of(now, to, ps), ev_data(h[at]).len() >= 1200);
                assert(chal_datas(fs) =~= Seq::<Seq<u8>>::empty());
            }
            assert(asks_data(h, b, m[p]) =~= asks_data(h, a, m[p]) + chal_datas(fs));
        } else {
            assert(m[p] != m[p0]);
            assert(asks_data(h, b, m[p]) =~= asks_data(h, a, m[p]));
        }
    }
    assert forall|p: PathId| !m.contains_key(p) implies (#[trigger] asked_data(tr(z, p))).len() == 0 by {
        assert(p != p0);
    }
    assert(asks_let(h, a, x, z.chals(p0))) by {
        reveal(asks_let);
        assert forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() && (#[trigger] ps[j].frames[i]) is PathChallenge implies times_at(
            sent_before(h, a, now, to, ps, j, i), ps[j].frames[i], to) < drew_n(z.chals(p0), ps[j].frames[i]->PathChallenge_0) by {
            let y = ps[j].frames[i]->PathChallenge_0;
            let f = SpecFrame::PathChallenge(y);
            assert(path_frame(ps[j].frames[i]));
            assert(fs.len() > 0);
            assert(j == 0 && fs[i] == f);
            lemma_poll_asks(c, c2, dg, c2.now, y);
            let (s, e) = (sent_before(h, a, now, to, ps, j, i), frs(ps[j].kind, ps[j].pn, now, to, ps[j].frames.take(i)));
            assert(frames_of(now, to, ps.take(0)) =~= Seq::<Fr>::empty());
            assert(s =~= frames_out(h, a) + e);
            lemma_hits_cat(frames_out(h, a), e, f, to);
            lemma_hits_frs(ps[j].kind, ps[j].pn, now, to, fs.take(i), to, y);
            lemma_hits(s, f, to);
            assert(hits(frames_out(h, a), f, m[p0]) <= asked_n(tr(u, p0), y));
            assert(started_n(tr(z, p0), y) == drew_n(z.chals(p0), y)) by {
                reveal(trs_lawful);
                assert(starts_kept(tr(z, p0), z.chals(p0)));
            }
        }
    }
}

// =====================================================================================================================
// Where they were drawn
// =====================================================================================================================

/// The places of the first `k` challenges on path `p` that have the data `y`.
#[verifier::spinoff_prover]
proof fn lemma_places(s: SpecServer, w: World, ch: Chals, b: int, c: ConnId, p: PathId, y: Seq<u8>, k: int) -> (ds: Seq<(int, int)>)
    requires
        world_ok(s, w),
        chals_told(s, w, ch, b),
        w.who.contains_key(c),
        s.slots[c].addrs.contains_key(p),
        0 <= k <= paths_of(s.slots[c].q).chals(p).len(),
    ensures
        ds.len() == drew_n(paths_of(s.slots[c].q).chals(p).take(k), y),
        draws_for(s.hist, w.ls[w.who[c]], s.hist.len() as int, y, s.slots[c].addrs[p], ds),
        forall|i: int| 0 <= i < ds.len() ==> exists|e: int| 0 <= e < k && #[trigger] (ch.loc)(w.who[c], p, e) == #[trigger] ds[i],
    decreases k,
{
    let (j, cs, m) = (w.who[c], paths_of(s.slots[c].q).chals(p), s.slots[c].addrs);
    if k == 0 {
        Seq::empty()
    } else {
        let ds = lemma_places(s, w, ch, b, c, p, y, k - 1);
        let e = k - 1;
        assert(cs.take(k).drop_last() =~= cs.take(e));
        if cs[e].1 == y {
            let x = (ch.loc)(j, p, e);
            assert(conn_placed(s.hist, ch, j, paths_of(s.slots[c].q)) && w.ls[j].chals == sent_to(ch, j, m));
            assert((ch.cnt)(j, p) == cs.len()) by {
                reveal(conn_placed);
            }
            assert(held(ch, j, p, e));
            assert(drawn_at(s.hist, s.hist.len() as int, Use::Challenge, y, x.0, x.1)) by {
                reveal(conn_placed);
            }
            lemma_sent_to(ch, w.ls.len() as int, b, j, m, p, e);
            let r = ds.push(x);
            assert forall|i: int| 0 <= i < ds.len() implies ds[i] != x by {
                let e2 = choose|e2: int| 0 <= e2 < k - 1 && #[trigger] (ch.loc)(j, p, e2) == ds[i];
                assert(held(ch, j, p, e2));
            }
            assert(r.no_duplicates());
            assert forall|i: int| 0 <= i < r.len() implies w.ls[j].chals.contains_pair(#[trigger] r[i], m[p]) && drawn_at(
                s.hist, s.hist.len() as int, Use::Challenge, y, r[i].0, r[i].1) by {
                if i < ds.len() {
                    assert(r[i] == ds[i]);
                }
            }
            assert forall|i: int| 0 <= i < r.len() implies exists|e: int| 0 <= e < k && #[trigger] (ch.loc)(j, p, e) == #[trigger] r[i] by {
                if i < ds.len() {
                    let e2 = choose|e2: int| 0 <= e2 < k - 1 && #[trigger] (ch.loc)(j, p, e2) == ds[i];
                    assert((ch.loc)(j, p, e2) == r[i]);
                } else {
                    assert((ch.loc)(j, p, e) == r[i]);
                }
            }
            r
        } else {
            ds
        }
    }
}

/// Draws stay so in a longer history, of a life with more.
proof fn lemma_draws_later(h: Seq<Ev>, h2: Seq<Ev>, l: Life, m: Life, at: int, y: Seq<u8>, to: Addr, ds: Seq<(int, int)>)
    requires
        draws_for(h, l, h.len() as int, y, to, ds),
        h.is_prefix_of(h2),
        h.len() <= at,
        l.chals.submap_of(m.chals),
    ensures
        draws_for(h2, m, at, y, to, ds),
{
    assert forall|i: int| 0 <= i < ds.len() implies m.chals.contains_pair(#[trigger] ds[i], to) && drawn_at(h2, at, Use::Challenge, y, ds[i].0, ds[i].1) by {
        assert(l.chals.dom().contains(ds[i]));
        let q = ds[i].0;
        assert(drawn_at(h, h.len() as int, Use::Challenge, y, q, ds[i].1));
        lemma_tick_prefix(h, h2, q);
        assert(h2.take(h.len() as int)[q] == h2[q]);
    }
}

// =====================================================================================================================
// In the run
// =====================================================================================================================

/// Send `i` of a transmit unit, after the acts `a` of its life.
#[verifier::spinoff_prover]
proof fn lemma_unit_asks(h: Seq<Ev>, old: SpecServer, c: ConnId, now: u64, new: SpecServer, o: Map<int, int>, j: int, a: Seq<Act>, i: int) -> (p: PathId)
    requires
        sent_ok(old, c, now, new),
        new.hist.is_prefix_of(h),
        0 <= i < new.hist.len() - old.hist.len(),
        crate::amps::amp_told(h, o, j, old.hist.len() as int, a, old.slots[c].q, old.slots[c].addrs),
    ensures
        ({
            let (s, x) = (old.slots[c], chain_acts(old, c, now, new)[i]);
            &&& s.addrs.contains_key(p) && s.addrs[p] == ev_peer(h[x->Sent_at]) && old.hist.len() <= x->Sent_at
            &&& asks_let(h, a + chain_acts(old, c, now, new).take(i), x, paths_of(s.q).chals(p))
        }),
{
    let (chain, paths) = lemma_chain_is(old, c, now, new);
    let (s, z, v) = (old.slots[c], old.hist.len() as int, new.hist.len() - old.hist.len());
    let gs = crate::sealed::unit_gens(old, c, now, new);
    crate::amps::lemma_chain_amp(h, o, j, z, new.hist, s, now, paths, chain, v, a, gs, i);
    assert(sent_at(new.hist, z, s, now, paths, chain, i));
    assert(new.hist[z + i] == h[z + i]);
    let xs = sent_acts(z, s.q, chain[i], i, gs);
    crate::amps::lemma_sent_on(h, o, j, z, a + xs, chain[i], chain[i + 1], s.addrs, now, paths[i], z + i, gs[i]);
    lemma_chain_chals(old, c, now, new, chain, paths, i + 1);
    lemma_chain_acts(old, c, now, new, i);
    paths[i]
}

/// What `amps.rs` tells of the connection after send `i` of a transmit unit.
#[verifier::spinoff_prover]
proof fn lemma_unit_amp(h: Seq<Ev>, old: SpecServer, c: ConnId, now: u64, new: SpecServer, o: Map<int, int>, j: int, a: Seq<Act>, i: int)
    requires
        sent_ok(old, c, now, new),
        new.hist.is_prefix_of(h),
        0 <= i < new.hist.len() - old.hist.len(),
        crate::amps::amp_told(h, o, j, old.hist.len() as int, a, old.slots[c].q, old.slots[c].addrs),
    ensures
        ({
            let (xs, q) = (chain_acts(old, c, now, new), chain_of(old, c, now, new).0[i + 1]);
            crate::amps::amp_told(h, o, j, old.hist.len() as int, (a + xs.take(i)).push(xs[i]), q, old.slots[c].addrs) && trs_lawful(q.h3s.conn)
        }),
{
    let (chain, paths) = lemma_chain_is(old, c, now, new);
    let (s, z, v) = (old.slots[c], old.hist.len() as int, new.hist.len() - old.hist.len());
    let gs = crate::sealed::unit_gens(old, c, now, new);
    crate::amps::lemma_chain_amp(h, o, j, z, new.hist, s, now, paths, chain, v, a, gs, i);
    assert(sent_at(new.hist, z, s, now, paths, chain, i));
    assert(new.hist[z + i] == h[z + i]);
    let xs = sent_acts(z, s.q, chain[i], i, gs);
    crate::amps::lemma_sent_on(h, o, j, z, a + xs, chain[i], chain[i + 1], s.addrs, now, paths[i], z + i, gs[i]);
    lemma_chain_acts(old, c, now, new, i);
    let _ = quictls::qsg::feds::lemma_feds_transmit(chain[i], now, chain[i + 1], Some(paths[i]), ev_data(h[z + i]));
}

/// So after send `i` of unit `k`.
#[verifier::spinoff_prover]
pub proof fn lemma_amp_after(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, j: int, n: int, k: int, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        sent_in(run, units, l, j, n, k, i),
    ensures
        ({
            let (c, now) = (units[k]->Transmit_slot, units[k]->Transmit_now);
            let q = chain_of(run[k], c, now, run[k + 1]).0[i + 1];
            &&& crate::amps::amp_told(h, led_of(run, units, k).0.owner, j, run[k].hist.len() as int, l.acts.take(n).push(l.acts[n]), q, run[k].slots[c].addrs)
            &&& trs_lawful(q.h3s.conn)
        }),
{
    hide(server_ok_run);
    reveal(sent_in);
    let (c, now) = (units[k]->Transmit_slot, units[k]->Transmit_now);
    let (old, new, w) = (run[k], run[k + 1], led_of(run, units, k).0);
    crate::why_run::lemma_led_known(h, cfg, run, units, k);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    crate::amps::lemma_amps_upto(h, cfg, run, units, k);
    crate::taken::lemma_prefix(h, cfg, run, units, k + 1);
    assert(unit_ok(old, units[k], new));
    assert(crate::amps::slot_amp(h, old, w, c)) by {
        reveal(crate::amps::amps_told);
    }
    lemma_unit_amp(h, old, c, now, new, w.owner, j, w.ls[j].acts, i);
}

/// Send `i` of unit `k`, by the state it left from.
#[verifier::spinoff_prover]
proof fn lemma_asks_let_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, j: int, n: int, k: int, i: int) -> (p: PathId)
    requires
        server_ok_run(h, cfg, run, units),
        sent_in(run, units, l, j, n, k, i),
    ensures
        ({
            let s = run[k].slots[units[k]->Transmit_slot];
            s.addrs.contains_key(p) && s.addrs[p] == ev_peer(h[l.acts[n]->Sent_at]) && asks_let(h, l.acts.take(n), l.acts[n], paths_of(s.q).chals(p))
                && run[k].hist.len() <= l.acts[n]->Sent_at
        }),
{
    hide(server_ok_run);
    reveal(sent_in);
    let (c, now) = (units[k]->Transmit_slot, units[k]->Transmit_now);
    let (old, new, w) = (run[k], run[k + 1], led_of(run, units, k).0);
    crate::why_run::lemma_led_known(h, cfg, run, units, k);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    crate::amps::lemma_amps_upto(h, cfg, run, units, k);
    crate::taken::lemma_prefix(h, cfg, run, units, k + 1);
    assert(unit_ok(old, units[k], new));
    assert(crate::amps::slot_amp(h, old, w, c)) by {
        reveal(crate::amps::amps_told);
    }
    lemma_unit_asks(h, old, c, now, new, w.owner, j, w.ls[j].acts, i)
}

/// The log at send `x` begins the log at send `y`.
proof fn lemma_chain_grows(h1: Seq<Ev>, z: int, s: SpecSlot, now: u64, paths: Seq<PathId>, chain: Seq<quictls::api_spec::qs_view::SpecQuicServer>, v: int, x: int, y: int)
    requires
        0 <= x <= y <= v,
        forall|i: int| 0 <= i < v ==> #[trigger] sent_at(h1, z, s, now, paths, chain, i),
    ensures
        chain[x].h3s.conn.v_out_log().is_prefix_of(chain[y].h3s.conn.v_out_log()),
        chain[y].h3s.conn.v_out_log().len() == chain[x].h3s.conn.v_out_log().len() + y - x,
    decreases y,
{
    let (a, c) = (chain[x].h3s.conn.v_out_log(), chain[y].h3s.conn.v_out_log());
    if x < y {
        lemma_chain_grows(h1, z, s, now, paths, chain, v, x, y - 1);
        assert(sent_at(h1, z, s, now, paths, chain, y - 1));
        lemma_sent_transmit(chain[y - 1], now, chain[y], Some(paths[y - 1]), ev_data(h1[z + y - 1]));
        let b = chain[y - 1].h3s.conn.v_out_log();
        assert(c.take(a.len() as int) =~= b.take(a.len() as int));
    } else {
        assert(c.take(a.len() as int) =~= a);
    }
}

/// The log of a transmit has one entry for each datagram.
#[verifier::spinoff_prover]
pub proof fn lemma_sent_logged(old: SpecServer, c: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, c, now, new),
    ensures
        new.slots[c].q.h3s.conn.v_out_log().len() == old.slots[c].q.h3s.conn.v_out_log().len() + new.hist.len() - old.hist.len(),
        old.slots[c].q.h3s.conn.v_out_log().is_prefix_of(new.slots[c].q.h3s.conn.v_out_log()),
{
    let (chain, paths) = lemma_chain_is(old, c, now, new);
    let v = new.hist.len() - old.hist.len();
    let q = new.slots[c].q;
    assert(q == chain[v + 1]);
    if q != chain[v] {
        lemma_sent_transmit(chain[v], now, q, None, Seq::empty());
    }
    lemma_chain_grows(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, v, 0, v);
}

/// The chain's acts, one by one.
#[verifier::spinoff_prover]
pub proof fn lemma_chain_acts(old: SpecServer, c: ConnId, now: u64, new: SpecServer, i: int)
    requires
        sent_ok(old, c, now, new),
        0 <= i < new.hist.len() - old.hist.len(),
    ensures
        ({
            let (z, s, chain, gs) = (old.hist.len() as int, old.slots[c], chain_of(old, c, now, new).0, crate::sealed::unit_gens(old, c, now, new));
            &&& chain_acts(old, c, now, new).take(i) == sent_acts(z, s.q, chain[i], i, gs)
            &&& chain_acts(old, c, now, new)[i] == (Act::Sent { at: z + i, ps: chain[i + 1].h3s.conn.v_out_log().last().packets, gens: gs[i] })
        }),
{
    let (chain, paths) = lemma_chain_is(old, c, now, new);
    let (z, s, v) = (old.hist.len() as int, old.slots[c], new.hist.len() - old.hist.len());
    let gs = crate::sealed::unit_gens(old, c, now, new);
    let q = new.slots[c].q;
    assert(q == chain[v + 1]);
    assert(q.h3s.conn.v_out_log() == chain[v].h3s.conn.v_out_log()) by {
        if q != chain[v] {
            lemma_sent_transmit(chain[v], now, q, None, Seq::empty());
        }
    }
    lemma_chain_grows(new.hist, z, s, now, paths, chain, v, 0, i);
    lemma_chain_grows(new.hist, z, s, now, paths, chain, v, i, v);
    lemma_chain_grows(new.hist, z, s, now, paths, chain, v, i + 1, v);
    let (l0, li, lj, lv) = (s.q.h3s.conn.v_out_log(), chain[i].h3s.conn.v_out_log(), chain[i + 1].h3s.conn.v_out_log(), chain[v].h3s.conn.v_out_log());
    lemma_chain_grows(new.hist, z, s, now, paths, chain, v, i, i + 1);
    assert(lj.last() == lv[l0.len() + i]);
    assert forall|m: int| 0 <= m < i implies #[trigger] li[l0.len() + m] == lv[l0.len() + m] by {
        assert(lv.take(li.len() as int)[l0.len() + m] == li[l0.len() + m]);
    }
    assert(chain_acts(old, c, now, new).take(i) =~= sent_acts(z, s.q, chain[i], i, gs));
}

#[verifier::spinoff_prover]
proof fn lemma_asks_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
        0 <= n < ls[j].acts.len(),
        ls[j].acts[n] is Sent,
    ensures
        asks_anew(h, ls[j], ls[j].acts.take(n), ls[j].acts[n]->Sent_at, ls[j].acts[n]->Sent_ps),
{
    hide(server_ok_run);
    let (l, a) = (ls[j], ls[j].acts.take(n));
    let (at, ps) = (l.acts[n]->Sent_at, l.acts[n]->Sent_ps);
    let (k, i) = lemma_sent_in(h, cfg, run, units, ls, j, n);
    let p = lemma_asks_let_at(h, cfg, run, units, l, j, n, k, i);
    let (old, r, c) = (run[k], led_of(run, units, k), units[k]->Transmit_slot);
    let (w, cs) = (r.0, paths_of(old.slots[c].q).chals(p));
    assert(w.who.contains_key(c) && w.who[c] == j && 0 <= k < units.len() && 0 <= j < w.ls.len()) by {
        reveal(sent_in);
    }
    lemma_grown(h, cfg, run, units, ls, k, j);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_wrote_upto(h, cfg, run, units, k);
    crate::taken::lemma_prefix(h, cfg, run, units, k);
    let b = drawn_to(run, units, k);
    assert(world_ok(old, w) && chals_told(old, w, r.1, b)) by {
        reveal(led_at);
    }
    let to = ev_peer(h[at]);
    assert forall|x: int, y: int| 0 <= x < ps.len() && 0 <= y < ps[x].frames.len() && (#[trigger] ps[x].frames[y]) is PathChallenge implies drawn_past(
        h, l, at, ps[x].frames[y]->PathChallenge_0, to, times_at(sent_before(h, a, ev_now(h[at]), to, ps, x, y), ps[x].frames[y], to)) by {
        let d = ps[x].frames[y]->PathChallenge_0;
        reveal(asks_let);
        let ds = lemma_places(old, w, r.1, b, c, p, d, cs.len() as int);
        assert(cs.take(cs.len() as int) =~= cs);
        lemma_draws_later(old.hist, h, w.ls[j], l, at, d, to, ds);
        assert(draws_for(h, l, at, d, to, ds));
    }
}

/// Every challenge of a life has data drawn for it alone.
#[verifier::opaque]
pub open spec fn dgrams_asked(h: Seq<Ev>, l: Life) -> bool {
    forall|n: int| 0 <= n < l.acts.len() ==> ((#[trigger] l.acts[n]) matches Act::Sent { at, ps, .. } ==> asks_anew(h, l, l.acts.take(n), at, ps))
}

/// Of the lives of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_dgrams_asked(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
    ensures
        dgrams_asked(h, ls[j]),
{
    hide(server_ok_run);
    let l = ls[j];
    reveal(dgrams_asked);
    assert forall|n: int| 0 <= n < l.acts.len() implies ((#[trigger] l.acts[n]) matches Act::Sent { at, ps, .. } ==> asks_anew(h, l, l.acts.take(n), at, ps)) by {
        if l.acts[n] is Sent {
            lemma_asks_at(h, cfg, run, units, ls, j, n);
        }
    }
}

/// And of the same life with loss recovery's acts.
#[verifier::spinoff_prover]
pub proof fn lemma_asked_whole(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        crate::strip::same_life(l, m),
        dgrams_asked(h, l),
    ensures
        dgrams_asked(h, m),
{
    reveal(dgrams_asked);
    assert(m.chals == l.chals) by {
        reveal(crate::strip::same_life);
    }
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { at, ps, .. } ==> asks_anew(h, m, m.acts.take(i), at, ps)) by {
        if let Act::Sent { at, ps, .. } = m.acts[i] {
            let n = crate::blind::lemma_same_at(h, cfg, l, m, i);
            assert(l.acts[n] == m.acts[i]);
            let (a, b, now, to) = (l.acts.take(n), m.acts.take(i), ev_now(h[at]), ev_peer(h[at]));
            assert(asks_anew(h, l, a, at, ps));
            assert forall|x: int, y: int| 0 <= x < ps.len() && 0 <= y < ps[x].frames.len() && (#[trigger] ps[x].frames[y]) is PathChallenge implies drawn_past(
                h, m, at, ps[x].frames[y]->PathChallenge_0, to, times_at(sent_before(h, b, now, to, ps, x, y), ps[x].frames[y], to)) by {
                let (d, t) = (ps[x].frames[y]->PathChallenge_0, times_at(sent_before(h, a, now, to, ps, x, y), ps[x].frames[y], to));
                assert(drawn_past(h, l, at, d, to, t));
                let ds = choose|ds: Seq<(int, int)>| #[trigger] draws_for(h, l, at, d, to, ds) && ds.len() > t;
                assert(draws_for(h, m, at, d, to, ds));
            }
        }
    }
}

} // verus!

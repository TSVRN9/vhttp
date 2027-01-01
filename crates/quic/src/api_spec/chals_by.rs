//! RFC 9000 §8.2.2: the PATH_CHALLENGEs a path's history counts, by the packets processed. `chals_by`: a datagram adds to its path's
//! history no challenge that is not a frame of a packet marked, each frame counted once. `chals_fed`: over any call, the packets that
//! the log (`rx_log`) grew by. So a path answers no more challenges than the packets processed on it carried.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use super::path_by::{ev_by, paths_by};
#[cfg(verus_keep_ghost)]
use super::path_heard::{chals, ev_chals, frame_out, path_ev_ok, path_frames, paths_heard, paths_sent, tr, tr_grew};
#[cfg(verus_keep_ghost)]
use super::path_run::{run_may, started_n, val_run, PathVal};
#[cfg(verus_keep_ghost)]
use crate::amp::validated_in;
#[cfg(verus_keep_ghost)]
use crate::path::{past_has, past_push, past_trim, MAX_PAST, PAST_CAP};
#[cfg(verus_keep_ghost)]
use crate::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use crate::conn::{rx_ev_pos, rx_evs_in_order, rx_frame, RxCx, RxRecEv};
#[cfg(verus_keep_ghost)]
use crate::datagram::{out_datagram_len, PathId, SpecOutDatagram, SpecPlain};
#[cfg(verus_keep_ghost)]
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::path::Paths;
#[cfg(verus_keep_ghost)]
use super::path_run::path_ran;
#[cfg(verus_keep_ghost)]
use crate::path::{takes, SpecPath};

verus! {

// ---- Counts.

/// How many PATH_CHALLENGEs with the data `y` arrived, by the history `t`.
pub open spec fn chal_n(t: Seq<AmpEv>, y: Seq<u8>) -> nat
    decreases t.len(),
{
    if t.len() == 0 {
        0
    } else {
        chal_n(t.drop_last(), y) + if t.last() matches AmpEv::Challenged(x) && x@ == y { 1nat } else { 0 }
    }
}

/// How many of the frames `fs` are PATH_CHALLENGEs with the data `y`.
pub open spec fn chal_frames(fs: Seq<SpecFrame>, y: Seq<u8>) -> nat
    decreases fs.len(),
{
    if fs.len() == 0 {
        0
    } else {
        chal_frames(fs.drop_last(), y) + if fs.last() == SpecFrame::PathChallenge(y) { 1nat } else { 0 }
    }
}

/// ... of the packets of `ps` that `took` marks.
pub open spec fn chal_took(ps: Seq<SpecPlain>, took: Seq<bool>, y: Seq<u8>) -> nat
    decreases took.len(),
{
    if took.len() == 0 {
        0
    } else {
        chal_took(ps, took.drop_last(), y) + if took.last() { chal_frames(ps[took.len() - 1].frames, y) } else { 0 }
    }
}

/// ... of the packets of the log `l` that came on path `q`.
pub open spec fn chal_on(l: Seq<RxPkt>, q: PathId, y: Seq<u8>) -> nat
    decreases l.len(),
{
    if l.len() == 0 {
        0
    } else {
        chal_on(l.drop_last(), q, y) + if l.last().path == q { chal_frames(l.last().p.frames, y) } else { 0 }
    }
}

pub open spec fn times(s: Seq<Seq<u8>>, y: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        times(s.drop_last(), y) + if s.last() == y { 1nat } else { 0 }
    }
}

proof fn lemma_times_cat(s: Seq<Seq<u8>>, t: Seq<Seq<u8>>, y: Seq<u8>)
    ensures
        times(s + t, y) == times(s, y) + times(t, y),
    decreases t.len(),
{
    if t.len() == 0 {
        assert(s + t =~= s);
    } else {
        assert((s + t).drop_last() =~= s + t.drop_last());
        lemma_times_cat(s, t.drop_last(), y);
    }
}

proof fn lemma_times_chals(t: Seq<AmpEv>, y: Seq<u8>)
    ensures
        times(chals(t), y) == chal_n(t, y),
    decreases t.len(),
{
    if t.len() > 0 {
        lemma_times_chals(t.drop_last(), y);
        if let AmpEv::Challenged(x) = t.last() {
            assert(chals(t).drop_last() =~= chals(t.drop_last()));
        }
    }
}

/// Nothing new arrived: the count stays.
pub proof fn lemma_chal_quiet(t: Seq<AmpEv>, u: Seq<AmpEv>, y: Seq<u8>)
    requires
        tr_grew(t, u),
        forall|i: int| t.len() <= i < u.len() ==> !((#[trigger] u[i]) is Challenged),
    ensures
        chal_n(u, y) == chal_n(t, y),
    decreases u.len(),
{
    if t.len() == u.len() {
        assert(t =~= u);
    } else {
        lemma_chal_quiet(t, u.drop_last(), y);
    }
}

pub proof fn lemma_frames_more(fs: Seq<SpecFrame>, m: int, n: int, y: Seq<u8>)
    requires
        0 <= m <= n <= fs.len(),
    ensures
        chal_frames(fs.take(m), y) <= chal_frames(fs.take(n), y),
    decreases n,
{
    if m < n {
        lemma_frames_more(fs, m, n - 1, y);
        assert(fs.take(n).drop_last() =~= fs.take(n - 1));
    }
}

/// The events of packet `i`'s frames before `m` are of that many PATH_CHALLENGE frames, no frame twice.
proof fn lemma_evs_frames(evs: Seq<RxRecEv>, ps: Seq<SpecPlain>, i: int, m: int, y: Seq<u8>)
    requires
        0 <= i < ps.len(),
        0 <= m <= ps[i].frames.len(),
        rx_evs_in_order(ps, evs),
        forall|x: int| 0 <= x < evs.len() && (#[trigger] evs[x]) is Challenge ==> rx_ev_pos(ps, evs[x]).0 == i && (rx_ev_pos(ps, evs[x]).1 < m
            || rx_frame(ps, evs[x]->Challenge_0, evs[x]->Challenge_1) is None),
    ensures
        times(ev_chals(evs, ps), y) <= chal_frames(ps[i].frames.take(m), y),
    decreases evs.len(),
{
    if evs.len() > 0 {
        let (d, e, fs) = (evs.drop_last(), evs.last(), ps[i].frames);
        assert(rx_evs_in_order(ps, d)) by {
            assert forall|x: int, z: int| 0 <= x < z < d.len() implies crate::conn::pos_lt(rx_ev_pos(ps, #[trigger] d[x]), rx_ev_pos(ps, #[trigger] d[z])) by {
                assert(d[x] == evs[x] && d[z] == evs[z]);
            }
        }
        assert forall|x: int| 0 <= x < d.len() && (#[trigger] d[x]) is Challenge implies rx_ev_pos(ps, d[x]).0 == i && (rx_ev_pos(ps, d[x]).1 < m
            || rx_frame(ps, d[x]->Challenge_0, d[x]->Challenge_1) is None) by {
            assert(d[x] == evs[x]);
        }
        if e is Challenge && rx_frame(ps, e->Challenge_0, e->Challenge_1) is Some {
            let j = e->Challenge_1 as int;
            assert(evs[evs.len() - 1] == e);
            assert(0 <= j < m);
            assert forall|x: int| 0 <= x < d.len() && (#[trigger] d[x]) is Challenge implies rx_ev_pos(ps, d[x]).0 == i && (rx_ev_pos(ps, d[x]).1 < j
                || rx_frame(ps, d[x]->Challenge_0, d[x]->Challenge_1) is None) by {
                assert(d[x] == evs[x]);
                assert(crate::conn::pos_lt(rx_ev_pos(ps, evs[x]), rx_ev_pos(ps, evs[evs.len() - 1])));
            }
            lemma_evs_frames(d, ps, i, j, y);
            lemma_frames_more(fs, j + 1, m, y);
            assert(fs.take(j + 1).drop_last() =~= fs.take(j));
            assert(fs.take(j + 1).last() == fs[j]);
            if let Some(SpecFrame::PathChallenge(x)) = rx_frame(ps, e->Challenge_0, e->Challenge_1) {
                assert(ev_chals(evs, ps).drop_last() =~= ev_chals(d, ps));
            }
        } else {
            lemma_evs_frames(d, ps, i, m, y);
        }
    }
}

// ---- One datagram.

/// From `a` to `b`, the challenges that arrived on `path` are of the packets that `took` marks.
#[verifier::opaque]
pub open spec fn chals_by(a: Paths, b: Paths, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>) -> bool {
    forall|y: Seq<u8>| #[trigger] chal_n(tr(b, path), y) <= chal_n(tr(a, path), y) + chal_took(ps, took, y)
}

pub proof fn lemma_chals_self(a: Paths, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>)
    ensures
        chals_by(a, a, path, ps, took),
{
    reveal(chals_by);
}

/// The datagram's bytes, and nothing more.
pub proof fn lemma_chals_recv(a: Paths, b: Paths, path: PathId, n: nat, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        tr(b, path) == tr(a, path).push(AmpEv::Recv(n)),
    ensures
        chals_by(a, b, path, ps, took),
{
    reveal(chals_by);
    assert forall|y: Seq<u8>| #[trigger] chal_n(tr(b, path), y) == chal_n(tr(a, path), y) by {
        lemma_chal_quiet(tr(a, path), tr(b, path), y);
    }
}

/// A step that no packet made (`paths_by` of none).
pub proof fn lemma_chals_none(a: Paths, b: Paths, hs: PathId, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        paths_by(a, b, hs, ISet::empty()),
    ensures
        forall|q: PathId, y: Seq<u8>| #[trigger] chal_n(tr(b, q), y) == chal_n(tr(a, q), y),
        chals_by(a, b, path, ps, took),
{
    reveal(paths_by);
    reveal(chals_by);
    assert forall|q: PathId, y: Seq<u8>| #[trigger] chal_n(tr(b, q), y) == chal_n(tr(a, q), y) by {
        assert(tr_grew(tr(a, q), tr(b, q)));
        assert forall|i: int| tr(a, q).len() <= i < tr(b, q).len() implies !((#[trigger] tr(b, q)[i]) is Challenged) by {
            assert(ev_by(tr(b, q)[i], q, hs, ISet::empty()));
        }
        lemma_chal_quiet(tr(a, q), tr(b, q), y);
    }
}

/// `chals_by`, before or after a step that no packet made.
pub proof fn lemma_chals_cat(a: Paths, b: Paths, c: Paths, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        paths_by(a, b, path, ISet::empty()) && chals_by(b, c, path, ps, took) || chals_by(a, b, path, ps, took) && paths_by(b, c, path, ISet::empty()),
    ensures
        chals_by(a, c, path, ps, took),
{
    if paths_by(a, b, path, ISet::empty()) && chals_by(b, c, path, ps, took) {
        lemma_chals_none(a, b, path, path, ps, took);
    } else {
        lemma_chals_none(b, c, path, path, ps, took);
    }
    reveal(chals_by);
    assert forall|y: Seq<u8>| #[trigger] chal_n(tr(c, path), y) <= chal_n(tr(a, path), y) + chal_took(ps, took, y) by {
        assert(chal_n(tr(b, path), y) <= chal_n(tr(b, path), y));
    }
}

/// One packet more, processed or not.
pub proof fn lemma_chals_push(a: Paths, b: Paths, c: Paths, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>, t: bool)
    requires
        took.len() < ps.len(),
        chals_by(a, b, path, ps, took),
        chals_by(b, c, path, seq![ps[took.len() as int]], seq![t]),
    ensures
        chals_by(a, c, path, ps, took.push(t)),
{
    reveal(chals_by);
    assert forall|y: Seq<u8>| #[trigger] chal_n(tr(c, path), y) <= chal_n(tr(a, path), y) + chal_took(ps, took.push(t), y) by {
        assert(chal_n(tr(b, path), y) <= chal_n(tr(a, path), y) + chal_took(ps, took, y));
        reveal_with_fuel(chal_took, 2);
        assert(took.push(t).drop_last() =~= took);
        assert(seq![t].drop_last() =~= Seq::<bool>::empty());
    }
}

/// Packets not processed add none.
pub proof fn lemma_chals_pad(a: Paths, b: Paths, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>, more: Seq<bool>)
    requires
        chals_by(a, b, path, ps, took),
        forall|i: int| 0 <= i < more.len() ==> !#[trigger] more[i],
    ensures
        chals_by(a, b, path, ps, took + more),
    decreases more.len(),
{
    if more.len() == 0 {
        assert(took + more =~= took);
    } else {
        lemma_chals_pad(a, b, path, ps, took, more.drop_last());
        reveal(chals_by);
        assert((took + more).drop_last() =~= took + more.drop_last());
        assert(!more[more.len() - 1]);
    }
}

/// The work of packet `i` alone, the path's admission before it.
pub proof fn lemma_chals_one(a: Paths, b: Paths, evs: Seq<RxRecEv>, hs: PathId, cx: RxCx, i: int)
    requires
        paths_heard(a, b, evs, hs, cx, false),
        rx_evs_in_order(cx.packets, evs),
        forall|x: int| 0 <= x < evs.len() ==> rx_ev_pos(cx.packets, #[trigger] evs[x]).0 == i || evs[x] is AddPath,
    ensures
        chals_by(a, b, cx.path, seq![cx.packets[i]], seq![true]),
{
    reveal(paths_heard);
    reveal(chals_by);
    let ps = cx.packets;
    let (t, u) = (tr(a, cx.path), tr(b, cx.path));
    assert forall|y: Seq<u8>| #[trigger] chal_n(u, y) <= chal_n(t, y) + chal_took(seq![ps[i]], seq![true], y) by {
        lemma_times_chals(t, y);
        lemma_times_chals(u, y);
        lemma_times_cat(chals(t), ev_chals(evs, ps), y);
        reveal_with_fuel(chal_took, 2);
        if 0 <= i < ps.len() {
            let n = ps[i].frames.len() as int;
            assert forall|x: int| 0 <= x < evs.len() && (#[trigger] evs[x]) is Challenge implies rx_ev_pos(ps, evs[x]).0 == i && (rx_ev_pos(ps, evs[x]).1 < n
                || rx_frame(ps, evs[x]->Challenge_0, evs[x]->Challenge_1) is None) by {
            }
            lemma_evs_frames(evs, ps, i, n, y);
            assert(ps[i].frames.take(n) =~= ps[i].frames);
        } else {
            lemma_evs_out(evs, ps, i);
        }
    }
}

/// Events of no packet.
proof fn lemma_evs_out(evs: Seq<RxRecEv>, ps: Seq<SpecPlain>, i: int)
    requires
        !(0 <= i < ps.len()),
        forall|x: int| 0 <= x < evs.len() ==> rx_ev_pos(ps, #[trigger] evs[x]).0 == i || evs[x] is AddPath,
    ensures
        ev_chals(evs, ps) == Seq::<Seq<u8>>::empty(),
    decreases evs.len(),
{
    if evs.len() > 0 {
        let d = evs.drop_last();
        assert forall|x: int| 0 <= x < d.len() implies rx_ev_pos(ps, #[trigger] d[x]).0 == i || d[x] is AddPath by {
            assert(d[x] == evs[x]);
        }
        assert(evs[evs.len() - 1] == evs.last());
        lemma_evs_out(d, ps, i);
    }
}

/// A datagram with no packet brought no challenge.
pub proof fn lemma_chals_nil(a: Paths, b: Paths, evs: Seq<RxRecEv>, hs: PathId, cx: RxCx, first: bool, q: PathId, n: int)
    requires
        paths_heard(a, b, evs, hs, cx, first),
        cx.packets.len() == 0,
        tr(a, q).len() <= n < tr(b, q).len(),
    ensures
        !(tr(b, q)[n] is Challenged),
{
    reveal(paths_heard);
    let (t, u) = (tr(a, q), tr(b, q));
    assert(path_ev_ok(u[n], q, evs, hs, cx));
    if u[n] is Challenged {
        lemma_no_packet(evs, cx.packets);
        assert(chals(u) =~= chals(t));
        lemma_chals_longer(t, u, n);
    }
}

proof fn lemma_no_packet(evs: Seq<RxRecEv>, ps: Seq<SpecPlain>)
    requires
        ps.len() == 0,
    ensures
        ev_chals(evs, ps).len() == 0,
    decreases evs.len(),
{
    if evs.len() > 0 {
        lemma_no_packet(evs.drop_last(), ps);
    }
}

proof fn lemma_chals_longer(t: Seq<AmpEv>, u: Seq<AmpEv>, n: int)
    requires
        tr_grew(t, u),
    ensures
        chals(t).len() <= chals(u).len(),
        t.len() <= n < u.len() && u[n] is Challenged ==> chals(t).len() < chals(u).len(),
    decreases u.len(),
{
    if t.len() == u.len() {
        assert(t =~= u);
    } else {
        lemma_chals_longer(t, u.drop_last(), n);
    }
}

// ---- Any call.

/// From `a` to `b`, the challenges that arrived on each path are of the packets that the log grew by there.
#[verifier::opaque]
pub open spec fn chals_fed(a: SpecConn, b: SpecConn) -> bool {
    forall|q: PathId, y: Seq<u8>| #[trigger] chal_n(tr(b.paths.paths, q), y) <= chal_n(tr(a.paths.paths, q), y) + chal_on(b.rx_log.skip(a.rx_log.len() as int), q, y)
}

pub proof fn lemma_on_cat(l: Seq<RxPkt>, m: Seq<RxPkt>, q: PathId, y: Seq<u8>)
    ensures
        chal_on(l + m, q, y) == chal_on(l, q, y) + chal_on(m, q, y),
    decreases m.len(),
{
    if m.len() == 0 {
        assert(l + m =~= l);
    } else {
        assert((l + m).drop_last() =~= l + m.drop_last());
        lemma_on_cat(l, m.drop_last(), q, y);
    }
}

/// No path's history but what a call that received nothing may do to it.
pub proof fn lemma_chals_still(a: SpecConn, b: SpecConn)
    requires
        forall|q: PathId| tr_grew(tr(a.paths.paths, q), #[trigger] tr(b.paths.paths, q)),
        forall|q: PathId, i: int| tr(a.paths.paths, q).len() <= i < tr(b.paths.paths, q).len() ==> !((#[trigger] tr(b.paths.paths, q)[i]) is Challenged),
    ensures
        chals_fed(a, b),
{
    reveal(chals_fed);
    assert forall|q: PathId, y: Seq<u8>| #[trigger] chal_n(tr(b.paths.paths, q), y) <= chal_n(tr(a.paths.paths, q), y) + chal_on(
        b.rx_log.skip(a.rx_log.len() as int), q, y) by {
        assert(tr_grew(tr(a.paths.paths, q), tr(b.paths.paths, q)));
        lemma_chal_quiet(tr(a.paths.paths, q), tr(b.paths.paths, q), y);
    }
}

pub proof fn lemma_chals_trans(a: SpecConn, b: SpecConn, c: SpecConn)
    requires
        chals_fed(a, b),
        chals_fed(b, c),
        a.rx_log.len() <= b.rx_log.len() <= c.rx_log.len(),
        c.rx_log.take(b.rx_log.len() as int) == b.rx_log,
    ensures
        chals_fed(a, c),
{
    reveal(chals_fed);
    let (x, y0, z) = (a.rx_log.len() as int, b.rx_log.len() as int, c.rx_log);
    let (l, m) = (b.rx_log.skip(x), z.skip(y0));
    assert(z.skip(x) =~= l + m) by {
        assert forall|i: int| 0 <= i < l.len() implies #[trigger] z.skip(x)[i] == l[i] by {
            assert(z.take(y0)[x + i] == b.rx_log[x + i]);
        }
    }
    assert forall|q: PathId, y: Seq<u8>| #[trigger] chal_n(tr(c.paths.paths, q), y) <= chal_n(tr(a.paths.paths, q), y) + chal_on(z.skip(x), q, y) by {
        assert(chal_n(tr(b.paths.paths, q), y) <= chal_n(tr(a.paths.paths, q), y) + chal_on(l, q, y));
        lemma_on_cat(l, m, q, y);
    }
}

/// The packets marked, as the log has them.
proof fn lemma_marked_on(path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>, y: Seq<u8>)
    ensures
        chal_on(crate::rfc_conn::marked_pkts(path, now, sent, ps, took), path, y) == chal_took(ps, took, y),
    decreases took.len(),
{
    if took.len() > 0 {
        let d = took.drop_last();
        lemma_marked_on(path, now, sent, ps, d, y);
        let l = crate::rfc_conn::marked_pkts(path, now, sent, ps, d);
        if took.last() {
            let x = RxPkt { path, now, sent, p: ps[took.len() - 1] };
            assert(l.push(x).drop_last() =~= l);
        }
    }
}

/// A datagram received.
pub proof fn lemma_chals_heard(a: SpecConn, b: SpecConn, evs: Seq<RxRecEv>, hs: PathId, cx: RxCx, now: u64, sent: nat, took: Seq<bool>, first: bool)
    requires
        paths_heard(a.paths.paths, b.paths.paths, evs, hs, cx, first),
        chals_by(a.paths.paths, b.paths.paths, cx.path, cx.packets, took),
        b.rx_log == a.rx_log + crate::rfc_conn::marked_pkts(cx.path, now, sent, cx.packets, took),
    ensures
        chals_fed(a, b),
{
    reveal(paths_heard);
    reveal(chals_by);
    reveal(chals_fed);
    let m = crate::rfc_conn::marked_pkts(cx.path, now, sent, cx.packets, took);
    assert(b.rx_log.skip(a.rx_log.len() as int) =~= m);
    assert forall|q: PathId, y: Seq<u8>| #[trigger] chal_n(tr(b.paths.paths, q), y) <= chal_n(tr(a.paths.paths, q), y) + chal_on(m, q, y) by {
        if q == cx.path {
            lemma_marked_on(q, now, sent, cx.packets, took, y);
        } else {
            let (t, u) = (tr(a.paths.paths, q), tr(b.paths.paths, q));
            assert(tr_grew(t, u));
            assert forall|i: int| t.len() <= i < u.len() implies !((#[trigger] u[i]) is Challenged) by {
                assert(path_ev_ok(u[i], q, evs, hs, cx));
            }
            lemma_chal_quiet(t, u, y);
        }
    }
}

// ---- What is answered.

/// How many PATH_RESPONSEs with the data `y` went out, by the history `t`.
pub open spec fn echo_n(t: Seq<AmpEv>, y: Seq<u8>) -> nat
    decreases t.len(),
{
    if t.len() == 0 {
        0
    } else {
        echo_n(t.drop_last(), y) + if t.last() matches AmpEv::Echoed(x) && x@ == y { 1nat } else { 0 }
    }
}

pub proof fn lemma_echo_grew(t: Seq<AmpEv>, u: Seq<AmpEv>, y: Seq<u8>)
    requires
        tr_grew(t, u),
    ensures
        echo_n(t, y) <= echo_n(u, y),
    decreases u.len(),
{
    if t.len() == u.len() {
        assert(t =~= u);
    } else {
        lemma_echo_grew(t, u.drop_last(), y);
    }
}

/// How many of the responses owed have the data `y`.
spec fn owed_n(r: Seq<[u8; 8]>, y: Seq<u8>) -> nat
    decreases r.len(),
{
    if r.len() == 0 {
        0
    } else {
        owed_n(r.drop_first(), y) + if r[0]@ == y { 1nat } else { 0 }
    }
}

proof fn lemma_owed_push(r: Seq<[u8; 8]>, x: [u8; 8], y: Seq<u8>)
    ensures
        owed_n(r.push(x), y) == owed_n(r, y) + if x@ == y { 1nat } else { 0 },
    decreases r.len(),
{
    reveal_with_fuel(owed_n, 2);
    if r.len() > 0 {
        lemma_owed_push(r.drop_first(), x, y);
        assert(r.push(x).drop_first() =~= r.drop_first().push(x));
    } else {
        assert(r.push(x).drop_first() =~= r);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.2
//# An endpoint MUST NOT send more than one PATH_RESPONSE frame in
//# response to one PATH_CHALLENGE frame; see Section 13.3.
/// A path answers no challenge that did not arrive there, and none twice.
proof fn lemma_echo_run(t: Seq<AmpEv>, y: Seq<u8>)
    requires
        run_may(t),
    ensures
        echo_n(t, y) + owed_n(val_run(t).responses, y) <= chal_n(t, y),
    decreases t.len(),
{
    if t.len() > 0 {
        let d = t.drop_last();
        lemma_echo_run(d, y);
        if let AmpEv::Challenged(x) = t.last() {
            lemma_owed_push(val_run(d).responses, x, y);
        }
    }
}

/// A datagram sent, by the history of its path: it counts the responses of the datagram's packets, and each answers a challenge that
/// arrived there and was not answered before.
#[verifier::spinoff_prover]
pub proof fn lemma_poll_echoes(a: SpecConn, b: SpecConn, d: SpecOutDatagram, now: u64, y: Seq<u8>)
    requires
        super::conn_fed::conn_polled(a, b, Some(d), now),
        super::conn_fed::trs_lawful(b),
        path_frames(d).len() > 0,
    ensures
        d.packets.len() == 1 && d.packets[0].frames == path_frames(d),
        echo_n(tr(b.paths.paths, d.path), y) == echo_n(tr(a.paths.paths, d.path), y) + echo_frames(path_frames(d), y),
        chal_n(tr(b.paths.paths, d.path), y) == chal_n(tr(a.paths.paths, d.path), y),
        forall|i: int| 0 <= i < path_frames(d).len() && #[trigger] path_frames(d)[i] == SpecFrame::PathResponse(y) ==> echo_n(tr(a.paths.paths, d.path), y)
            + echo_frames(path_frames(d).take(i), y) < chal_n(tr(a.paths.paths, d.path), y),
{
    reveal(paths_sent);
    reveal(super::conn_fed::trs_lawful);
    let (t, u, fs) = (tr(a.paths.paths, d.path), tr(b.paths.paths, d.path), path_frames(d));
    let n = out_datagram_len(d);
    lemma_chal_sent(t, u, fs, now, n, fs.len() as int, y);
    assert(u.take((t.len() + fs.len()) as int) =~= u.drop_last());
    assert(fs.take(fs.len() as int) =~= fs);
    assert forall|i: int| 0 <= i < fs.len() && #[trigger] fs[i] == SpecFrame::PathResponse(y) implies echo_n(t, y) + echo_frames(fs.take(i), y) < chal_n(t, y) by {
        lemma_chal_sent(t, u, fs, now, n, i, y);
        let v = u.take((t.len() + i) as int);
        assert(run_may(u));
        super::path_run::lemma_run_prefix(u, (t.len() + i) as int);
        assert(frame_out(u[(t.len() + i) as int], fs[i], now, n));
        lemma_echo_run(v, y);
        let r = val_run(v).responses;
        assert(r.len() > 0 && r[0]@ == y);
        assert(owed_n(r, y) >= 1);
    }
}

/// How many of the frames `fs` are PATH_RESPONSEs with the data `y`.
pub open spec fn echo_frames(fs: Seq<SpecFrame>, y: Seq<u8>) -> nat
    decreases fs.len(),
{
    if fs.len() == 0 {
        0
    } else {
        echo_frames(fs.drop_last(), y) + if fs.last() == SpecFrame::PathResponse(y) { 1nat } else { 0 }
    }
}

proof fn lemma_chal_sent(t: Seq<AmpEv>, u: Seq<AmpEv>, fs: Seq<SpecFrame>, now: u64, n: nat, i: int, y: Seq<u8>)
    requires
        tr_grew(t, u),
        0 <= i <= fs.len(),
        t.len() + fs.len() <= u.len(),
        forall|i: int| 0 <= i < fs.len() ==> frame_out(#[trigger] u[t.len() + i], fs[i], now, n),
    ensures
        echo_n(u.take((t.len() + i) as int), y) == echo_n(t, y) + echo_frames(fs.take(i), y),
        chal_n(u.take((t.len() + i) as int), y) == chal_n(t, y),
    decreases i,
{
    let v = u.take((t.len() + i) as int);
    if i == 0 {
        assert(v =~= t);
    } else {
        lemma_chal_sent(t, u, fs, now, n, i - 1, y);
        assert(v.drop_last() =~= u.take((t.len() + i - 1) as int));
        assert(v.last() == u[t.len() + (i - 1)]);
        assert(frame_out(u[t.len() + (i - 1)], fs[i - 1], now, n));
        assert(fs.take(i).drop_last() =~= fs.take(i - 1));
    }
}

// ---- What is asked.

/// How many PATH_CHALLENGEs with the data `y` went out, by the history `t`.
pub open spec fn asked_n(t: Seq<AmpEv>, y: Seq<u8>) -> nat
    decreases t.len(),
{
    if t.len() == 0 {
        0
    } else {
        asked_n(t.drop_last(), y) + if t.last() matches AmpEv::Asked { data, .. } && data@ == y { 1nat } else { 0 }
    }
}

pub proof fn lemma_asked_quiet(t: Seq<AmpEv>, u: Seq<AmpEv>, y: Seq<u8>)
    requires
        tr_grew(t, u),
    ensures
        asked_n(t, y) <= asked_n(u, y),
    decreases u.len(),
{
    if t.len() == u.len() {
        assert(t =~= u);
    } else {
        lemma_asked_quiet(t, u.drop_last(), y);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
//# PATH_CHALLENGE frames include a different
//# payload each time they are sent.
/// Every challenge sent was started, and none sent twice.
proof fn lemma_asked_run(t: Seq<AmpEv>, y: Seq<u8>)
    requires
        run_may(t),
    ensures
        asked_n(t, y) + if val_run(t).owed && (val_run(t).challenge matches Some(c) && c.0@ == y) { 1nat } else { 0 } <= started_n(t, y),
    decreases t.len(),
{
    if t.len() > 0 {
        lemma_asked_run(t.drop_last(), y);
    }
}

/// A datagram sent, by the history of its path: it counts the datagram's challenges, each started there and not sent before.
#[verifier::spinoff_prover]
pub proof fn lemma_poll_asks(a: SpecConn, b: SpecConn, d: SpecOutDatagram, now: u64, y: Seq<u8>)
    requires
        super::conn_fed::conn_polled(a, b, Some(d), now),
        super::conn_fed::trs_lawful(b),
        path_frames(d).len() > 0,
    ensures
        asked_n(tr(b.paths.paths, d.path), y) == asked_n(tr(a.paths.paths, d.path), y) + chal_frames(path_frames(d), y),
        started_n(tr(b.paths.paths, d.path), y) == started_n(tr(a.paths.paths, d.path), y),
        forall|i: int| 0 <= i < path_frames(d).len() && #[trigger] path_frames(d)[i] == SpecFrame::PathChallenge(y) ==> asked_n(tr(a.paths.paths, d.path), y)
            + chal_frames(path_frames(d).take(i), y) < started_n(tr(b.paths.paths, d.path), y),
{
    reveal(paths_sent);
    reveal(super::conn_fed::trs_lawful);
    let (t, u, fs) = (tr(a.paths.paths, d.path), tr(b.paths.paths, d.path), path_frames(d));
    let n = out_datagram_len(d);
    lemma_asked_sent(t, u, fs, now, n, fs.len() as int, y);
    assert(u.take((t.len() + fs.len()) as int) =~= u.drop_last());
    assert(fs.take(fs.len() as int) =~= fs);
    assert forall|i: int| 0 <= i < fs.len() && #[trigger] fs[i] == SpecFrame::PathChallenge(y) implies asked_n(t, y) + chal_frames(fs.take(i), y) < started_n(u, y) by {
        lemma_asked_sent(t, u, fs, now, n, i, y);
        let v = u.take((t.len() + i) as int);
        assert(run_may(u));
        super::path_run::lemma_run_prefix(u, (t.len() + i) as int);
        assert(frame_out(u[(t.len() + i) as int], fs[i], now, n));
        lemma_asked_run(v, y);
    }
}

proof fn lemma_asked_sent(t: Seq<AmpEv>, u: Seq<AmpEv>, fs: Seq<SpecFrame>, now: u64, n: nat, i: int, y: Seq<u8>)
    requires
        tr_grew(t, u),
        0 <= i <= fs.len(),
        t.len() + fs.len() <= u.len(),
        forall|i: int| 0 <= i < fs.len() ==> frame_out(#[trigger] u[t.len() + i], fs[i], now, n),
    ensures
        asked_n(u.take((t.len() + i) as int), y) == asked_n(t, y) + chal_frames(fs.take(i), y),
        started_n(u.take((t.len() + i) as int), y) == started_n(t, y),
    decreases i,
{
    let v = u.take((t.len() + i) as int);
    if i == 0 {
        assert(v =~= t);
    } else {
        lemma_asked_sent(t, u, fs, now, n, i - 1, y);
        assert(v.drop_last() =~= u.take((t.len() + i - 1) as int));
        assert(v.last() == u[t.len() + (i - 1)]);
        assert(frame_out(u[t.len() + (i - 1)], fs[i - 1], now, n));
        assert(fs.take(i).drop_last() =~= fs.take(i - 1));
    }
}

/// `chals_by` refuses a challenge that no packet processed had.
pub proof fn lemma_chals_by_rejects(a: Paths, b: Paths, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>, y: Seq<u8>)
    requires
        chal_n(tr(b, path), y) > chal_n(tr(a, path), y) + chal_took(ps, took, y),
    ensures
        !chals_by(a, b, path, ps, took),
{
    reveal(chals_by);
}

// ---- The answers that count (RFC 9000 §8.2.3, §8.2.4).

/// The data of the challenges sent, by the history `t`, oldest first.
pub open spec fn asked_data(t: Seq<AmpEv>) -> Seq<Seq<u8>>
    decreases t.len(),
{
    if t.len() == 0 {
        Seq::empty()
    } else {
        asked_data(t.drop_last()) + match t.last() {
            AmpEv::Asked { data, .. } => seq![data@],
            _ => Seq::empty(),
        }
    }
}

/// The data of the PATH_CHALLENGEs of `fs`, in order.
pub open spec fn chal_datas(fs: Seq<SpecFrame>) -> Seq<Seq<u8>>
    decreases fs.len(),
{
    if fs.len() == 0 {
        Seq::empty()
    } else {
        chal_datas(fs.drop_last()) + match fs.last() {
            SpecFrame::PathChallenge(d) => seq![d],
            _ => Seq::empty(),
        }
    }
}

/// What sends no challenge adds none to the data sent.
pub proof fn lemma_asked_same(t: Seq<AmpEv>, u: Seq<AmpEv>)
    requires
        tr_grew(t, u),
        forall|i: int| t.len() <= i < u.len() ==> !(#[trigger] u[i] is Asked),
    ensures
        asked_data(u) == asked_data(t),
    decreases u.len(),
{
    if t.len() == u.len() {
        assert(t =~= u);
    } else {
        assert(!(u[u.len() - 1] is Asked));
        lemma_asked_same(t, u.drop_last());
        assert(asked_data(u) =~= asked_data(u.drop_last()));
    }
}

proof fn lemma_asked_frames(t: Seq<AmpEv>, u: Seq<AmpEv>, fs: Seq<SpecFrame>, now: u64, n: nat, i: int)
    requires
        tr_grew(t, u),
        0 <= i <= fs.len(),
        t.len() + fs.len() <= u.len(),
        forall|i: int| 0 <= i < fs.len() ==> frame_out(#[trigger] u[t.len() + i], fs[i], now, n),
    ensures
        asked_data(u.take((t.len() + i) as int)) == asked_data(t) + chal_datas(fs.take(i)),
    decreases i,
{
    let v = u.take((t.len() + i) as int);
    if i == 0 {
        assert(v =~= t);
        assert(fs.take(0) =~= Seq::<SpecFrame>::empty());
        assert(asked_data(t) + chal_datas(fs.take(0)) =~= asked_data(t));
    } else {
        lemma_asked_frames(t, u, fs, now, n, i - 1);
        assert(v.drop_last() =~= u.take((t.len() + i - 1) as int));
        assert(v.last() == u[t.len() + (i - 1)]);
        assert(frame_out(u[t.len() + (i - 1)], fs[i - 1], now, n));
        assert(fs.take(i).drop_last() =~= fs.take(i - 1));
        assert(asked_data(v) =~= asked_data(t) + chal_datas(fs.take(i)));
    }
}

/// A datagram sent: its path's history has the data of the challenges in its frames, in order, and no other path's has more.
#[verifier::spinoff_prover]
pub proof fn lemma_poll_asked_data(a: SpecConn, b: SpecConn, d: SpecOutDatagram, now: u64)
    requires
        super::conn_fed::conn_polled(a, b, Some(d), now),
    ensures
        asked_data(tr(b.paths.paths, d.path)) == asked_data(tr(a.paths.paths, d.path)) + chal_datas(path_frames(d)),
        forall|q: PathId| q != d.path ==> asked_data(#[trigger] tr(b.paths.paths, q)) == asked_data(tr(a.paths.paths, q)),
{
    reveal(paths_sent);
    let (t, u, fs) = (tr(a.paths.paths, d.path), tr(b.paths.paths, d.path), path_frames(d));
    let n = out_datagram_len(d);
    lemma_asked_frames(t, u, fs, now, n, fs.len() as int);
    assert(fs.take(fs.len() as int) =~= fs);
    assert(u.take((t.len() + fs.len()) as int) =~= u.drop_last());
    assert(u.last() is Sent);
    assert(asked_data(u) =~= asked_data(u.drop_last()));
    assert forall|q: PathId| q != d.path implies asked_data(#[trigger] tr(b.paths.paths, q)) == asked_data(tr(a.paths.paths, q)) by {
        assert(tr(b.paths.paths, q) == tr(a.paths.paths, q));
    }
}

/// A path's state before any answer: the data it keeps are those of the last challenges sent that it waits no longer for.
spec fn past_tail(v: PathVal, s: Seq<Seq<u8>>) -> bool {
    let cur = !v.owed && v.challenge is Some;
    let r = s.len() - if cur { 1int } else { 0int };
    &&& v.owed ==> v.challenge is Some
    &&& cur ==> s.len() > 0 && (v.challenge->0).0@ == s.last()
    // one sent is out: one less is kept
    &&& v.past.len() <= PAST_CAP
    &&& v.past.len() <= r
    &&& cur ==> v.past.len() == if r < MAX_PAST { r } else { MAX_PAST as int }
    // none sent is out: one more is kept
    &&& !cur ==> v.past.len() >= if r < PAST_CAP { r } else { PAST_CAP as int }
    &&& forall|k: int| 0 <= k < v.past.len() ==> (#[trigger] v.past[k]).0@ == s[r - v.past.len() + k]
}

proof fn lemma_push_tail(p: Seq<([u8; 8], bool)>, s: Seq<Seq<u8>>, r: int, e: ([u8; 8], bool))
    requires
        0 <= r < s.len(),
        p.len() <= r,
        p.len() <= PAST_CAP,
        p.len() >= if r < MAX_PAST { r } else { MAX_PAST as int },
        forall|k: int| 0 <= k < p.len() ==> (#[trigger] p[k]).0@ == s[r - p.len() + k],
        e.0@ == s[r],
    ensures
        past_push(p, e).len() == if p.len() < PAST_CAP { p.len() + 1int } else { PAST_CAP as int },
        forall|k: int| 0 <= k < past_push(p, e).len() ==> (#[trigger] past_push(p, e)[k]).0@ == s[r + 1 - past_push(p, e).len() + k],
{
    let q = past_push(p, e);
    assert forall|k: int| 0 <= k < q.len() implies (#[trigger] q[k]).0@ == s[r + 1 - q.len() + k] by {
        if k < q.len() - 1 {
            if p.len() < PAST_CAP {
                assert(q[k] == p[k]);
            } else {
                assert(q[k] == p[k + 1]);
            }
        } else {
            assert(q[k] == e);
        }
    }
}

proof fn lemma_past_tail(t: Seq<AmpEv>)
    requires
        run_may(t),
        !validated_in(t),
    ensures
        past_tail(val_run(t), asked_data(t)),
    decreases t.len(),
{
    if t.len() > 0 {
        let d = t.drop_last();
        assert(!validated_in(d));
        lemma_past_tail(d);
        let (v, s) = (val_run(d), asked_data(d));
        let cur = !v.owed && v.challenge is Some;
        let r = s.len() - if cur { 1int } else { 0int };
        match t.last() {
            AmpEv::Asked { data, padded, now, pto_us } => {
                assert(asked_data(t) =~= s.push(data@));
                let w = val_run(t);
                assert(w.past == past_trim(v.past));
                // one not yet sent was out: all the others were given up
                assert(v.owed);
                assert(r == s.len());
                assert forall|k: int| 0 <= k < w.past.len() implies (#[trigger] w.past[k]).0@ == asked_data(t)[r - w.past.len() + k] by {
                    assert(w.past[k] == v.past[if v.past.len() > MAX_PAST { k + 1 } else { k }]);
                }
            },
            AmpEv::Started { data, now } => {
                assert(asked_data(t) =~= s);
                if cur {
                    let c = v.challenge->0;
                    lemma_push_tail(v.past, s, r, (c.0, c.2));
                }
            },
            AmpEv::Expired { .. } => {
                assert(asked_data(t) =~= s);
                let c = v.challenge->0;
                lemma_push_tail(v.past, s, r, (c.0, c.2));
            },
            _ => {
                assert(!(t.last() is Validated) && !(t.last() is Answered));
                assert(asked_data(t) =~= s);
            },
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.4
//# Endpoints SHOULD abandon path validation based on a timer.
/// The answer that first validates a path has the data of the newest challenge sent on it, or of one of the `MAX_PAST` before it.
pub proof fn lemma_first_answer(t: Seq<AmpEv>, i: int) -> (k: int)
    requires
        run_may(t),
        0 <= i < t.len(),
        t[i] is Answered,
        !validated_in(t.take(i)),
    ensures
        0 <= k < asked_data(t.take(i)).len(),
        asked_data(t.take(i)).len() - 1 - MAX_PAST <= k,
        asked_data(t.take(i))[k] == t[i]->Answered_0@,
{
    let u = t.take(i + 1);
    super::path_run::lemma_run_prefix(t, i + 1);
    assert(u.drop_last() =~= t.take(i));
    assert(u.last() == t[i]);
    let d = t.take(i);
    lemma_past_tail(d);
    let (v, s, x) = (val_run(d), asked_data(d), t[i]->Answered_0);
    if !v.owed && (v.challenge matches Some(c) && c.0 == x) {
        s.len() - 1
    } else {
        assert(past_has(v.past, x));
        let e = if v.past.contains((x, true)) { (x, true) } else { (x, false) };
        let j = choose|j: int| 0 <= j < v.past.len() && v.past[j] == e;
        let r = s.len() - if !v.owed && v.challenge is Some { 1int } else { 0int };
        assert(v.past[j].0@ == s[r - v.past.len() + j]);
        r - v.past.len() + j
    }
}

/// A path that was never validated takes only the data of the newest challenge sent on it, or of one of the `MAX_PAST` before it
/// (RFC 9000 §8.2.4).
pub proof fn lemma_taken_newest(p: SpecPath, x: [u8; 8]) -> (k: int)
    requires
        super::path_run::val_of(p) == val_run(p.amp_trace),
        run_may(p.amp_trace),
        !validated_in(p.amp_trace),
        crate::path::takes(p, x),
    ensures
        0 <= k < asked_data(p.amp_trace).len(),
        asked_data(p.amp_trace).len() - 1 - MAX_PAST <= k,
        asked_data(p.amp_trace)[k] == x@,
{
    lemma_past_tail(p.amp_trace);
    let (v, s) = (val_run(p.amp_trace), asked_data(p.amp_trace));
    if !v.owed && (v.challenge matches Some(c) && c.0 == x) {
        s.len() - 1
    } else {
        assert(past_has(v.past, x));
        let e = if v.past.contains((x, true)) { (x, true) } else { (x, false) };
        let j = choose|j: int| 0 <= j < v.past.len() && v.past[j] == e;
        let r = s.len() - if !v.owed && v.challenge is Some { 1int } else { 0int };
        assert(v.past[j].0@ == s[r - v.past.len() + j]);
        r - v.past.len() + j
    }
}

/// The converse: a path that was never validated takes the data of the newest challenge sent on it and of each of the `MAX_PAST`
/// before it.
pub proof fn lemma_newest_taken(p: SpecPath, k: int) -> (x: [u8; 8])
    requires
        super::path_run::val_of(p) == val_run(p.amp_trace),
        run_may(p.amp_trace),
        !validated_in(p.amp_trace),
        0 <= k < asked_data(p.amp_trace).len(),
        asked_data(p.amp_trace).len() - 1 - MAX_PAST <= k,
    ensures
        x@ == asked_data(p.amp_trace)[k],
        crate::path::takes(p, x),
{
    lemma_past_tail(p.amp_trace);
    let (v, s) = (val_run(p.amp_trace), asked_data(p.amp_trace));
    let cur = !v.owed && v.challenge is Some;
    if cur && k == s.len() - 1 {
        (v.challenge->0).0
    } else {
        let r = s.len() - if cur { 1int } else { 0int };
        let j = k - r + v.past.len();
        assert(0 <= j < v.past.len());
        let e = v.past[j];
        assert(e.0@ == s[r - v.past.len() + j]);
        assert(v.past.contains(e));
        assert(e == (e.0, e.1));
        e.0
    }
}

} // verus!

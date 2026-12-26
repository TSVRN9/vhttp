//! RFC 9000 §8.2.2 over the lives (master clause B10, `frame_ok` of a PATH_RESPONSE): each goes to the address its PATH_CHALLENGE came from,
//! and no challenge is answered twice. quic says it of each path's own history (`chals_by`); here a path is its address: what its history
//! counts as arrived came from there in the life's acts, and what the life sent there it counts as sent (`replies_told`, kept over the
//! run by `amps.rs`). docs/areas/cl-actok.md.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
#[cfg(verus_keep_ghost)]
use crate::{heard::kept, heard_step::act_of};
use crate::lives::*;
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::recs::addrs_grew;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::chals_by::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::*;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{path_frame, path_frames, paths_sent, tr, tr_grew};
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket, SpecPlain};
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::got_pkts;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_link::rx_pkts;
use quictls::glue::TlsCall;

verus! {

// =====================================================================================================================
// Counts
// =====================================================================================================================

/// `times_at`, frame by frame.
pub open spec fn hits(fs: Seq<Fr>, f: SpecFrame, x: Addr) -> nat
    decreases fs.len(),
{
    if fs.len() == 0 {
        0
    } else {
        hits(fs.drop_last(), f, x) + if fs.last().f == f && fs.last().peer == x { 1nat } else { 0 }
    }
}

pub proof fn lemma_hits(fs: Seq<Fr>, f: SpecFrame, x: Addr)
    ensures
        times_at(fs, f, x) == hits(fs, f, x),
    decreases fs.len(),
{
    let g = |y: Fr| y.peer == x;
    reveal(Seq::filter);
    if fs.len() > 0 {
        lemma_hits(fs.drop_last(), f, x);
        let r = fs.drop_last().filter(g);
        if g(fs.last()) {
            assert(fs.filter(g) == r.push(fs.last()));
            assert(r.push(fs.last()).drop_last() =~= r);
        }
    }
}

pub proof fn lemma_hits_cat(a: Seq<Fr>, b: Seq<Fr>, f: SpecFrame, x: Addr)
    ensures
        hits(a + b, f, x) == hits(a, f, x) + hits(b, f, x),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_hits_cat(a, b.drop_last(), f, x);
    }
}

/// One packet's frames.
pub proof fn lemma_hits_frs(k: quic::payload::PacketKind, pn: u64, now: u64, peer: Addr, fs: Seq<SpecFrame>, x: Addr, y: Seq<u8>)
    ensures
        hits(frs(k, pn, now, peer, fs), SpecFrame::PathChallenge(y), x) == if peer == x { chal_frames(fs, y) } else { 0 },
        hits(frs(k, pn, now, peer, fs), SpecFrame::PathResponse(y), x) == if peer == x { echo_frames(fs, y) } else { 0 },
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_hits_frs(k, pn, now, peer, fs.drop_last(), x, y);
        assert(frs(k, pn, now, peer, fs).drop_last() =~= frs(k, pn, now, peer, fs.drop_last()));
    }
}

/// Packets with neither PATH frame.
pub proof fn lemma_hits_none(now: u64, peer: Addr, ps: Seq<SpecOutPacket>, x: Addr, y: Seq<u8>)
    requires
        forall|i: int, j: int| 0 <= i < ps.len() && 0 <= j < ps[i].frames.len() ==> !path_frame(#[trigger] ps[i].frames[j]),
    ensures
        hits(frames_of(now, peer, ps), SpecFrame::PathResponse(y), x) == 0,
        hits(frames_of(now, peer, ps), SpecFrame::PathChallenge(y), x) == 0,
    decreases ps.len(),
{
    if ps.len() > 0 {
        let d = ps.drop_last();
        assert forall|i: int, j: int| 0 <= i < d.len() && 0 <= j < d[i].frames.len() implies !path_frame(#[trigger] d[i].frames[j]) by {
            assert(ps[i].frames[j] == d[i].frames[j]);
        }
        lemma_hits_none(now, peer, d, x, y);
        let p = ps.last();
        assert(ps[ps.len() - 1] == p);
        lemma_hits_frs(p.kind, p.pn, now, peer, p.frames, x, y);
        lemma_no_echo(p.frames, y);
        lemma_hits_cat(frames_of(now, peer, d), frs(p.kind, p.pn, now, peer, p.frames), SpecFrame::PathResponse(y), x);
        lemma_hits_cat(frames_of(now, peer, d), frs(p.kind, p.pn, now, peer, p.frames), SpecFrame::PathChallenge(y), x);
    }
}

proof fn lemma_no_echo(fs: Seq<SpecFrame>, y: Seq<u8>)
    requires
        forall|j: int| 0 <= j < fs.len() ==> !path_frame(#[trigger] fs[j]),
    ensures
        echo_frames(fs, y) == 0,
        chal_frames(fs, y) == 0,
    decreases fs.len(),
{
    if fs.len() > 0 {
        assert(!path_frame(fs[fs.len() - 1]));
        lemma_no_echo(fs.drop_last(), y);
    }
}

/// Acts more only add.
pub proof fn lemma_in_more(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, f: SpecFrame, x: Addr)
    requires
        a.is_prefix_of(b),
    ensures
        hits(frames_in(h, a), f, x) <= hits(frames_in(h, b), f, x),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let d = b.drop_last();
        assert(d.take(a.len() as int) =~= b.take(a.len() as int));
        lemma_in_more(h, a, d, f, x);
        if let Act::Opened { at, p, .. } = b.last() {
            lemma_hits_cat(frames_in(h, d), frs(p.kind, p.pn, time_of(h, b), ev_peer(h[at]), p.frames), f, x);
        } else {
            assert(frames_in(h, b) =~= frames_in(h, d));
        }
    }
}

/// Acts more, none of them a send.
pub proof fn lemma_out_still(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
        forall|i: int| a.len() <= i < b.len() ==> !((#[trigger] b[i]) is Sent),
    ensures
        frames_out(h, b) == frames_out(h, a),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let d = b.drop_last();
        assert(d.take(a.len() as int) =~= b.take(a.len() as int));
        assert forall|i: int| a.len() <= i < d.len() implies !((#[trigger] d[i]) is Sent) by {
            assert(b[i] == d[i]);
        }
        lemma_out_still(h, a, d);
        assert(!(b[b.len() - 1] is Sent));
        assert(frames_out(h, b) =~= frames_out(h, d));
    }
}

// =====================================================================================================================
// The packets of a step
// =====================================================================================================================

/// PATH_CHALLENGE frames with the data `y` among packets.
pub open spec fn chal_pkts(ps: Seq<SpecPlain>, y: Seq<u8>) -> nat
    decreases ps.len(),
{
    if ps.len() == 0 {
        0
    } else {
        chal_pkts(ps.drop_last(), y) + chal_frames(ps.last().frames, y)
    }
}

proof fn lemma_pkts_cat(a: Seq<SpecPlain>, b: Seq<SpecPlain>, y: Seq<u8>)
    ensures
        chal_pkts(a + b, y) == chal_pkts(a, y) + chal_pkts(b, y),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_pkts_cat(a, b.drop_last(), y);
    }
}

/// The packets of a log that all came on `q`.
proof fn lemma_on_path(l: Seq<RxPkt>, q: PathId, y: Seq<u8>)
    requires
        forall|k: int| 0 <= k < l.len() ==> (#[trigger] l[k]).path == q,
    ensures
        chal_on(l, q, y) == chal_pkts(l.map_values(|x: RxPkt| x.p), y),
    decreases l.len(),
{
    if l.len() > 0 {
        lemma_on_path(l.drop_last(), q, y);
        assert(l[l.len() - 1].path == q);
        assert(l.map_values(|x: RxPkt| x.p).drop_last() =~= l.drop_last().map_values(|x: RxPkt| x.p));
    }
}

/// None came on another.
proof fn lemma_off_path(l: Seq<RxPkt>, q: PathId, y: Seq<u8>)
    requires
        forall|k: int| 0 <= k < l.len() ==> (#[trigger] l[k]).path != q,
    ensures
        chal_on(l, q, y) == 0,
    decreases l.len(),
{
    if l.len() > 0 {
        lemma_off_path(l.drop_last(), q, y);
        assert(l[l.len() - 1].path != q);
    }
}

/// The acts of a log's entries from `n` to `k`, of the datagram `h[at]`: the challenges of the packets there.
#[verifier::spinoff_prover]
proof fn lemma_log_hits(h: Seq<Ev>, a: Seq<Act>, log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat, x: Addr, y: Seq<u8>)
    requires
        0 <= n <= k <= log.len(),
        ev_peer(h[at]) == x,
    ensures
        hits(frames_in(h, a + log_acts(log, n, k, at, r, m)), SpecFrame::PathChallenge(y), x) + chal_pkts(got_pkts(log.take(n)), y) == hits(
            frames_in(h, a), SpecFrame::PathChallenge(y), x) + chal_pkts(got_pkts(log.take(k)), y),
    decreases k,
{
    let f = SpecFrame::PathChallenge(y);
    if k == n {
        assert(a + log_acts(log, n, k, at, r, m) =~= a);
    } else {
        lemma_log_hits(h, a, log, n, k - 1, at, r, m, x, y);
        let (xs, ys, e) = (log_acts(log, n, k - 1, at, r, m), log_acts(log, n, k, at, r, m), log[k - 1]);
        assert(log.take(k).drop_last() =~= log.take(k - 1));
        assert(log.take(k).last() == e);
        let g = got_pkts(log.take(k - 1));
        if kept(e) {
            let z = act_of(e, at, r, seen_acts(log, n, e, m));
            assert((a + ys).drop_last() =~= a + xs);
            assert((a + ys).last() == z);
            if let TlsCall::Got { p, .. } = e {
                assert(got_pkts(log.take(k)) =~= g.push(p));
                assert(g.push(p).drop_last() =~= g);
                lemma_hits_frs(p.kind, p.pn, time_of(h, a + ys), x, p.frames, x, y);
                lemma_hits_cat(frames_in(h, a + xs), frs(p.kind, p.pn, time_of(h, a + ys), x, p.frames), f, x);
            } else {
                assert(!(z is Opened));
                assert(frames_in(h, a + ys) =~= frames_in(h, a + xs));
            }
        } else {
            assert(ys == xs);
        }
    }
}

/// The challenges of a step's packets, all on path `p`, are frames that came from its address `x`.
#[verifier::opaque]
pub open spec fn chals_came(h: Seq<Ev>, a: Seq<Act>, a2: Seq<Act>, c: SpecConn, c2: SpecConn, p: PathId, x: Addr) -> bool {
    forall|y: Seq<u8>| hits(frames_in(h, a), SpecFrame::PathChallenge(y), x) + #[trigger] chal_on(c2.rx_log.skip(c.rx_log.len() as int), p, y) <= hits(
        frames_in(h, a2), SpecFrame::PathChallenge(y), x)
}

#[verifier::spinoff_prover]
pub proof fn lemma_chals_came(h: Seq<Ev>, a: Seq<Act>, log: Seq<TlsCall>, log2: Seq<TlsCall>, c: SpecConn, c2: SpecConn, p: PathId, len: nat, x: Addr,
    at: int, r: int, m: nat)
    requires
        log.is_prefix_of(log2),
        rx_pkts(c) == got_pkts(log),
        rx_pkts(c2) == got_pkts(log2),
        conn_fed(c, c2, Some(p), len),
        ev_peer(h[at]) == x,
    ensures
        chals_came(h, a, a + log_acts(log2, log.len() as int, log2.len() as int, at, r, m), c, c2, p, x),
{
    reveal(conn_fed);
    reveal(chals_came);
    let (n, k) = (log.len() as int, log2.len() as int);
    let l = c2.rx_log.skip(c.rx_log.len() as int);
    let ps = l.map_values(|x: RxPkt| x.p);
    assert(log2.take(n) =~= log && log2.take(k) =~= log2);
    assert(rx_pkts(c2) =~= rx_pkts(c) + ps) by {
        assert forall|i: int| 0 <= i < c.rx_log.len() implies #[trigger] c2.rx_log[i] == c.rx_log[i] by {
            assert(c2.rx_log.take(c.rx_log.len() as int)[i] == c.rx_log[i]);
        }
    }
    assert forall|y: Seq<u8>| hits(frames_in(h, a), SpecFrame::PathChallenge(y), x) + #[trigger] chal_on(l, p, y) <= hits(
        frames_in(h, a + log_acts(log2, n, k, at, r, m)), SpecFrame::PathChallenge(y), x) by {
        lemma_log_hits(h, a, log2, n, k, at, r, m, x, y);
        lemma_on_path(l, p, y);
        lemma_pkts_cat(rx_pkts(c), ps, y);
    }
}

// =====================================================================================================================
// One connection
// =====================================================================================================================

/// The paths' histories against the life's acts `a`, by the paths' addresses `m`: a life sent to a path's address no PATH_RESPONSE that
/// the path does not count, and nothing where there is no path; each PATH_CHALLENGE a path counts came from its address.
#[verifier::opaque]
pub open spec fn replies_told(h: Seq<Ev>, a: Seq<Act>, c: SpecConn, m: Map<PathId, Addr>) -> bool {
    &&& forall|p: PathId, y: Seq<u8>| #![trigger echo_n(tr(c.paths.paths, p), y)]
        m.contains_key(p) ==> hits(frames_out(h, a), SpecFrame::PathResponse(y), m[p]) <= echo_n(tr(c.paths.paths, p), y)
    &&& forall|p: PathId, y: Seq<u8>| #![trigger chal_n(tr(c.paths.paths, p), y)]
        m.contains_key(p) ==> chal_n(tr(c.paths.paths, p), y) <= hits(frames_in(h, a), SpecFrame::PathChallenge(y), m[p])
    &&& forall|x: Addr, y: Seq<u8>| (forall|p: PathId| #[trigger] m.contains_key(p) ==> m[p] != x) ==> #[trigger] hits(
        frames_out(h, a), SpecFrame::PathResponse(y), x) == 0
}

pub proof fn lemma_replies_none(h: Seq<Ev>, c: SpecConn, m: Map<PathId, Addr>)
    requires
        forall|p: PathId| (#[trigger] tr(c.paths.paths, p)).len() == 0,
    ensures
        replies_told(h, Seq::empty(), c, m),
{
    reveal(replies_told);
}

/// A step that sends nothing.
#[verifier::spinoff_prover]
pub proof fn lemma_replies_fed(h: Seq<Ev>, a: Seq<Act>, a2: Seq<Act>, c: SpecConn, c2: SpecConn, m: Map<PathId, Addr>, m2: Map<PathId, Addr>, path: Option<PathId>,
    len: nat)
    requires
        replies_told(h, a, c, m),
        conn_fed(c, c2, path, len),
        a.is_prefix_of(a2),
        forall|i: int| a.len() <= i < a2.len() ==> !((#[trigger] a2[i]) is Sent),
        addrs_grew(m, m2),
        forall|p: PathId, q: PathId| #[trigger] m2.contains_key(p) && #[trigger] m2.contains_key(q) && p != q ==> m2[p] != m2[q],
        forall|p: PathId| #[trigger] c.paths.paths.ever(p) ==> m.contains_key(p),
        path matches Some(p) ==> chals_came(h, a, a2, c, c2, p, m2[p]),
    ensures
        replies_told(h, a2, c2, m2),
{
    reveal(replies_told);
    reveal(conn_fed);
    lemma_out_still(h, a, a2);
    let (x, z) = (c.paths.paths, c2.paths.paths);
    let l = c2.rx_log.skip(c.rx_log.len() as int);
    assert forall|p: PathId| m.contains_key(p) implies m2.contains_key(p) && #[trigger] m[p] == m2[p] by {}
    assert forall|q: Addr, y: Seq<u8>| (forall|p: PathId| #[trigger] m2.contains_key(p) ==> m2[p] != q) implies #[trigger] hits(
        frames_out(h, a2), SpecFrame::PathResponse(y), q) == 0 by {
        assert forall|p: PathId| #[trigger] m.contains_key(p) implies m[p] != q by {
            assert(m2.contains_key(p));
        }
        assert(hits(frames_out(h, a), SpecFrame::PathResponse(y), q) == 0);
    }
    assert forall|p: PathId, y: Seq<u8>| m2.contains_key(p) implies hits(frames_out(h, a2), SpecFrame::PathResponse(y), m2[p]) <= #[trigger] echo_n(
        tr(z, p), y) by {
        assert(tr_grew(tr(x, p), tr(z, p)));
        lemma_echo_grew(tr(x, p), tr(z, p), y);
        if m.contains_key(p) {
            assert(hits(frames_out(h, a), SpecFrame::PathResponse(y), m[p]) <= echo_n(tr(x, p), y));
        } else {
            assert forall|q: PathId| #[trigger] m.contains_key(q) implies m[q] != m2[p] by {
                assert(m2.contains_key(q));
            }
            assert(hits(frames_out(h, a), SpecFrame::PathResponse(y), m2[p]) == 0);
        }
    }
    assert forall|p: PathId, y: Seq<u8>| m2.contains_key(p) implies #[trigger] chal_n(tr(z, p), y) <= hits(
        frames_in(h, a2), SpecFrame::PathChallenge(y), m2[p]) by {
        assert(chal_n(tr(z, p), y) <= chal_n(tr(x, p), y) + chal_on(l, p, y)) by {
            reveal(chals_fed);
        }
        assert(chal_n(tr(x, p), y) <= hits(frames_in(h, a), SpecFrame::PathChallenge(y), m2[p])) by {
            if !m.contains_key(p) {
                assert(!x.ever(p));
                assert(tr(x, p).len() == 0);
            }
        }
        if path == Some(p) {
            reveal(chals_came);
            assert(chal_on(l, p, y) >= 0);
        } else {
            assert forall|k: int| 0 <= k < l.len() implies (#[trigger] l[k]).path != p by {
                assert(l[k] == c2.rx_log[k + c.rx_log.len()]);
            }
            lemma_off_path(l, p, y);
            lemma_in_more(h, a, a2, SpecFrame::PathChallenge(y), m2[p]);
        }
    }
}

/// One datagram sent.
#[verifier::spinoff_prover]
pub proof fn lemma_replies_sent(h: Seq<Ev>, a: Seq<Act>, c: SpecConn, c2: SpecConn, m: Map<PathId, Addr>, dg: SpecOutDatagram, at: int, gens: Seq<nat>)
    requires
        replies_told(h, a, c, m),
        conn_polled(c, c2, Some(dg), c2.now),
        trs_lawful(c2),
        m.contains_key(dg.path),
        ev_peer(h[at]) == m[dg.path],
        forall|p: PathId, q: PathId| #[trigger] m.contains_key(p) && #[trigger] m.contains_key(q) && p != q ==> m[p] != m[q],
    ensures
        replies_told(h, a.push(Act::Sent { at, ps: dg.packets, gens }), c2, m),
        echoes_ok(h, a, Act::Sent { at, ps: dg.packets, gens }),
{
    reveal(replies_told);
    let x = Act::Sent { at, ps: dg.packets, gens };
    let (b, ps, p0, fs) = (a.push(x), dg.packets, dg.path, path_frames(dg));
    let (now, to) = (ev_now(h[at]), ev_peer(h[at]));
    let (u, z) = (c.paths.paths, c2.paths.paths);
    assert(b.drop_last() =~= a);
    assert(frames_in(h, b) =~= frames_in(h, a));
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
    let n = |q: Addr, y: Seq<u8>| if fs.len() > 0 && q == to { echo_frames(fs, y) } else { 0 };
    assert forall|q: Addr, y: Seq<u8>| #[trigger] hits(frames_out(h, b), SpecFrame::PathResponse(y), q) == hits(
        frames_out(h, a), SpecFrame::PathResponse(y), q) + n(q, y) by {
        lemma_hits_cat(frames_out(h, a), frames_of(now, to, ps), SpecFrame::PathResponse(y), q);
        if fs.len() > 0 {
            lemma_hits_frs(ps[0].kind, ps[0].pn, now, to, fs, q, y);
        } else {
            lemma_hits_none(now, to, ps, q, y);
        }
    }
    assert forall|p: PathId, y: Seq<u8>| m.contains_key(p) implies hits(frames_out(h, b), SpecFrame::PathResponse(y), m[p]) <= #[trigger] echo_n(
        tr(z, p), y) by {
        assert(hits(frames_out(h, a), SpecFrame::PathResponse(y), m[p]) <= echo_n(tr(u, p), y));
        if p == p0 && fs.len() > 0 {
            lemma_poll_echoes(c, c2, dg, c2.now, y);
        } else {
            assert(tr_grew(tr(u, p), tr(z, p))) by {
                reveal(paths_sent);
            }
            lemma_echo_grew(tr(u, p), tr(z, p), y);
        }
    }
    assert forall|p: PathId, y: Seq<u8>| m.contains_key(p) implies #[trigger] chal_n(tr(z, p), y) <= hits(
        frames_in(h, b), SpecFrame::PathChallenge(y), m[p]) by {
        assert(chal_n(tr(u, p), y) <= hits(frames_in(h, a), SpecFrame::PathChallenge(y), m[p]));
        assert(tr_grew(tr(u, p), tr(z, p))) by {
            reveal(paths_sent);
        }
        assert forall|i: int| tr(u, p).len() <= i < tr(z, p).len() implies !((#[trigger] tr(z, p)[i]) is Challenged) by {
            lemma_sent_event(c, c2, dg, c2.now, p, i);
        }
        lemma_chal_quiet(tr(u, p), tr(z, p), y);
    }
    assert(echoes_ok(h, a, x)) by {
        reveal(echoes_ok);
        assert forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() && (#[trigger] ps[j].frames[i]) is PathResponse implies times_at(
            sent_before(h, a, now, to, ps, j, i), ps[j].frames[i], to) < times_at(
            frames_in(h, a), SpecFrame::PathChallenge(ps[j].frames[i]->PathResponse_0), to) by {
            let y = ps[j].frames[i]->PathResponse_0;
            let f = SpecFrame::PathResponse(y);
            assert(path_frame(ps[j].frames[i]));
            assert(fs.len() > 0);
            assert(j == 0 && fs[i] == f);
            lemma_poll_echoes(c, c2, dg, c2.now, y);
            let (s, e) = (sent_before(h, a, now, to, ps, j, i), frs(ps[j].kind, ps[j].pn, now, to, ps[j].frames.take(i)));
            assert(frames_of(now, to, ps.take(0)) =~= Seq::<Fr>::empty());
            assert(s =~= frames_out(h, a) + e);
            lemma_hits_cat(frames_out(h, a), e, f, to);
            lemma_hits_frs(ps[j].kind, ps[j].pn, now, to, fs.take(i), to, y);
            lemma_hits(s, f, to);
            lemma_hits(frames_in(h, a), SpecFrame::PathChallenge(y), to);
            assert(hits(frames_out(h, a), f, m[p0]) <= echo_n(tr(u, p0), y));
            assert(chal_n(tr(u, p0), y) <= hits(frames_in(h, a), SpecFrame::PathChallenge(y), m[p0]));
        }
    }
}

/// A life with loss recovery's acts too.
#[verifier::spinoff_prover]
pub proof fn lemma_blind_echoes(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        crate::strip::same_life(l, m),
        echoes_kept(h, l),
    ensures
        echoes_kept(h, m),
{
    reveal(echoes_ok);
    assert forall|i: int| 0 <= i < m.acts.len() implies echoes_ok(h, m.acts.take(i), #[trigger] m.acts[i]) by {
        if m.acts[i] is Sent {
            let n = crate::blind::lemma_same_at(h, cfg, l, m, i);
            assert(l.acts[n] == m.acts[i]);
            assert(echoes_ok(h, l.acts.take(n), l.acts[n]));
        }
    }
}

/// A poll adds to a path what went out.
proof fn lemma_sent_event(c: SpecConn, c2: SpecConn, dg: SpecOutDatagram, now: u64, p: PathId, i: int)
    requires
        conn_polled(c, c2, Some(dg), now),
        tr(c.paths.paths, p).len() <= i < tr(c2.paths.paths, p).len(),
    ensures
        !(tr(c2.paths.paths, p)[i] is Challenged),
{
    reveal(paths_sent);
    let (t, u, fs) = (tr(c.paths.paths, p), tr(c2.paths.paths, p), path_frames(dg));
    if p == dg.path && i < t.len() + fs.len() {
        let j = i - t.len();
        assert(quic::api_spec::path_heard::frame_out(u[t.len() + j], fs[j], now, quic::datagram::out_datagram_len(dg)));
    }
}

} // verus!

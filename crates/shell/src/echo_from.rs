//! RFC 9000 §8.2.2 over the lives, path by path: a connection that is open owes on each path no more PATH_RESPONSEs than PATH_CHALLENGEs came
//! from the path's address in the packets its life opened and have no answer there (`master::echoes_due`). quic says it of each call by path
//! (`echoes_fed`, `echoes_out`); a slot's addresses, each path with one of its own, take it to the acts, which know addresses alone.
//! And the other way, by data (`echoes_named`): each PATH_CHALLENGE the acts opened and have not answered (`master::owes_echo`) is
//! still queued on the path of its address.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{addr_free, addrs_apart, lemma_out_idle, unsent_from};
use crate::credit::*;
use crate::echo_told::*;
use crate::recs::addrs_grew;
use crate::master::*;
use crate::opened_from::fresh_from;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::*;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::v_count_ch;
#[cfg(verus_keep_ghost)]
use quic::api_spec::echoes::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{path_frame, path_frames, paths_sent};
#[cfg(verus_keep_ghost)]
use quic::conn::owed_ch;
use quic::datagram::{PathId, SpecOutDatagram, SpecPlain};
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::path::MAX_RESPONSES;
#[cfg(verus_keep_ghost)]
use quic::rfc_conn::marked_pkts;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_credit::plain_frames;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_link::rx_pkts;

verus! {

/// Connection `c`, if it is open, with the addresses `m`: on a path it owes no more answers than the acts `a` leave open to its address, on
/// one it has no address of none; and no other address has had an answer too many.
#[verifier::opaque]
pub open spec fn echoes_by(h: Seq<Ev>, a: Seq<Act>, c: SpecConn, m: Map<PathId, Addr>) -> bool {
    c.v_phase_spec() is Open ==> {
        &&& forall|p: PathId| #[trigger] owed_ch(c, p) <= if m.contains_key(p) { echoes_due(h, a, m[p]) } else { 0 }
        &&& forall|x: Addr| addr_free(m, x) ==> 0 <= #[trigger] echoes_due(h, a, x)
        &&& echoes_named(h, a, c, m)
    }
}

/// The path of address `to` has still to echo `y`.
pub open spec fn queued_at(c: SpecConn, m: Map<PathId, Addr>, to: Addr, y: Seq<u8>) -> bool {
    exists|p: PathId| #[trigger] m.contains_key(p) && m[p] == to && to_echo(c, p, y)
}

/// Each challenge the acts opened and have not answered is queued on the path it came on; and no queue is past its bound.
#[verifier::opaque]
pub open spec fn echoes_named(h: Seq<Ev>, a: Seq<Act>, c: SpecConn, m: Map<PathId, Addr>) -> bool {
    &&& forall|p: PathId| #[trigger] owed_ch(c, p) <= MAX_RESPONSES
    &&& forall|n: int, y: Seq<u8>| #[trigger] owes_echo(h, a, n, y) ==> queued_at(c, m, ev_peer(h[a[n]->Opened_at]), y)
}

/// The same of the one path `p`, whose address is `x`.
#[verifier::opaque]
pub open spec fn echoes_at(h: Seq<Ev>, a: Seq<Act>, c: SpecConn, p: PathId, x: Addr) -> bool {
    owed_ch(c, p) <= echoes_due(h, a, x)
}

/// The acts from the `n`th on sent nothing, and each packet they opened came from `x`.
#[verifier::opaque]
pub open spec fn only_from(h: Seq<Ev>, a: Seq<Act>, n: int, x: Addr) -> bool {
    forall|i: int| n <= i < a.len() ==> !((#[trigger] a[i]) is Sent) && (a[i] is Opened ==> ev_peer(h[a[i]->Opened_at]) == x)
}

// ---- counts --------------------------------------------------------------------------------------------------------------

/// The PATH_CHALLENGE frames of `fs` from `x`, and the PATH_RESPONSE frames to it.
pub open spec fn asks_of(fs: Seq<Fr>, x: Addr) -> int {
    fs.filter(|y: Fr| y.peer == x && y.f is PathChallenge).len() as int
}

pub open spec fn answers_of(fs: Seq<Fr>, x: Addr) -> int {
    fs.filter(|y: Fr| y.peer == x && y.f is PathResponse).len() as int
}

proof fn lemma_due(h: Seq<Ev>, a: Seq<Act>, x: Addr)
    ensures
        echoes_due(h, a, x) == asks_of(frames_in(h, a), x) - answers_of(frames_out(h, a), x),
{
}

/// The frames `g`, all of the address `y`, after `f`.
proof fn lemma_asks_cat(f: Seq<Fr>, g: Seq<Fr>, x: Addr, y: Addr)
    requires
        forall|i: int| 0 <= i < g.len() ==> (#[trigger] g[i]).peer == y,
    ensures
        asks_of(f + g, x) == asks_of(f, x) + if x == y { v_count_ch(bare(g)) as int } else { 0 },
    decreases g.len(),
{
    reveal(Seq::filter);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_count_ch(bare(g));
    if g.len() == 0 {
        assert(f + g =~= f);
    } else {
        let e = g.drop_last();
        assert forall|i: int| 0 <= i < e.len() implies (#[trigger] e[i]).peer == y by {
            assert(e[i] == g[i]);
        }
        lemma_asks_cat(f, e, x, y);
        assert((f + g).drop_last() =~= f + e);
        assert((f + g).last() == g[g.len() - 1]);
        assert(bare(g).drop_last() =~= bare(e));
    }
}

proof fn lemma_answers_cat(f: Seq<Fr>, g: Seq<Fr>, x: Addr, y: Addr)
    requires
        forall|i: int| 0 <= i < g.len() ==> (#[trigger] g[i]).peer == y,
    ensures
        answers_of(f + g, x) == answers_of(f, x) + if x == y { resp_n(bare(g)) } else { 0 },
    decreases g.len(),
{
    reveal(Seq::filter);
    if g.len() == 0 {
        assert(f + g =~= f);
    } else {
        let e = g.drop_last();
        assert forall|i: int| 0 <= i < e.len() implies (#[trigger] e[i]).peer == y by {
            assert(e[i] == g[i]);
        }
        lemma_answers_cat(f, e, x, y);
        assert((f + g).drop_last() =~= f + e);
        assert((f + g).last() == g[g.len() - 1]);
        assert(bare(g).drop_last() =~= bare(e));
    }
}

proof fn lemma_peer_of(now: u64, to: Addr, ps: Seq<quic::datagram::SpecOutPacket>)
    ensures
        forall|i: int| 0 <= i < frames_of(now, to, ps).len() ==> (#[trigger] frames_of(now, to, ps)[i]).peer == to,
    decreases ps.len(),
{
    if ps.len() > 0 {
        lemma_peer_of(now, to, ps.drop_last());
    }
}

// ---- acts ----------------------------------------------------------------------------------------------------------------

/// The frames received by acts that opened packets from `x` alone.
proof fn lemma_in_more(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, x: Addr, y: Addr)
    requires
        a.is_prefix_of(b),
        only_from(h, b, a.len() as int, x),
    ensures
        asks_of(frames_in(h, b), y) == asks_of(frames_in(h, a), y) + if y == x { v_count_ch(bare(frames_in(h, b))) - v_count_ch(bare(frames_in(h, a))) } else { 0 },
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let q = b.drop_last();
        assert(a.is_prefix_of(q)) by {
            assert(q.take(a.len() as int) =~= b.take(a.len() as int));
        }
        assert(only_from(h, q, a.len() as int, x)) by {
            reveal(only_from);
            assert forall|i: int| a.len() <= i < q.len() implies !((#[trigger] q[i]) is Sent) && (q[i] is Opened ==> ev_peer(h[q[i]->Opened_at]) == x) by {
                assert(q[i] == b[i]);
            }
        }
        lemma_in_more(h, a, q, x, y);
        if let Act::Opened { at, p, .. } = b.last() {
            assert(ev_peer(h[at]) == x) by {
                reveal(only_from);
                assert(b[b.len() - 1] is Opened);
            }
            let (f, g) = (frames_in(h, q), frs(p.kind, p.pn, time_of(h, b), ev_peer(h[at]), p.frames));
            assert(frames_in(h, b) == f + g);
            lemma_asks_cat(f, g, y, x);
            lemma_bare_cat(f, g);
            lemma_count_app(bare(f), bare(g));
        } else {
            assert(frames_in(h, b) =~= frames_in(h, q));
        }
    }
}

/// What acts that opened packets from `x` alone, and sent nothing, leave open.
pub proof fn lemma_due_more(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, x: Addr, y: Addr)
    requires
        a.is_prefix_of(b),
        only_from(h, b, a.len() as int, x),
    ensures
        echoes_due(h, b, y) == echoes_due(h, a, y) + if y == x { v_count_ch(bare(frames_in(h, b))) - v_count_ch(bare(frames_in(h, a))) } else { 0 },
{
    lemma_in_more(h, a, b, x, y);
    assert(unsent_from(b, a.len() as int)) by {
        reveal(only_from);
    }
    lemma_out_idle(h, a, b);
    lemma_due(h, a, y);
    lemma_due(h, b, y);
}

proof fn lemma_log_one(a: Seq<RxPkt>, b: Seq<RxPkt>, q: PathId)
    requires
        a.is_prefix_of(b),
    ensures
        0 <= log_ch(b, q) - log_ch(a, q) <= ch_all(b) - ch_all(a),
        (forall|i: int| a.len() <= i < b.len() ==> (#[trigger] b[i]).path != q) ==> log_ch(b, q) == log_ch(a, q),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let c = b.drop_last();
        assert(a.is_prefix_of(c)) by {
            assert(c.take(a.len() as int) =~= b.take(a.len() as int));
        }
        lemma_log_one(a, c, q);
        assert(b.last() == b[b.len() - 1]);
        if forall|i: int| a.len() <= i < b.len() ==> (#[trigger] b[i]).path != q {
            assert forall|i: int| a.len() <= i < c.len() implies (#[trigger] c[i]).path != q by {
                assert(c[i] == b[i]);
            }
        }
    }
}

// ---- the connection's steps ----------------------------------------------------------------------------------------------

/// A connection on which nothing came yet.
pub proof fn lemma_by_none(h: Seq<Ev>, c: SpecConn, m: Map<PathId, Addr>)
    requires
        forall|q: PathId| #[trigger] owed_ch(c, q) == 0,
    ensures
        echoes_by(h, Seq::empty(), c, m),
{
    reveal(echoes_by);
    reveal(echoes_named);
    reveal(Seq::filter);
    assert forall|x: Addr| #[trigger] echoes_due(h, Seq::<Act>::empty(), x) == 0 by {
        assert(frames_in(h, Seq::<Act>::empty()) =~= Seq::empty());
        assert(frames_out(h, Seq::<Act>::empty()) =~= Seq::empty());
    }
}

/// The total of the challenges the acts opened is that of the log.
proof fn lemma_total(h: Seq<Ev>, a: Seq<Act>, l: Seq<RxPkt>)
    requires
        bare(frames_in(h, a)) == plain_frames(l.map_values(|x: RxPkt| x.p)),
    ensures
        v_count_ch(bare(frames_in(h, a))) == ch_all(l),
{
    lemma_count_log(l);
}

/// A step that sends nothing, by one path: what it owes there grew by what came there.
pub proof fn lemma_at_fed(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, c: SpecConn, c2: SpecConn, p: PathId, x: Addr)
    requires
        echoes_at(h, a, c, p, x),
        echoes_fed(c, c2),
        c2.v_phase_spec() is Open,
        c.rx_log.is_prefix_of(c2.rx_log),
        a.is_prefix_of(b),
        only_from(h, b, a.len() as int, x),
        bare(frames_in(h, a)) == plain_frames(rx_pkts(c)),
        bare(frames_in(h, b)) == plain_frames(rx_pkts(c2)),
    ensures
        echoes_at(h, b, c2, p, x),
{
    reveal(echoes_at);
    reveal(echoes_fed);
    lemma_due_more(h, a, b, x, x);
    lemma_total(h, a, c.rx_log);
    lemma_total(h, b, c2.rx_log);
    lemma_log_one(c.rx_log, c2.rx_log, p);
    assert(owed_ch(c2, p) <= owed_ch(c, p) + log_ch(c2.rx_log, p) - log_ch(c.rx_log, p));
}

/// A step that sends nothing: `path`, if any, has the address that its packets came from.
#[verifier::spinoff_prover]
pub proof fn lemma_by_fed(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, c: SpecConn, c2: SpecConn, path: Option<PathId>, len: nat, m: Map<PathId, Addr>, m2: Map<PathId, Addr>)
    requires
        echoes_by(h, a, c, m),
        conn_fed(c, c2, path, len),
        fresh_from(h, a, b, c, c2, path, m2),
        unsent_from(b, a.len() as int),
        addrs_grew(m, m2),
        addrs_apart(m2),
        bare(frames_in(h, a)) == plain_frames(rx_pkts(c)),
        bare(frames_in(h, b)) == plain_frames(rx_pkts(c2)),
    ensures
        echoes_by(h, b, c2, m2),
{
    if !(c2.v_phase_spec() is Open) {
        reveal(echoes_by);
        return;
    }
    let (l, l2) = (c.rx_log, c2.rx_log);
    assert(echoes_fed(c, c2) && l.is_prefix_of(l2) && forall|i: int| l.len() <= i < l2.len() ==> path == Some((#[trigger] l2[i]).path)) by {
        reveal(conn_fed);
    }
    assert(c.v_phase_spec() is Open) by {
        reveal(echoes_fed);
    }
    let x: Addr = if path is Some && m2.contains_key(path->0) { m2[path->0] } else { arbitrary() };
    assert(a.is_prefix_of(b)) by {
        reveal(fresh_from);
    }
    assert(only_from(h, b, a.len() as int, x)) by {
        reveal(fresh_from);
        reveal(only_from);
    }
    lemma_total(h, a, l);
    lemma_total(h, b, l2);
    assert forall|p: PathId| #[trigger] owed_ch(c2, p) <= if m2.contains_key(p) { echoes_due(h, b, m2[p]) } else { 0 } by {
        reveal(echoes_by);
        reveal(echoes_fed);
        lemma_log_one(l, l2, p);
        assert(owed_ch(c2, p) <= owed_ch(c, p) + log_ch(l2, p) - log_ch(l, p));
        assert(owed_ch(c, p) <= if m.contains_key(p) { echoes_due(h, a, m[p]) } else { 0 });
        if path != Some(p) {
            assert(log_ch(l2, p) == log_ch(l, p));
        } else if l2.len() > l.len() {
            assert(m2.contains_key(p)) by {
                reveal(fresh_from);
            }
        } else {
            assert(l2 =~= l);
        }
        if m2.contains_key(p) {
            lemma_due_more(h, a, b, x, m2[p]);
            if !m.contains_key(p) {
                lemma_free_new(m, m2, p);
                assert(0 <= echoes_due(h, a, m2[p]));
            }
        }
    }
    assert forall|y: Addr| addr_free(m2, y) implies 0 <= #[trigger] echoes_due(h, b, y) by {
        reveal(echoes_by);
        lemma_due_more(h, a, b, x, y);
        lemma_log_one(l, l2, 0);
        assert(addr_free(m, y)) by {
            assert forall|r: PathId| #[trigger] m.contains_key(r) implies m[r] != y by {
                assert(m2.contains_key(r) && m2[r] == m[r]);
            }
        }
        assert(0 <= echoes_due(h, a, y));
    }
    assert(echoes_named(h, b, c2, m2)) by {
        assert(echoes_named(h, a, c, m)) by {
            reveal(echoes_by);
        }
        assert(holds_fed(c, c2)) by {
            reveal(echoes_fed);
        }
        assert forall|i: int| a.len() <= i < b.len() && (#[trigger] b[i]) is Opened implies (path matches Some(p) && m2.contains_key(p) && m2[p] == ev_peer(
            h[b[i]->Opened_at])) by {
            reveal(fresh_from);
        }
        lemma_named_fed(h, a, b, c, c2, path, m, m2);
    }
    reveal(echoes_by);
}

proof fn lemma_resp_some(fs: Seq<SpecFrame>)
    ensures
        resp_n(fs) >= 0,
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_resp_some(fs.drop_last());
    }
}

/// A frame of the packet that act `n` opened, past the frames of the first `k` acts.
proof fn lemma_frame_past(h: Seq<Ev>, b: Seq<Act>, k: int, n: int, f: SpecFrame) -> (i: int)
    requires
        0 <= k <= n < b.len(),
        b[n] matches Act::Opened { p, .. } && p.frames.contains(f),
    ensures
        frames_in(h, b.take(k)).len() <= i < frames_in(h, b).len(),
        frames_in(h, b)[i].f == f,
    decreases b.len(),
{
    let q = b.drop_last();
    if n < q.len() {
        assert(q[n] == b[n]);
        assert(q.take(k) =~= b.take(k));
        let i = lemma_frame_past(h, q, k, n, f);
        assert(frames_in(h, b)[i] == frames_in(h, q)[i]);
        i
    } else {
        lemma_in_longer(h, b.take(k), q);
        let at = b[n]->Opened_at;
        let p = b[n]->Opened_p;
        let g = frs(p.kind, p.pn, time_of(h, b), ev_peer(h[at]), p.frames);
        assert(frames_in(h, b) == frames_in(h, q) + g);
        let j = p.frames.index_of(f);
        let i = frames_in(h, q).len() + j;
        assert(frames_in(h, b)[i] == g[j]);
        i
    }
}

proof fn lemma_in_longer(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        a.len() <= b.len(),
        a =~= b.take(a.len() as int),
    ensures
        frames_in(h, a).len() <= frames_in(h, b).len(),
    decreases b.len(),
{
    if a.len() < b.len() {
        let q = b.drop_last();
        assert(a =~= q.take(a.len() as int));
        lemma_in_longer(h, a, q);
    } else {
        assert(a =~= b);
    }
}

/// A frame past those of the packets of `l`, among those of the longer log `l2`, is of a packet logged since.
proof fn lemma_logged_past(l: Seq<RxPkt>, l2: Seq<RxPkt>, i: int) -> (k: int)
    requires
        l.is_prefix_of(l2),
        plain_frames(l.map_values(|x: RxPkt| x.p)).len() <= i < plain_frames(l2.map_values(|x: RxPkt| x.p)).len(),
    ensures
        l.len() <= k < l2.len(),
        l2[k].p.frames.contains(plain_frames(l2.map_values(|x: RxPkt| x.p))[i]),
    decreases l2.len(),
{
    if l.len() == l2.len() {
        assert(l =~= l2);
        arbitrary()
    } else {
        let e = l2.drop_last();
        assert(l.is_prefix_of(e)) by {
            assert(e.take(l.len() as int) =~= l2.take(l.len() as int));
        }
        let (ps, qs) = (l2.map_values(|x: RxPkt| x.p), e.map_values(|x: RxPkt| x.p));
        assert(ps.drop_last() =~= qs);
        if i < plain_frames(qs).len() {
            let k = lemma_logged_past(l, e, i);
            assert(e[k] == l2[k]);
            assert(plain_frames(ps)[i] == plain_frames(qs)[i]);
            k
        } else {
            let k = l2.len() - 1;
            let j = i - plain_frames(qs).len();
            assert(l2[k].p.frames[j] == plain_frames(ps)[i]);
            k
        }
    }
}

/// Acts that sent nothing owe an answer that the earlier ones owed, or one to a challenge they opened.
proof fn lemma_owes_before(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, n: int, y: Seq<u8>)
    requires
        a.is_prefix_of(b),
        owes_echo(h, b, n, y),
        n < a.len(),
    ensures
        owes_echo(h, a, n, y),
        a[n] == b[n],
{
    assert(a[n] == b[n]);
    assert forall|k: int| n < k < a.len() implies ((#[trigger] a[k]) matches Act::Sent { at, ps, .. } ==> ev_peer(h[at]) != ev_peer(
        h[a[n]->Opened_at]) || times_in(frames_of(0, ev_peer(h[at]), ps), SpecFrame::PathResponse(y)) == 0) by {
        assert(a[k] == b[k]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_named_fed(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, c: SpecConn, c2: SpecConn, path: Option<PathId>, m: Map<PathId, Addr>, m2: Map<PathId, Addr>)
    requires
        echoes_named(h, a, c, m),
        holds_fed(c, c2),
        c.rx_log.is_prefix_of(c2.rx_log),
        forall|i: int| c.rx_log.len() <= i < c2.rx_log.len() ==> path == Some((#[trigger] c2.rx_log[i]).path),
        a.is_prefix_of(b),
        forall|i: int| a.len() <= i < b.len() && (#[trigger] b[i]) is Opened ==> (path matches Some(p) && m2.contains_key(p) && m2[p] == ev_peer(
            h[b[i]->Opened_at])),
        addrs_grew(m, m2),
        bare(frames_in(h, a)) == plain_frames(rx_pkts(c)),
        bare(frames_in(h, b)) == plain_frames(rx_pkts(c2)),
    ensures
        echoes_named(h, b, c2, m2),
{
    reveal(echoes_named);
    reveal(holds_fed);
    assert forall|p: PathId| #[trigger] owed_ch(c2, p) <= MAX_RESPONSES by {
        assert(owed_ch(c, p) <= MAX_RESPONSES);
    }
    assert forall|n: int, y: Seq<u8>| #[trigger] owes_echo(h, b, n, y) implies queued_at(c2, m2, ev_peer(h[b[n]->Opened_at]), y) by {
        if n < a.len() {
            lemma_owes_before(h, a, b, n, y);
            let to = ev_peer(h[b[n]->Opened_at]);
            assert(queued_at(c, m, to, y));
            let p = choose|p: PathId| #[trigger] m.contains_key(p) && m[p] == to && to_echo(c, p, y);
            assert(owed_ch(c, p) <= MAX_RESPONSES);
            assert(to_echo(c2, p, y));
            assert(m2.contains_key(p) && m2[p] == to);
        } else {
            let f = SpecFrame::PathChallenge(y);
            assert(b[n] is Opened);
            let i = lemma_frame_past(h, b, a.len() as int, n, f);
            assert(b.take(a.len() as int) =~= a);
            assert(bare(frames_in(h, a)).len() == frames_in(h, a).len());
            assert(bare(frames_in(h, b))[i] == f);
            let k = lemma_logged_past(c.rx_log, c2.rx_log, i);
            let p = c2.rx_log[k].path;
            assert(path == Some(p));
            assert(c2.rx_log[k].p.frames.contains(f));
            assert(owed_ch(c, p) <= MAX_RESPONSES);
            assert(to_echo(c2, p, y));
            assert(m2.contains_key(p) && m2[p] == ev_peer(h[b[n]->Opened_at]));
        }
    }
}

/// What a PATH frame of a datagram is among: the frames of its packets.
proof fn lemma_carries(now: u64, to: Addr, d: SpecOutDatagram, f: SpecFrame)
    requires
        path_frames(d).contains(f),
    ensures
        times_in(frames_of(now, to, d.packets), f) > 0,
{
    let fs = d.packets[0].frames;
    assert(d.packets.len() == 1 && path_frames(d) == fs);
    let g = frames_of(now, to, d.packets);
    assert(frames_of(now, to, d.packets.drop_last()) =~= Seq::empty());
    assert(d.packets.last() == d.packets[0]);
    let i = fs.index_of(f);
    assert(g[i].f == f);
    lemma_times_has(g, i);
}

proof fn lemma_times_has(g: Seq<Fr>, i: int)
    requires
        0 <= i < g.len(),
    ensures
        times_in(g, g[i].f) > 0,
    decreases g.len(),
{
    if i < g.len() - 1 {
        assert(g.drop_last()[i] == g[i]);
        lemma_times_has(g.drop_last(), i);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_named_sent(h: Seq<Ev>, a: Seq<Act>, x: Act, c: SpecConn, c2: SpecConn, d: SpecOutDatagram, m: Map<PathId, Addr>)
    requires
        echoes_named(h, a, c, m),
        holds_out(c, c2, Some(d)),
        forall|p: PathId| #[trigger] owed_ch(c2, p) <= owed_ch(c, p),
        x is Sent,
        x->Sent_ps == d.packets,
        addrs_apart(m),
        m.contains_key(d.path),
        ev_peer(h[x->Sent_at]) == m[d.path],
    ensures
        echoes_named(h, a.push(x), c2, m),
{
    reveal(echoes_named);
    reveal(holds_out);
    let b = a.push(x);
    assert forall|p: PathId| #[trigger] owed_ch(c2, p) <= MAX_RESPONSES by {
        assert(owed_ch(c, p) <= MAX_RESPONSES);
    }
    assert forall|n: int, y: Seq<u8>| #[trigger] owes_echo(h, b, n, y) implies queued_at(c2, m, ev_peer(h[b[n]->Opened_at]), y) by {
        assert(b[n] is Opened);
        assert(n < a.len());
        assert(a.is_prefix_of(b)) by {
            assert(b.take(a.len() as int) =~= a);
        }
        lemma_owes_before(h, a, b, n, y);
        let to = ev_peer(h[b[n]->Opened_at]);
        assert(queued_at(c, m, to, y));
        let p = choose|p: PathId| #[trigger] m.contains_key(p) && m[p] == to && to_echo(c, p, y);
        if !to_echo(c2, p, y) {
            let f = SpecFrame::PathResponse(y);
            assert(d.path == p && path_frames(d).contains(f));
            lemma_carries(0, to, d, f);
            assert(b[a.len() as int] == x);
            assert(times_in(frames_of(0, ev_peer(h[x->Sent_at]), x->Sent_ps), f) == 0);
        }
    }
}

/// The address of a new path was no other's.
proof fn lemma_free_new(m: Map<PathId, Addr>, m2: Map<PathId, Addr>, p: PathId)
    requires
        addrs_grew(m, m2),
        addrs_apart(m2),
        m2.contains_key(p),
        !m.contains_key(p),
    ensures
        addr_free(m, m2[p]),
{
    assert forall|r: PathId| #[trigger] m.contains_key(r) implies m[r] != m2[p] by {
        assert(m2.contains_key(r) && m2[r] == m[r]);
    }
}

/// One datagram sent, to the address of its path.
#[verifier::spinoff_prover]
pub proof fn lemma_by_sent(h: Seq<Ev>, a: Seq<Act>, x: Act, c: SpecConn, c2: SpecConn, d: SpecOutDatagram, m: Map<PathId, Addr>)
    requires
        echoes_by(h, a, c, m),
        conn_polled(c, c2, Some(d), c2.now),
        x is Sent,
        x->Sent_ps == d.packets,
        addrs_apart(m),
        m.contains_key(d.path),
        ev_peer(h[x->Sent_at]) == m[d.path],
    ensures
        echoes_by(h, a.push(x), c2, m),
{
    let e = h[x->Sent_at];
    let (f, g) = (frames_out(h, a), frames_of(ev_now(e), ev_peer(e), d.packets));
    let b = a.push(x);
    assert(b.drop_last() =~= a);
    assert(frames_out(h, b) == f + g);
    assert(frames_in(h, b) =~= frames_in(h, a));
    assert(path_frames(d).len() > 0 || forall|i: int, j: int|
        0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() ==> !path_frame(#[trigger] d.packets[i].frames[j])) by {
        reveal(paths_sent);
    }
    lemma_resp_dgram(ev_now(e), ev_peer(e), d);
    lemma_peer_of(ev_now(e), ev_peer(e), d.packets);
    assert forall|y: Addr| #[trigger] echoes_due(h, b, y) == echoes_due(h, a, y) - if y == m[d.path] { resp_n(path_frames(d)) } else { 0 } by {
        lemma_answers_cat(f, g, y, ev_peer(e));
        lemma_due(h, a, y);
        lemma_due(h, b, y);
    }
    reveal(echoes_by);
    reveal(echoes_out);
    if c2.v_phase_spec() is Open {
        assert(c.v_phase_spec() is Open);
        assert forall|p: PathId| #[trigger] owed_ch(c2, p) <= owed_ch(c, p) by {
            assert(owed_ch(c2, p) + resp_on(Some(d), p) <= owed_ch(c, p));
            lemma_resp_some(path_frames(d));
        }
        lemma_named_sent(h, a, x, c, c2, d, m);
        assert forall|p: PathId| #[trigger] owed_ch(c2, p) <= if m.contains_key(p) { echoes_due(h, b, m[p]) } else { 0 } by {
            assert(owed_ch(c2, p) + resp_on(Some(d), p) <= owed_ch(c, p));
            if m.contains_key(p) && p != d.path {
                assert(m[p] != m[d.path]);
            }
        }
        assert forall|y: Addr| addr_free(m, y) implies 0 <= #[trigger] echoes_due(h, b, y) by {
            assert(m[d.path] != y);
            assert(0 <= echoes_due(h, a, y));
        }
    }
}

// ---- at a datagram -------------------------------------------------------------------------------------------------------

/// The path that the shell gives the address `x`.
pub proof fn lemma_by_at(h: Seq<Ev>, a: Seq<Act>, c: SpecConn, m: Map<PathId, Addr>, p: PathId, x: Addr)
    requires
        echoes_by(h, a, c, m),
        c.v_phase_spec() is Open,
        if m.contains_key(p) { m[p] == x } else { addr_free(m, x) },
    ensures
        echoes_at(h, a, c, p, x),
{
    reveal(echoes_by);
    reveal(echoes_at);
    assert(owed_ch(c, p) <= if m.contains_key(p) { echoes_due(h, a, m[p]) } else { 0 });
}

/// In the midst of a datagram from `x`: `b` goes on from `a`, sent nothing, and opened the packets that `u` marks. What the connection owes on the path,
/// and what those packets brought, is no more than `b` leaves open to `x`.
#[verifier::spinoff_prover]
pub proof fn lemma_echo_at(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, c: SpecConn, path: PathId, x: Addr, t: u64, s: nat, ps: Seq<SpecPlain>, u: Seq<bool>)
    requires
        echoes_at(h, a, c, path, x),
        a.is_prefix_of(b),
        only_from(h, b, a.len() as int, x),
        crate::closing_frame::took(h, a, c.rx_log),
        crate::closing_frame::took(h, b, c.rx_log + marked_pkts(path, t, s, ps, u)),
    ensures
        owed_ch(c, path) + quic::api_spec::refusals::took_ch(ps, u) <= echoes_due(h, b, x),
{
    reveal(echoes_at);
    let rx = c.rx_log + marked_pkts(path, t, s, ps, u);
    lemma_due_more(h, a, b, x, x);
    lemma_ch_app(c.rx_log, path, t, s, ps, u);
    lemma_in_raw(h, a);
    lemma_in_raw(h, b);
    lemma_total(h, a, c.rx_log);
    lemma_total(h, b, rx);
}

pub proof fn lemma_only_take(h: Seq<Ev>, b: Seq<Act>, n: int, x: Addr, k: int)
    requires
        only_from(h, b, n, x),
        0 <= n,
        0 <= k <= b.len(),
    ensures
        only_from(h, b.take(k), n, x),
{
    reveal(only_from);
    assert forall|i: int| n <= i < b.take(k).len() implies !((#[trigger] b.take(k)[i]) is Sent) && (b.take(k)[i] is Opened ==> ev_peer(h[b.take(k)[i]->Opened_at]) == x) by {
        assert(b.take(k)[i] == b[i]);
    }
}

} // verus!

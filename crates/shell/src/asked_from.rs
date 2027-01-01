//! RFC 9000 §8.2.3 over the lives, path by path: while a connection is open, a PATH_CHALLENGE that it waits on went to the path's address in
//! a datagram of its life, and no packet the life opened since answers it (`master::asks_open`). quic says it of each call by path
//! (`asks_fed`, `asks_out`), a slot's addresses take it to the acts. So a connection that ends because its path did not answer in time says
//! which challenge, and one whose client had answered cannot (`master::asked_path`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{addrs_apart, asked_to, unsent_from};
use crate::credit::*;
use crate::master::*;
use crate::opened_from::fresh_from;
use crate::recs::addrs_grew;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::*;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use quic::api_spec::echoes::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::path_frames;
use quic::datagram::{PathId, SpecOutDatagram, SpecPlain};
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_credit::plain_frames;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_link::rx_pkts;

verus! {

/// The acts `a` sent a challenge with the data `d` to `x`, which waits.
#[verifier::opaque]
pub open spec fn waits_at(h: Seq<Ev>, a: Seq<Act>, d: Seq<u8>, x: Addr) -> bool {
    exists|i: int| #[trigger] asks_open(h, a, i, d, x)
}

/// Each challenge that connection `c`, if it is open, waits on went to the path's address and waits by the acts `a` too.
#[verifier::opaque]
pub open spec fn asks_by(h: Seq<Ev>, a: Seq<Act>, c: SpecConn, m: Map<PathId, Addr>) -> bool {
    c.v_phase_spec() is Open ==> forall|p: PathId, d: [u8; 8]| #[trigger] asked_out(c, p, d) ==> m.contains_key(p) && waits_at(h, a, d@, m[p])
}

// ---- acts ----------------------------------------------------------------------------------------------------------------

proof fn lemma_asks_more(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, i: int, d: Seq<u8>, x: Addr)
    requires
        a.is_prefix_of(b),
        asks_at(h, a, i, d, x),
    ensures
        asks_at(h, b, i, d, x),
{
    assert(b[i] == a[i]);
}

proof fn lemma_else_more(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, d: Seq<u8>, x: Addr)
    requires
        a.is_prefix_of(b),
        asks_else(h, a, d, x),
    ensures
        asks_else(h, b, d, x),
{
    let (n, y) = choose|n: int, y: Addr| y != x && #[trigger] asks_at(h, a, n, d, y);
    lemma_asks_more(h, a, b, n, d, y);
}

/// Acts that open no answer leave it waiting.
pub proof fn lemma_open_more(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, i: int, d: Seq<u8>, x: Addr)
    requires
        a.is_prefix_of(b),
        asks_open(h, a, i, d, x),
        (exists|n: int| a.len() <= n < b.len() && answered_by(#[trigger] b[n], d)) ==> asks_else(h, b, d, x),
    ensures
        asks_open(h, b, i, d, x),
{
    lemma_asks_more(h, a, b, i, d, x);
    if answered_since(b, i, d) {
        let n = choose|n: int| i < n < b.len() && answered_by(#[trigger] b[n], d);
        if n < a.len() {
            assert(a[n] == b[n]);
            assert(answered_since(a, i, d));
            lemma_else_more(h, a, b, d, x);
        }
    }
}

pub proof fn lemma_waits_more(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, d: Seq<u8>, x: Addr)
    requires
        a.is_prefix_of(b),
        waits_at(h, a, d, x),
        (exists|n: int| a.len() <= n < b.len() && answered_by(#[trigger] b[n], d)) ==> asks_else(h, b, d, x),
    ensures
        waits_at(h, b, d, x),
{
    reveal(waits_at);
    let i = choose|i: int| #[trigger] asks_open(h, a, i, d, x);
    lemma_open_more(h, a, b, i, d, x);
}

/// A challenge sent is among the frames sent.
pub proof fn lemma_asks_frame(h: Seq<Ev>, a: Seq<Act>, i: int, d: Seq<u8>, x: Addr)
    requires
        asks_at(h, a, i, d, x),
    ensures
        asked_to(h, a, d, x),
    decreases a.len(),
{
    let q = a.drop_last();
    if i < q.len() {
        assert(q[i] == a[i]);
        lemma_asks_frame(h, q, i, d, x);
        let (f, g) = (frames_out(h, q), frames_out(h, a));
        let k = choose|k: int| 0 <= k < f.len() && (#[trigger] f[k]).peer == x && f[k].f == SpecFrame::PathChallenge(d);
        assert(g[k] == f[k]);
    } else {
        let (at, ps) = (a[i]->Sent_at, a[i]->Sent_ps);
        let j = choose|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).frames.contains(SpecFrame::PathChallenge(d));
        let k = lemma_frame_there(ev_now(h[at]), x, ps, j, SpecFrame::PathChallenge(d));
        assert(frames_out(h, a)[frames_out(h, q).len() + k] == frames_of(ev_now(h[at]), x, ps)[k]);
    }
}

pub proof fn lemma_frame_there(now: u64, to: Addr, ps: Seq<quic::datagram::SpecOutPacket>, j: int, f: SpecFrame) -> (k: int)
    requires
        0 <= j < ps.len(),
        ps[j].frames.contains(f),
    ensures
        0 <= k < frames_of(now, to, ps).len(),
        frames_of(now, to, ps)[k].peer == to,
        frames_of(now, to, ps)[k].f == f,
    decreases ps.len(),
{
    let q = ps.drop_last();
    if j < q.len() {
        assert(q[j] == ps[j]);
        lemma_frame_there(now, to, q, j, f)
    } else {
        frames_of(now, to, q).len() + ps[j].frames.index_of(f)
    }
}

// ---- the log -------------------------------------------------------------------------------------------------------------

/// A frame beyond those of the first packets is one of a later packet.
proof fn lemma_frame_pkt(l: Seq<RxPkt>, n: int, k: int) -> (i: int)
    requires
        0 <= n <= l.len(),
        plain_frames(l.take(n).map_values(|x: RxPkt| x.p)).len() <= k < plain_frames(l.map_values(|x: RxPkt| x.p)).len(),
    ensures
        n <= i < l.len(),
        l[i].p.frames.contains(plain_frames(l.map_values(|x: RxPkt| x.p))[k]),
    decreases l.len(),
{
    let ps = l.map_values(|x: RxPkt| x.p);
    if n == l.len() {
        assert(l.take(n) =~= l);
        n
    } else {
        let q = l.drop_last();
        assert(ps.drop_last() =~= q.map_values(|x: RxPkt| x.p));
        assert(q.take(n) =~= l.take(n));
        let f = plain_frames(ps.drop_last());
        if k < f.len() {
            let i = lemma_frame_pkt(q, n, k);
            assert(q[i] == l[i]);
            i
        } else {
            assert(ps.last().frames[k - f.len()] == plain_frames(ps)[k]);
            l.len() - 1
        }
    }
}

/// The frames of a packet opened by an act from `m` on lie beyond those of the first `m` acts.
proof fn lemma_frame_act(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, n: int, f: SpecFrame) -> (k: int)
    requires
        a.is_prefix_of(b),
        a.len() <= n < b.len(),
        b[n] is Opened,
        b[n]->Opened_p.frames.contains(f),
    ensures
        frames_in(h, a).len() <= k < frames_in(h, b).len(),
        frames_in(h, b)[k].f == f,
    decreases b.len(),
{
    let q = b.drop_last();
    if n < q.len() {
        assert(q[n] == b[n]);
        assert(q.take(a.len() as int) =~= b.take(a.len() as int));
        let k = lemma_frame_act(h, a, q, n, f);
        assert(frames_in(h, b)[k] == frames_in(h, q)[k]);
        k
    } else {
        assert(q.take(a.len() as int) =~= a);
        lemma_in_len(h, a, q);
        frames_in(h, q).len() + b[n]->Opened_p.frames.index_of(f)
    }
}

proof fn lemma_in_len(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
    ensures
        frames_in(h, a).len() <= frames_in(h, b).len(),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        assert(b.drop_last().take(a.len() as int) =~= b.take(a.len() as int));
        lemma_in_len(h, a, b.drop_last());
    }
}

/// A frame of a datagram's packets is a frame of one of them.
pub(crate) proof fn lemma_frame_in(now: u64, to: Addr, ps: Seq<quic::datagram::SpecOutPacket>, k: int) -> (j: int)
    requires
        0 <= k < frames_of(now, to, ps).len(),
    ensures
        0 <= j < ps.len(),
        ps[j].frames.contains(frames_of(now, to, ps)[k].f),
        frames_of(now, to, ps)[k].peer == to,
    decreases ps.len(),
{
    let q = ps.drop_last();
    if k < frames_of(now, to, q).len() {
        let j = lemma_frame_in(now, to, q, k);
        assert(q[j] == ps[j]);
        j
    } else {
        let i = k - frames_of(now, to, q).len();
        assert(ps.last().frames[i] == frames_of(now, to, ps)[k].f);
        ps.len() - 1
    }
}

/// A challenge among the frames sent to an address went with an act that was sent there.
proof fn lemma_asked_act(h: Seq<Ev>, a: Seq<Act>, d: Seq<u8>, x: Addr)
    requires
        asked_to(h, a, d, x),
    ensures
        exists|n: int| #[trigger] asks_at(h, a, n, d, x),
    decreases a.len(),
{
    let f = frames_out(h, a);
    let k = choose|k: int| 0 <= k < f.len() && (#[trigger] f[k]).peer == x && f[k].f == SpecFrame::PathChallenge(d);
    let q = a.drop_last();
    if k < frames_out(h, q).len() {
        assert(frames_out(h, q)[k] == f[k]);
        lemma_asked_act(h, q, d, x);
        let n = choose|n: int| #[trigger] asks_at(h, q, n, d, x);
        assert(q.is_prefix_of(a));
        lemma_asks_more(h, q, a, n, d, x);
    } else {
        let (at, ps) = (a.last()->Sent_at, a.last()->Sent_ps);
        let j = lemma_frame_in(ev_now(h[at]), ev_peer(h[at]), ps, k - frames_out(h, q).len());
        assert(asks_at(h, a, a.len() - 1, d, x));
    }
}

/// What a path of a connection sent among its newest, an act sent to its address (`asks::asks_told`).
proof fn lemma_path_asked(h: Seq<Ev>, a: Seq<Act>, c: SpecConn, m: Map<PathId, Addr>, r: PathId, d: [u8; 8])
    requires
        crate::asks::asks_told(h, a, c, m),
        c.paths.paths.wf(),
        c.paths.paths.has(r),
        quic::path::recent(c.paths.paths.path(r), d),
    ensures
        m.contains_key(r),
        exists|n: int| #[trigger] asks_at(h, a, n, d@, m[r]),
{
    let ps = c.paths.paths;
    ps.lemma_wf();
    ps.lemma_val(r);
    assert(ps.has(r) && ps.ever(r));
    quic::path::lemma_recent_sent(ps.path(r), d);
    assert(quic::api_spec::path_heard::tr(ps, r) == ps.path(r).amp_trace);
    assert(quic::api_spec::chals_by::asked_data(quic::api_spec::path_heard::tr(ps, r)).len() > 0);
    assert(m.contains_key(r)) by {
        reveal(crate::asks::asks_told);
    }
    crate::counted::lemma_counted_path(h, a, c, m, r, d);
    let s = asks_sent_to(h, a, m[r]);
    let k = choose|k: int| 0 <= k < s.len() && s.len() - 1 - quic::path::MAX_PAST <= k && (#[trigger] s[k]).0 == d@ && (false ==> s[k].1);
    crate::counted::lemma_asks_frames(h, a, m[r], k);
    lemma_asked_act(h, a, d@, m[r]);
}

/// An act that opens an answer has it in the log.
proof fn lemma_answer_logged(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, l: Seq<RxPkt>, l2: Seq<RxPkt>, n: int, d: Seq<u8>) -> (i: int)
    requires
        a.is_prefix_of(b),
        l.is_prefix_of(l2),
        bare(frames_in(h, a)) == plain_frames(l.map_values(|x: RxPkt| x.p)),
        bare(frames_in(h, b)) == plain_frames(l2.map_values(|x: RxPkt| x.p)),
        a.len() <= n < b.len(),
        answered_by(b[n], d),
    ensures
        l.len() <= i < l2.len(),
        answers(l2[i], d),
{
    let k = lemma_frame_act(h, a, b, n, SpecFrame::PathResponse(d));
    assert(l2.take(l.len() as int) == l);
    assert(bare(frames_in(h, a)).len() == frames_in(h, a).len());
    assert(bare(frames_in(h, b))[k] == SpecFrame::PathResponse(d));
    lemma_frame_pkt(l2, l.len() as int, k)
}

// ---- the connection's steps ----------------------------------------------------------------------------------------------

/// A connection that asked nothing yet.
pub proof fn lemma_asks_none(h: Seq<Ev>, a: Seq<Act>, c: SpecConn, m: Map<PathId, Addr>)
    requires
        forall|p: PathId, d: [u8; 8]| !#[trigger] asked_out(c, p, d),
    ensures
        asks_by(h, a, c, m),
{
    reveal(asks_by);
}

/// A step that sends nothing.
pub proof fn lemma_asks_on(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, c: SpecConn, c2: SpecConn, path: Option<PathId>, len: nat, m: Map<PathId, Addr>, m2: Map<PathId, Addr>)
    requires
        asks_by(h, a, c, m),
        crate::asks::asks_told(h, a, c, m),
        forall|i: PathId, d: [u8; 8]| c2.rx_log.len() > c.rx_log.len() && #[trigger] asked_out(c, i, d) ==> c.paths.paths.wf(),
        conn_fed(c, c2, path, len),
        a.is_prefix_of(b),
        addrs_grew(m, m2),
        addrs_apart(m2),
        bare(frames_in(h, a)) == plain_frames(rx_pkts(c)),
        bare(frames_in(h, b)) == plain_frames(rx_pkts(c2)),
    ensures
        asks_by(h, b, c2, m2),
{
    if c2.v_phase_spec() is Open {
        assert(c.v_phase_spec() is Open && asks_fed(c, c2)) by {
            reveal(conn_fed);
            reveal(echoes_fed);
        }
        assert forall|p: PathId, d: [u8; 8]| #[trigger] asked_out(c2, p, d) implies m2.contains_key(p) && waits_at(h, b, d@, m2[p]) by {
            reveal(asks_fed);
            assert(asked_out(c, p, d));
            assert(m.contains_key(p) && waits_at(h, a, d@, m[p])) by {
                reveal(asks_by);
            }
            assert(m2.contains_key(p) && m2[p] == m[p]);
            if exists|n: int| a.len() <= n < b.len() && answered_by(#[trigger] b[n], d@) {
                let n = choose|n: int| a.len() <= n < b.len() && answered_by(#[trigger] b[n], d@);
                let i = lemma_answer_logged(h, a, b, c.rx_log, c2.rx_log, n, d@);
                assert(answers(c2.rx_log[i], d@));
                assert(asked_too(c, p, d));
                // another path sent the same data: it went to that path's address
                let r = choose|r: PathId| r != p && #[trigger] c.paths.paths.has(r) && quic::path::recent(c.paths.paths.path(r), d);
                lemma_path_asked(h, a, c, m, r, d);
                assert(m2.contains_key(r) && m2[r] == m[r]);
                assert(m[r] != m[p]);
                let e = choose|e: int| #[trigger] asks_at(h, a, e, d@, m[r]);
                lemma_asks_more(h, a, b, e, d@, m[r]);
                assert(asks_else(h, b, d@, m[p]));
            }
            lemma_waits_more(h, a, b, d@, m[p]);
        }
    }
    reveal(asks_by);
}

/// One datagram sent, to the address of its path.
pub proof fn lemma_asks_sent(h: Seq<Ev>, a: Seq<Act>, x: Act, c: SpecConn, c2: SpecConn, dg: SpecOutDatagram, m: Map<PathId, Addr>)
    requires
        asks_by(h, a, c, m),
        c2.v_phase_spec() is Open ==> c.v_phase_spec() is Open,
        echoes_out(c, c2, Some(dg)),
        x is Sent,
        x->Sent_ps == dg.packets,
        m.contains_key(dg.path),
        ev_peer(h[x->Sent_at]) == m[dg.path],
    ensures
        asks_by(h, a.push(x), c2, m),
{
    let b = a.push(x);
    assert(b.take(a.len() as int) =~= a);
    if c2.v_phase_spec() is Open {
        assert forall|p: PathId, d: [u8; 8]| #[trigger] asked_out(c2, p, d) implies m.contains_key(p) && waits_at(h, b, d@, m[p]) by {
            reveal(echoes_out);
            reveal(asks_out);
            assert(b[a.len() as int] == x);
            if asked_out(c, p, d) {
                assert(m.contains_key(p) && waits_at(h, a, d@, m[p])) by {
                    reveal(asks_by);
                }
                lemma_waits_more(h, a, b, d@, m[p]);
            } else {
                let n = a.len() as int;
                assert(path_frames(dg).contains(SpecFrame::PathChallenge(d@)));
                assert(dg.packets[0].frames.contains(SpecFrame::PathChallenge(d@)));
                assert(asks_at(h, b, n, d@, m[p]));
                assert(asks_open(h, b, n, d@, m[p]));
                reveal(waits_at);
            }
        }
    }
    reveal(asks_by);
}

} // verus!

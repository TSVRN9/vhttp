//! Which frame's loss pass lost a packet (`master::loser`, the second arm of `lost_together`; RFC 9002 B.8): the first frame at which the
//! acts judge it lost, so that two packets of one `loser` were lost at one frame, by one pass.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::fated::{aloft, mid};
use crate::master::*;
use crate::theorem::*;
use quic::api::recovery::sp;
use quic::api_spec::ld_run::LdState;
use quic::datagram::PathId;

verus! {

/// What the frames decided stays.
pub proof fn lemma_fate_stays(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, m: int, x: Pkt)
    requires
        fate(h, cfg, l, q, o, n, x) is Some,
        0 <= n <= m <= o->Opened_p.frames.len(),
    ensures
        fate(h, cfg, l, q, o, m, x) == fate(h, cfg, l, q, o, n, x),
    decreases m - n,
{
    if n < m {
        lemma_fate_stays(h, cfg, l, q, o, n, m - 1, x);
    }
}

/// One frame alone declares a packet.
pub proof fn lemma_one_frame(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, x: Pkt, m: int, n: int)
    requires
        lost_by_frame(h, cfg, l, q, o, x, m),
        lost_by_frame(h, cfg, l, q, o, x, n),
    ensures
        m == n,
{
    if m < n {
        lemma_fate_stays(h, cfg, l, q, o, m, n - 1, x);
    } else if n < m {
        lemma_fate_stays(h, cfg, l, q, o, n, m - 1, x);
    }
}

/// So the frame that declared it is the statement's `loser`.
pub proof fn lemma_loser_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, i: int, x: Pkt, m: int)
    requires
        latest_opened(a.take(n)) == Some(i),
        lost_by_frame(h, cfg, l, a.take(n).take(i), a.take(n)[i], x, m),
    ensures
        loser(h, cfg, l, a, n, x) == Some(m),
{
    let b = a.take(n);
    let (q, o) = (b.take(i), b[i]);
    lemma_fate_stays(h, cfg, l, q, o, m, o->Opened_p.frames.len() as int, x);
    let c = choose|c: int| #[trigger] lost_by_frame(h, cfg, l, q, o, x, c);
    lemma_one_frame(h, cfg, l, q, o, x, c, m);
}

/// Packets of one `loser` were declared by that frame.
pub proof fn lemma_loser_frame(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Pkt) -> (o: (int, int))
    requires
        0 <= n <= a.len(),
        loser(h, cfg, l, a, n, x) is Some,
        // it was not lost before the last packet opened
        latest_opened(a.take(n)) matches Some(i) ==> !is_lost(a.take(n).take(i), x.k, x.pn),
    ensures
        latest_opened(a.take(n)) == Some(o.0),
        o.1 == loser(h, cfg, l, a, n, x)->0,
        lost_by_frame(h, cfg, l, a.take(n).take(o.0), a.take(n)[o.0], x, o.1),
{
    let b = a.take(n);
    let i = latest_opened(b)->0;
    let (q, p) = (b.take(i), b[i]);
    let m = lemma_first_frame(h, cfg, l, q, p, p->Opened_p.frames.len() as int, x);
    let c = choose|c: int| #[trigger] lost_by_frame(h, cfg, l, q, p, x, c);
    (i, c)
}

/// A packet that the frames declare lost, and that nothing had before them, one of them does.
pub proof fn lemma_first_frame(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, x: Pkt) -> (m: int)
    requires
        fate(h, cfg, l, q, o, n, x) == Some(true),
        0 <= n <= o->Opened_p.frames.len(),
        fate(h, cfg, l, q, o, 0, x) != Some(true),
    ensures
        lost_by_frame(h, cfg, l, q, o, x, m),
    decreases n,
{
    if n > 0 && fate(h, cfg, l, q, o, n - 1, x) == Some(true) {
        lemma_first_frame(h, cfg, l, q, o, n - 1, x)
    } else {
        n
    }
}

/// A packet in flight where frame `m` begins, that the frame's pass lost, is its.
pub proof fn lemma_in_flight(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, m: int, s: LdState, z: PathId, to: Addr, i: int)
    requires
        0 < m <= o->Opened_p.frames.len(),
        mid(h, cfg, l, q, o, m - 1, s, z, to),
        0 <= i < pkts(h, q).len(),
        pkts(h, q)[i].k == o->Opened_p.kind,
        pkts(h, q)[i].counts,
        aloft(s.fl[sp(o->Opened_p.kind)], pkts(h, q)[i], z),
        fate(h, cfg, l, q, o, m, pkts(h, q)[i]) == Some(true),
    ensures
        lost_by_frame(h, cfg, l, q, o, pkts(h, q)[i], m),
{
    reveal(mid);
}

} // verus!

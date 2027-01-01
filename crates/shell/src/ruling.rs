//! What the acts acknowledge and lose is what the model says (`master::fated`; RFC 9002 A.7, §6.1; master clause B7): each `Acked` act is of a
//! packet that the last packet opened acknowledged, each `Lost` one of a packet it did not; and once recovery did its frames' steps, nothing that
//! it decided is left undone (`master::settled`). A packet that leaves later has a number that no frame read before names (`risen`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::doomed::*;
use crate::fated::*;
use crate::home_ack::lemma_opened_tops;
use crate::decided::*;
use crate::late::*;
use crate::master::*;
use crate::strip::is_rec;
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::sp;
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fold::{detects, Fate};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::ld_ok;
use quic::ack::SpecAck;
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;

#[allow(unused_imports)]
use quic::api_spec::conn_api::SpecPathRtt;

verus! {

/// Space `k` is not discarded.
#[verifier::opaque]
pub open spec fn held(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind) -> bool {
    !discarded(h, cfg, l, a, k)
}

/// The act `y` after `a` acknowledges or loses what the last packet opened did; and before it is a packet or a clock's reading, nothing
/// that the last one decided is left (`over`). Only acts of recovery came since that packet (`fresh`). A loss that it did not decide has
/// another reason (`late::slack`), by the round trip to `at`. The window grows for no packet of a space discarded.
pub open spec fn ruled_as(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: Addr, a: Seq<Act>, y: Act) -> bool {
    match y {
        Act::Acked { k, pn } => !decided(a, k, pn) ==> fresh(a) && forall|j: int| #[trigger] known(h, a, k, pn, j) ==> fated(h, cfg, l, a, pkts(h, a)[j])
            == Some(false),
        Act::Lost { k, pn, est, mad } => !decided(a, k, pn) ==> forall|j: int| #[trigger] known(h, a, k, pn, j) ==> est == est_lost(h, cfg, l, a, pkts(h, a)[j], at) && mad == their_mad(tls(h, cfg, l, a).1) && fated(h, cfg, l, a, pkts(h, a)[j]) != Some(
            false,
        ) && (fated(h, cfg, l, a, pkts(h, a)[j]) is Some ==> fresh(a)) && (fated(h, cfg, l, a, pkts(h, a)[j]) is None ==> slack(
            h,
            cfg,
            l,
            at,
            a,
            k,
            pn,
        )),
        Act::Tick { .. } | Act::Opened { .. } | Act::Sent { .. } => over(h, cfg, l, a),
        Act::Counted { k, grow, .. } => grow ==> held(h, cfg, l, a, k),
        _ => true,
    }
}

/// Since the last packet opened, only recovery acted.
pub open spec fn fresh(a: Seq<Act>) -> bool {
    exists|q: int| 0 <= q < a.len() && (#[trigger] a[q]) is Opened && forall|v: int| q < v < a.len() ==> is_rec(#[trigger] a[v])
}

/// Packet `j` sent is `pn` of `k`, and counts.
pub open spec fn known(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, pn: u64, j: int) -> bool {
    0 <= j < pkts(h, a).len() && pkts(h, a)[j].k == k && pkts(h, a)[j].pn == pn && pkts(h, a)[j].counts
}

/// Every act of `a`.
#[verifier::opaque]
pub open spec fn all_ruled(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: Addr, a: Seq<Act>) -> bool {
    forall|m: int| 0 <= m < a.len() ==> ruled_as(h, cfg, l, at, a.take(m), #[trigger] a[m])
}

/// The last packet opened decided nothing that no act says.
#[verifier::opaque]
pub open spec fn over(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|j: int| 0 <= j < pkts(h, a).len() && (#[trigger] pkts(h, a)[j]).counts && !decided(a, pkts(h, a)[j].k, pkts(h, a)[j].pn)
        ==> fated(h, cfg, l, a, pkts(h, a)[j]) is None
}

pub open spec fn rulings(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: Addr, a: Seq<Act>) -> bool {
    all_ruled(h, cfg, l, at, a) && over(h, cfg, l, a)
}

pub proof fn lemma_rulings_none(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: Addr)
    ensures
        rulings(h, cfg, l, at, Seq::empty()),
{
    reveal(all_ruled);
    reveal(over);
}

pub proof fn lemma_all_ruled_push(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: Addr, a: Seq<Act>, y: Act)
    requires
        all_ruled(h, cfg, l, at, a),
        ruled_as(h, cfg, l, at, a, y),
    ensures
        all_ruled(h, cfg, l, at, a.push(y)),
{
    reveal(all_ruled);
    let b = a.push(y);
    assert forall|m: int| 0 <= m < b.len() implies ruled_as(h, cfg, l, at, b.take(m), #[trigger] b[m]) by {
        if m < a.len() {
            assert(b.take(m) =~= a.take(m));
            assert(b[m] == a[m]);
        } else {
            assert(b.take(m) =~= a);
        }
    }
}

/// What a later act that opens nothing leaves alone.
pub proof fn lemma_unopened_push(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act)
    requires
        !(y is Opened),
    ensures
        pkts(h, a).is_prefix_of(pkts(h, a.push(y))),
        forall|x: Pkt| #[trigger] fated(h, cfg, l, a.push(y), x) == fated(h, cfg, l, a, x),
{
    let b = a.push(y);
    assert(b.drop_last() =~= a);
    assert(b.last() == y);
    assert(pkts(h, b).take(pkts(h, a).len() as int) =~= pkts(h, a));
}

/// Acts that open and send nothing, and acknowledge nothing; a loss has its reason.
pub proof fn lemma_rulings_push(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: Addr, a: Seq<Act>, y: Act)
    requires
        rulings(h, cfg, l, at, a),
        !(y is Opened) && !(y is Acked) && !(y is Sent),
        y matches Act::Lost { k, pn, est, mad } ==> slack(h, cfg, l, at, a, k, pn) && est == rtt(h, cfg, l, a, at) && mad == their_mad(tls(h, cfg, l, a).1),
        y matches Act::Counted { k, grow, .. } ==> grow ==> held(h, cfg, l, a, k),
    ensures
        rulings(h, cfg, l, at, a.push(y)),
{
    assert(pkts(h, a.push(y)) =~= pkts(h, a)) by {
        assert(a.push(y).drop_last() =~= a);
    }
    let b = a.push(y);
    lemma_unopened_push(h, cfg, l, a, y);
    lemma_one_more(a, y);
    assert(ruled_as(h, cfg, l, at, a, y)) by {
        if let Act::Lost { k, pn, .. } = y {
            if !decided(a, k, pn) {
                assert forall|j: int| #[trigger] known(h, a, k, pn, j) implies fated(h, cfg, l, a, pkts(h, a)[j]) is None by {
                    reveal(over);
                }
            }
        }
    }
    lemma_all_ruled_push(h, cfg, l, at, a, y);
    assert(over(h, cfg, l, b)) by {
        reveal(over);
        assert forall|j: int| 0 <= j < pkts(h, b).len() && (#[trigger] pkts(h, b)[j]).counts && !decided(b, pkts(h, b)[j].k, pkts(h, b)[j].pn)
            implies fated(h, cfg, l, b, pkts(h, b)[j]) is None by {
            assert(pkts(h, b)[j] == pkts(h, a)[j]);
            assert(decided(a, pkts(h, a)[j].k, pkts(h, a)[j].pn) ==> decided(b, pkts(h, a)[j].k, pkts(h, a)[j].pn));
        }
    }
}

pub proof fn lemma_rulings_add(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: Addr, a: Seq<Act>, ys: Seq<Act>)
    requires
        rulings(h, cfg, l, at, a),
        forall|i: int| 0 <= i < ys.len() ==> !((#[trigger] ys[i]) is Opened) && !(ys[i] is Acked) && !(ys[i] is Sent) && !(ys[i] is Lost)
            && !(ys[i] is Counted),
    ensures
        rulings(h, cfg, l, at, a + ys),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|i: int| 0 <= i < zs.len() implies !((#[trigger] zs[i]) is Opened) && !(zs[i] is Acked) && !(zs[i] is Sent)
            && !(zs[i] is Lost) && !(zs[i] is Counted) by {
            assert(zs[i] == ys[i]);
        }
        lemma_rulings_add(h, cfg, l, at, a, zs);
        assert(a + ys =~= (a + zs).push(ys.last()));
        assert(!(ys[ys.len() - 1] is Opened));
        lemma_rulings_push(h, cfg, l, at, a + zs, ys.last());
    }
}

// =====================================================================================================================
// A packet
// =====================================================================================================================

/// A packet sent under a number above every one named: nothing decides it.
pub open spec fn unnamed(h: Seq<Ev>, a: Seq<Act>, x: Pkt) -> bool {
    top_named(frames_in(h, a), x.k) matches Some(m) ==> m < x.pn
}

proof fn lemma_range_top(f: SpecAck, i: int)
    requires
        -1 <= i < f.ranges.len(),
    ensures
        quic::ack::ack_range(f, i).1 <= f.largest,
        quic::ack::ack_range(f, i).0 <= f.largest,
{
    if i >= 0 {
        lemma_smallest(f.largest - f.first_range, f.ranges.take(i));
    }
}

proof fn lemma_smallest(s: int, rs: Seq<(u64, u64)>)
    ensures
        quic::ack::spec_ack_smallest(s, rs) <= s,
    decreases rs.len(),
{
    if rs.len() > 0 {
        lemma_smallest(s, rs.drop_last());
    }
}

proof fn lemma_top_grows(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, m: int)
    requires
        0 <= n <= m <= o->Opened_p.frames.len(),
    ensures
        top_after(h, q, o, n) matches Some(x) ==> (top_after(h, q, o, m) matches Some(y) && x <= y),
        forall|v: int| n <= v < m ==> (#[trigger] o->Opened_p.frames[v] matches SpecFrame::Ack(f) ==> (top_after(h, q, o, m) matches Some(y) && f.largest <= y)),
    decreases m - n,
{
    if n < m {
        lemma_top_grows(h, q, o, n, m - 1);
        lemma_top_step(h, q, o, m - 1);
    }
}

proof fn lemma_fate_unnamed(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, x: Pkt)
    requires
        o is Opened,
        !decided(q, x.k, x.pn),
        x.k == o->Opened_p.kind,
        top_after(h, q, o, o->Opened_p.frames.len() as int) matches Some(m) ==> m < x.pn,
    ensures
        fate(h, cfg, l, q, o, n, x) is None,
    decreases n,
{
    let p = o->Opened_p;
    if 0 < n <= p.frames.len() {
        lemma_fate_unnamed(h, cfg, l, q, o, n - 1, x);
        lemma_top_grows(h, q, o, n, p.frames.len() as int);
        lemma_top_grows(h, q, o, n - 1, p.frames.len() as int);
        if names_pkt(p.frames[n - 1], p.kind, x) {
            let f = p.frames[n - 1]->Ack_0;
            let i = choose|i: int| -1 <= i < f.ranges.len() && (#[trigger] quic::ack::ack_range(f, i)).0 <= x.pn <= quic::ack::ack_range(f, i).1;
            lemma_range_top(f, i);
        }
    }
}

pub proof fn lemma_fated_unnamed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Pkt)
    requires
        !decided(a, x.k, x.pn),
        unnamed(h, a, x),
    ensures
        fated(h, cfg, l, a, x) is None,
    decreases a.len(),
{
    if a.len() > 0 {
        let (q, y) = (a.drop_last(), a.last());
        assert(a =~= q.push(y));
        lemma_one_more(q, y);
        if y is Opened {
            let p = y->Opened_p;
            lemma_opened_tops(h, q, y, x.k);
            if x.k == p.kind {
                lemma_fate_unnamed(h, cfg, l, q, y, p.frames.len() as int, x);
            } else {
                lemma_fate_none(h, cfg, l, q, y, p.frames.len() as int, x);
            }
        } else {
            assert(frames_in(h, a) =~= frames_in(h, q));
            lemma_fated_unnamed(h, cfg, l, q, x);
        }
    }
}

/// Every packet of the acts `xs` that counts is above the numbers that `a`'s frames named.
#[verifier::opaque]
pub open spec fn risen(h: Seq<Ev>, a: Seq<Act>, xs: Seq<Act>) -> bool {
    forall|j: int| 0 <= j < pkts(h, xs).len() && (#[trigger] pkts(h, xs)[j]).counts ==> unnamed(h, a, pkts(h, xs)[j])
}

/// The packets of a datagram sent come after those before it (split from `lemma_rulings_sent` for the rlimit).
pub(crate) proof fn lemma_pkts_sent(h: Seq<Ev>, a: Seq<Act>, y: Act)
    ensures
        pkts(h, a.push(y)) == pkts(h, a) + pkts(h, seq![y]),
{
    let (b, e, z) = (a.push(y), seq![y], Seq::<Act>::empty());
    assert(b.drop_last() =~= a);
    assert(e.drop_last() =~= z);
    assert(pkts(h, z) == Seq::<Pkt>::empty());
    let m = match y {
        Act::Sent { at, ps, .. } => ps.map_values(|p: quic::datagram::SpecOutPacket| pkt_of(ev_now(h[at]), ev_peer(h[at]), p)),
        _ => Seq::empty(),
    };
    assert(pkts(h, b) == pkts(h, a) + m);
    assert(pkts(h, e) == pkts(h, z) + m);
    assert(pkts(h, e) =~= m);
}

/// A datagram sent.
pub proof fn lemma_rulings_sent(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: Addr, a: Seq<Act>, y: Act)
    requires
        rulings(h, cfg, l, at, a),
        y is Sent,
        risen(h, a, seq![y]),
    ensures
        rulings(h, cfg, l, at, a.push(y)),
{
    let (b, e) = (a.push(y), seq![y]);
    let n = pkts(h, a).len();
    lemma_unopened_push(h, cfg, l, a, y);
    lemma_one_more(a, y);
    lemma_all_ruled_push(h, cfg, l, at, a, y);
    lemma_pkts_sent(h, a, y);
    assert(over(h, cfg, l, b)) by {
        reveal(over);
        reveal(risen);
        assert forall|j: int| 0 <= j < pkts(h, b).len() && (#[trigger] pkts(h, b)[j]).counts && !decided(b, pkts(h, b)[j].k, pkts(h, b)[j].pn)
            implies fated(h, cfg, l, b, pkts(h, b)[j]) is None by {
            if j < n {
                assert(pkts(h, b)[j] == pkts(h, a)[j]);
            } else {
                assert(pkts(h, b)[j] == pkts(h, e)[j - n]);
                lemma_fated_unnamed(h, cfg, l, a, pkts(h, b)[j]);
            }
        }
    }
}

/// Of the acts before the last, and of the last (split from `lemma_risen_at` for the rlimit).
proof fn lemma_risen_split(h: Seq<Ev>, a: Seq<Act>, zs: Seq<Act>, y: Act)
    requires
        risen(h, a, zs.push(y)),
    ensures
        risen(h, a, zs),
        risen(h, a, seq![y]),
{
    hide(pkts);
    hide(unnamed);
    reveal(risen);
    lemma_pkts_sent(h, zs, y);
    let (p, q, e) = (pkts(h, zs.push(y)), pkts(h, zs), pkts(h, seq![y]));
    assert forall|j: int| 0 <= j < q.len() && (#[trigger] q[j]).counts implies unnamed(h, a, q[j]) by {
        assert(p[j] == q[j]);
    }
    assert forall|j: int| 0 <= j < e.len() && (#[trigger] e[j]).counts implies unnamed(h, a, e[j]) by {
        assert(p[q.len() + j] == e[j]);
    }
}

/// So one by one.
#[verifier::spinoff_prover]
pub proof fn lemma_risen_at(h: Seq<Ev>, a: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        risen(h, a, xs),
        0 <= n < xs.len(),
    ensures
        risen(h, a, seq![xs[n]]),
    decreases xs.len(),
{
    let zs = xs.drop_last();
    assert(xs =~= zs.push(xs.last()));
    lemma_risen_split(h, a, zs, xs.last());
    if n < zs.len() {
        lemma_risen_at(h, a, zs, n);
    }
}

/// Frames that name no packet of `x`'s space, or no packet at all, decide nothing of `x`.
pub proof fn lemma_fate_none(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, x: Pkt)
    requires
        !decided(q, x.k, x.pn),
        x.k != o->Opened_p.kind || forall|i: int| 0 <= i < o->Opened_p.frames.len() ==> !((#[trigger] o->Opened_p.frames[i]) is Ack),
    ensures
        fate(h, cfg, l, q, o, n, x) is None,
    decreases n,
{
    if 0 < n <= o->Opened_p.frames.len() {
        lemma_fate_none(h, cfg, l, q, o, n - 1, x);
        if x.k == o->Opened_p.kind {
            assert(!(o->Opened_p.frames[n - 1] is Ack));
            assert(!news(h, cfg, l, q, o, n - 1));
        }
    }
}

/// A packet with no ACK frame.
pub proof fn lemma_rulings_quiet(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: Addr, a: Seq<Act>, y: Act)
    requires
        rulings(h, cfg, l, at, a),
        y is Opened,
        forall|i: int| 0 <= i < y->Opened_p.frames.len() ==> !((#[trigger] y->Opened_p.frames[i]) is Ack),
    ensures
        rulings(h, cfg, l, at, a.push(y)),
{
    let b = a.push(y);
    let n = y->Opened_p.frames.len() as int;
    lemma_all_ruled_push(h, cfg, l, at, a, y);
    lemma_one_more(a, y);
    assert(b.drop_last() =~= a && b.last() == y);
    assert(pkts(h, b) =~= pkts(h, a));
    reveal(over);
    assert forall|j: int| 0 <= j < pkts(h, b).len() && (#[trigger] pkts(h, b)[j]).counts && !decided(b, pkts(h, b)[j].k, pkts(h, b)[j].pn)
        implies fated(h, cfg, l, b, pkts(h, b)[j]) is None by {
        let x = pkts(h, b)[j];
        assert(!decided(a, x.k, x.pn));
        lemma_fate_none(h, cfg, l, a, y, n, x);
    }
}

/// After the packet `y`, acts `ys` of recovery: `fated` is `y`'s.
pub proof fn lemma_fated_rec(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, ys: Seq<Act>)
    requires
        y is Opened,
        forall|i: int| 0 <= i < ys.len() ==> is_rec(#[trigger] ys[i]),
    ensures
        pkts(h, a.push(y) + ys) == pkts(h, a),
        forall|x: Pkt| #[trigger] fated(h, cfg, l, a.push(y) + ys, x) == fate(h, cfg, l, a, y, y->Opened_p.frames.len() as int, x),
    decreases ys.len(),
{
    let b = a.push(y);
    if ys.len() == 0 {
        assert(b + ys =~= b);
        assert(b.drop_last() =~= a && b.last() == y);
        assert(pkts(h, b) =~= pkts(h, a));
    } else {
        let zs = ys.drop_last();
        assert forall|i: int| 0 <= i < zs.len() implies is_rec(#[trigger] zs[i]) by {
            assert(zs[i] == ys[i]);
        }
        lemma_fated_rec(h, cfg, l, a, y, zs);
        assert(is_rec(ys[ys.len() - 1]));
        assert(b + ys =~= (b + zs).push(ys.last()));
        lemma_unopened_push(h, cfg, l, b + zs, ys.last());
        assert((b + ys).drop_last() =~= b + zs);
        assert(pkts(h, b + ys) =~= pkts(h, b + zs));
    }
}

/// An act of recovery leaves it.
#[verifier::spinoff_prover]
proof fn lemma_rtt_past(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, z: Act, x: Pkt, to: Addr)
    requires
        is_rec(z),
    ensures
        rtt_fated(h, cfg, l, a.push(z), x, to) == rtt_fated(h, cfg, l, a, x, to),
{
    assert(a.push(z).drop_last() =~= a && a.push(z).last() == z);
}

#[verifier::spinoff_prover]
proof fn lemma_rtt_open(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, x: Pkt, to: Addr)
    requires
        y is Opened,
    ensures
        rtt_fated(h, cfg, l, a.push(y), x, to) == rtt_upto(h, cfg, l, a, y, y->Opened_p.frames.len() as int, x, to),
{
    assert(a.push(y).drop_last() =~= a && a.push(y).last() == y);
}

/// ... and the round trip that a frame of it left is the same.
#[verifier::spinoff_prover]
proof fn lemma_rtt_rec(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, ys: Seq<Act>, x: Pkt, to: Addr)
    requires
        y is Opened,
        forall|i: int| 0 <= i < ys.len() ==> is_rec(#[trigger] ys[i]),
    ensures
        rtt_fated(h, cfg, l, a.push(y) + ys, x, to) == rtt_upto(h, cfg, l, a, y, y->Opened_p.frames.len() as int, x, to),
    decreases ys.len(),
{
    let b = a.push(y);
    if ys.len() == 0 {
        assert(b + ys =~= b);
        lemma_rtt_open(h, cfg, l, a, y, x, to);
    } else {
        let zs = ys.drop_last();
        assert forall|i: int| 0 <= i < zs.len() implies is_rec(#[trigger] zs[i]) by {
            assert(zs[i] == ys[i]);
        }
        lemma_rtt_rec(h, cfg, l, a, y, zs, x, to);
        assert(is_rec(ys[ys.len() - 1]));
        assert(b + ys =~= (b + zs).push(ys.last()));
        lemma_rtt_past(h, cfg, l, b + zs, ys.last(), x, to);
    }
}

/// A lost packet's estimate is the one of its path, after the acts of recovery too.
#[verifier::spinoff_prover]
proof fn lemma_lost_est(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: Addr, a: Seq<Act>, y: Act, us: Seq<Act>, est: Map<PathId, SpecPathRtt>, f: Fate)
    requires
        y is Opened,
        forall|i: int| 0 <= i < us.len() ==> is_rec(#[trigger] us[i]),
        f.lost,
        doom(h, cfg, l, a, y, y->Opened_p.frames.len() as int, f),
        doom_est(h, cfg, l, a, y, y->Opened_p.frames.len() as int, est, f),
        current_path(h, cfg, l, a) == at,
        est.contains_key(f.r.path),
        fresh(a.push(y) + us),
    ensures
        forall|j: int| #[trigger] known(h, a.push(y) + us, space_kind(f.space), f.r.pn, j) ==> est[f.r.path] == est_lost(h, cfg, l, a.push(y) + us, pkts(h, a.push(y) + us)[j], at),
        tls(h, cfg, l, a.push(y) + us).1 == tls(h, cfg, l, a).1,
{
    let (c, n) = (a.push(y) + us, y->Opened_p.frames.len() as int);
    lemma_fated_rec(h, cfg, l, a, y, us);
    crate::late::lemma_tls_idle(h, cfg, l, a, seq![y] + us);
    assert(a + (seq![y] + us) =~= c);
    assert forall|j: int| #[trigger] known(h, c, space_kind(f.space), f.r.pn, j) implies est[f.r.path] == est_lost(h, cfg, l, c, pkts(h, c)[j], at) by {
        let x = pkts(h, c)[j];
        assert(x == pkts(h, a)[j]);
        lemma_rtt_rec(h, cfg, l, a, y, us, x, at);
        assert(fate(h, cfg, l, a, y, n, x) == Some(true));
    }
}

/// The verdict on `f`, which the last packet decided, is right after acts `us` of recovery.
#[verifier::spinoff_prover]
proof fn lemma_verdict_right(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: Addr, a: Seq<Act>, y: Act, us: Seq<Act>, est: Map<PathId, SpecPathRtt>, f: Fate, mad: u64)
    requires
        y is Opened,
        forall|i: int| 0 <= i < us.len() ==> is_rec(#[trigger] us[i]),
        doom(h, cfg, l, a, y, y->Opened_p.frames.len() as int, f),
        f.lost ==> doom_est(h, cfg, l, a, y, y->Opened_p.frames.len() as int, est, f),
        current_path(h, cfg, l, a) == at,
        est.contains_key(f.r.path),
        f.lost ==> mad == their_mad(tls(h, cfg, l, a).1),
        fresh(a.push(y) + us),
    ensures
        ruled_as(h, cfg, l, at, a.push(y) + us, verdict(f, est, mad)),
{
    let (c, n) = (a.push(y) + us, y->Opened_p.frames.len() as int);
    lemma_fated_rec(h, cfg, l, a, y, us);
    assert(space_kind(sp(y->Opened_p.kind) as nat) == y->Opened_p.kind);
    if f.lost {
        lemma_lost_est(h, cfg, l, at, a, y, us, est, f);
    }
}

/// The verdicts of one step.
#[verifier::spinoff_prover]
proof fn lemma_ruled_step(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: Addr, a: Seq<Act>, y: Act, zs: Seq<Act>, s: LdState, act: LdAct, t: LdState, addrs: Map<PathId, Addr>, n: int)
    requires
        y is Opened,
        forall|i: int| 0 <= i < zs.len() ==> is_rec(#[trigger] zs[i]),
        all_ruled(h, cfg, l, at, a.push(y) + zs),
        doom_at(h, cfg, l, a, y, y->Opened_p.frames.len() as int, s, act),
        current_path(h, cfg, l, a) == at,
        forall|m: int| 0 <= m < detects(s, act).len() ==> s.v.rtt.contains_key((#[trigger] detects(s, act)[m]).r.path),
        picks_in(s, act),
        !(act is Pump),
        act is Lost || act is Evicted ==> act_mad(act) == their_mad(tls(h, cfg, l, a).1),
        0 <= n <= step_acts(s, act, t, addrs).len(),
    ensures
        all_ruled(h, cfg, l, at, a.push(y) + (zs + step_acts(s, act, t, addrs).take(n))),
    decreases n,
{
    let ys = step_acts(s, act, t, addrs);
    let b = a.push(y);
    if n == 0 {
        assert(zs + ys.take(0) =~= zs);
    } else {
        lemma_ruled_step(h, cfg, l, at, a, y, zs, s, act, t, addrs, n - 1);
        let us = zs + ys.take(n - 1);
        let x = ys[n - 1];
        lemma_step_rec(s, act, t, addrs);
        assert forall|i: int| 0 <= i < us.len() implies is_rec(#[trigger] us[i]) by {
            assert(us[i] == if i < zs.len() { zs[i] } else { ys[i - zs.len()] });
        }
        assert(b + (zs + ys.take(n)) =~= (b + us).push(x));
        assert(fresh(b + us)) by {
            assert((b + us)[a.len() as int] == y);
            assert forall|v: int| a.len() < v < (b + us).len() implies is_rec(#[trigger] (b + us)[v]) by {
                assert((b + us)[v] == us[v - b.len()]);
            }
        }
        assert(ruled_as(h, cfg, l, at, b + us, x)) by {
            lemma_step_is(s, act, t, addrs);
            let d = detects(s, act);
            if x is Acked || x is Lost {
                assert(x == verdict(d[n - 1], s.v.rtt, act_mad(act)));
                assert(doom(h, cfg, l, a, y, y->Opened_p.frames.len() as int, d[n - 1]));
                lemma_verdict_right(h, cfg, l, at, a, y, us, s.v.rtt, d[n - 1], act_mad(act));
            }
        }
        lemma_all_ruled_push(h, cfg, l, at, b + us, x);
    }
}

/// The packets a step takes are in flight.
pub open spec fn picks_in(s: LdState, act: LdAct) -> bool {
    quic::api_spec::ld_fate::picks(s, act) matches Some((k, x, y)) ==> 0 <= x <= y <= s.fl[sp(k)].len()
}

/// What a step detects went on a path that has a round trip.
proof fn lemma_detects_pathed(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        picks_in(r.at(i), r.steps[i].act),
    ensures
        forall|m: int| 0 <= m < detects(r.at(i), r.steps[i].act).len() ==> r.at(i).v.rtt.contains_key((#[trigger] detects(r.at(i), r.steps[i].act)[m]).r.path),
{
    let (s, act) = (r.at(i), r.steps[i].act);
    let d = detects(s, act);
    crate::late::lemma_flight_pathed(r, i);
    assert forall|m: int| 0 <= m < d.len() implies s.v.rtt.contains_key((#[trigger] d[m]).r.path) by {
        match act {
            LdAct::Acked { k, i, .. } => {
                assert(d[m].r == s.fl[sp(k)][i + m]);
            },
            LdAct::Lost { k, .. } => {
                assert(d[m].r == s.fl[sp(k)][m]);
            },
            LdAct::Evicted { k, .. } => {
                assert(d[m].r == s.fl[sp(k)][1 + m]);
            },
            _ => {},
        }
    }
}

/// The verdicts of steps `i` to `j`, the packet's.
pub proof fn lemma_ruled_run(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: Addr, a: Seq<Act>, y: Act, r: LdRun, addrs: Map<PathId, Addr>, i: int, j: int)
    requires
        y is Opened,
        ld_ok(r),
        0 <= i <= j <= r.steps.len(),
        rulings(h, cfg, l, at, a),
        current_path(h, cfg, l, a) == at,
        doomed(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r, i, j),
        forall|v: int| i <= v < j ==> !((#[trigger] r.steps[v]).act is Pump),
        forall|v: int| i <= v < j && ((#[trigger] r.steps[v]).act is Lost || r.steps[v].act is Evicted) ==> act_mad(r.steps[v].act) == their_mad(tls(h, cfg, l, a).1),
    ensures
        all_ruled(h, cfg, l, at, a.push(y) + run_acts(r, addrs, i, j)),
    decreases j - i,
{
    let b = a.push(y);
    if i == j {
        assert(b + run_acts(r, addrs, i, j) =~= b);
        lemma_all_ruled_push(h, cfg, l, at, a, y);
    } else {
        let (s, act, t) = (r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to);
        assert(doomed(h, cfg, l, a, y, y->Opened_p.frames.len() as int, r, i, j - 1) && doom_at(h, cfg, l, a, y, y->Opened_p.frames.len() as int, s, act)) by {
            reveal(doomed);
        }
        lemma_ruled_run(h, cfg, l, at, a, y, r, addrs, i, j - 1);
        let (zs, ys) = (run_acts(r, addrs, i, j - 1), step_acts(s, act, t, addrs));
        lemma_steps_rec(r, addrs, i, j - 1);
        assert(picks_in(s, act)) by {
            quic::api_spec::ld_thm::lemma_at(r, j - 1);
            quic::api_spec::ld_thm::lemma_shaped(r, j - 1);
            quic::api_spec::ld_fate::lemma_picks(s, act, t);
        }
        lemma_detects_pathed(r, j - 1);
        lemma_ruled_step(h, cfg, l, at, a, y, zs, s, act, t, addrs, ys.len() as int);
        assert(ys.take(ys.len() as int) =~= ys);
        assert(run_acts(r, addrs, i, j) == zs + ys);
    }
}

/// Once the packet's steps are done, nothing of it is left: `c` are the acts then, whose undecided packets are those in flight in `s`.
pub proof fn lemma_over_packet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, ys: Seq<Act>, s: LdState, z: PathId, x: Addr)
    requires
        y is Opened,
        forall|i: int| 0 <= i < ys.len() ==> is_rec(#[trigger] ys[i]),
        mid(h, cfg, l, a, y, y->Opened_p.frames.len() as int, s, z, x),
        forall|k: PacketKind, pn: u64| #[trigger] decided(a, k, pn) ==> decided(a.push(y) + ys, k, pn),
        forall|j: int| 0 <= j < pkts(h, a).len() && (#[trigger] pkts(h, a)[j]).k == y->Opened_p.kind && pkts(h, a)[j].counts ==> !decided(
            a.push(y) + ys,
            y->Opened_p.kind,
            pkts(h, a)[j].pn,
        ) == aloft(s.fl[sp(y->Opened_p.kind)], pkts(h, a)[j], z),
    ensures
        over(h, cfg, l, a.push(y) + ys),
{
    reveal(over);
    let (c, n) = (a.push(y) + ys, y->Opened_p.frames.len() as int);
    lemma_fated_rec(h, cfg, l, a, y, ys);
    assert forall|j: int| 0 <= j < pkts(h, c).len() && (#[trigger] pkts(h, c)[j]).counts && !decided(c, pkts(h, c)[j].k, pkts(h, c)[j].pn)
        implies fated(h, cfg, l, c, pkts(h, c)[j]) is None by {
        let p = pkts(h, c)[j];
        assert(p == pkts(h, a)[j]);
        if p.k == y->Opened_p.kind {
            reveal(mid);
        } else {
            lemma_fate_none(h, cfg, l, a, y, n, p);
        }
    }
}

} // verus!

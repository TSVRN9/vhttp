//! The congestion window over a run (RFC 9002 §7; master clause B7): the one that a life's acts give (`master::cc`) is its connection's,
//! wherever recovery's steps stand in them, for a client that stays at one address (`windowed`, `lemma_windowed_woven`). Each packet that
//! the controller took is one that the acts sent, with its size and time (`lemma_front_pkt`); it was lost if they lost it; and a loss is judged at the
//! time of the last packet in flight (`on_time`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::home::*;
use crate::home_ack::*;
use crate::decided::*;
use crate::judged_run::*;
use crate::master::*;
use crate::recs::{flights, flown, recorded, tied, Flown};
use crate::strip::is_rec;
use crate::theorem::*;
use crate::woven::*;
use crate::exact::*;
use crate::home_rtt::*;
use crate::lives::*;
use crate::outs::*;
use crate::home_unit::{acts_as, seen_at};
use crate::wrote::lemma_led_step;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_aloft::{is_sent, lemma_sents_in, lemma_waiting_sent, n_sent};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_cwnd::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fold::{detects, takes as pumps, waiting, Fate};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::{homed, lemma_homed, lemma_unreset, unreset};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::{declares, lemma_sents_eliciting};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState, LdStep};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::{carries, elic, flying, on_path, path_alone};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_thm::{lemma_at, lemma_shaped};
use quic::api_spec::conn_api::{SpecPathCc, SpecRecBatch, SpecRecord, SpecRecovery};
use quic::datagram::{PathId, SpecOutPacket};
use quic::payload::PacketKind;

verus! {

/// The acts `a` have the window to `x` that recovery's state `s` has, and what waits for the controller became in them what the queue says.
#[verifier::opaque]
pub open spec fn windowed(h: Seq<Ev>, a: Seq<Act>, s: LdState, x: Addr) -> bool {
    &&& s.v.cc.contains_key(0)
    &&& same_window(cc(h, a, x), s.v.cc[0])
    &&& queue_told(a, s)
}

pub open spec fn queue_told(a: Seq<Act>, s: LdState) -> bool {
    forall|n: int| 0 <= n < waiting(s.v.backlog).len() && (waiting(s.v.backlog)[n].lost || live(s.v, waiting(s.v.backlog)[n])) ==> told_as(a, #[trigger] waiting(s.v.backlog)[n])
}

pub open spec fn told_as(a: Seq<Act>, f: Fate) -> bool {
    is_acked(a, space_kind(f.space), f.r.pn) == !f.lost
}

// =====================================================================================================================
// The acts
// =====================================================================================================================

/// An act that leaves the window alone, of a client that stayed.
pub open spec fn still_act(y: Act) -> bool {
    !(y is Counted || y is Persist || y is Dropped)
}

proof fn lemma_still_push(h: Seq<Ev>, a: Seq<Act>, y: Act, x: Addr)
    requires
        still_act(y),
        homebody(h, a.push(y), x),
    ensures
        cc(h, a.push(y), x) == cc(h, a, x),
{
    let b = a.push(y);
    lemma_home_confirms(h, b, x, x);
    assert(b.drop_last() =~= a);
}

proof fn lemma_still_add(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>, x: Addr)
    requires
        forall|m: int| 0 <= m < ys.len() ==> still_act(#[trigger] ys[m]),
        homebody(h, a + ys, x),
    ensures
        cc(h, a + ys, x) == cc(h, a, x),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|m: int| 0 <= m < zs.len() implies still_act(#[trigger] zs[m]) by {
            assert(zs[m] == ys[m]);
        }
        assert(a + ys =~= (a + zs).push(ys.last()));
        lemma_home_push(h, a + zs, ys.last(), x);
        lemma_still_add(h, a, zs, x);
        assert(still_act(ys[ys.len() - 1]));
        lemma_still_push(h, a + zs, ys.last(), x);
    }
}

proof fn lemma_acked_cat(a: Seq<Act>, ys: Seq<Act>, k: PacketKind, pn: u64)
    ensures
        is_acked(a + ys, k, pn) == (is_acked(a, k, pn) || is_acked(ys, k, pn)),
{
    let b = a + ys;
    if is_acked(a, k, pn) {
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Acked { k: k2, pn: n, .. } && k2 == k && n == pn);
        assert(b[i] == a[i]);
    }
    if is_acked(ys, k, pn) {
        let i = choose|i: int| 0 <= i < ys.len() && ((#[trigger] ys[i]) matches Act::Acked { k: k2, pn: n, .. } && k2 == k && n == pn);
        assert(b[a.len() + i] == ys[i]);
    }
    if is_acked(b, k, pn) {
        let i = choose|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Acked { k: k2, pn: n, .. } && k2 == k && n == pn);
        if i < a.len() {
            assert(b[i] == a[i]);
        } else {
            assert(b[i] == ys[i - a.len()]);
        }
    }
}

proof fn lemma_rec_home(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>, x: Addr)
    requires
        homebody(h, a, x),
        forall|m: int| 0 <= m < ys.len() ==> is_rec(#[trigger] ys[m]) && !(ys[m] is Path),
    ensures
        homebody(h, a + ys, x),
{
    reveal(homebody);
    let b = a + ys;
    assert forall|i: int| 0 <= i < b.len() implies home_act(h, #[trigger] b[i], x) by {
        if i < a.len() {
            assert(b[i] == a[i]);
        } else {
            assert(b[i] == ys[i - a.len()]);
        }
    }
}

/// When the last of the acts' packets in flight left.
pub proof fn lemma_last_flight(h: Seq<Ev>, a: Seq<Act>)
    requires
        flights(h, a).len() > 0,
        forall|m: int| 0 <= m < flights(h, a).len() ==> elic((#[trigger] flights(h, a)[m]).p),
    ensures
        last_flight(pkts(h, a)) == flights(h, a).last().t,
    decreases a.len(),
{
    let (b, fs) = (a.drop_last(), flights(h, a));
    if let Act::Sent { at, ps, .. } = a.last() {
        let (t, to) = (ev_now(h[at]), ev_peer(h[at]));
        let gs = flights(h, b);
        assert forall|m: int| 0 <= m < flying(ps).len() implies elic(#[trigger] flying(ps)[m]) by {
            assert(fs[gs.len() + m].p == flying(ps)[m]);
        }
        lemma_last_of(pkts(h, b), ps, t, to);
        if flying(ps).len() == 0 {
            assert(fs =~= gs);
            lemma_last_flight(h, b);
        } else {
            assert(fs[fs.len() - 1] == flown(h[at], ps)[flying(ps).len() - 1]);
        }
    } else {
        lemma_last_flight(h, b);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_last_of(xs: Seq<Pkt>, ps: Seq<SpecOutPacket>, t: u64, to: Addr)
    requires
        forall|m: int| 0 <= m < flying(ps).len() ==> elic(#[trigger] flying(ps)[m]),
    ensures
        last_flight(xs + ps.map_values(|p: SpecOutPacket| pkt_of(t, to, p))) == if flying(ps).len() > 0 { t } else { last_flight(xs) },
    decreases ps.len(),
{
    let g = |p: SpecOutPacket| pkt_of(t, to, p);
    let ys = xs + ps.map_values(g);
    if ps.len() == 0 {
        assert(ys =~= xs);
    } else {
        let qs = ps.drop_last();
        assert forall|m: int| 0 <= m < flying(qs).len() implies elic(#[trigger] flying(qs)[m]) by {
            assert(flying(ps)[m] == flying(qs)[m]);
        }
        lemma_last_of(xs, qs, t, to);
        if quic::api_spec::ld_sent::in_flight(ps.last()) {
            assert(flying(ps)[flying(qs).len() as int] == ps.last());
        }
        lemma_last_one(xs, ps, t, to);
    }
}

/// The last packet of a datagram is the last in flight, or leaves that as it was.
proof fn lemma_last_one(xs: Seq<Pkt>, ps: Seq<SpecOutPacket>, t: u64, to: Addr)
    requires
        ps.len() > 0,
        quic::api_spec::ld_sent::in_flight(ps.last()) ==> elic(ps.last()),
    ensures
        last_flight(xs + ps.map_values(|p: SpecOutPacket| pkt_of(t, to, p))) == if quic::api_spec::ld_sent::in_flight(ps.last()) {
            t
        } else {
            last_flight(xs + ps.drop_last().map_values(|p: SpecOutPacket| pkt_of(t, to, p)))
        },
{
    let g = |p: SpecOutPacket| pkt_of(t, to, p);
    let ys = xs + ps.map_values(g);
    assert(ys.drop_last() =~= xs + ps.drop_last().map_values(g));
    assert(ys.last() == pkt_of(t, to, ps.last()));
    assert(elic(ps.last()) == eliciting(ps.last().frames));
}

// =====================================================================================================================
// The packet that the controller takes
// =====================================================================================================================

/// What the acts call a probe of a path is what recovery does.
pub proof fn lemma_probe_is(p: SpecOutPacket)
    requires
        path_alone(p),
        elic(p),
    ensures
        path_probe(p.frames) == on_path(p),
{
    assert(eliciting(p.frames));
    let i = choose|i: int| 0 <= i < p.frames.len() && quic::payload::ack_eliciting(quic::frame::spec_frame_type(#[trigger] p.frames[i]));
    assert(!(p.frames[i] is Padding));
}

/// Where `a` and the history `r` stand: `a` sent what `r` did up to step `i`, to `x` alone.
#[verifier::opaque]
pub open spec fn beside(h: Seq<Ev>, a: Seq<Act>, r: LdRun, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr) -> bool {
    &&& ld_ok(r)
    &&& homed(r, 0)
    &&& unreset(r)
    &&& one_addr(m, 0, x)
    &&& tied(sents(r.steps), fs, m)
    &&& flights(h, a).is_prefix_of(fs)
    &&& homebody(h, a, x)
    &&& apart_all(pkts(h, a))
}

/// The packets that `a` sent are all ack-eliciting.
pub proof fn lemma_beside_elic(h: Seq<Ev>, a: Seq<Act>, r: LdRun, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr)
    requires
        beside(h, a, r, fs, m, x),
    ensures
        forall|j: int| 0 <= j < flights(h, a).len() ==> elic((#[trigger] flights(h, a)[j]).p),
{
    reveal(beside);
    reveal(tied);
    let n = r.steps.len() as int;
    lemma_sents_eliciting(r, n);
    assert(r.steps.take(n) =~= r.steps);
    assert forall|j: int| 0 <= j < flights(h, a).len() implies elic((#[trigger] flights(h, a)[j]).p) by {
        assert(flights(h, a)[j] == fs[j]);
        assert(recorded(sents(r.steps)[j], fs[j], m));
        assert(sents(r.steps)[j].1.ack_eliciting);
    }
}

/// The one that waits first: the acts find it, as heavy as its record.
proof fn lemma_front_pkt(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr) -> (y: Pkt)
    requires
        beside(h, a, r, fs, m, x),
        0 <= i <= r.steps.len(),
        n_sent(r, i) <= flights(h, a).len(),
        waiting(r.at(i).v.backlog).len() > 0,
    ensures
        ({
            let f = waiting(r.at(i).v.backlog)[0];
            &&& find_pkt(pkts(h, a), space_kind(f.space), f.r.pn) == Some(y)
            &&& y.to == x && y.counts && !too_old(h, a, y)
            &&& same_weight(record_of(y), f.r)
            &&& n_sent(r, i) > 0
        }),
{
    let f = waiting(r.at(i).v.backlog)[0];
    lemma_beside_elic(h, a, r, fs, m, x);
    reveal(beside);
    reveal(tied);
    let n = lemma_waiting_sent(r, i, 0, 0);
    let s = sents(r.steps)[n];
    assert(flights(h, a)[n] == fs[n]);
    assert(recorded(s, fs[n], m));
    let j = lemma_flown_pkt(h, a, n);
    let y = pkts(h, a)[j];
    lemma_probe_is(fs[n].p);
    crate::settling::lemma_found(pkts(h, a), j);
    lemma_home_old(h, a, x, y);
    assert(space_kind(sp(s.0) as nat) == s.0);
    y
}

/// Its act.
proof fn lemma_counted_push(h: Seq<Ev>, a: Seq<Act>, x: Addr, c: SpecPathCc, y: Pkt, r: SpecRecord, lost: bool, grow: bool, t: u64)
    requires
        same_window(cc(h, a, x), c),
        find_pkt(pkts(h, a), y.k, y.pn) == Some(y),
        y.to == x && y.counts && !too_old(h, a, y),
        same_weight(record_of(y), r),
        is_acked(a, y.k, y.pn) == !lost,
        !lost ==> grow == !c.app_limited,
        lost ==> last_flight(pkts(h, a)) == t,
    ensures
        same_window(cc(h, a.push(Act::Counted { k: y.k, pn: y.pn, grow }), x), if lost { cc_on_lost(c, r, t) } else { cc_on_acked(c, r) }),
{
    let b = a.push(Act::Counted { k: y.k, pn: y.pn, grow });
    assert(b.drop_last() =~= a);
    let d = cc(h, a, x);
    lemma_window_same(d, c, record_of(y), r, t);
    lemma_window_same(SpecPathCc { app_limited: !grow, ..d }, c, record_of(y), r, t);
}

// =====================================================================================================================
// One step
// =====================================================================================================================

/// The last packet in flight of `fs` left at `t`.
pub open spec fn on_time(fs: Seq<Flown>, t: u64) -> bool {
    fs.len() > 0 && fs.last().t == t
}

/// What is detected waits as its verdict says, and what waited does as before.
#[verifier::spinoff_prover]
pub proof fn lemma_told_detect(a: Seq<Act>, r: LdRun, i: int, ys: Seq<Act>)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        agrees(a, r, i),
        queue_told(a, r.at(i)),
        detects(r.at(i), r.steps[i].act).len() > 0,
        pumps(r.at(i), r.steps[i].act).len() == 0,
        ys == Seq::new(detects(r.at(i), r.steps[i].act).len(), |m: int| verdict(detects(r.at(i), r.steps[i].act)[m], r.at(i).v.rtt, crate::woven::act_mad(r.steps[i].act))),
    ensures
        queue_told(a + ys, r.at(i + 1)),
{
    let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let d = detects(s, act);
    let w = waiting(s.v.backlog);
    let w2 = waiting(t.v.backlog);
    lemma_fate_step(r, i);
    assert(w2 =~= w + d);
    assert forall|m: int| 0 <= m < d.len() implies !decided(a, space_kind(d[m].space), (#[trigger] d[m]).r.pn) by {
        reveal(agrees);
        assert(sp(space_kind(d[m].space)) == d[m].space);
    }
    assert forall|n: int| 0 <= n < w2.len() && (w2[n].lost || live(t.v, w2[n])) implies told_as(a + ys, #[trigger] w2[n]) by {
        let f = w2[n];
        let (k, pn) = (space_kind(f.space), f.r.pn);
        lemma_acked_cat(a, ys, k, pn);
        if n < w.len() {
            assert(w[n] == f);
            assert(waits(a, w[n])) by {
                reveal(agrees);
            }
            if is_acked(ys, k, pn) {
                let e = choose|e: int| 0 <= e < ys.len() && ((#[trigger] ys[e]) matches Act::Acked { k: k2, pn: n, .. } && k2 == k && n == pn);
                assert(!decided(a, space_kind(d[e].space), d[e].r.pn));
            }
            assert(told_as(a, w[n]));
        } else {
            let e = n - w.len();
            assert(d[e] == f && ys[e] == verdict(f, s.v.rtt, crate::woven::act_mad(r.steps[i].act)));
            assert(!decided(a, k, pn));
            if f.lost && is_acked(ys, k, pn) {
                let g = choose|g: int| 0 <= g < ys.len() && ((#[trigger] ys[g]) matches Act::Acked { k: k2, pn: n, .. } && k2 == k && n == pn);
                assert(!d[g].lost && d[g].r.pn == d[e].r.pn);
            }
        }
    }
}

/// Where nothing is detected.
pub proof fn lemma_told_on(a: Seq<Act>, r: LdRun, i: int, ys: Seq<Act>)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        queue_told(a, r.at(i)),
        detects(r.at(i), r.steps[i].act).len() == 0,
        forall|m: int| 0 <= m < ys.len() ==> !((#[trigger] ys[m]) is Acked),
    ensures
        queue_told(a + ys, r.at(i + 1)),
{
    let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let p = pumps(s, act);
    let w = waiting(s.v.backlog);
    let w2 = waiting(t.v.backlog);
    lemma_fate_step(r, i);
    assert(w =~= p + w2) by {
        assert(w + detects(s, act) =~= w);
    }
    assert forall|n: int| 0 <= n < w2.len() && (w2[n].lost || live(t.v, w2[n])) implies told_as(a + ys, #[trigger] w2[n]) by {
        assert(w[n + p.len()] == w2[n]);
        assert(told_as(a, w[n + p.len()]));
        lemma_acked_cat(a, ys, space_kind(w2[n].space), w2[n].r.pn);
    }
}

/// Step `i`, that hands the controller nothing.
#[verifier::spinoff_prover]
proof fn lemma_window_still(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, fs: Seq<Flown>, m: Map<PathId, Addr>, addrs: Map<PathId, Addr>, x: Addr)
    requires
        beside(h, a, r, fs, m, x),
        0 <= i < r.steps.len(),
        agrees(a, r, i),
        windowed(h, a, r.at(i), x),
        !(pumps(r.at(i), r.steps[i].act).len() > 0 && (pumps(r.at(i), r.steps[i].act)[0].lost || live(r.at(i).v, pumps(r.at(i), r.steps[i].act)[0]))),
    ensures
        windowed(h, a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, addrs), r.at(i + 1), x),
{
    let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let ys = step_acts(s, act, t, addrs);
    reveal(beside);
    lemma_at(r, i);
    lemma_shaped(r, i);
    lemma_picks(s, act, t);
    lemma_cwnd_step(r, i, 0);
    lemma_unreset(r, 0, i + 1);
    lemma_step_is(s, act, t, addrs);
    assert forall|n: int| 0 <= n < ys.len() implies still_act(#[trigger] ys[n]) && is_rec(ys[n]) by {}
    lemma_rec_home(h, a, ys, x);
    lemma_still_add(h, a, ys, x);
    reveal(windowed);
    if detects(s, act).len() > 0 {
        lemma_told_detect(a, r, i, ys);
    } else {
        lemma_told_on(a, r, i, ys);
    }
}

/// What the controller takes is one act, and one more if the batch showed persistent congestion.
pub proof fn lemma_take_acts(s: LdState, act: LdAct, t: LdState, addrs: Map<PathId, Addr>)
    requires
        pumps(s, act).len() > 0 && (pumps(s, act)[0].lost || live(s.v, pumps(s, act)[0])),
        rec_inv(s.v),
        s.v.cc.dom() == set![0],
        t.v.cc.dom() == set![0],
    ensures
        ({
            let f = pumps(s, act)[0];
            let c = Act::Counted { k: space_kind(f.space), pn: f.r.pn, grow: !f.lost && !s.v.cc[0].app_limited };
            step_acts(s, act, t, addrs) == if declares(s, act, t.v, 0) { seq![c, Act::Persist { to: slot_addr(addrs, 0) }] } else { seq![c] }
        }),
{
    hide(pc_declared);
    let mad = act->Pump_mad;
    let b = s.v.backlog[0];
    let ys = step_acts(s, act, t, addrs);
    assert(s.v.cc.dom().contains(0) && t.v.cc.dom().contains(0));
    assert forall|j: int| 0 <= j < b.records.len() implies (#[trigger] b.records[j]).path == 0 by {
        assert(s.v.cc.contains_key(b.records[j].path));
        assert(s.v.cc.dom().contains(b.records[j].path));
    }
    lemma_persist_one(t.v, b, mad, addrs, b.next + 1int, 0);
    let f = pumps(s, act)[0];
    let c = Act::Counted { k: space_kind(f.space), pn: f.r.pn, grow: !f.lost && !s.v.cc[0].app_limited };
    if declares(s, act, t.v, 0) {
        assert(ys =~= seq![c, Act::Persist { to: slot_addr(addrs, 0) }]);
    } else {
        assert(ys =~= seq![c]);
    }
}

/// The act and what follows it.
proof fn lemma_take_window(h: Seq<Ev>, a: Seq<Act>, c: Act, x: Addr, e: SpecPathCc, more: bool)
    requires
        same_window(cc(h, a.push(c), x), e),
    ensures
        same_window(cc(h, a + if more { seq![c, Act::Persist { to: x }] } else { seq![c] }, x), if more { window_reset(e) } else { e }),
{
    let d = Act::Persist { to: x };
    if more {
        assert(a + seq![c, d] =~= a.push(c).push(d));
        assert(a.push(c).push(d).drop_last() =~= a.push(c));
    } else {
        assert(a + seq![c] =~= a.push(c));
    }
}

/// What waits first when the controller takes a packet, and the window after.
pub proof fn lemma_take_front(r: LdRun, i: int)
    requires
        ld_ok(r),
        homed(r, 0),
        unreset(r),
        0 <= i < r.steps.len(),
        pumps(r.at(i), r.steps[i].act).len() > 0 && (pumps(r.at(i), r.steps[i].act)[0].lost || live(r.at(i).v, pumps(r.at(i), r.steps[i].act)[0])),
    ensures
        ({
            let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
            let f = pumps(s, act)[0];
            let e = if f.lost { cc_on_lost(s.v.cc[0], f.r, s.clock) } else { cc_on_acked(s.v.cc[0], f.r) };
            &&& r.steps[i].to == t
            &&& s.v.cc.dom() == set![0] && t.v.cc.dom() == set![0] && t.v.cc.contains_key(0)
            &&& rec_inv(s.v)
            &&& detects(s, act).len() == 0
            &&& waiting(s.v.backlog).len() > 0 && waiting(s.v.backlog)[0] == f
            &&& same_window(t.v.cc[0], if declares(s, act, t.v, 0) { window_reset(e) } else { e })
        }),
{
    let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let w = waiting(s.v.backlog);
    lemma_at(r, i);
    lemma_fit(r, i);
    lemma_homed(r, 0, i);
    lemma_homed(r, 0, i + 1);
    lemma_cwnd_step(r, i, 0);
    lemma_unreset(r, 0, i + 1);
    lemma_fate_step(r, i);
    assert(detects(s, act).len() == 0);
    assert(w + detects(s, act) =~= w);
    assert((pumps(s, act) + waiting(t.v.backlog))[0] == pumps(s, act)[0]);
}

/// Its act, `lemma_counted_push` at the front of the queue.
#[verifier::spinoff_prover]
proof fn lemma_take_counted(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr)
    requires
        beside(h, a, r, fs, m, x),
        0 <= i <= r.steps.len(),
        n_sent(r, i) <= flights(h, a).len(),
        windowed(h, a, r.at(i), x),
        waiting(r.at(i).v.backlog).len() > 0 && (waiting(r.at(i).v.backlog)[0].lost || live(r.at(i).v, waiting(r.at(i).v.backlog)[0])),
        n_sent(r, i) > 0 ==> on_time(flights(h, a), r.at(i).clock),
    ensures
        ({
            let (s, f) = (r.at(i), waiting(r.at(i).v.backlog)[0]);
            let c = Act::Counted { k: space_kind(f.space), pn: f.r.pn, grow: !f.lost && !s.v.cc[0].app_limited };
            same_window(cc(h, a.push(c), x), if f.lost { cc_on_lost(s.v.cc[0], f.r, s.clock) } else { cc_on_acked(s.v.cc[0], f.r) })
        }),
{
    hide(cc);
    hide(cc_on_lost);
    hide(cc_on_acked);
    let s = r.at(i);
    let f = waiting(s.v.backlog)[0];
    lemma_beside_elic(h, a, r, fs, m, x);
    let y = lemma_front_pkt(h, a, r, i, fs, m, x);
    lemma_last_flight(h, a);
    crate::fated::lemma_find(pkts(h, a), space_kind(f.space), f.r.pn);
    assert(told_as(a, f) && same_window(cc(h, a, x), s.v.cc[0])) by {
        reveal(windowed);
    }
    lemma_counted_push(h, a, x, s.v.cc[0], y, f.r, f.lost, !f.lost && !s.v.cc[0].app_limited, s.clock);
}

/// Step `i`: the controller takes the packet that waits first.
#[verifier::spinoff_prover]
proof fn lemma_window_take(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, fs: Seq<Flown>, m: Map<PathId, Addr>, addrs: Map<PathId, Addr>, x: Addr)
    requires
        beside(h, a, r, fs, m, x),
        0 <= i < r.steps.len(),
        n_sent(r, i) <= flights(h, a).len(),
        agrees(a, r, i),
        windowed(h, a, r.at(i), x),
        slot_addr(addrs, 0) == x,
        pumps(r.at(i), r.steps[i].act).len() > 0 && (pumps(r.at(i), r.steps[i].act)[0].lost || live(r.at(i).v, pumps(r.at(i), r.steps[i].act)[0])),
        n_sent(r, i) > 0 ==> on_time(flights(h, a), r.at(i).clock),
    ensures
        windowed(h, a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, addrs), r.at(i + 1), x),
{
    hide(step_acts);
    hide(rec_inv);
    hide(cc);
    hide(cc_on_lost);
    hide(cc_on_acked);
    hide(declares);
    hide(slot_addr);
    let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
    let ys = step_acts(s, act, t, addrs);
    let f = pumps(s, act)[0];
    assert(ld_ok(r) && homed(r, 0) && unreset(r)) by {
        reveal(beside);
    }
    lemma_take_front(r, i);
    lemma_take_acts(s, act, t, addrs);
    lemma_take_counted(h, a, r, i, fs, m, x);
    let c = Act::Counted { k: space_kind(f.space), pn: f.r.pn, grow: !f.lost && !s.v.cc[0].app_limited };
    let e = if f.lost { cc_on_lost(s.v.cc[0], f.r, s.clock) } else { cc_on_acked(s.v.cc[0], f.r) };
    lemma_take_window(h, a, c, x, e, declares(s, act, t.v, 0));
    assert(queue_told(a, s)) by {
        reveal(windowed);
    }
    lemma_told_on(a, r, i, ys);
    reveal(windowed);
}

// =====================================================================================================================
// Many
// =====================================================================================================================

/// At each step from `i` to `j` that hands the controller a packet, the last packet sent is the acts' last.
#[verifier::opaque]
pub open spec fn clocked(fs: Seq<Flown>, r: LdRun, i: int, j: int) -> bool {
    forall|n: int| i <= n < j && (#[trigger] r.steps[n]).act is Pump && n_sent(r, n) > 0 ==> on_time(fs, r.at(n).clock)
}

pub proof fn lemma_beside_rec(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>, r: LdRun, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr)
    requires
        beside(h, a, r, fs, m, x),
        forall|n: int| 0 <= n < ys.len() ==> is_rec(#[trigger] ys[n]) && !(ys[n] is Path),
    ensures
        beside(h, a + ys, r, fs, m, x),
        flights(h, a + ys) == flights(h, a),
{
    reveal(beside);
    lemma_flights_rec(h, a, ys);
    lemma_rec_home(h, a, ys, x);
    lemma_pkts_rec(h, a, ys);
}

pub proof fn lemma_pkts_rec(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>)
    requires
        forall|n: int| 0 <= n < ys.len() ==> is_rec(#[trigger] ys[n]),
    ensures
        pkts(h, a + ys) == pkts(h, a),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|n: int| 0 <= n < zs.len() implies is_rec(#[trigger] zs[n]) by {
            assert(zs[n] == ys[n]);
        }
        lemma_pkts_rec(h, a, zs);
        assert((a + ys).drop_last() =~= a + zs);
        assert(is_rec(ys[ys.len() - 1]));
        assert((a + ys).last() == ys[ys.len() - 1]);
    }
}

/// Steps `i` to `j`.
proof fn lemma_window_range(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, j: int, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr)
    requires
        beside(h, a, r, fs, m, x),
        0 <= i <= j <= r.steps.len(),
        n_sent(r, j) <= flights(h, a).len(),
        all_judged(h, a),
        agrees(a, r, i),
        windowed(h, a, r.at(i), x),
        slot_addr(m, 0) == x,
        clocked(flights(h, a), r, i, j),
    ensures
        windowed(h, a + run_acts(r, m, i, j), r.at(j), x),
    decreases j - i,
{
    if i == j {
        assert(a + run_acts(r, m, i, j) =~= a);
    } else {
        let n = j - 1;
        lemma_sents_grow(r.steps, n, j);
        assert(clocked(flights(h, a), r, i, n) && (r.steps[n].act is Pump && n_sent(r, n) > 0 ==> on_time(flights(h, a), r.at(n).clock))) by {
            reveal(clocked);
        }
        lemma_window_range(h, a, r, i, n, fs, m, x);
        let zs = run_acts(r, m, i, n);
        let b = a + zs;
        assert(ld_ok(r) && tied(sents(r.steps), fs, m) && flights(h, a).is_prefix_of(fs)) by {
            reveal(beside);
        }
        lemma_judged_range(h, a, r, m, i, n, fs, m);
        lemma_steps_rec(r, m, i, n);
        lemma_not_dropped(r, m, i, n);
        lemma_beside_rec(h, a, zs, r, fs, m, x);
        let p = pumps(r.at(n), r.steps[n].act);
        if p.len() > 0 && (p[0].lost || live(r.at(n).v, p[0])) {
            lemma_window_take(h, b, r, n, fs, m, m, x);
        } else {
            lemma_window_still(h, b, r, n, fs, m, m, x);
        }
        assert(a + run_acts(r, m, i, j) =~= b + step_acts(r.at(n), r.steps[n].act, r.steps[n].to, m));
    }
}

/// No step forgets a path.
pub proof fn lemma_not_dropped(r: LdRun, m: Map<PathId, Addr>, i: int, j: int)
    ensures
        forall|n: int| 0 <= n < run_acts(r, m, i, j).len() ==> !((#[trigger] run_acts(r, m, i, j)[n]) is Dropped),
    decreases j - i,
{
    if j <= i || j <= 0 || j > r.steps.len() {
    } else {
        lemma_not_dropped(r, m, i, j - 1);
        let (s, act, t) = (r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to);
        let ys = step_acts(s, act, t, m);
        assert forall|n: int| 0 <= n < ys.len() implies !((#[trigger] ys[n]) is Dropped) by {
            if let LdAct::Pump { mad, .. } = act {
                if s.v.backlog.len() > 0 {
                    lemma_persist_kind(t.v, s.v.backlog[0], m, s.v.backlog[0].next + 1int);
                }
            }
        }
        let zs = run_acts(r, m, i, j - 1);
        assert forall|n: int| 0 <= n < run_acts(r, m, i, j).len() implies !((#[trigger] run_acts(r, m, i, j)[n]) is Dropped) by {
            if n < zs.len() {
                assert(run_acts(r, m, i, j)[n] == zs[n]);
            } else {
                assert(run_acts(r, m, i, j)[n] == ys[n - zs.len()]);
            }
        }
    }
}

pub proof fn lemma_persist_kind(v: SpecRecovery, b: SpecRecBatch, addrs: Map<PathId, Addr>, n: int)
    ensures
        forall|i: int| 0 <= i < persist_acts(v, b, addrs, n).len() ==> (#[trigger] persist_acts(v, b, addrs, n)[i]) is Persist,
    decreases n,
{
    if n > 0 {
        lemma_persist_kind(v, b, addrs, n - 1);
    }
}

/// While nothing was sent, no step moves the window.
proof fn lemma_window_unsent(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, j: int, x: Addr)
    requires
        ld_ok(r),
        homed(r, 0),
        unreset(r),
        0 <= i <= j <= r.steps.len(),
        n_sent(r, j) == 0,
        windowed(h, a, r.at(i), x),
    ensures
        windowed(h, a, r.at(j), x),
    decreases j - i,
{
    if i < j {
        let n = j - 1;
        lemma_sents_grow(r.steps, n, j);
        lemma_window_unsent(h, a, r, i, n, x);
        lemma_cwnd_step(r, n, 0);
        lemma_unreset(r, 0, j);
        if waiting(r.at(j).v.backlog).len() > 0 {
            let q = lemma_waiting_sent(r, j, 0, 0);
        }
        let p = pumps(r.at(n), r.steps[n].act);
        if p.len() > 0 {
            lemma_fate_step(r, n);
            let w = waiting(r.at(n).v.backlog);
            assert((p + waiting(r.at(j).v.backlog)).len() > 0);
            if w.len() > 0 {
                let q = lemma_waiting_sent(r, n, 0, 0);
            }
        }
        reveal(windowed);
    }
}

// =====================================================================================================================
// The clock
// =====================================================================================================================

/// Before the `c`th packet in flight after step `i` is sent, just `c` are.
pub proof fn lemma_nth_exact(s: Seq<LdStep>, i: int, c: nat)
    requires
        0 <= i <= s.len(),
        nth_mark(s, true, i, c) < s.len(),
    ensures
        sents(s.take(nth_mark(s, true, i, c))).len() == sents(s.take(i)).len() + c,
        s[nth_mark(s, true, i, c)].act is Sent,
        i <= nth_mark(s, true, i, c),
    decreases s.len() - i,
{
    if i < s.len() {
        lemma_sents_take(s, i);
        if !marks(s[i].act, true) {
            lemma_nth_exact(s, i + 1, c);
        } else if c > 0 {
            lemma_nth_exact(s, i + 1, (c - 1) as nat);
        }
    }
}

/// What a unit's steps begin with, sent: just what the acts had sent.
#[verifier::opaque]
pub open spec fn even(h: Seq<Ev>, r: LdRun, o: int, b: Seq<Act>) -> bool {
    n_sent(r, o) == flights(h, b).len()
}

proof fn lemma_timed(r: LdRun, v: int, fs: Seq<Flown>, m: Map<PathId, Addr>, gs: Seq<Flown>)
    requires
        ld_ok(r),
        0 <= v <= r.steps.len(),
        tied(sents(r.steps), fs, m),
        gs.is_prefix_of(fs),
        0 < n_sent(r, v) <= gs.len(),
        gs[n_sent(r, v) - 1].t == gs.last().t,
    ensures
        on_time(gs, r.at(v).clock),
{
    let q = n_sent(r, v) - 1;
    lemma_last_time(r, v);
    reveal(tied);
    assert(recorded(sents(r.steps)[q], fs[q], m));
    assert(gs[q] == fs[q]);
}

/// The packets of one act left at one time.
proof fn lemma_one_time(h: Seq<Ev>, y: Act, q: int)
    requires
        0 <= q < flights(h, seq![y]).len(),
    ensures
        flights(h, seq![y])[q].t == flights(h, seq![y]).last().t,
{
    let one = seq![y];
    assert(one.drop_last() =~= Seq::<Act>::empty());
    reveal_with_fuel(flights, 2);
    if let Act::Sent { at, ps, .. } = y {
        let e = Seq::<Flown>::empty();
        assert(flights(h, one) =~= flown(h[at], ps));
    }
}

/// What `starts_at` gives of the packets sent.
pub proof fn lemma_starts_flights(h: Seq<Ev>, r: LdRun, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        0 <= n <= xs.len(),
    ensures
        ld_ok(r) && 0 <= o <= r.steps.len(),
        tied(sents(r.steps), flights(h, b) + flights(h, xs), m),
        (flights(h, b) + flights(h, xs.take(n))).is_prefix_of(flights(h, b) + flights(h, xs)),
        n_sent(r, r.steps.len() as int) == flights(h, b).len() + flights(h, xs).len(),
        !tx ==> flights(h, xs).len() == 0,
{
    reveal(starts_at);
    lemma_flights_marks(h, xs, n);
    let fs = flights(h, b) + flights(h, xs);
    let gs = flights(h, b) + flights(h, xs.take(n));
    assert(fs.take(gs.len() as int) =~= flights(h, b) + flights(h, xs).take(flights(h, xs.take(n)).len() as int));
    assert(r.steps.take(r.steps.len() as int) =~= r.steps);
    assert(sents(r.steps).len() == fs.len()) by {
        reveal(tied);
    }
}

/// The steps that belong to act `n - 1` of `xs` come after its first packet, if it sent any in flight.
pub proof fn lemma_clocked(h: Seq<Ev>, r: LdRun, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        even(h, r, o, b),
        0 <= n <= xs.len(),
    ensures
        clocked(flights(h, b) + flights(h, xs.take(n)), r, if n == 0 { o } else { stop(r, tx, o, xs, n - 1) }, stop(r, tx, o, xs, n)),
{
    let i = if n == 0 { o } else { stop(r, tx, o, xs, n - 1) };
    assert forall|v: int| i <= v < stop(r, tx, o, xs, n) && (#[trigger] r.steps[v]).act is Pump && n_sent(r, v) > 0 implies on_time(
        flights(h, b) + flights(h, xs.take(n)),
        r.at(v).clock,
    ) by {
        lemma_clocked_at(h, r, tx, o, b, xs, m, n, v);
    }
    reveal(clocked);
}

/// ... one of them.
#[verifier::spinoff_prover]
proof fn lemma_clocked_at(h: Seq<Ev>, r: LdRun, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int, v: int)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        even(h, r, o, b),
        0 <= n <= xs.len(),
        (if n == 0 { o } else { stop(r, tx, o, xs, n - 1) }) <= v < stop(r, tx, o, xs, n),
        r.steps[v].act is Pump,
        n_sent(r, v) > 0,
    ensures
        on_time(flights(h, b) + flights(h, xs.take(n)), r.at(v).clock),
{
    let (fb, fs) = (flights(h, b), flights(h, b) + flights(h, xs));
    let gs = fb + flights(h, xs.take(n));
    let i = if n == 0 { o } else { stop(r, tx, o, xs, n - 1) };
    let j = stop(r, tx, o, xs, n);
    let q = n_sent(r, v) - 1;
    lemma_starts_flights(h, r, tx, o, b, xs, m, n);
    lemma_far(h, r, tx, o, b, xs, m, n);
    lemma_flights_marks(h, xs, n);
    assert(n_sent(r, o) == fb.len()) by {
        reveal(even);
    }
    if n > 0 {
        lemma_far(h, r, tx, o, b, xs, m, n - 1);
        lemma_flights_marks(h, xs, n - 1);
    }
    lemma_sents_grow(r.steps, o, v);
    lemma_sents_grow(r.steps, v, j);
    if tx && n > 0 {
        let c = marks_in(xs, true, n - 1);
        lemma_nth_exact(r.steps, o, c);
        assert(v > i);
        lemma_sents_take(r.steps, i);
        lemma_sents_grow(r.steps, i + 1, v);
        let ys = flights(h, seq![xs[n - 1]]);
        let e = q - fb.len() - c;
        lemma_one_time(h, xs[n - 1], e);
        assert(gs[q] == ys[e]);
        assert(gs.last() == ys.last());
    } else {
        assert(q == gs.len() - 1);
    }
    lemma_timed(r, v, fs, m, gs);
}

/// ... and those after the last act.
pub proof fn lemma_clocked_end(h: Seq<Ev>, r: LdRun, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        even(h, r, o, b),
    ensures
        clocked(flights(h, b) + flights(h, xs), r, stop(r, tx, o, xs, xs.len() as int), r.steps.len() as int),
{
    let (fb, fs) = (flights(h, b), flights(h, b) + flights(h, xs));
    let n = xs.len() as int;
    let i = stop(r, tx, o, xs, n);
    let k = r.steps.len() as int;
    lemma_starts_flights(h, r, tx, o, b, xs, m, n);
    lemma_far(h, r, tx, o, b, xs, m, n);
    lemma_flights_marks(h, xs, n);
    assert(xs.take(n) =~= xs);
    assert(n_sent(r, o) == fb.len()) by {
        reveal(even);
    }
    assert forall|v: int| i <= v < k && (#[trigger] r.steps[v]).act is Pump && n_sent(r, v) > 0 implies on_time(fs, r.at(v).clock) by {
        lemma_sents_grow(r.steps, o, v);
        lemma_sents_grow(r.steps, v, k);
        if tx {
            lemma_nth_exact(r.steps, o, marks_in(xs, true, n));
            lemma_sents_take(r.steps, i);
            lemma_sents_grow(r.steps, i + 1, k);
            assert(false);
        }
        lemma_timed(r, v, fs, m, fs);
    }
    reveal(clocked);
}

// =====================================================================================================================
// A unit
// =====================================================================================================================

/// An act that is not recovery's joins.
proof fn lemma_window_put(h: Seq<Ev>, a: Seq<Act>, y: Act, s: LdState, x: Addr)
    requires
        windowed(h, a, s, x),
        homebody(h, put(a, y), x),
    ensures
        windowed(h, put(a, y), s, x),
{
    if !is_rec(y) {
        let z = moved(a, y);
        let ys = seq![z];
        lemma_home_push(h, a, z, x);
        lemma_still_push(h, a, z, x);
        assert(a.push(z) =~= a + ys);
        reveal(windowed);
        let w = waiting(s.v.backlog);
        assert forall|n: int| 0 <= n < w.len() && (w[n].lost || live(s.v, w[n])) implies told_as(a + ys, #[trigger] w[n]) by {
            assert(told_as(a, w[n]));
            lemma_acked_cat(a, ys, space_kind(w[n].space), w[n].r.pn);
        }
    }
}

/// What the unit's acts, woven, are to `x`.
#[verifier::opaque]
pub open spec fn stayed_by(h: Seq<Ev>, c: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, x: Addr) -> bool {
    &&& homed(r, 0)
    &&& unreset(r)
    &&& one_addr(m, 0, x)
    &&& slot_addr(m, 0) == x
    &&& homebody(h, c, x)
    &&& apart_all(pkts(h, c))
}

/// ... and so are the first of them.
pub proof fn lemma_stayed_first(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>, c: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, x: Addr)
    requires
        stayed_by(h, c, r, m, x),
        a + ys == c,
    ensures
        stayed_by(h, a, r, m, x),
{
    reveal(stayed_by);
    assert(a.is_prefix_of(c)) by {
        assert(c.take(a.len() as int) =~= a);
    }
    lemma_home_take(h, a, c, x);
    lemma_pkts_cat(h, a, ys);
    let (xs, zs) = (pkts(h, a), pkts(h, c));
    assert forall|i: int, j: int| 0 <= i < j < xs.len() implies !((#[trigger] xs[i]).k == (#[trigger] xs[j]).k && xs[i].pn == xs[j].pn) by {
        assert(xs[i] == zs[i] && xs[j] == zs[j]);
    }
}

/// Recovery's acts of the steps `i` to `j` join the acts `a`.
proof fn lemma_window_join(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, j: int, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr)
    requires
        ld_ok(r),
        stayed_by(h, join(a, run_acts(r, m, i, j)), r, m, x),
        tied(sents(r.steps), fs, m),
        flights(h, a).is_prefix_of(fs),
        0 <= i <= j <= r.steps.len(),
        n_sent(r, j) <= flights(h, a).len(),
        all_judged(h, a),
        agrees(a, r, i),
        windowed(h, a, r.at(i), x),
        clocked(flights(h, a), r, i, j),
    ensures
        windowed(h, join(a, run_acts(r, m, i, j)), r.at(j), x),
{
    let ys = run_acts(r, m, i, j);
    if a.len() == 0 {
        reveal(stayed_by);
        lemma_window_unsent(h, a, r, i, j, x);
    } else {
        lemma_stayed_first(h, a, ys, a + ys, r, m, x);
        reveal(stayed_by);
        assert(beside(h, a, r, fs, m, x)) by {
            reveal(beside);
        }
        lemma_window_range(h, a, r, i, j, fs, m, x);
    }
}

/// What a unit's steps and acts bring.
#[verifier::spinoff_prover]
pub proof fn lemma_window_weave(h: Seq<Ev>, r: LdRun, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int, x: Addr)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        even(h, r, o, b),
        windowed(h, b, r.at(o), x),
        0 <= n <= xs.len(),
        stayed_by(h, weave(r, m, tx, o, b, xs, n), r, m, x),
    ensures
        windowed(h, weave(r, m, tx, o, b, xs, n), r.at(stop(r, tx, o, xs, n)), x),
    decreases n,
{
    let fs = flights(h, b) + flights(h, xs);
    let j = stop(r, tx, o, xs, n);
    lemma_starts_flights(h, r, tx, o, b, xs, m, n);
    lemma_far(h, r, tx, o, b, xs, m, n);
    lemma_clocked(h, r, tx, o, b, xs, m, n);
    if n == 0 {
        assert(xs.take(0) =~= Seq::<Act>::empty());
        assert(flights(h, b) + flights(h, xs.take(0)) =~= flights(h, b));
        assert(all_judged(h, b) && agrees(b, r, o)) by {
            reveal(starts_at);
        }
        lemma_window_join(h, b, r, o, j, fs, m, x);
    } else {
        let (a, y) = (weave(r, m, tx, o, b, xs, n - 1), xs[n - 1]);
        let i = stop(r, tx, o, xs, n - 1);
        let d = put(a, y);
        let ys = run_acts(r, m, i, j);
        let c = join(d, ys);
        lemma_judged_weave(h, r, m, tx, o, b, xs, m, n - 1);
        lemma_far(h, r, tx, o, b, xs, m, n - 1);
        lemma_flights_marks(h, xs, n - 1);
        lemma_judged_put(h, a, y);
        lemma_flights_put(h, a, y);
        assert(flights(h, d) =~= flights(h, b) + flights(h, xs.take(n)));
        assert(agrees(d, r, i));
        let zs = if d.len() == 0 { Seq::<Act>::empty() } else { ys };
        assert(d + zs =~= c);
        lemma_stayed_first(h, d, zs, c, r, m, x);
        assert(a + d.skip(a.len() as int) =~= d);
        lemma_stayed_first(h, a, d.skip(a.len() as int), d, r, m, x);
        lemma_window_weave(h, r, tx, o, b, xs, m, n - 1, x);
        assert(homebody(h, d, x)) by {
            reveal(stayed_by);
        }
        lemma_window_put(h, a, y, r.at(i), x);
        lemma_window_join(h, d, r, i, j, fs, m, x);
    }
}

/// After a unit, too, the acts have their connection's window.
pub proof fn lemma_windowed_woven(h: Seq<Ev>, r: LdRun, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, x: Addr)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        even(h, r, o, b),
        windowed(h, b, r.at(o), x),
        stayed_by(h, woven(r, m, tx, o, b, xs), r, m, x),
    ensures
        windowed(h, woven(r, m, tx, o, b, xs), r.now_state(), x),
{
    let n = xs.len() as int;
    let k = r.steps.len() as int;
    let fs = flights(h, b) + flights(h, xs);
    let i = stop(r, tx, o, xs, n);
    let a = weave(r, m, tx, o, b, xs, n);
    let ys = run_acts(r, m, i, k);
    lemma_starts_flights(h, r, tx, o, b, xs, m, n);
    lemma_far(h, r, tx, o, b, xs, m, n);
    lemma_judged_weave(h, r, m, tx, o, b, xs, m, n);
    assert(xs.take(n) =~= xs);
    let zs = if a.len() == 0 { Seq::<Act>::empty() } else { ys };
    assert(a + zs =~= join(a, ys));
    lemma_stayed_first(h, a, zs, join(a, ys), r, m, x);
    lemma_window_weave(h, r, tx, o, b, xs, m, n, x);
    lemma_clocked_end(h, r, tx, o, b, xs, m);
    assert(fs.take(fs.len() as int) =~= fs);
    lemma_window_join(h, a, r, i, k, fs, m, x);
}

/// Before anything.
pub proof fn lemma_windowed_new(h: Seq<Ev>, r: LdRun, x: Addr)
    requires
        ld_ok(r),
        homed(r, 0),
    ensures
        windowed(h, Seq::empty(), r.at(0), x),
        even(h, r, 0, Seq::empty()),
{
    lemma_homed(r, 0, 0);
    assert(r.at(0).v.cc.dom().contains(0));
    reveal(windowed);
    reveal(even);
    reveal(homed);
    assert(r.steps.take(0) =~= Seq::<LdStep>::empty());
    reveal_with_fuel(sents, 1);
    reveal_with_fuel(waiting, 1);
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// At view `k`, of the life that slot `c` leads, its client at `x`.
pub proof fn lemma_view_stayed(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        0 <= led_of(run, units, k).0.who[c] < ls.len(),
        ld_ok(run[k].slots[c].q.h3s.conn.ld),
        stayed_by(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q.h3s.conn.ld, run[k].slots[c].addrs, x),
        even(h, run[k].slots[c].q.h3s.conn.ld, run[k].slots[c].q.h3s.conn.ld.steps.len() as int, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
{
    hide(server_ok_run);
    crate::home_pto::lemma_seen_all(h, cfg, ls, run, units, k, c, x);
    let j = led_of(run, units, k).0.who[c];
    let (a, r, m) = (whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn.ld, run[k].slots[c].addrs);
    reveal(crate::home_pto::seen_all);
    reveal(stands);
    crate::home_run::lemma_slot_zero();
    assert(slot_addr(m, 0) == x) by {
        assert(holds_slot(m, 0, 0));
    }
    reveal(stayed_by);
    reveal(even);
    assert(r.steps.take(r.steps.len() as int) =~= r.steps);
    reveal(tied);
}

/// A unit keeps it for a slot that was there.
proof fn lemma_window_on(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        seen_at(h, cfg, old, w, fs),
        w2.who.contains_key(c) && w.who.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed_by(h, whole_next(old, u, new, w, w2, fs)[w2.who[c]], new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, x),
        even(h, old.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int, fs[w.who[c]]),
        windowed(h, fs[w.who[c]], old.slots[c].q.h3s.conn.ld.now_state(), x),
        stayed(h, w2, w2.who[c], x),
    ensures
        windowed(h, whole_next(old, u, new, w, w2, fs)[w2.who[c]], new.slots[c].q.h3s.conn.ld.now_state(), x),
{
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    lemma_next_woven(h, old, u, new, w, w2, fs, c, x);
    lemma_unit_before(h, old, u, new, w, w2, c);
    let (r, m, j) = (new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, w2.who[c]);
    let o = old.slots[c].q.h3s.conn.ld;
    let n = o.steps.len() as int;
    assert(r.at(n) == o.now_state() && r.steps.take(n) == o.steps.take(n)) by {
        reveal(LdRun::grew);
        assert(r.steps.take(n) =~= o.steps.take(n));
    }
    assert(even(h, r, n, fs[j])) by {
        reveal(even);
    }
    lemma_windowed_woven(h, r, u is Transmit, n, fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int), m, x);
}

/// ... and gives it to a slot that it made.
#[verifier::spinoff_prover]
proof fn lemma_window_born(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        seen_at(h, cfg, old, w, fs),
        w2.who.contains_key(c) && !w.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        ld_ok(new.slots[c].q.h3s.conn.ld),
        stayed_by(h, whole_next(old, u, new, w, w2, fs)[w2.who[c]], new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, x),
        stayed(h, w2, w2.who[c], x),
    ensures
        windowed(h, whole_next(old, u, new, w, w2, fs)[w2.who[c]], new.slots[c].q.h3s.conn.ld.now_state(), x),
{
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    lemma_next_woven(h, old, u, new, w, w2, fs, c, x);
    let (r, m, j) = (new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, w2.who[c]);
    assert(!old.slots.contains_key(c) && j >= w.ls.len()) by {
        reveal(unit_at);
        assert(!old.slots.dom().contains(c));
    }
    assert(homed(r, 0)) by {
        reveal(stayed_by);
    }
    lemma_windowed_new(h, r, x);
    lemma_windowed_woven(h, r, u is Transmit, 0, Seq::empty(), w2.ls[j].acts.skip(0), m, x);
}

/// At every view, the acts have their connection's window.
pub proof fn lemma_home_window(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        0 <= led_of(run, units, k).0.who[c] < ls.len(),
        windowed(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], run[k].slots[c].q.h3s.conn.ld.now_state(), x),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let i = k - 1;
        let (w, w2) = (led_of(run, units, i).0, led_of(run, units, k).0);
        let (old, u, new) = (run[i], units[i], run[k]);
        let fs = whole_of(run, units, i);
        lemma_view_stayed(h, cfg, ls, run, units, k, c, x);
        lemma_unit_at(h, cfg, run, units, i);
        lemma_cfg_upto(h, cfg, run, units, i);
        lemma_seen_at(h, cfg, run, units, i);
        if w.who.contains_key(c) {
            lemma_view_back(h, cfg, ls, run, units, i, c, x);
            lemma_home_window(h, cfg, ls, run, units, i, c, x);
            lemma_view_stayed(h, cfg, ls, run, units, i, c, x);
            lemma_window_on(h, cfg, old, u, new, w, w2, fs, c, x);
        } else {
            lemma_window_born(h, cfg, old, u, new, w, w2, fs, c, x);
        }
    }
}

/// It stayed, open, the view before.
#[verifier::spinoff_prover]
pub proof fn lemma_view_back(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i + 1).0.who.contains_key(c) && led_of(run, units, i).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i + 1).0.who[c], x),
        unit_at(h, run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0),
    ensures
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who[c] == led_of(run, units, i + 1).0.who[c],
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    lemma_led_step(h, cfg, run, units, i);
    assert forall|j: int| 0 <= j < w.ls.len() implies (#[trigger] w.ls[j]).tp == ls[j].tp by {
        assert(life_grows(w.ls[j], w2.ls[j]));
    }
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    lemma_unit_before(h, old, u, new, w, w2, c);
    assert(world_ok(old, w) && grows(w.ls, w2.ls)) by {
        reveal(unit_at);
    }
    lemma_stayed_back(h, old, u, new, w, w2, w2.who[c], x);
}

/// What the congestion window of a life's acts is: its connection's (RFC 9002 §7).
pub proof fn lemma_home_cc(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        same_window(cc(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], x), run[k].slots[c].q.h3s.conn.ld.now_state().v.cc[0]),
{
    hide(server_ok_run);
    lemma_home_window(h, cfg, ls, run, units, k, c, x);
    reveal(windowed);
}

} // verus!

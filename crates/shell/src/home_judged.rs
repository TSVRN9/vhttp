//! Once the acts judged two packets to show persistent congestion (`master::persistent_seen` by losses with only losses between, `seen_in_run`; RFC 9002 §7.6.2), the two wait in the lost batch that the
//! controller has begun, and its last packet counts them (`judged_all`, by `ld_judged::theorem_judged`); but for what `excepted` names. The invariant is of each prefix of the acts that judged a pair, by what that prefix held: the numbers its ACK
//! frames named and the client's `max_ack_delay` then.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::home::*;
use crate::home_ack::*;
use crate::home_cc::*;
use crate::home_lasting::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::lot_lo;
use quic::api_spec::ld_run::{paid, timed_anew};
use crate::home_lots::*;
use crate::flags::*;
use crate::home_lots::takes_judged;
use crate::home_told::{ack_pkt, heard_ack};
use crate::home_run::lemma_time_rec;
use crate::master::*;
use crate::recs::{flights, flown, recorded, tied, Flown};
use crate::strip::is_rec;
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_aloft::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_anew::{drawn, lemma_begun, lemma_queue_moves, theorem_next_undrawn};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::lemma_fit;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fence::{acked, acks_at, lemma_queue_from, pushed, same_batch};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_floor::lemma_newly_at;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fold::takes;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::{given_up, lemma_gone_range};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_judged::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_floor::{aged, floors, theorem_due_back};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_due::lemma_aged;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_last::lemma_sized;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_lots::{all_of, theorem_acked_since, lemma_batch_whole, lemma_first_kept, lemma_late_sample, lemma_kept_from, speaks, takes_live, theorem_lots};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_order::lemma_sents_rise;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::{homed, lemma_homed, lemma_unreset, unreset};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_persist::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::{declares, lemma_declared_same, lemma_sents_eliciting};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_thm::*;
use quic::api_spec::conn_api::{SpecPathRtt, SpecRecBatch, SpecRecord, SpecRecovery};
use quic::datagram::PathId;
use quic::payload::PacketKind;

verus! {

/// The acts lost packets `x` and `y` with only losses between: `master::lost_together`'s first arm, all that is proved here. Its second, two
/// losses of one look for losses with the controller's acts between, is not.
#[verifier::opaque]
pub open spec fn one_run(a: Seq<Act>, x: Pkt, y: Pkt) -> bool {
    exists|m: int, n: int| 0 <= m < a.len() && 0 <= n < a.len() && (#[trigger] a[m] matches Act::Lost { k, pn, .. } && k == x.k && pn == x.pn) && (
    #[trigger] a[n] matches Act::Lost { k, pn, .. } && k == y.k && pn == y.pn) && forall|i: int| m <= i <= n || n <= i <= m ==> (#[trigger] a[i]) is Lost
}

/// `master::persistent_judged`, of two packets lost so.
pub open spec fn judged_in_run(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, to: Addr, i: int, j: int) -> bool {
    persistent_judged(h, cfg, l, b, to, i, j) && one_run(b, pkts(h, b)[i], pkts(h, b)[j])
}

pub open spec fn seen_in_run(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, i: int, j: int) -> bool {
    exists|n: int| 0 < n <= a.len() && #[trigger] judged_in_run(h, cfg, l, a.take(n), to, i, j)
}

/// Every number that the steps of `r` before `i` read as acknowledged, an ACK frame of the acts `a` names.
#[verifier::opaque]
pub open spec fn heard_to(a: Seq<Act>, r: LdRun, i: int) -> bool {
    forall|v: int, k: PacketKind, pn: u64| v < i && #[trigger] names_at(r, v, k, pn) ==> heard_ack(a, k, pn)
}

pub proof fn lemma_heard_to_on(a: Seq<Act>, ys: Seq<Act>, r: LdRun, i: int, j: int)
    requires
        heard_to(a, r, i),
        j <= i,
    ensures
        heard_to(a + ys, r, j),
{
    reveal(heard_to);
    assert forall|v: int, k: PacketKind, pn: u64| v < j && #[trigger] names_at(r, v, k, pn) implies heard_ack(a + ys, k, pn) by {
        assert(heard_ack(a, k, pn));
        lemma_heard_on(a, ys, k, pn);
    }
}

proof fn lemma_heard_on(a: Seq<Act>, ys: Seq<Act>, k: PacketKind, pn: u64)
    requires
        heard_ack(a, k, pn),
    ensures
        heard_ack(a + ys, k, pn),
{
    let n = choose|n: int| 0 <= n < a.len() && (#[trigger] a[n] matches Act::Opened { p, .. } && ack_pkt(p, k, pn));
    assert((a + ys)[n] == a[n]);
}

/// What the acts named of the steps of `e`, and no step after them acknowledged.
pub proof fn lemma_heard_to(a: Seq<Act>, e: LdRun, r: LdRun, p: int)
    requires
        crate::home_told::told_by_acks(a, e),
        r.grew(e),
        steps_no_ack(r, e.steps.len() as int, p),
    ensures
        heard_to(a, r, p),
{
    reveal(heard_to);
    reveal(crate::home_told::told_by_acks);
    assert forall|v: int, k: PacketKind, pn: u64| v < p && #[trigger] names_at(r, v, k, pn) implies heard_ack(a, k, pn) by {
        if v < e.steps.len() {
            lemma_same_step(e, r, v);
            assert(names_at(e, v, k, pn));
        } else {
            assert(!(r.steps[v].act is Acked));
        }
    }
}

/// An ACK frame of `b` named a number between those of packets `x` and `y` before `x` was declared lost.
pub open spec fn heard_between(b: Seq<Act>, x: Pkt, y: Pkt) -> bool {
    exists|t: int, pn: u64| 0 <= t <= b.len() && #[trigger] heard_ack(b.take(t), x.k, pn) && x.pn < pn < y.pn && !is_lost(b.take(t), x.k, x.pn)
}

/// Packets `x` and `y` are records `u` and `v` of the lost batch `b`, both of epoch `e` of path `q`, and show persistent congestion by
/// its floor and its round trip.
pub open spec fn shown_on(b: SpecRecBatch, q: PathId, e: u32, x: Pkt, y: Pkt, u: int, v: int) -> bool {
    let (s, t) = (b.records[u], b.records[v]);
    &&& b.lost && b.space == sp(x.k)
    &&& 0 <= u < v < b.records.len()
    &&& in_order(b.records)
    &&& s.pn == x.pn && t.pn == y.pn
    &&& s.path == q && s.ack_eliciting && !s.path_datagram && s.epoch == e
    &&& t.path == q && t.ack_eliciting && !t.path_datagram && t.epoch == e
    &&& b.floor < s.time
    &&& t.time - s.time > est_dur(b.est, q, b.mad)
    &&& forall|w: int| u < w <= v ==> !(#[trigger] b.records[w]).acked_before
}

/// ... on the connection's first path.
pub open spec fn shown_in(b: SpecRecBatch, x: Pkt, y: Pkt, u: int, v: int) -> bool {
    shown_on(b, 0, 0, x, y, u, v)
}

/// ... sent after the path's first sample.
pub open spec fn sampled_in(r: LdRun, i: int, b: SpecRecBatch, x: Pkt, y: Pkt) -> bool {
    exists|u: int, v: int| #[trigger] shown_in(b, x, y, u, v) && (r.at(i).v.rtt[0].first_sample_time matches Some(f) && f < b.records[u].time)
}

/// They are of the 1-RTT batch that the controller has begun, judged at its last packet.
pub open spec fn awaited(r: LdRun, i: int, x: Pkt, y: Pkt) -> bool {
    let q = r.at(i).v.backlog;
    q.len() > 0 && q[0].next > 0 && q[0].space >= 2 && sampled_in(r, i, q[0], x, y)
}

/// The records that the takes before this one judged on path `q` of the lost batch `c` show persistent congestion, by the state `s`.
pub open spec fn declared_before(s: LdState, c: SpecRecBatch, q: PathId) -> bool {
    c.lost && pc_declared(pc_before(c, q), q, s.v.cc[q], pc_rtt(s.v.rtt[q], c.floor), est_dur(c.est, q, c.mad))
}

/// ... on the first path, where the 1-RTT space's are judged at the last.
pub open spec fn shown_before(s: LdState, c: SpecRecBatch) -> bool {
    c.space < 2 && declared_before(s, c, 0)
}

/// The acts `a` counted persistent congestion on the path to `x` after they had lost every packet of the batch `c`.
pub open spec fn lot_told(a: Seq<Act>, c: SpecRecBatch, x: Addr) -> bool {
    exists|n: int| 0 <= n < a.len() && (#[trigger] a[n]) == (Act::Persist { to: x }) && forall|y: int| 0 <= y < c.records.len()
        ==> is_lost(a.take(n), space_kind(c.space), (#[trigger] c.records[y]).pn)
}

/// What a batch begun showed that the controller still judges, the acts counted at once: its space may be given up before its last
/// packet is taken.
#[verifier::opaque]
pub open spec fn told_front(a: Seq<Act>, r: LdRun, i: int, x: Addr) -> bool {
    let q = r.at(i).v.backlog;
    q.len() > 0 && pc_due(r.at(i).v, q[0]) && shown_before(r.at(i), q[0]) ==> lot_told(a, q[0], x)
}

/// What excuses packets `p` and `q`, judged by the first `n` acts: they are 1-RTT packets of a connection that has closed, which is when
/// that space is discarded; or an ACK came between them.
pub open spec fn excepted(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, n: int, p: int, q: int) -> bool {
    let (x, y) = (pkts(h, a)[p], pkts(h, a)[q]);
    ||| x.k is OneRtt && given_up(r.at(i), x.k)
    ||| heard_between(a.take(n), x, y)
}

pub open spec fn fated(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, n: int, to: Addr, p: int, q: int, x: Addr) -> bool {
    ||| persisted(h, a, to, p, q)
    ||| excepted(h, cfg, l, a, r, i, n, p, q)
    ||| to == x && awaited(r, i, pkts(h, a)[p], pkts(h, a)[q])
}

/// Each pair that a prefix of the acts judged, by what that prefix held.
#[verifier::opaque]
pub open spec fn judged_all(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, x: Addr) -> bool {
    &&& told_front(a, r, i, x)
    &&& forall|n: int, to: Addr, p: int, q: int| 0 < n <= a.len() && #[trigger] judged_in_run(h, cfg, l, a.take(n), to, p, q) ==> fated(h, cfg, l, a, r, i, n, to, p, q, x)
}

/// ... when the acts judged it.
#[verifier::spinoff_prover]
pub proof fn lemma_judged_facts(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, to: Addr, p: int, q: int)
    requires
        judged_in_run(h, cfg, l, b, to, p, q),
    ensures
        0 <= p < q < pkts(h, b).len(),
        ({
            let (y, z) = (pkts(h, b)[p], pkts(h, b)[q]);
            &&& y.k == z.k && y.to == to && z.to == to && y.eliciting && z.eliciting && !y.probe && !z.probe
            &&& !named_between(h, b, p, q)
            &&& is_lost(b, y.k, y.pn) && is_lost(b, z.k, z.pn) && !is_acked(b, y.k, y.pn) && !is_acked(b, z.k, z.pn)
            &&& rtt(h, cfg, l, b, to).first_sample_time matches Some(f) && f < y.time
            &&& z.time - y.time > pc_duration(est_of(b, z.k, z.pn), mad_of(b, z.k, z.pn))
            &&& one_run(b, y, z)
            &&& b.len() > 0 && (b.last() matches Act::Counted { k, pn, .. } && k == y.k && (pn == y.pn || pn == z.pn))
            &&& forall|n: int| 0 <= n < b.len() && ((#[trigger] b[n]) matches Act::Acked { k, .. } && k != y.k) ==> time_of(h, b.take(n)) < y.time
        }),
{
    hide(tls);
    hide(rtt);
    hide(pc_duration);
    hide(est_of);
    hide(mad_of);
    hide(too_old);
    hide(time_of);
    hide(lost_together);
    hide(named_between);
    hide(pkts);
    hide(is_acked);
    hide(is_lost);
    if b.len() == 0 {
        assert(!is_counted(b, pkts(h, b)[p].k, pkts(h, b)[p].pn));
    }
}

/// A pair seen is of packets sent and lost.
#[verifier::spinoff_prover]
pub proof fn lemma_seen_lost(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, p: int, q: int)
    requires
        seen_in_run(h, cfg, l, a, to, p, q),
    ensures
        0 <= p < q < pkts(h, a).len(),
        is_lost(a, pkts(h, a)[p].k, pkts(h, a)[p].pn),
        is_lost(a, pkts(h, a)[q].k, pkts(h, a)[q].pn),
        pkts(h, a)[p].k == pkts(h, a)[q].k,
{
    hide(judged_in_run);
    let n = choose|n: int| 0 < n <= a.len() && #[trigger] judged_in_run(h, cfg, l, a.take(n), to, p, q);
    let b = a.take(n);
    lemma_judged_facts(h, cfg, l, b, to, p, q);
    let ys = a.skip(n);
    assert(b + ys =~= a);
    crate::judged_run::lemma_pkts_cat(h, b, ys);
    assert(pkts(h, b)[p] == pkts(h, a)[p] && pkts(h, b)[q] == pkts(h, a)[q]);
    lemma_lost_on(b, ys, pkts(h, b)[p].k, pkts(h, b)[p].pn);
    lemma_lost_on(b, ys, pkts(h, b)[q].k, pkts(h, b)[q].pn);
}

proof fn lemma_persisted_more(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>, to: Addr, p: int, q: int)
    requires
        persisted(h, a, to, p, q),
        0 <= p < pkts(h, a).len(),
        0 <= q < pkts(h, a).len(),
    ensures
        persisted(h, a + ys, to, p, q),
{
    let xs = pkts(h, a);
    let n = choose|n: int| 0 <= n < a.len() && (#[trigger] a[n]) == (Act::Persist { to }) && is_lost(a.take(n), xs[p].k, xs[p].pn) && is_lost(
        a.take(n),
        xs[q].k,
        xs[q].pn,
    );
    crate::judged_run::lemma_pkts_cat(h, a, ys);
    assert(pkts(h, a + ys)[p] == xs[p] && pkts(h, a + ys)[q] == xs[q]);
    assert((a + ys)[n] == a[n]);
    assert((a + ys).take(n) =~= a.take(n));
}

/// What a step leaves: a space given up, a number named.
#[verifier::spinoff_prover]
proof fn lemma_excepted_more(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>, r: LdRun, i: int, j: int, n: int, p: int, q: int)
    requires
        ld_ok(r),
        0 <= i <= j <= i + 1,
        j <= r.steps.len(),
        0 <= n <= a.len(),
        0 <= p < q < pkts(h, a).len(),
        excepted(h, cfg, l, a, r, i, n, p, q),
    ensures
        excepted(h, cfg, l, a + ys, r, j, n, p, q),
{
    let x = pkts(h, a)[p];
    crate::judged_run::lemma_pkts_cat(h, a, ys);
    assert(pkts(h, a + ys)[p] == x && pkts(h, a + ys)[q] == pkts(h, a)[q]);
    assert((a + ys).take(n) =~= a.take(n));
    lemma_gone_range(r, i, j, x.k);
}

proof fn lemma_lot_told_more(a: Seq<Act>, ys: Seq<Act>, c: SpecRecBatch, x: Addr)
    requires
        lot_told(a, c, x),
    ensures
        lot_told(a + ys, c, x),
{
    let n = choose|n: int| 0 <= n < a.len() && (#[trigger] a[n]) == (Act::Persist { to: x }) && forall|y: int| 0 <= y < c.records.len()
        ==> is_lost(a.take(n), space_kind(c.space), (#[trigger] c.records[y]).pn);
    assert((a + ys)[n] == a[n]);
    assert((a + ys).take(n) =~= a.take(n));
}

/// A step that takes no judged packet leaves the batch begun told.
#[verifier::spinoff_prover]
proof fn lemma_told_more(a: Seq<Act>, ys: Seq<Act>, r: LdRun, i: int, j: int, x: Addr)
    requires
        ld_ok(r),
        homed(r, 0),
        unreset(r),
        0 <= i <= j <= i + 1,
        j <= r.steps.len(),
        i < j ==> !takes_judged(r.at(i), r.steps[i].act),
        told_front(a, r, i, x),
    ensures
        told_front(a + ys, r, j, x),
{
    reveal(told_front);
    let q = r.at(j).v.backlog;
    if q.len() > 0 && pc_due(r.at(j).v, q[0]) && shown_before(r.at(j), q[0]) {
        let c = q[0];
        if i < j {
            lemma_at(r, i);
            lemma_fit(r, i);
            lemma_queue_moves(r.at(i), r.steps[i].act, r.at(j));
            let p = r.at(i).v.backlog;
            if takes(r.at(i), r.steps[i].act).len() > 0 {
                assert(c.next > 0);
                assert(c.space == p[0].space && p[0].gen == r.at(i).v.space_gen[p[0].space as int] ==> takes_live(r.at(i), r.steps[i].act)) by {
                    reveal(takes_live);
                }
                if p[0].next + 1 >= p[0].records.len() {
                    assert(q[0] == p[1]);
                    lemma_begun(r, i);
                    assert(false);
                }
                assert(false);
            }
            if p.len() == 0 {
                assert(c.next == 0);
                assert(pc_before(c, 0) =~= Seq::<SpecRecord>::empty());
                assert(false);
            }
            lemma_front_kept(r, i);
            assert(c == p[0]);
            lemma_shown_back(r, i);
            assert(r.at(i).v.backlog[0] == c);
            theorem_due_back(r, i, c);
        }
        lemma_lot_told_more(a, ys, c, x);
    }
}

/// What step `i` keeps of path `q`, as a pump does, for the lost batch `c`: its epoch, and its first sample, or one taken after each of
/// the batch's packets.
pub open spec fn path_kept(r: LdRun, i: int, q: PathId, c: SpecRecBatch) -> bool {
    let (s, t) = (r.at(i).v, r.at(i + 1).v);
    &&& s.cc[q].epoch == t.cc[q].epoch
    &&& s.rtt[q].first_sample_time is Some ==> t.rtt[q].first_sample_time == s.rtt[q].first_sample_time
    &&& s.rtt[q].first_sample_time is None ==> (t.rtt[q].first_sample_time matches Some(f) ==> forall|w: int|
        0 <= w < c.records.len() ==> (#[trigger] c.records[w]).time <= f)
}

/// What a step that keeps the path shows of the batch begun, the state before it showed.
#[verifier::spinoff_prover]
proof fn lemma_declared_back(r: LdRun, i: int, q: PathId)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        r.at(i).v.backlog.len() > 0,
        path_kept(r, i, q, r.at(i).v.backlog[0]),
        declared_before(r.at(i + 1), r.at(i).v.backlog[0], q),
    ensures
        declared_before(r.at(i), r.at(i).v.backlog[0], q),
{
    let c = r.at(i).v.backlog[0];
    let (s, t) = (r.at(i), r.at(i + 1));
    let dur = est_dur(c.est, q, c.mad);
    let (before, rt, rt2) = (pc_before(c, q), pc_rtt(s.v.rtt[q], c.floor), pc_rtt(t.v.rtt[q], c.floor));
    if s.v.rtt[q].first_sample_time is Some {
        lemma_declared_same(before, q, t.v.cc[q], s.v.cc[q], rt2, rt, dur);
    } else if t.v.rtt[q].first_sample_time is Some {
        lemma_fit(r, i);
        assert(c.next <= c.records.len()) by {
            reveal(rec_inv);
        }
        let (u, v) = choose|u: int, v: int|
            0 <= u < v < before.len() && pc_eligible(#[trigger] before[u], q, t.v.cc[q], rt2) && pc_eligible(#[trigger] before[v], q, t.v.cc[q], rt2)
                && before[v].time - before[u].time > dur && forall|w: int| u < w <= v ==> !(#[trigger] before[w]).acked_before;
        assert(before[u] == c.records[u]);
        assert(false);
    } else {
        assert(rt2.first_sample_time is None);
        assert(false);
    }
}

/// On the only path of a run that was not reset, a step keeps it.
proof fn lemma_first_path_kept(r: LdRun, i: int)
    requires
        ld_ok(r),
        homed(r, 0),
        unreset(r),
        0 <= i < r.steps.len(),
        r.at(i).v.backlog.len() > 0,
        r.at(i).v.backlog[0].lost,
    ensures
        path_kept(r, i, 0, r.at(i).v.backlog[0]),
{
    lemma_unreset(r, 0, i);
    lemma_unreset(r, 0, i + 1);
    if r.at(i).v.rtt[0].first_sample_time is Some {
        lemma_first_kept(r, i, 0);
    } else if r.at(i + 1).v.rtt[0].first_sample_time is Some {
        lemma_late_sample(r, i, 0);
    }
}

/// A step that takes nothing shows nothing new in the batch begun.
proof fn lemma_shown_back(r: LdRun, i: int)
    requires
        ld_ok(r),
        homed(r, 0),
        unreset(r),
        0 <= i < r.steps.len(),
        r.at(i).v.backlog.len() > 0,
        shown_before(r.at(i + 1), r.at(i).v.backlog[0]),
    ensures
        shown_before(r.at(i), r.at(i).v.backlog[0]),
{
    lemma_first_path_kept(r, i);
    lemma_declared_back(r, i, 0);
}

/// A step that takes nothing leaves the batch begun first.
proof fn lemma_front_kept(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        takes(r.at(i), r.steps[i].act).len() == 0,
        r.at(i).v.backlog.len() > 0,
    ensures
        r.at(i + 1).v.backlog.len() > 0,
        r.at(i + 1).v.backlog[0] == r.at(i).v.backlog[0],
{
    lemma_at(r, i);
    lemma_queue_moves(r.at(i), r.steps[i].act, r.at(i + 1));
    let (p, q) = (r.at(i).v.backlog, r.at(i + 1).v.backlog);
    if q != p {
        assert(q.drop_last()[0] == q[0]);
    }
}

/// A pair that the controller judges by a packet of a space given up is excepted: its keys went.
/// The record `u` of `k` in flight at step `g` and the packet of its number have one send time.
#[verifier::spinoff_prover]
proof fn lemma_record_time(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr, g: int, k: PacketKind, u: int, p: int)
    requires
        beside(h, a, r, fs, m, x),
        0 <= g <= i <= r.steps.len(),
        n_sent(r, i) <= flights(h, a).len(),
        0 <= u < r.at(g).fl[sp(k)].len(),
        0 <= p < pkts(h, a).len(),
        pkts(h, a)[p].k == k,
        r.at(g).fl[sp(k)][u].pn == pkts(h, a)[p].pn,
    ensures
        r.at(g).fl[sp(k)][u].time == pkts(h, a)[p].time,
{
    assert(ld_ok(r) && apart_all(pkts(h, a))) by {
        reveal(beside);
    }
    let o = lemma_found_at(h, a, r, fs, m, x, i, g, k, u);
    lemma_apart_at(pkts(h, a), o.1, p);
}

/// Where the step takes a record of a lost batch that `pc_due` refuses, and `p` or `q` is the packet of that record: another space's
/// news came no earlier than the batch's last record left, so no earlier than packet `p` did.
#[verifier::spinoff_prover]
proof fn lemma_refused_news(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr, p: int, q: int) -> (j: PacketKind)
    requires
        beside(h, a, r, fs, m, x),
        0 <= i < r.steps.len(),
        n_sent(r, i) <= flights(h, a).len(),
        aged(r, i + 1),
        r.steps[i].act is Pump,
        r.at(i).v.backlog.len() > 0,
        r.at(i).v.backlog[0].lost,
        r.at(i).v.backlog[0].next < r.at(i).v.backlog[0].records.len(),
        r.at(i).v.backlog[0].gen != r.at(i).v.space_gen[r.at(i).v.backlog[0].space as int],
        !pc_due(r.at(i).v, r.at(i).v.backlog[0]),
        0 <= p < q < pkts(h, a).len(),
        pkts(h, a)[p].k == pkts(h, a)[q].k,
        0 < pkts(h, a)[p].time <= pkts(h, a)[q].time,
        ({
            let c = r.at(i).v.backlog[0];
            let w = c.records[c.next as int].pn;
            &&& sp(pkts(h, a)[p].k) == c.space
            &&& w == pkts(h, a)[p].pn || w == pkts(h, a)[q].pn
        }),
    ensures
        sp(j) != sp(pkts(h, a)[p].k),
        r.at(i).v.acked_at[sp(j)] >= pkts(h, a)[p].time,
        r.at(i).v.acked_at[sp(j)] > 0,
{
    hide(pkts);
    let c = r.at(i).v.backlog[0];
    let (y, z) = (pkts(h, a)[p], pkts(h, a)[q]);
    assert(ld_ok(r) && apart_all(pkts(h, a))) by {
        reveal(beside);
    }
    let (g, k) = lemma_batch_whole(r, i, 0);
    assert(k == y.k && c.space == sp(k)) by {
        reveal(all_of);
        match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        match y.k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
    }
    let w = c.next as int;
    let lo = lot_lo(r.steps[g].act);
    assert(loses_at(r, g, k, lo + w) && c.records[w] == r.at(g).fl[sp(k)][lo + w]);
    let last = c.records.len() - 1;
    assert(loses_at(r, g, k, lo + last) && c.records[last] == r.at(g).fl[sp(k)][lo + last]);
    lemma_sized(r, g);
    lemma_aged(r, g, k);
    assert(c.records[w].time <= c.records[last].time);
    let cp = if c.records[w].pn == y.pn { p } else { q };
    lemma_record_time(h, a, r, i, fs, m, x, g, k, lo + w, cp);
    let j = theorem_acked_since(r, i);
    lemma_given(r.at(i).v, c, k);
    assert(sent_floor(r.at(i).v, k) > c.floor);
    assert(j != k);
    j
}

/// A batch of a space given up that `pc_due` refuses has its floor under what another space's ACKs cover.
proof fn lemma_given(v: quic::api_spec::conn_api::SpecRecovery, c: SpecRecBatch, k: PacketKind)
    requires
        sp(k) == c.space,
        c.gen != v.space_gen[c.space as int],
        !pc_due(v, c),
    ensures
        sent_floor(v, k) > c.floor,
{
    reveal(pc_due);
}

/// A step that takes a record of a batch that `pc_due` refuses judges nothing: the ACK frame that brought another space's news was read
/// after both packets of any pair (`persistent_judged`'s last conjunct).
#[verifier::spinoff_prover]
proof fn lemma_refused_none(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr, n: int, to: Addr, p: int, q: int)
    requires
        beside(h, a, r, fs, m, x),
        0 <= i < r.steps.len(),
        n_sent(r, i) <= flights(h, a).len(),
        stamps(h, a, r, i),
        r.steps[i].act is Pump ==> aged(r, i + 1),
        !takes_judged(r.at(i), r.steps[i].act),
        a.len() < n <= (a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m)).len(),
    ensures
        !judged_in_run(h, cfg, l, (a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m)).take(n), to, p, q),
{
    hide(judged_in_run);
    hide(tls);
    hide(pkts);
    hide(pc_due);
    let (s, act) = (r.at(i), r.steps[i].act);
    let ys = step_acts(s, act, r.steps[i].to, m);
    let d = (a + ys).take(n);
    if judged_in_run(h, cfg, l, d, to, p, q) {
        lemma_judged_facts(h, cfg, l, d, to, p, q);
        assert(d.last() == ys[n - a.len() - 1]);
        assert(ld_ok(r)) by {
            reveal(beside);
        }
        lemma_refused_act(a, r, i, m, n);
        lemma_pkts_quiet_one(h, d);
        let y = pkts(h, a)[p];
        let j = lemma_refused_news(h, a, r, i, fs, m, x, p, q);
        lemma_ack_after(h, a, r, i, j, d);
        assert(false);
    }
}

/// The acts `d`, which grow `a`, have an ACK of `j`'s space read no earlier than the step's `acked_at` of it.
#[verifier::spinoff_prover]
proof fn lemma_ack_after(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, j: PacketKind, d: Seq<Act>)
    requires
        stamps(h, a, r, i),
        r.at(i).v.acked_at[sp(j)] > 0,
        a.len() <= d.len(),
        d.take(a.len() as int) == a,
    ensures
        exists|v: int| 0 <= v < d.len() && ((#[trigger] d[v]) matches Act::Acked { k: f, .. } && f == j) && r.at(i).v.acked_at[sp(j)] <= time_of(h, d.take(v)),
{
    let t = r.at(i).v.acked_at[sp(j)];
    assert(acked_since(h, a, j, t)) by {
        reveal(stamps);
    }
    let v = choose|v: int| 0 <= v < a.len() && ((#[trigger] a[v]) matches Act::Acked { k: f, .. } && f == j) && t <= time_of(h, a.take(v));
    assert(d[v] == d.take(a.len() as int)[v]);
    assert(d.take(v) =~= d.take(a.len() as int).take(v));
}

/// Where a step that `takes_judged` refuses has a `Counted` act among its own, it takes a record of a lost batch of a space given up
/// that `pc_due` refuses, and that act is its first.
#[verifier::spinoff_prover]
proof fn lemma_refused_act(a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>, n: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        !takes_judged(r.at(i), r.steps[i].act),
        a.len() < n <= (a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m)).len(),
        (a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m)).take(n).last() is Counted,
    ensures
        ({
            let (c, ys) = (r.at(i).v.backlog[0], step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m));
            let d = (a + ys).take(n);
            &&& r.steps[i].act is Pump && r.at(i).v.backlog.len() > 0
            &&& c.lost && c.next < c.records.len() && c.gen != r.at(i).v.space_gen[c.space as int] && !pc_due(r.at(i).v, c)
            &&& d == a.push(ys[0]) && d.drop_last() == a && d.take(a.len() as int) == a
            &&& d.last() matches Act::Counted { k, pn, .. } && sp(k) == c.space && pn == c.records[c.next as int].pn
        }),
{
    hide(pc_due);
    let (s, act) = (r.at(i), r.steps[i].act);
    let ys = step_acts(s, act, r.steps[i].to, m);
    let d = (a + ys).take(n);
    assert(d.last() == ys[n - a.len() - 1]);
    if !(takes(s, act).len() > 0 && (s.v.backlog[0].lost || s.v.backlog[0].gen == s.v.space_gen[s.v.backlog[0].space as int])) {
        lemma_untaken_acts(s, act, r.steps[i].to, m);
        assert(false);
    }
    lemma_at(r, i);
    lemma_fit(r, i);
    lemma_taken_act(s, act, r.steps[i].to, m);
    let c = s.v.backlog[0];
    assert(c.lost && !pc_due(s.v, c) && c.gen != s.v.space_gen[c.space as int]) by {
        assert(takes_live(s, act) <== c.gen == s.v.space_gen[c.space as int]) by {
            reveal(takes_live);
        }
    }
    assert(n == a.len() + 1 && act is Pump) by {
        assert(ys[n - a.len() - 1] is Counted);
    }
    assert(c.next < c.records.len() && c.space < 3) by {
        reveal(rec_inv);
    }
    assert(d =~= a.push(ys[0]));
    assert(d.drop_last() =~= a);
    assert(d.take(a.len() as int) =~= a);
}

/// A last act that sends nothing lists no packet.
proof fn lemma_pkts_quiet_one(h: Seq<Ev>, d: Seq<Act>)
    requires
        d.len() > 0,
        d.last() is Counted,
    ensures
        pkts(h, d) == pkts(h, d.drop_last()),
{
    assert(pkts(h, d) =~= pkts(h, d.drop_last()));
}

/// A pair that a prefix of `a` judged is of packets of `a`.
#[verifier::spinoff_prover]
proof fn lemma_prefix_pair(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, to: Addr, p: int, q: int)
    requires
        0 < n <= a.len(),
        judged_in_run(h, cfg, l, a.take(n), to, p, q),
    ensures
        0 <= p < q < pkts(h, a).len(),
        seen_in_run(h, cfg, l, a, to, p, q),
{
    hide(judged_in_run);
    let b = a.take(n);
    lemma_judged_facts(h, cfg, l, b, to, p, q);
    assert(b + a.skip(n) =~= a);
    crate::judged_run::lemma_pkts_cat(h, b, a.skip(n));
}

/// Acts that count nothing of a space in use, with a step that takes nothing of one, or none.
#[verifier::spinoff_prover]
pub proof fn lemma_judged_more(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>, r: LdRun, i: int, j: int, x: Addr)
    requires
        ld_ok(r),
        homed(r, 0),
        unreset(r),
        0 <= i <= j <= i + 1,
        j <= r.steps.len(),
        i < j ==> !takes_judged(r.at(i), r.steps[i].act),
        judged_all(h, cfg, l, a, r, i, x),
        forall|n: int, to: Addr, p: int, q: int| a.len() < n <= (a + ys).len() ==> !#[trigger] judged_in_run(h, cfg, l, (a + ys).take(n), to, p, q),
    ensures
        judged_all(h, cfg, l, a + ys, r, j, x),
{
    hide(judged_in_run);
    hide(persisted);
    hide(excepted);
    hide(shown_in);
    hide(tls);
    reveal(judged_all);
    lemma_told_more(a, ys, r, i, j, x);
    let b = a + ys;
    assert forall|n: int, to: Addr, p: int, q: int| 0 < n <= b.len() && #[trigger] judged_in_run(h, cfg, l, b.take(n), to, p, q) implies fated(h, cfg, l, b, r, j, n, to, p, q, x) by {
        if n > a.len() {
            assert(false);
        } else {
            assert(b.take(n) =~= a.take(n));
            lemma_prefix_pair(h, cfg, l, a, n, to, p, q);
            lemma_seen_lost(h, cfg, l, a, to, p, q);
            crate::judged_run::lemma_pkts_cat(h, a, ys);
            assert(pkts(h, b)[p] == pkts(h, a)[p] && pkts(h, b)[q] == pkts(h, a)[q]);
            assert(fated(h, cfg, l, a, r, i, n, to, p, q, x));
            if persisted(h, a, to, p, q) {
                lemma_persisted_more(h, a, ys, to, p, q);
            } else if excepted(h, cfg, l, a, r, i, n, p, q) {
                lemma_excepted_more(h, cfg, l, a, ys, r, i, j, n, p, q);
            } else if i < j {
                let (y, z) = (pkts(h, a)[p], pkts(h, a)[q]);
                let c = r.at(i).v.backlog[0];
                if takes(r.at(i), r.steps[i].act).len() > 0 {
                    lemma_front_gone(r, i, y, z);
                    assert(excepted(h, cfg, l, a, r, i, n, p, q)) by {
                        reveal(excepted);
                    }
                    lemma_excepted_more(h, cfg, l, a, ys, r, i, j, n, p, q);
                } else {
                    lemma_front_kept(r, i);
                    lemma_first_kept(r, i, 0);
                }
            }
        }
    }
}

/// A batch whose keys went is of a space given up.
proof fn lemma_stale_gone(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        r.at(i).v.backlog.len() > 0,
        r.at(i).v.backlog[0].gen != r.at(i).v.space_gen[r.at(i).v.backlog[0].space as int],
    ensures
        given_up(r.at(i), space_kind(r.at(i).v.backlog[0].space)),
{
    let c = r.at(i).v.backlog[0];
    lemma_fit(r, i);
    assert(c.space < 3 && c.gen <= r.at(i).v.space_gen[c.space as int]) by {
        reveal(rec_inv);
    }
    assert(sp(space_kind(c.space)) == c.space);
}

/// A batch whose keys went is of a space given up.
proof fn lemma_front_gone(r: LdRun, i: int, y: Pkt, z: Pkt)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        awaited(r, i, y, z),
        r.at(i).v.backlog[0].gen != r.at(i).v.space_gen[r.at(i).v.backlog[0].space as int],
    ensures
        y.k is OneRtt,
        given_up(r.at(i), y.k),
{
    let c = r.at(i).v.backlog[0];
    let (u, v) = choose|u: int, v: int| #[trigger] shown_in(c, y, z, u, v);
    lemma_stale_gone(r, i);
    assert(sp(space_kind(c.space)) == sp(y.k));
}

/// Two packets of `k` that one step lost, as the acts have them: the earlier is the earlier record.
#[verifier::spinoff_prover]
proof fn lemma_pair_order(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr, g: int, k: PacketKind, u: int, v: int, p: int, q: int)
    requires
        beside(h, a, r, fs, m, x),
        0 <= g <= i <= r.steps.len(),
        n_sent(r, i) <= flights(h, a).len(),
        0 <= u < r.at(g).fl[sp(k)].len(),
        0 <= v < r.at(g).fl[sp(k)].len(),
        0 <= p < q < pkts(h, a).len(),
        pkts(h, a)[p].k == k && pkts(h, a)[q].k == k,
        r.at(g).fl[sp(k)][u].pn == pkts(h, a)[p].pn,
        r.at(g).fl[sp(k)][v].pn == pkts(h, a)[q].pn,
    ensures
        u < v,
        ({
            let (s, t) = (r.at(g).fl[sp(k)][u], r.at(g).fl[sp(k)][v]);
            let (y, z) = (pkts(h, a)[p], pkts(h, a)[q]);
            &&& s.time == y.time && t.time == z.time && y.to == x && z.to == x
            &&& s.path_datagram == y.probe && t.path_datagram == z.probe
            &&& s.path == 0 && t.path == 0 && s.epoch == 0 && t.epoch == 0 && s.ack_eliciting && t.ack_eliciting
        }),
{
    let (y, z) = (pkts(h, a)[p], pkts(h, a)[q]);
    assert(ld_ok(r) && apart_all(pkts(h, a)) && homed(r, 0) && unreset(r)) by {
        reveal(beside);
    }
    let o = lemma_found_at(h, a, r, fs, m, x, i, g, k, u);
    let w = lemma_found_at(h, a, r, fs, m, x, i, g, k, v);
    lemma_apart_at(pkts(h, a), o.1, p);
    lemma_apart_at(pkts(h, a), w.1, q);
    lemma_placed(h, a, o.0, o.1, w.0, w.1);
    lemma_sents_rise(r, i, o.0, w.0);
    lemma_flight(r, g, k);
    if v <= u {
        if v < u {
            assert(r.at(g).fl[sp(k)][v].pn < r.at(g).fl[sp(k)][u].pn);
        }
        assert(y.pn >= z.pn);
        assert(y.pn == z.pn);
        lemma_apart_at(pkts(h, a), p, q);
        assert(false);
    }
    lemma_unreset(r, 0, g);
    lemma_fit(r, if g > 0 { g - 1 } else { 0 });
    lemma_homed(r, 0, g);
    lemma_flight_home(r, g, k, u);
    lemma_flight_home(r, g, k, v);
}

/// A packet in flight is on the one path, and ack-eliciting.
proof fn lemma_flight_home(r: LdRun, g: int, k: PacketKind, y: int)
    requires
        ld_ok(r),
        homed(r, 0),
        unreset(r),
        0 <= g <= r.steps.len(),
        0 <= y < r.at(g).fl[sp(k)].len(),
    ensures
        r.at(g).fl[sp(k)][y].path == 0,
        r.at(g).fl[sp(k)][y].ack_eliciting,
{
    let n = lemma_in_sents(r, g, k, y);
    let f = r.at(g).fl[sp(k)][y];
    let s = sents(r.steps)[n].1;
    quic::api_spec::ld_aloft::lemma_sents_home(r, g, 0, n);
    lemma_sents_eliciting(r, r.steps.len() as int);
    assert(r.steps.take(r.steps.len() as int) =~= r.steps);
    assert(quic::api_spec::ld_run::after_acked(s).path == s.path && quic::api_spec::ld_run::after_acked(f).path == f.path);
    assert(quic::api_spec::ld_run::after_acked(s).ack_eliciting == s.ack_eliciting && quic::api_spec::ld_run::after_acked(f).ack_eliciting == f.ack_eliciting);
}

proof fn lemma_unacked_before(a: Seq<Act>, d: Act, k: PacketKind, pn: u64)
    requires
        !is_acked(a.push(d), k, pn),
    ensures
        !is_acked(a, k, pn),
{
    if is_acked(a, k, pn) {
        let n = choose|n: int| 0 <= n < a.len() && ((#[trigger] a[n]) matches Act::Acked { k: j, pn: g, .. } && j == k && g == pn);
        assert(a.push(d)[n] == a[n]);
    }
}

/// The batch begun, whose next packet is one of two that step `u` lost, is what `u` lost.
#[verifier::spinoff_prover]
proof fn lemma_same_lot(a: Seq<Act>, r: LdRun, i: int, u: int, g: int, k: PacketKind, y: int, z: int, yn: u64, zn: u64)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
        0 <= u < i && 0 <= g < i,
        r.at(i).v.backlog.len() > 0,
        quic::api_spec::ld_lots::whole_of(r, g, k, r.at(i).v.backlog[0]),
        r.at(i).v.backlog[0].next < r.at(i).v.backlog[0].records.len(),
        linked(a, r, i),
        !is_acked(a, k, yn) && !is_acked(a, k, zn),
        loses_at(r, u, k, y) && r.at(u).fl[sp(k)][y].pn == yn,
        loses_at(r, u, k, z) && r.at(u).fl[sp(k)][z].pn == zn,
        ({
            let pn = r.at(i).v.backlog[0].records[r.at(i).v.backlog[0].next as int].pn;
            pn == yn || pn == zn
        }),
    ensures
        ({
            let c = r.at(i).v.backlog[0];
            let lo = lot_lo(r.steps[g].act);
            &&& g == u
            &&& c.lost && in_order(c.records)
            &&& 0 <= lo <= y < lo + c.records.len() && lo <= z < lo + c.records.len()
            &&& c.records[y - lo] == r.at(g).fl[sp(k)][y] && c.records[z - lo] == r.at(g).fl[sp(k)][z]
            &&& lo + c.records.len() <= r.at(g).fl[sp(k)].len()
            &&& forall|w: int| 0 <= w < c.records.len() ==> #[trigger] c.records[w] == r.at(g).fl[sp(k)][lo + w]
        }),
{
    hide(pushed);
    hide(is_acked);
    let c = r.at(i).v.backlog[0];
    let e = c.next as int;
    let w = if c.records[e].pn == yn { y } else { z };
    let pn = c.records[e].pn;
    let lo = lot_lo(r.steps[g].act);
    if !c.lost {
        let f = r.steps[g].act->Acked_i + e;
        assert(acks_at(r, g, k, f) && c.records[e] == r.at(g).fl[sp(k)][f]);
        assert(is_acked(a, k, pn)) by {
            reveal(linked);
            reveal(known);
        }
        assert(false);
    }
    assert(loses_at(r, g, k, lo + e) && c.records[e] == r.at(g).fl[sp(k)][lo + e]);
    if g < u {
        theorem_detected_once(r, g, u, k, lo + e, w);
    } else if u < g {
        theorem_detected_once(r, u, g, k, w, lo + e);
    }
    assert(loses_at(r, g, k, y) && loses_at(r, g, k, z));
    lemma_flight(r, g, k);
    assert forall|s: int, t: int| 0 <= s < t < c.records.len() implies (#[trigger] c.records[s]).pn < (#[trigger] c.records[t]).pn by {
        assert(c.records[s] == r.at(g).fl[sp(k)][lo + s] && c.records[t] == r.at(g).fl[sp(k)][lo + t]);
    }
}

/// The act `d` counts the next packet of the batch begun, and with it the acts judge packets `p` and `q`: both are of that batch.
#[verifier::spinoff_prover]
proof fn lemma_judged_new(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Act, r: LdRun, i: int, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr, to: Addr, p: int, q: int) -> (o: (int, int))
    requires
        beside(h, a, r, fs, m, x),
        0 <= i < r.steps.len(),
        n_sent(r, i) <= flights(h, a).len(),
        linked(a, r, i),
        lotted(h, a, r, i),
        stamps(h, a, r, i),
        takes_judged(r.at(i), r.steps[i].act),
        d matches Act::Counted { k, pn, .. } && k == space_kind(r.at(i).v.backlog[0].space) && pn == r.at(i).v.backlog[0].records[r.at(i).v.backlog[0].next as int].pn,
        r.at(i + 1).v.rtt[0].first_sample_time == rtt(h, cfg, l, a.push(d), x).first_sample_time,
        judged_in_run(h, cfg, l, a.push(d), to, p, q),
        heard_to(a, r, i),
    ensures
        to == x,
        r.at(i + 1).v.rtt[0].first_sample_time matches Some(f) && f < r.at(i).v.backlog[0].records[o.0].time,
        0 <= o.0 < r.at(i).v.backlog[0].records.len(),
        shown_in(r.at(i).v.backlog[0], pkts(h, a)[p], pkts(h, a)[q], o.0, o.1) || heard_between(a.push(d), pkts(h, a)[p], pkts(h, a)[q]),
{
    hide(judged_in_run);
    let b = a.push(d);
    assert(b =~= a + seq![d]);
    lemma_judged_facts(h, cfg, l, b, to, p, q);
    assert(r.at(i).v.backlog.len() > 0) by {
        reveal(takes_live);
    }
    lemma_pkts_rec(h, a, seq![d]);
    let c = r.at(i).v.backlog[0];
    let (y, z) = (pkts(h, a)[p], pkts(h, a)[q]);
    let k = y.k;
    assert(ld_ok(r) && homed(r, 0) && unreset(r) && apart_all(pkts(h, a))) by {
        reveal(beside);
    }
    lemma_fit(r, i);
    assert(c.next < c.records.len() && c.space < 3) by {
        reveal(takes_live);
        reveal(rec_inv);
    }
    assert(sp(k) == c.space) by {
        assert(d->Counted_k == k);
    }
    assert(!is_acked(a, k, y.pn) && !is_acked(a, k, z.pn)) by {
        lemma_unacked_before(a, d, k, y.pn);
        lemma_unacked_before(a, d, k, z.pn);
    }
    let (u, y1, z1) = lemma_one_step(h, cfg, l, a, d, r, i, y, z);
    let (g, j) = lemma_batch_whole(r, i, 0);
    assert(j == k) by {
        match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        match j { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
    }
    lemma_same_lot(a, r, i, u, g, k, y1, z1, y.pn, z.pn);
    let lo = lot_lo(r.steps[g].act);
    let (b1, b2) = (y1 - lo, z1 - lo);
    lemma_pair_order(h, a, r, i, fs, m, x, g, k, y1, z1, p, q);
    assert(in_order(c.records)) by {
        lemma_flight(r, g, k);
        assert forall|s: int, t: int| 0 <= s < t < c.records.len() implies (#[trigger] c.records[s]).pn < (#[trigger] c.records[t]).pn by {
            assert(c.records[s] == r.at(g).fl[sp(k)][lo + s] && c.records[t] == r.at(g).fl[sp(k)][lo + t]);
        }
    }
    assert(c.records[0].time <= c.records[b1].time) by {
        lemma_flight(r, g, k);
        assert(c.records[0] == r.at(g).fl[sp(k)][lo] && c.records[b1] == r.at(g).fl[sp(k)][y1]);
        quic::api_spec::ld_due::lemma_times_rise(r, g, k, lo, y1);
    }
    lemma_floor_before(h, a, d, r, i, y);
    lemma_est_then(a, d, r, i, g, k, z1);
    if exists|w: int| b1 < w <= b2 && (#[trigger] c.records[w]).acked_before {
        let w = choose|w: int| b1 < w <= b2 && (#[trigger] c.records[w]).acked_before;
        lemma_flag_heard(h, a, d, r, i, k, b1, b2, w);
    }
    (b1, b2)
}

/// A record of the batch that says it follows one acknowledged: a frame of the acts named a number before it, before the batch's losses.
#[verifier::spinoff_prover]
proof fn lemma_flag_heard(h: Seq<Ev>, a: Seq<Act>, d: Act, r: LdRun, i: int, k: PacketKind, y: int, z: int, w: int)
    requires
        stamps(h, a, r, i),
        r.at(i).v.backlog.len() > 0,
        ({
            let c = r.at(i).v.backlog[0];
            &&& c.lost && c.space == sp(k)
            &&& in_order(c.records)
            &&& 0 <= y < w <= z < c.records.len()
            &&& c.records[w].acked_before
        }),
    ensures
        exists|t: int, pn: u64| 0 <= t <= a.push(d).len() && #[trigger] heard_ack(a.push(d).take(t), k, pn) && r.at(i).v.backlog[0].records[y].pn < pn
            < r.at(i).v.backlog[0].records[z].pn && !is_lost(a.push(d).take(t), k, r.at(i).v.backlog[0].records[y].pn),
{
    let c = r.at(i).v.backlog[0];
    assert(flags_early(a, c)) by {
        reveal(stamps);
    }
    assert(space_kind(c.space) == k) by {
        match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
    }
    let (lo, hi) = (c.records[w - 1].pn, c.records[w].pn);
    assert(early_between(a, k, lo, hi, c.records));
    let (t, pn) = choose|t: int, pn: u64| 0 <= t <= a.len() && #[trigger] heard_ack(a.take(t), k, pn) && lo < pn < hi && forall|v: int|
        0 <= v < c.records.len() ==> !is_lost(a.take(t), k, (#[trigger] c.records[v]).pn);
    assert(a.push(d).take(t) =~= a.take(t));
    assert(c.records[y].pn <= lo) by {
        if y < w - 1 {
            assert(c.records[y].pn < c.records[w - 1].pn);
        }
    }
    assert(hi <= c.records[z].pn) by {
        if w < z {
            assert(c.records[w].pn < c.records[z].pn);
        }
    }
    assert(!is_lost(a.push(d).take(t), k, c.records[y].pn));
    assert(heard_ack(a.push(d).take(t), k, pn));
}

/// The batch's floor is before a packet that no other space was acknowledged after.
proof fn lemma_floor_before(h: Seq<Ev>, a: Seq<Act>, d: Act, r: LdRun, i: int, y: Pkt)
    requires
        stamps(h, a, r, i),
        r.at(i).v.backlog.len() > 0,
        r.at(i).v.backlog[0].lost && r.at(i).v.backlog[0].records.len() > 1 && r.at(i).v.backlog[0].space == sp(y.k),
        r.at(i).v.backlog[0].records[0].time <= y.time,
        y.time > 0,
        forall|n: int| 0 <= n < a.push(d).len() && ((#[trigger] a.push(d)[n]) matches Act::Acked { k, .. } && k != y.k) ==> time_of(h, a.push(d).take(n)) < y.time,
    ensures
        r.at(i).v.backlog[0].floor < y.time,
{
    hide(time_of);
    let c = r.at(i).v.backlog[0];
    let b = a.push(d);
    assert(floor_shown(h, a, c)) by {
        reveal(stamps);
        assert(floor_shown(h, a, r.at(i).v.backlog[0]));
    }
    if c.floor > 0 && !(c.floor < c.records[0].time) {
        let f = choose|f: PacketKind| sp(f) != c.space && #[trigger] acked_since(h, a, f, c.floor);
        let n = choose|n: int| 0 <= n < a.len() && ((#[trigger] a[n]) matches Act::Acked { k: j, .. } && j == f) && c.floor <= time_of(h, a.take(n));
        assert(b[n] == a[n]);
        assert(b.take(n) =~= a.take(n));
    }
}

/// The round trip that packet `z` of the batch was lost by.
proof fn lemma_est_then(a: Seq<Act>, d: Act, r: LdRun, i: int, g: int, k: PacketKind, z: int)
    requires
        ld_ok(r),
        homed(r, 0),
        linked(a, r, i),
        0 <= g < i <= r.steps.len(),
        r.at(i).v.backlog.len() > 0,
        loses_at(r, g, k, z),
        r.at(g).fl[sp(k)][z].path == 0,
        pushed(r.at(g), r.steps[g].act, r.at(i).v.backlog[0]),
    ensures
        est_dur(r.at(i).v.backlog[0].est, 0, r.at(i).v.backlog[0].mad) == pc_duration(est_of(a.push(d), k, r.at(g).fl[sp(k)][z].pn), mad_of(a.push(d), k, r.at(g).fl[sp(k)][z].pn)),
{
    hide(pc_duration);
    hide(est_dur);
    let c = r.at(i).v.backlog[0];
    let pn = r.at(g).fl[sp(k)][z].pn;
    assert(is_lost(a, k, pn) && est_of(a, k, pn) == r.at(g).v.rtt[0] && mad_of(a, k, pn) == c.mad) by {
        reveal(linked);
        reveal(known);
    }
    lemma_lost_on(a, seq![d], k, pn);
    assert(a + seq![d] =~= a.push(d));
    lemma_homed(r, 0, g);
    assert(c.est == r.at(g).v.rtt && c.est.dom().contains(0));
    lemma_est_dur(c.est, 0, c.mad);
}

/// The step that lost both packets, which the acts lost together.
proof fn lemma_one_step(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Act, r: LdRun, i: int, y: Pkt, z: Pkt) -> (o: (int, int, int))
    requires
        lotted(h, a, r, i),
        d is Counted,
        one_run(a.push(d), y, z),
        y.k == z.k,
    ensures
        0 <= o.0 < i,
        loses_at(r, o.0, y.k, o.1) && r.at(o.0).fl[sp(y.k)][o.1].pn == y.pn,
        loses_at(r, o.0, y.k, o.2) && r.at(o.0).fl[sp(y.k)][o.2].pn == z.pn,
{
    reveal(one_run);
    reveal(lotted);
    let b = a.push(d);
    let k = y.k;
    let (m, n) = choose|m: int, n: int| 0 <= m < b.len() && 0 <= n < b.len() && (#[trigger] b[m] matches Act::Lost { k, pn, .. } && k == y.k && pn == y.pn) && (
    #[trigger] b[n] matches Act::Lost { k, pn, .. } && k == z.k && pn == z.pn) && forall|i: int| m <= i <= n || n <= i <= m ==> (#[trigger] b[i]) is Lost;
    assert(b[a.len() as int] == d);
    assert(a[m] == b[m] && a[n] == b[n]);
    let (e, f) = if m <= n { (m, n) } else { (n, m) };
    assert(all_lost(a, e, f + 1)) by {
        assert forall|j: int| e <= j < f + 1 implies (#[trigger] a[j]) is Lost by {
            assert(b[j] == a[j]);
        }
    }
    let u = choose|u: int| 0 <= u < i && #[trigger] lost_by_step(r, u, a[e]->Lost_k, a[e]->Lost_pn) && lost_by_step(r, u, a[f]->Lost_k, a[f]->Lost_pn);
    assert(lost_by_step(r, u, k, y.pn) && lost_by_step(r, u, k, z.pn));
    let y1 = choose|w: int| #[trigger] loses_at(r, u, k, w) && r.at(u).fl[sp(k)][w].pn == y.pn;
    let z1 = choose|w: int| #[trigger] loses_at(r, u, k, w) && r.at(u).fl[sp(k)][w].pn == z.pn;
    (u, y1, z1)
}

/// A pump step keeps every path's epoch and first sample, however many paths the connection has.
#[verifier::spinoff_prover]
proof fn lemma_pump_keeps(r: LdRun, i: int, q: PathId)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        r.steps[i].act is Pump,
        r.at(i).v.cc.contains_key(q),
        r.at(i).v.rtt.contains_key(q),
    ensures
        r.at(i + 1).v.cc[q].epoch == r.at(i).v.cc[q].epoch,
        r.at(i + 1).v.rtt[q].first_sample_time == r.at(i).v.rtt[q].first_sample_time,
{
    lemma_at(r, i);
    lemma_fit(r, i);
    let v = r.at(i).v;
    if v.teardown == 0 && v.backlog.len() > 0 {
        let x = v.backlog[0];
        assert(x.next < x.records.len()) by {
            reveal(rec_inv);
        }
        let z = x.records[x.next as int];
        assert(v.cc.contains_key(z.path)) by {
            reveal(rec_inv);
        }
    }
}

/// A path that persistent congestion is judged on, with a record of the batch among those taken, has its `Persist` among the take's acts.
proof fn lemma_persist_has(w: SpecRecovery, b: SpecRecBatch, addrs: Map<PathId, Addr>, n: int, m: int, q: PathId)
    requires
        0 <= m < n <= b.records.len(),
        b.records[m].path == q,
        persists_on(w, b, q),
    ensures
        persist_acts(w, b, addrs, n).contains(Act::Persist { to: slot_addr(addrs, q) }),
    decreases n,
{
    let xs = persist_acts(w, b, addrs, n - 1);
    let d = Act::Persist { to: slot_addr(addrs, q) };
    if exists|k: int| 0 <= k < n - 1 && (#[trigger] b.records[k]).path == q {
        let k = choose|k: int| 0 <= k < n - 1 && (#[trigger] b.records[k]).path == q;
        lemma_persist_has(w, b, addrs, n - 1, k, q);
        let j = choose|j: int| 0 <= j < xs.len() && xs[j] == d;
        assert(persist_acts(w, b, addrs, n)[j] == d);
    } else {
        assert(m == n - 1);
        assert(persist_acts(w, b, addrs, n) == xs.push(d));
        assert(xs.push(d)[xs.len() as int] == d);
    }
}

/// So a take that declares it on a path tells the path's address.
#[verifier::spinoff_prover]
proof fn lemma_declares_tells(r: LdRun, i: int, q: PathId, addrs: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        declares(r.at(i), r.steps[i].act, r.at(i + 1).v, q),
        r.at(i + 1).v.cc.contains_key(q),
    ensures
        step_acts(r.at(i), r.steps[i].act, r.steps[i].to, addrs).contains(Act::Persist { to: slot_addr(addrs, q) }),
{
    lemma_at(r, i);
    lemma_fit(r, i);
    let c = r.at(i).v.backlog[0];
    let w = r.at(i + 1).v;
    assert(c.next < c.records.len()) by {
        reveal(rec_inv);
    }
    let up = pc_upto(c);
    let rt = pc_rtt(w.rtt[q], c.floor);
    let dur = est_dur(c.est, q, c.mad);
    let (u, v) = choose|u: int, v: int|
        0 <= u < v < up.len() && pc_eligible(#[trigger] up[u], q, w.cc[q], rt) && pc_eligible(#[trigger] up[v], q, w.cc[q], rt)
            && up[v].time - up[u].time > dur && forall|z: int| u < z <= v ==> !(#[trigger] up[z]).acked_before;
    assert(up[u] == c.records[u]);
    lemma_persist_has(w, c, addrs, c.next + 1int, u, q);
    let xs = persist_acts(w, c, addrs, c.next + 1int);
    let d = Act::Persist { to: slot_addr(addrs, q) };
    let j = choose|j: int| 0 <= j < xs.len() && xs[j] == d;
    let ys = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, addrs);
    assert(ys[j + 1] == d);
}

/// A take that judges path `q` declares what two packets taken show there, where the takes before it showed nothing: at every take, but
/// on the first path of the 1-RTT space at the last.
#[verifier::spinoff_prover]
proof fn lemma_declares_on(r: LdRun, i: int, q: PathId, e: u32, y: Pkt, z: Pkt, u: int, v: int, addrs: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        takes_judged(r.at(i), r.steps[i].act),
        r.at(i).v.backlog[0].space >= 2 && q == 0 ==> r.at(i).v.backlog[0].next + 1 >= r.at(i).v.backlog[0].records.len(),
        v <= r.at(i).v.backlog[0].next,
        !declared_before(r.at(i), r.at(i).v.backlog[0], q) || r.at(i).v.backlog[0].space >= 2 && q == 0,
        shown_on(r.at(i).v.backlog[0], q, e, y, z, u, v),
        r.at(i).v.cc.contains_key(q),
        r.at(i).v.rtt.contains_key(q),
        r.at(i + 1).v.cc[q].epoch == e,
        r.at(i + 1).v.rtt[q].first_sample_time matches Some(f) && f < r.at(i).v.backlog[0].records[u].time,
    ensures
        declares(r.at(i), r.steps[i].act, r.at(i + 1).v, q),
        step_acts(r.at(i), r.steps[i].act, r.steps[i].to, addrs).contains(Act::Persist { to: slot_addr(addrs, q) }),
{
    lemma_at(r, i);
    lemma_fit(r, i);
    let c = r.at(i).v.backlog[0];
    let w = r.at(i + 1).v;
    assert(!pc_declared(pc_before(c, q), q, w.cc[q], pc_rtt(w.rtt[q], c.floor), est_dur(c.est, q, c.mad))) by {
        if c.space >= 2 && q == 0 {
            assert(pc_before(c, q) =~= Seq::<SpecRecord>::empty());
        } else if pc_declared(pc_before(c, q), q, w.cc[q], pc_rtt(w.rtt[q], c.floor), est_dur(c.est, q, c.mad)) {
            assert(c.lost);
            assert(path_kept(r, i, q, c)) by {
                lemma_pump_keeps(r, i, q);
            }
            lemma_declared_back(r, i, q);
        }
    }
    theorem_judged(r, i, q, r.at(i + 1).v, y.k, u, v);
    lemma_pump_keeps(r, i, q);
    assert(r.at(i + 1).v.cc.contains_key(q)) by {
        reveal(rec_inv);
    }
    lemma_declares_tells(r, i, q, addrs);
}

/// The step that takes a packet at which the batch is judged, the two among those taken and none shown before, declares persistent
/// congestion for them, by the batch's `max_ack_delay`.
#[verifier::spinoff_prover]
proof fn lemma_ends_declared(r: LdRun, i: int, y: Pkt, z: Pkt, u: int, v: int)
    requires
        ld_ok(r),
        homed(r, 0),
        unreset(r),
        0 <= i < r.steps.len(),
        takes_judged(r.at(i), r.steps[i].act),
        r.at(i).v.backlog[0].space >= 2 ==> r.at(i).v.backlog[0].next + 1 >= r.at(i).v.backlog[0].records.len(),
        v <= r.at(i).v.backlog[0].next,
        !shown_before(r.at(i), r.at(i).v.backlog[0]),
        shown_in(r.at(i).v.backlog[0], y, z, u, v),
        r.at(i + 1).v.rtt[0].first_sample_time matches Some(f) && f < r.at(i).v.backlog[0].records[u].time,
    ensures
        declares(r.at(i), r.steps[i].act, r.at(i + 1).v, 0),
{
    lemma_unreset(r, 0, i);
    lemma_unreset(r, 0, i + 1);
    assert(r.at(i).v.backlog[0].lost);
    lemma_homed(r, 0, i);
    assert(r.at(i).v.cc.dom().contains(0) && r.at(i).v.rtt.dom().contains(0));
    lemma_declares_on(r, i, 0, 0, y, z, u, v, Map::empty());
}

/// What a take shows of the records before it, by the state after, it showed before.
proof fn lemma_shown_taken(r: LdRun, i: int)
    requires
        ld_ok(r),
        homed(r, 0),
        unreset(r),
        0 <= i < r.steps.len(),
        r.at(i).v.backlog.len() > 0,
        shown_before(r.at(i + 1), r.at(i).v.backlog[0]),
    ensures
        shown_before(r.at(i), r.at(i).v.backlog[0]),
{
    lemma_shown_back(r, i);
}

/// ... when the step takes a packet at which it is judged, none of the batch shown before.
#[verifier::spinoff_prover]
proof fn lemma_fated_last(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>, x: Addr, n: int, p: int, q: int, u: int, v: int)
    requires
        ld_ok(r) && homed(r, 0) && unreset(r),
        0 <= i < r.steps.len(),
        slot_addr(m, 0) == x,
        takes_judged(r.at(i), r.steps[i].act),
        0 <= n <= (a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m)).len(),
        shown_in(r.at(i).v.backlog[0], pkts(h, a)[p], pkts(h, a)[q], u, v),
        r.at(i + 1).v.rtt[0].first_sample_time matches Some(f) && f < r.at(i).v.backlog[0].records[u].time,
        ({
            let ys = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
            &&& pkts(h, a + ys) == pkts(h, a)
            &&& is_lost(a + ys, pkts(h, a)[p].k, pkts(h, a)[p].pn)
            &&& is_lost(a + ys, pkts(h, a)[q].k, pkts(h, a)[q].pn)
        }),
        r.at(i).v.backlog[0].space >= 2 ==> r.at(i).v.backlog[0].next + 1 >= r.at(i).v.backlog[0].records.len(),
        v <= r.at(i).v.backlog[0].next,
        !shown_before(r.at(i), r.at(i).v.backlog[0]),
    ensures
        fated(h, cfg, l, a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), r, i + 1, n, x, p, q, x),
{
    let ys = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
    let c = r.at(i).v.backlog[0];
    let (y, z) = (pkts(h, a)[p], pkts(h, a)[q]);
    lemma_ends_declared(r, i, y, z, u, v);
    let f = lemma_declared_acts(r, i, m, x);
    assert(ys[1] == (Act::Persist { to: x }));
    lemma_both_persisted(h, a, ys, x, p, q);
}

/// ... when packets of it still wait.
#[verifier::spinoff_prover]
proof fn lemma_fated_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>, x: Addr, n: int, p: int, q: int, u: int, v: int)
    requires
        ld_ok(r) && homed(r, 0) && unreset(r),
        0 <= i < r.steps.len(),
        slot_addr(m, 0) == x,
        takes_judged(r.at(i), r.steps[i].act),
        0 <= n <= (a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m)).len(),
        shown_in(r.at(i).v.backlog[0], pkts(h, a)[p], pkts(h, a)[q], u, v),
        r.at(i + 1).v.rtt[0].first_sample_time matches Some(f) && f < r.at(i).v.backlog[0].records[u].time,
        ({
            let ys = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
            &&& pkts(h, a + ys) == pkts(h, a)
            &&& is_lost(a + ys, pkts(h, a)[p].k, pkts(h, a)[p].pn)
            &&& is_lost(a + ys, pkts(h, a)[q].k, pkts(h, a)[q].pn)
        }),
        r.at(i).v.backlog[0].next + 1 < r.at(i).v.backlog[0].records.len(),
        r.at(i).v.backlog[0].space >= 2,
    ensures
        fated(h, cfg, l, a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), r, i + 1, n, x, p, q, x),
{
    let ys = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
    let c = r.at(i).v.backlog[0];
    let (y, z) = (pkts(h, a)[p], pkts(h, a)[q]);
    lemma_at(r, i);
    lemma_queue_moves(r.at(i), r.steps[i].act, r.at(i + 1));
    let d = r.at(i + 1).v.backlog[0];
    assert(d == (SpecRecBatch { next: c.next + 1, ..c }));
    assert(shown_in(d, y, z, u, v)) by {
        reveal(shown_in);
    }
    assert(sampled_in(r, i + 1, d, y, z));
}

/// A pair of a batch that the acts counted persistent congestion for is counted.
proof fn lemma_told_persisted(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>, c: SpecRecBatch, x: Addr, p: int, q: int, u: int, v: int)
    requires
        lot_told(a, c, x),
        shown_in(c, pkts(h, a)[p], pkts(h, a)[q], u, v),
        c.space == sp(pkts(h, a)[p].k),
        pkts(h, a)[p].k == pkts(h, a)[q].k,
        pkts(h, a + ys) == pkts(h, a),
    ensures
        persisted(h, a + ys, x, p, q),
{
    lemma_lot_told_more(a, ys, c, x);
    let b = a + ys;
    let k = pkts(h, a)[p].k;
    assert(space_kind(c.space) == k) by {
        match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
    }
    let n = choose|n: int| 0 <= n < b.len() && (#[trigger] b[n]) == (Act::Persist { to: x }) && forall|y: int| 0 <= y < c.records.len()
        ==> is_lost(b.take(n), space_kind(c.space), (#[trigger] c.records[y]).pn);
    assert(c.records[u].pn == pkts(h, a)[p].pn && c.records[v].pn == pkts(h, a)[q].pn);
}

/// Of a pair that the batch begun shows, its later packet taken if the batch is of a discardable space.
#[verifier::spinoff_prover]
proof fn lemma_fated_shown(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>, x: Addr, n: int, p: int, q: int, u: int, v: int)
    requires
        ld_ok(r) && homed(r, 0) && unreset(r),
        0 <= i < r.steps.len(),
        slot_addr(m, 0) == x,
        takes_judged(r.at(i), r.steps[i].act),
        0 <= n <= (a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m)).len(),
        shown_in(r.at(i).v.backlog[0], pkts(h, a)[p], pkts(h, a)[q], u, v),
        r.at(i + 1).v.rtt[0].first_sample_time matches Some(f) && f < r.at(i).v.backlog[0].records[u].time,
        ({
            let ys = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
            &&& pkts(h, a + ys) == pkts(h, a)
            &&& is_lost(a + ys, pkts(h, a)[p].k, pkts(h, a)[p].pn)
            &&& is_lost(a + ys, pkts(h, a)[q].k, pkts(h, a)[q].pn)
        }),
        r.at(i).v.backlog[0].space < 2 ==> v <= r.at(i).v.backlog[0].next && told_front(a, r, i, x),
        r.at(i).v.backlog[0].space == sp(pkts(h, a)[p].k),
        pkts(h, a)[p].k == pkts(h, a)[q].k,
    ensures
        fated(h, cfg, l, a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), r, i + 1, n, x, p, q, x),
{
    let ys = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
    let c = r.at(i).v.backlog[0];
    let k = pkts(h, a)[p].k;
    lemma_fit(r, i);
    assert(v <= c.next || c.space >= 2);
    if c.space >= 2 {
        if c.next + 1 >= c.records.len() {
            lemma_fated_last(h, cfg, l, a, r, i, m, x, n, p, q, u, v);
        } else {
            lemma_fated_kept(h, cfg, l, a, r, i, m, x, n, p, q, u, v);
        }
    } else if shown_before(r.at(i), c) {
        assert(pc_due(r.at(i).v, c)) by {
            reveal(takes_live);
        }
        assert(space_kind(c.space) == k) by {
            match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        }
        assert(lot_told(a, c, x)) by {
            reveal(told_front);
        }
        lemma_told_persisted(h, a, ys, c, x, p, q, u, v);
    } else {
        lemma_fated_last(h, cfg, l, a, r, i, m, x, n, p, q, u, v);
    }
}

/// The packets of a lost batch begun are lost to the acts.
#[verifier::spinoff_prover]
proof fn lemma_lot_lost(a: Seq<Act>, r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
        linked(a, r, i),
        r.at(i).v.backlog.len() > 0,
        r.at(i).v.backlog[0].lost,
    ensures
        forall|y: int| 0 <= y < r.at(i).v.backlog[0].records.len() ==> is_lost(a, space_kind(r.at(i).v.backlog[0].space), (#[trigger] r.at(i).v.backlog[0].records[y]).pn),
{
    let c = r.at(i).v.backlog[0];
    let (g, k) = lemma_batch_whole(r, i, 0);
    assert(space_kind(c.space) == k) by {
        match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
    }
    assert forall|y: int| 0 <= y < c.records.len() implies is_lost(a, k, (#[trigger] c.records[y]).pn) by {
        let lo = lot_lo(r.steps[g].act);
        assert(loses_at(r, g, k, lo + y) && c.records[y] == r.at(g).fl[sp(k)][lo + y]);
        reveal(linked);
        reveal(known);
    }
}

/// A record counted of the batch begun is one the controller has taken.
#[verifier::spinoff_prover]
proof fn lemma_counted_taken(b: Seq<Act>, r: LdRun, i: int, k: PacketKind, v: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        linked(b, r, i + 1),
        takes(r.at(i), r.steps[i].act).len() > 0,
        r.at(i).v.backlog.len() > 0,
        r.at(i).v.backlog[0].space == sp(k),
        0 <= v < r.at(i).v.backlog[0].records.len(),
        is_counted(b, k, r.at(i).v.backlog[0].records[v].pn),
    ensures
        v <= r.at(i).v.backlog[0].next,
{
    let c = r.at(i).v.backlog[0];
    if v > c.next {
        lemma_at(r, i);
        lemma_queue_moves(r.at(i), r.steps[i].act, r.at(i + 1));
        assert(r.at(i + 1).v.backlog[0] == (SpecRecBatch { next: c.next + 1, ..c }));
        theorem_next_undrawn(r, i + 1, k, v);
        assert(drawn(r, i + 1, k, c.records[v].pn)) by {
            reveal(linked);
            reveal(tallied);
        }
    }
}

/// A pair judged is counted.
#[verifier::spinoff_prover]
proof fn lemma_judged_counted(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, to: Addr, p: int, q: int)
    requires
        judged_in_run(h, cfg, l, b, to, p, q),
    ensures
        0 <= p < q < pkts(h, b).len(),
        pkts(h, b)[p].k == pkts(h, b)[q].k,
        is_counted(b, pkts(h, b)[q].k, pkts(h, b)[q].pn),
{
    hide(tls);
    hide(rtt);
    hide(pc_duration);
    hide(est_of);
    hide(mad_of);
    hide(too_old);
    hide(time_of);
    hide(lost_together);
    hide(named_between);
    hide(pkts);
    hide(is_acked);
    hide(is_lost);
    hide(is_counted);
}

/// The later packet of a pair that the acts judge at a take is one that the controller has taken.
#[verifier::spinoff_prover]
proof fn lemma_new_taken(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>, to: Addr, p: int, q: int, u: int, v: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        linked(a, r, i),
        takes_judged(r.at(i), r.steps[i].act),
        ({
            let ys = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
            &&& judged_in_run(h, cfg, l, a.push(ys[0]), to, p, q)
            &&& pkts(h, a + ys) == pkts(h, a)
        }),
        r.at(i).v.backlog.len() > 0,
        shown_in(r.at(i).v.backlog[0], pkts(h, a)[p], pkts(h, a)[q], u, v),
    ensures
        v <= r.at(i).v.backlog[0].next,
{
    hide(judged_in_run);
    hide(pkts);
    hide(step_acts);
    assert(takes(r.at(i), r.steps[i].act).len() > 0 && (r.at(i).v.backlog[0].lost || r.at(i).v.backlog[0].gen == r.at(i).v.space_gen[r.at(i).v.backlog[0].space as int])) by {
        reveal(takes_live);
    }
    let ys = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
    let d = ys[0];
    let c = r.at(i).v.backlog[0];
    let (y, z) = (pkts(h, a)[p], pkts(h, a)[q]);
    let b = a + ys;
    lemma_linked_step(a, r, i, m);
    lemma_taken_act(r.at(i), r.steps[i].act, r.steps[i].to, m);
    assert(a.push(d) + ys.skip(1) =~= b);
    lemma_judged_counted(h, cfg, l, a.push(d), to, p, q);
    crate::judged_run::lemma_pkts_cat(h, a.push(d), ys.skip(1));
    assert(pkts(h, a.push(d))[p] == y && pkts(h, a.push(d))[q] == z);
    lemma_counted_cat(a.push(d), ys.skip(1));
    assert(c.records[v].pn == z.pn && sp(y.k) == c.space && 0 <= v < c.records.len() && y.k == z.k);
    assert(is_counted(b, y.k, c.records[v].pn));
    lemma_counted_taken(b, r, i, y.k, v);
}

/// The batch begun is told after a step that takes a judged packet.
#[verifier::spinoff_prover]
proof fn lemma_told_taken(a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>, x: Addr)
    requires
        ld_ok(r) && homed(r, 0) && unreset(r),
        0 <= i < r.steps.len(),
        slot_addr(m, 0) == x,
        takes_judged(r.at(i), r.steps[i].act),
        linked(a, r, i),
        told_front(a, r, i, x),
    ensures
        told_front(a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), r, i + 1, x),
{
    hide(step_acts);
    let ys = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
    let q = r.at(i + 1).v.backlog;
    assert(told_front(a + ys, r, i + 1, x)) by {
        reveal(told_front);
        if q.len() > 0 && pc_due(r.at(i + 1).v, q[0]) && shown_before(r.at(i + 1), q[0]) {
            let d = q[0];
            let p = r.at(i).v.backlog;
            lemma_at(r, i);
            lemma_fit(r, i);
            lemma_queue_moves(r.at(i), r.steps[i].act, r.at(i + 1));
            assert(takes(r.at(i), r.steps[i].act).len() > 0 && p.len() > 0 && r.steps[i].act is Pump && r.at(i).v.teardown == 0) by {
                reveal(takes_live);
            }
            let c = p[0];
            if c.next + 1 >= c.records.len() {
                assert(d == p[1]);
                lemma_begun(r, i);
                assert(pc_before(d, 0) =~= Seq::<SpecRecord>::empty());
                assert(false);
            }
            assert(d == (SpecRecBatch { next: c.next + 1, ..c }));
            lemma_gone_range(r, i, i + 1, space_kind(c.space));
            assert(pc_before(d, 0) == pc_upto(c));
            if shown_before(r.at(i), c) {
                assert(lot_told(a, c, x));
                lemma_lot_told_more(a, ys, c, x);
                assert(lot_told(a + ys, d, x));
            } else {
                lemma_told_declared(a, r, i, m, x);
            }
        }
    }
}

/// The take that first shows a pair of a discardable batch counts it.
#[verifier::spinoff_prover]
proof fn lemma_told_declared(a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>, x: Addr)
    requires
        ld_ok(r) && homed(r, 0) && unreset(r),
        0 <= i < r.steps.len(),
        slot_addr(m, 0) == x,
        takes_judged(r.at(i), r.steps[i].act),
        r.steps[i].act is Pump && r.at(i).v.teardown == 0 && r.at(i).v.backlog.len() > 0,
        linked(a, r, i),
        !shown_before(r.at(i), r.at(i).v.backlog[0]),
        shown_before(r.at(i + 1), SpecRecBatch { next: r.at(i).v.backlog[0].next + 1, ..r.at(i).v.backlog[0] }),
    ensures
        lot_told(a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), SpecRecBatch {
            next: r.at(i).v.backlog[0].next + 1,
            ..r.at(i).v.backlog[0]
        }, x),
{
    hide(step_acts);
    let ys = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
    let c = r.at(i).v.backlog[0];
    let d = SpecRecBatch { next: c.next + 1, ..c };
    assert(pc_before(d, 0) == pc_upto(c));
    assert(!shown_before(r.at(i + 1), c)) by {
        if shown_before(r.at(i + 1), c) {
            lemma_shown_taken(r, i);
        }
    }
    assert(pc_due(r.at(i).v, c)) by {
        reveal(takes_live);
    }
    lemma_unreset(r, 0, i);
    lemma_unreset(r, 0, i + 1);
    assert(declares(r.at(i), r.steps[i].act, r.at(i + 1).v, 0));
    let f = lemma_declared_acts(r, i, m, x);
    lemma_lot_lost(a, r, i);
    let n = a.len() as int + 1;
    let b = a + ys;
    assert(b[n] == (Act::Persist { to: x }));
    assert(b.take(n) =~= a + seq![f]);
    assert forall|y: int| 0 <= y < d.records.len() implies is_lost(b.take(n), space_kind(d.space), (#[trigger] d.records[y]).pn) by {
        lemma_lost_on(a, seq![f], space_kind(c.space), c.records[y].pn);
    }
    assert(lot_told(b, d, x));
}

/// Of one pair, after a step that takes a packet of a space in use.
#[verifier::spinoff_prover]
proof fn lemma_fated_taken(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr, n: int, to: Addr, p: int, q: int)
    requires
        beside(h, a, r, fs, m, x),
        0 <= i < r.steps.len(),
        n_sent(r, i) <= flights(h, a).len(),
        linked(a, r, i),
        lotted(h, a, r, i),
        stamps(h, a, r, i),
        judged_all(h, cfg, l, a, r, i, x),
        heard_to(a, r, i),
        slot_addr(m, 0) == x,
        takes_judged(r.at(i), r.steps[i].act),
        ({
            let ys = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
            &&& r.at(i + 1).v.rtt[0].first_sample_time == rtt(h, cfg, l, a.push(ys[0]), x).first_sample_time
            &&& 0 < n <= (a + ys).len()
            &&& judged_in_run(h, cfg, l, (a + ys).take(n), to, p, q)
        }),
    ensures
        fated(h, cfg, l, a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), r, i + 1, n, to, p, q, x),
{
    hide(judged_in_run);
    hide(tls);
    hide(persisted);
    let ys = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
    let b = a + ys;
    let c = r.at(i).v.backlog[0];
    assert(ld_ok(r) && homed(r, 0) && unreset(r)) by {
        reveal(beside);
    }
    lemma_taken_act(r.at(i), r.steps[i].act, r.steps[i].to, m);
    lemma_step_rec(r.at(i), r.steps[i].act, r.steps[i].to, m);
    let d = ys[0];
    assert(a + ys.take(1) =~= a.push(d));
    lemma_pkts_rec(h, a, ys);
    lemma_prefix_pair(h, cfg, l, b, n, to, p, q);
    lemma_seen_lost(h, cfg, l, b, to, p, q);
    let (y, z) = (pkts(h, a)[p], pkts(h, a)[q]);
    if n <= a.len() {
        assert(b.take(n) =~= a.take(n));
        lemma_prefix_pair(h, cfg, l, a, n, to, p, q);
        assert(fated(h, cfg, l, a, r, i, n, to, p, q, x)) by {
            reveal(judged_all);
        }
        if persisted(h, a, to, p, q) {
            lemma_persisted_more(h, a, ys, to, p, q);
        } else if excepted(h, cfg, l, a, r, i, n, p, q) {
            lemma_excepted_more(h, cfg, l, a, ys, r, i, i + 1, n, p, q);
        } else {
            assert(awaited(r, i, y, z));
            lemma_first_kept(r, i, 0);
            let (u, v) = choose|u: int, v: int| #[trigger] shown_in(c, y, z, u, v) && (r.at(i).v.rtt[0].first_sample_time matches Some(f) && f < c.records[u].time);
            assert(c.space >= 2);
            lemma_fated_shown(h, cfg, l, a, r, i, m, x, n, p, q, u, v);
        }
    } else {
        if n > a.len() + 1 {
            assert(b.take(n).last() == ys[n - a.len() - 1]);
            lemma_judged_facts(h, cfg, l, b.take(n), to, p, q);
            assert(ys[n - a.len() - 1] is Persist);
            assert(false);
        }
        assert(b.take(n) =~= a.push(d));
        let (u, v) = lemma_judged_new(h, cfg, l, a, d, r, i, fs, m, x, to, p, q);
        if shown_in(c, y, z, u, v) {
            assert(told_front(a, r, i, x)) by {
                reveal(judged_all);
            }
            lemma_new_taken(h, cfg, l, a, r, i, m, to, p, q, u, v);
            lemma_fated_shown(h, cfg, l, a, r, i, m, x, n, p, q, u, v);
        } else {
            assert(excepted(h, cfg, l, b, r, i + 1, n, p, q));
        }
    }
}

/// The first sample that the controller goes by is the acts'.
proof fn lemma_level_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, x: Addr, e: SpecPathRtt, mad: u64)
    requires
        0 <= i < r.steps.len(),
        r.steps[i].act is Pump,
        level(h, cfg, l, a, x, e, mad),
        ripe_in(r, i, i + 1, e, mad),
    ensures
        r.at(i + 1).v.rtt[0].first_sample_time == rtt(h, cfg, l, a, x).first_sample_time,
{
    reveal(level);
    reveal(ripe_in);
}

/// Step `i` takes a packet of a space in use.
#[verifier::spinoff_prover]
pub proof fn lemma_judged_taken(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr, e: SpecPathRtt, mad: u64)
    requires
        beside(h, a, r, fs, m, x),
        0 <= i < r.steps.len(),
        n_sent(r, i) <= flights(h, a).len(),
        linked(a, r, i),
        lotted(h, a, r, i),
        stamps(h, a, r, i),
        judged_all(h, cfg, l, a, r, i, x),
        slot_addr(m, 0) == x,
        takes_judged(r.at(i), r.steps[i].act),
        level(h, cfg, l, a, x, e, mad),
        ripe_in(r, i, i + 1, e, mad),
        heard_to(a, r, i),
    ensures
        judged_all(h, cfg, l, a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), r, i + 1, x),
{
    let ys = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
    let b = a + ys;
    assert(ld_ok(r) && homed(r, 0) && unreset(r)) by {
        reveal(beside);
    }
    lemma_taken_act(r.at(i), r.steps[i].act, r.steps[i].to, m);
    lemma_step_rec(r.at(i), r.steps[i].act, r.steps[i].to, m);
    let d = ys[0];
    let g = a.push(d);
    assert(a + ys.take(1) =~= g && a + seq![d] =~= g);
    lemma_level_add(h, cfg, l, a, seq![d], x, e, mad);
    lemma_level_first(h, cfg, l, a, r, i, x, e, mad);
    lemma_level_first(h, cfg, l, g, r, i, x, e, mad);
    assert forall|n: int, to: Addr, p: int, q: int| 0 < n <= b.len() && #[trigger] judged_in_run(h, cfg, l, b.take(n), to, p, q) implies fated(h, cfg, l, b, r, i + 1, n, to, p, q, x) by {
        lemma_fated_taken(h, cfg, l, a, r, i, fs, m, x, n, to, p, q);
    }
    assert(told_front(a, r, i, x)) by {
        reveal(judged_all);
    }
    lemma_told_taken(a, r, i, m, x);
    reveal(judged_all);
}

/// Persistent congestion counted right after a packet taken, both packets lost before.
proof fn lemma_both_persisted(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>, x: Addr, p: int, q: int)
    requires
        ys.len() == 2,
        ys[0] is Counted,
        ys[1] == (Act::Persist { to: x }),
        pkts(h, a + ys) == pkts(h, a),
        is_lost(a + ys, pkts(h, a)[p].k, pkts(h, a)[p].pn),
        is_lost(a + ys, pkts(h, a)[q].k, pkts(h, a)[q].pn),
    ensures
        persisted(h, a + ys, x, p, q),
{
    let b = a + ys;
    let n = a.len() as int + 1;
    assert(b[n] == ys[1]);
    assert forall|k: PacketKind, pn: u64| #[trigger] is_lost(b, k, pn) implies is_lost(b.take(n), k, pn) by {
        let e = choose|e: int| 0 <= e < b.len() && ((#[trigger] b[e]) matches Act::Lost { k: j, pn: g, .. } && j == k && g == pn);
        assert(b[e] == if e < a.len() { a[e] } else { ys[e - a.len()] });
        assert(e < a.len());
        assert(b.take(n)[e] == b[e]);
    }
}

/// What the run induction carries of persistent congestion, past step `i`.
pub open spec fn judged_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, x: Addr) -> bool {
    &&& linked(a, r, i)
    &&& lotted(h, a, r, i)
    &&& stamps(h, a, r, i)
    &&& judged_all(h, cfg, l, a, r, i, x)
}

/// Step `i`.
#[verifier::spinoff_prover]
pub proof fn lemma_judged_step(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr, e: SpecPathRtt, mad: u64)
    requires
        beside(h, a, r, fs, m, x),
        timed_anew(r, 0),
        paid(r, 0),
        0 <= i < r.steps.len(),
        n_sent(r, i) <= flights(h, a).len(),
        a.len() > 0,
        judged_at(h, cfg, l, a, r, i, x),
        slot_addr(m, 0) == x,
        crate::home_lots::on_time(r.steps[i].act, time_of(h, a)),
        takes_judged(r.at(i), r.steps[i].act) ==> level(h, cfg, l, a, x, e, mad) && ripe_in(r, i, i + 1, e, mad),
        heard_to(a, r, i),
        // of a step in which the controller takes, or could
        r.steps[i].act is Pump ==> floors(r),
    ensures
        judged_at(h, cfg, l, a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), r, i + 1, x),
{
    hide(step_acts);
    let ys = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
    assert(ld_ok(r) && homed(r, 0) && unreset(r)) by {
        reveal(beside);
    }
    assert(r.steps[i].act is Pump ==> aged(r, i + 1)) by {
        if r.steps[i].act is Pump {
            reveal(floors);
            reveal(aged);
        }
    }
    assert(takes_judged(r.at(i), r.steps[i].act) ==> r.steps[i].act is Pump) by {
        reveal(takes_judged);
    }
    lemma_linked_step(a, r, i, m);
    lemma_lotted_step(h, a, r, i, m);
    lemma_stamps_step(h, a, r, i, m);
    if takes_judged(r.at(i), r.steps[i].act) {
        lemma_judged_taken(h, cfg, l, a, r, i, fs, m, x, e, mad);
    } else {
        assert forall|n: int, to: Addr, p: int, q: int| a.len() < n <= (a + ys).len() implies !#[trigger] judged_in_run(h, cfg, l, (a + ys).take(n), to, p, q) by {
            lemma_refused_none(h, cfg, l, a, r, i, fs, m, x, n, to, p, q);
        }
        lemma_judged_more(h, cfg, l, a, ys, r, i, i + 1, x);
    }
}

} // verus!

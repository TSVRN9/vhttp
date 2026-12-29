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
use quic::api_spec::ld_run::{paid, timed_anew};
use crate::home_lots::*;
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
use quic::api_spec::ld_anew::lemma_queue_moves;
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
use quic::api_spec::ld_lots::{all_of, lemma_batch_whole, lemma_first_kept, lemma_kept_from, speaks, takes_live, theorem_lots};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_order::lemma_sents_rise;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::{homed, lemma_homed, lemma_unreset, unreset};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_persist::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::{declares, lemma_sents_eliciting};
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

/// An ACK frame of `b` named a number between those of packets `x` and `y`.
pub open spec fn heard_between(b: Seq<Act>, x: Pkt, y: Pkt) -> bool {
    exists|pn: u64| #[trigger] heard_ack(b, x.k, pn) && x.pn < pn < y.pn
}

/// Packets `x` and `y` are records `u` and `v` of the lost batch `b`, and show persistent congestion by its floor and its round trip.
pub open spec fn shown_in(b: SpecRecBatch, x: Pkt, y: Pkt, mad: u64, u: int, v: int) -> bool {
    let (s, t) = (b.records[u], b.records[v]);
    &&& b.lost && b.space == sp(x.k)
    &&& 0 <= u < v < b.records.len()
    &&& in_order(b.records)
    &&& s.pn == x.pn && t.pn == y.pn
    &&& s.path == 0 && s.ack_eliciting && !s.path_datagram && s.epoch == 0
    &&& t.path == 0 && t.ack_eliciting && !t.path_datagram && t.epoch == 0
    &&& b.floor < s.time
    &&& t.time - s.time > est_dur(b.est, 0, mad)
    &&& forall|w: int| u < w <= v ==> !(#[trigger] b.records[w]).acked_before
}

/// ... sent after the path's first sample.
pub open spec fn sampled_in(r: LdRun, i: int, b: SpecRecBatch, x: Pkt, y: Pkt, mad: u64) -> bool {
    exists|u: int, v: int| #[trigger] shown_in(b, x, y, mad, u, v) && (r.at(i).v.rtt[0].first_sample_time matches Some(f) && f < b.records[u].time)
}

/// They are of the batch that the controller has begun.
pub open spec fn awaited(r: LdRun, i: int, x: Pkt, y: Pkt, mad: u64) -> bool {
    let q = r.at(i).v.backlog;
    q.len() > 0 && q[0].next > 0 && sampled_in(r, i, q[0], x, y, mad)
}

/// The client's `max_ack_delay` when the first `n` acts were done.
pub open spec fn mad_then(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int) -> u64 {
    their_mad(tls(h, cfg, l, a.take(n)).1)
}

/// ... was less than it is after all of them: the client's parameters came since, with a greater one than the default.
pub open spec fn mad_raised(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int) -> bool {
    their_mad(tls(h, cfg, l, a).1) > mad_then(h, cfg, l, a, n)
}

/// What excuses packets `p` and `q`, judged by the first `n` acts.
pub open spec fn excepted(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, n: int, p: int, q: int) -> bool {
    let (x, y) = (pkts(h, a)[p], pkts(h, a)[q]);
    ||| given_up(r.at(i), x.k)
    ||| heard_between(a.take(n), x, y)
    ||| mad_raised(h, cfg, l, a, n)
}

pub open spec fn fated(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, n: int, to: Addr, p: int, q: int, x: Addr) -> bool {
    ||| persisted(h, a, to, p, q)
    ||| excepted(h, cfg, l, a, r, i, n, p, q)
    ||| to == x && awaited(r, i, pkts(h, a)[p], pkts(h, a)[q], mad_then(h, cfg, l, a, n))
}

/// Each pair that a prefix of the acts judged, by what that prefix held.
#[verifier::opaque]
pub open spec fn judged_all(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, x: Addr) -> bool {
    forall|n: int, to: Addr, p: int, q: int| 0 < n <= a.len() && #[trigger] judged_in_run(h, cfg, l, a.take(n), to, p, q) ==> fated(h, cfg, l, a, r, i, n, to, p, q, x)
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
            &&& z.time - y.time > pc_duration(est_of(b, z.k, z.pn), their_mad(tls(h, cfg, l, b).1))
            &&& one_run(b, y, z)
            &&& b.len() > 0 && (b.last() matches Act::Counted { k, pn, .. } && k == y.k && (pn == y.pn || pn == z.pn))
            &&& forall|n: int| 0 <= n < b.len() && ((#[trigger] b[n]) matches Act::Acked { k, .. } && k != y.k) ==> time_of(h, b.take(n)) < y.time
        }),
{
    hide(tls);
    hide(rtt);
    hide(their_mad);
    hide(pc_duration);
    hide(est_of);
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

/// A greater `max_ack_delay` than a prefix had stays.
proof fn lemma_raised_more(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>, n: int)
    requires
        0 <= n <= a.len(),
        mad_raised(h, cfg, l, a, n),
    ensures
        mad_raised(h, cfg, l, a + ys, n),
{
    hide(tls);
    let b = a.take(n);
    assert((a + ys).take(n) =~= b);
    assert(b + a.skip(n) =~= a);
    if peer_params(tls(h, cfg, l, b).1) is Some {
        crate::home_excepted::lemma_params_stay(h, cfg, l, b, a.skip(n));
    } else if peer_params(tls(h, cfg, l, a).1) is Some {
        crate::home_excepted::lemma_params_stay(h, cfg, l, a, ys);
    }
}

/// What a step leaves: a space given up, a number named, a greater delay.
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
    hide(tls);
    let x = pkts(h, a)[p];
    crate::judged_run::lemma_pkts_cat(h, a, ys);
    assert(pkts(h, a + ys)[p] == x && pkts(h, a + ys)[q] == pkts(h, a)[q]);
    assert((a + ys).take(n) =~= a.take(n));
    lemma_gone_range(r, i, j, x.k);
    if mad_raised(h, cfg, l, a, n) {
        lemma_raised_more(h, cfg, l, a, ys, n);
    }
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
#[verifier::spinoff_prover]
proof fn lemma_judged_gone(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>, r: LdRun, i: int, j: int, n: int, to: Addr, p: int, q: int)
    requires
        ld_ok(r),
        0 <= i <= j <= i + 1,
        j <= r.steps.len(),
        forall|e: int| 0 <= e < ys.len() ==> ((#[trigger] ys[e]) matches Act::Counted { k, .. } ==> given_up(r.at(i), k)),
        a.len() < n <= (a + ys).len(),
        judged_in_run(h, cfg, l, (a + ys).take(n), to, p, q),
    ensures
        0 <= p < q < pkts(h, a + ys).len(),
        excepted(h, cfg, l, a + ys, r, j, n, p, q),
{
    hide(judged_in_run);
    hide(tls);
    hide(pkts);
    let c = (a + ys).take(n);
    lemma_judged_facts(h, cfg, l, c, to, p, q);
    assert(c + (a + ys).skip(n) =~= a + ys);
    crate::judged_run::lemma_pkts_cat(h, c, (a + ys).skip(n));
    assert(pkts(h, c)[p] == pkts(h, a + ys)[p]);
    assert(c.last() == ys[n - a.len() - 1]);
    lemma_gone_range(r, i, j, pkts(h, a + ys)[p].k);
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
        i < j ==> !takes_live(r.at(i), r.steps[i].act),
        judged_all(h, cfg, l, a, r, i, x),
        forall|n: int| 0 <= n < ys.len() ==> ((#[trigger] ys[n]) matches Act::Counted { k, .. } ==> given_up(r.at(i), k)),
    ensures
        judged_all(h, cfg, l, a + ys, r, j, x),
{
    hide(judged_in_run);
    hide(persisted);
    hide(excepted);
    hide(shown_in);
    hide(tls);
    hide(their_mad);
    reveal(judged_all);
    let b = a + ys;
    assert forall|n: int, to: Addr, p: int, q: int| 0 < n <= b.len() && #[trigger] judged_in_run(h, cfg, l, b.take(n), to, p, q) implies fated(h, cfg, l, b, r, j, n, to, p, q, x) by {
        if n > a.len() {
            lemma_judged_gone(h, cfg, l, a, ys, r, i, j, n, to, p, q);
        } else {
            assert(b.take(n) =~= a.take(n));
            lemma_prefix_pair(h, cfg, l, a, n, to, p, q);
            lemma_seen_lost(h, cfg, l, a, to, p, q);
            crate::judged_run::lemma_pkts_cat(h, a, ys);
            assert(pkts(h, b)[p] == pkts(h, a)[p] && pkts(h, b)[q] == pkts(h, a)[q]);
            assert(mad_then(h, cfg, l, b, n) == mad_then(h, cfg, l, a, n));
            assert(fated(h, cfg, l, a, r, i, n, to, p, q, x));
            if persisted(h, a, to, p, q) {
                lemma_persisted_more(h, a, ys, to, p, q);
            } else if excepted(h, cfg, l, a, r, i, n, p, q) {
                lemma_excepted_more(h, cfg, l, a, ys, r, i, j, n, p, q);
            } else if i < j {
                let (y, z) = (pkts(h, a)[p], pkts(h, a)[q]);
                let mad = mad_then(h, cfg, l, a, n);
                let c = r.at(i).v.backlog[0];
                if takes(r.at(i), r.steps[i].act).len() > 0 {
                    lemma_front_gone(r, i, y, z, mad);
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
proof fn lemma_front_gone(r: LdRun, i: int, y: Pkt, z: Pkt, mad: u64)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        awaited(r, i, y, z, mad),
        r.at(i).v.backlog[0].gen != r.at(i).v.space_gen[r.at(i).v.backlog[0].space as int],
    ensures
        given_up(r.at(i), y.k),
{
    let c = r.at(i).v.backlog[0];
    let (u, v) = choose|u: int, v: int| #[trigger] shown_in(c, y, z, mad, u, v);
    lemma_stale_gone(r, i);
    assert(sp(space_kind(c.space)) == sp(y.k));
}

/// A step that takes no packet of a space in use counts only packets of spaces given up.
proof fn lemma_counts_gone(r: LdRun, i: int, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        !takes_live(r.at(i), r.steps[i].act),
    ensures
        forall|n: int| 0 <= n < step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m).len() ==> ((#[trigger] step_acts(
            r.at(i),
            r.steps[i].act,
            r.steps[i].to,
            m,
        )[n]) matches Act::Counted { k, .. } ==> given_up(r.at(i), k)),
{
    let (s, act, t) = (r.at(i), r.steps[i].act, r.steps[i].to);
    if takes(s, act).len() > 0 && s.v.backlog[0].lost && s.v.backlog[0].gen != s.v.space_gen[s.v.backlog[0].space as int] {
        lemma_taken_act(s, act, t, m);
        lemma_stale_gone(r, i);
    } else {
        lemma_untaken_acts(s, act, t, m);
    }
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
            &&& g == u
            &&& c.lost && in_order(c.records)
            &&& 0 <= y < c.records.len() && 0 <= z < c.records.len()
            &&& c.records[y] == r.at(g).fl[sp(k)][y] && c.records[z] == r.at(g).fl[sp(k)][z]
            &&& c.records.len() <= r.at(g).fl[sp(k)].len()
            &&& forall|w: int| 0 <= w < c.records.len() ==> #[trigger] c.records[w] == r.at(g).fl[sp(k)][w]
        }),
{
    hide(pushed);
    hide(is_acked);
    let c = r.at(i).v.backlog[0];
    let e = c.next as int;
    let w = if c.records[e].pn == yn { y } else { z };
    let pn = c.records[e].pn;
    if !c.lost {
        let f = r.steps[g].act->Acked_i + e;
        assert(acks_at(r, g, k, f) && c.records[e] == r.at(g).fl[sp(k)][f]);
        assert(is_acked(a, k, pn)) by {
            reveal(linked);
            reveal(known);
        }
        assert(false);
    }
    assert(loses_at(r, g, k, e) && c.records[e] == r.at(g).fl[sp(k)][e]);
    if g < u {
        theorem_detected_once(r, g, u, k, e, w);
    } else if u < g {
        theorem_detected_once(r, u, g, k, w, e);
    }
    assert(loses_at(r, g, k, y) && loses_at(r, g, k, z));
    lemma_flight(r, g, k);
    assert forall|s: int, t: int| 0 <= s < t < c.records.len() implies (#[trigger] c.records[s]).pn < (#[trigger] c.records[t]).pn by {
        assert(c.records[s] == r.at(g).fl[sp(k)][s] && c.records[t] == r.at(g).fl[sp(k)][t]);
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
        takes_live(r.at(i), r.steps[i].act),
        d matches Act::Counted { k, pn, .. } && k == space_kind(r.at(i).v.backlog[0].space) && pn == r.at(i).v.backlog[0].records[r.at(i).v.backlog[0].next as int].pn,
        r.at(i + 1).v.rtt[0].first_sample_time == rtt(h, cfg, l, a.push(d), x).first_sample_time,
        judged_in_run(h, cfg, l, a.push(d), to, p, q),
        heard_to(a, r, i),
    ensures
        to == x,
        r.at(i + 1).v.rtt[0].first_sample_time matches Some(f) && f < r.at(i).v.backlog[0].records[o.0].time,
        0 <= o.0 < r.at(i).v.backlog[0].records.len(),
        shown_in(r.at(i).v.backlog[0], pkts(h, a)[p], pkts(h, a)[q], their_mad(tls(h, cfg, l, a.push(d)).1), o.0, o.1) || heard_between(a.push(d), pkts(h, a)[p], pkts(h, a)[q]),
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
    lemma_pair_order(h, a, r, i, fs, m, x, g, k, y1, z1, p, q);
    assert(in_order(c.records)) by {
        lemma_flight(r, g, k);
        assert forall|s: int, t: int| 0 <= s < t < c.records.len() implies (#[trigger] c.records[s]).pn < (#[trigger] c.records[t]).pn by {
            assert(c.records[s] == r.at(g).fl[sp(k)][s] && c.records[t] == r.at(g).fl[sp(k)][t]);
        }
    }
    assert(c.records[0].time <= c.records[y1].time) by {
        lemma_flight(r, g, k);
        assert(c.records[0] == r.at(g).fl[sp(k)][0] && c.records[y1] == r.at(g).fl[sp(k)][y1]);
        quic::api_spec::ld_due::lemma_times_rise(r, g, k, 0, y1);
    }
    lemma_floor_before(h, a, d, r, i, y);
    lemma_est_then(a, d, r, i, g, k, z1, their_mad(tls(h, cfg, l, b).1));
    if exists|w: int| y1 < w <= z1 && (#[trigger] c.records[w]).acked_before {
        let w = choose|w: int| y1 < w <= z1 && (#[trigger] c.records[w]).acked_before;
        lemma_flag_heard(a, d, r, i, g, k, y1, z1, w);
    }
    (y1, z1)
}

/// A record of the batch that says it follows one acknowledged: a frame of the acts named a number before it.
#[verifier::spinoff_prover]
proof fn lemma_flag_heard(a: Seq<Act>, d: Act, r: LdRun, i: int, g: int, k: PacketKind, y: int, z: int, w: int)
    requires
        ld_ok(r),
        0 <= g < i <= r.steps.len(),
        heard_to(a, r, i),
        r.at(i).v.backlog.len() > 0,
        ({
            let c = r.at(i).v.backlog[0];
            &&& in_order(c.records)
            &&& 0 <= y < w <= z < c.records.len()
            &&& c.records.len() <= r.at(g).fl[sp(k)].len()
            &&& forall|v: int| 0 <= v < c.records.len() ==> #[trigger] c.records[v] == r.at(g).fl[sp(k)][v]
            &&& c.records[w].acked_before
        }),
    ensures
        exists|pn: u64| #[trigger] heard_ack(a.push(d), k, pn) && r.at(i).v.backlog[0].records[y].pn < pn < r.at(i).v.backlog[0].records[z].pn,
{
    let c = r.at(i).v.backlog[0];
    let s = r.at(g).fl[sp(k)];
    theorem_flagged(r, g, k);
    assert(c.records[w] == s[w] && c.records[w - 1] == s[w - 1]);
    reveal(flagged);
    assert(between(told_nums(r, g, k), s[w - 1].pn, s[w].pn as int));
    let pn = choose|pn: u64| #[trigger] told_nums(r, g, k).contains(pn) && s[w - 1].pn < pn && pn < s[w].pn as int;
    let v = choose|v: int| 0 <= v < g && #[trigger] names_at(r, v, k, pn);
    assert(heard_ack(a, k, pn)) by {
        reveal(heard_to);
    }
    assert(a + seq![d] =~= a.push(d));
    lemma_heard_on(a, seq![d], k, pn);
    assert(c.records[y].pn <= c.records[w - 1].pn) by {
        if y < w - 1 {
            assert(c.records[y].pn < c.records[w - 1].pn);
        }
    }
    assert(c.records[w].pn <= c.records[z].pn) by {
        if w < z {
            assert(c.records[w].pn < c.records[z].pn);
        }
    }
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
proof fn lemma_est_then(a: Seq<Act>, d: Act, r: LdRun, i: int, g: int, k: PacketKind, z: int, mad: u64)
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
        est_dur(r.at(i).v.backlog[0].est, 0, mad) == pc_duration(est_of(a.push(d), k, r.at(g).fl[sp(k)][z].pn), mad),
{
    hide(pc_duration);
    hide(est_dur);
    let c = r.at(i).v.backlog[0];
    let pn = r.at(g).fl[sp(k)][z].pn;
    assert(is_lost(a, k, pn) && est_of(a, k, pn) == r.at(g).v.rtt[0]) by {
        reveal(linked);
        reveal(known);
    }
    lemma_lost_on(a, seq![d], k, pn);
    assert(a + seq![d] =~= a.push(d));
    lemma_homed(r, 0, g);
    assert(c.est == r.at(g).v.rtt && c.est.dom().contains(0));
    lemma_est_dur(c.est, 0, mad);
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

/// The step that takes the last packet of the batch declares persistent congestion for the two, also by a `max_ack_delay` no greater than
/// the one they were shown by.
#[verifier::spinoff_prover]
proof fn lemma_ends_declared(r: LdRun, i: int, y: Pkt, z: Pkt, mad: u64, then: u64, u: int, v: int)
    requires
        ld_ok(r),
        homed(r, 0),
        unreset(r),
        0 <= i < r.steps.len(),
        takes_live(r.at(i), r.steps[i].act),
        r.steps[i].act->Pump_mad == mad,
        mad <= then,
        r.at(i).v.backlog[0].next + 1 >= r.at(i).v.backlog[0].records.len(),
        shown_in(r.at(i).v.backlog[0], y, z, then, u, v),
        r.at(i + 1).v.rtt[0].first_sample_time matches Some(f) && f < r.at(i).v.backlog[0].records[u].time,
    ensures
        declares(r.at(i), r.steps[i].act, r.at(i + 1).v, 0),
{
    lemma_unreset(r, 0, i + 1);
    lemma_at(r, i);
    assert(est_dur(r.at(i).v.backlog[0].est, 0, mad) <= est_dur(r.at(i).v.backlog[0].est, 0, then));
    theorem_judged(r, i, 0, r.at(i + 1).v, y.k, u, v);
}

/// ... when the step takes its last packet.
#[verifier::spinoff_prover]
proof fn lemma_fated_last(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>, x: Addr, mad: u64, then: u64, n: int, p: int, q: int, u: int, v: int)
    requires
        ld_ok(r) && homed(r, 0) && unreset(r),
        0 <= i < r.steps.len(),
        slot_addr(m, 0) == x,
        takes_live(r.at(i), r.steps[i].act),
        0 <= n <= (a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m)).len(),
        mad <= then,
        mad_then(h, cfg, l, a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), n) == then,
        shown_in(r.at(i).v.backlog[0], pkts(h, a)[p], pkts(h, a)[q], then, u, v),
        r.at(i + 1).v.rtt[0].first_sample_time matches Some(f) && f < r.at(i).v.backlog[0].records[u].time,
        ({
            let ys = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
            &&& r.steps[i].act->Pump_mad == mad
            &&& pkts(h, a + ys) == pkts(h, a)
            &&& is_lost(a + ys, pkts(h, a)[p].k, pkts(h, a)[p].pn)
            &&& is_lost(a + ys, pkts(h, a)[q].k, pkts(h, a)[q].pn)
        }),
        r.at(i).v.backlog[0].next + 1 >= r.at(i).v.backlog[0].records.len(),
    ensures
        fated(h, cfg, l, a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), r, i + 1, n, x, p, q, x),
{
    hide(tls);
    let ys = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
    let c = r.at(i).v.backlog[0];
    let (y, z) = (pkts(h, a)[p], pkts(h, a)[q]);
    lemma_ends_declared(r, i, y, z, mad, then, u, v);
    let f = lemma_declared_acts(r, i, m, x);
    assert(ys[1] == (Act::Persist { to: x }));
    lemma_both_persisted(h, a, ys, x, p, q);
}

/// ... when packets of it still wait.
#[verifier::spinoff_prover]
proof fn lemma_fated_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>, x: Addr, mad: u64, then: u64, n: int, p: int, q: int, u: int, v: int)
    requires
        ld_ok(r) && homed(r, 0) && unreset(r),
        0 <= i < r.steps.len(),
        slot_addr(m, 0) == x,
        takes_live(r.at(i), r.steps[i].act),
        0 <= n <= (a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m)).len(),
        mad <= then,
        mad_then(h, cfg, l, a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), n) == then,
        shown_in(r.at(i).v.backlog[0], pkts(h, a)[p], pkts(h, a)[q], then, u, v),
        r.at(i + 1).v.rtt[0].first_sample_time matches Some(f) && f < r.at(i).v.backlog[0].records[u].time,
        ({
            let ys = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
            &&& r.steps[i].act->Pump_mad == mad
            &&& pkts(h, a + ys) == pkts(h, a)
            &&& is_lost(a + ys, pkts(h, a)[p].k, pkts(h, a)[p].pn)
            &&& is_lost(a + ys, pkts(h, a)[q].k, pkts(h, a)[q].pn)
        }),
        r.at(i).v.backlog[0].next + 1 < r.at(i).v.backlog[0].records.len(),
    ensures
        fated(h, cfg, l, a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), r, i + 1, n, x, p, q, x),
{
    hide(tls);
    let ys = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
    let c = r.at(i).v.backlog[0];
    let (y, z) = (pkts(h, a)[p], pkts(h, a)[q]);
    lemma_at(r, i);
    lemma_queue_moves(r.at(i), r.steps[i].act, r.at(i + 1));
    let d = r.at(i + 1).v.backlog[0];
    assert(d == (SpecRecBatch { next: c.next + 1, ..c }));
    assert(shown_in(d, y, z, then, u, v)) by {
        reveal(shown_in);
    }
    assert(sampled_in(r, i + 1, d, y, z, then));
}

/// Of a pair that the batch begun shows.
#[verifier::spinoff_prover]
proof fn lemma_fated_shown(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>, x: Addr, mad: u64, then: u64, n: int, p: int, q: int, u: int, v: int)
    requires
        ld_ok(r) && homed(r, 0) && unreset(r),
        0 <= i < r.steps.len(),
        slot_addr(m, 0) == x,
        takes_live(r.at(i), r.steps[i].act),
        0 <= n <= (a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m)).len(),
        mad <= then,
        mad_then(h, cfg, l, a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), n) == then,
        shown_in(r.at(i).v.backlog[0], pkts(h, a)[p], pkts(h, a)[q], then, u, v),
        r.at(i + 1).v.rtt[0].first_sample_time matches Some(f) && f < r.at(i).v.backlog[0].records[u].time,
        ({
            let ys = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
            &&& r.steps[i].act->Pump_mad == mad
            &&& pkts(h, a + ys) == pkts(h, a)
            &&& is_lost(a + ys, pkts(h, a)[p].k, pkts(h, a)[p].pn)
            &&& is_lost(a + ys, pkts(h, a)[q].k, pkts(h, a)[q].pn)
        }),
    ensures
        fated(h, cfg, l, a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), r, i + 1, n, x, p, q, x),
{
    if r.at(i).v.backlog[0].next + 1 >= r.at(i).v.backlog[0].records.len() {
        lemma_fated_last(h, cfg, l, a, r, i, m, x, mad, then, n, p, q, u, v);
    } else {
        lemma_fated_kept(h, cfg, l, a, r, i, m, x, mad, then, n, p, q, u, v);
    }
}

/// Of one pair, after a step that takes a packet of a space in use.
#[verifier::spinoff_prover]
proof fn lemma_fated_taken(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr, mad: u64, n: int, to: Addr, p: int, q: int)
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
        takes_live(r.at(i), r.steps[i].act),
        ({
            let ys = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
            &&& r.steps[i].act->Pump_mad == mad && their_mad(tls(h, cfg, l, a).1) == mad && their_mad(tls(h, cfg, l, a.push(ys[0])).1) == mad
            &&& r.at(i + 1).v.rtt[0].first_sample_time == rtt(h, cfg, l, a.push(ys[0]), x).first_sample_time
            &&& their_mad(tls(h, cfg, l, a + ys).1) == mad
            &&& 0 < n <= (a + ys).len()
            &&& judged_in_run(h, cfg, l, (a + ys).take(n), to, p, q)
        }),
    ensures
        fated(h, cfg, l, a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), r, i + 1, n, to, p, q, x),
{
    hide(judged_in_run);
    hide(tls);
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
        assert(mad_then(h, cfg, l, b, n) == mad_then(h, cfg, l, a, n));
        lemma_prefix_pair(h, cfg, l, a, n, to, p, q);
        assert(fated(h, cfg, l, a, r, i, n, to, p, q, x)) by {
            reveal(judged_all);
        }
        let then = mad_then(h, cfg, l, a, n);
        if persisted(h, a, to, p, q) {
            lemma_persisted_more(h, a, ys, to, p, q);
        } else if excepted(h, cfg, l, a, r, i, n, p, q) {
            lemma_excepted_more(h, cfg, l, a, ys, r, i, i + 1, n, p, q);
        } else if mad > then {
            assert(mad_raised(h, cfg, l, b, n));
        } else {
            assert(awaited(r, i, y, z, then));
            lemma_first_kept(r, i, 0);
            let (u, v) = choose|u: int, v: int| #[trigger] shown_in(c, y, z, then, u, v) && (r.at(i).v.rtt[0].first_sample_time matches Some(f) && f < c.records[u].time);
            lemma_fated_shown(h, cfg, l, a, r, i, m, x, mad, then, n, p, q, u, v);
        }
    } else {
        if n > a.len() + 1 {
            assert(b.take(n).last() == ys[n - a.len() - 1]);
            lemma_judged_facts(h, cfg, l, b.take(n), to, p, q);
            assert(ys[n - a.len() - 1] is Persist);
            assert(false);
        }
        assert(b.take(n) =~= a.push(d));
        assert(mad_then(h, cfg, l, b, n) == mad);
        let (u, v) = lemma_judged_new(h, cfg, l, a, d, r, i, fs, m, x, to, p, q);
        if shown_in(c, y, z, mad, u, v) {
            lemma_fated_shown(h, cfg, l, a, r, i, m, x, mad, mad, n, p, q, u, v);
        } else {
            assert(excepted(h, cfg, l, b, r, i + 1, n, p, q));
        }
    }
}

/// The first sample and the `max_ack_delay` that the controller goes by are the acts'.
proof fn lemma_level_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, x: Addr, e: SpecPathRtt, mad: u64)
    requires
        0 <= i < r.steps.len(),
        r.steps[i].act is Pump,
        level(h, cfg, l, a, x, e, mad),
        ripe_in(r, i, i + 1, e, mad),
    ensures
        r.steps[i].act->Pump_mad == mad,
        their_mad(tls(h, cfg, l, a).1) == mad,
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
        takes_live(r.at(i), r.steps[i].act),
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
    assert(their_mad(tls(h, cfg, l, b).1) == mad) by {
        lemma_step_rec(r.at(i), r.steps[i].act, r.steps[i].to, m);
        lemma_level_add(h, cfg, l, a, ys, x, e, mad);
        lemma_level_first(h, cfg, l, b, r, i, x, e, mad);
    }
    assert forall|n: int, to: Addr, p: int, q: int| 0 < n <= b.len() && #[trigger] judged_in_run(h, cfg, l, b.take(n), to, p, q) implies fated(h, cfg, l, b, r, i + 1, n, to, p, q, x) by {
        lemma_fated_taken(h, cfg, l, a, r, i, fs, m, x, mad, n, to, p, q);
    }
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
        takes_live(r.at(i), r.steps[i].act) ==> level(h, cfg, l, a, x, e, mad) && ripe_in(r, i, i + 1, e, mad) && heard_to(a, r, i),
    ensures
        judged_at(h, cfg, l, a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), r, i + 1, x),
{
    hide(step_acts);
    let ys = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
    assert(ld_ok(r) && homed(r, 0) && unreset(r)) by {
        reveal(beside);
    }
    lemma_linked_step(a, r, i, m);
    lemma_lotted_step(h, a, r, i, m);
    lemma_stamps_step(h, a, r, i, m);
    if takes_live(r.at(i), r.steps[i].act) {
        lemma_judged_taken(h, cfg, l, a, r, i, fs, m, x, e, mad);
    } else {
        lemma_counts_gone(r, i, m);
        lemma_judged_more(h, cfg, l, a, ys, r, i, i + 1, x);
    }
}

} // verus!

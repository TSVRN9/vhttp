//! The persistent congestion duration that a lost batch waits with is the one the statement gives its packets (`master::lost_duration`): that of
//! when they were declared lost (RFC 9002 B.8), whatever the acts went on to do.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
use crate::woven::*;
use crate::decided::decided;
use crate::home::{lemma_mute_add, mute_act};
use crate::late::lemma_rec_idle;
use crate::ruling::over;
use crate::strip::is_rec;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{dur_on, pc_duration, pc_durs, sp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fence::{lemma_queue_from, pushed, same_batch};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::ld_step;
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
use quic::datagram::PathId;
use quic::payload::PacketKind;

verus! {

/// Every lost batch of `s` that could show persistent congestion waits with the durations of its packets' losses among the acts `a`. An evicted
/// packet's batch holds it alone, and one packet shows none.
#[verifier::opaque]
pub open spec fn priced(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: LdState, z: PathId, x: Addr) -> bool {
    forall|m: int, y: int|
        0 <= m < s.v.backlog.len() && (#[trigger] s.v.backlog[m]).lost && s.v.backlog[m].records.len() >= 2 && 0 <= y < s.v.backlog[m].records.len()
            && s.v.backlog[m].records[y].ack_eliciting ==> {
            let (k, pn) = (space_kind(s.v.backlog[m].space), (#[trigger] s.v.backlog[m].records[y]).pn);
            is_lost(a, k, pn) && dur_on(s.v.backlog[m].durs, z) == lost_duration(h, cfg, l, a, k, pn, x)
        }
}

/// A step that declares packets lost prices those that show persistent congestion as the acts `a` do.
pub open spec fn step_priced(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: LdState, act: LdAct, z: PathId, x: Addr) -> bool {
    match act {
        LdAct::Lost { k, n, mad, .. } => forall|y: int|
            0 <= y < n && s.fl[sp(k)][y].ack_eliciting ==> {
                let pn = (#[trigger] s.fl[sp(k)][y]).pn;
                is_lost(a, k, pn) && pc_duration(s.v.rtt[z], mad) == lost_duration(h, cfg, l, a, k, pn, x)
            },
        _ => true,
    }
}

/// ... and so do all of steps `i` to `j` of `r`.
#[verifier::opaque]
pub open spec fn lost_priced(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, j: int, z: PathId, x: Addr) -> bool {
    forall|w: int| i <= w < j ==> step_priced(h, cfg, l, a, r.at(w), (#[trigger] r.steps[w]).act, z, x)
}

pub proof fn lemma_lost_none(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, j: int, z: PathId, x: Addr)
    requires
        forall|w: int| i <= w < j ==> !((#[trigger] r.steps[w]).act is Lost),
    ensures
        lost_priced(h, cfg, l, a, r, i, j, z, x),
{
    reveal(lost_priced);
}

pub proof fn lemma_lost_more(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>, r: LdRun, i: int, j: int, z: PathId, x: Addr)
    requires
        lost_priced(h, cfg, l, a, r, i, j, z, x),
    ensures
        lost_priced(h, cfg, l, a + ys, r, i, j, z, x),
{
    reveal(lost_priced);
    assert forall|w: int| i <= w < j implies step_priced(h, cfg, l, a + ys, r.at(w), (#[trigger] r.steps[w]).act, z, x) by {
        lemma_step_priced_more(h, cfg, l, a, ys, r.at(w), r.steps[w].act, z, x);
    }
}

proof fn lemma_step_priced_more(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>, s: LdState, act: LdAct, z: PathId, x: Addr)
    requires
        step_priced(h, cfg, l, a, s, act, z, x),
    ensures
        step_priced(h, cfg, l, a + ys, s, act, z, x),
{
    if let LdAct::Lost { k, n, mad, .. } = act {
        assert forall|y: int| 0 <= y < n && s.fl[sp(k)][y].ack_eliciting implies ({
            let pn = (#[trigger] s.fl[sp(k)][y]).pn;
            is_lost(a + ys, k, pn) && pc_duration(s.v.rtt[z], mad) == lost_duration(h, cfg, l, a + ys, k, pn, x)
        }) by {
            lemma_duration_kept(h, cfg, l, a, ys, k, s.fl[sp(k)][y].pn, x);
        }
    }
}

pub proof fn lemma_lost_join(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, m: int, j: int, z: PathId, x: Addr)
    requires
        lost_priced(h, cfg, l, a, r, i, m, z, x),
        lost_priced(h, cfg, l, a, r, m, j, z, x),
    ensures
        lost_priced(h, cfg, l, a, r, i, j, z, x),
{
    reveal(lost_priced);
}

pub proof fn lemma_lost_one(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, z: PathId, x: Addr)
    requires
        step_priced(h, cfg, l, a, r.at(i), r.steps[i].act, z, x),
    ensures
        lost_priced(h, cfg, l, a, r, i, i + 1, z, x),
{
    reveal(lost_priced);
}

/// A state priced by `a` stays so over steps that `a` prices.
pub proof fn lemma_priced_walk(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, v: int, z: PathId, x: Addr)
    requires
        quic::api_spec::ld_run::ld_ok(r),
        0 <= i <= v <= r.steps.len(),
        forall|w: int| i <= w < v ==> (#[trigger] r.at(w)).v.rtt.contains_key(z),
        priced(h, cfg, l, a, r.at(i), z, x),
        lost_priced(h, cfg, l, a, r, i, v, z, x),
    ensures
        priced(h, cfg, l, a, r.at(v), z, x),
    decreases v - i,
{
    if i < v {
        let n = v - 1;
        assert(lost_priced(h, cfg, l, a, r, i, n, z, x)) by {
            reveal(lost_priced);
        }
        lemma_priced_walk(h, cfg, l, a, r, i, n, z, x);
        let (s, act, t) = (r.at(n), r.steps[n].act, r.at(n + 1));
        quic::api_spec::ld_thm::lemma_at(r, n);
        assert(a + Seq::<Act>::empty() =~= a);
        if act is Lost {
            assert(step_priced(h, cfg, l, a, s, act, z, x)) by {
                reveal(lost_priced);
            }
            assert(s.v.rtt.contains_key(z));
            lemma_priced_lost(h, cfg, l, a, Seq::empty(), s, act, t, z, x);
        } else {
            lemma_priced_keep(h, cfg, l, a, Seq::empty(), s, act, t, z, x);
        }
    }
}

/// A packet of the front batch, lost among the acts `a`, waits with the duration `a` gives it, where later acts `c` priced the batch.
pub proof fn lemma_batch_price(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, c: Seq<Act>, s: LdState, y: int, k: PacketKind, pn: u64, x: Addr)
    requires
        a.is_prefix_of(c),
        priced(h, cfg, l, c, s, 0, x),
        is_lost(a, k, pn),
        s.v.backlog.len() > 0,
        s.v.backlog[0].lost && s.v.backlog[0].records.len() >= 2,
        0 <= y < s.v.backlog[0].records.len(),
        s.v.backlog[0].records[y].ack_eliciting,
        s.v.backlog[0].records[y].pn == pn,
        space_kind(s.v.backlog[0].space) == k,
    ensures
        dur_on(s.v.backlog[0].durs, 0) == lost_duration(h, cfg, l, a, k, pn, x),
{
    assert(a + c.skip(a.len() as int) =~= c);
    lemma_duration_kept(h, cfg, l, a, c.skip(a.len() as int), k, pn, x);
    reveal(priced);
}

/// Where packet `pn` of `k` was first declared lost does not move as the acts go on.
proof fn lemma_first_kept(a: Seq<Act>, ys: Seq<Act>, k: PacketKind, pn: u64)
    requires
        is_lost(a, k, pn),
    ensures
        is_lost(a + ys, k, pn),
        lost_first(a + ys, k, pn) == lost_first(a, k, pn),
        0 <= lost_first(a, k, pn) < a.len(),
{
    let y = Act::Lost { k, pn };
    let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Lost { k: k2, pn: n } && k2 == k && n == pn);
    assert(a[i] == y);
    let f = lemma_first_there(a, k, pn, i);
    let b = a + ys;
    assert(b[f] == a[f]);
    assert(b.take(f) =~= a.take(f));
    let g = lost_first(a, k, pn);
    assert(0 <= g < a.len() && a[g] == y && !is_lost(a.take(g), k, pn));
    let j = lost_first(b, k, pn);
    assert(0 <= j < b.len() && b[j] == y && !is_lost(b.take(j), k, pn));
    if j < f {
        assert(b.take(f)[j] == y);
    }
    if f < j {
        assert(b.take(j)[f] == y);
    }
    if g < f {
        assert(a.take(f)[g] == y);
    }
    if f < g {
        assert(a.take(g)[f] == y);
    }
}

/// Where a packet declared lost was first.
pub proof fn lemma_lost_at(a: Seq<Act>, k: PacketKind, pn: u64) -> (f: int)
    requires
        is_lost(a, k, pn),
    ensures
        f == lost_first(a, k, pn),
        0 <= f < a.len(),
        a[f] == (Act::Lost { k, pn }),
{
    let w = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Lost { k: k2, pn: n } && k2 == k && n == pn);
    assert(a[w] == (Act::Lost { k, pn }));
    lemma_first_there(a, k, pn, w);
    lost_first(a, k, pn)
}

proof fn lemma_first_there(a: Seq<Act>, k: PacketKind, pn: u64, i: int) -> (f: int)
    requires
        0 <= i < a.len(),
        a[i] == (Act::Lost { k, pn }),
    ensures
        0 <= f < a.len(),
        a[f] == (Act::Lost { k, pn }),
        !is_lost(a.take(f), k, pn),
    decreases i,
{
    if is_lost(a.take(i), k, pn) {
        let t = a.take(i);
        let j = choose|j: int| 0 <= j < t.len() && ((#[trigger] t[j]) matches Act::Lost { k: k2, pn: n } && k2 == k && n == pn);
        lemma_first_there(a, k, pn, j)
    } else {
        i
    }
}

/// So a packet's duration is settled when it is declared lost.
pub proof fn lemma_duration_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>, k: PacketKind, pn: u64, x: Addr)
    requires
        is_lost(a, k, pn),
    ensures
        is_lost(a + ys, k, pn),
        lost_duration(h, cfg, l, a + ys, k, pn, x) == lost_duration(h, cfg, l, a, k, pn, x),
{
    lemma_first_kept(a, ys, k, pn);
    let f = lost_first(a, k, pn);
    assert((a + ys).take(f) =~= a.take(f));
}

pub proof fn lemma_priced_none(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: LdState, z: PathId, x: Addr)
    requires
        s.v.backlog.len() == 0,
    ensures
        priced(h, cfg, l, a, s, z, x),
{
    reveal(priced);
}

/// The acts going on leave the durations of the losses they have where they were.
pub proof fn lemma_priced_more(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>, s: LdState, z: PathId, x: Addr)
    requires
        priced(h, cfg, l, a, s, z, x),
    ensures
        priced(h, cfg, l, a + ys, s, z, x),
{
    hide(lost_duration);
    hide(is_lost);
    reveal(priced);
    assert forall|m: int, y: int|
        0 <= m < s.v.backlog.len() && (#[trigger] s.v.backlog[m]).lost && s.v.backlog[m].records.len() >= 2 && 0 <= y < s.v.backlog[m].records.len()
            && s.v.backlog[m].records[y].ack_eliciting implies ({
            let (k, pn) = (space_kind(s.v.backlog[m].space), (#[trigger] s.v.backlog[m].records[y]).pn);
            is_lost(a + ys, k, pn) && dur_on(s.v.backlog[m].durs, z) == lost_duration(h, cfg, l, a + ys, k, pn, x)
        }) by {
        let (k, pn) = (space_kind(s.v.backlog[m].space), s.v.backlog[m].records[y].pn);
        lemma_duration_kept(h, cfg, l, a, ys, k, pn, x);
    }
}

/// A step that declares nothing lost by a threshold keeps it, whatever the acts went on to do.
pub proof fn lemma_priced_keep(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>, s: LdState, act: LdAct, t: LdState, z: PathId, x: Addr)
    requires
        priced(h, cfg, l, a, s, z, x),
        ld_step(s, act, t),
        !(act is Lost),
    ensures
        priced(h, cfg, l, a + ys, t, z, x),
{
    reveal(priced);
    lemma_queue_from(s, act, t);
    assert forall|m: int, y: int|
        0 <= m < t.v.backlog.len() && (#[trigger] t.v.backlog[m]).lost && t.v.backlog[m].records.len() >= 2 && 0 <= y < t.v.backlog[m].records.len()
            && t.v.backlog[m].records[y].ack_eliciting implies ({
            let (k, pn) = (space_kind(t.v.backlog[m].space), (#[trigger] t.v.backlog[m].records[y]).pn);
            is_lost(a + ys, k, pn) && dur_on(t.v.backlog[m].durs, z) == lost_duration(h, cfg, l, a + ys, k, pn, x)
        }) by {
        let c = t.v.backlog[m];
        if exists|j: int| 0 <= j < s.v.backlog.len() && same_batch(#[trigger] s.v.backlog[j], c) {
            let j = choose|j: int| 0 <= j < s.v.backlog.len() && same_batch(#[trigger] s.v.backlog[j], c);
            let (k, pn) = (space_kind(s.v.backlog[j].space), s.v.backlog[j].records[y].pn);
            lemma_duration_kept(h, cfg, l, a, ys, k, pn, x);
        } else {
            assert(pushed(s, act, c));
        }
    }
}

/// A step that declares packets lost keeps it, if the duration it prices them at is the statement's.
pub proof fn lemma_priced_lost(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>, s: LdState, act: LdAct, t: LdState, z: PathId, x: Addr)
    requires
        priced(h, cfg, l, a, s, z, x),
        ld_step(s, act, t),
        s.v.rtt.contains_key(z),
        act matches LdAct::Lost { k, n, mad, .. } && forall|y: int|
            0 <= y < n && s.fl[sp(k)][y].ack_eliciting ==> {
                let pn = (#[trigger] s.fl[sp(k)][y]).pn;
                is_lost(a + ys, k, pn) && pc_duration(s.v.rtt[z], mad) == lost_duration(h, cfg, l, a + ys, k, pn, x)
            },
    ensures
        priced(h, cfg, l, a + ys, t, z, x),
{
    hide(lost_duration);
    hide(is_lost);
    hide(pc_duration);
    reveal(priced);
    lemma_queue_from(s, act, t);
    let (k, n, mad) = (act->Lost_k, act->Lost_n, act->Lost_mad);
    assert(space_kind(sp(k) as nat) == k);
    assert forall|m: int, y: int|
        0 <= m < t.v.backlog.len() && (#[trigger] t.v.backlog[m]).lost && t.v.backlog[m].records.len() >= 2 && 0 <= y < t.v.backlog[m].records.len()
            && t.v.backlog[m].records[y].ack_eliciting implies ({
            let (j, pn) = (space_kind(t.v.backlog[m].space), (#[trigger] t.v.backlog[m].records[y]).pn);
            is_lost(a + ys, j, pn) && dur_on(t.v.backlog[m].durs, z) == lost_duration(h, cfg, l, a + ys, j, pn, x)
        }) by {
        let c = t.v.backlog[m];
        if exists|j: int| 0 <= j < s.v.backlog.len() && same_batch(#[trigger] s.v.backlog[j], c) {
            let j = choose|j: int| 0 <= j < s.v.backlog.len() && same_batch(#[trigger] s.v.backlog[j], c);
            let (q, pn) = (space_kind(s.v.backlog[j].space), s.v.backlog[j].records[y].pn);
            lemma_duration_kept(h, cfg, l, a, ys, q, pn, x);
        } else {
            assert(pushed(s, act, c));
            assert(c.records == s.fl[sp(k)].take(n));
            assert(c.records[y] == s.fl[sp(k)][y]);
            assert(c.durs == pc_durs(s.v, mad));
        }
    }
}

/// The frames of the last packet opened, all of them, are what `fated` says.
proof fn lemma_fated_last(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Pkt)
    ensures
        latest_opened(a) matches Some(i) ==> 0 <= i < a.len() && a[i] is Opened && fated(h, cfg, l, a, x) == fate(
            h,
            cfg,
            l,
            a.take(i),
            a[i],
            a[i]->Opened_p.frames.len() as int,
            x,
        ),
    decreases a.len(),
{
    if a.len() > 0 {
        let q = a.drop_last();
        if a.last() is Opened {
            assert(q =~= a.take(a.len() - 1));
        } else {
            lemma_fated_last(h, cfg, l, q, x);
            if let Some(i) = latest_opened(q) {
                assert(q.take(i) =~= a.take(i));
                assert(q[i] == a[i]);
            }
        }
    }
}

/// Recovery's acts leave the last packet opened where it was.
pub proof fn lemma_latest_rec(a: Seq<Act>, ys: Seq<Act>)
    requires
        forall|i: int| 0 <= i < ys.len() ==> is_rec(#[trigger] ys[i]),
    ensures
        latest_opened(a + ys) == latest_opened(a),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert((a + ys).drop_last() =~= a + zs);
        assert((a + ys).last() == ys[ys.len() - 1]);
        assert forall|i: int| 0 <= i < zs.len() implies is_rec(#[trigger] zs[i]) by {
            assert(zs[i] == ys[i]);
        }
        assert(is_rec(ys[ys.len() - 1]));
        lemma_latest_rec(a, zs);
    }
}

/// A loss that the timer found is priced by the estimate the acts leave: the last packet opened decided nothing of the packet (`ruling::over`).
pub proof fn lemma_timer_price(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>, k: PacketKind, pn: u64, x: Addr)
    requires
        over(h, cfg, l, a),
        !decided(a, k, pn),
        forall|i: int| 0 <= i < ys.len() ==> (#[trigger] ys[i]) is Lost,
        is_lost(a + ys, k, pn),
    ensures
        lost_duration(h, cfg, l, a + ys, k, pn, x) == pc_duration(rtt(h, cfg, l, a, x), their_mad(tls(h, cfg, l, a).1)),
{
    let c = a + ys;
    let w = choose|i: int| 0 <= i < c.len() && ((#[trigger] c[i]) matches Act::Lost { k: k2, pn: n } && k2 == k && n == pn);
    assert(c[w] == (Act::Lost { k, pn }));
    lemma_first_there(c, k, pn, w);
    let f = lost_first(c, k, pn);
    assert(0 <= f < c.len() && c[f] == (Act::Lost { k, pn }));
    if f < a.len() {
        assert(a[f] == c[f]);
        assert(is_lost(a, k, pn));
    }
    let zs = ys.take(f - a.len());
    let b = c.take(f);
    assert(b =~= a + zs);
    assert forall|i: int| 0 <= i < zs.len() implies (#[trigger] zs[i]) is Lost by {
        assert(zs[i] == ys[i]);
    }
    assert forall|i: int| 0 <= i < zs.len() implies is_rec(#[trigger] zs[i]) by {
        assert(zs[i] is Lost);
    }
    lemma_latest_rec(a, zs);
    assert forall|i: int| 0 <= i < zs.len() implies is_rec(#[trigger] zs[i]) && mute_act(zs[i]) by {
        assert(zs[i] is Lost);
    }
    lemma_rec_idle(h, a, zs);
    lemma_mute_add(h, cfg, l, a, zs, x);
    assert forall|i: int| 0 <= i < zs.len() implies !((#[trigger] zs[i]) is Tls) by {
        assert(is_rec(zs[i]));
    }
    lemma_tls_rec(h, cfg, l, a, zs);
    if let Some(p) = find_pkt(pkts(h, b), k, pn) {
        if p.counts {
            crate::fated::lemma_find(pkts(h, b), k, pn);
            assert(fated(h, cfg, l, a, p) is None) by {
                reveal(over);
            }
            lemma_fated_last(h, cfg, l, a, p);
            if let Some(i) = latest_opened(a) {
                assert(b.take(i) =~= a.take(i));
                assert(b[i] == a[i]);
            }
        }
    }
}

pub proof fn lemma_tls_rec(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>)
    requires
        forall|i: int| 0 <= i < ys.len() ==> !((#[trigger] ys[i]) is Tls),
    ensures
        tls(h, cfg, l, a + ys) == tls(h, cfg, l, a),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert((a + ys).drop_last() =~= a + zs);
        assert((a + ys).last() == ys[ys.len() - 1]);
        assert forall|i: int| 0 <= i < zs.len() implies !((#[trigger] zs[i]) is Tls) by {
            assert(zs[i] == ys[i]);
        }
        assert(!(ys[ys.len() - 1] is Tls));
        lemma_tls_rec(h, cfg, l, a, zs);
    }
}

} // verus!

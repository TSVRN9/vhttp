//! The persistent congestion duration that a lost batch waits with is the one the statement gives its packets (`master::lost_duration`): that of
//! when they were declared lost (RFC 9002 B.8), whatever the acts went on to do.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
use crate::woven::space_kind;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{dur_on, pc_duration, pc_durs, sp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fence::{lemma_queue_from, pushed, same_batch};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::ld_step;
use quic::api_spec::ld_run::{LdAct, LdState};
use quic::datagram::PathId;
use quic::payload::PacketKind;

verus! {

/// Every lost batch of `s` that could show persistent congestion waits with the durations of its packets' losses among the acts `a`. An evicted
/// packet's batch holds it alone, and one packet shows none.
#[verifier::opaque]
pub open spec fn priced(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: LdState, z: PathId, x: Addr) -> bool {
    forall|m: int, y: int|
        0 <= m < s.v.backlog.len() && (#[trigger] s.v.backlog[m]).lost && s.v.backlog[m].records.len() >= 2 && 0 <= y < s.v.backlog[m].records.len()
            ==> {
            let (k, pn) = (space_kind(s.v.backlog[m].space), (#[trigger] s.v.backlog[m].records[y]).pn);
            is_lost(a, k, pn) && dur_on(s.v.backlog[m].durs, z) == lost_duration(h, cfg, l, a, k, pn, x)
        }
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
            implies ({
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
            0 <= y < n ==> {
                let pn = (#[trigger] s.fl[sp(k)][y]).pn;
                is_lost(a + ys, k, pn) && pc_duration(s.v.rtt[z], mad) == lost_duration(h, cfg, l, a + ys, k, pn, x)
            },
    ensures
        priced(h, cfg, l, a + ys, t, z, x),
{
    reveal(priced);
    lemma_queue_from(s, act, t);
    let (k, n, mad) = (act->Lost_k, act->Lost_n, act->Lost_mad);
    assert(space_kind(sp(k) as nat) == k);
    assert forall|m: int, y: int|
        0 <= m < t.v.backlog.len() && (#[trigger] t.v.backlog[m]).lost && t.v.backlog[m].records.len() >= 2 && 0 <= y < t.v.backlog[m].records.len()
            implies ({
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

} // verus!

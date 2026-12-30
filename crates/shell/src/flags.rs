//! A lost batch's record says it follows one acknowledged only if an ACK frame named a number between before the batch was declared, and
//! the acts show it (`flags_early`): the frame's `Opened` act stands where none of the batch's `Lost` acts does yet (`master::named_between`,
//! RFC 9002 §7.6.2 with B.8, which judges at the loss).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::home_lasting::*;
use crate::home_told::heard_ack;
use crate::master::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::sp;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::{SpecRecBatch, SpecRecord};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fence::pushed;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_judged::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_persist::loses_at;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{evict_n, ld_ok, LdAct, LdRun};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_thm::*;
use quic::payload::PacketKind;

verus! {

/// Some prefix of the acts `a` holds an ACK frame that names a number of `k` between `lo` and `hi`, and no `Lost` act of a record of `rs`.
pub open spec fn early_between(a: Seq<Act>, k: PacketKind, lo: u64, hi: u64, rs: Seq<SpecRecord>) -> bool {
    exists|t: int, pn: u64| 0 <= t <= a.len() && #[trigger] heard_ack(a.take(t), k, pn) && lo < pn < hi && forall|v: int|
        0 <= v < rs.len() ==> !is_lost(a.take(t), k, (#[trigger] rs[v]).pn)
}

pub open spec fn flags_early(a: Seq<Act>, b: SpecRecBatch) -> bool {
    b.lost ==> forall|w: int| 0 < w < b.records.len() && (#[trigger] b.records[w]).acked_before ==> early_between(a, space_kind(b.space),
        b.records[w - 1].pn, b.records[w].pn, b.records)
}

pub proof fn lemma_flags_more(a: Seq<Act>, ys: Seq<Act>, b: SpecRecBatch)
    requires
        flags_early(a, b),
    ensures
        flags_early(a + ys, b),
{
    if b.lost {
        assert forall|w: int| 0 < w < b.records.len() && (#[trigger] b.records[w]).acked_before implies early_between(a + ys,
            space_kind(b.space), b.records[w - 1].pn, b.records[w].pn, b.records) by {
            let k = space_kind(b.space);
            let (lo, hi) = (b.records[w - 1].pn, b.records[w].pn);
            assert(early_between(a, k, lo, hi, b.records));
            let (t, pn) = choose|t: int, pn: u64| 0 <= t <= a.len() && #[trigger] heard_ack(a.take(t), k, pn) && lo < pn < hi && forall|v: int|
                0 <= v < b.records.len() ==> !is_lost(a.take(t), k, (#[trigger] b.records[v]).pn);
            assert((a + ys).take(t) =~= a.take(t));
            assert(heard_ack((a + ys).take(t), k, pn));
        }
    }
}

/// A batch that step `i` declares lost: the acts `a`, before its own, name what recovery had read by then, and hold none of its losses.
#[verifier::spinoff_prover]
pub proof fn lemma_flags_new(a: Seq<Act>, r: LdRun, i: int, d: SpecRecBatch, k: PacketKind)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        linked(a, r, i),
        crate::home_judged::heard_to(a, r, i),
        r.steps[i].act is Lost || r.steps[i].act is Evicted,
        pushed(r.at(i), r.steps[i].act, d),
        d.space == sp(k),
        exists|j: int| 0 <= j < r.at(i + 1).v.backlog.len() && #[trigger] r.at(i + 1).v.backlog[j] == d,
    ensures
        flags_early(a, d),
{
    let act = r.steps[i].act;
    let rs = d.records;
    theorem_flagged(r, i + 1, k);
    assert(space_kind(d.space) == k) by {
        match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
    }
    assert forall|w: int| 0 < w < rs.len() && (#[trigger] rs[w]).acked_before implies early_between(a, k, rs[w - 1].pn, rs[w].pn, rs) by {
        assert(flagged(rs, told_nums(r, i + 1, k))) by {
            let j = choose|j: int| 0 <= j < r.at(i + 1).v.backlog.len() && #[trigger] r.at(i + 1).v.backlog[j] == d;
        }
        assert(between(told_nums(r, i + 1, k), rs[w - 1].pn, rs[w].pn as int)) by {
            reveal(flagged);
        }
        let pn = choose|pn: u64| #[trigger] told_nums(r, i + 1, k).contains(pn) && rs[w - 1].pn < pn && pn < rs[w].pn as int;
        let v = choose|v: int| 0 <= v < i + 1 && #[trigger] names_at(r, v, k, pn);
        assert(heard_ack(a, k, pn)) by {
            reveal(crate::home_judged::heard_to);
        }
        assert(a.take(a.len() as int) =~= a);
        assert forall|y: int| 0 <= y < rs.len() implies !is_lost(a, k, (#[trigger] rs[y]).pn) by {
            lemma_not_yet_lost(a, r, i, d, k, y);
        }
    }
}

/// Recovery detects a packet once, and the acts say lost only what it detected.
#[verifier::spinoff_prover]
proof fn lemma_not_yet_lost(a: Seq<Act>, r: LdRun, i: int, d: SpecRecBatch, k: PacketKind, y: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        linked(a, r, i),
        r.steps[i].act is Lost || r.steps[i].act is Evicted,
        pushed(r.at(i), r.steps[i].act, d),
        d.space == sp(k),
        0 <= y < d.records.len(),
    ensures
        !is_lost(a, k, d.records[y].pn),
{
    let pn = d.records[y].pn;
    lemma_at(r, i);
    let lo = quic::api_spec::ld_run::lot_lo(r.steps[i].act);
    assert(detected_at(r, i, k, lo + y) && d.records[y] == r.at(i).fl[sp(k)][lo + y]);
    if is_lost(a, k, pn) {
        assert(exists|u: int, z: int| 0 <= u < i && #[trigger] loses_at(r, u, k, z) && r.at(u).fl[sp(k)][z].pn == pn) by {
            reveal(linked);
            reveal(known);
        }
        let (u, z) = choose|u: int, z: int| 0 <= u < i && #[trigger] loses_at(r, u, k, z) && r.at(u).fl[sp(k)][z].pn == pn;
        theorem_detected_once(r, u, i, k, z, lo + y);
    }
}

} // verus!

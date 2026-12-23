//! D9's gate (nothing new goes out while a lost packet is not declared yet) needs `lost_pending` in O(1): per space, the count of its live lost batches in the backlog.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api::recovery::*;
use crate::api_spec::conn_api::*;

verus! {

/// The live lost batches of space `i` in `s`.
pub open spec fn lost_cnt(s: Seq<SpecRecBatch>, gens: Seq<u32>, i: nat) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        (if s[0].lost && bl_live(s[0], gens, i) {
            1nat
        } else {
            0
        }) + lost_cnt(s.skip(1), gens, i)
    }
}

pub proof fn lemma_lost_push(s: Seq<SpecRecBatch>, x: SpecRecBatch, gens: Seq<u32>, i: nat)
    ensures
        lost_cnt(s.push(x), gens, i) == lost_cnt(s, gens, i) + (if x.lost && bl_live(x, gens, i) {
            1nat
        } else {
            0
        }),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(s =~= Seq::<SpecRecBatch>::empty());
        assert(s.push(x).skip(1) =~= s);
    } else {
        lemma_lost_push(s.skip(1), x, gens, i);
        assert(s.push(x).skip(1) =~= s.skip(1).push(x));
    }
}

pub proof fn lemma_lost_front(s: Seq<SpecRecBatch>, x: SpecRecBatch, gens: Seq<u32>, i: nat)
    requires
        s.len() > 0,
    ensures
        lost_cnt(s, gens, i) == (if s[0].lost && bl_live(s[0], gens, i) {
            1nat
        } else {
            0
        }) + lost_cnt(s.skip(1), gens, i),
        lost_cnt(s.update(0, x), gens, i) == (if x.lost && bl_live(x, gens, i) {
            1nat
        } else {
            0
        }) + lost_cnt(s.skip(1), gens, i),
{
    assert(s.update(0, x).skip(1) =~= s.skip(1));
}

pub proof fn lemma_lost_discard(s: Seq<SpecRecBatch>, gens: Seq<u32>, i0: int, i: nat)
    requires
        0 <= i0 < gens.len(),
        gens[i0] < u32::MAX,
        forall|j: int| 0 <= j < s.len() ==> (#[trigger] s[j]).space < gens.len() && s[j].gen <= gens[s[j].space as int],
    ensures
        ({
            let g2 = gens.update(i0, (gens[i0] + 1) as u32);
            &&& i != i0 ==> lost_cnt(s, g2, i) == lost_cnt(s, gens, i)
            &&& i == i0 ==> lost_cnt(s, g2, i) == 0
        }),
    decreases s.len(),
{
    if s.len() > 0 {
        assert forall|j: int| 0 <= j < s.skip(1).len() implies (#[trigger] s.skip(1)[j]).space < gens.len()
            && s.skip(1)[j].gen <= gens[s.skip(1)[j].space as int] by {
            assert(s.skip(1)[j] == s[j + 1]);
        }
        lemma_lost_discard(s.skip(1), gens, i0, i);
        assert(s[0].space < gens.len());
    }
}

/// `lost_pending` is a positive count.
pub proof fn lemma_lost_pending(v: SpecRecovery)
    requires
        v.space_gen.len() == 3,
        forall|j: int| 0 <= j < v.backlog.len() ==> (#[trigger] v.backlog[j]).space < 3,
    ensures
        lost_pending(v) == (lost_cnt(v.backlog, v.space_gen, 0) + lost_cnt(v.backlog, v.space_gen, 1) + lost_cnt(
            v.backlog,
            v.space_gen,
            2,
        ) > 0),
{
    lemma_lost_pending_s(v.backlog, v.space_gen);
}

proof fn lemma_lost_pending_s(s: Seq<SpecRecBatch>, gens: Seq<u32>)
    requires
        gens.len() == 3,
        forall|j: int| 0 <= j < s.len() ==> (#[trigger] s[j]).space < 3,
    ensures
        (exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]).lost && s[i].gen == gens[s[i].space as int]) == (
        lost_cnt(s, gens, 0) + lost_cnt(s, gens, 1) + lost_cnt(s, gens, 2) > 0),
    decreases s.len(),
{
    if s.len() > 0 {
        assert forall|j: int| 0 <= j < s.skip(1).len() implies (#[trigger] s.skip(1)[j]).space < 3 by {
            assert(s.skip(1)[j] == s[j + 1]);
        }
        lemma_lost_pending_s(s.skip(1), gens);
        assert(s[0].space < 3);
        if exists|i: int| 0 <= i < s.skip(1).len() && (#[trigger] s.skip(1)[i]).lost && s.skip(1)[i].gen == gens[s.skip(
            1,
        )[i].space as int] {
            let i = choose|i: int|
                0 <= i < s.skip(1).len() && (#[trigger] s.skip(1)[i]).lost && s.skip(1)[i].gen == gens[s.skip(
                    1,
                )[i].space as int];
            assert(s[i + 1] == s.skip(1)[i]);
        }
        if exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]).lost && s[i].gen == gens[s[i].space as int] {
            let i = choose|i: int| 0 <= i < s.len() && (#[trigger] s[i]).lost && s[i].gen == gens[s[i].space as int];
            if i > 0 {
                assert(s.skip(1)[i - 1] == s[i]);
            }
        }
    }
}

/// At most one per batch.
pub proof fn lemma_lost_le(s: Seq<SpecRecBatch>, gens: Seq<u32>, i: nat)
    ensures
        lost_cnt(s, gens, i) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_lost_le(s.skip(1), gens, i);
    }
}

} // verus!

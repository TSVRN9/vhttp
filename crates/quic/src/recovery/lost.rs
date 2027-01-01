//! D9's gate (nothing new goes out while a lost packet is not declared yet) needs `lost_pending` in O(1): per space, the count of its lost batches in the backlog.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api::recovery::*;
use crate::api_spec::conn_api::*;

verus! {

/// The lost batches of space `i` in `s`, whether or not the space was discarded since.
pub open spec fn lost_cnt(s: Seq<SpecRecBatch>, i: nat) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        (if s[0].lost && s[0].space == i {
            1nat
        } else {
            0
        }) + lost_cnt(s.skip(1), i)
    }
}

pub proof fn lemma_lost_push(s: Seq<SpecRecBatch>, x: SpecRecBatch, i: nat)
    ensures
        lost_cnt(s.push(x), i) == lost_cnt(s, i) + (if x.lost && x.space == i {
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
        lemma_lost_push(s.skip(1), x, i);
        assert(s.push(x).skip(1) =~= s.skip(1).push(x));
    }
}

pub proof fn lemma_lost_front(s: Seq<SpecRecBatch>, x: SpecRecBatch, i: nat)
    requires
        s.len() > 0,
    ensures
        lost_cnt(s, i) == (if s[0].lost && s[0].space == i {
            1nat
        } else {
            0
        }) + lost_cnt(s.skip(1), i),
        lost_cnt(s.update(0, x), i) == (if x.lost && x.space == i {
            1nat
        } else {
            0
        }) + lost_cnt(s.skip(1), i),
{
    assert(s.update(0, x).skip(1) =~= s.skip(1));
}

/// `lost_pending` is a positive count.
pub proof fn lemma_lost_pending(v: SpecRecovery)
    requires
        forall|j: int| 0 <= j < v.backlog.len() ==> (#[trigger] v.backlog[j]).space < 3,
    ensures
        lost_pending(v) == (lost_cnt(v.backlog, 0) + lost_cnt(v.backlog, 1) + lost_cnt(v.backlog, 2) > 0),
{
    lemma_lost_pending_s(v.backlog);
}

proof fn lemma_lost_pending_s(s: Seq<SpecRecBatch>)
    requires
        forall|j: int| 0 <= j < s.len() ==> (#[trigger] s[j]).space < 3,
    ensures
        (exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]).lost) == (lost_cnt(s, 0) + lost_cnt(s, 1) + lost_cnt(s, 2) > 0),
    decreases s.len(),
{
    if s.len() > 0 {
        assert forall|j: int| 0 <= j < s.skip(1).len() implies (#[trigger] s.skip(1)[j]).space < 3 by {
            assert(s.skip(1)[j] == s[j + 1]);
        }
        lemma_lost_pending_s(s.skip(1));
        assert(s[0].space < 3);
        if exists|i: int| 0 <= i < s.skip(1).len() && (#[trigger] s.skip(1)[i]).lost {
            let i = choose|i: int| 0 <= i < s.skip(1).len() && (#[trigger] s.skip(1)[i]).lost;
            assert(s[i + 1] == s.skip(1)[i]);
        }
        if exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]).lost {
            let i = choose|i: int| 0 <= i < s.len() && (#[trigger] s[i]).lost;
            if i > 0 {
                assert(s.skip(1)[i - 1] == s[i]);
            }
        }
    }
}

/// At most one per batch.
pub proof fn lemma_lost_le(s: Seq<SpecRecBatch>, i: nat)
    ensures
        lost_cnt(s, i) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_lost_le(s.skip(1), i);
    }
}

} // verus!

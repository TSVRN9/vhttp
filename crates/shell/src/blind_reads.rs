//! What the server heeded of a request stream is the same in the lives with loss recovery's acts and without them.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind_rest::*;
use crate::master::*;
use crate::strip::*;
use crate::theorem::*;

verus! {

proof fn lemma_late_same(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, id: u64)
    requires
        strip(a) == strip(b),
        starts(a) && starts(b),
        exists|n: int| 0 <= n <= a.len() && (last_tick(#[trigger] a.take(n)) matches Some(t) && stopped(h, t)) && h3_read(a.take(n), id).0 == 0,
    ensures
        exists|n: int| 0 <= n <= b.len() && (last_tick(#[trigger] b.take(n)) matches Some(t) && stopped(h, t)) && h3_read(b.take(n), id).0 == 0,
{
    let n = choose|n: int| 0 <= n <= a.len() && (last_tick(#[trigger] a.take(n)) matches Some(t) && stopped(h, t)) && h3_read(a.take(n), id).0 == 0;
    let k = lemma_cut(a, b, n);
    lemma_blind(h, a.take(n));
    lemma_blind(h, b.take(k));
    lemma_strip_reads(a.take(n), id, tls::flight::Level::Initial);
    lemma_strip_reads(b.take(k), id, tls::flight::Level::Initial);
    assert(last_tick(b.take(k)) == last_tick(a.take(n)));
}

#[verifier::spinoff_prover]
proof fn lemma_unneeded_on(h: Seq<Ev>, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, id: u64)
    requires
        strip(a) == strip(b),
        starts(a) && starts(b),
        l.out == m.out,
        unneeded(h, l, a, id),
    ensures
        unneeded(h, m, b, id),
{
    lemma_blind(h, a);
    lemma_blind(h, b);
    if was_replied(a, id) {
        let i = choose|i: int| 0 <= i < a.len() && #[trigger] a[i] == (Act::Reply { id });
        let k = lemma_act_in(a, b, i);
        assert(b[k] == a[i]);
    } else if !(reset_by(frames_out(h, a), id) || stopped_by(frames_out(h, a), id)) {
        lemma_late_same(h, a, b, id);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_heeded_same(h: Seq<Ev>, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, id: u64)
    requires
        strip(a) == strip(b),
        starts(a) && starts(b),
        l.out == m.out,
    ensures
        heeded(h, l, a, id) == heeded(h, m, b, id),
    decreases a.len() + b.len(),
{
    lemma_strip_len(a);
    lemma_strip_len(b);
    if a.len() > 0 && is_rec(a.last()) {
        lemma_heeded_same(h, l, m, a.drop_last(), b, id);
    } else if b.len() > 0 && is_rec(b.last()) {
        lemma_heeded_same(h, l, m, a, b.drop_last(), id);
    } else if a.len() > 0 && b.len() > 0 {
        let (c, d) = (a.drop_last(), b.drop_last());
        assert(strip(a).drop_last() =~= strip(c));
        assert(strip(b).drop_last() =~= strip(d));
        assert(blank(a.last()) == strip(a).last() && blank(b.last()) == strip(b).last());
        lemma_heeded_same(h, l, m, c, d, id);
        if unneeded(h, l, c, id) {
            lemma_unneeded_on(h, l, m, c, d, id);
        }
        if unneeded(h, m, d, id) {
            lemma_unneeded_on(h, m, l, d, c, id);
        }
    }
}

} // verus!

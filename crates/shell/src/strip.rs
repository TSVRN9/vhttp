//! A life with loss recovery's acts and the same life without them: `strip` drops them (RFC 9002's `Acked`, `Lost`, `Counted`, `Pto` and
//! `Persist`) and what an act says of its place among the others (`seen`). What a life received, sent and was told by TLS, and when, is a
//! fold that reads none of these, so two lives that are one once stripped have it alike, act by act (`lemma_place`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
use quic::payload::PacketKind;

verus! {

/// An act of loss recovery alone.
pub open spec fn is_rec(x: Act) -> bool {
    x is Acked || x is Lost || x is Counted || x is Pto || x is Persist
}

/// `x`, wherever it stands.
pub open spec fn blank(x: Act) -> Act {
    match x {
        Act::Opened { at, off, gen, p, .. } => Act::Opened { at, off, gen, seen: 0, p },
        Act::Refused { at, off, gen, p, code, .. } => Act::Refused { at, off, gen, seen: 0, p, code },
        _ => x,
    }
}

pub open spec fn strip(a: Seq<Act>) -> Seq<Act>
    decreases a.len(),
{
    if a.len() == 0 {
        Seq::empty()
    } else if is_rec(a.last()) {
        strip(a.drop_last())
    } else {
        strip(a.drop_last()).push(blank(a.last()))
    }
}

/// The first act is none of recovery's.
pub open spec fn starts(a: Seq<Act>) -> bool {
    a.len() > 0 ==> !is_rec(a[0])
}

/// `m` is `l` with, or without, some acts of loss recovery.
#[verifier::opaque]
pub open spec fn same_life(l: Life, m: Life) -> bool {
    &&& m == (Life { acts: m.acts, ..l })
    &&& strip(l.acts) == strip(m.acts)
    &&& starts(l.acts) && starts(m.acts)
    &&& l.acts.len() > 0 && l.acts.last() is Gone <==> m.acts.len() > 0 && m.acts.last() is Gone
}

#[verifier::opaque]
pub open spec fn same_lives(ls: Seq<Life>, ms: Seq<Life>) -> bool {
    ls.len() == ms.len() && forall|j: int| 0 <= j < ls.len() ==> same_life(#[trigger] ls[j], ms[j])
}

// =====================================================================================================================
// The folds
// =====================================================================================================================

pub proof fn lemma_strip_len(a: Seq<Act>)
    ensures
        strip(a).len() <= a.len(),
        starts(a) && a.len() > 0 ==> strip(a).len() > 0 && strip(a)[0] == blank(a[0]),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_strip_len(a.drop_last());
        if a.len() == 1 {
            assert(a.drop_last() =~= Seq::<Act>::empty());
        }
    }
}

/// None of these reads what `strip` drops.
#[verifier::spinoff_prover]
pub proof fn lemma_blind(h: Seq<Ev>, a: Seq<Act>)
    requires
        starts(a),
    ensures
        time_of(h, a) == time_of(h, strip(a)),
        frames_in(h, a) == frames_in(h, strip(a)),
        frames_out(h, a) == frames_out(h, strip(a)),
        pkts(h, a) == pkts(h, strip(a)),
        last_tick(a) == last_tick(strip(a)),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        lemma_blind(h, b);
        lemma_strip_len(b);
        if is_rec(a.last()) {
            assert(frames_in(h, b) + Seq::<Fr>::empty() =~= frames_in(h, b));
            assert(frames_out(h, b) + Seq::<Fr>::empty() =~= frames_out(h, b));
            assert(pkts(h, b) + Seq::<Pkt>::empty() =~= pkts(h, b));
        } else {
            assert(strip(a).drop_last() =~= strip(b));
            assert(strip(a).len() == 1 <==> a.len() == 1);
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_blind_tls(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>)
    requires
        l.tp == m.tp,
    ensures
        tls(h, cfg, l, a) == tls(h, cfg, m, strip(a)),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_blind_tls(h, cfg, l, m, a.drop_last());
        if !is_rec(a.last()) {
            assert(strip(a).drop_last() =~= strip(a.drop_last()));
        }
    }
}

// =====================================================================================================================
// Act by act
// =====================================================================================================================

/// Where act `i` of `b` stands in `a`, which is `b` once both are stripped.
#[verifier::spinoff_prover]
pub proof fn lemma_place(a: Seq<Act>, b: Seq<Act>, i: int) -> (n: int)
    requires
        strip(a) == strip(b),
        0 <= i < b.len(),
        !is_rec(b[i]),
    ensures
        0 <= n < a.len(),
        blank(a[n]) == blank(b[i]) && !is_rec(a[n]),
        strip(a.take(n)) == strip(b.take(i)),
    decreases a.len() + b.len(),
{
    let (c, d) = (a.drop_last(), b.drop_last());
    if i == b.len() - 1 {
        assert(strip(b).len() > 0);
        assert(a.len() > 0);
        if is_rec(a.last()) {
            let n = lemma_place(c, b, i);
            assert(c.take(n) =~= a.take(n));
            n
        } else {
            assert(strip(a).drop_last() =~= strip(c));
            assert(strip(b).drop_last() =~= strip(d));
            assert(strip(a).last() == blank(a.last()) && strip(b).last() == blank(b.last()));
            assert(a.take(a.len() - 1) =~= c && b.take(i) =~= d);
            a.len() - 1
        }
    } else if is_rec(b.last()) {
        let n = lemma_place(a, d, i);
        assert(d.take(i) =~= b.take(i));
        n
    } else {
        assert(strip(b).len() > 0);
        if is_rec(a.last()) {
            let n = lemma_place(c, b, i);
            assert(c.take(n) =~= a.take(n));
            n
        } else {
            assert(strip(a).drop_last() =~= strip(c));
            assert(strip(b).drop_last() =~= strip(d));
            let n = lemma_place(c, d, i);
            assert(c.take(n) =~= a.take(n) && d.take(i) =~= b.take(i));
            n
        }
    }
}

/// A longer beginning strips to one no shorter, and to a longer one past an act that is not recovery's.
pub proof fn lemma_strip_take(a: Seq<Act>, i: int, j: int)
    requires
        0 <= i <= j <= a.len(),
    ensures
        strip(a.take(i)).len() <= strip(a.take(j)).len(),
        i < j && !is_rec(a[i]) ==> strip(a.take(i)).len() < strip(a.take(j)).len(),
    decreases j - i,
{
    if i < j {
        lemma_strip_take(a, i, j - 1);
        assert(a.take(j).drop_last() =~= a.take(j - 1));
        assert(a.take(j).last() == a[j - 1]);
    }
}

/// Acts of `b` in order stand in `a` in order.
pub proof fn lemma_place_order(a: Seq<Act>, b: Seq<Act>, i: int, j: int, n: int, m: int)
    requires
        0 <= i < j < b.len(),
        !is_rec(b[i]),
        0 <= n < a.len(),
        0 <= m < a.len(),
        strip(a.take(n)) == strip(b.take(i)),
        strip(a.take(m)) == strip(b.take(j)),
    ensures
        n < m,
{
    lemma_strip_take(b, i, j);
    if m <= n {
        lemma_strip_take(a, m, n);
    }
}

/// The beginnings of a life that `starts` do too.
pub proof fn lemma_starts_take(a: Seq<Act>, n: int)
    requires
        starts(a),
        0 <= n <= a.len(),
    ensures
        starts(a.take(n)),
{
}

} // verus!

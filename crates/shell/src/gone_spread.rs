//! What a unit put after a life's acts: its own acts in their order, with recovery's among them where it ended the connection by a
//! datagram (`woven::cut_there`). So a lemma about such a unit speaks of places among the acts that are none of recovery's.
use vstd::prelude::*;
use crate::strip::{is_rec, strip, blank};
use crate::woven::{put_all, moved};
use crate::gone_tls::lemma_strip_cat;
use crate::master::*;
use crate::exact::{log_acts, seen_acts};
use crate::heard_step::act_of;
use crate::heard::kept;
use quictls::glue::TlsCall;

verus! {

/// `f1` is `f0` and then the acts `xs`, the first of them next to `f0`.
#[verifier::opaque]
pub open spec fn spread(f0: Seq<Act>, f1: Seq<Act>, xs: Seq<Act>) -> bool {
    &&& f0.is_prefix_of(f1)
    &&& strip(f1.skip(f0.len() as int)) == strip(xs)
    &&& xs.len() > 0 && !is_rec(xs[0]) ==> f0.len() < f1.len() && f1[f0.len() as int] == moved(f0, xs[0])
}

/// The first of acts put at their places is next to where they were put.
pub proof fn lemma_put_head(b: Seq<Act>, xs: Seq<Act>)
    requires
        xs.len() > 0,
        forall|t: int| 0 <= t < xs.len() ==> !is_rec(#[trigger] xs[t]),
    ensures
        b.len() < put_all(b, xs).len(),
        put_all(b, xs)[b.len() as int] == moved(b, xs[0]),
    decreases xs.len(),
{
    let d = xs.drop_last();
    let f = put_all(b, d);
    assert(!is_rec(xs.last()));
    assert(put_all(b, xs) == f.push(moved(f, xs.last())));
    if d.len() == 0 {
        assert(f == b);
    } else {
        assert forall|t: int| 0 <= t < d.len() implies !is_rec(#[trigger] d[t]) by {
            assert(d[t] == xs[t]);
        }
        lemma_put_head(b, d);
        assert(d[0] == xs[0]);
    }
}

/// No act of a log sends.
pub proof fn lemma_log_unsent(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    requires
        0 <= n,
        k <= log.len(),
    ensures
        forall|v: int| 0 <= v < log_acts(log, n, k, at, r, m).len() ==> !((#[trigger] log_acts(log, n, k, at, r, m)[v]) is Sent),
    decreases k,
{
    if !(k <= n || k <= 0) {
        lemma_log_unsent(log, n, k - 1, at, r, m);
        let xs = log_acts(log, n, k - 1, at, r, m);
        let ys = log_acts(log, n, k, at, r, m);
        assert(kept(log[k - 1]) ==> ys == xs.push(act_of(log[k - 1], at, r, seen_acts(log, n, log[k - 1], m))));
        assert(!kept(log[k - 1]) ==> ys == xs);
        assert forall|v: int| 0 <= v < ys.len() implies !((#[trigger] ys[v]) is Sent) by {
            if v < xs.len() {
                assert(ys[v] == xs[v]);
            } else {
                assert(kept(log[k - 1]));
            }
        }
    }
}

/// Among the acts `f1` put after `f0`, how many that are none of recovery's stand before place `v`.
pub open spec fn rank_in(f0: Seq<Act>, f1: Seq<Act>, v: int) -> int {
    strip(f1.skip(f0.len() as int).take(v - f0.len())).len() as int
}

pub open spec fn all_plain(xs: Seq<Act>) -> bool {
    forall|t: int| 0 <= t < xs.len() ==> !is_rec(#[trigger] xs[t])
}

pub proof fn lemma_strip_plain(xs: Seq<Act>)
    requires
        all_plain(xs),
    ensures
        strip(xs).len() == xs.len(),
        forall|t: int| 0 <= t < xs.len() ==> #[trigger] strip(xs)[t] == blank(xs[t]),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let d = xs.drop_last();
        assert(all_plain(d)) by {
            assert forall|t: int| 0 <= t < d.len() implies !is_rec(#[trigger] d[t]) by {
                assert(d[t] == xs[t]);
            }
        }
        lemma_strip_plain(d);
        assert(!is_rec(xs.last()));
        assert forall|t: int| 0 <= t < xs.len() implies #[trigger] strip(xs)[t] == blank(xs[t]) by {
            if t < d.len() {
                assert(d[t] == xs[t]);
                assert(strip(d)[t] == blank(d[t]));
            }
        }
    }
}

/// The act at `u` is, among those left, the one after those left of the acts before it.
proof fn lemma_kept_at(a: Seq<Act>, u: int)
    requires
        0 <= u < a.len(),
        !is_rec(a[u]),
    ensures
        strip(a.take(u)).len() < strip(a).len(),
        strip(a)[strip(a.take(u)).len() as int] == blank(a[u]),
        strip(a.take(u + 1)).len() == strip(a.take(u)).len() + 1,
{
    let b = a.take(u + 1);
    assert(b.drop_last() =~= a.take(u));
    assert(b.last() == a[u]);
    assert(strip(b) == strip(a.take(u)).push(blank(a[u])));
    lemma_strip_cat(b, a.skip(u + 1));
    assert(b + a.skip(u + 1) =~= a);
    assert(strip(a) == strip(b) + strip(a.skip(u + 1)));
}

proof fn lemma_nth(a: Seq<Act>, t: int) -> (u: int)
    requires
        0 <= t < strip(a).len(),
    ensures
        0 <= u < a.len(),
        !is_rec(a[u]),
        strip(a.take(u)).len() == t,
        strip(a)[t] == blank(a[u]),
    decreases a.len(),
{
    let d = a.drop_last();
    if !is_rec(a.last()) && t == strip(d).len() {
        assert(a.take(a.len() - 1) =~= d);
        a.len() - 1
    } else {
        let u = lemma_nth(d, t);
        assert(d.take(u) =~= a.take(u));
        assert(d[u] == a[u]);
        u
    }
}

/// Where the `t`th act of the unit stands.
pub proof fn lemma_spread_of(f0: Seq<Act>, f1: Seq<Act>, xs: Seq<Act>, t: int) -> (v: int)
    requires
        spread(f0, f1, xs),
        all_plain(xs),
        0 <= t < xs.len(),
    ensures
        f0.len() <= v < f1.len(),
        !is_rec(f1[v]),
        blank(f1[v]) == blank(xs[t]),
        rank_in(f0, f1, v) == t,
{
    reveal(spread);
    lemma_strip_plain(xs);
    let s = f1.skip(f0.len() as int);
    let u = lemma_nth(s, t);
    assert(s[u] == f1[f0.len() + u]);
    assert(strip(xs)[t] == blank(xs[t]));
    f0.len() + u
}

/// Which act of the unit one that stands after `f0` is.
pub proof fn lemma_spread_at(f0: Seq<Act>, f1: Seq<Act>, xs: Seq<Act>, v: int) -> (t: int)
    requires
        spread(f0, f1, xs),
        all_plain(xs),
        f0.len() <= v < f1.len(),
        !is_rec(f1[v]),
    ensures
        0 <= t < xs.len(),
        blank(f1[v]) == blank(xs[t]),
        rank_in(f0, f1, v) == t,
{
    reveal(spread);
    lemma_strip_plain(xs);
    let s = f1.skip(f0.len() as int);
    let u = v - f0.len();
    assert(s[u] == f1[v]);
    lemma_kept_at(s, u);
    let t = strip(s.take(u)).len() as int;
    assert(strip(xs)[t] == blank(xs[t]));
    t
}

/// The acts keep their order.
pub proof fn lemma_rank_less(f0: Seq<Act>, f1: Seq<Act>, v: int, w: int)
    requires
        f0.len() <= v < w <= f1.len(),
        v < f1.len() && !is_rec(f1[v]),
    ensures
        rank_in(f0, f1, v) < rank_in(f0, f1, w),
{
    let s = f1.skip(f0.len() as int);
    let (u, z) = (v - f0.len(), w - f0.len());
    let b = s.take(z);
    assert(b[u] == f1[v]);
    lemma_kept_at(b, u);
    assert(b.take(u) =~= s.take(u));
}

/// The first place after `f0` has none before it.
pub proof fn lemma_rank_first(f0: Seq<Act>, f1: Seq<Act>)
    requires
        f0.len() <= f1.len(),
    ensures
        rank_in(f0, f1, f0.len() as int) == 0,
{
    assert(f1.skip(f0.len() as int).take(0) =~= Seq::<Act>::empty());
}

pub proof fn lemma_spread_intro(f0: Seq<Act>, f1: Seq<Act>, xs: Seq<Act>)
    requires
        f0.is_prefix_of(f1),
        strip(f1) == strip(f0) + strip(xs),
        xs.len() > 0 && !is_rec(xs[0]) ==> f0.len() < f1.len() && f1[f0.len() as int] == moved(f0, xs[0]),
    ensures
        spread(f0, f1, xs),
{
    reveal(spread);
    let s = f1.skip(f0.len() as int);
    assert(f0 + s =~= f1);
    lemma_strip_cat(f0, s);
    let k = strip(f0).len() as int;
    assert((strip(f0) + strip(s)).skip(k) =~= strip(s));
    assert((strip(f0) + strip(xs)).skip(k) =~= strip(xs));
}

/// An act after `f0` that is none of recovery's is one of the unit's.
pub proof fn lemma_new_one(f0: Seq<Act>, f1: Seq<Act>, xs: Seq<Act>, v: int) -> (t: int)
    requires
        f0.is_prefix_of(f1),
        strip(f1) == strip(f0) + strip(xs),
        all_plain(xs),
        f0.len() <= v < f1.len(),
        !is_rec(f1[v]),
    ensures
        0 <= t < xs.len(),
        blank(f1[v]) == blank(xs[t]),
{
    lemma_strip_plain(xs);
    let s = f1.skip(f0.len() as int);
    assert(f0 + s =~= f1);
    lemma_strip_cat(f0, s);
    let k = strip(f0).len() as int;
    assert((strip(f0) + strip(s)).skip(k) =~= strip(s));
    assert((strip(f0) + strip(xs)).skip(k) =~= strip(xs));
    let u = v - f0.len();
    assert(s[u] == f1[v]);
    lemma_kept_at(s, u);
    let t = strip(s.take(u)).len() as int;
    assert(strip(xs)[t] == blank(xs[t]));
    t
}

/// The first act of the unit is next to `f0`.
pub proof fn lemma_spread_head(f0: Seq<Act>, f1: Seq<Act>, xs: Seq<Act>)
    requires
        spread(f0, f1, xs),
    ensures
        f0.is_prefix_of(f1),
        xs.len() > 0 && !is_rec(xs[0]) ==> f0.len() < f1.len() && f1[f0.len() as int] == moved(f0, xs[0]),
{
    reveal(spread);
}

} // verus!

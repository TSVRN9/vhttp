//! `master::progress::shut_unsaid` reads the room for a held-back CONNECTION_CLOSE at the first clock read at or past the end of the closing
//! period (RFC 9000 §10.2). What a proof knows is the room at the last read before the state went (`gone::holds_back`); the bytes from an address
//! only grow (§8.1), so there was none at that earlier read either.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;

verus! {

/// The clock reads among the acts `a` stand in the order of the events.
pub open spec fn reads_ordered(h: Seq<Ev>, a: Seq<Act>) -> bool {
    &&& forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Tick { at } ==> 0 <= at < h.len())
    &&& forall|i: int, j: int| 0 <= i < j < a.len() ==> ((#[trigger] a[i]) matches Act::Tick { at } ==> ((#[trigger] a[j]) matches Act::Tick {
        at: b,
    } ==> at < b))
}

pub(crate) proof fn lemma_from_mono(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: nat, m: nat, x: Addr)
    requires
        n <= m <= h.len(),
    ensures
        bytes_from(h, cfg, l, n, x) <= bytes_from(h, cfg, l, m, x),
    decreases m,
{
    if n < m {
        lemma_from_mono(h, cfg, l, n, (m - 1) as nat, x);
    }
}

/// The last read is the time the acts stand at, and it is one of them, with no read behind it.
pub(crate) proof fn lemma_last_read(h: Seq<Ev>, a: Seq<Act>, t: int)
    requires
        last_tick(a) == Some(t),
    ensures
        time_of(h, a) == ev_now(h[t]),
        exists|i: int| 0 <= i < a.len() && #[trigger] a[i] == (Act::Tick { at: t }) && forall|j: int| i < j < a.len() ==> !((#[trigger] a[j]) is Tick),
    decreases a.len(),
{
    let q = a.drop_last();
    if a.last() is Tick {
        assert(a[a.len() - 1] == (Act::Tick { at: t }));
    } else {
        lemma_last_read(h, q, t);
        let i = choose|i: int| 0 <= i < q.len() && #[trigger] q[i] == (Act::Tick { at: t }) && forall|j: int| i < j < q.len() ==> !((#[trigger] q[j]) is Tick);
        assert(a[i] == q[i]);
        assert forall|j: int| i < j < a.len() implies !((#[trigger] a[j]) is Tick) by {
            if j < q.len() {
                assert(a[j] == q[j]);
            }
        }
        assert(q.len() > 0);
    }
}

/// The first read at or past `d` is one of the acts, at such a time.
pub(crate) proof fn lemma_read_in(h: Seq<Ev>, a: Seq<Act>, d: int, t: int)
    requires
        first_read_past(h, a, d) == Some(t),
    ensures
        exists|i: int| 0 <= i < a.len() && #[trigger] a[i] == (Act::Tick { at: t }),
    decreases a.len(),
{
    let q = a.drop_last();
    if first_read_past(h, q, d) is Some {
        lemma_read_in(h, q, d, t);
        let i = choose|i: int| 0 <= i < q.len() && #[trigger] q[i] == (Act::Tick { at: t });
        assert(a[i] == q[i]);
    } else {
        assert(a[a.len() - 1] == (Act::Tick { at: t }));
    }
}

/// There is such a read once the last one is.
pub(crate) proof fn lemma_read_found(h: Seq<Ev>, a: Seq<Act>, d: int, t: int)
    requires
        last_tick(a) == Some(t),
        d <= ev_now(h[t]),
    ensures
        first_read_past(h, a, d) is Some,
    decreases a.len(),
{
    if !(a.last() is Tick) {
        lemma_read_found(h, a.drop_last(), d, t);
    }
}

/// No read before the first at or past `d` is one.
pub(crate) proof fn lemma_read_first(h: Seq<Ev>, a: Seq<Act>, d: int, t: int) -> (v: int)
    requires
        first_read_past(h, a, d) == Some(t),
    ensures
        0 <= v < a.len(),
        a[v] == (Act::Tick { at: t }),
        first_read_past(h, a.take(v), d) is None,
    decreases a.len(),
{
    let q = a.drop_last();
    if first_read_past(h, q, d) is Some {
        let v = lemma_read_first(h, q, d, t);
        assert(a[v] == q[v]);
        assert(a.take(v) =~= q.take(v));
        v
    } else {
        assert(a.take(a.len() - 1) =~= q);
        a.len() - 1
    }
}

/// Where none is at or past `d`, the acts stand before `d`: at their last read, or where their first act stood.
pub(crate) proof fn lemma_before_read(h: Seq<Ev>, a: Seq<Act>, d: int)
    requires
        a.len() > 0,
        first_read_past(h, a, d) is None,
        time_of(h, a.take(1)) < d,
    ensures
        time_of(h, a) < d,
    decreases a.len(),
{
    if a.len() > 1 {
        let q = a.drop_last();
        assert(q.take(1) =~= a.take(1));
        lemma_before_read(h, q, d);
    } else {
        assert(a.take(1) =~= a);
    }
}

/// No room at the last read, and the time up by then: none at the first read past the time.
pub proof fn lemma_room_at_read(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: int, to: Addr)
    requires
        reads_ordered(h, a),
        d <= time_of(h, a),
        last_tick(a) matches Some(t) && !close_fits(h, cfg, l, a, t as nat, to),
    ensures
        first_read_past(h, a, d) matches Some(t) && !close_fits(h, cfg, l, a, t as nat, to),
{
    let t0 = last_tick(a)->0;
    lemma_last_read(h, a, t0);
    lemma_read_found(h, a, d, t0);
    let t = first_read_past(h, a, d)->0;
    lemma_read_in(h, a, d, t);
    let i = choose|i: int| 0 <= i < a.len() && #[trigger] a[i] == (Act::Tick { at: t });
    let k = choose|k: int| 0 <= k < a.len() && #[trigger] a[k] == (Act::Tick { at: t0 }) && forall|j: int| k < j < a.len() ==> !((#[trigger] a[j]) is Tick);
    assert(i <= k);
    assert(0 <= t <= t0 < h.len()) by {
        if i < k {
            assert(a[i] is Tick && a[k] is Tick);
        }
    }
    lemma_from_mono(h, cfg, l, t as nat, t0 as nat, to);
    crate::later_room::lemma_close_no_more(h, cfg, l, a, t as nat, t0 as nat, to);
}

/// ... of the acts of a life that is over, but for its last.
pub proof fn lemma_clocked_ordered(h: Seq<Ev>, l: Life)
    requires
        crate::gone_idle::clocked(h, l),
    ensures
        reads_ordered(h, l.acts.drop_last()),
{
    let a = l.acts.drop_last();
    assert forall|i: int| 0 <= i < a.len() implies ((#[trigger] a[i]) matches Act::Tick { at } ==> 0 <= at < h.len()) by {
        assert(a[i] == l.acts[i]);
    }
    assert forall|i: int, j: int| 0 <= i < j < a.len() implies ((#[trigger] a[i]) matches Act::Tick { at } ==> ((#[trigger] a[j]) matches Act::Tick {
        at: b,
    } ==> at < b)) by {
        assert(a[i] == l.acts[i] && a[j] == l.acts[j]);
    }
}

} // verus!

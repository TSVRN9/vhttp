//! What a whole walk by `Kv::chunk` reads: from what each call promises to a bound by the entries and their bytes.
use crate::bytes::Bytes;
#[cfg(verus_only)]
use crate::seams::*;
use vstd::prelude::*;

verus! {

/// One call: where it began and went on, the entries it gave, their `heft`, the pages it read.
pub ghost struct Step {
    pub from: Bytes,
    pub next: Option<Bytes>,
    pub rows: nat,
    pub weight: nat,
    pub pages: nat,
}

/// What `Kv::chunk` promises of a call that asked for `most` entries or more.
pub open spec fn step_ok(s: Step, edge: spec_fn(Bytes) -> bool, most: nat, deep: nat) -> bool {
    &&& s.pages <= deep
    &&& s.next is Some && s.rows < most ==> edge(s.next->0) && (edge(s.from) ==> s.weight >= FILL)
}

/// The step that `c`, read from `from` in `kv`, was.
pub open spec fn step_of<K: Kv>(kv: &K, from: Bytes, c: Outline) -> Step {
    Step {
        from,
        next: match c.next {
            Some(n) => Some(n@),
            None => None,
        },
        rows: c.rows@.len(),
        weight: heft(filled(c.rows@, kv.view())),
        pages: c.pages@,
    }
}

/// Each step goes on where the one before it stopped.
pub open spec fn chained(s: Seq<Step>) -> bool {
    forall|i: int| 0 < i < s.len() ==> s[i - 1].next == Some((#[trigger] s[i]).from)
}

pub open spec fn rows(s: Seq<Step>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        rows(s.drop_last()) + s.last().rows
    }
}

pub open spec fn weight(s: Seq<Step>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        weight(s.drop_last()) + s.last().weight
    }
}

pub open spec fn pages(s: Seq<Step>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        pages(s.drop_last()) + s.last().pages
    }
}

/// A walk of `n` entries that weigh `w` bytes, by calls for `most` or more, takes at most `2 + 2 * n / most + w / FILL` calls, and
/// `deep` pages for each.
pub proof fn lemma_walk(s: Seq<Step>, edge: spec_fn(Bytes) -> bool, most: nat, deep: nat)
    requires
        most > 0,
        chained(s),
        forall|i: int| 0 <= i < s.len() ==> step_ok(#[trigger] s[i], edge, most, deep),
    ensures
        s.len() <= 2 + 2 * (rows(s) / most) + weight(s) / FILL as nat,
        pages(s) <= deep * (2 + 2 * (rows(s) / most) + weight(s) / FILL as nat),
{
    lemma_pages(s, edge, most, deep);
    let r = 2 + 2 * (rows(s) / most) + weight(s) / FILL as nat;
    if s.len() > 0 {
        let t = s.drop_last();
        assert forall|i: int| 0 <= i < t.len() implies step_ok(#[trigger] t[i], edge, most, deep) && t[i].next is Some by {
            assert(t[i] == s[i]);
            assert(s[i + 1 - 1].next == Some(s[i + 1].from));
        }
        assert(chained(t)) by {
            assert forall|i: int| 0 < i < t.len() implies t[i - 1].next == Some((#[trigger] t[i]).from) by {
                assert(t[i] == s[i]);
            }
        }
        let (a, b) = lemma_counts(t, edge, most, deep);
        lemma_share(a, most, rows(t), rows(s));
        lemma_share(b, FILL as nat, weight(t), weight(s));
    }
    assert(deep * s.len() <= deep * r) by (nonlinear_arith)
        requires
            s.len() <= r,
    ;
}

proof fn lemma_pages(s: Seq<Step>, edge: spec_fn(Bytes) -> bool, most: nat, deep: nat)
    requires
        forall|i: int| 0 <= i < s.len() ==> step_ok(#[trigger] s[i], edge, most, deep),
    ensures
        pages(s) <= deep * s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        let t = s.drop_last();
        assert forall|i: int| 0 <= i < t.len() implies step_ok(#[trigger] t[i], edge, most, deep) by {
            assert(t[i] == s[i]);
        }
        lemma_pages(t, edge, most, deep);
        assert(step_ok(s[s.len() - 1], edge, most, deep));
        assert(deep * t.len() + deep == deep * s.len()) by (nonlinear_arith)
            requires
                t.len() + 1 == s.len(),
        ;
    }
}

/// `a` shares of `d` out of `n`.
proof fn lemma_share(a: nat, d: nat, n: nat, m: nat)
    requires
        d > 0,
        a * d <= n <= m,
    ensures
        a <= m / d,
{
    assert(a <= m / d) by (nonlinear_arith)
        requires
            d > 0,
            a * d <= m,
    ;
}

/// Of the calls that were not the last, `a` gave `most` entries and `b` a whole leaf. Any other began inside a leaf, so it was
/// the first or came after one of the `a`.
proof fn lemma_counts(s: Seq<Step>, edge: spec_fn(Bytes) -> bool, most: nat, deep: nat) -> (r: (nat, nat))
    requires
        chained(s),
        forall|i: int| 0 <= i < s.len() ==> step_ok(#[trigger] s[i], edge, most, deep) && s[i].next is Some,
    ensures
        r.0 * most <= rows(s),
        r.1 * FILL <= weight(s),
        s.len() <= 2 * r.0 + r.1 + (if s.len() > 0 && edge(s.last().next->0) { 1nat } else { 0 }),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(0 * most == 0) by (nonlinear_arith);
        return (0, 0);
    }
    let t = s.drop_last();
    let x = s[s.len() - 1];
    assert forall|i: int| 0 <= i < t.len() implies step_ok(#[trigger] t[i], edge, most, deep) && t[i].next is Some by {
        assert(t[i] == s[i]);
    }
    assert(chained(t)) by {
        assert forall|i: int| 0 < i < t.len() implies t[i - 1].next == Some((#[trigger] t[i]).from) by {
            assert(t[i] == s[i]);
        }
    }
    let (a, b) = lemma_counts(t, edge, most, deep);
    assert((a + 1) * most == a * most + most) by (nonlinear_arith);
    assert(step_ok(x, edge, most, deep));
    if t.len() > 0 {
        assert(s[s.len() - 2].next == Some(x.from));
    }
    if x.rows >= most {
        (a + 1, b)
    } else if edge(x.from) {
        (a, b + 1)
    } else {
        (a, b)
    }
}

} // verus!

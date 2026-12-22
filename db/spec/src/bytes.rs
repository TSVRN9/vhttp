//! Keys and values are byte strings; keys are ordered lexicographically, bytes unsigned.
use vstd::prelude::*;

verus! {

pub type Bytes = Seq<u8>;

/// The abstract database: what every layer above the page store is a view of.
pub type KvMap = Map<Bytes, Bytes>;

/// `a` is strictly before `b`; a proper prefix is before its extensions.
pub open spec fn lex_lt(a: Bytes, b: Bytes) -> bool
    decreases a.len(),
{
    if b.len() == 0 {
        false
    } else if a.len() == 0 {
        true
    } else if a[0] != b[0] {
        a[0] < b[0]
    } else {
        lex_lt(a.drop_first(), b.drop_first())
    }
}

pub open spec fn lex_le(a: Bytes, b: Bytes) -> bool {
    a == b || lex_lt(a, b)
}

pub proof fn lemma_lex_irrefl(a: Bytes)
    ensures
        !lex_lt(a, a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_lex_irrefl(a.drop_first());
    }
}

pub proof fn lemma_lex_trans(a: Bytes, b: Bytes, c: Bytes)
    requires
        lex_lt(a, b),
        lex_lt(b, c),
    ensures
        lex_lt(a, c),
    decreases a.len(),
{
    if a.len() > 0 && a[0] == b[0] && b[0] == c[0] {
        lemma_lex_trans(a.drop_first(), b.drop_first(), c.drop_first());
    }
}

pub proof fn lemma_lex_total(a: Bytes, b: Bytes)
    ensures
        a == b || lex_lt(a, b) || lex_lt(b, a),
    decreases a.len(),
{
    if a.len() == 0 && b.len() == 0 {
        assert(a =~= b);
    } else if a.len() > 0 && b.len() > 0 && a[0] == b[0] {
        lemma_lex_total(a.drop_first(), b.drop_first());
        if a.drop_first() == b.drop_first() {
            assert(a =~= seq![a[0]] + a.drop_first());
            assert(b =~= seq![b[0]] + b.drop_first());
        }
    }
}

/// Where the first difference is decides the order (how code compares).
pub proof fn lemma_lex_at(a: Bytes, b: Bytes, i: nat)
    requires
        i <= a.len(),
        i <= b.len(),
        forall|j: int| 0 <= j < i ==> a[j] == b[j],
    ensures
        i < a.len() && i < b.len() && a[i as int] != b[i as int] ==> (lex_lt(a, b) <==> a[i as int] < b[i as int]),
        i == a.len() ==> (lex_lt(a, b) <==> i < b.len()),
        i == b.len() ==> !lex_lt(a, b),
    decreases i,
{
    if i > 0 {
        let (x, y) = (a.drop_first(), b.drop_first());
        assert(a[0] == b[0]);
        assert forall|j: int| 0 <= j < i - 1 implies x[j] == y[j] by {
            assert(a[j + 1] == b[j + 1]);
        }
        lemma_lex_at(x, y, (i - 1) as nat);
        if i < a.len() && i < b.len() {
            assert(x[i - 1] == a[i as int] && y[i - 1] == b[i as int]);
        }
    }
}

/// `lex_lt` as code.
pub fn bytes_lt(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r == lex_lt(a@, b@),
{
    let mut i: usize = 0;
    while i < a.len() && i < b.len() && a[i] == b[i]
        invariant
            i <= a.len(),
            i <= b.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a.len() - i,
    {
        i += 1;
    }
    proof {
        lemma_lex_at(a@, b@, i as nat);
    }
    if i < a.len() && i < b.len() {
        a[i] < b[i]
    } else {
        i < b.len()
    }
}

/// `m` cut to the keys in `[lo, hi)`; no upper bound when `hi` is `None`.
pub open spec fn in_range(k: Bytes, lo: Bytes, hi: Option<Bytes>) -> bool {
    lex_le(lo, k) && (hi matches Some(h) ==> lex_lt(k, h))
}

/// `s` lists, in key order and each once, exactly the entries of `m` in the range.
pub open spec fn is_scan(s: Seq<(Bytes, Bytes)>, m: KvMap, lo: Bytes, hi: Option<Bytes>) -> bool {
    &&& forall|i: int, j: int| #![trigger s[i], s[j]] 0 <= i < j < s.len() ==> lex_lt(s[i].0, s[j].0)
    &&& forall|i: int| 0 <= i < s.len() ==> in_range((#[trigger] s[i]).0, lo, hi) && m.contains_pair(s[i].0, s[i].1)
    &&& forall|k: Bytes| #[trigger] m.contains_key(k) && in_range(k, lo, hi) ==> exists|i: int| 0 <= i < s.len() && (#[trigger] s[i]).0 == k
}

/// `r` is the first entry of `m` at or after `from`; `None` when there is none.
pub open spec fn is_seek(r: Option<(Bytes, Bytes)>, m: KvMap, from: Bytes) -> bool {
    match r {
        Some((k, v)) => {
            &&& m.contains_pair(k, v)
            &&& lex_le(from, k)
            &&& forall|j: Bytes| #[trigger] m.contains_key(j) && lex_le(from, j) ==> lex_le(k, j)
        },
        None => forall|j: Bytes| #[trigger] m.contains_key(j) ==> !lex_le(from, j),
    }
}

/// The first entry of a scan to the end is what `seek` finds.
pub proof fn lemma_scan_seek(s: Seq<(Bytes, Bytes)>, m: KvMap, from: Bytes)
    requires
        is_scan(s, m, from, None),
    ensures
        is_seek(if s.len() > 0 { Some(s[0]) } else { None }, m, from),
{
    assert forall|j: Bytes| #[trigger] m.contains_key(j) && lex_le(from, j) implies s.len() > 0 && lex_le(s[0].0, j) by {
        assert(in_range(j, from, None));
        let i = choose|i: int| 0 <= i < s.len() && (#[trigger] s[i]).0 == j;
        if i > 0 {
            assert(lex_lt(s[0].0, s[i].0));
        }
    }
    if s.len() > 0 {
        assert(in_range(s[0].0, from, None));
    }
}

/// One write: `Some(v)` puts, `None` deletes.
pub type Write = (Bytes, Option<Bytes>);

pub open spec fn apply1(m: KvMap, w: Write) -> KvMap {
    match w.1 {
        Some(v) => m.insert(w.0, v),
        None => m.remove(w.0),
    }
}

/// The writes in order, a later one winning.
pub open spec fn apply(m: KvMap, ws: Seq<Write>) -> KvMap
    decreases ws.len(),
{
    if ws.len() == 0 {
        m
    } else {
        apply1(apply(m, ws.drop_last()), ws.last())
    }
}

} // verus!

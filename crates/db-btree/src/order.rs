//! The order of keys: byte strings, lexicographic (memcmp order, a prefix first), as in SQLite, RocksDB and LMDB.
use vstd::prelude::*;

verus! {

pub open spec fn lt(a: Seq<u8>, b: Seq<u8>) -> bool
    decreases a.len(),
{
    b.len() > 0 && (a.len() == 0 || a[0] < b[0] || (a[0] == b[0] && lt(a.skip(1), b.skip(1))))
}

pub open spec fn le(a: Seq<u8>, b: Seq<u8>) -> bool {
    !lt(b, a)
}

proof fn lemma_trans(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires
        lt(a, b),
        lt(b, c),
    ensures
        lt(a, c),
    decreases a.len(),
{
    if a.len() > 0 && a[0] == b[0] && b[0] == c[0] {
        lemma_trans(a.skip(1), b.skip(1), c.skip(1));
    }
}

proof fn lemma_irrefl(a: Seq<u8>)
    ensures
        !lt(a, a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_irrefl(a.skip(1));
    }
}

proof fn lemma_total(a: Seq<u8>, b: Seq<u8>)
    ensures
        lt(a, b) || a == b || lt(b, a),
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 {
        lemma_total(a.skip(1), b.skip(1));
        if a.skip(1) == b.skip(1) && a[0] == b[0] {
            assert(a =~= seq![a[0]] + a.skip(1));
            assert(b =~= seq![b[0]] + b.skip(1));
        }
    } else if a.len() == 0 && b.len() == 0 {
        assert(a =~= b);
    }
}

pub broadcast proof fn lt_trans(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires
        #[trigger] lt(a, b),
        #[trigger] lt(b, c),
    ensures
        lt(a, c),
{
    lemma_trans(a, b, c);
}

/// a < b and b <= c.
pub broadcast proof fn lt_le_trans(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires
        #[trigger] lt(a, b),
        !#[trigger] lt(c, b),
    ensures
        lt(a, c),
{
    lemma_total(b, c);
    if b != c {
        lemma_trans(a, b, c);
    }
}

/// a <= b and b < c.
pub broadcast proof fn le_lt_trans(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>)
    requires
        !#[trigger] lt(b, a),
        #[trigger] lt(b, c),
    ensures
        lt(a, c),
{
    lemma_total(a, b);
    if b != a {
        lemma_trans(a, b, c);
    }
}

pub broadcast proof fn lt_asym(a: Seq<u8>, b: Seq<u8>)
    requires
        #[trigger] lt(a, b),
    ensures
        !lt(b, a),
        a != b,
{
    lemma_irrefl(a);
    if lt(b, a) {
        lemma_trans(a, b, a);
    }
}

pub broadcast proof fn lt_total(a: Seq<u8>, b: Seq<u8>)
    ensures
        #[trigger] lt(a, b) || a == b || lt(b, a),
{
    lemma_total(a, b);
}

pub proof fn lt_irrefl(a: Seq<u8>)
    ensures
        !lt(a, a),
{
    lemma_irrefl(a);
}

pub proof fn lemma_empty_least(a: Seq<u8>)
    ensures
        le(Seq::empty(), a),
{
}

pub broadcast group order {
    lt_trans,
    lt_le_trans,
    le_lt_trans,
    lt_asym,
    lt_total,
}

proof fn lemma_lt_skip(a: Seq<u8>, b: Seq<u8>, i: int)
    requires
        0 <= i <= a.len(),
        i <= b.len(),
        forall|j: int| 0 <= j < i ==> a[j] == b[j],
    ensures
        lt(a, b) == lt(a.skip(i), b.skip(i)),
    decreases i,
{
    if i == 0 {
        assert(a.skip(0) =~= a);
        assert(b.skip(0) =~= b);
    } else {
        assert(a.skip(1).skip(i - 1) =~= a.skip(i));
        assert(b.skip(1).skip(i - 1) =~= b.skip(i));
        lemma_lt_skip(a.skip(1), b.skip(1), i - 1);
    }
}

pub fn less(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r == lt(a@, b@),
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
        lemma_lt_skip(a@, b@, i as int);
    }
    if i >= b.len() {
        false
    } else if i >= a.len() {
        true
    } else {
        a[i] < b[i]
    }
}

pub fn copy(a: &[u8]) -> (r: Vec<u8>)
    ensures
        r@ == a@,
{
    let mut r: Vec<u8> = Vec::with_capacity(a.len());
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a.len(),
            r@ == a@.take(i as int),
        decreases a.len() - i,
    {
        r.push(a[i]);
        i += 1;
        assert(r@ =~= a@.take(i as int));
    }
    assert(r@ =~= a@);
    r
}

} // verus!

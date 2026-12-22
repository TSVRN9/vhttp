//! `dbspec`'s key order for the solver: its laws as broadcasts, and code that compares and copies keys.
use dbspec::bytes::*;
use vstd::prelude::*;

verus! {

pub broadcast proof fn lt_trans(a: Bytes, b: Bytes, c: Bytes)
    requires
        #[trigger] lex_lt(a, b),
        #[trigger] lex_lt(b, c),
    ensures
        lex_lt(a, c),
{
    lemma_lex_trans(a, b, c);
}

pub broadcast proof fn lt_asym(a: Bytes, b: Bytes)
    requires
        #[trigger] lex_lt(a, b),
    ensures
        !lex_lt(b, a),
        a != b,
{
    lemma_lex_irrefl(a);
    if lex_lt(b, a) {
        lemma_lex_trans(a, b, a);
    }
}

pub broadcast group order {
    lt_trans,
    lt_asym,
}

pub proof fn lemma_empty_least(a: Bytes)
    ensures
        lex_le(Seq::empty(), a),
{
    if a.len() == 0 {
        assert(a =~= Seq::empty());
    }
}

pub fn less(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r ==> lex_lt(a@, b@),
        !r ==> lex_le(b@, a@),
{
    proof {
        lemma_lex_total(a@, b@);
    }
    bytes_lt(a, b)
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

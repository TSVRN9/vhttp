//! Executable comparison and small facts about `dbspec`'s key order.
use dbspec::bytes::*;
use vstd::prelude::*;

verus! {

/// The least key above `k`.
pub open spec fn succ(k: Bytes) -> Bytes {
    k.push(0u8)
}

pub broadcast proof fn lemma_irrefl(a: Bytes)
    ensures
        !#[trigger] lex_lt(a, a),
{
    lemma_lex_irrefl(a);
}

pub broadcast proof fn lemma_trans(a: Bytes, b: Bytes, c: Bytes)
    requires
        #[trigger] lex_lt(a, b),
        #[trigger] lex_lt(b, c),
    ensures
        lex_lt(a, c),
{
    lemma_lex_trans(a, b, c);
}

/// `lex_lt` is transitive, irreflexive and otherwise opaque: what the proofs of this crate use.
pub broadcast group group_key {
    lemma_irrefl,
    lemma_trans,
}

pub proof fn lemma_succ(x: Bytes, k: Bytes)
    ensures
        lex_lt(x, succ(k)) <==> lex_le(x, k),
    decreases k.len(),
{
    let s = succ(k);
    if k.len() == 0 {
        assert(s.len() == 1 && s[0] == 0u8);
        if x.len() == 0 {
            assert(x =~= k);
        } else {
            reveal_with_fuel(lex_lt, 2);
            assert(s.drop_first().len() == 0);
        }
    } else if x.len() > 0 {
        assert(s.drop_first() =~= succ(k.drop_first()));
        assert(s[0] == k[0]);
        lemma_succ(x.drop_first(), k.drop_first());
        if x[0] == k[0] && x.drop_first() == k.drop_first() {
            assert(x =~= seq![x[0]] + x.drop_first());
            assert(k =~= seq![k[0]] + k.drop_first());
        }
    }
}

#[derive(PartialEq, Eq, Clone, Copy, Debug)]
pub enum Ord3 {
    Less,
    Same,
    More,
}

/// Three-way comparison.
pub fn cmp(a: &[u8], b: &[u8]) -> (r: Ord3)
    ensures
        r is Less <==> lex_lt(a@, b@),
        r is Same <==> a@ == b@,
        r is More <==> lex_lt(b@, a@),
{
    let n = if a.len() < b.len() {
        a.len()
    } else {
        b.len()
    };
    let mut i = 0usize;
    while i < n && a[i] == b[i]
        invariant
            i <= n,
            n <= a.len(),
            n <= b.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] a@[j] == b@[j],
        decreases n - i,
    {
        i += 1;
    }
    proof {
        lemma_lex_at(a@, b@, i as nat);
        lemma_lex_at(b@, a@, i as nat);
        if a@.len() == i && b@.len() == i {
            assert(a@ =~= b@);
        }
    }
    if i < n {
        if a[i] < b[i] {
            Ord3::Less
        } else {
            Ord3::More
        }
    } else if a.len() < b.len() {
        Ord3::Less
    } else if a.len() > b.len() {
        Ord3::More
    } else {
        Ord3::Same
    }
}

/// A copy of a byte string.
pub fn copy(a: &[u8]) -> (r: Vec<u8>)
    ensures
        r@ == a@,
{
    let mut r = Vec::with_capacity(a.len());
    r.extend_from_slice(a);
    proof {
        assert(r@ =~= a@);
    }
    r
}

/// The least key above `a`.
pub fn succ_of(a: &[u8]) -> (r: Vec<u8>)
    ensures
        r@ == succ(a@),
{
    let mut r = Vec::with_capacity(if a.len() < usize::MAX {
        a.len() + 1
    } else {
        a.len()
    });
    r.extend_from_slice(a);
    r.push(0);
    proof {
        assert(r@ =~= succ(a@));
    }
    r
}

} // verus!

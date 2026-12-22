//! The tables' height against the state's size (T24-H gap (a)): an AVL table of `k` entries is at most
//! `2·cost_log2(k) + 3` high, `cost_log2` is monotone, so a per-level cost of at most 64 fits `H3Api`'s
//! `c_h3_level() · (cost_log2(n) + 1)` for every `n` at least the entry count. Proof only.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::api::*;
#[allow(unused_imports)]
use byteq::avl::*;
#[allow(unused_imports)]
use vstd::arithmetic::power2::*;

verus! {

/// `n < 2^(cost_log2(n) + 1)`.
pub proof fn lemma_cost_log2_pow(n: nat)
    ensures
        n < pow2(cost_log2(n) + 1),
    decreases n,
{
    if n <= 1 {
        lemma_pow2_unfold(1);
        lemma_pow2(0);
        vstd::arithmetic::power::lemma_pow0(2);
    } else {
        lemma_cost_log2_pow(n / 2);
        assert(cost_log2(n) == 1 + cost_log2(n / 2));
        lemma_pow2_unfold(cost_log2(n) + 1);
    }
}

/// `cost_log2` is monotone.
pub proof fn lemma_cost_log2_mono(a: nat, b: nat)
    requires
        a <= b,
    ensures
        cost_log2(a) <= cost_log2(b),
    decreases b,
{
    if a > 1 {
        lemma_cost_log2_mono(a / 2, b / 2);
    }
}

/// A height within avl's bound for `k` entries (`lemma_height`) is at most `2·cost_log2(k) + 3`.
pub proof fn lemma_h_log(h: nat, k: nat)
    requires
        pow2(h / 2) <= k + 1,
    ensures
        h <= 2 * cost_log2(k) + 3,
{
    let l = cost_log2(k);
    lemma_cost_log2_pow(k);
    if h / 2 > l + 1 {
        lemma_pow2_strictly_increases(l + 1, h / 2);
    }
}

/// A per-level cost `c <= 64` over a height logarithmic in `k <= n` entries fits `c_h3_level() · (cost_log2(n) + 1)`.
pub proof fn lemma_h_cost(h: nat, k: nat, c: nat, n: nat)
    requires
        h <= 2 * cost_log2(k) + 3,
        c <= 64,
        k <= n,
    ensures
        c * (h + 1) <= c_h3_level() * (cost_log2(n) + 1),
{
    lemma_h3_cost_values();
    lemma_cost_log2_mono(k, n);
    let l = cost_log2(n);
    assert(h + 1 <= 2 * l + 4);
    vstd::arithmetic::mul::lemma_mul_inequality(c as int, 64, (h + 1) as int);
    vstd::arithmetic::mul::lemma_mul_inequality((h + 1) as int, (2 * l + 4) as int, 64);
    assert(64 * (2 * l + 4) <= 256 * (l + 1)) by (nonlinear_arith);
}

/// A wf AVL tree of `k` entries is at most `2·cost_log2(k) + 3` high.
pub proof fn lemma_ht_log<V>(t: Tree<V>)
    requires
        wf(t),
    ensures
        ht(t) <= 2 * cost_log2(seq(t).len()) + 3,
{
    lemma_height(t);
    lemma_h_log(ht(t), seq(t).len());
}

/// A per-level cost `c <= 64` over a wf table of at most `n` entries fits `c_h3_level() · (cost_log2(n) + 1)`.
pub proof fn lemma_ht_cost<V>(t: Tree<V>, c: nat, n: nat)
    requires
        wf(t),
        c <= 64,
        seq(t).len() <= n,
    ensures
        c * (ht(t) + 1) <= c_h3_level() * (cost_log2(n) + 1),
{
    lemma_ht_log(t);
    lemma_h_cost(ht(t), seq(t).len(), c, n);
}

} // verus!

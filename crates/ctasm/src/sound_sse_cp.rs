//! `rep movs` / `rep stos`'s memory (B3e): what `sem_str::copy_fwd` and `fill_fwd` keep, and that two runs which
//! start equal on a set of addresses stay equal on it and on the written bytes.
#[cfg(verus_keep_ghost)]
use crate::elf::byte_of;
#[cfg(verus_keep_ghost)]
use crate::seed::pow256;
#[cfg(verus_keep_ghost)]
use crate::sem_core::{le_bytes, put_bytes, wrap};
#[cfg(verus_keep_ghost)]
use crate::sem_str::{copy_fwd, fill_fwd};
#[cfg(verus_keep_ghost)]
use crate::sound_bytes::{lemma_le_bytes, lemma_low_eq, lemma_put_bytes};
#[cfg(verus_keep_ghost)]
use crate::sound_lane::lemma_wrap_id;
use vstd::prelude::*;

verus! {

/// The `n` bytes at `a` read from two maps equal on them are equal.
pub proof fn lemma_le_eq(m1: Map<u64, u8>, m2: Map<u64, u8>, a: u64, n: nat)
    requires a + n <= 0x1_0000_0000_0000_0000int, forall|j: int| #![trigger m1[(a + j) as u64]] 0 <= j < n ==> m1[(a + j) as u64] == m2[(a + j) as u64],
    ensures le_bytes(m1, a, n) == le_bytes(m2, a, n),
{
    let (x1, x2) = (le_bytes(m1, a, n) as int, le_bytes(m2, a, n) as int);
    lemma_le_bytes(m1, a, n, 0);
    lemma_le_bytes(m2, a, n, 0);
    assert forall|i: int| 0 <= i < n implies #[trigger] byte_of(x1, i) == byte_of(x2, i) by {
        lemma_le_bytes(m1, a, n, i);
        lemma_le_bytes(m2, a, n, i);
    }
    lemma_low_eq(x1, x2, n);
    vstd::arithmetic::div_mod::lemma_small_mod(x1 as nat, pow256(n) as nat);
    vstd::arithmetic::div_mod::lemma_small_mod(x2 as nat, pow256(n) as nat);
}

pub proof fn lemma_mul_pred(k: nat, eb: nat)
    requires 1 <= k, 1 <= eb,
    ensures (k - 1) * eb == k * eb - eb, eb <= k * eb, k > 1 ==> eb < k * eb,
{
    assert((k - 1) * eb == k * eb - eb) by (nonlinear_arith);
    assert(eb <= k * eb) by (nonlinear_arith) requires 1 <= k, 1 <= eb;
    assert(k > 1 ==> eb < k * eb) by (nonlinear_arith) requires 1 <= k, 1 <= eb;
}

/// One put of `v` at `di` keeps the domain when its bytes are mapped, and is the only change.
proof fn lemma_put_keeps(m: Map<u64, u8>, di: u64, eb: nat, v: nat)
    requires di + eb <= 0x1_0000_0000_0000_0000int, forall|y: u64| di <= y < di + eb ==> m.dom().contains(y),
    ensures put_bytes(m, di, eb, v).dom() == m.dom(),
{
    assert forall|y: u64| put_bytes(m, di, eb, v).dom().contains(y) == m.dom().contains(y) by {
        lemma_put_bytes(m, di, eb, v, y);
    }
    assert(put_bytes(m, di, eb, v).dom() =~= m.dom());
}

/// A forward copy over mapped bytes keeps the domain and every byte outside the destination.
pub proof fn lemma_copy_props(m: Map<u64, u8>, si: u64, di: u64, k: nat, eb: nat)
    requires 1 <= eb, si + k * eb <= 0x1_0000_0000_0000_0000int, di + k * eb <= 0x1_0000_0000_0000_0000int,
        forall|y: u64| di <= y < di + k * eb ==> m.dom().contains(y),
    ensures
        copy_fwd(m, si, di, k, eb).dom() == m.dom(),
        forall|y: u64| !(di <= y < di + k * eb) ==> #[trigger] copy_fwd(m, si, di, k, eb)[y] == m[y],
    decreases k,
{
    if k > 0 {
        lemma_mul_pred(k, eb);
        let m1 = put_bytes(m, di, eb, le_bytes(m, si, eb));
        lemma_put_keeps(m, di, eb, le_bytes(m, si, eb));
        if k > 1 {
            lemma_wrap_id(si + eb);
            lemma_wrap_id(di + eb);
        }
        assert forall|y: u64| !(di <= y < di + eb) implies m1[y] == m[y] by {
            lemma_put_bytes(m, di, eb, le_bytes(m, si, eb), y);
        }
        lemma_copy_props(m1, wrap(si + eb), wrap(di + eb), (k - 1) as nat, eb);
    }
}

/// A forward fill over mapped bytes keeps the domain and every byte outside the destination.
pub proof fn lemma_fill_props(m: Map<u64, u8>, di: u64, k: nat, eb: nat, v: nat)
    requires 1 <= eb, di + k * eb <= 0x1_0000_0000_0000_0000int, forall|y: u64| di <= y < di + k * eb ==> m.dom().contains(y),
    ensures
        fill_fwd(m, di, k, eb, v).dom() == m.dom(),
        forall|y: u64| !(di <= y < di + k * eb) ==> #[trigger] fill_fwd(m, di, k, eb, v)[y] == m[y],
    decreases k,
{
    if k > 0 {
        lemma_mul_pred(k, eb);
        let m1 = put_bytes(m, di, eb, v);
        lemma_put_keeps(m, di, eb, v);
        if k > 1 {
            lemma_wrap_id(di + eb);
        }
        assert forall|y: u64| !(di <= y < di + eb) implies m1[y] == m[y] by {
            lemma_put_bytes(m, di, eb, v, y);
        }
        lemma_fill_props(m1, wrap(di + eb), (k - 1) as nat, eb, v);
    }
}

/// Two copies that start equal on `q` and whose source lies in `q` end equal on `q` and on the destination.
pub proof fn lemma_copy_eq(m1: Map<u64, u8>, m2: Map<u64, u8>, si: u64, di: u64, k: nat, eb: nat, q: spec_fn(u64) -> bool)
    requires 1 <= eb, si + k * eb <= 0x1_0000_0000_0000_0000int, di + k * eb <= 0x1_0000_0000_0000_0000int,
        forall|y: u64| #[trigger] q(y) ==> m1[y] == m2[y],
        forall|y: u64| si <= y < si + k * eb ==> #[trigger] q(y),
    ensures forall|y: u64| (q(y) || (di <= y < di + k * eb)) ==> #[trigger] copy_fwd(m1, si, di, k, eb)[y] == copy_fwd(m2, si, di, k, eb)[y],
    decreases k,
{
    if k > 0 {
        lemma_mul_pred(k, eb);
        assert forall|j: int| #![trigger m1[(si + j) as u64]] 0 <= j < eb implies m1[(si + j) as u64] == m2[(si + j) as u64] by {
            assert(q((si + j) as u64));
        }
        lemma_le_eq(m1, m2, si, eb);
        let v = le_bytes(m1, si, eb);
        let (n1, n2) = (put_bytes(m1, di, eb, v), put_bytes(m2, di, eb, v));
        if k > 1 {
            lemma_wrap_id(si + eb);
            lemma_wrap_id(di + eb);
        }
        let q2 = |y: u64| q(y) || (di <= y < di + eb);
        assert forall|y: u64| #[trigger] q2(y) implies n1[y] == n2[y] by {
            lemma_put_bytes(m1, di, eb, v, y);
            lemma_put_bytes(m2, di, eb, v, y);
        }
        assert forall|y: u64| wrap(si + eb) <= y < wrap(si + eb) + (k - 1) * eb implies #[trigger] q2(y) by {
            assert(q(y));
        }
        lemma_copy_eq(n1, n2, wrap(si + eb), wrap(di + eb), (k - 1) as nat, eb, q2);
        assert(copy_fwd(m1, si, di, k, eb) == copy_fwd(n1, wrap(si + eb), wrap(di + eb), (k - 1) as nat, eb));
        assert(copy_fwd(m2, si, di, k, eb) == copy_fwd(n2, wrap(si + eb), wrap(di + eb), (k - 1) as nat, eb));
        assert forall|y: u64| #![trigger q2(y)] (q(y) || (di <= y < di + k * eb)) implies (q2(y) || (wrap(di + eb) <= y < wrap(di + eb) + (k - 1) * eb)) by {
            if k == 1 { assert(!(wrap(di + eb) <= y < wrap(di + eb) + (k - 1) * eb)); }
        }
    }
}

/// Two fills of one value that start equal on `q` end equal on `q` and on the destination.
pub proof fn lemma_fill_eq(m1: Map<u64, u8>, m2: Map<u64, u8>, di: u64, k: nat, eb: nat, v: nat, q: spec_fn(u64) -> bool)
    requires 1 <= eb, di + k * eb <= 0x1_0000_0000_0000_0000int, forall|y: u64| #[trigger] q(y) ==> m1[y] == m2[y],
    ensures forall|y: u64| (q(y) || (di <= y < di + k * eb)) ==> #[trigger] fill_fwd(m1, di, k, eb, v)[y] == fill_fwd(m2, di, k, eb, v)[y],
    decreases k,
{
    if k > 0 {
        lemma_mul_pred(k, eb);
        let (n1, n2) = (put_bytes(m1, di, eb, v), put_bytes(m2, di, eb, v));
        if k > 1 {
            lemma_wrap_id(di + eb);
        }
        let q2 = |y: u64| q(y) || (di <= y < di + eb);
        assert forall|y: u64| #[trigger] q2(y) implies n1[y] == n2[y] by {
            lemma_put_bytes(m1, di, eb, v, y);
            lemma_put_bytes(m2, di, eb, v, y);
        }
        lemma_fill_eq(n1, n2, wrap(di + eb), (k - 1) as nat, eb, v, q2);
        assert(fill_fwd(m1, di, k, eb, v) == fill_fwd(n1, wrap(di + eb), (k - 1) as nat, eb, v));
        assert(fill_fwd(m2, di, k, eb, v) == fill_fwd(n2, wrap(di + eb), (k - 1) as nat, eb, v));
        assert forall|y: u64| #![trigger q2(y)] (q(y) || (di <= y < di + k * eb)) implies (q2(y) || (wrap(di + eb) <= y < wrap(di + eb) + (k - 1) * eb)) by {
            if k == 1 { assert(!(wrap(di + eb) <= y < wrap(di + eb) + (k - 1) * eb)); }
        }
    }
}

} // verus!

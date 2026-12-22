//! Our own bodies for std helpers that vstd gives an assumed spec only; what is still assumed is listed in
//! tools/std-items.txt. Each fn ensures what vstd's
//! `assume_specification` of the std fn it stands for says, or more. None returns a cost, as std's don't: each asserts its
//! exact number of iterations (`work`; tools/cost_charge.py's PRIMS).
use vstd::prelude::*;

verus! {

/// `a + b`, at most `u64::MAX`.
pub fn sat_add(a: u64, b: u64) -> (r: u64)
    ensures
        r == if a + b <= u64::MAX {
            (a + b) as u64
        } else {
            u64::MAX
        },
{
    if b <= u64::MAX - a {
        a + b
    } else {
        u64::MAX
    }
}

/// Appends the octets `s`.
pub fn extend(out: &mut Vec<u8>, s: &[u8])
    ensures
        final(out)@ == old(out)@ + s@,
{
    let ghost mut work: nat = 0;
    let n = s.len();
    let mut i: usize = 0;
    while i < n
        invariant
            work == i,
            i <= n == s@.len(),
            out@ =~= old(out)@ + s@.take(i as int),
        decreases n - i,
    {
        proof {
            work = work + 1;
        }
        out.push(s[i]);
        i += 1;
    }
    assert(work == n);
    assert(s@.take(n as int) =~= s@);
}

/// A copy of the octets `s`, in an allocation of their length.
pub fn to_vec(s: &[u8]) -> (r: Vec<u8>)
    ensures
        r@ == s@,
{
    let mut r: Vec<u8> = Vec::with_capacity(s.len());
    extend(&mut r, s);
    assert(r@ =~= s@);
    r
}

/// `s` as an array.
pub fn arr<const N: usize>(s: &[u8]) -> (a: [u8; N])
    requires
        s@.len() == N,
    ensures
        a@ == s@,
{
    let ghost mut work: nat = 0;
    let mut a = [0u8; N];
    let mut i: usize = 0;
    while i < N
        invariant
            work == i,
            i <= N == s@.len(),
            a@.len() == N,
            forall|j: int| 0 <= j < i ==> #[trigger] a@[j] == s@[j],
        decreases N - i,
    {
        proof {
            work = work + 1;
        }
        a[i] = s[i];
        i += 1;
    }
    assert(work == N);
    assert(a@ =~= s@);
    a
}

/// Puts `x` at `i`, moving what is there and after it up by one.
pub fn insert<T>(v: &mut Vec<T>, i: usize, x: T)
    requires
        i <= old(v)@.len(),
    ensures
        final(v)@ == old(v)@.insert(i as int, x),
{
    let ghost mut work: nat = 0;
    let n = v.len();
    let mut x = x;
    let mut k = i;
    let ghost x0 = x;
    let ghost want = v@.insert(i as int, x);
    // `x` is what belongs at `k`: place it and carry what was there.
    while k < n
        invariant
            work == k - i,
            i <= k <= n == old(v)@.len(),
            v@.len() == n,
            want == old(v)@.insert(i as int, x0),
            x == want[k as int],
            forall|j: int| 0 <= j < k ==> #[trigger] v@[j] == want[j],
            forall|j: int| k <= j < n ==> #[trigger] v@[j] == old(v)@[j],
        decreases n - k,
    {
        proof {
            work = work + 1;
        }
        v.set_and_swap(k, &mut x);
        k += 1;
    }
    assert(work == n - i);
    v.push(x);
    assert(v@ =~= want);
}

/// Takes out element `i`, moving what is after it down by one.
pub fn remove<T>(v: &mut Vec<T>, i: usize) -> (r: T)
    requires
        i < old(v)@.len(),
    ensures
        r == old(v)@[i as int],
        final(v)@ == old(v)@.remove(i as int),
{
    let ghost mut work: nat = 0;
    let mut k = v.len() - 1;
    let mut x = v.pop().unwrap();
    // `x` is `old(v)[k]`, which belongs at `k - 1`: place it and carry what was there.
    while k > i
        invariant
            work == old(v)@.len() - 1 - k,
            i <= k < old(v)@.len(),
            v@.len() == old(v)@.len() - 1,
            x == old(v)@[k as int],
            forall|j: int| 0 <= j < k ==> #[trigger] v@[j] == old(v)@[j],
            forall|j: int| k <= j < v@.len() ==> #[trigger] v@[j] == old(v)@[j + 1],
        decreases k,
    {
        proof {
            work = work + 1;
        }
        k -= 1;
        v.set_and_swap(k, &mut x);
    }
    assert(work == old(v)@.len() - 1 - i);
    assert(v@ =~= old(v)@.remove(i as int));
    x
}

/// Moves the elements of `v` to the end of `out`; `v` keeps its allocation.
pub fn append<T>(out: &mut Vec<T>, v: &mut Vec<T>)
    ensures
        final(out)@ == old(out)@ + old(v)@,
        final(v)@ == Seq::<T>::empty(),
{
    let ghost mut work: nat = 0;
    let n = v.len();
    let mut tmp: Vec<T> = Vec::with_capacity(n);
    while v.len() > 0
        invariant
            work == tmp@.len(),
            v@.len() + tmp@.len() == n == old(v)@.len(),
            forall|j: int| 0 <= j < v@.len() ==> #[trigger] v@[j] == old(v)@[j],
            forall|j: int| 0 <= j < tmp@.len() ==> #[trigger] tmp@[j] == old(v)@[n - 1 - j],
        decreases v@.len(),
    {
        proof {
            work = work + 1;
        }
        tmp.push(v.pop().unwrap());
    }
    assert(v@ =~= Seq::<T>::empty());
    while tmp.len() > 0
        invariant
            work == 2 * n - tmp@.len(),
            tmp@.len() <= n == old(v)@.len(),
            forall|j: int| 0 <= j < tmp@.len() ==> #[trigger] tmp@[j] == old(v)@[n - 1 - j],
            out@ =~= old(out)@ + old(v)@.take(n - tmp@.len()),
        decreases tmp@.len(),
    {
        proof {
            work = work + 1;
        }
        out.push(tmp.pop().unwrap());
    }
    assert(work == 2 * n);
    assert(old(v)@.take(n as int) =~= old(v)@);
}

/// Whether the octets are the same. Reads all of them, whatever they are.
pub fn same8(a: &[u8; 8], b: &[u8; 8]) -> (r: bool)
    ensures
        r == (a@ == b@),
        r == (*a == *b),
{
    let ghost mut work: nat = 0;
    let mut d: u8 = 0;
    let mut i: usize = 0;
    while i < 8
        invariant
            work == i,
            i <= 8,
            d == 0 <==> forall|j: int| 0 <= j < i ==> #[trigger] a@[j] == b@[j],
        decreases 8 - i,
    {
        proof {
            work = work + 1;
        }
        let x = a[i];
        let y = b[i];
        assert((d | (x ^ y)) == 0 <==> d == 0 && x == y) by (bit_vector);
        d = d | (x ^ y);
        i += 1;
    }
    assert(work == 8);
    assert(d == 0 ==> a@ =~= b@);
    assert(a@ == b@ ==> *a =~= *b);
    d == 0
}

} // verus!

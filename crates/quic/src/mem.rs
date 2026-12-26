//! T7 (design §6.6): the byte measures the components' `heap_bytes` are built from, and the sizes they use. Each size
//! is checked against rustc's layout at compile time (the `const` asserts at the end), so a size here is never a copied
//! number. What the allocator really takes for these lengths and nodes is premise (vi).
use vstd::prelude::*;
use byteq::capvec::CapVec;

verus! {

/// A CRYPTO store's tree node (`avl::Node<CapVec<u8>>`), its chunk's buffer not included.
pub const CHUNK_NODE_BYTES: usize = 64;

/// A slot of a `SmallQ<u64>`: the ring is made whole, so it takes its capacity in slots, however few it holds.
pub const U64_SLOT_BYTES: usize = 16;

/// `f` summed over `s`: a component's bytes over its elements (a vector's or a tree's).
pub open spec fn sum_of<T>(s: Seq<T>, f: spec_fn(T) -> nat) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        sum_of(s.drop_last(), f) + f(s.last())
    }
}

/// Each element's at most `m`, so the sum's at most `len · m`.
pub proof fn lemma_sum_of_le<T>(s: Seq<T>, f: spec_fn(T) -> nat, m: nat)
    requires
        forall|i: int| 0 <= i < s.len() ==> f(#[trigger] s[i]) <= m,
    ensures
        sum_of(s, f) <= s.len() * m,
    decreases s.len(),
{
    if s.len() > 0 {
        let d = s.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies f(#[trigger] d[i]) <= m by {
            assert(d[i] == s[i]);
        }
        lemma_sum_of_le(d, f, m);
        assert(f(s[s.len() - 1]) <= m);
        assert(d.len() * m + m == s.len() * m) by (nonlinear_arith)
            requires
                d.len() + 1 == s.len(),
        ;
    }
}

/// A range set's tree node (`avl::Node<u64>`: a range's start key and end value).
pub const U64_NODE_BYTES: usize = 40;

/// The bytes of a sequence of chunks: each one's tree node and its buffer's capacity.
pub open spec fn chunk_bytes(s: Seq<(u64, CapVec<u8>)>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        chunk_bytes(s.drop_last()) + CHUNK_NODE_BYTES as nat + s.last().1.cap()
    }
}

pub proof fn lemma_chunk_bytes_cat(a: Seq<(u64, CapVec<u8>)>, b: Seq<(u64, CapVec<u8>)>)
    ensures
        chunk_bytes(a + b) == chunk_bytes(a) + chunk_bytes(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        lemma_chunk_bytes_cat(a, b.drop_last());
    }
}

/// A suffix holds no more than the whole.
pub proof fn lemma_chunk_bytes_skip(s: Seq<(u64, CapVec<u8>)>, n: int)
    requires
        0 <= n <= s.len(),
    ensures
        chunk_bytes(s.skip(n)) <= chunk_bytes(s),
{
    assert(s =~= s.take(n) + s.skip(n));
    lemma_chunk_bytes_cat(s.take(n), s.skip(n));
}

/// A copy of `s` in a buffer made at its length, so that its length is what it takes; `slice_to_vec` promises at least that.
pub fn exact_copy(s: &[u8]) -> (r: Vec<u8>)
    ensures
        r@ == s@,
{
    let mut r = vec![0u8; s.len()];
    r.as_mut_slice().copy_from_slice(s);
    r
}

/// `exact_copy`, whose bytes were reported (`byteq::room::copy_in`).
pub fn exact_copy_in(s: &[u8], Tracked(rm): Tracked<byteq::budget::Room>) -> (r: Vec<u8>)
    requires
        s@.len() <= rm.bytes(),
    ensures
        r@ == s@,
{
    exact_copy(s)
}

} // verus!

const _: () = assert!(core::mem::size_of::<byteq::avl::Node<CapVec<u8>>>() <= CHUNK_NODE_BYTES);
const _: () = assert!(core::mem::size_of::<byteq::avl::Node<u64>>() <= U64_NODE_BYTES);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<u64>>() <= U64_SLOT_BYTES);

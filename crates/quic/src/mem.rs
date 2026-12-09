//! T7 (design §6.6): the byte measures the components' `heap_bytes` are built from, and the sizes they use. Each size
//! is checked against rustc's layout at compile time (the `const` asserts at the end), so a size here is never a copied
//! number. What the allocator really takes for these lengths and nodes is premise (vi).
use vstd::prelude::*;
use byteq::capvec::CapVec;

verus! {

/// A CRYPTO store's tree node (`avl::Node<CapVec<u8>>`), its chunk's buffer not included.
pub const CHUNK_NODE_BYTES: usize = 64;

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

} // verus!

const _: () = assert!(core::mem::size_of::<byteq::avl::Node<CapVec<u8>>>() <= CHUNK_NODE_BYTES);
const _: () = assert!(core::mem::size_of::<byteq::avl::Node<u64>>() <= U64_NODE_BYTES);

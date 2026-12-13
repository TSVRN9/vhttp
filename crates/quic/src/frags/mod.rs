//! A sparse byte store: chunks of at most `CAP` bytes in a verified AVL keyed by start, sorted and disjoint but
//! possibly adjacent, so its memory follows the bytes held, not the span of offsets they cover. A chunk starting where
//! the previous one ends (a follower) holds at least `K` bytes, so `K · (chunks − runs) <= held`. CRYPTO's
//! out-of-order data (RFC 9000 §7.5) lives here.
mod runs;
mod lemmas;
mod after;
mod insert;
mod take;
pub use runs::*;
pub use lemmas::*;
pub use after::*;
pub use insert::*;
pub use take::*;
use crate::avl::*;
use byteq::budget::{tick, Budget};
use byteq::capvec::CapVec;
use vstd::prelude::*;
// Used only in ghost code, which a plain `cargo build` erases.
#[allow(unused_imports)]
use vstd::arithmetic::power2::*;
// Used only in ghost code, which a plain `cargo build` erases.
#[allow(unused_imports)]
use wire::varint::*;

verus! {

broadcast use vstd::set_lib::range_set_properties;

/// The sparse store, as chunks.
pub struct Frags {
    t: Tree<CapVec<u8>>,
    held: u64,
    count: usize,
    hi: u64,
}

impl Frags {
    spec fn fs(&self) -> Seq<(nat, Seq<u8>)> {
        mp(seq(self.t))
    }

    /// The bytes held, by position.
    pub closed spec fn view(&self) -> Map<nat, u8> {
        vw(self.fs())
    }

    pub closed spec fn held_spec(&self) -> u64 {
        self.held
    }

    pub closed spec fn count_spec(&self) -> usize {
        self.count
    }

    /// The end of the last chunk, 0 with none.
    pub closed spec fn hi_spec(&self) -> nat {
        hi_of(self.fs())
    }

    /// A wf AVL of chunks (`ok`); `held` is the number of bytes they hold, which is their total length; `count`
    /// is the number of maximal runs of positions held; `hi` is the end of the last chunk.
    pub closed spec fn wf(&self) -> bool {
        &&& crate::avl::wf(self.t)
        &&& cwf(seq(self.t))
        &&& ok(self.fs())
        &&& self.held == sum_len(self.fs())
        &&& self.held == self.view().dom().len()
        &&& self.count == runs(self.view().dom())
        &&& self.hi == hi_of(self.fs())
    }

    /// `|M|` for a frame: the chunks starting in `[max(lo, off), off + d.len()]`.
    spec fn m_len(&self, lo: u64, off: u64, d: Seq<u8>) -> nat {
        nm(self.fs(), if lo >= off { lo as nat } else { off as nat }, (off + d.len()) as nat)
    }

    /// Every chunk but a run's first is a follower of at least `K` bytes.
    proof fn lemma_followers(&self)
        requires
            self.wf(),
        ensures
            K * (self.fs().len() - self.count) <= self.held,
    {
        lemma_k(self.fs());
    }

    /// Spec "The bound": at most 16384 bytes held in at most 4096 runs (CryptoStream's caps) give at most
    /// `4096 + 128` chunks and height at most 25.
    proof fn lemma_caps_height(&self)
        requires
            self.wf(),
            self.held <= 16384,
            self.count <= 4096,
        ensures
            seq(self.t).len() <= 4096 + 128,
            ht(self.t) <= 25,
    {
        self.lemma_followers();
        self.lemma_size();
        lemma_height(self.t);
        lemma2_to64();
        let e = ht(self.t) / 2;
        if e > 13 {
            lemma_pow2_strictly_increases(13, e);
        }
    }

    /// The invariant, in terms of the accessors.
    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            self.held_spec() <= VARINT_MAX,
            self.hi_spec() <= VARINT_MAX,
            forall|k: nat| #[trigger] self.view().contains_key(k) ==> k < self.hi_spec(),
            self.count_spec() > 0 ==> self.hi_spec() > 0 && self.view().contains_key(
                (self.hi_spec() - 1) as nat,
            ),
            self.count_spec() == 0 ==> self.view().dom() =~= Set::<nat>::empty(),
            self.count_spec() <= VARINT_MAX,
            self.held_spec() == self.view().dom().len(),
            self.count_spec() == runs(self.view().dom()),
    {
        let f = self.fs();
        assert(self.view().dom() =~= pos(f));
        lemma_runs_le_len(pos(f));
        vstd::set_lib::lemma_len_subset(pos(f), Set::range(0, VARINT_MAX as nat));
        lemma_some(f);
        if f.len() > 0 {
            lemma_pos_last(f);
            assert(f.last() == f[f.len() - 1]);
        } else {
            lemma_pos_empty(f);
        }
    }

    /// The chunk count is at most `held`, so it fits the AVL's `seq(t).len() < 2^63`.
    proof fn lemma_size(&self)
        requires
            self.wf(),
        ensures
            seq(self.t).len() == self.fs().len(),
            self.fs().len() <= self.held <= VARINT_MAX,
            self.fs().len() < pow2(63),
    {
        let f = self.fs();
        lemma_some(f);
        self.lemma_wf();
        vstd::arithmetic::power2::lemma2_to64_rest();
    }

    /// `|M| <= d + 1`: the chunks of `M` start at distinct positions of `[s, e]`.
    proof fn lemma_m_le(&self, lo: u64, off: u64, d: Seq<u8>)
        requires
            self.wf(),
        ensures
            self.m_len(lo, off, d) <= d.len() + 1,
    {
        let s: nat = if lo >= off { lo as nat } else { off as nat };
        lemma_nm_le(self.fs(), s, (off + d.len()) as nat);
    }

    pub fn new() -> (r: Frags)
        ensures
            r.wf(),
            r.view() == Map::<nat, u8>::empty(),
            r.held_spec() == 0,
            r.count_spec() == 0,
    {
        let r = Frags { t: None, held: 0, count: 0, hi: 0 };
        proof {
            assert(r.fs() =~= Seq::<(nat, Seq<u8>)>::empty());
            lemma_pos_empty(r.fs());
            assert(r.view() =~= Map::<nat, u8>::empty());
        }
        r
    }

    pub fn held(&self) -> (r: u64)
        ensures
            r == self.held_spec(),
    {
        self.held
    }

    pub fn count(&self) -> (r: usize)
        ensures
            r == self.count_spec(),
    {
        self.count
    }

    /// The end of the last chunk, 0 with none.
    pub fn hi(&self) -> (r: u64)
        requires
            self.wf(),
        ensures
            r == self.hi_spec(),
    {
        self.hi
    }
}

impl Frags {
    /// The chunks whose start lies in `[lo, hi)`.
    pub closed spec fn chunks_in(&self, lo: nat, hi: nat) -> nat {
        nch(self.fs(), lo, hi)
    }

    /// The chunks of the store (its tree's nodes).
    pub closed spec fn nodes(&self) -> nat {
        seq(self.t).len()
    }

    /// The height of the store's tree.
    pub closed spec fn tree_ht(&self) -> nat {
        ht(self.t)
    }

    /// The tree's height bounds, for composing `run_end_w`'s cost: at most 126, and logarithmic in the chunks.
    pub proof fn lemma_tree_ht(&self)
        requires
            self.wf(),
        ensures
            self.tree_ht() <= 126,
            self.nodes() + 1 >= pow2(self.tree_ht() / 2),
    {
        lemma_ht_le(self.t);
        lemma_height(self.t);
    }

    /// Every chunk holds a byte: at most `held` nodes, none when nothing is held.
    pub proof fn lemma_nodes_le_held(&self)
        requires
            self.wf(),
        ensures
            self.nodes() <= self.held_spec(),
            self.held_spec() == 0 <==> self.nodes() == 0,
    {
        self.lemma_size();
        if self.fs().len() == 0 {
            assert(self.fs() =~= Seq::<(nat, Seq<u8>)>::empty());
        }
    }

    /// With `[lo, hi)` held, at most `2 + (hi − lo)/K` chunks start there (the follower rule).
    pub proof fn lemma_chunks_in_held(&self, lo: nat, hi: nat)
        requires
            lo <= hi,
            self.wf(),
            forall|k: nat| lo <= k < hi ==> #[trigger] self.view().contains_key(k),
        ensures
            self.chunks_in(lo, hi) <= 2 + ((hi - lo) as nat) / (K as nat),
    {
        assert(self.view().dom() =~= pos(self.fs()));
        assert forall|k: nat| lo <= k < hi implies #[trigger] pos(self.fs()).contains(k) by {
            assert(self.view().contains_key(k));
        }
        lemma_nch_held(self.fs(), lo, hi);
    }
}

impl Frags {
    /// T7: the store's bytes, each chunk's node and buffer.
    pub closed spec fn heap_bytes(&self) -> nat {
        crate::mem::chunk_bytes(seq(self.t))
    }

    /// The chunks are exact (`cwf`), so the store's bytes are a node per chunk and the bytes held; a follower holds at
    /// least `K` (`lemma_followers`), so at most `held / K` chunks beyond one per run.
    pub proof fn lemma_heap(&self)
        requires
            self.wf(),
        ensures
            self.heap_bytes() == (crate::mem::CHUNK_NODE_BYTES as nat) * self.nodes() + self.held_spec() as nat,
            self.nodes() <= self.count_spec() as nat + (self.held_spec() as nat) / (K as nat),
    {
        lemma_chunk_bytes_exact(seq(self.t));
        self.lemma_followers();
        self.lemma_size();
        let n = self.nodes() as int;
        let c = self.count_spec() as int;
        let h = self.held_spec() as int;
        if n > c {
            vstd::arithmetic::div_mod::lemma_div_is_ordered((K as int) * (n - c), h, K as int);
            vstd::arithmetic::div_mod::lemma_div_multiples_vanish(n - c, K as int);
        }
    }
}

/// Exact chunks: a node each and their lengths.
proof fn lemma_chunk_bytes_exact(s: Seq<(u64, CapVec<u8>)>)
    requires
        cwf(s),
    ensures
        crate::mem::chunk_bytes(s) == (crate::mem::CHUNK_NODE_BYTES as nat) * s.len() + sum_len(mp(s)),
    decreases s.len(),
{
    if s.len() > 0 {
        let d = s.drop_last();
        assert(cwf(d)) by {
            assert forall|j: int| 0 <= j < d.len() implies (#[trigger] d[j]).1.wf() && d[j].1.cap() == d[j].1@.len() by {
                assert(d[j] == s[j]);
            }
        }
        lemma_chunk_bytes_exact(d);
        assert(mp(s).drop_last() =~= mp(d));
        assert(s.last() == s[s.len() - 1]);
        vstd::arithmetic::mul::lemma_mul_is_distributive_add(crate::mem::CHUNK_NODE_BYTES as int, d.len() as int, 1);
    }
}

} // verus!


#[cfg(feature = "test-support")]
impl Frags {
    /// Test support: the bytes allocated for the chunks: per node, the node itself and its piece's capacity (the inner
    /// `Vec`'s). Verus models `Vec` length, not capacity (TRUSTED.md).
    #[doc(hidden)]
    pub fn capacity(&self) -> usize {
        fn go(t: &Tree<CapVec<u8>>) -> usize {
            match t {
                None => 0,
                Some(b) => std::mem::size_of::<Node<CapVec<u8>>>() + b.val.capacity() + go(&b.left) + go(&b.right),
            }
        }
        go(&self.t)
    }

    /// Test support: each chunk's start and length, in order.
    #[doc(hidden)]
    pub fn chunk_lens(&self) -> Vec<(u64, usize)> {
        fn go(t: &Tree<CapVec<u8>>, out: &mut Vec<(u64, usize)>) {
            if let Some(b) = t {
                go(&b.left, out);
                out.push((b.key, b.val.len()));
                go(&b.right, out);
            }
        }
        let mut out = Vec::new();
        go(&self.t, &mut out);
        out
    }
}


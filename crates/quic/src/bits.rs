//! A ring page's 256 position flags in four words, inline (CMEM-R3: 32 bytes in place of a 256-byte flag buffer of its
//! own, T7).
use vstd::prelude::*;

verus! {

/// Bit `k` of `w`.
pub open spec fn bit(w: u64, k: u64) -> bool {
    (w >> k) & 1u64 == 1u64
}

proof fn lemma_bit_zero(k: u64)
    by (bit_vector)
    requires
        k < 64,
    ensures
        (0u64 >> k) & 1u64 != 1u64,
{
}

proof fn lemma_bit_set(w: u64, r: u64, k: u64)
    by (bit_vector)
    requires
        r < 64,
        k < 64,
    ensures
        ((w | (1u64 << r)) >> k) & 1u64 == 1u64 <==> (k == r || (w >> k) & 1u64 == 1u64),
{
}

proof fn lemma_bit_clear(w: u64, r: u64, k: u64)
    by (bit_vector)
    requires
        r < 64,
        k < 64,
    ensures
        ((w & !(1u64 << r)) >> k) & 1u64 == 1u64 <==> (k != r && (w >> k) & 1u64 == 1u64),
{
}

/// 256 flags.
pub struct Bits256 {
    w: [u64; 4],
}

impl View for Bits256 {
    type V = Seq<bool>;

    closed spec fn view(&self) -> Seq<bool> {
        Seq::new(256, |i: int| bit(self.w@[i / 64], (i % 64) as u64))
    }
}

impl Bits256 {
    /// Every flag clear.
    pub fn new() -> (r: Bits256)
        ensures
            r@ == Seq::new(256, |_x: int| false),
    {
        let w = [0u64; 4];
        let r = Bits256 { w };
        proof {
            assert(w@[0] == 0 && w@[1] == 0 && w@[2] == 0 && w@[3] == 0) by {
                vstd::array::axiom_spec_array_fill_for_copy_type::<u64, 4>(0u64);
            }
            assert forall|i: int| 0 <= i < 256 implies !#[trigger] bit(r.w@[i / 64], (i % 64) as u64) by {
                let j = i / 64;
                assert(j == 0 || j == 1 || j == 2 || j == 3);
                lemma_bit_zero((i % 64) as u64);
            }
            assert(r@ =~= Seq::new(256, |_x: int| false));
        }
        r
    }

    pub proof fn lemma_len(&self)
        ensures
            self@.len() == 256,
    {
    }

    pub fn get(&self, i: usize) -> (r: bool)
        requires
            i < 256,
        ensures
            r == self@[i as int],
    {
        (self.w[i / 64] >> ((i % 64) as u64)) & 1 == 1
    }

    /// Flag `i` becomes `b`, the others stay.
    pub fn set(&mut self, i: usize, b: bool)
        requires
            i < 256,
        ensures
            final(self)@ == old(self)@.update(i as int, b),
    {
        let q = i / 64;
        let r = (i % 64) as u64;
        let w = self.w[q];
        let ghost o = *self;
        if b {
            self.w[q] = w | (1u64 << r);
        } else {
            self.w[q] = w & !(1u64 << r);
        }
        proof {
            assert forall|j: int| 0 <= j < 256 implies #[trigger] self@[j] == o@.update(i as int, b)[j] by {
                if j / 64 == q as int {
                    if b {
                        lemma_bit_set(w, r, (j % 64) as u64);
                    } else {
                        lemma_bit_clear(w, r, (j % 64) as u64);
                    }
                } else {
                    assert(self.w@[j / 64] == o.w@[j / 64]);
                }
            }
            assert(self@ =~= o@.update(i as int, b));
        }
    }
}

} // verus!

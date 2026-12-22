//! Numbers in pages: 8 bytes, low word first.
use db_disk::crc::*;
use db_disk::page::PAGE;
use vstd::prelude::*;

verus! {

pub open spec fn le64(x: u64) -> Seq<u8> {
    le32((x % 0x1_0000_0000) as u32) + le32((x / 0x1_0000_0000) as u32)
}

pub open spec fn zeros(n: nat) -> Seq<u8> {
    Seq::new(n, |i: int| 0u8)
}

pub proof fn lemma_le64_inj(x: u64, y: u64)
    requires
        le64(x) == le64(y),
    ensures
        x == y,
{
    let (a, b) = (le64(x), le64(y));
    assert(a.subrange(0, 4) =~= le32((x % 0x1_0000_0000) as u32));
    assert(b.subrange(0, 4) =~= le32((y % 0x1_0000_0000) as u32));
    assert(a.subrange(4, 8) =~= le32((x / 0x1_0000_0000) as u32));
    assert(b.subrange(4, 8) =~= le32((y / 0x1_0000_0000) as u32));
    lemma_le32_inj((x % 0x1_0000_0000) as u32, (y % 0x1_0000_0000) as u32);
    lemma_le32_inj((x / 0x1_0000_0000) as u32, (y / 0x1_0000_0000) as u32);
}

pub fn push_le64(d: &mut Vec<u8>, x: u64)
    ensures
        final(d)@ == old(d)@ + le64(x),
{
    push_le32(d, (x % 0x1_0000_0000) as u32);
    push_le32(d, (x / 0x1_0000_0000) as u32);
    assert(d@ =~= old(d)@ + le64(x));
}

/// The number in any 8 bytes.
pub fn get_le64(d: &Vec<u8>, i: usize) -> (r: u64)
    requires
        i + 8 <= d@.len(),
    ensures
        le64(r) == d@.subrange(i as int, i + 8),
{
    let n = d.len();
    assert(i + 8 <= n);
    let (lo, hi) = (read_le32(d.as_slice(), i), read_le32(d.as_slice(), i + 4));
    let r = lo as u64 + 0x1_0000_0000 * hi as u64;
    assert(r % 0x1_0000_0000 == lo && r / 0x1_0000_0000 == hi) by (nonlinear_arith)
        requires
            r == lo as int + 0x1_0000_0000 * hi as int,
            0 <= lo < 0x1_0000_0000,
    ;
    assert(le64(r) =~= d@.subrange(i as int, i + 8));
    r
}

pub fn read_le64(d: &Vec<u8>, i: usize, Ghost(x): Ghost<u64>) -> (r: u64)
    requires
        i + 8 <= d@.len(),
        d@.subrange(i as int, i + 8) == le64(x),
    ensures
        r == x,
{
    let r = get_le64(d, i);
    proof {
        lemma_le64_inj(r, x);
    }
    r
}

pub fn fill(d: &mut Vec<u8>)
    requires
        old(d)@.len() <= PAGE,
    ensures
        final(d)@ == old(d)@ + zeros((PAGE - old(d)@.len()) as nat),
{
    let ghost d0 = d@;
    d.resize(PAGE, 0u8);
    proof {
        let z = d0 + zeros((PAGE - d0.len()) as nat);
        assert forall|i: int| 0 <= i < PAGE implies d@[i] == z[i] by {
            if i < d0.len() {
                assert(d@.take(d0.len() as int)[i] == d0[i]);
            } else {
                assert(cloned::<u8>(0u8, d@[i]));
            }
        }
        assert(d@ =~= z);
    }
}

pub fn copy(d: &Vec<u8>) -> (r: Vec<u8>)
    ensures
        r@ == d@,
{
    let mut r: Vec<u8> = Vec::with_capacity(d.len());
    r.extend_from_slice(d.as_slice());
    assert(r@ =~= d@);
    r
}

} // verus!

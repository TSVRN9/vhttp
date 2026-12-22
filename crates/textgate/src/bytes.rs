//! Byte-string comparison and appending.
use vstd::prelude::*;

verus! {

/// `p` occurs in `s` at `i`.
pub open spec fn sub_at(s: Seq<u8>, i: int, p: Seq<u8>) -> bool {
    0 <= i && i + p.len() <= s.len() && s.subrange(i, i + p.len()) == p
}

pub open spec fn begins(s: Seq<u8>, p: Seq<u8>) -> bool { sub_at(s, 0, p) }

pub open spec fn ends_in(s: Seq<u8>, p: Seq<u8>) -> bool { sub_at(s, s.len() - p.len(), p) }

pub fn x_at(s: &[u8], i: usize, p: &[u8]) -> (r: bool)
    ensures r == sub_at(s@, i as int, p@),
{
    if i > s.len() || p.len() > s.len() - i { return false; }
    let _n = s.len();
    let mut q: usize = 0;
    while q < p.len()
        invariant s@.len() == _n, q <= p@.len(), i + p@.len() <= s@.len(), forall|z: int| 0 <= z < q ==> s@[i + z] == p@[z],
        decreases p.len() - q,
    {
        if s[i + q] != p[q] {
            proof { assert(s@.subrange(i as int, i + p@.len())[q as int] != p@[q as int]); }
            return false;
        }
        q += 1;
    }
    proof { assert(s@.subrange(i as int, i + p@.len()) =~= p@); }
    true
}

pub fn x_starts(s: &[u8], p: &[u8]) -> (r: bool)
    ensures r == begins(s@, p@),
{
    x_at(s, 0, p)
}

pub fn x_ends(s: &[u8], p: &[u8]) -> (r: bool)
    ensures r == ends_in(s@, p@),
{
    p.len() <= s.len() && x_at(s, s.len() - p.len(), p)
}

/// `s[lo..hi] == p`.
pub fn x_sub_is(s: &[u8], lo: usize, hi: usize, p: &[u8]) -> (r: bool)
    requires lo <= hi <= s@.len(),
    ensures r == (s@.subrange(lo as int, hi as int) == p@),
{
    if hi - lo != p.len() {
        proof { assert(s@.subrange(lo as int, hi as int).len() != p@.len()); }
        return false;
    }
    x_at(s, lo, p)
}

pub fn x_eq(s: &[u8], p: &[u8]) -> (r: bool)
    ensures r == (s@ == p@),
{
    let r = x_sub_is(s, 0, s.len(), p);
    proof { assert(s@.subrange(0, s@.len() as int) =~= s@); }
    r
}

/// Appends `s[lo..hi]`.
pub fn push_sub(out: &mut Vec<u8>, s: &[u8], lo: usize, hi: usize)
    requires lo <= hi <= s@.len(),
    ensures final(out)@ == old(out)@ + s@.subrange(lo as int, hi as int),
{
    let mut q = lo;
    while q < hi
        invariant lo <= q <= hi <= s@.len(), out@ == old(out)@ + s@.subrange(lo as int, q as int),
        decreases hi - q,
    {
        out.push(s[q]);
        proof { assert(s@.subrange(lo as int, q + 1) =~= s@.subrange(lo as int, q as int).push(s@[q as int])); }
        q += 1;
        proof { assert(out@ =~= old(out)@ + s@.subrange(lo as int, q as int)); }
    }
    proof { assert(out@ =~= old(out)@ + s@.subrange(lo as int, hi as int)); }
}

pub fn push_all(out: &mut Vec<u8>, p: &[u8])
    ensures final(out)@ == old(out)@ + p@,
{
    push_sub(out, p, 0, p.len());
    proof { assert(p@.subrange(0, p@.len() as int) =~= p@); }
}

/// Appends `n` in decimal (messages only).
pub fn push_num(out: &mut Vec<u8>, n: usize)
    ensures old(out)@.is_prefix_of(final(out)@),
    decreases n,
{
    if n >= 10 { push_num(out, n / 10); }
    out.push(48u8 + (n % 10) as u8);
}

} // verus!

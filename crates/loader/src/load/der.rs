//! DER reading (ITU-T X.690 §8, §10), the core the PKCS#8, X.509 and primality-certificate parsers share: one element
//! (`spec_tlv`), a nonnegative INTEGER's magnitude (`spec_uint`) and byte-range equality. Every fn is total and reads
//! each octet it is given at most once (O(d)).
use byteq::budget::{tick, Budget};
use vstd::prelude::*;

verus! {

/// One DER element at `b[i..]`: its tag and its content `b[s..e]`, or `None`.
/// - X.690 §8.1.2.4: a tag number of 31 or more takes more identifier octets; X.509 and PKCS#8 use none, so the
///   low-tag-number form (`t & 0x1f != 0x1f`) is the only one read.
/// - X.690 §10.1: the definite form, in the fewest octets: a length under 128 in one octet (§8.1.3.4), else `0x80 | n`
///   then n octets with no leading zero (§8.1.3.5). Three length octets (16 MiB) bound every input this loader takes.
pub open spec fn spec_tlv(b: Seq<u8>, i: int) -> Option<(u8, int, int)> {
    if i < 0 || i + 2 > b.len() {
        None
    } else {
        let t = b[i];
        let l = b[i + 1];
        let hdr: Option<(int, int)> = if l < 0x80 {
            Some((i + 2, l as int))
        } else if l == 0x81 && i + 3 <= b.len() && b[i + 2] >= 0x80 {
            Some((i + 3, b[i + 2] as int))
        } else if l == 0x82 && i + 4 <= b.len() && b[i + 2] != 0 {
            Some((i + 4, b[i + 2] as int * 256 + b[i + 3] as int))
        } else if l == 0x83 && i + 5 <= b.len() && b[i + 2] != 0 {
            Some((i + 5, b[i + 2] as int * 65536 + b[i + 3] as int * 256 + b[i + 4] as int))
        } else {
            None
        };
        if t & 0x1f == 0x1f {
            None
        } else {
            match hdr {
                None => None,
                Some((s, n)) => if s + n <= b.len() {
                    Some((t, s, s + n))
                } else {
                    None
                },
            }
        }
    }
}

/// `spec_tlv` with the tag required to be `tag`: the content range.
pub open spec fn spec_expect(b: Seq<u8>, i: int, tag: u8) -> Option<(int, int)> {
    match spec_tlv(b, i) {
        Some((t, s, e)) => if t == tag {
            Some((s, e))
        } else {
            None
        },
        None => None,
    }
}

/// The magnitude of the nonnegative INTEGER whose content is `b[s..e]`, as the range `b[m..e]` with no leading zero
/// octet (zero is the empty range), or `None`. X.690 §8.3.2: the content is at least one octet, and its first nine
/// bits are not all equal (a minimal two's complement); a first octet of 0x80 or more is negative.
pub open spec fn spec_uint(b: Seq<u8>, s: int, e: int) -> Option<int> {
    if s >= e || b[s] >= 0x80 {
        None
    } else if b[s] == 0 {
        if e - s == 1 {
            Some(e)
        } else if b[s + 1] < 0x80 {
            None
        } else {
            Some(s + 1)
        }
    } else {
        Some(s)
    }
}

/// One element at `b[i..]` (`spec_tlv`).
pub fn tlv(b: &[u8], i: usize) -> (r: Option<(u8, usize, usize)>)
    ensures
        match r {
            None => spec_tlv(b@, i as int) is None,
            Some((t, s, e)) => spec_tlv(b@, i as int) == Some((t, s as int, e as int)),
        },
{
    let len = b.len();
    if i >= len || len - i < 2 {
        return None;
    }
    let t = b[i];
    let l = b[i + 1];
    if t & 0x1f == 0x1f {
        return None;
    }
    let (s, n): (usize, usize) = if l < 0x80 {
        (i + 2, l as usize)
    } else if l == 0x81 && len - i >= 3 && b[i + 2] >= 0x80 {
        (i + 3, b[i + 2] as usize)
    } else if l == 0x82 && len - i >= 4 && b[i + 2] != 0 {
        (i + 4, b[i + 2] as usize * 256 + b[i + 3] as usize)
    } else if l == 0x83 && len - i >= 5 && b[i + 2] != 0 {
        (i + 5, b[i + 2] as usize * 65536 + b[i + 3] as usize * 256 + b[i + 4] as usize)
    } else {
        return None;
    };
    if n > len - s {
        return None;
    }
    Some((t, s, s + n))
}

/// One element of tag `tag` at `b[i..]` (`spec_expect`).
pub fn expect(b: &[u8], i: usize, tag: u8) -> (r: Option<(usize, usize)>)
    ensures
        match r {
            None => spec_expect(b@, i as int, tag) is None,
            Some((s, e)) => spec_expect(b@, i as int, tag) == Some((s as int, e as int)),
        },
{
    match tlv(b, i) {
        Some((t, s, e)) => if t == tag {
            Some((s, e))
        } else {
            None
        },
        None => None,
    }
}

/// The magnitude's start of the INTEGER content `b[s..e]` (`spec_uint`).
pub fn uint(b: &[u8], s: usize, e: usize) -> (r: Option<usize>)
    requires
        s <= e <= b@.len(),
    ensures
        match r {
            None => spec_uint(b@, s as int, e as int) is None,
            Some(m) => spec_uint(b@, s as int, e as int) == Some(m as int),
        },
{
    if s >= e || b[s] >= 0x80 {
        None
    } else if b[s] == 0 {
        if e - s == 1 {
            Some(e)
        } else if b[s + 1] < 0x80 {
            None
        } else {
            Some(s + 1)
        }
    } else {
        Some(s)
    }
}

/// `b[s..e]` is the octet string `c`, at one unit per octet compared (none when the lengths differ).
pub fn bytes_eq(b: &[u8], s: usize, e: usize, c: &[u8], Tracked(bu): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(bu).n() >= c@.len() || old(bu).n() >= e - s,
        s <= e <= b@.len(),
    ensures
        r == (b@.subrange(s as int, e as int) == c@),
        0 <= old(bu).n() - final(bu).n() <= c@.len(),
        old(bu).n() - final(bu).n() <= e - s,
        r ==> old(bu).n() - final(bu).n() == c@.len(),
{
    let ghost b0 = bu.n();
    if e - s != c.len() {
        proof {
            assert(b@.subrange(s as int, e as int).len() != c@.len());
        }
        return false;
    }
    let mut k: usize = 0;
    while k < c.len()
        invariant
            k <= c@.len(),
            e - s == c@.len(),
            s <= e <= b@.len(),
            forall|j: int| 0 <= j < k ==> b@[s + j] == c@[j],
            b0 == old(bu).n(),
            b0 >= c@.len(),
            bu.n() == b0 - k,
        decreases c@.len() - k,
    {
        tick(Tracked(bu), 1);
        if b[s + k] != c[k] {
            proof {
                assert(b@.subrange(s as int, e as int)[k as int] != c@[k as int]);
            }
            return false;
        }
        k += 1;
    }
    proof {
        assert(b@.subrange(s as int, e as int) =~= c@);
    }
    true
}

} // verus!

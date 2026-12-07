//! RFC 4648 §4 base64, strict: the standard alphabet; a length that is a multiple of 4 (§4: the data is padded to a
//! multiple of four characters); `=` only at the end of the last group, one or two of them (§3.2); the pad bits of the
//! last group zero (§3.5, the canonical form). The empty input decodes to the empty string. Total and O(d).
use vstd::prelude::*;

verus! {

/// The 6-bit value of the alphabet character `c` (RFC 4648 Table 1), or `None`.
pub open spec fn spec_val(c: u8) -> Option<int> {
    if 65 <= c <= 90 {
        Some(c as int - 65)
    } else if 97 <= c <= 122 {
        Some(c as int - 71)
    } else if 48 <= c <= 57 {
        Some(c as int + 4)
    } else if c == 43 {
        Some(62)
    } else if c == 47 {
        Some(63)
    } else {
        None
    }
}

/// The three octets of a group of four alphabet characters (§4: 6+6+6+6 bits are 8+8+8).
pub open spec fn spec_full(v0: int, v1: int, v2: int, v3: int) -> Seq<u8> {
    seq![(v0 * 4 + v1 / 16) as u8, (v1 % 16 * 16 + v2 / 4) as u8, (v2 % 4 * 64 + v3) as u8]
}

/// The octets of the last group `c0 c1 c2 c3` (§4: `xx==` gives one octet, `xxx=` two, `xxxx` three; §3.5: the bits
/// the final quantum does not use are zero).
pub open spec fn spec_last(c0: u8, c1: u8, c2: u8, c3: u8) -> Option<Seq<u8>> {
    match (spec_val(c0), spec_val(c1), spec_val(c2), spec_val(c3)) {
        (Some(v0), Some(v1), Some(v2), Some(v3)) => Some(spec_full(v0, v1, v2, v3)),
        (Some(v0), Some(v1), Some(v2), None) => if c3 == 61 && v2 % 4 == 0 {
            Some(spec_full(v0, v1, v2, 0).take(2))
        } else {
            None
        },
        (Some(v0), Some(v1), None, None) => if c2 == 61 && c3 == 61 && v1 % 16 == 0 {
            Some(spec_full(v0, v1, 0, 0).take(1))
        } else {
            None
        },
        _ => None,
    }
}

/// The groups of `s` from `i` on (a multiple of 4), after the octets `acc`. A group before the last takes no `=`.
pub open spec fn spec_b64_from(s: Seq<u8>, i: int, acc: Seq<u8>) -> Option<Seq<u8>>
    decreases s.len() - i,
{
    if i < 0 || i + 4 > s.len() {
        if i == s.len() {
            Some(acc)
        } else {
            None
        }
    } else if i + 4 < s.len() {
        match (spec_val(s[i]), spec_val(s[i + 1]), spec_val(s[i + 2]), spec_val(s[i + 3])) {
            (Some(v0), Some(v1), Some(v2), Some(v3)) => spec_b64_from(s, i + 4, acc + spec_full(v0, v1, v2, v3)),
            _ => None,
        }
    } else {
        match spec_last(s[i], s[i + 1], s[i + 2], s[i + 3]) {
            Some(g) => Some(acc + g),
            None => None,
        }
    }
}

/// RFC 4648 §4 decoding of `s`.
pub open spec fn spec_b64(s: Seq<u8>) -> Option<Seq<u8>> {
    if s.len() % 4 != 0 {
        None
    } else {
        spec_b64_from(s, 0, Seq::empty())
    }
}

/// `spec_val`.
pub fn val(c: u8) -> (r: Option<u8>)
    ensures
        match r {
            None => spec_val(c) is None,
            Some(v) => spec_val(c) == Some(v as int) && v < 64,
        },
{
    if 65 <= c && c <= 90 {
        Some(c - 65)
    } else if 97 <= c && c <= 122 {
        Some(c - 71)
    } else if 48 <= c && c <= 57 {
        Some(c + 4)
    } else if c == 43 {
        Some(62)
    } else if c == 47 {
        Some(63)
    } else {
        None
    }
}

/// `spec_full` of the groups' values.
fn full(v0: u8, v1: u8, v2: u8, v3: u8) -> (r: (u8, u8, u8))
    requires
        v0 < 64 && v1 < 64 && v2 < 64 && v3 < 64,
    ensures
        spec_full(v0 as int, v1 as int, v2 as int, v3 as int) == seq![r.0, r.1, r.2],
{
    (v0 * 4 + v1 / 16, v1 % 16 * 16 + v2 / 4, v2 % 4 * 64 + v3)
}

/// `spec_last`: the octets and how many are used.
fn last(c0: u8, c1: u8, c2: u8, c3: u8) -> (r: Option<(u8, u8, u8, usize)>)
    ensures
        match r {
            None => spec_last(c0, c1, c2, c3) is None,
            Some((x, y, z, n)) => 1 <= n <= 3 && spec_last(c0, c1, c2, c3) == Some(seq![x, y, z].take(n as int)),
        },
{
    let (Some(v0), Some(v1)) = (val(c0), val(c1)) else {
        return None;
    };
    if c2 == 61 {
        if c3 != 61 || v1 % 16 != 0 {
            return None;
        }
        let (x, y, z) = full(v0, v1, 0, 0);
        return Some((x, y, z, 1));
    }
    let Some(v2) = val(c2) else {
        return None;
    };
    if c3 == 61 {
        if v2 % 4 != 0 {
            return None;
        }
        let (x, y, z) = full(v0, v1, v2, 0);
        return Some((x, y, z, 2));
    }
    let Some(v3) = val(c3) else {
        return None;
    };
    let (x, y, z) = full(v0, v1, v2, v3);
    Some((x, y, z, 3))
}

/// `spec_b64`.
pub fn b64(s: &[u8]) -> (r: Option<Vec<u8>>)
    ensures
        match r {
            None => spec_b64(s@) is None,
            Some(v) => spec_b64(s@) == Some(v@),
        },
{
    let len = s.len();
    if len % 4 != 0 {
        return None;
    }
    let mut out: Vec<u8> = Vec::with_capacity(len / 4 * 3);
    let mut i: usize = 0;
    while len - i >= 4
        invariant
            len == s@.len(),
            len % 4 == 0,
            i % 4 == 0,
            i <= len,
            out@.len() * 4 == i * 3,
            spec_b64_from(s@, i as int, out@) == spec_b64(s@),
        decreases len - i,
    {
        if len - i > 4 {
            let (Some(v0), Some(v1), Some(v2), Some(v3)) = (val(s[i]), val(s[i + 1]), val(s[i + 2]), val(s[i + 3]))
            else {
                return None;
            };
            let (x, y, z) = full(v0, v1, v2, v3);
            let ghost old_out = out@;
            out.push(x);
            out.push(y);
            out.push(z);
            proof {
                assert(out@ =~= old_out + seq![x, y, z]);
            }
            i += 4;
        } else {
            let Some((x, y, z, n)) = last(s[i], s[i + 1], s[i + 2], s[i + 3]) else {
                return None;
            };
            let ghost old_out = out@;
            out.push(x);
            if n >= 2 {
                out.push(y);
            }
            if n == 3 {
                out.push(z);
            }
            proof {
                assert(out@ =~= old_out + seq![x, y, z].take(n as int));
            }
            return Some(out);
        }
    }
    Some(out)
}

} // verus!

//! The listen address: `A.B.C.D:PORT` (each octet decimal 0..=255 without a leading zero, like Rust's
//! `Ipv4Addr::from_str`) or `[V6]:PORT` with V6 in RFC 4291 §2.2 text forms 1 to 3 (eight groups of one to four hex
//! digits, or `::` once for one or more zero groups, the last two groups also as `A.B.C.D`; no zone id). PORT is one to five decimal digits,
//! at most 65535. The result is `Addr`: b[0] the family (4 or 6), b[1..17] the IPv6 address (IPv4 as
//! the v4-mapped `::ffff:a.b.c.d`), b[17..19] the port big-endian. Total, O(d): every octet is read a bounded number
//! of times, each iteration ticks the budget (`load::names` parses a request's authority with the same fns).
use crate::Addr;
use byteq::budget::{tick, Budget};
use vstd::prelude::*;

verus! {

pub open spec fn is_digit(c: u8) -> bool {
    48 <= c <= 57
}

pub open spec fn is_hex(c: u8) -> bool {
    is_digit(c) || 97 <= c <= 102 || 65 <= c <= 70
}

pub open spec fn hex_val(c: u8) -> int {
    if is_digit(c) {
        c as int - 48
    } else if 97 <= c {
        c as int - 87
    } else {
        c as int - 55
    }
}

/// The decimal value of `s[a..e)`.
pub open spec fn spec_dec(s: Seq<u8>, a: int, e: int) -> int
    decreases e - a,
{
    if e <= a {
        0
    } else {
        spec_dec(s, a, e - 1) * 10 + (s[e - 1] as int - 48)
    }
}

/// The hexadecimal value of `s[a..e)`.
pub open spec fn spec_hex(s: Seq<u8>, a: int, e: int) -> int
    decreases e - a,
{
    if e <= a {
        0
    } else {
        spec_hex(s, a, e - 1) * 16 + hex_val(s[e - 1])
    }
}

/// `s[a..e)` is `lo..=hi` decimal digits (and nothing else), within `s`.
pub open spec fn digits(s: Seq<u8>, a: int, e: int, lo: int, hi: int) -> bool {
    0 <= a && e <= s.len() && lo <= e - a <= hi && forall|k: int| a <= k < e ==> is_digit(#[trigger] s[k])
}

/// A decimal octet of an IPv4 address: one to three digits, no leading zero except `0` itself, at most 255.
pub open spec fn spec_oct(s: Seq<u8>, a: int, e: int) -> Option<int> {
    if digits(s, a, e, 1, 3) && (e - a == 1 || s[a] != 48) && spec_dec(s, a, e) <= 255 {
        Some(spec_dec(s, a, e))
    } else {
        None
    }
}

/// A port: one to five digits, at most 65535.
pub open spec fn spec_port(s: Seq<u8>, a: int, e: int) -> Option<int> {
    if digits(s, a, e, 1, 5) && spec_dec(s, a, e) <= 65535 {
        Some(spec_dec(s, a, e))
    } else {
        None
    }
}

/// RFC 4291 §2.2: a group of one to four hex digits.
pub open spec fn spec_group(s: Seq<u8>, a: int, e: int) -> Option<int> {
    if 0 <= a && e <= s.len() && 1 <= e - a <= 4 && forall|k: int| a <= k < e ==> is_hex(#[trigger] s[k]) {
        Some(spec_hex(s, a, e))
    } else {
        None
    }
}

/// The first index in `[i, e)` holding `c`.
pub open spec fn spec_find_octet(s: Seq<u8>, i: int, e: int, c: u8) -> Option<int>
    decreases e - i,
{
    if i < 0 || i >= e || e > s.len() {
        None
    } else if s[i] == c {
        Some(i)
    } else {
        spec_find_octet(s, i + 1, e, c)
    }
}

/// The first `::` in `[i, e)`.
pub open spec fn spec_dc(s: Seq<u8>, i: int, e: int) -> Option<int>
    decreases e - i,
{
    if i < 0 || i + 1 >= e || e > s.len() {
        None
    } else if s[i] == 58 && s[i + 1] == 58 {
        Some(i)
    } else {
        spec_dc(s, i + 1, e)
    }
}

/// The IPv4 address `s[a..e)`: four decimal octets (RFC 3986 §3.2.2 IPv4address).
pub open spec fn spec_v4(s: Seq<u8>, a: int, e: int) -> Option<Seq<u8>> {
    match spec_find_octet(s, a, e, 46) {
        None => None,
        Some(p1) => match spec_find_octet(s, p1 + 1, e, 46) {
            None => None,
            Some(p2) => match spec_find_octet(s, p2 + 1, e, 46) {
                None => None,
                Some(p3) => match (
                    spec_oct(s, a, p1),
                    spec_oct(s, p1 + 1, p2),
                    spec_oct(s, p2 + 1, p3),
                    spec_oct(s, p3 + 1, e),
                ) {
                    (Some(a), Some(b), Some(c), Some(d)) => Some(seq![a as u8, b as u8, c as u8, d as u8]),
                    _ => None,
                },
            },
        },
    }
}

/// The groups of `s[i..e)` (a `:`-separated list, at most 8 of them) after `acc`. With `tail` the address ends at `e`, and
/// its last two groups may be an IPv4 address (§2.2 form 3).
pub open spec fn spec_groups(s: Seq<u8>, i: int, e: int, tail: bool, acc: Seq<int>) -> Option<Seq<int>>
    decreases e - i,
{
    if i < 0 || i > e || e > s.len() {
        None
    } else {
        let j = match spec_find_octet(s, i, e, 58) {
            Some(j) => j,
            None => e,
        };
        match spec_group(s, i, j) {
            None => if tail && j == e && acc.len() <= 6 {
                match spec_v4(s, i, e) {
                    Some(q) => Some(acc.push(q[0] as int * 256 + q[1]).push(q[2] as int * 256 + q[3])),
                    None => None,
                }
            } else {
                None
            },
            Some(g) => if acc.len() >= 8 || j < i || j > e {
                None
            } else if j == e {
                Some(acc.push(g))
            } else {
                spec_groups(s, j + 1, e, tail, acc.push(g))
            },
        }
    }
}

/// The groups of `s[a..e)`: none for an empty range.
pub open spec fn spec_glist(s: Seq<u8>, a: int, e: int, tail: bool) -> Option<Seq<int>> {
    if a == e {
        Some(Seq::empty())
    } else {
        spec_groups(s, a, e, tail, Seq::empty())
    }
}

/// The groups before `::`, then zero groups, then the groups after it (§2.2 form 2): eight in all.
pub open spec fn spec_merge(l: Seq<int>, r: Seq<int>) -> Seq<int> {
    Seq::new(
        8,
        |k: int|
            if k < l.len() {
                l[k]
            } else if k < 8 - r.len() {
                0
            } else {
                r[k - (8 - r.len())]
            },
    )
}

/// The eight groups of the IPv6 text `s[a..e)` (RFC 4291 §2.2).
pub open spec fn spec_v6(s: Seq<u8>, a: int, e: int) -> Option<Seq<int>> {
    match spec_dc(s, a, e) {
        None => match spec_glist(s, a, e, true) {
            Some(g) => if g.len() == 8 {
                Some(g)
            } else {
                None
            },
            None => None,
        },
        Some(d) => match (spec_glist(s, a, d, false), spec_glist(s, d + 2, e, true)) {
            (Some(l), Some(r)) => if l.len() + r.len() <= 7 {
                Some(spec_merge(l, r))
            } else {
                None
            },
            _ => None,
        },
    }
}

/// The 16 octets of eight groups, big-endian.
pub open spec fn spec_gbytes(g: Seq<int>) -> Seq<u8> {
    Seq::new(16, |k: int| if k % 2 == 0 { (g[k / 2] / 256) as u8 } else { (g[k / 2] % 256) as u8 })
}

/// The address octets (b[0..19)) of `s`.
pub open spec fn spec_addr_bytes(s: Seq<u8>) -> Option<Seq<u8>> {
    let n = s.len() as int;
    if n > 0 && s[0] == 91 {
        match spec_find_octet(s, 1, n, 93) {
            Some(k) => if k + 1 < n && s[k + 1] == 58 {
                match (spec_v6(s, 1, k), spec_port(s, k + 2, n)) {
                    (Some(g), Some(p)) => Some(seq![6u8] + spec_gbytes(g) + seq![(p / 256) as u8, (p % 256) as u8]),
                    _ => None,
                }
            } else {
                None
            },
            None => None,
        }
    } else {
        match spec_find_octet(s, 0, n, 46) {
            Some(p1) => match spec_find_octet(s, p1 + 1, n, 46) {
                Some(p2) => match spec_find_octet(s, p2 + 1, n, 46) {
                    Some(p3) => match spec_find_octet(s, p3 + 1, n, 58) {
                        Some(c) => match (
                            spec_oct(s, 0, p1),
                            spec_oct(s, p1 + 1, p2),
                            spec_oct(s, p2 + 1, p3),
                            spec_oct(s, p3 + 1, c),
                            spec_port(s, c + 1, n),
                        ) {
                            (Some(o1), Some(o2), Some(o3), Some(o4), Some(p)) => Some(
                                seq![4u8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255, o1 as u8, o2 as u8, o3 as u8, o4 as u8,
                                    (p / 256) as u8, (p % 256) as u8],
                            ),
                            _ => None,
                        },
                        None => None,
                    },
                    None => None,
                },
                None => None,
            },
            None => None,
        }
    }
}

/// An `Addr` with octets `q` (19 of them).
pub open spec fn addr_with(q: Seq<u8>) -> Addr {
    Addr { b: arr19(q) }
}

/// The array with octets `q` (when `q` has 19).
pub open spec fn arr19(q: Seq<u8>) -> [u8; 19] {
    choose|a: [u8; 19]| a@ == q
}

/// The listen address `s` names.
pub open spec fn spec_addr(s: Seq<u8>) -> Option<Addr> {
    match spec_addr_bytes(s) {
        Some(q) => Some(addr_with(q)),
        None => None,
    }
}

/// `spec_find_octet` (the exec scan): one unit per octet read.
pub fn find(b: &[u8], i: usize, e: usize, c: u8, Tracked(bu): Tracked<&mut Budget>) -> (r: Option<usize>)
    requires
        e <= b@.len(),
        i <= e ==> old(bu).n() >= e - i,
    ensures
        final(bu).n() <= old(bu).n(),
        match r {
            None => spec_find_octet(b@, i as int, e as int, c) is None && old(bu).n() - final(bu).n() == (if i <= e {
                e - i
            } else {
                0
            }),
            Some(j) => spec_find_octet(b@, i as int, e as int, c) == Some(j as int) && i <= j < e && old(bu).n() - final(bu).n() == j - i + 1,
        },
        final(bu).asked() <= old(bu).asked(),
{
    let mut k = i;
    while k < e
        invariant
            bu.asked() <= old(bu).asked(),
            e <= b@.len(),
            i <= k || i > e,
            i <= k,
            i <= e ==> k <= e,
            i > e ==> k == i,
            bu.n() == old(bu).n() - (k - i),
            i <= e ==> old(bu).n() >= e - i,
            spec_find_octet(b@, i as int, e as int, c) == spec_find_octet(b@, k as int, e as int, c),
        decreases e - k,
    {
        tick(Tracked(bu), 1);
        if b[k] == c {
            return Some(k);
        }
        k += 1;
    }
    None
}

pub open spec fn p10(n: int) -> int
    decreases n,
{
    if n <= 0 {
        1
    } else {
        p10(n - 1) * 10
    }
}

/// `spec_dec` and the digit check of `digits(s, a, e, lo, hi)`: the value, one unit per digit read.
fn dec(b: &[u8], a: usize, e: usize, lo: usize, hi: usize, Tracked(bu): Tracked<&mut Budget>) -> (r: Option<u32>)
    requires
        a <= e <= b@.len(),
        old(bu).n() >= e - a,
        hi <= 5,
    ensures
        0 <= old(bu).n() - final(bu).n() <= e - a,
        match r {
            None => !digits(b@, a as int, e as int, lo as int, hi as int),
            Some(v) => digits(b@, a as int, e as int, lo as int, hi as int) && v as int == spec_dec(
                b@,
                a as int,
                e as int,
            ),
        },
        final(bu).asked() <= old(bu).asked(),
{
    if e - a < lo || e - a > hi {
        return None;
    }
    let mut v: u32 = 0;
    let mut k = a;
    while k < e
        invariant
            bu.asked() <= old(bu).asked(),
            a <= k <= e <= b@.len(),
            bu.n() == old(bu).n() - (k - a),
            old(bu).n() >= e - a,
            e - a <= 5,
            v as int == spec_dec(b@, a as int, k as int),
            v < p10(k - a),
            forall|m: int| a <= m < k ==> is_digit(#[trigger] b@[m]),
        decreases e - k,
    {
        tick(Tracked(bu), 1);
        let c = b[k];
        if c < 48 || c > 57 {
            return None;
        }
        proof {
            reveal_with_fuel(p10, 7);
            assert(p10(k - a + 1) == p10(k - a) * 10);
            assert(p10(5) == 100000);
            assert(p10(k - a + 1) <= 100000);
        }
        v = v * 10 + (c - 48) as u32;
        k += 1;
    }
    Some(v)
}

/// `spec_oct`.
pub fn oct(b: &[u8], a: usize, e: usize, Tracked(bu): Tracked<&mut Budget>) -> (r: Option<u8>)
    requires
        a <= e <= b@.len(),
        old(bu).n() >= e - a,
    ensures
        0 <= old(bu).n() - final(bu).n() <= e - a,
        match r {
            None => spec_oct(b@, a as int, e as int) is None,
            Some(v) => spec_oct(b@, a as int, e as int) == Some(v as int),
        },
        final(bu).asked() <= old(bu).asked(),
{
    let d = dec(b, a, e, 1, 3, Tracked(bu));
    match d {
        Some(v) => if (e - a == 1 || b[a] != 48) && v <= 255 {
            Some(v as u8)
        } else {
            None
        },
        None => None,
    }
}

/// `spec_port`.
fn port(b: &[u8], a: usize, e: usize, Tracked(bu): Tracked<&mut Budget>) -> (r: Option<u16>)
    requires
        a <= e <= b@.len(),
        old(bu).n() >= e - a,
    ensures
        0 <= old(bu).n() - final(bu).n() <= e - a,
        match r {
            None => spec_port(b@, a as int, e as int) is None,
            Some(v) => spec_port(b@, a as int, e as int) == Some(v as int),
        },
{
    let d = dec(b, a, e, 1, 5, Tracked(bu));
    match d {
        Some(v) => if v <= 65535 {
            Some(v as u16)
        } else {
            None
        },
        None => None,
    }
}

pub open spec fn p16(n: int) -> int
    decreases n,
{
    if n <= 0 {
        1
    } else {
        p16(n - 1) * 16
    }
}

/// The first `::` in `b[i..e)`.
fn dc(b: &[u8], i: usize, e: usize, Tracked(bu): Tracked<&mut Budget>) -> (r: Option<usize>)
    requires
        e <= b@.len(),
        i <= e ==> old(bu).n() >= e - i,
    ensures
        0 <= old(bu).n() - final(bu).n() <= (if i <= e {
            e - i
        } else {
            0
        }),
        match r {
            None => spec_dc(b@, i as int, e as int) is None,
            Some(d) => spec_dc(b@, i as int, e as int) == Some(d as int) && i <= d && d + 2 <= e,
        },
        final(bu).asked() <= old(bu).asked(),
{
    let mut k = i;
    while k < e && e - k >= 2
        invariant
            bu.asked() <= old(bu).asked(),
            e <= b@.len(),
            i <= k || i > e,
            i <= k,
            i <= e ==> k <= e,
            i > e ==> k == i,
            bu.n() == old(bu).n() - (k - i),
            i <= e ==> old(bu).n() >= e - i,
            spec_dc(b@, i as int, e as int) == spec_dc(b@, k as int, e as int),
        decreases e - k,
    {
        tick(Tracked(bu), 1);
        if b[k] == 58 && b[k + 1] == 58 {
            return Some(k);
        }
        k += 1;
    }
    None
}

/// `spec_group`.
fn group(b: &[u8], a: usize, e: usize, Tracked(bu): Tracked<&mut Budget>) -> (r: Option<u16>)
    requires
        a <= e <= b@.len(),
        old(bu).n() >= e - a,
    ensures
        0 <= old(bu).n() - final(bu).n() <= e - a,
        match r {
            None => spec_group(b@, a as int, e as int) is None,
            Some(v) => spec_group(b@, a as int, e as int) == Some(v as int),
        },
        final(bu).asked() <= old(bu).asked(),
{
    if e - a < 1 || e - a > 4 {
        return None;
    }
    let mut v: u32 = 0;
    let mut k = a;
    while k < e
        invariant
            bu.asked() <= old(bu).asked(),
            a <= k <= e <= b@.len(),
            bu.n() == old(bu).n() - (k - a),
            old(bu).n() >= e - a,
            e - a <= 4,
            v as int == spec_hex(b@, a as int, k as int),
            v < p16(k - a),
            forall|m: int| a <= m < k ==> is_hex(#[trigger] b@[m]),
        decreases e - k,
    {
        tick(Tracked(bu), 1);
        let c = b[k];
        let h: u32 = if 48 <= c && c <= 57 {
            (c - 48) as u32
        } else if 97 <= c && c <= 102 {
            (c - 87) as u32
        } else if 65 <= c && c <= 70 {
            (c - 55) as u32
        } else {
            return None;
        };
        proof {
            reveal_with_fuel(p16, 6);
            assert(p16(k - a + 1) == p16(k - a) * 16);
            assert(p16(4) == 65536);
            assert(p16(k - a + 1) <= 65536);
        }
        v = v * 16 + h;
        k += 1;
    }
    proof {
        reveal_with_fuel(p16, 6);
        assert(p16(e - a) <= 65536);
    }
    Some(v as u16)
}

/// The first `n` groups of `g`.
pub open spec fn gseq(g: [u16; 8], n: int) -> Seq<int> {
    Seq::new(n as nat, |k: int| g@[k] as int)
}

/// `spec_v4`.
pub fn v4(s: &[u8], a: usize, e: usize, Tracked(bu): Tracked<&mut Budget>) -> (r: Option<[u8; 4]>)
    requires
        a <= e <= s@.len(),
        old(bu).n() >= 2 * (e - a),
    ensures
        0 <= old(bu).n() - final(bu).n() <= 2 * (e - a),
        match r {
            None => spec_v4(s@, a as int, e as int) is None,
            Some(q) => spec_v4(s@, a as int, e as int) == Some(q@),
        },
        final(bu).asked() <= old(bu).asked(),
{
    let Some(p1) = find(s, a, e, 46, Tracked(bu)) else { return None };
    let Some(p2) = find(s, p1 + 1, e, 46, Tracked(bu)) else { return None };
    let Some(p3) = find(s, p2 + 1, e, 46, Tracked(bu)) else { return None };
    let o0 = oct(s, a, p1, Tracked(bu));
    let o1 = oct(s, p1 + 1, p2, Tracked(bu));
    let o2 = oct(s, p2 + 1, p3, Tracked(bu));
    let o3 = oct(s, p3 + 1, e, Tracked(bu));
    let (Some(o0), Some(o1), Some(o2), Some(o3)) = (o0, o1, o2, o3) else { return None };
    let r = [o0, o1, o2, o3];
    proof {
        assert(r@ =~= seq![o0 as int as u8, o1 as int as u8, o2 as int as u8, o3 as int as u8]);
    }
    Some(r)
}

/// `spec_glist`: the groups and how many.
fn groups(b: &[u8], s: usize, e: usize, tail: bool, Tracked(bu): Tracked<&mut Budget>) -> (r: Option<([u16; 8], usize)>)
    requires
        s <= e <= b@.len(),
        old(bu).n() >= 4 * (e - s) + 2,
    ensures
        0 <= old(bu).n() - final(bu).n() <= 4 * (e - s) + 2,
        match r {
            None => spec_glist(b@, s as int, e as int, tail) is None,
            Some((g, n)) => n <= 8 && spec_glist(b@, s as int, e as int, tail) == Some(gseq(g, n as int)),
        },
        final(bu).asked() <= old(bu).asked(),
{
    let mut g: [u16; 8] = [0; 8];
    proof {
        assert(gseq(g, 0int) =~= Seq::<int>::empty());
    }
    if s == e {
        return Some((g, 0));
    }
    let mut n: usize = 0;
    let mut i: usize = s;
    loop
        invariant
            bu.asked() <= old(bu).asked(),
            s <= i <= e <= b@.len(),
            0 <= old(bu).n() - bu.n() <= 2 * (i - s),
            old(bu).n() >= 4 * (e - s) + 2,
            n <= 8,
            s < e,
            spec_glist(b@, s as int, e as int, tail) == spec_groups(b@, i as int, e as int, tail, gseq(g, n as int)),
        decreases e - i,
    {
        tick(Tracked(bu), 1);
        let j = match find(b, i, e, 58, Tracked(bu)) {
            Some(j) => j,
            None => e,
        };
        let ghost old = gseq(g, n as int);
        let Some(v) = group(b, i, j, Tracked(bu)) else {
            if !tail || j != e || n > 6 {
                return None;
            }
            let Some(q) = v4(b, i, e, Tracked(bu)) else { return None };
            g[n] = q[0] as u16 * 256 + q[1] as u16;
            g[n + 1] = q[2] as u16 * 256 + q[3] as u16;
            proof {
                assert(gseq(g, n as int + 2) =~= old.push(q@[0] as int * 256 + q@[1]).push(q@[2] as int * 256 + q@[3]));
            }
            return Some((g, n + 2));
        };
        if n >= 8 {
            return None;
        }
        g[n] = v;
        proof {
            assert(gseq(g, n as int + 1) =~= old.push(v as int));
        }
        n += 1;
        if j == e {
            return Some((g, n));
        }
        i = j + 1;
    }
}

/// `spec_v6`: the eight groups.
pub fn v6(b: &[u8], a: usize, e: usize, Tracked(bu): Tracked<&mut Budget>) -> (r: Option<[u16; 8]>)
    requires
        a <= e <= b@.len(),
        old(bu).n() >= 5 * (e - a) + 4,
    ensures
        0 <= old(bu).n() - final(bu).n() <= 5 * (e - a) + 4,
        match r {
            None => spec_v6(b@, a as int, e as int) is None,
            Some(g) => spec_v6(b@, a as int, e as int) == Some(gseq(g, 8int)),
        },
        final(bu).asked() <= old(bu).asked(),
{
    let Some(d) = dc(b, a, e, Tracked(bu)) else {
        let Some((g, n)) = groups(b, a, e, true, Tracked(bu)) else { return None };
        return if n == 8 {
            Some(g)
        } else {
            None
        };
    };
    let lo = groups(b, a, d, false, Tracked(bu));
    let hi = groups(b, d + 2, e, true, Tracked(bu));
    let (Some((lg, nl)), Some((rg, nr))) = (lo, hi) else { return None };
    if nl + nr > 7 {
        return None;
    }
    let ghost b0 = bu.n();
    let mut out: [u16; 8] = [0; 8];
    let mut k: usize = 0;
    while k < 8
        invariant
            bu.asked() <= old(bu).asked(),
            k <= 8,
            bu.n() == b0 - k,
            b0 >= 8,
            nl + nr <= 7,
            forall|m: int|
                0 <= m < k ==> #[trigger] out@[m] as int == spec_merge(gseq(lg, nl as int), gseq(rg, nr as int))[m],
        decreases 8 - k,
    {
        tick(Tracked(bu), 1);
        out[k] = if k < nl {
            lg[k]
        } else if k < 8 - nr {
            0
        } else {
            rg[k - (8 - nr)]
        };
        k += 1;
    }
    proof {
        assert(gseq(out, 8int) =~= spec_merge(gseq(lg, nl as int), gseq(rg, nr as int)));
    }
    Some(out)
}

proof fn lemma_addr_with(b: [u8; 19], q: Seq<u8>)
    requires
        b@ == q,
    ensures
        addr_with(q) == (Addr { b }),
{
    broadcast use vstd::array::axiom_array_ext_equal;

    assert(exists|a: [u8; 19]| a@ == q) by {
        assert(b@ == q);
    }
    let a = arr19(q);
    assert(a@ == b@);
    assert forall|i: int| 0 <= i < 19 implies a[i] == b[i] by {
        assert(a@[i] == b@[i]);
    }
    assert(a =~= b);
}

/// `spec_addr`, in work linear in the argument's length.
pub fn addr(s: &[u8], Tracked(bu): Tracked<&mut Budget>) -> (r: Option<Addr>)
    requires
        old(bu).n() >= 6 * s@.len() + 4,
    ensures
        0 <= old(bu).n() - final(bu).n() <= 6 * s@.len() + 4,
        match r {
            None => spec_addr(s@) is None,
            Some(x) => spec_addr(s@) == Some(x),
        },
{
    if s.len() > 0 && s[0] == 91 {
        addr6(s, Tracked(bu))
    } else {
        addr4(s, Tracked(bu))
    }
}

/// The IPv6 address `g` with port `p`, as `spec_addr_bytes` lays it out.
fn v6_addr(g: &[u16; 8], p: u16) -> (r: Addr)
    ensures
        r == addr_with(seq![6u8] + spec_gbytes(gseq(*g, 8int)) + seq![(p / 256) as u8, (p % 256) as u8]),
{
    let (hi, lo) = ((p / 256) as u8, (p % 256) as u8);
    let b: [u8; 19] = [
        6,
        (g[0] / 256) as u8,
        (g[0] % 256) as u8,
        (g[1] / 256) as u8,
        (g[1] % 256) as u8,
        (g[2] / 256) as u8,
        (g[2] % 256) as u8,
        (g[3] / 256) as u8,
        (g[3] % 256) as u8,
        (g[4] / 256) as u8,
        (g[4] % 256) as u8,
        (g[5] / 256) as u8,
        (g[5] % 256) as u8,
        (g[6] / 256) as u8,
        (g[6] % 256) as u8,
        (g[7] / 256) as u8,
        (g[7] % 256) as u8,
        hi,
        lo,
    ];
    proof {
        let q = seq![6u8] + spec_gbytes(gseq(*g, 8int)) + seq![(p / 256) as u8, (p % 256) as u8];
        assert(b@ =~= q);
        lemma_addr_with(b, q);
    }
    Addr { b }
}

/// `spec_addr`'s bracketed IPv6 branch.
fn addr6(s: &[u8], Tracked(bu): Tracked<&mut Budget>) -> (r: Option<Addr>)
    requires
        s@.len() > 0 && s@[0] == 91,
        old(bu).n() >= 6 * s@.len() + 4,
    ensures
        0 <= old(bu).n() - final(bu).n() <= 6 * s@.len() + 4,
        match r {
            None => spec_addr(s@) is None,
            Some(x) => spec_addr(s@) == Some(x),
        },
{
    let n = s.len();
    {
        let f = find(s, 1, n, 93, Tracked(bu));
        let Some(k) = f else {
            return None;
        };
        if k + 1 >= n || s[k + 1] != 58 {
            return None;
        }
        let gv = v6(s, 1, k, Tracked(bu));
        let pv = port(s, k + 2, n, Tracked(bu));
        let (Some(g), Some(p)) = (gv, pv) else {
            return None;
        };
        Some(v6_addr(&g, p))
    }
}

/// `spec_addr`'s dotted IPv4 branch.
fn addr4(s: &[u8], Tracked(bu): Tracked<&mut Budget>) -> (r: Option<Addr>)
    requires
        !(s@.len() > 0 && s@[0] == 91),
        old(bu).n() >= 2 * s@.len(),
    ensures
        0 <= old(bu).n() - final(bu).n() <= 2 * s@.len(),
        match r {
            None => spec_addr(s@) is None,
            Some(x) => spec_addr(s@) == Some(x),
        },
{
    let n = s.len();
    {
        let f1 = find(s, 0, n, 46, Tracked(bu));
        let Some(p1) = f1 else {
            return None;
        };
        let f2 = find(s, p1 + 1, n, 46, Tracked(bu));
        let Some(p2) = f2 else {
            return None;
        };
        let f3 = find(s, p2 + 1, n, 46, Tracked(bu));
        let Some(p3) = f3 else {
            return None;
        };
        let f4 = find(s, p3 + 1, n, 58, Tracked(bu));
        let Some(c) = f4 else {
            return None;
        };
        let v1 = oct(s, 0, p1, Tracked(bu));
        let v2 = oct(s, p1 + 1, p2, Tracked(bu));
        let v3 = oct(s, p2 + 1, p3, Tracked(bu));
        let v4 = oct(s, p3 + 1, c, Tracked(bu));
        let vp = port(s, c + 1, n, Tracked(bu));
        let (Some(o1), Some(o2), Some(o3), Some(o4), Some(p)) = (v1, v2, v3, v4, vp) else {
            return None;
        };
        let b: [u8; 19] = [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255, o1, o2, o3, o4, (p / 256) as u8, (p % 256) as u8];
        proof {
            let q = seq![4u8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255, o1, o2, o3, o4, (p / 256) as u8, (p % 256) as u8];
            assert(b@ =~= q);
            lemma_addr_with(b, q);
        }
        Some(Addr { b })
    }
}

/// 127.0.0.1:4433 (`crates/server`'s default).
pub open spec fn default_addr() -> Addr {
    addr_with(seq![4u8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 127, 0, 0, 1, 17, 81])
}

/// `default_addr`.
pub fn default_listen() -> (r: Addr)
    ensures
        r == default_addr(),
{
    let b: [u8; 19] = [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 127, 0, 0, 1, 17, 81];
    proof {
        let q = seq![4u8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 127, 0, 0, 1, 17, 81];
        assert(b@ =~= q);
        lemma_addr_with(b, q);
    }
    Addr { b }
}

} // verus!

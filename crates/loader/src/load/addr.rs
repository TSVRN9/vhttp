//! The listen address: `A.B.C.D:PORT` (each octet decimal 0..=255 without a leading zero, like Rust's
//! `Ipv4Addr::from_str`) or `[V6]:PORT` with V6 in RFC 4291 §2.2 text forms 1 and 2 (eight groups of one to four hex
//! digits, or `::` once for one or more zero groups; no embedded IPv4, no zone id). PORT is one to five decimal digits,
//! at most 65535. The result is `Addr`: b[0] the family (4 or 6), b[1..17] the IPv6 address (IPv4 as
//! the v4-mapped `::ffff:a.b.c.d`), b[17..19] the port big-endian. Total, O(d): every octet is read a bounded number
//! of times.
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

/// The groups of `s[i..e)` (a `:`-separated list, at most 8 of them) after `acc`.
pub open spec fn spec_groups(s: Seq<u8>, i: int, e: int, acc: Seq<int>) -> Option<Seq<int>>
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
            None => None,
            Some(g) => if acc.len() >= 8 || j < i || j > e {
                None
            } else if j == e {
                Some(acc.push(g))
            } else {
                spec_groups(s, j + 1, e, acc.push(g))
            },
        }
    }
}

/// The groups of `s[a..e)`: none for an empty range.
pub open spec fn spec_glist(s: Seq<u8>, a: int, e: int) -> Option<Seq<int>> {
    if a == e {
        Some(Seq::empty())
    } else {
        spec_groups(s, a, e, Seq::empty())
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

/// The eight groups of the IPv6 text `s[a..e)` (RFC 4291 §2.2 forms 1 and 2).
pub open spec fn spec_v6(s: Seq<u8>, a: int, e: int) -> Option<Seq<int>> {
    match spec_dc(s, a, e) {
        None => match spec_glist(s, a, e) {
            Some(g) => if g.len() == 8 {
                Some(g)
            } else {
                None
            },
            None => None,
        },
        Some(d) => match (spec_glist(s, a, d), spec_glist(s, d + 2, e)) {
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

/// `spec_find_octet` (the exec scan), and the work: one unit per octet read.
pub fn find(b: &[u8], i: usize, e: usize, c: u8, Tracked(bud): Tracked<&mut Budget>) -> (r: (Option<usize>, Ghost<nat>))
    requires
        i <= e ==> old(bud).n() >= e - i,
        e <= b@.len(),
    ensures
        old(bud).n() - final(bud).n() <= r.1@,
        match r.0 {
            None => spec_find_octet(b@, i as int, e as int, c) is None && r.1@ == (if i <= e {
                e - i
            } else {
                0
            }),
            Some(j) => spec_find_octet(b@, i as int, e as int, c) == Some(j as int) && i <= j < e && r.1@ == j - i + 1,
        },
{
    let ghost mut work: nat = 0;
    let mut k = i;
    while k < e
        invariant
            old(bud).n() - bud.n() <= work,
            i <= e ==> old(bud).n() >= e - i,
            e <= b@.len(),
            i <= k || i > e,
            i <= k,
            i <= e ==> k <= e,
            i > e ==> k == i,
            work == k - i,
            spec_find_octet(b@, i as int, e as int, c) == spec_find_octet(b@, k as int, e as int, c),
        decreases e - k,
    {
        tick(Tracked(bud), 1);
        proof {
            work = work + 1;
        }
        if b[k] == c {
            return (Some(k), Ghost(work));
        }
        k += 1;
    }
    (None, Ghost(work))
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

/// `spec_dec` and the digit check of `digits(s, a, e, lo, hi)`: the value, and the work (one unit per digit read).
fn dec(b: &[u8], a: usize, e: usize, lo: usize, hi: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: (Option<u32>, Ghost<nat>))
    requires
        old(bud).n() >= e - a,
        a <= e <= b@.len(),
        hi <= 5,
    ensures
        old(bud).n() - final(bud).n() <= r.1@,
        r.1@ <= e - a,
        match r.0 {
            None => !digits(b@, a as int, e as int, lo as int, hi as int),
            Some(v) => digits(b@, a as int, e as int, lo as int, hi as int) && v as int == spec_dec(
                b@,
                a as int,
                e as int,
            ),
        },
{
    let ghost mut work: nat = 0;
    if e - a < lo || e - a > hi {
        return (None, Ghost(work));
    }
    let mut v: u32 = 0;
    let mut k = a;
    while k < e
        invariant
            old(bud).n() - bud.n() <= work,
            old(bud).n() >= e - a,
            a <= k <= e <= b@.len(),
            work == k - a,
            e - a <= 5,
            v as int == spec_dec(b@, a as int, k as int),
            v < p10(k - a),
            forall|m: int| a <= m < k ==> is_digit(#[trigger] b@[m]),
        decreases e - k,
    {
        tick(Tracked(bud), 1);
        proof {
            work = work + 1;
        }
        let c = b[k];
        if c < 48 || c > 57 {
            return (None, Ghost(work));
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
    (Some(v), Ghost(work))
}

/// `spec_oct`.
pub fn oct(b: &[u8], a: usize, e: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: (Option<u8>, Ghost<nat>))
    requires
        old(bud).n() >= e - a,
        a <= e <= b@.len(),
    ensures
        old(bud).n() - final(bud).n() <= r.1@,
        r.1@ <= e - a,
        match r.0 {
            None => spec_oct(b@, a as int, e as int) is None,
            Some(v) => spec_oct(b@, a as int, e as int) == Some(v as int),
        },
{
    let (d, Ghost(w)) = dec(b, a, e, 1, 3, Tracked(bud));
    match d {
        Some(v) => if (e - a == 1 || b[a] != 48) && v <= 255 {
            (Some(v as u8), Ghost(w))
        } else {
            (None, Ghost(w))
        },
        None => (None, Ghost(w)),
    }
}

/// `spec_port`.
fn port_at(b: &[u8], a: usize, e: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: (Option<u16>, Ghost<nat>))
    requires
        old(bud).n() >= e - a,
        a <= e <= b@.len(),
    ensures
        old(bud).n() - final(bud).n() <= r.1@,
        r.1@ <= e - a,
        match r.0 {
            None => spec_port(b@, a as int, e as int) is None,
            Some(v) => spec_port(b@, a as int, e as int) == Some(v as int),
        },
{
    let (d, Ghost(w)) = dec(b, a, e, 1, 5, Tracked(bud));
    match d {
        Some(v) => if v <= 65535 {
            (Some(v as u16), Ghost(w))
        } else {
            (None, Ghost(w))
        },
        None => (None, Ghost(w)),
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
fn dc(b: &[u8], i: usize, e: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: (Option<usize>, Ghost<nat>))
    requires
        i <= e ==> old(bud).n() >= e - i,
        e <= b@.len(),
    ensures
        old(bud).n() - final(bud).n() <= r.1@,
        r.1@ <= (if i <= e {
            e - i
        } else {
            0
        }),
        match r.0 {
            None => spec_dc(b@, i as int, e as int) is None,
            Some(d) => spec_dc(b@, i as int, e as int) == Some(d as int) && i <= d && d + 2 <= e,
        },
{
    let ghost mut work: nat = 0;
    let mut k = i;
    while k < e && e - k >= 2
        invariant
            old(bud).n() - bud.n() <= work,
            i <= e ==> old(bud).n() >= e - i,
            e <= b@.len(),
            i <= k || i > e,
            i <= k,
            i <= e ==> k <= e,
            i > e ==> k == i,
            work == k - i,
            spec_dc(b@, i as int, e as int) == spec_dc(b@, k as int, e as int),
        decreases e - k,
    {
        tick(Tracked(bud), 1);
        proof {
            work = work + 1;
        }
        if b[k] == 58 && b[k + 1] == 58 {
            return (Some(k), Ghost(work));
        }
        k += 1;
    }
    (None, Ghost(work))
}

/// `spec_group`.
fn group(b: &[u8], a: usize, e: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: (Option<u16>, Ghost<nat>))
    requires
        old(bud).n() >= e - a,
        a <= e <= b@.len(),
    ensures
        old(bud).n() - final(bud).n() <= r.1@,
        r.1@ <= e - a,
        match r.0 {
            None => spec_group(b@, a as int, e as int) is None,
            Some(v) => spec_group(b@, a as int, e as int) == Some(v as int),
        },
{
    let ghost mut work: nat = 0;
    if e - a < 1 || e - a > 4 {
        return (None, Ghost(work));
    }
    let mut v: u32 = 0;
    let mut k = a;
    while k < e
        invariant
            old(bud).n() - bud.n() <= work,
            old(bud).n() >= e - a,
            a <= k <= e <= b@.len(),
            work == k - a,
            e - a <= 4,
            v as int == spec_hex(b@, a as int, k as int),
            v < p16(k - a),
            forall|m: int| a <= m < k ==> is_hex(#[trigger] b@[m]),
        decreases e - k,
    {
        tick(Tracked(bud), 1);
        proof {
            work = work + 1;
        }
        let c = b[k];
        let h: u32 = if 48 <= c && c <= 57 {
            (c - 48) as u32
        } else if 97 <= c && c <= 102 {
            (c - 87) as u32
        } else if 65 <= c && c <= 70 {
            (c - 55) as u32
        } else {
            return (None, Ghost(work));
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
    (Some(v as u16), Ghost(work))
}

/// The first `n` groups of `g`.
pub open spec fn gseq(g: [u16; 8], n: int) -> Seq<int> {
    Seq::new(n as nat, |k: int| g@[k] as int)
}

/// `spec_glist`: the groups and how many.
fn groups(b: &[u8], s: usize, e: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: (Option<([u16; 8], usize)>, Ghost<nat>))
    requires
        old(bud).n() >= 2 * (e - s) + 2,
        s <= e <= b@.len(),
    ensures
        old(bud).n() - final(bud).n() <= r.1@,
        r.1@ <= 2 * (e - s) + 2,
        match r.0 {
            None => spec_glist(b@, s as int, e as int) is None,
            Some((g, n)) => n <= 8 && spec_glist(b@, s as int, e as int) == Some(gseq(g, n as int)),
        },
{
    let ghost mut work: nat = 0;
    let mut g: [u16; 8] = [0; 8];
    if s == e {
        proof {
            assert(gseq(g, 0int) =~= Seq::<int>::empty());
        }
        return (Some((g, 0)), Ghost(work));
    }
    let mut n: usize = 0;
    let mut i: usize = s;
    proof {
        assert(gseq(g, 0int) =~= Seq::<int>::empty());
    }
    loop
        invariant
            old(bud).n() - bud.n() <= work,
            old(bud).n() >= 2 * (e - s) + 2,
            s <= i <= e <= b@.len(),
            work <= 2 * (i - s),
            n <= 8,
            s < e,
            spec_glist(b@, s as int, e as int) == spec_groups(b@, i as int, e as int, gseq(g, n as int)),
        decreases e - i,
    {
        tick(Tracked(bud), 1);
        let (f, Ghost(w1)) = find(b, i, e, 58, Tracked(bud));
        let j = match f {
            Some(j) => j,
            None => e,
        };
        let (gv, Ghost(w2)) = group(b, i, j, Tracked(bud));
        proof {
            work = work + 1 + w1 + w2;
        }
        let Some(v) = gv else {
            return (None, Ghost(work));
        };
        if n >= 8 {
            return (None, Ghost(work));
        }
        let ghost old = gseq(g, n as int);
        g[n] = v;
        proof {
            assert(gseq(g, n as int + 1) =~= old.push(v as int));
        }
        n += 1;
        if j == e {
            return (Some((g, n)), Ghost(work));
        }
        i = j + 1;
    }
}

/// `spec_v6`: the eight groups.
pub fn v6_at(b: &[u8], a: usize, e: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: (Option<[u16; 8]>, Ghost<nat>))
    requires
        old(bud).n() >= 3 * (e - a) + 9,
        a <= e <= b@.len(),
    ensures
        old(bud).n() - final(bud).n() <= r.1@,
        r.1@ <= 3 * (e - a) + 9,
        match r.0 {
            None => spec_v6(b@, a as int, e as int) is None,
            Some(g) => spec_v6(b@, a as int, e as int) == Some(gseq(g, 8int)),
        },
{
    let ghost mut work: nat = 0;
    let (dd, Ghost(w0)) = dc(b, a, e, Tracked(bud));
    proof {
        work = work + w0;
    }
    match dd {
        None => {
            let (gs, Ghost(w1)) = groups(b, a, e, Tracked(bud));
            proof {
                work = work + w1;
            }
            let Some((g, n)) = gs else {
                return (None, Ghost(work));
            };
            if n != 8 {
                return (None, Ghost(work));
            }
            (Some(g), Ghost(work))
        },
        Some(d) => {
            let (lo, Ghost(w1)) = groups(b, a, d, Tracked(bud));
            let (hi, Ghost(w2)) = groups(b, d + 2, e, Tracked(bud));
            proof {
                work = work + w1 + w2;
            }
            let (Some((lg, nl)), Some((rg, nr))) = (lo, hi) else {
                return (None, Ghost(work));
            };
            if nl + nr > 7 {
                return (None, Ghost(work));
            }
            let ghost w8 = work;
            let mut out: [u16; 8] = [0; 8];
            let mut k: usize = 0;
            while k < 8
                invariant
                    old(bud).n() - bud.n() <= work,
                    old(bud).n() >= w8 + 8,
                    k <= 8,
                    work == w8 + k,
                    nl + nr <= 7,
                    forall|m: int|
                        0 <= m < k ==> #[trigger] out@[m] as int == spec_merge(gseq(lg, nl as int), gseq(rg, nr as int))[m],
                decreases 8 - k,
            {
                tick(Tracked(bud), 1);
                proof {
                    work = work + 1;
                }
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
            (Some(out), Ghost(work))
        },
    }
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

/// `spec_addr`, and the work: linear in the argument's length.
pub fn addr(s: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: (Option<Addr>, Ghost<nat>))
    requires
        old(bud).n() >= 4 * s@.len() + 4,
    ensures
        old(bud).n() - final(bud).n() <= r.1@,
        r.1@ <= 4 * s@.len() + 4,
        match r.0 {
            None => spec_addr(s@) is None,
            Some(x) => spec_addr(s@) == Some(x),
        },
{
    if s.len() > 0 && s[0] == 91 {
        addr6(s, Tracked(bud))
    } else {
        addr4(s, Tracked(bud))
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
fn addr6(s: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: (Option<Addr>, Ghost<nat>))
    requires
        old(bud).n() >= 4 * s@.len() + 4,
        s@.len() > 0 && s@[0] == 91,
    ensures
        old(bud).n() - final(bud).n() <= r.1@,
        r.1@ <= 4 * s@.len() + 4,
        match r.0 {
            None => spec_addr(s@) is None,
            Some(x) => spec_addr(s@) == Some(x),
        },
{
    let ghost mut work: nat = 0;
    let n = s.len();
    {
        let (f, Ghost(w0)) = find(s, 1, n, 93, Tracked(bud));
        proof {
            work = work + w0;
        }
        let Some(k) = f else {
            return (None, Ghost(work));
        };
        if k + 1 >= n || s[k + 1] != 58 {
            return (None, Ghost(work));
        }
        let (gv, Ghost(w1)) = v6_at(s, 1, k, Tracked(bud));
        let (pv, Ghost(w2)) = port_at(s, k + 2, n, Tracked(bud));
        proof {
            work = work + w1 + w2;
        }
        let (Some(g), Some(p)) = (gv, pv) else {
            return (None, Ghost(work));
        };
        (Some(v6_addr(&g, p)), Ghost(work))
    }
}

/// `spec_addr`'s dotted IPv4 branch.
fn addr4(s: &[u8], Tracked(bud): Tracked<&mut Budget>) -> (r: (Option<Addr>, Ghost<nat>))
    requires
        old(bud).n() >= 2 * s@.len(),
        !(s@.len() > 0 && s@[0] == 91),
    ensures
        old(bud).n() - final(bud).n() <= r.1@,
        r.1@ <= 2 * s@.len(),
        match r.0 {
            None => spec_addr(s@) is None,
            Some(x) => spec_addr(s@) == Some(x),
        },
{
    let ghost mut work: nat = 0;
    let n = s.len();
    {
        let (f1, Ghost(w1)) = find(s, 0, n, 46, Tracked(bud));
        proof {
            work = work + w1;
        }
        let Some(p1) = f1 else {
            return (None, Ghost(work));
        };
        let (f2, Ghost(w2)) = find(s, p1 + 1, n, 46, Tracked(bud));
        proof {
            work = work + w2;
        }
        let Some(p2) = f2 else {
            return (None, Ghost(work));
        };
        let (f3, Ghost(w3)) = find(s, p2 + 1, n, 46, Tracked(bud));
        proof {
            work = work + w3;
        }
        let Some(p3) = f3 else {
            return (None, Ghost(work));
        };
        let (f4, Ghost(w4)) = find(s, p3 + 1, n, 58, Tracked(bud));
        proof {
            work = work + w4;
        }
        let Some(c) = f4 else {
            return (None, Ghost(work));
        };
        let (v1, Ghost(x1)) = oct(s, 0, p1, Tracked(bud));
        let (v2, Ghost(x2)) = oct(s, p1 + 1, p2, Tracked(bud));
        let (v3, Ghost(x3)) = oct(s, p2 + 1, p3, Tracked(bud));
        let (v4, Ghost(x4)) = oct(s, p3 + 1, c, Tracked(bud));
        let (vp, Ghost(x5)) = port_at(s, c + 1, n, Tracked(bud));
        proof {
            work = work + x1 + x2 + x3 + x4 + x5;
        }
        let (Some(o1), Some(o2), Some(o3), Some(o4), Some(p)) = (v1, v2, v3, v4, vp) else {
            return (None, Ghost(work));
        };
        let b: [u8; 19] = [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255, o1, o2, o3, o4, (p / 256) as u8, (p % 256) as u8];
        proof {
            let q = seq![4u8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255, o1, o2, o3, o4, (p / 256) as u8, (p % 256) as u8];
            assert(b@ =~= q);
            lemma_addr_with(b, q);
        }
        (Some(Addr { b }), Ghost(work))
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

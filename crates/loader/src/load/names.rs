//! The hosts a certificate is valid for, and whether a request's authority is one of them (RFC 9110 §4.3.4, §7.4): the
//! usable dNSName and iPAddress entries of the subjectAltName extension (RFC 5280 §4.2.1.6), matched as RFC 9525 §6.3
//! and §6.5 say. The common name is not read (RFC 9525 §2).
//! A certificate is read once, at start-up; an authority is looked up in time linear in its length alone, whatever
//! the number of names (`trie`).
//!
//! Each name is an octet string, its key (`spec_key_of`): a DNS name's is the name in lower case, a wildcard's keeps its `*.`;
//! an address's is a zero octet and the address. A host's symbols hold neither `*` nor zero, so the three kinds never meet.
use crate::load::addr::*;
use crate::load::der::*;
use crate::load::trie::*;
use crate::load::x509::*;
use byteq::budget::{tick, Budget};
#[cfg(verus_keep_ghost)]
use byteq::live::within;
use byteq::live::Live;
use vstd::prelude::*;

verus! {

/// The longest DNS name read (RFC 1035 §2.3.4: 255 octets on the wire, 253 as text).
pub const MAX_NAME: usize = 253;

/// The longest authority matched: a longer one names no host of ours.
pub const MAX_AUTHORITY: usize = 512;

/// What a DNS name holds here: letters, digits, `-`, `.`, and `_`, which names in use have.
pub open spec fn is_sym(c: u8) -> bool {
    48 <= c <= 57 || 97 <= c <= 122 || 65 <= c <= 90 || c == 45 || c == 46 || c == 95
}

pub open spec fn low(c: u8) -> u8 {
    if 65 <= c <= 90 {
        (c + 32) as u8
    } else {
        c
    }
}

pub open spec fn lower(s: Seq<u8>) -> Seq<u8> {
    Seq::new(s.len(), |i: int| low(s[i]))
}

/// `s` without the one `.` that may end a fully qualified name (RFC 3986 §3.2.2): `a.test.` and `a.test` are one host.
pub open spec fn undot(s: Seq<u8>) -> Seq<u8> {
    if s.len() >= 2 && s.last() == 46 {
        s.drop_last()
    } else {
        s
    }
}

pub open spec fn syms(s: Seq<u8>, i: int) -> bool {
    forall|k: int| i <= k < s.len() ==> is_sym(#[trigger] s[k])
}

/// A dNSName that can name a host: symbols alone, or `*.` before them. RFC 9525 §6.3: a wildcard is the whole left-most
/// label, so a `*` anywhere else names nothing.
pub open spec fn dns_ok(v: Seq<u8>) -> bool {
    &&& 1 <= v.len() <= MAX_NAME
    &&& if v[0] == 42 {
        v.len() >= 3 && v[1] == 46 && v[2] != 46 && syms(v, 1)
    } else {
        v[0] != 46 && syms(v, 0)
    }
}

pub open spec fn ip_key(a: Seq<u8>) -> Seq<u8> {
    seq![0u8] + a
}

/// The key of the GeneralName of tag `t` and content `v`, when it is a usable dNSName `[2]` or iPAddress `[7]`, of 4
/// octets (IPv4) or 16 (IPv6).
pub open spec fn spec_key_of(t: u8, v: Seq<u8>) -> Option<Seq<u8>> {
    if t == 0x82 && dns_ok(v) {
        Some(lower(undot(v)))
    } else if t == 0x87 && (v.len() == 4 || v.len() == 16) {
        Some(ip_key(v))
    } else {
        None
    }
}

/// The keys of the GeneralNames `b[i..end]` after `acc`: `None` when they are not elements filling the range.
pub open spec fn spec_gnames(b: Seq<u8>, i: int, end: int, acc: Seq<Seq<u8>>) -> Option<Seq<Seq<u8>>>
    decreases end - i,
{
    if i >= end {
        if i == end {
            Some(acc)
        } else {
            None
        }
    } else {
        match spec_tlv(b, i) {
            None => None,
            Some((t, s, e)) => if s < i + 2 || e < s || e > end {
                None
            } else {
                match spec_key_of(t, b.subrange(s, e)) {
                    None => spec_gnames(b, e, end, acc),
                    Some(k) => spec_gnames(b, e, end, acc.push(k)),
                }
            },
        }
    }
}

/// id-ce-subjectAltName, 2.5.29.17 (RFC 5280 §4.2.1.6), as the OBJECT IDENTIFIER's content.
pub open spec fn is_san(b: Seq<u8>, s: int, e: int) -> bool {
    e == s + 3 && b[s] == 0x55 && b[s + 1] == 0x1d && b[s + 2] == 0x11
}

/// The Extension at `b[i..]`: its end, and the range of its value when it is the subjectAltName.
pub open spec fn spec_san_ext(b: Seq<u8>, i: int) -> Option<(int, Option<(int, int)>)> {
    match spec_expect(b, i, 0x30) {
        None => None,
        Some((s, e)) => match spec_expect(b, s, 0x06) {
            None => None,
            Some((os, oe)) => match spec_expect(b, spec_skip_opt(b, oe, 0x01), 0x04) {
                None => None,
                Some((v0, v1)) => Some(
                    (
                        e,
                        if is_san(b, os, oe) {
                            Some((v0, v1))
                        } else {
                            None
                        },
                    ),
                ),
            },
        },
    }
}

/// The subjectAltName's value in the extensions `b[i..end]` (`acc` so far). RFC 5280 §4.2: "A certificate MUST NOT include
/// more than one instance of a particular extension", so two are `None`, as none is.
pub open spec fn spec_san(b: Seq<u8>, i: int, end: int, acc: Option<(int, int)>) -> Option<(int, int)>
    decreases end - i,
{
    if i >= end {
        acc
    } else {
        match spec_san_ext(b, i) {
            None => None,
            Some((e, v)) => if e <= i || e > end {
                None
            } else if v is None {
                spec_san(b, e, end, acc)
            } else if acc is Some {
                None
            } else {
                spec_san(b, e, end, v)
            },
        }
    }
}

/// The end of the element of tag `tag` at `b[i..]`.
pub open spec fn spec_end(b: Seq<u8>, i: Option<int>, tag: u8) -> Option<int> {
    match i {
        None => None,
        Some(i) => match spec_expect(b, i, tag) {
            Some((_, e)) => Some(e),
            None => None,
        },
    }
}

/// Where the certificate `b`'s `[3] Extensions` may start: after the version, serialNumber, signature, issuer, validity,
/// subject, subjectPublicKeyInfo and the two unique identifiers (RFC 5280 §4.1). `x509` checks what they hold.
pub open spec fn spec_exts_pos(b: Seq<u8>) -> Option<int> {
    match spec_expect(b, 0, 0x30) {
        None => None,
        Some((s, _)) => match spec_expect(b, s, 0x30) {
            None => None,
            Some((t0, _)) => {
                let p1 = spec_end(b, Some(spec_skip_opt(b, t0, 0xa0)), 0x02);
                let p3 = spec_end(b, spec_end(b, p1, 0x30), 0x30);
                let p6 = spec_end(b, spec_end(b, spec_end(b, p3, 0x30), 0x30), 0x30);
                match p6 {
                    None => None,
                    Some(p) => Some(spec_skip_opt(b, spec_skip_opt(b, p, 0x81), 0x82)),
                }
            },
        },
    }
}

/// The range of the certificate `b`'s subjectAltName: its GeneralNames, a nonempty SEQUENCE.
pub open spec fn spec_san_range(b: Seq<u8>) -> Option<(int, int)> {
    match spec_exts_pos(b) {
        None => None,
        Some(p) => match spec_expect(b, p, 0xa3) {
            None => None,
            Some((x0, _)) => match spec_expect(b, x0, 0x30) {
                None => None,
                Some((l0, l1)) => match spec_san(b, l0, l1, None) {
                    None => None,
                    Some((v0, v1)) => match spec_expect(b, v0, 0x30) {
                        None => None,
                        Some((g0, g1)) => if g1 == v1 {
                            Some((g0, g1))
                        } else {
                            None
                        },
                    },
                },
            },
        },
    }
}

/// The keys of the names the certificate `b` is valid for: none when it has no usable one, or no readable
/// subjectAltName.
#[verifier::opaque]
pub open spec fn spec_names(b: Seq<u8>) -> Seq<Seq<u8>> {
    match spec_san_range(b) {
        None => Seq::empty(),
        Some((g0, g1)) => match spec_gnames(b, g0, g1, Seq::empty()) {
            None => Seq::empty(),
            Some(l) => l,
        },
    }
}

// ---------------------------------------------------------------------------------------------------------------------
// An authority against the names
// ---------------------------------------------------------------------------------------------------------------------

/// The first of `c` in `s`, or `s`'s length.
pub open spec fn find_or_end(s: Seq<u8>, c: u8) -> int {
    match spec_find_octet(s, 0, s.len() as int, c) {
        Some(j) => j,
        None => s.len() as int,
    }
}

/// `s[i..]` is the authority's port, or nothing (RFC 3986 §3.2: `[ ":" port ]`, §3.2.3: `*DIGIT`).
pub open spec fn port_ok(s: Seq<u8>, i: int) -> bool {
    i == s.len() || s[i] == 58 && forall|k: int| i < k < s.len() ==> 48 <= #[trigger] s[k] <= 57
}

/// RFC 9525 §6.3: the wildcard name that covers the host `h` puts `*` for its left-most label, and for that one alone.
pub open spec fn wild_key(h: Seq<u8>) -> Option<Seq<u8>> {
    match spec_find_octet(h, 0, h.len() as int, 46) {
        Some(d) => if d > 0 {
            Some(seq![42u8] + h.subrange(d, h.len() as int))
        } else {
            None
        },
        None => None,
    }
}

/// The host `h`, a DNS name in lower case, is one of `names` or under one of its wildcards.
pub open spec fn covers_dns(names: Seq<Seq<u8>>, h: Seq<u8>) -> bool {
    names.contains(h) || (wild_key(h) matches Some(w) && names.contains(w))
}

/// The authority `a` (`host [ ":" port ]`) is one the names cover. An address is compared with the addresses alone, never
/// with a dNSName; RFC 9110 §4.2.3: a host is compared without regard to case.
#[verifier::opaque]
pub open spec fn covers(names: Seq<Seq<u8>>, a: Seq<u8>) -> bool {
    if a.len() == 0 || a.len() > MAX_AUTHORITY {
        false
    } else if a[0] == 91 {
        match spec_find_octet(a, 1, a.len() as int, 93) {
            None => false,
            Some(j) => port_ok(a, j + 1) && (spec_v6(a, 1, j) matches Some(g) && names.contains(ip_key(spec_gbytes(g)))),
        }
    } else {
        let j = find_or_end(a, 58);
        let h = a.subrange(0, j);
        &&& port_ok(a, j)
        &&& match spec_v4(a, 0, j) {
            Some(v) => names.contains(ip_key(v)),
            None => syms(h, 0) && covers_dns(names, lower(undot(h))),
        }
    }
}

/// No name covers an empty authority or one longer than `MAX_AUTHORITY`: it is refused unread.
pub proof fn lemma_covers_len(names: Seq<Seq<u8>>, a: Seq<u8>)
    requires
        a.len() == 0 || a.len() > MAX_AUTHORITY,
    ensures
        !covers(names, a),
{
    reveal(covers);
}

/// The octets the names of a chain within `tls::config::MAX_CERT_CHAIN` take, at most: 96 for each of the certificate's (a
/// node of 12 a bit), in a buffer made once for them (`Trie::new`).
pub const NAMES_MEM: usize = 12 + 96 * 0x1_0000;

/// The names of the server's certificate, as `covers` reads them.
pub struct Names {
    t: Trie,
}

impl Names {
    pub closed spec fn view(&self) -> Seq<Seq<u8>> {
        self.t@
    }

    pub closed spec fn wf(&self) -> bool {
        self.t.wf()
    }

    /// The octets held (`Trie::mem`).
    pub closed spec fn mem(&self) -> nat {
        self.t.mem()
    }
}

/// `is_sym` of every octet of `v[i..e]`.
fn syms_x(v: &[u8], i: usize, e: usize, Tracked(bu): Tracked<&mut Budget>) -> (r: bool)
    requires
        i <= e <= v@.len(),
        old(bu).n() >= e - i,
    ensures
        r == syms(v@.subrange(0, e as int), i as int),
        0 <= old(bu).n() - final(bu).n() <= e - i,
        final(bu).asked() <= old(bu).asked(),
{
    let ghost h = v@.subrange(0, e as int);
    let mut k = i;
    while k < e
        invariant
            bu.asked() <= old(bu).asked(),
            i <= k <= e <= v@.len(),
            h == v@.subrange(0, e as int),
            old(bu).n() >= e - i,
            bu.n() == old(bu).n() - (k - i),
            forall|j: int| i <= j < k ==> is_sym(#[trigger] h[j]),
        decreases e - k,
    {
        tick(Tracked(bu), 1);
        let c = v[k];
        assert(h[k as int] == c);
        if !(48 <= c && c <= 57 || 97 <= c && c <= 122 || 65 <= c && c <= 90 || c == 45 || c == 46 || c == 95) {
            return false;
        }
        k += 1;
    }
    true
}

/// The end of `undot(v[0..e])`.
fn undot_x(v: &[u8], e: usize) -> (r: usize)
    requires
        e <= v@.len(),
    ensures
        r <= e,
        e >= 1 ==> r >= 1,
        v@.subrange(0, r as int) == undot(v@.subrange(0, e as int)),
{
    let r = if e >= 2 && v[e - 1] == 46 {
        e - 1
    } else {
        e
    };
    assert(v@.subrange(0, r as int) =~= undot(v@.subrange(0, e as int)));
    r
}

/// `pre`, then `lower(v[s..e])`.
fn key_x(pre: Option<u8>, v: &[u8], s: usize, e: usize, Tracked(bu): Tracked<&mut Budget>) -> (out: Vec<u8>)
    requires
        s <= e <= v@.len(),
        e - s < usize::MAX,
        old(bu).n() >= e - s,
    ensures
        out@ == (match pre {
            Some(c) => seq![c],
            None => Seq::<u8>::empty(),
        }) + lower(v@.subrange(s as int, e as int)),
        old(bu).n() - final(bu).n() == e - s,
        final(bu).asked() == old(bu).asked() + (e - s) + 1,
{
    proof {
        bu.ask((e - s + 1) as nat);
    }
    let mut out: Vec<u8> = Vec::with_capacity(e - s + 1);
    if let Some(c) = pre {
        out.push(c);
    }
    let ghost p = out@;
    let mut k = s;
    proof {
        assert(p =~= match pre {
            Some(c) => seq![c],
            None => Seq::<u8>::empty(),
        });
    }
    while k < e
        invariant
            bu.asked() == old(bu).asked() + (e - s) + 1,
            s <= k <= e <= v@.len(),
            old(bu).n() >= e - s,
            bu.n() == old(bu).n() - (k - s),
            out@.len() == p.len() + k - s,
            forall|j: int| 0 <= j < p.len() ==> out@[j] == p[j],
            forall|j: int| 0 <= j < k - s ==> #[trigger] out@[p.len() + j] == low(v@[s + j]),
        decreases e - k,
    {
        tick(Tracked(bu), 1);
        let c = v[k];
        out.push(if 65 <= c && c <= 90 { c + 32 } else { c });
        k += 1;
    }
    proof {
        let w = p + lower(v@.subrange(s as int, e as int));
        assert forall|j: int| 0 <= j < w.len() implies out@[j] == w[j] by {
            if j >= p.len() {
                assert(out@[p.len() + (j - p.len())] == low(v@[s + (j - p.len())]));
            }
        }
        assert(out@ =~= w);
    }
    out
}

/// `ip_key` of `v[s..e]`.
fn ip_key_x(v: &[u8], s: usize, e: usize, Tracked(bu): Tracked<&mut Budget>) -> (out: Vec<u8>)
    requires
        s <= e <= v@.len(),
        e - s < usize::MAX,
        old(bu).n() >= e - s,
    ensures
        out@ == ip_key(v@.subrange(s as int, e as int)),
        old(bu).n() - final(bu).n() == e - s,
        final(bu).asked() == old(bu).asked() + (e - s) + 1,
{
    proof {
        bu.ask((e - s + 1) as nat);
    }
    let mut out: Vec<u8> = Vec::with_capacity(e - s + 1);
    out.push(0);
    let mut k = s;
    while k < e
        invariant
            bu.asked() == old(bu).asked() + (e - s) + 1,
            s <= k <= e <= v@.len(),
            old(bu).n() >= e - s,
            bu.n() == old(bu).n() - (k - s),
            out@ == ip_key(v@.subrange(s as int, k as int)),
        decreases e - k,
    {
        tick(Tracked(bu), 1);
        out.push(v[k]);
        proof {
            assert(out@ =~= ip_key(v@.subrange(s as int, k + 1)));
        }
        k += 1;
    }
    out
}

/// `spec_key_of` the element of tag `t` and content `b[s..e]`.
fn key_of(b: &[u8], t: u8, s: usize, e: usize, Tracked(bu): Tracked<&mut Budget>) -> (r: Option<Vec<u8>>)
    requires
        s <= e <= b@.len() <= 0x100_0000,
        old(bu).n() >= 2 * (e - s),
    ensures
        match r {
            None => spec_key_of(t, b@.subrange(s as int, e as int)) is None,
            Some(k) => spec_key_of(t, b@.subrange(s as int, e as int)) == Some(k@) && k@.len() <= e - s + 1,
        },
        0 <= old(bu).n() - final(bu).n() <= 2 * (e - s),
        final(bu).asked() <= old(bu).asked() + (e - s) + 1,
{
    let ghost v = b@.subrange(s as int, e as int);
    let n = e - s;
    if t == 0x87 {
        return if n == 4 || n == 16 {
            Some(ip_key_x(b, s, e, Tracked(bu)))
        } else {
            None
        };
    }
    if t != 0x82 || n < 1 || n > MAX_NAME {
        return None;
    }
    let v = vstd::slice::slice_subrange(b, s, e);
    let from = if v[0] == 42 {
        if n < 3 || v[1] != 46 || v[2] == 46 {
            return None;
        }
        1
    } else {
        if v[0] == 46 {
            return None;
        }
        0
    };
    proof {
        assert(v@.subrange(0, n as int) =~= v@);
    }
    if !syms_x(v, from, n, Tracked(bu)) {
        return None;
    }
    let m = undot_x(v, n);
    let k = key_x(None, v, 0, m, Tracked(bu));
    proof {
        assert(k@ =~= lower(undot(v@)));
    }
    Some(k)
}

/// `spec_gnames` from `g0`, each key put in the trie, or `None`.
fn gnames(b: &[u8], g0: usize, g1: usize, Tracked(bu): Tracked<&mut Budget>) -> (r: Option<Names>)
    requires
        g0 <= g1 <= b@.len() <= 0x100_0000,
        old(bu).n() >= 18 * (g1 - g0) + 2,
    ensures
        match r {
            None => spec_gnames(b@, g0 as int, g1 as int, Seq::empty()) is None,
            Some(n) => n.wf() && spec_gnames(b@, g0 as int, g1 as int, Seq::empty()) == Some(n@) && n.t.room() == 1 + 8 * (g1
                - g0),
        },
        0 <= old(bu).n() - final(bu).n() <= 18 * (g1 - g0) + 2,
        node_sized() ==> final(bu).asked() <= old(bu).asked() + NODE_BYTES * (1 + 8 * (g1 - g0)) + (g1 - g0),
{
    let room = 1 + 8 * (g1 - g0);
    let mut t = Trie::new(room, Tracked(bu));
    let mut i = g0;
    while i < g1
        invariant
            node_sized() ==> bu.asked() <= old(bu).asked() + NODE_BYTES * (1 + 8 * (g1 - g0)) + (i - g0),
            g0 <= i <= g1 <= b@.len() <= 0x100_0000,
            t.wf(),
            t.room() == room == 1 + 8 * (g1 - g0),
            t.size() <= 1 + 8 * (i - g0),
            old(bu).n() >= 18 * (g1 - g0) + 2,
            0 <= old(bu).n() - bu.n() <= room + 1 + 10 * (i - g0),
            spec_gnames(b@, g0 as int, g1 as int, Seq::empty()) == spec_gnames(b@, i as int, g1 as int, t@),
        decreases g1 - i,
    {
        proof {
            reveal_with_fuel(spec_gnames, 2);
        }
        tick(Tracked(bu), 1);
        let Some((tag, s, e)) = tlv(b, i) else { return None };
        if e > g1 {
            return None;
        }
        if let Some(k) = key_of(b, tag, s, e, Tracked(bu)) {
            Trie::insert(&mut t, k.as_slice(), Tracked(bu));
        }
        i = e;
    }
    Some(Names { t })
}

/// `spec_san_ext`.
fn san_ext(b: &[u8], i: usize) -> (r: Option<(usize, Option<(usize, usize)>)>)
    ensures
        match r {
            None => spec_san_ext(b@, i as int) is None,
            Some((e, None)) => spec_san_ext(b@, i as int) == Some((e as int, None::<(int, int)>)) && i < e <= b@.len(),
            Some((e, Some((v0, v1)))) => spec_san_ext(b@, i as int) == Some((e as int, Some((v0 as int, v1 as int)))) && i
                < e <= b@.len(),
        },
{
    let Some((s, e)) = ex(b, i, 0x30) else { return None };
    let Some((os, oe)) = ex(b, s, 0x06) else { return None };
    let p = skip_opt(b, oe, 0x01);
    let Some((v0, v1)) = ex(b, p, 0x04) else { return None };
    if oe - os == 3 && b[os] == 0x55 && b[os + 1] == 0x1d && b[os + 2] == 0x11 {
        Some((e, Some((v0, v1))))
    } else {
        Some((e, None))
    }
}

/// `spec_san` from `l0`: the range, one unit per extension.
fn san(b: &[u8], l0: usize, l1: usize, Tracked(bu): Tracked<&mut Budget>) -> (r: Option<(usize, usize)>)
    requires
        l0 <= l1 <= b@.len(),
        old(bu).n() >= l1 - l0,
    ensures
        match r {
            None => spec_san(b@, l0 as int, l1 as int, None) is None,
            Some((v0, v1)) => spec_san(b@, l0 as int, l1 as int, None) == Some((v0 as int, v1 as int)),
        },
        0 <= old(bu).n() - final(bu).n() <= l1 - l0,
        final(bu).asked() <= old(bu).asked(),
{
    let mut i = l0;
    let mut acc: Option<(usize, usize)> = None;
    while i < l1
        invariant
            bu.asked() <= old(bu).asked(),
            l0 <= i <= l1 <= b@.len(),
            old(bu).n() >= l1 - l0,
            0 <= old(bu).n() - bu.n() <= i - l0,
            spec_san(b@, l0 as int, l1 as int, None) == spec_san(b@, i as int, l1 as int, match acc {
                None => None,
                Some((v0, v1)) => Some((v0 as int, v1 as int)),
            }),
        decreases l1 - i,
    {
        proof {
            reveal_with_fuel(spec_san, 2);
        }
        tick(Tracked(bu), 1);
        let Some((e, v)) = san_ext(b, i) else { return None };
        if e > l1 {
            return None;
        }
        if v.is_some() {
            if acc.is_some() {
                return None;
            }
            acc = v;
        }
        i = e;
    }
    acc
}

/// `spec_end`.
fn end_x(b: &[u8], i: usize, tag: u8) -> (r: Option<usize>)
    ensures
        match r {
            None => spec_end(b@, Some(i as int), tag) is None,
            Some(e) => spec_end(b@, Some(i as int), tag) == Some(e as int),
        },
{
    match ex(b, i, tag) {
        Some((_, e)) => Some(e),
        None => None,
    }
}

/// `spec_exts_pos`.
#[verifier::spinoff_prover]
fn exts_pos(b: &[u8]) -> (r: Option<usize>)
    ensures
        match r {
            None => spec_exts_pos(b@) is None,
            Some(p) => spec_exts_pos(b@) == Some(p as int),
        },
{
    let Some((s, _)) = ex(b, 0, 0x30) else { return None };
    let Some((t0, _)) = ex(b, s, 0x30) else { return None };
    let p0 = skip_opt(b, t0, 0xa0);
    let Some(p1) = end_x(b, p0, 0x02) else { return None };
    let Some(p2) = end_x(b, p1, 0x30) else { return None };
    let Some(p3) = end_x(b, p2, 0x30) else { return None };
    let Some(p4) = end_x(b, p3, 0x30) else { return None };
    let Some(p5) = end_x(b, p4, 0x30) else { return None };
    let Some(p6) = end_x(b, p5, 0x30) else { return None };
    let p7 = skip_opt(b, p6, 0x81);
    Some(skip_opt(b, p7, 0x82))
}

/// `spec_san_range`.
fn san_range(b: &[u8], Tracked(bu): Tracked<&mut Budget>) -> (r: Option<(usize, usize)>)
    requires
        old(bu).n() >= b@.len(),
    ensures
        match r {
            None => spec_san_range(b@) is None,
            Some((g0, g1)) => spec_san_range(b@) == Some((g0 as int, g1 as int)) && 1 <= g0 <= g1 <= b@.len(),
        },
        0 <= old(bu).n() - final(bu).n() <= b@.len(),
        final(bu).asked() <= old(bu).asked(),
{
    let Some(p) = exts_pos(b) else { return None };
    let Some((x0, _)) = ex(b, p, 0xa3) else { return None };
    let Some((l0, l1)) = ex(b, x0, 0x30) else { return None };
    let Some((v0, v1)) = san(b, l0, l1, Tracked(bu)) else { return None };
    let Some((g0, g1)) = ex(b, v0, 0x30) else { return None };
    if g1 == v1 {
        Some((g0, g1))
    } else {
        None
    }
}

/// The names the certificate `b` is valid for, `None` when it has none; the work is linear in `b`.
pub fn names(b: &[u8], Tracked(bu): Tracked<&mut Budget>) -> (r: Option<Names>)
    requires
        b@.len() <= 0x100_0000,
        old(bu).n() >= 19 * b@.len() + 1,
    ensures
        match r {
            None => spec_names(b@).len() == 0,
            Some(n) => n.wf() && n@ == spec_names(b@) && n@.len() > 0 && n.mem() <= 12 + 96 * b@.len(),
        },
        0 <= old(bu).n() - final(bu).n() <= 19 * b@.len() + 1,
        node_sized() ==> final(bu).asked() <= old(bu).asked() + 97 * b@.len() + 12,
{
    proof {
        reveal(spec_names);
    }
    let Some((g0, g1)) = san_range(b, Tracked(bu)) else { return None };
    let Some(n) = gnames(b, g0, g1, Tracked(bu)) else { return None };
    if n.t.is_empty() {
        None
    } else {
        Some(n)
    }
}

/// `names`, with the bytes it reports on the budget counted on the meter.
pub fn names_on(b: &[u8], Tracked(bu): Tracked<&mut Budget>, Tracked(lv): Tracked<&mut Live>) -> (r: Option<Names>)
    requires
        b@.len() <= 0x100_0000,
        old(bu).n() >= 19 * b@.len() + 1,
    ensures
        match r {
            None => spec_names(b@).len() == 0,
            Some(n) => n.wf() && n@ == spec_names(b@) && n@.len() > 0 && n.mem() <= 12 + 96 * b@.len(),
        },
        0 <= old(bu).n() - final(bu).n() <= 19 * b@.len() + 1,
        node_sized() ==> within(*old(lv), *final(lv), 97 * b@.len() + 12, 97 * b@.len() + 12),
{
    let ghost a0 = bu.asked();
    let r = names(b, Tracked(bu));
    proof {
        Live::ask(lv, if bu.asked() >= a0 { (bu.asked() - a0) as nat } else { 0 });
    }
    r
}

/// `port_ok`.
fn port_ok_x(s: &[u8], i: usize, Tracked(bu): Tracked<&mut Budget>) -> (r: bool)
    requires
        i <= s@.len(),
        old(bu).n() >= s@.len() - i,
    ensures
        r == port_ok(s@, i as int),
        0 <= old(bu).n() - final(bu).n() <= s@.len() - i,
        final(bu).asked() <= old(bu).asked(),
{
    if i == s.len() {
        return true;
    }
    if s[i] != 58 {
        return false;
    }
    let mut k = i + 1;
    while k < s.len()
        invariant
            bu.asked() <= old(bu).asked(),
            i < k <= s@.len(),
            old(bu).n() >= s@.len() - i,
            bu.n() == old(bu).n() - (k - i - 1),
            forall|j: int| i < j < k ==> 48 <= #[trigger] s@[j] <= 57,
        decreases s@.len() - k,
    {
        tick(Tracked(bu), 1);
        if s[k] < 48 || s[k] > 57 {
            return false;
        }
        k += 1;
    }
    true
}

/// `ip_key(spec_gbytes(g))`: the key of the IPv6 address of groups `g`.
fn v6_key(g: &[u16; 8], Tracked(bu): Tracked<&mut Budget>) -> (r: Vec<u8>)
    requires
        old(bu).n() >= 8,
    ensures
        r@ == ip_key(spec_gbytes(gseq(*g, 8int))),
        old(bu).n() - final(bu).n() == 8,
        final(bu).asked() == old(bu).asked() + 17,
{
    proof {
        bu.ask(17);
    }
    let mut out: Vec<u8> = Vec::with_capacity(17);
    out.push(0);
    let mut k: usize = 0;
    let ghost all = ip_key(spec_gbytes(gseq(*g, 8int)));
    while k < 8
        invariant
            bu.asked() == old(bu).asked() + 17,
            k <= 8,
            old(bu).n() >= 8,
            bu.n() == old(bu).n() - k,
            all == ip_key(spec_gbytes(gseq(*g, 8int))),
            out@.len() == 1 + 2 * k,
            forall|j: int| 0 <= j < 1 + 2 * k ==> #[trigger] out@[j] == all[j],
        decreases 8 - k,
    {
        proof {
            let q = gseq(*g, 8int);
            let (a, b) = (2 * k as int, 2 * k as int + 1);
            assert(all[a + 1] == spec_gbytes(q)[a] && all[b + 1] == spec_gbytes(q)[b]);
            assert(a % 2 == 0 && a / 2 == k && b % 2 == 1 && b / 2 == k);
        }
        tick(Tracked(bu), 1);
        out.push((g[k] / 256) as u8);
        out.push((g[k] % 256) as u8);
        k += 1;
    }
    proof {
        assert(out@ =~= all);
    }
    out
}

/// What `Names::covers` ticks at most.
pub const C_COVERS: u64 = 0x4000;

impl Names {
    /// `covers_dns` of the host `s[0..e)` in lower case.
    fn covers_host(&self, s: &[u8], e: usize, Tracked(bu): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            e <= s@.len() <= MAX_AUTHORITY,
            old(bu).n() >= 19 * e + 8,
        ensures
            r == covers_dns(self@, lower(s@.subrange(0, e as int))),
            0 <= old(bu).n() - final(bu).n() <= 19 * e + 8,
            final(bu).asked() <= old(bu).asked() + 2 * e + 2,
    {
        let ghost h = lower(s@.subrange(0, e as int));
        let k = key_x(None, s, 0, e, Tracked(bu));
        proof {
            assert(k@ =~= h);
        }
        if self.t.has(k.as_slice(), Tracked(bu)) {
            return true;
        }
        let Some(d) = find(k.as_slice(), 0, e, 46, Tracked(bu)) else { return false };
        if d == 0 {
            return false;
        }
        let w = key_x(Some(42), s, d, e, Tracked(bu));
        proof {
            assert(w@ =~= seq![42u8] + h.subrange(d as int, h.len() as int));
        }
        self.t.has(w.as_slice(), Tracked(bu))
    }

    /// `covers`, in work linear in the authority alone, whatever the number of names.
    pub fn covers(&self, a: &[u8], Tracked(bu): Tracked<&mut Budget>) -> (r: bool)
        requires
            self.wf(),
            old(bu).n() >= C_COVERS,
        ensures
            r == covers(self@, a@),
            0 <= old(bu).n() - final(bu).n() <= C_COVERS,
            final(bu).asked() <= old(bu).asked() + 2 * MAX_AUTHORITY + 2,
    {
        proof {
            reveal(covers);
        }
        let n = a.len();
        if n == 0 || n > MAX_AUTHORITY {
            return false;
        }
        if a[0] == 91 {
            let Some(j) = find(a, 1, n, 93, Tracked(bu)) else { return false };
            if !port_ok_x(a, j + 1, Tracked(bu)) {
                return false;
            }
            let Some(g) = v6(a, 1, j, Tracked(bu)) else { return false };
            let k = v6_key(&g, Tracked(bu));
            return self.t.has(k.as_slice(), Tracked(bu));
        }
        let j = match find(a, 0, n, 58, Tracked(bu)) {
            Some(j) => j,
            None => n,
        };
        if !port_ok_x(a, j, Tracked(bu)) {
            return false;
        }
        if let Some(v) = v4(a, 0, j, Tracked(bu)) {
            let k = ip_key_x(v.as_slice(), 0, 4, Tracked(bu));
            proof {
                assert(v@.subrange(0, 4) =~= v@);
            }
            return self.t.has(k.as_slice(), Tracked(bu));
        }
        if !syms_x(a, 0, j, Tracked(bu)) {
            return false;
        }
        let m = undot_x(a, j);
        self.covers_host(a, m, Tracked(bu))
    }
}

} // verus!

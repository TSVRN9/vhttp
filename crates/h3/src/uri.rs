//! The `:scheme` and `:authority` values RFC 3986 §3.1 and §3.2 allow, and one automaton that decides both as their bytes
//! arrive (`UriS`), proved equal to them on the whole string (`theorem_uri`). RFC 9114 §4.1.2 makes a request with any
//! other value malformed ("invalid values for pseudo-header fields"); RFC 9110 §2.2 lets a server refuse it.
//! The grammars are read at their delimiters, which none of the parts before them can hold: the first `@` ends the userinfo,
//! `]` an IP literal, the first `:` a reg-name.
use vstd::prelude::*;

verus! {

// =============================================================================
// Bytes
// =============================================================================

pub open spec fn is_alpha(c: u8) -> bool {
    65 <= c <= 90 || 97 <= c <= 122  // rfc-quantity: c: a character of the :scheme value, matched against ALPHA (RFC 3986 §3.1)
}

pub open spec fn is_hex(c: u8) -> bool {
    crate::message::is_digit(c) || 65 <= c <= 70 || 97 <= c <= 102
}

/// RFC 3986 §2.3 `unreserved` or §2.2 `sub-delims`.
pub open spec fn plain_char(c: u8) -> bool {
    ||| is_alpha(c) || crate::message::is_digit(c) || c == 45 || c == 46 || c == 95 || c == 126  // - . _ ~
    ||| c == 33 || c == 36 || 38 <= c <= 44 || c == 59 || c == 61  // ! $ & ' ( ) * + , ; =
}

pub open spec fn scheme_char(c: u8) -> bool {
    is_alpha(c) || crate::message::is_digit(c) || c == 43 || c == 45 || c == 46  // rfc-quantity: c: a character of the :scheme value, matched against "+", "-" and "." (RFC 3986 §3.1)
}

fn alpha(c: u8) -> (r: bool)
    ensures
        r == is_alpha(c),
{
    65 <= c && c <= 90 || 97 <= c && c <= 122
}

fn digit(c: u8) -> (r: bool)
    ensures
        r == crate::message::is_digit(c),
{
    48 <= c && c <= 57
}

fn hex(c: u8) -> (r: bool)
    ensures
        r == is_hex(c),
{
    digit(c) || 65 <= c && c <= 70 || 97 <= c && c <= 102
}

fn plain(c: u8) -> (r: bool)
    ensures
        r == plain_char(c),
{
    alpha(c) || digit(c) || c == 45 || c == 46 || c == 95 || c == 126 || c == 33 || c == 36 || 38 <= c && c <= 44 || c == 59 || c == 61
}

fn schemed(c: u8) -> (r: bool)
    ensures
        r == scheme_char(c),
{
    alpha(c) || digit(c) || c == 43 || c == 45 || c == 46
}

// =============================================================================
// The grammars
// =============================================================================

// RFC 3986 §3.1:
//   scheme      = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )
#[verifier::opaque]
pub open spec fn rfc_scheme(s: Seq<u8>) -> bool {
    s.len() > 0 && is_alpha(s[0]) && scheme_chars(s)  // rfc-quantity: s: the :scheme pseudo-header field's value (RFC 9114 §4.3.1, RFC 3986 §3.1)
}

pub open spec fn scheme_chars(s: Seq<u8>) -> bool
    decreases s.len(),
{
    s.len() == 0 || scheme_char(s.last()) && scheme_chars(s.drop_last())  // rfc-quantity: s: the :scheme pseudo-header field's value (RFC 9114 §4.3.1, RFC 3986 §3.1)
}

/// Where the first `c` of `s` is, `s.len()` when there is none.
pub open spec fn find(s: Seq<u8>, c: u8) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        let k = find(s.drop_last(), c);
        if k < s.len() - 1 || s.last() == c {
            k
        } else {
            s.len() as int
        }
    }
}

/// The parts of `s` between its bytes `c`.
pub open spec fn fields(s: Seq<u8>, c: u8) -> Seq<Seq<u8>>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty().push(Seq::empty())
    } else {
        let f = fields(s.drop_last(), c);
        if s.last() == c {
            f.push(Seq::empty())
        } else {
            f.drop_last().push(f.last().push(s.last()))
        }
    }
}

pub open spec fn all_digits(s: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> crate::message::is_digit(#[trigger] s[i])
}

pub open spec fn all_hex(s: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> is_hex(#[trigger] s[i])
}

// RFC 3986 §2.1:
//   pct-encoded = "%" HEXDIG HEXDIG
/// Every `%` of `s` starts one.
pub open spec fn pct_ok(s: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < s.len() && #[trigger] s[i] == 37 ==> i + 2 < s.len() && is_hex(s[i + 1]) && is_hex(s[i + 2])
}

// RFC 3986 §3.2.2:
//   reg-name    = *( unreserved / pct-encoded / sub-delims )
/// `colon`: with `:` too, the userinfo of §3.2.1. An IPv4address is a reg-name by its bytes.
pub open spec fn reg_name(s: Seq<u8>, colon: bool) -> bool {
    pct_ok(s) && forall|i: int| 0 <= i < s.len() ==> reg_char(#[trigger] s[i], colon)
}

pub open spec fn reg_char(c: u8, colon: bool) -> bool {
    plain_char(c) || c == 37 || colon && c == 58
}

// RFC 3986 §3.2.2:
//   dec-octet   = DIGIT                 ; 0-9
//               / %x31-39 DIGIT         ; 10-99
//               / "1" 2DIGIT            ; 100-199
//               / "2" %x30-34 DIGIT     ; 200-249
//               / "25" %x30-35          ; 250-255
pub open spec fn dec_octet(s: Seq<u8>) -> bool {
    1 <= s.len() <= 3 && all_digits(s) && (s[0] == 48 ==> s.len() == 1) && crate::message::digits_val(s) <= 255
}

// RFC 3986 §3.2.2:
//   IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet
pub open spec fn ipv4(s: Seq<u8>) -> bool {
    let f = fields(s, 46);
    f.len() == 4 && forall|i: int| 0 <= i < f.len() ==> dec_octet(#[trigger] f[i])
}

// RFC 3986 §3.2.2:
//   h16         = 1*4HEXDIG
pub open spec fn h16(s: Seq<u8>) -> bool {
    1 <= s.len() <= 4 && all_hex(s)
}

/// How many 16-bit pieces the `:`-separated `s` holds, `None` when it is not made of them. The last may be an IPv4address,
/// two pieces, if `v4`.
pub open spec fn pieces(s: Seq<u8>, v4: bool) -> Option<nat> {
    let f = fields(s, 58);
    if s.len() == 0 {
        Some(0)
    } else if !(forall|i: int| 0 <= i < f.len() - 1 ==> h16(#[trigger] f[i])) {
        None
    } else if h16(f.last()) {
        Some(f.len())
    } else if v4 && ipv4(f.last()) {
        Some(f.len() + 1)
    } else {
        None
    }
}

/// Where the first `::` of `s` is, `s.len()` when there is none.
pub open spec fn find_gap(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() < 2 {
        s.len() as int
    } else {
        let k = find_gap(s.drop_last());
        if k < s.len() - 1 {
            k
        } else if s.last() == 58 && s[s.len() - 2] == 58 {
            s.len() - 2
        } else {
            s.len() as int
        }
    }
}

// RFC 3986 §3.2.2:
//   A 128-bit IPv6 address is divided into eight 16-bit pieces.  Each
//   piece is represented numerically in case-insensitive hexadecimal,
//   using one to four hexadecimal digits (leading zeroes are permitted).
/// Eight pieces, or one `::` with at most seven around it: each row of the section's `IPv6address` allows that many.
pub open spec fn ipv6(s: Seq<u8>) -> bool {
    let k = find_gap(s);
    if k < s.len() {
        pieces(s.take(k), false) matches Some(a) && pieces(s.skip(k + 2), true) matches Some(b) && a + b <= 7
    } else {
        pieces(s, true) == Some(8nat)
    }
}

// RFC 3986 §3.2.2:
//   IPvFuture  = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" )
pub open spec fn ipvfuture(s: Seq<u8>) -> bool {
    fut_of(s) == 4
}

/// How far `s` is into an IPvFuture: 0 empty, 1 its `v`, 2 digits after it, 3 the `.`, 4 whole, 5 none starts with `s`.
pub open spec fn fut_of(s: Seq<u8>) -> u8 {
    let k = find(s, 46);
    if s.len() == 0 {
        0
    } else if !((s[0] == 118 || s[0] == 86) && forall|i: int| 1 <= i < k ==> is_hex(#[trigger] s[i])) {
        5
    } else if k == s.len() {
        if k == 1 { 1 } else { 2 }
    } else if k >= 2 && forall|i: int| k < i < s.len() ==> plain_char(#[trigger] s[i]) || s[i] == 58 {
        if k + 1 == s.len() { 3 } else { 4 }
    } else {
        5
    }
}

// RFC 3986 §3.2.3:
//   port        = *DIGIT
/// `s` is `[ ":" port ]`.
pub open spec fn port_part(s: Seq<u8>) -> bool {
    s.len() == 0 || s[0] == 58 && forall|i: int| 1 <= i < s.len() ==> crate::message::is_digit(#[trigger] s[i])
}

// RFC 3986 §3.2.2:
//   host        = IP-literal / IPv4address / reg-name
// RFC 3986 §3.2.2:
//   IP-literal = "[" ( IPv6address / IPvFuture  ) "]"
/// `s` is `host [ ":" port ]`.
pub open spec fn host_port(s: Seq<u8>) -> bool {
    if s.len() > 0 && s[0] == 91 {
        let k = find(s, 93);
        k < s.len() && ip_literal(s.subrange(1, k)) && port_part(s.skip(k + 1))
    } else {
        let k = find(s, 58);
        reg_name(s.take(k), false) && port_part(s.skip(k))
    }
}

pub open spec fn ip_literal(s: Seq<u8>) -> bool {
    ipv6(s) || ipvfuture(s)
}

// RFC 3986 §3.2:
//   authority   = [ userinfo "@" ] host [ ":" port ]
#[verifier::opaque]
pub open spec fn rfc_authority(s: Seq<u8>) -> bool {
    let k = find(s, 64);
    if k < s.len() {
        reg_name(s.take(k), true) && host_port(s.skip(k + 1))
    } else {
        host_port(s)
    }
}

// =============================================================================
// Reading left to right
// =============================================================================

proof fn lemma_find(s: Seq<u8>, c: u8)
    ensures
        0 <= find(s, c) <= s.len(),
        find(s, c) < s.len() ==> s[find(s, c)] == c,
        forall|i: int| 0 <= i < find(s, c) ==> #[trigger] s[i] != c,
    decreases s.len(),
{
    if s.len() > 0 {
        let p = s.drop_last();
        lemma_find(p, c);
        assert forall|i: int| 0 <= i < find(s, c) implies #[trigger] s[i] != c by {
            if i < p.len() {
                assert(p[i] == s[i]);
            }
        }
    }
}

proof fn lemma_find_push(s: Seq<u8>, b: u8, c: u8)
    ensures
        find(s.push(b), c) == if find(s, c) < s.len() || b == c { find(s, c) } else { s.len() as int + 1 },
        0 <= find(s, c) <= s.len(),
{
    lemma_find(s, c);
    assert(s.push(b).drop_last() =~= s);
}

proof fn lemma_fields_push(s: Seq<u8>, b: u8, c: u8)
    ensures
        fields(s, c).len() >= 1,
        fields(s.push(b), c) == if b == c {
            fields(s, c).push(Seq::empty())
        } else {
            fields(s, c).drop_last().push(fields(s, c).last().push(b))
        },
    decreases s.len(),
{
    assert(s.push(b).drop_last() =~= s);
    if s.len() > 0 {
        lemma_fields_push(s.drop_last(), s.last(), c);
        assert(s.drop_last().push(s.last()) =~= s);
    }
}

proof fn lemma_gap_push(s: Seq<u8>, b: u8)
    ensures
        0 <= find_gap(s) <= s.len(),
        find_gap(s) < s.len() ==> find_gap(s) + 2 <= s.len(),
        find_gap(s.push(b)) == if find_gap(s) < s.len() {
            find_gap(s)
        } else if b == 58 && s.len() > 0 && s.last() == 58 {
            s.len() - 1
        } else {
            s.len() as int + 1
        },
    decreases s.len(),
{
    assert(s.push(b).drop_last() =~= s);
    if s.len() > 0 {
        lemma_gap_push(s.drop_last(), s.last());
        assert(s.drop_last().push(s.last()) =~= s);
    }
}

/// The percent-encoding so far: how many digits the last `%` still needs.
#[derive(Clone, Copy)]
pub struct RegS {
    pub ok: bool,
    pub need: u8,
}

pub open spec fn reg_init() -> RegS {
    RegS { ok: true, need: 0 }
}

pub open spec fn reg_step(s: RegS, c: u8, colon: bool) -> RegS {
    if s.need > 0 {
        RegS { ok: s.ok && is_hex(c), need: (s.need - 1) as u8 }
    } else {
        RegS { ok: s.ok && reg_char(c, colon), need: if c == 37 { 2 } else { 0 } }
    }
}

fn reg_push(s: RegS, c: u8, colon: bool) -> (r: RegS)
    ensures
        r == reg_step(s, c, colon),
{
    if s.need > 0 {
        let h = hex(c);
        RegS { ok: s.ok && h, need: s.need - 1 }
    } else {
        let p = plain(c) || c == 37 || colon && c == 58;
        RegS { ok: s.ok && p, need: if c == 37 { 2 } else { 0 } }
    }
}

/// Nothing in `t` keeps it from starting a reg-name.
pub open spec fn reg_pre(t: Seq<u8>, colon: bool) -> bool {
    &&& forall|i: int| 0 <= i < t.len() ==> reg_char(#[trigger] t[i], colon)
    &&& forall|i: int| 0 <= i < t.len() && #[trigger] t[i] == 37 ==> (i + 1 < t.len() ==> is_hex(t[i + 1])) && (i + 2 < t.len() ==> is_hex(t[i + 2]))
}

/// How many digits the last `%` of `t` still needs.
pub open spec fn need_of(t: Seq<u8>) -> u8 {
    if t.len() >= 1 && t[t.len() - 1] == 37 {
        2
    } else if t.len() >= 2 && t[t.len() - 2] == 37 {
        1
    } else {
        0
    }
}

pub open spec fn reg_inv(s: RegS, t: Seq<u8>, colon: bool) -> bool {
    s.ok == reg_pre(t, colon) && (s.ok ==> s.need == need_of(t))
}

pub open spec fn reg_done(s: RegS) -> bool {
    s.ok && s.need == 0
}

proof fn lemma_reg_done(s: RegS, t: Seq<u8>, colon: bool)
    requires
        reg_inv(s, t, colon),
    ensures
        reg_done(s) == reg_name(t, colon),
{
    if reg_name(t, colon) {
        assert(reg_pre(t, colon));
        if t.len() >= 1 {
            assert(t[t.len() - 1] != 37);
        }
        if t.len() >= 2 {
            assert(t[t.len() - 2] != 37);
        }
    }
    if reg_done(s) {
        assert forall|i: int| 0 <= i < t.len() && #[trigger] t[i] == 37 implies i + 2 < t.len() && is_hex(t[i + 1]) && is_hex(t[i + 2]) by {
            assert(i != t.len() - 1 && i != t.len() - 2);
        }
    }
}

proof fn lemma_reg_step(s: RegS, t: Seq<u8>, c: u8, colon: bool)
    requires
        reg_inv(s, t, colon),
    ensures
        reg_inv(reg_step(s, c, colon), t.push(c), colon),
{
    let u = t.push(c);
    let r = reg_step(s, c, colon);
    let n = t.len() as int;
    if reg_pre(u, colon) {
        assert forall|i: int| 0 <= i < n implies reg_char(#[trigger] t[i], colon) by {
            assert(u[i] == t[i]);
        }
        assert forall|i: int| 0 <= i < n && #[trigger] t[i] == 37 implies (i + 1 < n ==> is_hex(t[i + 1])) && (i + 2 < n ==> is_hex(t[i + 2])) by {
            assert(u[i] == t[i]);
            if i + 1 < n {
                assert(u[i + 1] == t[i + 1]);
            }
            if i + 2 < n {
                assert(u[i + 2] == t[i + 2]);
            }
        }
        assert(reg_pre(t, colon));
        assert(reg_char(u[n], colon));
        assert(u[n] == c);
        if s.need == 2 {
            let i = n - 1;
            assert(t[i] == 37 && u[i] == t[i]);
            assert(is_hex(u[i + 1]));
        } else if s.need == 1 {
            let i = n - 2;
            assert(t[i] == 37 && u[i] == t[i]);
            assert(is_hex(u[i + 2]));
        }
        assert(r.ok);
    }
    if r.ok {
        assert(reg_pre(t, colon));
        assert forall|i: int| 0 <= i < u.len() implies reg_char(#[trigger] u[i], colon) by {
            if i < n {
                assert(u[i] == t[i]);
            }
        }
        assert forall|i: int| 0 <= i < u.len() && #[trigger] u[i] == 37 implies (i + 1 < u.len() ==> is_hex(u[i + 1])) && (i + 2 < u.len()
            ==> is_hex(u[i + 2])) by {
            if i < n {
                assert(t[i] == 37);
                if i + 1 < n {
                    assert(u[i + 1] == t[i + 1]);
                }
                if i + 2 < n {
                    assert(u[i + 2] == t[i + 2]);
                }
                if n >= 2 && i == n - 2 {
                    assert(is_hex(t[i + 1]));
                    assert(t[n - 1] != 37);
                }
            }
        }
    }
}

/// An IPv4address so far: how many parts (5: more than 4), whether those before the last are octets, and the last part's length
/// (4: more than 3), digits, first byte and value.
#[derive(Clone, Copy)]
pub struct V4S {
    pub n: u8,
    pub ok: bool,
    pub len: u8,
    pub dig: bool,
    pub zero: bool,
    pub val: u16,
}

pub open spec fn v4_init() -> V4S {
    V4S { n: 1, ok: true, len: 0, dig: true, zero: false, val: 0 }
}

pub open spec fn v4_octet(s: V4S) -> bool {
    1 <= s.len <= 3 && s.dig && (s.zero ==> s.len == 1) && s.val <= 255
}

pub open spec fn v4_done(s: V4S) -> bool {
    s.n == 4 && s.ok && v4_octet(s)
}

pub open spec fn v4_step(s: V4S, c: u8) -> V4S {
    if c == 46 {
        V4S { n: if s.n < 5 { (s.n + 1) as u8 } else { 5 }, ok: s.ok && v4_octet(s), len: 0, dig: true, zero: false, val: 0 }
    } else {
        V4S {
            n: s.n,
            ok: s.ok,
            len: if s.len < 4 { (s.len + 1) as u8 } else { 4 },
            dig: s.dig && crate::message::is_digit(c),
            zero: if s.len == 0 { c == 48 } else { s.zero },
            val: if s.len < 3 && s.val < 100 && crate::message::is_digit(c) { (s.val * 10 + (c - 48)) as u16 } else { s.val },
        }
    }
}

fn v4_oct(s: V4S) -> (r: bool)
    ensures
        r == v4_octet(s),
{
    1 <= s.len && s.len <= 3 && s.dig && (!s.zero || s.len == 1) && s.val <= 255
}

fn v4_push(s: V4S, c: u8) -> (r: V4S)
    ensures
        r == v4_step(s, c),
{
    if c == 46 {
        let o = v4_oct(s);
        V4S { n: if s.n < 5 { s.n + 1 } else { 5 }, ok: s.ok && o, len: 0, dig: true, zero: false, val: 0 }
    } else {
        let d = digit(c);
        V4S {
            n: s.n,
            ok: s.ok,
            len: if s.len < 4 { s.len + 1 } else { 4 },
            dig: s.dig && d,
            zero: if s.len == 0 { c == 48 } else { s.zero },
            val: if s.len < 3 && s.val < 100 && d { s.val * 10 + (c - 48) as u16 } else { s.val },
        }
    }
}

pub open spec fn capped(n: nat, m: nat) -> nat {
    if n < m { n } else { m }
}

/// The last part `p` as `V4S` holds it.
pub open spec fn v4_part(s: V4S, p: Seq<u8>) -> bool {
    &&& s.len == capped(p.len(), 4)
    &&& s.dig == all_digits(p)
    &&& s.zero == (p.len() > 0 && p[0] == 48)
    &&& s.dig && p.len() <= 3 ==> s.val == crate::message::digits_val(p) && (p.len() == 0 ==> s.val == 0) && (p.len() == 1 ==> s.val < 10) && (p.len() == 2 ==> s.val
        < 100) && s.val < 1000
}

pub open spec fn v4_inv(s: V4S, t: Seq<u8>) -> bool {
    let f = fields(t, 46);
    &&& s.n == capped(f.len(), 5)
    &&& s.ok == (forall|i: int| 0 <= i < f.len() - 1 ==> dec_octet(#[trigger] f[i]))
    &&& v4_part(s, f.last())
}

proof fn lemma_v4_part(s: V4S, p: Seq<u8>, c: u8)
    requires
        v4_part(s, p),
        c != 46,
    ensures
        v4_part(v4_step(s, c), p.push(c)),
{
    let q = p.push(c);
    assert(q.drop_last() =~= p);
    assert(crate::message::digits_val(q) == crate::message::digits_val(p) * 10 + if crate::message::is_digit(c) { (c - 48) as int } else { 0 });
    if all_digits(q) {
        assert forall|i: int| 0 <= i < p.len() implies crate::message::is_digit(#[trigger] p[i]) by {
            assert(q[i] == p[i]);
        }
        assert(crate::message::is_digit(q[p.len() as int]));
    }
    if p.len() > 0 {
        assert(q[0] == p[0]);
    }
}

proof fn lemma_v4_step(s: V4S, t: Seq<u8>, c: u8)
    requires
        v4_inv(s, t),
    ensures
        v4_inv(v4_step(s, c), t.push(c)),
{
    let (f, g) = (fields(t, 46), fields(t.push(c), 46));
    lemma_fields_push(t, c, 46);
    if c == 46 {
        assert(v4_octet(s) == dec_octet(f.last()));
        assert forall|i: int| 0 <= i < f.len() implies #[trigger] g[i] == f[i] by {}
        if s.ok && v4_octet(s) {
            assert forall|i: int| 0 <= i < g.len() - 1 implies dec_octet(#[trigger] g[i]) by {
                assert(g[i] == f[i]);
            }
        }
        if forall|i: int| 0 <= i < g.len() - 1 ==> dec_octet(#[trigger] g[i]) {
            assert forall|i: int| 0 <= i < f.len() - 1 implies dec_octet(#[trigger] f[i]) by {
                assert(g[i] == f[i]);
            }
            assert(dec_octet(g[f.len() - 1]));
        }
        reveal_with_fuel(crate::message::digits_val, 1);
    } else {
        lemma_v4_part(s, f.last(), c);
        lemma_same_front(f, g);
        assert(s.ok == forall|i: int| 0 <= i < g.len() - 1 ==> dec_octet(#[trigger] g[i])) by {
            if s.ok {
                assert forall|i: int| 0 <= i < g.len() - 1 implies dec_octet(#[trigger] g[i]) by {
                    assert(g[i] == f[i]);
                }
            } else {
                let i = choose|i: int| 0 <= i < f.len() - 1 && !dec_octet(#[trigger] f[i]);
                assert(!dec_octet(g[i]));
            }
        }
    }
}

proof fn lemma_same_front(f: Seq<Seq<u8>>, g: Seq<Seq<u8>>)
    requires
        f.len() >= 1,
        exists|x: Seq<u8>| g == #[trigger] f.drop_last().push(x),
    ensures
        forall|i: int| 0 <= i < f.len() - 1 ==> #[trigger] g[i] == f[i],
        forall|i: int| 0 <= i < f.len() - 1 ==> #[trigger] f[i] == g[i],
{
    assert forall|i: int| 0 <= i < f.len() - 1 implies #[trigger] g[i] == f[i] by {
        assert(f.drop_last()[i] == f[i]);
    }
}

proof fn lemma_v4_done(s: V4S, t: Seq<u8>)
    requires
        v4_inv(s, t),
    ensures
        v4_done(s) == ipv4(t),
{
    let f = fields(t, 46);
    assert(v4_octet(s) == dec_octet(f.last()));
    if v4_done(s) {
        assert forall|i: int| 0 <= i < f.len() implies dec_octet(#[trigger] f[i]) by {
            if i == f.len() - 1 {
                assert(f[i] == f.last());
            }
        }
    }
    if ipv4(t) {
        assert(dec_octet(f[f.len() - 1]));
    }
}

/// The 16-bit pieces so far: how many `:`-separated parts (9: more than 8), whether those before the last are h16s, and the
/// last part's length (5: more than 4) and digits, or what it is as an IPv4address.
#[derive(Clone, Copy)]
pub struct PieceS {
    pub empty: bool,
    pub n: u8,
    pub ok: bool,
    pub len: u8,
    pub hex: bool,
    pub v4: V4S,
}

pub open spec fn piece_init() -> PieceS {
    PieceS { empty: true, n: 1, ok: true, len: 0, hex: true, v4: v4_init() }
}

pub open spec fn piece_h16(s: PieceS) -> bool {
    1 <= s.len <= 4 && s.hex
}

/// `pieces` read off the state: 10 for none, and for more than 8.
pub open spec fn piece_count(s: PieceS, v4: bool) -> u8 {
    if s.empty {
        0
    } else if !s.ok || s.n > 8 {
        10
    } else if piece_h16(s) {
        s.n
    } else if v4 && v4_done(s.v4) && s.n < 8 {
        (s.n + 1) as u8
    } else {
        10
    }
}

pub open spec fn piece_step(s: PieceS, c: u8) -> PieceS {
    if c == 58 {
        PieceS { empty: false, n: if s.n < 9 { (s.n + 1) as u8 } else { 9 }, ok: s.ok && piece_h16(s), len: 0, hex: true, v4: v4_init() }
    } else {
        PieceS { empty: false, n: s.n, ok: s.ok, len: if s.len < 5 { (s.len + 1) as u8 } else { 5 }, hex: s.hex && is_hex(c), v4: v4_step(s.v4, c) }
    }
}

fn piece_counted(s: PieceS, v4: bool) -> (r: u8)
    ensures
        r == piece_count(s, v4),
{
    if s.empty {
        0
    } else if !s.ok || s.n > 8 {
        10
    } else if 1 <= s.len && s.len <= 4 && s.hex {
        s.n
    } else {
        let o = v4_oct(s.v4);
        if v4 && s.v4.n == 4 && s.v4.ok && o && s.n < 8 {
            s.n + 1
        } else {
            10
        }
    }
}

fn piece_push(s: PieceS, c: u8) -> (r: PieceS)
    ensures
        r == piece_step(s, c),
{
    if c == 58 {
        let h = 1 <= s.len && s.len <= 4 && s.hex;
        PieceS {
            empty: false,
            n: if s.n < 9 { s.n + 1 } else { 9 },
            ok: s.ok && h,
            len: 0,
            hex: true,
            v4: V4S { n: 1, ok: true, len: 0, dig: true, zero: false, val: 0 },
        }
    } else {
        let h = hex(c);
        PieceS { empty: false, n: s.n, ok: s.ok, len: if s.len < 5 { s.len + 1 } else { 5 }, hex: s.hex && h, v4: v4_push(s.v4, c) }
    }
}

pub open spec fn piece_inv(s: PieceS, t: Seq<u8>) -> bool {
    let f = fields(t, 58);
    &&& s.empty == (t.len() == 0)
    &&& s.n == capped(f.len(), 9)
    &&& s.ok == (forall|i: int| 0 <= i < f.len() - 1 ==> h16(#[trigger] f[i]))
    &&& s.len == capped(f.last().len(), 5)
    &&& s.hex == all_hex(f.last())
    &&& v4_inv(s.v4, f.last())
}

/// `pieces`, as `piece_count` tells it.
pub open spec fn count_of(p: Option<nat>) -> u8 {
    match p {
        Some(n) if n <= 8 => n as u8,
        _ => 10,
    }
}

proof fn lemma_piece_count(s: PieceS, t: Seq<u8>, v4: bool)
    requires
        piece_inv(s, t),
    ensures
        piece_count(s, v4) == count_of(pieces(t, v4)),
{
    lemma_v4_done(s.v4, fields(t, 58).last());
    if t.len() > 0 {
        lemma_fields_push(t.drop_last(), t.last(), 58);
        assert(t.drop_last().push(t.last()) =~= t);
        assert(fields(t, 58).len() >= 1);
    }
}

proof fn lemma_empty_parts()
    ensures
        v4_inv(v4_init(), Seq::empty()),
        piece_inv(piece_init(), Seq::empty()),
{
    let e = Seq::<u8>::empty();
    assert(fields(e, 46) =~= Seq::empty().push(e));
    assert(fields(e, 58) =~= Seq::empty().push(e));
    assert(fields(e, 46).last() == e && fields(e, 58).last() == e);
    assert(crate::message::digits_val(e) == 0);
}

proof fn lemma_piece_step(s: PieceS, t: Seq<u8>, c: u8)
    requires
        piece_inv(s, t),
    ensures
        piece_inv(piece_step(s, c), t.push(c)),
{
    let (f, g) = (fields(t, 58), fields(t.push(c), 58));
    lemma_fields_push(t, c, 58);
    if c == 58 {
        lemma_empty_parts();
        assert(piece_h16(s) == h16(f.last()));
        assert forall|i: int| 0 <= i < f.len() implies #[trigger] g[i] == f[i] by {}
        if s.ok && piece_h16(s) {
            assert forall|i: int| 0 <= i < g.len() - 1 implies h16(#[trigger] g[i]) by {
                assert(g[i] == f[i]);
            }
        }
        if forall|i: int| 0 <= i < g.len() - 1 ==> h16(#[trigger] g[i]) {
            assert forall|i: int| 0 <= i < f.len() - 1 implies h16(#[trigger] f[i]) by {
                assert(g[i] == f[i]);
            }
            assert(h16(g[f.len() - 1]));
        }
    } else {
        let (p, q) = (f.last(), g.last());
        assert(q == p.push(c));
        lemma_v4_step(s.v4, p, c);
        lemma_same_front(f, g);
        if all_hex(q) {
            assert forall|i: int| 0 <= i < p.len() implies is_hex(#[trigger] p[i]) by {
                assert(q[i] == p[i]);
            }
            assert(is_hex(q[p.len() as int]));
        }
        assert(s.ok == forall|i: int| 0 <= i < g.len() - 1 ==> h16(#[trigger] g[i])) by {
            if s.ok {
                assert forall|i: int| 0 <= i < g.len() - 1 implies h16(#[trigger] g[i]) by {
                    assert(g[i] == f[i]);
                }
            } else {
                let i = choose|i: int| 0 <= i < f.len() - 1 && !h16(#[trigger] f[i]);
                assert(!h16(g[i]));
            }
        }
    }
}

/// An IP literal so far, without its brackets: whether its `::` was read and the pieces before it (`left`), the pieces since;
/// whether the last byte is a `:`, and the pieces before that (`at`); and `fut_of`.
#[derive(Clone, Copy)]
pub struct IpS {
    pub gap: bool,
    pub left: u8,
    pub colon: bool,
    pub at: u8,
    pub p: PieceS,
    pub fut: u8,
}

pub open spec fn ip_init() -> IpS {
    IpS { gap: false, left: 0, colon: false, at: 0, p: piece_init(), fut: 0 }
}

pub open spec fn fut_step(f: u8, c: u8) -> u8 {
    if f == 0 {
        if c == 118 || c == 86 { 1 } else { 5 }
    } else if f == 1 {
        if is_hex(c) { 2 } else { 5 }
    } else if f == 2 {
        if c == 46 { 3 } else if is_hex(c) { 2 } else { 5 }
    } else if f == 3 || f == 4 {
        if plain_char(c) || c == 58 { 4 } else { 5 }
    } else {
        5
    }
}

fn fut_push(f: u8, c: u8) -> (r: u8)
    ensures
        r == fut_step(f, c),
{
    let h = hex(c);
    let p = plain(c);
    if f == 0 {
        if c == 118 || c == 86 { 1 } else { 5 }
    } else if f == 1 {
        if h { 2 } else { 5 }
    } else if f == 2 {
        if c == 46 { 3 } else if h { 2 } else { 5 }
    } else if f == 3 || f == 4 {
        if p || c == 58 { 4 } else { 5 }
    } else {
        5
    }
}

pub open spec fn ip_step(s: IpS, c: u8) -> IpS {
    let fut = fut_step(s.fut, c);
    if !s.gap && s.colon && c == 58 {
        IpS { gap: true, left: s.at, colon: true, at: 0, p: piece_init(), fut }
    } else {
        IpS { gap: s.gap, left: s.left, colon: c == 58, at: if c == 58 { piece_count(s.p, false) } else { s.at }, p: piece_step(s.p, c), fut }
    }
}

pub open spec fn ip_done(s: IpS) -> bool {
    ||| s.fut == 4
    ||| if s.gap {
        s.left + piece_count(s.p, true) <= 7
    } else {
        piece_count(s.p, true) == 8
    }
}

fn ip_push(s: IpS, c: u8) -> (r: IpS)
    ensures
        r == ip_step(s, c),
{
    let fut = fut_push(s.fut, c);
    if !s.gap && s.colon && c == 58 {
        IpS {
            gap: true,
            left: s.at,
            colon: true,
            at: 0,
            p: PieceS { empty: true, n: 1, ok: true, len: 0, hex: true, v4: V4S { n: 1, ok: true, len: 0, dig: true, zero: false, val: 0 } },
            fut,
        }
    } else {
        let at = if c == 58 { piece_counted(s.p, false) } else { s.at };
        IpS { gap: s.gap, left: s.left, colon: c == 58, at, p: piece_push(s.p, c), fut }
    }
}

fn ip_whole(s: &IpS) -> (r: bool)
    ensures
        r == ip_done(*s),
{
    let n = piece_counted(s.p, true);
    s.fut == 4 || if s.gap {
        s.left <= 7 && n <= 7 - s.left
    } else {
        n == 8
    }
}

pub open spec fn ip_inv(s: IpS, t: Seq<u8>) -> bool {
    let k = find_gap(t);
    &&& s.gap == (k < t.len())
    &&& s.gap ==> piece_inv(s.p, t.skip(k + 2)) && s.left == count_of(pieces(t.take(k), false))
    &&& !s.gap ==> piece_inv(s.p, t)
    &&& s.colon == (t.len() > 0 && t.last() == 58)
    &&& !s.gap && s.colon ==> s.at == count_of(pieces(t.drop_last(), false))
    &&& s.fut == fut_of(t)
}

proof fn lemma_ip_init()
    ensures
        ip_inv(ip_init(), Seq::empty()),
{
    lemma_empty_parts();
}

proof fn lemma_fut_step(t: Seq<u8>, c: u8)
    ensures
        fut_of(t.push(c)) == fut_step(fut_of(t), c),
{
    let u = t.push(c);
    let (k, j) = (find(t, 46), find(u, 46));
    lemma_find(t, 46);
    lemma_find(u, 46);
    lemma_find_push(t, c, 46);
    if t.len() > 0 {
        assert(u[0] == t[0]);
        assert(forall|i: int| 0 <= i < t.len() ==> #[trigger] u[i] == t[i]);
        assert(forall|i: int| 0 <= i < t.len() ==> #[trigger] t[i] == u[i]);
        assert(u[t.len() as int] == c);
        if fut_of(t) == 5 {
            if !(t[0] == 118 || t[0] == 86) {
            } else if !(forall|i: int| 1 <= i < k ==> is_hex(#[trigger] t[i])) {
                let i = choose|i: int| 1 <= i < k && !is_hex(#[trigger] t[i]);
                assert(!is_hex(u[i]));
            } else {
                assert(k < t.len());
                if k >= 2 {
                    let i = choose|i: int| k < i < t.len() && !(plain_char(#[trigger] t[i]) || t[i] == 58);
                    assert(!(plain_char(u[i]) || u[i] == 58));
                }
            }
        }
    }
}

proof fn lemma_ip_step(s: IpS, t: Seq<u8>, c: u8)
    requires
        ip_inv(s, t),
    ensures
        ip_inv(ip_step(s, c), t.push(c)),
{
    let u = t.push(c);
    let k = find_gap(t);
    lemma_gap_push(t, c);
    lemma_fut_step(t, c);
    assert(u.drop_last() =~= t);
    if s.gap {
        assert(u.skip(k + 2) =~= t.skip(k + 2).push(c));
        assert(u.take(k) =~= t.take(k));
        lemma_piece_step(s.p, t.skip(k + 2), c);
    } else if s.colon && c == 58 {
        lemma_empty_parts();
        let j = t.len() - 1;
        assert(u.skip(j + 2) =~= Seq::empty());
        assert(u.take(j) =~= t.drop_last());
    } else {
        lemma_piece_step(s.p, t, c);
        lemma_piece_count(s.p, t, false);
    }
}

proof fn lemma_ip_done(s: IpS, t: Seq<u8>)
    requires
        ip_inv(s, t),
    ensures
        ip_done(s) == ip_literal(t),
{
    let k = find_gap(t);
    if s.gap {
        lemma_piece_count(s.p, t.skip(k + 2), true);
    } else {
        lemma_piece_count(s.p, t, true);
    }
}

/// Where a `host [ ":" port ]` is read: nothing yet.
pub const HP_NONE: u8 = 0;

/// In a reg-name.
pub const HP_NAME: u8 = 1;

/// In an IP literal's brackets.
pub const HP_IP: u8 = 2;

/// In the port.
pub const HP_PORT: u8 = 3;

/// After an IP literal.
pub const HP_END: u8 = 4;

/// Nothing that starts so is one.
pub const HP_BAD: u8 = 5;

#[derive(Clone, Copy)]
pub struct HostS {
    pub m: u8,
    pub nm: RegS,
    pub ip: IpS,
}

pub open spec fn host_init() -> HostS {
    HostS { m: HP_NONE, nm: reg_init(), ip: ip_init() }
}

pub open spec fn host_step(s: HostS, c: u8) -> HostS {
    if s.m == HP_IP {
        if c == 93 {
            HostS { m: if ip_done(s.ip) { HP_END } else { HP_BAD }, ..s }
        } else {
            HostS { ip: ip_step(s.ip, c), ..s }
        }
    } else if s.m == HP_PORT {
        HostS { m: if crate::message::is_digit(c) { HP_PORT } else { HP_BAD }, ..s }
    } else if s.m == HP_END {
        HostS { m: if c == 58 { HP_PORT } else { HP_BAD }, ..s }
    } else if s.m == HP_BAD {
        s
    } else if s.m == HP_NONE && c == 91 {
        HostS { m: HP_IP, ..s }
    } else if c == 58 {
        HostS { m: if reg_done(s.nm) { HP_PORT } else { HP_BAD }, ..s }
    } else {
        HostS { m: HP_NAME, nm: reg_step(s.nm, c, false), ..s }
    }
}

pub open spec fn host_done(s: HostS) -> bool {
    s.m == HP_NONE || s.m == HP_NAME && reg_done(s.nm) || s.m == HP_PORT || s.m == HP_END
}

fn host_push(s: &mut HostS, c: u8)
    ensures
        *final(s) == host_step(*old(s), c),
{
    if s.m == HP_IP {
        if c == 93 {
            let d = ip_whole(&s.ip);
            s.m = if d { HP_END } else { HP_BAD };
        } else {
            s.ip = ip_push(s.ip, c);
        }
    } else if s.m == HP_PORT {
        let d = digit(c);
        s.m = if d { HP_PORT } else { HP_BAD };
    } else if s.m == HP_END {
        s.m = if c == 58 { HP_PORT } else { HP_BAD };
    } else if s.m == HP_BAD {
    } else if s.m == HP_NONE && c == 91 {
        s.m = HP_IP;
    } else if c == 58 {
        s.m = if s.nm.ok && s.nm.need == 0 { HP_PORT } else { HP_BAD };
    } else {
        s.m = HP_NAME;
        s.nm = reg_push(s.nm, c, false);
    }
}

pub open spec fn host_inv(s: HostS, t: Seq<u8>) -> bool {
    if t.len() == 0 {
        s == host_init()
    } else if t[0] == 91 {
        let k = find(t, 93);
        if k == t.len() {
            s.m == HP_IP && ip_inv(s.ip, t.skip(1))
        } else if ip_literal(t.subrange(1, k)) && port_part(t.skip(k + 1)) {
            s.m == if k + 1 == t.len() { HP_END } else { HP_PORT }
        } else {
            s.m == HP_BAD
        }
    } else {
        let k = find(t, 58);
        if k == t.len() {
            s.m == HP_NAME && reg_inv(s.nm, t, false)
        } else if reg_name(t.take(k), false) && port_part(t.skip(k)) {
            s.m == HP_PORT
        } else {
            s.m == HP_BAD
        }
    }
}

proof fn lemma_port_push(p: Seq<u8>, c: u8)
    ensures
        port_part(p.push(c)) == (port_part(p) && if p.len() == 0 { c == 58 } else { crate::message::is_digit(c) }),
{
    let q = p.push(c);
    if p.len() > 0 {
        assert(q[0] == p[0]);
        if port_part(q) {
            assert forall|i: int| 1 <= i < p.len() implies crate::message::is_digit(#[trigger] p[i]) by {
                assert(q[i] == p[i]);
            }
            assert(crate::message::is_digit(q[p.len() as int]));
        }
    }
}

proof fn lemma_host_step(s: HostS, t: Seq<u8>, c: u8)
    requires
        host_inv(s, t),
    ensures
        host_inv(host_step(s, c), t.push(c)),
{
    let u = t.push(c);
    if t.len() > 0 {
        assert(u[0] == t[0]);
    }
    if u[0] == 91 {
        let k = find(t, 93);
        lemma_find(t, 93);
        lemma_find_push(t, c, 93);
        if t.len() == 0 {
            lemma_ip_init();
            assert(u.skip(1) =~= Seq::empty());
        } else if k == t.len() {
            if c == 93 {
                lemma_ip_done(s.ip, t.skip(1));
                assert(u.subrange(1, k) =~= t.skip(1));
                assert(u.skip(k + 1) =~= Seq::empty());
            } else {
                lemma_ip_step(s.ip, t.skip(1), c);
                assert(u.skip(1) =~= t.skip(1).push(c));
            }
        } else {
            assert(k >= 1);
            assert(u.subrange(1, k) =~= t.subrange(1, k));
            assert(u.skip(k + 1) =~= t.skip(k + 1).push(c));
            lemma_port_push(t.skip(k + 1), c);
        }
    } else {
        let k = find(t, 58);
        lemma_find(t, 58);
        lemma_find_push(t, c, 58);
        if k == t.len() {
            if c == 58 {
                lemma_reg_done(s.nm, t, false);
                assert(u.take(k) =~= t);
                assert(u.skip(k) =~= Seq::empty().push(c));
            } else {
                lemma_reg_step(s.nm, t, c, false);
            }
        } else {
            assert(u.take(k) =~= t.take(k));
            assert(u.skip(k) =~= t.skip(k).push(c));
            lemma_port_push(t.skip(k), c);
        }
    }
}

proof fn lemma_host_done(s: HostS, t: Seq<u8>)
    requires
        host_inv(s, t),
    ensures
        host_done(s) == host_port(t),
{
    lemma_find(t, 93);
    lemma_find(t, 58);
    if t.len() == 0 {
        assert(t.take(0) =~= Seq::empty());
        assert(t.skip(0) =~= Seq::empty());
    } else if t[0] != 91 && find(t, 58) == t.len() {
        assert(t.take(t.len() as int) =~= t);
        assert(t.skip(t.len() as int) =~= Seq::empty());
        lemma_reg_done(s.nm, t, false);
    }
}

/// A value read as a scheme and as an authority at once.
#[derive(Clone, Copy)]
pub struct UriS {
    /// Nothing read yet.
    pub empty: bool,
    /// The bytes so far start a scheme.
    pub scheme: bool,
    /// An `@` was read; `user`: what was before it, or all so far, as userinfo.
    pub at: bool,
    pub user: RegS,
    /// What came since the `@`, or all so far.
    pub host: HostS,
}

pub open spec fn uri_init() -> UriS {
    UriS { empty: true, scheme: true, at: false, user: reg_init(), host: host_init() }
}

pub open spec fn uri_step(s: UriS, c: u8) -> UriS {
    UriS {
        empty: false,
        scheme: s.scheme && if s.empty { is_alpha(c) } else { scheme_char(c) },
        at: s.at || c == 64,
        user: if s.at || c == 64 { s.user } else { reg_step(s.user, c, true) },
        host: if !s.at && c == 64 { host_init() } else { host_step(s.host, c) },
    }
}

pub open spec fn uri_run(q: Seq<u8>) -> UriS
    decreases q.len(),
{
    if q.len() == 0 {
        uri_init()
    } else {
        uri_step(uri_run(q.drop_last()), q.last())
    }
}

pub open spec fn uri_scheme(s: UriS) -> bool {
    !s.empty && s.scheme
}

pub open spec fn uri_authority(s: UriS) -> bool {
    host_done(s.host) && (s.at ==> reg_done(s.user))
}

pub open spec fn uri_inv(s: UriS, t: Seq<u8>) -> bool {
    let k = find(t, 64);
    &&& s.empty == (t.len() == 0)
    &&& s.scheme == (t.len() == 0 || rfc_scheme(t))
    &&& s.at == (k < t.len())
    &&& reg_inv(s.user, t.take(k), true)
    &&& host_inv(s.host, if s.at { t.skip(k + 1) } else { t })
}

proof fn lemma_uri_inv(q: Seq<u8>)
    ensures
        uri_inv(uri_run(q), q),
    decreases q.len(),
{
    if q.len() == 0 {
        assert(q.take(0) =~= Seq::empty());
    } else {
        let (t, c) = (q.drop_last(), q.last());
        let s = uri_run(t);
        lemma_uri_inv(t);
        assert(t.push(c) =~= q);
        lemma_find(t, 64);
        lemma_find_push(t, c, 64);
        let k = find(t, 64);
        reveal(rfc_scheme);
        assert(uri_step(s, c).scheme == rfc_scheme(q)) by {
            assert(q.drop_last() =~= t && q.last() == c);
            assert(scheme_chars(q) == (scheme_char(c) && scheme_chars(t)));
            if t.len() > 0 {
                assert(q[0] == t[0]);
            } else {
                assert(q[0] == c);
                assert(scheme_chars(t));
            }
        }
        if k < t.len() {
            assert(q.take(k) =~= t.take(k));
            assert(q.skip(k + 1) =~= t.skip(k + 1).push(c));
            lemma_host_step(s.host, t.skip(k + 1), c);
        } else if c == 64 {
            assert(q.take(k) =~= t.take(k));
            assert(q.skip(k + 1) =~= Seq::empty());
        } else {
            assert(t.take(k) =~= t);
            assert(q.take(k + 1) =~= q);
            lemma_reg_step(s.user, t, c, true);
            lemma_host_step(s.host, t, c);
        }
    }
}

/// The automaton decides both grammars.
pub proof fn theorem_uri(q: Seq<u8>)
    ensures
        uri_scheme(uri_run(q)) == rfc_scheme(q),
        uri_authority(uri_run(q)) == rfc_authority(q),
{
    reveal(rfc_authority);
    reveal(rfc_scheme);
    lemma_uri_inv(q);
    lemma_find(q, 64);
    let s = uri_run(q);
    let k = find(q, 64);
    lemma_reg_done(s.user, q.take(k), true);
    lemma_host_done(s.host, if s.at { q.skip(k + 1) } else { q });
}

/// The automaton as other modules hold it: the field is private, so that their queries see neither its parts nor the grammars.
#[derive(Clone, Copy)]
pub struct Uri {
    s: UriS,
}

/// `u` has read `q`.
pub closed spec fn uri_ok(u: Uri, q: Seq<u8>) -> bool {
    u.s == uri_run(q)
}

pub fn uri_new() -> (r: Uri)
    ensures
        uri_ok(r, Seq::empty()),
{
    Uri { s: uri_zero() }
}

fn uri_zero() -> (r: UriS)
    ensures
        r == uri_init(),
{
    let nm = RegS { ok: true, need: 0 };
    let v4 = V4S { n: 1, ok: true, len: 0, dig: true, zero: false, val: 0 };
    let p = PieceS { empty: true, n: 1, ok: true, len: 0, hex: true, v4 };
    let ip = IpS { gap: false, left: 0, colon: false, at: 0, p, fut: 0 };
    UriS { empty: true, scheme: true, at: false, user: nm, host: HostS { m: HP_NONE, nm, ip } }
}

pub fn uri_push(u: &mut Uri, c: u8, Ghost(q): Ghost<Seq<u8>>)
    requires
        uri_ok(*old(u), q),
    ensures
        uri_ok(*final(u), q.push(c)),
{
    uri_next(&mut u.s, c);
    proof {
        assert(q.push(c).drop_last() =~= q);
    }
}

fn uri_next(s: &mut UriS, c: u8)
    ensures
        *final(s) == uri_step(*old(s), c),
{
    let k = if s.empty { alpha(c) } else { schemed(c) };
    s.scheme = s.scheme && k;
    s.empty = false;
    if s.at {
        host_push(&mut s.host, c);
    } else if c == 64 {
        s.at = true;
        s.host = uri_zero().host;
    } else {
        s.user = reg_push(s.user, c, true);
        host_push(&mut s.host, c);
    }
}

pub fn uri_is_scheme(u: &Uri, Ghost(q): Ghost<Seq<u8>>) -> (r: bool)
    requires
        uri_ok(*u, q),
    ensures
        r == rfc_scheme(q),
{
    proof {
        theorem_uri(q);
    }
    !u.s.empty && u.s.scheme
}

pub fn uri_is_authority(u: &Uri, Ghost(q): Ghost<Seq<u8>>) -> (r: bool)
    requires
        uri_ok(*u, q),
    ensures
        r == rfc_authority(q),
{
    proof {
        theorem_uri(q);
    }
    let s = &u.s;
    let h = &s.host;
    (h.m == HP_NONE || h.m == HP_NAME && h.nm.ok && h.nm.need == 0 || h.m == HP_PORT || h.m == HP_END) && (!s.at || s.user.ok
        && s.user.need == 0)
}

} // verus!

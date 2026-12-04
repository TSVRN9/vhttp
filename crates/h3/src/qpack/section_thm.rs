//! `theorem_section` (9b5 D3 for P9): the byte machine `sec_run` (section.rs), fed a whole HEADERS payload in any
//! chunking (`theorem_sec_run_concat`), ends with `rfc_decode_field_section_bounded`'s result.
//!
//! The invariant `sec_inv(s, k, u)` reads the machine's state after the first `k` bytes of the unit `u`: a decided
//! error is `u`'s; inside the prefix, its integers so far; inside the lines, `u`'s decode is the lines so far followed
//! by `rfc_field_lines_bounded` from the current line's start (`field_section.rs`'s `lines_bounded_inv` shape), and
//! the current line's bytes `cur` are a prefix of a representation (`line_inv`). Each phase's step is one lemma; a line
//! completes exactly where `rfc_field_line` says it ends (`lemma_done`), and fails where every continuation fails
//! (`lemma_fail`).
#[allow(unused_imports)]
use super::field_section::*;
#[allow(unused_imports)]
use super::huffman::*;
#[allow(unused_imports)]
use super::int::*;
#[allow(unused_imports)]
use super::section::*;
#[allow(unused_imports)]
use super::static_table::*;
#[allow(unused_imports)]
use crate::codes::QPACK_DECOMPRESSION_FAILED;
#[allow(unused_imports)]
use crate::limits::MAX_FIELD_SECTION_SIZE;
#[allow(unused_imports)]
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

#[allow(dead_code)]
type Fields = Seq<(Seq<u8>, Seq<u8>)>;

/// The lines decoded so far, then what the rest decodes to.
pub open spec fn lb_cont(lines: Fields, r: Result<Fields, BoundedError>) -> Result<Fields, BoundedError> {
    match r {
        Ok(x) => Ok(lines + x),
        Err(e) => Err(e),
    }
}

pub open spec fn dec(u: Seq<u8>) -> Result<Fields, BoundedError> {
    rfc_decode_field_section_bounded(u, MAX_FIELD_SECTION_SIZE)
}

/// A string's H flag: bit `n` of its first byte.
pub open spec fn hflag(n: u8, b0: u8) -> bool {
    (b0 >> n) & 1u8 == 1u8
}

// =============================================================================
// Prefix integers: a decoded integer ends where its bytes say
// =============================================================================

proof fn lemma_cont_take(b: Seq<u8>, k: nat, acc: nat)
    requires
        rfc_prefix_cont(b, k, acc) is Value,
    ensures
        rfc_prefix_cont(b, k, acc) matches PrefixIntSpec::Value { consumed, .. } ==> k + 2 <= consumed && consumed
            <= k + 1 + b.len() && rfc_prefix_cont(b.take(consumed - k - 1), k, acc) == rfc_prefix_cont(b, k, acc),
    decreases b.len(),
{
    let nv = acc + (b[0] & 127u8) as nat * pow2(7 * k);
    if let PrefixIntSpec::Value { consumed, .. } = rfc_prefix_cont(b, k, acc) {
        let c = consumed;
        if b[0] & 128u8 == 0 {
            assert(b.take(1)[0] == b[0]);
        } else {
            lemma_cont_take(b.skip(1), k + 1, nv);
            let bt = b.take(c - k - 1);
            assert(bt[0] == b[0]);
            assert(bt.skip(1) =~= b.skip(1).take(c - k - 2));
        }
    }
}

/// A decoded integer decodes the same from its own bytes.
pub proof fn lemma_prefix_int_take(n: u8, b: Seq<u8>)
    requires
        rfc_prefix_int(n, b) is Value,
    ensures
        rfc_prefix_int(n, b) matches PrefixIntSpec::Value { consumed, .. } ==> consumed <= b.len() && rfc_prefix_int(
            n,
            b.take(consumed as int),
        ) == rfc_prefix_int(n, b),
{
    lemma_prefix_int_consumed(n, b);
    if let PrefixIntSpec::Value { consumed, .. } = rfc_prefix_int(n, b) {
        let bt = b.take(consumed as int);
        assert(bt[0] == b[0]);
        let p = pow2(n as nat);
        let i = b[0] as nat % p;
        if i >= p - 1 {
            lemma_cont_take(b.skip(1), 0, i);
            assert(bt.skip(1) =~= b.skip(1).take(consumed - 1));
        }
    }
}

/// An integer still incomplete before byte `x` and decoded with it ends at `x`.
pub proof fn lemma_prefix_int_exact(n: u8, tok: Seq<u8>, x: u8)
    requires
        rfc_prefix_int(n, tok) is Incomplete,
        rfc_prefix_int(n, tok.push(x)) is Value,
    ensures
        rfc_prefix_int(n, tok.push(x)) matches PrefixIntSpec::Value { consumed, .. } ==> consumed == tok.len() + 1,
{
    let t = tok.push(x);
    lemma_prefix_int_take(n, t);
    if let PrefixIntSpec::Value { consumed: c, .. } = rfc_prefix_int(n, t) {
        if c <= tok.len() {
            assert(t.take(c as int) =~= tok.take(c as int));
            lemma_prefix_int_append(n, tok.take(c as int), tok.skip(c as int));
            assert(tok.take(c as int) + tok.skip(c as int) =~= tok);
        }
    }
}

/// No bytes: incomplete.
pub proof fn lemma_incomplete_empty(n: u8)
    ensures
        rfc_prefix_int(n, Seq::empty()) is Incomplete,
{
}

// =============================================================================
// Strings and the name part of a line
// =============================================================================

/// `rfc_string` once its length is decoded: truncated, or the bytes `str_value` makes of the raw ones.
pub proof fn lemma_string_val(n: u8, b: Seq<u8>)
    requires
        rfc_prefix_int(n, b) is Value,
    ensures
        rfc_prefix_int(n, b) matches PrefixIntSpec::Value { value: len, consumed: c } ==> rfc_string(n, b) == if c
            + len > b.len() {
            None
        } else {
            match str_value(hflag(n, b[0]), b.subrange(c as int, (c + len) as int)) {
                Some(x) => Some((x, c + len)),
                None => None,
            }
        },
{
    let b0 = b[0];
    assert(((b0 >> n) & 1u8 == 0u8) == !((b0 >> n) & 1u8 == 1u8)) by (bit_vector);
}

/// The bytes before a value: a static name reference or a literal name, decoded to `name`, ending at `h.len()`.
pub open spec fn name_part(h: Seq<u8>, name: Seq<u8>) -> bool {
    &&& h.len() > 0
    &&& h[0] & 0x80u8 == 0
    &&& if h[0] & 0x40u8 != 0 {
        &&& h[0] & 0x10u8 != 0
        &&& (rfc_prefix_int(4, h) matches PrefixIntSpec::Value { value: i, consumed: c } && c == h.len()
            && (spec_static_entry(i) matches Some(e) && e.0 == name))
    } else {
        &&& h[0] & 0x20u8 != 0
        &&& rfc_string(3, h) == Some((name, h.len()))
    }
}

/// A line whose first `hl` bytes are a name part: what its value string decides.
pub proof fn lemma_line_value(b: Seq<u8>, hl: nat, name: Seq<u8>)
    requires
        hl <= b.len(),
        name_part(b.take(hl as int), name),
    ensures
        rfc_field_line(b) == match rfc_string(7, b.skip(hl as int)) {
            Some((v, c2)) => Some(((name, v), hl + c2)),
            None => None,
        },
{
    let h = b.take(hl as int);
    let r = b.skip(hl as int);
    assert(h + r =~= b);
    assert(b[0] == h[0]);
    if h[0] & 0x40u8 != 0 {
        lemma_prefix_int_append(4, h, r);
    } else {
        lemma_string_append(3, h, r);
    }
}

// =============================================================================
// The invariant
// =============================================================================

/// The current string (its length token at `at` in `c`, then `s.raw`): `s.rem` bytes still to come.
pub open spec fn str_inv(c: Seq<u8>, n: u8, at: nat, s: SecS) -> bool {
    &&& at + s.raw.len() < c.len()
    &&& rfc_prefix_int(n, c.skip(at as int)) == PrefixIntSpec::Value {
        value: s.raw.len() + s.rem,
        consumed: (c.len() - at - s.raw.len()) as nat,
    }
    &&& c.skip(c.len() - s.raw.len()) == s.raw
    &&& s.rem >= 1
    &&& s.huff == hflag(n, c[at as int])
}

/// What the current line's bytes so far are, by phase.
pub open spec fn line_inv(s: SecS) -> bool {
    let c = s.cur;
    match s.ph {
        Ph::Line => c.len() == 0,
        Ph::Idx => c == s.tok && c.len() > 0 && c[0] & 0x80u8 != 0 && c[0] & 0x40u8 != 0 && rfc_prefix_int(
            6,
            c,
        ) is Incomplete,
        Ph::NameRef => c == s.tok && c.len() > 0 && c[0] & 0x80u8 == 0 && c[0] & 0x40u8 != 0 && c[0] & 0x10u8 != 0
            && rfc_prefix_int(4, c) is Incomplete,
        Ph::NameLen => c == s.tok && c.len() > 0 && c[0] & 0x80u8 == 0 && c[0] & 0x40u8 == 0 && c[0] & 0x20u8 != 0
            && rfc_prefix_int(3, c) is Incomplete,
        Ph::NameStr => c.len() > 0 && c[0] & 0x80u8 == 0 && c[0] & 0x40u8 == 0 && c[0] & 0x20u8 != 0 && str_inv(
            c,
            3,
            0,
            s,
        ),
        Ph::ValLen => s.hl <= c.len() && name_part(c.take(s.hl as int), s.name) && c.skip(s.hl as int) == s.tok
            && rfc_prefix_int(7, s.tok) is Incomplete,
        Ph::ValStr => s.hl <= c.len() && name_part(c.take(s.hl as int), s.name) && str_inv(c, 7, s.hl, s),
        _ => false,
    }
}

/// The machine after the first `k` bytes of `u`.
pub open spec fn sec_inv(s: SecS, k: nat, u: Seq<u8>) -> bool {
    &&& k <= u.len()
    &&& match s.fail {
        Some(e) => dec(u) == Err::<Fields, BoundedError>(e),
        None => match s.ph {
            Ph::Ric => s.tok == u.take(k as int) && rfc_prefix_int(8, s.tok) is Incomplete && s.lines
                == Seq::<(Seq<u8>, Seq<u8>)>::empty() && s.left == MAX_FIELD_SECTION_SIZE,
            Ph::Base => k >= s.tok.len() && rfc_prefix_int(8, u) == PrefixIntSpec::Value {
                value: 0,
                consumed: (k - s.tok.len()) as nat,
            } && s.tok == u.subrange(k - s.tok.len(), k as int) && rfc_prefix_int(7, s.tok) is Incomplete && s.lines
                == Seq::<(Seq<u8>, Seq<u8>)>::empty() && s.left == MAX_FIELD_SECTION_SIZE,
            _ => k >= s.cur.len() && s.cur == u.subrange(k - s.cur.len(), k as int) && line_inv(s) && dec(u)
                == lb_cont(s.lines, rfc_field_lines_bounded(u.skip(k - s.cur.len()), s.left)),
        },
    }
}

/// The lines' relation for a state at `k` whose line started at `st`.
pub open spec fn lines_rel(s: SecS, st: nat, k: nat, u: Seq<u8>) -> bool {
    &&& st <= k <= u.len()
    &&& s.cur == u.subrange(st as int, k as int)
    &&& dec(u) == lb_cont(s.lines, rfc_field_lines_bounded(u.skip(st as int), s.left))
}

/// A line ends at `k`: it is charged (`sec_line`), and the invariant moves to the next line.
proof fn lemma_done(s: SecS, st: nat, k: nat, u: Seq<u8>, f: (Seq<u8>, Seq<u8>))
    requires
        s.fail is None,
        lines_rel(s, st, k, u),
        st < k,
        rfc_field_line(s.cur) == Some((f, s.cur.len())),
    ensures
        sec_inv(sec_line(s, f), k, u),
{
    hide(rfc_field_line);
    let b = u.skip(st as int);
    let rest = u.skip(k as int);
    assert(s.cur + rest =~= b);
    lemma_field_line_append(s.cur, rest);
    assert(b.skip(s.cur.len() as int) =~= rest);
    if field_line_size(f) <= s.left {
        let left2 = (s.left - field_line_size(f)) as u64;
        if let Ok(r) = rfc_field_lines_bounded(rest, left2) {
            assert(s.lines + (seq![f] + r) =~= s.lines.push(f) + r);
        }
        assert(u.subrange(k as int, k as int) =~= Seq::<u8>::empty());
    }
}

/// A line that fails whatever follows: the section fails.
proof fn lemma_fail(s: SecS, st: nat, k: nat, u: Seq<u8>)
    requires
        lines_rel(s, st, k, u),
        st < k,
        rfc_field_line(u.skip(st as int)) is None,
    ensures
        sec_inv(sec_failed(s, qerr()), k, u),
{
    hide(rfc_field_line);
    assert(u.skip(st as int).len() > 0);
}

/// A pending line keeps the relation.
proof fn lemma_pending(s: SecS, st: nat, k: nat, u: Seq<u8>)
    requires
        s.fail is None,
        lines_rel(s, st, k, u),
        st + s.cur.len() == k,
        line_inv(s),
        !(s.ph is Ric) && !(s.ph is Base),
    ensures
        sec_inv(s, k, u),
{
}

// =============================================================================
// One step per phase
// =============================================================================

/// The extended line `c = cur.push(x)` within `u`.
proof fn lemma_cur_push(s: SecS, k: nat, u: Seq<u8>)
    requires
        k < u.len(),
        k >= s.cur.len(),
        s.cur == u.subrange(k - s.cur.len(), k as int),
    ensures
        s.cur.push(u[k as int]) == u.subrange(k - s.cur.len(), k + 1int),
        u.skip(k - s.cur.len()) == s.cur.push(u[k as int]) + u.skip(k + 1int),
{
    assert(s.cur.push(u[k as int]) =~= u.subrange(k - s.cur.len(), k + 1int));
    assert(u.skip(k - s.cur.len()) =~= s.cur.push(u[k as int]) + u.skip(k + 1int));
}

/// An index token (`Idx`) after its byte: `s` holds the line's bytes `t` (all of it the token).
#[verifier::spinoff_prover]
proof fn lemma_idx(s: SecS, tok: Seq<u8>, x: u8, st: nat, k: nat, u: Seq<u8>)
    requires
        s.fail is None,
        s.ph is Idx,
        s.cur == tok.push(x),
        lines_rel(s, st, k, u),
        st + s.cur.len() == k,
        s.cur[0] & 0x80u8 != 0,
        s.cur[0] & 0x40u8 != 0,
        rfc_prefix_int(6, tok) is Incomplete,
    ensures
        sec_inv(sec_tok(s, tok.push(x)), k, u),
{
    hide(rfc_string);
    hide(rfc_prefix_int);
    hide(rfc_field_lines_bounded);
    let t = tok.push(x);
    let b = u.skip(st as int);
    let rest = u.skip(k as int);
    assert(t + rest =~= b);
    assert(b[0] == t[0]);
    match rfc_prefix_int(6, t) {
        PrefixIntSpec::Incomplete => {
            lemma_pending(sec_at(s, Ph::Idx, t, s.cur), st, k, u);
        },
        PrefixIntSpec::Value { value: i, .. } => {
            lemma_prefix_int_exact(6, tok, x);
            lemma_prefix_int_append(6, t, rest);
            match spec_static_entry(i) {
                Some(e) => lemma_done(s, st, k, u, e),
                None => lemma_fail(s, st, k, u),
            }
        },
        PrefixIntSpec::TooLarge => {
            lemma_prefix_int_settled(6, t, rest);
            lemma_fail(s, st, k, u);
        },
    }
}

/// A static name reference's index (`NameRef`) after its byte.
#[verifier::spinoff_prover]
proof fn lemma_nameref(s: SecS, tok: Seq<u8>, x: u8, st: nat, k: nat, u: Seq<u8>)
    requires
        s.fail is None,
        s.ph is NameRef,
        s.cur == tok.push(x),
        lines_rel(s, st, k, u),
        st + s.cur.len() == k,
        s.cur[0] & 0x80u8 == 0,
        s.cur[0] & 0x40u8 != 0,
        s.cur[0] & 0x10u8 != 0,
        rfc_prefix_int(4, tok) is Incomplete,
    ensures
        sec_inv(sec_tok(s, tok.push(x)), k, u),
{
    hide(spec_static_entry);
    hide(rfc_string);
    hide(rfc_prefix_int);
    hide(rfc_field_lines_bounded);
    let t = tok.push(x);
    let b = u.skip(st as int);
    let rest = u.skip(k as int);
    assert(t + rest =~= b);
    assert(b[0] == t[0]);
    match rfc_prefix_int(4, t) {
        PrefixIntSpec::Incomplete => {
            lemma_pending(sec_at(s, Ph::NameRef, t, s.cur), st, k, u);
        },
        PrefixIntSpec::Value { value: i, .. } => {
            lemma_prefix_int_exact(4, tok, x);
            match spec_static_entry(i) {
                Some(e) => {
                    let s2 = sec_tok(s, t);
                    assert(s2.cur.take(s2.hl as int) =~= t);
                    assert(s2.cur.skip(s2.hl as int) =~= Seq::<u8>::empty());
                    assert(name_part(t, e.0));
                    lemma_incomplete_empty(7);
                    lemma_pending(s2, st, k, u);
                },
                None => {
                    lemma_prefix_int_append(4, t, rest);
                    lemma_fail(s, st, k, u);
                },
            }
        },
        PrefixIntSpec::TooLarge => {
            lemma_prefix_int_settled(4, t, rest);
            lemma_fail(s, st, k, u);
        },
    }
}

/// A literal name's length (`NameLen`) after its byte.
#[verifier::spinoff_prover]
proof fn lemma_namelen(s: SecS, tok: Seq<u8>, x: u8, st: nat, k: nat, u: Seq<u8>)
    requires
        s.fail is None,
        s.ph is NameLen,
        s.cur == tok.push(x),
        lines_rel(s, st, k, u),
        st + s.cur.len() == k,
        s.cur[0] & 0x80u8 == 0,
        s.cur[0] & 0x40u8 == 0,
        s.cur[0] & 0x20u8 != 0,
        rfc_prefix_int(3, tok) is Incomplete,
    ensures
        sec_inv(sec_tok(s, tok.push(x)), k, u),
{
    hide(spec_static_entry);
    hide(rfc_prefix_int);
    hide(rfc_field_lines_bounded);
    let t = tok.push(x);
    let b = u.skip(st as int);
    let rest = u.skip(k as int);
    assert(t + rest =~= b);
    assert(b[0] == t[0]);
    match rfc_prefix_int(3, t) {
        PrefixIntSpec::Incomplete => {
            lemma_pending(sec_at(s, Ph::NameLen, t, s.cur), st, k, u);
        },
        PrefixIntSpec::Value { value: len, .. } => {
            lemma_prefix_int_exact(3, tok, x);
            let s2 = sec_tok(s, t);
            if len == 0 {
                lemma_string_val(3, t);
                assert(t.subrange(t.len() as int, t.len() as int) =~= Seq::<u8>::empty());
                match str_value(hflag(3, t[0]), Seq::empty()) {
                    Some(nm) => {
                        assert(s2.cur.take(s2.hl as int) =~= t);
                        assert(s2.cur.skip(s2.hl as int) =~= Seq::<u8>::empty());
                        assert(name_part(t, nm));
                        lemma_incomplete_empty(7);
                        lemma_pending(s2, st, k, u);
                    },
                    None => {
                        lemma_prefix_int_append(3, t, rest);
                        lemma_string_val(3, b);
                        assert(b.subrange(t.len() as int, t.len() as int) =~= Seq::<u8>::empty());
                        lemma_fail(s, st, k, u);
                    },
                }
            } else {
                assert(t.skip(0) =~= t);
                assert(t.skip(t.len() as int) =~= Seq::<u8>::empty());
                lemma_pending(s2, st, k, u);
            }
        },
        PrefixIntSpec::TooLarge => {
            lemma_prefix_int_settled(3, t, rest);
            lemma_fail(s, st, k, u);
        },
    }
}

/// A byte of a literal name (`NameStr`).
#[verifier::spinoff_prover]
proof fn lemma_namestr(s: SecS, x: u8, st: nat, k: nat, u: Seq<u8>)
    requires
        s.fail is None,
        s.ph is NameStr,
        s.cur.len() >= 1,
        lines_rel(s, st, k, u),
        st + s.cur.len() == k,
        ({
            let c = s.cur.drop_last();
            &&& c.len() > 0
            &&& c[0] & 0x80u8 == 0
            &&& c[0] & 0x40u8 == 0
            &&& c[0] & 0x20u8 != 0
            &&& str_inv(c, 3, 0, s)
            &&& s.cur == c.push(x)
        }),
    ensures
        sec_inv(sec_str_byte(s, x), k, u),
{
    hide(spec_static_entry);
    hide(rfc_prefix_int);
    hide(rfc_field_lines_bounded);
    let c = s.cur.drop_last();
    let c2 = s.cur;
    let b = u.skip(st as int);
    let rest = u.skip(k as int);
    let raw2 = s.raw.push(x);
    let cl = (c.len() - s.raw.len()) as nat;
    assert(c2 + rest =~= b);
    assert(c2[0] == c[0] && b[0] == c[0]);
    assert(c.skip(0) =~= c);
    assert(c2.skip(0) =~= c2);
    lemma_prefix_int_append(3, c, seq![x]);
    assert(c + seq![x] =~= c2);
    assert(c2.skip(c2.len() - raw2.len()) =~= raw2) by {
        assert(c.skip(c.len() - s.raw.len()) == s.raw);
        assert forall|m: int| 0 <= m < raw2.len() implies c2.skip(c2.len() - raw2.len())[m] == raw2[m] by {
            if m < s.raw.len() {
                assert(c.skip(c.len() - s.raw.len())[m] == s.raw[m]);
            }
        }
    }
    if s.rem <= 1 {
        let len = s.raw.len() + s.rem;
        lemma_string_val(3, c2);
        assert(c2.subrange(cl as int, (cl + len) as int) =~= raw2);
        match str_value(s.huff, raw2) {
            Some(nm) => {
                let s2 = sec_str_byte(s, x);
                assert(s2.cur.take(s2.hl as int) =~= c2);
                assert(s2.cur.skip(s2.hl as int) =~= Seq::<u8>::empty());
                assert(name_part(c2, nm));
                lemma_incomplete_empty(7);
                lemma_pending(s2, st, k, u);
            },
            None => {
                lemma_prefix_int_append(3, c2, rest);
                lemma_string_val(3, b);
                assert(b.subrange(cl as int, (cl + len) as int) =~= raw2);
                lemma_fail(s, st, k, u);
            },
        }
    } else {
        lemma_pending(sec_str_byte(s, x), st, k, u);
    }
}

/// A value's length (`ValLen`) after its byte.
#[verifier::spinoff_prover]
proof fn lemma_vallen(s: SecS, tok: Seq<u8>, x: u8, st: nat, k: nat, u: Seq<u8>)
    requires
        s.fail is None,
        s.ph is ValLen,
        s.hl + tok.len() + 1 == s.cur.len(),
        name_part(s.cur.take(s.hl as int), s.name),
        s.cur.skip(s.hl as int) == tok.push(x),
        lines_rel(s, st, k, u),
        st + s.cur.len() == k,
        rfc_prefix_int(7, tok) is Incomplete,
    ensures
        sec_inv(sec_tok(s, tok.push(x)), k, u),
{
    hide(spec_static_entry);
    hide(rfc_prefix_int);
    hide(rfc_field_lines_bounded);
    hide(rfc_field_line);
    let t = tok.push(x);
    let c2 = s.cur;
    let hl = s.hl;
    let b = u.skip(st as int);
    let rest = u.skip(k as int);
    assert(c2 + rest =~= b);
    assert(b.take(hl as int) =~= c2.take(hl as int));
    assert(b.skip(hl as int) =~= t + rest);
    assert(b.skip(hl as int)[0] == t[0]);
    match rfc_prefix_int(7, t) {
        PrefixIntSpec::Incomplete => {
            lemma_pending(sec_at(s, Ph::ValLen, t, s.cur), st, k, u);
        },
        PrefixIntSpec::Value { value: len, .. } => {
            lemma_prefix_int_exact(7, tok, x);
            if len == 0 {
                lemma_string_val(7, t);
                assert(t.subrange(t.len() as int, t.len() as int) =~= Seq::<u8>::empty());
                lemma_line_value(c2, hl, s.name);
                match str_value(hflag(7, t[0]), Seq::empty()) {
                    Some(v) => {
                        lemma_done(s, st, k, u, (s.name, v));
                    },
                    None => {
                        lemma_line_value(b, hl, s.name);
                        lemma_prefix_int_append(7, t, rest);
                        lemma_string_val(7, b.skip(hl as int));
                        assert(b.skip(hl as int).subrange(t.len() as int, t.len() as int) =~= Seq::<u8>::empty());
                        lemma_fail(s, st, k, u);
                    },
                }
            } else {
                let s2 = sec_tok(s, t);
                assert(c2.skip(c2.len() as int) =~= Seq::<u8>::empty());
                assert(c2.skip(hl as int)[0] == t[0]);
                assert(c2[hl as int] == t[0]);
                assert(s2.ph is ValStr);
                assert(s2.raw.len() == 0);
                assert(s2.name == s.name);
                assert(name_part(s2.cur.take(s2.hl as int), s2.name));
                assert(str_inv(c2, 7, hl, s2));
                lemma_pending(s2, st, k, u);
            }
        },
        PrefixIntSpec::TooLarge => {
            lemma_line_value(b, hl, s.name);
            lemma_prefix_int_settled(7, t, rest);
            lemma_fail(s, st, k, u);
        },
    }
}

/// A byte of a value (`ValStr`).
#[verifier::spinoff_prover]
proof fn lemma_valstr(s: SecS, x: u8, st: nat, k: nat, u: Seq<u8>)
    requires
        s.fail is None,
        s.ph is ValStr,
        s.cur.len() >= 1,
        lines_rel(s, st, k, u),
        st + s.cur.len() == k,
        ({
            let c = s.cur.drop_last();
            &&& s.hl <= c.len()
            &&& name_part(c.take(s.hl as int), s.name)
            &&& str_inv(c, 7, s.hl, s)
            &&& s.cur == c.push(x)
        }),
    ensures
        sec_inv(sec_str_byte(s, x), k, u),
{
    hide(spec_static_entry);
    hide(rfc_prefix_int);
    hide(rfc_field_lines_bounded);
    hide(rfc_field_line);
    let c = s.cur.drop_last();
    let c2 = s.cur;
    let hl = s.hl;
    let b = u.skip(st as int);
    let rest = u.skip(k as int);
    let raw2 = s.raw.push(x);
    let vb = c.skip(hl as int);
    let vb2 = c2.skip(hl as int);
    let cl = (c.len() - hl - s.raw.len()) as nat;
    assert(c2 + rest =~= b);
    assert(c2.take(hl as int) =~= c.take(hl as int));
    assert(vb + seq![x] =~= vb2);
    assert(vb2[0] == vb[0]);
    lemma_prefix_int_append(7, vb, seq![x]);
    assert(c2.skip(c2.len() - raw2.len()) =~= raw2) by {
        assert(c.skip(c.len() - s.raw.len()) == s.raw);
        assert forall|m: int| 0 <= m < raw2.len() implies c2.skip(c2.len() - raw2.len())[m] == raw2[m] by {
            if m < s.raw.len() {
                assert(c.skip(c.len() - s.raw.len())[m] == s.raw[m]);
            }
        }
    }
    if s.rem <= 1 {
        let len = s.raw.len() + s.rem;
        lemma_string_val(7, vb2);
        assert(vb2.subrange(cl as int, (cl + len) as int) =~= raw2);
        lemma_line_value(c2, hl, s.name);
        match str_value(s.huff, raw2) {
            Some(v) => {
                lemma_done(s, st, k, u, (s.name, v));
            },
            None => {
                assert(b.take(hl as int) =~= c2.take(hl as int));
                lemma_line_value(b, hl, s.name);
                assert(b.skip(hl as int) =~= vb2 + rest);
                assert(b.skip(hl as int)[0] == vb2[0]);
                lemma_prefix_int_append(7, vb2, rest);
                lemma_string_val(7, b.skip(hl as int));
                assert(b.skip(hl as int).subrange(cl as int, (cl + len) as int) =~= raw2);
                lemma_fail(s, st, k, u);
            },
        }
    } else {
        lemma_pending(sec_str_byte(s, x), st, k, u);
    }
}

/// A line's first byte.
proof fn lemma_line_first(s: SecS, x: u8, st: nat, k: nat, u: Seq<u8>)
    requires
        s.fail is None,
        s.ph is Line,
        s.cur == seq![x],
        lines_rel(s, st, k, u),
        st + 1 == k,
    ensures
        sec_inv(sec_line_start(s, x), k, u),
{
    let b = u.skip(st as int);
    assert(b[0] == x) by {
        assert(u.subrange(st as int, k as int)[0] == x);
    }
    assert(seq![x] =~= Seq::<u8>::empty().push(x));
    if x & 0x80u8 != 0 {
        if x & 0x40u8 == 0 {
            lemma_fail(s, st, k, u);
        } else {
            lemma_idx(sec_at(s, Ph::Idx, Seq::empty(), s.cur), Seq::empty(), x, st, k, u);
        }
    } else if x & 0x40u8 != 0 {
        if x & 0x10u8 == 0 {
            lemma_fail(s, st, k, u);
        } else {
            lemma_nameref(sec_at(s, Ph::NameRef, Seq::empty(), s.cur), Seq::empty(), x, st, k, u);
        }
    } else if x & 0x20u8 != 0 {
        lemma_namelen(sec_at(s, Ph::NameLen, Seq::empty(), s.cur), Seq::empty(), x, st, k, u);
    } else {
        lemma_fail(s, st, k, u);
    }
}

/// A byte in a line phase.
proof fn lemma_step_line(s: SecS, k: nat, u: Seq<u8>)
    requires
        sec_inv(s, k, u),
        k < u.len(),
        s.fail is None,
        !(s.ph is Ric) && !(s.ph is Base),
    ensures
        sec_inv(sec_step(s, u[k as int]), k + 1, u),
{
    let x = u[k as int];
    let st = (k - s.cur.len()) as nat;
    lemma_cur_push(s, k, u);
    let s1 = SecS {
        ph: s.ph,
        tok: s.tok,
        huff: s.huff,
        rem: s.rem,
        raw: s.raw,
        name: s.name,
        hl: s.hl,
        cur: s.cur.push(x),
        lines: s.lines,
        left: s.left,
        fail: None,
    };
    assert(lines_rel(s1, st, k + 1, u));
    assert(s1.cur.drop_last() =~= s.cur);
    match s.ph {
        Ph::Line => {
            assert(s.cur.push(x) =~= seq![x]);
            lemma_line_first(s1, x, st, k + 1, u);
        },
        Ph::Idx => lemma_idx(s1, s.tok, x, st, k + 1, u),
        Ph::NameRef => lemma_nameref(s1, s.tok, x, st, k + 1, u),
        Ph::NameLen => lemma_namelen(s1, s.tok, x, st, k + 1, u),
        Ph::NameStr => lemma_namestr(s1, x, st, k + 1, u),
        Ph::ValLen => {
            assert(s1.cur.take(s.hl as int) =~= s.cur.take(s.hl as int));
            assert(s1.cur.skip(s.hl as int) =~= s.tok.push(x));
            lemma_vallen(s1, s.tok, x, st, k + 1, u);
        },
        Ph::ValStr => lemma_valstr(s1, x, st, k + 1, u),
        _ => {},
    }
}

/// A byte of the prefix.
#[verifier::spinoff_prover]
proof fn lemma_step_prefix(s: SecS, k: nat, u: Seq<u8>)
    requires
        sec_inv(s, k, u),
        k < u.len(),
        s.fail is None,
        s.ph is Ric || s.ph is Base,
    ensures
        sec_inv(sec_step(s, u[k as int]), k + 1, u),
{
    hide(spec_static_entry);
    hide(rfc_prefix_int);
    hide(rfc_field_line);
    hide(rfc_string);
    let x = u[k as int];
    let t = s.tok.push(x);
    let rest = u.skip(k + 1int);
    let s1 = SecS {
        ph: s.ph,
        tok: s.tok,
        huff: s.huff,
        rem: s.rem,
        raw: s.raw,
        name: s.name,
        hl: s.hl,
        cur: s.cur.push(x),
        lines: s.lines,
        left: s.left,
        fail: None,
    };
    assert(sec_step(s, x) == sec_tok(s1, t));
    if s.ph is Ric {
        assert(t =~= u.take(k + 1int));
        assert(t + rest =~= u);
        match rfc_prefix_int(8, t) {
            PrefixIntSpec::Incomplete => {},
            PrefixIntSpec::Value { value, .. } => {
                lemma_incomplete_empty(7);
                lemma_prefix_int_exact(8, s.tok, x);
                lemma_prefix_int_append(8, t, rest);
                assert(u.subrange(k + 1int, k + 1int) =~= Seq::<u8>::empty());
            },
            PrefixIntSpec::TooLarge => {
                lemma_prefix_int_settled(8, t, rest);
            },
        }
    } else {
        let c1 = (k - s.tok.len()) as nat;
        let r = u.skip(c1 as int);
        assert(t =~= u.subrange(c1 as int, k + 1int));
        assert(t + rest =~= r);
        assert(r[0] == t[0]);
        match rfc_prefix_int(7, t) {
            PrefixIntSpec::Incomplete => {},
            PrefixIntSpec::Value { .. } => {
                lemma_prefix_int_exact(7, s.tok, x);
                lemma_prefix_int_append(7, t, rest);
                assert(r.skip(t.len() as int) =~= rest);
                assert(u.skip(c1 + t.len() as int) =~= rest);
                if t[0] & 0x80u8 == 0 {
                    let s2 = sec_tok(s1, t);
                    assert(u.subrange(k + 1int, k + 1int) =~= Seq::<u8>::empty());
                    if let Ok(f) = rfc_field_lines_bounded(rest, MAX_FIELD_SECTION_SIZE) {
                        assert(Seq::<(Seq<u8>, Seq<u8>)>::empty() + f =~= f);
                    }
                    assert(line_inv(s2));
                }
            },
            PrefixIntSpec::TooLarge => {
                lemma_prefix_int_settled(7, t, rest);
            },
        }
    }
}

proof fn lemma_step(s: SecS, k: nat, u: Seq<u8>)
    requires
        sec_inv(s, k, u),
        k < u.len(),
    ensures
        sec_inv(sec_step(s, u[k as int]), k + 1, u),
{
    if s.fail is None {
        if s.ph is Ric || s.ph is Base {
            lemma_step_prefix(s, k, u);
        } else {
            lemma_step_line(s, k, u);
        }
    }
}

proof fn lemma_run_inv(u: Seq<u8>, k: nat)
    requires
        k <= u.len(),
    ensures
        sec_inv(sec_run(sec_init(), u.take(k as int)), k, u),
    decreases k,
{
    hide(sec_step);
    hide(sec_inv);
    if k == 0 {
        assert(u.take(0) =~= Seq::<u8>::empty());
        assert(sec_inv(sec_init(), 0, u)) by {
            reveal(sec_inv);
            assert(u.take(0) =~= Seq::<u8>::empty());
        }
    } else {
        lemma_run_inv(u, (k - 1) as nat);
        let q = u.take(k as int);
        assert(q.drop_last() =~= u.take(k - 1));
        assert(q.last() == u[k - 1]);
        lemma_step(sec_run(sec_init(), u.take(k - 1)), (k - 1) as nat, u);
    }
}

/// At the unit's end the state's result is the decode.
proof fn lemma_end(s: SecS, u: Seq<u8>)
    requires
        sec_inv(s, u.len(), u),
    ensures
        sec_result(s) == dec(u),
{
    hide(rfc_field_line);
    if s.fail is None {
        let k = u.len();
        match s.ph {
            Ph::Ric => {
                assert(u.take(k as int) =~= u);
            },
            Ph::Base => {
                let c1 = (k - s.tok.len()) as nat;
                assert(u.skip(c1 as int) =~= s.tok);
            },
            Ph::Line => {
                assert(u.skip(k as int) =~= Seq::<u8>::empty());
                assert(s.lines + Seq::<(Seq<u8>, Seq<u8>)>::empty() =~= s.lines);
            },
            _ => {
                let st = (k - s.cur.len()) as nat;
                assert(u.skip(st as int) =~= s.cur);
                lemma_pending_none(s);
            },
        }
    }
}

/// A line still pending decodes to nothing yet.
proof fn lemma_pending_none(s: SecS)
    requires
        line_inv(s),
        !(s.ph is Line),
    ensures
        s.cur.len() > 0,
        rfc_field_line(s.cur) is None,
{
    let c = s.cur;
    match s.ph {
        Ph::NameStr => {
            assert(c.skip(0) =~= c);
            lemma_string_val(3, c);
        },
        Ph::ValLen => {
            lemma_line_value(c, s.hl, s.name);
        },
        Ph::ValStr => {
            lemma_line_value(c, s.hl, s.name);
            lemma_string_val(7, c.skip(s.hl as int));
        },
        _ => {},
    }
}

/// The unit theorem (9b5 D3): the machine fed the whole payload ends with the bounded decode's result.
pub proof fn theorem_section(p: Seq<u8>)
    ensures
        sec_result(sec_run(sec_init(), p)) == rfc_decode_field_section_bounded(p, MAX_FIELD_SECTION_SIZE),
{
    lemma_run_inv(p, p.len());
    assert(p.take(p.len() as int) =~= p);
    lemma_end(sec_run(sec_init(), p), p);
}

/// Chunking independence.
pub proof fn theorem_sec_run_concat(s: SecS, a: Seq<u8>, b: Seq<u8>)
    ensures
        sec_run(s, a + b) == sec_run(sec_run(s, a), b),
    decreases b.len(),
{
    hide(sec_step);
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        theorem_sec_run_concat(s, a, b.drop_last());
    }
}

} // verus!

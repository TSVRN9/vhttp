//! `SectionDec`: the exec half of the section byte machine (9b5 P9, F-H3 H3-1). `step_b` feeds a chunk of a HEADERS
//! payload; its view moves exactly as `sec_run` (section.rs), so by `theorem_section` (section_thm.rs) `finish`
//! returns `rfc_decode_field_section_bounded`'s result. Decoded bytes go into the `Section`'s arena as they are
//! produced, while the line's decoded size fits what the budget has left (past that the line can only fail, so it is
//! decoded without being stored); each completed line becomes one `LineRec` with its summary, computed by per-byte
//! automata (req_machine.rs's, mirrored here) and, for static entries, by `static_sum`'s table. A call costs
//! `c_dec_byte()` per byte plus `c_dec_call()`: one chunk opened per store and the outer lists (ruling R-H31-3).
#[cfg(verus_keep_ghost)]
use crate::ask::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::{lemma_sized, sized};
use super::field_section::*;
use super::huffman::*;
use super::int::*;
use super::section::*;
#[allow(unused_imports)]
use super::section_thm::*;
use super::static_sum::*;
use super::static_table::*;
#[allow(unused_imports)]
use crate::codes::QPACK_DECOMPRESSION_FAILED;
#[allow(unused_imports)]
use crate::limits::MAX_FIELD_SECTION_SIZE;
use crate::message::*;
#[allow(unused_imports)]
use crate::req_machine::*;
use crate::uri::*;
use byteq::arena::*;
use byteq::budget::{tick, Budget};
#[allow(unused_imports)]
use byteq::chunks::*;
#[allow(unused_imports)]
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

#[allow(dead_code)]
type Fields = Seq<(Seq<u8>, Seq<u8>)>;

// =============================================================================
// Costs
// =============================================================================

/// One byte's fixed work, every path (the decode step, a Huffman byte, two decoded bytes' automata, a string's end, a
/// name's class or a line's summary and record), arena and record pushes aside.
pub open spec fn c_step() -> nat {
    0x80
}

/// Per byte of a call: the step, its share of chunk openings (`lemma_arena_cost`, `lemma_chunks_cost`: 5 per push, at
/// most 2 arena pushes and 1 record per byte), and the loop.
pub open spec fn c_dec_byte() -> nat {
    c_step() + 10 + 5 + 1
}

/// Per call: one arena chunk and its outer list, one record chunk and its outer list, and room for a record push
/// (`c_rec`).
pub open spec fn c_dec_call() -> nat {
    c_arena_call() + (CHUNK + 1 + MAX_CHUNKS) as nat + c_rec()
}

/// What a step may take: its fixed part and its pushes.
pub open spec fn step_cost(a0: nat, a1: nat, r0: nat, r1: nat) -> nat {
    c_step() + arena_cost(a0, a1) + chunks_cost(r0, r1)
}

proof fn lemma_arena_mono(a0: nat, a1: nat, a2: nat)
    requires
        a0 <= a1 <= a2,
    ensures
        arena_cost(a0, a1) <= arena_cost(a0, a2),
{
    lemma_arena_cost_add(a0, a1, a2);
}

// =============================================================================
// Per-byte automata (req_machine.rs's, exec)
// =============================================================================

/// A literal name's automaton: `NameS` and whether the first byte is `:`.
pub struct NameAuto {
    pub n: u32,
    pub ok: bool,
    pub colon: bool,
}

pub open spec fn na_ok(a: NameAuto, q: Seq<u8>) -> bool {
    &&& a.n == q.len()
    &&& a.ok == name_run(name_init(), q).ok
    &&& a.colon == (q.len() > 0 && q[0] == 58u8)
}

fn na_new() -> (r: NameAuto)
    ensures
        na_ok(r, Seq::empty()),
{
    NameAuto { n: 0, ok: true, colon: false }
}

fn na_push(a: &mut NameAuto, c: u8, Ghost(q): Ghost<Seq<u8>>)
    requires
        na_ok(*old(a), q),
        q.len() < 0x1_0000,
    ensures
        na_ok(*final(a), q.push(c)),
{
    proof {
        assert(q.push(c).drop_last() =~= q);
        lemma_name_inv(q);
        lemma_name_inv(q.push(c));
    }
    if a.n == 0 {
        a.colon = c == 58;
    }
    a.ok = a.ok && tchar_lc(c);
    a.n = a.n + 1;
}

/// A value's automata: `ValueS`, `AfS`, `Uri`, `ClS` (its accumulator saturating at 2^64: `big`), and the comparison with
/// the class target's value (`eq`: still a prefix of it).
pub struct ValAuto {
    pub n: u32,
    pub vok: bool,
    pub first: bool,
    pub last: bool,
    pub tok: bool,
    pub pch: bool,
    pub d: u32,
    pub pre: u8,
    pub noat: bool,
    pub digits: bool,
    pub acc: u64,
    pub big: bool,
    pub eq: bool,
    pub u: Uri,
}

#[verifier::opaque]
pub open spec fn va_ok(a: ValAuto, q: Seq<u8>, t: Option<Seq<u8>>) -> bool {
    &&& value_run(value_init(), q) == ValueS { n: a.n as nat, ok: a.vok, first: a.first, last: a.last, tok: a.tok }
    &&& af_run(af_init(), q) == AfS { n: a.n as nat, d: a.d as nat, pre: a.pre, noat: a.noat }
    &&& uri_ok(a.u, q)
    &&& a.pch == path_chars(q)
    &&& cl_run(cl_init(), q) == ClS {
        n: a.n as nat,
        digits: a.digits,
        acc: if a.big {
            cl_cap() as nat
        } else {
            a.acc as nat
        },
    }
    &&& match t {
        Some(w) => a.eq == (q.len() <= w.len() && q == w.take(q.len() as int)),
        None => true,
    }
}

fn va_new(Ghost(t): Ghost<Option<Seq<u8>>>) -> (r: ValAuto)
    ensures
        va_ok(r, Seq::empty(), t),
{
    let r = ValAuto {
        n: 0,
        vok: true,
        first: false,
        last: false,
        tok: true,
        pch: true,
        d: 0,
        pre: 0,
        noat: true,
        digits: true,
        acc: 0,
        big: false,
        eq: true,
        u: uri_new(),
    };
    proof {
        reveal(va_ok);
        if let Some(w) = t {
            assert(Seq::<u8>::empty() =~= w.take(0));
        }
    }
    r
}

proof fn lemma_trailing_le(q: Seq<u8>)
    ensures
        trailing_digits(q) <= q.len(),
    decreases q.len(),
{
    if q.len() > 0 {
        lemma_trailing_le(q.drop_last());
    }
}

/// `q.push(c)` is a prefix of `w` exactly when `q` is and `w`'s next byte is `c`.
proof fn lemma_prefix_push(q: Seq<u8>, c: u8, w: Seq<u8>)
    ensures
        (q.push(c).len() <= w.len() && q.push(c) == w.take(q.push(c).len() as int)) == (q.len() <= w.len() && q
            == w.take(q.len() as int) && q.len() < w.len() && w[q.len() as int] == c),
{
    let q2 = q.push(c);
    if q2.len() <= w.len() && q2 == w.take(q2.len() as int) {
        assert(q =~= w.take(q.len() as int)) by {
            assert forall|j: int| 0 <= j < q.len() implies q[j] == w.take(q.len() as int)[j] by {
                assert(q[j] == q2[j]);
                assert(q2[j] == w.take(q2.len() as int)[j]);
            }
        }
        assert(q2[q.len() as int] == w.take(q2.len() as int)[q.len() as int]);
    }
    if q.len() <= w.len() && q == w.take(q.len() as int) && q.len() < w.len() && w[q.len() as int] == c {
        assert(q2 =~= w.take(q2.len() as int)) by {
            assert forall|j: int| 0 <= j < q2.len() implies q2[j] == w.take(q2.len() as int)[j] by {
                if j < q.len() {
                    assert(q[j] == w.take(q.len() as int)[j]);
                }
            }
        }
    }
}

/// The content-length accumulator after byte `c`, saturating at 2^64 (`big`): `cl_step`'s `acc`.
fn cl_acc_push(acc: u64, big: bool, c: u8) -> (r: (u64, bool))
    ensures
        (if r.1 {
            cl_cap() as nat
        } else {
            r.0 as nat
        }) == cl_sat(
            (if big {
                cl_cap()
            } else {
                acc as int
            }) * 10 + if is_digit(c) {
                (c - 48) as int
            } else {
                0int
            },
        ),
{
    let dv: u64 = if 48 <= c && c <= 57 {
        (c - 48) as u64
    } else {
        0
    };
    if big {
        proof {
            assert(cl_cap() * 10 + dv >= cl_cap()) by (nonlinear_arith)
                requires
                    dv >= 0,
            ;
        }
        (acc, true)
    } else if acc <= (0xFFFF_FFFF_FFFF_FFFFu64 - dv) / 10 {
        proof {
            assert(acc * 10 + dv <= 0xFFFF_FFFF_FFFF_FFFFu64) by (nonlinear_arith)
                requires
                    acc <= (0xFFFF_FFFF_FFFF_FFFFu64 - dv) / 10,
                    dv <= 9,
            ;
        }
        (acc * 10 + dv, false)
    } else {
        proof {
            assert(acc * 10 + dv >= 0x1_0000_0000_0000_0000) by (nonlinear_arith)
                requires
                    acc > (0xFFFF_FFFF_FFFF_FFFFu64 - dv) / 10,
                    dv <= 9,
            ;
        }
        (acc, true)
    }
}

/// Whether `q.push(c)` is still a prefix of the target `t`, from whether `q` is (`e`) and the target's next byte `tb`.
fn eq_push(e: bool, c: u8, tb: Option<u8>, Ghost(q): Ghost<Seq<u8>>, Ghost(t): Ghost<Option<Seq<u8>>>) -> (r: bool)
    requires
        t matches Some(w) ==> e == (q.len() <= w.len() && q == w.take(q.len() as int)),
        tb == match t {
            Some(w) => if q.len() < w.len() {
                Some(w[q.len() as int])
            } else {
                None::<u8>
            },
            None => None::<u8>,
        },
    ensures
        t matches Some(w) ==> r == (q.push(c).len() <= w.len() && q.push(c) == w.take(q.push(c).len() as int)),
{
    let m = match tb {
        Some(x) => x == c,
        None => false,
    };
    proof {
        if let Some(w) = t {
            lemma_prefix_push(q, c, w);
        }
    }
    e && m
}

/// What `va_push` does to the counters, field by field.
spec fn va_step(a: ValAuto, b: ValAuto, c: u8) -> bool {
    &&& b.n == a.n + 1
    &&& b.vok == (a.vok && (vchar_spec(c) || c == 32 || c == 9))
    &&& b.first == if a.n == 0 { vchar_spec(c) } else { a.first }
    &&& b.last == vchar_spec(c)
    &&& b.tok == (a.tok && tchar_spec(c))
    &&& b.pch == (a.pch && path_char(c))
    &&& b.d == if is_digit(c) { a.d + 1 } else { 0 }
    &&& b.pre == if is_digit(c) { a.pre } else { c }
    &&& b.noat == (a.noat && c != 64)
    &&& b.digits == (a.digits && is_digit(c))
    &&& va_acc(b) == cl_sat(va_acc(a) * 10 + if is_digit(c) { (c - 48) as int } else { 0int })
}

/// The content-length accumulator, saturated.
spec fn va_acc(a: ValAuto) -> nat {
    if a.big {
        cl_cap() as nat
    } else {
        a.acc as nat
    }
}

/// `va_ok` over one more byte (split from `va_push` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_va_push(a: ValAuto, b: ValAuto, q: Seq<u8>, c: u8, t: Option<Seq<u8>>)
    requires
        va_ok(a, q, t),
        va_step(a, b, c),
        uri_ok(b.u, q.push(c)),
        t matches Some(w) ==> b.eq == (q.push(c).len() <= w.len() && q.push(c) == w.take(q.push(c).len() as int)),
    ensures
        va_ok(b, q.push(c), t),
{
    reveal(va_ok);
    let q2 = q.push(c);
    assert(q2.drop_last() =~= q);
    assert(q2.last() == c);
    assert(value_run(value_init(), q2) == value_step(value_run(value_init(), q), c));
    assert(af_run(af_init(), q2) == af_step(af_run(af_init(), q), c));
    assert(cl_run(cl_init(), q2) == cl_step(cl_run(cl_init(), q), c));
}

/// The counters stay within the bytes read.
proof fn lemma_va_bounds(a: ValAuto, q: Seq<u8>, t: Option<Seq<u8>>)
    requires
        va_ok(a, q, t),
    ensures
        a.n == q.len(),
        a.d <= a.n,
        t matches Some(w) ==> a.eq == (q.len() <= w.len() && q == w.take(q.len() as int)),
{
    reveal(va_ok);
    lemma_value_inv(q);
    lemma_af_inv(q);
    lemma_trailing_le(q);
}

/// `va_push`'s field-value flags (split for the rlimit).
fn va_push_val(a: &mut ValAuto, c: u8)
    ensures
        *final(a) == (ValAuto {
            vok: old(a).vok && (vchar_spec(c) || c == 32 || c == 9),
            first: if old(a).n == 0 { vchar_spec(c) } else { old(a).first },
            last: vchar_spec(c),
            tok: old(a).tok && tchar_spec(c),
            pch: old(a).pch && path_char(c),
            ..*old(a)
        }),
{
    let v = vchar(c);
    if a.n == 0 {
        a.first = v;
    }
    a.vok = a.vok && (v || c == 32 || c == 9);
    a.last = v;
    let k = tchar(c);
    a.tok = a.tok && k;
    let p = path_char_x(c);
    a.pch = a.pch && p;
}

/// `va_push`'s digits: the trailing ones, and the content length so far (split for the rlimit).
#[verifier::spinoff_prover]
fn va_push_num(a: &mut ValAuto, c: u8)
    requires
        old(a).d < u32::MAX,
    ensures
        *final(a) == (ValAuto {
            d: if is_digit(c) { (old(a).d + 1) as u32 } else { 0 },
            pre: if is_digit(c) { old(a).pre } else { c },
            noat: old(a).noat && c != 64,
            digits: old(a).digits && is_digit(c),
            acc: final(a).acc,
            big: final(a).big,
            ..*old(a)
        }),
        va_acc(*final(a)) == cl_sat(va_acc(*old(a)) * 10 + if is_digit(c) { (c - 48) as int } else { 0int }),
{
    let dig = 48 <= c && c <= 57;
    if dig {
        a.d = a.d + 1;
    } else {
        a.d = 0;
        a.pre = c;
    }
    a.noat = a.noat && c != 64;
    a.digits = a.digits && dig;
    let (acc, big) = cl_acc_push(a.acc, a.big, c);
    a.acc = acc;
    a.big = big;
}

/// The next byte `c`; `tb` is the target's byte at this position, if it has one.
#[verifier::spinoff_prover]
fn va_push(a: &mut ValAuto, c: u8, tb: Option<u8>, Ghost(q): Ghost<Seq<u8>>, Ghost(t): Ghost<Option<Seq<u8>>>)
    requires
        va_ok(*old(a), q, t),
        q.len() < 0x1_0000,
        tb == match t {
            Some(w) => if q.len() < w.len() {
                Some(w[q.len() as int])
            } else {
                None::<u8>
            },
            None => None::<u8>,
        },
    ensures
        va_ok(*final(a), q.push(c), t),
{
    let ghost a0 = *a;
    proof {
        reveal(va_ok);
        lemma_va_bounds(*a, q, t);
    }
    va_push_val(a, c);
    va_push_num(a, c);
    uri_push(&mut a.u, c, Ghost(q));
    a.eq = eq_push(a.eq, c, tb, Ghost(q), Ghost(t));
    a.n = a.n + 1;
    proof {
        lemma_va_push(a0, *a, q, c, t);
    }
}

// =============================================================================
// Byte comparisons
// =============================================================================

/// The literals' lengths.
proof fn lemma_lit_lens()
    ensures
        lit_method().len() == 7,
        lit_scheme().len() == 7,
        lit_authority().len() == 10,
        lit_path().len() == 5,
        lit_connection().len() == 10,
        lit_keep_alive().len() == 10,
        lit_proxy_connection().len() == 16,
        lit_transfer_encoding().len() == 17,
        lit_upgrade().len() == 7,
        lit_te().len() == 2,
        lit_content_length().len() == 14,
        lit_cookie().len() == 6,
        lit_host().len() == 4,
        lit_trailers().len() == 8,
        lit_connect().len() == 7,
        lit_http().len() == 4,
        lit_https().len() == 5,
{
}

/// ASCII uppercase folded to lowercase when `ci`.
fn fold(ci: bool, b: u8) -> (r: u8)
    ensures
        r == fold_ci(ci, b),
{
    if ci && 65 <= b && b <= 90 {
        b + 32
    } else {
        b
    }
}

/// `a[off..off + len]` equal to `lit` (case folded when `ci`): `len + 1` units.
fn arena_eq(a: &Arena, off: usize, len: usize, lit: &[u8], ci: bool, Tracked(bud): Tracked<&mut Budget>) -> (r: bool)
    requires
        a.wf(),
        off + len <= a@.len(),
        len <= 17,
        old(bud).n() >= 18,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == if ci {
            eq_ci(a@.subrange(off as int, off + len), lit@)
        } else {
            a@.subrange(off as int, off + len) == lit@
        },
        old(bud).n() - final(bud).n() <= len + 1,
{
    let ghost s = a@.subrange(off as int, off + len);
    tick(Tracked(bud), 1);
    if len != lit.len() {
        return false;
    }
    let ghost b0 = bud.n();
    proof {
        a.lemma_wf();
    }
    let mut i: usize = 0;
    while i < len
        invariant
            owed(*bud, ask_z()) <= owed(*old(bud), ask_z()),
            bud.asked() <= old(bud).asked(),
            old(bud).n() - b0 == 1,
            a@.len() <= ARENA_MAX,
            a.wf(),
            off + len <= a@.len(),
            len == lit@.len(),
            len <= 17,
            s == a@.subrange(off as int, off + len),
            i <= len,
            forall|j: int| 0 <= j < i ==> fold_ci(ci, #[trigger] s[j]) == lit@[j],
            b0 - bud.n() == i,
            b0 >= 17,
        decreases len - i,
    {
        tick(Tracked(bud), 1);
        let c = fold(ci, a.get(off + i));
        if c != lit[i] {
            proof {
                if ci {
                    assert(fold_ci(ci, s[i as int]) != lit@[i as int]);
                } else {
                    assert(s[i as int] != lit@[i as int]);
                }
            }
            return false;
        }
        i = i + 1;
    }
    proof {
        if !ci {
            assert(s =~= lit@);
        }
    }
    true
}

/// `name_class` of `a[off..off + len]`, by its length: at most three literals of that length compared.
fn class_of(a: &Arena, off: usize, len: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: u8)
    requires
        a.wf(),
        off + len <= a@.len(),
        old(bud).n() >= 64,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r == name_class(a@.subrange(off as int, off + len)),
        old(bud).n() - final(bud).n() <= 64,
{
    let ghost n = a@.subrange(off as int, off + len);
    proof {
        lemma_lit_lens();
    }
    tick(Tracked(bud), 1);
    if len == 2 {
        if arena_eq(a, off, len, &x_te(), false, Tracked(bud)) { NC_TE } else { NC_OTHER }
    } else if len == 4 {
        if arena_eq(a, off, len, &x_host(), false, Tracked(bud)) { NC_HOST } else { NC_OTHER }
    } else if len == 5 {
        if arena_eq(a, off, len, &x_path(), false, Tracked(bud)) { NC_PATH } else { NC_OTHER }
    } else if len == 6 {
        if arena_eq(a, off, len, &x_cookie(), false, Tracked(bud)) { NC_COOKIE } else { NC_OTHER }
    } else if len == 7 {
        if arena_eq(a, off, len, &x_method(), false, Tracked(bud)) {
            NC_METHOD
        } else if arena_eq(a, off, len, &x_scheme(), false, Tracked(bud)) {
            NC_SCHEME
        } else if arena_eq(a, off, len, &x_upgrade(), false, Tracked(bud)) {
            NC_UPGRADE
        } else {
            NC_OTHER
        }
    } else if len == 10 {
        if arena_eq(a, off, len, &x_authority(), false, Tracked(bud)) {
            NC_AUTHORITY
        } else if arena_eq(a, off, len, &x_connection(), false, Tracked(bud)) {
            NC_CONNECTION
        } else if arena_eq(a, off, len, &x_keep_alive(), false, Tracked(bud)) {
            NC_KEEP_ALIVE
        } else {
            NC_OTHER
        }
    } else if len == 14 {
        if arena_eq(a, off, len, &x_content_length(), false, Tracked(bud)) { NC_CONTENT_LENGTH } else { NC_OTHER }
    } else if len == 16 {
        if arena_eq(a, off, len, &x_proxy_connection(), false, Tracked(bud)) {
            NC_PROXY_CONNECTION
        } else {
            NC_OTHER
        }
    } else if len == 17 {
        if arena_eq(a, off, len, &x_transfer_encoding(), false, Tracked(bud)) {
            NC_TRANSFER_ENCODING
        } else {
            NC_OTHER
        }
    } else {
        NC_OTHER
    }
}

/// Seven flags in the low bits.
#[verifier::spinoff_prover]
fn bits7(b0: bool, b1: bool, b2: bool, b3: bool, b4: bool, b5: bool, b6: bool) -> (r: u16)
    ensures
        r < 0x80,
        (r & 0x1 != 0) == b0,
        (r & 0x2 != 0) == b1,
        (r & 0x4 != 0) == b2,
        (r & 0x8 != 0) == b3,
        (r & 0x10 != 0) == b4,
        (r & 0x20 != 0) == b5,
        (r & 0x40 != 0) == b6,
{
    let x0: u16 = if b0 { 0x1 } else { 0 };
    let x1: u16 = if b1 { 0x2 } else { 0 };
    let x2: u16 = if b2 { 0x4 } else { 0 };
    let x3: u16 = if b3 { 0x8 } else { 0 };
    let x4: u16 = if b4 { 0x10 } else { 0 };
    let x5: u16 = if b5 { 0x20 } else { 0 };
    let x6: u16 = if b6 { 0x40 } else { 0 };
    let f = x0 | x1 | x2 | x3 | x4 | x5 | x6;
    proof {
        assert(f < 0x80 && f & 0x1 == x0 && f & 0x2 == x1 && f & 0x4 == x2 && f & 0x8 == x3 && f & 0x10 == x4 && f & 0x20 == x5
            && f & 0x40 == x6) by (bit_vector)
            requires
                x0 == 0 || x0 == 0x1,
                x1 == 0 || x1 == 0x2,
                x2 == 0 || x2 == 0x4,
                x3 == 0 || x3 == 0x8,
                x4 == 0 || x4 == 0x10,
                x5 == 0 || x5 == 0x20,
                x6 == 0 || x6 == 0x40,
                f == x0 | x1 | x2 | x3 | x4 | x5 | x6,
        ;
    }
    f
}

/// The summary's flag bits, packed (`flags_sum`).
#[verifier::spinoff_prover]
fn pack(s: &LineSum) -> (r: u16)
    ensures
        flags_sum(s.class, r, s.pch) == *s,
{
    let a = bits7(s.name_ok, s.pseudo, s.value_ok, s.no_at, s.af, s.trailers, s.connect);
    let b = bits7(s.http, s.https, s.cl, s.eq_prev, s.tok, s.auth, s.sch);
    let f = a | (b << 7u16);
    proof {
        assert(f & 0x1 == a & 0x1 && f & 0x2 == a & 0x2 && f & 0x4 == a & 0x4 && f & 0x8 == a & 0x8 && f & 0x10 == a & 0x10
            && f & 0x20 == a & 0x20 && f & 0x40 == a & 0x40) by (bit_vector)
            requires
                f == a | (b << 7u16),
        ;
        assert((f & 0x80 != 0) == (b & 0x1 != 0) && (f & 0x100 != 0) == (b & 0x2 != 0) && (f & 0x200 != 0) == (b & 0x4 != 0)
            && (f & 0x400 != 0) == (b & 0x8 != 0) && (f & 0x800 != 0) == (b & 0x10 != 0) && (f & 0x1000 != 0) == (b & 0x20 != 0)
            && (f & 0x2000 != 0) == (b & 0x40 != 0)) by (bit_vector)
            requires
                f == a | (b << 7u16),
                a < 0x80,
                b < 0x80,
        ;
    }
    f
}


// =============================================================================
// The decoder: state and invariant
// =============================================================================

/// The prefix integer's prefix width in phase `ph` (0: no integer in this phase).
pub open spec fn tok_n(ph: Ph) -> u8 {
    match ph {
        Ph::Ric => 8,
        Ph::Base => 7,
        Ph::Idx => 6,
        Ph::NameRef => 4,
        Ph::NameLen => 3,
        Ph::ValLen => 7,
        _ => 0,
    }
}

fn tok_width(ph: &Ph) -> (r: u8)
    ensures
        r == tok_n(*ph),
{
    match ph {
        Ph::Ric => 8,
        Ph::Base => 7,
        Ph::Idx => 6,
        Ph::NameRef => 4,
        Ph::NameLen => 3,
        Ph::ValLen => 7,
        _ => 0,
    }
}

impl Ph {
    fn is_val_str(&self) -> (r: bool)
        ensures
            r == (*self is ValStr),
    {
        match self {
            Ph::ValStr => true,
            _ => false,
        }
    }
}

pub open spec fn opt_idx(o: Option<usize>) -> Option<int> {
    match o {
        Some(k) => Some(k as int),
        None => None,
    }
}

/// The value a line is compared with: line `tgt`'s.
pub open spec fn tgt_val(f: Fields, tgt: Option<usize>) -> Option<Seq<u8>> {
    match tgt {
        Some(k) => Some(f[k as int].1),
        None => None,
    }
}

/// `tgt` is the first line named as class `class`'s target, and `tvl` its value's length.
pub open spec fn tgt_ok(f: Fields, class: u8, tgt: Option<usize>, tvl: usize) -> bool {
    &&& opt_idx(tgt) == match class_target(class) {
        Some(t) => find_name(f, t),
        None => None,
    }
    &&& tgt matches Some(k) ==> k < f.len() && tvl == f[k as int].1.len()
}

/// The two names with a comparison target are told apart by their class.
proof fn lemma_class_lits(n: Seq<u8>)
    ensures
        (name_class(n) == NC_CONTENT_LENGTH) == (n == lit_content_length()),
        (name_class(n) == NC_AUTHORITY) == (n == lit_authority()),
{
    lemma_lit_lens();
}

proof fn lemma_huf_init_wf()
    ensures
        huf_wf(huf_init()),
{
    lemma2_to64();
}

/// A summary with only its class set (a filler until the line's value is known).
fn blank_sum(class: u8) -> (r: LineSum)
    ensures
        r.class == class,
{
    LineSum {
        class,
        name_ok: false,
        pseudo: false,
        value_ok: false,
        no_at: false,
        af: false,
        trailers: false,
        connect: false,
        http: false,
        https: false,
        cl: false,
        eq_prev: true,
        tok: false,
        auth: false,
        sch: false,
        pch: false,
    }
}

/// Room for a record push (`Chunks::push_w_b` asks for it; it charges `chunks_cost`).
pub open spec fn c_rec() -> nat {
    (4 + CHUNK + MAX_CHUNKS) as nat
}

/// The decoder: the machine's exec state, the section built so far, the current line's storage and automata.
pub struct SectionDec {
    ph: Ph,
    tok: [u8; 12],
    tlen: usize,
    huff: bool,
    rem: u64,
    hd: HufDec,
    left: u64,
    fail: Option<BoundedError>,
    sec: Section,
    /// The current line's name is static entry `sidx`.
    nstatic: bool,
    sidx: u8,
    /// Where the current line's bytes start in the arena, and how many of its name and value are stored.
    at: usize,
    nlen: usize,
    vlen: usize,
    /// The line's decoded size so far (32 + name + value) while it fits `left` (`store`): past that the line can only
    /// fail, and its bytes are no longer stored.
    size: u64,
    store: bool,
    na: NameAuto,
    va: ValAuto,
    /// The name part of the line's summary.
    ns: LineSum,
    /// The line whose value this line's is compared with (`eq_prev`), and that value's length.
    tgt: Option<usize>,
    tvl: usize,
    /// The first `content-length` and `:authority` lines.
    cl_line: Option<usize>,
    auth_line: Option<usize>,
    g_raw: Ghost<Seq<u8>>,
    g_name: Ghost<Seq<u8>>,
    g_hl: Ghost<nat>,
    g_cur: Ghost<Seq<u8>>,
    /// The current string's decoded bytes so far.
    g_out: Ghost<Seq<u8>>,
}

impl View for SectionDec {
    type V = SecS;

    closed spec fn view(&self) -> SecS {
        SecS {
            ph: self.ph,
            tok: self.tok@.take(self.tlen as int),
            huff: self.huff,
            rem: self.rem as nat,
            raw: self.g_raw@,
            name: self.g_name@,
            hl: self.g_hl@,
            cur: self.g_cur@,
            lines: self.sec@,
            left: self.left,
            fail: self.fail,
        }
    }
}

impl SectionDec {
    spec fn tokv(&self) -> Seq<u8> {
        self.tok@.take(self.tlen as int)
    }

    spec fn alen(&self) -> nat {
        self.sec.arena@.len()
    }

    spec fn rlen(&self) -> nat {
        self.sec@.len()
    }

    /// The current line's decoded bytes so far.
    spec fn dlen(&self) -> nat {
        match self.ph {
            Ph::NameStr => self.g_out@.len(),
            Ph::ValLen => self.g_name@.len(),
            Ph::ValStr => self.g_name@.len() + self.g_out@.len(),
            _ => 0,
        }
    }

    spec fn wf_tok(&self) -> bool {
        &&& self.tlen <= 11
        &&& self.fail is None && tok_n(self.ph) != 0 ==> rfc_prefix_int(tok_n(self.ph), self.tokv()) is Incomplete
    }

    /// The current string's decoded bytes are what its raw bytes so far decode to.
    spec fn wf_raw(&self) -> bool {
        if self.huff {
            huf_of(self.hd, self.g_out@) == huf_run(huf_init(), self.g_raw@) && huf_wf(huf_of(self.hd, self.g_out@))
        } else {
            self.g_out@ == self.g_raw@
        }
    }

    spec fn wf_str(&self) -> bool {
        self.fail is None && (self.ph is NameStr || self.ph is ValStr) ==> self.rem >= 1 && self.wf_raw()
    }

    spec fn wf_sec(&self) -> bool {
        &&& self.sec.wf()
        &&& self.at <= self.alen()
        // What the completed lines took: their stored bytes and 32 a line.
        &&& self.at + 32 * self.rlen() + self.left <= MAX_FIELD_SECTION_SIZE
        &&& opt_idx(self.cl_line) == find_name(self.sec@, lit_content_length())
        &&& opt_idx(self.auth_line) == find_name(self.sec@, lit_authority())
    }

    /// The line's decoded size and storage.
    spec fn wf_store(&self) -> bool {
        &&& self.store ==> self.size == 32 + self.dlen() && self.size <= self.left && self.alen() == self.at
            + self.nlen + self.vlen
        &&& !self.store ==> 32 + self.dlen() > self.left
    }

    /// The name part, once the name is known.
    spec fn wf_name(&self) -> bool {
        &&& self.nstatic ==> self.nlen == 0 && (self.sidx as u64) < STATIC_TABLE_LEN && self.g_name@
            == spec_static_entry(self.sidx as nat)->Some_0.0
        &&& !self.nstatic && self.store ==> self.nlen == self.g_name@.len() && self.sec.arena@.subrange(
            self.at as int,
            self.at + self.nlen,
        ) == self.g_name@
        &&& self.store ==> name_sum_ok(self.g_name@, self.ns) && tgt_ok(self.sec@, self.ns.class, self.tgt, self.tvl)
    }

    /// The current line's storage, size and automata.
    spec fn wf_line(&self) -> bool {
        match self.ph {
            Ph::NameStr => self.wf_store() && !self.nstatic && self.vlen == 0 && (self.store ==> self.nlen
                == self.g_out@.len() && self.sec.arena@.subrange(self.at as int, self.at + self.nlen) == self.g_out@
                && na_ok(self.na, self.g_out@)),
            Ph::ValLen => self.wf_store() && self.vlen == 0 && self.wf_name() && (self.store ==> va_ok(
                self.va,
                Seq::empty(),
                tgt_val(self.sec@, self.tgt),
            )),
            Ph::ValStr => self.wf_store() && self.wf_name() && (self.store ==> self.vlen == self.g_out@.len()
                && self.sec.arena@.subrange(self.at + self.nlen, self.at + self.nlen + self.vlen) == self.g_out@
                && va_ok(self.va, self.g_out@, tgt_val(self.sec@, self.tgt))),
            _ => !self.nstatic && self.nlen == 0 && self.vlen == 0 && self.alen() == self.at,
        }
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.wf_tok()
        &&& self.wf_str()
        &&& self.wf_sec()
        &&& self.fail is None ==> self.wf_line()
    }

    pub closed spec fn bytes(&self) -> nat {
        self.sec.bytes()
    }

    /// Completed line `i`'s summary.
    pub closed spec fn sum_at(&self, i: int) -> LineSum {
        self.sec.sum_at(i)
    }

    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            self.bytes() <= section_bytes_max(),
            self.bytes() + LINE_SPARE * self@.lines.len() <= section_bytes_max(),
            self@.lines.len() <= MAX_LINES,
            forall|i: int| 0 <= i < self@.lines.len() ==> line_sum_ok(self@.lines, i, #[trigger] self.sum_at(i)),
    {
        self.sec.lemma_wf();
    }

    /// No allocation.
    pub fn new() -> (r: SectionDec)
        ensures
            r.wf(),
            r@ == sec_init(),
            r.bytes() == 0,
    {
        let r = SectionDec {
            ph: Ph::Ric,
            tok: [0u8; 12],
            tlen: 0,
            huff: false,
            rem: 0,
            hd: huf_new(),
            left: 32768,
            fail: None,
            sec: Section::empty(),
            nstatic: false,
            sidx: 0,
            at: 0,
            nlen: 0,
            vlen: 0,
            size: 32,
            store: true,
            na: na_new(),
            va: va_new(Ghost(None)),
            ns: blank_sum(NC_OTHER),
            tgt: None,
            tvl: 0,
            cl_line: None,
            auth_line: None,
            g_raw: Ghost(Seq::empty()),
            g_name: Ghost(Seq::empty()),
            g_hl: Ghost(0),
            g_cur: Ghost(Seq::empty()),
            g_out: Ghost(Seq::empty()),
        };
        proof {
            assert(r.tokv() =~= Seq::<u8>::empty());
            r.sec.lemma_arena();
        }
        r
    }

    /// Completed lines so far.
    pub fn lines(&self) -> (r: usize)
        requires
            self.wf(),
        ensures
            r == self@.lines.len(),
    {
        self.sec.len()
    }

    /// Completed line `i`'s summary, O(1).
    pub fn sum(&self, i: usize) -> (r: LineSum)
        requires
            self.wf(),
            i < self@.lines.len(),
        ensures
            r == self.sum_at(i as int),
    {
        self.sec.sum(i)
    }

    pub fn failed(&self) -> (r: bool)
        ensures
            r == (self@.fail is Some),
    {
        self.fail.is_some()
    }

    /// The section's error decided: the machine stops (`sec_failed`).
    fn set_fail(&mut self, e: BoundedError)
        requires
            old(self).wf_sec(),
        ensures
            final(self)@ == sec_failed(old(self)@, e),
            final(self).wf(),
            final(self).sec == old(self).sec,
    {
        self.fail = Some(e);
        self.ph = Ph::Line;
        self.tlen = 0;
        self.huff = false;
        self.rem = 0;
        self.g_raw = Ghost(Seq::empty());
        self.g_name = Ghost(Seq::empty());
        self.g_hl = Ghost(0);
        self.g_cur = Ghost(Seq::empty());
        proof {
            assert(self.tokv() =~= Seq::<u8>::empty());
        }
    }

    /// A decoded byte `c` of the current string: stored while the line's decoded size fits, and fed to the name's or
    /// the value's automata (cost 6 and the arena push).
    fn take_b(&mut self, c: u8, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf_sec(),
            old(self).fail is None,
            old(self).ph is NameStr || old(self).ph is ValStr,
            old(self).wf_line(),
            old(bud).n() >= 6 + arena_cost(old(self).alen(), old(self).alen() + 1),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() + old(self).bytes() <= old(bud).asked() + final(self).bytes(),
            final(self)@ == old(self)@,
            final(self).g_out@ == old(self).g_out@.push(c),
            final(self).hd == old(self).hd,
            final(self).huff == old(self).huff,
            final(self).ph == old(self).ph,
            final(self).fail == old(self).fail,
            final(self).tlen == old(self).tlen,
            final(self).rem == old(self).rem,
            final(self).g_raw == old(self).g_raw,
            final(self).wf_sec(),
            final(self).wf_line(),
            old(self).alen() <= final(self).alen() <= old(self).alen() + 1,
            forall|i: int| 0 <= i < old(self).rlen() ==> #[trigger] final(self).sec.sum_at(i) == old(self).sec.sum_at(i),
            old(bud).n() - final(bud).n() <= 6 + arena_cost(old(self).alen(), final(self).alen()),
    {
        tick(Tracked(bud), 6);
        let ghost q = self.g_out@;
        let ghost t = tgt_val(self.sec@, self.tgt);
        let ghost a0 = self.sec.arena@;
        self.g_out = Ghost(self.g_out@.push(c));
        if self.store && self.size < self.left {
            proof {
                self.sec.lemma_arena();
                self.sec.arena.lemma_wf();
            }
            self.size = self.size + 1;
            self.sec.push_byte_b(c, Tracked(bud));
            if self.ph.is_val_str() {
                let tb = match self.tgt {
                    Some(k) => if self.vlen < self.tvl {
                        Some(self.sec.value_byte(k, self.vlen))
                    } else {
                        None
                    },
                    None => None,
                };
                va_push(&mut self.va, c, tb, Ghost(q), Ghost(t));
                proof {
                    assert(self.sec.arena@.subrange(self.at + self.nlen, self.at + self.nlen + self.vlen + 1)
                        =~= a0.subrange(self.at + self.nlen, self.at + self.nlen + self.vlen).push(c));
                    assert(self.sec.arena@.subrange(self.at as int, self.at + self.nlen) =~= a0.subrange(
                        self.at as int,
                        self.at + self.nlen,
                    ));
                }
                self.vlen = self.vlen + 1;
            } else {
                na_push(&mut self.na, c, Ghost(q));
                proof {
                    assert(self.sec.arena@.subrange(self.at as int, self.at + self.nlen + 1) =~= a0.subrange(
                        self.at as int,
                        self.at + self.nlen,
                    ).push(c));
                }
                self.nlen = self.nlen + 1;
            }
        } else {
            self.store = false;
        }
    }
}


// =============================================================================
// Line completion helpers
// =============================================================================

/// The name known, the value's length next (`sec_str_end` of a name, `sec_tok` of a static name reference).
pub open spec fn sec_name_known(s: SecS, name: Seq<u8>) -> SecS {
    SecS {
        ph: Ph::ValLen,
        tok: Seq::empty(),
        huff: false,
        rem: 0,
        raw: Seq::empty(),
        name,
        hl: s.cur.len(),
        cur: s.cur,
        lines: s.lines,
        left: s.left,
        fail: None,
    }
}

proof fn lemma_digits_val_nonneg(q: Seq<u8>)
    ensures
        digits_val(q) >= 0,
    decreases q.len(),
{
    if q.len() > 0 {
        lemma_digits_val_nonneg(q.drop_last());
    }
}

/// `v`'s equality with the four literals a request reads a value as, by its length: at most one compared.
fn value_lits(a: &Arena, off: usize, len: usize, Tracked(bud): Tracked<&mut Budget>) -> (r: (bool, bool, bool, bool))
    requires
        a.wf(),
        off + len <= a@.len(),
        old(bud).n() >= 19,
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r.0 == (a@.subrange(off as int, off + len) == lit_trailers()),
        r.1 == (a@.subrange(off as int, off + len) == lit_connect()),
        r.2 == eq_ci(a@.subrange(off as int, off + len), lit_http()),
        r.3 == eq_ci(a@.subrange(off as int, off + len), lit_https()),
        old(bud).n() - final(bud).n() <= 19,
{
    proof {
        lemma_lit_lens();
    }
    tick(Tracked(bud), 1);
    if len == 8 {
        (arena_eq(a, off, len, &x_trailers(), false, Tracked(bud)), false, false, false)
    } else if len == 7 {
        (false, arena_eq(a, off, len, &x_connect(), false, Tracked(bud)), false, false)
    } else if len == 4 {
        (false, false, arena_eq(a, off, len, &x_http(), true, Tracked(bud)), false)
    } else if len == 5 {
        (false, false, false, arena_eq(a, off, len, &x_https(), true, Tracked(bud)))
    } else {
        (false, false, false, false)
    }
}

/// Line `x`'s summary `s` over the lines `f` it follows: its parts.
proof fn lemma_line_sum(f: Fields, x: (Seq<u8>, Seq<u8>), s: LineSum)
    requires
        name_sum_ok(x.0, s),
        value_sum_ok(x.1, s),
        s.eq_prev == match class_target(s.class) {
            Some(t) => match lookup(f, t) {
                Some(w) => x.1 == w,
                None => true,
            },
            None => true,
        },
    ensures
        line_sum_ok(f.push(x), f.len() as int, s),
{
    assert(f.push(x).take(f.len() as int) =~= f);
}

/// A value of at most one byte run through `ValAuto` against target line `tgt` (`tvl` its value's length).
fn short_va(sec: &Section, v: &[u8], tgt: Option<usize>, tvl: usize) -> (r: ValAuto)
    requires
        sec.wf(),
        v@.len() <= 1,
        tgt matches Some(k) ==> k < sec@.len() && tvl == sec@[k as int].1.len(),
    ensures
        va_ok(r, v@, tgt_val(sec@, tgt)),
{
    let ghost t = tgt_val(sec@, tgt);
    let mut va = va_new(Ghost(t));
    if v.len() == 1 {
        let tb = match tgt {
            Some(k) => if 0 < tvl {
                Some(sec.value_byte(k, 0))
            } else {
                None
            },
            None => None,
        };
        va_push(&mut va, v[0], tb, Ghost(Seq::empty()), Ghost(t));
        proof {
            assert(Seq::<u8>::empty().push(v[0]) =~= v@);
        }
    } else {
        proof {
            assert(v@ =~= Seq::<u8>::empty());
        }
    }
    va
}

/// Static entry `i`'s value run through `ValAuto` when its class `class` has a comparison target (such values are at
/// most one byte, `lemma_static_target_short`), O(1).
fn static_va(sec: &Section, i: u8, class: u8, v: &[u8], tgt: Option<usize>, tvl: usize) -> (r: ValAuto)
    requires
        sec.wf(),
        (i as u64) < STATIC_TABLE_LEN,
        v@ == spec_static_entry(i as nat)->Some_0.1,
        class == name_class(spec_static_entry(i as nat)->Some_0.0),
        tgt matches Some(k) ==> k < sec@.len() && tvl == sec@[k as int].1.len(),
    ensures
        class_target(class) is Some ==> va_ok(r, v@, tgt_val(sec@, tgt)),
{
    if class == NC_CONTENT_LENGTH || class == NC_HOST {
        proof {
            lemma_static_target_short(i as nat);
        }
        short_va(sec, v, tgt, tvl)
    } else {
        va_new(Ghost(tgt_val(sec@, tgt)))
    }
}

/// Line `x`'s comparison with its class's target (`eq_prev`), and the lines' first content-length once `x` is pushed.
/// A class with a target has had `va` run over `x`'s value.
fn line_tail(
    sec: &Section,
    cl_line: Option<usize>,
    class: u8,
    va: &ValAuto,
    tgt: Option<usize>,
    tvl: usize,
    Ghost(x): Ghost<(Seq<u8>, Seq<u8>)>,
) -> (r: (bool, Option<u64>))
    requires
        sec.wf(),
        class == name_class(x.0),
        tgt_ok(sec@, class, tgt, tvl),
        class_target(class) is Some ==> va_ok(*va, x.1, tgt_val(sec@, tgt)),
        opt_idx(cl_line) == find_name(sec@, lit_content_length()),
    ensures
        r.0 == match class_target(class) {
            Some(t) => match lookup(sec@, t) {
                Some(w) => x.1 == w,
                None => true,
            },
            None => true,
        },
        r.1 == rfc_content_length(sec@.push(x)),
{
    let ghost f = sec@;
    let ghost v = x.1;
    proof {
        reveal(va_ok);
        lemma_class_lits(x.0);
        lemma_lit_lens();
        lemma_find_name_push(f, x, lit_content_length());
        lemma_find_name(f, lit_content_length());
    }
    let eq = match tgt {
        Some(_) => va.eq && va.n as usize == tvl,
        None => true,
    };
    proof {
        if let Some(t) = class_target(class) {
            lemma_find_name(f, t);
            lemma_value_inv(v);
            if let Some(k) = tgt {
                let w = f[k as int].1;
                assert(lookup(f, t) == Some(w));
                if va.eq && va.n == tvl {
                    assert(v =~= w);
                }
                if v == w {
                    assert(w.take(w.len() as int) =~= w);
                }
            }
        }
    }
    let cl = if class == NC_CONTENT_LENGTH && cl_line.is_none() {
        proof {
            lemma_cl_inv(v);
            lemma_digits_val_nonneg(v);
            let g = f.push(x);
            assert(find_name(g, lit_content_length()) == Some(f.len() as int));
            assert(lookup(g, lit_content_length()) == Some(v));
        }
        if va.n > 0 && va.digits && !va.big {
            Some(va.acc)
        } else {
            None
        }
    } else {
        proof {
            let g = f.push(x);
            match find_name(f, lit_content_length()) {
                Some(k) => {
                    assert(g[k] == f[k]);
                },
                None => {},
            }
            assert(lookup(g, lit_content_length()) == lookup(f, lit_content_length()));
        }
        sec.content_length()
    };
    (eq, cl)
}

// =============================================================================
// The decoder: steps
// =============================================================================

impl SectionDec {
    /// The comparison target for class `class`: the first `content-length` or `:authority` line.
    fn target(&self, class: u8) -> (r: (Option<usize>, usize))
        requires
            self.wf_sec(),
        ensures
            tgt_ok(self.sec@, class, r.0, r.1),
    {
        proof {
            lemma_find_name(self.sec@, lit_content_length());
            lemma_find_name(self.sec@, lit_authority());
        }
        let t = if class == NC_CONTENT_LENGTH {
            self.cl_line
        } else if class == NC_HOST {
            self.auth_line
        } else {
            None
        };
        let l = match t {
            Some(k) => self.sec.value_len(k),
            None => 0,
        };
        (t, l)
    }

    /// The line `x` appended to the section, the first `content-length` and `:authority` lines kept: nothing else moves.
    fn add_line_b(&mut self, rec: LineRec, cl: Option<u64>, Ghost(x): Ghost<(Seq<u8>, Seq<u8>)>, Tracked(bud): Tracked<
        &mut Budget,
    >)
        requires
            old(self).sec.wf(),
            opt_idx(old(self).cl_line) == find_name(old(self).sec@, lit_content_length()),
            opt_idx(old(self).auth_line) == find_name(old(self).sec@, lit_authority()),
            rec_ok(old(self).alen(), rec),
            x == (rec_name(old(self).sec.arena@, rec), rec_value(old(self).sec.arena@, rec)),
            line_sum_ok(old(self).sec@.push(x), old(self).rlen() as int, flags_sum(rec.class, rec.flags, rec.pch)),
            rec.class == name_class(x.0),
            cl == rfc_content_length(old(self).sec@.push(x)),
            old(self).rlen() < MAX_LINES,
            sec_fits(old(self).alen(), old(self).rlen() + 1),
            old(bud).n() >= c_rec(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() + old(self).bytes() <= old(bud).asked() + final(self).bytes(),
            final(self).sec.wf(),
            final(self).sec@ == old(self).sec@.push(x),
            final(self).sec.arena@ == old(self).sec.arena@,
            forall|i: int| 0 <= i < old(self).rlen() ==> #[trigger] final(self).sec.sum_at(i) == old(self).sec.sum_at(i),
            opt_idx(final(self).cl_line) == find_name(final(self).sec@, lit_content_length()),
            opt_idx(final(self).auth_line) == find_name(final(self).sec@, lit_authority()),
            final(self).at == old(self).at,
            final(self).left == old(self).left,
            final(self).fail == old(self).fail,
            final(self).tok == old(self).tok,
            final(self).g_cur == old(self).g_cur,
            old(bud).n() - final(bud).n() == chunks_cost(old(self).rlen(), old(self).rlen() + 1),
    {
        let ghost f = self.sec@;
        let r = self.sec.len();
        proof {
            lemma_class_lits(x.0);
            lemma_find_name_push(f, x, lit_content_length());
            lemma_find_name_push(f, x, lit_authority());
        }
        if self.cl_line.is_none() && rec.class == NC_CONTENT_LENGTH {
            self.cl_line = Some(r);
        }
        if self.auth_line.is_none() && rec.class == NC_AUTHORITY {
            self.auth_line = Some(r);
        }
        self.sec.push_line_b(rec, Ghost(x), cl, Tracked(bud));
    }

    /// Completes the current line as `x` (stored as `rec`, its summary in `rec`'s class and flags; `fls` its
    /// `field_line_size`, within `left`): `sec_line`'s push.
    fn push_line_b(
        &mut self,
        rec: LineRec,
        fls: u64,
        cl: Option<u64>,
        Ghost(x): Ghost<(Seq<u8>, Seq<u8>)>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            old(self).wf_sec(),
            old(self).fail is None,
            rec_ok(old(self).alen(), rec),
            x == (rec_name(old(self).sec.arena@, rec), rec_value(old(self).sec.arena@, rec)),
            line_sum_ok(old(self).sec@.push(x), old(self).rlen() as int, flags_sum(rec.class, rec.flags, rec.pch)),
            rec.class == name_class(x.0),
            cl == rfc_content_length(old(self).sec@.push(x)),
            fls == field_line_size(x),
            fls <= old(self).left,
            old(self).alen() <= old(self).at + x.0.len() + x.1.len(),
            old(bud).n() >= 2 + c_rec(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() + old(self).bytes() <= old(bud).asked() + final(self).bytes(),
            final(self)@ == sec_line(old(self)@, x),
            final(self).wf(),
            final(self).sec@ == old(self).sec@.push(x),
            final(self).alen() == old(self).alen(),
            forall|i: int| 0 <= i < old(self).rlen() ==> #[trigger] final(self).sec.sum_at(i) == old(self).sec.sum_at(i),
            old(bud).n() - final(bud).n() <= 2 + chunks_cost(old(self).rlen(), old(self).rlen() + 1),
    {
        tick(Tracked(bud), 2);
        let ghost a = self.sec.arena@;
        let ghost f = self.sec@;
        proof {
            assert(self.alen() + 32 * (f.len() + 1) + (self.left - fls) <= MAX_FIELD_SECTION_SIZE);
        }
        self.add_line_b(rec, cl, Ghost(x), Tracked(bud));
        proof {
            assert(self.sec.arena@ == a);
        }
        self.left = self.left - fls;
        self.at = self.sec.arena.len();
        self.ph = Ph::Line;
        self.tlen = 0;
        self.huff = false;
        self.rem = 0;
        self.nstatic = false;
        self.nlen = 0;
        self.vlen = 0;
        self.g_raw = Ghost(Seq::empty());
        self.g_name = Ghost(Seq::empty());
        self.g_hl = Ghost(0);
        self.g_cur = Ghost(Seq::empty());
        proof {
            assert(self.tokv() =~= Seq::<u8>::empty());
        }
    }

    /// Static entry `i` as the next line: its record (summary included) and the first content-length after it.
    #[verifier::spinoff_prover]
    fn idx_rec(&self, i: u8) -> (r: (LineRec, Option<u64>))
        requires
            self.wf_sec(),
            (i as u64) < STATIC_TABLE_LEN,
        ensures
            rec_ok(self.alen(), r.0),
            spec_static_entry(i as nat)->Some_0 == (rec_name(self.sec.arena@, r.0), rec_value(self.sec.arena@, r.0)),
            line_sum_ok(
                self.sec@.push(spec_static_entry(i as nat)->Some_0),
                self.rlen() as int,
                flags_sum(r.0.class, r.0.flags, r.0.pch),
            ),
            r.1 == rfc_content_length(self.sec@.push(spec_static_entry(i as nat)->Some_0)),
            r.0.class == name_class(spec_static_entry(i as nat)->Some_0.0),
    {
        let (_n, v) = static_entry(i as u64).unwrap();
        let ghost x = spec_static_entry(i as nat)->Some_0;
        let ss = static_sum(i);
        let (tgt, tvl) = self.target(ss.class);
        let ghost t = tgt_val(self.sec@, tgt);
        let va = static_va(&self.sec, i, ss.class, v, tgt, tvl);
        let tail = line_tail(&self.sec, self.cl_line, ss.class, &va, tgt, tvl, Ghost(x));
        let sum = LineSum {
            class: ss.class,
            name_ok: ss.name_ok,
            pseudo: ss.pseudo,
            value_ok: ss.value_ok,
            no_at: ss.no_at,
            af: ss.af,
            trailers: ss.trailers,
            connect: ss.connect,
            http: ss.http,
            https: ss.https,
            cl: ss.cl,
            eq_prev: tail.0,
            tok: ss.tok,
            auth: ss.auth,
            sch: ss.sch,
            pch: ss.pch,
        };
        proof {
            lemma_line_sum(self.sec@, x, sum);
        }
        (LineRec { at: 0, nlen: 0, vlen: 0, sidx: i, kind: 2, class: sum.class, flags: pack(&sum), pch: sum.pch }, tail.1)
    }

    /// An Indexed Field Line's static index `i`: the line is the entry (`sec_line`).
    fn idx_done_b(&mut self, i: u8, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf_sec(),
            old(self).fail is None,
            old(self).ph is Idx,
            old(self).wf_line(),
            (i as u64) < STATIC_TABLE_LEN,
            old(bud).n() >= 6 + c_rec(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() + old(self).bytes() <= old(bud).asked() + final(self).bytes(),
            final(self)@ == sec_line(old(self)@, spec_static_entry(i as nat)->Some_0),
            final(self).wf(),
            final(self).alen() == old(self).alen(),
            final(self).rlen() <= old(self).rlen() + 1,
            final(self).sec@.take(old(self).rlen() as int) == old(self).sec@,
            forall|j: int| 0 <= j < old(self).rlen() ==> #[trigger] final(self).sec.sum_at(j) == old(self).sec.sum_at(j),
            old(bud).n() - final(bud).n() <= 6 + chunks_cost(old(self).rlen(), final(self).rlen()),
    {
        hide(spec_static_entry);
        tick(Tracked(bud), 4);
        let (n, v) = static_entry(i as u64).unwrap();
        let ghost x = (n@, v@);
        let nl = n.len();
        let vl = v.len();
        if nl > 0x10000 || vl > 0x10000 || 32 + nl as u64 + vl as u64 > self.left {
            self.set_fail(BoundedError::OverBudget);
            proof {
                assert(self.sec@.take(old(self).rlen() as int) =~= old(self).sec@);
            }
            return;
        }
        let (rec, cl) = self.idx_rec(i);
        self.push_line_b(rec, 32 + nl as u64 + vl as u64, cl, Ghost(x), Tracked(bud));
        proof {
            assert(self.sec@.take(old(self).rlen() as int) =~= old(self).sec@);
        }
    }

    /// A Literal Field Line with Name Reference's static index `i`: the name is the entry's (`sec_name_known`).
    fn nameref_done_b(&mut self, i: u8, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf_sec(),
            old(self).fail is None,
            old(self).ph is NameRef,
            old(self).wf_line(),
            (i as u64) < STATIC_TABLE_LEN,
            old(bud).n() >= 4,
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            final(bud).asked() <= old(bud).asked(),
            final(self)@ == sec_name_known(old(self)@, spec_static_entry(i as nat)->Some_0.0),
            final(self).wf(),
            final(self).sec == old(self).sec,
            old(bud).n() - final(bud).n() <= 4,
    {
        tick(Tracked(bud), 4);
        let (n, _v) = static_entry(i as u64).unwrap();
        let ss = static_sum(i);
        let (tgt, tvl) = self.target(ss.class);
        self.va = va_new(Ghost(tgt_val(self.sec@, tgt)));
        self.ns = ss;
        self.tgt = tgt;
        self.tvl = tvl;
        self.nstatic = true;
        self.sidx = i;
        if n.len() <= 0x10000 && 32 + n.len() as u64 <= self.left {
            self.size = 32 + n.len() as u64;
            self.store = true;
        } else {
            self.store = false;
        }
        self.ph = Ph::ValLen;
        self.tlen = 0;
        self.huff = false;
        self.rem = 0;
        self.g_raw = Ghost(Seq::empty());
        self.g_name = Ghost(n@);
        self.g_hl = Ghost(self.g_cur@.len());
        proof {
            assert(self.tokv() =~= Seq::<u8>::empty());
        }
    }

    /// A literal name finished, decoded to `g_out` (`sec_name_known`): its class and name summary.
    fn name_done_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf_sec(),
            old(self).fail is None,
            old(self).ph is NameStr,
            old(self).wf_line(),
            old(bud).n() >= 68,
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            final(bud).asked() <= old(bud).asked(),
            final(self)@ == sec_name_known(old(self)@, old(self).g_out@),
            final(self).wf(),
            final(self).sec == old(self).sec,
            old(bud).n() - final(bud).n() <= 68,
    {
        tick(Tracked(bud), 4);
        let ghost q = self.g_out@;
        let class = if self.store {
            proof {
                self.sec.lemma_arena();
            }
            class_of(&self.sec.arena, self.at, self.nlen, Tracked(bud))
        } else {
            NC_OTHER
        };
        proof {
            lemma_name_inv(q);
            theorem_name(q);
        }
        let mut ns = blank_sum(class);
        ns.name_ok = self.na.ok && self.na.n > 0;
        ns.pseudo = self.na.colon;
        let (tgt, tvl) = self.target(class);
        self.va = va_new(Ghost(tgt_val(self.sec@, tgt)));
        self.ns = ns;
        self.tgt = tgt;
        self.tvl = tvl;
        self.ph = Ph::ValLen;
        self.tlen = 0;
        self.huff = false;
        self.rem = 0;
        self.g_raw = Ghost(Seq::empty());
        self.g_name = Ghost(q);
        self.g_hl = Ghost(self.g_cur@.len());
        proof {
            assert(self.tokv() =~= Seq::<u8>::empty());
        }
    }

    /// A value string finished, decoded to `g_out`: the line completes, or fails over the budget (`sec_line`).
    fn val_done_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf_sec(),
            old(self).fail is None,
            old(self).ph is ValStr,
            old(self).wf_line(),
            old(bud).n() >= 25 + c_rec(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() + old(self).bytes() <= old(bud).asked() + final(self).bytes(),
            final(self)@ == sec_line(old(self)@, (old(self).g_name@, old(self).g_out@)),
            final(self).wf(),
            final(self).alen() == old(self).alen(),
            final(self).rlen() <= old(self).rlen() + 1,
            final(self).sec@.take(old(self).rlen() as int) == old(self).sec@,
            forall|j: int| 0 <= j < old(self).rlen() ==> #[trigger] final(self).sec.sum_at(j) == old(self).sec.sum_at(j),
            old(bud).n() - final(bud).n() <= 25 + chunks_cost(old(self).rlen(), final(self).rlen()),
    {
        tick(Tracked(bud), 4);
        let ghost x = (self.g_name@, self.g_out@);
        let ghost v = self.g_out@;
        if !self.store {
            self.set_fail(BoundedError::OverBudget);
            proof {
                assert(self.sec@.take(old(self).rlen() as int) =~= old(self).sec@);
            }
            return;
        }
        proof {
            reveal(va_ok);
            self.sec.lemma_arena();
            self.sec.arena.lemma_wf();
            lemma_value_inv(v);
            lemma_af_inv(v);
            lemma_cl_inv(v);
            theorem_value(v);
            theorem_af(v);
            theorem_cl(v);
            lemma_trailing_le(v);
        }
        let vat = self.at + self.nlen;
        let lits = value_lits(&self.sec.arena, vat, self.vlen, Tracked(bud));
        let tail = line_tail(&self.sec, self.cl_line, self.ns.class, &self.va, self.tgt, self.tvl, Ghost(x));
        let va = &self.va;
        let auth = uri_is_authority(&va.u, Ghost(v));
        let sum = LineSum {
            class: self.ns.class,
            name_ok: self.ns.name_ok,
            pseudo: self.ns.pseudo,
            value_ok: va.n == 0 || (va.first && va.last && va.vok),
            no_at: va.noat,
            af: va.noat && va.d > 0 && va.d + 2 <= va.n && va.pre == 58 && auth,
            trailers: lits.0,
            connect: lits.1,
            http: lits.2,
            https: lits.3,
            cl: va.n > 0 && va.digits && !va.big,
            eq_prev: tail.0,
            tok: va.n > 0 && va.tok,
            auth,
            sch: uri_is_scheme(&va.u, Ghost(v)),
            pch: va.pch,
        };
        let kind: u8 = if self.nstatic {
            1
        } else {
            0
        };
        let rec = LineRec {
            at: self.at as u32,
            nlen: self.nlen as u32,
            vlen: self.vlen as u32,
            sidx: self.sidx,
            kind,
            class: sum.class,
            flags: pack(&sum),
            pch: sum.pch,
        };
        proof {
            assert(self.sec@.push(x).take(self.rlen() as int) =~= self.sec@);
            assert(rec_value(self.sec.arena@, rec) == v);
        }
        self.push_line_b(rec, self.size, tail.1, Ghost(x), Tracked(bud));
        proof {
            assert(self.sec@.take(old(self).rlen() as int) =~= old(self).sec@);
        }
    }
}


/// One raw byte of a Huffman string through the decoder state `d` (decoded `out` so far from raw `raw`).
fn huf_raw_b(d: &mut HufDec, b: u8, Ghost(out): Ghost<Seq<u8>>, Ghost(raw): Ghost<Seq<u8>>, Tracked(bud): Tracked<
    &mut Budget,
>) -> (r: (u8, u8, u8))
    requires
        huf_of(*old(d), out) == huf_run(huf_init(), raw),
        huf_wf(huf_of(*old(d), out)),
        old(bud).n() >= c_huf_byte(),
    ensures
        owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
        final(bud).asked() <= old(bud).asked(),
        r.0 <= 2,
        huf_of(*final(d), out + huf_emitted(r)) == huf_run(huf_init(), raw.push(b)),
        huf_wf(huf_of(*final(d), out + huf_emitted(r))),
        old(bud).n() - final(bud).n() <= c_huf_byte(),
{
    let r = huf_feed_b(d, b, Ghost(out), Tracked(bud));
    proof {
        assert(raw.push(b).drop_last() =~= raw);
        lemma_huf_init_wf();
        lemma_huf_wf(huf_init(), raw.push(b));
    }
    r
}

/// `sec_tok` reads its state's other fields, not its token.
proof fn lemma_tok_frame(s: SecS, s2: SecS, t: Seq<u8>)
    requires
        tok_n(s.ph) != 0,
        s2.ph == s.ph,
        s2.huff == s.huff,
        s2.rem == s.rem,
        s2.raw == s.raw,
        s2.name == s.name,
        s2.hl == s.hl,
        s2.cur == s.cur,
        s2.lines == s.lines,
        s2.left == s.left,
        s2.fail == s.fail,
    ensures
        sec_tok(s2, t) == sec_tok(s, t),
{
}

/// `sec_tok` on a token still incomplete, or too large.
proof fn lemma_tok_pending(s: SecS, t: Seq<u8>)
    requires
        tok_n(s.ph) != 0,
    ensures
        rfc_prefix_int(tok_n(s.ph), t) is Incomplete ==> sec_tok(s, t) == sec_at(s, s.ph, t, s.cur),
        rfc_prefix_int(tok_n(s.ph), t) is TooLarge ==> sec_tok(s, t) == sec_failed(s, qerr()),
{
}

/// `s` with raw byte `b` appended to its current string.
pub open spec fn sec_raw_push(s: SecS, b: u8) -> SecS {
    SecS {
        ph: s.ph,
        tok: s.tok,
        huff: s.huff,
        rem: s.rem,
        raw: s.raw.push(b),
        name: s.name,
        hl: s.hl,
        cur: s.cur,
        lines: s.lines,
        left: s.left,
        fail: s.fail,
    }
}

/// Room for a step at byte `i` of `k` (`step_b`'s loop).
proof fn lemma_room(k: int, i: int, a0: nat, a1: nat, r0: nat, r1: nat, spent: int)
    requires
        0 <= i < k,
        a0 <= a1 <= a0 + 2 * i,
        r0 <= r1 <= r0 + i,
        spent <= (c_step() + 1) * i + arena_cost(a0, a1) + chunks_cost(r0, r1),
    ensures
        spent + 1 + c_step() + arena_cost(a1, a1 + 2) + c_rec() <= c_dec_byte() * k + c_dec_call(),
{
    lemma_arena_cost_add(a0, a1, a1 + 2);
    lemma_arena_cost(a0, a1 + 2);
    lemma_chunks_cost(r0, r1);
    assert(c_dec_byte() * k == 144 * k);
    assert((c_step() + 1) * i == 129 * i);
}

/// A call's whole cost (`step_b`'s end).
proof fn lemma_total(k: int, a0: nat, a1: nat, r0: nat, r1: nat, spent: int)
    requires
        0 <= k,
        a0 <= a1 <= a0 + 2 * k,
        r0 <= r1 <= r0 + k,
        spent <= (c_step() + 1) * k + arena_cost(a0, a1) + chunks_cost(r0, r1),
    ensures
        spent <= c_dec_byte() * k + c_dec_call(),
{
    lemma_arena_cost(a0, a1);
    lemma_chunks_cost(r0, r1);
    assert(c_dec_byte() * k == 144 * k);
    assert((c_step() + 1) * k == 129 * k);
}

//= https://www.rfc-editor.org/rfc/rfc9204#section-4.5
//# An encoded field section consists of a prefix and a possibly empty
//# sequence of representations defined in this section.
//= https://www.rfc-editor.org/rfc/rfc9204#section-2.2.3
//# If the decoder encounters a reference in a field line representation
//# to a dynamic table entry that has already been evicted or that has an
//# absolute index greater than or equal to the declared Required Insert
//# Count (Section 4.5.1), it MUST treat this as a connection error of
//# type QPACK_DECOMPRESSION_FAILED.
//= https://www.rfc-editor.org/rfc/rfc9114#section-4.2.2
//# An HTTP/3 implementation MAY impose a limit on the maximum size of
//# the message header it will accept on an individual HTTP message.
/// The errors `finish` may return for a HEADERS payload `p`: `rfc_decode_field_section_bounded(p, ..)`'s error,
/// QPACK_DECOMPRESSION_FAILED when the field section does not decode (RFC 9204 §4.5, §2.2.3, cited at
/// `rfc_field_line`), OverBudget when a line exceeds the field section's size limit (RFC 9114 §4.2.2, cited at
/// `line_allowed_err`). `finish` states it for every `p` that leaves the machine in its state (`theorem_section`).
pub open spec fn allowed_section_err(p: Seq<u8>, e: BoundedError) -> bool {
    rfc_decode_field_section_bounded(p, MAX_FIELD_SECTION_SIZE) == Err::<Fields, BoundedError>(e)
}

/// `allowed_section_err` is not vacuous: an empty payload (no prefix) is refused as a decompression failure only,
/// and an empty field section (a zero prefix, no lines) is never refused.
proof fn lemma_allowed_section_err_rejects()
    ensures
        allowed_section_err(Seq::empty(), qerr()),
        !allowed_section_err(Seq::empty(), BoundedError::OverBudget),
        !allowed_section_err(seq![0u8, 0u8], qerr()),
        !allowed_section_err(seq![0u8, 0u8], BoundedError::OverBudget),
{
    assert(rfc_prefix_int(8, Seq::<u8>::empty()) == PrefixIntSpec::Incomplete);
    lemma_empty_section();
}

/// A zero Required Insert Count, a zero Base and no lines decode to the empty field list (RFC 9204 §4.5.1).
proof fn lemma_empty_section()
    ensures
        rfc_decode_field_section_bounded(seq![0u8, 0u8], MAX_FIELD_SECTION_SIZE) == Ok::<Fields, BoundedError>(
            Seq::empty(),
        ),
{
    vstd::arithmetic::power2::lemma2_to64();
    let b = seq![0u8, 0u8];
    let rest = b.skip(1);
    assert(rest =~= seq![0u8]);
    assert(rfc_prefix_int(8, b) == PrefixIntSpec::Value { value: 0, consumed: 1 });
    assert(rfc_prefix_int(7, rest) == PrefixIntSpec::Value { value: 0, consumed: 1 });
    assert(0u8 & 0x80u8 == 0u8) by (bit_vector);
    assert(rfc_section_start(b) == Some(2nat));
    assert(b.skip(2) =~= Seq::<u8>::empty());
}

/// `f`'s lines are `o`'s and at most one more, the earlier lines' summaries kept.
spec fn kept(o: SectionDec, f: SectionDec) -> bool {
    &&& o.rlen() <= f.rlen() <= o.rlen() + 1
    &&& f.sec@.take(o.rlen() as int) == o.sec@
    &&& forall|j: int| 0 <= j < o.rlen() ==> #[trigger] f.sec.sum_at(j) == o.sec.sum_at(j)
}

impl SectionDec {
    /// The current string finished (`sec_str_end` with its raw bytes): a name, or a value completing the line.
    fn str_end_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf_sec(),
            old(self).fail is None,
            old(self).ph is NameStr || old(self).ph is ValStr,
            old(self).wf_line(),
            old(self).wf_raw(),
            old(bud).n() >= 70 + c_rec(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() + old(self).bytes() <= old(bud).asked() + final(self).bytes(),
            final(self)@ == sec_str_end(old(self)@, old(self).g_raw@),
            final(self).wf(),
            final(self).alen() == old(self).alen(),
            kept(*old(self), *final(self)),
            old(bud).n() - final(bud).n() <= 70 + chunks_cost(old(self).rlen(), final(self).rlen()),
    {
        tick(Tracked(bud), 2);
        let ghost raw = self.g_raw@;
        if self.huff && !huf_is_done(&self.hd) {
            proof {
                theorem_huf(raw);
                assert(huf_of(self.hd, self.g_out@) == huf_run(huf_init(), raw));
            }
            self.set_fail(BoundedError::Qpack(QPACK_DECOMPRESSION_FAILED));
            proof {
                assert(self.sec@.take(old(self).rlen() as int) =~= old(self).sec@);
            }
            return;
        }
        proof {
            if self.huff {
                assert(huf_of(self.hd, self.g_out@) == huf_run(huf_init(), raw));
                theorem_huf(raw);
                let x = choose|x: Seq<u8>| rfc_huffman_decodes(raw, x);
                lemma_huffman_unique(raw, x, self.g_out@);
            }
            assert(str_value(self.huff, raw) == Some(self.g_out@));
        }
        if self.ph.is_val_str() {
            self.val_done_b(Tracked(bud));
        } else {
            self.name_done_b(Tracked(bud));
            proof {
                assert(self.sec@.take(old(self).rlen() as int) =~= old(self).sec@);
            }
        }
    }

    /// A string of `len` bytes starts after its length token `tokv()`, whose first byte is `t0` (`sec_str_start`).
    #[verifier::spinoff_prover]
    fn str_start_b(&mut self, val: bool, t0: u8, len: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf_sec(),
            old(self).fail is None,
            if val {
                old(self).ph is ValLen
            } else {
                old(self).ph is NameLen
            },
            old(self).wf_line(),
            old(self).tokv().len() >= 1,
            t0 == old(self).tokv()[0],
            old(bud).n() >= 72 + c_rec(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() + old(self).bytes() <= old(bud).asked() + final(self).bytes(),
            final(self)@ == sec_str_start(old(self)@, val, old(self).tokv(), len as nat),
            final(self).wf(),
            final(self).alen() == old(self).alen(),
            kept(*old(self), *final(self)),
            old(bud).n() - final(bud).n() <= 72 + chunks_cost(old(self).rlen(), final(self).rlen()),
    {
        tick(Tracked(bud), 2);
        let huff = if val {
            (t0 >> 7u8) & 1u8 == 1u8
        } else {
            (t0 >> 3u8) & 1u8 == 1u8
        };
        self.huff = huff;
        self.ph = if val {
            Ph::ValStr
        } else {
            Ph::NameStr
        };
        self.tlen = 0;
        self.rem = len;
        self.hd = huf_new();
        self.g_raw = Ghost(Seq::empty());
        self.g_out = Ghost(Seq::empty());
        if !val {
            self.na = na_new();
            if 32 <= self.left {
                self.size = 32;
                self.store = true;
            } else {
                self.store = false;
            }
        }
        proof {
            lemma_huf_init_wf();
            assert(self.tokv() =~= Seq::<u8>::empty());
            if self.store {
                assert(self.sec.arena@.subrange(self.at + self.nlen, self.at + self.nlen) =~= Seq::<u8>::empty());
                assert(self.sec.arena@.subrange(self.at as int, self.at as int) =~= Seq::<u8>::empty());
            }
            assert(self.sec@.take(old(self).rlen() as int) =~= old(self).sec@);
        }
        if len == 0 {
            self.str_end_b(Tracked(bud));
        }
    }

    /// The current prefix integer complete with value `value` (`sec_tok`'s `Value` branch).
    #[verifier::spinoff_prover]
    fn tok_done_b(&mut self, value: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf_sec(),
            old(self).fail is None,
            tok_n(old(self).ph) != 0,
            old(self).wf_line(),
            old(self).tokv().len() >= 1,
            old(self).tlen <= 12,
            rfc_prefix_int(tok_n(old(self).ph), old(self).tokv()) matches PrefixIntSpec::Value { value: v, .. } && v
                == value,
            old(bud).n() >= 72 + c_rec(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() + old(self).bytes() <= old(bud).asked() + final(self).bytes(),
            final(self)@ == sec_tok(old(self)@, old(self).tokv()),
            final(self).wf(),
            final(self).alen() == old(self).alen(),
            kept(*old(self), *final(self)),
            old(bud).n() - final(bud).n() <= 72 + chunks_cost(old(self).rlen(), final(self).rlen()),
    {
        proof {
            assert(self.sec@.take(old(self).rlen() as int) =~= old(self).sec@);
            assert(self.tok@[0] == self.tokv()[0]);
        }
        match self.ph {
            Ph::Ric => {
                if value == 0 {
                    self.ph = Ph::Base;
                    self.tlen = 0;
                    self.huff = false;
                    self.rem = 0;
                    self.g_raw = Ghost(Seq::empty());
                    proof {
                        assert(self.tokv() =~= Seq::<u8>::empty());
                    }
                } else {
                    self.set_fail(BoundedError::Qpack(QPACK_DECOMPRESSION_FAILED));
                }
            },
            Ph::Base => {
                if self.tok[0] & 0x80u8 != 0 {
                    self.set_fail(BoundedError::Qpack(QPACK_DECOMPRESSION_FAILED));
                } else {
                    self.ph = Ph::Line;
                    self.tlen = 0;
                    self.huff = false;
                    self.rem = 0;
                    self.g_raw = Ghost(Seq::empty());
                    self.g_cur = Ghost(Seq::empty());
                    proof {
                        assert(self.tokv() =~= Seq::<u8>::empty());
                    }
                }
            },
            Ph::Idx => {
                match static_entry(value) {
                    Some(_) => self.idx_done_b(value as u8, Tracked(bud)),
                    None => self.set_fail(BoundedError::Qpack(QPACK_DECOMPRESSION_FAILED)),
                }
            },
            Ph::NameRef => {
                match static_entry(value) {
                    Some(_) => self.nameref_done_b(value as u8, Tracked(bud)),
                    None => self.set_fail(BoundedError::Qpack(QPACK_DECOMPRESSION_FAILED)),
                }
            },
            Ph::NameLen => {
                let t0 = self.tok[0];
                self.str_start_b(false, t0, value, Tracked(bud));
            },
            Ph::ValLen => {
                let t0 = self.tok[0];
                self.str_start_b(true, t0, value, Tracked(bud));
            },
            _ => {
                proof {
                    assert(false);
                }
            },
        }
        proof {
            assert(self.sec@.take(old(self).rlen() as int) =~= old(self).sec@);
        }
    }

    /// A byte of the current prefix integer (`sec_tok` with the token so far and `b`).
    #[verifier::spinoff_prover]
    fn tok_byte_b(&mut self, b: u8, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf_sec(),
            old(self).fail is None,
            tok_n(old(self).ph) != 0,
            old(self).wf_line(),
            old(self).wf_tok(),
            old(bud).n() >= 85 + c_rec(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() + old(self).bytes() <= old(bud).asked() + final(self).bytes(),
            final(self)@ == sec_tok(old(self)@, old(self).tokv().push(b)),
            final(self).wf(),
            final(self).alen() == old(self).alen(),
            kept(*old(self), *final(self)),
            old(bud).n() - final(bud).n() <= 85 + chunks_cost(old(self).rlen(), final(self).rlen()),
    {
        hide(sec_tok);
        hide(rfc_prefix_int);
        tick(Tracked(bud), 2);
        let ghost s0 = self@;
        let ghost t = self.tokv().push(b);
        proof {
            lemma_tok_pending(s0, t);
        }
        self.tok[self.tlen] = b;
        self.tlen = self.tlen + 1;
        proof {
            assert(self.tokv() =~= t);
            assert(self.sec@.take(old(self).rlen() as int) =~= old(self).sec@);
        }
        let n = tok_width(&self.ph);
        let r = parse_prefix_int_w_b(n, vstd::slice::slice_subrange(self.tok.as_slice(), 0, self.tlen), Tracked(bud));
        proof {
            assert(self.tok@.subrange(0, self.tlen as int) =~= t);
        }
        match r {
            PrefixInt::Incomplete => {
                proof {
                    lemma_prefix_int_incomplete_len(n, t);
                }
                self.huff = false;
                self.rem = 0;
                self.g_raw = Ghost(Seq::empty());
            },
            PrefixInt::TooLarge => {
                self.set_fail(BoundedError::Qpack(QPACK_DECOMPRESSION_FAILED));
            },
            PrefixInt::Value { value, .. } => {
                proof {
                    lemma_tok_frame(s0, self@, t);
                }
                self.tok_done_b(value, Tracked(bud));
            },
        }
        proof {
            assert(self.sec@.take(old(self).rlen() as int) =~= old(self).sec@);
        }
    }

    /// A line's first byte: its representation (`sec_line_start`).
    fn line_start_b(&mut self, b: u8, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf_sec(),
            old(self).fail is None,
            old(self).ph is Line,
            old(self).wf_line(),
            old(bud).n() >= 87 + c_rec(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() + old(self).bytes() <= old(bud).asked() + final(self).bytes(),
            final(self)@ == sec_line_start(old(self)@, b),
            final(self).wf(),
            final(self).alen() == old(self).alen(),
            kept(*old(self), *final(self)),
            old(bud).n() - final(bud).n() <= 87 + chunks_cost(old(self).rlen(), final(self).rlen()),
    {
        tick(Tracked(bud), 2);
        proof {
            assert(self.sec@.take(old(self).rlen() as int) =~= old(self).sec@);
        }
        if b & 0x80u8 != 0 {
            if b & 0x40u8 == 0 {
                self.set_fail(BoundedError::Qpack(QPACK_DECOMPRESSION_FAILED));
                return;
            }
            self.ph = Ph::Idx;
        } else if b & 0x40u8 != 0 {
            if b & 0x10u8 == 0 {
                self.set_fail(BoundedError::Qpack(QPACK_DECOMPRESSION_FAILED));
                return;
            }
            self.ph = Ph::NameRef;
        } else if b & 0x20u8 != 0 {
            self.ph = Ph::NameLen;
        } else {
            self.set_fail(BoundedError::Qpack(QPACK_DECOMPRESSION_FAILED));
            return;
        }
        self.tlen = 0;
        self.huff = false;
        self.rem = 0;
        self.g_raw = Ghost(Seq::empty());
        proof {
            assert(self.tokv() =~= Seq::<u8>::empty());
            assert(Seq::<u8>::empty().push(b) =~= seq![b]);
        }
        self.tok_byte_b(b, Tracked(bud));
    }

    /// The Huffman state `hd` and raw byte `b` recorded: the line's invariants are untouched.
    fn set_hd_raw(&mut self, hd: HufDec, Ghost(b): Ghost<u8>)
        ensures
            final(self)@ == sec_raw_push(old(self)@, b),
            final(self).hd == hd,
            final(self).g_raw@ == old(self).g_raw@.push(b),
            final(self).g_out == old(self).g_out,
            final(self).huff == old(self).huff,
            final(self).tlen == old(self).tlen,
            final(self).ph == old(self).ph,
            final(self).fail == old(self).fail,
            final(self).rem == old(self).rem,
            final(self).sec == old(self).sec,
            old(self).wf_line() ==> final(self).wf_line(),
            old(self).wf_sec() ==> final(self).wf_sec(),
    {
        self.hd = hd;
        self.g_raw = Ghost(self.g_raw@.push(b));
    }

    /// `feed_b` on a Huffman string: the byte's bits through the decoder, up to two decoded bytes taken.
    #[verifier::spinoff_prover]
    fn feed_huf_b(&mut self, b: u8, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf_sec(),
            old(self).wf_line(),
            old(self).wf_raw(),
            old(self).fail is None,
            old(self).huff,
            old(self).ph is NameStr || old(self).ph is ValStr,
            old(bud).n() >= 36 + arena_cost(old(self).alen(), old(self).alen() + 2),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() + old(self).bytes() <= old(bud).asked() + final(self).bytes(),
            final(self)@ == sec_raw_push(old(self)@, b),
            final(self).wf_sec(),
            final(self).wf_line(),
            final(self).wf_raw(),
            final(self).tlen == old(self).tlen,
            final(self).ph == old(self).ph,
            final(self).fail == old(self).fail,
            final(self).rem == old(self).rem,
            final(self).sec@ == old(self).sec@,
            forall|j: int| 0 <= j < old(self).rlen() ==> #[trigger] final(self).sec.sum_at(j) == old(self).sec.sum_at(j),
            old(self).alen() <= final(self).alen() <= old(self).alen() + 2,
            old(bud).n() - final(bud).n() <= 36 + arena_cost(old(self).alen(), final(self).alen()),
    {
        hide(SectionDec::wf_line);
        hide(SectionDec::wf_sec);
        hide(SectionDec::wf_raw);
        hide(huf_run);
        hide(huf_wf);
        hide(arena_cost);
        let ghost raw = self.g_raw@.push(b);
        let ghost a0 = self.alen();
        let ghost out0 = self.g_out@;
        proof {
            lemma_arena_mono(a0, a0 + 1, a0 + 2);
        }
        let mut hd = HufDec { acc: self.hd.acc, len: self.hd.len, ones: self.hd.ones, ok: self.hd.ok };
        proof {
            assert(hd == self.hd);
            assert(huf_of(hd, out0) == huf_run(huf_init(), self.g_raw@) && huf_wf(huf_of(hd, out0))) by {
                reveal(SectionDec::wf_raw);
            }
        }
        let r = huf_raw_b(&mut hd, b, Ghost(out0), Ghost(self.g_raw@), Tracked(bud));
        if r.0 >= 1 {
            self.take_b(r.1, Tracked(bud));
        }
        let ghost a2 = self.alen();
        proof {
            lemma_arena_cost_add(a0, a2, a0 + 2);
            lemma_arena_mono(a2, a2 + 1, a0 + 2);
        }
        if r.0 == 2 {
            self.take_b(r.2, Tracked(bud));
        }
        self.set_hd_raw(hd, Ghost(b));
        proof {
            lemma_arena_cost_add(a0, a2, self.alen());
            assert(self.g_out@ =~= out0 + huf_emitted(r));
            assert(self.wf_raw()) by {
                reveal(SectionDec::wf_raw);
            }
        }
    }

    /// A raw byte `b` of the current string: decoded (Huffman, or as is) and its decoded bytes taken.
    #[verifier::spinoff_prover]
    fn feed_b(&mut self, b: u8, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).fail is None,
            old(self).ph is NameStr || old(self).ph is ValStr,
            old(bud).n() >= 36 + arena_cost(old(self).alen(), old(self).alen() + 2),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() + old(self).bytes() <= old(bud).asked() + final(self).bytes(),
            final(self)@ == sec_raw_push(old(self)@, b),
            final(self).wf_sec(),
            final(self).wf_line(),
            final(self).wf_raw(),
            final(self).wf_tok(),
            final(self).ph == old(self).ph,
            final(self).fail == old(self).fail,
            final(self).rem == old(self).rem,
            final(self).sec@ == old(self).sec@,
            forall|j: int| 0 <= j < old(self).rlen() ==> #[trigger] final(self).sec.sum_at(j) == old(self).sec.sum_at(j),
            old(self).alen() <= final(self).alen() <= old(self).alen() + 2,
            old(bud).n() - final(bud).n() <= 36 + arena_cost(old(self).alen(), final(self).alen()),
    {
        let ghost raw0 = self.g_raw@;
        let ghost raw = raw0.push(b);
        let ghost a0 = self.alen();
        proof {
            assert(raw.drop_last() =~= raw0);
            lemma_arena_mono(a0, a0 + 1, a0 + 2);
        }
        if self.huff {
            self.feed_huf_b(b, Tracked(bud));
        } else {
            self.take_b(b, Tracked(bud));
            self.g_raw = Ghost(raw);
        }
    }

    /// A byte of the current string (`sec_str_byte`): decoded, then the string's end.
    fn str_byte_b(&mut self, b: u8, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).fail is None,
            old(self).ph is NameStr || old(self).ph is ValStr,
            old(bud).n() >= 108 + arena_cost(old(self).alen(), old(self).alen() + 2) + c_rec(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() + old(self).bytes() <= old(bud).asked() + final(self).bytes(),
            final(self)@ == sec_str_byte(old(self)@, b),
            final(self).wf(),
            old(self).alen() <= final(self).alen() <= old(self).alen() + 2,
            kept(*old(self), *final(self)),
            old(bud).n() - final(bud).n() <= 108 + arena_cost(old(self).alen(), final(self).alen()) + chunks_cost(
                old(self).rlen(),
                final(self).rlen(),
            ),
    {
        tick(Tracked(bud), 2);
        let ghost a0 = self.alen();
        self.feed_b(b, Tracked(bud));
        proof {
            assert(self.sec@.take(old(self).rlen() as int) =~= old(self).sec@);
            lemma_arena_cost_add(a0, self.alen(), a0 + 2);
        }
        if self.rem <= 1 {
            self.str_end_b(Tracked(bud));
        } else {
            self.rem = self.rem - 1;
        }
    }

    /// Byte `b` recorded in the current line's bytes (`sec_step`'s `cur`): nothing else moves.
    fn push_cur(&mut self, Ghost(b): Ghost<u8>)
        ensures
            final(self)@ == (SecS { cur: old(self)@.cur.push(b), ..old(self)@ }),
            final(self).sec == old(self).sec,
            final(self).ph == old(self).ph,
            final(self).fail == old(self).fail,
            old(self).wf_line() ==> final(self).wf_line(),
            old(self).wf_sec() ==> final(self).wf_sec(),
            old(self).wf_tok() ==> final(self).wf_tok(),
            old(self).wf_str() ==> final(self).wf_str(),
            old(self).wf() ==> final(self).wf(),
    {
        self.g_cur = Ghost(self.g_cur@.push(b));
    }

    /// One byte of the section (`sec_step`).
    fn byte_b(&mut self, b: u8, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(bud).n() >= c_step() + arena_cost(old(self).alen(), old(self).alen() + 2) + c_rec(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() + old(self).bytes() <= old(bud).asked() + final(self).bytes(),
            final(self)@ == sec_step(old(self)@, b),
            final(self).wf(),
            old(self).alen() <= final(self).alen() <= old(self).alen() + 2,
            kept(*old(self), *final(self)),
            old(bud).n() - final(bud).n() <= c_step() + arena_cost(old(self).alen(), final(self).alen())
                + chunks_cost(old(self).rlen(), final(self).rlen()),
    {
        hide(sec_line_start);
        hide(sec_str_byte);
        hide(sec_tok);
        hide(SectionDec::wf_line);
        hide(SectionDec::wf_sec);
        hide(SectionDec::wf_tok);
        hide(SectionDec::wf_str);
        hide(arena_cost);
        tick(Tracked(bud), 2);
        proof {
            assert(self.sec@.take(old(self).rlen() as int) =~= old(self).sec@);
        }
        if self.fail.is_some() {
            return;
        }
        self.push_cur(Ghost(b));
        match self.ph {
            Ph::Line => self.line_start_b(b, Tracked(bud)),
            Ph::NameStr => self.str_byte_b(b, Tracked(bud)),
            Ph::ValStr => self.str_byte_b(b, Tracked(bud)),
            _ => self.tok_byte_b(b, Tracked(bud)),
        }
    }
}


impl SectionDec {
    /// Feeds `chunk`, the next bytes of the HEADERS payload: the machine moves as `sec_run`, and the completed lines
    /// before the call keep their summaries.
    #[verifier::spinoff_prover]
    pub fn step_b(&mut self, chunk: &[u8], Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(b).n() >= c_dec_byte() * chunk@.len() + c_dec_call(),
        ensures
            owed(*final(b), ask_z()) <= owed(*old(b), ask_z()),
            sized() ==> final(b).asked() + old(self).bytes() <= old(b).asked() + final(self).bytes(),
            final(self).wf(),
            final(self)@ == sec_run(old(self)@, chunk@),
            old(self)@.lines.len() <= final(self)@.lines.len() <= old(self)@.lines.len() + chunk@.len(),
            final(self)@.lines.take(old(self)@.lines.len() as int) == old(self)@.lines,
            forall|i: int| 0 <= i < old(self)@.lines.len() ==> #[trigger] final(self).sum_at(i) == old(self).sum_at(i),
            old(b).n() - final(b).n() <= c_dec_byte() * chunk@.len() + c_dec_call(),
    {
        hide(SectionDec::wf);
        hide(sec_step);
        let ghost s0 = self@;
        let ghost a0 = self.alen();
        let ghost r0 = self.rlen();
        let ghost b0 = b.n();
        let ghost k = chunk@.len();
        let mut i: usize = 0;
        proof {
            assert(chunk@.take(0) =~= Seq::<u8>::empty());
            assert(self.sec@.take(r0 as int) =~= self.sec@);
        }
        while i < chunk.len()
            invariant
                owed(*b, ask_z()) <= owed(*old(b), ask_z()),
                sized() ==> b.asked() + old(self).bytes() <= old(b).asked() + self.bytes(),
                i <= chunk@.len(),
                k == chunk@.len(),
                self.wf(),
                self@ == sec_run(s0, chunk@.take(i as int)),
                s0.lines == old(self).sec@,
                a0 <= self.alen() <= a0 + 2 * i,
                r0 == old(self).rlen(),
                r0 <= self.rlen() <= r0 + i,
                self.sec@.take(r0 as int) == old(self).sec@,
                forall|j: int| 0 <= j < r0 ==> #[trigger] self.sec.sum_at(j) == old(self).sec.sum_at(j),
                b0 == old(b).n(),
                b0 >= c_dec_byte() * k + c_dec_call(),
                b0 - b.n() <= (c_step() + 1) * i + arena_cost(a0, self.alen()) + chunks_cost(r0, self.rlen()),
            decreases chunk@.len() - i,
        {
            let ghost a1 = self.alen();
            let ghost r1 = self.rlen();
            let ghost f1 = self.sec@;
            proof {
                lemma_room(k as int, i as int, a0, a1, r0, r1, b0 - b.n());
            }
            tick(Tracked(b), 1);
            self.byte_b(chunk[i], Tracked(b));
            proof {
                lemma_arena_cost_add(a0, a1, self.alen());
                lemma_chunks_cost_add(r0, r1, self.rlen());
                assert((c_step() + 1) * (i + 1) == (c_step() + 1) * i + (c_step() + 1)) by (nonlinear_arith);
                assert(chunk@.take(i + 1).drop_last() =~= chunk@.take(i as int));
                assert(chunk@.take(i + 1).last() == chunk@[i as int]);
                assert(self.sec@.take(r0 as int) =~= f1.take(r0 as int)) by {
                    assert(self.sec@.take(r1 as int) == f1);
                    assert forall|j: int| 0 <= j < r0 implies self.sec@[j] == f1[j] by {
                        assert(self.sec@.take(r1 as int)[j] == self.sec@[j]);
                    }
                }
            }
            i = i + 1;
        }
        proof {
            assert(chunk@.take(k as int) =~= chunk@);
            lemma_total(k as int, a0, self.alen(), r0, self.rlen(), b0 - b.n());
        }
    }

    /// The section at the payload's end (`sec_result`), O(1): a move, or a drop on an error.
    pub fn finish(self, Tracked(b): Tracked<&mut Budget>) -> (r: Result<Section, BoundedError>)
        requires
            self.wf(),
            old(b).n() >= c_section_drop(),
        ensures
            owed(*final(b), ask_z()) <= owed(*old(b), ask_z()),
            final(b).asked() <= old(b).asked(),
            match sec_result(self@) {
                Ok(f) => r matches Ok(s) && s.wf() && s@ == f && forall|i: int|
                    0 <= i < f.len() ==> #[trigger] s.sum_at(i) == self.sum_at(i),
                Err(e) => r == Err::<Section, BoundedError>(e),
            },
            r matches Err(e) ==> forall|p: Seq<u8>|
                self@ == #[trigger] sec_run(sec_init(), p) ==> allowed_section_err(p, e),
            // The size limit only refuses: a section returned, and a QPACK error, are the unlimited decoder's
            // (`lemma_bounded_refines`).
            r matches Ok(s) ==> forall|p: Seq<u8>|
                self@ == #[trigger] sec_run(sec_init(), p) ==> rfc_decode_field_section(p) == Ok::<Fields, u64>(s@),
            r matches Err(BoundedError::Qpack(c)) ==> forall|p: Seq<u8>|
                self@ == #[trigger] sec_run(sec_init(), p) ==> rfc_decode_field_section(p) == Err::<Fields, u64>(c),
            old(b).n() - final(b).n() <= c_section_drop(),
    {
        proof {
            assert forall|p: Seq<u8>| self@ == #[trigger] sec_run(sec_init(), p) implies sec_result(self@)
                == rfc_decode_field_section_bounded(p, MAX_FIELD_SECTION_SIZE) && (sec_result(self@) matches Ok(f)
                ==> rfc_decode_field_section(p) == Ok::<Fields, u64>(f)) && (sec_result(self@) matches Err(
                BoundedError::Qpack(c),
            ) ==> rfc_decode_field_section(p) == Err::<Fields, u64>(c)) by {
                theorem_section(p);
                lemma_bounded_refines(p, MAX_FIELD_SECTION_SIZE);
            }
        }
        let ph = self.ph;
        let sec = self.sec;
        match self.fail {
            Some(e) => {
                sec.discard(Tracked(b));
                Err(e)
            },
            None => match ph {
                Ph::Line => Ok(sec),
                _ => {
                    sec.discard(Tracked(b));
                    Err(BoundedError::Qpack(QPACK_DECOMPRESSION_FAILED))
                },
            },
        }
    }

    /// Drops the decoder (a reset, or a FIN inside the payload): `c_section_drop()`.
    pub fn discard(self, Tracked(b): Tracked<&mut Budget>)
        requires
            old(b).n() >= c_section_drop(),
        ensures
            owed(*final(b), ask_z()) <= owed(*old(b), ask_z()),
            final(b).asked() <= old(b).asked(),
            old(b).n() - final(b).n() == c_section_drop(),
    {
        self.sec.discard(Tracked(b));
    }
}

} // verus!

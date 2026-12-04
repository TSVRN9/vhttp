//! `SectionDec`: the exec half of the section byte machine (9b5 P9, F-H3 H3-1). `step_b` feeds a chunk of a HEADERS
//! payload; its view moves exactly as `sec_run` (section.rs), so by `theorem_section` (section_thm.rs) `finish`
//! returns `rfc_decode_field_section_bounded`'s result. Decoded bytes go into the `Section`'s arena as they are
//! produced, while the line's decoded size fits what the budget has left (past that the line can only fail, so it is
//! decoded without being stored); each completed line becomes one `LineRec` with its summary, computed by per-byte
//! automata (req_machine.rs's, mirrored here) and, for static entries, by `static_sum`'s table. A call costs
//! `c_dec_byte()` per byte plus `c_dec_call()`: one chunk opened per store and the outer lists (ruling R-H31-3).
use super::field_section::*;
use super::huffman::*;
use super::int::*;
use super::section::*;
#[allow(unused_imports)]
use super::section_thm::*;
use super::static_sum::static_sum;
use super::static_table::*;
#[allow(unused_imports)]
use crate::codes::QPACK_DECOMPRESSION_FAILED;
#[allow(unused_imports)]
use crate::limits::MAX_FIELD_SECTION_SIZE;
use crate::message::*;
#[allow(unused_imports)]
use crate::req_machine::*;
use byteq::arena::*;
use byteq::budget::{tick, Budget};
use byteq::chunks::*;
#[allow(unused_imports)]
use vstd::arithmetic::power2::*;
use vstd::prelude::*;

verus! {

type Fields = Seq<(Seq<u8>, Seq<u8>)>;

// =============================================================================
// Costs
// =============================================================================

/// One byte's fixed work, every path (the decode step, a Huffman byte, two decoded bytes' automata, a string's end, a
/// name's class or a line's summary and record), arena and record pushes aside.
pub open spec fn c_step() -> nat {
    0xA0
}

/// Per byte of a call: the step, its share of chunk openings (`lemma_arena_cost`, `lemma_chunks_cost`: 5 per push, at
/// most 2 arena pushes and 1 record per byte), and the loop.
pub open spec fn c_dec_byte() -> nat {
    0xA0 + 10 + 5 + 1
}

/// Per call: one arena chunk and its outer list, one record chunk and its outer list.
pub open spec fn c_dec_call() -> nat {
    c_arena_call() + (CHUNK + 1 + MAX_CHUNKS) as nat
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

proof fn lemma_chunks_mono(r0: nat, r1: nat, r2: nat)
    requires
        r0 <= r1 <= r2,
    ensures
        chunks_cost(r0, r1) <= chunks_cost(r0, r2),
{
    lemma_chunks_cost_add(r0, r1, r2);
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

/// A value's automata: `ValueS`, `AfS`, `ClS` (its accumulator saturating at 2^64: `big`), and the comparison with
/// the class target's value (`eq`: still a prefix of it).
pub struct ValAuto {
    pub n: u32,
    pub vok: bool,
    pub first: bool,
    pub last: bool,
    pub d: u32,
    pub pre: u8,
    pub noat: bool,
    pub digits: bool,
    pub acc: u64,
    pub big: bool,
    pub eq: bool,
}

pub open spec fn va_ok(a: ValAuto, q: Seq<u8>, t: Option<Seq<u8>>) -> bool {
    &&& value_run(value_init(), q) == ValueS { n: a.n as nat, ok: a.vok, first: a.first, last: a.last }
    &&& af_run(af_init(), q) == AfS { n: a.n as nat, d: a.d as nat, pre: a.pre, noat: a.noat }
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
        d: 0,
        pre: 0,
        noat: true,
        digits: true,
        acc: 0,
        big: false,
        eq: true,
    };
    proof {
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

/// The next byte `c`; `tb` is the target's byte at this position, if it has one.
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
    let ghost q2 = q.push(c);
    proof {
        assert(q2.drop_last() =~= q);
        assert(q2.last() == c);
    }
    proof {
        lemma_value_inv(q);
        lemma_af_inv(q);
        lemma_trailing_le(q);
    }
    let v = vchar(c);
    if a.n == 0 {
        a.first = v;
    }
    a.vok = a.vok && (v || c == 32 || c == 9);
    a.last = v;
    let dig = 48 <= c && c <= 57;
    if dig {
        a.d = a.d + 1;
    } else {
        a.d = 0;
        a.pre = c;
    }
    a.noat = a.noat && c != 64;
    a.digits = a.digits && dig;
    let dv: u64 = if dig {
        (c - 48) as u64
    } else {
        0
    };
    if !a.big {
        if a.acc <= (0xFFFF_FFFF_FFFF_FFFFu64 - dv) / 10 {
            proof {
                assert(a.acc * 10 + dv <= 0xFFFF_FFFF_FFFF_FFFFu64) by (nonlinear_arith)
                    requires
                        a.acc <= (0xFFFF_FFFF_FFFF_FFFFu64 - dv) / 10,
                        dv <= 9,
                ;
            }
            a.acc = a.acc * 10 + dv;
        } else {
            proof {
                assert(a.acc * 10 + dv >= 0x1_0000_0000_0000_0000) by (nonlinear_arith)
                    requires
                        a.acc > (0xFFFF_FFFF_FFFF_FFFFu64 - dv) / 10,
                        dv <= 9,
                ;
            }
            a.big = true;
        }
    } else {
        proof {
            assert(cl_cap() * 10 + dv >= cl_cap()) by (nonlinear_arith)
                requires
                    dv >= 0,
            ;
        }
    }
    let m = match tb {
        Some(x) => x == c,
        None => false,
    };
    let ghost e0 = a.eq;
    proof {
        match t {
            Some(w) => {
                lemma_prefix_push(q, c, w);
                assert(e0 == (q.len() <= w.len() && q == w.take(q.len() as int)));
                if q.len() < w.len() {
                    assert(tb == Some(w[q.len() as int]));
                    assert(m == (w[q.len() as int] == c));
                } else {
                    assert(tb is None);
                    assert(!m);
                }
                assert((e0 && m) == (q2.len() <= w.len() && q2 == w.take(q2.len() as int)));
            },
            None => {},
        }
    }
    a.eq = a.eq && m;
    assert(a.eq == (e0 && m));
    a.n = a.n + 1;
    proof {
        assert(value_run(value_init(), q2) == ValueS { n: a.n as nat, ok: a.vok, first: a.first, last: a.last });
        assert(af_run(af_init(), q2) == AfS { n: a.n as nat, d: a.d as nat, pre: a.pre, noat: a.noat });
        assert(cl_run(cl_init(), q2).digits == a.digits);
        assert(cl_run(cl_init(), q2).n == a.n as nat);
        assert(cl_run(cl_init(), q2).acc == if a.big {
            cl_cap() as nat
        } else {
            a.acc as nat
        });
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

/// The summary's flag bits, packed (`flags_sum`).
fn pack(s: &LineSum) -> (r: u16)
    ensures
        flags_sum(s.class, r) == *s,
{
    let x0: u16 = if s.name_ok { 0x1 } else { 0 };
    let x1: u16 = if s.pseudo { 0x2 } else { 0 };
    let x2: u16 = if s.value_ok { 0x4 } else { 0 };
    let x3: u16 = if s.no_at { 0x8 } else { 0 };
    let x4: u16 = if s.af { 0x10 } else { 0 };
    let x5: u16 = if s.trailers { 0x20 } else { 0 };
    let x6: u16 = if s.connect { 0x40 } else { 0 };
    let x7: u16 = if s.http { 0x80 } else { 0 };
    let x8: u16 = if s.https { 0x100 } else { 0 };
    let x9: u16 = if s.cl { 0x200 } else { 0 };
    let x10: u16 = if s.eq_prev { 0x400 } else { 0 };
    let f = x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10;
    proof {
        assert(f & 0x1 == x0 && f & 0x2 == x1 && f & 0x4 == x2 && f & 0x8 == x3 && f & 0x10 == x4 && f & 0x20 == x5
            && f & 0x40 == x6 && f & 0x80 == x7 && f & 0x100 == x8 && f & 0x200 == x9 && f & 0x400 == x10)
            by (bit_vector)
            requires
                x0 == 0 || x0 == 0x1,
                x1 == 0 || x1 == 0x2,
                x2 == 0 || x2 == 0x4,
                x3 == 0 || x3 == 0x8,
                x4 == 0 || x4 == 0x10,
                x5 == 0 || x5 == 0x20,
                x6 == 0 || x6 == 0x40,
                x7 == 0 || x7 == 0x80,
                x8 == 0 || x8 == 0x100,
                x9 == 0 || x9 == 0x200,
                x10 == 0 || x10 == 0x400,
                f == x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7 | x8 | x9 | x10,
        ;
    }
    f
}

} // verus!

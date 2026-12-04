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
use super::static_sum::*;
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
        &&& self.at + self.left <= MAX_FIELD_SECTION_SIZE
        &&& 32 * self.rlen() + self.left <= MAX_FIELD_SECTION_SIZE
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
            left: 65536,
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
        lemma_class_lits(x.0);
        lemma_lit_lens();
        lemma_find_name_push(f, x, lit_content_length());
        lemma_find_name(f, lit_content_length());
    }
    let eq = match tgt {
        Some(k) => va.eq && va.n as usize == tvl,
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
            line_sum_ok(old(self).sec@.push(x), old(self).rlen() as int, flags_sum(rec.class, rec.flags)),
            cl == rfc_content_length(old(self).sec@.push(x)),
            fls == field_line_size(x),
            fls <= old(self).left,
            old(self).alen() <= old(self).at + x.0.len() + x.1.len(),
            old(bud).n() >= 2 + c_rec(),
        ensures
            final(self)@ == sec_line(old(self)@, x),
            final(self).wf(),
            final(self).sec@ == old(self).sec@.push(x),
            final(self).alen() == old(self).alen(),
            forall|i: int| 0 <= i < old(self).rlen() ==> #[trigger] final(self).sec.sum_at(i) == old(self).sec.sum_at(i),
            old(bud).n() - final(bud).n() <= 2 + chunks_cost(old(self).rlen(), old(self).rlen() + 1),
    {
        tick(Tracked(bud), 2);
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
                flags_sum(r.0.class, r.0.flags),
            ),
            r.1 == rfc_content_length(self.sec@.push(spec_static_entry(i as nat)->Some_0)),
    {
        let (_n, v) = static_entry(i as u64).unwrap();
        let ghost x = spec_static_entry(i as nat)->Some_0;
        let ss = static_sum(i);
        let (tgt, tvl) = self.target(ss.class);
        let ghost t = tgt_val(self.sec@, tgt);
        let mut va = va_new(Ghost(t));
        if ss.class == NC_CONTENT_LENGTH || ss.class == NC_HOST {
            proof {
                lemma_static_target_short(i as nat);
            }
            if v.len() == 1 {
                let tb = match tgt {
                    Some(k) => if 0 < tvl {
                        Some(self.sec.value_byte(k, 0))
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
        }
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
        };
        proof {
            assert(self.sec@.push(x).take(self.rlen() as int) =~= self.sec@);
        }
        (LineRec { at: 0, nlen: 0, vlen: 0, sidx: i, kind: 2, class: sum.class, flags: pack(&sum) }, tail.1)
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
            final(self)@ == sec_line(old(self)@, spec_static_entry(i as nat)->Some_0),
            final(self).wf(),
            final(self).alen() == old(self).alen(),
            final(self).rlen() <= old(self).rlen() + 1,
            final(self).sec@.take(old(self).rlen() as int) == old(self).sec@,
            forall|j: int| 0 <= j < old(self).rlen() ==> #[trigger] final(self).sec.sum_at(j) == old(self).sec.sum_at(j),
            old(bud).n() - final(bud).n() <= 6 + chunks_cost(old(self).rlen(), final(self).rlen()),
    {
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
        let sum = LineSum {
            class: self.ns.class,
            name_ok: self.ns.name_ok,
            pseudo: self.ns.pseudo,
            value_ok: va.n == 0 || (va.first && va.last && va.vok),
            no_at: va.noat,
            af: va.noat && va.d > 0 && va.d + 2 <= va.n && va.pre == 58,
            trailers: lits.0,
            connect: lits.1,
            http: lits.2,
            https: lits.3,
            cl: va.n > 0 && va.digits && !va.big,
            eq_prev: tail.0,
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

} // verus!

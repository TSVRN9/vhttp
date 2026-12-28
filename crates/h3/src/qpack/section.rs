//! A QPACK field section decoded as its bytes arrive (9b5 P9, F-H3 H3-1; rulings R1, R4).
//!
//! The spec half: `sec_step`, a byte machine over the HEADERS payload whose fold `sec_run` is proved equal to
//! `rfc_decode_field_section_bounded(p, MAX_FIELD_SECTION_SIZE)` at the unit's end (9b5 D3). An error is a flag set
//! when the spec decides it, and later bytes are skipped (D1); a line is charged `field_line_size` when it completes,
//! in `rfc_field_lines_bounded`'s order.
//!
//! The finished section, `Section`: one chunked byte arena (`byteq::arena`) holding every literal and
//! Huffman-decoded byte, and one record per line (`LineRec`, in `byteq::chunks`) naming its strings (static-table
//! names and values by index, never copied) and its summary, the per-line predicates request validation needs
//! (`line_sum_ok`), so validation is O(1) per line. Its memory is a constant (`section_bytes_max`), its allocations a
//! constant, and so is its drop (`Section::discard`).
// Spec-only uses, erased by a plain `cargo build`.
#[cfg(verus_keep_ghost)]
use crate::ask::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::mem_ask::{lemma_sized, sized};
#[allow(unused_imports)]
use super::field_section::*;
#[allow(unused_imports)]
use super::huffman::*;
#[allow(unused_imports)]
use super::int::*;
use super::static_table::*;
#[allow(unused_imports)]
use crate::codes::QPACK_DECOMPRESSION_FAILED;
#[allow(unused_imports)]
use crate::limits::MAX_FIELD_SECTION_SIZE;
#[allow(unused_imports)]
use crate::message::*;
#[allow(unused_imports)]
use crate::uri::*;
use byteq::arena::*;
use byteq::budget::{tick, Budget};
use byteq::chunks::*;
use vstd::prelude::*;

verus! {

type Fields = Seq<(Seq<u8>, Seq<u8>)>;

// =============================================================================
// The byte machine (spec)
// =============================================================================

/// Where the machine is in the section: the two prefix integers, then per line its representation byte, a prefix
/// integer (static index or string length) and up to two strings.
#[derive(Clone, Copy)]
pub enum Ph {
    /// Required Insert Count (8-bit prefix).
    Ric,
    /// Sign bit and Delta Base (7-bit prefix).
    Base,
    /// At a line's first byte.
    Line,
    /// Indexed Field Line, static (6-bit prefix index).
    Idx,
    /// Literal Field Line with static Name Reference (4-bit prefix index).
    NameRef,
    /// Literal Field Line with Literal Name: the name's length (3-bit prefix, H at bit 3).
    NameLen,
    /// The name's bytes.
    NameStr,
    /// The value's length (7-bit prefix, H at bit 7).
    ValLen,
    /// The value's bytes.
    ValStr,
}

/// The machine's state after some bytes of the section: the phase, the prefix integer's bytes so far (`tok`), the
/// current string's Huffman flag, bytes still to come and bytes so far (`raw`), the current line's name once known,
/// the length of the current line's name part (`hl`: its bytes up to the value's length, once known), the current
/// line's bytes so far (`cur`), the lines completed, the decoded size still allowed (`left`), and the
/// section's error once decided (`fail`: every later byte is skipped).
pub struct SecS {
    pub ph: Ph,
    pub tok: Seq<u8>,
    pub huff: bool,
    pub rem: nat,
    pub raw: Seq<u8>,
    pub name: Seq<u8>,
    pub hl: nat,
    pub cur: Seq<u8>,
    pub lines: Fields,
    pub left: u64,
    pub fail: Option<BoundedError>,
}

pub open spec fn qerr() -> BoundedError {
    BoundedError::Qpack(QPACK_DECOMPRESSION_FAILED)
}

pub open spec fn sec_init() -> SecS {
    SecS {
        ph: Ph::Ric,
        tok: Seq::empty(),
        huff: false,
        rem: 0,
        raw: Seq::empty(),
        name: Seq::empty(),
        hl: 0,
        cur: Seq::empty(),
        lines: Seq::empty(),
        left: MAX_FIELD_SECTION_SIZE,
        fail: None,
    }
}

/// A line's start, its other fields cleared.
pub open spec fn sec_at(s: SecS, ph: Ph, tok: Seq<u8>, cur: Seq<u8>) -> SecS {
    SecS {
        ph,
        tok,
        huff: false,
        rem: 0,
        raw: Seq::empty(),
        name: s.name,
        hl: s.hl,
        cur,
        lines: s.lines,
        left: s.left,
        fail: None,
    }
}

/// The section's error decided: the lines and `left` stay, the rest is cleared.
pub open spec fn sec_failed(s: SecS, e: BoundedError) -> SecS {
    SecS {
        ph: Ph::Line,
        tok: Seq::empty(),
        huff: false,
        rem: 0,
        raw: Seq::empty(),
        name: Seq::empty(),
        hl: 0,
        cur: Seq::empty(),
        lines: s.lines,
        left: s.left,
        fail: Some(e),
    }
}

/// A completed line `f`, charged against `left` after its decode (`rfc_field_lines_bounded`).
pub open spec fn sec_line(s: SecS, f: (Seq<u8>, Seq<u8>)) -> SecS {
    if field_line_size(f) > s.left {
        sec_failed(s, BoundedError::OverBudget)
    } else {
        SecS {
            ph: Ph::Line,
            tok: Seq::empty(),
            huff: false,
            rem: 0,
            raw: Seq::empty(),
            name: Seq::empty(),
            hl: 0,
            cur: Seq::empty(),
            lines: s.lines.push(f),
            left: (s.left - field_line_size(f)) as u64,
            fail: None,
        }
    }
}

/// A finished string's bytes: the raw bytes, or what they Huffman-decode to (`rfc_string`).
pub open spec fn str_value(huff: bool, raw: Seq<u8>) -> Option<Seq<u8>> {
    if !huff {
        Some(raw)
    } else if exists|x: Seq<u8>| rfc_huffman_decodes(raw, x) {
        Some(choose|x: Seq<u8>| rfc_huffman_decodes(raw, x))
    } else {
        None
    }
}

/// The current string (`s.ph` is `NameStr` or `ValStr`) finished with bytes `raw`: a name is followed by the value's
/// length, a value completes the line.
pub open spec fn sec_str_end(s: SecS, raw: Seq<u8>) -> SecS {
    match str_value(s.huff, raw) {
        None => sec_failed(s, qerr()),
        Some(x) => if s.ph is NameStr {
            SecS {
                ph: Ph::ValLen,
                tok: Seq::empty(),
                huff: false,
                rem: 0,
                raw: Seq::empty(),
                name: x,
                hl: s.cur.len(),
                cur: s.cur,
                lines: s.lines,
                left: s.left,
                fail: None,
            }
        } else {
            sec_line(s, (s.name, x))
        },
    }
}

/// A string of `len` bytes starts after its length token `t` (H at bit 7 of a value's first byte, bit 3 of a literal
/// name's); an empty one ends at once.
pub open spec fn sec_str_start(s: SecS, val: bool, t: Seq<u8>, len: nat) -> SecS {
    let huff = if val {
        (t[0] >> 7u8) & 1u8 == 1u8
    } else {
        (t[0] >> 3u8) & 1u8 == 1u8
    };
    let s1 = SecS {
        ph: if val {
            Ph::ValStr
        } else {
            Ph::NameStr
        },
        tok: Seq::empty(),
        huff,
        rem: len,
        raw: Seq::empty(),
        name: s.name,
        hl: s.hl,
        cur: s.cur,
        lines: s.lines,
        left: s.left,
        fail: None,
    };
    if len == 0 {
        sec_str_end(s1, Seq::empty())
    } else {
        s1
    }
}

/// The prefix integer `t` (its bytes so far, this byte included) in phase `s.ph`.
pub open spec fn sec_tok(s: SecS, t: Seq<u8>) -> SecS {
    match s.ph {
        Ph::Ric => match rfc_prefix_int(8, t) {
            PrefixIntSpec::Incomplete => sec_at(s, Ph::Ric, t, s.cur),
            PrefixIntSpec::Value { value, .. } => if value == 0 {
                sec_at(s, Ph::Base, Seq::empty(), s.cur)
            } else {
                sec_failed(s, qerr())
            },
            PrefixIntSpec::TooLarge => sec_failed(s, qerr()),
        },
        Ph::Base => match rfc_prefix_int(7, t) {
            PrefixIntSpec::Incomplete => sec_at(s, Ph::Base, t, s.cur),
            PrefixIntSpec::Value { .. } => if t[0] & 0x80u8 != 0 {
                sec_failed(s, qerr())
            } else {
                sec_at(s, Ph::Line, Seq::empty(), Seq::empty())
            },
            PrefixIntSpec::TooLarge => sec_failed(s, qerr()),
        },
        Ph::Idx => match rfc_prefix_int(6, t) {
            PrefixIntSpec::Incomplete => sec_at(s, Ph::Idx, t, s.cur),
            PrefixIntSpec::Value { value: i, .. } => match spec_static_entry(i) {
                Some(e) => sec_line(s, e),
                None => sec_failed(s, qerr()),
            },
            PrefixIntSpec::TooLarge => sec_failed(s, qerr()),
        },
        Ph::NameRef => match rfc_prefix_int(4, t) {
            PrefixIntSpec::Incomplete => sec_at(s, Ph::NameRef, t, s.cur),
            PrefixIntSpec::Value { value: i, .. } => match spec_static_entry(i) {
                Some(e) => SecS {
                    ph: Ph::ValLen,
                    tok: Seq::empty(),
                    huff: false,
                    rem: 0,
                    raw: Seq::empty(),
                    name: e.0,
                    hl: s.cur.len(),
                    cur: s.cur,
                    lines: s.lines,
                    left: s.left,
                    fail: None,
                },
                None => sec_failed(s, qerr()),
            },
            PrefixIntSpec::TooLarge => sec_failed(s, qerr()),
        },
        Ph::NameLen => match rfc_prefix_int(3, t) {
            PrefixIntSpec::Incomplete => sec_at(s, Ph::NameLen, t, s.cur),
            PrefixIntSpec::Value { value: len, .. } => sec_str_start(s, false, t, len),
            PrefixIntSpec::TooLarge => sec_failed(s, qerr()),
        },
        Ph::ValLen => match rfc_prefix_int(7, t) {
            PrefixIntSpec::Incomplete => sec_at(s, Ph::ValLen, t, s.cur),
            PrefixIntSpec::Value { value: len, .. } => sec_str_start(s, true, t, len),
            PrefixIntSpec::TooLarge => sec_failed(s, qerr()),
        },
        _ => s,
    }
}

/// A line's first byte `b`: the representation (RFC 9204 §4.5.2-4.5.6). Every dynamic-table form fails, as
/// `rfc_field_line` says at Required Insert Count 0.
pub open spec fn sec_line_start(s: SecS, b: u8) -> SecS {
    if b & 0x80u8 != 0 {
        if b & 0x40u8 == 0 {
            sec_failed(s, qerr())
        } else {
            sec_tok(sec_at(s, Ph::Idx, Seq::empty(), s.cur), seq![b])
        }
    } else if b & 0x40u8 != 0 {
        if b & 0x10u8 == 0 {
            sec_failed(s, qerr())
        } else {
            sec_tok(sec_at(s, Ph::NameRef, Seq::empty(), s.cur), seq![b])
        }
    } else if b & 0x20u8 != 0 {
        sec_tok(sec_at(s, Ph::NameLen, Seq::empty(), s.cur), seq![b])
    } else {
        sec_failed(s, qerr())
    }
}

/// A byte of the current string.
pub open spec fn sec_str_byte(s: SecS, b: u8) -> SecS {
    let raw = s.raw.push(b);
    if s.rem <= 1 {
        sec_str_end(s, raw)
    } else {
        SecS {
            ph: s.ph,
            tok: s.tok,
            huff: s.huff,
            rem: (s.rem - 1) as nat,
            raw,
            name: s.name,
            hl: s.hl,
            cur: s.cur,
            lines: s.lines,
            left: s.left,
            fail: None,
        }
    }
}

/// One byte of the section.
pub open spec fn sec_step(s: SecS, b: u8) -> SecS {
    if s.fail is Some {
        s
    } else {
        let s1 = SecS {
            ph: s.ph,
            tok: s.tok,
            huff: s.huff,
            rem: s.rem,
            raw: s.raw,
            name: s.name,
            hl: s.hl,
            cur: s.cur.push(b),
            lines: s.lines,
            left: s.left,
            fail: None,
        };
        match s.ph {
            Ph::Line => sec_line_start(s1, b),
            Ph::NameStr => sec_str_byte(s1, b),
            Ph::ValStr => sec_str_byte(s1, b),
            _ => sec_tok(s1, s.tok.push(b)),
        }
    }
}

pub open spec fn sec_run(s: SecS, q: Seq<u8>) -> SecS
    decreases q.len(),
{
    if q.len() == 0 {
        s
    } else {
        sec_step(sec_run(s, q.drop_last()), q.last())
    }
}

/// The section's decode, read at its end: the error, or the lines when the last line is complete (a section that
/// ends inside its prefix or a line is truncated).
pub open spec fn sec_result(s: SecS) -> Result<Fields, BoundedError> {
    match s.fail {
        Some(e) => Err(e),
        None => if s.ph is Line {
            Ok(s.lines)
        } else {
            Err(qerr())
        },
    }
}

// =============================================================================
// Per-line summaries (spec): what request and trailer validation read of a line, so it is O(1) per line
// =============================================================================

/// A name's class: one of the names validation tests for (`name_class`), else `NC_OTHER`.
pub const NC_OTHER: u8 = 0;

pub const NC_METHOD: u8 = 1;

pub const NC_SCHEME: u8 = 2;

pub const NC_AUTHORITY: u8 = 3;

pub const NC_PATH: u8 = 4;

pub const NC_CONNECTION: u8 = 5;

pub const NC_KEEP_ALIVE: u8 = 6;

pub const NC_PROXY_CONNECTION: u8 = 7;

pub const NC_TRANSFER_ENCODING: u8 = 8;

pub const NC_UPGRADE: u8 = 9;

pub const NC_TE: u8 = 10;

pub const NC_CONTENT_LENGTH: u8 = 11;

pub const NC_COOKIE: u8 = 12;

pub const NC_HOST: u8 = 13;

pub open spec fn name_class(n: Seq<u8>) -> u8 {
    if n == lit_method() {
        NC_METHOD
    } else if n == lit_scheme() {
        NC_SCHEME
    } else if n == lit_authority() {
        NC_AUTHORITY
    } else if n == lit_path() {
        NC_PATH
    } else if n == lit_connection() {
        NC_CONNECTION
    } else if n == lit_keep_alive() {
        NC_KEEP_ALIVE
    } else if n == lit_proxy_connection() {
        NC_PROXY_CONNECTION
    } else if n == lit_transfer_encoding() {
        NC_TRANSFER_ENCODING
    } else if n == lit_upgrade() {
        NC_UPGRADE
    } else if n == lit_te() {
        NC_TE
    } else if n == lit_content_length() {
        NC_CONTENT_LENGTH
    } else if n == lit_cookie() {
        NC_COOKIE
    } else if n == lit_host() {
        NC_HOST
    } else {
        NC_OTHER
    }
}

/// The earlier line a class's value is compared with: a `content-length` with the first `content-length`
/// (`cl_ok`), a `host` with the first `:authority` (`authority_ok`).
pub open spec fn class_target(c: u8) -> Option<Seq<u8>> {
    if c == NC_CONTENT_LENGTH {
        Some(lit_content_length())
    } else if c == NC_HOST {
        Some(lit_authority())
    } else {
        None
    }
}

/// A line's summary.
#[derive(Clone, Copy)]
pub struct LineSum {
    pub class: u8,
    pub name_ok: bool,
    pub pseudo: bool,
    pub value_ok: bool,
    pub no_at: bool,
    pub af: bool,
    pub trailers: bool,
    pub connect: bool,
    pub http: bool,
    pub https: bool,
    pub cl: bool,
    pub eq_prev: bool,
    pub tok: bool,
    pub auth: bool,
    pub sch: bool,
    pub pch: bool,
}

/// The summary's name part: `n`'s class, `valid_field_name`, `is_pseudo`.
pub open spec fn name_sum_ok(n: Seq<u8>, s: LineSum) -> bool {
    &&& s.class == name_class(n)
    &&& s.name_ok == valid_field_name(n)
    &&& s.pseudo == is_pseudo(n)
}

/// The summary's value part: the predicates of `v` alone.
pub open spec fn value_sum_ok(v: Seq<u8>, s: LineSum) -> bool {
    &&& s.value_ok == valid_field_value(v)
    &&& s.no_at == no_at(v)
    &&& s.af == authority_form(v)
    &&& s.trailers == (v == lit_trailers())
    &&& s.connect == (v == lit_connect())
    &&& s.http == eq_ci(v, lit_http())
    &&& s.https == eq_ci(v, lit_https())
    &&& s.cl == cl_valid(v)
    &&& s.tok == rfc_token(v)
    &&& s.auth == rfc_authority(v)
    &&& s.sch == rfc_scheme(v)
    &&& s.pch == path_chars(v)
}

/// The summary's comparison: line `i`'s value against the first value, in the lines before it, of its class's
/// target name (true when there is none).
pub open spec fn eq_prev_ok(f: Fields, i: int, s: LineSum) -> bool {
    s.eq_prev == match class_target(s.class) {
        Some(t) => match lookup(f.take(i), t) {
            Some(w) => f[i].1 == w,
            None => true,
        },
        None => true,
    }
}

/// Line `i`'s summary `s` over the lines `f`.
pub open spec fn line_sum_ok(f: Fields, i: int, s: LineSum) -> bool {
    &&& name_sum_ok(f[i].0, s)
    &&& value_sum_ok(f[i].1, s)
    &&& eq_prev_ok(f, i, s)
}

// =============================================================================
// Lines and the finished section
// =============================================================================

/// The summary's flag bits in `LineRec::flags`.
pub open spec fn flags_sum(class: u8, f: u16, pch: bool) -> LineSum {
    LineSum {
        class,
        name_ok: f & 0x1 != 0,
        pseudo: f & 0x2 != 0,
        value_ok: f & 0x4 != 0,
        no_at: f & 0x8 != 0,
        af: f & 0x10 != 0,
        trailers: f & 0x20 != 0,
        connect: f & 0x40 != 0,
        http: f & 0x80 != 0,
        https: f & 0x100 != 0,
        cl: f & 0x200 != 0,
        eq_prev: f & 0x400 != 0,
        tok: f & 0x800 != 0,
        auth: f & 0x1000 != 0,
        sch: f & 0x2000 != 0,
        pch,
    }
}

/// One decoded line: its literal bytes at `at` in the arena (`nlen` of name, then `vlen` of value), or a static
/// entry `sidx` for the name (`kind` 1) or the name and the value (`kind` 2); its name class and summary flags.
#[derive(Clone, Copy)]
pub struct LineRec {
    pub at: u32,
    pub nlen: u32,
    pub vlen: u32,
    pub sidx: u8,
    pub kind: u8,
    pub class: u8,
    pub flags: u16,
    pub pch: bool,
}

/// Its own `CapVec` slot: plain data, no drop glue.
impl byteq::capvec::Elem for LineRec {
    type S = LineRec;

    open spec fn get(s: LineRec) -> Option<LineRec> {
        Some(s)
    }

    open spec fn vacant(s: LineRec) -> bool {
        true
    }

    fn blank() -> (s: LineRec) {
        LineRec { at: 0, nlen: 0, vlen: 0, sidx: 0, kind: 0, class: 0, flags: 0, pch: false }
    }

    proof fn lemma_cloned(a: LineRec, b: LineRec) {
    }

    fn put(x: LineRec) -> (s: LineRec) {
        x
    }

    fn peek(s: &LineRec) -> (r: &LineRec) {
        s
    }

    fn take(s: &mut LineRec) -> (r: LineRec) {
        *s
    }
}

impl byteq::capvec::Plain for LineRec {
    proof fn lemma_get(s: LineRec) {
    }
}

/// The requested bytes of one `LineRec` (`tests/section.rs` checks it) and of one outer slot of `Chunks`.
pub const LINE_REC_BYTES: usize = 20;

pub const CHUNKS_SLOT_BYTES: usize = 32;

/// Line `r`'s name over the arena's bytes `a`.
pub open spec fn rec_name(a: Seq<u8>, r: LineRec) -> Seq<u8> {
    if r.kind == 0 {
        a.subrange(r.at as int, r.at + r.nlen)
    } else {
        spec_static_entry(r.sidx as nat)->Some_0.0
    }
}

/// Line `r`'s value over the arena's bytes `a`.
pub open spec fn rec_value(a: Seq<u8>, r: LineRec) -> Seq<u8> {
    if r.kind == 2 {
        spec_static_entry(r.sidx as nat)->Some_0.1
    } else {
        a.subrange(r.at + r.nlen, r.at + r.nlen + r.vlen)
    }
}

/// The view of lines `recs` over arena bytes `a`.
pub open spec fn recs_view(a: Seq<u8>, recs: Seq<LineRec>) -> Fields {
    Seq::new(recs.len(), |i: int| (rec_name(a, recs[i]), rec_value(a, recs[i])))
}

/// A record names bytes the arena holds, or a static entry.
pub open spec fn rec_ok(alen: nat, r: LineRec) -> bool {
    &&& r.kind <= 2
    &&& r.kind > 0 ==> r.sidx < STATIC_TABLE_LEN
    &&& r.kind >= 1 ==> r.nlen == 0
    &&& r.kind == 2 ==> r.vlen == 0
    &&& r.at + r.nlen + r.vlen <= alen
}

/// The requested bytes of `n` records in `Chunks`: the outer slots once one is stored, and `⌈n / CHUNK⌉` chunks.
pub open spec fn recs_bytes(n: nat) -> nat {
    if n == 0 {
        0
    } else {
        (MAX_CHUNKS * CHUNKS_SLOT_BYTES + ((n + CHUNK - 1) / (CHUNK as int)) * CHUNK * LINE_REC_BYTES) as nat
    }
}

/// A section's most requested bytes (36,491): both outer lists' slots, an unused part of a chunk each, and
/// `MAX_FIELD_SECTION_SIZE`. A line counts 32 bytes besides its name and value there (RFC 9114 §4.2.2), more than its
/// record takes, so the arena and the records share that one budget (`sec_fits`).
pub open spec fn section_bytes_max() -> nat {
    (ARENA_CHUNKS * ARENA_SLOT_BYTES + ARENA_CHUNK - 1 + MAX_CHUNKS * CHUNKS_SLOT_BYTES + (CHUNK - 1) * LINE_REC_BYTES
        + MAX_FIELD_SECTION_SIZE) as nat
}

/// What a line's 32 bytes leave beside its record.
pub const LINE_SPARE: usize = 32 - LINE_REC_BYTES;

/// `n` lines with `alen` bytes stored are within the size limit.
pub open spec fn sec_fits(alen: nat, n: nat) -> bool {
    alen + 32 * n <= MAX_FIELD_SECTION_SIZE
}

/// The records' chunks follow the lines: less than a chunk is unused.
proof fn lemma_recs_bytes(n: nat)
    ensures
        recs_bytes(n) <= MAX_CHUNKS * CHUNKS_SLOT_BYTES + (n + CHUNK - 1) * LINE_REC_BYTES,
{
    let k = n + CHUNK - 1;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(k, CHUNK as int);
    assert((k / 32) * 32 * 20 <= k * 20) by (nonlinear_arith)
        requires
            32 * (k / 32) <= k,
    ;
}

/// Dropping a section: the arena's and the records' (each list's free, its slots, a free per chunk).
pub open spec fn c_section_drop() -> nat {
    c_arena_drop() + (1 + 2 * MAX_CHUNKS) as nat
}

/// The lines' view does not see bytes pushed past them.
proof fn lemma_view_push_arena(a: Seq<u8>, r: Seq<LineRec>, c: u8)
    requires
        forall|i: int| 0 <= i < r.len() ==> rec_ok(a.len(), #[trigger] r[i]),
    ensures
        recs_view(a.push(c), r) == recs_view(a, r),
        forall|i: int| 0 <= i < r.len() ==> rec_ok(a.len() + 1, #[trigger] r[i]),
{
    assert forall|i: int| 0 <= i < r.len() implies #[trigger] recs_view(a.push(c), r)[i] == recs_view(a, r)[i] by {
        assert(rec_ok(a.len(), r[i]));
        assert(a.push(c).subrange(r[i].at as int, r[i].at + r[i].nlen) =~= a.subrange(
            r[i].at as int,
            r[i].at + r[i].nlen,
        ));
        assert(a.push(c).subrange(r[i].at + r[i].nlen, r[i].at + r[i].nlen + r[i].vlen) =~= a.subrange(
            r[i].at + r[i].nlen,
            r[i].at + r[i].nlen + r[i].vlen,
        ));
    }
    assert(recs_view(a.push(c), r) =~= recs_view(a, r));
}

/// A line pushed leaves the earlier lines' summaries as they were.
pub proof fn lemma_sum_push(f: Fields, x: (Seq<u8>, Seq<u8>), i: int, s: LineSum)
    requires
        0 <= i < f.len(),
    ensures
        line_sum_ok(f.push(x), i, s) == line_sum_ok(f, i, s),
{
    assert(f.push(x).take(i) =~= f.take(i));
    assert(f.push(x)[i] == f[i]);
}

/// A record pushed: the view gains its line, and every record stays valid with its summary.
proof fn lemma_push_rec(a: Seq<u8>, r0: Seq<LineRec>, rec: LineRec, x: (Seq<u8>, Seq<u8>))
    requires
        forall|i: int| 0 <= i < r0.len() ==> rec_ok(a.len(), #[trigger] r0[i]),
        forall|i: int|
            0 <= i < r0.len() ==> line_sum_ok(recs_view(a, r0), i, #[trigger] flags_sum(r0[i].class, r0[i].flags, r0[i].pch)),
        rec_ok(a.len(), rec),
        x == (rec_name(a, rec), rec_value(a, rec)),
        line_sum_ok(recs_view(a, r0).push(x), r0.len() as int, flags_sum(rec.class, rec.flags, rec.pch)),
    ensures
        recs_view(a, r0.push(rec)) == recs_view(a, r0).push(x),
        forall|i: int| 0 <= i < r0.push(rec).len() ==> rec_ok(a.len(), #[trigger] r0.push(rec)[i]),
        forall|i: int|
            0 <= i < r0.push(rec).len() ==> line_sum_ok(
                recs_view(a, r0.push(rec)),
                i,
                #[trigger] flags_sum(r0.push(rec)[i].class, r0.push(rec)[i].flags, r0.push(rec)[i].pch),
            ),
{
    let f0 = recs_view(a, r0);
    let r1 = r0.push(rec);
    assert(recs_view(a, r1) =~= f0.push(x));
    assert forall|i: int| 0 <= i < r1.len() implies rec_ok(a.len(), #[trigger] r1[i]) by {
        if i < r0.len() {
            assert(r1[i] == r0[i]);
        }
    }
    assert forall|i: int| 0 <= i < r1.len() implies line_sum_ok(
        recs_view(a, r1),
        i,
        #[trigger] flags_sum(r1[i].class, r1[i].flags, r1[i].pch),
    ) by {
        if i < r0.len() {
            assert(r1[i] == r0[i]);
            assert(line_sum_ok(f0, i, flags_sum(r0[i].class, r0[i].flags, r0[i].pch)));
            lemma_sum_push(f0, x, i, flags_sum(r0[i].class, r0[i].flags, r0[i].pch));
        }
    }
}

/// A decoded field section: its bytes in the arena, a record per line, and the first `content-length`'s value.
pub struct Section {
    pub(crate) arena: Arena,
    pub(crate) recs: Chunks<LineRec>,
    pub(crate) cl: Option<u64>,
}

impl View for Section {
    type V = Fields;

    closed spec fn view(&self) -> Fields {
        recs_view(self.arena@, self.recs@)
    }
}

impl Section {
    /// Line `i`'s summary.
    pub closed spec fn sum_at(&self, i: int) -> LineSum {
        flags_sum(self.recs@[i].class, self.recs@[i].flags, self.recs@[i].pch)
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.arena.wf()
        &&& self.recs.wf()
        &&& forall|i: int| 0 <= i < self.recs@.len() ==> rec_ok(self.arena@.len(), #[trigger] self.recs@[i])
        &&& forall|i: int| 0 <= i < self.recs@.len() ==> line_sum_ok(self@, i, #[trigger] self.sum_at(i))
        &&& self.cl == rfc_content_length(self@)
        &&& sec_fits(self.arena@.len(), self.recs@.len())
    }

    /// The requested bytes: the arena's and the records'.
    pub closed spec fn bytes(&self) -> nat {
        self.arena.bytes() + recs_bytes(self.recs@.len())
    }

    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            self@.len() <= MAX_LINES,
            self.bytes() <= section_bytes_max(),
            self.bytes() + LINE_SPARE * self@.len() <= section_bytes_max(),
            forall|i: int| 0 <= i < self@.len() ==> line_sum_ok(self@, i, #[trigger] self.sum_at(i)),
    {
        self.arena.lemma_wf();
        self.recs.lemma_wf();
        lemma_recs_bytes(self.recs@.len());
    }

    pub fn len(&self) -> (r: usize)
        ensures
            r == self@.len(),
    {
        self.recs.len()
    }

    /// No lines, no allocation.
    pub fn new() -> (r: Section)
        ensures
            r.wf(),
            r@ == Seq::<(Seq<u8>, Seq<u8>)>::empty(),
            r.bytes() == 0,
    {
        Section::empty()
    }

    /// `new`, its arena's length stated (`section_dec`).
    pub(crate) fn empty() -> (r: Section)
        ensures
            r.wf(),
            r@ == Seq::<(Seq<u8>, Seq<u8>)>::empty(),
            r.bytes() == 0,
            r.arena@.len() == 0,
    {
        let r = Section { arena: Arena::new(), recs: Chunks::new(), cl: None };
        assert(r@ =~= Seq::<(Seq<u8>, Seq<u8>)>::empty());
        r
    }

    /// Byte `j` of line `i`'s value, O(1).
    pub fn value_byte(&self, i: usize, j: usize) -> (r: u8)
        requires
            self.wf(),
            i < self@.len(),
            j < self@[i as int].1.len(),
        ensures
            r == self@[i as int].1[j as int],
    {
        let rec = self.recs.get(i);
        proof {
            assert(rec_ok(self.arena@.len(), self.recs@[i as int]));
        }
        if rec.kind == 2 {
            static_entry(rec.sidx as u64).unwrap().1[j]
        } else {
            self.arena.get(rec.at as usize + rec.nlen as usize + j)
        }
    }

    /// Line `i`'s summary, O(1).
    pub fn sum(&self, i: usize) -> (r: LineSum)
        requires
            self.wf(),
            i < self@.len(),
        ensures
            r == self.sum_at(i as int),
    {
        let rec = self.recs.get(i);
        LineSum {
            class: rec.class,
            name_ok: rec.flags & 0x1 != 0,
            pseudo: rec.flags & 0x2 != 0,
            value_ok: rec.flags & 0x4 != 0,
            no_at: rec.flags & 0x8 != 0,
            af: rec.flags & 0x10 != 0,
            trailers: rec.flags & 0x20 != 0,
            connect: rec.flags & 0x40 != 0,
            http: rec.flags & 0x80 != 0,
            https: rec.flags & 0x100 != 0,
            cl: rec.flags & 0x200 != 0,
            eq_prev: rec.flags & 0x400 != 0,
            tok: rec.flags & 0x800 != 0,
            auth: rec.flags & 0x1000 != 0,
            sch: rec.flags & 0x2000 != 0,
            pch: rec.pch,
        }
    }

    pub fn name_len(&self, i: usize) -> (r: usize)
        requires
            self.wf(),
            i < self@.len(),
        ensures
            r == self@[i as int].0.len(),
    {
        let rec = self.recs.get(i);
        proof {
            assert(rec_ok(self.arena@.len(), self.recs@[i as int]));
        }
        if rec.kind == 0 {
            rec.nlen as usize
        } else {
            let e = static_entry(rec.sidx as u64);
            e.unwrap().0.len()
        }
    }

    pub fn value_len(&self, i: usize) -> (r: usize)
        requires
            self.wf(),
            i < self@.len(),
        ensures
            r == self@[i as int].1.len(),
    {
        let rec = self.recs.get(i);
        proof {
            assert(rec_ok(self.arena@.len(), self.recs@[i as int]));
        }
        if rec.kind == 2 {
            let e = static_entry(rec.sidx as u64);
            e.unwrap().1.len()
        } else {
            rec.vlen as usize
        }
    }

    /// The bytes of line `i`'s name from `at` on, as far as they are contiguous: a non-empty slice, O(1).
    pub fn name_piece(&self, i: usize, at: usize) -> (r: &[u8])
        requires
            self.wf(),
            i < self@.len(),
            at < self@[i as int].0.len(),
        ensures
            1 <= r@.len(),
            at + r@.len() <= self@[i as int].0.len(),
            r@ == self@[i as int].0.subrange(at as int, at + r@.len()),
    {
        let rec = self.recs.get(i);
        proof {
            assert(rec_ok(self.arena@.len(), self.recs@[i as int]));
        }
        if rec.kind == 0 {
            let s = rec.at as usize;
            let r = self.arena.piece(s + at, s + rec.nlen as usize);
            proof {
                let a = self.arena@;
                assert(r@ =~= self@[i as int].0.subrange(at as int, at + r@.len())) by {
                    assert forall|m: int| 0 <= m < r@.len() implies r@[m] == self@[i as int].0.subrange(
                        at as int,
                        at + r@.len(),
                    )[m] by {
                        assert(r@[m] == a.subrange(s + at, s + at + r@.len())[m]);
                    }
                }
            }
            r
        } else {
            let n = static_entry(rec.sidx as u64).unwrap().0;
            let r = vstd::slice::slice_subrange(n, at, n.len());
            proof {
                assert(r@ =~= self@[i as int].0.subrange(at as int, at + r@.len()));
            }
            r
        }
    }

    /// The bytes of line `i`'s value from `at` on, as far as they are contiguous: a non-empty slice, O(1).
    pub fn value_piece(&self, i: usize, at: usize) -> (r: &[u8])
        requires
            self.wf(),
            i < self@.len(),
            at < self@[i as int].1.len(),
        ensures
            1 <= r@.len(),
            at + r@.len() <= self@[i as int].1.len(),
            r@ == self@[i as int].1.subrange(at as int, at + r@.len()),
    {
        hide(Section::wf);
        hide(recs_view);
        proof {
            self.lemma_value(i as int);
        }
        let rec = self.recs.get(i);
        if rec.kind == 2 {
            let v = static_entry(rec.sidx as u64).unwrap().1;
            let r = vstd::slice::slice_subrange(v, at, v.len());
            proof {
                assert(r@ =~= self@[i as int].1.subrange(at as int, at + r@.len()));
            }
            r
        } else {
            let s = rec.at as usize + rec.nlen as usize;
            let r = self.arena.piece(s + at, s + rec.vlen as usize);
            proof {
                let v = self.arena@.subrange(s as int, s + rec.vlen);
                assert(r@ =~= v.subrange(at as int, at + r@.len()));
            }
            r
        }
    }

    /// Line `i`'s value over the arena, and its record's bounds (`value_piece`).
    proof fn lemma_value(&self, i: int)
        requires
            self.wf(),
            0 <= i < self@.len(),
        ensures
            self.arena.wf(),
            self.recs.wf(),
            self@.len() == self.recs@.len(),
            rec_ok(self.arena@.len(), self.recs@[i]),
            self@[i].1 == rec_value(self.arena@, self.recs@[i]),
    {
    }

    /// The first `content-length`'s value when it is valid (`rfc_content_length`), O(1).
    pub fn content_length(&self) -> (r: Option<u64>)
        requires
            self.wf(),
        ensures
            r == rfc_content_length(self@),
    {
        self.cl
    }

    /// The arena's invariant, for reading it in place (`section_dec`).
    pub(crate) proof fn lemma_arena(&self)
        requires
            self.wf(),
        ensures
            self.arena.wf(),
            self@.len() == self.recs@.len(),
    {
    }

    /// Appends a decoded byte to the arena; the lines are unchanged (`section_dec`).
    pub(crate) fn push_byte_b(&mut self, c: u8, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            sec_fits(old(self).arena@.len() + 1, old(self)@.len()),
            old(bud).n() >= arena_cost(old(self).arena@.len(), old(self).arena@.len() + 1),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() + old(self).bytes() <= old(bud).asked() + final(self).bytes(),
            final(self).wf(),
            final(self)@ == old(self)@,
            final(self).arena@ == old(self).arena@.push(c),
            forall|i: int| 0 <= i < old(self)@.len() ==> #[trigger] final(self).sum_at(i) == old(self).sum_at(i),
            old(bud).n() - final(bud).n() == arena_cost(old(self).arena@.len(), old(self).arena@.len() + 1),
    {
        let ghost f0 = self@;
        proof {
            lemma_ask_sizes();
            if sized() {
                lemma_sized();
            }
            lemma_view_push_arena(self.arena@, self.recs@, c);
        }
        self.arena.push_b(c, Tracked(bud));
        proof {
            assert(self@ == f0);
            assert forall|i: int| 0 <= i < self.recs@.len() implies line_sum_ok(
                self@,
                i,
                #[trigger] self.sum_at(i),
            ) by {
                assert(line_sum_ok(f0, i, old(self).sum_at(i)));
            }
        }
    }

    /// Appends line `x`, stored as `rec` (its bytes already in the arena, or a static entry), with its summary in
    /// `rec`'s class and flags; `cl` is the new lines' first content-length (`section_dec`).
    #[verifier::spinoff_prover]
    pub(crate) fn push_line_b(
        &mut self,
        rec: LineRec,
        Ghost(x): Ghost<(Seq<u8>, Seq<u8>)>,
        cl: Option<u64>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            rec_ok(old(self).arena@.len(), rec),
            x == (rec_name(old(self).arena@, rec), rec_value(old(self).arena@, rec)),
            line_sum_ok(old(self)@.push(x), old(self)@.len() as int, flags_sum(rec.class, rec.flags, rec.pch)),
            cl == rfc_content_length(old(self)@.push(x)),
            old(self)@.len() < MAX_LINES,
            sec_fits(old(self).arena@.len(), old(self)@.len() + 1),
            old(bud).n() >= 4 + CHUNK + MAX_CHUNKS,
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            sized() ==> final(bud).asked() + old(self).bytes() <= old(bud).asked() + final(self).bytes(),
            final(self).wf(),
            final(self)@ == old(self)@.push(x),
            final(self).arena@ == old(self).arena@,
            forall|i: int| 0 <= i < old(self)@.len() ==> #[trigger] final(self).sum_at(i) == old(self).sum_at(i),
            final(self).sum_at(old(self)@.len() as int) == flags_sum(rec.class, rec.flags, rec.pch),
            old(bud).n() - final(bud).n() == chunks_cost(old(self)@.len(), old(self)@.len() + 1),
    {
        hide(line_sum_ok);
        hide(rfc_content_length);
        hide(recs_view);
        let ghost a = self.arena@;
        let ghost r0 = self.recs@;
        proof {
            assert(self@.len() == r0.len()) by {
                reveal(recs_view);
            }
            assert forall|i: int| 0 <= i < r0.len() implies line_sum_ok(
                recs_view(a, r0),
                i,
                #[trigger] flags_sum(r0[i].class, r0[i].flags, r0[i].pch),
            ) by {
                assert(line_sum_ok(self@, i, self.sum_at(i)));
            }
            lemma_push_rec(a, r0, rec, x);
            lemma_ask_sizes();
            if sized() {
                lemma_sized();
            }
            let (so, st) = (CHUNKS_SLOT_BYTES as nat, LINE_REC_BYTES as nat);
            assert(recs_bytes(r0.len()) == byteq::chunks::chunks_ask(r0.len(), so, st));
            assert(recs_bytes(r0.len() + 1) == byteq::chunks::chunks_ask(r0.len() + 1, so, st));
        }
        self.recs.push_w_b(rec, Tracked(bud));
        self.cl = cl;
        proof {
            assert forall|i: int| 0 <= i < r0.len() implies #[trigger] self.sum_at(i) == old(self).sum_at(i) by {
                assert(self.recs@[i] == r0[i]);
            }
            assert forall|i: int| 0 <= i < self.recs@.len() implies line_sum_ok(
                self@,
                i,
                #[trigger] self.sum_at(i),
            ) by {
                assert(line_sum_ok(
                    recs_view(a, r0.push(rec)),
                    i,
                    flags_sum(r0.push(rec)[i].class, r0.push(rec)[i].flags, r0.push(rec)[i].pch),
                ));
            }
        }
    }

    /// Drops the section, charged: its allocations are a constant number with no drop glue (ruling R2).
    pub fn discard(self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(bud).n() >= c_section_drop(),
        ensures
            owed(*final(bud), ask_z()) <= owed(*old(bud), ask_z()),
            final(bud).asked() <= old(bud).asked(),
            old(bud).n() - final(bud).n() == c_section_drop(),
    {
        tick(Tracked(bud), (1 + 2 * ARENA_CHUNKS + 1 + 2 * MAX_CHUNKS) as u64);
    }
}

} // verus!

const _: () = assert!(core::mem::size_of::<LineRec>() <= LINE_REC_BYTES);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<byteq::capvec::CapVec<LineRec>>>() <= CHUNKS_SLOT_BYTES);

//! 9b5 P10 (spec D16), the spec half: request and trailer validation as a fold over the decoded field lines
//! (`val_run`), proved equal to the whole-section specs (`rfc_validate_request`, `rfc_validate_trailers`,
//! `request_headers` with the cookie merge done in place), and the per-byte automata each line's predicates need,
//! each proved equal to its predicate on the whole string. Task 10 drives them from the exec decoder.
// Spec-only uses, erased by a plain `cargo build`.
#[allow(unused_imports)]
use crate::codes::H3_MESSAGE_ERROR;
#[allow(unused_imports)]
use crate::message::*;
use vstd::prelude::*;

verus! {

type Fields = Seq<(Seq<u8>, Seq<u8>)>;

// =============================================================================
// Per-byte automata: the string predicates of one field line
// =============================================================================

/// ASCII uppercase folded to lowercase when `ci` (`eq_ci`'s fold).
pub open spec fn fold_ci(ci: bool, b: u8) -> u8 {
    if ci && 65 <= b && b <= 90 {
        (b + 32) as u8
    } else {
        b
    }
}

/// A string matched against `lit` (a literal or a kept value) as its bytes arrive, case folded when `ci`.
pub struct LitS {
    pub n: nat,
    pub ok: bool,
}

pub open spec fn lit_init() -> LitS {
    LitS { n: 0, ok: true }
}

pub open spec fn lit_step(lit: Seq<u8>, ci: bool, s: LitS, b: u8) -> LitS {
    LitS { n: s.n + 1, ok: s.ok && s.n < lit.len() && fold_ci(ci, b) == lit[s.n as int] }
}

pub open spec fn lit_run(lit: Seq<u8>, ci: bool, s: LitS, q: Seq<u8>) -> LitS
    decreases q.len(),
{
    if q.len() == 0 {
        s
    } else {
        lit_step(lit, ci, lit_run(lit, ci, s, q.drop_last()), q.last())
    }
}

pub open spec fn lit_result(lit: Seq<u8>, s: LitS) -> bool {
    s.ok && s.n == lit.len()
}

pub proof fn lemma_lit_inv(lit: Seq<u8>, ci: bool, q: Seq<u8>)
    ensures
        lit_run(lit, ci, lit_init(), q).n == q.len(),
        lit_run(lit, ci, lit_init(), q).ok == (q.len() <= lit.len() && forall|i: int|
            0 <= i < q.len() ==> fold_ci(ci, #[trigger] q[i]) == lit[i]),
    decreases q.len(),
{
    if q.len() > 0 {
        let p = q.drop_last();
        lemma_lit_inv(lit, ci, p);
        assert forall|i: int| 0 <= i < p.len() implies #[trigger] p[i] == q[i] by {}
        if lit_run(lit, ci, lit_init(), q).ok {
            assert forall|i: int| 0 <= i < q.len() implies fold_ci(ci, #[trigger] q[i]) == lit[i] by {
                if i < p.len() {
                    assert(p[i] == q[i]);
                }
            }
        }
        if q.len() <= lit.len() && forall|i: int| 0 <= i < q.len() ==> fold_ci(ci, #[trigger] q[i]) == lit[i] {
            assert(fold_ci(ci, q[p.len() as int]) == lit[p.len() as int]);
            assert forall|i: int| 0 <= i < p.len() implies fold_ci(ci, #[trigger] p[i]) == lit[i] by {
                assert(q[i] == p[i]);
            }
        }
    }
}

/// The automaton accepts exactly `lit` (`eq_ci(q, lit)` when case folded).
pub proof fn theorem_lit(lit: Seq<u8>, ci: bool, q: Seq<u8>)
    ensures
        lit_result(lit, lit_run(lit, ci, lit_init(), q)) == if ci {
            eq_ci(q, lit)
        } else {
            q == lit
        },
{
    lemma_lit_inv(lit, ci, q);
    if !ci && lit_result(lit, lit_run(lit, ci, lit_init(), q)) {
        assert forall|i: int| 0 <= i < q.len() implies #[trigger] q[i] == lit[i] by {
            assert(fold_ci(ci, q[i]) == lit[i]);
        }
        assert(q =~= lit);
    }
}

pub proof fn theorem_lit_run_concat(lit: Seq<u8>, ci: bool, s: LitS, a: Seq<u8>, b: Seq<u8>)
    ensures
        lit_run(lit, ci, s, a + b) == lit_run(lit, ci, lit_run(lit, ci, s, a), b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        theorem_lit_run_concat(lit, ci, s, a, b.drop_last());
    }
}

/// A field name: non-empty, every byte a lowercase `tchar`.
pub struct NameS {
    pub n: nat,
    pub ok: bool,
}

pub open spec fn name_init() -> NameS {
    NameS { n: 0, ok: true }
}

pub open spec fn name_step(s: NameS, b: u8) -> NameS {
    NameS { n: s.n + 1, ok: s.ok && tchar_lc_spec(b) }
}

pub open spec fn name_run(s: NameS, q: Seq<u8>) -> NameS
    decreases q.len(),
{
    if q.len() == 0 {
        s
    } else {
        name_step(name_run(s, q.drop_last()), q.last())
    }
}

pub open spec fn name_result(s: NameS) -> bool {
    s.n > 0 && s.ok
}

pub proof fn lemma_name_inv(q: Seq<u8>)
    ensures
        name_run(name_init(), q).n == q.len(),
        name_run(name_init(), q).ok == forall|i: int| 0 <= i < q.len() ==> tchar_lc_spec(#[trigger] q[i]),
    decreases q.len(),
{
    if q.len() > 0 {
        let p = q.drop_last();
        lemma_name_inv(p);
        assert forall|i: int| 0 <= i < p.len() implies #[trigger] p[i] == q[i] by {}
        if name_run(name_init(), q).ok {
            assert forall|i: int| 0 <= i < q.len() implies tchar_lc_spec(#[trigger] q[i]) by {
                if i < p.len() {
                    assert(p[i] == q[i]);
                }
            }
        }
        if forall|i: int| 0 <= i < q.len() ==> tchar_lc_spec(#[trigger] q[i]) {
            assert(tchar_lc_spec(q[p.len() as int]));
            assert forall|i: int| 0 <= i < p.len() implies tchar_lc_spec(#[trigger] p[i]) by {
                assert(q[i] == p[i]);
            }
        }
    }
}

pub proof fn theorem_name(q: Seq<u8>)
    ensures
        name_result(name_run(name_init(), q)) == valid_field_name(q),
{
    lemma_name_inv(q);
}

pub proof fn theorem_name_run_concat(s: NameS, a: Seq<u8>, b: Seq<u8>)
    ensures
        name_run(s, a + b) == name_run(name_run(s, a), b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        theorem_name_run_concat(s, a, b.drop_last());
    }
}

/// A field value: empty, or a `field-vchar` first and last with `field-vchar`, SP or HTAB between.
pub struct ValueS {
    pub n: nat,
    pub ok: bool,
    pub first: bool,
    pub last: bool,
}

pub open spec fn value_init() -> ValueS {
    ValueS { n: 0, ok: true, first: false, last: false }
}

pub open spec fn value_step(s: ValueS, b: u8) -> ValueS {
    ValueS {
        n: s.n + 1,
        ok: s.ok && (vchar_spec(b) || b == 32 || b == 9),
        first: if s.n == 0 {
            vchar_spec(b)
        } else {
            s.first
        },
        last: vchar_spec(b),
    }
}

pub open spec fn value_run(s: ValueS, q: Seq<u8>) -> ValueS
    decreases q.len(),
{
    if q.len() == 0 {
        s
    } else {
        value_step(value_run(s, q.drop_last()), q.last())
    }
}

pub open spec fn value_result(s: ValueS) -> bool {
    s.n == 0 || (s.first && s.last && s.ok)
}

pub proof fn lemma_value_inv(q: Seq<u8>)
    ensures
        value_run(value_init(), q).n == q.len(),
        value_run(value_init(), q).ok == forall|i: int|
            0 <= i < q.len() ==> vchar_spec(#[trigger] q[i]) || q[i] == 32 || q[i] == 9,
        q.len() > 0 ==> value_run(value_init(), q).first == vchar_spec(q[0]) && value_run(value_init(), q).last
            == vchar_spec(q[q.len() - 1]),
    decreases q.len(),
{
    if q.len() > 0 {
        let p = q.drop_last();
        lemma_value_inv(p);
        assert forall|i: int| 0 <= i < p.len() implies #[trigger] p[i] == q[i] by {}
        if value_run(value_init(), q).ok {
            assert forall|i: int| 0 <= i < q.len() implies vchar_spec(#[trigger] q[i]) || q[i] == 32 || q[i]
                == 9 by {
                if i < p.len() {
                    assert(p[i] == q[i]);
                }
            }
        }
        if forall|i: int| 0 <= i < q.len() ==> vchar_spec(#[trigger] q[i]) || q[i] == 32 || q[i] == 9 {
            let k = p.len() as int;
            assert(vchar_spec(q[k]) || q[k] == 32 || q[k] == 9);
            assert forall|i: int| 0 <= i < p.len() implies vchar_spec(#[trigger] p[i]) || p[i] == 32 || p[i]
                == 9 by {
                assert(q[i] == p[i]);
            }
        }
    }
}

pub proof fn theorem_value(q: Seq<u8>)
    ensures
        value_result(value_run(value_init(), q)) == valid_field_value(q),
{
    lemma_value_inv(q);
}

pub proof fn theorem_value_run_concat(s: ValueS, a: Seq<u8>, b: Seq<u8>)
    ensures
        value_run(s, a + b) == value_run(value_run(s, a), b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        theorem_value_run_concat(s, a, b.drop_last());
    }
}

/// An authority: `no_at`, and `authority_form` by the run of trailing digits and the byte before it.
pub struct AfS {
    pub n: nat,
    pub d: nat,
    pub pre: u8,
    pub noat: bool,
}

pub open spec fn af_init() -> AfS {
    AfS { n: 0, d: 0, pre: 0, noat: true }
}

pub open spec fn af_step(s: AfS, b: u8) -> AfS {
    AfS {
        n: s.n + 1,
        d: if is_digit(b) {
            s.d + 1
        } else {
            0
        },
        pre: if is_digit(b) {
            s.pre
        } else {
            b
        },
        noat: s.noat && b != 64u8,
    }
}

pub open spec fn af_run(s: AfS, q: Seq<u8>) -> AfS
    decreases q.len(),
{
    if q.len() == 0 {
        s
    } else {
        af_step(af_run(s, q.drop_last()), q.last())
    }
}

pub open spec fn af_no_at(s: AfS) -> bool {
    s.noat
}

pub open spec fn af_form(s: AfS) -> bool {
    s.noat && s.d > 0 && s.d + 2 <= s.n && s.pre == 58u8
}

pub proof fn lemma_af_inv(q: Seq<u8>)
    ensures
        af_run(af_init(), q).n == q.len(),
        af_run(af_init(), q).d == trailing_digits(q),
        af_run(af_init(), q).noat == no_at(q),
        trailing_digits(q) < q.len() ==> af_run(af_init(), q).pre == q[q.len() - trailing_digits(q) - 1],
    decreases q.len(),
{
    if q.len() > 0 {
        let p = q.drop_last();
        lemma_af_inv(p);
        assert forall|i: int| 0 <= i < p.len() implies #[trigger] p[i] == q[i] by {}
        if af_run(af_init(), q).noat {
            assert forall|i: int| 0 <= i < q.len() implies (#[trigger] q[i]) != 64u8 by {
                if i < p.len() {
                    assert(p[i] == q[i]);
                }
            }
        }
        if no_at(q) {
            assert(q[p.len() as int] != 64u8);
            assert forall|i: int| 0 <= i < p.len() implies (#[trigger] p[i]) != 64u8 by {
                assert(q[i] == p[i]);
            }
        }
        if is_digit(q.last()) && trailing_digits(q) < q.len() {
            assert(p[p.len() - trailing_digits(p) - 1] == q[q.len() - trailing_digits(q) - 1]);
        }
    }
}

pub proof fn theorem_af(q: Seq<u8>)
    ensures
        af_no_at(af_run(af_init(), q)) == no_at(q),
        af_form(af_run(af_init(), q)) == authority_form(q),
{
    lemma_af_inv(q);
}

pub proof fn theorem_af_run_concat(s: AfS, a: Seq<u8>, b: Seq<u8>)
    ensures
        af_run(s, a + b) == af_run(af_run(s, a), b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        theorem_af_run_concat(s, a, b.drop_last());
    }
}

/// `2^64`: the content-length accumulator saturates there.
pub open spec fn cl_cap() -> int {
    0x1_0000_0000_0000_0000
}

pub open spec fn cl_sat(x: int) -> nat {
    if x >= cl_cap() {
        cl_cap() as nat
    } else if x < 0 {
        0
    } else {
        x as nat
    }
}

/// A content-length value: digits only, non-empty, below `2^64` by a saturating accumulator.
pub struct ClS {
    pub n: nat,
    pub digits: bool,
    pub acc: nat,
}

pub open spec fn cl_init() -> ClS {
    ClS { n: 0, digits: true, acc: 0 }
}

pub open spec fn cl_step(s: ClS, b: u8) -> ClS {
    ClS {
        n: s.n + 1,
        digits: s.digits && is_digit(b),
        acc: cl_sat(
            s.acc * 10 + if is_digit(b) {
                (b - 48) as int
            } else {
                0int
            },
        ),
    }
}

pub open spec fn cl_run(s: ClS, q: Seq<u8>) -> ClS
    decreases q.len(),
{
    if q.len() == 0 {
        s
    } else {
        cl_step(cl_run(s, q.drop_last()), q.last())
    }
}

pub open spec fn cl_result(s: ClS) -> bool {
    s.n > 0 && s.digits && s.acc < cl_cap()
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

/// Saturating before the step changes nothing: `sat(10·sat(x) + c) == sat(10·x + c)`.
proof fn lemma_cl_sat_step(x: int, c: int)
    requires
        x >= 0,
        0 <= c <= 9,
    ensures
        cl_sat(cl_sat(x) * 10 + c) == cl_sat(x * 10 + c),
{
    if x >= cl_cap() {
        assert(x * 10 >= x) by (nonlinear_arith)
            requires
                x >= 0,
        ;
    }
}

pub proof fn lemma_cl_inv(q: Seq<u8>)
    ensures
        cl_run(cl_init(), q).n == q.len(),
        cl_run(cl_init(), q).digits == forall|i: int| 0 <= i < q.len() ==> 48 <= #[trigger] q[i] && q[i] <= 57,
        cl_run(cl_init(), q).acc == cl_sat(digits_val(q)),
    decreases q.len(),
{
    if q.len() > 0 {
        let p = q.drop_last();
        lemma_cl_inv(p);
        lemma_digits_val_nonneg(p);
        let c = q.last();
        lemma_cl_sat_step(
            digits_val(p),
            if is_digit(c) {
                (c - 48) as int
            } else {
                0int
            },
        );
        assert forall|i: int| 0 <= i < p.len() implies #[trigger] p[i] == q[i] by {}
        if cl_run(cl_init(), q).digits {
            assert forall|i: int| 0 <= i < q.len() implies 48 <= #[trigger] q[i] && q[i] <= 57 by {
                if i < p.len() {
                    assert(p[i] == q[i]);
                }
            }
        }
        if forall|i: int| 0 <= i < q.len() ==> 48 <= #[trigger] q[i] && q[i] <= 57 {
            assert(48 <= q[p.len() as int] && q[p.len() as int] <= 57);
            assert forall|i: int| 0 <= i < p.len() implies 48 <= #[trigger] p[i] && p[i] <= 57 by {
                assert(q[i] == p[i]);
            }
        }
    }
}

pub proof fn theorem_cl(q: Seq<u8>)
    ensures
        cl_result(cl_run(cl_init(), q)) == cl_valid(q),
{
    lemma_cl_inv(q);
    lemma_digits_val_nonneg(q);
}

pub proof fn theorem_cl_run_concat(s: ClS, a: Seq<u8>, b: Seq<u8>)
    ensures
        cl_run(s, a + b) == cl_run(cl_run(s, a), b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        theorem_cl_run_concat(s, a, b.drop_last());
    }
}

// =============================================================================
// The line fold (P10)
// =============================================================================

/// The request validation state after some field lines: the `common_ok` flags, the five pseudo counters (saturated
/// at 2), the first values kept (`lookup`'s), the trailer flag, and the merged header list with its cookie position.
pub struct ValS {
    pub syn: bool,
    pub reg: bool,
    pub pf: bool,
    pub nconn: bool,
    pub clok: bool,
    pub tr: bool,
    pub c_method: nat,
    pub c_scheme: nat,
    pub c_authority: nat,
    pub c_path: nat,
    pub c_host: nat,
    pub method: Option<Seq<u8>>,
    pub scheme: Option<Seq<u8>>,
    pub authority: Option<Seq<u8>>,
    pub path: Option<Seq<u8>>,
    pub host: Option<Seq<u8>>,
    pub cl: Option<Seq<u8>>,
    pub hdrs: Fields,
    pub ck: Option<int>,
}

pub open spec fn val_init() -> ValS {
    ValS {
        syn: true,
        reg: false,
        pf: true,
        nconn: true,
        clok: true,
        tr: true,
        c_method: 0,
        c_scheme: 0,
        c_authority: 0,
        c_path: 0,
        c_host: 0,
        method: None,
        scheme: None,
        authority: None,
        path: None,
        host: None,
        cl: None,
        hdrs: Seq::empty(),
        ck: None,
    }
}

pub open spec fn count2(c: nat, hit: bool) -> nat {
    if !hit {
        c
    } else if c >= 2 {
        2
    } else {
        c + 1
    }
}

pub open spec fn keep(k: Option<Seq<u8>>, hit: bool, v: Seq<u8>) -> Option<Seq<u8>> {
    if k is None && hit {
        Some(v)
    } else {
        k
    }
}

pub open spec fn line_syntax_ok(x: (Seq<u8>, Seq<u8>)) -> bool {
    (request_pseudo(x.0) || valid_field_name(x.0)) && valid_field_value(x.1)
}

pub open spec fn line_nconn_ok(x: (Seq<u8>, Seq<u8>)) -> bool {
    !conn_specific(x.0) && (x.0 == lit_te() ==> x.1 == lit_trailers())
}

pub open spec fn line_trailer_ok(x: (Seq<u8>, Seq<u8>)) -> bool {
    !is_pseudo(x.0) && valid_field_name(x.0) && valid_field_value(x.1) && !conn_specific(x.0) && x.0 != lit_te()
}

/// The header list after a regular line: pushed, or (a cookie after the first) joined in place at `ck`.
pub open spec fn hdrs_step(h: Fields, ck: Option<int>, x: (Seq<u8>, Seq<u8>)) -> Fields {
    if x.0 != lit_cookie() {
        h.push(x)
    } else {
        match ck {
            Some(k) => h.update(k, (lit_cookie(), h[k].1 + lit_semi() + x.1)),
            None => h.push(x),
        }
    }
}

pub open spec fn ck_step(h: Fields, ck: Option<int>, x: (Seq<u8>, Seq<u8>)) -> Option<int> {
    if x.0 == lit_cookie() && ck is None {
        Some(h.len() as int)
    } else {
        ck
    }
}

pub open spec fn val_step(s: ValS, x: (Seq<u8>, Seq<u8>)) -> ValS {
    let n = x.0;
    let v = x.1;
    let reg = !is_pseudo(n);
    ValS {
        syn: s.syn && line_syntax_ok(x),
        reg: s.reg || reg,
        pf: s.pf && !(s.reg && is_pseudo(n)),
        nconn: s.nconn && line_nconn_ok(x),
        clok: s.clok && (n == lit_content_length() ==> (cl_valid(v) && (match s.cl {
            Some(c) => v == c,
            None => true,
        }))),
        tr: s.tr && line_trailer_ok(x),
        c_method: count2(s.c_method, n == lit_method()),
        c_scheme: count2(s.c_scheme, n == lit_scheme()),
        c_authority: count2(s.c_authority, n == lit_authority()),
        c_path: count2(s.c_path, n == lit_path()),
        c_host: count2(s.c_host, n == lit_host()),
        method: keep(s.method, n == lit_method(), v),
        scheme: keep(s.scheme, n == lit_scheme(), v),
        authority: keep(s.authority, n == lit_authority(), v),
        path: keep(s.path, n == lit_path(), v),
        host: keep(s.host, n == lit_host(), v),
        cl: keep(s.cl, n == lit_content_length(), v),
        hdrs: if reg {
            hdrs_step(s.hdrs, s.ck, x)
        } else {
            s.hdrs
        },
        ck: if reg {
            ck_step(s.hdrs, s.ck, x)
        } else {
            s.ck
        },
    }
}

pub open spec fn val_run(s: ValS, f: Fields) -> ValS
    decreases f.len(),
{
    if f.len() == 0 {
        s
    } else {
        val_step(val_run(s, f.drop_last()), f.last())
    }
}

pub open spec fn val_once(s: ValS) -> bool {
    s.c_method <= 1 && s.c_scheme <= 1 && s.c_authority <= 1 && s.c_path <= 1 && s.c_host <= 1
}

/// `rfc_validate_request` read off the state.
pub open spec fn val_result(s: ValS) -> Result<SpecRequestHead, u64> {
    if !(s.syn && s.pf && val_once(s) && s.nconn && s.clok) {
        Err(H3_MESSAGE_ERROR)
    } else {
        match s.method {
            None => Err(H3_MESSAGE_ERROR),
            Some(meth) => if meth == lit_connect() {
                match (s.scheme, s.path, s.authority) {
                    (None, None, Some(auth)) if authority_form(auth) => Ok(
                        SpecRequestHead::Connect { authority: auth },
                    ),
                    _ => Err(H3_MESSAGE_ERROR),
                }
            } else {
                match (s.scheme, s.path) {
                    (Some(scheme), Some(path)) => if meth.len() > 0 && scheme.len() > 0 && path.len() > 0
                        && authority_ok(scheme, s.authority, s.host) {
                        Ok(
                            SpecRequestHead::Request(
                                SpecRequest {
                                    method: meth,
                                    scheme,
                                    authority: request_authority(s.authority, s.host),
                                    path,
                                    headers: s.hdrs,
                                },
                            ),
                        )
                    } else {
                        Err(H3_MESSAGE_ERROR)
                    },
                    _ => Err(H3_MESSAGE_ERROR),
                }
            },
        }
    }
}

/// `rfc_validate_trailers` read off the state.
pub open spec fn tr_result(s: ValS) -> bool {
    s.tr
}

/// Whether `f` has a regular (non-pseudo) line.
pub open spec fn has_reg(f: Fields) -> bool
    decreases f.len(),
{
    f.len() > 0 && (has_reg(f.drop_last()) || !is_pseudo(f.last().0))
}

proof fn lemma_has_reg(f: Fields)
    ensures
        has_reg(f) == exists|i: int| 0 <= i < f.len() && !is_pseudo((#[trigger] f[i]).0),
    decreases f.len(),
{
    if f.len() > 0 {
        let p = f.drop_last();
        lemma_has_reg(p);
        if has_reg(p) {
            let i = choose|i: int| 0 <= i < p.len() && !is_pseudo((#[trigger] p[i]).0);
            assert(f[i] == p[i]);
        }
        if !is_pseudo(f.last().0) {
            assert(f[f.len() - 1] == f.last());
        }
        if exists|i: int| 0 <= i < f.len() && !is_pseudo((#[trigger] f[i]).0) {
            let i = choose|i: int| 0 <= i < f.len() && !is_pseudo((#[trigger] f[i]).0);
            if i < p.len() {
                assert(p[i] == f[i]);
            }
        }
    }
}

proof fn lemma_find_bounds(s: Fields, name: Seq<u8>)
    ensures
        match find_name(s, name) {
            Some(k) => 0 <= k < s.len() && s[k].0 == name,
            None => forall|j: int| 0 <= j < s.len() ==> (#[trigger] s[j]).0 != name,
        },
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_find_bounds(s.drop_last(), name);
        assert forall|j: int| 0 <= j < s.len() - 1 implies s.drop_last()[j] == #[trigger] s[j] by {}
    }
}

/// `find_name` after a push.
proof fn lemma_find_push(s: Fields, x: (Seq<u8>, Seq<u8>), name: Seq<u8>)
    ensures
        find_name(s.push(x), name) == match find_name(s, name) {
            Some(k) => Some(k),
            None => if x.0 == name {
                Some(s.len() as int)
            } else {
                None
            },
        },
{
    assert(s.push(x).drop_last() =~= s);
}

/// `find_name` is unchanged by an update at its result that keeps the name.
proof fn lemma_find_update(s: Fields, k: int, v: Seq<u8>, name: Seq<u8>)
    requires
        find_name(s, name) == Some(k),
    ensures
        find_name(s.update(k, (name, v)), name) == Some(k),
    decreases s.len(),
{
    lemma_find_bounds(s, name);
    let u = s.update(k, (name, v));
    if k == s.len() - 1 {
        assert(u.drop_last() =~= s.drop_last());
    } else {
        assert(find_name(s.drop_last(), name) == Some(k));
        assert(u.drop_last() =~= s.drop_last().update(k, (name, v)));
        lemma_find_update(s.drop_last(), k, v, name);
    }
}

/// `lookup` after a push: the first value stays first.
proof fn lemma_lookup_push(s: Fields, x: (Seq<u8>, Seq<u8>), name: Seq<u8>)
    ensures
        lookup(s.push(x), name) == keep(lookup(s, name), x.0 == name, x.1),
{
    lemma_find_push(s, x, name);
    lemma_find_bounds(s, name);
    if let Some(k) = find_name(s, name) {
        assert(s.push(x)[k] == s[k]);
    } else if x.0 == name {
        assert(s.push(x)[s.len() as int] == x);
    }
}

proof fn lemma_count_push(s: Fields, x: (Seq<u8>, Seq<u8>), name: Seq<u8>)
    ensures
        count_name(s.push(x), name) == count_name(s, name) + if x.0 == name {
            1nat
        } else {
            0nat
        },
{
    assert(s.push(x).drop_last() =~= s);
}

proof fn lemma_syntax_push(s: Fields, x: (Seq<u8>, Seq<u8>))
    ensures
        fields_syntax_ok(s.push(x)) == (fields_syntax_ok(s) && line_syntax_ok(x)),
{
    let t = s.push(x);
    assert forall|i: int| 0 <= i < s.len() implies #[trigger] t[i] == s[i] by {}
    assert(t[s.len() as int] == x);
    if fields_syntax_ok(t) {
        assert forall|i: int| 0 <= i < s.len() implies (request_pseudo((#[trigger] s[i]).0) || valid_field_name(
            s[i].0,
        )) && valid_field_value(s[i].1) by {
            assert(t[i] == s[i]);
        }
    }
    if fields_syntax_ok(s) && line_syntax_ok(x) {
        assert forall|i: int| 0 <= i < t.len() implies (request_pseudo((#[trigger] t[i]).0) || valid_field_name(
            t[i].0,
        )) && valid_field_value(t[i].1) by {
            if i < s.len() {
                assert(t[i] == s[i]);
            }
        }
    }
}

proof fn lemma_pf_push(s: Fields, x: (Seq<u8>, Seq<u8>))
    ensures
        pseudo_first(s.push(x)) == (pseudo_first(s) && !(has_reg(s) && is_pseudo(x.0))),
{
    let t = s.push(x);
    lemma_has_reg(s);
    assert forall|i: int| 0 <= i < s.len() implies #[trigger] t[i] == s[i] by {}
    assert(t[s.len() as int] == x);
    if pseudo_first(t) {
        assert forall|i: int, j: int| 0 <= i < j < s.len() && !is_pseudo((#[trigger] s[i]).0) implies !is_pseudo(
            (#[trigger] s[j]).0,
        ) by {
            assert(t[i] == s[i] && t[j] == s[j]);
        }
        if has_reg(s) {
            let i = choose|i: int| 0 <= i < s.len() && !is_pseudo((#[trigger] s[i]).0);
            assert(t[i] == s[i]);
            assert(!is_pseudo(t[s.len() as int].0));
        }
    }
    if pseudo_first(s) && !(has_reg(s) && is_pseudo(x.0)) {
        assert forall|i: int, j: int| 0 <= i < j < t.len() && !is_pseudo((#[trigger] t[i]).0) implies !is_pseudo(
            (#[trigger] t[j]).0,
        ) by {
            assert(t[i] == s[i]);
            if j < s.len() {
                assert(t[j] == s[j]);
            } else {
                assert(!is_pseudo(s[i].0));
            }
        }
    }
}

proof fn lemma_nconn_push(s: Fields, x: (Seq<u8>, Seq<u8>))
    ensures
        no_conn_fields(s.push(x)) == (no_conn_fields(s) && line_nconn_ok(x)),
{
    let t = s.push(x);
    assert forall|i: int| 0 <= i < s.len() implies #[trigger] t[i] == s[i] by {}
    assert(t[s.len() as int] == x);
    if no_conn_fields(t) {
        assert forall|i: int| 0 <= i < s.len() implies !conn_specific((#[trigger] s[i]).0) && (s[i].0 == lit_te()
            ==> s[i].1 == lit_trailers()) by {
            assert(t[i] == s[i]);
        }
    }
    if no_conn_fields(s) && line_nconn_ok(x) {
        assert forall|i: int| 0 <= i < t.len() implies !conn_specific((#[trigger] t[i]).0) && (t[i].0 == lit_te()
            ==> t[i].1 == lit_trailers()) by {
            if i < s.len() {
                assert(t[i] == s[i]);
            }
        }
    }
}

proof fn lemma_cl_push(s: Fields, x: (Seq<u8>, Seq<u8>))
    ensures
        cl_ok(s.push(x)) == (cl_ok(s) && (x.0 == lit_content_length() ==> cl_valid(x.1) && match lookup(
            s,
            lit_content_length(),
        ) {
            Some(c) => x.1 == c,
            None => true,
        })),
{
    let t = s.push(x);
    let cl = lit_content_length();
    lemma_lookup_push(s, x, cl);
    lemma_find_bounds(s, cl);
    assert forall|i: int| 0 <= i < s.len() implies #[trigger] t[i] == s[i] by {}
    assert(t[s.len() as int] == x);
    if cl_ok(t) {
        assert forall|i: int| 0 <= i < s.len() && (#[trigger] s[i]).0 == cl implies cl_valid(s[i].1) && lookup(
            s,
            cl,
        ) == Some(s[i].1) by {
            assert(t[i] == s[i]);
        }
        if x.0 == cl {
            assert(t[s.len() as int].0 == cl);
        }
    }
    if cl_ok(s) && (x.0 == cl ==> cl_valid(x.1) && match lookup(s, cl) {
        Some(c) => x.1 == c,
        None => true,
    }) {
        assert forall|i: int| 0 <= i < t.len() && (#[trigger] t[i]).0 == cl implies cl_valid(t[i].1) && lookup(
            t,
            cl,
        ) == Some(t[i].1) by {
            if i < s.len() {
                assert(t[i] == s[i]);
            }
        }
    }
}

proof fn lemma_tr_push(s: Fields, x: (Seq<u8>, Seq<u8>))
    ensures
        rfc_validate_trailers(s.push(x)) == (rfc_validate_trailers(s) && line_trailer_ok(x)),
{
    let t = s.push(x);
    assert forall|i: int| 0 <= i < s.len() implies #[trigger] t[i] == s[i] by {}
    assert(t[s.len() as int] == x);
    if rfc_validate_trailers(t) {
        assert forall|i: int| 0 <= i < s.len() implies !is_pseudo((#[trigger] s[i]).0) && valid_field_name(s[i].0)
            && valid_field_value(s[i].1) && !conn_specific(s[i].0) && s[i].0 != lit_te() by {
            assert(t[i] == s[i]);
        }
    }
    if rfc_validate_trailers(s) && line_trailer_ok(x) {
        assert forall|i: int| 0 <= i < t.len() implies !is_pseudo((#[trigger] t[i]).0) && valid_field_name(t[i].0)
            && valid_field_value(t[i].1) && !conn_specific(t[i].0) && t[i].0 != lit_te() by {
            if i < s.len() {
                assert(t[i] == s[i]);
            }
        }
    }
}

/// The merged list and its cookie position after one more line.
proof fn lemma_hdrs_push(h: Fields, x: (Seq<u8>, Seq<u8>))
    requires
        !is_pseudo(x.0),
    ensures
        hdrs_step(h, find_name(h, lit_cookie()), x) == merge_step(h, x),
        ck_step(h, find_name(h, lit_cookie()), x) == find_name(merge_step(h, x), lit_cookie()),
{
    let c = lit_cookie();
    lemma_find_bounds(h, c);
    lemma_find_push(h, x, c);
    if x.0 == c {
        if let Some(k) = find_name(h, c) {
            lemma_find_update(h, k, h[k].1 + lit_semi() + x.1, c);
        }
    }
}

/// Every count saturated at 2 by `count2`.
pub open spec fn min2(c: nat) -> nat {
    if c >= 2 {
        2
    } else {
        c
    }
}

/// The state after `f` is read off `f` by the whole-section specs.
pub open spec fn val_inv(s: ValS, f: Fields) -> bool {
    &&& s.syn == fields_syntax_ok(f)
    &&& s.reg == has_reg(f)
    &&& s.pf == pseudo_first(f)
    &&& s.nconn == no_conn_fields(f)
    &&& s.clok == cl_ok(f)
    &&& s.tr == rfc_validate_trailers(f)
    &&& s.c_method == min2(count_name(f, lit_method()))
    &&& s.c_scheme == min2(count_name(f, lit_scheme()))
    &&& s.c_authority == min2(count_name(f, lit_authority()))
    &&& s.c_path == min2(count_name(f, lit_path()))
    &&& s.c_host == min2(count_name(f, lit_host()))
    &&& s.method == lookup(f, lit_method())
    &&& s.scheme == lookup(f, lit_scheme())
    &&& s.authority == lookup(f, lit_authority())
    &&& s.path == lookup(f, lit_path())
    &&& s.host == lookup(f, lit_host())
    &&& s.cl == lookup(f, lit_content_length())
    &&& s.hdrs == request_headers(f)
    &&& s.ck == find_name(request_headers(f), lit_cookie())
}

/// One line keeps the invariant (the pre-state's invariant revealed, the post-state's from the push lemmas).
proof fn lemma_val_step(s: ValS, f: Fields, x: (Seq<u8>, Seq<u8>))
    requires
        val_inv(s, f),
    ensures
        val_inv(val_step(s, x), f.push(x)),
{
    let t = f.push(x);
    lemma_syntax_push(f, x);
    assert(t.drop_last() =~= f);
    lemma_pf_push(f, x);
    lemma_nconn_push(f, x);
    lemma_cl_push(f, x);
    lemma_tr_push(f, x);
    lemma_count_push(f, x, lit_method());
    lemma_count_push(f, x, lit_scheme());
    lemma_count_push(f, x, lit_authority());
    lemma_count_push(f, x, lit_path());
    lemma_count_push(f, x, lit_host());
    lemma_lookup_push(f, x, lit_method());
    lemma_lookup_push(f, x, lit_scheme());
    lemma_lookup_push(f, x, lit_authority());
    lemma_lookup_push(f, x, lit_path());
    lemma_lookup_push(f, x, lit_host());
    lemma_lookup_push(f, x, lit_content_length());
    if !is_pseudo(x.0) {
        lemma_hdrs_push(request_headers(f), x);
    }
}

pub proof fn lemma_val_inv(f: Fields)
    ensures
        val_inv(val_run(val_init(), f), f),
    decreases f.len(),
{
    if f.len() == 0 {
        assert(fields_syntax_ok(f) && pseudo_first(f) && no_conn_fields(f) && cl_ok(f) && rfc_validate_trailers(f));
    } else {
        lemma_val_inv(f.drop_last());
        lemma_val_step(val_run(val_init(), f.drop_last()), f.drop_last(), f.last());
        assert(f.drop_last().push(f.last()) =~= f);
    }
}

/// P10's request theorem: the fold's result is `rfc_validate_request`.
pub proof fn theorem_validate(f: Fields)
    ensures
        val_result(val_run(val_init(), f)) == rfc_validate_request(f),
{
    lemma_val_inv(f);
}

/// P10's trailer theorem.
pub proof fn theorem_trailers(f: Fields)
    ensures
        tr_result(val_run(val_init(), f)) == rfc_validate_trailers(f),
{
    lemma_val_inv(f);
}

/// The in-place merge fold is `request_headers`, and its cookie position is the merged list's first cookie.
pub proof fn theorem_headers_fold(f: Fields)
    ensures
        val_run(val_init(), f).hdrs == request_headers(f),
        val_run(val_init(), f).ck == find_name(request_headers(f), lit_cookie()),
{
    lemma_val_inv(f);
}

pub proof fn theorem_val_run_concat(s: ValS, a: Fields, b: Fields)
    ensures
        val_run(s, a + b) == val_run(val_run(s, a), b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        theorem_val_run_concat(s, a, b.drop_last());
    }
}

// =============================================================================
// 9b3 D5's join statement (copied here; deduplicated with 9b3's at Task 8's merge)
// =============================================================================

/// The regular lines of `f` in order, every cookie line after the first removed.
pub open spec fn regular_first_cookie(f: Fields) -> Fields
    decreases f.len(),
{
    if f.len() == 0 {
        Seq::empty()
    } else {
        let t = regular_first_cookie(f.drop_last());
        let x = f.last();
        if is_pseudo(x.0) || (x.0 == lit_cookie() && find_name(t, lit_cookie()) is Some) {
            t
        } else {
            t.push(x)
        }
    }
}

/// The `"; "`-join of the cookie values of `f` in order.
pub open spec fn cookie_join(f: Fields) -> Seq<u8>
    decreases f.len(),
{
    if f.len() == 0 {
        Seq::empty()
    } else {
        let j = cookie_join(f.drop_last());
        let x = f.last();
        if x.0 != lit_cookie() {
            j
        } else if find_name(f.drop_last(), lit_cookie()) is None {
            x.1
        } else {
            j + lit_semi() + x.1
        }
    }
}

/// A cookie line is kept in `regular_first_cookie` exactly when `f` has one.
proof fn lemma_first_cookie_kept(f: Fields)
    ensures
        (find_name(regular_first_cookie(f), lit_cookie()) is Some) == (find_name(f, lit_cookie()) is Some),
    decreases f.len(),
{
    if f.len() > 0 {
        let p = f.drop_last();
        let x = f.last();
        let t = regular_first_cookie(p);
        lemma_first_cookie_kept(p);
        lemma_find_push(t, x, lit_cookie());
        assert(p.push(x) =~= f);
        lemma_find_push(p, x, lit_cookie());
        assert(!is_pseudo(lit_cookie()));
    }
}

/// 9b3 D5: `request_headers(f)` is the regular lines in order with every cookie line after the first removed and
/// the first one's value replaced by the `"; "`-join of all cookie values.
pub proof fn lemma_headers_join(f: Fields)
    ensures
        request_headers(f) == match find_name(regular_first_cookie(f), lit_cookie()) {
            Some(k) => regular_first_cookie(f).update(k, (lit_cookie(), cookie_join(f))),
            None => regular_first_cookie(f),
        },
    decreases f.len(),
{
    if f.len() > 0 {
        let c = lit_cookie();
        let p = f.drop_last();
        let x = f.last();
        let r = regular_first_cookie(p);
        let j = cookie_join(p);
        let h = request_headers(p);
        lemma_headers_join(p);
        lemma_first_cookie_kept(p);
        lemma_find_bounds(r, c);
        lemma_find_bounds(h, c);
        lemma_find_push(r, x, c);
        lemma_find_push(h, x, c);
        assert(!is_pseudo(c));
        if !is_pseudo(x.0) {
            if x.0 != c {
                if let Some(k) = find_name(r, c) {
                    assert(r.push(x).update(k, (c, j)) =~= r.update(k, (c, j)).push(x));
                    lemma_find_update(r, k, j, c);
                }
            } else if let Some(k) = find_name(r, c) {
                lemma_find_update(r, k, j, c);
                assert(h[k].1 == j);
                assert(h.update(k, (c, h[k].1 + lit_semi() + x.1)) =~= r.update(k, (c, j + lit_semi() + x.1)));
            } else {
                assert(r.push(x).update(r.len() as int, (c, x.1)) =~= r.push(x));
            }
        }
    }
}

} // verus!

//! The ClientHello byte by byte (9b5 P3, P4, P5, spec half): a spec machine proved equal to `rfc_client_hello` at
//! the body's end and independent of how the bytes are split. Layered so no fn sees the whole grammar (plan
//! rulings): a vector cursor (widths 1-3), element machines, one body machine per recognized extension, the
//! extension list with D8's rules decided at each type, the extension block, the field layer, and the check order
//! over named inputs. An early-decided failure is a flag plus skip mode (D1); every decision reads bounded state.
use vstd::prelude::*;
#[allow(unused_imports)]
use vstd::map::*;
#[allow(unused_imports)]
use vstd::set::*;
// Used only in ghost code, which a plain `cargo build` erases.
#[allow(unused_imports)]
use crate::ch_ext::*;
#[allow(unused_imports)]
use crate::client_hello::*;
#[allow(unused_imports)]
use crate::codes::*;
#[allow(unused_imports)]
use crate::ext::*;
#[allow(unused_imports)]
use crate::negotiate::*;
#[allow(unused_imports)]
use crate::pl::*;
#[allow(unused_imports)]
use crate::server::*;

verus! {

// =============================================================================
// The configuration table (P5, D10) and CH1's kept view (P4, F5)
// =============================================================================

/// P5's table, a spec view: `d` the configuration's distinct signature schemes, sorted; per chain a mask over `d`;
/// the key schemes' bits.
pub struct CfgTable {
    pub d: Seq<u16>,
    pub chain_masks: Seq<u64>,
    pub key_bits: Seq<u64>,
}

/// CH1's typed fields that `spec_same_except_shares` compares (every one but `key_shares`).
pub struct ChKeptView {
    pub random: Seq<u8>,
    pub legacy_session_id: Seq<u8>,
    pub cipher_suites: Seq<u16>,
    pub versions: Seq<u16>,
    pub groups: Option<Seq<u16>>,
    pub sig_algs: Seq<u16>,
    pub sig_algs_cert: Option<Seq<u16>>,
    pub alpn: Option<Seq<Seq<u8>>>,
    pub server_name: Option<Seq<u8>>,
    pub transport_params: Seq<u8>,
}

/// What a body machine is started with: the table and CH1's view.
pub struct ChEnv {
    pub cfg: CfgTable,
    pub k: Option<ChKeptView>,
}

// =============================================================================
// Layer 1: the vector cursor (widths 1, 2, 3) and the uint16 list child
// =============================================================================

pub open spec fn mn(a: nat, b: nat) -> nat { if a < b { a } else { b } }

/// A `<floor..ceiling>` vector's cursor: bytes seen and the (partial) length read so far.
pub struct Vc { pub k: nat, pub n: nat }

pub open spec fn vc_init() -> Vc { Vc { k: 0, n: 0 } }

pub open spec fn vc_step(v: Vc, b: u8, w: nat) -> Vc {
    if v.k < w { Vc { k: v.k + 1, n: v.n * 256 + b as nat } } else { Vc { k: v.k + 1, n: v.n } }
}

pub open spec fn vc_run(v: Vc, q: Seq<u8>, w: nat) -> Vc
    decreases q.len(),
{
    if q.len() == 0 { v } else { vc_step(vc_run(v, q.drop_last(), w), q.last(), w) }
}

/// The next byte is content.
pub open spec fn vc_body(v: Vc, w: nat) -> bool { w <= v.k && v.k < w + v.n }

/// The vector is exactly complete.
pub open spec fn vc_done(v: Vc, w: nat) -> bool { v.k >= w && v.k == w + v.n }

/// What `vc_run(vc_init(), r, w)` has established about `r`.
pub open spec fn vc_inv(v: Vc, r: Seq<u8>, w: nat) -> bool {
    v.k == r.len() && v.n == be(r, mn(r.len(), w))
}

/// The content bytes of `r` so far (a vector of declared length `n`).
pub open spec fn vc_content(r: Seq<u8>, w: nat, n: nat) -> Seq<u8> {
    if r.len() < w { seq![] } else { r.subrange(w as int, mn(r.len(), w + n) as int) }
}

pub proof fn lemma_vc_step(v: Vc, r: Seq<u8>, b: u8, w: nat)
    requires vc_inv(v, r, w), 1 <= w <= 3,
    ensures
        vc_inv(vc_step(v, b, w), r.push(b), w),
        vc_step(v, b, w).n == v.n || v.k < w,
        vc_body(v, w) ==> vc_content(r.push(b), w, v.n) == vc_content(r, w, v.n).push(b),
        (v.k >= w && !vc_body(v, w)) ==> vc_content(r.push(b), w, v.n) == vc_content(r, w, v.n),
{
    let q = r.push(b);
    assert(forall|j: int| 0 <= j < r.len() ==> #[trigger] q[j] == r[j]);
    assert(q[r.len() as int] == b);
    if r.len() >= w {
        assert(be(q, w) == be(r, w));
        if vc_body(v, w) {
            assert(vc_content(q, w, v.n) =~= vc_content(r, w, v.n).push(b));
        } else {
            assert(vc_content(q, w, v.n) =~= vc_content(r, w, v.n));
        }
    }
}

pub proof fn lemma_vc_inv(r: Seq<u8>, w: nat)
    requires 1 <= w <= 3,
    ensures vc_inv(vc_run(vc_init(), r, w), r, w),
    decreases r.len(),
{
    if r.len() > 0 {
        lemma_vc_inv(r.drop_last(), w);
        lemma_vc_step(vc_run(vc_init(), r.drop_last(), w), r.drop_last(), r.last(), w);
        assert(r.drop_last().push(r.last()) =~= r);
    }
}

/// Step 1's theorem: the cursor decides `rfc_vec_exact` and its content.
pub proof fn theorem_vc(v: Vc, r: Seq<u8>, floor: nat, ceiling: nat)
    requires vc_inv(v, r, len_width(ceiling)),
    ensures
        rfc_vec_exact(r, floor, ceiling) == (if vc_done(v, len_width(ceiling)) && floor <= v.n <= ceiling {
            Some(vc_content(r, len_width(ceiling), v.n))
        } else {
            None::<Seq<u8>>
        }),
{
}

/// Step 1's sub-machine lemma: a child machine run on the cursor's content (`X_run(init, vc_content(..))`,
/// the child conjunct of ks_inv, sn_inv, xb_inv and ch_cur_inv) is run on `rfc_vec_exact(..)->0` when the vector
/// parses, and on `rfc_vec(..)->0` of any extension (lemma_vec_split).
pub proof fn lemma_vc_consumed(v: Vc, r: Seq<u8>, floor: nat, ceiling: nat)
    requires vc_inv(v, r, len_width(ceiling)), rfc_vec_exact(r, floor, ceiling) is Some,
    ensures
        vc_done(v, len_width(ceiling)),
        vc_content(r, len_width(ceiling), v.n) == rfc_vec_exact(r, floor, ceiling)->Some_0,
        forall|t: Seq<u8>| #[trigger] rfc_vec(r + t, floor, ceiling) == Some((vc_content(r, len_width(ceiling), v.n), t)),
{
    theorem_vc(v, r, floor, ceiling);
    assert forall|t: Seq<u8>| #[trigger] rfc_vec(r + t, floor, ceiling) == Some((vc_content(r, len_width(ceiling), v.n), t)) by {
        lemma_vec_split(r, t, floor, ceiling);
    }
}

/// A complete vector followed by anything: `rfc_vec` returns its content and the rest.
pub proof fn lemma_vec_split(a: Seq<u8>, t: Seq<u8>, floor: nat, ceiling: nat)
    requires rfc_vec_exact(a, floor, ceiling) is Some,
    ensures rfc_vec(a + t, floor, ceiling) == Some((rfc_vec_exact(a, floor, ceiling)->Some_0, t)),
{
    let w = len_width(ceiling);
    let q = a + t;
    assert(forall|j: int| 0 <= j < a.len() ==> #[trigger] q[j] == a[j]);
    assert(be(q, w) == be(a, w));
    let n = be(a, w);
    assert(q.subrange(w as int, (w + n) as int) =~= a.subrange(w as int, (w + n) as int));
    assert(q.skip((w + n) as int) =~= t);
}

/// `rfc_vec` of a prefix that parses is unchanged by appending.
pub proof fn lemma_vec_append(a: Seq<u8>, t: Seq<u8>, floor: nat, ceiling: nat)
    requires rfc_vec(a, floor, ceiling) is Some,
    ensures rfc_vec(a + t, floor, ceiling) == Some((rfc_vec(a, floor, ceiling)->Some_0.0, rfc_vec(a, floor, ceiling)->Some_0.1 + t)),
{
    let w = len_width(ceiling);
    let q = a + t;
    assert(forall|j: int| 0 <= j < a.len() ==> #[trigger] q[j] == a[j]);
    assert(be(q, w) == be(a, w));
    let n = be(a, w);
    assert(q.subrange(w as int, (w + n) as int) =~= a.subrange(w as int, (w + n) as int));
    assert(q.skip((w + n) as int) =~= a.skip((w + n) as int) + t);
}

/// A header whose length is out of range fails whatever follows.
pub proof fn lemma_vec_bad_hdr(a: Seq<u8>, t: Seq<u8>, floor: nat, ceiling: nat)
    requires a.len() >= len_width(ceiling), !(floor <= be(a, len_width(ceiling)) <= ceiling),
    ensures rfc_vec(a + t, floor, ceiling) is None,
{
    let q = a + t;
    assert(forall|j: int| 0 <= j < a.len() ==> #[trigger] q[j] == a[j]);
    assert(be(q, len_width(ceiling)) == be(a, len_width(ceiling)));
}

pub proof fn theorem_vc_run_concat(v: Vc, a: Seq<u8>, b: Seq<u8>, w: nat)
    ensures vc_run(vc_run(v, a, w), b, w) == vc_run(v, a + b, w),
    decreases b.len(),
{
    if b.len() == 0 { assert(a + b =~= a); } else {
        theorem_vc_run_concat(v, a, b.drop_last(), w);
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

// ---- the uint16 list child ----

pub struct U16 { pub odd: bool, pub hi: u8, pub list: Seq<u16> }

pub open spec fn u16_init() -> U16 { U16 { odd: false, hi: 0, list: seq![] } }

pub open spec fn u16_step(s: U16, b: u8) -> U16 {
    if !s.odd { U16 { odd: true, hi: b, ..s } }
    else { U16 { odd: false, list: s.list.push((s.hi as nat * 256 + b as nat) as u16), ..s } }
}

pub open spec fn u16_run(s: U16, q: Seq<u8>) -> U16
    decreases q.len(),
{
    if q.len() == 0 { s } else { u16_step(u16_run(s, q.drop_last()), q.last()) }
}

pub open spec fn u16_result(s: U16) -> Option<Seq<u16>> { if s.odd { None } else { Some(s.list) } }

pub open spec fn u16_inv(s: U16, c: Seq<u8>) -> bool {
    &&& s.odd == (c.len() % 2 == 1)
    &&& s.list.len() == c.len() / 2
    &&& forall|i: int| 0 <= i < s.list.len() ==> #[trigger] s.list[i] == be(c.skip(2 * i), 2) as u16
    &&& s.odd ==> s.hi == c.last()
}

pub proof fn lemma_u16_inv(c: Seq<u8>)
    ensures u16_inv(u16_run(u16_init(), c), c),
    decreases c.len(),
{
    if c.len() > 0 {
        let p = c.drop_last();
        lemma_u16_inv(p);
        let s = u16_run(u16_init(), p);
        let t = u16_run(u16_init(), c);
        assert(forall|j: int| 0 <= j < p.len() ==> #[trigger] p[j] == c[j]);
        assert forall|i: int| 0 <= i < s.list.len() implies #[trigger] s.list[i] == be(c.skip(2 * i), 2) as u16 by {
            assert(c.skip(2 * i)[0] == p.skip(2 * i)[0]);
            assert(c.skip(2 * i)[1] == p.skip(2 * i)[1]);
        }
        if s.odd {
            let i = s.list.len() as int;
            assert(c.skip(2 * i)[0] == c[2 * i]);
            assert(c.skip(2 * i)[1] == c[2 * i + 1]);
            assert forall|j: int| 0 <= j < t.list.len() implies #[trigger] t.list[j] == be(c.skip(2 * j), 2) as u16 by {
                if j < i { assert(t.list[j] == s.list[j]); }
            }
        }
    }
}

pub proof fn theorem_u16(c: Seq<u8>)
    ensures
        u16_result(u16_run(u16_init(), c)) == rfc_u16_list(c),
        u16_run(u16_init(), c).odd == (c.len() % 2 == 1),
{
    lemma_u16_inv(c);
    let s = u16_run(u16_init(), c);
    if !s.odd {
        let l = rfc_u16_list(c)->Some_0;
        assert(l =~= s.list);
    }
}

pub proof fn theorem_u16_run_concat(s: U16, a: Seq<u8>, b: Seq<u8>)
    ensures u16_run(u16_run(s, a), b) == u16_run(s, a + b),
    decreases b.len(),
{
    if b.len() == 0 { assert(a + b =~= a); } else {
        theorem_u16_run_concat(s, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

// =============================================================================
// Layer 2d: folds over completed elements: the CH1 compare (P4) and a u16 list's summaries (P5)
// =============================================================================

/// `p.push(x)` contains `y` iff `p` does or `x == y`.
pub proof fn lemma_contains_push<T>(p: Seq<T>, x: T, y: T)
    ensures
        p.push(x).contains(y) == (p.contains(y) || x == y),
{
    let q = p.push(x);
    if p.contains(y) {
        let j = choose|j: int| 0 <= j < p.len() && p[j] == y;
        assert(q[j] == p[j]);
    }
    if x == y {
        assert(q[p.len() as int] == x);
    }
    if q.contains(y) {
        let j = choose|j: int| 0 <= j < q.len() && q[j] == y;
        if j < p.len() {
            assert(p[j] == q[j]);
        }
    }
}

/// A compare against CH1's field, one element at a time: elements seen and a mismatch so far.
pub struct Cm {
    pub n: nat,
    pub mm: bool,
}

pub open spec fn cm_init() -> Cm {
    Cm { n: 0, mm: false }
}

pub open spec fn cm_add<T>(r: Seq<T>, c: Cm, x: T) -> Cm {
    Cm { n: c.n + 1, mm: c.mm || c.n >= r.len() || r[c.n as int] != x }
}

pub open spec fn cm_fold<T>(r: Seq<T>, l: Seq<T>) -> Cm
    decreases l.len(),
{
    if l.len() == 0 {
        cm_init()
    } else {
        cm_add(r, cm_fold(r, l.drop_last()), l.last())
    }
}

/// The compared sequence differs from `r`.
pub open spec fn cm_ne<T>(r: Seq<T>, c: Cm) -> bool {
    c.mm || c.n != r.len()
}

pub proof fn lemma_cm_push<T>(r: Seq<T>, l: Seq<T>, x: T)
    ensures
        cm_fold(r, l.push(x)) == cm_add(r, cm_fold(r, l), x),
{
    assert(l.push(x).drop_last() =~= l);
}

proof fn lemma_cm_mm<T>(r: Seq<T>, l: Seq<T>)
    ensures
        cm_fold(r, l).n == l.len(),
        cm_fold(r, l).mm == exists|j: int| 0 <= j < l.len() && (j >= r.len() || r[j] != #[trigger] l[j]),
    decreases l.len(),
{
    if l.len() > 0 {
        let p = l.drop_last();
        let n = p.len() as int;
        lemma_cm_mm(r, p);
        assert(forall|j: int| 0 <= j < p.len() ==> #[trigger] p[j] == l[j]);
        if exists|j: int| 0 <= j < l.len() && (j >= r.len() || r[j] != #[trigger] l[j]) {
            let j = choose|j: int| 0 <= j < l.len() && (j >= r.len() || r[j] != #[trigger] l[j]);
            if j < n {
                assert(p[j] == l[j]);
            }
        }
        if exists|j: int| 0 <= j < p.len() && (j >= r.len() || r[j] != #[trigger] p[j]) {
            let j = choose|j: int| 0 <= j < p.len() && (j >= r.len() || r[j] != #[trigger] p[j]);
            assert(l[j] == p[j]);
        }
        if n >= r.len() || r[n] != l.last() {
            assert(l[n] == l.last());
        }
    }
}

/// The fold's compare decides `l != r`.
pub proof fn lemma_cm_ne<T>(r: Seq<T>, l: Seq<T>)
    ensures
        cm_ne(r, cm_fold(r, l)) == (l != r),
{
    lemma_cm_mm(r, l);
    if l.len() == r.len() {
        if l != r {
            assert(!(l =~= r));
            let j = choose|j: int| 0 <= j < l.len() && l[j] != r[j];
            assert(j >= r.len() || r[j] != l[j]);
        } else {
            assert(forall|j: int| 0 <= j < l.len() ==> !(j >= r.len() || r[j] != #[trigger] l[j]));
        }
    }
}

/// The first index of `x` in `d`.
pub open spec fn idx16(d: Seq<u16>, x: u16) -> Option<nat>
    decreases d.len(),
{
    if d.len() == 0 {
        None
    } else if idx16(d.drop_last(), x) is Some {
        idx16(d.drop_last(), x)
    } else if d.last() == x {
        Some((d.len() - 1) as nat)
    } else {
        None
    }
}

/// P5's table is sorted, distinct and at most 64 long (Task 15's binary search finds `idx16`).
pub open spec fn d_ok(d: Seq<u16>) -> bool {
    d.len() <= 64 && forall|i: int, j: int| 0 <= i < j < d.len() ==> d[i] < d[j]
}

/// Bit `i` of a mask.
pub open spec fn bit(m: u64, i: nat) -> bool {
    i < 64 && (m >> (i as u64)) & 1 == 1
}

pub open spec fn mask_add(d: Seq<u16>, m: u64, x: u16) -> u64 {
    match idx16(d, x) {
        Some(i) => if i < 64 {
            m | (1u64 << (i as u64))
        } else {
            m
        },
        None => m,
    }
}

pub proof fn lemma_idx16(d: Seq<u16>, x: u16)
    ensures
        idx16(d, x) matches Some(i) ==> i < d.len() && d[i as int] == x,
        idx16(d, x) is None ==> forall|j: int| 0 <= j < d.len() ==> #[trigger] d[j] != x,
    decreases d.len(),
{
    if d.len() > 0 {
        let p = d.drop_last();
        lemma_idx16(p, x);
        assert(forall|j: int| 0 <= j < p.len() ==> #[trigger] p[j] == d[j]);
        if idx16(d, x) is None {
            assert forall|j: int| 0 <= j < d.len() implies #[trigger] d[j] != x by {
                if j < p.len() {
                    assert(p[j] == d[j]);
                }
            }
        }
    }
}

pub proof fn lemma_bit_or(m: u64, i: u64, j: u64)
    by (bit_vector)
    requires
        i < 64,
        j < 64,
    ensures
        ((m | (1u64 << i)) >> j) & 1 == (if i == j {
            1u64
        } else {
            (m >> j) & 1
        }),
{
}

pub proof fn lemma_bit_zero(j: u64)
    by (bit_vector)
    ensures
        (0u64 >> j) & 1 == 0,
{
}

pub proof fn lemma_mask_add(d: Seq<u16>, m: u64, x: u16, i: nat)
    requires
        d_ok(d),
        i < d.len(),
    ensures
        bit(mask_add(d, m, x), i) == (bit(m, i) || x == d[i as int]),
{
    lemma_idx16(d, x);
    if let Some(j) = idx16(d, x) {
        lemma_bit_or(m, j as u64, i as u64);
        if j != i {
            if j < i {
                assert(d[j as int] < d[i as int]);
            } else {
                assert(d[i as int] < d[j as int]);
            }
        }
    }
}

/// What a u16 list body looks for: `tgt` (one bit), the table `d` (a mask), and CH1's list `r` (the compare).
pub struct LP {
    pub tgt: u16,
    pub d: Seq<u16>,
    pub r: Seq<u16>,
}

/// A u16 list's summaries so far.
pub struct LSum {
    pub hit: bool,
    pub mask: u64,
    pub cm: Cm,
}

pub open spec fn lsum_init() -> LSum {
    LSum { hit: false, mask: 0, cm: cm_init() }
}

pub open spec fn lsum_add(p: LP, s: LSum, x: u16) -> LSum {
    LSum { hit: s.hit || x == p.tgt, mask: mask_add(p.d, s.mask, x), cm: cm_add(p.r, s.cm, x) }
}

pub open spec fn lsum_fold(p: LP, l: Seq<u16>) -> LSum
    decreases l.len(),
{
    if l.len() == 0 {
        lsum_init()
    } else {
        lsum_add(p, lsum_fold(p, l.drop_last()), l.last())
    }
}

pub proof fn lemma_lsum_push(p: LP, l: Seq<u16>, x: u16)
    ensures
        lsum_fold(p, l.push(x)) == lsum_add(p, lsum_fold(p, l), x),
{
    assert(l.push(x).drop_last() =~= l);
}

/// The summaries are the list's `contains` and its compare.
pub proof fn lemma_lsum(p: LP, l: Seq<u16>)
    ensures
        lsum_fold(p, l).hit == l.contains(p.tgt),
        lsum_fold(p, l).cm == cm_fold(p.r, l),
        d_ok(p.d) ==> forall|i: nat| i < p.d.len() ==> #[trigger] bit(lsum_fold(p, l).mask, i) == l.contains(
            p.d[i as int],
        ),
    decreases l.len(),
{
    if l.len() == 0 {
        assert forall|i: nat| i < p.d.len() && d_ok(p.d) implies #[trigger] bit(lsum_fold(p, l).mask, i)
            == l.contains(p.d[i as int]) by {
            lemma_bit_zero(i as u64);
        }
    } else {
        let q = l.drop_last();
        let x = l.last();
        lemma_lsum(p, q);
        assert(q.push(x) =~= l);
        lemma_contains_push(q, x, p.tgt);
        if d_ok(p.d) {
            assert forall|i: nat| i < p.d.len() implies #[trigger] bit(lsum_fold(p, l).mask, i) == l.contains(
                p.d[i as int],
            ) by {
                lemma_mask_add(p.d, lsum_fold(p, q).mask, x, i);
                lemma_contains_push(q, x, p.d[i as int]);
            }
        }
    }
}

// =============================================================================
// Layer 2e: the nine other bodies. The u16 vectors (supported_groups, signature_algorithms twice,
// supported_versions) share one machine; psk_key_exchange_modes and cookie are a cursor; early_data counts;
// alpn and pre_shared_key run an entry-list machine; quic_transport_parameters keeps its bytes.
// =============================================================================

/// `u16 x<2..ce>`: the cursor, the u16 child on its content, and the summaries of the completed elements.
pub struct L16S {
    pub p: LP,
    pub v: Vc,
    pub u: U16,
    pub sm: LSum,
}

pub open spec fn l16_init(p: LP) -> L16S {
    L16S { p, v: vc_init(), u: u16_init(), sm: lsum_init() }
}

pub open spec fn l16_step(w: nat, s: L16S, b: u8) -> L16S {
    if vc_body(s.v, w) {
        L16S {
            v: vc_step(s.v, b, w),
            u: u16_step(s.u, b),
            sm: if s.u.odd {
                lsum_add(s.p, s.sm, (s.u.hi as nat * 256 + b as nat) as u16)
            } else {
                s.sm
            },
            ..s
        }
    } else {
        L16S { v: vc_step(s.v, b, w), ..s }
    }
}

pub open spec fn l16_run(w: nat, s: L16S, q: Seq<u8>) -> L16S
    decreases q.len(),
{
    if q.len() == 0 {
        s
    } else {
        l16_step(w, l16_run(w, s, q.drop_last()), q.last())
    }
}

pub open spec fn l16_result(fl: nat, ce: nat, s: L16S) -> Option<Seq<u16>> {
    if vc_done(s.v, len_width(ce)) && fl <= s.v.n && s.v.n <= ce && !s.u.odd {
        Some(s.u.list)
    } else {
        None
    }
}

pub open spec fn l16_inv(w: nat, p: LP, s: L16S, q: Seq<u8>) -> bool {
    &&& s.p == p
    &&& vc_inv(s.v, q, w)
    &&& s.u == u16_run(u16_init(), vc_content(q, w, s.v.n))
    &&& s.sm == lsum_fold(p, s.u.list)
}

proof fn lemma_l16_inv(w: nat, p: LP, q: Seq<u8>)
    requires
        1 <= w <= 3,
    ensures
        l16_inv(w, p, l16_run(w, l16_init(p), q), q),
    decreases q.len(),
{
    if q.len() > 0 {
        let r = q.drop_last();
        let b = q.last();
        lemma_l16_inv(w, p, r);
        let s = l16_run(w, l16_init(p), r);
        lemma_vc_step(s.v, r, b, w);
        assert(r.push(b) =~= q);
        if vc_body(s.v, w) {
            let c = vc_content(r, w, s.v.n);
            assert(c.push(b).drop_last() =~= c);
            if s.u.odd {
                lemma_lsum_push(p, s.u.list, (s.u.hi as nat * 256 + b as nat) as u16);
            }
        } else if r.len() < w {
            assert(vc_content(q, w, l16_run(w, l16_init(p), q).v.n) =~= vc_content(r, w, s.v.n));
        }
    }
}

/// A u16 vector body's theorem: the machine decides `rfc_u16_vec`, and its summaries are the list's folds.
pub proof fn theorem_l16(p: LP, d: Seq<u8>, fl: nat, ce: nat)
    requires
        1 <= len_width(ce) <= 2,
    ensures
        l16_result(fl, ce, l16_run(len_width(ce), l16_init(p), d)) == rfc_u16_vec(d, fl, ce),
        l16_run(len_width(ce), l16_init(p), d).p == p,
        l16_run(len_width(ce), l16_init(p), d).sm == lsum_fold(p, l16_run(len_width(ce), l16_init(p), d).u.list),
{
    let w = len_width(ce);
    lemma_l16_inv(w, p, d);
    let s = l16_run(w, l16_init(p), d);
    theorem_vc(s.v, d, fl, ce);
    if vc_done(s.v, w) {
        theorem_u16(vc_content(d, w, s.v.n));
    }
}

pub proof fn theorem_l16_run_concat(w: nat, s: L16S, a: Seq<u8>, b: Seq<u8>)
    ensures
        l16_run(w, l16_run(w, s, a), b) == l16_run(w, s, a + b),
    decreases b.len(),
{
    hide(l16_step);
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        theorem_l16_run_concat(w, s, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

/// cookie: `opaque cookie<1..2^16-1>`, decided by the cursor alone.
pub open spec fn ck_ok(v: Vc) -> bool {
    vc_done(v, 2) && 1 <= v.n && v.n <= 0xffff
}

pub proof fn theorem_ck(d: Seq<u8>)
    ensures
        ck_ok(vc_run(vc_init(), d, 2)) == rfc_cookie_ok(d),
{
    lemma_vc_inv(d, 2);
    theorem_vc(vc_run(vc_init(), d, 2), d, 1, 0xffff);
}

/// psk_key_exchange_modes: `PskKeyExchangeMode ke_modes<1..255>`, the cursor and the content.
pub struct PmS {
    pub v: Vc,
    pub raw: Seq<u8>,
}

pub open spec fn pm_init() -> PmS {
    PmS { v: vc_init(), raw: seq![] }
}

pub open spec fn pm_step(s: PmS, b: u8) -> PmS {
    PmS { v: vc_step(s.v, b, 1), raw: if vc_body(s.v, 1) { s.raw.push(b) } else { s.raw } }
}

pub open spec fn pm_run(s: PmS, q: Seq<u8>) -> PmS
    decreases q.len(),
{
    if q.len() == 0 {
        s
    } else {
        pm_step(pm_run(s, q.drop_last()), q.last())
    }
}

pub open spec fn pm_result(s: PmS) -> Option<Seq<u8>> {
    if vc_done(s.v, 1) && 1 <= s.v.n && s.v.n <= 255 {
        Some(s.raw)
    } else {
        None
    }
}

proof fn lemma_pm_inv(q: Seq<u8>)
    ensures
        vc_inv(pm_run(pm_init(), q).v, q, 1),
        pm_run(pm_init(), q).raw == vc_content(q, 1, pm_run(pm_init(), q).v.n),
    decreases q.len(),
{
    if q.len() > 0 {
        let r = q.drop_last();
        let b = q.last();
        lemma_pm_inv(r);
        let s = pm_run(pm_init(), r);
        lemma_vc_step(s.v, r, b, 1);
        assert(r.push(b) =~= q);
        if !vc_body(s.v, 1) && r.len() < 1 {
            assert(vc_content(q, 1, pm_run(pm_init(), q).v.n) =~= vc_content(r, 1, s.v.n));
        }
    }
}

pub proof fn theorem_pm(d: Seq<u8>)
    ensures
        pm_result(pm_run(pm_init(), d)) == rfc_psk_modes(d),
{
    lemma_pm_inv(d);
    theorem_vc(pm_run(pm_init(), d).v, d, 1, 255);
}

pub proof fn theorem_pm_run_concat(s: PmS, a: Seq<u8>, b: Seq<u8>)
    ensures
        pm_run(pm_run(s, a), b) == pm_run(s, a + b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        theorem_pm_run_concat(s, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

/// early_data: any byte at all fails (`rfc_early_data_ok` is an empty body).
pub open spec fn ed_run(s: bool, q: Seq<u8>) -> bool
    decreases q.len(),
{
    if q.len() == 0 {
        s
    } else {
        true
    }
}

pub proof fn theorem_ed(d: Seq<u8>)
    ensures
        !ed_run(false, d) == rfc_early_data_ok(d),
{
}

/// quic_transport_parameters: its bytes (O2) and the compare against CH1's.
pub struct TpB {
    pub raw: Seq<u8>,
    pub rf: Seq<u8>,
    pub cm: Cm,
}

pub open spec fn tp_init(rf: Seq<u8>) -> TpB {
    TpB { raw: seq![], rf, cm: cm_init() }
}

pub open spec fn tp_step(s: TpB, b: u8) -> TpB {
    TpB { raw: s.raw.push(b), cm: cm_add(s.rf, s.cm, b), ..s }
}

pub open spec fn tp_run(s: TpB, q: Seq<u8>) -> TpB
    decreases q.len(),
{
    if q.len() == 0 {
        s
    } else {
        tp_step(tp_run(s, q.drop_last()), q.last())
    }
}

pub proof fn theorem_tp(rf: Seq<u8>, q: Seq<u8>)
    ensures
        tp_run(tp_init(rf), q) == (TpB { raw: q, rf, cm: cm_fold(rf, q) }),
    decreases q.len(),
{
    if q.len() == 0 {
        assert(q =~= Seq::<u8>::empty());
    } else {
        theorem_tp(rf, q.drop_last());
        assert(q.drop_last().push(q.last()) =~= q);
    }
}

// ---- the entry-list machine: `opaque<fl..ce>` entries, each followed by `tr` bytes ----

/// The grammar: the entry bounds, the bytes after each entry, and the entry the hit bit looks for.
pub struct VP {
    pub fl: nat,
    pub ce: nat,
    pub tr: nat,
    pub tg: Seq<u8>,
}

/// `rfc_vecs_ok`'s recursion, returning the entries.
pub open spec fn vl_spec(b: Seq<u8>, p: VP) -> Option<Seq<Seq<u8>>>
    decreases b.len(),
{
    if b.len() == 0 {
        Some(seq![])
    } else {
        match rfc_vec(b, p.fl, p.ce) {
            None => None,
            Some((x, rest)) => if rest.len() >= p.tr {
                match vl_spec(rest.skip(p.tr as int), p) {
                    None => None,
                    Some(t) => Some(seq![x] + t),
                }
            } else {
                None
            },
        }
    }
}

pub proof fn lemma_vl_spec_ok(b: Seq<u8>, p: VP)
    ensures
        (vl_spec(b, p) is Some) == rfc_vecs_ok(b, p.fl, p.ce, p.tr),
    decreases b.len(),
{
    if b.len() > 0 {
        if let Some((x, rest)) = rfc_vec(b, p.fl, p.ce) {
            if rest.len() >= p.tr {
                lemma_vl_spec_ok(rest.skip(p.tr as int), p);
            }
        }
    }
}

pub proof fn lemma_vl_spec_list(b: Seq<u8>, p: VP)
    requires
        p.tr == 0,
    ensures
        vl_spec(b, p) == rfc_vec_list(b, p.fl, p.ce),
    decreases b.len(),
{
    if b.len() > 0 {
        if let Some((x, rest)) = rfc_vec(b, p.fl, p.ce) {
            assert(rest.skip(0) =~= rest);
            lemma_vl_spec_list(rest, p);
        }
    }
}

/// The entry cursor, the current entry (ghost payload), the entries so far (ghost payload), the hit bit, `d`
/// (ghost) where the current entry starts, and `bad` (skip mode: a length out of range, decided at the length).
pub struct VlL {
    pub v: Vc,
    pub nm: Seq<u8>,
    pub list: Seq<Seq<u8>>,
    pub hit: bool,
    pub d: nat,
    pub bad: bool,
}

pub open spec fn vl_init() -> VlL {
    VlL { v: vc_init(), nm: seq![], list: seq![], hit: false, d: 0, bad: false }
}

pub open spec fn vl_step(p: VP, s: VlL, b: u8) -> VlL {
    if s.bad {
        s
    } else {
        let w = len_width(p.ce);
        let v2 = vc_step(s.v, b, w);
        let nm2 = if vc_body(s.v, w) { s.nm.push(b) } else { s.nm };
        if v2.k == w && !(p.fl <= v2.n && v2.n <= p.ce) {
            VlL { bad: true, ..s }
        } else if v2.k >= w && v2.k == w + v2.n + p.tr {
            VlL {
                v: vc_init(),
                nm: seq![],
                list: s.list.push(nm2),
                hit: s.hit || nm2 == p.tg,
                d: s.d + v2.k,
                bad: false,
            }
        } else {
            VlL { v: v2, nm: nm2, ..s }
        }
    }
}

pub open spec fn vl_run(p: VP, s: VlL, q: Seq<u8>) -> VlL
    decreases q.len(),
{
    if q.len() == 0 {
        s
    } else {
        vl_step(p, vl_run(p, s, q.drop_last()), q.last())
    }
}

pub open spec fn vl_ok(s: VlL) -> bool {
    !s.bad && s.v.k == 0
}

#[verifier::opaque]
pub open spec fn vl_inv(p: VP, s: VlL, q: Seq<u8>) -> bool {
    let w = len_width(p.ce);
    let r = q.skip(s.d as int);
    &&& s.d <= q.len()
    &&& vl_spec(q.take(s.d as int), p) == Some(s.list)
    &&& s.hit == s.list.contains(p.tg)
    &&& !s.bad ==> {
        &&& vc_inv(s.v, r, w)
        &&& !(s.v.k >= w && s.v.k >= w + s.v.n + p.tr)
        &&& s.v.k >= w ==> p.fl <= s.v.n && s.v.n <= p.ce
        &&& s.nm == vc_content(r, w, s.v.n)
    }
    &&& s.bad ==> r.len() >= w && !(p.fl <= be(r, w) && be(r, w) <= p.ce)
}

pub proof fn lemma_vl_append(a: Seq<u8>, t: Seq<u8>, p: VP)
    requires
        vl_spec(a, p) is Some,
    ensures
        vl_spec(a + t, p) == (match vl_spec(t, p) {
            None => None,
            Some(lt) => Some(vl_spec(a, p)->Some_0 + lt),
        }),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + t =~= t);
        if let Some(lt) = vl_spec(t, p) {
            assert(vl_spec(a, p)->Some_0 + lt =~= lt);
        }
    } else {
        let (x, rest) = rfc_vec(a, p.fl, p.ce)->Some_0;
        lemma_vec_append(a, t, p.fl, p.ce);
        assert((rest + t).skip(p.tr as int) =~= rest.skip(p.tr as int) + t);
        lemma_vl_append(rest.skip(p.tr as int), t, p);
        if let Some(lt) = vl_spec(t, p) {
            let tl = vl_spec(rest.skip(p.tr as int), p)->Some_0;
            assert(seq![x] + (tl + lt) =~= (seq![x] + tl) + lt);
        }
    }
}

/// One whole entry.
proof fn lemma_vl_one(p: VP, v: Vc, r: Seq<u8>)
    requires
        vc_inv(v, r, len_width(p.ce)),
        v.k >= len_width(p.ce),
        v.k == len_width(p.ce) + v.n + p.tr,
        p.fl <= v.n <= p.ce,
    ensures
        vl_spec(r, p) == Some(seq![vc_content(r, len_width(p.ce), v.n)]),
{
    let w = len_width(p.ce);
    let x = r.subrange(w as int, (w + v.n) as int);
    let rest = r.skip((w + v.n) as int);
    assert(rfc_vec(r, p.fl, p.ce) == Some((x, rest)));
    assert(rest.skip(p.tr as int) =~= Seq::<u8>::empty());
    assert(vl_spec(rest.skip(p.tr as int), p) == Some(Seq::<Seq<u8>>::empty()));
    assert(seq![x] + Seq::<Seq<u8>>::empty() =~= seq![x]);
}

proof fn lemma_vl_step_bad(p: VP, s: VlL, q: Seq<u8>, b: u8)
    requires
        vl_inv(p, s, q),
        s.bad,
    ensures
        vl_inv(p, vl_step(p, s, b), q.push(b)),
{
    reveal(vl_inv);
    let w = len_width(p.ce);
    let q2 = q.push(b);
    let r = q.skip(s.d as int);
    assert(q2.take(s.d as int) =~= q.take(s.d as int));
    assert(q2.skip(s.d as int) =~= r.push(b));
    assert(forall|j: int| 0 <= j < r.len() ==> #[trigger] r.push(b)[j] == r[j]);
    assert(be(r.push(b), w) == be(r, w));
}

/// A completed entry extends the parsed list.
proof fn lemma_vl_done_list(p: VP, q: Seq<u8>, d: nat, v2: Vc, b: u8)
    requires
        d <= q.len(),
        vl_spec(q.take(d as int), p) is Some,
        vc_inv(v2, q.skip(d as int).push(b), len_width(p.ce)),
        v2.k >= len_width(p.ce),
        v2.k == len_width(p.ce) + v2.n + p.tr,
        p.fl <= v2.n <= p.ce,
    ensures
        ({
            let nm = vc_content(q.skip(d as int).push(b), len_width(p.ce), v2.n);
            &&& d + v2.k == q.len() + 1
            &&& vl_spec(q.push(b), p) == Some(vl_spec(q.take(d as int), p)->Some_0.push(nm))
        }),
{
    let w = len_width(p.ce);
    let q2 = q.push(b);
    let r2 = q.skip(d as int).push(b);
    let l = vl_spec(q.take(d as int), p)->Some_0;
    lemma_vl_one(p, v2, r2);
    lemma_vl_append(q.take(d as int), r2, p);
    assert(q.take(d as int) + r2 =~= q2);
    let nm = vc_content(r2, w, v2.n);
    assert(l + seq![nm] =~= l.push(nm));
}

/// The invariant at an entry boundary.
proof fn lemma_vl_idle(p: VP, t: VlL, q: Seq<u8>)
    requires
        t.v == vc_init(),
        t.nm == Seq::<u8>::empty(),
        t.d == q.len(),
        !t.bad,
        vl_spec(q, p) == Some(t.list),
        t.hit == t.list.contains(p.tg),
    ensures
        vl_inv(p, t, q),
{
    reveal(vl_inv);
    assert(q.take(q.len() as int) =~= q);
    assert(q.skip(q.len() as int) =~= Seq::<u8>::empty());
}

proof fn lemma_vl_step_done(p: VP, s: VlL, q: Seq<u8>, b: u8)
    requires
        vl_inv(p, s, q),
        !s.bad,
        !(vc_step(s.v, b, len_width(p.ce)).k == len_width(p.ce) && !(p.fl <= vc_step(s.v, b, len_width(p.ce)).n
            && vc_step(s.v, b, len_width(p.ce)).n <= p.ce)),
        vc_step(s.v, b, len_width(p.ce)).k >= len_width(p.ce),
        vc_step(s.v, b, len_width(p.ce)).k == len_width(p.ce) + vc_step(s.v, b, len_width(p.ce)).n + p.tr,
    ensures
        vl_inv(p, vl_step(p, s, b), q.push(b)),
{
    reveal(vl_inv);
    let w = len_width(p.ce);
    let r = q.skip(s.d as int);
    let v2 = vc_step(s.v, b, w);
    lemma_vc_step(s.v, r, b, w);
    let c = vc_content(r, w, s.v.n);
    let nm2 = if vc_body(s.v, w) { s.nm.push(b) } else { s.nm };
    if vc_body(s.v, w) {
        assert(c.push(b).drop_last() =~= c);
    } else {
        assert(vc_content(r.push(b), w, v2.n) =~= c);
    }
    lemma_vl_done_list(p, q, s.d, v2, b);
    assert(nm2 == vc_content(r.push(b), w, v2.n));
    lemma_contains_push(s.list, nm2, p.tg);
    lemma_vl_idle(p, vl_step(p, s, b), q.push(b));
}

proof fn lemma_vl_step_more(p: VP, s: VlL, q: Seq<u8>, b: u8)
    requires
        vl_inv(p, s, q),
        !s.bad,
        !(vc_step(s.v, b, len_width(p.ce)).k == len_width(p.ce) && !(p.fl <= vc_step(s.v, b, len_width(p.ce)).n
            && vc_step(s.v, b, len_width(p.ce)).n <= p.ce)),
        !(vc_step(s.v, b, len_width(p.ce)).k >= len_width(p.ce) && vc_step(s.v, b, len_width(p.ce)).k
            == len_width(p.ce) + vc_step(s.v, b, len_width(p.ce)).n + p.tr),
    ensures
        vl_inv(p, vl_step(p, s, b), q.push(b)),
{
    reveal(vl_inv);
    let w = len_width(p.ce);
    let q2 = q.push(b);
    let r = q.skip(s.d as int);
    let v2 = vc_step(s.v, b, w);
    assert(q2.take(s.d as int) =~= q.take(s.d as int));
    assert(q2.skip(s.d as int) =~= r.push(b));
    lemma_vc_step(s.v, r, b, w);
    let c = vc_content(r, w, s.v.n);
    if vc_body(s.v, w) {
        assert(c.push(b).drop_last() =~= c);
    } else {
        assert(vc_content(r.push(b), w, v2.n) =~= c);
    }
}

proof fn lemma_vl_step_tobad(p: VP, s: VlL, q: Seq<u8>, b: u8)
    requires
        vl_inv(p, s, q),
        !s.bad,
        vc_step(s.v, b, len_width(p.ce)).k == len_width(p.ce) && !(p.fl <= vc_step(s.v, b, len_width(p.ce)).n
            && vc_step(s.v, b, len_width(p.ce)).n <= p.ce),
    ensures
        vl_inv(p, vl_step(p, s, b), q.push(b)),
{
    reveal(vl_inv);
    let w = len_width(p.ce);
    let q2 = q.push(b);
    let r = q.skip(s.d as int);
    assert(q2.take(s.d as int) =~= q.take(s.d as int));
    assert(q2.skip(s.d as int) =~= r.push(b));
    lemma_vc_step(s.v, r, b, w);
}

proof fn lemma_vl_step(p: VP, s: VlL, q: Seq<u8>, b: u8)
    requires
        vl_inv(p, s, q),
    ensures
        vl_inv(p, vl_step(p, s, b), q.push(b)),
{
    let w = len_width(p.ce);
    let v2 = vc_step(s.v, b, w);
    if s.bad {
        lemma_vl_step_bad(p, s, q, b);
    } else if v2.k == w && !(p.fl <= v2.n && v2.n <= p.ce) {
        lemma_vl_step_tobad(p, s, q, b);
    } else if v2.k >= w && v2.k == w + v2.n + p.tr {
        lemma_vl_step_done(p, s, q, b);
    } else {
        lemma_vl_step_more(p, s, q, b);
    }
}

proof fn lemma_vl_inv(p: VP, q: Seq<u8>)
    ensures
        vl_inv(p, vl_run(p, vl_init(), q), q),
    decreases q.len(),
{
    if q.len() == 0 {
        reveal(vl_inv);
        assert(q.take(0) =~= Seq::<u8>::empty());
        assert(q.skip(0) =~= q);
    } else {
        lemma_vl_inv(p, q.drop_last());
        lemma_vl_step(p, vl_run(p, vl_init(), q.drop_last()), q.drop_last(), q.last());
        assert(q.drop_last().push(q.last()) =~= q);
    }
}

/// An entry cut short (its length, its content or its trailing bytes) does not parse.
proof fn lemma_vl_cut(p: VP, v: Vc, r: Seq<u8>)
    requires
        vc_inv(v, r, len_width(p.ce)),
        r.len() > 0,
        !(v.k >= len_width(p.ce) && v.k >= len_width(p.ce) + v.n + p.tr),
        v.k >= len_width(p.ce) ==> p.fl <= v.n <= p.ce,
    ensures
        vl_spec(r, p) is None,
{
    let w = len_width(p.ce);
    if r.len() >= w {
        assert(be(r, w) == v.n);
    }
}

/// At the content's end the list machine decides `vl_spec`.
proof fn lemma_vl_end(p: VP, s: VlL, c: Seq<u8>)
    requires
        vl_inv(p, s, c),
    ensures
        vl_spec(c, p) == (if vl_ok(s) {
            Some(s.list)
        } else {
            None::<Seq<Seq<u8>>>
        }),
        s.hit == s.list.contains(p.tg),
{
    reveal(vl_inv);
    let w = len_width(p.ce);
    let r = c.skip(s.d as int);
    assert(c.take(s.d as int) + r =~= c);
    lemma_vl_append(c.take(s.d as int), r, p);
    if vl_ok(s) {
        assert(r =~= Seq::<u8>::empty());
        assert(s.list + Seq::<Seq<u8>>::empty() =~= s.list);
    } else if s.bad {
        assert(rfc_vec(r, p.fl, p.ce) is None);
    } else {
        lemma_vl_cut(p, s.v, r);
    }
}

pub proof fn theorem_vl_run_concat(p: VP, s: VlL, a: Seq<u8>, b: Seq<u8>)
    ensures
        vl_run(p, vl_run(p, s, a), b) == vl_run(p, s, a + b),
    decreases b.len(),
{
    hide(vl_step);
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        theorem_vl_run_concat(p, s, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

/// An `<ofl..2^16-1>` vector holding an entry list: the cursor and the list machine on its content.
pub struct Vls {
    pub v: Vc,
    pub l: VlL,
}

pub open spec fn vls_init() -> Vls {
    Vls { v: vc_init(), l: vl_init() }
}

pub open spec fn vls_step(p: VP, s: Vls, b: u8) -> Vls {
    Vls { v: vc_step(s.v, b, 2), l: if vc_body(s.v, 2) { vl_step(p, s.l, b) } else { s.l } }
}

pub open spec fn vls_run(p: VP, s: Vls, q: Seq<u8>) -> Vls
    decreases q.len(),
{
    if q.len() == 0 {
        s
    } else {
        vls_step(p, vls_run(p, s, q.drop_last()), q.last())
    }
}

pub open spec fn vls_result(ofl: nat, s: Vls) -> Option<Seq<Seq<u8>>> {
    if vc_done(s.v, 2) && ofl <= s.v.n && s.v.n <= 0xffff && vl_ok(s.l) {
        Some(s.l.list)
    } else {
        None
    }
}

proof fn lemma_vls_inv(p: VP, q: Seq<u8>)
    ensures
        vc_inv(vls_run(p, vls_init(), q).v, q, 2),
        vls_run(p, vls_init(), q).l == vl_run(p, vl_init(), vc_content(q, 2, vls_run(p, vls_init(), q).v.n)),
    decreases q.len(),
{
    if q.len() > 0 {
        let r = q.drop_last();
        let b = q.last();
        lemma_vls_inv(p, r);
        let s = vls_run(p, vls_init(), r);
        lemma_vc_step(s.v, r, b, 2);
        assert(r.push(b) =~= q);
        if vc_body(s.v, 2) {
            let c = vc_content(r, 2, s.v.n);
            assert(c.push(b).drop_last() =~= c);
        } else if r.len() < 2 {
            assert(vc_content(q, 2, vls_run(p, vls_init(), q).v.n) =~= vc_content(r, 2, s.v.n));
        }
    }
}

/// The vector decides `rfc_vec_exact` then `vl_spec` on its content, and the hit bit is the list's `contains`.
pub proof fn theorem_vls(p: VP, ofl: nat, d: Seq<u8>)
    requires
        ofl <= 0xffff,
    ensures
        vls_result(ofl, vls_run(p, vls_init(), d)) == (match rfc_vec_exact(d, ofl, 0xffff) {
            Some(c) => vl_spec(c, p),
            None => None,
        }),
        vls_run(p, vls_init(), d).l.hit == vls_run(p, vls_init(), d).l.list.contains(p.tg),
{
    lemma_vls_inv(p, d);
    let s = vls_run(p, vls_init(), d);
    let c = vc_content(d, 2, s.v.n);
    theorem_vc(s.v, d, ofl, 0xffff);
    lemma_vl_inv(p, c);
    lemma_vl_end(p, s.l, c);
}

pub proof fn theorem_vls_run_concat(p: VP, s: Vls, a: Seq<u8>, b: Seq<u8>)
    ensures
        vls_run(p, vls_run(p, s, a), b) == vls_run(p, s, a + b),
    decreases b.len(),
{
    hide(vls_step);
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        theorem_vls_run_concat(p, s, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

// ---- alpn: `ProtocolName protocol_name_list<2..2^16-1>`, names `opaque<1..2^8-1>` ----

pub open spec fn al_p() -> VP {
    VP { fl: 1, ce: 255, tr: 0, tg: H3_ALPN@ }
}

/// The list machine, and the compare of the raw body against CH1's encoded list.
pub struct AlS {
    pub l: Vls,
    pub rf: Seq<u8>,
    pub cm: Cm,
}

pub open spec fn al_init(rf: Seq<u8>) -> AlS {
    AlS { l: vls_init(), rf, cm: cm_init() }
}

pub open spec fn al_step(s: AlS, b: u8) -> AlS {
    AlS { l: vls_step(al_p(), s.l, b), cm: cm_add(s.rf, s.cm, b), ..s }
}

pub open spec fn al_run(s: AlS, q: Seq<u8>) -> AlS
    decreases q.len(),
{
    if q.len() == 0 {
        s
    } else {
        al_step(al_run(s, q.drop_last()), q.last())
    }
}

pub open spec fn al_result(s: AlS) -> Option<Seq<Seq<u8>>> {
    vls_result(2, s.l)
}

proof fn lemma_al_run(rf: Seq<u8>, q: Seq<u8>)
    ensures
        al_run(al_init(rf), q) == (AlS { l: vls_run(al_p(), vls_init(), q), rf, cm: cm_fold(rf, q) }),
    decreases q.len(),
{
    if q.len() > 0 {
        lemma_al_run(rf, q.drop_last());
    }
}

/// alpn's theorem: the machine decides `rfc_alpn`; the h3 bit is the list's `contains`; the compare is the raw one.
pub proof fn theorem_al(rf: Seq<u8>, d: Seq<u8>)
    ensures
        al_result(al_run(al_init(rf), d)) == rfc_alpn(d),
        al_run(al_init(rf), d).cm == cm_fold(rf, d),
        al_run(al_init(rf), d).rf == rf,
        al_run(al_init(rf), d).l.l.hit == al_run(al_init(rf), d).l.l.list.contains(H3_ALPN@),
{
    lemma_al_run(rf, d);
    theorem_vls(al_p(), 2, d);
    if let Some(c) = rfc_vec_exact(d, 2, 0xffff) {
        lemma_vl_spec_list(c, al_p());
    }
}

pub proof fn theorem_al_run_concat(s: AlS, a: Seq<u8>, b: Seq<u8>)
    ensures
        al_run(al_run(s, a), b) == al_run(s, a + b),
    decreases b.len(),
{
    hide(al_step);
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        theorem_al_run_concat(s, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

/// An alpn body's encoding (the list's canonical bytes).
pub open spec fn names_bytes(l: Seq<Seq<u8>>) -> Seq<u8>
    decreases l.len(),
{
    if l.len() == 0 {
        seq![]
    } else {
        spec_vec_bytes(255, l[0]) + names_bytes(l.skip(1))
    }
}

pub open spec fn alpn_bytes(l: Seq<Seq<u8>>) -> Seq<u8> {
    spec_vec_bytes(0xffff, names_bytes(l))
}

proof fn lemma_names_canonical(b: Seq<u8>)
    ensures
        rfc_vec_list(b, 1, 255) matches Some(l) ==> names_bytes(l) == b,
    decreases b.len(),
{
    if let Some(l) = rfc_vec_list(b, 1, 255) {
        if b.len() > 0 {
            let (x, rest) = rfc_vec(b, 1, 255)->Some_0;
            lemma_names_canonical(rest);
            lemma_vec_canonical(b, 1, 255, x, rest);
            assert(l.skip(1) =~= rfc_vec_list(rest, 1, 255)->Some_0);
            assert(l[0] == x);
        } else {
            assert(l =~= Seq::<Seq<u8>>::empty());
        }
    }
}

/// A parsed alpn body is exactly its list's canonical encoding (P4: equal bytes iff equal lists).
pub proof fn lemma_alpn_canonical(d: Seq<u8>)
    ensures
        rfc_alpn(d) matches Some(l) ==> alpn_bytes(l) == d,
{
    if let Some(l) = rfc_alpn(d) {
        let c = rfc_vec_exact(d, 2, 0xffff)->Some_0;
        let (x, rest) = rfc_vec(d, 2, 0xffff)->Some_0;
        lemma_vec_canonical(d, 2, 0xffff, x, rest);
        lemma_names_canonical(c);
        assert(d =~= spec_vec_bytes(0xffff, c) + Seq::<u8>::empty());
    }
}

// ---- pre_shared_key: `PskIdentity identities<7..2^16-1>` (each `opaque<1..2^16-1>` then a uint32), then
// `PskBinderEntry binders<33..2^16-1>` (each `opaque<32..255>`) to the body's end ----

pub open spec fn ids_p() -> VP {
    VP { fl: 1, ce: 0xffff, tr: 4, tg: seq![] }
}

pub open spec fn bn_p() -> VP {
    VP { fl: 32, ce: 255, tr: 0, tg: seq![] }
}

/// The identities cursor and list machine, then the binders vector.
pub struct PkS {
    pub v: Vc,
    pub ids: VlL,
    pub bn: Vls,
}

pub open spec fn pk_init() -> PkS {
    PkS { v: vc_init(), ids: vl_init(), bn: vls_init() }
}

/// The identities vector is complete before this byte.
pub open spec fn pk_past(v: Vc) -> bool {
    v.k >= 2 && v.k >= 2 + v.n
}

pub open spec fn pk_step(s: PkS, b: u8) -> PkS {
    PkS {
        v: vc_step(s.v, b, 2),
        ids: if vc_body(s.v, 2) { vl_step(ids_p(), s.ids, b) } else { s.ids },
        bn: if pk_past(s.v) { vls_step(bn_p(), s.bn, b) } else { s.bn },
    }
}

pub open spec fn pk_run(s: PkS, q: Seq<u8>) -> PkS
    decreases q.len(),
{
    if q.len() == 0 {
        s
    } else {
        pk_step(pk_run(s, q.drop_last()), q.last())
    }
}

pub open spec fn pk_ok(s: PkS) -> bool {
    pk_past(s.v) && 7 <= s.v.n && s.v.n <= 0xffff && vl_ok(s.ids) && vls_result(33, s.bn) is Some
}

pub open spec fn pk_inv(s: PkS, q: Seq<u8>) -> bool {
    &&& vc_inv(s.v, q, 2)
    &&& s.ids == vl_run(ids_p(), vl_init(), vc_content(q, 2, s.v.n))
    &&& s.bn == (if q.len() >= 2 && q.len() >= 2 + s.v.n {
        vls_run(bn_p(), vls_init(), q.skip((2 + s.v.n) as int))
    } else {
        vls_init()
    })
}

proof fn lemma_pk_step_ids(s: PkS, r: Seq<u8>, b: u8)
    requires
        vc_inv(s.v, r, 2),
        s.ids == vl_run(ids_p(), vl_init(), vc_content(r, 2, s.v.n)),
    ensures
        vc_inv(pk_step(s, b).v, r.push(b), 2),
        pk_step(s, b).ids == vl_run(ids_p(), vl_init(), vc_content(r.push(b), 2, pk_step(s, b).v.n)),
{
    lemma_vc_step(s.v, r, b, 2);
    if vc_body(s.v, 2) {
        let c = vc_content(r, 2, s.v.n);
        assert(c.push(b).drop_last() =~= c);
    } else if r.len() < 2 {
        assert(vc_content(r.push(b), 2, pk_step(s, b).v.n) =~= vc_content(r, 2, s.v.n));
    }
}

proof fn lemma_pk_step_bn(s: PkS, r: Seq<u8>, b: u8)
    requires
        vc_inv(s.v, r, 2),
        s.bn == (if r.len() >= 2 && r.len() >= 2 + s.v.n {
            vls_run(bn_p(), vls_init(), r.skip((2 + s.v.n) as int))
        } else {
            vls_init()
        }),
    ensures
        ({
            let q = r.push(b);
            let t = pk_step(s, b);
            t.bn == (if q.len() >= 2 && q.len() >= 2 + t.v.n {
                vls_run(bn_p(), vls_init(), q.skip((2 + t.v.n) as int))
            } else {
                vls_init()
            })
        }),
{
    let q = r.push(b);
    let t = pk_step(s, b);
    lemma_vc_step(s.v, r, b, 2);
    if pk_past(s.v) {
        let k = 2 + s.v.n;
        assert(q.skip(k as int).drop_last() =~= r.skip(k as int));
        assert(q.skip(k as int).last() == b);
    } else if q.len() >= 2 && q.len() >= 2 + t.v.n {
        assert(q.skip((2 + t.v.n) as int) =~= Seq::<u8>::empty());
    }
}

proof fn lemma_pk_inv(q: Seq<u8>)
    ensures
        pk_inv(pk_run(pk_init(), q), q),
    decreases q.len(),
{
    if q.len() > 0 {
        let r = q.drop_last();
        lemma_pk_inv(r);
        lemma_pk_step_ids(pk_run(pk_init(), r), r, q.last());
        lemma_pk_step_bn(pk_run(pk_init(), r), r, q.last());
        assert(r.push(q.last()) =~= q);
    }
}

/// pre_shared_key's theorem: the machine decides `rfc_offered_psks_ok`.
pub proof fn theorem_pk(d: Seq<u8>)
    ensures
        pk_ok(pk_run(pk_init(), d)) == rfc_offered_psks_ok(d),
{
    lemma_pk_inv(d);
    let s = pk_run(pk_init(), d);
    if d.len() >= 2 {
        let n = be(d, 2);
        if 7 <= n && 2 + n <= d.len() {
            let ids = d.subrange(2, (2 + n) as int);
            let rest = d.skip((2 + n) as int);
            assert(vc_content(d, 2, s.v.n) == ids);
            lemma_vl_inv(ids_p(), ids);
            lemma_vl_end(ids_p(), s.ids, ids);
            lemma_vl_spec_ok(ids, ids_p());
            theorem_vls(bn_p(), 33, rest);
            if let Some(c) = rfc_vec_exact(rest, 33, 0xffff) {
                lemma_vl_spec_ok(c, bn_p());
            }
        }
    }
}

pub proof fn theorem_pk_run_concat(s: PkS, a: Seq<u8>, b: Seq<u8>)
    ensures
        pk_run(pk_run(s, a), b) == pk_run(s, a + b),
    decreases b.len(),
{
    hide(pk_step);
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        theorem_pk_run_concat(s, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

// =============================================================================
// Layer 2a: the entry cursor (an h-byte header, then an opaque<..2^16-1> vector)
// =============================================================================

pub struct Ec { pub hv: Vc, pub lv: Vc }

pub open spec fn ec_init() -> Ec { Ec { hv: vc_init(), lv: vc_init() } }

pub open spec fn ec_step(e: Ec, b: u8, h: nat) -> Ec {
    Ec { hv: vc_step(e.hv, b, h), lv: if e.hv.k >= h { vc_step(e.lv, b, 2) } else { e.lv } }
}

/// The header is read and the next byte is content.
pub open spec fn ec_body(e: Ec, h: nat) -> bool { e.hv.k >= h && vc_body(e.lv, 2) }

/// The entry is complete.
pub open spec fn ec_done(e: Ec, h: nat) -> bool { e.hv.k >= h && vc_done(e.lv, 2) }

pub open spec fn ec_inv(e: Ec, r: Seq<u8>, h: nat) -> bool {
    &&& vc_inv(e.hv, r, h)
    &&& r.len() >= h ==> vc_inv(e.lv, r.skip(h as int), 2)
    &&& r.len() < h ==> e.lv == vc_init()
}

/// The entry is still open: not past its declared length.
pub open spec fn ec_open(e: Ec, h: nat) -> bool { !(e.hv.k >= h && e.lv.k >= 2 && e.lv.k >= 2 + e.lv.n) }

/// The entry's content so far.
pub open spec fn ec_content(e: Ec, r: Seq<u8>, h: nat) -> Seq<u8> {
    if r.len() < h { seq![] } else { vc_content(r.skip(h as int), 2, e.lv.n) }
}

pub proof fn lemma_ec_step(e: Ec, r: Seq<u8>, b: u8, h: nat)
    requires ec_inv(e, r, h), 1 <= h <= 2, ec_open(e, h),
    ensures
        ec_inv(ec_step(e, b, h), r.push(b), h),
        ec_done(ec_step(e, b, h), h) || ec_open(ec_step(e, b, h), h),
        ec_content(ec_step(e, b, h), r.push(b), h)
            == (if ec_body(e, h) { ec_content(e, r, h).push(b) } else { ec_content(e, r, h) }),
        !ec_body(e, h) ==> ec_content(e, r, h) == Seq::<u8>::empty(),
{
    let q = r.push(b);
    let e2 = ec_step(e, b, h);
    lemma_vc_step(e.hv, r, b, h);
    if r.len() >= h {
        assert(q.skip(h as int) =~= r.skip(h as int).push(b));
        lemma_vc_step(e.lv, r.skip(h as int), b, 2);
    } else if r.len() + 1 == h {
        assert(q.skip(h as int) =~= Seq::<u8>::empty());
    }
}

// =============================================================================
// Layer 2b: key_share (RFC 8446 §4.2.8): KeyShareEntry client_shares<0..2^16-1>
// =============================================================================

/// The first index whose group is secp256r1.
pub open spec fn first_secp(l: Seq<SpecKeyShare>) -> Option<nat>
    decreases l.len(),
{
    if l.len() == 0 { None }
    else if first_secp(l.drop_last()) is Some { first_secp(l.drop_last()) }
    else if l.last().group == SECP256R1 { Some((l.len() - 1) as nat) }
    else { None }
}

/// The list machine over the content: the entry cursor, the current key_exchange (ghost payload), the entries
/// so far (ghost payload), their count and the first secp256r1 index (bounded), `d` (ghost) where the
/// current entry starts, and `bad` (skip mode: an empty key_exchange).
pub struct KsL { pub e: Ec, pub kx: Seq<u8>, pub list: Seq<SpecKeyShare>, pub cnt: nat, pub sec: Option<nat>, pub d: nat, pub bad: bool }

pub open spec fn ksl_init() -> KsL { KsL { e: ec_init(), kx: seq![], list: seq![], cnt: 0, sec: None, d: 0, bad: false } }

pub open spec fn ksl_step(s: KsL, b: u8) -> KsL {
    if s.bad { s } else {
        let e2 = ec_step(s.e, b, 2);
        let kx2 = if ec_body(s.e, 2) { s.kx.push(b) } else { s.kx };
        if e2.hv.k >= 2 && e2.lv.k == 2 && e2.lv.n < 1 {
            KsL { bad: true, ..s }
        } else if ec_done(e2, 2) {
            let ent = SpecKeyShare { group: e2.hv.n as u16, key_exchange: kx2 };
            KsL {
                e: ec_init(), kx: seq![], list: s.list.push(ent), cnt: s.cnt + 1,
                sec: if s.sec is None && ent.group == SECP256R1 { Some(s.cnt) } else { s.sec },
                d: s.d + e2.hv.k, bad: false,
            }
        } else {
            KsL { e: e2, kx: kx2, ..s }
        }
    }
}

pub open spec fn ksl_run(s: KsL, q: Seq<u8>) -> KsL
    decreases q.len(),
{
    if q.len() == 0 { s } else { ksl_step(ksl_run(s, q.drop_last()), q.last()) }
}

pub open spec fn ksl_ok(s: KsL) -> bool { !s.bad && s.e.hv.k == 0 }

#[verifier::opaque]
pub open spec fn ksl_inv(s: KsL, q: Seq<u8>) -> bool {
    let r = q.skip(s.d as int);
    &&& s.d <= q.len()
    &&& rfc_key_share_list(q.take(s.d as int)) == Some(s.list)
    &&& s.cnt == s.list.len() && s.sec == first_secp(s.list)
    &&& !s.bad ==> {
        &&& ec_inv(s.e, r, 2)
        &&& ec_open(s.e, 2)
        &&& (s.e.hv.k >= 2 && s.e.lv.k >= 2) ==> s.e.lv.n >= 1
        &&& s.kx == ec_content(s.e, r, 2)
    }
    &&& s.bad ==> r.len() >= 4 && be(r.skip(2), 2) == 0
}

pub proof fn lemma_ksl_append(a: Seq<u8>, t: Seq<u8>)
    requires rfc_key_share_list(a) is Some,
    ensures rfc_key_share_list(a + t) == (match rfc_key_share_list(t) {
        None => None,
        Some(lt) => Some(rfc_key_share_list(a)->Some_0 + lt),
    }),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + t =~= t);
        if let Some(lt) = rfc_key_share_list(t) { assert(rfc_key_share_list(a)->Some_0 + lt =~= lt); }
    } else {
        let q = a + t;
        let (kx, rest) = rfc_vec(a.skip(2), 1, 0xffff)->Some_0;
        assert(q.skip(2) =~= a.skip(2) + t);
        lemma_vec_append(a.skip(2), t, 1, 0xffff);
        assert(q[0] == a[0] && q[1] == a[1]);
        lemma_ksl_append(rest, t);
        assert(q.len() >= 2);
        if let Some(lt) = rfc_key_share_list(t) {
            let ent = SpecKeyShare { group: be(a, 2) as u16, key_exchange: kx };
            let tl = rfc_key_share_list(rest)->Some_0;
            assert(seq![ent] + (tl + lt) =~= (seq![ent] + tl) + lt);
        }
    }
}

proof fn lemma_ksl_one(e: Ec, r: Seq<u8>)
    requires ec_inv(e, r, 2), ec_done(e, 2), e.lv.n >= 1,
    ensures rfc_key_share_list(r) == Some(seq![SpecKeyShare { group: e.hv.n as u16, key_exchange: ec_content(e, r, 2) }]),
{
    let c = r.skip(2);
    theorem_vc(e.lv, c, 1, 0xffff);
    lemma_vec_split(c, Seq::<u8>::empty(), 1, 0xffff);
    assert(c + Seq::<u8>::empty() =~= c);
    let x = rfc_vec(c, 1, 0xffff)->Some_0;
    assert(rfc_key_share_list(x.1) == Some(Seq::<SpecKeyShare>::empty()));
    let ent = SpecKeyShare { group: e.hv.n as u16, key_exchange: ec_content(e, r, 2) };
    assert(seq![ent] + Seq::<SpecKeyShare>::empty() =~= seq![ent]);
}

proof fn lemma_ksl_step_bad(s: KsL, p: Seq<u8>, b: u8)
    requires ksl_inv(s, p), s.bad,
    ensures ksl_inv(ksl_step(s, b), p.push(b)),
{
    reveal(ksl_inv);
    let q = p.push(b);
    let r = p.skip(s.d as int);
    assert(q.take(s.d as int) =~= p.take(s.d as int));
    assert(q.skip(s.d as int) =~= r.push(b));
    assert(q.skip(s.d as int).skip(2)[0] == r.skip(2)[0]);
    assert(q.skip(s.d as int).skip(2)[1] == r.skip(2)[1]);
}

/// A completed entry extends the parsed list.
proof fn lemma_ksl_done_list(p: Seq<u8>, d: nat, e2: Ec, b: u8)
    requires d <= p.len(), rfc_key_share_list(p.take(d as int)) is Some, ec_inv(e2, p.skip(d as int).push(b), 2),
        ec_done(e2, 2), e2.lv.n >= 1,
    ensures ({
        let ent = SpecKeyShare { group: e2.hv.n as u16, key_exchange: ec_content(e2, p.skip(d as int).push(b), 2) };
        &&& d + e2.hv.k == p.len() + 1
        &&& rfc_key_share_list(p.push(b)) == Some(rfc_key_share_list(p.take(d as int))->Some_0.push(ent))
    }),
{
    let q = p.push(b);
    let r2 = p.skip(d as int).push(b);
    let l = rfc_key_share_list(p.take(d as int))->Some_0;
    lemma_ksl_one(e2, r2);
    lemma_ksl_append(p.take(d as int), r2);
    assert(p.take(d as int) + r2 =~= q);
    let ent = SpecKeyShare { group: e2.hv.n as u16, key_exchange: ec_content(e2, r2, 2) };
    assert(l + seq![ent] =~= l.push(ent));
}

/// The invariant at an entry boundary.
proof fn lemma_ksl_idle(t: KsL, q: Seq<u8>)
    requires t.e == ec_init(), t.kx == Seq::<u8>::empty(), t.d == q.len(), !t.bad,
        rfc_key_share_list(q) == Some(t.list), t.cnt == t.list.len(), t.sec == first_secp(t.list),
    ensures ksl_inv(t, q),
{
    reveal(ksl_inv);
    assert(q.take(q.len() as int) =~= q);
    assert(q.skip(q.len() as int) =~= Seq::<u8>::empty());
}

proof fn lemma_ksl_step_done(s: KsL, p: Seq<u8>, b: u8)
    requires ksl_inv(s, p), !s.bad, ec_done(ec_step(s.e, b, 2), 2),
        !(ec_step(s.e, b, 2).lv.k == 2 && ec_step(s.e, b, 2).lv.n < 1),
    ensures ksl_inv(ksl_step(s, b), p.push(b)),
{
    reveal(ksl_inv);
    let t = ksl_step(s, b);
    let r = p.skip(s.d as int);
    let e2 = ec_step(s.e, b, 2);
    lemma_ec_step(s.e, r, b, 2);
    lemma_ksl_done_list(p, s.d, e2, b);
    assert(t.list.drop_last() =~= s.list);
    lemma_ksl_idle(t, p.push(b));
}

proof fn lemma_ksl_step_more(s: KsL, p: Seq<u8>, b: u8)
    requires ksl_inv(s, p), !s.bad, !ec_done(ec_step(s.e, b, 2), 2),
    ensures ksl_inv(ksl_step(s, b), p.push(b)),
{
    reveal(ksl_inv);
    let q = p.push(b);
    let r = p.skip(s.d as int);
    assert(q.take(s.d as int) =~= p.take(s.d as int));
    assert(q.skip(s.d as int) =~= r.push(b));
    lemma_ec_step(s.e, r, b, 2);
}

proof fn lemma_ksl_step(s: KsL, p: Seq<u8>, b: u8)
    requires ksl_inv(s, p),
    ensures ksl_inv(ksl_step(s, b), p.push(b)),
{
    reveal(ksl_inv);
    let e2 = ec_step(s.e, b, 2);
    if s.bad { lemma_ksl_step_bad(s, p, b); }
    else if e2.hv.k >= 2 && e2.lv.k == 2 && e2.lv.n < 1 {
        let q = p.push(b);
        let r = p.skip(s.d as int);
        assert(q.take(s.d as int) =~= p.take(s.d as int));
        assert(q.skip(s.d as int) =~= r.push(b));
        lemma_ec_step(s.e, r, b, 2);
    }
    else if ec_done(e2, 2) { lemma_ksl_step_done(s, p, b); }
    else { lemma_ksl_step_more(s, p, b); }
}

proof fn lemma_ksl_inv(q: Seq<u8>)
    ensures ksl_inv(ksl_run(ksl_init(), q), q),
    decreases q.len(),
{
    if q.len() == 0 {
        reveal(ksl_inv);
        assert(q.take(0) =~= Seq::<u8>::empty());
        assert(q.skip(0) =~= q);
    } else {
        lemma_ksl_inv(q.drop_last());
        lemma_ksl_step(ksl_run(ksl_init(), q.drop_last()), q.drop_last(), q.last());
        assert(q.drop_last().push(q.last()) =~= q);
    }
}

/// At the content's end the list machine decides `rfc_key_share_list`.
proof fn lemma_ksl_end(s: KsL, c: Seq<u8>)
    requires ksl_inv(s, c),
    ensures
        rfc_key_share_list(c) == (if ksl_ok(s) { Some(s.list) } else { None::<Seq<SpecKeyShare>> }),
        s.cnt == s.list.len() && s.sec == first_secp(s.list),
{
    reveal(ksl_inv);
    let r = c.skip(s.d as int);
    assert(c.take(s.d as int) + r =~= c);
    lemma_ksl_append(c.take(s.d as int), r);
    if ksl_ok(s) {
        assert(r =~= Seq::<u8>::empty());
        assert(s.list + Seq::<SpecKeyShare>::empty() =~= s.list);
    } else if !s.bad && r.len() >= 2 {
        theorem_vc(s.e.lv, r.skip(2), 1, 0xffff);
    }
}

/// The key_share body: the client_shares vector's cursor and the list machine on its content.
pub struct KsS { pub v: Vc, pub l: KsL }

pub open spec fn ks_init() -> KsS { KsS { v: vc_init(), l: ksl_init() } }

pub open spec fn ks_step(s: KsS, b: u8) -> KsS {
    KsS { v: vc_step(s.v, b, 2), l: if vc_body(s.v, 2) { ksl_step(s.l, b) } else { s.l } }
}

pub open spec fn ks_run(s: KsS, q: Seq<u8>) -> KsS
    decreases q.len(),
{
    if q.len() == 0 { s } else { ks_step(ks_run(s, q.drop_last()), q.last()) }
}

pub open spec fn ks_result(s: KsS) -> Option<Seq<SpecKeyShare>> {
    if vc_done(s.v, 2) && ksl_ok(s.l) { Some(s.l.list) } else { None }
}

pub open spec fn ks_inv(s: KsS, q: Seq<u8>) -> bool {
    vc_inv(s.v, q, 2) && s.l == ksl_run(ksl_init(), vc_content(q, 2, s.v.n))
}

proof fn lemma_ks_inv(q: Seq<u8>)
    ensures ks_inv(ks_run(ks_init(), q), q),
    decreases q.len(),
{
    if q.len() > 0 {
        let p = q.drop_last();
        lemma_ks_inv(p);
        let s = ks_run(ks_init(), p);
        lemma_vc_step(s.v, p, q.last(), 2);
        assert(p.push(q.last()) =~= q);
        if vc_body(s.v, 2) {
            let c = vc_content(p, 2, s.v.n);
            assert(c.push(q.last()).drop_last() =~= c);
        } else if p.len() < 2 {
            assert(vc_content(q, 2, ks_run(ks_init(), q).v.n) =~= vc_content(p, 2, s.v.n));
        }
    }
}

/// Step 2's key_share theorem: the machine decides `rfc_key_shares`, with the count and the first secp256r1 index.
pub proof fn theorem_ks(d: Seq<u8>)
    ensures
        ks_result(ks_run(ks_init(), d)) == rfc_key_shares(d),
        rfc_key_shares(d) matches Some(l) ==> ks_run(ks_init(), d).l.cnt == l.len()
            && ks_run(ks_init(), d).l.sec == first_secp(l),
{
    lemma_ks_inv(d);
    let s = ks_run(ks_init(), d);
    theorem_vc(s.v, d, 0, 0xffff);
    if vc_done(s.v, 2) {
        let c = vc_content(d, 2, s.v.n);
        lemma_ksl_inv(c);
        lemma_ksl_end(s.l, c);
    }
}

pub proof fn theorem_ks_run_concat(s: KsS, a: Seq<u8>, b: Seq<u8>)
    ensures ks_run(ks_run(s, a), b) == ks_run(s, a + b),
    decreases b.len(),
{
    hide(ks_step);
    if b.len() == 0 { assert(a + b =~= a); } else {
        theorem_ks_run_concat(s, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

/// `first_secp` is the first secp256r1 index.
pub proof fn lemma_first_secp(l: Seq<SpecKeyShare>)
    ensures
        first_secp(l) matches Some(i) ==> i < l.len() && l[i as int].group == SECP256R1
            && forall|j: int| 0 <= j < i ==> #[trigger] l[j].group != SECP256R1,
        first_secp(l) is None ==> forall|j: int| 0 <= j < l.len() ==> #[trigger] l[j].group != SECP256R1,
    decreases l.len(),
{
    if l.len() > 0 {
        let p = l.drop_last();
        lemma_first_secp(p);
        assert(forall|j: int| 0 <= j < p.len() ==> #[trigger] p[j] == l[j]);
        if let Some(i) = first_secp(p) {
            assert(l[i as int] == p[i as int]);
            assert forall|j: int| 0 <= j < i implies #[trigger] l[j].group != SECP256R1 by {
                assert(p[j] == l[j]);
            }
        } else {
            assert forall|j: int| 0 <= j < l.len() - 1 implies #[trigger] l[j].group != SECP256R1 by {
                assert(p[j] == l[j]);
            }
        }
    }
}

// =============================================================================
// Layer 2c: server_name (RFC 6066 §3): ServerName server_name_list<1..2^16-1>, at most one host_name
// =============================================================================

/// The list machine: the entry cursor (1-byte name_type), the current name (ghost payload), the host_name so far,
/// `d` (ghost) where the current entry starts, and `bad` (skip mode: a second host_name, decided at its type
/// byte, or an empty host_name).
/// P4: `rf` is CH1's host_name and `hc` the compare of this list's host_name against it, byte by byte.
pub struct SnL { pub e: Ec, pub nm: Seq<u8>, pub host: Option<Seq<u8>>, pub d: nat, pub bad: bool, pub rf: Seq<u8>, pub hc: Cm }

pub open spec fn snl_init(rf: Seq<u8>) -> SnL { SnL { e: ec_init(), nm: seq![], host: None, d: 0, bad: false, rf, hc: cm_init() } }

pub open spec fn host_or(h: Option<Seq<u8>>) -> Seq<u8> { match h { Some(x) => x, None => seq![] } }

/// The host compare covers the host_name being read, else the host_name kept.
pub open spec fn snl_hc_ok(s: SnL) -> bool {
    s.hc == cm_fold(s.rf, if s.e.hv.k >= 1 && s.e.hv.n == 0 { s.nm } else { host_or(s.host) })
}

pub open spec fn snl_step(s: SnL, b: u8) -> SnL {
    if s.bad { s } else {
        let e2 = ec_step(s.e, b, 1);
        let nm2 = if ec_body(s.e, 1) { s.nm.push(b) } else { s.nm };
        let hc2 = if ec_body(s.e, 1) && s.e.hv.n == 0 { cm_add(s.rf, s.hc, b) } else { s.hc };
        if s.e.hv.k == 0 && b == 0 && s.host is Some {
            SnL { bad: true, ..s }
        } else if e2.hv.k >= 1 && e2.hv.n == 0 && e2.lv.k == 2 && e2.lv.n < 1 {
            SnL { bad: true, ..s }
        } else if ec_done(e2, 1) {
            SnL { e: ec_init(), nm: seq![], host: if e2.hv.n == 0 { Some(nm2) } else { s.host }, d: s.d + e2.hv.k, bad: false, rf: s.rf, hc: hc2 }
        } else {
            SnL { e: e2, nm: nm2, hc: hc2, ..s }
        }
    }
}

pub open spec fn snl_run(s: SnL, q: Seq<u8>) -> SnL
    decreases q.len(),
{
    if q.len() == 0 { s } else { snl_step(snl_run(s, q.drop_last()), q.last()) }
}

pub open spec fn snl_ok(s: SnL) -> bool { !s.bad && s.e.hv.k == 0 }

#[verifier::opaque]
pub open spec fn snl_inv(s: SnL, q: Seq<u8>) -> bool {
    let r = q.skip(s.d as int);
    &&& s.d <= q.len()
    &&& rfc_sn_list(q.take(s.d as int)) == Some(s.host)
    &&& !s.bad ==> {
        &&& ec_inv(s.e, r, 1)
        &&& ec_open(s.e, 1)
        &&& (s.e.hv.k >= 1 && s.e.hv.n == 0 && s.e.lv.k >= 2) ==> s.e.lv.n >= 1
        &&& (s.e.hv.k >= 1 && s.e.hv.n == 0) ==> s.host is None
        &&& s.nm == ec_content(s.e, r, 1)
        &&& snl_hc_ok(s)
    }
    &&& s.bad ==> r.len() >= 1 && r[0] == 0 && (s.host is Some || (r.len() >= 3 && be(r.skip(1), 2) == 0))
}

/// The host_name of `a + t` combines `a`'s and `t`'s: two host_names fail.
pub proof fn lemma_snl_append(a: Seq<u8>, t: Seq<u8>)
    requires rfc_sn_list(a) is Some,
    ensures rfc_sn_list(a + t) == (match rfc_sn_list(t) {
        None => None,
        Some(ht) => if rfc_sn_list(a)->Some_0 is Some && ht is Some { None }
            else if rfc_sn_list(a)->Some_0 is Some { Some(rfc_sn_list(a)->Some_0) }
            else { Some(ht) },
    }),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + t =~= t);
    } else {
        let q = a + t;
        let fl = if a[0] == 0 { 1nat } else { 0nat };
        let (x, rest) = rfc_vec(a.skip(1), fl, 0xffff)->Some_0;
        assert(q.skip(1) =~= a.skip(1) + t);
        lemma_vec_append(a.skip(1), t, fl, 0xffff);
        assert(q[0] == a[0]);
        lemma_snl_append(rest, t);
    }
}

proof fn lemma_snl_one(e: Ec, r: Seq<u8>)
    requires ec_inv(e, r, 1), ec_done(e, 1), e.hv.n == 0 ==> e.lv.n >= 1,
    ensures rfc_sn_list(r) == Some(if e.hv.n == 0 { Some(ec_content(e, r, 1)) } else { None }),
{
    let c = r.skip(1);
    let fl = if r[0] == 0 { 1nat } else { 0nat };
    theorem_vc(e.lv, c, fl, 0xffff);
    lemma_vec_split(c, Seq::<u8>::empty(), fl, 0xffff);
    assert(c + Seq::<u8>::empty() =~= c);
    let x = rfc_vec(c, fl, 0xffff)->Some_0;
    assert(rfc_sn_list(x.1) == Some(None::<Seq<u8>>));
}

proof fn lemma_snl_step_bad(s: SnL, p: Seq<u8>, b: u8)
    requires snl_inv(s, p), s.bad,
    ensures snl_inv(snl_step(s, b), p.push(b)),
{
    reveal(snl_inv);
    let q = p.push(b);
    let r = p.skip(s.d as int);
    assert(q.take(s.d as int) =~= p.take(s.d as int));
    assert(q.skip(s.d as int) =~= r.push(b));
    assert(q.skip(s.d as int)[0] == r[0]);
    if s.host is None {
        assert(q.skip(s.d as int).skip(1)[0] == r.skip(1)[0]);
        assert(q.skip(s.d as int).skip(1)[1] == r.skip(1)[1]);
    }
}

/// A completed entry extends the parsed list.
proof fn lemma_snl_done_list(p: Seq<u8>, d: nat, e2: Ec, b: u8)
    requires d <= p.len(), rfc_sn_list(p.take(d as int)) is Some, ec_inv(e2, p.skip(d as int).push(b), 1),
        ec_done(e2, 1), e2.hv.n == 0 ==> e2.lv.n >= 1,
        e2.hv.n == 0 ==> rfc_sn_list(p.take(d as int))->Some_0 is None,
    ensures
        d + e2.hv.k == p.len() + 1,
        rfc_sn_list(p.push(b)) == Some(if e2.hv.n == 0 { Some(ec_content(e2, p.skip(d as int).push(b), 1)) }
            else { rfc_sn_list(p.take(d as int))->Some_0 }),
{
    let q = p.push(b);
    let r2 = p.skip(d as int).push(b);
    lemma_snl_one(e2, r2);
    lemma_snl_append(p.take(d as int), r2);
    assert(p.take(d as int) + r2 =~= q);
}

/// The invariant at an entry boundary.
proof fn lemma_snl_idle(t: SnL, q: Seq<u8>)
    requires t.e == ec_init(), t.nm == Seq::<u8>::empty(), t.d == q.len(), !t.bad, rfc_sn_list(q) == Some(t.host),
        t.hc == cm_fold(t.rf, host_or(t.host)),
    ensures snl_inv(t, q),
{
    reveal(snl_inv);
    assert(q.take(q.len() as int) =~= q);
    assert(q.skip(q.len() as int) =~= Seq::<u8>::empty());
}

proof fn lemma_snl_step_done(s: SnL, p: Seq<u8>, b: u8)
    requires snl_inv(s, p), !s.bad, !(s.e.hv.k == 0 && b == 0 && s.host is Some),
        ec_done(ec_step(s.e, b, 1), 1),
        !(ec_step(s.e, b, 1).hv.n == 0 && ec_step(s.e, b, 1).lv.k == 2 && ec_step(s.e, b, 1).lv.n < 1),
    ensures snl_inv(snl_step(s, b), p.push(b)),
{
    reveal(snl_inv);
    let r = p.skip(s.d as int);
    let e2 = ec_step(s.e, b, 1);
    lemma_ec_step(s.e, r, b, 1);
    lemma_snl_done_list(p, s.d, e2, b);
    if ec_body(s.e, 1) && s.e.hv.n == 0 { lemma_cm_push(s.rf, s.nm, b); }
    lemma_snl_idle(snl_step(s, b), p.push(b));
}

proof fn lemma_snl_step_more(s: SnL, p: Seq<u8>, b: u8)
    requires snl_inv(s, p), !s.bad, !(s.e.hv.k == 0 && b == 0 && s.host is Some),
        !(ec_step(s.e, b, 1).hv.k >= 1 && ec_step(s.e, b, 1).hv.n == 0 && ec_step(s.e, b, 1).lv.k == 2
            && ec_step(s.e, b, 1).lv.n < 1),
        !ec_done(ec_step(s.e, b, 1), 1),
    ensures snl_inv(snl_step(s, b), p.push(b)),
{
    reveal(snl_inv);
    let q = p.push(b);
    let r = p.skip(s.d as int);
    assert(q.take(s.d as int) =~= p.take(s.d as int));
    assert(q.skip(s.d as int) =~= r.push(b));
    lemma_ec_step(s.e, r, b, 1);
    if s.e.hv.k == 0 { assert(r.push(b)[0] == b); }
    if ec_body(s.e, 1) && s.e.hv.n == 0 { lemma_cm_push(s.rf, s.nm, b); }
}

proof fn lemma_snl_step_tobad(s: SnL, p: Seq<u8>, b: u8)
    requires snl_inv(s, p), !s.bad,
        (s.e.hv.k == 0 && b == 0 && s.host is Some) || (ec_step(s.e, b, 1).hv.k >= 1 && ec_step(s.e, b, 1).hv.n == 0
            && ec_step(s.e, b, 1).lv.k == 2 && ec_step(s.e, b, 1).lv.n < 1),
    ensures snl_inv(snl_step(s, b), p.push(b)),
{
    reveal(snl_inv);
    let q = p.push(b);
    let r = p.skip(s.d as int);
    let r2 = r.push(b);
    assert(q.take(s.d as int) =~= p.take(s.d as int));
    assert(q.skip(s.d as int) =~= r2);
    lemma_ec_step(s.e, r, b, 1);
    if s.e.hv.k == 0 { assert(r2[0] == b); } else { assert(r2[0] == r[0]); }
}

proof fn lemma_snl_step(s: SnL, p: Seq<u8>, b: u8)
    requires snl_inv(s, p),
    ensures snl_inv(snl_step(s, b), p.push(b)),
{
    let e2 = ec_step(s.e, b, 1);
    if s.bad { lemma_snl_step_bad(s, p, b); }
    else if (s.e.hv.k == 0 && b == 0 && s.host is Some) || (e2.hv.k >= 1 && e2.hv.n == 0 && e2.lv.k == 2 && e2.lv.n < 1) {
        lemma_snl_step_tobad(s, p, b);
    }
    else if ec_done(e2, 1) { lemma_snl_step_done(s, p, b); }
    else { lemma_snl_step_more(s, p, b); }
}

proof fn lemma_snl_inv(rf: Seq<u8>, q: Seq<u8>)
    ensures snl_inv(snl_run(snl_init(rf), q), q), snl_run(snl_init(rf), q).rf == rf,
    decreases q.len(),
{
    if q.len() == 0 {
        reveal(snl_inv);
        assert(q.take(0) =~= Seq::<u8>::empty());
        assert(q.skip(0) =~= q);
    } else {
        lemma_snl_inv(rf, q.drop_last());
        lemma_snl_step(snl_run(snl_init(rf), q.drop_last()), q.drop_last(), q.last());
        assert(q.drop_last().push(q.last()) =~= q);
    }
}

/// A list that starts with a host_name entry has no host_name-free parse.
proof fn lemma_snl_host_first(r: Seq<u8>)
    requires r.len() >= 1, r[0] == 0,
    ensures rfc_sn_list(r) matches Some(h) ==> h is Some,
{
}

proof fn lemma_snl_end(s: SnL, c: Seq<u8>)
    requires snl_inv(s, c),
    ensures rfc_sn_list(c) == (if snl_ok(s) { Some(s.host) } else { None::<Option<Seq<u8>>> }),
        !s.bad ==> snl_hc_ok(s),
{
    reveal(snl_inv);
    let r = c.skip(s.d as int);
    assert(c.take(s.d as int) + r =~= c);
    lemma_snl_append(c.take(s.d as int), r);
    if snl_ok(s) {
        assert(r =~= Seq::<u8>::empty());
    } else if s.bad {
        lemma_snl_host_first(r);
    } else if r.len() >= 1 {
        let fl = if r[0] == 0 { 1nat } else { 0nat };
        theorem_vc(s.e.lv, r.skip(1), fl, 0xffff);
    }
}

/// The server_name body: the server_name_list vector's cursor and the list machine on its content.
pub struct SnS { pub v: Vc, pub l: SnL }

pub open spec fn sn_init(rf: Seq<u8>) -> SnS { SnS { v: vc_init(), l: snl_init(rf) } }

pub open spec fn sn_step(s: SnS, b: u8) -> SnS {
    SnS { v: vc_step(s.v, b, 2), l: if vc_body(s.v, 2) { snl_step(s.l, b) } else { s.l } }
}

pub open spec fn sn_run(s: SnS, q: Seq<u8>) -> SnS
    decreases q.len(),
{
    if q.len() == 0 { s } else { sn_step(sn_run(s, q.drop_last()), q.last()) }
}

pub open spec fn sn_result(s: SnS) -> Option<Option<Seq<u8>>> {
    if vc_done(s.v, 2) && s.v.n >= 1 && snl_ok(s.l) { Some(s.l.host) } else { None }
}

pub open spec fn sn_inv(rf: Seq<u8>, s: SnS, q: Seq<u8>) -> bool {
    vc_inv(s.v, q, 2) && s.l == snl_run(snl_init(rf), vc_content(q, 2, s.v.n))
}

proof fn lemma_sn_inv(rf: Seq<u8>, q: Seq<u8>)
    ensures sn_inv(rf, sn_run(sn_init(rf), q), q),
    decreases q.len(),
{
    if q.len() > 0 {
        let p = q.drop_last();
        lemma_sn_inv(rf, p);
        let s = sn_run(sn_init(rf), p);
        lemma_vc_step(s.v, p, q.last(), 2);
        assert(p.push(q.last()) =~= q);
        if vc_body(s.v, 2) {
            let c = vc_content(p, 2, s.v.n);
            assert(c.push(q.last()).drop_last() =~= c);
        } else if p.len() < 2 {
            assert(vc_content(q, 2, sn_run(sn_init(rf), q).v.n) =~= vc_content(p, 2, s.v.n));
        }
    }
}

/// Step 2's server_name theorem: the machine decides `rfc_server_name`, and when it parses, the host compare
/// (P4) is the compare of its host_name against `rf`.
pub proof fn theorem_sn(rf: Seq<u8>, d: Seq<u8>)
    ensures sn_result(sn_run(sn_init(rf), d)) == rfc_server_name(d),
        sn_result(sn_run(sn_init(rf), d)) is Some ==> sn_run(sn_init(rf), d).l.hc == cm_fold(rf, host_or(sn_run(sn_init(rf), d).l.host)),
{
    lemma_sn_inv(rf, d);
    let s = sn_run(sn_init(rf), d);
    theorem_vc(s.v, d, 1, 0xffff);
    if vc_done(s.v, 2) {
        let c = vc_content(d, 2, s.v.n);
        lemma_snl_inv(rf, c);
        lemma_snl_end(s.l, c);
    }
}

pub proof fn theorem_sn_run_concat(s: SnS, a: Seq<u8>, b: Seq<u8>)
    ensures sn_run(sn_run(s, a), b) == sn_run(s, a + b),
    decreases b.len(),
{
    hide(sn_step);
    if b.len() == 0 { assert(a + b =~= a); } else {
        theorem_sn_run_concat(s, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

// =============================================================================
// Layer 3a: the body dispatch, one machine per recognized extension, each started with what it compares or
// looks up (CH1's field, the table)
// =============================================================================

pub enum BodyS {
    Ks(KsS),
    Sn(SnS),
    /// supported_groups, signature_algorithms, signature_algorithms_cert, supported_versions.
    L16(u16, L16S),
    Al(AlS),
    Pk(PkS),
    /// early_data: a byte was seen.
    Ed(bool),
    Ck(Vc),
    Pm(PmS),
    Tp(TpB),
    Skip,
}

pub open spec fn is_l16(t: u16) -> bool {
    t == EXT_SUPPORTED_GROUPS || t == EXT_SIGNATURE_ALGORITHMS || t == EXT_SUPPORTED_VERSIONS
        || t == EXT_SIGNATURE_ALGORITHMS_CERT
}

pub open spec fn l16_ce(t: u16) -> nat {
    if t == EXT_SUPPORTED_VERSIONS { 254 } else if t == EXT_SUPPORTED_GROUPS { 0xffff } else { 0xfffe }
}

pub open spec fn opt_or<T>(o: Option<Seq<T>>) -> Seq<T> {
    match o { Some(x) => x, None => seq![] }
}

/// CH1's list a u16 body compares against.
pub open spec fn l16_ref(env: ChEnv, t: u16) -> Seq<u16> {
    match env.k {
        None => seq![],
        Some(v) => if t == EXT_SUPPORTED_VERSIONS { v.versions }
            else if t == EXT_SUPPORTED_GROUPS { opt_or(v.groups) }
            else if t == EXT_SIGNATURE_ALGORITHMS { v.sig_algs }
            else { opt_or(v.sig_algs_cert) },
    }
}

/// supported_versions looks for TLS 1.3, supported_groups for secp256r1, the scheme lists for the table.
pub open spec fn l16_lp(env: ChEnv, t: u16) -> LP {
    LP {
        tgt: if t == EXT_SUPPORTED_VERSIONS { TLS13 } else { SECP256R1 },
        d: if t == EXT_SIGNATURE_ALGORITHMS || t == EXT_SIGNATURE_ALGORITHMS_CERT { env.cfg.d } else { seq![] },
        r: l16_ref(env, t),
    }
}

pub open spec fn al_ref(env: ChEnv) -> Seq<u8> {
    match env.k { Some(v) => match v.alpn { Some(l) => alpn_bytes(l), None => seq![] }, None => seq![] }
}

pub open spec fn sn_ref(env: ChEnv) -> Seq<u8> {
    match env.k { Some(v) => host_or(v.server_name), None => seq![] }
}

pub open spec fn tp_ref(env: ChEnv) -> Seq<u8> {
    match env.k { Some(v) => v.transport_params, None => seq![] }
}

pub open spec fn body_init(env: ChEnv, t: u16) -> BodyS {
    if t == EXT_KEY_SHARE { BodyS::Ks(ks_init()) }
    else if t == EXT_SERVER_NAME { BodyS::Sn(sn_init(sn_ref(env))) }
    else if t == EXT_QUIC_TRANSPORT_PARAMETERS { BodyS::Tp(tp_init(tp_ref(env))) }
    else if is_l16(t) { BodyS::L16(t, l16_init(l16_lp(env, t))) }
    else if t == EXT_ALPN { BodyS::Al(al_init(al_ref(env))) }
    else if t == EXT_PRE_SHARED_KEY { BodyS::Pk(pk_init()) }
    else if t == EXT_EARLY_DATA { BodyS::Ed(false) }
    else if t == EXT_COOKIE { BodyS::Ck(vc_init()) }
    else if t == EXT_PSK_KEY_EXCHANGE_MODES { BodyS::Pm(pm_init()) }
    else { BodyS::Skip }
}

pub open spec fn body_step(s: BodyS, b: u8) -> BodyS {
    match s {
        BodyS::Ks(k) => BodyS::Ks(ks_step(k, b)),
        BodyS::Sn(x) => BodyS::Sn(sn_step(x, b)),
        BodyS::L16(t, u) => BodyS::L16(t, l16_step(len_width(l16_ce(t)), u, b)),
        BodyS::Al(a) => BodyS::Al(al_step(a, b)),
        BodyS::Pk(p) => BodyS::Pk(pk_step(p, b)),
        BodyS::Ed(_) => BodyS::Ed(true),
        BodyS::Ck(v) => BodyS::Ck(vc_step(v, b, 2)),
        BodyS::Pm(m) => BodyS::Pm(pm_step(m, b)),
        BodyS::Tp(r) => BodyS::Tp(tp_step(r, b)),
        BodyS::Skip => BodyS::Skip,
    }
}

pub open spec fn body_run(s: BodyS, q: Seq<u8>) -> BodyS
    decreases q.len(),
{
    if q.len() == 0 { s } else { body_step(body_run(s, q.drop_last()), q.last()) }
}

pub proof fn lemma_body_run(s: BodyS, q: Seq<u8>)
    ensures
        body_run(s, q) == (match s {
            BodyS::Ks(k) => BodyS::Ks(ks_run(k, q)),
            BodyS::Sn(x) => BodyS::Sn(sn_run(x, q)),
            BodyS::L16(t, u) => BodyS::L16(t, l16_run(len_width(l16_ce(t)), u, q)),
            BodyS::Al(a) => BodyS::Al(al_run(a, q)),
            BodyS::Pk(p) => BodyS::Pk(pk_run(p, q)),
            BodyS::Ed(e) => BodyS::Ed(ed_run(e, q)),
            BodyS::Ck(v) => BodyS::Ck(vc_run(v, q, 2)),
            BodyS::Pm(m) => BodyS::Pm(pm_run(m, q)),
            BodyS::Tp(r) => BodyS::Tp(tp_run(r, q)),
            BodyS::Skip => BodyS::Skip,
        }),
    decreases q.len(),
{
    if q.len() > 0 {
        lemma_body_run(s, q.drop_last());
    }
}

// =============================================================================
// Layer 3b: recursive views of an extension list (no quantifier in the machine invariant)
// =============================================================================

pub open spec fn tyset(x: Seq<SpecExt>) -> Set<u16>
    decreases x.len(),
{
    if x.len() == 0 { Set::empty() } else { tyset(x.drop_last()).insert(x.last().ty) }
}

/// The three block rules, decided at each extension's type: a seen type, a pre_shared_key before it, oid_filters.
pub open spec fn ext_bad(x: Seq<SpecExt>) -> bool
    decreases x.len(),
{
    if x.len() == 0 { false } else {
        let p = x.drop_last();
        let t = x.last().ty;
        ext_bad(p) || tyset(p).contains(t) || tyset(p).contains(EXT_PRE_SHARED_KEY) || t == EXT_OID_FILTERS
    }
}

/// Each type's first body, run through its machine.
pub open spec fn ext_bodies(env: ChEnv, x: Seq<SpecExt>) -> Map<u16, BodyS>
    decreases x.len(),
{
    if x.len() == 0 { Map::empty() } else {
        let m = ext_bodies(env, x.drop_last());
        let e = x.last();
        if m.contains_key(e.ty) { m } else { m.insert(e.ty, body_run(body_init(env, e.ty), e.data)) }
    }
}

pub proof fn lemma_tyset(x: Seq<SpecExt>, t: u16)
    ensures tyset(x).contains(t) == exists|i: int| 0 <= i < x.len() && #[trigger] x[i].ty == t,
    decreases x.len(),
{
    if x.len() > 0 {
        let p = x.drop_last();
        lemma_tyset(p, t);
        if tyset(p).contains(t) {
            let i = choose|i: int| 0 <= i < p.len() && #[trigger] p[i].ty == t;
            assert(x[i] == p[i]);
        } else if x.last().ty == t {
            assert(x[x.len() - 1].ty == t);
        } else {
            assert forall|i: int| 0 <= i < x.len() implies #[trigger] x[i].ty != t by {
                if i < p.len() { assert(x[i] == p[i]); }
            }
        }
    }
}

proof fn lemma_dup_push(x: Seq<SpecExt>)
    requires x.len() > 0,
    ensures (exists|i: int, j: int| 0 <= i < j < x.len() && #[trigger] x[i].ty == #[trigger] x[j].ty)
        == ((exists|i: int, j: int| 0 <= i < j < x.drop_last().len() && #[trigger] x.drop_last()[i].ty == #[trigger] x.drop_last()[j].ty)
            || tyset(x.drop_last()).contains(x.last().ty)),
{
    let p = x.drop_last();
    let e = x.last();
    let n = x.len() - 1;
    lemma_tyset(p, e.ty);
    assert(forall|i: int| 0 <= i < p.len() ==> #[trigger] x[i] == p[i]);
    assert(x[n] == e);
    if exists|i: int, j: int| 0 <= i < j < x.len() && #[trigger] x[i].ty == #[trigger] x[j].ty {
        let (i, j) = choose|i: int, j: int| 0 <= i < j < x.len() && #[trigger] x[i].ty == #[trigger] x[j].ty;
        if j < n { assert(p[i].ty == p[j].ty); } else { assert(p[i].ty == e.ty); }
    }
    if exists|i: int, j: int| 0 <= i < j < p.len() && #[trigger] p[i].ty == #[trigger] p[j].ty {
        let (i, j) = choose|i: int, j: int| 0 <= i < j < p.len() && #[trigger] p[i].ty == #[trigger] p[j].ty;
        assert(x[i].ty == x[j].ty);
    }
    if tyset(p).contains(e.ty) {
        let i = choose|i: int| 0 <= i < p.len() && #[trigger] p[i].ty == e.ty;
        assert(x[i].ty == x[n].ty);
    }
}

proof fn lemma_psk_push(x: Seq<SpecExt>)
    requires x.len() > 0,
    ensures
        (exists|i: int| 0 <= i < x.len() && #[trigger] x[i].ty == EXT_PRE_SHARED_KEY && i != x.len() - 1)
            == tyset(x.drop_last()).contains(EXT_PRE_SHARED_KEY),
        (exists|i: int| 0 <= i < x.drop_last().len() && #[trigger] x.drop_last()[i].ty == EXT_PRE_SHARED_KEY
            && i != x.drop_last().len() - 1) ==> tyset(x.drop_last()).contains(EXT_PRE_SHARED_KEY),
{
    let p = x.drop_last();
    lemma_tyset(p, EXT_PRE_SHARED_KEY);
    assert(forall|i: int| 0 <= i < p.len() ==> #[trigger] x[i] == p[i]);
    if exists|i: int| 0 <= i < x.len() && #[trigger] x[i].ty == EXT_PRE_SHARED_KEY && i != x.len() - 1 {
        let i = choose|i: int| 0 <= i < x.len() && #[trigger] x[i].ty == EXT_PRE_SHARED_KEY && i != x.len() - 1;
        assert(p[i].ty == EXT_PRE_SHARED_KEY);
    }
    if tyset(p).contains(EXT_PRE_SHARED_KEY) {
        let i = choose|i: int| 0 <= i < p.len() && #[trigger] p[i].ty == EXT_PRE_SHARED_KEY;
        assert(x[i].ty == EXT_PRE_SHARED_KEY);
    }
}

proof fn lemma_oid_push(x: Seq<SpecExt>)
    requires x.len() > 0,
    ensures (exists|i: int| 0 <= i < x.len() && #[trigger] x[i].ty == EXT_OID_FILTERS)
        == ((exists|i: int| 0 <= i < x.drop_last().len() && #[trigger] x.drop_last()[i].ty == EXT_OID_FILTERS)
            || x.last().ty == EXT_OID_FILTERS),
{
    let p = x.drop_last();
    let n = x.len() - 1;
    assert(forall|i: int| 0 <= i < p.len() ==> #[trigger] x[i] == p[i]);
    if exists|i: int| 0 <= i < x.len() && #[trigger] x[i].ty == EXT_OID_FILTERS {
        let i = choose|i: int| 0 <= i < x.len() && #[trigger] x[i].ty == EXT_OID_FILTERS;
        if i < n { assert(p[i].ty == EXT_OID_FILTERS); }
    }
    if exists|i: int| 0 <= i < p.len() && #[trigger] p[i].ty == EXT_OID_FILTERS {
        let i = choose|i: int| 0 <= i < p.len() && #[trigger] p[i].ty == EXT_OID_FILTERS;
        assert(x[i].ty == EXT_OID_FILTERS);
    }
    if x.last().ty == EXT_OID_FILTERS { assert(x[n].ty == EXT_OID_FILTERS); }
}

/// The recursive rule set equals `rfc_ch_ext_check`.
pub proof fn lemma_ext_bad(x: Seq<SpecExt>)
    ensures ext_bad(x) == rfc_ch_ext_check(x) is Err,
    decreases x.len(),
{
    if x.len() > 0 {
        lemma_ext_bad(x.drop_last());
        lemma_dup_push(x);
        lemma_psk_push(x);
        lemma_oid_push(x);
    }
}

pub proof fn lemma_find_push(x: Seq<SpecExt>, e: SpecExt, t: u16)
    ensures spec_find(x.push(e), t) == (if spec_find(x, t) is Some { spec_find(x, t) } else if e.ty == t { Some(e.data) } else { None }),
    decreases x.len(),
{
    if x.len() == 0 {
        assert(x.push(e)[0] == e);
        assert(x.push(e).skip(1) =~= Seq::<SpecExt>::empty());
        assert(spec_find(Seq::<SpecExt>::empty(), t) is None);
    } else {
        assert(x.push(e)[0] == x[0]);
        assert(x.push(e).skip(1) =~= x.skip(1).push(e));
        lemma_find_push(x.skip(1), e, t);
    }
}

/// `ext_bodies` holds each type's first body, run; its domain is the types seen.
pub proof fn lemma_ext_bodies(env: ChEnv, x: Seq<SpecExt>, t: u16)
    ensures
        ext_bodies(env, x).dom() == tyset(x),
        ext_bodies(env, x).contains_key(t) == spec_find(x, t) is Some,
        ext_bodies(env, x).contains_key(t) ==> ext_bodies(env, x)[t] == body_run(body_init(env, t), spec_find(x, t)->Some_0),
    decreases x.len(),
{
    if x.len() > 0 {
        let p = x.drop_last();
        lemma_ext_bodies(env, p, t);
        lemma_find_push(p, x.last(), t);
        assert(p.push(x.last()) =~= x);
        assert(ext_bodies(env, x).dom() =~= tyset(x));
    }
}

// =============================================================================
// Layer 3c: the extension-list machine (Extension extensions content), D8's rules at each type
// =============================================================================

/// The entry cursor, the current body (`Skip` for a repeated type), the types seen (the bitmap), each type's
/// first body (ghost: Task 15 keeps one field per recognized type), the rule flag, `d` (ghost) where the
/// current entry starts.
pub struct ExtL { pub e: Ec, pub cur: BodyS, pub seen: Set<u16>, pub bodies: Map<u16, BodyS>, pub flag: bool, pub d: nat }

pub open spec fn extl_init() -> ExtL {
    ExtL { e: ec_init(), cur: BodyS::Skip, seen: Set::empty(), bodies: Map::empty(), flag: false, d: 0 }
}

pub open spec fn extl_step(env: ChEnv, s: ExtL, b: u8) -> ExtL {
    let e2 = ec_step(s.e, b, 2);
    let cur1 = if ec_body(s.e, 2) { body_step(s.cur, b) } else { s.cur };
    if s.e.hv.k == 1 {
        let ty = e2.hv.n as u16;
        ExtL {
            e: e2,
            cur: if s.seen.contains(ty) { BodyS::Skip } else { body_init(env, ty) },
            seen: s.seen.insert(ty),
            flag: s.flag || s.seen.contains(ty) || s.seen.contains(EXT_PRE_SHARED_KEY) || ty == EXT_OID_FILTERS,
            ..s
        }
    } else if ec_done(e2, 2) {
        let ty = e2.hv.n as u16;
        ExtL {
            e: ec_init(), cur: BodyS::Skip,
            bodies: if s.bodies.contains_key(ty) { s.bodies } else { s.bodies.insert(ty, cur1) },
            d: s.d + e2.hv.k,
            ..s
        }
    } else {
        ExtL { e: e2, cur: cur1, ..s }
    }
}

pub open spec fn extl_run(env: ChEnv, s: ExtL, q: Seq<u8>) -> ExtL
    decreases q.len(),
{
    if q.len() == 0 { s } else { extl_step(env, extl_run(env, s, q.drop_last()), q.last()) }
}

pub open spec fn extl_ok(s: ExtL) -> bool { s.e.hv.k == 0 }

/// The current entry's body start: `Skip` for a type seen before.
pub open spec fn cur_init(env: ChEnv, x: Seq<SpecExt>, ty: u16) -> BodyS {
    if tyset(x).contains(ty) { BodyS::Skip } else { body_init(env, ty) }
}

#[verifier::opaque]
pub open spec fn extl_inv(env: ChEnv, s: ExtL, q: Seq<u8>) -> bool {
    let r = q.skip(s.d as int);
    let x = rfc_ext_list(q.take(s.d as int))->Some_0;
    let ty = s.e.hv.n as u16;
    &&& s.d <= q.len()
    &&& rfc_ext_list(q.take(s.d as int)) is Some
    &&& ec_inv(s.e, r, 2)
    &&& ec_open(s.e, 2)
    &&& s.bodies == ext_bodies(env, x)
    &&& s.e.hv.k < 2 ==> s.seen == tyset(x) && s.flag == ext_bad(x)
    &&& s.e.hv.k >= 2 ==> {
        &&& s.seen == tyset(x).insert(ty)
        &&& s.flag == (ext_bad(x) || tyset(x).contains(ty) || tyset(x).contains(EXT_PRE_SHARED_KEY) || ty == EXT_OID_FILTERS)
        &&& s.cur == body_run(cur_init(env, x, ty), ec_content(s.e, r, 2))
    }
}

pub proof fn lemma_extl_append(a: Seq<u8>, t: Seq<u8>)
    requires rfc_ext_list(a) is Some,
    ensures rfc_ext_list(a + t) == (match rfc_ext_list(t) {
        None => None,
        Some(lt) => Some(rfc_ext_list(a)->Some_0 + lt),
    }),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + t =~= t);
        if let Some(lt) = rfc_ext_list(t) { assert(rfc_ext_list(a)->Some_0 + lt =~= lt); }
    } else {
        let q = a + t;
        let (data, rest) = rfc_vec(a.skip(2), 0, 0xffff)->Some_0;
        assert(q.skip(2) =~= a.skip(2) + t);
        lemma_vec_append(a.skip(2), t, 0, 0xffff);
        assert(q[0] == a[0] && q[1] == a[1]);
        lemma_extl_append(rest, t);
        if let Some(lt) = rfc_ext_list(t) {
            let ent = SpecExt { ty: be(a, 2) as u16, data };
            let tl = rfc_ext_list(rest)->Some_0;
            assert(seq![ent] + (tl + lt) =~= (seq![ent] + tl) + lt);
        }
    }
}

proof fn lemma_extl_one(e: Ec, r: Seq<u8>)
    requires ec_inv(e, r, 2), ec_done(e, 2),
    ensures rfc_ext_list(r) == Some(seq![SpecExt { ty: e.hv.n as u16, data: ec_content(e, r, 2) }]),
{
    let c = r.skip(2);
    theorem_vc(e.lv, c, 0, 0xffff);
    lemma_vec_split(c, Seq::<u8>::empty(), 0, 0xffff);
    assert(c + Seq::<u8>::empty() =~= c);
    let x = rfc_vec(c, 0, 0xffff)->Some_0;
    assert(rfc_ext_list(x.1) == Some(Seq::<SpecExt>::empty()));
    let ent = SpecExt { ty: e.hv.n as u16, data: ec_content(e, r, 2) };
    assert(seq![ent] + Seq::<SpecExt>::empty() =~= seq![ent]);
}

proof fn lemma_extl_step_hdr(env: ChEnv, s: ExtL, p: Seq<u8>, b: u8)
    requires extl_inv(env, s, p), s.e.hv.k == 1,
    ensures extl_inv(env, extl_step(env, s, b), p.push(b)),
{
    reveal(extl_inv);
    let q = p.push(b);
    let r = p.skip(s.d as int);
    assert(q.take(s.d as int) =~= p.take(s.d as int));
    assert(q.skip(s.d as int) =~= r.push(b));
    lemma_ec_step(s.e, r, b, 2);
    let t = extl_step(env, s, b);
    assert(ec_content(t.e, r.push(b), 2) =~= Seq::<u8>::empty());
}

/// A completed entry extends the parsed list.
proof fn lemma_extl_done_list(p: Seq<u8>, d: nat, e2: Ec, b: u8)
    requires d <= p.len(), rfc_ext_list(p.take(d as int)) is Some, ec_inv(e2, p.skip(d as int).push(b), 2), ec_done(e2, 2),
    ensures ({
        let q = p.push(b);
        let x = rfc_ext_list(p.take(d as int))->Some_0;
        let ent = SpecExt { ty: e2.hv.n as u16, data: ec_content(e2, p.skip(d as int).push(b), 2) };
        &&& d + e2.hv.k == q.len()
        &&& q.take(q.len() as int) == q
        &&& q.skip(q.len() as int) == Seq::<u8>::empty()
        &&& rfc_ext_list(q) == Some(x.push(ent))
        &&& x.push(ent).drop_last() == x
    }),
{
    let q = p.push(b);
    let r2 = p.skip(d as int).push(b);
    let x = rfc_ext_list(p.take(d as int))->Some_0;
    lemma_extl_one(e2, r2);
    lemma_extl_append(p.take(d as int), r2);
    assert(p.take(d as int) + r2 =~= q);
    assert(q.take(q.len() as int) =~= q);
    assert(q.skip(q.len() as int) =~= Seq::<u8>::empty());
    let ent = SpecExt { ty: e2.hv.n as u16, data: ec_content(e2, r2, 2) };
    assert(x + seq![ent] =~= x.push(ent));
    assert(x.push(ent).drop_last() =~= x);
}

/// The rule flag, the type set and the bodies after an entry completes.
proof fn lemma_extl_done_fields(env: ChEnv, bodies: Map<u16, BodyS>, seen: Set<u16>, flag: bool, x: Seq<SpecExt>, ent: SpecExt, cur1: BodyS)
    requires
        bodies == ext_bodies(env, x),
        seen == tyset(x).insert(ent.ty),
        flag == (ext_bad(x) || tyset(x).contains(ent.ty) || tyset(x).contains(EXT_PRE_SHARED_KEY) || ent.ty == EXT_OID_FILTERS),
        cur1 == body_run(cur_init(env, x, ent.ty), ent.data),
    ensures
        (if bodies.contains_key(ent.ty) { bodies } else { bodies.insert(ent.ty, cur1) }) == ext_bodies(env, x.push(ent)),
        seen == tyset(x.push(ent)),
        flag == ext_bad(x.push(ent)),
{
    let x2 = x.push(ent);
    assert(x2.drop_last() =~= x);
    assert(x2.last() == ent);
    lemma_ext_bodies(env, x, ent.ty);
}

/// The invariant at an entry boundary.
proof fn lemma_extl_idle(env: ChEnv, t: ExtL, q: Seq<u8>)
    requires
        t.e == ec_init(), t.d == q.len(), rfc_ext_list(q) is Some,
        t.bodies == ext_bodies(env, rfc_ext_list(q)->Some_0),
        t.seen == tyset(rfc_ext_list(q)->Some_0),
        t.flag == ext_bad(rfc_ext_list(q)->Some_0),
    ensures extl_inv(env, t, q),
{
    reveal(extl_inv);
    assert(q.take(q.len() as int) =~= q);
    assert(q.skip(q.len() as int) =~= Seq::<u8>::empty());
}

proof fn lemma_extl_step_done(env: ChEnv, s: ExtL, p: Seq<u8>, b: u8)
    requires extl_inv(env, s, p), s.e.hv.k != 1, ec_done(ec_step(s.e, b, 2), 2),
    ensures extl_inv(env, extl_step(env, s, b), p.push(b)),
{
    reveal(extl_inv);
    let r = p.skip(s.d as int);
    let e2 = ec_step(s.e, b, 2);
    let r2 = r.push(b);
    let x = rfc_ext_list(p.take(s.d as int))->Some_0;
    lemma_ec_step(s.e, r, b, 2);
    lemma_extl_done_list(p, s.d, e2, b);
    let ent = SpecExt { ty: e2.hv.n as u16, data: ec_content(e2, r2, 2) };
    let c = ec_content(s.e, r, 2);
    let cur1 = if ec_body(s.e, 2) { body_step(s.cur, b) } else { s.cur };
    if ec_body(s.e, 2) {
        assert(c.push(b).drop_last() =~= c);
    }
    assert(cur1 == body_run(cur_init(env, x, ent.ty), ent.data));
    lemma_extl_done_fields(env, s.bodies, s.seen, s.flag, x, ent, cur1);
    lemma_extl_idle(env, extl_step(env, s, b), p.push(b));
}

proof fn lemma_extl_step_more(env: ChEnv, s: ExtL, p: Seq<u8>, b: u8)
    requires extl_inv(env, s, p), s.e.hv.k != 1, !ec_done(ec_step(s.e, b, 2), 2),
    ensures extl_inv(env, extl_step(env, s, b), p.push(b)),
{
    reveal(extl_inv);
    let q = p.push(b);
    let r = p.skip(s.d as int);
    assert(q.take(s.d as int) =~= p.take(s.d as int));
    assert(q.skip(s.d as int) =~= r.push(b));
    lemma_ec_step(s.e, r, b, 2);
    if s.e.hv.k >= 2 {
        let x = rfc_ext_list(p.take(s.d as int))->Some_0;
        let c = ec_content(s.e, r, 2);
        if ec_body(s.e, 2) {
            assert(c.push(b).drop_last() =~= c);
        }
    }
}

proof fn lemma_extl_step(env: ChEnv, s: ExtL, p: Seq<u8>, b: u8)
    requires extl_inv(env, s, p),
    ensures extl_inv(env, extl_step(env, s, b), p.push(b)),
{
    if s.e.hv.k == 1 { lemma_extl_step_hdr(env, s, p, b); }
    else if ec_done(ec_step(s.e, b, 2), 2) { lemma_extl_step_done(env, s, p, b); }
    else { lemma_extl_step_more(env, s, p, b); }
}

proof fn lemma_extl_inv(env: ChEnv, q: Seq<u8>)
    ensures extl_inv(env, extl_run(env, extl_init(), q), q),
    decreases q.len(),
{
    if q.len() == 0 {
        reveal(extl_inv);
        assert(q.take(0) =~= Seq::<u8>::empty());
        assert(q.skip(0) =~= q);
        assert(ext_bodies(env, Seq::<SpecExt>::empty()) == Map::<u16, BodyS>::empty());
    } else {
        lemma_extl_inv(env, q.drop_last());
        lemma_extl_step(env, extl_run(env, extl_init(), q.drop_last()), q.drop_last(), q.last());
        assert(q.drop_last().push(q.last()) =~= q);
    }
}

/// At the content's end the list machine decides `rfc_ext_list` and its block rules and bodies.
pub proof fn lemma_extl_end(env: ChEnv, s: ExtL, c: Seq<u8>)
    requires extl_inv(env, s, c),
    ensures
        (rfc_ext_list(c) is Some) == extl_ok(s),
        extl_ok(s) ==> s.flag == ext_bad(rfc_ext_list(c)->Some_0) && s.bodies == ext_bodies(env, rfc_ext_list(c)->Some_0)
            && s.seen == tyset(rfc_ext_list(c)->Some_0),
{
    reveal(extl_inv);
    let r = c.skip(s.d as int);
    assert(c.take(s.d as int) + r =~= c);
    lemma_extl_append(c.take(s.d as int), r);
    if extl_ok(s) {
        assert(r =~= Seq::<u8>::empty());
        let x = rfc_ext_list(c.take(s.d as int))->Some_0;
        assert(x + Seq::<SpecExt>::empty() =~= x);
    } else if r.len() >= 2 {
        theorem_vc(s.e.lv, r.skip(2), 0, 0xffff);
    }
}

pub proof fn theorem_extl_run_concat(env: ChEnv, s: ExtL, a: Seq<u8>, b: Seq<u8>)
    ensures extl_run(env, extl_run(env, s, a), b) == extl_run(env, s, a + b),
    decreases b.len(),
{
    hide(extl_step);
    if b.len() == 0 { assert(a + b =~= a); } else {
        theorem_extl_run_concat(env, s, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

// =============================================================================
// Layer 4a: the extension block (Extension extensions<0..2^16-1>, absent when the body ends)
// =============================================================================

pub struct XbS { pub v: Vc, pub l: ExtL }

pub open spec fn xb_init() -> XbS { XbS { v: vc_init(), l: extl_init() } }

pub open spec fn xb_step(env: ChEnv, s: XbS, b: u8) -> XbS {
    XbS { v: vc_step(s.v, b, 2), l: if vc_body(s.v, 2) { extl_step(env, s.l, b) } else { s.l } }
}

pub open spec fn xb_run(env: ChEnv, s: XbS, q: Seq<u8>) -> XbS
    decreases q.len(),
{
    if q.len() == 0 { s } else { xb_step(env, xb_run(env, s, q.drop_last()), q.last()) }
}

pub open spec fn xb_ok(s: XbS) -> bool { s.v.k == 0 || (vc_done(s.v, 2) && extl_ok(s.l)) }

pub open spec fn xb_inv(env: ChEnv, s: XbS, q: Seq<u8>) -> bool {
    vc_inv(s.v, q, 2) && s.l == extl_run(env, extl_init(), vc_content(q, 2, s.v.n))
}

proof fn lemma_xb_inv(env: ChEnv, q: Seq<u8>)
    ensures xb_inv(env, xb_run(env, xb_init(), q), q),
    decreases q.len(),
{
    if q.len() > 0 {
        let p = q.drop_last();
        lemma_xb_inv(env, p);
        let s = xb_run(env, xb_init(), p);
        lemma_vc_step(s.v, p, q.last(), 2);
        assert(p.push(q.last()) =~= q);
        if vc_body(s.v, 2) {
            let c = vc_content(p, 2, s.v.n);
            assert(c.push(q.last()).drop_last() =~= c);
        } else if p.len() < 2 {
            assert(vc_content(q, 2, xb_run(env, xb_init(), q).v.n) =~= vc_content(p, 2, s.v.n));
        }
    }
}

/// The extensions a block holds (none when absent or malformed).
pub open spec fn block_exts(r: Seq<u8>) -> Seq<SpecExt> {
    match rfc_ch_ext_block(r) { Some(Some(x)) => x, _ => seq![] }
}

/// The block machine decides `rfc_ch_ext_block`, its rule flag and its bodies.
pub proof fn theorem_xb(env: ChEnv, r: Seq<u8>)
    ensures
        (rfc_ch_ext_block(r) is Some) == xb_ok(xb_run(env, xb_init(), r)),
        xb_ok(xb_run(env, xb_init(), r)) ==> xb_run(env, xb_init(), r).l.flag == ext_bad(block_exts(r))
            && xb_run(env, xb_init(), r).l.bodies == ext_bodies(env, block_exts(r)),
{
    lemma_xb_inv(env, r);
    let s = xb_run(env, xb_init(), r);
    if r.len() == 0 {
        assert(ext_bodies(env, Seq::<SpecExt>::empty()) == Map::<u16, BodyS>::empty());
    } else {
        theorem_vc(s.v, r, 0, 0xffff);
        if vc_done(s.v, 2) {
            let c = vc_content(r, 2, s.v.n);
            lemma_extl_inv(env, c);
            lemma_extl_end(env, s.l, c);
        }
    }
}

pub proof fn theorem_xb_run_concat(env: ChEnv, s: XbS, a: Seq<u8>, b: Seq<u8>)
    ensures xb_run(env, xb_run(env, s, a), b) == xb_run(env, s, a + b),
    decreases b.len(),
{
    hide(xb_step);
    if b.len() == 0 { assert(a + b =~= a); } else {
        theorem_xb_run_concat(env, s, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

// =============================================================================
// Layer 4b: the field layer (RFC 8446 §4.1.2) against rfc_ch_fields
// =============================================================================

/// Phase 0: legacy_version and random (34 bytes); 1: legacy_session_id<0..32>; 2: cipher_suites<2..2^16-2>;
/// 3: legacy_compression_methods<1..2^8-1>; 4: the extension block to the body's end.
pub struct ChS {
    pub ch1: Option<ChKeptView>,
    pub ph: nat,
    pub pre: Seq<u8>,
    pub v: Vc,
    pub raw: Seq<u8>,
    pub cs: U16,
    pub sid: Seq<u8>,
    pub comp: Seq<u8>,
    pub xb: XbS,
    pub bad: bool,
    /// cipher_suites' summaries (P5: TLS_AES_128_GCM_SHA256 offered) and compare against CH1's (P4).
    pub csm: LSum,
}

/// What the cipher_suites list looks for: TLS_AES_128_GCM_SHA256, and CH1's suites.
pub open spec fn cs_lp(ch1: Option<ChKeptView>) -> LP {
    LP { tgt: TLS_AES_128_GCM_SHA256, d: seq![], r: match ch1 { Some(k) => k.cipher_suites, None => seq![] } }
}

pub open spec fn ch_env(cfg: CfgTable, s: ChS) -> ChEnv {
    ChEnv { cfg, k: s.ch1 }
}

pub open spec fn ch_init(ch1: Option<ChKeptView>) -> ChS {
    ChS { ch1, ph: 0, pre: seq![], v: vc_init(), raw: seq![], cs: u16_init(), sid: seq![], comp: seq![], xb: xb_init(), bad: false, csm: lsum_init() }
}

pub open spec fn ph_w(ph: nat) -> nat { if ph == 2 { 2 } else { 1 } }
pub open spec fn ph_fl(ph: nat) -> nat { if ph == 1 { 0 } else if ph == 2 { 2 } else { 1 } }
pub open spec fn ph_ce(ph: nat) -> nat { if ph == 1 { 32 } else if ph == 2 { 0xfffe } else { 255 } }

/// A vector length the field layer accepts (cipher_suites: also even, decided at its length).
pub open spec fn ph_len_ok(ph: nat, n: nat) -> bool {
    ph_fl(ph) <= n && n <= ph_ce(ph) && (ph == 2 ==> n % 2 == 0)
}

pub open spec fn ch_step(cfg: CfgTable, s: ChS, b: u8) -> ChS {
    if s.bad { s }
    else if s.ph == 0 {
        if s.pre.len() + 1 == 34 { ChS { ph: 1, pre: s.pre.push(b), ..s } } else { ChS { pre: s.pre.push(b), ..s } }
    } else if s.ph < 4 {
        let w = ph_w(s.ph);
        let v2 = vc_step(s.v, b, w);
        let raw2 = if vc_body(s.v, w) && s.ph != 2 { s.raw.push(b) } else { s.raw };
        let cs2 = if vc_body(s.v, w) && s.ph == 2 { u16_step(s.cs, b) } else { s.cs };
        let csm2 = if vc_body(s.v, w) && s.ph == 2 && s.cs.odd {
            lsum_add(cs_lp(s.ch1), s.csm, (s.cs.hi as nat * 256 + b as nat) as u16)
        } else {
            s.csm
        };
        if v2.k == w && !ph_len_ok(s.ph, v2.n) {
            ChS { bad: true, ..s }
        } else if vc_done(v2, w) {
            ChS {
                ph: s.ph + 1, v: vc_init(), raw: seq![], cs: if s.ph == 1 { u16_init() } else { cs2 },
                sid: if s.ph == 1 { raw2 } else { s.sid },
                comp: if s.ph == 3 { raw2 } else { s.comp },
                csm: csm2,
                ..s
            }
        } else {
            ChS { v: v2, raw: raw2, cs: cs2, csm: csm2, ..s }
        }
    } else {
        ChS { xb: xb_step(ch_env(cfg, s), s.xb, b), ..s }
    }
}

pub open spec fn ch_run(cfg: CfgTable, s: ChS, q: Seq<u8>) -> ChS
    decreases q.len(),
{
    if q.len() == 0 { s } else { ch_step(cfg, ch_run(cfg, s, q.drop_last()), q.last()) }
}

pub proof fn theorem_ch_run_concat(cfg: CfgTable, s: ChS, a: Seq<u8>, b: Seq<u8>)
    ensures ch_run(cfg, ch_run(cfg, s, a), b) == ch_run(cfg, s, a + b),
    decreases b.len(),
{
    hide(ch_step);
    if b.len() == 0 { assert(a + b =~= a); } else {
        theorem_ch_run_concat(cfg, s, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

pub open spec fn ch_fields_ok(s: ChS) -> bool { !s.bad && s.ph == 4 && xb_ok(s.xb) }

/// Where each field ends (from the retained lengths).
pub open spec fn ch_d1(s: ChS) -> nat { 35 + s.sid.len() }
pub open spec fn ch_d2(s: ChS) -> nat { ch_d1(s) + 2 + 2 * s.cs.list.len() }
pub open spec fn ch_d3(s: ChS) -> nat { ch_d2(s) + 1 + s.comp.len() }
/// Where the current phase's vector starts.
pub open spec fn ch_d(s: ChS) -> nat {
    if s.ph == 1 { 34 } else if s.ph == 2 { ch_d1(s) } else if s.ph == 3 { ch_d2(s) } else { ch_d3(s) }
}

/// The completed fields of `q` (phases before `s.ph`).
pub open spec fn ch_done_inv(s: ChS, q: Seq<u8>) -> bool {
    &&& s.ph >= 1 ==> q.len() >= 34 && s.pre == q.take(34)
    &&& s.ph >= 2 ==> ch_d1(s) <= q.len() && rfc_vec_exact(q.subrange(34, ch_d1(s) as int), 0, 32) == Some(s.sid)
    &&& s.ph >= 3 ==> ch_d2(s) <= q.len() && rfc_vec_exact(q.subrange(ch_d1(s) as int, ch_d2(s) as int), 2, 0xfffe) is Some
        && s.cs == u16_run(u16_init(), rfc_vec_exact(q.subrange(ch_d1(s) as int, ch_d2(s) as int), 2, 0xfffe)->Some_0)
        && !s.cs.odd
    &&& s.ph >= 4 ==> ch_d3(s) <= q.len() && rfc_vec_exact(q.subrange(ch_d2(s) as int, ch_d3(s) as int), 1, 255) == Some(s.comp)
}

/// The current phase's vector, `r` from its start.
pub open spec fn ch_cur_inv(s: ChS, r: Seq<u8>) -> bool {
    let w = ph_w(s.ph);
    &&& !s.bad ==> {
        &&& vc_inv(s.v, r, w)
        &&& !(s.v.k >= w && s.v.k >= w + s.v.n)
        &&& s.v.k >= w ==> ph_len_ok(s.ph, s.v.n)
        &&& s.ph != 2 ==> s.raw == vc_content(r, w, s.v.n)
        &&& s.ph == 2 ==> s.cs == u16_run(u16_init(), vc_content(r, w, s.v.n))
    }
    &&& s.bad ==> r.len() >= w && !ph_len_ok(s.ph, be(r, w))
}

#[verifier::opaque]
pub open spec fn ch_inv(cfg: CfgTable, s: ChS, q: Seq<u8>) -> bool {
    &&& s.ph <= 4
    &&& s.ph == 0 ==> !s.bad && s.pre == q && q.len() < 34 && s.v == vc_init() && s.raw == Seq::<u8>::empty()
    &&& s.ph < 2 ==> s.cs == u16_init()
    &&& s.ph < 4 ==> s.xb == xb_init()
    &&& s.csm == lsum_fold(cs_lp(s.ch1), s.cs.list)
    &&& ch_done_inv(s, q)
    &&& 1 <= s.ph <= 3 ==> ch_d(s) <= q.len() && ch_cur_inv(s, q.skip(ch_d(s) as int))
    &&& s.ph == 4 ==> !s.bad && s.xb == xb_run(ch_env(cfg, s), xb_init(), q.skip(ch_d3(s) as int))
}

/// Completed-field facts survive one more byte.
proof fn lemma_ch_done_push(s: ChS, q: Seq<u8>, b: u8)
    requires ch_done_inv(s, q),
    ensures ch_done_inv(s, q.push(b)),
{
    let q2 = q.push(b);
    if s.ph >= 1 { assert(q2.take(34) =~= q.take(34)); }
    if s.ph >= 2 { assert(q2.subrange(34, ch_d1(s) as int) =~= q.subrange(34, ch_d1(s) as int)); }
    if s.ph >= 3 { assert(q2.subrange(ch_d1(s) as int, ch_d2(s) as int) =~= q.subrange(ch_d1(s) as int, ch_d2(s) as int)); }
    if s.ph >= 4 { assert(q2.subrange(ch_d2(s) as int, ch_d3(s) as int) =~= q.subrange(ch_d2(s) as int, ch_d3(s) as int)); }
}

proof fn lemma_ch_step_ph0(cfg: CfgTable, s: ChS, p: Seq<u8>, b: u8)
    requires ch_inv(cfg, s, p), s.ph == 0,
    ensures ch_inv(cfg, ch_step(cfg, s, b), p.push(b)),
{
    reveal(ch_inv);
    let q = p.push(b);
    if p.len() + 1 == 34 {
        assert(q.take(34) =~= q);
        assert(q.skip(34) =~= Seq::<u8>::empty());
    }
}

proof fn lemma_ch_step_bad(cfg: CfgTable, s: ChS, p: Seq<u8>, b: u8)
    requires ch_inv(cfg, s, p), s.bad,
    ensures ch_inv(cfg, ch_step(cfg, s, b), p.push(b)),
{
    reveal(ch_inv);
    let q = p.push(b);
    lemma_ch_done_push(s, p, b);
    let r = p.skip(ch_d(s) as int);
    assert(q.skip(ch_d(s) as int) =~= r.push(b));
    assert(r.push(b)[0] == r[0]);
    if ph_w(s.ph) == 2 { assert(r.push(b)[1] == r[1]); }
}

/// One byte of the current vector that neither completes it nor fails its length.
proof fn lemma_ch_step_more(cfg: CfgTable, s: ChS, p: Seq<u8>, b: u8)
    requires ch_inv(cfg, s, p), !s.bad, 1 <= s.ph <= 3,
        !(vc_step(s.v, b, ph_w(s.ph)).k == ph_w(s.ph) && !ph_len_ok(s.ph, vc_step(s.v, b, ph_w(s.ph)).n)),
        !vc_done(vc_step(s.v, b, ph_w(s.ph)), ph_w(s.ph)),
    ensures ch_inv(cfg, ch_step(cfg, s, b), p.push(b)),
{
    reveal(ch_inv);
    let q = p.push(b);
    let w = ph_w(s.ph);
    lemma_ch_done_push(s, p, b);
    let r = p.skip(ch_d(s) as int);
    assert(q.skip(ch_d(s) as int) =~= r.push(b));
    lemma_vc_step(s.v, r, b, w);
    let c = vc_content(r, w, s.v.n);
    if vc_body(s.v, w) { assert(c.push(b).drop_last() =~= c); }
    else { assert(vc_content(r.push(b), w, vc_step(s.v, b, w).n) =~= c); }
    if vc_body(s.v, ph_w(s.ph)) && s.ph == 2 && s.cs.odd {
        lemma_lsum_push(cs_lp(s.ch1), s.cs.list, (s.cs.hi as nat * 256 + b as nat) as u16);
    }
}

proof fn lemma_ch_step_tobad(cfg: CfgTable, s: ChS, p: Seq<u8>, b: u8)
    requires ch_inv(cfg, s, p), !s.bad, 1 <= s.ph <= 3,
        vc_step(s.v, b, ph_w(s.ph)).k == ph_w(s.ph) && !ph_len_ok(s.ph, vc_step(s.v, b, ph_w(s.ph)).n),
    ensures ch_inv(cfg, ch_step(cfg, s, b), p.push(b)),
{
    reveal(ch_inv);
    let q = p.push(b);
    let w = ph_w(s.ph);
    lemma_ch_done_push(s, p, b);
    let r = p.skip(ch_d(s) as int);
    assert(q.skip(ch_d(s) as int) =~= r.push(b));
    lemma_vc_step(s.v, r, b, w);
}

/// The vector of phase `s.ph` completes with this byte: it is `q[ch_d(s)..]` and its content is the field.
proof fn lemma_ch_vec_done(cfg: CfgTable, s: ChS, p: Seq<u8>, b: u8)
    requires ch_inv(cfg, s, p), !s.bad, 1 <= s.ph <= 3,
        !(vc_step(s.v, b, ph_w(s.ph)).k == ph_w(s.ph) && !ph_len_ok(s.ph, vc_step(s.v, b, ph_w(s.ph)).n)),
        vc_done(vc_step(s.v, b, ph_w(s.ph)), ph_w(s.ph)),
    ensures ({
        let q = p.push(b);
        let w = ph_w(s.ph);
        let c2 = vc_content(p.skip(ch_d(s) as int).push(b), w, vc_step(s.v, b, w).n);
        &&& ch_done_inv(s, q)
        &&& ch_d(s) + w + vc_step(s.v, b, w).n == q.len()
        &&& rfc_vec_exact(q.subrange(ch_d(s) as int, q.len() as int), ph_fl(s.ph), ph_ce(s.ph)) == Some(c2)
        &&& c2.len() == vc_step(s.v, b, w).n
        &&& s.ph != 2 ==> (if vc_body(s.v, w) { s.raw.push(b) } else { s.raw }) == c2
        &&& s.ph == 2 ==> (if vc_body(s.v, w) { u16_step(s.cs, b) } else { s.cs }) == u16_run(u16_init(), c2)
        &&& q.skip(q.len() as int) == Seq::<u8>::empty()
        &&& s.ph == 2 ==> c2.len() % 2 == 0
    }),
{
    reveal(ch_inv);
    let q = p.push(b);
    let w = ph_w(s.ph);
    let v2 = vc_step(s.v, b, w);
    lemma_ch_done_push(s, p, b);
    let r = p.skip(ch_d(s) as int);
    let r2 = r.push(b);
    assert(q.skip(ch_d(s) as int) =~= r2);
    lemma_vc_step(s.v, r, b, w);
    let c = vc_content(r, w, s.v.n);
    if vc_body(s.v, w) { assert(c.push(b).drop_last() =~= c); }
    else { assert(vc_content(r2, w, v2.n) =~= c); }
    theorem_vc(v2, r2, ph_fl(s.ph), ph_ce(s.ph));
    assert(q.subrange(ch_d(s) as int, q.len() as int) =~= r2);
    assert(q.skip(q.len() as int) =~= Seq::<u8>::empty());
}

proof fn lemma_ch_step_done1(cfg: CfgTable, s: ChS, p: Seq<u8>, b: u8)
    requires ch_inv(cfg, s, p), !s.bad, s.ph == 1,
        !(vc_step(s.v, b, 1).k == 1 && !ph_len_ok(1, vc_step(s.v, b, 1).n)), vc_done(vc_step(s.v, b, 1), 1),
    ensures ch_inv(cfg, ch_step(cfg, s, b), p.push(b)),
{
    lemma_ch_vec_done(cfg, s, p, b);
    reveal(ch_inv);
}

proof fn lemma_ch_step_done2(cfg: CfgTable, s: ChS, p: Seq<u8>, b: u8)
    requires ch_inv(cfg, s, p), !s.bad, s.ph == 2,
        !(vc_step(s.v, b, 2).k == 2 && !ph_len_ok(2, vc_step(s.v, b, 2).n)), vc_done(vc_step(s.v, b, 2), 2),
    ensures ch_inv(cfg, ch_step(cfg, s, b), p.push(b)),
{
    lemma_ch_vec_done(cfg, s, p, b);
    let q = p.push(b);
    let c2 = vc_content(p.skip(ch_d(s) as int).push(b), 2, vc_step(s.v, b, 2).n);
    theorem_u16(c2);
    lemma_u16_inv(c2);
    reveal(ch_inv);
    if vc_body(s.v, ph_w(s.ph)) && s.ph == 2 && s.cs.odd {
        lemma_lsum_push(cs_lp(s.ch1), s.cs.list, (s.cs.hi as nat * 256 + b as nat) as u16);
    }
}

proof fn lemma_ch_step_done3(cfg: CfgTable, s: ChS, p: Seq<u8>, b: u8)
    requires ch_inv(cfg, s, p), !s.bad, s.ph == 3,
        !(vc_step(s.v, b, 1).k == 1 && !ph_len_ok(3, vc_step(s.v, b, 1).n)), vc_done(vc_step(s.v, b, 1), 1),
    ensures ch_inv(cfg, ch_step(cfg, s, b), p.push(b)),
{
    lemma_ch_vec_done(cfg, s, p, b);
    reveal(ch_inv);
}

proof fn lemma_ch_step_ph4(cfg: CfgTable, s: ChS, p: Seq<u8>, b: u8)
    requires ch_inv(cfg, s, p), s.ph == 4,
    ensures ch_inv(cfg, ch_step(cfg, s, b), p.push(b)),
{
    reveal(ch_inv);
    let q = p.push(b);
    lemma_ch_done_push(s, p, b);
    let r = p.skip(ch_d3(s) as int);
    assert(q.skip(ch_d3(s) as int) =~= r.push(b));
    assert(r.push(b).drop_last() =~= r);
}

proof fn lemma_ch_step(cfg: CfgTable, s: ChS, p: Seq<u8>, b: u8)
    requires ch_inv(cfg, s, p),
    ensures ch_inv(cfg, ch_step(cfg, s, b), p.push(b)),
{
    reveal(ch_inv);
    if s.ph == 0 { lemma_ch_step_ph0(cfg, s, p, b); }
    else if s.bad { lemma_ch_step_bad(cfg, s, p, b); }
    else if s.ph == 4 { lemma_ch_step_ph4(cfg, s, p, b); }
    else {
        let w = ph_w(s.ph);
        let v2 = vc_step(s.v, b, w);
        if v2.k == w && !ph_len_ok(s.ph, v2.n) { lemma_ch_step_tobad(cfg, s, p, b); }
        else if vc_done(v2, w) {
            if s.ph == 1 { lemma_ch_step_done1(cfg, s, p, b); }
            else if s.ph == 2 { lemma_ch_step_done2(cfg, s, p, b); }
            else { lemma_ch_step_done3(cfg, s, p, b); }
        }
        else { lemma_ch_step_more(cfg, s, p, b); }
    }
}

proof fn lemma_ch_inv(cfg: CfgTable, ch1: Option<ChKeptView>, q: Seq<u8>)
    ensures ch_inv(cfg, ch_run(cfg, ch_init(ch1), q), q),
    decreases q.len(),
{
    hide(ch_step);
    if q.len() == 0 {
        reveal(ch_inv);
        assert(q =~= Seq::<u8>::empty());
    } else {
        lemma_ch_inv(cfg, ch1, q.drop_last());
        lemma_ch_step(cfg, ch_run(cfg, ch_init(ch1), q.drop_last()), q.drop_last(), q.last());
        assert(q.drop_last().push(q.last()) =~= q);
    }
}

/// A field that parses exactly between `a` and `c` is what `rfc_vec` reads at `a`.
proof fn lemma_vec_at(q: Seq<u8>, a: nat, c: nat, floor: nat, ceiling: nat)
    requires a <= c <= q.len(), rfc_vec_exact(q.subrange(a as int, c as int), floor, ceiling) is Some,
    ensures rfc_vec(q.skip(a as int), floor, ceiling)
        == Some((rfc_vec_exact(q.subrange(a as int, c as int), floor, ceiling)->Some_0, q.skip(c as int))),
{
    hide(rfc_vec);
    hide(rfc_vec_exact);
    lemma_vec_split(q.subrange(a as int, c as int), q.skip(c as int), floor, ceiling);
    assert(q.subrange(a as int, c as int) + q.skip(c as int) =~= q.skip(a as int));
}

/// The rest from the current vector's start, given the fields before it.
pub open spec fn ch_chain_ok(s: ChS, q: Seq<u8>) -> bool {
    &&& s.ph >= 2 ==> rfc_vec(q.skip(34), 0, 32) == Some((s.sid, q.skip(ch_d1(s) as int)))
    &&& s.ph >= 3 ==> rfc_vec(q.skip(ch_d1(s) as int), 2, 0xfffe) is Some
        && rfc_vec(q.skip(ch_d1(s) as int), 2, 0xfffe)->Some_0.1 == q.skip(ch_d2(s) as int)
        && rfc_u16_list(rfc_vec(q.skip(ch_d1(s) as int), 2, 0xfffe)->Some_0.0) == Some(s.cs.list)
    &&& s.ph >= 4 ==> rfc_vec(q.skip(ch_d2(s) as int), 1, 255) == Some((s.comp, q.skip(ch_d3(s) as int)))
}

proof fn lemma_ch_chain(s: ChS, q: Seq<u8>)
    requires ch_done_inv(s, q), s.ph <= 4,
    ensures ch_chain_ok(s, q),
{
    if s.ph >= 2 { lemma_vec_at(q, 34, ch_d1(s), 0, 32); }
    if s.ph >= 3 {
        lemma_vec_at(q, ch_d1(s), ch_d2(s), 2, 0xfffe);
        theorem_u16(rfc_vec_exact(q.subrange(ch_d1(s) as int, ch_d2(s) as int), 2, 0xfffe)->Some_0);
    }
    if s.ph >= 4 { lemma_vec_at(q, ch_d2(s), ch_d3(s), 1, 255); }
}

/// The current vector cannot be read at the body's end (failed length, or cut short).
proof fn lemma_ch_end_cur(cfg: CfgTable, s: ChS, q: Seq<u8>)
    requires ch_inv(cfg, s, q), 1 <= s.ph <= 3,
    ensures ({
        let x = rfc_vec(q.skip(ch_d(s) as int), ph_fl(s.ph), ph_ce(s.ph));
        x is None || (s.ph == 2 && rfc_u16_list(x->Some_0.0) is None)
    }),
{
    reveal(ch_inv);
    let r = q.skip(ch_d(s) as int);
    let w = ph_w(s.ph);
    if s.bad {
        let n = be(r, w);
        if !(ph_fl(s.ph) <= n && n <= ph_ce(s.ph)) {
            lemma_vec_bad_hdr(r, Seq::<u8>::empty(), ph_fl(s.ph), ph_ce(s.ph));
            assert(r + Seq::<u8>::empty() =~= r);
        }
    }
}

/// Step 4a: the field layer decides `rfc_ch_fields`.
proof fn lemma_ch_fields(cfg: CfgTable, s: ChS, q: Seq<u8>)
    requires ch_inv(cfg, s, q),
    ensures
        (rfc_ch_fields(q) is Some) == ch_fields_ok(s),
        ch_fields_ok(s) ==> ({
            let f = rfc_ch_fields(q)->Some_0;
            &&& f.legacy_version == be(s.pre, 2) as u16
            &&& f.random == s.pre.subrange(2, 34)
            &&& f.legacy_session_id == s.sid
            &&& f.cipher_suites == s.cs.list
            &&& f.compression == s.comp
            &&& rfc_ch_exts(f) == block_exts(q.skip(ch_d3(s) as int))
            &&& s.xb.l.flag == ext_bad(rfc_ch_exts(f))
            &&& s.xb.l.bodies == ext_bodies(ch_env(cfg, s), rfc_ch_exts(f))
        }),
{
    reveal(ch_inv);
    lemma_ch_chain(s, q);
    if s.ph == 4 {
        theorem_xb(ch_env(cfg, s), q.skip(ch_d3(s) as int));
        assert(q[0] == s.pre[0] && q[1] == s.pre[1]);
        assert(q.subrange(2, 34) =~= s.pre.subrange(2, 34));
    } else if s.ph >= 1 {
        lemma_ch_end_cur(cfg, s, q);
    }
}

// =============================================================================
// Layer 5: the check order (client_hello.rs steps 2-10) over named inputs, and the top theorem
// =============================================================================

/// What steps 2-10 read: the fields, the block-rule flag, each recognized body's result (None: absent).
pub struct ChIn {
    pub ver: u16,
    pub random: Seq<u8>,
    pub sid: Seq<u8>,
    pub suites: Seq<u16>,
    pub comp: Seq<u8>,
    pub ext_bad: bool,
    pub sn: Option<Option<Option<Seq<u8>>>>,
    pub sg: Option<Option<Seq<u16>>>,
    pub sa: Option<Option<Seq<u16>>>,
    pub al: Option<Option<Seq<Seq<u8>>>>,
    pub pk: Option<bool>,
    pub ed: Option<bool>,
    pub sv: Option<Option<Seq<u16>>>,
    pub sv13: bool,
    pub ck: Option<bool>,
    pub pm: Option<Option<Seq<u8>>>,
    pub sc: Option<Option<Seq<u16>>>,
    pub ks: Option<Option<Seq<SpecKeyShare>>>,
    pub tp: Option<Seq<u8>>,
}

/// `rfc_client_hello`'s steps 2-10, in its order, over `ChIn`.
pub open spec fn ch_pick(i: ChIn) -> Result<SpecClientHello, u64> {
    if i.ext_bad { Err(ALERT_ILLEGAL_PARAMETER) }
    else if i.sn matches Some(r) && r is None { Err(ALERT_DECODE_ERROR) }
    else if i.sg matches Some(r) && r is None { Err(ALERT_DECODE_ERROR) }
    else if i.sa matches Some(r) && r is None { Err(ALERT_DECODE_ERROR) }
    else if i.al matches Some(r) && r is None { Err(ALERT_DECODE_ERROR) }
    else if i.pk matches Some(r) && !r { Err(ALERT_DECODE_ERROR) }
    else if i.ed matches Some(r) && !r { Err(ALERT_DECODE_ERROR) }
    else if i.sv matches Some(r) && r is None { Err(ALERT_DECODE_ERROR) }
    else if i.ck matches Some(r) && !r { Err(ALERT_DECODE_ERROR) }
    else if i.pm matches Some(r) && r is None { Err(ALERT_DECODE_ERROR) }
    else if i.sc matches Some(r) && r is None { Err(ALERT_DECODE_ERROR) }
    else if i.ks matches Some(r) && r is None { Err(ALERT_DECODE_ERROR) }
    else if i.ver <= SSL30 { Err(ALERT_PROTOCOL_VERSION) }
    else if i.sv is None || !i.sv13 { Err(ALERT_PROTOCOL_VERSION) }
    else if i.comp != seq![0u8] { Err(ALERT_ILLEGAL_PARAMETER) }
    else if i.sid.len() != 0 { Err(PROTOCOL_VIOLATION) }
    else if i.ck is Some { Err(ALERT_ILLEGAL_PARAMETER) }
    else if i.sa is None || (i.pk is None && i.sg is None) || ((i.sg is Some) != (i.ks is Some))
        || (i.pk is Some && i.pm is None) || i.tp is None { Err(ALERT_MISSING_EXTENSION) }
    else {
        Ok(SpecClientHello {
            random: i.random,
            legacy_session_id: i.sid,
            cipher_suites: i.suites,
            versions: i.sv->Some_0->Some_0,
            groups: match i.sg { Some(r) => r, None => None },
            key_shares: match i.ks { Some(r) => r, None => None },
            sig_algs: i.sa->Some_0->Some_0,
            sig_algs_cert: match i.sc { Some(r) => r, None => None },
            alpn: match i.al { Some(r) => r, None => None },
            server_name: match i.sn { Some(r) => r->Some_0, None => None },
            transport_params: i.tp->Some_0,
        })
    }
}

/// The inputs as `rfc_client_hello` computes them from the parsed fields.
pub open spec fn ch_in_spec(f: SpecChFields) -> ChIn {
    let x = rfc_ch_exts(f);
    ChIn {
        ver: f.legacy_version,
        random: f.random,
        sid: f.legacy_session_id,
        suites: f.cipher_suites,
        comp: f.compression,
        ext_bad: rfc_ch_ext_check(x) is Err,
        sn: match spec_find(x, EXT_SERVER_NAME) { Some(d) => Some(rfc_server_name(d)), None => None },
        sg: match spec_find(x, EXT_SUPPORTED_GROUPS) { Some(d) => Some(rfc_groups(d)), None => None },
        sa: match spec_find(x, EXT_SIGNATURE_ALGORITHMS) { Some(d) => Some(rfc_sig_schemes(d)), None => None },
        al: match spec_find(x, EXT_ALPN) { Some(d) => Some(rfc_alpn(d)), None => None },
        pk: match spec_find(x, EXT_PRE_SHARED_KEY) { Some(d) => Some(rfc_offered_psks_ok(d)), None => None },
        ed: match spec_find(x, EXT_EARLY_DATA) { Some(d) => Some(rfc_early_data_ok(d)), None => None },
        sv: match spec_find(x, EXT_SUPPORTED_VERSIONS) { Some(d) => Some(rfc_versions(d)), None => None },
        sv13: match spec_find(x, EXT_SUPPORTED_VERSIONS) {
            Some(d) => match rfc_versions(d) { Some(l) => l.contains(TLS13), None => false },
            None => false,
        },
        ck: match spec_find(x, EXT_COOKIE) { Some(d) => Some(rfc_cookie_ok(d)), None => None },
        pm: match spec_find(x, EXT_PSK_KEY_EXCHANGE_MODES) { Some(d) => Some(rfc_psk_modes(d)), None => None },
        sc: match spec_find(x, EXT_SIGNATURE_ALGORITHMS_CERT) { Some(d) => Some(rfc_sig_schemes(d)), None => None },
        ks: match spec_find(x, EXT_KEY_SHARE) { Some(d) => Some(rfc_key_shares(d)), None => None },
        tp: spec_find(x, EXT_QUIC_TRANSPORT_PARAMETERS),
    }
}

/// Pure spec: `rfc_client_hello` is the field layer, then `ch_pick` over `ch_in_spec`.
#[verifier::spinoff_prover]
pub proof fn lemma_pick_spec(body: Seq<u8>)
    ensures rfc_client_hello(body) == (match rfc_ch_fields(body) {
        None => Err(ALERT_DECODE_ERROR),
        Some(f) => ch_pick(ch_in_spec(f)),
    }),
{
    hide(rfc_server_name);
    hide(rfc_groups);
    hide(rfc_sig_schemes);
    hide(rfc_alpn);
    hide(rfc_offered_psks_ok);
    hide(rfc_early_data_ok);
    hide(rfc_versions);
    hide(rfc_cookie_ok);
    hide(rfc_psk_modes);
    hide(rfc_key_shares);
    hide(rfc_ch_fields);
    hide(spec_find);
    hide(rfc_ch_ext_check);
    if let Some(f) = rfc_ch_fields(body) {
        lemma_ext_check_err(rfc_ch_exts(f));
    }
}

/// Every block-rule failure is illegal_parameter.
proof fn lemma_ext_check_err(x: Seq<SpecExt>)
    ensures rfc_ch_ext_check(x) is Err ==> rfc_ch_ext_check(x)->Err_0 == ALERT_ILLEGAL_PARAMETER,
{
}

// ---- the machine's inputs: each recognized type's first body, read through its result ----

pub open spec fn slot(m: Map<u16, BodyS>, t: u16) -> Option<BodyS> { if m.contains_key(t) { Some(m[t]) } else { None } }

pub open spec fn sn_of(o: Option<BodyS>) -> Option<Option<Option<Seq<u8>>>> {
    match o { Some(BodyS::Sn(x)) => Some(sn_result(x)), Some(_) => Some(None), None => None }
}
pub open spec fn ks_of(o: Option<BodyS>) -> Option<Option<Seq<SpecKeyShare>>> {
    match o { Some(BodyS::Ks(k)) => Some(ks_result(k)), Some(_) => Some(None), None => None }
}
pub open spec fn l16_of(t: u16, o: Option<BodyS>) -> Option<Option<Seq<u16>>> {
    match o { Some(BodyS::L16(_, u)) => Some(l16_result(2, l16_ce(t), u)), Some(_) => Some(None), None => None }
}
pub open spec fn alpn_of(o: Option<BodyS>) -> Option<Option<Seq<Seq<u8>>>> {
    match o { Some(BodyS::Al(a)) => Some(al_result(a)), Some(_) => Some(None), None => None }
}
pub open spec fn pk_of(o: Option<BodyS>) -> Option<bool> {
    match o { Some(BodyS::Pk(p)) => Some(pk_ok(p)), Some(_) => Some(false), None => None }
}
pub open spec fn ed_of(o: Option<BodyS>) -> Option<bool> {
    match o { Some(BodyS::Ed(e)) => Some(!e), Some(_) => Some(false), None => None }
}
pub open spec fn ck_of(o: Option<BodyS>) -> Option<bool> {
    match o { Some(BodyS::Ck(v)) => Some(ck_ok(v)), Some(_) => Some(false), None => None }
}
pub open spec fn modes_of(o: Option<BodyS>) -> Option<Option<Seq<u8>>> {
    match o { Some(BodyS::Pm(m)) => Some(pm_result(m)), Some(_) => Some(None), None => None }
}
/// supported_versions offers TLS 1.3: a bit, so step 5 reads no list.
pub open spec fn has13_of(o: Option<BodyS>) -> bool {
    match o { Some(BodyS::L16(_, u)) => l16_result(2, 254, u) is Some && u.sm.hit, _ => false }
}
pub open spec fn tp_of(o: Option<BodyS>) -> Option<Seq<u8>> {
    match o { Some(BodyS::Tp(r)) => Some(r.raw), Some(_) => Some(seq![]), None => None }
}

pub open spec fn ch_in_mach(s: ChS) -> ChIn {
    let m = s.xb.l.bodies;
    ChIn {
        ver: be(s.pre, 2) as u16,
        random: s.pre.subrange(2, 34),
        sid: s.sid,
        suites: s.cs.list,
        comp: s.comp,
        ext_bad: s.xb.l.flag,
        sn: sn_of(slot(m, EXT_SERVER_NAME)),
        sg: l16_of(EXT_SUPPORTED_GROUPS, slot(m, EXT_SUPPORTED_GROUPS)),
        sa: l16_of(EXT_SIGNATURE_ALGORITHMS, slot(m, EXT_SIGNATURE_ALGORITHMS)),
        al: alpn_of(slot(m, EXT_ALPN)),
        pk: pk_of(slot(m, EXT_PRE_SHARED_KEY)),
        ed: ed_of(slot(m, EXT_EARLY_DATA)),
        sv: l16_of(EXT_SUPPORTED_VERSIONS, slot(m, EXT_SUPPORTED_VERSIONS)),
        sv13: has13_of(slot(m, EXT_SUPPORTED_VERSIONS)),
        ck: ck_of(slot(m, EXT_COOKIE)),
        pm: modes_of(slot(m, EXT_PSK_KEY_EXCHANGE_MODES)),
        sc: l16_of(EXT_SIGNATURE_ALGORITHMS_CERT, slot(m, EXT_SIGNATURE_ALGORITHMS_CERT)),
        ks: ks_of(slot(m, EXT_KEY_SHARE)),
        tp: tp_of(slot(m, EXT_QUIC_TRANSPORT_PARAMETERS)),
    }
}

/// The machine's answer at the body's end: the field layer, then `ch_pick`. The CH2-against-CH1 flag
/// (`cmp_flag`, P4) is a separate component this never reads.
pub open spec fn ch_result(s: ChS) -> Result<SpecClientHello, u64> {
    if !ch_fields_ok(s) { Err(ALERT_DECODE_ERROR) } else { ch_pick(ch_in_mach(s)) }
}

/// A slot holds the first body of its type, run.
proof fn lemma_slot(env: ChEnv, x: Seq<SpecExt>, t: u16)
    ensures slot(ext_bodies(env, x), t) == (match spec_find(x, t) {
        Some(d) => Some(body_run(body_init(env, t), d)),
        None => None,
    }),
{
    lemma_ext_bodies(env, x, t);
}

proof fn lemma_in_sn_ks(env: ChEnv, x: Seq<SpecExt>)
    ensures
        sn_of(slot(ext_bodies(env, x), EXT_SERVER_NAME))
            == (match spec_find(x, EXT_SERVER_NAME) { Some(d) => Some(rfc_server_name(d)), None => None }),
        ks_of(slot(ext_bodies(env, x), EXT_KEY_SHARE))
            == (match spec_find(x, EXT_KEY_SHARE) { Some(d) => Some(rfc_key_shares(d)), None => None }),
{
    lemma_slot(env, x, EXT_SERVER_NAME);
    lemma_slot(env, x, EXT_KEY_SHARE);
    if let Some(d) = spec_find(x, EXT_SERVER_NAME) {
        lemma_body_run(body_init(env, EXT_SERVER_NAME), d);
        theorem_sn(sn_ref(env), d);
    }
    if let Some(d) = spec_find(x, EXT_KEY_SHARE) {
        lemma_body_run(body_init(env, EXT_KEY_SHARE), d);
        theorem_ks(d);
    }
}

/// A u16 body's slot reads `rfc_u16_vec`, and supported_versions' bit reads TLS 1.3 in its list.
proof fn lemma_in_l16(env: ChEnv, x: Seq<SpecExt>, t: u16)
    requires is_l16(t),
    ensures
        l16_of(t, slot(ext_bodies(env, x), t))
            == (match spec_find(x, t) { Some(d) => Some(rfc_u16_vec(d, 2, l16_ce(t))), None => None }),
        t == EXT_SUPPORTED_VERSIONS ==> has13_of(slot(ext_bodies(env, x), t)) == (match spec_find(x, t) {
            Some(d) => match rfc_versions(d) { Some(l) => l.contains(TLS13), None => false },
            None => false,
        }),
{
    lemma_slot(env, x, t);
    if let Some(d) = spec_find(x, t) {
        let p = l16_lp(env, t);
        lemma_body_run(body_init(env, t), d);
        theorem_l16(p, d, 2, l16_ce(t));
        lemma_lsum(p, l16_run(len_width(l16_ce(t)), l16_init(p), d).u.list);
    }
}

proof fn lemma_in_u16s(env: ChEnv, x: Seq<SpecExt>)
    ensures
        l16_of(EXT_SUPPORTED_GROUPS, slot(ext_bodies(env, x), EXT_SUPPORTED_GROUPS))
            == (match spec_find(x, EXT_SUPPORTED_GROUPS) { Some(d) => Some(rfc_groups(d)), None => None }),
        l16_of(EXT_SIGNATURE_ALGORITHMS, slot(ext_bodies(env, x), EXT_SIGNATURE_ALGORITHMS))
            == (match spec_find(x, EXT_SIGNATURE_ALGORITHMS) { Some(d) => Some(rfc_sig_schemes(d)), None => None }),
        l16_of(EXT_SIGNATURE_ALGORITHMS_CERT, slot(ext_bodies(env, x), EXT_SIGNATURE_ALGORITHMS_CERT))
            == (match spec_find(x, EXT_SIGNATURE_ALGORITHMS_CERT) { Some(d) => Some(rfc_sig_schemes(d)), None => None }),
        l16_of(EXT_SUPPORTED_VERSIONS, slot(ext_bodies(env, x), EXT_SUPPORTED_VERSIONS))
            == (match spec_find(x, EXT_SUPPORTED_VERSIONS) { Some(d) => Some(rfc_versions(d)), None => None }),
        has13_of(slot(ext_bodies(env, x), EXT_SUPPORTED_VERSIONS)) == (match spec_find(x, EXT_SUPPORTED_VERSIONS) {
            Some(d) => match rfc_versions(d) { Some(l) => l.contains(TLS13), None => false },
            None => false,
        }),
{
    lemma_in_l16(env, x, EXT_SUPPORTED_GROUPS);
    lemma_in_l16(env, x, EXT_SIGNATURE_ALGORITHMS);
    lemma_in_l16(env, x, EXT_SIGNATURE_ALGORITHMS_CERT);
    lemma_in_l16(env, x, EXT_SUPPORTED_VERSIONS);
}

proof fn lemma_in_al_pk(env: ChEnv, x: Seq<SpecExt>)
    ensures
        alpn_of(slot(ext_bodies(env, x), EXT_ALPN)) == (match spec_find(x, EXT_ALPN) { Some(d) => Some(rfc_alpn(d)), None => None }),
        pk_of(slot(ext_bodies(env, x), EXT_PRE_SHARED_KEY))
            == (match spec_find(x, EXT_PRE_SHARED_KEY) { Some(d) => Some(rfc_offered_psks_ok(d)), None => None }),
{
    lemma_slot(env, x, EXT_ALPN);
    lemma_slot(env, x, EXT_PRE_SHARED_KEY);
    if let Some(d) = spec_find(x, EXT_ALPN) {
        lemma_body_run(body_init(env, EXT_ALPN), d);
        theorem_al(al_ref(env), d);
    }
    if let Some(d) = spec_find(x, EXT_PRE_SHARED_KEY) {
        lemma_body_run(body_init(env, EXT_PRE_SHARED_KEY), d);
        theorem_pk(d);
    }
}

proof fn lemma_in_ed_ck(env: ChEnv, x: Seq<SpecExt>)
    ensures
        ed_of(slot(ext_bodies(env, x), EXT_EARLY_DATA))
            == (match spec_find(x, EXT_EARLY_DATA) { Some(d) => Some(rfc_early_data_ok(d)), None => None }),
        ck_of(slot(ext_bodies(env, x), EXT_COOKIE))
            == (match spec_find(x, EXT_COOKIE) { Some(d) => Some(rfc_cookie_ok(d)), None => None }),
{
    lemma_slot(env, x, EXT_EARLY_DATA);
    lemma_slot(env, x, EXT_COOKIE);
    if let Some(d) = spec_find(x, EXT_EARLY_DATA) {
        lemma_body_run(body_init(env, EXT_EARLY_DATA), d);
        theorem_ed(d);
    }
    if let Some(d) = spec_find(x, EXT_COOKIE) {
        lemma_body_run(body_init(env, EXT_COOKIE), d);
        theorem_ck(d);
    }
}

proof fn lemma_in_pm_tp(env: ChEnv, x: Seq<SpecExt>)
    ensures
        modes_of(slot(ext_bodies(env, x), EXT_PSK_KEY_EXCHANGE_MODES))
            == (match spec_find(x, EXT_PSK_KEY_EXCHANGE_MODES) { Some(d) => Some(rfc_psk_modes(d)), None => None }),
        tp_of(slot(ext_bodies(env, x), EXT_QUIC_TRANSPORT_PARAMETERS)) == spec_find(x, EXT_QUIC_TRANSPORT_PARAMETERS),
{
    lemma_slot(env, x, EXT_PSK_KEY_EXCHANGE_MODES);
    lemma_slot(env, x, EXT_QUIC_TRANSPORT_PARAMETERS);
    if let Some(d) = spec_find(x, EXT_PSK_KEY_EXCHANGE_MODES) {
        lemma_body_run(body_init(env, EXT_PSK_KEY_EXCHANGE_MODES), d);
        theorem_pm(d);
    }
    if let Some(d) = spec_find(x, EXT_QUIC_TRANSPORT_PARAMETERS) {
        lemma_body_run(body_init(env, EXT_QUIC_TRANSPORT_PARAMETERS), d);
        theorem_tp(tp_ref(env), d);
    }
}

/// The machine's inputs equal the spec's.
proof fn lemma_in_mach(env: ChEnv, s: ChS, f: SpecChFields)
    requires
        f.legacy_version == be(s.pre, 2) as u16,
        f.random == s.pre.subrange(2, 34),
        f.legacy_session_id == s.sid,
        f.cipher_suites == s.cs.list,
        f.compression == s.comp,
        s.xb.l.flag == ext_bad(rfc_ch_exts(f)),
        s.xb.l.bodies == ext_bodies(env, rfc_ch_exts(f)),
    ensures ch_in_mach(s) == ch_in_spec(f),
{
    let x = rfc_ch_exts(f);
    lemma_ext_bad(x);
    lemma_in_sn_ks(env, x);
    lemma_in_u16s(env, x);
    lemma_in_al_pk(env, x);
    lemma_in_ed_ck(env, x);
    lemma_in_pm_tp(env, x);
}

/// P3's unit theorem for any CH1 view: the machine's answer at the body's end is `rfc_client_hello`'s.
pub proof fn theorem_ch_any(cfg: CfgTable, ch1: Option<ChKeptView>, body: Seq<u8>)
    ensures ch_result(ch_run(cfg, ch_init(ch1), body)) == rfc_client_hello(body),
{
    let s = ch_run(cfg, ch_init(ch1), body);
    lemma_ch_inv(cfg, ch1, body);
    lemma_ch_fields(cfg, s, body);
    lemma_pick_spec(body);
    if ch_fields_ok(s) {
        lemma_in_mach(ch_env(cfg, s), s, rfc_ch_fields(body)->Some_0);
    }
}

/// P3's unit theorem: the machine's answer at the body's end is `rfc_client_hello`'s.
pub proof fn theorem_ch(cfg: CfgTable, body: Seq<u8>)
    ensures ch_result(ch_run(cfg, ch_init(None), body)) == rfc_client_hello(body),
{
    theorem_ch_any(cfg, None, body);
}

// =============================================================================
// Layer 6: the negotiation summaries (P5, D10) and CH2 against CH1 (P4, D9), read from bounded state
// =============================================================================

pub open spec fn l16_at(m: Map<u16, BodyS>, t: u16) -> Option<L16S> {
    match slot(m, t) { Some(BodyS::L16(_, u)) => Some(u), _ => None }
}

pub open spec fn al_at(m: Map<u16, BodyS>) -> Option<AlS> {
    match slot(m, EXT_ALPN) { Some(BodyS::Al(a)) => Some(a), _ => None }
}

pub open spec fn sn_at(m: Map<u16, BodyS>) -> Option<SnS> {
    match slot(m, EXT_SERVER_NAME) { Some(BodyS::Sn(x)) => Some(x), _ => None }
}

pub open spec fn tp_at(m: Map<u16, BodyS>) -> Option<TpB> {
    match slot(m, EXT_QUIC_TRANSPORT_PARAMETERS) { Some(BodyS::Tp(r)) => Some(r), _ => None }
}

pub open spec fn ks_at(m: Map<u16, BodyS>) -> Option<KsS> {
    match slot(m, EXT_KEY_SHARE) { Some(BodyS::Ks(k)) => Some(k), _ => None }
}

/// TLS_AES_128_GCM_SHA256 offered.
pub open spec fn ch_aes(s: ChS) -> bool {
    s.csm.hit
}

/// "h3" in alpn.
pub open spec fn ch_h3(s: ChS) -> bool {
    match al_at(s.xb.l.bodies) { Some(a) => a.l.l.hit, None => false }
}

/// secp256r1 in supported_groups.
pub open spec fn ch_p256(s: ChS) -> bool {
    match l16_at(s.xb.l.bodies, EXT_SUPPORTED_GROUPS) { Some(u) => u.sm.hit, None => false }
}

/// signature_algorithms' mask over the table.
pub open spec fn ch_sa_mask(s: ChS) -> u64 {
    match l16_at(s.xb.l.bodies, EXT_SIGNATURE_ALGORITHMS) { Some(u) => u.sm.mask, None => 0 }
}

/// signature_algorithms_cert present, and its mask over the table.
pub open spec fn ch_sc_some(s: ChS) -> bool {
    l16_at(s.xb.l.bodies, EXT_SIGNATURE_ALGORITHMS_CERT) is Some
}

pub open spec fn ch_sc_mask(s: ChS) -> u64 {
    match l16_at(s.xb.l.bodies, EXT_SIGNATURE_ALGORITHMS_CERT) { Some(u) => u.sm.mask, None => 0 }
}

/// The number of key shares and the first secp256r1 share's index.
pub open spec fn ch_ks_cnt(s: ChS) -> nat {
    match ks_at(s.xb.l.bodies) { Some(k) => k.l.cnt, None => 0 }
}

pub open spec fn ch_ks_sec(s: ChS) -> Option<nat> {
    match ks_at(s.xb.l.bodies) { Some(k) => k.l.sec, None => None }
}

/// A u16 body's summaries are its parsed list's folds.
proof fn lemma_l16_at(env: ChEnv, x: Seq<SpecExt>, t: u16)
    requires is_l16(t),
    ensures
        (l16_at(ext_bodies(env, x), t) is Some) == (spec_find(x, t) is Some),
        spec_find(x, t) matches Some(d) ==> (rfc_u16_vec(d, 2, l16_ce(t)) matches Some(l) ==>
            l16_at(ext_bodies(env, x), t)->Some_0.sm == lsum_fold(l16_lp(env, t), l)),
{
    lemma_slot(env, x, t);
    if let Some(d) = spec_find(x, t) {
        let p = l16_lp(env, t);
        lemma_body_run(body_init(env, t), d);
        theorem_l16(p, d, 2, l16_ce(t));
    }
}

proof fn lemma_al_at(env: ChEnv, x: Seq<SpecExt>)
    ensures
        (al_at(ext_bodies(env, x)) is Some) == (spec_find(x, EXT_ALPN) is Some),
        spec_find(x, EXT_ALPN) matches Some(d) ==> (rfc_alpn(d) matches Some(l) ==> ({
            let a = al_at(ext_bodies(env, x))->Some_0;
            a.l.l.hit == l.contains(H3_ALPN@) && a.cm == cm_fold(al_ref(env), d)
        })),
{
    lemma_slot(env, x, EXT_ALPN);
    if let Some(d) = spec_find(x, EXT_ALPN) {
        lemma_body_run(body_init(env, EXT_ALPN), d);
        theorem_al(al_ref(env), d);
    }
}

proof fn lemma_sn_at(env: ChEnv, x: Seq<SpecExt>)
    ensures
        (sn_at(ext_bodies(env, x)) is Some) == (spec_find(x, EXT_SERVER_NAME) is Some),
        spec_find(x, EXT_SERVER_NAME) matches Some(d) ==> (rfc_server_name(d) matches Some(h) ==> ({
            let y = sn_at(ext_bodies(env, x))->Some_0;
            y.l.host == h && y.l.hc == cm_fold(sn_ref(env), host_or(h))
        })),
{
    lemma_slot(env, x, EXT_SERVER_NAME);
    if let Some(d) = spec_find(x, EXT_SERVER_NAME) {
        lemma_body_run(body_init(env, EXT_SERVER_NAME), d);
        theorem_sn(sn_ref(env), d);
    }
}

proof fn lemma_tp_at(env: ChEnv, x: Seq<SpecExt>)
    ensures
        (tp_at(ext_bodies(env, x)) is Some) == (spec_find(x, EXT_QUIC_TRANSPORT_PARAMETERS) is Some),
        spec_find(x, EXT_QUIC_TRANSPORT_PARAMETERS) matches Some(d) ==>
            tp_at(ext_bodies(env, x))->Some_0.cm == cm_fold(tp_ref(env), d),
{
    lemma_slot(env, x, EXT_QUIC_TRANSPORT_PARAMETERS);
    if let Some(d) = spec_find(x, EXT_QUIC_TRANSPORT_PARAMETERS) {
        lemma_body_run(body_init(env, EXT_QUIC_TRANSPORT_PARAMETERS), d);
        theorem_tp(tp_ref(env), d);
    }
}

proof fn lemma_ks_at(env: ChEnv, x: Seq<SpecExt>)
    ensures
        spec_find(x, EXT_KEY_SHARE) matches Some(d) ==> (rfc_key_shares(d) matches Some(l) ==> ({
            let k = ks_at(ext_bodies(env, x))->Some_0;
            ks_at(ext_bodies(env, x)) is Some && k.l.cnt == l.len() && k.l.sec == first_secp(l)
        })),
{
    lemma_slot(env, x, EXT_KEY_SHARE);
    if let Some(d) = spec_find(x, EXT_KEY_SHARE) {
        lemma_body_run(body_init(env, EXT_KEY_SHARE), d);
        theorem_ks(d);
    }
}

/// The field layer's cipher-suite summaries (ch_inv is opaque).
proof fn lemma_ch_csm(cfg: CfgTable, s: ChS, q: Seq<u8>)
    requires ch_inv(cfg, s, q),
    ensures s.csm == lsum_fold(cs_lp(s.ch1), s.cs.list),
{
    reveal(ch_inv);
}

proof fn lemma_ch_run_ch1(cfg: CfgTable, ch1: Option<ChKeptView>, q: Seq<u8>)
    ensures ch_run(cfg, ch_init(ch1), q).ch1 == ch1,
    decreases q.len(),
{
    if q.len() > 0 {
        lemma_ch_run_ch1(cfg, ch1, q.drop_last());
    }
}

/// An accepted ClientHello's typed fields in terms of its extension bodies (rfc_client_hello's steps 3 and 10):
/// every present recognized body parses, and the required ones are present.
pub proof fn lemma_ok_fields(body: Seq<u8>)
    requires rfc_client_hello(body) is Ok,
    ensures ({
        let f = rfc_ch_fields(body)->Some_0;
        let x = rfc_ch_exts(f);
        let c = rfc_client_hello(body)->Ok_0;
        &&& rfc_ch_fields(body) is Some
        &&& c.random == f.random
        &&& c.legacy_session_id == f.legacy_session_id
        &&& c.cipher_suites == f.cipher_suites
        &&& spec_find(x, EXT_SUPPORTED_VERSIONS) is Some
        &&& rfc_versions(spec_find(x, EXT_SUPPORTED_VERSIONS)->Some_0) == Some(c.versions)
        &&& spec_find(x, EXT_SIGNATURE_ALGORITHMS) is Some
        &&& rfc_sig_schemes(spec_find(x, EXT_SIGNATURE_ALGORITHMS)->Some_0) == Some(c.sig_algs)
        &&& (spec_find(x, EXT_SUPPORTED_GROUPS) matches Some(d) ==> rfc_groups(d) is Some)
        &&& c.groups == (match spec_find(x, EXT_SUPPORTED_GROUPS) { Some(d) => rfc_groups(d), None => None })
        &&& (spec_find(x, EXT_SIGNATURE_ALGORITHMS_CERT) matches Some(d) ==> rfc_sig_schemes(d) is Some)
        &&& c.sig_algs_cert == (match spec_find(x, EXT_SIGNATURE_ALGORITHMS_CERT) { Some(d) => rfc_sig_schemes(d), None => None })
        &&& (spec_find(x, EXT_ALPN) matches Some(d) ==> rfc_alpn(d) is Some)
        &&& c.alpn == (match spec_find(x, EXT_ALPN) { Some(d) => rfc_alpn(d), None => None })
        &&& (spec_find(x, EXT_KEY_SHARE) matches Some(d) ==> rfc_key_shares(d) is Some)
        &&& c.key_shares == (match spec_find(x, EXT_KEY_SHARE) { Some(d) => rfc_key_shares(d), None => None })
        &&& (spec_find(x, EXT_SERVER_NAME) matches Some(d) ==> rfc_server_name(d) is Some)
        &&& c.server_name == (match spec_find(x, EXT_SERVER_NAME) { Some(d) => rfc_server_name(d)->Some_0, None => None })
        &&& spec_find(x, EXT_QUIC_TRANSPORT_PARAMETERS) == Some(c.transport_params)
    }),
{
    hide(rfc_server_name);
    hide(rfc_groups);
    hide(rfc_sig_schemes);
    hide(rfc_alpn);
    hide(rfc_offered_psks_ok);
    hide(rfc_early_data_ok);
    hide(rfc_versions);
    hide(rfc_cookie_ok);
    hide(rfc_psk_modes);
    hide(rfc_key_shares);
    hide(rfc_ch_fields);
    hide(spec_find);
    hide(rfc_ch_ext_check);
}

pub open spec fn ok_exts(body: Seq<u8>) -> Seq<SpecExt> {
    rfc_ch_exts(rfc_ch_fields(body)->Some_0)
}

/// The machine at a ClientHello's end.
pub open spec fn ch_at(cfg: CfgTable, ch1: Option<ChKeptView>, body: Seq<u8>) -> ChS {
    ch_run(cfg, ch_init(ch1), body)
}

/// A u16 field of a ClientHello and of CH1's kept view.
pub open spec fn ch_l16(c: SpecClientHello, t: u16) -> Option<Seq<u16>> {
    if t == EXT_SUPPORTED_VERSIONS { Some(c.versions) } else if t == EXT_SUPPORTED_GROUPS { c.groups }
    else if t == EXT_SIGNATURE_ALGORITHMS { Some(c.sig_algs) } else { c.sig_algs_cert }
}

// ---- projections of lemma_ok_fields, so each reader sees only what it needs ----

proof fn lemma_ok_head(body: Seq<u8>)
    requires rfc_client_hello(body) is Ok,
    ensures ({
        let f = rfc_ch_fields(body)->Some_0;
        let c = rfc_client_hello(body)->Ok_0;
        &&& rfc_ch_fields(body) is Some
        &&& c.random == f.random
        &&& c.legacy_session_id == f.legacy_session_id
        &&& c.cipher_suites == f.cipher_suites
    }),
{
    hide(rfc_client_hello);
    lemma_ok_fields(body);
}

proof fn lemma_ok_l16(body: Seq<u8>, t: u16)
    requires rfc_client_hello(body) is Ok, is_l16(t),
    ensures
        spec_find(ok_exts(body), t) matches Some(d) ==> rfc_u16_vec(d, 2, l16_ce(t)) is Some,
        ch_l16(rfc_client_hello(body)->Ok_0, t)
            == (match spec_find(ok_exts(body), t) { Some(d) => rfc_u16_vec(d, 2, l16_ce(t)), None => None }),
{
    hide(rfc_client_hello);
    hide(rfc_u16_vec);
    lemma_ok_fields(body);
}

proof fn lemma_ok_al(body: Seq<u8>)
    requires rfc_client_hello(body) is Ok,
    ensures
        spec_find(ok_exts(body), EXT_ALPN) matches Some(d) ==> rfc_alpn(d) is Some,
        rfc_client_hello(body)->Ok_0.alpn
            == (match spec_find(ok_exts(body), EXT_ALPN) { Some(d) => rfc_alpn(d), None => None }),
{
    hide(rfc_client_hello);
    hide(rfc_alpn);
    lemma_ok_fields(body);
}

proof fn lemma_ok_ks(body: Seq<u8>)
    requires rfc_client_hello(body) is Ok,
    ensures
        spec_find(ok_exts(body), EXT_KEY_SHARE) matches Some(d) ==> rfc_key_shares(d) is Some,
        rfc_client_hello(body)->Ok_0.key_shares
            == (match spec_find(ok_exts(body), EXT_KEY_SHARE) { Some(d) => rfc_key_shares(d), None => None }),
{
    hide(rfc_client_hello);
    hide(rfc_key_shares);
    lemma_ok_fields(body);
}

proof fn lemma_ok_sn_tp(body: Seq<u8>)
    requires rfc_client_hello(body) is Ok,
    ensures
        spec_find(ok_exts(body), EXT_SERVER_NAME) matches Some(d) ==> rfc_server_name(d) is Some,
        rfc_client_hello(body)->Ok_0.server_name
            == (match spec_find(ok_exts(body), EXT_SERVER_NAME) { Some(d) => rfc_server_name(d)->Some_0, None => None }),
        spec_find(ok_exts(body), EXT_QUIC_TRANSPORT_PARAMETERS) == Some(rfc_client_hello(body)->Ok_0.transport_params),
{
    hide(rfc_client_hello);
    hide(rfc_server_name);
    lemma_ok_fields(body);
}

/// The machine's field facts and cipher-suite summaries at an accepted ClientHello's end.
proof fn lemma_ch_ok_head(cfg: CfgTable, ch1: Option<ChKeptView>, body: Seq<u8>)
    requires rfc_client_hello(body) is Ok,
    ensures ({
        let s = ch_at(cfg, ch1, body);
        let f = rfc_ch_fields(body)->Some_0;
        &&& f.random == s.pre.subrange(2, 34)
        &&& f.legacy_session_id == s.sid
        &&& f.cipher_suites == s.cs.list
        &&& s.csm == lsum_fold(cs_lp(ch1), s.cs.list)
        &&& s.ch1 == ch1
    }),
{
    hide(rfc_client_hello);
    let s = ch_at(cfg, ch1, body);
    lemma_ok_head(body);
    lemma_ch_inv(cfg, ch1, body);
    lemma_ch_fields(cfg, s, body);
    lemma_ch_csm(cfg, s, body);
    lemma_ch_run_ch1(cfg, ch1, body);
}

/// The machine's bodies at an accepted ClientHello's end: each type's first body, run.
proof fn lemma_ch_ok_bodies(cfg: CfgTable, ch1: Option<ChKeptView>, body: Seq<u8>)
    requires rfc_client_hello(body) is Ok,
    ensures
        ch_at(cfg, ch1, body).xb.l.bodies == ext_bodies(ChEnv { cfg, k: ch1 }, ok_exts(body)),
{
    hide(rfc_client_hello);
    let s = ch_at(cfg, ch1, body);
    lemma_ok_head(body);
    lemma_ch_inv(cfg, ch1, body);
    lemma_ch_fields(cfg, s, body);
    lemma_ch_run_ch1(cfg, ch1, body);
}

/// `lemma_lsum` without the mask.
proof fn lemma_lsum_hc(p: LP, l: Seq<u16>)
    ensures
        lsum_fold(p, l).hit == l.contains(p.tgt),
        lsum_fold(p, l).cm == cm_fold(p.r, l),
{
    lemma_lsum(p, l);
}

/// `scan_share` (negotiate.rs) is the first secp256r1 index from `k`.
proof fn lemma_scan_share(ks: Seq<SpecKeyShare>, k: nat)
    ensures
        scan_share(ks, k) matches Some(i) ==> k <= i < ks.len() && ks[i as int].group == SECP256R1
            && forall|j: int| k <= j < i ==> #[trigger] ks[j].group != SECP256R1,
        scan_share(ks, k) is None ==> forall|j: int| k <= j < ks.len() ==> #[trigger] ks[j].group != SECP256R1,
    decreases ks.len() - k,
{
    if k < ks.len() {
        lemma_scan_share(ks, k + 1);
    }
}

/// D10's share reading: `first_secp` is `scan_share(.., 0)`.
pub proof fn lemma_first_secp_scan(ks: Seq<SpecKeyShare>)
    ensures first_secp(ks) == scan_share(ks, 0),
{
    lemma_first_secp(ks);
    lemma_scan_share(ks, 0);
    if let Some(i) = first_secp(ks) {
        if let Some(j) = scan_share(ks, 0) {
            if i < j { assert(ks[i as int].group != SECP256R1); }
            if j < i { assert(ks[j as int].group != SECP256R1); }
        } else {
            assert(ks[i as int].group != SECP256R1);
        }
    } else if let Some(j) = scan_share(ks, 0) {
        assert(ks[j as int].group != SECP256R1);
    }
}

/// A u16 body's bit and mask read its parsed list.
proof fn lemma_sum_l16(env: ChEnv, x: Seq<SpecExt>, t: u16)
    requires
        is_l16(t),
        spec_find(x, t) matches Some(d) ==> rfc_u16_vec(d, 2, l16_ce(t)) is Some,
    ensures ({
        let o = l16_at(ext_bodies(env, x), t);
        let p = l16_lp(env, t);
        &&& (o is Some) == (spec_find(x, t) is Some)
        &&& spec_find(x, t) matches Some(d) ==> ({
            let l = rfc_u16_vec(d, 2, l16_ce(t))->Some_0;
            &&& o->Some_0.sm.hit == l.contains(p.tgt)
            &&& d_ok(p.d) ==> forall|i: nat| i < p.d.len() ==> #[trigger] bit(o->Some_0.sm.mask, i)
                == l.contains(p.d[i as int])
        })
    }),
{
    lemma_l16_at(env, x, t);
    if let Some(d) = spec_find(x, t) {
        lemma_lsum(l16_lp(env, t), rfc_u16_vec(d, 2, l16_ce(t))->Some_0);
    }
}

/// The summaries of P5 that read alpn and key_share.
proof fn lemma_sum_al_ks(env: ChEnv, x: Seq<SpecExt>)
    requires
        spec_find(x, EXT_ALPN) matches Some(d) ==> rfc_alpn(d) is Some,
        spec_find(x, EXT_KEY_SHARE) matches Some(d) ==> rfc_key_shares(d) is Some,
    ensures
        (match al_at(ext_bodies(env, x)) { Some(a) => a.l.l.hit, None => false })
            == (match spec_find(x, EXT_ALPN) { Some(d) => rfc_alpn(d), None => None } matches Some(a) && a.contains(H3_ALPN@)),
        spec_find(x, EXT_KEY_SHARE) matches Some(d) ==> ({
            let ks = rfc_key_shares(d)->Some_0;
            &&& ks_at(ext_bodies(env, x)) is Some
            &&& ks_at(ext_bodies(env, x))->Some_0.l.cnt == ks.len()
            &&& ks_at(ext_bodies(env, x))->Some_0.l.sec == scan_share(ks, 0)
        }),
{
    lemma_al_at(env, x);
    lemma_ks_at(env, x);
    if let Some(d) = spec_find(x, EXT_KEY_SHARE) {
        lemma_first_secp_scan(rfc_key_shares(d)->Some_0);
    }
}

proof fn lemma_mask_aes(cfg: CfgTable, ch1: Option<ChKeptView>, body: Seq<u8>)
    requires rfc_client_hello(body) is Ok,
    ensures ch_aes(ch_at(cfg, ch1, body)) == rfc_client_hello(body)->Ok_0.cipher_suites.contains(TLS_AES_128_GCM_SHA256),
{
    hide(rfc_client_hello);
    hide(ch_run);
    lemma_ok_head(body);
    lemma_ch_ok_head(cfg, ch1, body);
    lemma_lsum_hc(cs_lp(ch1), ch_at(cfg, ch1, body).cs.list);
}

proof fn lemma_mask_h3_ks(cfg: CfgTable, ch1: Option<ChKeptView>, body: Seq<u8>)
    requires rfc_client_hello(body) is Ok,
    ensures ({
        let s = ch_at(cfg, ch1, body);
        let ch = rfc_client_hello(body)->Ok_0;
        &&& ch_h3(s) == (ch.alpn matches Some(a) && a.contains(H3_ALPN@))
        &&& ch.key_shares matches Some(ks) ==> ch_ks_cnt(s) == ks.len() && ch_ks_sec(s) == scan_share(ks, 0)
    }),
{
    hide(rfc_client_hello);
    hide(ch_run);
    lemma_ok_al(body);
    lemma_ok_ks(body);
    lemma_ch_ok_bodies(cfg, ch1, body);
    lemma_sum_al_ks(ChEnv { cfg, k: ch1 }, ok_exts(body));
}

proof fn lemma_mask_l16(cfg: CfgTable, ch1: Option<ChKeptView>, body: Seq<u8>, t: u16)
    requires
        rfc_client_hello(body) is Ok,
        t == EXT_SUPPORTED_GROUPS || t == EXT_SIGNATURE_ALGORITHMS || t == EXT_SIGNATURE_ALGORITHMS_CERT,
    ensures ({
        let o = l16_at(ch_at(cfg, ch1, body).xb.l.bodies, t);
        let v = ch_l16(rfc_client_hello(body)->Ok_0, t);
        &&& (o is Some) == (v is Some)
        &&& v matches Some(l) ==> ({
            &&& t == EXT_SUPPORTED_GROUPS ==> o->Some_0.sm.hit == l.contains(SECP256R1)
            &&& t != EXT_SUPPORTED_GROUPS && d_ok(cfg.d) ==> forall|i: nat| i < cfg.d.len() ==> #[trigger] bit(
                o->Some_0.sm.mask,
                i,
            ) == l.contains(cfg.d[i as int])
        })
    }),
{
    hide(rfc_client_hello);
    hide(ch_run);
    lemma_ok_l16(body, t);
    lemma_ch_ok_bodies(cfg, ch1, body);
    lemma_sum_l16(ChEnv { cfg, k: ch1 }, ok_exts(body), t);
}

/// No bit of 0 is set.
proof fn lemma_bit0()
    ensures forall|i: nat| !#[trigger] bit(0u64, i),
{
    assert forall|i: nat| !#[trigger] bit(0u64, i) by {
        if i < 64 {
            lemma_bit_zero(i as u64);
        }
    }
}

/// The two scheme masks over the table.
proof fn lemma_mask_sig(cfg: CfgTable, ch1: Option<ChKeptView>, body: Seq<u8>)
    requires
        d_ok(cfg.d),
        rfc_client_hello(body) is Ok,
    ensures ({
        let s = ch_at(cfg, ch1, body);
        let ch = rfc_client_hello(body)->Ok_0;
        &&& forall|i: nat| i < cfg.d.len() ==> #[trigger] bit(ch_sa_mask(s), i) == ch.sig_algs.contains(cfg.d[i as int])
        &&& ch_sc_some(s) == ch.sig_algs_cert is Some
        &&& forall|i: nat| i < cfg.d.len() ==> #[trigger] bit(ch_sc_mask(s), i)
            == (ch.sig_algs_cert matches Some(c) && c.contains(cfg.d[i as int]))
    }),
{
    hide(rfc_client_hello);
    hide(ch_run);
    lemma_bit0();
    lemma_mask_l16(cfg, ch1, body, EXT_SIGNATURE_ALGORITHMS);
    lemma_mask_l16(cfg, ch1, body, EXT_SIGNATURE_ALGORITHMS_CERT);
}

/// P5 for any CH1 view: each summary bit equals the parsed ClientHello's `contains`, each mask bit over the
/// table `d` (sorted, distinct, at most 64) equals `contains(d[i])`, and the share count and first secp256r1
/// share are the list's.
#[verifier::spinoff_prover]
pub proof fn theorem_ch_masks_any(cfg: CfgTable, ch1: Option<ChKeptView>, body: Seq<u8>)
    requires
        d_ok(cfg.d),
        rfc_client_hello(body) is Ok,
    ensures ({
        let s = ch_run(cfg, ch_init(ch1), body);
        let ch = rfc_client_hello(body)->Ok_0;
        &&& ch_aes(s) == ch.cipher_suites.contains(TLS_AES_128_GCM_SHA256)
        &&& ch_h3(s) == (ch.alpn matches Some(a) && a.contains(H3_ALPN@))
        &&& ch_p256(s) == offers_p256(ch)
        &&& forall|i: nat| i < cfg.d.len() ==> #[trigger] bit(ch_sa_mask(s), i) == ch.sig_algs.contains(cfg.d[i as int])
        &&& ch_sc_some(s) == ch.sig_algs_cert is Some
        &&& forall|i: nat| i < cfg.d.len() ==> #[trigger] bit(ch_sc_mask(s), i)
            == (ch.sig_algs_cert matches Some(c) && c.contains(cfg.d[i as int]))
        &&& ch.key_shares matches Some(ks) ==> ch_ks_cnt(s) == ks.len() && ch_ks_sec(s) == scan_share(ks, 0)
    }),
{
    hide(rfc_client_hello);
    hide(ch_run);
    lemma_mask_aes(cfg, ch1, body);
    lemma_mask_h3_ks(cfg, ch1, body);
    lemma_mask_l16(cfg, ch1, body, EXT_SUPPORTED_GROUPS);
    lemma_mask_sig(cfg, ch1, body);
}

/// P5's theorem (ClientHello without a CH1 view).
pub proof fn theorem_ch_masks(cfg: CfgTable, body: Seq<u8>)
    requires
        d_ok(cfg.d),
        rfc_client_hello(body) is Ok,
    ensures ({
        let s = ch_run(cfg, ch_init(None), body);
        let ch = rfc_client_hello(body)->Ok_0;
        &&& ch_aes(s) == ch.cipher_suites.contains(TLS_AES_128_GCM_SHA256)
        &&& ch_h3(s) == (ch.alpn matches Some(a) && a.contains(H3_ALPN@))
        &&& ch_p256(s) == offers_p256(ch)
        &&& forall|i: nat| i < cfg.d.len() ==> #[trigger] bit(ch_sa_mask(s), i) == ch.sig_algs.contains(cfg.d[i as int])
        &&& ch_sc_some(s) == ch.sig_algs_cert is Some
        &&& forall|i: nat| i < cfg.d.len() ==> #[trigger] bit(ch_sc_mask(s), i)
            == (ch.sig_algs_cert matches Some(c) && c.contains(cfg.d[i as int]))
        &&& ch.key_shares matches Some(ks) ==> ch_ks_cnt(s) == ks.len() && ch_ks_sec(s) == scan_share(ks, 0)
    }),
{
    theorem_ch_masks_any(cfg, None, body);
}

// ---- P4: CH2 against CH1, per field as CH2's bytes arrive ----

/// CH1's typed fields that `spec_same_except_shares` compares.
pub open spec fn kept_of(c: SpecClientHello) -> ChKeptView {
    ChKeptView {
        random: c.random,
        legacy_session_id: c.legacy_session_id,
        cipher_suites: c.cipher_suites,
        versions: c.versions,
        groups: c.groups,
        sig_algs: c.sig_algs,
        sig_algs_cert: c.sig_algs_cert,
        alpn: c.alpn,
        server_name: c.server_name,
        transport_params: c.transport_params,
    }
}

/// What CH1 keeps for a HelloRetryRequest (read once CH1 is accepted).
pub open spec fn ch_kept(s: ChS) -> ChKeptView {
    kept_of(ch_result(s)->Ok_0)
}

pub open spec fn l16_ne(r: Option<Seq<u16>>, o: Option<L16S>) -> bool {
    match (r, o) {
        (Some(l), Some(u)) => cm_ne(l, u.sm.cm),
        (None, None) => false,
        _ => true,
    }
}

pub open spec fn al_ne(r: Option<Seq<Seq<u8>>>, o: Option<AlS>) -> bool {
    match (r, o) {
        (Some(l), Some(a)) => cm_ne(alpn_bytes(l), a.cm),
        (None, None) => false,
        _ => true,
    }
}

pub open spec fn sn_ne(r: Option<Seq<u8>>, o: Option<SnS>) -> bool {
    match o {
        Some(y) => match (r, y.l.host) {
            (Some(h), Some(_)) => cm_ne(h, y.l.hc),
            (None, None) => false,
            _ => true,
        },
        None => r is Some,
    }
}

pub open spec fn tp_ne(r: Seq<u8>, o: Option<TpB>) -> bool {
    match o { Some(t) => cm_ne(r, t.cm), None => true }
}

/// P4's flag: some compared field of this ClientHello differs from CH1's. Random and session id (at most 32
/// bytes each, retained) are compared at the end; every other field byte by byte (or element by element) as it
/// arrives; presence at the end. `ch_result` never reads it, so CH2's own errors win (server.rs's order).
pub open spec fn cmp_flag(s: ChS) -> bool {
    match s.ch1 {
        None => false,
        Some(k) => {
            let m = s.xb.l.bodies;
            ||| s.pre.subrange(2, 34) != k.random
            ||| s.sid != k.legacy_session_id
            ||| cm_ne(k.cipher_suites, s.csm.cm)
            ||| l16_ne(Some(k.versions), l16_at(m, EXT_SUPPORTED_VERSIONS))
            ||| l16_ne(k.groups, l16_at(m, EXT_SUPPORTED_GROUPS))
            ||| l16_ne(Some(k.sig_algs), l16_at(m, EXT_SIGNATURE_ALGORITHMS))
            ||| l16_ne(k.sig_algs_cert, l16_at(m, EXT_SIGNATURE_ALGORITHMS_CERT))
            ||| al_ne(k.alpn, al_at(m))
            ||| sn_ne(k.server_name, sn_at(m))
            ||| tp_ne(k.transport_params, tp_at(m))
        },
    }
}

/// A u16 body's compare decides its typed field's inequality.
proof fn lemma_ne_l16(env: ChEnv, x: Seq<SpecExt>, t: u16, r: Option<Seq<u16>>)
    requires
        is_l16(t),
        l16_lp(env, t).r == opt_or(r),
        spec_find(x, t) matches Some(d) ==> rfc_u16_vec(d, 2, l16_ce(t)) is Some,
    ensures
        l16_ne(r, l16_at(ext_bodies(env, x), t))
            == (r != (match spec_find(x, t) { Some(d) => rfc_u16_vec(d, 2, l16_ce(t)), None => None })),
{
    lemma_l16_at(env, x, t);
    if let Some(d) = spec_find(x, t) {
        let l = rfc_u16_vec(d, 2, l16_ce(t))->Some_0;
        lemma_lsum_hc(l16_lp(env, t), l);
        lemma_cm_ne(opt_or(r), l);
    }
}

/// Equal alpn bytes iff equal lists (both canonical).
proof fn lemma_alpn_eq(d1: Seq<u8>, d2: Seq<u8>)
    requires rfc_alpn(d1) is Some, rfc_alpn(d2) is Some,
    ensures (d2 != alpn_bytes(rfc_alpn(d1)->Some_0)) == (rfc_alpn(d2) != rfc_alpn(d1)),
{
    lemma_alpn_canonical(d1);
    lemma_alpn_canonical(d2);
}

proof fn lemma_ne_al(env: ChEnv, x: Seq<SpecExt>, r: Option<Seq<Seq<u8>>>, r1: Option<Seq<u8>>)
    requires
        r1 matches Some(d1) ==> rfc_alpn(d1) == r,
        r1 is None ==> r is None,
        al_ref(env) == (match r { Some(l) => alpn_bytes(l), None => seq![] }),
        spec_find(x, EXT_ALPN) matches Some(d) ==> rfc_alpn(d) is Some,
    ensures
        al_ne(r, al_at(ext_bodies(env, x)))
            == (r != (match spec_find(x, EXT_ALPN) { Some(d) => rfc_alpn(d), None => None })),
{
    lemma_al_at(env, x);
    if let Some(d) = spec_find(x, EXT_ALPN) {
        lemma_cm_ne(al_ref(env), d);
        if let Some(d1) = r1 {
            if r is Some {
                lemma_alpn_eq(d1, d);
            }
        }
    }
}

proof fn lemma_ne_sn(env: ChEnv, x: Seq<SpecExt>, r: Option<Seq<u8>>)
    requires
        sn_ref(env) == host_or(r),
        spec_find(x, EXT_SERVER_NAME) matches Some(d) ==> rfc_server_name(d) is Some,
    ensures
        sn_ne(r, sn_at(ext_bodies(env, x)))
            == (r != (match spec_find(x, EXT_SERVER_NAME) { Some(d) => rfc_server_name(d)->Some_0, None => None })),
{
    lemma_sn_at(env, x);
    if let Some(d) = spec_find(x, EXT_SERVER_NAME) {
        if let Some(h) = rfc_server_name(d)->Some_0 {
            lemma_cm_ne(host_or(r), h);
        }
    }
}

proof fn lemma_ne_tp(env: ChEnv, x: Seq<SpecExt>, r: Seq<u8>)
    requires
        tp_ref(env) == r,
        spec_find(x, EXT_QUIC_TRANSPORT_PARAMETERS) is Some,
    ensures
        tp_ne(r, tp_at(ext_bodies(env, x))) == (r != spec_find(x, EXT_QUIC_TRANSPORT_PARAMETERS)->Some_0),
{
    lemma_tp_at(env, x);
    lemma_cm_ne(r, spec_find(x, EXT_QUIC_TRANSPORT_PARAMETERS)->Some_0);
}

/// CH1's alpn body, when it has one.
pub open spec fn alpn_body(b1: Seq<u8>) -> Option<Seq<u8>> {
    spec_find(rfc_ch_exts(rfc_ch_fields(b1)->Some_0), EXT_ALPN)
}

pub open spec fn kept_l16(k: ChKeptView, t: u16) -> Option<Seq<u16>> {
    if t == EXT_SUPPORTED_VERSIONS { Some(k.versions) } else if t == EXT_SUPPORTED_GROUPS { k.groups }
    else if t == EXT_SIGNATURE_ALGORITHMS { Some(k.sig_algs) } else { k.sig_algs_cert }
}

proof fn lemma_ch2_head(cfg: CfgTable, k: ChKeptView, body: Seq<u8>)
    requires rfc_client_hello(body) is Ok,
    ensures ({
        let s = ch_at(cfg, Some(k), body);
        let c = rfc_client_hello(body)->Ok_0;
        &&& s.ch1 == Some(k)
        &&& (s.pre.subrange(2, 34) != k.random) == (k.random != c.random)
        &&& (s.sid != k.legacy_session_id) == (k.legacy_session_id != c.legacy_session_id)
        &&& cm_ne(k.cipher_suites, s.csm.cm) == (k.cipher_suites != c.cipher_suites)
    }),
{
    hide(rfc_client_hello);
    hide(ch_run);
    let s = ch_at(cfg, Some(k), body);
    lemma_ok_head(body);
    lemma_ch_ok_head(cfg, Some(k), body);
    lemma_lsum_hc(cs_lp(Some(k)), s.cs.list);
    lemma_cm_ne(k.cipher_suites, s.cs.list);
}

proof fn lemma_ch2_l16(cfg: CfgTable, k: ChKeptView, body: Seq<u8>, t: u16)
    requires rfc_client_hello(body) is Ok, is_l16(t),
    ensures
        l16_ne(kept_l16(k, t), l16_at(ch_at(cfg, Some(k), body).xb.l.bodies, t))
            == (kept_l16(k, t) != ch_l16(rfc_client_hello(body)->Ok_0, t)),
{
    hide(rfc_client_hello);
    hide(ch_run);
    lemma_ok_l16(body, t);
    lemma_ch_ok_bodies(cfg, Some(k), body);
    lemma_ne_l16(ChEnv { cfg, k: Some(k) }, ok_exts(body), t, kept_l16(k, t));
}

proof fn lemma_ch2_l16s(cfg: CfgTable, k: ChKeptView, body: Seq<u8>)
    requires rfc_client_hello(body) is Ok,
    ensures ({
        let m = ch_at(cfg, Some(k), body).xb.l.bodies;
        let c = rfc_client_hello(body)->Ok_0;
        &&& l16_ne(Some(k.versions), l16_at(m, EXT_SUPPORTED_VERSIONS)) == (k.versions != c.versions)
        &&& l16_ne(k.groups, l16_at(m, EXT_SUPPORTED_GROUPS)) == (k.groups != c.groups)
        &&& l16_ne(Some(k.sig_algs), l16_at(m, EXT_SIGNATURE_ALGORITHMS)) == (k.sig_algs != c.sig_algs)
        &&& l16_ne(k.sig_algs_cert, l16_at(m, EXT_SIGNATURE_ALGORITHMS_CERT)) == (k.sig_algs_cert != c.sig_algs_cert)
    }),
{
    hide(rfc_client_hello);
    hide(ch_run);
    lemma_ch2_l16(cfg, k, body, EXT_SUPPORTED_VERSIONS);
    lemma_ch2_l16(cfg, k, body, EXT_SUPPORTED_GROUPS);
    lemma_ch2_l16(cfg, k, body, EXT_SIGNATURE_ALGORITHMS);
    lemma_ch2_l16(cfg, k, body, EXT_SIGNATURE_ALGORITHMS_CERT);
}

proof fn lemma_ch2_al(cfg: CfgTable, b1: Seq<u8>, body: Seq<u8>)
    requires rfc_client_hello(b1) is Ok, rfc_client_hello(body) is Ok,
    ensures ({
        let k = kept_of(rfc_client_hello(b1)->Ok_0);
        al_ne(k.alpn, al_at(ch_at(cfg, Some(k), body).xb.l.bodies)) == (k.alpn != rfc_client_hello(body)->Ok_0.alpn)
    }),
{
    hide(rfc_client_hello);
    hide(ch_run);
    let k = kept_of(rfc_client_hello(b1)->Ok_0);
    lemma_ok_al(b1);
    lemma_ok_al(body);
    lemma_ch_ok_bodies(cfg, Some(k), body);
    lemma_ne_al(ChEnv { cfg, k: Some(k) }, ok_exts(body), k.alpn, spec_find(ok_exts(b1), EXT_ALPN));
}

proof fn lemma_ch2_sn_tp(cfg: CfgTable, k: ChKeptView, body: Seq<u8>)
    requires rfc_client_hello(body) is Ok,
    ensures ({
        let m = ch_at(cfg, Some(k), body).xb.l.bodies;
        let c = rfc_client_hello(body)->Ok_0;
        &&& sn_ne(k.server_name, sn_at(m)) == (k.server_name != c.server_name)
        &&& tp_ne(k.transport_params, tp_at(m)) == (k.transport_params != c.transport_params)
    }),
{
    hide(rfc_client_hello);
    hide(ch_run);
    let x = ok_exts(body);
    lemma_ok_sn_tp(body);
    lemma_ch_ok_bodies(cfg, Some(k), body);
    lemma_ne_sn(ChEnv { cfg, k: Some(k) }, x, k.server_name);
    lemma_ne_tp(ChEnv { cfg, k: Some(k) }, x, k.transport_params);
}

/// F5: with CH1 accepted and CH2 accepted, the compare flag CH2's machine sets (it starts with CH1's kept view)
/// is exactly `!spec_same_except_shares`.
pub proof fn theorem_ch2(cfg: CfgTable, b1: Seq<u8>, body: Seq<u8>)
    requires rfc_client_hello(b1) is Ok,
    ensures rfc_client_hello(body) is Ok ==> (cmp_flag(ch_run(cfg, ch_init(Some(ch_kept(ch_run(cfg, ch_init(None), b1)))), body))
        == !spec_same_except_shares(rfc_client_hello(b1)->Ok_0, rfc_client_hello(body)->Ok_0)),
{
    hide(rfc_client_hello);
    hide(ch_run);
    hide(ch_result);
    theorem_ch(cfg, b1);
    let k = kept_of(rfc_client_hello(b1)->Ok_0);
    assert(ch_kept(ch_run(cfg, ch_init(None), b1)) == k);
    if rfc_client_hello(body) is Ok {
        lemma_ch2_head(cfg, k, body);
        lemma_ch2_l16s(cfg, k, body);
        lemma_ch2_al(cfg, b1, body);
        lemma_ch2_sn_tp(cfg, k, body);
    }
}

} // verus!

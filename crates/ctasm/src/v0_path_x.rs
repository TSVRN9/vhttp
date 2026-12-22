//! Exec mirror of `elf_v0::v0_path`, `judge_ctl::is_term` and `theorem::decl_w` (CT-ASM PX-ctl): each `==` its spec.
//! The recursive productions run as loops; a decimal value is kept capped at the name's length plus one, which
//! decides `ident`'s length check exactly.
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::elf_v0::*;
use crate::isa::Width;
#[cfg(verus_keep_ghost)]
use crate::judge_ctl::is_term;
#[cfg(verus_keep_ghost)]
use crate::theorem::{ar_rows, basic_w, decl_w, declass_arg_w, is_declassify, row_n, shim_at, shim_w, sym_n, term_n, terminal_paths};
use crate::seed::Seed;
use vstd::prelude::*;
use vstd::slice::{slice_subrange, slice_to_vec};

verus! {

/// The segments' view.
pub open spec fn segs_v(v: Seq<Vec<u8>>) -> Seq<Seq<u8>> { v.map_values(|x: Vec<u8>| x@) }

/// `n`, or `l + 1` if it is above `l`.
pub open spec fn cap(n: nat, l: nat) -> nat { if n <= l { n } else { l + 1 } }

/// `dec_run(s, p, 0)`: its end, and its value capped.
fn dec_run_x(s: &[u8], p: usize) -> (r: (usize, u128))
    requires p <= s@.len(),
    ensures r.0 as int == dec_run(s@, p as int, 0).0, r.0 <= s@.len(), r.1 as nat == cap(dec_run(s@, p as int, 0).1, s@.len()),
{
    let ghost l = s@.len();
    let mut j = p;
    let mut v: u128 = 0;
    let ghost mut g: nat = 0;
    while j < s.len() && 48 <= s[j] && s[j] <= 57
        invariant p <= j <= l, l == s@.len(), dec_run(s@, p as int, 0) == dec_run(s@, j as int, g), v as nat == cap(g, l),
        decreases l - j,
    {
        let d = (s[j] - 48) as u128;
        let ghost g1: nat = g * 10 + d as nat;
        if v <= s.len() as u128 {
            assert(v * 10 + d <= 10 * l + 9) by (nonlinear_arith) requires v <= l, d <= 9;
            let w = v * 10 + d;
            v = if w <= s.len() as u128 { w } else { s.len() as u128 + 1 };
        } else {
            assert(g1 >= g);
        }
        proof { g = g1; }
        j += 1;
    }
    (j, v)
}

/// `dec`: the end and the capped value.
fn dec_x(s: &[u8], p: usize) -> (r: Option<(usize, u128)>)
    requires p <= s@.len(),
    ensures match dec(s@, p as int) {
        Some((q, n)) => r matches Some((q2, n2)) && q2 as int == q && q <= s@.len() && n2 as nat == cap(n, s@.len()),
        None => r is None,
    },
{
    if p < s.len() && s[p] == 48 {
        Some((p + 1, 0))
    } else if p < s.len() && 49 <= s[p] && s[p] <= 57 {
        Some(dec_run_x(s, p))
    } else {
        None
    }
}

fn b62_end_x(s: &[u8], p: usize) -> (r: Option<usize>)
    requires p <= s@.len(),
    ensures
        match b62_end(s@, p as int) { Some(q) => r matches Some(q2) && q2 as int == q, None => r is None },
        r matches Some(q2) ==> q2 <= s@.len(),
{
    let mut j = p;
    while j < s.len() && ((48 <= s[j] && s[j] <= 57) || (65 <= s[j] && s[j] <= 90) || (97 <= s[j] && s[j] <= 122))
        invariant p <= j <= s@.len(), b62_end(s@, p as int) == b62_end(s@, j as int),
        decreases s@.len() - j,
    {
        j += 1;
    }
    if j < s.len() && s[j] == 95 { Some(j + 1) } else { None }
}

/// `ident`: its end and its bytes.
fn ident_x(s: &[u8], p: usize) -> (r: Option<(usize, Vec<u8>)>)
    requires p <= s@.len(),
    ensures match ident(s@, p as int) {
        Some((q, n)) => r matches Some((q2, v)) && q2 as int == q && v@ == n && q <= s@.len(),
        None => r is None,
    },
{
    let p1 = if p < s.len() && s[p] == 115 {
        match b62_end_x(s, p + 1) { Some(x) => x, None => return None }
    } else {
        p
    };
    if p1 < s.len() && s[p1] == 117 {
        return None;
    }
    match dec_x(s, p1) {
        None => None,
        Some((q, n)) => {
            let q2 = if q < s.len() && s[q] == 95 { q + 1 } else { q };
            if (q2 as u128) + n <= s.len() as u128 {
                let e = q2 + n as usize;
                let v = slice_to_vec(slice_subrange(s, q2, e));
                Some((e, v))
            } else {
                None
            }
        },
    }
}

/// `chain`'s `N` prefix `[p, p + 2)`: a namespace tag.
pub open spec fn npair(s: Seq<u8>, p: int) -> bool { 0 <= p && p + 1 < s.len() && s[p] == 78 && 97 <= s[p + 1] <= 122 }

/// `m` identifiers after `(q, segs)`, each appended.
pub open spec fn idents(s: Seq<u8>, q: int, segs: Seq<Seq<u8>>, m: nat) -> Option<(int, Seq<Seq<u8>>)>
    decreases m,
{
    if m == 0 {
        Some((q, segs))
    } else {
        match idents(s, q, segs, (m - 1) as nat) {
            Some((r, sg)) => match ident(s, r) { Some((r2, n)) => Some((r2, sg.push(n))), None => None },
            None => None,
        }
    }
}

pub open spec fn then_idents(x: Option<(int, Seq<Seq<u8>>)>, s: Seq<u8>, m: nat) -> Option<(int, Seq<Seq<u8>>)> {
    match x { Some((q, segs)) => idents(s, q, segs, m), None => None }
}

/// `m` namespace tags at `p` peel into `m` trailing identifiers.
proof fn lemma_chain(s: Seq<u8>, p: int, m: nat)
    requires forall|t: int| 0 <= t < m ==> #[trigger] npair(s, p + 2 * t),
    ensures chain(s, p) == then_idents(chain(s, p + 2 * m), s, m),
    decreases m,
{
    if m > 0 {
        assert forall|t: int| 0 <= t < m - 1 implies #[trigger] npair(s, (p + 2) + 2 * t) by {
            assert(npair(s, p + 2 * (t + 1)));
            assert(p + 2 * (t + 1) == (p + 2) + 2 * t);
        }
        lemma_chain(s, p + 2, (m - 1) as nat);
        assert(npair(s, p + 2 * 0));
        assert((p + 2) + 2 * (m - 1) == p + 2 * m);
    }
}

/// `chain`: its end and its segments.
fn chain_x(s: &[u8], p: usize) -> (r: Option<(usize, Vec<Vec<u8>>)>)
    requires p <= s@.len(),
    ensures match chain(s@, p as int) {
        Some((q, segs)) => r matches Some((q2, v)) && q2 as int == q && segs_v(v@) == segs,
        None => r is None,
    },
{
    let mut j = p;
    let mut m: usize = 0;
    while j < s.len() && s.len() - j > 1 && s[j] == 78 && 97 <= s[j + 1] && s[j + 1] <= 122
        invariant p <= j <= s@.len(), j == p + 2 * m, forall|t: int| 0 <= t < m ==> #[trigger] npair(s@, p + 2 * t),
        decreases s@.len() - j,
    {
        assert(npair(s@, p + 2 * m));
        j += 2;
        m += 1;
    }
    proof { lemma_chain(s@, p as int, m as nat); }
    if !(j < s.len() && s[j] == 67) {
        return None;
    }
    let (mut q, n0) = match ident_x(s, j + 1) { Some(x) => x, None => return None };
    let mut v: Vec<Vec<u8>> = Vec::new();
    v.push(n0);
    proof { assert(segs_v(v@) =~= seq![n0@]); }
    let ghost base = chain(s@, j as int);
    let mut t: usize = 0;
    while t < m
        invariant
            t <= m, q <= s@.len(), base matches Some((q0, segs0)),
            chain(s@, p as int) == then_idents(base, s@, m as nat),
            idents(s@, base->Some_0.0, base->Some_0.1, t as nat) == Some((q as int, segs_v(v@))),
        decreases m - t,
    {
        match ident_x(s, q) {
            Some((q1, n)) => {
                let ghost old_v = segs_v(v@);
                v.push(n);
                proof { assert(segs_v(v@) =~= old_v.push(n@)); }
                q = q1;
            },
            None => {
                proof { lemma_idents_none(s@, base->Some_0.0, base->Some_0.1, (t + 1) as nat, m as nat); }
                return None;
            },
        }
        t += 1;
    }
    Some((q, v))
}

proof fn lemma_idents_none(s: Seq<u8>, q: int, segs: Seq<Seq<u8>>, t: nat, m: nat)
    requires t <= m, idents(s, q, segs, t) is None,
    ensures idents(s, q, segs, m) is None,
    decreases m - t,
{
    if t < m {
        lemma_idents_none(s, q, segs, t + 1, m);
    }
}

/// `v0_path`, exactly.
pub fn v0_path_x(s: &[u8]) -> (r: Option<Vec<Vec<u8>>>)
    ensures match v0_path(s@) { Some(p) => r matches Some(v) && segs_v(v@) == p, None => r is None },
{
    if !(s.len() >= 3 && s[0] == 95 && s[1] == 82) {
        return None;
    }
    let (p, _) = dec_run_x(s, 2);
    let c = if p < s.len() && s[p] == 73 { chain_x(s, p + 1) } else { chain_x(s, p) };
    match c { Some((_, v)) => Some(v), None => None }
}

fn eq_bytes(x: &[u8], y: &[u8]) -> (r: bool)
    ensures r == (x@ == y@),
{
    if x.len() != y.len() {
        return false;
    }
    let mut k = 0;
    while k < x.len()
        invariant k <= x@.len(), x@.len() == y@.len(), forall|k2: int| 0 <= k2 < k ==> x@[k2] == y@[k2],
        decreases x@.len() - k,
    {
        if x[k] != y[k] {
            return false;
        }
        k += 1;
    }
    proof { assert(x@ =~= y@); }
    true
}

/// `terminal_paths().contains(p)`.
fn term_path_x(p: &Vec<Vec<u8>>) -> (r: bool)
    ensures r == terminal_paths().contains(segs_v(p@)),
{
    let ghost q = segs_v(p@);
    if p.len() == 3 {
        let x0 = p[0].as_slice();
        let x1 = p[1].as_slice();
        let x2 = p[2].as_slice();
        proof { assert(q.len() == 3 && q[0] == x0@ && q[1] == x1@ && q[2] == x2@); lemma_term3(q); }
        (eq_bytes(x0, b"core") && ((eq_bytes(x1, b"panicking") && (eq_bytes(x2, b"panic") || eq_bytes(x2, b"panic_fmt")
            || eq_bytes(x2, b"panic_bounds_check") || eq_bytes(x2, b"panic_nounwind") || eq_bytes(x2, b"panic_cannot_unwind")
            || eq_bytes(x2, b"panic_in_cleanup")))
            || ((eq_bytes(x1, b"option") || eq_bytes(x1, b"result")) && eq_bytes(x2, b"unwrap_failed"))))
        || (eq_bytes(x0, b"alloc") && ((eq_bytes(x1, b"raw_vec") && eq_bytes(x2, b"handle_error"))
            || (eq_bytes(x1, b"alloc") && eq_bytes(x2, b"handle_alloc_error"))))
    } else if p.len() == 4 {
        let x0 = p[0].as_slice();
        let x1 = p[1].as_slice();
        let x2 = p[2].as_slice();
        let x3 = p[3].as_slice();
        proof { assert(q.len() == 4 && q[0] == x0@ && q[1] == x1@ && q[2] == x2@ && q[3] == x3@); lemma_term4(q); }
        eq_bytes(x0, b"core") && eq_bytes(x1, b"slice") && eq_bytes(x2, b"index") && eq_bytes(x3, b"slice_index_fail")
    } else {
        proof { lemma_term_len(q); }
        false
    }
}

proof fn lemma_term_len(q: Seq<Seq<u8>>)
    ensures terminal_paths().contains(q) ==> q.len() == 3 || q.len() == 4,
{
}

proof fn lemma_term3(q: Seq<Seq<u8>>)
    requires q.len() == 3,
    ensures terminal_paths().contains(q) == ((q[0] == b"core"@ && ((q[1] == b"panicking"@ && (q[2] == b"panic"@
        || q[2] == b"panic_fmt"@ || q[2] == b"panic_bounds_check"@ || q[2] == b"panic_nounwind"@
        || q[2] == b"panic_cannot_unwind"@ || q[2] == b"panic_in_cleanup"@))
        || ((q[1] == b"option"@ || q[1] == b"result"@) && q[2] == b"unwrap_failed"@)))
        || (q[0] == b"alloc"@ && ((q[1] == b"raw_vec"@ && q[2] == b"handle_error"@)
        || (q[1] == b"alloc"@ && q[2] == b"handle_alloc_error"@)))),
{
    assert(q == seq![q[0], q[1], q[2]]);
}

proof fn lemma_term4(q: Seq<Seq<u8>>)
    requires q.len() == 4,
    ensures terminal_paths().contains(q) == (q[0] == b"core"@ && q[1] == b"slice"@ && q[2] == b"index"@
        && q[3] == b"slice_index_fail"@),
{
    assert(q == seq![q[0], q[1], q[2], q[3]]);
}

/// `is_declassify(p)`.
fn declass_path_x(p: &Vec<Vec<u8>>) -> (r: bool)
    ensures r == is_declassify(segs_v(p@)),
{
    p.len() == 3 && eq_bytes(p[1].as_slice(), b"ct") && eq_bytes(p[2].as_slice(), b"declassify")
}

/// `is_term(img, t)` (`decl` false; the declassify half is `decl_w_x`).
pub fn sym_at_x(img: &Image, t: u64, decl: bool) -> (r: bool)
    requires !decl,
    ensures r == is_term(*img, t),
{
    let mut k = 0;
    while k < img.syms.len()
        invariant k <= img.syms@.len(), forall|k2: int| 0 <= k2 < k ==> !(#[trigger] img.syms@[k2].value == t
            && (v0_path(img.syms@[k2].name@) matches Some(p) && terminal_paths().contains(p))),
        decreases img.syms@.len() - k,
    {
        if img.syms[k].value == t {
            if let Some(p) = v0_path_x(img.syms[k].name.as_slice()) {
                if term_path_x(&p) {
                    return true;
                }
            }
        }
        k += 1;
    }
    false
}

/// `sym_n(ar_rows(seed), name)`.
fn sym_n_x(seed: &Seed, name: &[u8]) -> (r: u64)
    ensures r as nat == sym_n(ar_rows(*seed), name@),
{
    let ghost rows = ar_rows(*seed);
    let mut best: Option<u64> = None;
    let mut j = 0;
    while j < seed.term_ar.len()
        invariant
            j <= seed.term_ar@.len(), rows == ar_rows(*seed), rows.len() == seed.term_ar@.len(),
            match best { Some(u) => row_n(rows, name@, j as nat) == Some(u as nat), None => row_n(rows, name@, j as nat) is None },
        decreases seed.term_ar@.len() - j,
    {
        proof { assert(rows[j as int] == (seed.term_ar@[j as int].0@, seed.term_ar@[j as int].1 as nat)); }
        if eq_bytes(seed.term_ar[j].0.as_slice(), name) {
            let v = if seed.term_ar[j].1 > 6 { 6 } else { seed.term_ar[j].1 };
            best = Some(match best { Some(u) => if u > v { u } else { v }, None => v });
        }
        j += 1;
    }
    match best { Some(u) => u, None => 6 }
}

/// `term_n(img, ar_rows(seed), x, |syms|)`: the argument registers a terminal call to `x` hands over.
pub fn term_n_x(img: &Image, seed: &Seed, x: u64) -> (r: u64)
    ensures r as nat == term_n(*img, ar_rows(*seed), x, img.syms@.len()),
{
    let mut r: u64 = 0;
    let mut k = 0;
    proof { reveal_with_fuel(term_n, 1); }
    while k < img.syms.len()
        invariant k <= img.syms@.len(), r as nat == term_n(*img, ar_rows(*seed), x, k as nat),
        decreases img.syms@.len() - k,
    {
        proof { reveal_with_fuel(term_n, 1); }
        if img.syms[k].value == x {
            if let Some(p) = v0_path_x(img.syms[k].name.as_slice()) {
                if term_path_x(&p) {
                    let v = sym_n_x(seed, img.syms[k].name.as_slice());
                    if v > r { r = v; }
                }
            }
        }
        k += 1;
    }
    r
}

/// `basic_w(c)`.
fn basic_w_x(c: u8) -> (r: Option<Width>)
    ensures r == basic_w(c),
{
    if c == 104 || c == 97 || c == 98 { Some(Width::W1) }
    else if c == 116 || c == 115 { Some(Width::W2) }
    else if c == 109 || c == 108 { Some(Width::W4) }
    else if c == 121 || c == 120 || c == 106 || c == 105 { Some(Width::W8) }
    else { None }
}

/// `declass_arg_w(s)`.
fn declass_arg_w_x(s: &[u8]) -> (r: Option<Width>)
    ensures r == declass_arg_w(s@),
{
    if !(s.len() >= 3 && s[0] == 95 && s[1] == 82) {
        return None;
    }
    let (p, _) = dec_run_x(s, 2);
    if p < s.len() && s[p] == 73 {
        match chain_x(s, p + 1) {
            Some((q, _)) => if q < s.len() && q + 1 < s.len() && s[q + 1] == 69 { basic_w_x(s[q]) } else { None },
            None => None,
        }
    } else {
        None
    }
}

/// `decl_w(img, t)`: the narrowest declassify instance of known width at `t`.
pub fn decl_w_x(img: &Image, t: u64) -> (r: Option<Width>)
    ensures r == decl_w(*img, t),
{
    let (mut f1, mut f2, mut f4, mut f8) = (false, false, false, false);
    let mut k = 0;
    while k < img.syms.len()
        invariant
            k <= img.syms@.len(),
            f1 == exists|j: int| j < k && #[trigger] shim_at(*img, j, t, Width::W1),
            f2 == exists|j: int| j < k && #[trigger] shim_at(*img, j, t, Width::W2),
            f4 == exists|j: int| j < k && #[trigger] shim_at(*img, j, t, Width::W4),
            f8 == exists|j: int| j < k && #[trigger] shim_at(*img, j, t, Width::W8),
        decreases img.syms@.len() - k,
    {
        let mut hit: Option<Width> = None;
        if img.syms[k].value == t {
            if let Some(p) = v0_path_x(img.syms[k].name.as_slice()) {
                if declass_path_x(&p) {
                    hit = declass_arg_w_x(img.syms[k].name.as_slice());
                }
            }
        }
        proof {
            assert(shim_at(*img, k as int, t, Width::W1) == (hit == Some(Width::W1)));
            assert(shim_at(*img, k as int, t, Width::W2) == (hit == Some(Width::W2)));
            assert(shim_at(*img, k as int, t, Width::W4) == (hit == Some(Width::W4)));
            assert(shim_at(*img, k as int, t, Width::W8) == (hit == Some(Width::W8)));
        }
        match hit {
            Some(Width::W1) => { f1 = true; },
            Some(Width::W2) => { f2 = true; },
            Some(Width::W4) => { f4 = true; },
            Some(Width::W8) => { f8 = true; },
            _ => {},
        }
        k += 1;
    }
    proof {
        assert(f1 == shim_w(*img, t, Width::W1));
        assert(f2 == shim_w(*img, t, Width::W2));
        assert(f4 == shim_w(*img, t, Width::W4));
        assert(f8 == shim_w(*img, t, Width::W8));
    }
    if f1 { Some(Width::W1) } else if f2 { Some(Width::W2) } else if f4 { Some(Width::W4) } else if f8 { Some(Width::W8) } else { None }
}

} // verus!

//! CT-ASM GDOM (docs/design/ct-asm.md §16.8, fill G1): the exec checks of a witness's sums (L2, L3, j2).
//! - The combination is never built: each scaled term goes into an accumulator holding one entry per variable met, so
//!   its per-variable sums (`ecsum`) are the combination's, and the check is that every entry is 0 (or a multiple of
//!   `2^t`). Cost O(witness × terms × variables met) per target, in i128 with checked arithmetic: an overflow rejects.
//! - Every check returns `false` (or `None`) to reject; the ensures say what `true` proves.
use crate::gdom::*;
use crate::rel::Var;
use crate::taint_ops::eq_gpr;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::gdom_arith::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma_pow2_pos, lemma_pow2_strictly_increases, lemma_pow2_unfold, pow2};

verus! {

fn eq_ev(x: EV, y: EV) -> (r: bool)
    ensures r == (x == y),
{
    match (x, y) {
        (EV::Pre(Var::G(a)), EV::Pre(Var::G(b))) | (EV::Post(Var::G(a)), EV::Post(Var::G(b))) => eq_gpr(a, b),
        (EV::Pre(Var::S(a)), EV::Pre(Var::S(b))) | (EV::Post(Var::S(a)), EV::Post(Var::S(b))) => a == b,
        (EV::Pre(Var::L(a)), EV::Pre(Var::L(b))) | (EV::Post(Var::L(a)), EV::Post(Var::L(b))) => a == b,
        _ => false,
    }
}

/// `2^t`.
fn pow2_x(t: u8) -> (r: i128)
    requires t <= 64,
    ensures r as int == pow2(t as nat),
{
    let mut r: i128 = 1;
    let mut k: u8 = 0;
    proof { lemma2_to64(); }
    while k < t
        invariant k <= t <= 64, r as int == pow2(k as nat),
        decreases t - k,
    {
        proof {
            lemma_pow2_unfold((k + 1) as nat);
            lemma2_to64();
            if k < 64 { lemma_pow2_strictly_increases(k as nat, 64); }
        }
        r = r * 2;
        k = k + 1;
    }
    r
}

/// `x` is a multiple of `m`.
fn mod0_x(x: i128, m: i128) -> (r: bool)
    requires m > 0,
    ensures r ==> (x as int) % (m as int) == 0,
{
    if x >= 0 {
        (x as u128) % (m as u128) == 0
    } else if x == i128::MIN {
        false
    } else {
        let y = -x;
        let r = (y as u128) % (m as u128) == 0;
        proof { if r { lemma_mod0_mul(y as int, -1, m as int); } }
        r
    }
}

/// Adds `a·v` to the accumulator.
fn add1(acc: &mut Vec<(EV, i128)>, v: EV, a: i128) -> (r: bool)
    ensures r ==> forall|u: EV| #[trigger] ecsum(etsv(final(acc)@), u) == ecsum(etsv(old(acc)@), u) + if v == u { a as int } else { 0 },
{
    let mut j: usize = 0;
    while j < acc.len()
        invariant acc@ == old(acc)@, j <= acc.len(),
        decreases acc.len() - j,
    {
        if eq_ev(acc[j].0, v) {
            let b = acc[j].1;
            let s = match b.checked_add(a) { Some(s) => s, None => return false };
            acc.set(j, (v, s));
            proof {
                let x = etsv(old(acc)@);
                assert(etsv(acc@) =~= x.update(j as int, (x[j as int].0, x[j as int].1 + a)));
                assert forall|u: EV| #[trigger] ecsum(etsv(acc@), u) == ecsum(x, u) + if v == u { a as int } else { 0 } by {
                    lemma_ecsum_upd(x, j as int, a as int, u);
                }
            }
            return true;
        }
        j = j + 1;
    }
    acc.push((v, a));
    proof {
        let x = etsv(old(acc)@);
        assert(etsv(acc@).drop_last() =~= x);
    }
    true
}

/// Adds `sc(ts, l)` to the accumulator.
fn add_sc(acc: &mut Vec<(EV, i128)>, ts: &Vec<(EV, i128)>, l: i128) -> (r: bool)
    ensures r ==> forall|u: EV| #[trigger] ecsum(etsv(final(acc)@), u) == ecsum(etsv(old(acc)@), u) + ecsum(sc(etsv(ts@), l as int), u),
{
    let ghost s = sc(etsv(ts@), l as int);
    let ghost a0 = etsv(acc@);
    let mut j: usize = 0;
    while j < ts.len()
        invariant
            j <= ts.len(), s == sc(etsv(ts@), l as int), a0 == etsv(old(acc)@),
            forall|u: EV| #[trigger] ecsum(etsv(acc@), u) == ecsum(a0, u) + ecsum(s.take(j as int), u),
        decreases ts.len() - j,
    {
        let (v, a) = ts[j];
        let p = match l.checked_mul(a) { Some(p) => p, None => return false };
        let ghost a1 = etsv(acc@);
        if !add1(acc, v, p) { return false; }
        proof {
            assert(s[j as int] == (v, l as int * a as int));
            assert forall|u: EV| #[trigger] ecsum(etsv(acc@), u) == ecsum(a0, u) + ecsum(s.take(j + 1), u) by {
                lemma_ecsum_take(s, j as int, u);
                assert(ecsum(a1, u) == ecsum(a0, u) + ecsum(s.take(j as int), u));
            }
        }
        j = j + 1;
    }
    proof { assert(s.take(j as int) =~= s); }
    true
}

/// Adds `cts(pv, lv)` to the accumulator and returns `ccs(pv, lv)`, `pv` and `lv` being `ps`'s and `ls`'s views.
fn lf_comb(acc: &mut Vec<(EV, i128)>, ps: &Vec<LFX>, ls: &Vec<(u64, i128)>, Ghost(pv): Ghost<Seq<LF<EV>>>, Ghost(lv): Ghost<Seq<(u64, int)>>) -> (r: Option<i128>)
    requires
        pv.len() == ps@.len() && forall|i: int| 0 <= i < pv.len() ==> #[trigger] pv[i] == ps@[i]@,
        lv.len() == ls@.len() && forall|q: int| 0 <= q < lv.len() ==> #[trigger] lv[q] == (ls@[q].0, ls@[q].1 as int),
    ensures
        r matches Some(c) ==> idx_ok(lv, pv.len()) && c as int == ccs(pv, lv)
            && forall|u: EV| #[trigger] ecsum(etsv(final(acc)@), u) == ecsum(etsv(old(acc)@), u) + ecsum(cts(pv, lv), u),
{
    let ghost a0 = etsv(acc@);
    let mut c: i128 = 0;
    let mut k: usize = 0;
    while k < ls.len()
        invariant
            k <= ls.len(), a0 == etsv(old(acc)@),
            pv.len() == ps@.len() && forall|i: int| 0 <= i < pv.len() ==> #[trigger] pv[i] == ps@[i]@,
            lv.len() == ls@.len() && forall|q: int| 0 <= q < lv.len() ==> #[trigger] lv[q] == (ls@[q].0, ls@[q].1 as int),
            idx_ok(lv.take(k as int), pv.len()), c as int == ccs(pv, lv.take(k as int)),
            forall|u: EV| #[trigger] ecsum(etsv(acc@), u) == ecsum(a0, u) + ecsum(cts(pv, lv.take(k as int)), u),
        decreases ls.len() - k,
    {
        let (i, l) = ls[k];
        if i >= ps.len() as u64 { return None; }
        let f = &ps[i as usize];
        let ghost a1 = etsv(acc@);
        if !add_sc(acc, &f.ts, l) { return None; }
        let cl = match l.checked_mul(f.c) { Some(x) => x, None => return None };
        c = match c.checked_add(cl) { Some(x) => x, None => return None };
        proof { lemma_lf_step(pv, lv, k as int, a0, a1, etsv(acc@)); }
        k = k + 1;
    }
    proof { assert(lv.take(k as int) =~= lv); }
    Some(c)
}

proof fn lemma_lf_step(pv: Seq<LF<EV>>, lv: Seq<(u64, int)>, k: int, a0: Seq<(EV, int)>, a1: Seq<(EV, int)>, a2: Seq<(EV, int)>)
    requires
        0 <= k < lv.len(), lv[k].0 < pv.len(), idx_ok(lv.take(k), pv.len()),
        forall|u: EV| #[trigger] ecsum(a1, u) == ecsum(a0, u) + ecsum(cts(pv, lv.take(k)), u),
        forall|u: EV| #[trigger] ecsum(a2, u) == ecsum(a1, u) + ecsum(sc(pv[lv[k].0 as int].ts, lv[k].1), u),
    ensures
        idx_ok(lv.take(k + 1), pv.len()),
        cts(pv, lv.take(k + 1)) == cts(pv, lv.take(k)) + sc(pv[lv[k].0 as int].ts, lv[k].1),
        ccs(pv, lv.take(k + 1)) == ccs(pv, lv.take(k)) + lv[k].1 * pv[lv[k].0 as int].c,
        forall|u: EV| #[trigger] ecsum(a2, u) == ecsum(a0, u) + ecsum(cts(pv, lv.take(k + 1)), u),
{
    let (x, y) = (lv.take(k + 1), lv.take(k));
    assert(x.drop_last() =~= y);
    assert forall|q: int| 0 <= q < x.len() implies (#[trigger] x[q]).0 < pv.len() by { if q < k { assert(x[q] == y[q]); } }
    assert forall|u: EV| #[trigger] ecsum(a2, u) == ecsum(a0, u) + ecsum(cts(pv, x), u) by {
        lemma_ecsum_cat(cts(pv, y), sc(pv[lv[k].0 as int].ts, lv[k].1), u);
    }
}

/// `lf_comb` for congruences (`kts`, `krs`), also checking each one's modulus is at least `2^t`.
fn lc_comb(acc: &mut Vec<(EV, i128)>, ps: &Vec<LCX>, ls: &Vec<(u64, i128)>, t: u8, Ghost(pv): Ghost<Seq<LC<EV>>>, Ghost(lv): Ghost<Seq<(u64, int)>>) -> (r: Option<i128>)
    requires
        pv.len() == ps@.len() && forall|i: int| 0 <= i < pv.len() ==> #[trigger] pv[i] == ps@[i]@,
        lv.len() == ls@.len() && forall|q: int| 0 <= q < lv.len() ==> #[trigger] lv[q] == (ls@[q].0, ls@[q].1 as int),
    ensures
        r matches Some(c) ==> idx_ok(lv, pv.len()) && c as int == krs(pv, lv)
            && (forall|q: int| 0 <= q < lv.len() ==> t as nat <= pv[(#[trigger] lv[q]).0 as int].t)
            && forall|u: EV| #[trigger] ecsum(etsv(final(acc)@), u) == ecsum(etsv(old(acc)@), u) + ecsum(kts(pv, lv), u),
{
    let ghost a0 = etsv(acc@);
    let mut c: i128 = 0;
    let mut k: usize = 0;
    while k < ls.len()
        invariant
            k <= ls.len(), a0 == etsv(old(acc)@),
            pv.len() == ps@.len() && forall|i: int| 0 <= i < pv.len() ==> #[trigger] pv[i] == ps@[i]@,
            lv.len() == ls@.len() && forall|q: int| 0 <= q < lv.len() ==> #[trigger] lv[q] == (ls@[q].0, ls@[q].1 as int),
            idx_ok(lv.take(k as int), pv.len()), c as int == krs(pv, lv.take(k as int)),
            forall|q: int| 0 <= q < k ==> t as nat <= pv[(#[trigger] lv[q]).0 as int].t,
            forall|u: EV| #[trigger] ecsum(etsv(acc@), u) == ecsum(a0, u) + ecsum(kts(pv, lv.take(k as int)), u),
        decreases ls.len() - k,
    {
        let (i, l) = ls[k];
        if i >= ps.len() as u64 { return None; }
        let f = &ps[i as usize];
        if f.t < t { return None; }
        let ghost a1 = etsv(acc@);
        if !add_sc(acc, &f.ts, l) { return None; }
        let cl = match l.checked_mul(f.r) { Some(x) => x, None => return None };
        c = match c.checked_add(cl) { Some(x) => x, None => return None };
        proof { lemma_lc_step(pv, lv, k as int, a0, a1, etsv(acc@)); }
        k = k + 1;
    }
    proof { assert(lv.take(k as int) =~= lv); }
    Some(c)
}

proof fn lemma_lc_step(pv: Seq<LC<EV>>, lv: Seq<(u64, int)>, k: int, a0: Seq<(EV, int)>, a1: Seq<(EV, int)>, a2: Seq<(EV, int)>)
    requires
        0 <= k < lv.len(), lv[k].0 < pv.len(), idx_ok(lv.take(k), pv.len()),
        forall|u: EV| #[trigger] ecsum(a1, u) == ecsum(a0, u) + ecsum(kts(pv, lv.take(k)), u),
        forall|u: EV| #[trigger] ecsum(a2, u) == ecsum(a1, u) + ecsum(sc(pv[lv[k].0 as int].ts, lv[k].1), u),
    ensures
        idx_ok(lv.take(k + 1), pv.len()),
        krs(pv, lv.take(k + 1)) == krs(pv, lv.take(k)) + lv[k].1 * pv[lv[k].0 as int].r,
        forall|u: EV| #[trigger] ecsum(a2, u) == ecsum(a0, u) + ecsum(kts(pv, lv.take(k + 1)), u),
{
    let (x, y) = (lv.take(k + 1), lv.take(k));
    assert(x.drop_last() =~= y);
    assert forall|q: int| 0 <= q < x.len() implies (#[trigger] x[q]).0 < pv.len() by { if q < k { assert(x[q] == y[q]); } }
    assert forall|u: EV| #[trigger] ecsum(a2, u) == ecsum(a0, u) + ecsum(kts(pv, x), u) by {
        lemma_ecsum_cat(kts(pv, y), sc(pv[lv[k].0 as int].ts, lv[k].1), u);
    }
}

/// Every entry of the accumulator is `zm(_, m)`, so every variable's sum is.
fn zero_x(acc: &Vec<(EV, i128)>, m: i128) -> (r: bool)
    requires m >= 0,
    ensures r ==> zall(etsv(acc@), m as int),
{
    let ghost x = etsv(acc@);
    let mut j: usize = 0;
    proof { assert forall|u: EV| zm(#[trigger] ecsum(x.take(0), u), m as int) by { lemma_zm0(m as int); } }
    while j < acc.len()
        invariant j <= acc.len(), x == etsv(acc@), m >= 0, zall(x.take(j as int), m as int),
        decreases acc.len() - j,
    {
        let b = acc[j].1;
        if m == 0 { if b != 0 { return false; } } else if !mod0_x(b, m) { return false; }
        proof {
            assert forall|u: EV| zm(#[trigger] ecsum(x.take(j + 1), u), m as int) by {
                lemma_ecsum_take(x, j as int, u);
                assert(zm(ecsum(x.take(j as int), u), m as int));
                lemma_zm0(m as int);
                lemma_zm_add(ecsum(x.take(j as int), u), if x[j as int].0 == u { b as int } else { 0 }, m as int);
            }
        }
        j = j + 1;
    }
    proof { assert(x.take(j as int) =~= x); }
    true
}

/// The witness's coefficient vectors with i128 coefficients.
fn conv_u(ls: &Vec<(u64, u64)>) -> (r: Vec<(u64, i128)>)
    ensures r@.len() == ls@.len(), forall|q: int| 0 <= q < r@.len() ==> #[trigger] r@[q] == (ls@[q].0, ls@[q].1 as i128),
{
    let mut r: Vec<(u64, i128)> = Vec::new();
    let mut k: usize = 0;
    while k < ls.len()
        invariant k <= ls.len(), r@.len() == k, forall|q: int| 0 <= q < k ==> #[trigger] r@[q] == (ls@[q].0, ls@[q].1 as i128),
        decreases ls.len() - k,
    {
        r.push((ls[k].0, ls[k].1 as i128));
        k = k + 1;
    }
    r
}

fn conv_i(ls: &Vec<(u64, i64)>) -> (r: Vec<(u64, i128)>)
    ensures r@.len() == ls@.len(), forall|q: int| 0 <= q < r@.len() ==> #[trigger] r@[q] == (ls@[q].0, ls@[q].1 as i128),
{
    let mut r: Vec<(u64, i128)> = Vec::new();
    let mut k: usize = 0;
    while k < ls.len()
        invariant k <= ls.len(), r@.len() == k, forall|q: int| 0 <= q < k ==> #[trigger] r@[q] == (ls@[q].0, ls@[q].1 as i128),
        decreases ls.len() - k,
    {
        r.push((ls[k].0, ls[k].1 as i128));
        k = k + 1;
    }
    r
}

/// `Σλ·pi + Σν·pe` into a fresh accumulator; returns it and `fc`.
fn fsum(p: &PremX, w: &FWit) -> (r: Option<(Vec<(EV, i128)>, i128)>)
    ensures
        r matches Some((acc, c)) ==> fidx(p@, *w) && c as int == fc(p@, *w)
            && forall|u: EV| #[trigger] ecsum(etsv(acc@), u) == ecsum(fts(p@, *w), u),
{
    let li = conv_u(&w.li);
    let le = conv_i(&w.le);
    let mut acc: Vec<(EV, i128)> = Vec::new();
    let c1 = match lf_comb(&mut acc, &p.pi, &li, Ghost(p@.pi), Ghost(li_of(*w))) { Some(c) => c, None => return None };
    let c2 = match lf_comb(&mut acc, &p.pe, &le, Ghost(p@.pe), Ghost(le_of(*w))) { Some(c) => c, None => return None };
    let c = match c1.checked_add(c2) { Some(c) => c, None => return None };
    proof {
        assert forall|u: EV| #[trigger] ecsum(etsv(acc@), u) == ecsum(fts(p@, *w), u) by {
            lemma_ecsum_cat(cts(p@.pi, li_of(*w)), cts(p@.pe, le_of(*w)), u);
        }
    }
    Some((acc, c))
}

/// `farkas_ok`, in checked i128 arithmetic (an overflow rejects).
pub fn farkas_x(p: &PremX, w: &FWit, g: &LFX) -> (r: bool)
    ensures r ==> farkas_ok(p@, *w, g@),
{
    if w.mu == 0 { return false; }
    let (mut acc, c) = match fsum(p, w) { Some(x) => x, None => return false };
    let mu = w.mu as i128;
    if !add_sc(&mut acc, &g.ts, -mu) || !zero_x(&acc, 0) { return false; }
    let lhs = match mu.checked_mul(g.c) { Some(x) => x, None => return false };
    let rhs = match c.checked_add(mu - 1) { Some(x) => x, None => return false };
    proof {
        let s = fts(p@, *w) + sc(g@.ts, -(w.mu as int));
        assert forall|u: EV| zm(#[trigger] ecsum(s, u), 0) by {
            lemma_ecsum_cat(fts(p@, *w), sc(g@.ts, -(w.mu as int)), u);
            assert(zm(ecsum(etsv(acc@), u), 0));
        }
        lemma_zall_emod(s, 0);
    }
    lhs <= rhs
}

/// `farkas_dead`.
pub fn dead_x(p: &PremX, w: &FWit) -> (r: bool)
    ensures r ==> farkas_dead(p@, *w),
{
    let (acc, c) = match fsum(p, w) { Some(x) => x, None => return false };
    if !zero_x(&acc, 0) { return false; }
    proof {
        let s = fts(p@, *w);
        assert forall|u: EV| zm(#[trigger] ecsum(s, u), 0) by { assert(zm(ecsum(etsv(acc@), u), 0)); }
        lemma_zall_emod(s, 0);
    }
    c > 0
}

/// `cwit_ok`.
pub fn cwit_x(p: &PremX, w: &CWit, c: &LCX) -> (r: bool)
    ensures r ==> cwit_ok(p@, *w, c@),
{
    if c.t > 64 { return false; }
    let m = pow2_x(c.t);
    proof { lemma_pow2_pos(c.t as nat); }
    let kc = conv_i(&w.kc);
    let ke = conv_i(&w.ke);
    let mut acc: Vec<(EV, i128)> = Vec::new();
    let r1 = match lc_comb(&mut acc, &p.pc, &kc, c.t, Ghost(p@.pc), Ghost(kc_of(*w))) { Some(x) => x, None => return false };
    let r2 = match lf_comb(&mut acc, &p.pe, &ke, Ghost(p@.pe), Ghost(ke_of(*w))) { Some(x) => x, None => return false };
    if !add_sc(&mut acc, &c.ts, -1) || !zero_x(&acc, m) { return false; }
    let d = match r1.checked_sub(r2) { Some(x) => match x.checked_sub(c.r) { Some(y) => y, None => return false }, None => return false };
    if !mod0_x(d, m) { return false; }
    proof {
        let (k, e, s) = (kts(p@.pc, kc_of(*w)), cts(p@.pe, ke_of(*w)), sc(c@.ts, -1));
        assert forall|u: EV| zm(#[trigger] ecsum(k + e + s, u), m as int) by {
            lemma_ecsum_cat(k + e, s, u);
            lemma_ecsum_cat(k, e, u);
            assert(zm(ecsum(etsv(acc@), u), m as int));
        }
        lemma_zall_emod(k + e + s, m as int);
        assert forall|q: int| 0 <= q < w.kc@.len() implies c@.t <= p@.pc[(#[trigger] w.kc@[q]).0 as int].t by {
            assert(kc_of(*w)[q] == (w.kc@[q].0, w.kc@[q].1 as int));
        }
    }
    true
}

/// `ts` (or `sc(ts, -1)`) copied.
fn copy_ts(ts: &Vec<(EV, i128)>, neg: bool) -> (r: Option<Vec<(EV, i128)>>)
    ensures r matches Some(v) ==> etsv(v@) == if neg { sc(etsv(ts@), -1) } else { etsv(ts@) },
{
    let ghost x = if neg { sc(etsv(ts@), -1) } else { etsv(ts@) };
    let mut r: Vec<(EV, i128)> = Vec::new();
    let mut k: usize = 0;
    while k < ts.len()
        invariant
            k <= ts.len(), r@.len() == k, x == if neg { sc(etsv(ts@), -1) } else { etsv(ts@) },
            forall|q: int| 0 <= q < k ==> (#[trigger] r@[q]).0 == x[q].0 && r@[q].1 as int == x[q].1,
        decreases ts.len() - k,
    {
        let (v, a) = ts[k];
        if neg && a == i128::MIN { return None; }
        r.push((v, if neg { -a } else { a }));
        k = k + 1;
    }
    proof { assert(etsv(r@) =~= x); }
    Some(r)
}

/// `a` then `b`.
fn cat_ts(a: &Vec<(EV, i128)>, b: Vec<(EV, i128)>) -> (r: Option<Vec<(EV, i128)>>)
    ensures r matches Some(v) ==> etsv(v@) == etsv(a@) + etsv(b@),
{
    let mut v = match copy_ts(a, false) { Some(v) => v, None => return None };
    let ghost v0 = v@;
    let mut bb = b;
    let ghost b0 = bb@;
    v.append(&mut bb);
    proof { assert(v@ == v0 + b0); assert(etsv(v@) =~= etsv(v0) + etsv(b0)); }
    Some(v)
}

/// `j2_prem` (`None`: rejected).
pub fn j2_prem_x(p: PremX, d: &Option<LFX>, w: &Option<J2>) -> (r: Option<PremX>)
    ensures r matches Some(q) ==> q@ == j2_prem(p@, ne_view(*d), *w),
{
    let (dv, x) = match (d, w) { (Some(dv), Some(x)) => (dv, x), _ => return Some(p) };
    if x.t > 64 { return None; }
    let m = pow2_x(x.t);
    proof {
        lemma_pow2_pos(x.t as nat);
        vstd::arithmetic::power2::lemma2_to64();
        if x.t < 64 { vstd::arithmetic::power2::lemma_pow2_strictly_increases(x.t as nat, 64); }
    }
    assert(m <= 0x1_0000_0000_0000_0000);
    if !(-0x4000_0000_0000_0000_0000_0000 < dv.c && dv.c < 0x4000_0000_0000_0000_0000_0000) { return None; }
    match &x.wr {
        None => {
            let dd = match copy_ts(&dv.ts, x.swap) { Some(v) => v, None => return None };
            let dc = match copy_ts(&dv.ts, false) { Some(v) => v, None => return None };
            let gc = if x.swap { -dv.c } else { dv.c };
            let ge = LFX { ts: dd, c: gc };
            let ce = LCX { ts: dc, t: x.t, r: -dv.c };
            proof { if !x.swap { assert(sc(etsv(dv.ts@), 1) =~= etsv(dv.ts@)); } }
            if !farkas_x(&p, &x.le, &ge) || !cwit_x(&p, &x.cg, &ce) { return None; }
            let mut q = p;
            let ghost (p0, gts) = (q@, ge@.ts);
            q.pi.push(LFX { ts: ge.ts, c: gc + m });
            proof {
                let sg: int = if x.swap { -1 } else { 1 };
                assert(gts == sc(etsv(dv.ts@), sg));
                assert(q@.pi =~= p0.pi.push(LF { ts: gts, c: gc + m }));
                assert(q@ =~= j2_prem(p0, ne_view(*d), *w));
            }
            Some(q)
        },
        Some(r) => {
            if !(-0x4000_0000_0000_0000_0000_0000 < r.ec && r.ec < 0x4000_0000_0000_0000_0000_0000) { return None; }
            let ge = match copy_ts(&r.e, false) { Some(v) => v, None => return None };
            let gl = match copy_ts(&r.e, true) { Some(v) => v, None => return None };
            let gn = match copy_ts(&r.e, true) { Some(v) => v, None => return None };
            let gh = match copy_ts(&dv.ts, false) { Some(v) => v, None => return None };
            let gd = match copy_ts(&dv.ts, true) { Some(v) => v, None => return None };
            let gc = match cat_ts(&dv.ts, gn) { Some(v) => v, None => return None };
            let fe = LFX { ts: ge, c: r.ec };
            let fl = LFX { ts: gl, c: 1 - m - r.ec };
            let fh = LFX { ts: gh, c: dv.c + 1 - m };
            let fd = LFX { ts: gd, c: 1 - m - dv.c };
            let ce = LCX { ts: gc, t: x.t, r: r.ec - dv.c };
            if !(farkas_x(&p, &x.le, &fe) && farkas_x(&p, &r.lo, &fl) && farkas_x(&p, &r.dh, &fh) && farkas_x(&p, &r.dl, &fd) && cwit_x(&p, &x.cg, &ce)) {
                return None;
            }
            assert(wr_ok(p@, dv@, *x, *r)) by { reveal(wr_ok); }
            let mut q = p;
            let ghost (p0, gts) = (q@, fe@.ts);
            q.pi.push(LFX { ts: fe.ts, c: r.ec + 1 });
            proof { assert(q@.pi =~= p0.pi.push(LF { ts: gts, c: r.ec + 1 })); assert(q@ =~= j2_prem(p0, ne_view(*d), *w)); }
            Some(q)
        },
    }
}

/// J's three premises for `j` over `p` (`None`: its witness fails, rejected).
fn snap_x(p: &PremX, j: &Snap) -> (r: Option<(LFX, LFX, LFX)>)
    ensures r matches Some((h, l, e)) ==> h@ == snap_hi(p@, *j) && l@ == snap_lo(p@, *j) && e@ == snap_eq(p@, *j),
{
    if j.t > 64 || j.hi == i128::MIN || j.hi2 == i128::MIN || j.lo2 == i128::MIN { return None; }
    let m = pow2_x(j.t);
    proof { lemma_pow2_pos(j.t as nat); }
    let d1 = match j.hi2.checked_sub(j.r) { Some(x) => x, None => return None };
    let d2 = match j.lo2.checked_sub(j.r) { Some(x) => x, None => return None };
    let u1 = match j.hi2.checked_add(m) { Some(x) => x, None => return None };
    let u2 = match j.lo.checked_add(m) { Some(x) => x, None => return None };
    if !(mod0_x(d1, m) && j.hi2 <= j.hi && j.hi < u1 && mod0_x(d2, m) && j.lo <= j.lo2 && j.lo2 < u2) { return None; }
    let th = match copy_ts(&j.ts, false) { Some(v) => v, None => return None };
    let tl = match copy_ts(&j.ts, true) { Some(v) => v, None => return None };
    let tc = match copy_ts(&j.ts, false) { Some(v) => v, None => return None };
    let te = match copy_ts(&j.ts, false) { Some(v) => v, None => return None };
    let gh = LFX { ts: th, c: -j.hi };
    let gl = LFX { ts: tl, c: j.lo };
    let gc = LCX { ts: tc, t: j.t, r: j.r };
    if !(farkas_x(p, &j.fh, &gh) && farkas_x(p, &j.fl, &gl) && cwit_x(p, &j.cw, &gc)) { return None; }
    assert(snap_ok(p@, *j));
    let e = if j.lo2 == j.hi2 { LFX { ts: te, c: -j.lo2 } } else { LFX { ts: Vec::new(), c: 0 } };
    proof { if j.lo2 != j.hi2 { assert(etsv(e.ts@) =~= seq![]); } }
    Some((LFX { ts: gh.ts, c: -j.hi2 }, LFX { ts: gl.ts, c: j.lo2 }, e))
}

/// `jprem` (`None`: a J witness fails, rejected).
pub fn jprem_x(p: PremX, js: &Vec<Snap>) -> (r: Option<PremX>)
    ensures r matches Some(q) ==> q@ == jprem(p@, js@),
{
    let ghost p0 = p@;
    let mut q = p;
    let mut k: usize = 0;
    while k < js.len()
        invariant k <= js@.len(), q@ == jprem(p0, js@.subrange(0, k as int)),
        decreases js.len() - k,
    {
        let (h, l, e) = match snap_x(&q, &js[k]) { Some(x) => x, None => { return None; } };
        let ghost q0 = q@;
        q.pi.push(h);
        q.pi.push(l);
        q.pe.push(e);
        proof {
            let s1 = js@.subrange(0, k + 1);
            assert(s1.drop_last() =~= js@.subrange(0, k as int));
            assert(s1.last() == js@[k as int]);
            assert(q@.pi =~= jadd(q0, js@[k as int]).pi);
            assert(q@.pe =~= jadd(q0, js@[k as int]).pe);
        }
        k += 1;
    }
    proof { assert(js@.subrange(0, js@.len() as int) =~= js@); }
    Some(q)
}

} // verus!

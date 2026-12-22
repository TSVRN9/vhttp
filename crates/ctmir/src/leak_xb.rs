//! **The check of a certificate, by running code**: regions, positions, and what may be read, written and copied through a pointer.
use crate::eval_tab::*;
#[cfg(verus_keep_ghost)]
use crate::leak_cp::*;
use crate::leak_ct::*;
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, layout, offs_of, rigid, tfuel};
#[cfg(verus_keep_ghost)]
use crate::sem_eff::*;
use crate::sem_eff_okx::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use crate::sem_eff_xt::x_tag_at;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::leak_ca::{inr, mv1, mv_ok, atag};
use crate::leak_xa::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::*;

verus! {

// ------------------------------------------------------------------ positions

pub fn x_top(r: &Reg) -> (n: usize)
    requires r.cells@.len() < usize::MAX,
    ensures n as nat == top(*r),
{
    if r.rep { r.cells.len() } else { r.cells.len() + 1 }
}

pub fn x_cat(r: &Reg, x: usize) -> (c: Cell)
    requires r.rep ==> r.cells@.len() > 0,
    ensures c == cat(*r, x as int),
{
    let i = if r.rep { x % r.cells.len() } else { x };
    if i < r.cells.len() { r.cells[i] } else { Cell::S }
}

/// The cells of `n` bytes from `x`.
pub fn x_cut(r: &Reg, x: usize, n: usize) -> (v: Cv)
    requires r.rep ==> r.cells@.len() > 0, x + n <= usize::MAX,
    ensures v@ == cut(*r, x as int, n as nat),
{
    let mut v: Cv = Vec::with_capacity(n);
    for i in 0..n
        invariant r.rep ==> r.cells@.len() > 0, x + n <= usize::MAX, v@.len() == i, forall|j: int| 0 <= j < i ==> v@[j] == cat(*r, x + j),
    {
        v.push(x_cat(r, x + i));
    }
    assert(v@ =~= cut(*r, x as int, n as nat));
    v
}

pub fn x_roomy(r: &Reg, x: usize, n: usize) -> (b: bool) ensures b == roomy(*r, x as int, n as nat) { r.rep || x <= r.cells.len() && n <= r.cells.len() - x }

/// `d` in a region of its own length: what every position fn asks.
pub open spec fn dok(r: Reg, d: Pd) -> bool { d.st > 0 && d.lo < d.hi && d.hi <= top(r) && r.cells@.len() < usize::MAX && (r.rep ==> r.cells@.len() > 0) }

pub fn x_dok(r: &Reg, d: &Pd) -> (b: bool) ensures b == dok(*r, *d) {
    d.st > 0 && d.lo < d.hi && r.cells.len() < usize::MAX && (!r.rep || r.cells.len() > 0) && d.hi <= x_top(r)
}

pub fn x_smear(r: &Reg, d: &Pd, g: usize) -> (e: Pd)
    requires dok(*r, *d),
    ensures e == smear(*r, *d, g as nat),
{
    let t = x_top(r);
    if g == 0 || g > t || r.rep && r.cells.len() % g != 0 { Pd { reg: d.reg, lo: 0, hi: t, st: 1 } }
    else {
        let l = d.lo % g;
        proof { lemma_mod_bound(d.lo as int, g as int); }
        if l >= t - g { assert(l < g <= t); Pd { reg: d.reg, lo: l, hi: l + 1, st: 1 } } else { Pd { reg: d.reg, lo: l, hi: t, st: g } }
    }
}

pub fn x_padd(r: &Reg, d: &Pd, x: usize) -> (e: Pd)
    requires dok(*r, *d),
    ensures e == padd(*r, *d, x as nat),
{
    if x == 0 { *d }
    else if !r.rep { let t = x_top(r); if x <= t - d.hi { Pd { reg: d.reg, lo: d.lo + x, hi: d.hi + x, st: d.st } } else { x_smear(r, d, 1) } }
    else if d.hi == d.lo + 1 {
        let n = r.cells.len();
        let y = ((d.lo as u128 + x as u128) % (n as u128)) as usize;
        proof { lemma_mod_bound(d.lo + x, n as int); assert(y as int == (d.lo + x) % (n as int)); }
        Pd { reg: d.reg, lo: y, hi: y + 1, st: 1 }
    } else if x % d.st == 0 { x_smear(r, d, d.st) } else { x_smear(r, d, 1) }
}

pub fn x_cstep(d: &Pd, z: usize) -> (g: usize)
    requires d.st > 0, d.lo < d.hi,
    ensures g as nat == cstep(*d, z as nat),
{
    if z == 0 { 1 } else if d.hi - 1 == d.lo || d.st % z == 0 { z } else if z % d.st == 0 { d.st } else { 1 }
}

pub fn x_pstep(r: &Reg, d: &Pd, z: usize, n: Option<u64>) -> (e: Option<Pd>)
    requires dok(*r, *d),
    ensures e matches Some(e) ==> e == pstep(*r, *d, z as nat, match n { Some(n) => Some(n as nat), None => None }),
{
    if z == 0 { return Some(*d); }
    let t = x_top(r);
    if let Some(n) = n {
        if n == 1 { return Some(*d); }
        if n > 0 && !r.rep && z <= t {
            if n - 1 > usize::MAX as u64 { return None; }
            let k = (n - 1) as usize;
            let ghost y = (n as nat - 1) * (z as nat);
            assert(k as int == n - 1 && k as int * z as int == y);
            match k.checked_mul(z) {
                Some(w) => { assert(w == y); if w <= t - d.hi { proof { lemma_step_le(*d, z as nat); } return Some(Pd { reg: d.reg, lo: d.lo, hi: d.hi + w, st: x_cstep(d, z) }); } },
                None => { return None; },
            }
        }
    }
    Some(x_smear(r, d, x_cstep(d, z)))
}

proof fn lemma_step_le(d: Pd, z: nat)
    requires d.st > 0, z > 0,
    ensures cstep(d, z) <= z,
{
    if d.st > z { lemma_small_mod(z, d.st as nat); }
}

/// The next position is a step further.
pub proof fn lemma_pin_next(d: Pd, s: int, p: int)
    requires
        d.st > 0,
        (s - d.lo) % (d.st as int) == 0,
        pin(d, p),
        s <= p,
    ensures
        p == s || p >= s + d.st,
        (s + d.st - d.lo) % (d.st as int) == 0,
{
    let t = d.st as int;
    lemma_mod_add_multiples_vanish(s - d.lo, t);
    if p < s + t && p != s {
        lemma_sub_mod_noop(p - d.lo, s - d.lo, t);
        lemma_small_mod((p - s) as nat, t as nat);
        lemma_small_mod(0, t as nat);
        assert((p - d.lo) - (s - d.lo) == p - s);
    }
}

// ------------------------------------------------------------------ regions

pub fn x_pd_ok(c: &Cert, d: &Pd) -> (b: bool)
    requires forall|k: int| 0 <= k < c.regs@.len() ==> (#[trigger] c.regs@[k]).cells@.len() < usize::MAX,
    ensures b == pd_ok(*c, *d),
{
    d.reg < c.regs.len() && d.st > 0 && d.lo < d.hi && d.hi <= x_top(&c.regs[d.reg])
}

fn x_reg_ok(c: &Cert, r: &Reg) -> (b: bool)
    requires forall|k: int| 0 <= k < c.regs@.len() ==> (#[trigger] c.regs@[k]).cells@.len() < usize::MAX,
    ensures b ==> reg_ok(*c, *r),
{
    if r.rep && r.cells.len() == 0 || r.cells.len() == usize::MAX || !x_wf(&r.cells) { return false; }
    for i in 0..r.cells.len()
        invariant
            forall|k: int| 0 <= k < c.regs@.len() ==> (#[trigger] c.regs@[k]).cells@.len() < usize::MAX,
            forall|j: int| 0 <= j < i ==> ((#[trigger] r.cells@[j]) matches Cell::P(d, _) ==> d.reg != 0 && pd_ok(*c, d)),
    {
        if let Cell::P(d, _) = &r.cells[i] { if d.reg == 0 || !x_pd_ok(c, d) { return false; } }
    }
    true
}

pub fn x_regs_ok(c: &Cert) -> (b: bool) ensures b ==> regs_ok(*c) {
    if c.regs.len() == 0 || !c.regs[0].rep || c.regs[0].cells.len() != 1 || !matches!(c.regs[0].cells[0], Cell::W) { return false; }
    for i in 0..c.regs.len()
        invariant forall|k: int| 0 <= k < i ==> (#[trigger] c.regs@[k]).cells@.len() < usize::MAX,
    {
        if c.regs[i].cells.len() == usize::MAX { return false; }
    }
    for i in 0..c.regs.len()
        invariant
            forall|k: int| 0 <= k < c.regs@.len() ==> (#[trigger] c.regs@[k]).cells@.len() < usize::MAX,
            forall|k: int| 0 <= k < i ==> #[trigger] reg_ok(*c, c.regs@[k]),
    {
        if !x_reg_ok(c, &c.regs[i]) { return false; }
    }
    assert(c.regs@[0].cells@ =~= seq![Cell::W]);
    true
}

/// The region `d` is in, and that it is in it.
pub fn x_in<'a>(c: &'a Cert, d: &Pd) -> (r: Option<&'a Reg>)
    ensures r matches Some(r) ==> d.reg < c.regs@.len() && *r == reg_of(*c, d.reg as nat) && dok(*r, *d),
{
    if d.reg < c.regs.len() && x_dok(&c.regs[d.reg], d) { Some(&c.regs[d.reg]) } else { None }
}

// ------------------------------------------------------------------ where cells may go

pub fn x_ple(a: &Pd, d: &Pd) -> (b: bool)
    ensures b ==> ple(*a, *d),
{
    a.st > 0 && d.st > 0 && a.reg == d.reg && d.lo <= a.lo && a.hi <= d.hi && (a.lo - d.lo) % d.st == 0 && (a.lo < usize::MAX && a.hi == a.lo + 1 || a.st % d.st == 0)
}

pub fn x_cto1(a: &Cell, b: &Cell) -> (r: bool) ensures r ==> cto1(*a, *b) {
    x_isn(a) && !matches!(b, Cell::K(_)) || matches!(b, Cell::S) || x_ceq(a, b) || match (a, b) { (Cell::P(d, j), Cell::P(e, k)) => *j == *k && x_ple(d, e), _ => false }
}

pub fn x_cto(v: &Cv, k: &Cv) -> (r: bool) ensures r ==> cto(v@, k@) {
    if v.len() != k.len() { return false; }
    for i in 0..v.len()
        invariant v@.len() == k@.len(), forall|j: int| 0 <= j < i ==> cto1(#[trigger] v@[j], k@[j]) && (isn(v@[j]) || whole(k@, j)),
    {
        if !x_cto1(&v[i], &k[i]) || !(x_isn(&v[i]) || x_whole(k, i)) { return false; }
    }
    true
}

pub fn x_anyp(c: &Cert, a: &Cell) -> (r: bool)
    ensures r ==> anyp(*c, *a),
{
    match a { Cell::P(d, _) => d.lo == 0 && d.st == 1 && d.hi > 0 && d.reg < c.regs.len() && c.regs[d.reg].cells.len() < usize::MAX && d.hi == x_top(&c.regs[d.reg]), _ => false }
}

// ------------------------------------------------------------------ reads and writes

/// **The cells of a `t` read through `d`.**
pub fn x_rd(cx: &Cx, c: &Cert, d: &Pd, t: Ty) -> (r: Option<Cv>)
    requires cx_ok(*cx),
    ensures r matches Some(v) ==> rd(*c, *cx.m, *d, t) == Some(v@) && (szal(*cx.m, t) matches Some((n, _)) && n == v@.len()),
{
    let (n, _) = x_szal(cx, t)?;
    let r = x_in(c, d)?;
    if n > usize::MAX - d.hi { return None; }
    let l = x_cut(r, d.lo, n);
    let v = x_tc(cx, t, &l, cx.tf)?;
    let mut s = d.lo;
    proof { lemma_small_mod(0, d.st as nat); }
    while d.hi - s > d.st
        invariant
            cx_ok(*cx), dok(*r, *d), n + d.hi <= usize::MAX, d.lo <= s < d.hi, (s - d.lo) % (d.st as int) == 0,
            l@ == cut(*r, d.lo as int, n as nat), tc(*cx.m, t, l@, tfuel(*cx.m)) == Some(v@),
            forall|p: int| #[trigger] pin(*d, p) && p <= s && roomy(*r, p, n as nat) ==> tc(*cx.m, t, cut(*r, p, n as nat), tfuel(*cx.m)) == Some(v@),
        decreases d.hi - s,
    {
        let ghost s0 = s;
        s = s + d.st;
        proof { lemma_pin_step(*d, s0 as int); }
        if x_roomy(r, s, n) {
            let k = x_cut(r, s, n);
            if !x_cseq(&k, &l) { let u = x_tc(cx, t, &k, cx.tf)?; if !x_cseq(&u, &v) { return None; } }
        }
        assert forall|p: int| #[trigger] pin(*d, p) && p <= s && roomy(*r, p, n as nat) implies tc(*cx.m, t, cut(*r, p, n as nat), tfuel(*cx.m)) == Some(v@) by { if p > s0 { lemma_pin_next(*d, s0 as int, p); } }
    }
    assert forall|p: int| #[trigger] pin(*d, p) && roomy(*r, p, n as nat) implies tc(*cx.m, t, cut(*r, p, n as nat), tfuel(*cx.m)) == Some(v@) by { if p > s { lemma_pin_next(*d, s as int, p); } }
    Some(v)
}

pub proof fn lemma_pin_step(d: Pd, s: int)
    requires
        d.st > 0,
        (s - d.lo) % (d.st as int) == 0,
    ensures
        (s + d.st - d.lo) % (d.st as int) == 0,
{
    lemma_mod_add_multiples_vanish(s - d.lo, d.st as int);
    assert(d.st + (s - d.lo) == s + d.st - d.lo);
}

/// **`v` may be written through `d`.**
pub fn x_wr(c: &Cert, d: &Pd, v: &Cv) -> (b: bool)
    ensures b ==> wr(*c, *d, v@),
{
    let r = match x_in(c, d) { Some(r) => r, None => { return false; } };
    let n = v.len();
    if n > usize::MAX - d.hi { return false; }
    let mut s = d.lo;
    proof { lemma_small_mod(0, d.st as nat); }
    loop
        invariant
            dok(*r, *d), n + d.hi <= usize::MAX, n == v@.len(), d.lo <= s < d.hi, (s - d.lo) % (d.st as int) == 0,
            *r == reg_of(*c, d.reg as nat),
            forall|p: int| #[trigger] pin(*d, p) && p < s && roomy(*r, p, n as nat) ==> cto(v@, cut(*r, p, n as nat)),
        decreases d.hi - s,
    {
        if x_roomy(r, s, n) && !x_cto(v, &x_cut(r, s, n)) { return false; }
        if d.hi - s <= d.st {
            assert forall|p: int| #[trigger] pin(*d, p) && roomy(*r, p, n as nat) implies cto(v@, cut(*r, p, n as nat)) by { if p >= s { lemma_pin_next(*d, s as int, p); } }
            return true;
        }
        let ghost s0 = s as int;
        proof { lemma_pin_step(*d, s0); }
        s = s + d.st;
        assert forall|p: int| #[trigger] pin(*d, p) && p < s && roomy(*r, p, n as nat) implies cto(v@, cut(*r, p, n as nat)) by { if p >= s0 { lemma_pin_next(*d, s0, p); } }
    }
}

/// The variant of what is at `d` is public.
pub fn x_atag(cx: &Cx, c: &Cert, d: &Pd, t: Ty) -> (b: bool)
    requires cx_ok(*cx),
    ensures b ==> atag(*c, *cx.m, *d, t),
{
    let n = match x_szal(cx, t) { Some((n, _)) => n, None => { return true; } };
    let r = match x_in(c, d) { Some(r) => r, None => { return false; } };
    if n > usize::MAX - d.hi { return false; }
    let mut s = d.lo;
    proof { lemma_small_mod(0, d.st as nat); }
    loop
        invariant
            cx_ok(*cx), dok(*r, *d), n + d.hi <= usize::MAX, szal(*cx.m, t) matches Some((k, _)) && k == n, d.lo <= s < d.hi, (s - d.lo) % (d.st as int) == 0,
            *r == reg_of(*c, d.reg as nat),
            forall|p: int| #[trigger] pin(*d, p) && p < s && roomy(*r, p, n as nat) ==> tag_nos(*cx.m, t, cut(*r, p, n as nat)),
        decreases d.hi - s,
    {
        if x_roomy(r, s, n) && !x_tag_nos(cx, t, &x_cut(r, s, n)) { return false; }
        if d.hi - s <= d.st {
            assert forall|p: int| #[trigger] pin(*d, p) && roomy(*r, p, n as nat) implies tag_nos(*cx.m, t, cut(*r, p, n as nat)) by { if p >= s { lemma_pin_next(*d, s as int, p); } }
            return true;
        }
        let ghost s0 = s as int;
        proof { lemma_pin_step(*d, s0); }
        s = s + d.st;
        assert forall|p: int| #[trigger] pin(*d, p) && p < s && roomy(*r, p, n as nat) implies tag_nos(*cx.m, t, cut(*r, p, n as nat)) by { if p >= s0 { lemma_pin_next(*d, s0, p); } }
    }
}

// ------------------------------------------------------------------ raw copies

/// A cell of any kind may go from one region to the other, wherever the copy starts and ends.
pub open spec fn free1(c: Cert, a: Cell, b: Cell) -> bool { b is S || cto1(a, b) && (isn(a) || a is W || anyp(c, b)) }

fn x_free1(c: &Cert, a: &Cell, b: &Cell) -> (r: bool) ensures r ==> free1(*c, *a, *b) {
    matches!(b, Cell::S) || x_cto1(a, b) && (x_isn(a) || matches!(a, Cell::W) || x_anyp(c, b))
}

pub open spec fn among(v: Cs, c: Cell) -> bool { exists|j: int| 0 <= j < v.len() && #[trigger] v[j] == c }

/// The cells of `r`, each once.
fn x_kinds(l: &Cv) -> (v: Cv)
    ensures forall|i: int| 0 <= i < l@.len() ==> among(v@, #[trigger] l@[i]),
{
    let mut v: Cv = Vec::new();
    for i in 0..l.len()
        invariant forall|k: int| 0 <= k < i ==> among(v@, #[trigger] l@[k]),
    {
        let mut seen = false;
        let mut j: usize = 0;
        while j < v.len() && !seen
            invariant i < l@.len(), j <= v@.len(), seen ==> among(v@, l@[i as int]),
            decreases v@.len() - j,
        {
            if x_ceq(&v[j], &l[i]) { seen = true; }
            j += 1;
        }
        if !seen {
            let ghost v0 = v@;
            v.push(l[i]);
            assert(v@[v0.len() as int] == l@[i as int]);
            assert forall|k: int| 0 <= k < i implies among(v@, #[trigger] l@[k]) by { let j = choose|j: int| 0 <= j < v0.len() && #[trigger] v0[j] == l@[k]; assert(v@[j] == l@[k]); }
        }
        assert(among(v@, l@[i as int]));
    }
    v
}

fn x_free(c: &Cert, a: &Reg, b: &Reg) -> (r: bool)
    ensures r ==> forall|i: int, j: int| 0 <= i < a.cells@.len() && 0 <= j < b.cells@.len() ==> free1(*c, #[trigger] a.cells@[i], #[trigger] b.cells@[j]),
{
    let (u, v) = (x_kinds(&a.cells), x_kinds(&b.cells));
    for i in 0..u.len()
        invariant forall|k: int, j: int| 0 <= k < i && 0 <= j < v@.len() ==> free1(*c, #[trigger] u@[k], #[trigger] v@[j]),
    {
        for j in 0..v.len()
            invariant
                i < u@.len(),
                forall|k: int, j: int| 0 <= k < i && 0 <= j < v@.len() ==> free1(*c, #[trigger] u@[k], #[trigger] v@[j]),
                forall|h: int| 0 <= h < j ==> free1(*c, u@[i as int], #[trigger] v@[h]),
        {
            if !x_free1(c, &u[i], &v[j]) { return false; }
        }
    }
    assert forall|i: int, j: int| 0 <= i < a.cells@.len() && 0 <= j < b.cells@.len() implies free1(*c, #[trigger] a.cells@[i], #[trigger] b.cells@[j]) by {
        assert(among(u@, a.cells@[i]) && among(v@, b.cells@[j]));
        let k = choose|k: int| 0 <= k < u@.len() && #[trigger] u@[k] == a.cells@[i];
        let h = choose|h: int| 0 <= h < v@.len() && #[trigger] v@[h] == b.cells@[j];
        assert(free1(*c, u@[k], v@[h]));
    }
    true
}

proof fn lemma_free_mv(c: Cert, d1: Pd, d2: Pd, z: nat, lim: Option<nat>)
    requires
        dok(reg_of(c, d1.reg as nat), d1),
        dok(reg_of(c, d2.reg as nat), d2),
        forall|i: int, j: int| 0 <= i < reg_of(c, d1.reg as nat).cells@.len() && 0 <= j < reg_of(c, d2.reg as nat).cells@.len() ==> free1(c, #[trigger] reg_of(c, d1.reg as nat).cells@[i], #[trigger] reg_of(c, d2.reg as nat).cells@[j]),
    ensures
        mv_ok(c, d1, d2, z, lim),
{
    let (r1, r2) = (reg_of(c, d1.reg as nat), reg_of(c, d2.reg as nat));
    if z > 0 {
        assert forall|s: int, q: int, i: int| pin(d1, s) && pin(d2, q) && 0 <= i && inr(r1, s + i) && inr(r2, q + i) && (lim matches Some(n) ==> i < n) implies #[trigger] mv1(c, r1, r2, s, q, i, z) by {
            if r1.rep { lemma_mod_bound(s + i, r1.cells@.len() as int); }
            if r2.rep { lemma_mod_bound(q + i, r2.cells@.len() as int); }
            assert(free1(c, r1.cells@[pos(r1, s + i)], r2.cells@[pos(r2, q + i)]));
        }
    }
}

/// A length after which both regions and the values start again.
fn x_period(a: usize, b: usize, z: usize) -> (r: Option<usize>)
    requires a > 0, b > 0, z > 0,
    ensures r matches Some(n) ==> n > 0 && n as int % a as int == 0 && n as int % b as int == 0 && n as int % z as int == 0,
{
    let mut n = a;
    proof { lemma_mod_self_0(a as int); }
    while n % b != 0 || n % z != 0
        invariant a > 0, b > 0, z > 0, n > 0, n as int % a as int == 0,
        decreases usize::MAX - n,
    {
        // longer than any region that is worth a copy in one go
        if n > 0x10_0000 || a > 0x10_0000 { return None; }
        proof { lemma_mod_add_multiples_vanish(n as int, a as int); }
        n = n + a;
    }
    Some(n)
}

/// Byte `i` of the copy from `s` to `q`.
fn x_mv1(c: &Cert, r1: &Reg, r2: &Reg, s: usize, q: usize, i: usize, z: usize) -> (b: bool)
    requires z > 0, r1.rep ==> r1.cells@.len() > 0, r2.rep ==> r2.cells@.len() > 0, s + i <= usize::MAX, q + i <= usize::MAX,
    ensures b ==> mv1(*c, *r1, *r2, s as int, q as int, i as int, z as nat),
{
    let (a, b) = (x_cat(r1, s + i), x_cat(r2, q + i));
    x_cto1(&a, &b) && match &a { Cell::P(_, k) => matches!(b, Cell::S) || x_anyp(c, &b) || { let j = i % z; let k = *k as usize; k <= j && z >= 8 && j - k <= z - 8 }, _ => true }
}

proof fn lemma_period(c: Cert, r1: Reg, r2: Reg, s: int, q: int, i: int, z: nat, n: int)
    requires
        z > 0, n > 0, i >= 0,
        r1.rep && r2.rep && r1.cells@.len() > 0 && r2.cells@.len() > 0,
        n % r1.cells@.len() as int == 0,
        n % r2.cells@.len() as int == 0,
        n % z as int == 0,
        mv1(c, r1, r2, s, q, i % n, z),
    ensures
        mv1(c, r1, r2, s, q, i, z),
{
    let h = i % n;
    lemma_fundamental_div_mod(i, n);
    let k = i / n;
    assert forall|x: int, a: int| a > 0 && n % a == 0 implies #[trigger] ((x + i) % a) == (x + h) % a by {
        lemma_fundamental_div_mod(n, a);
        let t = n / a;
        assert(x + i == a * (t * k) + (x + h)) by (nonlinear_arith) requires i == n * k + h, n == a * t;
        lemma_mod_multiples_vanish(t * k, x + h, a);
    }
    assert((s + i) % (r1.cells@.len() as int) == (s + h) % (r1.cells@.len() as int));
    assert((q + i) % (r2.cells@.len() as int) == (q + h) % (r2.cells@.len() as int));
    assert((0 + i) % (z as int) == (0 + h) % (z as int));
}

/// How many bytes of the copy from `s` to `q` there are to look at: all, or until all starts again.
fn x_span(r1: &Reg, r2: &Reg, s: usize, q: usize, z: usize, lim: Option<usize>) -> (r: Option<usize>)
    requires z > 0, r1.rep ==> r1.cells@.len() > 0, r2.rep ==> r2.cells@.len() > 0,
    ensures r matches Some(n) ==> {
        ||| forall|i: int| 0 <= i && #[trigger] inr(*r1, s + i) && inr(*r2, q + i) && (lim matches Some(k) ==> i < k) ==> i < n
        ||| r1.rep && r2.rep && n > 0 && n as int % r1.cells@.len() as int == 0 && n as int % r2.cells@.len() as int == 0 && n as int % z as int == 0
    },
{
    let mut n: Option<usize> = lim;
    if !r1.rep { let k = if s <= r1.cells.len() { r1.cells.len() - s } else { 0 }; n = match n { Some(h) => Some(if h < k { h } else { k }), None => Some(k) }; }
    if !r2.rep { let k = if q <= r2.cells.len() { r2.cells.len() - q } else { 0 }; n = match n { Some(h) => Some(if h < k { h } else { k }), None => Some(k) }; }
    match n { Some(n) => Some(n), None => x_period(r1.cells.len(), r2.cells.len(), z) }
}

/// The copies from one place to another.
fn x_mv2(c: &Cert, r1: &Reg, r2: &Reg, s: usize, q: usize, z: usize, lim: Option<usize>) -> (b: bool)
    requires z > 0, r1.rep ==> r1.cells@.len() > 0, r2.rep ==> r2.cells@.len() > 0,
    ensures b ==> forall|i: int| 0 <= i && inr(*r1, s + i) && inr(*r2, q + i) && (lim matches Some(k) ==> i < k) ==> #[trigger] mv1(*c, *r1, *r2, s as int, q as int, i, z as nat),
{
    let n = match x_span(r1, r2, s, q, z, lim) { Some(n) => n, None => { return false; } };
    if n > usize::MAX - s || n > usize::MAX - q { return false; }
    for i in 0..n
        invariant
            z > 0, r1.rep ==> r1.cells@.len() > 0, r2.rep ==> r2.cells@.len() > 0, s + n <= usize::MAX, q + n <= usize::MAX,
            forall|j: int| 0 <= j < i ==> #[trigger] mv1(*c, *r1, *r2, s as int, q as int, j, z as nat),
    {
        if !x_mv1(c, r1, r2, s, q, i, z) { return false; }
    }
    assert forall|i: int| 0 <= i && inr(*r1, s + i) && inr(*r2, q + i) && (lim matches Some(k) ==> i < k) implies #[trigger] mv1(*c, *r1, *r2, s as int, q as int, i, z as nat) by {
        if i >= n { lemma_mod_bound(i, n as int); lemma_period(*c, *r1, *r2, s as int, q as int, i, z as nat, n as int); }
    }
    true
}

pub open spec fn mvs(c: Cert, d1: Pd, d2: Pd, z: nat, lim: Option<usize>, s: int, q: int) -> bool {
    let (r1, r2) = (reg_of(c, d1.reg as nat), reg_of(c, d2.reg as nat));
    forall|i: int| 0 <= i && inr(r1, s + i) && inr(r2, q + i) && (lim matches Some(k) ==> i < k) ==> #[trigger] mv1(c, r1, r2, s, q, i, z)
}

/// The copies from `s` to everywhere.
fn x_mv3(c: &Cert, d1: &Pd, d2: &Pd, s: usize, z: usize, lim: Option<usize>) -> (b: bool)
    requires
        z > 0, dok(reg_of(*c, d1.reg as nat), *d1), dok(reg_of(*c, d2.reg as nat), *d2), d1.reg < c.regs@.len(), d2.reg < c.regs@.len(),
    ensures b ==> forall|q: int| pin(*d2, q) ==> #[trigger] mvs(*c, *d1, *d2, z as nat, lim, s as int, q),
{
    let mut q = d2.lo;
    proof { lemma_small_mod(0, d2.st as nat); }
    loop
        invariant
            z > 0, dok(reg_of(*c, d1.reg as nat), *d1), dok(reg_of(*c, d2.reg as nat), *d2), d1.reg < c.regs@.len(), d2.reg < c.regs@.len(),
            d2.lo <= q < d2.hi, (q - d2.lo) % (d2.st as int) == 0,
            forall|p: int| pin(*d2, p) && p < q ==> #[trigger] mvs(*c, *d1, *d2, z as nat, lim, s as int, p),
        decreases d2.hi - q,
    {
        if !x_mv2(c, &c.regs[d1.reg], &c.regs[d2.reg], s, q, z, lim) { return false; }
        assert(mvs(*c, *d1, *d2, z as nat, lim, s as int, q as int));
        if d2.hi - q <= d2.st {
            assert forall|p: int| pin(*d2, p) implies #[trigger] mvs(*c, *d1, *d2, z as nat, lim, s as int, p) by { if p >= q { lemma_pin_next(*d2, q as int, p); } }
            return true;
        }
        let ghost q0 = q as int;
        proof { lemma_pin_step(*d2, q0); }
        q = q + d2.st;
        assert forall|p: int| pin(*d2, p) && p < q implies #[trigger] mvs(*c, *d1, *d2, z as nat, lim, s as int, p) by { if p >= q0 { lemma_pin_next(*d2, q0, p); } }
    }
}

/// **A raw copy.**
pub fn x_mv(c: &Cert, d1: &Pd, d2: &Pd, z: usize, lim: Option<usize>) -> (b: bool)
    ensures b ==> mv_ok(*c, *d1, *d2, z as nat, match lim { Some(k) => Some(k as nat), None => None }),
{
    if z == 0 { return true; }
    let (r1, r2) = match (x_in(c, d1), x_in(c, d2)) { (Some(a), Some(b)) => (a, b), _ => { return false; } };
    let ghost l = match lim { Some(k) => Some(k as nat), None => None::<nat> };
    if x_free(c, r1, r2) { proof { lemma_free_mv(*c, *d1, *d2, z as nat, l); } return true; }
    let mut s = d1.lo;
    proof { lemma_small_mod(0, d1.st as nat); }
    loop
        invariant
            z > 0, dok(reg_of(*c, d1.reg as nat), *d1), dok(reg_of(*c, d2.reg as nat), *d2), d1.reg < c.regs@.len(), d2.reg < c.regs@.len(),
            d1.lo <= s < d1.hi, (s - d1.lo) % (d1.st as int) == 0, l == (match lim { Some(k) => Some(k as nat), None => None::<nat> }),
            forall|p: int, q: int| pin(*d1, p) && p < s && pin(*d2, q) ==> #[trigger] mvs(*c, *d1, *d2, z as nat, lim, p, q),
        decreases d1.hi - s,
    {
        if !x_mv3(c, d1, d2, s, z, lim) { return false; }
        if d1.hi - s <= d1.st {
            assert forall|p: int, q: int| pin(*d1, p) && pin(*d2, q) implies #[trigger] mvs(*c, *d1, *d2, z as nat, lim, p, q) by { if p >= s { lemma_pin_next(*d1, s as int, p); } }
            assert(mv_ok(*c, *d1, *d2, z as nat, l)) by {
                let (r1, r2) = (reg_of(*c, d1.reg as nat), reg_of(*c, d2.reg as nat));
                assert forall|s: int, q: int, i: int| pin(*d1, s) && pin(*d2, q) && 0 <= i && inr(r1, s + i) && inr(r2, q + i) && (l matches Some(n) ==> i < n) implies #[trigger] mv1(*c, r1, r2, s, q, i, z as nat) by { assert(mvs(*c, *d1, *d2, z as nat, lim, s, q)); }
            }
            return true;
        }
        let ghost s0 = s as int;
        proof { lemma_pin_step(*d1, s0); }
        s = s + d1.st;
        assert forall|p: int, q: int| pin(*d1, p) && p < s && pin(*d2, q) implies #[trigger] mvs(*c, *d1, *d2, z as nat, lim, p, q) by { if p >= s0 { lemma_pin_next(*d1, s0, p); } }
    }
}

} // verus!

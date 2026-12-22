//! CT-ASM GDOM inference (docs/design/ct-asm.md §16.7 cutover), untrusted like `infer`: the worklist fixpoint of
//! `infer` with a `GRel` per entry, then the certificate's gdom part.
//! - **Transfer.** An edge's facts are its premises (`gdom_prem_x::gprem_x`, what `check_cert` uses) with the `Pre`
//!   variables eliminated (`infer_gfm::project`), each normalised by its gcd (Chvátal-Gomory); a fact the successor's
//!   own windows give is dropped. j2 (§16.4) adds `±d + 2^t <= 0` on a `!=` edge; a contradictory edge is dead.
//! - **Join.** An entry keeps each fact one side holds that the other side entails (with its windows), over variables
//!   that keep their meaning (`tgt_ok`); after `GW` joins only the entry's side (a widening: facts only shrink).
//! - **Span facts.** An entry whose instruction accesses memory its windows cannot bound gets the `span_rel` fact
//!   (`rep_rel`'s for `rep`) when its facts entail it, as a fact and as its one NUM fact (`gdom_cert::rel_in`).
//! - **Certificate.** Each edge's witnesses come from the rows' provenance (`infer_gfm::wit`), checked with the
//!   checker's own `farkas_x`/`cwit_x`/`dead_x`; a fact some edge cannot witness is dropped and the pass repeats.
use crate::elf::Image;
use crate::gdom::*;
use crate::gdom_cert::{cpost_x, ctgt_ok_x, lpost_x, tgt_ok_x, wnar_x};
use crate::gdom_check_x::{cwit_x, dead_x, farkas_x, j2_prem_x, jprem_x};
use crate::gdom_edge_x::{ne_lin_x, p_bound_x};
use crate::gdom_prem_x::gprem_x;
use crate::infer_call::*;
use crate::infer_gfm::*;
use crate::infer_norm::norm_x;
use crate::isa::*;
use crate::judge_x::insn_at_x;
use crate::post_x::{post_x, ranges_ok_x};
use crate::post_xm::acc_x;
use crate::rel::{Fact, NumRel, Term, Var};
use crate::rel_x::eq_var;
use crate::seed::Seed;
use crate::span_rel_x::span_fact_x;
use crate::taint::*;
use crate::taint_ops::{clone_state, gi, join_x, le_base_x};
use ctmir::pipeline::cat;
use vstd::prelude::*;

verus! {

/// Rows one elimination may leave; rows of one witness search; facts per entry; joins before the widening.
pub const CAP: usize = 600;
pub const WCAP: usize = 96;
/// Facts kept per entry (INF-5: 64, was 256; with NUMB2's unpivoted points entries filled 256 and gjoin's searches
/// spent open_ct_into's fuel; `facts_of` keeps the best-ranked ones).
pub const FCAP: usize = 64;
/// Joins of an entry before a join drops the facts whose constant it would loosen: `r <= L + c` with `r` a loop's counter
/// loosened once per iteration up to the sixth, and each time every callee below was walked again
/// (docs/rca/2026-12-22-ctasm-creeping-bounds.md).
pub const GW: u64 = 2;
/// Joins before a zone fact (`zone_join`) that the other side has only weaker is dropped instead of weakened.
pub const CFUEL: u64 = 8000;
const JFUEL: u64 = 10_000;

const ZW: u64 = 32;
/// Rounds `emit` may take: a dropped fact reaches the entries that lean on it one backward jump a round.
pub const EROUNDS: u64 = 256;
/// Row operations per root (`infer_gfm`'s fuel): the gdom attempt's cost bound. 300M (INF-3): above the 217M the p256
/// roots and open_ct_into took to their INF-2 sites; p256_ecdh spends it in about 45 s at 1.2 GB.
pub const GFUEL: u64 = 3_000_000_000;

// ---- small helpers ----

fn clone_vt(ts: &Vec<(Var, i128)>) -> Vec<(Var, i128)> { crate::taint_ops::clone_vec(ts) }

pub fn clone_gf(f: &GF) -> GF { GF { ts: clone_vt(&f.ts), c: f.c } }

pub fn clone_gc(f: &GC) -> GC { GC { ts: clone_vt(&f.ts), t: f.t, r: f.r } }

pub fn clone_grel(g: &GRel) -> GRel {
    let mut fs: Vec<GF> = Vec::new();
    let mut k = 0;
    while k < g.fs.len()
        invariant k <= g.fs.len(),
        decreases g.fs.len() - k,
    {
        fs.push(clone_gf(&g.fs[k]));
        k += 1;
    }
    let mut cs: Vec<GC> = Vec::new();
    let mut k = 0;
    while k < g.cs.len()
        invariant k <= g.cs.len(),
        decreases g.cs.len() - k,
    {
        cs.push(clone_gc(&g.cs[k]));
        k += 1;
    }
    GRel { fs, cs }
}

fn none() -> NumRel { NumRel { facts: Vec::new(), cong: Vec::new() } }

fn gnone() -> GRel { GRel { fs: Vec::new(), cs: Vec::new() } }

/// `ts` over `Post`, zero terms dropped and a variable named twice summed (`add %r9,%r9`'s no-wrap fact `r9 + r9 <= ..`:
/// a row matches a target by one term a variable, so emission found no witness and cut the fact).
fn post_of(ts: &Vec<(Var, i128)>) -> Vec<(EV, i128)> {
    let mut out: Vec<(EV, i128)> = Vec::with_capacity(ts.len());
    let mut k = 0;
    while k < ts.len()
        invariant k <= ts.len(),
        decreases ts.len() - k,
    {
        if ts[k].1 != 0 { out.push((EV::Post(ts[k].0), ts[k].1)); }
        k += 1;
    }
    match ev_comb(&out, 1, &Vec::new(), 0) { Some(x) => x, None => out }
}

/// A term of `ts` is over the `Post` variable `v`.
fn has_var(ts: &Vec<(Var, i128)>, v: EV) -> bool {
    let x = match v { EV::Post(x) => x, _ => return false };
    let mut k = 0;
    while k < ts.len()
        invariant k <= ts.len(),
        decreases ts.len() - k,
    {
        if crate::rel_x::eq_var(ts[k].0, x) { return true; }
        k += 1;
    }
    false
}

/// `ts` without its `Post` wrapper, divided by `g` (None if a term is `Pre`).
fn var_of(ts: &Vec<(EV, i128)>, g: i128) -> Option<Vec<(Var, i128)>>
    requires g > 0,
{
    let mut out: Vec<(Var, i128)> = Vec::with_capacity(ts.len());
    let mut k = 0;
    while k < ts.len()
        invariant k <= ts.len(), g > 0,
        decreases ts.len() - k,
    {
        match ts[k].0 { EV::Post(v) => out.push((v, ts[k].1 / g)), EV::Pre(_) => return None }
        k += 1;
    }
    Some(out)
}

/// Facts as rows (no provenance).
fn rows_of(g: &GRel) -> Vec<Row> {
    let mut out: Vec<Row> = Vec::new();
    let mut k = 0;
    while k < g.fs.len()
        invariant k <= g.fs.len(),
        decreases g.fs.len() - k,
    {
        let ts = post_of(&g.fs[k].ts);
        if ts.len() > 0 && smc(g.fs[k].c) { out.push(Row { ts, c: g.fs[k].c, li: Vec::new(), le: Vec::new() }); }
        k += 1;
    }
    out
}

/// A state's windows as rows over `Post` (`p_bound` of the state with itself).
fn wins(a: &AbsState) -> Vec<Row> {
    let mut out: Vec<Row> = Vec::new();
    let p = match p_bound_x(a, a) { Some(p) => p, None => return out };
    let mut k = 0;
    while k < p.pi.len()
        invariant k <= p.pi.len(),
        decreases p.pi.len() - k,
    {
        if !has_pre(&p.pi[k].ts) && smc(p.pi[k].c) {
            match ev_comb(&p.pi[k].ts, 1, &p.pi[k].ts, 0) {
                Some(ts) => { if ts.len() > 0 { out.push(Row { ts, c: p.pi[k].c, li: Vec::new(), le: Vec::new() }); } },
                None => {},
            }
        }
        k += 1;
    }
    // its equalities too, both ways (NUMB4: a length pointer's `G = L`, which memcpy's source span reads)
    let mut k = 0;
    while k < p.pe.len()
        invariant k <= p.pe.len(),
        decreases p.pe.len() - k,
    {
        let e = &p.pe[k];
        if !has_pre(&e.ts) && smc(e.c) && e.c > i128::MIN {
            match (ev_comb(&e.ts, 1, &e.ts, 0), ev_comb(&e.ts, -1, &e.ts, 0)) {
                (Some(ts), Some(nts)) => {
                    if ts.len() > 0 {
                        out.push(Row { ts, c: e.c, li: Vec::new(), le: Vec::new() });
                        out.push(Row { ts: nts, c: -e.c, li: Vec::new(), le: Vec::new() });
                    }
                },
                _ => {},
            }
        }
        k += 1;
    }
    out
}

/// `ws` give `ts + c <= 0` by one row (a fact the windows hold anyway).
fn dominated(ws: &Vec<Row>, ts: &Vec<(EV, i128)>, c: i128) -> bool {
    let mut k = 0;
    while k < ws.len()
        invariant k <= ws.len(),
        decreases ws.len() - k,
    {
        let mu = scale_of(&ws[k].ts, ts);
        if mu >= 1 {
            match mu.checked_mul(c) { Some(p) => { if ws[k].c >= p { return true; } }, None => {} }
        }
        k += 1;
    }
    false
}

/// NUMB5: a row of three or more variables the windows' box alone gives: each term at its window's far end
/// (`bw`'s one-variable rows) sums to at most 0. Such rows are redundant beside the windows; FM leaves many after a
/// call (key_cert_fill_into after memcpy: 250, e.g. `9·r14 - 6·rax - 103·rbx + 3·r9 <= 3·2^47`), and they filled
/// FCAP ahead of the bounds and links the loop after it needs.
/// `pts`: also when a term's window is a point (else such a row stays: a join that widens the point needs it).
/// `least`: the fewest terms of a row this drops.
fn boxed(ws: &Vec<Row>, ts: &Vec<(EV, i128)>, c: i128, pts: bool, least: usize) -> bool {
    if ts.len() < least { return false; }
    let mut sum: i128 = c;
    let mut k = 0;
    while k < ts.len()
        invariant k <= ts.len(),
        decreases ts.len() - k,
    {
        let (v, a) = ts[k];
        let b = match end_of(ws, v, a > 0) { Some(x) => x, None => return false };
        if !pts && end_of(ws, v, a <= 0) == Some(b) { return false; }
        let p = match a.checked_mul(b) { Some(p) => p, None => return false };
        sum = match sum.checked_add(p) { Some(s) => s, None => return false };
        k += 1;
    }
    sum <= 0
}

/// `v`'s least upper (`up`) or greatest lower bound among `ws`'s rows `±v + c <= 0`.
fn end_of(ws: &Vec<Row>, v: EV, up: bool) -> Option<i128> {
    let mut best: Option<i128> = None;
    let mut k = 0;
    while k < ws.len()
        invariant k <= ws.len(),
        decreases ws.len() - k,
    {
        let r = &ws[k];
        if r.ts.len() == 1 && r.ts[0].0 == v && r.c > i128::MIN {
            let a = r.ts[0].1;
            if up && a == 1 {
                let h = -r.c;
                best = match best { Some(x) => Some(if h < x { h } else { x }), None => Some(h) };
            } else if !up && a == -1 {
                let l = r.c;
                best = match best { Some(x) => Some(if l > x { l } else { x }), None => Some(l) };
            }
        }
        k += 1;
    }
    best
}

/// `rows` entail `f` (Fourier-Motzkin; false when the search gives up).
fn ent(rows: &Vec<Row>, f: &GF, fuel: &mut u64) -> bool {
    let ts = post_of(&f.ts);
    if ts.len() == 0 { return f.c <= 0; }
    wit(rows, &ts, f.c, WCAP, fuel).is_some()
}

/// `ent` within `JFUEL`: of 10,000 joined facts found, 999 in 1000 took under 5,500 steps, and a fact not found took
/// 88,000 on average.
fn ent_in(rows: &Vec<Row>, f: &GF, fuel: &mut u64) -> bool {
    let all = if *fuel < JFUEL { *fuel } else { JFUEL };
    let mut left = all;
    let r = ent(rows, f, &mut left);
    let used = if left <= all { all - left } else { all };
    *fuel = if used <= *fuel { *fuel - used } else { 0 };
    r
}

/// `rows` give `f` by a chain of at most three unit rows (`chain`: FM's capped component can miss a span fact's
/// among many length facts).
fn ent_chain(rows: &Vec<Row>, f: &GF, fuel: &mut u64) -> bool {
    let ts = post_of(&f.ts);
    chain(rows, &ts, f.c, 3, fuel).is_some()
}

/// `ent_chain` within `CFUEL`: a cover test that fails is no loss (the join follows), and most fail.
fn chain_in(rows: &Vec<Row>, f: &GF, fuel: &mut u64) -> bool {
    let cap = if *fuel < CFUEL { *fuel } else { CFUEL };
    let mut own = cap;
    let r = ent_chain(rows, f, &mut own);
    let left = if own < cap { own } else { cap };
    *fuel = *fuel - (cap - left);
    r
}

fn cat_rows(x: &Vec<Row>, y: &Vec<Row>) -> Vec<Row> {
    let mut out: Vec<Row> = Vec::new();
    let mut k = 0;
    while k < x.len()
        invariant k <= x.len(),
        decreases x.len() - k,
    {
        out.push(clone_row(&x[k]));
        k += 1;
    }
    let mut k = 0;
    while k < y.len()
        invariant k <= y.len(),
        decreases y.len() - k,
    {
        out.push(clone_row(&y[k]));
        k += 1;
    }
    out
}

/// A variable's place in `canon_c`'s order.
fn vkey(v: Var) -> (u8, i128) {
    match v { Var::G(g) => (0, crate::post_xv::gpr_ix(g) as i128), Var::S(o) => (1, o), Var::L(k) => (2, k as i128) }
}

fn vlt(x: Var, y: Var) -> bool {
    let (a, b) = (vkey(x), vkey(y));
    a.0 < b.0 || (a.0 == b.0 && a.1 < b.1)
}

/// A congruence `ts ≡ r (mod m)`, `0 <= r < m`, in one form: terms sorted, no zero term, the first coefficient
/// positive; so joins (`has_cong`) and covers see two paths' congruences as the same.
fn canon_c(ts: Vec<(Var, i128)>, r: i128, m: i128) -> (Vec<(Var, i128)>, i128) {
    let mut rest = ts;
    let mut out: Vec<(Var, i128)> = Vec::new();
    while rest.len() > 0
        decreases rest.len(),
    {
        let mut b = 0;
        let mut k = 1;
        while k < rest.len()
            invariant b < rest.len(), k <= rest.len(),
            decreases rest.len() - k,
        {
            if vlt(rest[k].0, rest[b].0) { b = k; }
            k += 1;
        }
        let t = rest.remove(b);
        if t.1 != 0 { out.push(t); }
    }
    if out.len() > 0 && out[0].1 < 0 && m > 0 && r >= 0 && r < m {
        let mut neg: Vec<(Var, i128)> = Vec::new();
        let mut k = 0;
        while k < out.len()
            invariant k <= out.len(),
            decreases out.len() - k,
        {
            if out[k].1 == i128::MIN { return (out, r); }
            neg.push((out[k].0, -out[k].1));
            k += 1;
        }
        return (neg, if r == 0 { 0 } else { m - r });
    }
    (out, r)
}

fn eq_vt(x: &Vec<(Var, i128)>, y: &Vec<(Var, i128)>) -> bool {
    if x.len() != y.len() { return false; }
    let mut k = 0;
    while k < x.len()
        invariant k <= x.len(), x.len() == y.len(),
        decreases x.len() - k,
    {
        if !(crate::rel_x::eq_var(x[k].0, y[k].0) && x[k].1 == y[k].1) { return false; }
        k += 1;
    }
    true
}

// ---- an edge ----

/// An edge's premises, its rows over `Post` (j2's row included), its congruence rows, a contradiction, j2.
/// `nb`: the successor with its windows narrowed by J (`ws`); `js`: J's witnesses, whose premises `p` has.
pub struct Edge { pub p: PremX, pub rows: Vec<Row>, pub crs: Vec<CRow>, pub dead: Option<Row>, pub d: Option<LFX>, pub j2: Option<J2>,
    pub js: Vec<Snap>, pub ws: Vec<Narrow>, pub nb: AbsState }

fn fwit_of(li: &Vec<(u64, i128)>, le: &Vec<(u64, i128)>, mu: i128) -> Option<FWit> {
    if mu < 1 || mu >= LIM { return None; }
    let mut a: Vec<(u64, u64)> = Vec::new();
    let mut k = 0;
    while k < li.len()
        invariant k <= li.len(),
        decreases li.len() - k,
    {
        if li[k].1 < 0 || li[k].1 >= LIM { return None; }
        a.push((li[k].0, li[k].1 as u64));
        k += 1;
    }
    let mut b: Vec<(u64, i64)> = Vec::new();
    let mut k = 0;
    while k < le.len()
        invariant k <= le.len(),
        decreases le.len() - k,
    {
        if !sm(le[k].1) { return None; }
        b.push((le[k].0, le[k].1 as i64));
        k += 1;
    }
    Some(FWit { li: a, le: b, mu: mu as u64 })
}

fn cwit_of(kc: &Vec<(u64, i128)>, ke: &Vec<(u64, i128)>) -> Option<CWit> {
    let mut a: Vec<(u64, i64)> = Vec::new();
    let mut k = 0;
    while k < kc.len()
        invariant k <= kc.len(),
        decreases kc.len() - k,
    {
        if !sm(kc[k].1) { return None; }
        a.push((kc[k].0, kc[k].1 as i64));
        k += 1;
    }
    let mut b: Vec<(u64, i64)> = Vec::new();
    let mut k = 0;
    while k < ke.len()
        invariant k <= ke.len(),
        decreases ke.len() - k,
    {
        if !sm(ke[k].1) { return None; }
        b.push((ke[k].0, ke[k].1 as i64));
        k += 1;
    }
    Some(CWit { kc: a, ke: b })
}


/// A combination of the rows `cs` of modulus at least `t` (`1 <= t <= 64`) that is `ts ≡ r (mod 2^t)`: Gaussian
/// elimination on ±1 pivots, the combination's `kc`/`ke` its congruence witness. Two paths' congruences can differ
/// in form (`s ≡ -L` beside `s' ≡ L` on one, `s + s' ≡ 0` on the other), so joins and covers ask for the span.
fn cspan(cs: &Vec<CRow>, ts: &Vec<(EV, i128)>, r: i128, t: u8, fuel: &mut u64) -> Option<CRow> {
    if t < 1 || t > 64 { return None; }
    let mut basis: Vec<(CRow, EV)> = Vec::new();
    let mut k = 0;
    while k < cs.len()
        invariant k <= cs.len(),
        decreases cs.len() - k,
    {
        if cs[k].t >= t && cs[k].t <= 64 {
            let mut z = clone_crow(&cs[k]);
            let mut ok = true;
            let mut q = 0;
            while q < basis.len() && ok
                invariant q <= basis.len(),
                decreases basis.len() - q,
            {
                let a = coef(&z.ts, basis[q].1);
                let bs = coef(&basis[q].0.ts, basis[q].1);
                if a != 0 && a != i128::MIN && *fuel > 0 {
                    *fuel = *fuel - 1;
                    match crow_sub2(&z, if bs == 1 { a } else { -a }, &basis[q].0) { Some(n) => { z = n; }, None => { ok = false; } }
                }
                q += 1;
            }
            if ok {
                let mut h = 0;
                while h < z.ts.len()
                    invariant h <= z.ts.len(),
                    decreases z.ts.len() - h,
                {
                    if z.ts[h].1 == 1 || z.ts[h].1 == -1 { break; }
                    h += 1;
                }
                if h < z.ts.len() { let v = z.ts[h].0; basis.push((z, v)); }
            }
        }
        k += 1;
    }
    let mut res = CRow { ts: clone_ts(ts), r, t, kc: Vec::new(), ke: Vec::new() };
    let mut acc = CRow { ts: Vec::new(), r: 0, t: 64, kc: Vec::new(), ke: Vec::new() };
    let mut q = 0;
    while q < basis.len()
        invariant q <= basis.len(),
        decreases basis.len() - q,
    {
        let a = coef(&res.ts, basis[q].1);
        let bs = coef(&basis[q].0.ts, basis[q].1);
        if a != 0 && a != i128::MIN && *fuel > 0 {
            *fuel = *fuel - 1;
            let x = if bs == 1 { a } else { -a };
            match (crow_sub2(&res, x, &basis[q].0), crow_sub2(&acc, -x, &basis[q].0)) {
                (Some(n1), Some(n2)) => { res = n1; acc = n2; },
                _ => return None,
            }
        }
        q += 1;
    }
    let m = p2(t);
    if res.r % m != 0 { return None; }
    let mut h = 0;
    while h < res.ts.len()
        invariant h <= res.ts.len(), 1 <= m,
        decreases res.ts.len() - h,
    {
        if res.ts[h].1 % m != 0 { return None; }
        h += 1;
    }
    Some(acc)
}

/// `cs` as congruence rows over `Post`, with no provenance.
fn crows_of(cs: &Vec<GC>) -> Vec<CRow> {
    let mut out: Vec<CRow> = Vec::new();
    let mut k = 0;
    while k < cs.len()
        invariant k <= cs.len(),
        decreases cs.len() - k,
    {
        out.push(CRow { ts: post_of(&cs[k].ts), r: cs[k].r, t: cs[k].t, kc: Vec::new(), ke: Vec::new() });
        k += 1;
    }
    out
}

/// `x` follows from `cs` (`cspan`).
fn cent(cs: &Vec<GC>, x: &GC, fuel: &mut u64) -> bool {
    has_cong(cs, x) || cspan(&crows_of(cs), &post_of(&x.ts), x.r, x.t, fuel).is_some()
}

/// `x` holds by `b`'s windows: each term a unit multiple of a register holding one known number, their sum `≡ r (mod 2^t)`.
fn cwin(b: &AbsState, x: &GC) -> bool {
    if b.gpr.len() != 16 || x.t > 64 || x.ts.len() > 4 { return false; }
    let m = p2(x.t);
    let mut d: i128 = x.r % m;
    let mut k = 0;
    while k < x.ts.len()
        invariant k <= x.ts.len() <= 4, b.gpr.len() == 16, 1 <= m <= 0x1_0000_0000_0000_0000,
            -0x1_0000_0000_0000_0000 * (k as int + 1) < d < 0x1_0000_0000_0000_0000 * (k as int + 1),
        decreases x.ts.len() - k,
    {
        let (v, a) = x.ts[k];
        let w = match v { Var::G(g) => b.gpr[crate::infer_call::gx(g)], _ => return false };
        match w.kind { Kind::Num => {}, _ => return false }
        if w.range.lo != w.range.hi || !(-0x1_0000_0000_0000_0000 < w.range.lo && w.range.lo < 0x1_0000_0000_0000_0000)
            || !(a == 1 || a == -1) { return false; }
        let p = if a == 1 { w.range.lo } else { -w.range.lo };
        d = d - p % m;
        k += 1;
    }
    d % m == 0
}

fn p2(t: u8) -> (r: i128)
    requires t <= 64,
    ensures 1 <= r <= 0x1_0000_0000_0000_0000,
{
    let mut r: i128 = 1;
    let mut k: u8 = 0;
    while k < t
        invariant k <= t <= 64, 1 <= r <= 0x1_0000_0000_0000_0000,
        decreases t - k,
    {
        if r <= 0x8000_0000_0000_0000 { r = r * 2; }
        k += 1;
    }
    r
}

/// The rows of `crs` inside `d`'s variables, then those a row partly outside `d` gives with one wholly outside that
/// cancels the rest: a projection leaves `r9 ≡ 0 (mod 2)` as `r9 ≡ 2s` and `2s ≡ 0 (mod 2)` when it uses the first to
/// remove the old `r9` (key_cert_fill_into; docs/rca/2026-12-22-ctasm-cong-cancel.md).
fn cong_in(crs: &Vec<CRow>, d: &Vec<(EV, i128)>) -> Vec<CRow> {
    let mut out: Vec<CRow> = Vec::new();
    let mut k = 0;
    while k < crs.len()
        invariant k <= crs.len(),
        decreases crs.len() - k,
    {
        let x = &crs[k];
        if x.ts.len() > 0 && inside(&x.ts, d) { out.push(clone_crow(x)); }
        k += 1;
    }
    let mut k = 0;
    while k < crs.len() && out.len() < 64
        invariant k <= crs.len(),
        decreases crs.len() - k,
    {
        let x = &crs[k];
        if meets(&x.ts, d) && !inside(&x.ts, d) {
            let mut l = 0;
            while l < crs.len() && out.len() < 64
                invariant l <= crs.len(), k < crs.len(),
                decreases crs.len() - l,
            {
                let y = &crs[l];
                if y.ts.len() > 0 && y.ts.len() < x.ts.len() && !meets(&y.ts, d) && inside(&y.ts, &x.ts) {
                    match crow_sub2(x, 1, y) { Some(c) => if c.ts.len() > 0 && inside(&c.ts, d) { out.push(c); }, None => {} }
                    match crow_sub2(x, -1, y) { Some(c) => if c.ts.len() > 0 && inside(&c.ts, d) { out.push(c); }, None => {} }
                    match crow_sub2(y, 1, x) { Some(c) => if c.ts.len() > 0 && inside(&c.ts, d) { out.push(c); }, None => {} }
                }
                l += 1;
            }
        }
        k += 1;
    }
    out
}

/// The finest congruence row giving `d ≡ 0 (mod 2^t)`: `(t, its witness)`; `t = 0` with no row always holds.
fn cong0(crs: &Vec<CRow>, d: &Vec<(EV, i128)>, dc: i128) -> (u8, CWit) {
    let mut best: (u8, CWit) = (0, CWit { kc: Vec::new(), ke: Vec::new() });
    let mut k = 0;
    while k < crs.len()
        invariant k <= crs.len(),
        decreases crs.len() - k,
    {
        cong0_try(&crs[k], d, dc, &mut best);
        k += 1;
    }
    // NUMB5: also the sum and the difference of two congruences inside `d`'s variables (`r8 = 2j` against `rsi = 2n`:
    // `rsi ≡ 0 (mod 2)` less `r8 ≡ 0 (mod 2)` makes `rsi != r8` a step of 2)
    if crs.len() > 256 { return best; }
    let crs = &cong_in(crs, d);
    if crs.len() > 512 { return best; }
    let mut k = 0;
    while k < crs.len()
        invariant k <= crs.len(),
        decreases crs.len() - k,
    {
        if crs[k].ts.len() > 0 && inside(&crs[k].ts, d) {
            let mut l = 0;
            while l < crs.len()
                invariant l <= crs.len(), k < crs.len(),
                decreases crs.len() - l,
            {
                if l != k && crs[l].ts.len() > 0 && inside(&crs[l].ts, d) && !meets(&crs[k].ts, &crs[l].ts) {
                    match crow_sub2(&crs[k], 1, &crs[l]) { Some(c) => cong0_try(&c, d, dc, &mut best), None => {} }
                    match crow_sub2(&crs[k], -1, &crs[l]) { Some(c) => cong0_try(&c, d, dc, &mut best), None => {} }
                }
                l += 1;
            }
        }
        k += 1;
    }
    best
}

/// `cong0`'s step: the congruence `c` on `d` exactly, if its modulus beats `best`'s.
fn cong0_try(c: &CRow, d: &Vec<(EV, i128)>, dc: i128, best: &mut (u8, CWit)) {
    if scale_of(&c.ts, d) == 1 {
        let z = match c.r.checked_add(dc) { Some(x) => tz(x), None => 0 };
        let t = if z < c.t { z } else { c.t };
        if t > best.0 && t <= 64 {
            match cwit_of(&c.kc, &c.ke) { Some(w) => { *best = (t, w); }, None => {} }
        }
    }
}

/// Every variable of `x` is one of `y`'s.
fn inside(x: &Vec<(EV, i128)>, y: &Vec<(EV, i128)>) -> bool {
    let mut k = 0;
    while k < x.len()
        invariant k <= x.len(),
        decreases x.len() - k,
    {
        if coef(y, x[k].0) == 0 { return false; }
        k += 1;
    }
    true
}

fn clone_lfx(f: &LFX) -> LFX { LFX { ts: clone_ts(&f.ts), c: f.c } }

fn clone_prem(p: &PremX) -> PremX {
    let mut pi: Vec<LFX> = Vec::new();
    let mut k = 0;
    while k < p.pi.len()
        invariant k <= p.pi.len(),
        decreases p.pi.len() - k,
    {
        pi.push(clone_lfx(&p.pi[k]));
        k += 1;
    }
    let mut pe: Vec<LFX> = Vec::new();
    let mut k = 0;
    while k < p.pe.len()
        invariant k <= p.pe.len(),
        decreases p.pe.len() - k,
    {
        pe.push(clone_lfx(&p.pe[k]));
        k += 1;
    }
    let mut pc: Vec<LCX> = Vec::new();
    let mut k = 0;
    while k < p.pc.len()
        invariant k <= p.pc.len(),
        decreases p.pc.len() - k,
    {
        pc.push(LCX { ts: clone_ts(&p.pc[k].ts), t: p.pc[k].t, r: p.pc[k].r });
        k += 1;
    }
    PremX { pi, pe, pc }
}

/// j2 (§16.4) on `d`: `±d <= 0` and `d ≡ 0 (mod 2^t)` from the rows, both checked against the premises; else WRAP-NE.
fn j2_of(p: &PremX, rows: &Vec<Row>, crs: &Vec<CRow>, dl: &LFX, fuel: &mut u64) -> Option<J2> {
    match gap_of(p, rows, crs, dl, fuel) { Some(x) => Some(x), None => wrap_of(p, rows, crs, dl, fuel) }
}

/// WRAP-NE on `d`: a congruence row `C ≡ r (mod 2^t)` meeting `d` gives `E = d - C + r` (`d ≡ E`); the rows must bound
/// `E <= 0`, `E > -2^t` and `|d| < 2^t`. Checked by `j2_prem_x`. A row whose `E` names a variable another row has
/// with coefficient ±1 is also tried with that variable eliminated (der_shape: `rax ≡ s + i`, `s ≡ -len`).
fn wrap_of(p: &PremX, rows: &Vec<Row>, crs: &Vec<CRow>, dl: &LFX, fuel: &mut u64) -> Option<J2> {
    let mut k = 0;
    while k < crs.len()
        invariant k <= crs.len(),
        decreases crs.len() - k,
    {
        let cr = &crs[k];
        if meets(&cr.ts, &dl.ts) {
            match wrap_try(p, rows, cr, dl, fuel) { Some(x) => return Some(x), None => {} }
            match ev_comb(&dl.ts, 1, &cr.ts, -1) {
                Some(e) => {
                    let mut q = 0;
                    while q < e.len()
                        invariant q <= e.len(), k < crs.len(),
                        decreases e.len() - q,
                    {
                        let v = e[q].0;
                        let mut h = 0;
                        while h < crs.len() && *fuel > 0
                            invariant h <= crs.len(), k < crs.len(),
                            decreases crs.len() - h,
                        {
                            let b = coef(&crs[h].ts, v);
                            if h != k && (b == 1 || b == -1) {
                                *fuel = *fuel - 1;
                                // `E = d - C` becomes `E + x·C_h`, its `v` coefficient `c_E + x·b`: zero at `x = -c_E·b`
                                let ce = coef(&e, v);
                                if ce != i128::MIN {
                                    match crow_sub2(cr, if b == 1 { -ce } else { ce }, &crs[h]) {
                                        Some(c2) => match wrap_try(p, rows, &c2, dl, fuel) { Some(x) => return Some(x), None => {} },
                                        None => {},
                                    }
                                }
                            }
                            h += 1;
                        }
                        q += 1;
                    }
                },
                None => {},
            }
        }
        k += 1;
    }
    None
}

/// WRAP-NE on `d` by the congruence row `cr`.
fn wrap_try(p: &PremX, rows: &Vec<Row>, cr: &CRow, dl: &LFX, fuel: &mut u64) -> Option<J2> {
    if cr.t >= 1 && cr.t <= 64 && meets(&cr.ts, &dl.ts) && -LIM < cr.r && cr.r < LIM && -CLIM < dl.c && dl.c < CLIM {
        let m = p2(cr.t);
        let ec = dl.c + cr.r;
        match (ev_comb(&dl.ts, 1, &cr.ts, -1), ev_comb(&dl.ts, -1, &dl.ts, 0), cwit_of(&cr.kc, &cr.ke)) {
            (Some(e), Some(nd), Some(cg)) => if e.len() > 0 {
                match ev_comb(&e, -1, &e, 0) {
                    Some(ne) => {
                        let w1 = wit(rows, &e, ec, WCAP, fuel);
                        let w2 = wit(rows, &ne, 1 - m - ec, WCAP, fuel);
                        let w3 = wit(rows, &dl.ts, dl.c + 1 - m, WCAP, fuel);
                        let w4 = wit(rows, &nd, 1 - m - dl.c, WCAP, fuel);
                        match (w1, w2, w3, w4) {
                            (Some(a1), Some(a2), Some(a3), Some(a4)) => {
                                match (fwit_of(&a1.0, &a1.1, a1.2), fwit_of(&a2.0, &a2.1, a2.2), fwit_of(&a3.0, &a3.1, a3.2), fwit_of(&a4.0, &a4.1, a4.2)) {
                                    (Some(le), Some(lo), Some(dh), Some(dlw)) => {
                                        let x = J2 { t: cr.t, swap: false, le, cg, wr: Some(Wr { e, ec, lo, dh, dl: dlw }) };
                                        let w = Some(x);
                                        if j2_prem_x(clone_prem(p), &Some(clone_lfx(dl)), &w).is_some() { return w; }
                                    },
                                    _ => {},
                                }
                            },
                            _ => {},
                        }
                    },
                    None => {},
                }
            },
            _ => {},
        }
    }
    None
}

fn gap_of(p: &PremX, rows: &Vec<Row>, crs: &Vec<CRow>, dl: &LFX, fuel: &mut u64) -> Option<J2> {
    let d = &dl.ts;
    if !(-CLIM < dl.c && dl.c < CLIM) { return None; }
    let (t, cg) = cong0(crs, d, dl.c);
    // both directions by a row of their own first: on an edge no run takes both hold, and the one a chain finds says
    // less than the row the join needs (a one-limb copy's `jne`: `n <= i` by a chain, `i <= n` the loop's own fact)
    let mut sw = 0;
    while sw < 4
        invariant -CLIM < dl.c < CLIM,
        decreases 4 - sw,
    {
        let swap = sw % 2 == 1;
        let dd = if swap { match ev_comb(d, -1, d, 0) { Some(x) => x, None => return None } } else { clone_ts(d) };
        let gc = if swap { -dl.c } else { dl.c };
        // the chain search too: pkcs8's tail copy needs `i <= n` from `i + p <= L`, `p >= 0` and `L <= n` for `jne`
        let w = if sw < 2 { match bound_of(rows, &dd, true) { Some((b, li, le)) => if -CLIM < b && b < CLIM && b <= -gc { Some((li, le, 1)) } else { None }, None => None } } else {
            low0(rows, &dd, gc, fuel)
        };
        match w {
            Some((li, le, mu)) => match fwit_of(&li, &le, mu) {
                Some(w) => {
                    let ok = farkas_x(p, &w, &LFX { ts: clone_ts(&dd), c: gc }) && cwit_x(p, &cg, &LCX { ts: clone_ts(d), t, r: -dl.c });
                    if ok { return Some(J2 { t, swap, le: w, cg: clone_cwit(&cg), wr: None }); }
                },
                None => {},
            },
            None => {},
        }
        sw += 1;
    }
    None
}

/// `ts + c <= 0` from `rows`: one or two of them (`wit`), a chain, or each variable's end alone (`ends`).
fn low0(rows: &Vec<Row>, ts: &Vec<(EV, i128)>, c: i128, fuel: &mut u64) -> Option<(Vec<(u64, i128)>, Vec<(u64, i128)>, i128)> {
    match wit(rows, ts, c, WCAP, fuel) { Some(x) => return Some(x), None => {} }
    match chain(rows, ts, c, 3, fuel) { Some((li, le)) => return Some((li, le, 1)), None => {} }
    match ends(rows, ts) { Some((h, li, le)) => if -CLIM < c && c < CLIM && h <= -c { Some((li, le, 1)) } else { None }, None => None }
}

/// The upper end of `ts` by each variable's (`ubound2`).
fn ends(rows: &Vec<Row>, ts: &Vec<(EV, i128)>) -> Option<(i128, Vec<(u64, i128)>, Vec<(u64, i128)>)> {
    let mut h: i128 = 0;
    let mut li: Vec<(u64, i128)> = Vec::new();
    let mut le: Vec<(u64, i128)> = Vec::new();
    let mut k = 0;
    while k < ts.len()
        invariant k <= ts.len(),
        decreases ts.len() - k,
    {
        let (x, a) = ts[k];
        if !(-0x1_0000 < a && a < 0x1_0000) { return None; }
        let (h1, l1, e1) = match ubound2(rows, x, false, a > 0) { Some(z) => z, None => return None };
        let m = if a < 0 { -a } else { a };
        h = match a.checked_mul(h1) { Some(z) => match h.checked_add(z) { Some(q) => q, None => return None }, None => return None };
        li = match ix_comb(&li, 1, &l1, m) { Some(z) => z, None => return None };
        le = match ix_comb(&le, 1, &e1, m) { Some(z) => z, None => return None };
        k += 1;
    }
    Some((h, li, le))
}

/// The contradiction on a `!=` edge no run takes: j2's row `r` (`±d + 2^t <= 0`, the last premise) with `∓d <= 0`, which
/// `rows` give too (a loop at its bound: `i = 32`, `n = 32`, `jne`).
fn ne_dead(rows: &Vec<Row>, r: &Row, t: u8, fuel: &mut u64) -> Option<Row> {
    if t > 64 || !(-CLIM < r.c && r.c < CLIM) { return None; }
    let nt = match ev_comb(&r.ts, -1, &r.ts, 0) { Some(z) => z, None => return None };
    match low0(rows, &nt, p2(t) - r.c, fuel) {
        Some((li, le, mu)) => if 0 < mu && mu < LIM {
            match (ix_comb(&li, 1, &r.li, mu), ix_comb(&le, 1, &r.le, mu), p2(t).checked_mul(mu)) {
                (Some(li), Some(le), Some(c)) => Some(Row { ts: Vec::new(), c, li, le }),
                _ => None,
            }
        } else { None },
        None => None,
    }
}

/// `ts` over `Post` and the frame equalities that turn it: None if a variable has none.
fn framed(p: &PremX, f: &Vec<(EV, i128)>) -> Option<(Vec<(EV, i128)>, Vec<(u64, i128)>)> {
    let mut ts: Vec<(EV, i128)> = Vec::new();
    let mut le: Vec<(u64, i128)> = Vec::new();
    let mut i = 0;
    while i < f.len()
        invariant i <= f.len(),
        decreases f.len() - i,
    {
        let (x, a) = f[i];
        match (x, crate::infer_gprune::frame_of(p, match x { EV::Pre(v) => v, EV::Post(v) => v }, a)) {
            (EV::Pre(v), Some((e, q))) => { if sm(a) { ts.push((EV::Post(v), a)); le.push((e, q)); } else { return None; } },
            _ => { return None; },
        }
        i += 1;
    }
    Some((ts, le))
}

/// The entry facts `pass` marks, over `Post`: each is its premise plus its variables' frame equalities (INF-5).
fn pass_rows(p: &PremX, pass: &Vec<bool>, out: &mut Vec<Row>) {
    let mut k = 0;
    while k < p.pi.len() && k < pass.len()
        invariant k <= p.pi.len(),
        decreases p.pi.len() - k,
    {
        if pass[k] && smc(p.pi[k].c) {
            if let Some((ts, le)) = framed(p, &p.pi[k].ts) {
                let mut li: Vec<(u64, i128)> = Vec::new();
                li.push((k as u64, 1));
                out.push(Row { ts, c: p.pi[k].c, li, le });
            }
        }
        k += 1;
    }
}

/// `pass_rows` for the congruences.
fn pass_crows(p: &PremX, pass: &Vec<bool>, out: &mut Vec<CRow>) {
    let mut k = 0;
    while k < p.pc.len() && k < pass.len()
        invariant k <= p.pc.len(),
        decreases p.pc.len() - k,
    {
        let r = centered(p.pc[k].r, p.pc[k].t);
        if pass[k] && p.pc[k].t <= 64 && sm(r) {
            if let Some((ts, ke)) = framed(p, &p.pc[k].ts) {
                let mut kc: Vec<(u64, i128)> = Vec::new();
                kc.push((k as u64, 1));
                out.push(CRow { ts, r, t: p.pc[k].t, kc, ke });
            }
        }
        k += 1;
    }
}

/// `pass`, and the zone facts of `ga` (the first premises): a step ends none, but the projection may restate one through
/// registers equal to its lengths, which a later step ends.
fn zone_marks(ga: &GRel, pass: &Vec<bool>) -> Vec<bool> {
    let mut out: Vec<bool> = Vec::new();
    let mut k = 0;
    while k < pass.len()
        invariant k <= pass.len(),
        decreases pass.len() - k,
    {
        out.push(pass[k] || (k < ga.fs.len() && zone_of(&ga.fs[k]).is_some()));
        k += 1;
    }
    out
}

/// `passc`, and the entry's residues (`v ≡ r (mod 2^t)`, its first `n` congruences): the projection may use one up
/// against a snap that pins `v`, and the next join then needs it (mul_w_fin's `n & 0x3e0` at `n = 32`). `framed` drops
/// those of a variable the step writes.
fn single_marks(p: &PremX, passc: &Vec<bool>, n: usize) -> Vec<bool> {
    let mut out: Vec<bool> = Vec::new();
    let mut k = 0;
    while k < passc.len()
        invariant k <= passc.len(),
        decreases passc.len() - k,
    {
        out.push(passc[k] || (k < n && k < p.pc.len() && p.pc[k].ts.len() == 1));
        k += 1;
    }
    out
}

/// Edge `j` of entry `(pc, a, ga)` to `b`: its premises projected onto `Post`.
fn edge(img: &Image, seed: &Seed, d: u64, i: Instr, pc: u64, n: u64, a: &AbsState, ga: &GRel, j: usize, b: &AbsState, fuel: &mut u64) -> Option<Edge> {
    let p = match gprem_x(img, seed, d, i, pc, n, a, ga, j, b) { Some(p) => p, None => return None };
    let dl = match ne_lin_x(i, pc, n, a, j, b) { Some(x) => x, None => return None };
    // INF-2: skip the windows and frame equalities of variables no other premise names (infer_gprune)
    let nb = match p_bound_x(a, b) { Some(x) => x.pi.len(), None => 0 };
    let nr = match crate::gdom_eff_x::p_rem_x(i, a, b) { Some(x) => x.pi.len(), None => 0 };
    let bhi = if nr <= p.pi.len() { p.pi.len() - nr } else { 0 };
    let blo = if nb <= bhi { bhi - nb } else { bhi };
    let dts = match &dl { Some(x) => Some(clone_ts(&x.ts)), None => None };
    let (skip, skip_e, pass, passc) = crate::infer_gprune::prune(&p, a, b, blo, bhi, &dts, ga.fs.len(), ga.cs.len());
    // J before the projection: C8's equalities from bounded forms of two premises (`pair_snaps`)
    let s0 = sys_of2(&p, &skip, &skip_e, &passc, *fuel);
    let js1 = pair_snaps(&s0);
    let (p, js1) = if js1.len() == 0 { (p, js1) } else { match jprem_x(clone_prem(&p), &js1) { Some(q) => (q, js1), None => (p, Vec::new()) } };
    // the system again only when J's premises changed `p` (INF-6: else `s0` is it)
    let mut s = if js1.len() == 0 { s0 } else { sys_of2(&p, &skip, &skip_e, &passc, *fuel) };
    s.dead = const_dead(&p);
    if s.dead.is_none() { project(&mut s, CAP); }
    *fuel = s.fuel;
    if s.dead.is_none() { pass_rows(&p, &zone_marks(ga, &pass), &mut s.ri); pass_crows(&p, &single_marks(&p, &passc, ga.cs.len()), &mut s.rc); }
    if s.dead.is_none() { drop_dead(&mut s, crate::infer_norm::dead_lo(b), CAP); *fuel = s.fuel; }
    if s.dead.is_none() { s.dead = win_dead(&s.ri, a, b); }
    #[cfg(not(verus_keep_ghost))]
    if std::env::var("CT_ROWS").ok().and_then(|x| u64::from_str_radix(&x, 16).ok()) == Some(pc) { eprintln!("ROWS d{}", a.depth); for r in &s.rc { eprintln!("   C {} == {} mod 2^{}", r.ts.iter().map(|(v, a)| match v { EV::Pre(v) => format!("{}*pre {}", a, crate::gdbg::vs(v)), EV::Post(v) => format!("{}*{}", a, crate::gdbg::vs(v)) }).collect::<Vec<_>>().join(" "), r.r, r.t); } for r in &s.ri { eprintln!("   {} + {}", r.ts.iter().map(|(v, a)| match v { EV::Pre(v) => format!("{}*pre {}", a, crate::gdbg::vs(v)), EV::Post(v) => format!("{}*{}", a, crate::gdbg::vs(v)) }).collect::<Vec<_>>().join(" "), r.c); } }
    let (p, js2, ws, nb) = jsnap(p, &mut s, b);
    let mut js = js1;
    let mut js2 = js2;
    js.append(&mut js2);
    let mut j2: Option<J2> = None;
    if s.dead.is_none() {
        match &dl {
            Some(dv) => {
                j2 = j2_of(&p, &s.ri, &s.rc, dv, fuel);
                match &j2 {
                    Some(x) => {
                        let mut li: Vec<(u64, i128)> = Vec::new();
                        li.push((p.pi.len() as u64, 1));
                        if -CLIM < dv.c && dv.c < CLIM && x.t <= 64 {
                            let (ts, c) = match &x.wr {
                                None => {
                                    let ts = if x.swap { match ev_comb(&dv.ts, -1, &dv.ts, 0) { Some(t) => t, None => return None } } else { clone_ts(&dv.ts) };
                                    (ts, (if x.swap { -dv.c } else { dv.c }) + p2(x.t))
                                },
                                Some(r) => (clone_ts(&r.e), if -CLIM < r.ec && r.ec < CLIM { r.ec + 1 } else { CLIM }),
                            };
                            if c < CLIM {
                                let r = Row { ts, c, li, le: Vec::new() };
                                if x.wr.is_none() { s.dead = ne_dead(&s.ri, &r, x.t, fuel); }
                                s.ri.push(r);
                            }
                        }
                    },
                    None => {},
                }
            },
            None => {},
        }
    }
    let (ws, nb) = if s.dead.is_none() { dnar(i, &p, &dl, &j2, &s.ri, b, ws, nb) } else { (ws, nb) };
    if s.dead.is_none() {
        csingles(&mut s.rc);
        star(&mut s);
        *fuel = s.fuel;
    }
    Some(Edge { p, rows: s.ri, crs: s.rc, dead: s.dead, d: dl, j2, js, ws, nb })
}

/// `nar_ok` may narrow `v`'s window directly: a pointer into the image or one view (PTR-NARROW).
fn nar_kind(v: AbsVal) -> bool {
    matches!(v.kind, Kind::Ptr(Region::Image) | Kind::Ptr(Region::View(_)))
}

/// NUMC: `cmovcc`'s destination as an unsigned number, whose join of both operands' windows (NUM) CMOV-MIN's facts
/// may narrow (memcpy's `min(-dst & 7, n)` with `n` known above 7: the not-taken side only).
fn cmov_num(i: Instr, r: Gpr, v: AbsVal) -> bool {
    match i { Instr::Cmov { dst, .. } => gi(dst) == gi(r) && matches!(v.kind, Kind::Num) && 0 <= v.range.lo, _ => false }
}

/// For each two-variable row of `rows` with a register `±x` of `want` (`x` over `Post`), that row with its other
/// variable replaced by the best single-variable bound `rows` give it: a bound on `x` alone (`x ≤ y + 5, y ≤ 7` gives
/// `x ≤ 12`). Only the new rows (INF-6: `rows` is not copied; `bound2` reads both).
fn one_step(rows: &Vec<Row>, want: &Vec<u8>) -> Vec<Row> {
    let mut out: Vec<Row> = Vec::new();
    let mut k = 0;
    while k < rows.len() && out.len() < 64
        invariant k <= rows.len(),
        decreases rows.len() - k,
    {
        let r = &rows[k];
        if r.ts.len() == 2 {
            let mut sd: usize = 0;
            while sd < 2
                invariant sd <= 2, r.ts.len() == 2,
                decreases 2 - sd,
            {
                let ((x, ax), (y, ay)) = (r.ts[sd], r.ts[1 - sd]);
                let wanted = match x { EV::Post(Var::G(g)) => has_u8(want, gi(g)), _ => false };
                if (ax == 1 || ax == -1) && wanted && -LIM < ay && ay < LIM && ay != 0 {
                    let mut yt: Vec<(EV, i128)> = Vec::new();
                    yt.push((y, 1));
                    // `ay < 0` needs `y`'s upper bound (`y - hi <= 0`), else its lower (`lo - y <= 0`)
                    match bound_of(rows, &yt, ay < 0) {
                        Some((bv, li, le)) => if -LIM < bv && bv < LIM {
                            let mut ts: Vec<(EV, i128)> = Vec::new();
                            ts.push((y, if ay < 0 { 1 } else { -1 }));
                            let yr = Row { ts, c: if ay < 0 { -bv } else { bv }, li, le };
                            match row_comb(r, 1, &yr, if ay < 0 { -ay } else { ay }) { Some(nr) => out.push(nr), None => {} }
                        },
                        None => {},
                    }
                }
                sd += 1;
            }
        }
        k += 1;
    }
    out
}

fn has_u8(v: &Vec<u8>, x: u8) -> bool {
    let mut k = 0;
    while k < v.len()
        invariant k <= v.len(),
        decreases v.len() - k,
    {
        if v[k] == x { return true; }
        k += 1;
    }
    false
}

/// `bound_of` over `rows` followed by `ext`.
fn bound2(rows: &Vec<Row>, ext: &Vec<Row>, ts: &Vec<(EV, i128)>, up: bool) -> Option<(i128, Vec<(u64, i128)>, Vec<(u64, i128)>)> {
    match (bound_of(rows, ts, up), bound_of(ext, ts, up)) {
        (Some(a), Some(b)) => if (up && b.0 < a.0) || (!up && b.0 > a.0) { Some(b) } else { Some(a) },
        (Some(a), None) => Some(a),
        (None, b) => b,
    }
}

/// J's direct window use (PTR-NARROW): each register no snap narrowed whose edge rows bound it on both sides inside
/// `b`'s window, one end strictly, gets that window; each narrow is checked against the edge's premises `q`. Pointers
/// into a view or the image, and a `cmovcc`'s unsigned destination (`cmov_num`).
fn dnar(i: Instr, p: &PremX, dl: &Option<LFX>, j2: &Option<J2>, rows: &Vec<Row>, b: &AbsState, ws: Vec<Narrow>, nb: AbsState) -> (Vec<Narrow>, AbsState) {
    if b.gpr.len() != 16 || !wf_x(b) { return (ws, nb); }
    // the registers `nar_ok` may narrow that no snap named (INF-6: none, no work)
    let mut want: Vec<u8> = Vec::new();
    let mut k: usize = 0;
    while k < 16
        invariant k <= 16, b.gpr.len() == 16,
        decreases 16 - k,
    {
        let r = crate::decode_core::gpr_of_x(k as u8);
        let mut named = false;
        let mut x = 0;
        while x < ws.len()
            invariant x <= ws.len(),
            decreases ws.len() - x,
        {
            if gi(ws[x].r) == gi(r) { named = true; }
            x += 1;
        }
        if !named && (nar_kind(b.gpr[k]) || cmov_num(i, r, b.gpr[k])) { want.push(gi(r)); }
        k += 1;
    }
    if want.len() == 0 { return (ws, nb); }
    let ext = one_step(rows, &want);
    let mut cand: Vec<Narrow> = Vec::new();
    let mut k: usize = 0;
    while k < 16
        invariant k <= 16, b.gpr.len() == 16,
        decreases 16 - k,
    {
        let v = b.gpr[k];
        let r = crate::decode_core::gpr_of_x(k as u8);
        if has_u8(&want, gi(r)) {
            let mut ts: Vec<(EV, i128)> = Vec::new();
            ts.push((EV::Post(Var::G(r)), 1));
            match (bound2(rows, &ext, &ts, true), bound2(rows, &ext, &ts, false)) {
                (Some((hi, lh, eh)), Some((lo, ll, el))) => {
                    if v.range.lo <= lo && lo <= hi && hi <= v.range.hi && (v.range.lo < lo || hi < v.range.hi) {
                        match (fwit_of(&lh, &eh, 1), fwit_of(&ll, &el, 1)) {
                            (Some(fh), Some(fl)) => cand.push(Narrow { r, lo, hi, fl, fh }),
                            _ => {},
                        }
                    }
                },
                _ => {},
            }
        }
        k += 1;
    }
    if cand.len() == 0 { return (ws, nb); }
    let q = match j2_prem_x(clone_prem(p), dl, j2) { Some(q) => q, None => return (ws, nb) };
    let mut ws = ws;
    let n0 = ws.len();
    while cand.len() > 0
        decreases cand.len(),
    {
        let w = match cand.pop() { Some(w) => w, None => break };
        let x = EV::Post(Var::G(w.r));
        let mut th: Vec<(EV, i128)> = Vec::new();
        th.push((x, 1));
        let mut tl: Vec<(EV, i128)> = Vec::new();
        tl.push((x, -1));
        if w.hi != i128::MIN && farkas_x(&q, &w.fh, &LFX { ts: th, c: -w.hi }) && farkas_x(&q, &w.fl, &LFX { ts: tl, c: w.lo }) {
            ws.push(w);
        }
    }
    if ws.len() == n0 { return (ws, nb); }
    let nb = wnar_x(b, &ws);
    (ws, nb)
}

/// `facts_of`'s order: 0 for two terms or fewer with unit coefficients (after the gcd), 1 for other two-term rows,
/// 2 for the rest, 3 for those of them against a window's end (`x + y <= 2^47`, where `x + y <= L0` says more).
fn fact_rank(ts: &Vec<(EV, i128)>, g: i128, c: i128) -> usize
    requires g > 0,
{
    if ts.len() > 2 { return if c > -0x1_0000_0000 { 2 } else { 3 }; }
    let mut k = 0;
    while k < ts.len()
        invariant k <= ts.len(), g > 0,
        decreases ts.len() - k,
    {
        if ts[k].1 != g && ts[k].1 != -g { return 1; }
        k += 1;
    }
    0
}

/// At FCAP, the most facts kept on one set of variables (NUMB5: memcpy's projection leaves 91 slopes between `rbx` and
/// `r14` alone, which filled FCAP ahead of the loop's `L0 = 8·r15`).
const SLOPES: usize = 4;

/// `ts + c <= 0` follows from one row of `fs` that shares its first variable, and one more row of `fs` or the windows'
/// box: `L3 - 16·s <= 16·p - 16` from `L3 = 16·s` and `p >= 1`, `x <= z` from `x <= y` and `y <= z`. A projection makes
/// many such, and makes them again when the variable between dies.
fn loose(bw: &Vec<Row>, fs: &Vec<GF>, ts: &Vec<(EV, i128)>, c: i128) -> bool {
    let mut z = 0;
    while z < ts.len()
        invariant z <= ts.len(),
        decreases ts.len() - z,
    {
        if loose_by(bw, fs, ts, c, z) { return true; }
        z += 1;
    }
    false
}

/// `loose` by a kept row that takes the `z`-th term of `ts` out.
fn loose_by(bw: &Vec<Row>, fs: &Vec<GF>, ts: &Vec<(EV, i128)>, c: i128, z: usize) -> bool
    requires z < ts.len(),
{
    let (v, a) = ts[z];
    let mut k = 0;
    while k < fs.len()
        invariant k <= fs.len(),
        decreases fs.len() - k,
    {
        let named = has_var(&fs[k].ts, v);
        let d = if named { post_of(&fs[k].ts) } else { Vec::new() };
        let p = crate::infer_gfm::coef(&d, v);
        if p != 0 && p > -LIM && p < LIM && a > -LIM && a < LIM && (p > 0) == (a > 0) && a % p == 0 {
            let q = a / p;
            if q >= 1 && q < LIM {
                if let (Some(r), Some(m)) = (ev_comb(ts, 1, &d, -q), fs[k].c.checked_mul(-q)) {
                    if let Some(rc) = c.checked_add(m) {
                        if (if r.len() == 0 { rc <= 0 } else { dominated(bw, &r, rc) || boxed(bw, &r, rc, true, 1) || one_row(fs, &r, rc) }) { return true; }
                    }
                }
            }
        }
        k += 1;
    }
    false
}

/// One of `fs` gives `ts + c <= 0`.
fn one_row(fs: &Vec<GF>, ts: &Vec<(EV, i128)>, c: i128) -> bool {
    let mut k = 0;
    while k < fs.len()
        invariant k <= fs.len(),
        decreases fs.len() - k,
    {
        if fs[k].ts.len() == ts.len() && ts.len() > 0 && has_var(&fs[k].ts, ts[0].0) {
            let mu = scale_of(&post_of(&fs[k].ts), ts);
            if mu >= 1 {
                if let Some(p) = mu.checked_mul(c) { if fs[k].c >= p { return true; } }
            }
        }
        k += 1;
    }
    false
}

/// How many of `fs` name exactly `ts`'s variables.
fn same_vars(fs: &Vec<GF>, ts: &Vec<(Var, i128)>) -> usize {
    let mut n: usize = 0;
    let mut k = 0;
    while k < fs.len()
        invariant k <= fs.len(), n <= k,
        decreases fs.len() - k,
    {
        let f = &fs[k].ts;
        if f.len() == ts.len() {
            let mut same = true;
            let mut j = 0;
            while j < f.len() && same
                invariant j <= f.len(), f.len() == ts.len(),
                decreases f.len() - j,
            {
                if !crate::rel_x::eq_var(f[j].0, ts[j].0) { same = false; }
                j += 1;
            }
            if same { n += 1; }
        }
        k += 1;
    }
    n
}

/// `facts_of`'s rows in rank order (INF-4), at most `lim` per set of variables, while `fs` is below FCAP (`pts`: `boxed`'s).
fn facts_pass(e: &Edge, bw: &Vec<Row>, rk: &Vec<usize>, fs: &mut Vec<GF>, cap: usize, lim: usize, pts: bool,
    tight: bool)
    requires rk.len() == e.rows.len(),
{
    let mut pass: usize = 0;
    while pass < 4
        invariant rk.len() == e.rows.len(),
        decreases 4 - pass,
    {
    let mut k = 0;
    while k < e.rows.len() && fs.len() < cap
        invariant k <= e.rows.len(), rk.len() == e.rows.len(),
        decreases e.rows.len() - k,
    {
        let r = &e.rows[k];
        let g = if rk[k] == pass { ts_gcd(&r.ts) } else { 0 };
        if g > 0 {
            let c = cdiv(r.c, g);
            match var_of(&r.ts, g) {
                Some(ts) => {
                    let pt = post_of(&ts);
                    if pt.len() > 0 && !dominated(bw, &pt, c) && !boxed(bw, &pt, c, pts, if tight { 2 } else { 3 }) && !has_fact(fs, &ts, c) && same_vars(fs, &ts) < lim
                        && !(tight && loose(bw, fs, &pt, c)) {
                        fs.push(GF { ts, c });
                    }
                },
                None => {},
            }
        }
        k += 1;
    }
    pass += 1;
    }
}

/// A link `L(i) - L(j)` of two view lengths.
fn len_pair(ts: &Vec<(EV, i128)>) -> bool {
    ts.len() == 2 && matches!((ts[0].0, ts[1].0), (EV::Post(Var::L(_)), EV::Post(Var::L(_)))) && ((ts[0].1 > 0 && ts[1].1 < 0) || (ts[0].1 < 0 && ts[1].1 > 0))
}

/// The least offset a zone fact may state: below it the windows every length has (`[0, 2^47]`) give nearly all of it.
const ZMIN: i128 = -0x4000_0000_0000;

/// The zone's two lengths and offset, where `f` is `L(i) + c <= L(j)`.
fn zone_of(f: &GF) -> Option<(u64, u64, i128)> {
    if f.ts.len() != 2 { return None; }
    match (f.ts[0], f.ts[1]) {
        ((Var::L(i), 1), (Var::L(j), -1)) => Some((i, j, f.c)),
        ((Var::L(j), -1), (Var::L(i), 1)) => Some((i, j, f.c)),
        _ => None,
    }
}

fn zone_fact(i: u64, j: u64, c: i128) -> GF {
    let mut ts: Vec<(Var, i128)> = Vec::new();
    ts.push((Var::L(i), 1));
    ts.push((Var::L(j), -1));
    GF { ts, c }
}

/// The largest `c` with `L(i) + c <= L(j)` that one of `g`'s facts or the windows of `s` state.
fn zone_at(g: &GRel, s: &AbsState, i: u64, j: u64) -> i128 {
    let mut c: i128 = i128::MIN;
    if (i as usize) < s.lens.len() && (j as usize) < s.lens.len() {
        c = match s.lens[j as usize].0.checked_sub(s.lens[i as usize].1) { Some(x) => x, None => c };
    }
    let mut k = 0;
    while k < g.fs.len()
        invariant k <= g.fs.len(),
        decreases g.fs.len() - k,
    {
        if let Some((a, b, d)) = zone_of(&g.fs[k]) { if a == i && b == j && d > c { c = d; } }
        k += 1;
    }
    c
}

/// Puts `L(i) + c <= L(j)` in `fs`, over a weaker one of the pair.
fn zone_put(fs: &mut Vec<GF>, i: u64, j: u64, c: i128) {
    if c < ZMIN || c >= LIM || i == j { return; }
    let mut k = 0;
    while k < fs.len()
        invariant k <= fs.len(),
        decreases fs.len() - k,
    {
        if let Some((a, b, d)) = zone_of(&fs[k]) {
            if a == i && b == j { if c > d { fs.set(k, zone_fact(i, j, c)); } return; }
        }
        k += 1;
    }
    fs.push(zone_fact(i, j, c));
}

fn clone_fs(fs: &Vec<GF>) -> Vec<GF> {
    let mut out: Vec<GF> = Vec::new();
    let mut k = 0;
    while k < fs.len()
        invariant k <= fs.len(),
        decreases fs.len() - k,
    { out.push(clone_gf(&fs[k])); k += 1; }
    out
}

/// The edge's zone (rank 0 in `rl`): one fact a pair of lengths, also where the windows give it.
fn zone_pass(e: &Edge, rl: &Vec<usize>) -> Vec<GF> {
    let mut fs: Vec<GF> = Vec::new();
    let mut k = 0;
    while k < e.rows.len() && k < rl.len()
        invariant k <= e.rows.len(),
        decreases e.rows.len() - k,
    {
        let r = &e.rows[k];
        let g = if rl[k] == 0 { ts_gcd(&r.ts) } else { 0 };
        if g > 0 {
            if let Some(ts) = var_of(&r.ts, g) {
                if let Some((i, j, c)) = zone_of(&GF { ts, c: cdiv(r.c, g) }) { zone_put(&mut fs, i, j, c); }
            }
        }
        k += 1;
    }
    fs
}

/// The zones of `g` (over `c`) and `f` (over `b`) joined: for each pair the weaker offset, stated even where one side
/// has it by its windows alone, since the next join may widen those.
fn zone_join(g: &GRel, c: &AbsState, f: &GRel, b: &AbsState, widen: bool) -> Vec<GF> {
    let mut out: Vec<GF> = Vec::new();
    let mut side: u8 = 0;
    while side < 2
        decreases 2 - side,
    {
        let x = if side == 0 { g } else { f };
        let mut k = 0;
        while k < x.fs.len()
            invariant k <= x.fs.len(), side < 2,
            decreases x.fs.len() - k,
        {
            if let Some((i, j, _)) = zone_of(&x.fs[k]) {
                let (p, q) = (zone_at(g, c, i, j), zone_at(f, b, i, j));
                if p <= q { zone_put(&mut out, i, j, p); } else if !widen { zone_put(&mut out, i, j, q); }
            }
            k += 1;
        }
        side += 1;
    }
    out
}

/// `x`'s place in `xs`.
fn ev_ix(xs: &Vec<(EV, i128)>, x: EV) -> Option<usize> {
    let mut k = 0;
    while k < xs.len()
        invariant k <= xs.len(),
        decreases xs.len() - k,
    {
        if eq_ev(xs[k].0, x) { return Some(k); }
        k += 1;
    }
    None
}

/// Adds to `f`, first, the facts `L(i) + c <= L(j)` that chains of at most four unit two-term `rows` give and `rows`
/// lacks: after a conditional jump the link of two lengths may go through registers a call overwrites
/// (hkdf_expand_into: `info.len() + 33 <= buf.len()` by a spill and `r9`).
fn view_links(rows: &Vec<Row>, n: usize, f: &mut GRel) {
    let mut i: usize = 0;
    while i < n && i < 16
        decreases n - i,
    {
        // `xs`: each `x` with the largest `c` found for `L(i) + c <= x`
        let mut xs: Vec<(EV, i128)> = Vec::new();
        xs.push((EV::Post(Var::L(i as u64)), 0));
        let mut round: u8 = 0;
        while round < 4
            invariant i < n,
            decreases 4 - round,
        {
            let mut nx: Vec<(EV, i128)> = Vec::new();
            let mut k = 0;
            while k < rows.len()
                invariant k <= rows.len(), i < n,
                decreases rows.len() - k,
            {
                let r = &rows[k];
                if r.ts.len() == 2 && -LIM < r.c && r.c < LIM && ((r.ts[0].1 == 1 && r.ts[1].1 == -1) || (r.ts[0].1 == -1 && r.ts[1].1 == 1)) {
                    let (x, y) = if r.ts[0].1 == 1 { (r.ts[0].0, r.ts[1].0) } else { (r.ts[1].0, r.ts[0].0) };
                    if let Some(z) = ev_ix(&xs, x) {
                        if z < xs.len() {
                            if let Some(c) = xs[z].1.checked_add(r.c) {
                                match ev_ix(&nx, y) {
                                    Some(w) => if w < nx.len() && nx[w].1 < c { nx.set(w, (y, c)); },
                                    None => nx.push((y, c)),
                                }
                            }
                        }
                    }
                }
                k += 1;
            }
            let mut k = 0;
            while k < nx.len()
                invariant k <= nx.len(), i < n,
                decreases nx.len() - k,
            {
                match ev_ix(&xs, nx[k].0) {
                    Some(w) => if w < xs.len() && xs[w].1 < nx[k].1 { xs.set(w, nx[k]); },
                    None => xs.push(nx[k]),
                }
                k += 1;
            }
            round += 1;
        }
        let mut k = 0;
        while k < xs.len()
            invariant k <= xs.len(), i < n,
            decreases xs.len() - k,
        {
            if let (EV::Post(Var::L(j)), c) = xs[k] {
                if j != i as u64 && -LIM < c && c < LIM {
                    zone_put(&mut f.fs, i as u64, j, c);
                }
            }
            k += 1;
        }
        i += 1;
    }
}

/// The facts an edge gives its successor `b`: its rows normalised, less those `b`'s windows give.
/// `fs` where a fact of three terms or more names no slot that holds a pointer at one offset, but its offset: the slot of a
/// spilled base dies with its frame, and `p + n - base <= len` with it (prod_eq's slice of its octets).
fn less_bases(fs: Vec<GF>, b: &AbsState) -> Vec<GF> {
    let mut out: Vec<GF> = Vec::new();
    let mut k = 0;
    while k < fs.len()
        invariant k <= fs.len(),
        decreases fs.len() - k,
    {
        let f = less_base(&fs[k], b);
        if !(f.ts.len() < fs[k].ts.len() && has_fact(&fs, &f.ts, f.c)) && !(fs[k].ts.len() >= 3 && has_fact(&out, &f.ts, f.c)) { out.push(f); }
        k += 1;
    }
    out
}

fn less_base(f: &GF, b: &AbsState) -> GF {
    let mut ts: Vec<(Var, i128)> = Vec::new();
    let mut c = f.c;
    let mut k = 0;
    while k < f.ts.len()
        invariant k <= f.ts.len(),
        decreases f.ts.len() - k,
    {
        let (v, a) = f.ts[k];
        let at: Option<i128> = match (v, av_in(b, v)) {
            (Var::S(_), Some(w)) => if f.ts.len() >= 3 && w.range.lo == w.range.hi {
                match w.kind { Kind::Ptr(Region::Len(_)) => None, Kind::Ptr(_) => match a.checked_mul(w.range.lo) { Some(p) => c.checked_add(p), None => None }, _ => None }
            } else { None },
            _ => None,
        };
        match at { Some(x) => { c = x; }, None => { ts.push((v, a)); } }
        k += 1;
    }
    if ts.len() == 0 || !(-LIM < c && c < LIM) { return clone_gf(f); }
    GF { ts, c }
}

/// The equalities `sum_pass` keeps, two facts each.
const SUMS: usize = 2;

/// Adds both rows of the first `SUMS` equalities over three or four variables that name a pointer register: where
/// the next write goes (memset's `rdi + tail = dst + n`, lost at `FCAP` as one of the longest rows).
fn sum_pass(e: &Edge, fs: &mut Vec<GF>) {
    let mut n: usize = 0;
    let mut k = 0;
    while k < e.rows.len() && n < 2 * SUMS
        invariant k <= e.rows.len(), n <= k,
        decreases e.rows.len() - k,
    {
        let r = &e.rows[k];
        if (r.ts.len() == 3 || r.ts.len() == 4) && names_ptr(&r.ts, &e.nb) {
            let mut z = 0;
            while z < e.rows.len() && !(e.rows[z].ts.len() == r.ts.len() && opposite(r, &e.rows[z]))
                invariant z <= e.rows.len(),
                decreases e.rows.len() - z,
            { z += 1; }
            if z < e.rows.len() {
                if let Some(ts) = var_of(&r.ts, 1) { if !has_fact(fs, &ts, r.c) { fs.push(GF { ts, c: r.c }); n += 1; } }
            }
        }
        k += 1;
    }
}

fn names_ptr(ts: &Vec<(EV, i128)>, b: &AbsState) -> bool {
    if b.gpr.len() != 16 { return false; }
    let mut k = 0;
    while k < ts.len()
        invariant k <= ts.len(), b.gpr.len() == 16,
        decreases ts.len() - k,
    {
        if let EV::Post(Var::G(x)) = ts[k].0 { match b.gpr[gi(x) as usize].kind { Kind::Ptr(Region::Len(_)) | Kind::Num => {}, _ => return true } }
        k += 1;
    }
    false
}

/// Adds the edge's definitions to `fs`: the two-variable equalities, both rows of each (a class member by its name, a
/// length by its element count). `star` leaves at most one a variable and scale.
fn def_pass(e: &Edge, fs: &mut Vec<GF>) {
    let mut k = 0;
    while k < e.rows.len()
        invariant k <= e.rows.len(),
        decreases e.rows.len() - k,
    {
        let r = &e.rows[k];
        if r.ts.len() == 2 && !len_pair(&r.ts) {
            let mut z = 0;
            while z < e.rows.len() && !(e.rows[z].ts.len() == 2 && opposite(r, &e.rows[z]))
                invariant z <= e.rows.len(),
                decreases e.rows.len() - z,
            { z += 1; }
            if z < e.rows.len() {
                if let Some(ts) = var_of(&r.ts, 1) { if !has_fact(fs, &ts, r.c) { fs.push(GF { ts, c: r.c }); } }
            }
        }
        k += 1;
    }
}

/// Adds each variable's bounds the windows do not give, beside the tightest one the later passes keep (`few_bounds` caps them): a loop's
/// exit bound creeps (`n <= 163`, 164, ..) until widening drops it, and `n <= 512` must still be there then.
fn weak_pass(e: &Edge, bw: &Vec<Row>, fs: &mut Vec<GF>) {
    let mut k = 0;
    while k < e.rows.len()
        invariant k <= e.rows.len(),
        decreases e.rows.len() - k,
    {
        let r = &e.rows[k];
        let g = ts_gcd(&r.ts);
        if r.ts.len() == 1 && g > 0 {
            let c = cdiv(r.c, g);
            if let Some(ts) = var_of(&r.ts, g) {
                if !dominated(bw, &post_of(&ts), c) && !has_same(fs, &ts, c) { fs.push(GF { ts, c }); }
            }
        }
        k += 1;
    }
}

/// Adds, for each equality `±x ± y + c = 0` of `fs[..nd]`, the bound `x`'s window gives `y` where `y`'s own is weaker:
/// a compare narrows one name's window (`cmp $33, rbx`), and the facts speak of the class by another.
fn window_pass(bw: &Vec<Row>, nd: usize, fs: &mut Vec<GF>) {
    let mut k = 0;
    while k < nd && k < fs.len()
        decreases nd - k,
    {
        if fs[k].ts.len() == 2 && unit(fs[k].ts[0].1) && fs[k].ts[1].1 == -fs[k].ts[0].1 && zone_of(&fs[k]).is_none() {
            // `a·x - a·y + c <= 0`: `a·x <= a·y - c`, so `y`'s end on `a`'s side bounds `x` there
            let (x, y, a, c) = (fs[k].ts[0].0, fs[k].ts[1].0, fs[k].ts[0].1, fs[k].c);
            let mut side: u8 = 0;
            while side < 2
                decreases 2 - side,
            {
                let (x, y, a) = if side == 0 { (x, y, a) } else { (y, x, if a == 1 { -1i128 } else { 1i128 }) };
                if let Some(h) = end_of(bw, EV::Post(y), a == 1) {
                    if -LIM < h && h < LIM && -LIM < c && c < LIM {
                        let mut ts: Vec<(Var, i128)> = Vec::new();
                        ts.push((x, a));
                        let b = c - (if a == 1 { h } else { -h });
                        if !dominated(bw, &post_of(&ts), b) && !has_fact(fs, &ts, b) { fs.push(GF { ts, c: b }); }
                    }
                }
                side += 1;
            }
        }
        k += 1;
    }
}

/// `fs` has the bound `ts + c <= 0` itself (`has_fact` also counts a tighter one).
fn has_same(fs: &Vec<GF>, ts: &Vec<(Var, i128)>, c: i128) -> bool {
    let mut k = 0;
    while k < fs.len()
        invariant k <= fs.len(),
        decreases fs.len() - k,
    {
        if fs[k].c == c && same_vt(&fs[k].ts, ts) { return true; }
        k += 1;
    }
    false
}

/// `fs` with only the tightest and the three weakest of each variable's bounds on a side.
fn few_bounds(fs: &Vec<GF>) -> Vec<GF> {
    let mut out: Vec<GF> = Vec::new();
    let mut k = 0;
    while k < fs.len()
        invariant k <= fs.len(),
        decreases fs.len() - k,
    {
        let f = &fs[k];
        let (mut up, mut dn) = (false, 0usize);
        if f.ts.len() == 1 {
            let mut z = 0;
            while z < fs.len()
                invariant z <= fs.len(),
                decreases fs.len() - z,
            {
                if same_vt(&fs[z].ts, &f.ts) {
                    if fs[z].c > f.c { up = true; } else if fs[z].c < f.c && dn < 3 { dn += 1; }
                }
                z += 1;
            }
        }
        if !(up && dn >= 3) { out.push(clone_gf(f)); }
        k += 1;
    }
    out
}

/// `y` is `x` negated.
fn opposite(x: &Row, y: &Row) -> bool {
    x.c.checked_add(y.c) == Some(0) && match ev_comb(&x.ts, 1, &y.ts, 1) { Some(t) => t.len() == 0, None => false }
}

fn facts_of(e: &Edge, bw: &Vec<Row>) -> GRel {
    let mut fs: Vec<GF>;
    // each row's rank once (INF-6), 3 for a row with no variable; `r0` the rows in their own order (rank 0)
    let mut rk: Vec<usize> = Vec::new();
    let mut r0: Vec<usize> = Vec::new();
    // the rows over view lengths alone, first at every cap: no step can end one, and each is hard to find again
    let mut rl: Vec<usize> = Vec::new();
    let mut k = 0;
    while k < e.rows.len()
        invariant k <= e.rows.len(), rk.len() == k, r0.len() == k, rl.len() == k,
        decreases e.rows.len() - k,
    {
        let g = ts_gcd(&e.rows[k].ts);
        rl.push(if g > 0 && len_pair(&e.rows[k].ts) { 0 } else { 3 });
        rk.push(if g > 0 { fact_rank(&e.rows[k].ts, g, e.rows[k].c) } else { 3 });
        r0.push(if g > 0 { 0 } else { 3 });
        k += 1;
    }
    // a box-implied row over a point window stays while it fits: the first visit of a loop head has point windows,
    // and the join with the next visit needs its link (der_shape_into; RCA 2026-12-19-ctasm-boxed-join)
    let mut zs = zone_pass(e, &rl);
    def_pass(e, &mut zs);
    sum_pass(e, &mut zs);
    let nd = zs.len();
    weak_pass(e, bw, &mut zs);
    window_pass(bw, nd, &mut zs);
    // the zone, the definitions and the weak bounds are bounded by the views and the live variables: `FCAP` is for the rest
    let cap = if zs.len() < usize::MAX - FCAP { zs.len() + FCAP } else { FCAP };
    fs = clone_fs(&zs);
    facts_pass(e, bw, &r0, &mut fs, cap, usize::MAX, false, false);
    if fs.len() >= cap {
        fs = clone_fs(&zs);
        facts_pass(e, bw, &r0, &mut fs, cap, usize::MAX, true, false);
    }
    if fs.len() >= cap {
        // INF-4: at the cap, unit two-term facts first, then other two-term ones, then the rest, so `FCAP` drops the
        // denser and scaled combinations a projection makes, not the bounds and equalities they came from
        // (open_ct_into: `offset + 16 <= len` and `rdx = slot` lost on the way to encrypt_rk); NUMB5: and at most
        // SLOPES rows per set of variables. Below the cap the rows keep their order (the `elem_pair_loop` witness
        // needs it). Rows the windows give (`-16·i - p <= 0`), or two kept
        // rows (`loose`), come last, with what room is left.
        fs = zs;
        facts_pass(e, bw, &rk, &mut fs, cap, SLOPES, true, true);
        facts_pass(e, bw, &rk, &mut fs, cap, SLOPES, true, false);
    }
    let mut cs: Vec<GC> = Vec::new();
    let mut k = 0;
    while k < e.crs.len()
        invariant k <= e.crs.len(),
        decreases e.crs.len() - k,
    {
        let r = &e.crs[k];
        if r.t >= 1 && r.t <= 64 {
            match var_of(&r.ts, 1) {
                Some(ts) => {
                    let m = p2(r.t);
                    let rr = r.r % m;
                    let rr = if rr < 0 { rr + m } else { rr };
                    let (ts, rr) = canon_c(ts, rr, m);
                    if ts.len() > 0 && !has_cong(&cs, &GC { ts: clone_vt(&ts), t: r.t, r: rr }) {
                        // one on three terms or more that the ones before give is no news: a loop would gather their sums
                        let g = GC { ts, t: r.t, r: rr };
                        let mut fuel: u64 = 2_000;
                        if g.ts.len() <= 2 || !cent(&cs, &g, &mut fuel) { cs.push(g); }
                    }
                },
                None => {},
            }
        }
        k += 1;
    }
    let mut fs = few_bounds(&less_bases(fs, &e.nb));
    borrow_fact(&e.nb, &e.rows, &e.rows, &mut fs);
    GRel { fs, cs }
}

/// BORROW (`gdom_bor`): before a `jb` on `sub y, x` (`b`'s flags), the fact `x + y >= 0` that gives the difference its
/// sign, where `r1` and `r2` both give it. It is of use only over the two registers the `sub` names, while a join
/// restates it over the names it keeps, so it is added after the others.
fn borrow_fact(b: &AbsState, r1: &Vec<Row>, r2: &Vec<Row>, fs: &mut Vec<GF>) {
    if let Some(CmpFact::Car { a: x, b: Opnd::Reg(y), sub: true }) = b.cmp {
        if gi(x) == gi(y) || b.gpr.len() != 16 || crate::rel_ref::uvl_x(b.gpr[gi(x) as usize]) { return; }
        let mut ts: Vec<(Var, i128)> = Vec::new();
        ts.push((Var::G(x), -1));
        ts.push((Var::G(y), -1));
        if !has_fact(fs, &ts, 0) && gives(r1, &ts) && gives(r2, &ts) { fs.push(GF { ts, c: 0 }); }
    }
}

/// `rows` give `ts <= 0`, by one row or a short chain.
fn gives(rows: &Vec<Row>, ts: &Vec<(Var, i128)>) -> bool {
    let mut fuel: u64 = 20_000;
    let et = post_of(ts);
    wit(rows, &et, 0, WCAP, &mut fuel).is_some() || chain(rows, &et, 0, 3, &mut fuel).is_some()
}

/// `x` and `y` have the same terms, in any order (each names a variable once).
fn same_vt(x: &Vec<(Var, i128)>, y: &Vec<(Var, i128)>) -> bool {
    if x.len() != y.len() { return false; }
    let mut k = 0;
    while k < x.len()
        invariant k <= x.len(),
        decreases x.len() - k,
    {
        let mut hit = false;
        let mut z = 0;
        while z < y.len() && !hit
            invariant z <= y.len(), k < x.len(),
            decreases y.len() - z,
        {
            hit = x[k].1 == y[z].1 && crate::rel_x::eq_var(x[k].0, y[z].0);
            z += 1;
        }
        if !hit { return false; }
        k += 1;
    }
    true
}

/// `fs` holds `ts` with a constant at least `c` (a fact at least as strong).
fn has_fact(fs: &Vec<GF>, ts: &Vec<(Var, i128)>, c: i128) -> bool {
    let mut k = 0;
    while k < fs.len()
        invariant k <= fs.len(),
        decreases fs.len() - k,
    {
        if same_vt(&fs[k].ts, ts) && fs[k].c >= c { return true; }
        k += 1;
    }
    false
}

/// Each fact and congruence of `a` is one of `b`'s or weaker (`has_fact`, `has_cong`).
fn gsub(a: &GRel, b: &GRel) -> bool {
    let mut k = 0;
    while k < a.fs.len()
        invariant k <= a.fs.len(),
        decreases a.fs.len() - k,
    {
        if !has_fact(&b.fs, &a.fs[k].ts, a.fs[k].c) { return false; }
        k += 1;
    }
    let mut k = 0;
    while k < a.cs.len()
        invariant k <= a.cs.len(),
        decreases a.cs.len() - k,
    {
        if !has_cong(&b.cs, &a.cs[k]) { return false; }
        k += 1;
    }
    true
}

/// `cs` has a congruence on `c`'s terms at least as fine with the same residue.
fn has_cong(cs: &Vec<GC>, c: &GC) -> bool {
    let mut k = 0;
    while k < cs.len()
        invariant k <= cs.len(),
        decreases cs.len() - k,
    {
        if eq_vt(&cs[k].ts, &c.ts) && cs[k].t >= c.t && c.t <= 64 {
            let m = p2(c.t);
            let x = cs[k].r % m;
            let y = c.r % m;
            if x == y { return true; }
        }
        k += 1;
    }
    false
}

// ---- span facts ----

/// The memory operand of `o`.
fn mem_of(o: Opnd, out: &mut Vec<Mem>) { match o { Opnd::Mem(m) => out.push(m), _ => {} } }

/// The memory operands an instruction accesses.
fn mems(i: Instr) -> Vec<Mem> {
    let mut out: Vec<Mem> = Vec::new();
    match i {
        Instr::Alu { dst, src, .. } => { mem_of(dst, &mut out); mem_of(src, &mut out); },
        Instr::Mov { dst, src, .. } => { mem_of(dst, &mut out); mem_of(src, &mut out); },
        Instr::Sse { dst, src, .. } => { mem_of(dst, &mut out); mem_of(src, &mut out); },
        Instr::Movx { src, .. } => mem_of(src, &mut out),
        Instr::MulDiv { src, .. } => mem_of(src, &mut out),
        Instr::Imul { src, .. } => mem_of(src, &mut out),
        Instr::Cmov { src, .. } => mem_of(src, &mut out),
        Instr::Push { src } => mem_of(src, &mut out),
        Instr::Sh { dst, .. } => mem_of(dst, &mut out),
        Instr::Shd { dst, .. } => mem_of(dst, &mut out),
        Instr::Un { dst, .. } => mem_of(dst, &mut out),
        Instr::Setcc { dst, .. } => mem_of(dst, &mut out),
        Instr::Pop { dst } => mem_of(dst, &mut out),
        Instr::Bit { dst, bit, .. } => { mem_of(dst, &mut out); mem_of(bit, &mut out); },
        Instr::Xchg { a, .. } => mem_of(a, &mut out),
        _ => {},
    }
    out
}

/// Adds `f` to `c`'s NUM facts and, padded as `gdom_cert::fact_lf`, to `g`.
fn add_span(c: &mut AbsState, g: &mut GRel, f: Fact) {
    let mut ts: Vec<(Var, i128)> = Vec::new();
    ts.push((f.t0.v, f.t0.a as i128));
    ts.push((f.t1.v, f.t1.a as i128));
    ts.push((f.t2.v, f.t2.a as i128));
    let mut k = 0;
    while k < g.fs.len()
        invariant k <= g.fs.len(),
        decreases g.fs.len() - k,
    {
        if eq_vt(&g.fs[k].ts, &ts) && g.fs[k].c == f.c { break; }
        k += 1;
    }
    if k == g.fs.len() { g.fs.push(GF { ts, c: f.c }); }
    c.rel.facts.push(f);
}

/// `rows` with each two- or three-term congruence `ts ≡ r (mod 2^64)` of `g` that its terms' windows hold within one
/// period as its equality (both rows): a join keeps b64's `rdi - r8 ≡ 1` but not `rdi = r8 + 1`, which the edges'
/// snaps (`jsnap`) give back.
fn cong_rows(rows: Vec<Row>, g: &GRel) -> Vec<Row> {
    let mut out = rows;
    let mut k = 0;
    while k < g.cs.len() && k < 32
        invariant k <= g.cs.len(),
        decreases g.cs.len() - k,
    {
        let x = &g.cs[k];
        let ts = post_of(&x.ts);
        if x.t == 64 && ts.len() >= 2 && ts.len() <= 3 && -LIM < x.r && x.r < LIM {
            match (sum_bound(&out, &ts, true), sum_bound(&out, &ts, false)) {
                (Some((hi, lh, eh)), Some((lo, ll, el))) => if -LIM < hi && hi < LIM && -LIM < lo && lo < LIM {
                    let m = p2(64);
                    let dh = (hi - x.r) % m;
                    let dh = if dh < 0 { dh + m } else { dh };
                    let dl = (x.r - lo) % m;
                    let dl = if dl < 0 { dl + m } else { dl };
                    let (hi2, lo2) = (hi - dh, lo + dl);
                    if lo2 <= hi2 && -CLIM < hi2 && hi2 < CLIM && -CLIM < lo2 && lo2 < CLIM {
                        match ev_comb(&ts, -1, &ts, 0) {
                            Some(nts) => {
                                out.push(Row { ts: clone_ts(&ts), c: -hi2, li: lh, le: eh });
                                out.push(Row { ts: nts, c: lo2, li: ll, le: el });
                            },
                            None => {},
                        }
                    }
                },
                _ => {},
            }
        }
        k += 1;
    }
    out
}

/// The strongest span fact of `cand` (strongest first) that `rows` entail.
fn first_ent(rows: &Vec<Row>, cand: &Vec<Fact>, fuel: &mut u64) -> Option<Fact> {
    let mut k = 0;
    while k < cand.len()
        invariant k <= cand.len(),
        decreases cand.len() - k,
    {
        let f = cand[k];
        if ent(rows, &GF { ts: gf_ts(f), c: f.c }, fuel) { return Some(f); }
        k += 1;
    }
    // the chain search, when FM finds none: the weakest candidate first, since none holds if it does not
    if cand.len() == 0 || !ent_chain(rows, &GF { ts: gf_ts(cand[cand.len() - 1]), c: cand[cand.len() - 1].c }, fuel) { return None; }
    let mut k = 0;
    while k < cand.len()
        invariant k <= cand.len(),
        decreases cand.len() - k,
    {
        if ent_chain(rows, &GF { ts: gf_ts(cand[k]), c: cand[k].c }, fuel) { return Some(cand[k]); }
        k += 1;
    }
    None
}

/// A NUM fact's terms (zero terms kept; `post_of` drops them).
fn gf_ts(f: Fact) -> Vec<(Var, i128)> {
    let mut ts: Vec<(Var, i128)> = Vec::new();
    ts.push((f.t0.v, f.t0.a as i128));
    ts.push((f.t1.v, f.t1.a as i128));
    ts.push((f.t2.v, f.t2.a as i128));
    ts
}

/// `x` is `y`, or a fact of `g` is `x - y <= 0` (a `mov` leaves the count's facts on its source).
fn at_most(g: &GRel, x: Var, y: Var) -> bool {
    if eq_var(x, y) { return true; }
    let mut k = 0;
    while k < g.fs.len()
        invariant k <= g.fs.len(),
        decreases g.fs.len() - k,
    {
        let t = &g.fs[k].ts;
        if t.len() == 2 && g.fs[k].c == 0 {
            if t[0].1 == 1 && t[1].1 == -1 && eq_var(t[0].0, x) && eq_var(t[1].0, y) { return true; }
            if t[0].1 == -1 && t[1].1 == 1 && eq_var(t[1].0, x) && eq_var(t[0].0, y) { return true; }
        }
        k += 1;
    }
    false
}

/// The strongest fact `pr + eb*rcx + k <= 0` that a fact of `g` over them (or a variable at least one of them,
/// `at_most`) gives with its other terms at their windows' least values, if it ends the span under the windows' own end (rule REP-END).
fn rep_fact(c: &AbsState, g: &GRel, pr: Gpr, eb: u8) -> Option<Fact> {
    if c.gpr.len() != 16 { return None; }
    let (p, n) = (c.gpr[gx(pr)].range, c.gpr[1].range);
    let mut best = match n.hi.checked_mul(eb as i128) { Some(m) => match p.hi.checked_add(m) { Some(h) => h, None => return None }, None => return None };
    let mut got = false;
    let mut k = 0;
    while k < g.fs.len()
        invariant k <= g.fs.len(), c.gpr.len() == 16,
        decreases g.fs.len() - k,
    {
        let x = &g.fs[k];
        let mut z: Option<i128> = Some(x.c);
        let (mut a, mut b) = (0i128, 0i128);
        let mut q = 0;
        while q < x.ts.len()
            invariant q <= x.ts.len(), c.gpr.len() == 16,
            decreases x.ts.len() - q,
        {
            let (v, m) = x.ts[q];
            if a == 0 && m == 1 && at_most(g, Var::G(pr), v) { a = 1; }
            else if b == 0 && m == eb as i128 && at_most(g, Var::G(Gpr::Rcx), v) { b = 1; }
            else if m != 0 {
                let w = match v {
                    Var::G(r) => Some(c.gpr[gx(r)].range),
                    Var::S(o) => match crate::taint_ops::slot_at_x(&c.stk, o) { Some(s) => Some(s.range), None => None },
                    Var::L(_) => None,
                };
                z = match (z, w) {
                    (Some(z), Some(w)) => match m.checked_mul(if m > 0 { w.lo } else { w.hi }) { Some(y) => z.checked_add(y), None => None },
                    _ => None,
                };
            }
            q += 1;
        }
        if let Some(z) = z {
            if a == 1 && b == 1 && z > i128::MIN && -z < best { best = -z; got = true; }
        }
        k += 1;
    }
    if !got || best <= -0x1_0000_0000_0000_0000 || best >= 0x1_0000_0000_0000_0000 { return None; }
    Some(Fact { t0: Term { v: Var::G(pr), a: 1 }, t1: Term { v: Var::G(Gpr::Rcx), a: eb as i64 }, t2: Term { v: Var::G(pr), a: 0 }, c: -best })
}

/// The span facts entry `(pc, c, g)`'s instruction needs and its facts entail, added (`c.rel` is rebuilt from them).
fn mirror(img: &Image, seed: &Seed, d: u64, pc: u64, c: &mut AbsState, g: &mut GRel, fuel: &mut u64) {
    c.rel = none();
    let (i, n) = match insn_at_x(img, pc) { Some(x) => x, None => return };
    if n as u64 > u64::MAX - pc || !wf_x(c) || !ranges_ok_x(c) { return; }
    let next = pc + n as u64;
    let rows = cong_rows(cat_rows(&rows_of(g), &wins(c)), g);
    let ms = mems(i);
    let mut k = 0;
    while k < ms.len()
        invariant k <= ms.len(),
        decreases ms.len() - k,
    {
        let m = ms[k];
        if !wf_x(c) || !ranges_ok_x(c) { return; }
        if acc_x(img, seed, d, c, m, next, 16, false).is_none() {
            match m.base {
                Some(b) => if !m.rip && c.gpr.len() == 16 {
                    let r = match c.gpr[crate::infer_call::gx(b)].kind { Kind::Ptr(r) => r, _ => Region::Image };
                    if rel_reg(r) {
                        let mut cand: Vec<Fact> = Vec::new();
                        let mut z: i128 = 16;
                        while z >= 1
                            invariant z <= 16,
                            decreases z,
                        {
                            cand.push(span_fact_x(seed, r, b, m.index, m.scale, m.disp as i128 + z));
                            z = z / 2;
                        }
                        match first_ent(&rows, &cand, fuel) { Some(f) => add_span(c, g, f), None => {} }
                        // the lower bound, when the windows leave it open (`span_lo_fact`)
                        if -0x1_0000_0000_0000_0000 <= m.disp as i128 && m.disp as i128 <= 0x1_0000_0000_0000_0000 {
                            let mut lc: Vec<Fact> = Vec::new();
                            lc.push(crate::span_rel_x::span_lo_fact_x(d, r, b, m.index, m.scale, m.disp as i128));
                            match first_ent(&rows, &lc, fuel) { Some(f) => add_span(c, g, f), None => {} }
                        }
                    }
                },
                None => {},
            }
        }
        k += 1;
    }
    let reps: Vec<(Gpr, u8)> = match i {
        Instr::RepMovs { w } => { let mut v = Vec::new(); v.push((Gpr::Rdi, wb(w))); v.push((Gpr::Rsi, wb(w))); v },
        Instr::RepStos { w } => { let mut v = Vec::new(); v.push((Gpr::Rdi, wb(w))); v },
        _ => Vec::new(),
    };
    let mut k = 0;
    while k < reps.len()
        invariant k <= reps.len(),
        decreases reps.len() - k,
    {
        let (pr, eb) = reps[k];
        if c.gpr.len() == 16 {
            match c.gpr[crate::infer_call::gx(pr)].kind {
                Kind::Ptr(r) => {
                    if rel_reg(r) {
                        let mut cand: Vec<Fact> = Vec::new();
                        cand.push(span_fact_x(seed, r, pr, Some(Gpr::Rcx), eb, 0));
                        match first_ent(&rows, &cand, fuel) { Some(f) => add_span(c, g, f), None => {} }
                        // REP-END: the end the facts give, when under the windows' (`judge_sse::rep_end`)
                        if let Some(f) = rep_fact(c, g, pr, eb) {
                            if ent(&rows, &GF { ts: gf_ts(f), c: f.c }, fuel) { add_span(c, g, f); }
                        }
                    }
                },
                _ => {},
            }
        }
        k += 1;
    }
    mirror_aff(img, seed, d, pc, n as u64, i, &rows, c, g, fuel);
}

/// §16 L5 by entailment: `i`'s affine write, when its windows leave a no-wrap bound of `exr` open, gets that bound as a
/// fact of the entry when `rows` entail it (the cert's Farkas witnesses then carry it, and `p_xfer` reads it).
fn mirror_aff(img: &Image, seed: &Seed, d: u64, pc: u64, n: u64, i: Instr, rows: &Vec<Row>, c: &mut AbsState, g: &mut GRel, fuel: &mut u64) {
    let (r, x) = match (crate::rel_alu::wd_x(i), crate::rel_alu::aff_x(i)) { (Some(r), Some(x)) => (r, x), _ => return };
    if c.gpr.len() != 16 || pc > u64::MAX - n || !ranges_ok_x(c) { return; }
    if !(-0x1_0000 <= x.sy && x.sy <= 0x1_0000 && -0x1_0000 <= x.sz && x.sz <= 0x1_0000
        && -0x1_0000_0000_0000_0000_0000i128 < x.c && x.c < 0x1_0000_0000_0000_0000_0000i128) { return; }
    let mut k = 0;
    while k < 2
        invariant k <= 2, pc <= u64::MAX - n,
        decreases 2 - k,
    {
        if c.gpr.len() != 16 || !ranges_ok_x(c) { return; }
        let succ = match post_x(img, seed, d, i, pc, n, c) { Some(v) => v, None => return };
        if succ.len() != 1 || succ[0].1.gpr.len() != 16 { return; }
        let b = &succ[0].1;
        if crate::rel_alu::ex_x(c, b, r, x) || crate::rel_alu::exr_x(c, b, r, x) { return; }
        let (wl, wh) = match crate::rel_alu::wins_x(c, b, r, x) { Some(w) => w, None => return };
        let lo = b.gpr[gx(r)].range.lo;
        if !(-0x2_0000_0000_0000_0000i128 < lo && lo < 0x2_0000_0000_0000_0000i128) { return; }
        // only the bound the windows leave open gets a fact
        if (k == 0 && wl) || (k == 1 && wh) { k += 1; continue; }
        let f = if k == 0 { crate::rel_alu::lo_fact_x(x, lo) } else { crate::rel_alu::hi_fact_x(x, lo) };
        let mut ts: Vec<(Var, i128)> = Vec::new();
        ts.push((f.t0.v, f.t0.a as i128));
        ts.push((f.t1.v, f.t1.a as i128));
        ts.push((f.t2.v, f.t2.a as i128));
        if ent(rows, &GF { ts, c: f.c }, fuel) { add_span(c, g, f); }
        k += 1;
    }
}

fn rel_reg(r: Region) -> bool { match r { Region::Stack => true, Region::View(_) => true, _ => false } }

fn wb(w: Width) -> u8 { match w { Width::W1 => 1, Width::W2 => 2, Width::W4 => 4, Width::W8 => 8, Width::W16 => 16 } }

// ---- the fixpoint ----

/// The entries, their facts, the worklist, the threshold cache and the fuel of the facts.
pub struct GSt { pub at: Vec<(u64, AbsState)>, pub gs: Vec<GRel>, pub work: Vec<(u64, AbsState, GRel)>, pub cache: Vec<(u64, Vec<i128>)>, pub fuel: u64,
    pub caps: bool, pub used: bool }

/// Each variable `rows`' equalities name, as `(x, y, c)`: `x = y + c`, `y` the longest-lived of its class (`y` itself
/// too, with `c = 0`).
fn classes(rows: &Vec<Row>) -> Vec<(Var, Var, i128)> {
    let mut out: Vec<(Var, Var, i128)> = Vec::new();
    let es = eq_pairs(rows);
    let mut k = 0;
    while k < es.len()
        invariant k <= es.len(),
        decreases es.len() - k,
    {
        let (x, y, c, _, _) = es[k];
        if class_of(&out, x).is_none() { out.push((x, x, 0)); }
        if class_of(&out, y).is_none() { out.push((y, y, 0)); }
        if let (Some((rx, cx)), Some((ry, cy))) = (class_of(&out, x), class_of(&out, y)) {
            // `rx + cx = ry + cy + c`
            let d = match cy.checked_add(c) { Some(t) => t.checked_sub(cx), None => None };
            if let Some(d) = d {
                if !crate::rel_x::eq_var(rx, ry) && sm(d) {
                    if longer(ry, rx) { reroot(&mut out, rx, ry, d); } else if let Some(m) = (0i128).checked_sub(d) { reroot(&mut out, ry, rx, m); }
                }
            }
        }
        k += 1;
    }
    out
}

fn class_of(cl: &Vec<(Var, Var, i128)>, x: Var) -> Option<(Var, i128)> {
    let mut k = 0;
    while k < cl.len()
        invariant k <= cl.len(),
        decreases cl.len() - k,
    {
        if crate::rel_x::eq_var(cl[k].0, x) { return Some((cl[k].1, cl[k].2)); }
        k += 1;
    }
    None
}

/// The members of `y`'s class put under `z`, where `y = z + d`.
fn reroot(cl: &mut Vec<(Var, Var, i128)>, y: Var, z: Var, d: i128) {
    let mut k = 0;
    while k < cl.len()
        invariant k <= cl.len(),
        decreases cl.len() - k,
    {
        let (x, r, c) = cl[k];
        if crate::rel_x::eq_var(r, y) {
            if let Some(e) = c.checked_add(d) { cl.set(k, (x, z, e)); }
        }
        k += 1;
    }
}

/// The classes both sides hold, each member by its longest-lived name: `x` and `y` stay equal where both sides have
/// them in one class at one distance. Exact, and it needs no widening: a class can only split, at most once a member.
fn class_join(cg: &Vec<(Var, Var, i128)>, cf: &Vec<(Var, Var, i128)>) -> Vec<(Var, Var, i128)> {
    let mut out: Vec<(Var, Var, i128)> = Vec::new();
    let mut k = 0;
    while k < cg.len()
        invariant k <= cg.len(),
        decreases cg.len() - k,
    {
        let (x, r, c) = cg[k];
        if let Some((r2, c2)) = class_of(cf, x) {
            let mut best: (Var, i128) = (x, 0);
            let mut q = 0;
            while q < cg.len()
                invariant q <= cg.len(),
                decreases cg.len() - q,
            {
                let (y, s, d) = cg[q];
                if crate::rel_x::eq_var(r, s) && longer(y, best.0) {
                    if let Some((s2, d2)) = class_of(cf, y) {
                        if crate::rel_x::eq_var(r2, s2) {
                            if let (Some(u), Some(v)) = (c.checked_sub(d), c2.checked_sub(d2)) { if u == v { best = (y, u); } }
                        }
                    }
                }
                q += 1;
            }
            out.push((x, best.0, best.1));
        }
        k += 1;
    }
    out
}

/// `f` with each variable written by its class's name in `cl`; None if that leaves nothing or overflows.
fn restate(f: &GF, cl: &Vec<(Var, Var, i128)>) -> Option<GF> {
    let mut ts: Vec<(EV, i128)> = Vec::new();
    let mut c = f.c;
    let mut k = 0;
    while k < f.ts.len()
        invariant k <= f.ts.len(),
        decreases f.ts.len() - k,
    {
        let (x, a) = f.ts[k];
        let (y, d) = match class_of(cl, x) { Some(p) => p, None => (x, 0) };
        let mut one: Vec<(EV, i128)> = Vec::new();
        one.push((EV::Post(y), a));
        ts = match ev_comb(&ts, 1, &one, 1) { Some(t) => t, None => return None };
        c = match a.checked_mul(d) { Some(p) => match c.checked_add(p) { Some(q) => q, None => return None }, None => return None };
        k += 1;
    }
    if ts.len() == 0 { return None; }
    match var_of(&ts, 1) { Some(ts) => Some(GF { ts, c }), None => None }
}

/// `f`, written over the names of `cl` (`rows`' classes), is one of `rows` or weaker: no search.
fn by_class(rows: &Vec<Row>, cl: &Vec<(Var, Var, i128)>, f: &GF) -> bool {
    match restate(f, cl) {
        Some(h) => dominated(rows, &post_of(&h.ts), h.c),
        // a fact inside one class restates to a constant
        None => match f.ts.len() {
            2 => match (class_of(cl, f.ts[0].0), class_of(cl, f.ts[1].0)) {
                // `a (y + d0) - a (y + d1) + c <= 0`
                (Some((y, d0)), Some((z, d1))) => crate::rel_x::eq_var(y, z) && f.ts[0].1.checked_add(f.ts[1].1) == Some(0)
                    && match d0.checked_sub(d1) { Some(dd) => match f.ts[0].1.checked_mul(dd) { Some(p) => match p.checked_add(f.c) { Some(q) => q <= 0, None => false }, None => false }, None => false },
                _ => false,
            },
            _ => false,
        },
    }
}

/// The names `x` may take in the join, `(y, d)` with `x = y + d`, at most 4: for each class of `cj` that shares a member
/// with `x`'s class of `cg`, its name, then each member no class of `cj` holds (a class down to one variable: the bound
/// `s >= 1` with `r = s + 1` is `r >= 2` where the join has lost the slot `s`). Only names that mean the same on both
/// sides (`c`, `b`) and in the join `j`. `x` itself where there is none.
fn names(x: Var, cg: &Vec<(Var, Var, i128)>, cj: &Vec<(Var, Var, i128)>, c: &AbsState, b: &AbsState, j: &AbsState) -> Vec<(Var, i128)>
    requires c.gpr.len() == 16, b.gpr.len() == 16, j.gpr.len() == 16,
{
    let mut out: Vec<(Var, i128)> = Vec::new();
    if let Some((r, c0)) = class_of(cg, x) {
        let mut lone = false;
        let mut round: u8 = 0;
        while round < 2
            invariant c.gpr.len() == 16, b.gpr.len() == 16, j.gpr.len() == 16,
            decreases 2 - round,
        {
            let mut k = 0;
            while k < cg.len() && out.len() < 4
                invariant k <= cg.len(), c.gpr.len() == 16, b.gpr.len() == 16, j.gpr.len() == 16,
                decreases cg.len() - k,
            {
                let (y, s, d) = cg[k];
                if crate::rel_x::eq_var(r, s) {
                    let (n, e, one) = match class_of(cj, y) { Some((n, e)) => (n, e, false), None => (y, 0, true) };
                    if one == lone && !has_name(&out, n) && means(n, c, b, j) {
                        // `x = r + c0`, `y = r + d`, `y = n + e`
                        if let Some(z) = c0.checked_sub(d) { if let Some(z) = z.checked_add(e) { out.push((n, z)); } }
                    }
                }
                k += 1;
            }
            lone = true;
            round += 1;
        }
    }
    if out.len() == 0 { out.push((x, 0)); }
    out
}

fn has_name(v: &Vec<(Var, i128)>, x: Var) -> bool {
    let mut k = 0;
    while k < v.len()
        invariant k <= v.len(),
        decreases v.len() - k,
    {
        if crate::rel_x::eq_var(v[k].0, x) { return true; }
        k += 1;
    }
    false
}

/// `x` means in `j` what it means on both sides.
fn means(x: Var, c: &AbsState, b: &AbsState, j: &AbsState) -> bool
    requires c.gpr.len() == 16, b.gpr.len() == 16, j.gpr.len() == 16,
{
    let mut ts: Vec<(Var, i128)> = Vec::new();
    ts.push((x, 1));
    tgt_ok_x(c, j, &ts) && tgt_ok_x(b, j, &ts)
}

/// `x`'s forms over the join's names (`names`), at most 16.
fn forms(x: &GF, cg: &Vec<(Var, Var, i128)>, cj: &Vec<(Var, Var, i128)>, c: &AbsState, b: &AbsState, j: &AbsState) -> Vec<GF>
    requires c.gpr.len() == 16, b.gpr.len() == 16, j.gpr.len() == 16,
{
    let mut out: Vec<GF> = Vec::new();
    out.push(GF { ts: Vec::new(), c: x.c });
    let mut k = 0;
    while k < x.ts.len()
        invariant k <= x.ts.len(), c.gpr.len() == 16, b.gpr.len() == 16, j.gpr.len() == 16,
        decreases x.ts.len() - k,
    {
        let (v, a) = x.ts[k];
        let ns = names(v, cg, cj, c, b, j);
        let mut nx: Vec<GF> = Vec::new();
        let mut q = 0;
        while q < out.len()
            invariant q <= out.len(),
            decreases out.len() - q,
        {
            let mut z = 0;
            while z < ns.len() && nx.len() < 16
                invariant z <= ns.len(), q < out.len(),
                decreases ns.len() - z,
            {
                let c = match a.checked_mul(ns[z].1) { Some(p) => out[q].c.checked_add(p), None => None };
                if let Some(c) = c {
                    let mut ts = clone_vt(&out[q].ts);
                    ts.push((ns[z].0, a));
                    nx.push(GF { ts, c });
                }
                z += 1;
            }
            q += 1;
        }
        out = nx;
        k += 1;
    }
    let mut fs: Vec<GF> = Vec::new();
    let mut k = 0;
    while k < out.len()
        invariant k <= out.len(),
        decreases out.len() - k,
    {
        let none: Vec<(Var, Var, i128)> = Vec::new();
        if let Some(f) = restate(&out[k], &none) { fs.push(f); }
        k += 1;
    }
    fs
}

/// The facts of `f` (state `b`) on two variables or more of which one is a point in `c` and moves in `b`: a widening
/// join takes these alone from its successor. A variable stops being a point once, so it takes them finitely often (an
/// inner loop at its fixpoint, met by the outer loop's second round: factor_cheap_x's `r14 = 16·r13 + 8`; a loop head
/// whose first back edge comes after its entry's bound was widened: rsasp1's `i < n`, `i` still 0). So too a fact of `f`
/// that is one of `g` (`c`'s) less terms at such points: with `n = 0`, `p + r - 8 n = z` stood for `p + r = z` (memset).
fn at_points(f: &GRel, g: &GRel, c: &AbsState, b: &AbsState) -> GRel {
    let mut out = gnone();
    let mut k = 0;
    while k < f.fs.len()
        invariant k <= f.fs.len(),
        decreases f.fs.len() - k,
    {
        let x = &f.fs[k];
        if x.ts.len() >= 2 && (leaves(&x.ts, c, b) || minus_points(x, g, c, b)) { out.fs.push(clone_gf(x)); }
        k += 1;
    }
    out
}

/// `x` is a fact of `g` less terms on variables that leave their points.
fn minus_points(x: &GF, g: &GRel, c: &AbsState, b: &AbsState) -> bool {
    let mut k = 0;
    while k < g.fs.len()
        invariant k <= g.fs.len(),
        decreases g.fs.len() - k,
    {
        let y = &g.fs[k];
        if y.ts.len() > x.ts.len() && y.ts.len() - x.ts.len() <= 2 {
            let mut rest: Vec<(Var, i128)> = Vec::new();
            let mut all = true;
            let mut z = 0;
            while z < y.ts.len()
                invariant z <= y.ts.len(),
                decreases y.ts.len() - z,
            {
                let mut hit = false;
                let mut q = 0;
                while q < x.ts.len() && !hit
                    invariant q <= x.ts.len(), z < y.ts.len(),
                    decreases x.ts.len() - q,
                {
                    hit = x.ts[q].1 == y.ts[z].1 && crate::rel_x::eq_var(x.ts[q].0, y.ts[z].0);
                    q += 1;
                }
                if !hit {
                    rest.push(y.ts[z]);
                    let mut one: Vec<(Var, i128)> = Vec::new();
                    one.push(y.ts[z]);
                    if !leaves(&one, c, b) { all = false; }
                }
                z += 1;
            }
            if all && rest.len() == y.ts.len() - x.ts.len() { return true; }
        }
        k += 1;
    }
    false
}

/// Some variable of `ts` is a point in `c` that `b`'s window is not.
fn leaves(ts: &Vec<(Var, i128)>, c: &AbsState, b: &AbsState) -> bool {
    let mut k = 0;
    while k < ts.len()
        invariant k <= ts.len(),
        decreases ts.len() - k,
    {
        if let (Some(v), Some(w)) = (av_in(c, ts[k].0), av_in(b, ts[k].0)) {
            if v.range.lo == v.range.hi && !(w.range.lo == v.range.lo && w.range.hi == v.range.hi) { return true; }
        }
        k += 1;
    }
    false
}

fn av_in(s: &AbsState, v: Var) -> Option<AbsVal> {
    match v {
        Var::G(r) => { let g = gi(r) as usize; if g < s.gpr.len() { Some(s.gpr[g]) } else { None } },
        Var::S(o) => crate::taint_ops::slot_at_x(&s.stk, o),
        Var::L(_) => None,
    }
}

/// The facts of `x` (classes `cx`) over the join's names, those of a view pair aside (`zone_join`'s).
fn join_cands(x: &GRel, cx: &Vec<(Var, Var, i128)>, cj: &Vec<(Var, Var, i128)>, c: &AbsState, b: &AbsState, j: &AbsState, wj: &Vec<Row>) -> Vec<GF>
    requires c.gpr.len() == 16, b.gpr.len() == 16, j.gpr.len() == 16,
{
    let mut cand: Vec<GF> = Vec::new();
    let mut k = 0;
    while k < x.fs.len()
        invariant k <= x.fs.len(), c.gpr.len() == 16, b.gpr.len() == 16, j.gpr.len() == 16,
        decreases x.fs.len() - k,
    {
        if zone_of(&x.fs[k]).is_none() {
            let fs = forms(&x.fs[k], cx, cj, c, b, j);
            let mut q = 0;
            while q < fs.len()
                invariant q <= fs.len(), c.gpr.len() == 16, b.gpr.len() == 16, j.gpr.len() == 16,
                decreases fs.len() - q,
            {
                let f = &fs[q];
                // a bound the joined window states is no fact of its own
                if !(f.ts.len() == 1 && dominated(wj, &post_of(&f.ts), f.c)) && !(if f.ts.len() == 1 { has_same(&cand, &f.ts, f.c) } else { has_fact(&cand, &f.ts, f.c) }) && tgt_ok_x(c, j, &f.ts) && tgt_ok_x(b, j, &f.ts) {
                    cand.push(clone_gf(f));
                }
                q += 1;
            }
        }
        k += 1;
    }
    cand
}

/// A fact's turn at a join, so the cap drops what is found again: 0 a bound, 1 a unit pair, 2 the rest, 3 a sum against
/// a window's end (`fact_rank`'s 3); one the kept facts give (`loose`) waits for turn 4.
const TURNS: usize = 5;

fn turn(f: &GF) -> usize {
    if f.ts.len() <= 1 { 0 } else if f.c <= -0x1_0000_0000 { 3 } else if f.ts.len() == 2 && unit(f.ts[0].1) && unit(f.ts[1].1) { 1 } else { 2 }
}

fn unit(a: i128) -> (r: bool)
    ensures r == (a == 1 || a == -1),
{ a == 1 || a == -1 }

/// `f` holds by the ends `rows` give each of its variables alone (a fact at points needs no search).
fn in_box(rows: &Vec<Row>, f: &GF) -> bool {
    let mut h: i128 = 0;
    let mut k = 0;
    while k < f.ts.len()
        invariant k <= f.ts.len(),
        decreases f.ts.len() - k,
    {
        let (v, a) = f.ts[k];
        let e = match end_of(rows, EV::Post(v), a > 0) { Some(e) => e, None => return false };
        h = match a.checked_mul(e) { Some(z) => match h.checked_add(z) { Some(q) => q, None => return false }, None => return false };
        k += 1;
    }
    match h.checked_add(f.c) { Some(z) => z <= 0, None => false }
}

/// `f` less row `r`, when at most two terms are left.
fn less_row(f: &GF, r: &Row) -> Option<GF> {
    let mut ts: Vec<(Var, i128)> = Vec::new();
    let mut k = 0;
    while k < f.ts.len()
        invariant k <= f.ts.len(),
        decreases f.ts.len() - k,
    {
        let (v, a) = f.ts[k];
        match a.checked_sub(coef(&r.ts, EV::Post(v))) {
            Some(d) => if d != 0 { if ts.len() >= 2 { return None; } ts.push((v, d)); },
            None => return None,
        }
        k += 1;
    }
    let mut k = 0;
    while k < r.ts.len()
        invariant k <= r.ts.len(),
        decreases r.ts.len() - k,
    {
        let (v, a) = r.ts[k];
        if coef(&post_of(&f.ts), v) == 0 {
            match v {
                EV::Post(x) => { if ts.len() >= 2 || a == i128::MIN { return None; } ts.push((x, -a)); },
                _ => return None,
            }
        }
        k += 1;
    }
    match f.c.checked_sub(r.c) { Some(c) => Some(GF { ts, c }), None => None }
}

/// `f` holds by the ends alone, or by one row and the ends of what is left (at `n = 0`, `p + r - 8 n = z` is `p + r = z`).
fn near(rows: &Vec<Row>, f: &GF) -> bool {
    if in_box(rows, f) { return true; }
    let mut k = 0;
    while k < rows.len()
        invariant k <= rows.len(),
        decreases rows.len() - k,
    {
        if rows[k].ts.len() >= 2 {
            match less_row(f, &rows[k]) { Some(d) => if in_box(rows, &d) { return true; }, None => {} }
        }
        k += 1;
    }
    false
}

/// Adds to `out`, while below `cap`, the facts of `cand` whose turn is `now` and that the other side (facts `y`, its
/// rows and windows `ry`, classes `cy`) entails; returns the ones left for later turns.
fn join_facts(cand: Vec<GF>, now: usize, y: &GRel, ry: &Vec<Row>, cy: &Vec<(Var, Var, i128)>, wj: &Vec<Row>, cap: usize, out: &mut GRel,
    fuel: &mut u64, search: bool) -> Vec<GF>
{
    let mut late: Vec<GF> = Vec::new();
    let mut k = 0;
    while k < cand.len() && out.fs.len() < cap
        invariant k <= cand.len(),
        decreases cand.len() - k,
    {
        let f = &cand[k];
        if now < TURNS - 1 && turn(f) > now {
            late.push(clone_gf(f));
        } else if !(if f.ts.len() == 1 { has_same(&out.fs, &f.ts, f.c) } else { has_fact(&out.fs, &f.ts, f.c) }) {
            if now < TURNS - 1 && f.ts.len() > 1 && loose(wj, &out.fs, &post_of(&f.ts), f.c) {
                late.push(clone_gf(f));
            } else {
                // INF-5: a fact the other side holds as strongly needs no search
                let held = has_fact(&y.fs, &f.ts, f.c) || by_class(ry, cy, f);
                if held || (if search { ent_in(ry, f, fuel) } else { near(ry, f) }) { out.fs.push(clone_gf(f)); }
            }
        }
        k += 1;
    }
    late
}

/// The facts of `g` (an entry `c`'s, about to be `j`) kept at a join with `f` (a successor `b`'s), and the reverse.
fn gjoin(g: &GRel, c: &AbsState, f: &GRel, b: &AbsState, j: &AbsState, widen: bool, fuel: &mut u64) -> GRel {
    let mut out = gnone();
    if c.gpr.len() != 16 || b.gpr.len() != 16 || j.gpr.len() != 16 { return out; }
    let rb = cat_rows(&rows_of(f), &wins(b));
    let rc = cat_rows(&rows_of(g), &wins(c));
    out.fs = zone_join(g, c, f, b, c.depth >= ZW);
    let wj = wins(j);
    let (cg, cf) = (classes(&rc), classes(&rb));
    let cj = class_join(&cg, &cf);
    let mut k = 0;
    while k < cj.len()
        invariant k <= cj.len(), c.gpr.len() == 16, b.gpr.len() == 16, j.gpr.len() == 16,
        decreases cj.len() - k,
    {
        let (x, y, d) = cj[k];
        if !crate::rel_x::eq_var(x, y) && -LIM < d && d < LIM {
            let mut up: Vec<(Var, i128)> = Vec::new();
            up.push((x, 1));
            up.push((y, -1));
            let mut dn: Vec<(Var, i128)> = Vec::new();
            dn.push((x, -1));
            dn.push((y, 1));
            if tgt_ok_x(c, j, &up) && tgt_ok_x(b, j, &up) && tgt_ok_x(c, j, &dn) && tgt_ok_x(b, j, &dn) {
                out.fs.push(GF { ts: up, c: -d });
                out.fs.push(GF { ts: dn, c: d });
            }
        }
        k += 1;
    }
    // the bounds (turn 0) are outside the cap, as in `facts_of`: at most a few per variable and side
    let mut cap = usize::MAX;
    let mut xg = join_cands(g, &cg, &cj, c, b, j, &wj);
    let mut xf = if widen { join_cands(&at_points(f, g, c, b), &cf, &cj, c, b, j, &wj) } else { join_cands(f, &cf, &cj, c, b, j, &wj) };
    let mut back = c.depth < 5;
    #[cfg(not(verus_keep_ghost))]
    if let Some(n) = std::env::var("CT_N").ok().and_then(|x| x.parse::<u64>().ok()) { back = c.depth < n; }
    let mut now: usize = 0;
    while now < TURNS
        invariant c.gpr.len() == 16, b.gpr.len() == 16, j.gpr.len() == 16,
        decreases TURNS - now,
    {
        xg = join_facts(xg, now, f, &rb, &cf, &wj, if widen { usize::MAX } else { cap }, &mut out, fuel, true);
        xf = join_facts(xf, now, g, &rc, &cg, &wj, cap, &mut out, fuel, back);
        if now == 0 {
            end_links(&rb, &cf, c, b, j, cap, &mut out);
            if !widen { end_links(&rc, &cg, b, c, j, cap, &mut out); }
            out.fs = few_bounds(&out.fs);
            cap = if out.fs.len() < usize::MAX - FCAP { out.fs.len() + FCAP } else { usize::MAX };
            if !widen {
                len_links(&rc, c, &rb, b, j, cap, &mut out, fuel);
                point_links(&rc, c, &rb, b, j, cap, &mut out, fuel);
            }
            // at any depth: the loop before this one may have joined its head often, and two points meet once
            line_links(c, b, j, cap, &mut out);
            slice_links(&rc, c, &rb, b, j, &mut out, fuel);
            slice_links(&rb, b, &rc, c, j, &mut out, fuel);
        }
        now += 1;
    }
    out.fs = few_bounds(&out.fs);
    borrow_fact(j, &rc, &rb, &mut out.fs);
    let mut k = 0;
    while k < g.cs.len()
        invariant k <= g.cs.len(), c.gpr.len() == 16, b.gpr.len() == 16, j.gpr.len() == 16,
        decreases g.cs.len() - k,
    {
        let x = &g.cs[k];
        if ctgt_ok_x(c, j, &x.ts) && ctgt_ok_x(b, j, &x.ts) && cent(&f.cs, x, fuel) { out.cs.push(clone_gc(x)); }
        k += 1;
    }
    let mut k = 0;
    while k < f.cs.len()
        invariant k <= f.cs.len(), c.gpr.len() == 16, b.gpr.len() == 16, j.gpr.len() == 16,
        decreases f.cs.len() - k,
    {
        let x = &f.cs[k];
        if !has_cong(&out.cs, x) && ctgt_ok_x(c, j, &x.ts) && ctgt_ok_x(b, j, &x.ts) && cent(&g.cs, x, fuel) { out.cs.push(clone_gc(x)); }
        k += 1;
    }
    // a register's or stack slot's congruence joined: points or single-term congruences, to their common power of
    // two (J's input); slots too, since a callee keeps a pushed callee-saved register's congruence on its slot (INF-6)
    let mut k = 0;
    while k < 16
        invariant k <= 16, c.gpr.len() == 16, b.gpr.len() == 16, j.gpr.len() == 16,
        decreases 16 - k,
    {
        let v = Var::G(crate::decode_core::gpr_of_x(k as u8));
        cjoin(&mut out, c, b, j, v, cong_v(g, Some(c.gpr[k]), v), cong_v(f, Some(b.gpr[k]), v));
        k += 1;
    }
    let mut k = 0;
    while k < c.stk.len()
        invariant k <= c.stk.len(),
        decreases c.stk.len() - k,
    {
        let (o, w) = c.stk[k];
        let v = Var::S(o);
        cjoin(&mut out, c, b, j, v, cong_v(g, Some(w), v), cong_v(f, crate::taint_ops::slot_at_x(&b.stk, o), v));
        k += 1;
    }
    out
}

/// The ends of `x`'s number windows the join `j` widens, as facts, where the other side `y` states them through a class
/// (`ry`, classes `cy`): `r >= 1` by its window on one path and by `r = s + 1`, `s >= 1` on the other.
fn end_links(ry: &Vec<Row>, cy: &Vec<(Var, Var, i128)>, x: &AbsState, y: &AbsState, j: &AbsState, cap: usize, out: &mut GRel)
    requires x.gpr.len() == 16, y.gpr.len() == 16, j.gpr.len() == 16,
{
    if x.stk.len() > usize::MAX - 16 { return; }
    let mut k = 0;
    while k < 16 + x.stk.len()
        invariant x.gpr.len() == 16, y.gpr.len() == 16, j.gpr.len() == 16, k <= 16 + x.stk.len(), x.stk.len() <= usize::MAX - 16,
        decreases 16 + x.stk.len() - k,
    {
        let (v, w, z) = if k < 16 { (Var::G(crate::decode_core::gpr_of_x(k as u8)), x.gpr[k], Some(j.gpr[k])) }
            else { let (o, w) = x.stk[k - 16]; (Var::S(o), w, crate::taint_ops::slot_at_x(&j.stk, o)) };
        if let Some(z) = z {
            if matches!(w.kind, Kind::Num) && matches!(z.kind, Kind::Num) {
                if w.range.lo > z.range.lo { end_link(ry, cy, x, y, j, v, -1, w.range.lo, cap, out); }
                if w.range.hi < z.range.hi && w.range.hi > i128::MIN { end_link(ry, cy, x, y, j, v, 1, -w.range.hi, cap, out); }
            }
        }
        k += 1;
    }
}

/// Adds `a·v + c <= 0` when the other side states it (`by_class`).
fn end_link(ry: &Vec<Row>, cy: &Vec<(Var, Var, i128)>, x: &AbsState, y: &AbsState, j: &AbsState, v: Var, a: i128, c: i128, cap: usize, out: &mut GRel)
    requires x.gpr.len() == 16, y.gpr.len() == 16, j.gpr.len() == 16,
{
    let mut ts: Vec<(Var, i128)> = Vec::new();
    ts.push((v, a));
    let f = GF { ts, c };
    if sm(c) && out.fs.len() < cap && means(v, x, y, j) && !has_fact(&out.fs, &f.ts, f.c) && by_class(ry, cy, &f) { out.fs.push(f); }
}

/// `p + n <= L(k)` at a join of a whole view with a part of it: `x` holds the view's address (a point `o`) in `p` and
/// its length plus `q` in `n`, `o + q <= 0`, and `y`'s rows give the same of its own `p` and `n` (rsasp1's
/// `copy_at(.., &c[c.len() - k..], k)` beside `copy_at(.., c, c.len())`).
fn slice_links(rx: &Vec<Row>, x: &AbsState, ry: &Vec<Row>, y: &AbsState, j: &AbsState, out: &mut GRel, fuel: &mut u64) {
    if x.gpr.len() != 16 || y.gpr.len() != 16 || j.gpr.len() != 16 { return; }
    let mut p = 0;
    while p < 16
        invariant p <= 16, x.gpr.len() == 16, y.gpr.len() == 16, j.gpr.len() == 16,
        decreases 16 - p,
    {
        let (v, w) = (x.gpr[p], y.gpr[p]);
        let k: Option<u64> = match v.kind { Kind::Ptr(Region::View(k)) => if crate::taint_ops::eq_kind(v.kind, w.kind) && v.range.lo == v.range.hi && w.range.lo != w.range.hi { Some(k) } else { None }, _ => None };
        if let Some(k) = k {
            let mut n = 0;
            while n < 16
                invariant n <= 16, p < 16, x.gpr.len() == 16, y.gpr.len() == 16, j.gpr.len() == 16,
                decreases 16 - n,
            {
                let z = x.gpr[n];
                let whole = match z.kind { Kind::Ptr(Region::Len(q)) => q == k && -LIM < v.range.hi && v.range.hi < LIM && -LIM < z.range.hi && z.range.hi < LIM && v.range.hi + z.range.hi <= 0, _ => false };
                if whole {
                    let mut ts: Vec<(Var, i128)> = Vec::new();
                    ts.push((Var::G(crate::decode_core::gpr_of_x(p as u8)), 1));
                    ts.push((Var::G(crate::decode_core::gpr_of_x(n as u8)), 1));
                    ts.push((Var::L(k), -1));
                    let g = GF { ts, c: 0 };
                    if tgt_ok_x(x, j, &g.ts) && tgt_ok_x(y, j, &g.ts) && !has_fact(&out.fs, &g.ts, 0) && ent(ry, &g, fuel) && ent(rx, &g, fuel) { out.fs.push(g); }
                }
                n += 1;
            }
        }
        p += 1;
    }
}

/// The equality `x = L(k) + o` (both facts), where both sides give it, of each `x` that is view `k`'s length plus `o` on
/// one side of a join and a number on the other: the join's number window has forgotten it (LEN-NUM).
fn len_links(rc: &Vec<Row>, c: &AbsState, rb: &Vec<Row>, b: &AbsState, j: &AbsState, lcap: usize, out: &mut GRel, fuel: &mut u64) {
    if c.gpr.len() != 16 || b.gpr.len() != 16 || j.gpr.len() != 16 { return; }
    let mut xs: Vec<(Var, u64, i128)> = Vec::new();
    let mut k = 0;
    while k < 16
        invariant k <= 16, c.gpr.len() == 16, b.gpr.len() == 16,
        decreases 16 - k,
    {
        if let Some((l, o)) = half_len(c.gpr[k], b.gpr[k]) { xs.push((Var::G(crate::decode_core::gpr_of_x(k as u8)), l, o)); }
        k += 1;
    }
    let mut k = 0;
    while k < c.stk.len()
        invariant k <= c.stk.len(),
        decreases c.stk.len() - k,
    {
        let (o, w) = c.stk[k];
        if let Some(v) = crate::taint_ops::slot_at_x(&b.stk, o) {
            if let Some((l, p)) = half_len(w, v) { xs.push((Var::S(o), l, p)); }
        }
        k += 1;
    }
    let mut k = 0;
    while k < xs.len() && out.fs.len() < lcap
        invariant k <= xs.len(), c.gpr.len() == 16, b.gpr.len() == 16, j.gpr.len() == 16,
        decreases xs.len() - k,
    {
        let (x, l, o) = xs[k];
        let mut up = true;
        let mut n: u8 = 0;
        while n < 2 && -LIM < o && o < LIM
            invariant n <= 2, c.gpr.len() == 16, b.gpr.len() == 16, j.gpr.len() == 16,
            decreases 2 - n,
        {
            let mut ts: Vec<(Var, i128)> = Vec::new();
            ts.push((x, if up { 1 } else { -1 }));
            ts.push((Var::L(l), if up { -1 } else { 1 }));
            let g = GF { ts, c: if up { -o } else { o } };
            if tgt_ok_x(c, j, &g.ts) && tgt_ok_x(b, j, &g.ts) && !has_fact(&out.fs, &g.ts, g.c) && ent(rb, &g, fuel) && ent(rc, &g, fuel) {
                out.fs.push(g);
            }
            up = false;
            n += 1;
        }
        k += 1;
    }
}

/// The view and offset, where one of `x` and `y` is a view's length at one offset and the other a number.
fn half_len(x: AbsVal, y: AbsVal) -> Option<(u64, i128)> {
    match (x.kind, y.kind) {
        (Kind::Ptr(Region::Len(k)), Kind::Num) => if x.range.lo == x.range.hi { Some((k, x.range.lo)) } else { None },
        (Kind::Num, Kind::Ptr(Region::Len(k))) => if y.range.lo == y.range.hi { Some((k, y.range.lo)) } else { None },
        _ => None,
    }
}

/// The facts `x + d <= L(k)`, `d >= 0`, for each number `x` whose window is a point on both sides of a join, not the
/// same one (a loop's counter at its head's first two visits), and each view length, where both sides give it. Neither
/// need hold it as a row: one box gives it, or the other side has it through a slot this one lacks (der_shape_into's
/// `r14 <= L0`, docs/rca/2026-12-22-ctasm-point-links.md).
fn point_links(rc: &Vec<Row>, c: &AbsState, rb: &Vec<Row>, b: &AbsState, j: &AbsState, lcap: usize, out: &mut GRel, fuel: &mut u64) {
    if c.gpr.len() != 16 || b.gpr.len() != 16 || j.gpr.len() != 16 { return; }
    let mut xs: Vec<(Var, i128)> = Vec::new();
    let mut k = 0;
    while k < 16
        invariant k <= 16, c.gpr.len() == 16, b.gpr.len() == 16,
        decreases 16 - k,
    {
        if let Some(p) = moved(c.gpr[k], b.gpr[k]) { xs.push((Var::G(crate::decode_core::gpr_of_x(k as u8)), p)); }
        k += 1;
    }
    let mut k = 0;
    while k < c.stk.len()
        invariant k <= c.stk.len(),
        decreases c.stk.len() - k,
    {
        let (o, w) = c.stk[k];
        if let Some(v) = crate::taint_ops::slot_at_x(&b.stk, o) {
            if let Some(p) = moved(w, v) { xs.push((Var::S(o), p)); }
        }
        k += 1;
    }
    if xs.len() == 0 { return; }
    let mut z = 0;
    while z < c.lens.len()
        invariant z <= c.lens.len(), c.gpr.len() == 16, b.gpr.len() == 16, j.gpr.len() == 16,
        decreases c.lens.len() - z,
    {
        let mut l: Vec<(EV, i128)> = Vec::new();
        l.push((EV::Post(Var::L(z as u64)), 1));
        let lo = match bound_of(rc, &l, false) { Some((v, _, _)) => if -LIM < v && v < LIM { v } else { 0 }, None => 0 };
        let mut k = 0;
        while k < xs.len() && out.fs.len() < lcap
            invariant k <= xs.len(), c.gpr.len() == 16, b.gpr.len() == 16, j.gpr.len() == 16, -LIM < lo < LIM,
            decreases xs.len() - k,
        {
            let (x, p) = xs[k];
            // as far below the length as on the entry's side, else not above it
            let mut d: i128 = if 0 <= p && p < lo { lo - p } else { 0 };
            let mut go = true;
            while go
                invariant c.gpr.len() == 16, b.gpr.len() == 16, j.gpr.len() == 16, 0 <= d,
                decreases d + (if go { 1int } else { 0int }),
            {
                let mut ts: Vec<(Var, i128)> = Vec::new();
                ts.push((x, 1));
                ts.push((Var::L(z as u64), -1));
                let g = GF { ts, c: d };
                if tgt_ok_x(c, j, &g.ts) && tgt_ok_x(b, j, &g.ts) && ent(rb, &g, fuel) && ent(rc, &g, fuel) {
                    if !has_fact(&out.fs, &g.ts, d) { out.fs.push(g); }
                    go = false;
                } else if d > 0 { d = 0; } else { go = false; }
            }
            k += 1;
        }
        z += 1;
    }
}

/// A value whose window is a point on both sides of a join, not the same one: `(entry's, successor's)`; a pointer by its
/// offset into one region.
fn stepped(x: AbsVal, y: AbsVal) -> Option<(i128, i128)> {
    let same = match (x.kind, y.kind) {
        (Kind::Num, Kind::Num) => true,
        (Kind::Ptr(r), Kind::Ptr(q)) => crate::taint_ops::eq_region(r, q),
        _ => false,
    };
    let (p, q) = (x.range.lo, y.range.lo);
    if same && x.range.hi == p && y.range.hi == q && p != q && -LIM < p && p < LIM && -LIM < q && q < LIM { Some((p, q)) } else { None }
}

/// The equalities `y = s*x + o`, `2 <= |s| < 2^16`, of a counter `x` and a value `y` (a pointer stepping by an element's size)
/// that the points at a loop head's first two visits lie on: `classes` keep only the slope 1. A later join keeps the
/// equality as a fact while the loop's back edge entails it.
fn line_links(c: &AbsState, b: &AbsState, j: &AbsState, lcap: usize, out: &mut GRel) {
    if c.gpr.len() != 16 || b.gpr.len() != 16 || j.gpr.len() != 16 { return; }
    let mut xs: Vec<(Var, i128, i128)> = Vec::new();
    let mut k = 0;
    while k < 16
        invariant k <= 16, c.gpr.len() == 16, b.gpr.len() == 16,
        decreases 16 - k,
    {
        if let Some((p, q)) = stepped(c.gpr[k], b.gpr[k]) { xs.push((Var::G(crate::decode_core::gpr_of_x(k as u8)), p, q)); }
        k += 1;
    }
    let mut k = 0;
    while k < c.stk.len() && xs.len() < 24
        invariant k <= c.stk.len(),
        decreases c.stk.len() - k,
    {
        let (o, w) = c.stk[k];
        if let Some(v) = crate::taint_ops::slot_at_x(&b.stk, o) {
            if let Some((p, q)) = stepped(w, v) { xs.push((Var::S(o), p, q)); }
        }
        k += 1;
    }
    let mut x = 0;
    while x < xs.len()
        invariant x <= xs.len(), c.gpr.len() == 16, b.gpr.len() == 16, j.gpr.len() == 16,
        decreases xs.len() - x,
    {
        let (vx, p1, p2) = xs[x];
        let mut y = 0;
        // one step of the counter: others are not a loop's
        while y < xs.len() && (p2.checked_sub(p1) == Some(1) || p1.checked_sub(p2) == Some(1))
            invariant y <= xs.len(), c.gpr.len() == 16, b.gpr.len() == 16, j.gpr.len() == 16,
            decreases xs.len() - y,
        {
            let (vy, q1, q2) = xs[y];
            let d = if p2 > p1 { q2.checked_sub(q1) } else { q1.checked_sub(q2) };
            if let Some(s) = d {
                if ((2 <= s && s < 0x1_0000) || (-0x1_0000 < s && s <= -2)) && -LIM < p1 && p1 < LIM && -LIM < q1 && q1 < LIM && out.fs.len() < lcap {
                    if let Some(sx) = s.checked_mul(p1) {
                        if let Some(o) = q1.checked_sub(sx) {
                            if sm(o) && o != i128::MIN {
                                let mut up: Vec<(Var, i128)> = Vec::new();
                                up.push((vy, 1));
                                up.push((vx, -s));
                                let mut dn: Vec<(Var, i128)> = Vec::new();
                                dn.push((vy, -1));
                                dn.push((vx, s));
                                if tgt_ok_x(c, j, &up) && tgt_ok_x(b, j, &up) {
                                    if !has_fact(&out.fs, &up, -o) { out.fs.push(GF { ts: up, c: -o }); }
                                    if !has_fact(&out.fs, &dn, o) { out.fs.push(GF { ts: dn, c: o }); }
                                }
                            }
                        }
                    }
                }
            }
            y += 1;
        }
        x += 1;
    }
}

/// `x`'s point, where `x` and `y` are number windows that hold one each, `y`'s the larger (a counter that runs down
/// comes no nearer a length).
fn moved(x: AbsVal, y: AbsVal) -> Option<i128> {
    if matches!(x.kind, Kind::Num) && matches!(y.kind, Kind::Num) && x.range.lo == x.range.hi && y.range.lo == y.range.hi && x.range.lo < y.range.lo { Some(x.range.lo) } else { None }
}

/// `v`'s residues `x1` (entry `c`) and `x2` (successor `b`) joined to their common power of two, added to `out`.
fn cjoin(out: &mut GRel, c: &AbsState, b: &AbsState, j: &AbsState, v: Var, x1: Option<(i128, u8)>, x2: Option<(i128, u8)>) {
    if c.gpr.len() != 16 || b.gpr.len() != 16 || j.gpr.len() != 16 { return; }
    match (x1, x2) {
        (Some((r1, t1)), Some((r2, t2))) => {
            let mut t = if t1 < t2 { t1 } else { t2 };
            match r1.checked_sub(r2) { Some(dd) => { let z = tz(dd); if z < t { t = z; } }, None => { t = 0; } }
            if t >= 1 && t <= 64 {
                let m = p2(t);
                let rr = r1 % m;
                let rr = if rr < 0 { rr + m } else { rr };
                let mut ts: Vec<(Var, i128)> = Vec::new();
                ts.push((v, 1));
                let gc = GC { ts, t, r: rr };
                if ctgt_ok_x(c, j, &gc.ts) && ctgt_ok_x(b, j, &gc.ts) && !has_cong(&out.cs, &gc) { out.cs.push(gc); }
            }
        },
        _ => {},
    }
}

/// `x`'s residue with window `w` and facts `g`: a point window (mod `2^64`), its finest single-term congruence, or one
/// through a 2^64 equality (`cong_link`), as `(r, t)`.
fn cong_v(g: &GRel, w: Option<AbsVal>, x: Var) -> Option<(i128, u8)> {
    match w { Some(v) => if matches!(v.kind, Kind::Num) && v.range.lo == v.range.hi && v.range.lo >= 0 { return Some((v.range.lo, 64)); }, None => {} }
    let mut ts: Vec<(Var, i128)> = Vec::new();
    ts.push((x, 1));
    let mut best: Option<(i128, u8)> = None;
    let mut z = 0;
    while z < g.cs.len()
        invariant z <= g.cs.len(),
        decreases g.cs.len() - z,
    {
        let x = &g.cs[z];
        if x.t >= 1 && x.t <= 64 && eq_vt(&x.ts, &ts) {
            let better = match best { Some((_, t)) => x.t > t, None => true };
            if better { best = Some((x.r, x.t)); }
        }
        z += 1;
    }
    if best.is_none() { best = cong_link(g, ts[0].0); }
    best
}

/// INF-6: `v`'s congruence through a 2^64 equality `±(v - y) ≡ r0` and a single-term congruence `y ≡ ry (mod 2^t)`
/// (a callee-saved register pushed: the projection keeps the congruence on the slot), `v ≡ ±r0 + ry (mod 2^t)`.
fn cong_link(g: &GRel, v: Var) -> Option<(i128, u8)> {
    let mut z = 0;
    while z < g.cs.len()
        invariant z <= g.cs.len(),
        decreases g.cs.len() - z,
    {
        let x = &g.cs[z];
        if x.t == 64 && x.ts.len() == 2 && -LIM < x.r && x.r < LIM {
            let (a0, a1) = (x.ts[0], x.ts[1]);
            // `±(v - y) ≡ r0`: `v ≡ y ± r0`
            let y = if crate::rel_x::eq_var(a0.0, v) && (a0.1 == 1 || a0.1 == -1) && a1.1 == -a0.1 { Some((a1.0, a0.1 * x.r)) }
                else if crate::rel_x::eq_var(a1.0, v) && (a1.1 == 1 || a1.1 == -1) && a0.1 == -a1.1 { Some((a0.0, a1.1 * x.r)) } else { None };
            match y {
                Some((y, r0)) => {
                    let mut q = 0;
                    while q < g.cs.len()
                        invariant q <= g.cs.len(), z < g.cs.len(), -LIM < r0 < LIM,
                        decreases g.cs.len() - q,
                    {
                        let c = &g.cs[q];
                        if c.t >= 1 && c.t < 64 && c.ts.len() == 1 && crate::rel_x::eq_var(c.ts[0].0, y) && c.ts[0].1 == 1 && -LIM < c.r && c.r < LIM {
                            let m = p2(c.t);
                            let rr = (r0 + c.r) % m;
                            return Some((if rr < 0 { rr + m } else { rr }, c.t));
                        }
                        q += 1;
                    }
                },
                None => {},
            }
        }
        z += 1;
    }
    None
}

/// `v`'s upper or lower end in `j`, `ws` its register windows (`wins` names a slot only when `j.rel` does).
fn var_end(j: &AbsState, ws: &Vec<Row>, v: Var, up: bool) -> Option<i128> {
    match v {
        Var::S(o) => match crate::taint_ops::slot_at_x(&j.stk, o) {
            Some(w) => if !matches!(w.kind, Kind::Ptr(Region::Len(_))) && -LIM < w.range.lo && w.range.lo <= w.range.hi && w.range.hi < LIM {
                Some(if up { w.range.hi } else { w.range.lo })
            } else { None },
            None => None,
        },
        _ => end_of(ws, EV::Post(v), up),
    }
}

/// The widened `j`'s windows (a pointer's too: memset's end `rdi <= s + 3`) pulled in to the ends its kept one-term facts, or two-term ones and the other term's window, give, where
/// those are beyond the join `jn`'s: thresholds like the function's constants (`thr2_x`), which no `cmp $K` names (a
/// vectorized loop's `rax <= r13 - 32`, `r13 <= 480`: a store through `rax` keeps the return address only by it).
fn fact_thr(j: AbsState, jn: &AbsState, g: &GRel) -> AbsState {
    let mut j = j;
    let wj = wins(&j);
    let mut k = 0;
    while k < j.gpr.len() && k < jn.gpr.len() && k < 16
        decreases j.gpr.len() - k,
    {
        let (v, n) = (j.gpr[k], jn.gpr[k]);
        if crate::taint_ops::eq_kind(v.kind, n.kind) {
            let x = Var::G(crate::decode_core::gpr_of_x(k as u8));
            let mut r = v.range;
            let mut z = 0;
            while z < g.fs.len()
                invariant z <= g.fs.len(),
                decreases g.fs.len() - z,
            {
                let f = &g.fs[z];
                if f.ts.len() == 1 && unit(f.ts[0].1) && crate::rel_x::eq_var(f.ts[0].0, x) && -LIM < f.c && f.c < LIM {
                    // `a·x + c <= 0`
                    if f.ts[0].1 == 1 && v.range.hi > n.range.hi && -f.c >= n.range.hi && -f.c < r.hi { r = Range { lo: r.lo, hi: -f.c, lt: r.lt }; }
                    if f.ts[0].1 != 1 && v.range.lo < n.range.lo && f.c <= n.range.lo && f.c > r.lo { r = Range { lo: f.c, hi: r.hi, lt: r.lt }; }
                } else if f.ts.len() == 2 && unit(f.ts[0].1) && unit(f.ts[1].1) && -LIM < f.c && f.c < LIM {
                    let p = if crate::rel_x::eq_var(f.ts[0].0, x) { Some((f.ts[1].0, f.ts[0].1, f.ts[1].1)) }
                        else if crate::rel_x::eq_var(f.ts[1].0, x) { Some((f.ts[0].0, f.ts[1].1, f.ts[0].1)) } else { None };
                    if let Some((y, a, b)) = p {
                        // `a·x + b·y + c <= 0`: `a·x` at most `-c` less the least `b·y`
                        if let Some(h) = var_end(&j, &wj, y, b != 1) {
                            if -LIM < h && h < LIM {
                                let m = if b == 1 { -h } else { h };
                                let t = if a == 1 { m - f.c } else { f.c - m };
                                if a == 1 && v.range.hi > n.range.hi && t >= n.range.hi && t < r.hi { r = Range { lo: r.lo, hi: t, lt: r.lt }; }
                                if a != 1 && v.range.lo < n.range.lo && t <= n.range.lo && t > r.lo { r = Range { lo: t, hi: r.hi, lt: r.lt }; }
                            }
                        }
                    }
                }
                z += 1;
            }
            j.gpr.set(k, AbsVal { sec: v.sec, kind: v.kind, range: r });
        }
        k += 1;
    }
    j
}

/// `j`'s unsigned number windows snapped in to the residues of `g`'s single-term congruences (J; the edges into the
/// entry justify it, or emission drops it).
fn snap_wins(j: AbsState, g: &GRel) -> AbsState {
    let mut j = j;
    if j.gpr.len() != 16 { return j; }
    let mut k = 0;
    while k < 16
        invariant k <= 16, j.gpr.len() == 16,
        decreases 16 - k,
    {
        let v = j.gpr[k];
        if matches!(v.kind, Kind::Num) && v.range.lo >= 0 && v.range.hi < LIM && v.range.lo < v.range.hi {
            let mut ts: Vec<(Var, i128)> = Vec::new();
            ts.push((Var::G(crate::decode_core::gpr_of_x(k as u8)), 1));
            let mut z = 0;
            let mut nr = v.range;
            while z < g.cs.len()
                invariant z <= g.cs.len(), 0 <= nr.lo <= nr.hi < LIM,
                decreases g.cs.len() - z,
            {
                let x = &g.cs[z];
                if x.t >= 1 && x.t <= 64 && eq_vt(&x.ts, &ts) && -LIM < x.r && x.r < LIM {
                    let m = p2(x.t);
                    let dh = (nr.hi - x.r) % m;
                    let dh = if dh < 0 { dh + m } else { dh };
                    let dl = (x.r - nr.lo) % m;
                    let dl = if dl < 0 { dl + m } else { dl };
                    if nr.lo + dl <= nr.hi - dh { nr = Range { lo: nr.lo + dl, hi: nr.hi - dh, lt: nr.lt }; }
                }
                z += 1;
            }
            j.gpr.set(k, AbsVal { sec: v.sec, kind: v.kind, range: nr });
        }
        k += 1;
    }
    j
}

// ---- J on an edge (COORD-CT57) ----

/// The best bound among `rows` on exactly `ts` (`up`: `ts <= hi`; else `ts >= lo`), with its provenance.
fn bound_of(rows: &Vec<Row>, ts: &Vec<(EV, i128)>, up: bool) -> Option<(i128, Vec<(u64, i128)>, Vec<(u64, i128)>)> {
    let g = if up { clone_ts(ts) } else { match ev_comb(ts, -1, ts, 0) { Some(x) => x, None => return None } };
    let mut best: Option<(i128, Vec<(u64, i128)>, Vec<(u64, i128)>)> = None;
    let mut k = 0;
    while k < rows.len()
        invariant k <= rows.len(),
        decreases rows.len() - k,
    {
        let r = &rows[k];
        if -LIM < r.c && r.c < LIM && scale_of(&r.ts, &g) == 1 {
            let v = if up { -r.c } else { r.c };
            let better = match &best { Some((x, _, _)) => if up { v < *x } else { v > *x }, None => true };
            if better { best = Some((v, clone_ix(&r.li), clone_ix(&r.le))); }
        }
        k += 1;
    }
    best
}

/// A bound on `ts` (`up`: `ts <= h`; else `ts >= h`) as the sum of its terms' bounds (`ubound2`), when no row bounds
/// the whole form: `lea (%a,%b)`'s `a + b - d ≡ 0` snaps to an equality on the three windows (pkcs8's copy).
fn sum_bound(rows: &Vec<Row>, ts: &Vec<(EV, i128)>, up: bool) -> Option<(i128, Vec<(u64, i128)>, Vec<(u64, i128)>)> {
    if ts.len() < 2 || ts.len() > 4 { return None; }
    let mut h: i128 = 0;
    let mut li: Vec<(u64, i128)> = Vec::new();
    let mut le: Vec<(u64, i128)> = Vec::new();
    let mut k = 0;
    while k < ts.len()
        invariant k <= ts.len(),
        decreases ts.len() - k,
    {
        let (v, a) = ts[k];
        if !(-0x1_0000 < a && a < 0x1_0000 && a != 0) || !(-0x1_0000_0000_0000_0000_0000_0000 < h && h < 0x1_0000_0000_0000_0000_0000_0000) { return None; }
        let m = if a > 0 { a } else { -a };
        match ubound2(rows, v, false, (a > 0) == up) {
            Some((b, l2, e2)) => {
                if !(-LIM < b && b < LIM) { return None; }
                proof { assert(-0x1_0000_0000_0000_0000_0000 < a * b < 0x1_0000_0000_0000_0000_0000) by (nonlinear_arith)
                    requires -0x1_0000 < a < 0x1_0000, -LIM < b < LIM; }
                h = h + a * b;
                li = match ix_comb(&li, 1, &l2, m) { Some(x) => x, None => return None };
                le = match ix_comb(&le, 1, &e2, m) { Some(x) => x, None => return None };
            },
            None => return None,
        }
        k += 1;
    }
    Some((h, li, le))
}

/// A `lea`'s sum with a length: three unit terms, one a length or a `Len` register of `b` (the forms `sum_bound` may
/// snap; other congruences keep their one-row snaps, as `sum_bound` on every form costs FM).
fn len_sum(ts: &Vec<(EV, i128)>, b: &AbsState) -> bool {
    if ts.len() != 3 || b.gpr.len() != 16 { return false; }
    let mut len = false;
    let mut k = 0;
    while k < 3
        invariant k <= 3, ts.len() == 3, b.gpr.len() == 16,
        decreases 3 - k,
    {
        if ts[k].1 != 1 && ts[k].1 != -1 { return false; }
        match ts[k].0 {
            EV::Post(Var::L(_)) => { len = true; },
            EV::Post(Var::G(g)) => { if matches!(b.gpr[crate::infer_call::gx(g)].kind, Kind::Ptr(Region::Len(_))) { len = true; } },
            _ => {},
        }
        k += 1;
    }
    len
}

/// J for the form `ts ≡ r (mod 2^t)` (witness `cw`) when `rows` bound it on both sides and an end moves (or, with
/// `point`, the bounds meet).
fn snap_of(rows: &Vec<Row>, ts: &Vec<(EV, i128)>, t: u8, r: i128, cw: CWit, point: bool) -> Option<Snap> {
    snap_by(rows, ts, t, r, cw, point, false)
}

/// `snap_of`, with `sum`: a form no row bounds is bounded by the sum of its terms' bounds (`sum_bound`).
fn snap_by(rows: &Vec<Row>, ts: &Vec<(EV, i128)>, t: u8, r: i128, cw: CWit, point: bool, sum: bool) -> Option<Snap> {
    snap_by2(rows, ts, t, r, cw, point, sum, false)
}

/// `snap_by`; with `two`, a one-variable form also takes a two-row bound (`ubound2`: `x >= y - 3`, `y >= 4`).
fn snap_by2(rows: &Vec<Row>, ts: &Vec<(EV, i128)>, t: u8, r: i128, cw: CWit, point: bool, sum: bool, two: bool) -> Option<Snap> {
    if t > 64 || !(-LIM < r && r < LIM) { return None; }
    let two = two && ts.len() == 1 && ts[0].1 == 1;
    let (hi, lh, eh) = match if two { ubound2(rows, ts[0].0, false, true) } else { bound_of(rows, ts, true) } { Some(x) => x, None => if sum { match sum_bound(rows, ts, true) { Some(x) => x, None => return None } } else { return None } };
    let (lo, ll, el) = match if two { ubound2(rows, ts[0].0, false, false) } else { bound_of(rows, ts, false) } { Some(x) => x, None => if sum { match sum_bound(rows, ts, false) { Some(x) => x, None => return None } } else { return None } };
    // the residue class's own point 0 just ruled out by more rows (`r2 = r6 & ~31`, `r6 = r10 - len >= 32`)
    if two && t >= 1 && t < 64 && r == 0 && lo == 0 && hi > 0 && in_long(rows, ts[0].0, -1) {
        if let Some(g) = ev_comb(ts, -1, ts, 0) {
            let mut fuel = WALK_LOW;
            if let Some((l1, e1, mu)) = walk(rows, &g, 1, &mut fuel) {
                if mu == 1 { return snap_ends(ts, t, r, cw, point, (hi, lh, eh), (1, l1, e1)); }
            }
        }
    }
    snap_ends(ts, t, r, cw, point, (hi, lh, eh), (lo, ll, el))
}

/// `snap_by2`'s snap, from the form's upper and lower bound with their witnesses.
fn snap_ends(ts: &Vec<(EV, i128)>, t: u8, r: i128, cw: CWit, point: bool, up: (i128, Vec<(u64, i128)>, Vec<(u64, i128)>), dn: (i128, Vec<(u64, i128)>, Vec<(u64, i128)>)) -> Option<Snap> {
    let (hi, lh, eh) = up;
    let (lo, ll, el) = dn;
    if t > 64 || !(-LIM < r && r < LIM) { return None; }
    if !(-CLIM < hi && hi < CLIM && -CLIM < lo && lo < CLIM) { return None; }
    let m = p2(t);
    let dh = (hi - r) % m;
    let dh = if dh < 0 { dh + m } else { dh };
    let dl = (r - lo) % m;
    let dl = if dl < 0 { dl + m } else { dl };
    let (hi2, lo2) = (hi - dh, lo + dl);
    if hi2 == hi && lo2 == lo && !(point && lo == hi) { return None; }
    let fh = match fwit_of(&lh, &eh, 1) { Some(w) => w, None => return None };
    let fl = match fwit_of(&ll, &el, 1) { Some(w) => w, None => return None };
    Some(Snap { ts: clone_ts(ts), t, r, lo, hi, lo2, hi2, fl, fh, cw })
}

/// The least `h` a row of `rows` gives for `ts <= h`, as `(h, li, le)` (constants up to `CLIM`: a window's top is 2^64).
fn row_top(rows: &Vec<Row>, ts: &Vec<(EV, i128)>) -> Option<(i128, Vec<(u64, i128)>, Vec<(u64, i128)>)> {
    let mut b = rows.len();
    let mut k = 0;
    while k < rows.len()
        invariant k <= rows.len(), b <= rows.len(),
        decreases rows.len() - k,
    {
        if smc(rows[k].c) && scale_of(&rows[k].ts, ts) == 1 && (b >= rows.len() || rows[k].c > rows[b].c) { b = k; }
        k += 1;
    }
    if b < rows.len() && -CLIM < rows[b].c && rows[b].c < CLIM { Some((-rows[b].c, clone_ix(&rows[b].li), clone_ix(&rows[b].le))) } else { None }
}

/// The least bound `ts <= h` on three terms as a row on two of them and one on the third (`true`), or as three rows.
fn top3(rows: &Vec<Row>, ts: &Vec<(EV, i128)>) -> Option<(bool, i128, Vec<(u64, i128)>, Vec<(u64, i128)>)> {
    if ts.len() != 3 { return None; }
    let mut h: i128 = 0;
    let mut li: Vec<(u64, i128)> = Vec::new();
    let mut le: Vec<(u64, i128)> = Vec::new();
    let mut all = true;
    let mut best: Option<(bool, i128, Vec<(u64, i128)>, Vec<(u64, i128)>)> = None;
    let mut k = 0;
    while k < 3
        invariant k <= 3, ts.len() == 3,
        decreases 3 - k,
    {
        let mut x: Vec<(EV, i128)> = Vec::new();
        x.push(ts[k]);
        match row_top(rows, &x) {
            Some((h1, l1, e1)) => if -CLIM < h1 && h1 < CLIM && -4 * CLIM < h && h < 4 * CLIM {
                h = h + h1;
                match (ix_comb(&li, 1, &l1, 1), ix_comb(&le, 1, &e1, 1)) { (Some(l), Some(e)) => { li = l; le = e; }, _ => { all = false; } }
                let mut y: Vec<(EV, i128)> = Vec::new();
                y.push(ts[(k + 1) % 3]);
                y.push(ts[(k + 2) % 3]);
                if let Some((h2, l2, e2)) = row_top(rows, &y) {
                    if -CLIM < h2 && h2 < CLIM {
                        let better = match &best { Some((_, z, _, _)) => h1 + h2 < *z, None => true };
                        if better {
                            match (ix_comb(&l1, 1, &l2, 1), ix_comb(&e1, 1, &e2, 1)) { (Some(l), Some(e)) => { best = Some((true, h1 + h2, l, e)); }, _ => {} }
                        }
                    }
                }
            } else { all = false; },
            None => { all = false; },
        }
        k += 1;
    }
    let single = all && match &best { Some((_, z, _, _)) => h < *z, None => true };
    if single { Some((false, h, li, le)) } else { best }
}

/// `top3`, or on two terms the lesser of a row on both and one on each.
fn top_of(rows: &Vec<Row>, ts: &Vec<(EV, i128)>) -> Option<(bool, i128, Vec<(u64, i128)>, Vec<(u64, i128)>)> {
    if ts.len() != 2 { return top3(rows, ts); }
    let mut x: Vec<(EV, i128)> = Vec::new();
    x.push(ts[0]);
    let mut y: Vec<(EV, i128)> = Vec::new();
    y.push(ts[1]);
    let sum = match (row_top(rows, &x), row_top(rows, &y)) {
        (Some((h1, l1, e1)), Some((h2, l2, e2))) => if -CLIM < h1 && h1 < CLIM && -CLIM < h2 && h2 < CLIM {
            match (ix_comb(&l1, 1, &l2, 1), ix_comb(&e1, 1, &e2, 1)) { (Some(l), Some(e)) => Some((false, h1 + h2, l, e)), _ => None }
        } else { None },
        _ => None,
    };
    match (row_top(rows, ts), sum) {
        (Some((h, l, e)), Some(s)) => if h <= s.1 { Some((false, h, l, e)) } else { Some(s) },
        (Some((h, l, e)), None) => Some((false, h, l, e)),
        (None, s) => s,
    }
}

/// `top_of`, else the sum of each term's end by a row of its own or by another variable's (`ends`: `src + (len - k)`,
/// `len - k` between 0 by the branch and a length's end by its window; rsasp1's `c.len() - k`).
fn top_or(rows: &Vec<Row>, ts: &Vec<(EV, i128)>) -> Option<(bool, i128, Vec<(u64, i128)>, Vec<(u64, i128)>)> {
    match top_of(rows, ts) {
        Some(x) => Some(x),
        None => match ends(rows, ts) { Some((h, l, e)) => Some((true, h, l, e)), None => None },
    }
}

/// SUB-NB: the equality three unit terms make when `ts ≡ r (mod 2^64)` and a row on two of them leaves one multiple of
/// 2^64 (RNG-WRAP: or two unit terms by their windows: `x = q - 513` with `x >= 2^64 - 512` is `x = q - 513 + 2^64`, the
/// compiled `1 <= q && q <= 512`): `n = b - a` with no borrow holds as `n + a <= 2^64 - 1` and `n + a ≡ b`, so `n + a = b` (`&oct[a..b]` in
/// prime_listed; docs/rca/2026-12-22-ctasm-sub-noborrow.md). Only a snap to a point: others cost FM.
fn pair_snap(rows: &Vec<Row>, ts: &Vec<(EV, i128)>, r: i128, cw: CWit) -> Option<Snap> {
    if ts.len() != 3 && ts.len() != 2 { return None; }
    let mut k = 0;
    while k < ts.len()
        invariant k <= ts.len(),
        decreases ts.len() - k,
    {
        if ts[k].1 != 1 && ts[k].1 != -1 { return None; }
        k += 1;
    }
    let ng = match ev_comb(ts, -1, ts, 0) { Some(x) => x, None => return None };
    let (p1, hi, lh, eh) = match top_or(rows, ts) { Some(x) => x, None => return None };
    let (p2, lo, ll, el) = match top_or(rows, &ng) { Some(x) => x, None => return None };
    if (ts.len() == 3 && !p1 && !p2) || lo == i128::MIN { return None; }
    match snap_ends(ts, 64, r, cw, false, (hi, lh, eh), (-lo, ll, el)) {
        Some(j) => if j.lo2 == j.hi2 { Some(j) } else { None },
        None => None,
    }
}

/// A residue congruence `star` leaves in other names than its rows: modulus under 2^64, two terms or more, over `Post`.
fn residue(cr: &CRow) -> bool { cr.t >= 1 && cr.t < 64 && cr.ts.len() >= 2 && cr.ts.len() <= 8 && !has_pre(&cr.ts) }

/// The equality that lets a congruence drop `v`: `v` itself at a point window, else `v - y` for its longest-lived equal `y`.
fn name_of(v: Var, rows: &Vec<Row>, es: &Vec<(Var, Var, i128, usize, usize)>) -> Option<Snap> {
    let mut ts: Vec<(EV, i128)> = Vec::new();
    ts.push((EV::Post(v), 1));
    if let Some(j) = snap_of(rows, &ts, 0, 0, CWit { kc: Vec::new(), ke: Vec::new() }, true) { if j.lo2 == j.hi2 { return Some(j); } }
    let mut best: Option<Var> = None;
    let mut k = 0;
    while k < es.len()
        invariant k <= es.len(),
        decreases es.len() - k,
    {
        if crate::rel_x::eq_var(es[k].0, v) && match best { Some(b) => crate::infer_gfm::longer(es[k].1, b), None => true } { best = Some(es[k].1); }
        k += 1;
    }
    match best {
        Some(y) => { ts.push((EV::Post(y), -1)); snap_of(rows, &ts, 0, 0, CWit { kc: Vec::new(), ke: Vec::new() }, true) },
        None => None,
    }
}

/// `name_of`'s snaps (at modulus 1: any form its bounds pin is an equality) for the variables of the residue congruences:
/// `star` names the rows' classes anew and a congruence takes an equality alone, so without these a tail's
/// `r8 - r7 ≡ 0 (mod 8)` and `r2 + r8 - r6 <= 7` do not meet (memcpy_tail).
fn name_snaps(rc: &Vec<CRow>, rows: &Vec<Row>, js: &mut Vec<Snap>)
    requires old(js).len() <= 48,
    ensures final(js).len() <= 48,
{
    let mut es: Option<Vec<(Var, Var, i128, usize, usize)>> = None;
    let mut k = 0;
    while k < rc.len() && js.len() < 48
        invariant k <= rc.len(), js.len() <= 48,
        decreases rc.len() - k,
    {
        if residue(&rc[k]) {
            if es.is_none() { es = Some(crate::infer_gfm::eq_pairs(rows)); }
            let mut x = 0;
            while x < rc[k].ts.len() && js.len() < 48
                invariant k < rc.len(), x <= rc[k as int].ts.len(), js.len() <= 48,
                decreases rc[k as int].ts.len() - x,
            {
                if let (EV::Post(v), Some(e)) = (rc[k].ts[x].0, &es) {
                    if let Some(j) = name_of(v, rows, e) { if j.lo2 == j.hi2 && !has_snap(js, &j.ts) { js.push(j); } }
                }
                x += 1;
            }
        }
        k += 1;
    }
}

/// `js` has a point on exactly `ts`.
fn has_snap(js: &Vec<Snap>, ts: &Vec<(EV, i128)>) -> bool {
    let mut k = 0;
    while k < js.len()
        invariant k <= js.len(),
        decreases js.len() - k,
    {
        if js[k].lo2 == js[k].hi2 && scale_of(&js[k].ts, ts) == 1 { return true; }
        k += 1;
    }
    false
}

/// Each residue congruence below `n` again in the names the equalities from `n` on give (`name_snaps`).
fn rename_crows(rc: &mut Vec<CRow>, n: usize) {
    let end = rc.len();
    let mut out: Vec<CRow> = Vec::new();
    let mut k = 0;
    while k < n && k < rc.len() && n < end
        invariant k <= n, end == rc.len(),
        decreases n - k,
    {
        if residue(&rc[k]) {
            let mut c = clone_crow(&rc[k]);
            let mut hit = false;
            let mut z = n;
            while z < end
                invariant n <= z <= end, end == rc.len(),
                decreases end - z,
            {
                let e = &rc[z];
                let v: Option<Var> = if e.t != 64 { None } else if e.ts.len() == 1 && e.ts[0].1 == 1 { match e.ts[0].0 { EV::Post(v) => Some(v), _ => None } }
                    else if e.ts.len() == 2 { match crate::infer_gfm::diff_of(&Row { ts: clone_ts(&e.ts), c: 0, li: Vec::new(), le: Vec::new() }) {
                        Some((x, y, _)) => if crate::infer_gfm::longer(y, x) { Some(x) } else { None }, None => None } }
                    else { None };
                if let Some(v) = v {
                    let a = coef(&c.ts, EV::Post(v));
                    if a != 0 { if let Some(c2) = crow_sub2(&c, a, e) { c = c2; hit = true; } }
                }
                z += 1;
            }
            if hit && c.ts.len() > 0 { out.push(c); }
        }
        k += 1;
    }
    rc.append(&mut out);
}

/// J's snaps on an edge whose projected rows and congruence rows are `s`'s, successor `b`: each congruence over
/// `Post` alone, and each point window of an unsigned number (its equality). `p` gains their premises, `s` their
/// rows (an empty window its contradiction); `ws` narrow `b`'s windows to the snapped ones (`nb`).
fn jsnap(p: PremX, s: &mut Sys, b: &AbsState) -> (PremX, Vec<Snap>, Vec<Narrow>, AbsState) {
    let mut js: Vec<Snap> = Vec::new();
    let nb0 = clone_state(b);
    if s.dead.is_some() || b.gpr.len() != 16 || !wf_x(b) { return (p, js, Vec::new(), nb0); }
    let mut k = 0;
    while k < s.rc.len() && js.len() < 32
        invariant k <= s.rc.len(), js.len() <= 32,
        decreases s.rc.len() - k,
    {
        let cr = &s.rc[k];
        if cr.t >= 1 && cr.t <= 64 && !has_pre(&cr.ts) && cr.ts.len() > 0 {
            match cwit_of(&cr.kc, &cr.ke) {
                Some(cw) => match snap_by(&s.ri, &cr.ts, cr.t, cr.r, clone_cwit(&cw), false, cr.t == 64 && len_sum(&cr.ts, b)) {
                    Some(j) => js.push(j),
                    // NUMC: a register's residue snapped by a two-row bound (pkcs8's `r9 = r8 & ~3 >= r8 - 3`, `r8 >= 4`)
                    None => match if cr.t < 64 { snap_by2(&s.ri, &cr.ts, cr.t, cr.r, cw, false, false, true) } else { pair_snap(&s.ri, &cr.ts, cr.r, cw) } { Some(j) => js.push(j), None => {} },
                },
                None => {},
            }
        }
        k += 1;
    }
    let mut k = 0;
    while k < 16 && js.len() < 48
        invariant k <= 16, js.len() <= 48,
        decreases 16 - k,
    {
        if k < b.gpr.len() {
            let v = b.gpr[k];
            if matches!(v.kind, Kind::Num) && v.range.lo == v.range.hi && v.range.lo >= 0 {
                let mut ts: Vec<(EV, i128)> = Vec::new();
                ts.push((EV::Post(Var::G(crate::decode_core::gpr_of_x(k as u8))), 1));
                match snap_of(&s.ri, &ts, 0, 0, CWit { kc: Vec::new(), ke: Vec::new() }, true) { Some(j) => js.push(j), None => {} }
            }
        }
        k += 1;
    }
    name_snaps(&s.rc, &s.ri, &mut js);
    if js.len() == 0 {
        let mut ws: Vec<Narrow> = Vec::new();
        sig_narrows(&s.ri, b, &mut ws);
        top_narrows(&s.ri, b, &mut ws);
        let nb = if ws.len() == 0 { nb0 } else { wnar_x(b, &ws) };
        return (p, js, ws, nb);
    }
    let (np, ne) = (p.pi.len() as u64, p.pe.len() as u64);
    let nj = js.len() as u64;
    if np > LIM as u64 || ne > LIM as u64 { return (p, Vec::new(), Vec::new(), nb0); }
    let q = match jprem_x(clone_prem(&p), &js) { Some(q) => q, None => { return (p, Vec::new(), Vec::new(), nb0); } };
    let mut ws: Vec<Narrow> = Vec::new();
    let nrc = s.rc.len();
    let mut x: usize = 0;
    while x < js.len()
        invariant x <= js.len(), np <= LIM as u64, ne <= LIM as u64, nj == js.len(), js.len() <= 48, b.gpr.len() == 16,
        decreases js.len() - x,
    {
        let j = &js[x];
        let xi = x as u64;
        if j.hi2 == i128::MIN || j.lo2 == i128::MIN { return (p, Vec::new(), Vec::new(), nb0); }
        let (ih, il, ie) = (np + 2 * xi, np + 2 * xi + 1, ne + xi);
        let mut li: Vec<(u64, i128)> = Vec::new();
        li.push((ih, 1));
        s.ri.push(Row { ts: clone_ts(&j.ts), c: -j.hi2, li, le: Vec::new() });
        match ev_comb(&j.ts, -1, &j.ts, 0) {
            Some(nts) => { let mut li: Vec<(u64, i128)> = Vec::new(); li.push((il, 1)); s.ri.push(Row { ts: nts, c: j.lo2, li, le: Vec::new() }); },
            None => {},
        }
        if j.lo2 == j.hi2 {
            let mut ke: Vec<(u64, i128)> = Vec::new();
            ke.push((ie, 1));
            s.rc.push(CRow { ts: clone_ts(&j.ts), r: j.lo2, t: 64, kc: Vec::new(), ke });
        }
        if j.lo2 > j.hi2 && j.hi2 > -LIM && j.lo2 < LIM && s.dead.is_none() {
            let mut li: Vec<(u64, i128)> = Vec::new();
            li.push((ih, 1));
            li.push((il, 1));
            s.dead = Some(Row { ts: Vec::new(), c: j.lo2 - j.hi2, li, le: Vec::new() });
        }
        if j.ts.len() == 1 && j.ts[0].1 == 1 && j.lo2 <= j.hi2 {
            match j.ts[0].0 {
                EV::Post(Var::G(r)) => {
                    let v = b.gpr[gi(r) as usize];
                    if matches!(v.kind, Kind::Num) && (v.range.lo >= 0 || v.range.hi < v.range.lo + 0x1_0000_0000_0000_0000i128)
                        && (j.lo2 >= 0 || j.lo2 >= v.range.lo) && (j.lo2 > v.range.lo || j.hi2 < v.range.hi) {
                        let mut lh: Vec<(u64, u64)> = Vec::new();
                        lh.push((ih, 1));
                        let mut ll: Vec<(u64, u64)> = Vec::new();
                        ll.push((il, 1));
                        ws.push(Narrow { r, lo: j.lo2, hi: j.hi2, fl: FWit { li: ll, le: Vec::new(), mu: 1 }, fh: FWit { li: lh, le: Vec::new(), mu: 1 } });
                    }
                },
                _ => {},
            }
        }
        x += 1;
    }
    rename_crows(&mut s.rc, nrc);
    sig_narrows(&s.ri, b, &mut ws);
    top_narrows(&s.ri, b, &mut ws);
    let nb = wnar_x(b, &ws);
    (q, js, ws, nb)
}

/// `two_low`'s fuel for `walk`: it runs for a window that reaches below 0 alone.
const WALK_LOW: u64 = 50_000;

/// `0 <= v` as two rows of `rows`, `-v + r + c <= 0` and `-r + d <= 0` with `c + d >= 0`, or as a chain of more (`walk`:
/// the rows are not yet in their classes' names, `v = r0 + 1 - k`, `r0 + 1 = n`, `k <= n`).
fn two_low(rows: &Vec<Row>, v: EV) -> Option<(Vec<(u64, i128)>, Vec<(u64, i128)>)> {
    let mut k = 0;
    while k < rows.len()
        invariant k <= rows.len(),
        decreases rows.len() - k,
    {
        let x = &rows[k];
        if x.ts.len() >= 2 && smc(x.c) && coef(&x.ts, v) == -1 {
            let mut t: Vec<(EV, i128)> = Vec::new();
            t.push((v, -1));
            // `-v - (-v + r) = -r`
            if let Some(y) = ev_comb(&t, 1, &x.ts, -1) {
                if let Some((h, li, le)) = row_top(rows, &y) {
                    if h <= x.c {
                        if let (Some(a), Some(b)) = (ix_comb(&li, 1, &x.li, 1), ix_comb(&le, 1, &x.le, 1)) { return Some((a, b)); }
                    }
                }
            }
        }
        k += 1;
    }
    let mut t: Vec<(EV, i128)> = Vec::new();
    t.push((v, -1));
    let mut fuel = WALK_LOW;
    match crate::infer_gfm::walk(rows, &t, 0, &mut fuel) { Some((li, le, 1)) => Some((li, le)), _ => None }
}

/// NUMB2: each signed window of `b` (narrower than 2^64) that `rows` bound to `[lo, hi]` with `lo >= 0` narrows to it,
/// unless `ws` already narrows its register (memcpy's `n - min(n, k)`: its window reaches below 0, its facts do not).
fn sig_narrows(rows: &Vec<Row>, b: &AbsState, ws: &mut Vec<Narrow>) {
    let mut k: usize = 0;
    while k < 16 && k < b.gpr.len()
        invariant k <= 16,
        decreases 16 - k,
    {
        let v = b.gpr[k];
        if matches!(v.kind, Kind::Num) && v.range.lo < 0 && v.range.hi < v.range.lo + 0x1_0000_0000_0000_0000i128 {
            let r = crate::decode_core::gpr_of_x(k as u8);
            let mut seen = false;
            let mut z: usize = 0;
            while z < ws.len()
                invariant z <= ws.len(),
                decreases ws.len() - z,
            {
                if gi(ws[z].r) == gi(r) { seen = true; }
                z += 1;
            }
            let mut ts: Vec<(EV, i128)> = Vec::new();
            ts.push((EV::Post(Var::G(r)), 1));
            if !seen {
                // the upper end: a row's, else the window's own (`nar_ok` needs no witness for it)
                let (hi, fh) = match bound_of(rows, &ts, true) {
                    Some((h, lh, eh)) if h < v.range.hi => match fwit_of(&lh, &eh, 1) { Some(w) => (h, w), None => (v.range.hi, FWit { li: Vec::new(), le: Vec::new(), mu: 1 }) },
                    _ => (v.range.hi, FWit { li: Vec::new(), le: Vec::new(), mu: 1 }),
                };
                let mut got = false;
                match bound_of(rows, &ts, false) {
                    Some((lo, ll, el)) => if 0 <= lo && lo <= hi {
                        match fwit_of(&ll, &el, 1) { Some(fl) => { got = true; ws.push(Narrow { r, lo, hi, fl, fh: clone_fwit(&fh) }); }, None => {} }
                    },
                    None => {},
                }
                // no row bounds it below: 0 by two of them through a variable the step keeps (`n = s - 1`, `k <= s - 1`)
                if !got && 0 <= hi {
                    if let Some((li, le)) = two_low(rows, EV::Post(Var::G(r))) {
                        if let Some(fl) = fwit_of(&li, &le, 1) { got = true; ws.push(Narrow { r, lo: 0, hi, fl, fh: clone_fwit(&fh) }); }
                    }
                }
                // a counter that runs down from 0 past `below_zero`'s first step: the lower end two rows give, below 0 (NUMB5)
                if !got && v.range.lo < -512 {
                    if let Some((lo, ll, el)) = ubound2(rows, EV::Post(Var::G(r)), false, false) {
                        if v.range.lo < lo && lo < 0 && lo <= hi {
                            if let Some(fl) = fwit_of(&ll, &el, 1) { ws.push(Narrow { r, lo, hi, fl, fh }); }
                        }
                    }
                }
            }
        }
        k += 1;
    }
}

/// Each register whose window reaches past 2^32 and that `rows` bound, by one row or two, under it and 2^62 narrows to
/// `[lo, 2^z - 1]` or `[lo, 2^z]`, unless `ws` already narrows it: a length loaded from a slot has the slot's window, and an AND's mask or a
/// 32-bit move keep a fact only under one (`gdom_prem::mcov`). A power of two, so a bound that creeps in a loop does
/// not move the window at each visit.
fn top_narrows(rows: &Vec<Row>, b: &AbsState, ws: &mut Vec<Narrow>) {
    let mut k: usize = 0;
    while k < 16 && k < b.gpr.len()
        invariant k <= 16,
        decreases 16 - k,
    {
        let v = b.gpr[k];
        if matches!(v.kind, Kind::Num) && 0 <= v.range.lo && v.range.hi >= 0x1_0000_0000 {
            let r = crate::decode_core::gpr_of_x(k as u8);
            let mut seen = false;
            let mut z: usize = 0;
            while z < ws.len()
                invariant z <= ws.len(),
                decreases ws.len() - z,
            {
                if gi(ws[z].r) == gi(r) { seen = true; }
                z += 1;
            }
            if !seen {
                let bd = match ubound2(rows, EV::Post(Var::G(r)), false, true) {
                    Some(x) if x.0 < LIM => Some(x),
                    // the largest length, by more rows: the start of a range whose end is in a view (`r7 + r0 <= r6 <= len`)
                    _ => if v.range.hi >= LIM && in_long(rows, EV::Post(Var::G(r)), 1) { len_top(rows, EV::Post(Var::G(r))) } else { None },
                };
                if let Some((h, li, le)) = bd {
                    let mut hi: i128 = 255;
                    let mut n: u8 = 0;
                    while n < 54 && hi < h
                        invariant n <= 54, 0 <= hi,
                        decreases 54 - n,
                    {
                        // a buffer's size is often the power itself
                        if hi + 1 == h { hi = h; } else { hi = if hi <= LIM { 2 * hi + 1 } else { hi }; }
                        n += 1;
                    }
                    if h <= hi && hi < LIM && hi < v.range.hi && v.range.lo <= hi {
                        // `nar_ok` spares only the upper end a witness
                        let mut ts: Vec<(EV, i128)> = Vec::new();
                        ts.push((EV::Post(Var::G(r)), 1));
                        if let (Some(fh), Some((lo, ll, el))) = (fwit_of(&li, &le, 1), bound_of(rows, &ts, false)) {
                            if v.range.lo <= lo && lo <= hi {
                                if let Some(fl) = fwit_of(&ll, &el, 1) { ws.push(Narrow { r, lo, hi, fl, fh }); }
                            }
                        }
                    }
                }
            }
        }
        k += 1;
    }
}

/// Does a row of three terms or more hold `sg * x`?
fn in_long(rows: &Vec<Row>, x: EV, sg: i128) -> bool {
    let mut k = 0;
    while k < rows.len()
        invariant k <= rows.len(),
        decreases rows.len() - k,
    {
        if rows[k].ts.len() >= 3 && coef(&rows[k].ts, x) == sg { return true; }
        k += 1;
    }
    false
}

/// `x <= PTR_MAX` by a chain of rows (`walk`).
fn len_top(rows: &Vec<Row>, x: EV) -> Option<(i128, Vec<(u64, i128)>, Vec<(u64, i128)>)> {
    let mut ts: Vec<(EV, i128)> = Vec::new();
    ts.push((x, 1));
    let mut fuel = WALK_LOW;
    match walk(rows, &ts, -PTR_MAX, &mut fuel) { Some((li, le, mu)) => if mu == 1 { Some((PTR_MAX, li, le)) } else { None }, None => None }
}

/// The best upper (with `up`; else lower) bound on `x` from `rows`, with its provenance: one row on `x` alone
/// (`bound_of`), or a row `x + m·y + c <= 0` plus a bound on `y` (a number bounded by a length, the length by its
/// window). With `len`, only the latter with `y` a length.
fn ubound2(rows: &Vec<Row>, x: EV, len: bool, up: bool) -> Option<(i128, Vec<(u64, i128)>, Vec<(u64, i128)>)> {
    let mut ts: Vec<(EV, i128)> = Vec::new();
    ts.push((x, 1));
    let sg: i128 = if up { 1 } else { -1 };
    let mut best = if len { None } else { bound_of(rows, &ts, up) };
    let mut k = 0;
    while k < rows.len()
        invariant k <= rows.len(),
        decreases rows.len() - k,
    {
        let a = &rows[k];
        if a.ts.len() == 2 && coef(&a.ts, x) == sg && -LIM < a.c && a.c < LIM {
            let y = if eq_ev(a.ts[0].0, x) { a.ts[1] } else { a.ts[0] };
            // `x + m·y + c <= 0` reads `y`'s lower end for `m > 0`, its upper for `m < 0` (likewise `-x + m·y + c <= 0`)
            let m = y.1;
            if (m == 1 || m == -1 || (!len && -0x1_0000 < m && m < 0x1_0000)) && m != 0 && (!len || matches!(y.0, EV::Post(Var::L(_)))) {
                let am = if m < 0 { -m } else { m };
                let mut yt: Vec<(EV, i128)> = Vec::new();
                yt.push((y.0, 1));
                match bound_of(rows, &yt, m < 0) {
                    Some((h2, l2, e2)) => if -LIM < h2 && h2 < LIM {
                        let mh = match m.checked_mul(h2) { Some(z) => z, None => CLIM };
                        let h = if !(-CLIM < mh && mh < CLIM) { if up { CLIM } else { -CLIM } } else if up { -mh - a.c } else { mh + a.c };
                        let better = match &best { Some((b0, _, _)) => if up { h < *b0 } else { h > *b0 }, None => true };
                        if better {
                            match (ix_comb(&a.li, 1, &l2, am), ix_comb(&a.le, 1, &e2, am)) {
                                (Some(li), Some(le)) => { best = Some((h, li, le)); },
                                _ => {},
                            }
                        }
                    },
                    None => {},
                }
            }
        }
        k += 1;
    }
    best
}

/// NUM-C: an edge that refines a register's window (`jcc`'s `test r, r; je` not taken: `r >= 1`) is dead when the
/// projected rows bound that register on both sides past each other (`r <= y`, `y <= 0`: rsa's mul_into, whose
/// `r8 = r2 = 0` the projection keeps as `Post` rows it never eliminates); the two bounds' sum is the `1 <= 0` row.
fn win_dead(rows: &Vec<Row>, a: &AbsState, b: &AbsState) -> Option<Row> {
    if a.gpr.len() != 16 || b.gpr.len() != 16 { return None; }
    let mut k = 0;
    while k < 16
        invariant k <= 16, a.gpr.len() == 16, b.gpr.len() == 16,
        decreases 16 - k,
    {
        if a.gpr[k].range.lo != b.gpr[k].range.lo || a.gpr[k].range.hi != b.gpr[k].range.hi {
            let x = EV::Post(Var::G(crate::decode_core::gpr_of_x(k as u8)));
            match (ubound2(rows, x, false, true), ubound2(rows, x, false, false)) {
                (Some((hu, lu, eu)), Some((hl, ll, el))) => if hu < hl && -LIM < hu && hl < LIM {
                    match (ix_comb(&lu, 1, &ll, 1), ix_comb(&eu, 1, &el, 1)) {
                        (Some(li), Some(le)) => { return Some(Row { ts: Vec::new(), c: hl - hu, li, le }); },
                        _ => {},
                    }
                },
                _ => {},
            }
        }
        k += 1;
    }
    None
}

/// Each row of `rows` with three variables or more, less those `w`'s windows hold at one point: the span fact
/// `rdi + r9 <= L1 + 1` at `rdi = 0` bounds `r9`, whether or not `r9 <= L1 + 1` is kept beside it (b64_dec_into).
fn less_points(rows: &Vec<Row>, w: &Vec<Row>) -> Vec<Row> {
    let mut out: Vec<Row> = Vec::new();
    let mut k = 0;
    while k < rows.len()
        invariant k <= rows.len(),
        decreases rows.len() - k,
    {
        let r = &rows[k];
        if r.ts.len() >= 3 && -LIM < r.c && r.c < LIM {
            let mut ts: Vec<(EV, i128)> = Vec::new();
            let mut c: Option<i128> = Some(r.c);
            let mut q = 0;
            while q < r.ts.len()
                invariant q <= r.ts.len(), k < rows.len(),
                decreases r.ts.len() - q,
            {
                let (v, a) = r.ts[q];
                let mut one: Vec<(EV, i128)> = Vec::new();
                one.push((v, 1));
                match (bound_of(w, &one, true), bound_of(w, &one, false)) {
                    (Some((h, _, _)), Some((l, _, _))) if h == l => {
                        c = match (c, a.checked_mul(h)) { (Some(c), Some(m)) => c.checked_add(m), _ => None };
                    },
                    _ => { ts.push((v, a)); },
                }
                q += 1;
            }
            if let Some(c) = c { if ts.len() < r.ts.len() && ts.len() > 0 { out.push(Row { ts, c, li: Vec::new(), le: Vec::new() }); } }
        }
        k += 1;
    }
    out
}

/// A widening threshold: an unsigned number window that join `j` widened to `2^64 - 1` while the old window `old` and
/// the incoming `s` stay under the bound `h` its facts give by a length (`ubound2`: `x <= y + c` with `y` a length,
/// and the length's window) is capped at `h`, so `inc` stays exact and does not wrap it to 0. Edges into the entry
/// narrow to it (`pick`).
fn len_caps(j: &mut AbsState, g: &GRel, old: &AbsState, s: &AbsState) -> bool {
    if j.gpr.len() != 16 || old.gpr.len() != 16 || s.gpr.len() != 16 { return false; }
    let mut hit = false;
    let w = wins(j);
    let rows = cat_rows(&rows_of(g), &w);
    let rows = cat_rows(&rows, &less_points(&rows, &w));
    let mut k: usize = 0;
    while k < 16
        invariant k <= 16, j.gpr.len() == 16, old.gpr.len() == 16, s.gpr.len() == 16,
        decreases 16 - k,
    {
        let v = j.gpr[k];
        // a length on either side (its window is an offset) is covered by a full window only (`le_val`)
        if matches!(v.kind, Kind::Num) && 0 <= v.range.lo && v.range.hi == 0xffff_ffff_ffff_ffffi128
            && matches!(old.gpr[k].kind, Kind::Num) && matches!(s.gpr[k].kind, Kind::Num) {
            match ubound2(&rows, EV::Post(Var::G(crate::decode_core::gpr_of_x(k as u8))), true, true) {
                Some((h, _, _)) => if v.range.lo <= h && h < v.range.hi && old.gpr[k].range.hi <= h && s.gpr[k].range.hi <= h {
                    j.gpr.set(k, AbsVal { range: Range { lo: v.range.lo, hi: h, lt: v.range.lt }, ..v });
                    hit = true;
                },
                None => {},
            }
        }
        k += 1;
    }
    hit
}

/// Narrows into `xw` and their rows into `out` (upper, lower): each unsigned number window of `b` (`0 <= lo`) that
/// ends above the target `t`'s and whose upper end `rows` lower (`ubound2`; WRAP-NE's `i <= len`), unless `ws` already
/// narrows its register. Numbers only (pointers are PTR-NARROW's).
fn uns_narrows(rows: &Vec<Row>, b: &AbsState, ws: &Vec<Narrow>, t: &AbsState, xw: &mut Vec<Narrow>, out: &mut Vec<Row>) {
    let mut k: usize = 0;
    while k < 16 && k < b.gpr.len()
        invariant k <= 16,
        decreases 16 - k,
    {
        let v = b.gpr[k];
        let r = crate::decode_core::gpr_of_x(k as u8);
        if matches!(v.kind, Kind::Num) && 0 <= v.range.lo && v.range.lo <= v.range.hi && k < t.gpr.len() && t.gpr[k].range.hi < v.range.hi {
            let mut seen = false;
            let mut z: usize = 0;
            while z < ws.len()
                invariant z <= ws.len(),
                decreases ws.len() - z,
            {
                if gi(ws[z].r) == gi(r) { seen = true; }
                z += 1;
            }
            if !seen {
                match ubound2(rows, EV::Post(Var::G(r)), false, true) {
                    Some((hi, lh, eh)) => if v.range.lo <= hi && hi < v.range.hi {
                        match (fwit_of(&lh, &eh, 1), ubound2(rows, EV::Post(Var::G(r)), false, false)) {
                            (Some(fh), Some((lo, ll, el))) => if 0 <= lo && lo <= hi {
                                match fwit_of(&ll, &el, 1) {
                                    Some(fl) => {
                                        xw.push(Narrow { r, lo, hi, fl, fh });
                                        let mut t1: Vec<(EV, i128)> = Vec::new();
                                        t1.push((EV::Post(Var::G(r)), 1));
                                        let mut t2: Vec<(EV, i128)> = Vec::new();
                                        t2.push((EV::Post(Var::G(r)), -1));
                                        out.push(Row { ts: t1, c: -hi, li: lh, le: eh });
                                        out.push(Row { ts: t2, c: lo, li: ll, le: el });
                                    },
                                    None => {},
                                }
                            },
                            _ => {},
                        }
                    },
                    None => {},
                }
            }
        }
        k += 1;
    }
}

/// `ts`'s coefficients are all multiples of `m`.
fn zmod(ts: &Vec<(EV, i128)>, m: i128) -> bool {
    if m <= 0 { return false; }
    let mut k = 0;
    while k < ts.len()
        invariant k <= ts.len(), m > 0,
        decreases ts.len() - k,
    {
        if ts[k].1 % m != 0 { return false; }
        k += 1;
    }
    true
}

/// `x - y` is zero (`m == 0`) or has every coefficient a multiple of `m`: `ev_comb`'s answer without the sum (most
/// pairs `pair_bound` tries fail here).
fn sub_zero(x: &Vec<(EV, i128)>, y: &Vec<(EV, i128)>, m: i128) -> bool {
    if m < 0 { return false; }
    let mut k = 0;
    while k < x.len()
        invariant k <= x.len(), m >= 0,
        decreases x.len() - k,
    {
        match x[k].1.checked_sub(coef(y, x[k].0)) { Some(d) => if d != 0 && (m == 0 || d % m != 0) { return false; }, None => return false }
        k += 1;
    }
    let mut k = 0;
    while k < y.len()
        invariant k <= y.len(), m >= 0,
        decreases y.len() - k,
    {
        if y[k].1 != 0 && (m == 0 || y[k].1 % m != 0) && coef(x, y[k].0) == 0 { return false; }
        k += 1;
    }
    true
}

/// `x` and `y` share a variable.
fn meets(x: &Vec<(EV, i128)>, y: &Vec<(EV, i128)>) -> bool {
    let mut k = 0;
    while k < x.len()
        invariant k <= x.len(),
        decreases x.len() - k,
    {
        if coef(y, x[k].0) != 0 { return true; }
        k += 1;
    }
    false
}

/// Bounds `D + c <= 0` from one row of `rows` or two rows' sum, where `D - g` has every coefficient a multiple of
/// `m` (`m > 0`), or `D == g` exactly (`m == 0`): `(D, -c, li, le)`, at most 8. Only rows meeting `g` are tried.
fn pair_bound(rows: &Vec<Row>, g: &Vec<(EV, i128)>, m: i128, budget: &mut u64) -> Vec<(Vec<(EV, i128)>, i128, Vec<(u64, i128)>, Vec<(u64, i128)>)> {
    let mut out: Vec<(Vec<(EV, i128)>, i128, Vec<(u64, i128)>, Vec<(u64, i128)>)> = Vec::new();
    let mut a = 0;
    while a < rows.len() && *budget > 0 && out.len() < 8
        invariant a <= rows.len(),
        decreases rows.len() - a,
    {
        let ra = &rows[a];
        if meets(&ra.ts, g) && -CLIM < ra.c && ra.c < CLIM {
            match ev_comb(g, 1, &ra.ts, -1) {
                Some(rr) => {
                    let ok1 = if m == 0 { rr.len() == 0 } else { zmod(&rr, m) };
                    if ok1 {
                        out.push((clone_ts(&ra.ts), -ra.c, clone_ix(&ra.li), clone_ix(&ra.le)));
                    } else {
                        let mut bb = a + 1;
                        while bb < rows.len() && *budget > 0 && out.len() < 8
                            invariant bb <= rows.len(),
                            decreases rows.len() - bb,
                        {
                            *budget = *budget - 1;
                            let rb = &rows[bb];
                            if meets(&rb.ts, &rr) && -CLIM < rb.c && rb.c < CLIM {
                                if sub_zero(&rr, &rb.ts, m) {
                                    match (ev_comb(&ra.ts, 1, &rb.ts, 1), ix_comb(&ra.li, 1, &rb.li, 1), ix_comb(&ra.le, 1, &rb.le, 1)) {
                                        (Some(d), Some(li), Some(le)) => match ra.c.checked_add(rb.c) {
                                            Some(c) => { if d.len() > 0 && c > i128::MIN { out.push((d, -c, li, le)); } },
                                            None => {},
                                        },
                                        _ => {},
                                    }
                                }
                            }
                            bb += 1;
                        }
                    }
                },
                None => {},
            }
        }
        a += 1;
    }
    out
}

/// C8 before the projection: for each congruence `L ≡ r (mod 2^t)` of the premises, a form `D` with `D - L` a multiple
/// of `2^t` coefficient-wise, bounded above and below by one or two premises each, so tightly that the snap is a
/// point: the equality `D = lo2` (e.g. `x - 8·(x >> 3) - (x & 7) = 0` at `and $7`). `L`'s witness serves `D`.
fn pair_snaps(s0: &Sys) -> Vec<Snap> {
    let mut js: Vec<Snap> = Vec::new();
    let mut budget: u64 = 4096;
    let cands = cong_pairs(&s0.rc);
    let mut k = 0;
    while k < cands.len() && js.len() < 8
        invariant k <= cands.len(),
        decreases cands.len() - k,
    {
        let cr = &cands[k];
        // each pair and each residue under 2^64 its own budget, enough for ~200 rows: the copies' and points' congruences
        // cannot starve them (NUMB3; docs/rca/2026-12-22-ctasm-rep-end.md)
        if k >= s0.rc.len() || cr.t < 64 { budget = 0x1_0000; }
        if cr.t >= 1 && cr.t <= 64 && cr.ts.len() > 0 && -LIM < cr.r && cr.r < LIM {
            let m = p2(cr.t);
            let r = cr.r;
            let his = pair_bound(&s0.ri, &cr.ts, m, &mut budget);
            let mut h = 0;
            while h < his.len() && js.len() < 8
                invariant h <= his.len(), 1 <= m <= 0x1_0000_0000_0000_0000, -LIM < r < LIM,
                decreases his.len() - h,
            {
                let (d, hi, lh, eh) = (&his[h].0, his[h].1, &his[h].2, &his[h].3);
                // two bounds of one form give its point once: the eight are for eight forms
                match if has_snap(&js, d) { None } else { ev_comb(d, -1, d, 0) } {
                    Some(nd) => {
                        let los = pair_bound(&s0.ri, &nd, 0, &mut budget);
                        let mut l = 0;
                        while l < los.len() && js.len() < 8
                            invariant l <= los.len(), 1 <= m <= 0x1_0000_0000_0000_0000, -LIM < r < LIM,
                            decreases los.len() - l,
                        {
                            let lo = los[l].1;
                            let lo = if lo == i128::MIN { 0 } else { -lo };
                            if -LIM < hi && hi < LIM && -LIM < lo && lo < LIM && lo <= hi {
                                let dh = (hi - r) % m;
                                let dh = if dh < 0 { dh + m } else { dh };
                                let dl = (r - lo) % m;
                                let dl = if dl < 0 { dl + m } else { dl };
                                if lo + dl == hi - dh {
                                    match (fwit_of(lh, eh, 1), fwit_of(&los[l].2, &los[l].3, 1), cwit_of(&cr.kc, &cr.ke)) {
                                        (Some(fh), Some(fl), Some(cw)) => {
                                            js.push(Snap { ts: clone_ts(d), t: cr.t, r: cr.r, lo, hi, lo2: lo + dl, hi2: hi - dh, fl, fh, cw });
                                            l = los.len();
                                        },
                                        _ => {},
                                    }
                                }
                            }
                            if l < los.len() { l += 1; }
                        }
                    },
                    None => {},
                }
                h += 1;
            }
        }
        k += 1;
    }
    js
}

/// `rc`, then the sum and the difference of each two of its congruences (at most 32 more): memcpy's tail needs
/// `rdx' - rdx ≡ 0` (`and $7`) less `rdi - dst - k ≡ 0` (`rep movsq`), both mod 8 (NUMB3).
fn cong_pairs(rc: &Vec<CRow>) -> Vec<CRow> {
    let mut out: Vec<CRow> = Vec::new();
    let mut k = 0;
    while k < rc.len()
        invariant k <= rc.len(),
        decreases rc.len() - k,
    {
        out.push(clone_crow(&rc[k]));
        k += 1;
    }
    if rc.len() > 4096 { return out; }
    let cap = rc.len() + 32;
    let mut k = 0;
    while k < rc.len() && out.len() < cap
        invariant k <= rc.len(),
        decreases rc.len() - k,
    {
        let mut l = k + 1;
        while l < rc.len() && out.len() < cap
            invariant l <= rc.len(), k < rc.len(),
            decreases rc.len() - l,
        {
            if rc[k].t >= 1 && rc[l].t >= 1 && rc[k].t < 64 && rc[l].t < 64 && !meets(&rc[k].ts, &rc[l].ts) {
                match crow_sub2(&rc[k], 1, &rc[l]) { Some(c) => out.push(c), None => {} }
                match crow_sub2(&rc[k], -1, &rc[l]) { Some(c) => out.push(c), None => {} }
            }
            l += 1;
        }
        k += 1;
    }
    out
}

/// A premise with no variable and a positive constant (EMPTY's `1 <= 0`): the edge is dead.
fn const_dead(p: &PremX) -> Option<Row> {
    let mut k = 0;
    while k < p.pi.len()
        invariant k <= p.pi.len(),
        decreases p.pi.len() - k,
    {
        if p.pi[k].ts.len() == 0 && p.pi[k].c > 0 && p.pi[k].c < CLIM {
            let mut li: Vec<(u64, i128)> = Vec::new();
            li.push((k as u64, 1));
            return Some(Row { ts: Vec::new(), c: p.pi[k].c, li, le: Vec::new() });
        }
        k += 1;
    }
    None
}

fn clone_snap(j: &Snap) -> Snap {
    Snap { ts: clone_ts(&j.ts), t: j.t, r: j.r, lo: j.lo, hi: j.hi, lo2: j.lo2, hi2: j.hi2, fl: clone_fwit(&j.fl), fh: clone_fwit(&j.fh), cw: clone_cwit(&j.cw) }
}

fn clone_snaps(v: &Vec<Snap>) -> Vec<Snap> {
    let mut out: Vec<Snap> = Vec::new();
    let mut k = 0;
    while k < v.len()
        invariant k <= v.len(),
        decreases v.len() - k,
    { out.push(clone_snap(&v[k])); k += 1; }
    out
}

fn clone_nars(v: &Vec<Narrow>) -> Vec<Narrow> {
    let mut out: Vec<Narrow> = Vec::new();
    let mut k = 0;
    while k < v.len()
        invariant k <= v.len(),
        decreases v.len() - k,
    {
        let w = &v[k];
        out.push(Narrow { r: w.r, lo: w.lo, hi: w.hi, fl: clone_fwit(&w.fl), fh: clone_fwit(&w.fh) });
        k += 1;
    }
    out
}

/// `f` (a successor `b`'s facts) entails every fact of `g` (entry `c`'s), over variables meaning the same.
fn gcovers(g: &GRel, c: &AbsState, f: &GRel, b: &AbsState, fuel: &mut u64) -> bool {
    if c.gpr.len() != 16 || b.gpr.len() != 16 { return false; }
    let rb = cat_rows(&rows_of(f), &wins(b));
    let cb = classes(&rb);
    let mut k = 0;
    while k < g.fs.len()
        invariant k <= g.fs.len(), c.gpr.len() == 16, b.gpr.len() == 16,
        decreases g.fs.len() - k,
    {
        // a span fact `mirror` found by the chain search is covered the same way, or the loop never settles
        if !(tgt_ok_x(b, c, &g.fs[k].ts) && (by_class(&rb, &cb, &g.fs[k]) || ent(&rb, &g.fs[k], fuel) || chain_in(&rb, &g.fs[k], fuel))) { return false; }
        k += 1;
    }
    let mut k = 0;
    while k < g.cs.len()
        invariant k <= g.cs.len(), c.gpr.len() == 16, b.gpr.len() == 16,
        decreases g.cs.len() - k,
    {
        // a point's congruence `gjoin` kept is covered by the incoming windows, or the loop never settles
        if !(ctgt_ok_x(b, c, &g.cs[k].ts) && (cent(&f.cs, &g.cs[k], fuel) || cwin(b, &g.cs[k]))) { return false; }
        k += 1;
    }
    true
}

/// `f` less the facts whose variables change meaning from `b` to `c`.
fn keep_ok(f: &GRel, b: &AbsState, c: &AbsState) -> GRel {
    let mut out = gnone();
    if b.gpr.len() != 16 || c.gpr.len() != 16 { return out; }
    let mut k = 0;
    while k < f.fs.len()
        invariant k <= f.fs.len(), b.gpr.len() == 16, c.gpr.len() == 16,
        decreases f.fs.len() - k,
    {
        if tgt_ok_x(b, c, &f.fs[k].ts) { out.fs.push(clone_gf(&f.fs[k])); }
        k += 1;
    }
    let mut k = 0;
    while k < f.cs.len()
        invariant k <= f.cs.len(), b.gpr.len() == 16, c.gpr.len() == 16,
        decreases f.cs.len() - k,
    {
        if ctgt_ok_x(b, c, &f.cs[k].ts) { out.cs.push(clone_gc(&f.cs[k])); }
        k += 1;
    }
    out
}

/// `j` with a number's window that fell below 0 from the entry `c`'s taken as any number: `widen_range` stops a falling
/// end at 0 alone, so a counter that ends below it (`rax = n - 1 - i` past `n`) fell by one a visit, for ever.
fn below_zero(j: AbsState, c: &AbsState) -> AbsState {
    let mut j = j;
    let mut k = 0;
    while k < j.gpr.len() && k < c.gpr.len()
        invariant k <= j.gpr.len(),
        decreases j.gpr.len() - k,
    {
        let v = j.gpr[k];
        if matches!(v.kind, Kind::Num) && v.range.lo < 0 && v.range.lo < c.gpr[k].range.lo {
            // a counter that only runs down from 0 (`rax = -8·i`) keeps its sign, by two steps
            let r = if v.range.hi <= 0 && v.range.lo >= -512 { Range { lo: -512, hi: v.range.hi, lt: v.range.lt } }
                else if v.range.hi <= 0 && v.range.lo >= -65536 { Range { lo: -65536, hi: v.range.hi, lt: v.range.lt } }
                else { Range { lo: 0, hi: 0xffff_ffff_ffff_ffffi128, lt: None } };
            j.gpr.set(k, AbsVal { sec: v.sec, kind: v.kind, range: r });
        }
        k += 1;
    }
    j
}

/// The largest length of a view (`LEN_MAX`).
const PTR_MAX: i128 = 0x8000_0000_0000;

/// `v`, a pointer whose window a widening left without an end, with the lowest of three that the join `u`'s own is not
/// above: the one its length window (`lens`) and `lt` give, the largest length, and the widest window whose value is still
/// one number (a pointer with none, or 2^64 wide, is related to nothing).
fn ptr_top(v: AbsVal, u: AbsVal, lens: &Vec<(i128, i128)>) -> AbsVal {
    if matches!(v.kind, Kind::Num) || v.range.hi != i128::MAX || v.range.lo < -LIM || v.range.lo > LIM { return v; }
    let hi = if u.range.hi <= PTR_MAX { PTR_MAX } else { v.range.lo + 0xffff_ffff_ffff_ffffi128 };
    let hi = match v.range.lt {
        Some((Sym::ViewLen(q), d)) => if (q as usize) < lens.len() {
            let l = lens[q as usize].1;
            if -LIM < l && l < LIM && u.range.hi <= l + d as i128 - 1 { l + d as i128 - 1 } else { hi }
        } else { hi },
        None => hi,
    };
    if u.range.hi <= hi && v.range.lo <= hi { AbsVal { sec: v.sec, kind: v.kind, range: Range { lo: v.range.lo, hi, lt: v.range.lt } } } else { v }
}

/// `v`, a pointer whose window a widening left without a lower end, with the higher of two that the join `u`'s own is not
/// below: the stack pointer's `sp` for a stack address (nothing below it is accessed), and the lowest whose value is
/// still one number: a pointer without an end is related to nothing (rsasp1's `rsp + n`, `n` first 8, then 1 to 512).
fn ptr_low(v: AbsVal, u: AbsVal, sp: i128) -> AbsVal {
    if matches!(v.kind, Kind::Num) || v.range.lo != i128::MIN || u.range.lo < -PTR_MAX || u.range.lo > PTR_MAX || u.range.hi > PTR_MAX { return v; }
    let lo = if matches!(v.kind, Kind::Ptr(Region::Stack)) && -PTR_MAX < sp && sp <= u.range.lo { sp } else { -PTR_MAX };
    AbsVal { sec: v.sec, kind: v.kind, range: Range { lo, hi: v.range.hi, lt: v.range.lt } }
}

/// `ptr_low` and `ptr_top` on the registers and slots of the widened `j`, `u` the join unwidened.
fn ptr_tops(j: AbsState, u: &AbsState) -> AbsState {
    let mut j = j;
    let sp = if u.gpr.len() == 16 { u.gpr[4].range.lo } else { 0 };
    let mut k = 0;
    while k < j.gpr.len() && k < u.gpr.len()
        invariant k <= j.gpr.len(),
        decreases j.gpr.len() - k,
    {
        let v = ptr_top(ptr_low(j.gpr[k], u.gpr[k], sp), u.gpr[k], &j.lens);
        j.gpr.set(k, v);
        k += 1;
    }
    let mut k = 0;
    while k < j.stk.len()
        invariant k <= j.stk.len(),
        decreases j.stk.len() - k,
    {
        let (o, v) = j.stk[k];
        if let Some(w) = crate::taint_ops::slot_at_x(&u.stk, o) {
            let v = ptr_top(ptr_low(v, w, sp), w, &j.lens);
            j.stk.set(k, (o, v));
        }
        k += 1;
    }
    j
}

/// Record successor `b` (facts `f`) at `pc`: covered, joined into an entry, or a new entry; the changed entry is queued.
/// Over a backward jump, `end_lp` is the address after it: `[pc, end_lp)` is the loop (else it is `pc`).
fn absorb(img: &Image, seed: &Seed, d: u64, st: &mut GSt, pc: u64, end_lp: u64, b: AbsState, f: GRel) {
    let b = crate::infer_norm::live_x(b);
    let lb = crate::infer::lower_bound(&st.at, pc);
    let mut k = lb;
    while k < st.at.len() && st.at[k].0 == pc
        invariant lb <= k <= st.at.len(),
        decreases st.at.len() - k,
    {
        let cov = k < st.gs.len() && crate::infer_call::chain_eq(&b, &st.at[k].1) && le_base_x(&b, &st.at[k].1) && gcovers(&st.gs[k], &st.at[k].1, &f, &b, &mut st.fuel);
        if cov { return; }
        k += 1;
    }
    let end = k;
    let s = crate::infer_norm::points_x(norm_x(clone_state(&b)));
    k = lb;
    while k < end && k < st.at.len() && k < st.gs.len()
        invariant k <= st.at.len(),
        decreases st.at.len() - k,
    {
        if wf_x(&st.at[k].1) && wf_x(&s) && crate::infer_call::chain_eq(&st.at[k].1, &s) {
            let dd = st.at[k].1.depth;
            // Widened over a backward jump alone: every cycle of a call path takes one, and any other entry's ends are those
            // of the loops around it. A window widened in straight code is lost for good (AES's round key address,
            // `16 * round`, whose end no `cmp` names, where the round's own is known).
            let wd = dd >= 3 && pc < end_lp;
            let mut j = join_x(&st.at[k].1, &s, wd);
            if wd {
                let jn = join_x(&st.at[k].1, &s, false);
                let w = clone_state(&j);
                j = crate::infer::thr_ctx_x(img, &mut st.cache, pc, &s, &jn, j);
                j = crate::infer::loop_pull(&crate::infer::loop_consts(img, pc, end_lp), &jn, &w, j);
                j = below_zero(j, &st.at[k].1);
                j = ptr_tops(j, &jn);
            }
            j = crate::infer_norm::wide_x(j);
            j.rel = none();
            if ctx_ok(&st.at[k].1, &s, &j) {
                j = norm_x(j);
                j.rel = none();
                let mut fuel = st.fuel;
                let mut g = gjoin(&st.gs[k], &st.at[k].1, &f, &b, &j, dd >= GW, &mut fuel);
                #[cfg(not(verus_keep_ghost))]
                if std::env::var("CT_PROF").is_ok() { eprintln!("J {:x} {} {}", pc, st.fuel - fuel, dd); }
                if wd && wf_x(&st.at[k].1) {
                    let jn = norm_x(join_x(&st.at[k].1, &s, false));
                    j = fact_thr(j, &jn, &g);
                }
                // the snapped windows stand only while they hold both sides: an edge that cannot narrow into them
                // would find no entry at emission (sha256_cat's `byte_at` argument, INF-10)
                let js = snap_wins(clone_state(&j), &g);
                if wf_x(&js) && wf_x(&b) && le_base_x(&st.at[k].1, &js) && le_base_x(&b, &js) { j = js; }
                if st.caps && len_caps(&mut j, &g, &st.at[k].1, &s) { st.used = true; }
                j.depth = if dd < u64::MAX { dd + 1 } else { dd };
                mirror(img, seed, d, pc, &mut j, &mut g, &mut fuel);
                st.fuel = fuel;
                // a join that changes nothing is a fixpoint: not queued again, whatever the cover test missed
                let same = le_base_x(&j, &st.at[k].1) && le_base_x(&st.at[k].1, &j) && gsub(&g, &st.gs[k]) && gsub(&st.gs[k], &g);
                // the entry stays as its edges were last taken: the same facts in another order may elect other witnesses
                if same { return; }
                let c = clone_state(&j);
                let gc = clone_grel(&g);
                st.at.set(k, (pc, j));
                st.gs.set(k, g);
                unqueue(&mut st.work, pc, &c);
                st.work.push((pc, c, gc));
                return;
            }
        }
        k += 1;
    }
    let mut s = s;
    s.depth = 0;
    s.rel = none();
    let mut g = keep_ok(&f, &b, &s);
    let mut fuel = st.fuel;
    mirror(img, seed, d, pc, &mut s, &mut g, &mut fuel);
    st.fuel = fuel;
    let c = clone_state(&s);
    let gc = clone_grel(&g);
    if end <= st.at.len() && end <= st.gs.len() {
        st.at.insert(end, (pc, s));
        st.gs.insert(end, g);
        st.work.push((pc, c, gc));
    }
}

/// Drops the queued older states of the entry at `pc` that is now `c`: the queue holds the entry once, as it stands.
fn unqueue(w: &mut Vec<(u64, AbsState, GRel)>, pc: u64, c: &AbsState) {
    let mut k = w.len();
    while k > 0
        invariant k <= w.len(),
        decreases k,
    {
        k -= 1;
        if w[k].0 == pc && crate::infer_call::chain_eq(&w[k].1, c) { w.remove(k); }
    }
}

/// An entry's estimated bytes with its facts.
fn ent_mem(s: &AbsState, g: &GRel) -> (r: u128)
    ensures r <= 0x1_0000_0000_0000_0000_0000_0000,
{
    let mut n = state_mem(s);
    let mut k = 0;
    while k < g.fs.len() && n <= GMEM
        invariant k <= g.fs.len(), n <= GMEM + 0x1000_0000_0000_0000_0000,
        decreases g.fs.len() - k,
    {
        n = n + 64 + 64 * (g.fs[k].ts.len() as u128);
        k += 1;
    }
    let mut k = 0;
    while k < g.cs.len() && n <= GMEM
        invariant k <= g.cs.len(), n <= GMEM + 0x1000_0000_0000_0000_0000,
        decreases g.cs.len() - k,
    {
        n = n + 64 + 64 * (g.cs[k].ts.len() as u128);
        k += 1;
    }
    n
}

/// The entries and the worklist hold more than `GMEM`.
fn gover_mem(st: &GSt) -> bool {
    let mut n: u128 = 0;
    let mut k = 0;
    while k < st.at.len() && k < st.gs.len()
        invariant k <= st.at.len(), n <= GMEM,
        decreases st.at.len() - k,
    {
        n = n + ent_mem(&st.at[k].1, &st.gs[k]);
        if n > GMEM { return true; }
        k += 1;
    }
    let mut k = 0;
    while k < st.work.len()
        invariant k <= st.work.len(), n <= GMEM,
        decreases st.work.len() - k,
    {
        n = n + ent_mem(&st.work[k].1, &st.work[k].2);
        if n > GMEM { return true; }
        k += 1;
    }
    false
}

fn fail(msg: &[u8], pc: u64) -> Vec<u8> { cat(&cat(msg, b" at pc 0x"), &crate::infer::hex(pc)) }

/// The work item to take next (INF-5): the deepest frame (lowest `rsp`), so a call is walked to its returns before its
/// caller goes on, then the lowest address, so a loop's body is settled before the code after it (a quarter fewer visits
/// than the shallowest frame first).
fn pick_work(w: &Vec<(u64, AbsState, GRel)>) -> usize {
    if w.len() == 0 { return 0; }
    let mut best = w.len() - 1;
    let mut key = rsp_lo(&w[best].1);
    let mut k = w.len() - 1;
    while k > 0
        invariant k < w.len(), best < w.len(),
        decreases k,
    {
        k -= 1;
        let x = rsp_lo(&w[k].1);
        if x < key || (x == key && w[k].0 < w[best].0) { key = x; best = k; }
    }
    best
}

fn rsp_lo(s: &AbsState) -> i128 { if s.gpr.len() == 16 { s.gpr[4].range.lo } else { i128::MIN } }

/// One pass at stack depth `d`: the entries, their facts, the stack they need and the fuel left.
fn run(img: &Image, sym: u64, seed: &Seed, fuel: u64, d: u64, caps: bool, used: &mut bool) -> Result<(GSt, u64, u64), Vec<u8>> {
    let mut s0 = seed_state_x(seed);
    s0.rel = none();
    let mut st = GSt { at: Vec::new(), gs: Vec::new(), work: Vec::new(), cache: Vec::new(), fuel: GFUEL, caps, used: false };
    // the seed's facts: its windows' premises and scaled length links projected (`gdom_cert::seed_prem`, as `gseed_x`)
    let mut g0 = gnone();
    match crate::gdom_cert::seed_prem_x(seed) {
        Some(p) => {
            let skip: Vec<bool> = Vec::new();
            let mut s = sys_of(&p, &skip, st.fuel);
            project(&mut s, CAP);
            st.fuel = s.fuel;
            let e = Edge { p, rows: s.ri, crs: s.rc, dead: None, d: None, j2: None, js: Vec::new(), ws: Vec::new(), nb: clone_state(&s0) };
            g0 = keep_ok(&facts_of(&e, &wins(&s0)), &s0, &s0);
        },
        None => {},
    }
    let mut fz = st.fuel;
    mirror(img, seed, d, sym, &mut s0, &mut g0, &mut fz);
    st.fuel = fz;
    st.at.push((sym, clone_state(&s0)));
    st.gs.push(clone_grel(&g0));
    st.work.push((sym, s0, g0));
    let mut fuel = fuel;
    let mut need: u64 = 0;
    while st.work.len() > 0
        decreases fuel,
    {
        #[cfg(not(verus_keep_ghost))]
        if fuel % 4096 == 0 && std::env::var("CT_PROF").is_ok() { eprintln!("PROF steps {} gfuel {} ents {} work {} t {:?}", fuel, st.fuel, st.at.len(), st.work.len(), std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_secs()); }
        if st.used { *used = true; }
        if fuel == 0 { return Err(cat(b"fuel", b"")); }
        if st.fuel == 0 { return Err(cat(b"gdom fuel", b"")); }
        if fuel % GSTEP == 0 && gover_mem(&st) { return Err(cat(b"gdom memory", b"")); }
        fuel -= 1;
        let wi = pick_work(&st.work);
        if wi >= st.work.len() { return Err(cat(b"ctasm: empty worklist", b"")); }
        let (pc, s, ga) = st.work.remove(wi);
        #[cfg(not(verus_keep_ghost))]
        if let Ok(v) = std::env::var("CT_DUMPAT") { if v.split(',').any(|x| u64::from_str_radix(x, 16) == Ok(pc)) { crate::gdbg::dump(pc, &s, &ga); } }
        #[cfg(not(verus_keep_ghost))]
        if std::env::var("CT_PROF").is_ok() { eprintln!("V {:x} {} {} {}", pc, s.depth, st.fuel, s.gpr[4].range.lo); }
        #[cfg(not(verus_keep_ghost))]
        if let Ok(w) = std::env::var("CT_WATCH") { let f = crate::gdbg::facts(&ga); eprintln!("W {:x} d{} sp{} n{} {:?} {}", pc, s.depth, s.gpr[4].range.lo, ga.fs.len(), s.lens, f.split(" | ").filter(|x| x.contains(&w)).collect::<Vec<_>>().join(" | ")); }
        if !wf_x(&s) || !ranges_ok_x(&s) { return Err(fail(b"ctasm: ill-formed state", pc)); }
        if too_deep(&s) { return Err(fail(b"ctasm: recursion or stack bound", pc)); }
        need = stack_need(&s, need);
        let (i, n) = match insn_at_x(img, pc) { Some(p) => p, None => { return Err(fail(b"ctasm: undecodable", pc)); } };
        if n as u64 > u64::MAX - pc { return Err(fail(b"ctasm: pc overflow", pc)); }
        let succ = match post_x(img, seed, d, i, pc, n as u64, &s) {
            Some(v) => v,
            None => {
                #[cfg(not(verus_keep_ghost))]
                if std::env::var("CT_DUMP").is_ok() { crate::gdbg::dump(pc, &s, &ga); }
                return Err(fail(b"ctasm: rule fails", pc)); },
        };
        let mut j = 0;
        while j < succ.len()
            invariant j <= succ.len(),
            decreases succ.len() - j,
        {
            let b = &succ[j].1;
            let end_lp = if succ[j].0 <= pc && matches!(i, Instr::Jcc { .. } | Instr::Jmp { .. }) { pc.saturating_add(n as u64) } else { succ[j].0 };
            let mut fz = st.fuel;
            let e = edge(img, seed, d, i, pc, n as u64, &s, &ga, j, b, &mut fz);
            #[cfg(not(verus_keep_ghost))]
            if std::env::var("CT_PROF").is_ok() { eprintln!("E {:x} {} {}", pc, st.fuel - fz, ga.fs.len()); }
            st.fuel = fz;
            match e {
                Some(e) => {
                    if e.dead.is_none() {
                        // a narrow leans on the target's window (`uns_narrows`), which the join may widen: the edge
                        // again, until the entry covers it as `target` will see it, the last time without the narrows
                        let mut left: u8 = 4;
                        while left > 0
                            invariant j < succ.len(),
                            decreases left,
                        {
                            left -= 1;
                            let mut nar = false;
                            let nb = match if st.caps && left > 0 { tgt_of(&st.at, succ[j].0, &e.nb) } else { None } {
                                Some(t) => {
                                    let (w2, nb, _) = pick(&e.ws, &e.rows, &e.nb, b, &st.at[t].1);
                                    if w2.len() > e.ws.len() { st.used = true; nar = true; }
                                    nb
                                },
                                None => clone_state(&e.nb),
                            };
                            let w = wins(&nb);
                            let mut f = facts_of(&e, &w);
                            if matches!(i, Instr::Jcc { .. }) { view_links(&cat_rows(&rows_of(&f), &w), nb.lens.len(), &mut f); }
                            absorb(img, seed, d, &mut st, succ[j].0, end_lp, nb, f);
                            if !nar { left = 0; }
                            else if let Some(t) = tgt_of(&st.at, succ[j].0, &e.nb) {
                                let (_, nb, _) = pick(&e.ws, &e.rows, &e.nb, b, &st.at[t].1);
                                if le_base_x(&nb, &st.at[t].1) { left = 0; }
                            }
                        }
                    }
                },
                None => absorb(img, seed, d, &mut st, succ[j].0, end_lp, clone_state(b), gnone()),
            }
            j += 1;
        }
    }
    if st.used { *used = true; }
    #[cfg(not(verus_keep_ghost))]
    crate::gdbg::stat("run", &st, GFUEL - st.fuel);
    Ok((st, need, fuel))
}

// ---- the certificate's gdom part ----

/// Witnesses for every fact and congruence of `gt` (entry `c`) from the edge's rows `e` to `b`, checked against
/// `q`; the indices of the facts (`bad`) and congruences (`badc`) that have none.
fn cover(q: &PremX, rows: &Vec<Row>, crs: &Vec<CRow>, b: &AbsState, c: &AbsState, gt: &GRel, fuel: &mut u64, bad: &mut Vec<usize>, badc: &mut Vec<usize>) -> Option<(Vec<FWit>, Vec<CWit>)> {
    if b.gpr.len() != 16 || c.gpr.len() != 16 { return None; }
    let mut fw: Vec<FWit> = Vec::new();
    let mut k = 0;
    while k < gt.fs.len()
        invariant k <= gt.fs.len(), b.gpr.len() == 16, c.gpr.len() == 16,
        decreases gt.fs.len() - k,
    {
        let f = &gt.fs[k];
        let mut got = false;
        if tgt_ok_x(b, c, &f.ts) {
            let ts = post_of(&f.ts);
            let w = if ts.len() == 0 {
                if f.c <= 0 { Some(FWit { li: Vec::new(), le: Vec::new(), mu: 1 }) } else { None }
            } else {
                match wit(rows, &ts, f.c, WCAP, fuel) { Some((li, le, mu)) => fwit_of(&li, &le, mu), None => None }
            };
            match w {
                Some(w) => { if farkas_x(q, &w, &lpost_x(f)) { fw.push(w); got = true; } },
                None => {},
            }
        }
        if !got { bad.push(k); }
        k += 1;
    }
    let mut cw: Vec<CWit> = Vec::new();
    let mut k = 0;
    while k < gt.cs.len()
        invariant k <= gt.cs.len(), b.gpr.len() == 16, c.gpr.len() == 16,
        decreases gt.cs.len() - k,
    {
        let x = &gt.cs[k];
        let mut got = false;
        if ctgt_ok_x(b, c, &x.ts) {
            let ts = post_of(&x.ts);
            let lc = cpost_x(x);
            let mut z = 0;
            while z < crs.len() && !got
                invariant z <= crs.len(),
                decreases crs.len() - z,
            {
                if scale_of(&crs[z].ts, &ts) == 1 && ts.len() == x.ts.len() {
                    match cwit_of(&crs[z].kc, &crs[z].ke) {
                        Some(w) => { if cwit_x(q, &w, &lc) { cw.push(w); got = true; } },
                        None => {},
                    }
                }
                // the row negated (`canon_c` may have flipped the target's sign)
                if !got && z + 1 == crs.len() {
                    match cspan(crs, &ts, x.r, x.t, fuel) {
                        Some(a) => match cwit_of(&a.kc, &a.ke) {
                            Some(w) => { if cwit_x(q, &w, &lc) { cw.push(w); got = true; } },
                            None => {},
                        },
                        None => {},
                    }
                }
                if !got && ts.len() == x.ts.len() {
                    match crow_sub2(&crs[z], 2, &crs[z]) {
                        Some(nr) => if scale_of(&nr.ts, &ts) == 1 {
                            match cwit_of(&nr.kc, &nr.ke) {
                                Some(w) => { if cwit_x(q, &w, &lc) { cw.push(w); got = true; } },
                                None => {},
                            }
                        },
                        None => {},
                    }
                }
                z += 1;
            }
        }
        if !got { badc.push(k); }
        k += 1;
    }
    Some((fw, cw))
}

/// Removes the facts `bad` and congruences `badc` name from `g`, and the NUM facts no longer among its facts from `c`.
fn drop_facts(g: &mut GRel, c: &mut AbsState, bad: &Vec<usize>, badc: &Vec<usize>) {
    let mut fs: Vec<GF> = Vec::new();
    let mut k = 0;
    while k < g.fs.len()
        invariant k <= g.fs.len(),
        decreases g.fs.len() - k,
    {
        if !has_ix(bad, k) { fs.push(clone_gf(&g.fs[k])); }
        k += 1;
    }
    let mut cs: Vec<GC> = Vec::new();
    let mut k = 0;
    while k < g.cs.len()
        invariant k <= g.cs.len(),
        decreases g.cs.len() - k,
    {
        if !has_ix(badc, k) { cs.push(clone_gc(&g.cs[k])); }
        k += 1;
    }
    g.fs = fs;
    g.cs = cs;
    let mut nf: Vec<Fact> = Vec::new();
    let mut k = 0;
    while k < c.rel.facts.len()
        invariant k <= c.rel.facts.len(),
        decreases c.rel.facts.len() - k,
    {
        let f = c.rel.facts[k];
        let mut ts: Vec<(Var, i128)> = Vec::new();
        ts.push((f.t0.v, f.t0.a as i128));
        ts.push((f.t1.v, f.t1.a as i128));
        ts.push((f.t2.v, f.t2.a as i128));
        let mut z = 0;
        while z < g.fs.len() && !(eq_vt(&g.fs[z].ts, &ts) && g.fs[z].c == f.c)
            invariant z <= g.fs.len(),
            decreases g.fs.len() - z,
        { z += 1; }
        if z < g.fs.len() { nf.push(f); }
        k += 1;
    }
    c.rel.facts = nf;
}

fn has_ix(v: &Vec<usize>, x: usize) -> bool {
    let mut k = 0;
    while k < v.len()
        invariant k <= v.len(),
        decreases v.len() - k,
    {
        if v[k] == x { return true; }
        k += 1;
    }
    false
}

/// The narrows (`ws` and `uns_narrows`'), state and extra rows an edge from `b` (`nb` after `ws`) over `rows` uses into
/// entry `t`.
fn pick(ws: &Vec<Narrow>, rows: &Vec<Row>, nb: &AbsState, b: &AbsState, t: &AbsState) -> (Vec<Narrow>, AbsState, Vec<Row>) {
    let mut xw: Vec<Narrow> = Vec::new();
    let mut rs: Vec<Row> = Vec::new();
    if wf_x(b) { uns_narrows(rows, b, ws, t, &mut xw, &mut rs); }
    if xw.len() == 0 || !wf_x(b) { return (clone_nars(ws), clone_state(nb), Vec::new()); }
    let mut ws2 = clone_nars(ws);
    ws2.append(&mut xw);
    let n2 = wnar_x(b, &ws2);
    (ws2, n2, rs)
}

/// The first entry at `p2` whose chain `nb` shares.
fn tgt_of(at: &Vec<(u64, AbsState)>, p2: u64, nb: &AbsState) -> (r: Option<usize>)
    ensures r matches Some(k) ==> k < at.len(),
{
    let lb = crate::infer::lower_bound(at, p2);
    let mut k = lb;
    while k < at.len() && at[k].0 == p2
        invariant lb <= k <= at.len(),
        decreases at.len() - k,
    {
        if crate::infer_call::chain_eq(nb, &at[k].1) { return Some(k); }
        k += 1;
    }
    None
}

/// An edge's target entry `k`: the witnesses of the facts and congruences it covers, the narrows it uses, and the
/// indices of those it does not cover.
struct Tgt { k: usize, fw: Vec<FWit>, cw: Vec<CWit>, ws: Vec<Narrow>, bad: Vec<usize>, badc: Vec<usize> }

/// The first entry at `p2` above `b` whose facts the edge covers, else the one above `b` it covers most facts of (one path
/// must not drop the facts of another's entry), with what is uncovered.
fn target(at: &Vec<(u64, AbsState)>, gs: &Vec<GRel>, q: &PremX, rows: &Vec<Row>, crs: &Vec<CRow>, p2: u64, nb: &AbsState, b: &AbsState,
    ws: &Vec<Narrow>, caps: bool, fuel: &mut u64)
    -> Option<Tgt>
{
    let lb = crate::infer::lower_bound(at, p2);
    let mut first: Option<Tgt> = None;
    let mut k = lb;
    while k < at.len() && at[k].0 == p2
        invariant lb <= k <= at.len(),
        decreases at.len() - k,
    {
        let (ws2, nb2, xr2) = if caps { pick(ws, rows, nb, b, &at[k].1) } else { (clone_nars(ws), clone_state(nb), Vec::new()) };
        if k < gs.len() && le_base_x(&nb2, &at[k].1) {
            let rows2 = cat_rows(rows, &xr2);
            let mut bad: Vec<usize> = Vec::new();
            let mut badc: Vec<usize> = Vec::new();
            // NUMB3: compare with the narrowed successor; CONG3's pick may narrow further (ws2, nb2)
            match cover(q, &rows2, crs, &nb2, &at[k].1, &gs[k], fuel, &mut bad, &mut badc) {
                Some((fw, cw)) => {
                    let t = Tgt { k, fw, cw, ws: ws2, bad, badc };
                    if t.bad.len() == 0 && t.badc.len() == 0 { return Some(t); }
                    let more = match &first { Some(f) => t.fw.len() > f.fw.len(), None => true };
                    if more { first = Some(t); }
                },
                None => {},
            }
        }
        k += 1;
    }
    first
}

/// Drops the facts `bad` and congruences `badc` of entry `k2`.
fn drop_at(st: &mut GSt, k2: usize, bad: &Vec<usize>, badc: &Vec<usize>) {
    if k2 < st.gs.len() && k2 < st.at.len() {
        let mut g = clone_grel(&st.gs[k2]);
        let mut c = clone_state(&st.at[k2].1);
        drop_facts(&mut g, &mut c, bad, badc);
        let p2 = st.at[k2].0;
        st.gs.set(k2, g);
        st.at.set(k2, (p2, c));
    }
}

/// Entry `k`'s gdom part; the facts of a target an edge does not cover are dropped, and named in `cuts`.
fn emit_at(img: &Image, seed: &Seed, d: u64, st: &mut GSt, k: usize, cuts: &mut Vec<(usize, Vec<usize>, Vec<usize>)>) -> Result<GEnt, Vec<u8>> {
    if k >= st.at.len() || k >= st.gs.len() { return Err(cat(b"gdom: entries", b"")); }
    let pc = st.at[k].0;
    let a = clone_state(&st.at[k].1);
    if !wf_x(&a) || !ranges_ok_x(&a) { return Err(fail(b"ctasm: ill-formed state", pc)); }
    let (i, n) = match insn_at_x(img, pc) { Some(p) => p, None => { return Err(fail(b"ctasm: undecodable", pc)); } };
    if n as u64 > u64::MAX - pc { return Err(fail(b"ctasm: pc overflow", pc)); }
    let succ = match post_x(img, seed, d, i, pc, n as u64, &a) { Some(v) => v, None => { return Err(fail(b"ctasm: rule fails", pc)); } };
    let ga = clone_grel(&st.gs[k]);
    let mut wits: Vec<EdgeWit> = Vec::new();
    let mut j = 0;
    while j < succ.len()
        invariant j <= succ.len(),
        decreases succ.len() - j,
    {
        let b = &succ[j].1;
        let mut fz = st.fuel;
        let e = match edge(img, seed, d, i, pc, n as u64, &a, &ga, j, b, &mut fz) { Some(e) => e, None => { return Err(fail(b"gdom: premises", pc)); } };
        st.fuel = fz;
        let w = match &e.dead {
            Some(r) => match fwit_of(&r.li, &r.le, 1) {
                Some(w) => match j2_prem_x(clone_prem(&e.p), &e.d, &e.j2) {
                    Some(q) => if dead_x(&q, &w) {
                        Some(EdgeWit::Dead { w, js: clone_snaps(&e.js), j2: match &e.j2 { Some(x) => Some(clone_j2(x)), None => None } })
                    } else { None },
                    None => None,
                },
                None => None,
            },
            None => None,
        };
        match w {
            Some(w) => wits.push(w),
            None => {
                let q = match j2_prem_x(clone_prem(&e.p), &e.d, &e.j2) { Some(q) => q, None => { return Err(fail(b"gdom: j2", pc)); } };
                let mut fz = st.fuel;
                let t = target(&st.at, &st.gs, &q, &e.rows, &e.crs, succ[j].0, &e.nb, b, &e.ws, st.caps, &mut fz);
                st.fuel = fz;
                match t {
                    Some(Tgt { k: k2, fw, cw, ws, bad, badc }) => {
                        if ws.len() > e.ws.len() { st.used = true; }
                        let j2 = match &e.j2 { Some(x) => Some(clone_j2(x)), None => None };
                        wits.push(EdgeWit::To { k: k2 as u64, j2, js: clone_snaps(&e.js), ws, fw, cw });
                        if bad.len() > 0 || badc.len() > 0 {
                            #[cfg(not(verus_keep_ghost))]
                            if std::env::var("CT_DUMP").is_ok() { let mut g = GRel { fs: Vec::new(), cs: Vec::new() }; for x in 0..bad.len() { g.fs.push(clone_gf(&st.gs[k2].fs[bad[x]])); } for x in 0..badc.len() { g.cs.push(clone_gc(&st.gs[k2].cs[badc[x]])); }
                                eprintln!("DROP from {:x} into {:x}#{} {}", pc, succ[j].0, k2, crate::gdbg::facts(&g)); }
                            drop_at(st, k2, &bad, &badc);
                            // an earlier successor's witnesses into the same entry
                            let q = wits.len() - 1;
                            cut_wits(&mut wits, q, k2, &bad, &badc);
                            cuts.push((k2, bad, badc));
                        }
                    },
                    None => {
                        #[cfg(not(verus_keep_ghost))]
                        if std::env::var("CT_DUMP").is_ok() {
                            crate::gdbg::dump(pc, &a, &ga); crate::gdbg::dump(succ[j].0, &e.nb, &GRel { fs: Vec::new(), cs: Vec::new() });
                            for t in 0..st.at.len() { if st.at[t].0 == succ[j].0 && crate::infer_call::chain_eq(&e.nb, &st.at[t].1) { eprintln!("TARGET"); crate::gdbg::dump(succ[j].0, &st.at[t].1, &st.gs[t]); } }
                        }
                        return Err(fail(b"gdom: uncovered successor of", pc)); },
                }
            },
        }
        j += 1;
    }
    Ok(GEnt { rel: ga, wit: wits })
}

/// The seed's witness, or the entry whose facts the seed could not cover (those are dropped).
fn emit_seed(sym: u64, seed: &Seed, st: &mut GSt) -> Result<Result<EdgeWit, (usize, Vec<usize>, Vec<usize>)>, Vec<u8>> {
    let s0 = seed_state_x(seed);
    let p = match crate::gdom_cert::seed_prem_x(seed) { Some(p) => p, None => { return Err(cat(b"gdom: seed premises", b"")); } };
    let skip: Vec<bool> = Vec::new();
    let mut s = sys_of(&p, &skip, st.fuel);
    project(&mut s, CAP);
    st.fuel = s.fuel;
    let mut fz = st.fuel;
    let t = target(&st.at, &st.gs, &p, &s.ri, &s.rc, sym, &s0, &s0, &Vec::new(), false, &mut fz);
    st.fuel = fz;
    match t {
        Some(Tgt { k: k2, fw, cw, ws: _, bad, badc }) => {
            if bad.len() > 0 || badc.len() > 0 { drop_at(st, k2, &bad, &badc); return Ok(Err((k2, bad, badc))); }
            Ok(Ok(EdgeWit::To { k: k2 as u64, j2: None, js: Vec::new(), ws: Vec::new(), fw, cw }))
        },
        None => Err(cat(b"gdom: seed uncovered", b"")),
    }
}

/// `v` without the elements at `bad`.
fn cut_f(v: &Vec<FWit>, bad: &Vec<usize>) -> Vec<FWit> {
    let mut out: Vec<FWit> = Vec::new();
    let mut k = 0;
    while k < v.len()
        invariant k <= v.len(),
        decreases v.len() - k,
    { if !has_ix(bad, k) { out.push(clone_fwit(&v[k])); } k += 1; }
    out
}

fn cut_c(v: &Vec<CWit>, bad: &Vec<usize>) -> Vec<CWit> {
    let mut out: Vec<CWit> = Vec::new();
    let mut k = 0;
    while k < v.len()
        invariant k <= v.len(),
        decreases v.len() - k,
    { if !has_ix(bad, k) { out.push(clone_cwit(&v[k])); } k += 1; }
    out
}

/// Of the first `n` witnesses `w`, those into entry `k2` lose the facts `bad` and congruences `badc` it lost.
fn cut_wits(w: &mut Vec<EdgeWit>, n: usize, k2: usize, bad: &Vec<usize>, badc: &Vec<usize>) {
    let mut j = 0;
    while j < n && j < w.len()
        decreases w.len() - j,
    {
        let nw = match &w[j] {
            EdgeWit::To { k, j2, js, ws, fw, cw } => if *k == k2 as u64 {
                let j2 = match j2 { Some(x) => Some(clone_j2(x)), None => None };
                Some(EdgeWit::To { k: *k, j2, js: clone_snaps(js), ws: clone_nars(ws), fw: cut_f(fw, bad), cw: cut_c(cw, badc) })
            } else { None },
            _ => None,
        };
        if let Some(x) = nw { w.set(j, x); }
        j += 1;
    }
}

/// Entry `k2` lost the facts `bad` and congruences `badc`: its own witnesses are to be made again (they may lean on
/// them), and the others' into it lose theirs of the same facts.
fn cut_all(out: &mut Vec<Option<GEnt>>, k2: usize, bad: &Vec<usize>, badc: &Vec<usize>)
    ensures final(out).len() == old(out).len(),
{
    let n = out.len();
    let mut k = 0;
    while k < n
        invariant out.len() == n,
        decreases n - k,
    {
        if k == k2 { out.set(k, None); }
        else {
            let hit = match &out[k] { Some(g) => into(&g.wit, k2), None => false };
            if hit {
                let mut x: Option<GEnt> = None;
                core::mem::swap(&mut out[k], &mut x);
                if let Some(g) = x {
                    let mut g = g;
                    let m = g.wit.len();
                    cut_wits(&mut g.wit, m, k2, bad, badc);
                    out.set(k, Some(g));
                }
            }
        }
        k += 1;
    }
}

/// Some witness of `w` leads into entry `k2`.
fn into(w: &Vec<EdgeWit>, k2: usize) -> bool {
    let mut j = 0;
    while j < w.len()
        invariant j <= w.len(),
        decreases w.len() - j,
    {
        if let EdgeWit::To { k, .. } = &w[j] { if *k == k2 as u64 { return true; } }
        j += 1;
    }
    false
}

/// The gdom part of a fixpoint, dropping facts some edge cannot witness until every edge has its witness. A round makes
/// the witnesses only of the entries that lost facts since; witnesses into such an entry stay, less the lost facts'
/// (`cut_all`). Making all of them each round spent the fuel, and a search without fuel reads as a fact without a
/// witness (docs/rca/2026-12-22-ctasm-emit-fuel.md).
fn emit(img: &Image, sym: u64, seed: &Seed, d: u64, st: &mut GSt) -> Result<(Vec<GEnt>, EdgeWit), Vec<u8>> {
    let n = st.at.len();
    let mut out: Vec<Option<GEnt>> = Vec::new();
    while out.len() < n
        invariant out.len() <= n,
        decreases n - out.len(),
    { out.push(None); }
    let mut round: u64 = 0;
    while round < EROUNDS
        invariant out.len() == n,
        decreases EROUNDS - round,
    {
        round += 1;
        let mut k = 0;
        let mut made: u64 = 0;
        while k < n
            invariant k <= n, out.len() == n,
            decreases n - k,
        {
            if out[k].is_none() {
                let mut cuts: Vec<(usize, Vec<usize>, Vec<usize>)> = Vec::new();
                let g = match emit_at(img, seed, d, st, k, &mut cuts) {
                    Ok(g) => g,
                    Err(e) => { return Err(if st.fuel == 0 { cat(b"gdom fuel (witnesses)", b"") } else { e }); },
                };
                if st.fuel == 0 { return Err(cat(b"gdom fuel (witnesses)", b"")); }
                // `g` is already cut; a cut of `k` itself (a self-loop) drops it
                out.set(k, Some(g));
                let mut q = 0;
                while q < cuts.len()
                    invariant q <= cuts.len(), out.len() == n, k < n,
                    decreases cuts.len() - q,
                {
                    let mut own: Option<GEnt> = None;
                    core::mem::swap(&mut out[k], &mut own);
                    cut_all(&mut out, cuts[q].0, &cuts[q].1, &cuts[q].2);
                    if cuts[q].0 != k { out.set(k, own); }
                    q += 1;
                }
                if made < u64::MAX { made += 1; }
            }
            k += 1;
        }
        if made == 0 {
            match emit_seed(sym, seed, st) {
                Ok(Ok(w)) => {
                    let mut gs: Vec<GEnt> = Vec::new();
                    let mut rev: Vec<GEnt> = Vec::new();
                    while out.len() > 0
                        decreases out.len(),
                    {
                        match out.pop() { Some(Some(g)) => rev.push(g), _ => { return Err(cat(b"gdom: witnesses", b"")); } }
                    }
                    while rev.len() > 0
                        decreases rev.len(),
                    {
                        if let Some(g) = rev.pop() { gs.push(g); }
                    }
                    return Ok((gs, w));
                },
                Ok(Err((k2, bad, badc))) => { cut_all(&mut out, k2, &bad, &badc); },
                Err(e) => { return Err(if st.fuel == 0 { cat(b"gdom fuel (witnesses)", b"") } else { e }); },
            }
        }
    }
    Err(cat(b"gdom: witnesses did not settle", b""))
}

fn clone_fwit(w: &FWit) -> FWit { FWit { li: crate::taint_ops::clone_vec(&w.li), le: crate::taint_ops::clone_vec(&w.le), mu: w.mu } }

fn clone_j2(x: &J2) -> J2 {
    let wr = match &x.wr { Some(r) => Some(Wr { e: clone_ts(&r.e), ec: r.ec, lo: clone_fwit(&r.lo), dh: clone_fwit(&r.dh), dl: clone_fwit(&r.dl) }), None => None };
    J2 { t: x.t, swap: x.swap, le: clone_fwit(&x.le), cg: clone_cwit(&x.cg), wr }
}

fn clone_cwit(w: &CWit) -> CWit { CWit { kc: crate::taint_ops::clone_vec(&w.kc), ke: crate::taint_ops::clone_vec(&w.ke) } }

/// A certificate with a gdom part (`judge::cert_ok`'s second form), or why not.
pub fn ginfer(img: &Image, sym: u64, seed: &Seed, fuel: u64) -> Result<Cert, Vec<u8>> {
    let mut used = false;
    match ginfer1(img, sym, seed, fuel, true, &mut used) {
        Ok(c) => Ok(c),
        #[cfg(not(verus_keep_ghost))]
        Err(e) if std::env::var("CT_ONCE").is_ok() => Err(e),
        Err(e) => if used {
            let mut u2 = false;
            match ginfer1(img, sym, seed, fuel, false, &mut u2) {
                Ok(c) => Ok(c),
                // both reasons: the second alone names a stop the first attempt is past
                Err(e2) => Err(cat(e.as_slice(), cat(b"; uncapped: ", e2.as_slice()).as_slice())),
            }
        } else { Err(e) },
    }
}

/// `ginfer` with or without the length caps and the narrows into them (`len_caps`, `pick`): those can make an
/// entry's facts lean on narrowed windows that the edges' snaps do not see, so a root that fails with them is
/// inferred again without when it used them (`used`).
fn ginfer1(img: &Image, sym: u64, seed: &Seed, fuel: u64, caps: bool, used: &mut bool) -> Result<Cert, Vec<u8>> {
    let (mut st, need, left) = match run(img, sym, seed, fuel, MAX_STACK as u64 + 128, caps, used) { Ok(x) => x, Err(e) => { return Err(e); } };
    // The depth bounds the stack accesses and shapes no state, so the fixpoint of the deepest stack is as a rule the one
    // of the stack it needs: its witnesses are made at that depth, and only where they fail is it run again.
    st.fuel = GFUEL;
    if let Ok((g, g0)) = emit(img, sym, seed, need, &mut st) {
        if st.used { *used = true; }
        #[cfg(not(verus_keep_ghost))]
        crate::gdbg::stat("emit at once", &st, GFUEL - st.fuel);
        return Ok(Cert { at: st.at, depth: need, g, g0: Some(g0) });
    }
    if st.fuel == 0 { if st.used { *used = true; } return Err(cat(b"gdom fuel (witnesses)", b"")); }
    match run(img, sym, seed, left, need, caps, used) {
        Ok((mut st, need2, _)) => {
            let depth = if need2 > need { need2 } else { need };
            if depth != need { return Err(cat(b"gdom: stack depth moved", b"")); }
            // the witnesses' own fuel, not what the fixpoint left
            st.fuel = GFUEL;
            let r = emit(img, sym, seed, depth, &mut st);
            if st.used { *used = true; }
            #[cfg(not(verus_keep_ghost))]
            crate::gdbg::stat("emit", &st, GFUEL - st.fuel);
            let (g, g0) = match r { Ok(x) => x, Err(e) => { return Err(e); } };
            Ok(Cert { at: st.at, depth, g, g0: Some(g0) })
        },
        Err(e) => Err(e),
    }
}

} // verus!


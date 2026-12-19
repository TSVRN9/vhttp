//! CT-ASM GDOM inference (docs/design/ct-asm.md §16.7), untrusted like `infer`: Fourier-Motzkin with provenance over
//! an edge's premises (`gdom_prem_x::gprem_x`). A row is a combination of premises, `li` on the inequalities (`λ >= 0`)
//! and `le` on the equalities (`ν`); eliminating the `Pre` variables leaves rows over `Post`, and a row's provenance is
//! the Farkas witness (`gdom::farkas_ok`) of the fact it normalises to. A congruence row carries `kc` and `ke` the same
//! way (`gdom::cwit_ok`). Overflow, the row cap or the fuel drops rows: precision only, `check_cert` checks the rest.
use crate::gdom::*;
use crate::rel::Var;
use crate::rel_x::eq_var;
use vstd::prelude::*;

verus! {

/// `Σ ts + c <= 0` (an equality row: `== 0`) with its provenance.
pub struct Row { pub ts: Vec<(EV, i128)>, pub c: i128, pub li: Vec<(u64, i128)>, pub le: Vec<(u64, i128)> }

/// `Σ ts ≡ r (mod 2^t)` with its provenance.
pub struct CRow { pub ts: Vec<(EV, i128)>, pub r: i128, pub t: u8, pub kc: Vec<(u64, i128)>, pub ke: Vec<(u64, i128)> }

/// Every stored number stays below 2^62 in size, so a witness fits `u64`/`i64` and a sum of two products fits `i128`.
pub const LIM: i128 = 0x4000_0000_0000_0000;

pub fn sm(x: i128) -> bool { -LIM < x && x < LIM }

/// A row's constant stays below 2^70 (a NUM fact's bound, `rel_x::fact_wf`): window tops and no-wrap bounds sit near
/// 2^64. Constants are never witness entries, and every product and sum of them is checked.
pub const CLIM: i128 = 0x40_0000_0000_0000_0000;

pub fn smc(x: i128) -> bool { -CLIM < x && x < CLIM }

/// The provenance index of the negated goal in a witness search.
pub const GOAL: u64 = u64::MAX;

pub fn eq_ev(x: EV, y: EV) -> (r: bool) {
    match (x, y) {
        (EV::Pre(a), EV::Pre(b)) => eq_var(a, b),
        (EV::Post(a), EV::Post(b)) => eq_var(a, b),
        _ => false,
    }
}

pub fn is_pre(x: EV) -> bool { match x { EV::Pre(_) => true, EV::Post(_) => false } }

// ---- term vectors ----

/// `out += a·v`; false on overflow.
fn ev_add(out: &mut Vec<(EV, i128)>, v: EV, a: i128) -> bool {
    let mut k = 0;
    while k < out.len()
        invariant k <= out.len(),
        decreases out.len() - k,
    {
        if eq_ev(out[k].0, v) {
            let s = match out[k].1.checked_add(a) { Some(s) => s, None => return false };
            out.set(k, (v, s));
            return true;
        }
        k += 1;
    }
    out.push((v, a));
    true
}

fn ix_add(out: &mut Vec<(u64, i128)>, v: u64, a: i128) -> bool {
    let mut k = 0;
    while k < out.len()
        invariant k <= out.len(),
        decreases out.len() - k,
    {
        if out[k].0 == v {
            let s = match out[k].1.checked_add(a) { Some(s) => s, None => return false };
            out.set(k, (v, s));
            return true;
        }
        k += 1;
    }
    out.push((v, a));
    true
}

/// `kx·x + ky·y`, zero terms dropped, every coefficient small.
pub fn ev_comb(x: &Vec<(EV, i128)>, kx: i128, y: &Vec<(EV, i128)>, ky: i128) -> Option<Vec<(EV, i128)>> {
    let mut acc: Vec<(EV, i128)> = Vec::new();
    let mut k = 0;
    while k < x.len()
        invariant k <= x.len(),
        decreases x.len() - k,
    {
        let p = match x[k].1.checked_mul(kx) { Some(p) => p, None => return None };
        if !ev_add(&mut acc, x[k].0, p) { return None; }
        k += 1;
    }
    let mut k = 0;
    while k < y.len()
        invariant k <= y.len(),
        decreases y.len() - k,
    {
        let p = match y[k].1.checked_mul(ky) { Some(p) => p, None => return None };
        if !ev_add(&mut acc, y[k].0, p) { return None; }
        k += 1;
    }
    let mut out: Vec<(EV, i128)> = Vec::new();
    let mut k = 0;
    while k < acc.len()
        invariant k <= acc.len(),
        decreases acc.len() - k,
    {
        if !sm(acc[k].1) { return None; }
        if acc[k].1 != 0 { out.push(acc[k]); }
        k += 1;
    }
    Some(out)
}

pub fn ix_comb(x: &Vec<(u64, i128)>, kx: i128, y: &Vec<(u64, i128)>, ky: i128) -> Option<Vec<(u64, i128)>> {
    let mut acc: Vec<(u64, i128)> = Vec::new();
    let mut k = 0;
    while k < x.len()
        invariant k <= x.len(),
        decreases x.len() - k,
    {
        let p = match x[k].1.checked_mul(kx) { Some(p) => p, None => return None };
        if !ix_add(&mut acc, x[k].0, p) { return None; }
        k += 1;
    }
    let mut k = 0;
    while k < y.len()
        invariant k <= y.len(),
        decreases y.len() - k,
    {
        let p = match y[k].1.checked_mul(ky) { Some(p) => p, None => return None };
        if !ix_add(&mut acc, y[k].0, p) { return None; }
        k += 1;
    }
    let mut out: Vec<(u64, i128)> = Vec::new();
    let mut k = 0;
    while k < acc.len()
        invariant k <= acc.len(),
        decreases acc.len() - k,
    {
        if !sm(acc[k].1) { return None; }
        if acc[k].1 != 0 { out.push(acc[k]); }
        k += 1;
    }
    Some(out)
}

pub fn coef(ts: &Vec<(EV, i128)>, v: EV) -> i128 {
    let mut k = 0;
    while k < ts.len()
        invariant k <= ts.len(),
        decreases ts.len() - k,
    {
        if eq_ev(ts[k].0, v) { return ts[k].1; }
        k += 1;
    }
    0
}

pub fn clone_ts(ts: &Vec<(EV, i128)>) -> Vec<(EV, i128)> { crate::taint_ops::clone_vec(ts) }

pub fn clone_ix(ts: &Vec<(u64, i128)>) -> Vec<(u64, i128)> { crate::taint_ops::clone_vec(ts) }

pub fn clone_row(r: &Row) -> Row { Row { ts: clone_ts(&r.ts), c: r.c, li: clone_ix(&r.li), le: clone_ix(&r.le) } }

pub fn clone_crow(r: &CRow) -> CRow { CRow { ts: clone_ts(&r.ts), r: r.r, t: r.t, kc: clone_ix(&r.kc), ke: clone_ix(&r.ke) } }

/// `k1·r1 + k2·r2`.
pub fn row_comb(r1: &Row, k1: i128, r2: &Row, k2: i128) -> Option<Row> {
    let ts = match ev_comb(&r1.ts, k1, &r2.ts, k2) { Some(x) => x, None => return None };
    let c1 = match r1.c.checked_mul(k1) { Some(x) => x, None => return None };
    let c2 = match r2.c.checked_mul(k2) { Some(x) => x, None => return None };
    let c = match c1.checked_add(c2) { Some(x) => x, None => return None };
    if !smc(c) { return None; }
    let li = match ix_comb(&r1.li, k1, &r2.li, k2) { Some(x) => x, None => return None };
    let le = match ix_comb(&r1.le, k1, &r2.le, k2) { Some(x) => x, None => return None };
    Some(gnorm(Row { ts, c, li, le }))
}

fn gcd(a: i128, b: i128) -> i128 {
    let mut x: i128 = if a < 0 { if a == i128::MIN { 1 } else { -a } } else { a };
    let mut y: i128 = if b < 0 { if b == i128::MIN { 1 } else { -b } } else { b };
    while y > 0
        invariant x >= 0, y >= 0,
        decreases y,
    {
        let t = x % y;
        x = y;
        y = t;
    }
    x
}

fn ix_gcd(g: i128, ts: &Vec<(u64, i128)>) -> i128 {
    let mut g = g;
    let mut k = 0;
    while k < ts.len()
        invariant k <= ts.len(),
        decreases ts.len() - k,
    {
        g = gcd(g, ts[k].1);
        k += 1;
    }
    g
}

fn ev_div(ts: &Vec<(EV, i128)>, g: i128) -> Vec<(EV, i128)>
    requires g > 0,
{
    let mut out: Vec<(EV, i128)> = Vec::new();
    let mut k = 0;
    while k < ts.len()
        invariant k <= ts.len(), g > 0,
        decreases ts.len() - k,
    {
        out.push((ts[k].0, ts[k].1 / g));
        k += 1;
    }
    out
}

fn ix_div(ts: &Vec<(u64, i128)>, g: i128) -> Vec<(u64, i128)>
    requires g > 0,
{
    let mut out: Vec<(u64, i128)> = Vec::new();
    let mut k = 0;
    while k < ts.len()
        invariant k <= ts.len(), g > 0,
        decreases ts.len() - k,
    {
        out.push((ts[k].0, ts[k].1 / g));
        k += 1;
    }
    out
}

/// A row divided by the gcd of all its numbers (coefficients, constant and provenance): the same combination scaled.
pub fn gnorm(r: Row) -> Row {
    let mut g: i128 = 0;
    let mut k = 0;
    while k < r.ts.len()
        invariant k <= r.ts.len(),
        decreases r.ts.len() - k,
    {
        g = gcd(g, r.ts[k].1);
        k += 1;
    }
    g = gcd(g, r.c);
    g = ix_gcd(g, &r.li);
    g = ix_gcd(g, &r.le);
    if g <= 1 { return r; }
    Row { ts: ev_div(&r.ts, g), c: r.c / g, li: ix_div(&r.li, g), le: ix_div(&r.le, g) }
}

/// The gcd of a row's coefficients (0 if none).
pub fn ts_gcd(ts: &Vec<(EV, i128)>) -> i128 {
    let mut g: i128 = 0;
    let mut k = 0;
    while k < ts.len()
        invariant k <= ts.len(),
        decreases ts.len() - k,
    {
        g = gcd(g, ts[k].1);
        k += 1;
    }
    g
}

/// `ceil(x / g)`.
pub fn cdiv(x: i128, g: i128) -> i128
    requires g > 0,
{
    let q = x / g;
    match q.checked_mul(g) { Some(p) => if p < x && q < i128::MAX { q + 1 } else { q }, None => q }
}

// ---- systems ----

/// Inequality rows, equality rows, congruence rows; a contradiction found on the way; the fuel left.
pub struct Sys { pub ri: Vec<Row>, pub re: Vec<Row>, pub rc: Vec<CRow>, pub dead: Option<Row>, pub fuel: u64 }

fn unit(k: usize) -> Vec<(u64, i128)> {
    let mut v: Vec<(u64, i128)> = Vec::new();
    v.push((k as u64, 1));
    v
}

fn lf_ok(f: &LFX) -> bool {
    if !smc(f.c) { return false; }
    let mut k = 0;
    while k < f.ts.len()
        invariant k <= f.ts.len(),
        decreases f.ts.len() - k,
    {
        if !sm(f.ts[k].1) { return false; }
        k += 1;
    }
    true
}

/// The premises as rows. `drop(k)`: inequality `k` is left out (a window row the frame makes redundant).
pub fn sys_of(p: &PremX, skip: &Vec<bool>, fuel: u64) -> Sys {
    let none: Vec<bool> = Vec::new();
    sys_of2(p, skip, &none, fuel)
}

/// `sys_of`, skipping the equalities `skip_e` marks as well (`infer_gprune::prune`).
pub fn sys_of2(p: &PremX, skip: &Vec<bool>, skip_e: &Vec<bool>, fuel: u64) -> Sys {
    let mut ri: Vec<Row> = Vec::new();
    let mut k = 0;
    while k < p.pi.len()
        invariant k <= p.pi.len(),
        decreases p.pi.len() - k,
    {
        let f = &p.pi[k];
        let sk = k < skip.len() && skip[k];
        if !sk && lf_ok(f) {
            ri.push(Row { ts: clone_ts(&f.ts), c: f.c, li: unit(k), le: Vec::new() });
        }
        k += 1;
    }
    let mut re: Vec<Row> = Vec::new();
    let mut k = 0;
    while k < p.pe.len()
        invariant k <= p.pe.len(),
        decreases p.pe.len() - k,
    {
        let f = &p.pe[k];
        let se = k < skip_e.len() && skip_e[k];
        if !se && lf_ok(f) { re.push(Row { ts: clone_ts(&f.ts), c: f.c, li: Vec::new(), le: unit(k) }); }
        k += 1;
    }
    let mut rc: Vec<CRow> = Vec::new();
    let mut k = 0;
    while k < p.pc.len()
        invariant k <= p.pc.len(),
        decreases p.pc.len() - k,
    {
        let f = &p.pc[k];
        if f.t <= 64 && sm(f.r) { rc.push(CRow { ts: clone_ts(&f.ts), r: f.r, t: f.t, kc: unit(k), ke: Vec::new() }); }
        k += 1;
    }
    Sys { ri, re, rc, dead: None, fuel }
}

/// A row with no variable: a contradiction (kept as `dead`) or trivially true (dropped). Else kept.
fn keep(out: &mut Vec<Row>, dead: &mut Option<Row>, r: Row) {
    if r.ts.len() == 0 {
        if r.c > 0 {
            let better = match dead { None => true, Some(d) => !uses_goal(&d.li) && uses_goal(&r.li) };
            if better { *dead = Some(r); }
        }
    } else {
        put(out, r);
    }
}

/// Adds `r` unless a row with the same terms is already there; of two such the stronger (larger constant) stays.
/// Parallel-row subsumption: duplicates would multiply through each elimination and fill the cap.
fn put(out: &mut Vec<Row>, r: Row) {
    let mut k = 0;
    while k < out.len()
        invariant k <= out.len(),
        decreases out.len() - k,
    {
        if scale_of(&out[k].ts, &r.ts) == 1 {
            if r.c > out[k].c || (r.c == out[k].c && uses_goal(&r.li) && !uses_goal(&out[k].li)) { out.set(k, r); }
            return;
        }
        k += 1;
    }
    out.push(r);
}

fn uses_goal(li: &Vec<(u64, i128)>) -> bool {
    let mut k = 0;
    while k < li.len()
        invariant k <= li.len(),
        decreases li.len() - k,
    {
        if li[k].0 == GOAL && li[k].1 > 0 { return true; }
        k += 1;
    }
    false
}

/// The congruence row `cr - q·e` (`e` an equality row: its constant moves to the residue).
fn crow_sub(cr: &CRow, q: i128, e: &Row) -> Option<CRow> {
    if q == i128::MIN { return None; }
    let ts = match ev_comb(&cr.ts, 1, &e.ts, -q) { Some(x) => x, None => return None };
    let qc = match q.checked_mul(e.c) { Some(x) => x, None => return None };
    let r = match cr.r.checked_add(qc) { Some(x) => x, None => return None };
    if !sm(r) { return None; }
    let ke = match ix_comb(&cr.ke, 1, &e.le, -q) { Some(x) => x, None => return None };
    Some(CRow { ts, r, t: cr.t, kc: clone_ix(&cr.kc), ke })
}

/// Eliminates `v` by the equality row `e` (its coefficient `b` on `v`, removed from the system).
fn pivot(s: &mut Sys, e: &Row, v: EV) {
    let b = coef(&e.ts, v);
    if b == 0 || b == i128::MIN { return; }
    let ab = if b < 0 { -b } else { b };
    let mut old = Vec::new();
    std::mem::swap(&mut old, &mut s.ri);
    while old.len() > 0
        invariant b != 0, b != i128::MIN,
        decreases old.len(),
    {
        let r = match old.pop() { Some(r) => r, None => break };
        if s.fuel > 0 { s.fuel = s.fuel - 1; }
        let a = coef(&r.ts, v);
        if a == 0 {
            s.ri.push(r);
        } else if s.fuel > 0 {
            s.fuel = s.fuel - 1;
            let m = if b > 0 { if a == i128::MIN { 0 } else { -a } } else { a };
            if m != 0 {
                match row_comb(&r, ab, e, m) { Some(n) => keep(&mut s.ri, &mut s.dead, n), None => {} }
            }
        }
    }
    let mut old = Vec::new();
    std::mem::swap(&mut old, &mut s.re);
    while old.len() > 0
        invariant b != 0, b != i128::MIN,
        decreases old.len(),
    {
        let r = match old.pop() { Some(r) => r, None => break };
        let a = coef(&r.ts, v);
        if a == 0 {
            s.re.push(r);
        } else if s.fuel > 0 && a != i128::MIN {
            s.fuel = s.fuel - 1;
            match row_comb(&r, b, e, -a) {
                Some(n) => { if n.ts.len() > 0 { s.re.push(n); } else if n.c != 0 && s.dead.is_none() {
                    // `n.c == 0` is false: its two signs give `0 < 0` either way
                    if n.c > 0 { s.dead = Some(n); } else { match row_comb(&n, -1, &n, 0) { Some(m) => { s.dead = Some(m); }, None => {} } }
                } },
                None => {},
            }
        }
    }
    let mut old = Vec::new();
    std::mem::swap(&mut old, &mut s.rc);
    while old.len() > 0
        invariant b != 0, b != i128::MIN,
        decreases old.len(),
    {
        let r = match old.pop() { Some(r) => r, None => break };
        let a = coef(&r.ts, v);
        if a == 0 {
            s.rc.push(r);
        } else if a != i128::MIN && a % b == 0 && s.fuel > 0 {
            s.fuel = s.fuel - 1;
            match crow_sub(&r, a / b, e) { Some(n) => s.rc.push(n), None => {} }
        }
    }
}

/// Adds `r` unless the same congruence is already there.
fn cput(out: &mut Vec<CRow>, r: CRow) {
    let mut k = 0;
    while k < out.len()
        invariant k <= out.len(),
        decreases out.len() - k,
    {
        if out[k].t == r.t && out[k].r == r.r && scale_of(&out[k].ts, &r.ts) == 1 { return; }
        k += 1;
    }
    out.push(r);
}

/// `c1 - k c2`, its modulus the smaller one.
pub fn crow_sub2(c1: &CRow, k: i128, c2: &CRow) -> Option<CRow> {
    if k == i128::MIN { return None; }
    let ts = match ev_comb(&c1.ts, 1, &c2.ts, -k) { Some(x) => x, None => return None };
    let kr = match k.checked_mul(c2.r) { Some(x) => x, None => return None };
    let r = match c1.r.checked_sub(kr) { Some(x) => x, None => return None };
    if !sm(r) { return None; }
    let kc = match ix_comb(&c1.kc, 1, &c2.kc, -k) { Some(x) => x, None => return None };
    let ke = match ix_comb(&c1.ke, 1, &c2.ke, -k) { Some(x) => x, None => return None };
    Some(CRow { ts, r, t: if c1.t < c2.t { c1.t } else { c2.t }, kc, ke })
}

/// Eliminates `v` from the congruences by one naming it with coefficient ±1 (removed): the others keep their
/// constraint mod the smaller modulus instead of dropping with `v` (`cwit_ok` combines congruences the same way).
fn cpivot(s: &mut Sys, v: EV) {
    let mut best: usize = s.rc.len();
    let mut k = 0;
    while k < s.rc.len()
        invariant k <= s.rc.len(), best <= s.rc.len(),
        decreases s.rc.len() - k,
    {
        let a = coef(&s.rc[k].ts, v);
        if (a == 1 || a == -1) && (best == s.rc.len() || s.rc[k].t > s.rc[best].t) { best = k; }
        k += 1;
    }
    if best == s.rc.len() { return; }
    let e = s.rc.remove(best);
    let b = coef(&e.ts, v);
    let mut old = Vec::new();
    std::mem::swap(&mut old, &mut s.rc);
    while old.len() > 0
        decreases old.len(),
    {
        let r = match old.pop() { Some(r) => r, None => break };
        let a = coef(&r.ts, v);
        if a == 0 {
            s.rc.push(r);
        } else if s.fuel > 0 && a != i128::MIN && (b == 1 || b == -1) {
            s.fuel = s.fuel - 1;
            match crow_sub2(&r, if b == 1 { a } else { -a }, &e) { Some(n) => cput(&mut s.rc, n), None => {} }
        }
    }
}

/// Eliminates `v` from the inequality rows by Fourier-Motzkin (at most `cap` rows after); congruences on `v` drop.
pub fn fm(s: &mut Sys, v: EV, cap: usize) {
    let mut pos: Vec<Row> = Vec::new();
    let mut neg: Vec<Row> = Vec::new();
    let mut old = Vec::new();
    std::mem::swap(&mut old, &mut s.ri);
    while old.len() > 0
        decreases old.len(),
    {
        let r = match old.pop() { Some(r) => r, None => break };
        if s.fuel > 0 { s.fuel = s.fuel - 1; }
        let a = coef(&r.ts, v);
        if a > 0 { pos.push(r); } else if a < 0 { neg.push(r); } else { s.ri.push(r); }
    }
    let mut x = 0;
    while x < pos.len()
        invariant x <= pos.len(),
        decreases pos.len() - x,
    {
        let mut y = 0;
        while y < neg.len() && s.ri.len() < cap && s.fuel > 0
            invariant y <= neg.len(), x < pos.len(),
            decreases neg.len() - y,
        {
            s.fuel = s.fuel - 1;
            let ap = coef(&pos[x].ts, v);
            let an = coef(&neg[y].ts, v);
            if an != i128::MIN {
                match row_comb(&pos[x], -an, &neg[y], ap) { Some(n) => keep(&mut s.ri, &mut s.dead, n), None => {} }
            }
            y += 1;
        }
        x += 1;
    }
    let mut old = Vec::new();
    std::mem::swap(&mut old, &mut s.rc);
    while old.len() > 0
        decreases old.len(),
    {
        let r = match old.pop() { Some(r) => r, None => break };
        if coef(&r.ts, v) == 0 { s.rc.push(r); }
    }
}

/// The terms of `ts` with a coefficient other than 0.
fn nz(ts: &Vec<(EV, i128)>) -> usize {
    let mut n: usize = 0;
    let mut k = 0;
    while k < ts.len()
        invariant k <= ts.len(), n <= k,
        decreases ts.len() - k,
    {
        if ts[k].1 != 0 { n += 1; }
        k += 1;
    }
    n
}

/// An equality row naming `v` and another variable (removed from the system), its coefficient ±1 if one is. An
/// equality naming `v` alone (`v = c`, a J snap of a point window) is never pivoted on: that would turn every relation
/// of `v` into a constant one, and a loop's relation to its bound would not survive the edge. It becomes two
/// inequality rows instead, for Fourier-Motzkin, which keeps each relation (docs/rca/2026-12-18-ctasm-point-pivot.md).
fn take_eq(s: &mut Sys, v: EV) -> Option<Row> {
    let mut best: usize = s.re.len();
    let mut rank: u8 = 0;
    let mut k = 0;
    while k < s.re.len()
        invariant k <= s.re.len(), best <= s.re.len(),
        decreases s.re.len() - k,
    {
        let a = coef(&s.re[k].ts, v);
        let r: u8 = if a == 0 || nz(&s.re[k].ts) < 2 { 0 } else if a == 1 || a == -1 { 2 } else { 1 };
        if r > rank { rank = r; best = k; }
        if rank == 2 { break; }
        k += 1;
    }
    if best < s.re.len() { return Some(s.re.remove(best)); }
    let mut old = Vec::new();
    std::mem::swap(&mut old, &mut s.re);
    while old.len() > 0
        decreases old.len(),
    {
        let r = match old.pop() { Some(r) => r, None => break };
        if coef(&r.ts, v) != 0 {
            match row_comb(&r, -1, &r, 0) { Some(n) => keep(&mut s.ri, &mut s.dead, n), None => {} }
            keep(&mut s.ri, &mut s.dead, r);
        } else {
            s.re.push(r);
        }
    }
    None
}

/// `v` occurs in some row.
fn occurs(s: &Sys, v: EV) -> bool {
    let mut k = 0;
    while k < s.ri.len()
        invariant k <= s.ri.len(),
        decreases s.ri.len() - k,
    {
        if coef(&s.ri[k].ts, v) != 0 { return true; }
        k += 1;
    }
    let mut k = 0;
    while k < s.rc.len()
        invariant k <= s.rc.len(),
        decreases s.rc.len() - k,
    {
        if coef(&s.rc[k].ts, v) != 0 { return true; }
        k += 1;
    }
    false
}

/// Every `Pre` variable of the system, once each.
fn pre_vars(s: &Sys) -> Vec<EV> {
    let mut out: Vec<EV> = Vec::new();
    let mut k = 0;
    while k < s.ri.len()
        invariant k <= s.ri.len(),
        decreases s.ri.len() - k,
    {
        add_pre(&mut out, &s.ri[k].ts);
        k += 1;
    }
    let mut k = 0;
    while k < s.re.len()
        invariant k <= s.re.len(),
        decreases s.re.len() - k,
    {
        add_pre(&mut out, &s.re[k].ts);
        k += 1;
    }
    let mut k = 0;
    while k < s.rc.len()
        invariant k <= s.rc.len(),
        decreases s.rc.len() - k,
    {
        add_pre(&mut out, &s.rc[k].ts);
        k += 1;
    }
    out
}

fn add_pre(out: &mut Vec<EV>, ts: &Vec<(EV, i128)>) {
    let mut k = 0;
    while k < ts.len()
        invariant k <= ts.len(),
        decreases ts.len() - k,
    {
        if is_pre(ts[k].0) && !has_ev(out, ts[k].0) { out.push(ts[k].0); }
        k += 1;
    }
}

pub fn has_ev(v: &Vec<EV>, x: EV) -> bool {
    let mut k = 0;
    while k < v.len()
        invariant k <= v.len(),
        decreases v.len() - k,
    {
        if eq_ev(v[k], x) { return true; }
        k += 1;
    }
    false
}

/// The number of inequality-row pairs Fourier-Motzkin forms for `v`.
fn fm_cost(s: &Sys, v: EV) -> u64 {
    let (mut p, mut n): (u64, u64) = (0, 0);
    let mut k = 0;
    while k < s.ri.len()
        invariant k <= s.ri.len(), p as int <= k, n as int <= k,
        decreases s.ri.len() - k,
    {
        let a = coef(&s.ri[k].ts, v);
        if a > 0 { p += 1; } else if a < 0 { n += 1; }
        k += 1;
    }
    match p.checked_mul(n) { Some(x) => x, None => u64::MAX }
}

/// Eliminates every `Pre` variable: by an equality where one names it, else by Fourier-Motzkin, cheapest first.
pub fn project(s: &mut Sys, cap: usize) {
    let vs = pre_vars(s);
    // the equalities first
    let mut k = 0;
    while k < vs.len()
        invariant k <= vs.len(),
        decreases vs.len() - k,
    {
        match take_eq(s, vs[k]) { Some(e) => pivot(s, &e, vs[k]), None => {} }
        k += 1;
    }
    let mut left = pre_vars(s);
    while left.len() > 0
        decreases left.len(),
    {
        let mut best = 0;
        let mut bc = u64::MAX;
        let mut k = 0;
        while k < left.len()
            invariant k <= left.len(), best < left.len(),
            decreases left.len() - k,
        {
            let c = fm_cost(s, left[k]);
            if c < bc { bc = c; best = k; }
            k += 1;
        }
        let v = left.remove(best);
        match take_eq(s, v) { Some(e) => pivot(s, &e, v), None => { cpivot(s, v); fm(s, v, cap) } }
    }
    // equalities left over `Post`: two inequality rows each, and the congruence mod 2^64 a later pivot can use
    let mut old = Vec::new();
    std::mem::swap(&mut old, &mut s.re);
    while old.len() > 0
        decreases old.len(),
    {
        let r = match old.pop() { Some(r) => r, None => break };
        if !has_pre(&r.ts) {
            if r.li.len() == 0 && r.ts.len() > 1 && r.c != i128::MIN && sm(r.c) {
                cput(&mut s.rc, CRow { ts: clone_ts(&r.ts), r: -r.c, t: 64, kc: Vec::new(), ke: clone_ix(&r.le) });
            }
            match row_comb(&r, -1, &r, 0) { Some(n) => keep(&mut s.ri, &mut s.dead, n), None => {} }
            keep(&mut s.ri, &mut s.dead, r);
        }
    }
    let mut old = Vec::new();
    std::mem::swap(&mut old, &mut s.ri);
    while old.len() > 0
        decreases old.len(),
    {
        let r = match old.pop() { Some(r) => r, None => break };
        if !has_pre(&r.ts) { s.ri.push(r); }
    }
    let mut old = Vec::new();
    std::mem::swap(&mut old, &mut s.rc);
    while old.len() > 0
        decreases old.len(),
    {
        let r = match old.pop() { Some(r) => r, None => break };
        if !has_pre(&r.ts) { s.rc.push(r); }
    }
}

pub fn has_pre(ts: &Vec<(EV, i128)>) -> bool {
    let mut k = 0;
    while k < ts.len()
        invariant k <= ts.len(),
        decreases ts.len() - k,
    {
        if is_pre(ts[k].0) { return true; }
        k += 1;
    }
    false
}

// ---- witnesses ----

/// `ts` is `μ·g` for some `μ >= 1` (as a multiset of terms, `g` with no zero term): that `μ`, else 0.
pub fn scale_of(ts: &Vec<(EV, i128)>, g: &Vec<(EV, i128)>) -> i128 {
    if ts.len() != g.len() || g.len() == 0 || g[0].1 == 0 { return 0; }
    let a = coef(ts, g[0].0);
    if a == 0 || a == i128::MIN || g[0].1 == i128::MIN || a % g[0].1 != 0 { return 0; }
    let mu = a / g[0].1;
    if mu < 1 { return 0; }
    let mut k = 0;
    while k < g.len()
        invariant k <= g.len(),
        decreases g.len() - k,
    {
        match g[k].1.checked_mul(mu) {
            Some(p) => { if coef(ts, g[k].0) != p { return 0; } },
            None => { return 0; },
        }
        k += 1;
    }
    mu
}

/// The rows sharing a variable with `seed`'s, transitively (at most `cap`), cloned.
fn component(rows: &Vec<Row>, seed: &Vec<(EV, i128)>, cap: usize) -> Vec<Row> {
    let mut vs: Vec<EV> = Vec::new();
    let mut k = 0;
    while k < seed.len()
        invariant k <= seed.len(),
        decreases seed.len() - k,
    {
        vs.push(seed[k].0);
        k += 1;
    }
    let mut used: Vec<bool> = Vec::new();
    let mut k = 0;
    while k < rows.len()
        invariant k <= rows.len(), used.len() == k,
        decreases rows.len() - k,
    {
        used.push(false);
        k += 1;
    }
    let mut out: Vec<Row> = Vec::new();
    let mut round = 0;
    let mut grew = true;
    while grew && round < 8
        invariant used.len() == rows.len(),
        decreases 8 - round,
    {
        grew = false;
        round += 1;
        let mut k = 0;
        while k < rows.len() && out.len() < cap
            invariant k <= rows.len(), used.len() == rows.len(),
            decreases rows.len() - k,
        {
            if !used[k] && shares(&rows[k].ts, &vs) {
                used.set(k, true);
                grew = true;
                put(&mut out, clone_row(&rows[k]));
                let ts = &rows[k].ts;
                let mut x = 0;
                while x < ts.len()
                    invariant x <= ts.len(),
                    decreases ts.len() - x,
                {
                    if !has_ev(&vs, ts[x].0) { vs.push(ts[x].0); }
                    x += 1;
                }
            }
            k += 1;
        }
    }
    out
}

fn shares(ts: &Vec<(EV, i128)>, vs: &Vec<EV>) -> bool {
    let mut k = 0;
    while k < ts.len()
        invariant k <= ts.len(),
        decreases ts.len() - k,
    {
        if has_ev(vs, ts[k].0) { return true; }
        k += 1;
    }
    false
}

/// A sum of at most `depth` rows, each with coefficient 1, whose terms are `res` and whose constants add to `need` or
/// more (so it gives `res + need <= 0`), with its provenance. Goal-directed: each step cancels `res`'s first term
/// with a row carrying exactly that term, so a span fact's chain through an index and a length (`x - y + 1`,
/// `y <= L7`, `L7 + p - L2`) is found where FM's capped component is crowded out by other length facts. A window
/// (one-variable row) that cancels the term outright costs no depth.
pub fn chain(rows: &Vec<Row>, res: &Vec<(EV, i128)>, need: i128, depth: u64, fuel: &mut u64) -> Option<(Vec<(u64, i128)>, Vec<(u64, i128)>)>
    decreases depth, res.len(),
{
    if res.len() == 0 { return if need <= 0 { Some((Vec::new(), Vec::new())) } else { None }; }
    if depth == 0 || !(-CLIM < need && need < CLIM) { return None; }
    let v = res[0];
    let mut tried: usize = 0;
    let n = rows.len();
    if n > usize::MAX / 4 { return None; }
    // windows (one-variable rows) first, then rows that shorten the residue, then two-term rows, then the rest
    let mut k = 0;
    while k < 4 * n && tried < 16
        invariant n <= usize::MAX / 4, k <= 4 * n, n == rows.len(), depth > 0, -CLIM < need < CLIM,
        decreases 4 * n - k,
    {
        if *fuel == 0 { return None; }
        *fuel = *fuel - 1;
        let pass = if k < n { 0u8 } else if k < 2 * n { 1u8 } else if k < 3 * n { 2u8 } else { 3u8 };
        let r = &rows[if k < n { k } else if k < 2 * n { k - n } else if k < 3 * n { k - 2 * n } else { k - 3 * n }];
        if (r.ts.len() == 1) == (pass == 0) && (pass < 2 || (r.ts.len() == 2) == (pass == 2)) && -CLIM < r.c && r.c < CLIM
            && coef(&r.ts, v.0) == v.1 {
            match ev_comb(res, 1, &r.ts, -1) {
                Some(res2) => if res2.len() < 4 && (pass == 0 || (res2.len() < res.len()) == (pass == 1)) {
                    tried += 1;
                    // a window that cancels the term outright costs no depth
                    let d2 = if pass == 0 && res2.len() < res.len() { depth } else { depth - 1 };
                    match chain(rows, &res2, need - r.c, d2, fuel) {
                        Some((li, le)) => match (ix_comb(&li, 1, &r.li, 1), ix_comb(&le, 1, &r.le, 1)) {
                            (Some(li2), Some(le2)) => { return Some((li2, le2)); },
                            _ => {},
                        },
                        None => {},
                    }
                },
                None => {},
            }
        }
        k += 1;
    }
    None
}

/// A Farkas witness that `rows` give `g.ts + g.c <= 0` (`g.ts` with no zero term): `(li, le, μ)`. One row that is
/// `μ·g` and strong enough, else Fourier-Motzkin over `rows`' component of `g` and `g`'s negation
/// `-g.ts + 1 - g.c <= 0` (provenance `GOAL`) down to `0 < C`.
pub fn wit(rows: &Vec<Row>, g: &Vec<(EV, i128)>, gc: i128, cap: usize, fuel: &mut u64) -> Option<(Vec<(u64, i128)>, Vec<(u64, i128)>, i128)> {
    if *fuel < rows.len() as u64 { *fuel = 0; return None; }
    *fuel = *fuel - rows.len() as u64;
    let mut k = 0;
    while k < rows.len()
        invariant k <= rows.len(),
        decreases rows.len() - k,
    {
        let mu = scale_of(&rows[k].ts, g);
        if mu >= 1 {
            match (mu.checked_mul(gc), rows[k].c.checked_add(mu - 1)) {
                (Some(l), Some(r)) => { if l <= r { return Some((clone_ix(&rows[k].li), clone_ix(&rows[k].le), mu)); } },
                _ => {},
            }
        }
        k += 1;
    }
    let comp = component(rows, g, cap);
    let neg = match ev_comb(g, -1, g, 0) { Some(x) => x, None => return None };
    let nc = match (1i128).checked_sub(gc) { Some(x) => x, None => return None };
    if !smc(nc) { return None; }
    let mut gl: Vec<(u64, i128)> = Vec::new();
    gl.push((GOAL, 1));
    let mut s = Sys { ri: comp, re: Vec::new(), rc: Vec::new(), dead: None, fuel: *fuel };
    s.ri.push(Row { ts: neg, c: nc, li: gl, le: Vec::new() });
    let mut vs: Vec<EV> = Vec::new();
    let mut k = 0;
    while k < s.ri.len()
        invariant k <= s.ri.len(),
        decreases s.ri.len() - k,
    {
        let ts = &s.ri[k].ts;
        let mut x = 0;
        while x < ts.len()
            invariant x <= ts.len(),
            decreases ts.len() - x,
        {
            if !has_ev(&vs, ts[x].0) { vs.push(ts[x].0); }
            x += 1;
        }
        k += 1;
    }
    let mut found: Option<(Vec<(u64, i128)>, Vec<(u64, i128)>, i128)> = None;
    while vs.len() > 0 && found.is_none() && s.fuel > 0
        decreases vs.len(),
    {
        let mut best = 0;
        let mut bc = u64::MAX;
        let mut k = 0;
        while k < vs.len()
            invariant k <= vs.len(), best < vs.len(),
            decreases vs.len() - k,
        {
            let c = fm_cost(&s, vs[k]);
            if c < bc { bc = c; best = k; }
            k += 1;
        }
        let v = vs.remove(best);
        s.dead = None;
        fm(&mut s, v, cap);
        found = goal_of(&s.dead);
    }
    *fuel = s.fuel;
    found
}

/// A contradiction that uses the goal: its provenance without the goal, and the goal's multiplier.
fn goal_of(d: &Option<Row>) -> Option<(Vec<(u64, i128)>, Vec<(u64, i128)>, i128)> {
    match d {
        Some(r) => {
            let mut mu: i128 = 0;
            let mut li: Vec<(u64, i128)> = Vec::new();
            let mut k = 0;
            while k < r.li.len()
                invariant k <= r.li.len(),
                decreases r.li.len() - k,
            {
                if r.li[k].0 == GOAL { mu = r.li[k].1; } else { li.push(r.li[k]); }
                k += 1;
            }
            if mu >= 1 { Some((li, clone_ix(&r.le), mu)) } else { None }
        },
        None => None,
    }
}

} // verus!

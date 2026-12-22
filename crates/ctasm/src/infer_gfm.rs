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

/// A sum's room: the length of both sides.
fn cap2(a: usize, b: usize) -> usize { if a <= 4096 && b <= 4096 { a + b } else { 0 } }

/// `kx·x + ky·y`, zero terms dropped, every coefficient small.
pub fn ev_comb(x: &Vec<(EV, i128)>, kx: i128, y: &Vec<(EV, i128)>, ky: i128) -> Option<Vec<(EV, i128)>> {
    let mut acc: Vec<(EV, i128)> = Vec::with_capacity(cap2(x.len(), y.len()));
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
    // most sums cancel nothing: `acc` is the answer then (the allocations are half of infer's time)
    let mut zero = false;
    let mut k = 0;
    while k < acc.len()
        invariant k <= acc.len(),
        decreases acc.len() - k,
    {
        if !sm(acc[k].1) { return None; }
        if acc[k].1 == 0 { zero = true; }
        k += 1;
    }
    if !zero { return Some(acc); }
    let mut out: Vec<(EV, i128)> = Vec::with_capacity(acc.len());
    let mut k = 0;
    while k < acc.len()
        invariant k <= acc.len(),
        decreases acc.len() - k,
    {
        if acc[k].1 != 0 { out.push(acc[k]); }
        k += 1;
    }
    Some(out)
}

pub fn ix_comb(x: &Vec<(u64, i128)>, kx: i128, y: &Vec<(u64, i128)>, ky: i128) -> Option<Vec<(u64, i128)>> {
    let mut acc: Vec<(u64, i128)> = Vec::with_capacity(cap2(x.len(), y.len()));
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
    // most sums cancel nothing: `acc` is the answer then (the allocations are half of infer's time)
    let mut zero = false;
    let mut k = 0;
    while k < acc.len()
        invariant k <= acc.len(),
        decreases acc.len() - k,
    {
        if !sm(acc[k].1) { return None; }
        if acc[k].1 == 0 { zero = true; }
        k += 1;
    }
    if !zero { return Some(acc); }
    let mut out: Vec<(u64, i128)> = Vec::with_capacity(acc.len());
    let mut k = 0;
    while k < acc.len()
        invariant k <= acc.len(),
        decreases acc.len() - k,
    {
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
    let mut out: Vec<(EV, i128)> = Vec::with_capacity(ts.len());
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
    let mut out: Vec<(u64, i128)> = Vec::with_capacity(ts.len());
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

/// `ts` with each variable once and no zero term (NUMB5: `add %r15,%r15`'s effect names `Pre(r15)` twice, and `coef`
/// reads only the first, so the elimination dropped every `r15` fact).
fn merge_ts(ts: &Vec<(EV, i128)>) -> Option<Vec<(EV, i128)>> {
    let mut m: Vec<(EV, i128)> = Vec::with_capacity(ts.len());
    let mut k = 0;
    while k < ts.len()
        invariant k <= ts.len(),
        decreases ts.len() - k,
    {
        if !ev_add(&mut m, ts[k].0, ts[k].1) { return None; }
        k += 1;
    }
    let mut zero = false;
    let mut k = 0;
    while k < m.len()
        invariant k <= m.len(),
        decreases m.len() - k,
    {
        if m[k].1 == 0 { zero = true; } else if !sm(m[k].1) { return None; }
        k += 1;
    }
    if !zero { return Some(m); }
    let mut out: Vec<(EV, i128)> = Vec::with_capacity(m.len());
    let mut k = 0;
    while k < m.len()
        invariant k <= m.len(),
        decreases m.len() - k,
    {
        if m[k].1 != 0 { out.push(m[k]); }
        k += 1;
    }
    Some(out)
}

fn unit(k: usize) -> Vec<(u64, i128)> {
    let mut v: Vec<(u64, i128)> = Vec::with_capacity(1);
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
    sys_of2(p, skip, &none, &none, fuel)
}

/// `sys_of`, skipping the equalities `skip_e` and the congruences `skip_c` mark as well (`infer_gprune::prune`).
/// `r` nearest 0 modulo `2^t`: a fact states its residue in `[0, 2^t)`, where `x - y ≡ -513 (mod 2^64)` is past `LIM`.
pub fn centered(r: i128, t: u8) -> i128 {
    if t < 1 || t > 64 { return r; }
    let m = 1i128 << (t as u32);
    if r > m / 2 && r < m { r - m } else { r }
}

pub fn sys_of2(p: &PremX, skip: &Vec<bool>, skip_e: &Vec<bool>, skip_c: &Vec<bool>, fuel: u64) -> Sys {
    let mut ri: Vec<Row> = Vec::new();
    let mut k = 0;
    while k < p.pi.len()
        invariant k <= p.pi.len(),
        decreases p.pi.len() - k,
    {
        let f = &p.pi[k];
        let sk = k < skip.len() && skip[k];
        if !sk && lf_ok(f) {
            match merge_ts(&f.ts) { Some(ts) => ri.push(Row { ts, c: f.c, li: unit(k), le: Vec::new() }), None => {} }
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
        if !se && lf_ok(f) {
            match merge_ts(&f.ts) { Some(ts) => re.push(Row { ts, c: f.c, li: Vec::new(), le: unit(k) }), None => {} }
        }
        k += 1;
    }
    let mut rc: Vec<CRow> = Vec::new();
    let mut k = 0;
    while k < p.pc.len()
        invariant k <= p.pc.len(),
        decreases p.pc.len() - k,
    {
        let f = &p.pc[k];
        let r = centered(f.r, f.t);
        if !(k < skip_c.len() && skip_c[k]) && f.t <= 64 && sm(r) {
            match merge_ts(&f.ts) { Some(ts) => rc.push(CRow { ts, r, t: f.t, kc: unit(k), ke: Vec::new() }), None => {} }
        }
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

/// `pivot` on the equality rows.
fn pivot_re(s: &mut Sys, e: &Row, v: EV) {
    let b = coef(&e.ts, v);
    if b == 0 || b == i128::MIN { return; }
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
}

/// Eliminates `v` by the equality row `e` (its coefficient `b` on `v`, removed from the system).
fn pivot(s: &mut Sys, e: &Row, v: EV) {
    let b = coef(&e.ts, v);
    if b == 0 || b == i128::MIN { return; }
    let ab = if b < 0 { -b } else { b };
    let mut old = Vec::with_capacity(s.ri.len());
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
    pivot_re(s, e, v);
    let mut old = Vec::with_capacity(s.rc.len());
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
    // NUMB3: `e` itself as a congruence, so `cdrop` keeps what `b·v` leaves (`rdi' - rdi ≡ 0 (mod 8)` from `8·rcx`)
    if (b > 1 || b < -1) && e.li.len() == 0 && e.c != i128::MIN && sm(e.c) {
        s.rc.push(CRow { ts: clone_ts(&e.ts), r: -e.c, t: 64, kc: Vec::new(), ke: clone_ix(&e.le) });
        cdrop(s, v);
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
    if best == s.rc.len() { cdrop(s, v); return; }
    let e = s.rc.remove(best);
    let b = coef(&e.ts, v);
    let mut old = Vec::with_capacity(s.rc.len());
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

/// NUMB3: with no ±1 pivot, a congruence naming `v` with coefficient `a = 2^z·odd` keeps its other terms mod
/// `2^min(t, z)` (`a·v` is a multiple of it; `cwit_ok` accepts the same row for that modulus). memcpy's
/// `rdi' = rdi + 8·rcx` then leaves `rdi' ≡ rdi (mod 8)` once `rcx` is gone.
fn cdrop(s: &mut Sys, v: EV) {
    let mut old = Vec::with_capacity(s.rc.len());
    std::mem::swap(&mut old, &mut s.rc);
    let mut q = 0;
    while q < old.len()
        invariant q <= old.len(),
        decreases old.len() - q,
    {
        let mut r = CRow { ts: Vec::new(), r: 0, t: 0, kc: Vec::new(), ke: Vec::new() };
        core::mem::swap(&mut old[q], &mut r);
        q += 1;
        let a = coef(&r.ts, v);
        if a == 0 {
            s.rc.push(r);
        } else if a != i128::MIN {
            let mut x = a;
            let mut z: u8 = 0;
            let mut m: i128 = 1;
            while z < r.t && z < 62 && m <= 0x2000_0000_0000_0000 && x % 2 == 0
                invariant 0 <= z <= 62, 1 <= m <= 0x4000_0000_0000_0000,
                decreases 62 - z,
            {
                x = x / 2;
                z = z + 1;
                m = m * 2;
            }
            if z >= 1 {
                let mut one: Vec<(EV, i128)> = Vec::new();
                one.push((v, a));
                match ev_comb(&r.ts, 1, &one, -1) {
                    Some(ts) => {
                        let rr = r.r % m;
                        let rr = if rr < 0 { rr + m } else { rr };
                        if ts.len() > 0 { cput(&mut s.rc, CRow { ts, r: rr, t: z, kc: r.kc, ke: r.ke }); }
                    },
                    None => {},
                }
            }
        }
    }
}

/// Eliminates `v` from the inequality rows by Fourier-Motzkin (at most `cap` rows after); congruences on `v` drop.
pub fn fm(s: &mut Sys, v: EV, cap: usize) {
    let mut pos: Vec<Row> = Vec::new();
    let mut neg: Vec<Row> = Vec::new();
    let mut old = Vec::with_capacity(s.ri.len());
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
    let mut old = Vec::with_capacity(s.rc.len());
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
/// NUMB5: each congruence's one-variable consequences, added to `rc`: `a·v + Σ b_i·u_i ≡ r (mod 2^t)` with `a` odd
/// gives `a·v ≡ r (mod 2^t')`, `t'` the least of `t` and each `b_i`'s power of 2, when `t' >= 1` (the same witness:
/// the dropped terms vanish mod `2^t'`). A loop's entry may hold `rsi = 2·rcx` where its back edge holds only
/// `rsi ≡ 0 (mod 2)`; the join keeps a register's congruence only when both sides state it alone (`gjoin`).
pub fn csingles(rc: &mut Vec<CRow>) {
    let n = rc.len();
    if n > 256 { return; }
    let mut out: Vec<CRow> = Vec::new();
    let mut k = 0;
    while k < n && k < rc.len()
        invariant k <= n,
        decreases n - k,
    {
        let c = &rc[k];
        if c.ts.len() >= 2 && c.t >= 1 && c.t <= 64 {
            let mut x = 0;
            while x < c.ts.len()
                invariant x <= c.ts.len(),
                decreases c.ts.len() - x,
            {
                let a = c.ts[x].1;
                if a % 2 != 0 {
                    let mut t2 = c.t;
                    let mut y = 0;
                    while y < c.ts.len()
                        invariant y <= c.ts.len(),
                        decreases c.ts.len() - y,
                    {
                        if y != x { let z = tz(c.ts[y].1); if z < t2 { t2 = z; } }
                        y += 1;
                    }
                    if t2 >= 1 {
                        let mut ts: Vec<(EV, i128)> = Vec::new();
                        ts.push(c.ts[x]);
                        if !has_crow(rc, &ts, t2) && !has_crow(&out, &ts, t2) {
                            out.push(CRow { ts, r: c.r, t: t2, kc: clone_ix(&c.kc), ke: clone_ix(&c.ke) });
                        }
                    }
                }
                x += 1;
            }
        }
        k += 1;
    }
    rc.append(&mut out);
}

/// `rc` has a congruence on exactly `ts` at modulus `2^t` or finer.
fn has_crow(rc: &Vec<CRow>, ts: &Vec<(EV, i128)>, t: u8) -> bool {
    let mut k = 0;
    while k < rc.len()
        invariant k <= rc.len(),
        decreases rc.len() - k,
    {
        if rc[k].t >= t && scale_of(&rc[k].ts, ts) == 1 && rc[k].ts.len() == ts.len() { return true; }
        k += 1;
    }
    false
}

/// The power of 2 in `x` (64 for 0 and beyond).
pub fn tz(x: i128) -> (r: u8)
    ensures r <= 64,
{
    if x == 0 { return 64; }
    let mut t: u8 = 0;
    let mut y = x;
    while t < 64 && y % 2 == 0
        invariant t <= 64,
        decreases 64 - t,
    {
        y = y / 2;
        t += 1;
    }
    t
}

fn take_eq(s: &mut Sys, v: EV) -> Option<Row> {
    let mut best: usize = s.re.len();
    let mut rank: u8 = 0;
    let mut k = 0;
    while k < s.re.len()
        invariant k <= s.re.len(), best <= s.re.len(),
        decreases s.re.len() - k,
    {
        let a = coef(&s.re[k].ts, v);
        // a unit pivot first, one of two terms before a longer (which mixes into every row: `L5 = 16 n` became `L5 + L4 = 16 n + 16 m`), else the least power of 2 in `v`'s coefficient: its congruence keeps the most (NUMB5:
        // `r15 = 2·rsi` before `L0 = 16·rsi` leaves `r15 ≡ 0 (mod 2)`, not only `8·r15 ≡ 0 (mod 16)`)
        let r: u8 = if a == 0 || nz(&s.re[k].ts) < 2 { 0 } else if a == 1 || a == -1 { if s.re[k].ts.len() <= 2 { 70 } else { 69 } } else { 65 - tz(a) };
        if r > rank { rank = r; best = k; }
        if rank == 70 { break; }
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

// ---- the frame equalities at once ----

/// `Pre(v)` becomes `post`: the frame equality `ix`, whose coefficient on `Pre(v)` is `q` (1 or -1).
struct Ren { pre: EV, post: EV, ix: u64, q: i128 }

/// `r` as a frame equality `Post(v) = Pre(v)` straight from the premises.
fn ren_of(r: &Row) -> Option<Ren> {
    if r.ts.len() != 2 || r.c != 0 || r.li.len() != 0 || r.le.len() != 1 || r.le[0].1 != 1 { return None; }
    let ((x, a), (y, b)) = (r.ts[0], r.ts[1]);
    if !((a == 1 && b == -1) || (a == -1 && b == 1)) { return None; }
    match (x, y) {
        (EV::Pre(v), EV::Post(w)) => if eq_var(v, w) { Some(Ren { pre: x, post: y, ix: r.le[0].0, q: a }) } else { None },
        (EV::Post(w), EV::Pre(v)) => if eq_var(v, w) { Some(Ren { pre: y, post: x, ix: r.le[0].0, q: b }) } else { None },
        _ => None,
    }
}

fn ren_ix(m: &Vec<Ren>, v: EV) -> (r: usize)
    ensures r <= m.len(),
{
    let mut k = 0;
    while k < m.len()
        invariant k <= m.len(),
        decreases m.len() - k,
    {
        if eq_ev(m[k].pre, v) { return k; }
        k += 1;
    }
    m.len()
}

/// `ts` with every variable of `m` renamed, the frame equalities that takes added to `le`: None when it names none of
/// them, `Some(None)` when a number is too large.
fn ren_ts(m: &Vec<Ren>, ts: &Vec<(EV, i128)>, le: &Vec<(u64, i128)>) -> Option<Option<(Vec<(EV, i128)>, Vec<(u64, i128)>)>> {
    let mut hit = false;
    let mut k = 0;
    while k < ts.len() && !hit
        invariant k <= ts.len(),
        decreases ts.len() - k,
    {
        if is_pre(ts[k].0) && ren_ix(m, ts[k].0) < m.len() { hit = true; }
        k += 1;
    }
    if !hit { return None; }
    let mut out: Vec<(EV, i128)> = Vec::with_capacity(ts.len());
    let mut l2: Vec<(u64, i128)> = Vec::with_capacity(cap2(le.len(), ts.len()));
    let mut k = 0;
    while k < le.len()
        invariant k <= le.len(),
        decreases le.len() - k,
    {
        l2.push(le[k]);
        k += 1;
    }
    let mut k = 0;
    while k < ts.len()
        invariant k <= ts.len(),
        decreases ts.len() - k,
    {
        let (v, a) = ts[k];
        if !(is_pre(v) && ren_ix(m, v) < m.len()) && !ev_add(&mut out, v, a) { return Some(None); }
        k += 1;
    }
    // the renamed terms last, in the pivots' order, as pivoting leaves them
    let mut x = 0;
    while x < m.len()
        invariant x <= m.len(),
        decreases m.len() - x,
    {
        let a = coef(ts, m[x].pre);
        if a != 0 {
            if a == i128::MIN || !sm(a) || !ev_add(&mut out, m[x].post, a) { return Some(None); }
            // the row plus `-a·q` times `q·Pre(v) - q·Post(v) == 0`
            if !ix_add(&mut l2, m[x].ix, if m[x].q == 1 { -a } else { a }) { return Some(None); }
        }
        x += 1;
    }
    match (ev_comb(&out, 1, &Vec::new(), 1), ix_comb(&l2, 1, &Vec::new(), 1)) { (Some(o), Some(l)) => Some(Some((o, l))), _ => Some(None) }
}

/// The pivots on the frame equalities `m`, in one pass over the inequality and congruence rows (`pivot_re` did the
/// equalities): pivoting one by one read every row once per variable, nearly all of an edge's work
/// (docs/rca/2026-12-22-ctasm-frame-pivots.md). Each pivot turns the rows' order around, and the caps on facts keep the
/// first ones, so the order is the one `m.len()` pivots leave.
fn rename(s: &mut Sys, m: &mut Vec<Ren>) {
    if m.len() == 0 { return; }
    // the rows naming each variable, so that a pivot visits those alone
    let n = s.ri.len();
    let mut at: Vec<Vec<usize>> = Vec::with_capacity(m.len());
    let mut x = 0;
    while x < m.len()
        invariant x <= m.len(), at.len() == x,
        decreases m.len() - x,
    { at.push(Vec::new()); x += 1; }
    let mut k = 0;
    while k < s.ri.len()
        invariant k <= s.ri.len(), at.len() == m.len(),
        decreases s.ri.len() - k,
    {
        if s.fuel > 0 { s.fuel = s.fuel - 1; }
        let ts = &s.ri[k].ts;
        let mut q = 0;
        while q < ts.len()
            invariant q <= ts.len(), at.len() == m.len(),
            decreases ts.len() - q,
        {
            if is_pre(ts[q].0) {
                let x = ren_ix(m, ts[q].0);
                if x < m.len() {
                    let mut l = Vec::new();
                    std::mem::swap(&mut l, &mut at[x]);
                    l.push(k);
                    std::mem::swap(&mut l, &mut at[x]);
                }
            }
            q += 1;
        }
        k += 1;
    }
    // pivot `x` reads the rows backwards for even `x`; a row with no term is gone
    let mut x = 0;
    while x < m.len()
        invariant x <= m.len(), at.len() == m.len(),
        decreases m.len() - x,
    {
        let back = x % 2 == 0;
        let l = &at[x];
        let mut q = 0;
        while q < l.len()
            invariant q <= l.len(), x < m.len(),
            decreases l.len() - q,
        {
            let k = if back { l[l.len() - 1 - q] } else { l[q] };
            q += 1;
            if k < s.ri.len() && s.ri[k].ts.len() > 0 {
                if s.fuel > 0 { s.fuel = s.fuel - 1; }
                let mut r = Row { ts: Vec::new(), c: 0, li: Vec::new(), le: Vec::new() };
                core::mem::swap(&mut s.ri[k], &mut r);
                if let Some(r) = ren_row(&m[x], r) { ren_put(&mut s.ri, &mut s.dead, r, k, back); }
            }
        }
        x += 1;
    }
    let mut old = Vec::with_capacity(n);
    std::mem::swap(&mut old, &mut s.ri);
    while old.len() > 0
        decreases old.len(),
    {
        match old.pop() { Some(r) => if r.ts.len() > 0 { s.ri.push(r); }, None => break }
    }
    let mut old = Vec::with_capacity(s.rc.len());
    std::mem::swap(&mut old, &mut s.rc);
    while old.len() > 0
        decreases old.len(),
    {
        let r = match old.pop() { Some(r) => r, None => break };
        if s.fuel > 0 { s.fuel = s.fuel - 1; }
        match ren_ts(m, &r.ts, &r.ke) {
            None => s.rc.push(r),
            Some(Some((ts, ke))) => s.rc.push(CRow { ts, r: r.r, t: r.t, kc: r.kc, ke }),
            Some(None) => {},
        }
    }
    if m.len() % 2 == 0 {
        turn(&mut s.ri);
        turn(&mut s.rc);
    }
    m.truncate(0);
}

/// `r` with `f.pre` renamed: its new term last, as `ev_comb` puts it.
fn ren_row(f: &Ren, r: Row) -> Option<Row> {
    let mut r = r;
    let a = coef(&r.ts, f.pre);
    if a == i128::MIN || !sm(a) { return None; }
    let mut ts: Vec<(EV, i128)> = Vec::with_capacity(r.ts.len());
    let mut k = 0;
    while k < r.ts.len()
        invariant k <= r.ts.len(),
        decreases r.ts.len() - k,
    {
        if !eq_ev(r.ts[k].0, f.pre) { ts.push(r.ts[k]); }
        k += 1;
    }
    if !ev_add(&mut ts, f.post, a) { return None; }
    // the row plus `-a·q` times `q·Pre(v) - q·Post(v) == 0`
    if !ix_add(&mut r.le, f.ix, if f.q == 1 { -a } else { a }) { return None; }
    match ev_comb(&ts, 1, &Vec::new(), 1) { Some(ts) => Some(Row { ts, c: r.c, li: r.li, le: r.le }), None => None }
}

/// `keep` in place `k`: against the rows a pivot reading backwards (`back`) or forwards has already put out.
fn ren_put(rs: &mut Vec<Row>, dead: &mut Option<Row>, r: Row, k: usize, back: bool) {
    let n = rs.len();
    if k >= n { return; }
    if r.ts.len() == 0 {
        let mut none = Vec::new();
        keep(&mut none, dead, r);
        return;
    }
    let mut j = 0;
    let lim = if back { n - 1 - k } else { k };
    while j < lim
        invariant j <= lim, lim < n, rs.len() == n,
        decreases lim - j,
    {
        let q = if back { n - 1 - j } else { j };
        if rs[q].ts.len() == r.ts.len() && scale_of(&rs[q].ts, &r.ts) == 1 {
            if r.c > rs[q].c || (r.c == rs[q].c && uses_goal(&r.li) && !uses_goal(&rs[q].li)) { rs.set(q, r); }
            return;
        }
        j += 1;
    }
    rs.set(k, r);
}

/// `v` in reverse order.
fn turn<T>(v: &mut Vec<T>) {
    let mut out: Vec<T> = Vec::with_capacity(v.len());
    while v.len() > 0
        decreases v.len(),
    {
        match v.pop() { Some(x) => out.push(x), None => break }
    }
    std::mem::swap(&mut out, v);
}

/// An equality names `v` and nothing else (`take_eq` may turn it into inequality rows).
fn point_eq(s: &Sys, v: EV) -> bool {
    let mut k = 0;
    while k < s.re.len()
        invariant k <= s.re.len(),
        decreases s.re.len() - k,
    {
        if coef(&s.re[k].ts, v) != 0 && nz(&s.re[k].ts) < 2 { return true; }
        k += 1;
    }
    false
}

/// Eliminates `v`: from the congruences by one of them, from the rows by an equality held as two of them (exact, and no
/// row more), else by Fourier-Motzkin.
fn elim(s: &mut Sys, v: EV, cap: usize) {
    cpivot(s, v);
    if !epivot(s, v) { fm(s, v, cap); }
}

/// A variable's place among names of one value, the longest-lived first: a view's length (no step ends it), a stack
/// slot, the highest (its frame returns last), a callee-saved register, another register.
pub fn life(v: Var) -> (u8, i128) {
    match v {
        Var::L(k) => (0, k as i128),
        Var::S(o) => (1, if o > i128::MIN { -o } else { i128::MAX }),
        Var::G(g) => {
            let x = crate::infer_call::gx(g);
            (if x == 3 || x == 5 || x >= 12 { 2 } else { 3 }, x as i128)
        },
    }
}

pub fn longer(x: Var, y: Var) -> bool {
    let (a, b) = (life(x), life(y));
    a.0 < b.0 || (a.0 == b.0 && a.1 < b.1)
}

/// A row `x - y + c <= 0` over `Post`: `(x, y, c)`.
pub fn diff_of(r: &Row) -> Option<(Var, Var, i128)> {
    if r.ts.len() != 2 || !smc(r.c) { return None; }
    match (r.ts[0], r.ts[1]) {
        ((EV::Post(x), 1), (EV::Post(y), -1)) => Some((x, y, r.c)),
        ((EV::Post(y), -1), (EV::Post(x), 1)) => Some((x, y, r.c)),
        _ => None,
    }
}

/// The equalities `x = y + c` that two opposite rows hold, `y` the longer-lived: `(x, y, c, x - y - c <= 0's row,
/// y - x + c <= 0's row)`.
pub fn eq_pairs(rows: &Vec<Row>) -> Vec<(Var, Var, i128, usize, usize)> {
    let mut ds: Vec<(Var, Var, i128, usize)> = Vec::new();
    let mut k = 0;
    while k < rows.len()
        invariant k <= rows.len(), forall|q: int| 0 <= q < ds.len() ==> (#[trigger] ds[q]).3 < rows.len(),
        decreases rows.len() - k,
    {
        if let Some((x, y, c)) = diff_of(&rows[k]) { if -CLIM < c && c < CLIM { ds.push((x, y, c, k)); } }
        k += 1;
    }
    let mut out: Vec<(Var, Var, i128, usize, usize)> = Vec::new();
    let mut k = 0;
    while k < ds.len()
        invariant k <= ds.len(),
        decreases ds.len() - k,
    {
        let (x, y, c, r) = ds[k];
        if longer(y, x) && c > i128::MIN {
            let mut z = 0;
            let mut hit = false;
            while z < ds.len() && !hit
                invariant z <= ds.len(), c > i128::MIN,
                decreases ds.len() - z,
            {
                let (y2, x2, c2, r2) = ds[z];
                if c2 == -c && crate::rel_x::eq_var(x, x2) && crate::rel_x::eq_var(y, y2) { out.push((x, y, -c, r, r2)); hit = true; }
                z += 1;
            }
        }
        k += 1;
    }
    out
}

/// Two opposite rows `x - y + c <= 0` and `y - x + c2 <= 0` with `c + c2 > 0`: no run takes the edge.
fn pair_dead(rows: &Vec<Row>) -> Option<Row> {
    let mut k = 0;
    while k < rows.len()
        invariant k <= rows.len(),
        decreases rows.len() - k,
    {
        if let Some((x, y, c)) = diff_of(&rows[k]) {
            let mut z = 0;
            while z < k
                invariant z <= k, k < rows.len(),
                decreases k - z,
            {
                if let Some((y2, x2, c2)) = diff_of(&rows[z]) {
                    if -CLIM < c && c < CLIM && -CLIM < c2 && c2 < CLIM && c + c2 > 0 && crate::rel_x::eq_var(x, x2) && crate::rel_x::eq_var(y, y2) {
                        if let Some(r) = row_comb(&rows[k], 1, &rows[z], 1) { if r.ts.len() == 0 && r.c > 0 { return Some(r); } }
                    }
                }
                z += 1;
            }
        }
        k += 1;
    }
    None
}

/// Every class of equal variables written by its longest-lived name: `x = y + c` once for each other member (two rows),
/// and `y` in place of `x` in every other row. A class of `n` takes `2(n - 1)` rows, where a step leaves up to
/// `n(n - 1)`, and each inequality between two classes one row, not one a pair of members. A row is replaced by a sum
/// with rows of the system, so it keeps a provenance.
pub fn star(s: &mut Sys) {
    let mut round: usize = 0;
    let mut fresh = true;
    while round < 256 && s.fuel > 0 && s.dead.is_none()
        decreases 256 - round,
    {
        round += 1;
        // the shortest-lived `x` with an equality that some row beside its own two still names
        let es = eq_pairs(&s.ri);
        let mut best: Option<(Var, usize, usize)> = None;
        let mut k = 0;
        while k < es.len()
            invariant k <= es.len(),
            decreases es.len() - k,
        {
            let (x, _, _, r1, r2) = es[k];
            let worse = match best { Some((b, _, _)) => longer(b, x), None => true };
            if worse && named(&s.ri, EV::Post(x), r1, r2) { best = Some((x, r1, r2)); }
            k += 1;
        }
        match best {
            Some((x, r1, r2)) => { subst(s, EV::Post(x), r1, r2, fresh); fresh = false; },
            None => { s.dead = pair_dead(&s.ri); return; },
        }
    }
}

/// A row other than `r1` and `r2` names `v`.
fn named(rows: &Vec<Row>, v: EV, r1: usize, r2: usize) -> bool {
    let mut k = 0;
    while k < rows.len()
        invariant k <= rows.len(),
        decreases rows.len() - k,
    {
        if k != r1 && k != r2 && rows[k].ts.len() > 1 && coef(&rows[k].ts, v) != 0 { return true; }
        k += 1;
    }
    false
}

/// `v` replaced, by the equality rows `r1` and `r2` (opposite), in every other row of two terms or more. `fresh`: two rows
/// of `s` may have the same terms; else only a rewritten row is looked up (`put`), and an untouched one among those.
fn subst(s: &mut Sys, v: EV, r1: usize, r2: usize, fresh: bool) {
    if r1 >= s.ri.len() || r2 >= s.ri.len() { return; }
    let (p, m) = (clone_row(&s.ri[r1]), clone_row(&s.ri[r2]));
    let (bp, bm) = (coef(&p.ts, v), coef(&m.ts, v));
    if !((bp == 1 && bm == -1) || (bp == -1 && bm == 1)) { return; }
    let mut out: Vec<Row> = Vec::new();
    let mut dead: Option<Row> = None;
    // the rewritten rows of `out`
    let mut re: Vec<usize> = Vec::new();
    out.push(clone_row(&p));
    out.push(clone_row(&m));
    // the rows in reverse, to move them out in order
    let mut old: Vec<Row> = Vec::new();
    let mut rev: Vec<Row> = Vec::new();
    std::mem::swap(&mut old, &mut s.ri);
    while old.len() > 0
        decreases old.len(),
    {
        match old.pop() { Some(r) => rev.push(r), None => break }
    }
    let mut q: usize = 0;
    while rev.len() > 0
        invariant q + rev.len() <= usize::MAX,
        decreases rev.len(),
    {
        let r = match rev.pop() { Some(r) => r, None => break };
        if q != r1 && q != r2 {
            let a = coef(&r.ts, v);
            if a == 0 || a == i128::MIN || r.ts.len() < 2 {
                if fresh { put(&mut out, r); } else { put_in(&mut out, r, &re); }
            } else {
                if s.fuel > 0 { s.fuel = s.fuel - 1; }
                let side = if (a > 0) == (bp > 0) { &m } else { &p };
                let n = out.len();
                match row_comb(&r, 1, side, if a < 0 { -a } else { a }) { Some(x) => keep(&mut out, &mut dead, x), None => out.push(r) }
                if out.len() > n { re.push(n); }
            }
        }
        q += 1;
    }
    s.ri = out;
    if dead.is_some() { s.dead = dead; }
}

/// `put` against the rows `at` of `out` alone.
fn put_in(out: &mut Vec<Row>, r: Row, at: &Vec<usize>) {
    let mut z = 0;
    while z < at.len()
        invariant z <= at.len(),
        decreases at.len() - z,
    {
        let k = at[z];
        if k < out.len() && scale_of(&out[k].ts, &r.ts) == 1 {
            if r.c > out[k].c || (r.c == out[k].c && uses_goal(&r.li) && !uses_goal(&out[k].li)) { out.set(k, r); }
            return;
        }
        z += 1;
    }
    out.push(r);
}

/// Eliminates every `Pre` variable: by an equality where one names it, else by Fourier-Motzkin, cheapest first.
pub fn project(s: &mut Sys, cap: usize) {
    let vs = pre_vars(s);
    // the equalities first, those on frame equalities put off (`m`) until a pivot that is none
    let mut m: Vec<Ren> = Vec::new();
    let mut k = 0;
    while k < vs.len()
        invariant k <= vs.len(),
        decreases vs.len() - k,
    {
        if point_eq(s, vs[k]) { rename(s, &mut m); }
        if let Some(e) = take_eq(s, vs[k]) {
            match ren_of(&e) {
                Some(f) => if eq_ev(f.pre, vs[k]) { pivot_re(s, &e, vs[k]); m.push(f); },
                None => { rename(s, &mut m); pivot(s, &e, vs[k]); },
            }
        }
        k += 1;
    }
    rename(s, &mut m);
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
        match take_eq(s, v) { Some(e) => pivot(s, &e, v), None => elim(s, v, cap) }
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
    let mut old = Vec::with_capacity(s.ri.len());
    std::mem::swap(&mut old, &mut s.ri);
    while old.len() > 0
        decreases old.len(),
    {
        let r = match old.pop() { Some(r) => r, None => break };
        if !has_pre(&r.ts) { s.ri.push(r); }
    }
    let mut old = Vec::with_capacity(s.rc.len());
    std::mem::swap(&mut old, &mut s.rc);
    while old.len() > 0
        decreases old.len(),
    {
        let r = match old.pop() { Some(r) => r, None => break };
        if !has_pre(&r.ts) { s.rc.push(r); }
    }
}

fn dead_ev(x: EV, lo: i128) -> bool { match x { EV::Post(Var::S(o)) => o < lo, _ => false } }

fn add_dead(out: &mut Vec<EV>, ts: &Vec<(EV, i128)>, lo: i128) {
    let mut k = 0;
    while k < ts.len()
        invariant k <= ts.len(),
        decreases ts.len() - k,
    {
        if dead_ev(ts[k].0, lo) && !has_ev(out, ts[k].0) { out.push(ts[k].0); }
        k += 1;
    }
}

/// Eliminates the stack slots below `lo` (dead after the edge, `infer_norm::dead_lo`) from a projected system: what two
/// live variables have through a dead slot alone (`rbx = s`, `s <= L0` after a callee's `pop %rbx`) becomes theirs.
pub fn drop_dead(s: &mut Sys, lo: i128, cap: usize) {
    let mut vs: Vec<EV> = Vec::new();
    let mut k = 0;
    while k < s.ri.len()
        invariant k <= s.ri.len(),
        decreases s.ri.len() - k,
    { add_dead(&mut vs, &s.ri[k].ts, lo); k += 1; }
    let mut k = 0;
    while k < s.rc.len()
        invariant k <= s.rc.len(),
        decreases s.rc.len() - k,
    { add_dead(&mut vs, &s.rc[k].ts, lo); k += 1; }
    while vs.len() > 0
        decreases vs.len(),
    {
        if let Some(v) = vs.pop() { elim(s, v, cap); }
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

/// `walk`'s nodes at most.
const WALK: usize = 512;

/// A residue `walk` still has to bound: `res + need <= 0`, reached from node `up` by taking row `by` off.
struct Node { res: Vec<(EV, i128)>, need: i128, up: usize, by: usize }

/// The residue `res + need <= 0` from one-variable rows alone, each term by the row bounding it tightest: their indices.
fn by_wins(rows: &Vec<Row>, ones: &Vec<usize>, res: &Vec<(EV, i128)>, need: i128) -> Option<Vec<usize>> {
    let mut left = need;
    let mut out: Vec<usize> = Vec::new();
    let mut k = 0;
    while k < res.len()
        invariant k <= res.len(),
        decreases res.len() - k,
    {
        let mut b = rows.len();
        let mut z = 0;
        while z < ones.len()
            invariant z <= ones.len(), b <= rows.len(), k < res.len(),
            decreases ones.len() - z,
        {
            let q = ones[z];
            if q < rows.len() && rows[q].ts.len() == 1 && rows[q].ts[0].1 == res[k].1 && eq_ev(rows[q].ts[0].0, res[k].0)
                && (b >= rows.len() || rows[q].c > rows[b].c) { b = q; }
            z += 1;
        }
        if b >= rows.len() { return None; }
        match left.checked_sub(rows[b].c) { Some(l) => { left = l; }, None => return None }
        out.push(b);
        k += 1;
    }
    if left <= 0 { Some(out) } else { None }
}

/// `res + need <= 0` as a sum of rows of `rows`, each taken once with coefficient 1: breadth first over the residues left
/// (three terms at most, each set of terms once unless with a smaller need), the first term cancelled first and the
/// last terms by the windows. `chain` at any depth, without its repeats: a span's `p + i + 32 <= L` over
/// `i + 32 <= m`, `m <= n`, `p = q`, `q + n - L - z <= 0` and `z`'s window among 200 rows.
pub fn walk(rows: &Vec<Row>, g: &Vec<(EV, i128)>, gc: i128, fuel: &mut u64) -> Option<(Vec<(u64, i128)>, Vec<(u64, i128)>, i128)> {
    let mut ones: Vec<usize> = Vec::new();
    let mut k = 0;
    while k < rows.len()
        invariant k <= rows.len(),
        decreases rows.len() - k,
    {
        if rows[k].ts.len() == 1 && smc(rows[k].c) { ones.push(k); }
        k += 1;
    }
    let mut ns: Vec<Node> = Vec::new();
    ns.push(Node { res: clone_ts(g), need: gc, up: 0, by: rows.len() });
    let mut at = 0;
    while at < ns.len() && at < WALK
        invariant at <= ns.len(),
        decreases WALK - at,
    {
        if *fuel < rows.len() as u64 { *fuel = 0; return None; }
        *fuel = *fuel - rows.len() as u64;
        if let Some(ws) = by_wins(rows, &ones, &ns[at].res, ns[at].need) {
            let mut li: Vec<(u64, i128)> = Vec::new();
            let mut le: Vec<(u64, i128)> = Vec::new();
            let mut k = 0;
            while k < ws.len()
                invariant k <= ws.len(),
                decreases ws.len() - k,
            {
                if ws[k] >= rows.len() { return None; }
                match (ix_comb(&li, 1, &rows[ws[k]].li, 1), ix_comb(&le, 1, &rows[ws[k]].le, 1)) { (Some(a), Some(b)) => { li = a; le = b; }, _ => return None }
                k += 1;
            }
            let mut n = at;
            while n > 0
                invariant n < ns.len(),
                decreases n,
            {
                let q = ns[n].by;
                if q >= rows.len() || ns[n].up >= n { return None; }
                match (ix_comb(&li, 1, &rows[q].li, 1), ix_comb(&le, 1, &rows[q].le, 1)) { (Some(a), Some(b)) => { li = a; le = b; }, _ => return None }
                n = ns[n].up;
            }
            return Some((li, le, 1));
        }
        if ns[at].res.len() > 0 {
            let (v, a) = ns[at].res[0];
            let need = ns[at].need;
            let mut k = 0;
            while k < rows.len() && ns.len() < WALK
                invariant k <= rows.len(), at < ns.len(),
                decreases rows.len() - k,
            {
                if rows[k].ts.len() >= 2 && smc(rows[k].c) && smc(need) && coef(&rows[k].ts, v) == a {
                    if let Some(res) = ev_comb(&ns[at].res, 1, &rows[k].ts, -1) {
                        if res.len() <= 3 {
                            let nd = match need.checked_sub(rows[k].c) { Some(x) => x, None => { return None; } };
                            let mut seen = false;
                            let mut z = 0;
                            while z < ns.len()
                                invariant z <= ns.len(),
                                decreases ns.len() - z,
                            {
                                if ns[z].need <= nd && ns[z].res.len() == res.len() && scale_of(&ns[z].res, &res) == 1 { seen = true; }
                                z += 1;
                            }
                            if !seen { ns.push(Node { res, need: nd, up: at, by: k }); }
                        }
                    }
                }
                k += 1;
            }
        }
        at += 1;
    }
    None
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
    // the scan pays per row it reads: most facts of an entry are a row of the edge as they stand, found early
    let mut k = 0;
    while k < rows.len()
        invariant k <= rows.len(),
        decreases rows.len() - k,
    {
        if *fuel == 0 { return None; }
        *fuel = *fuel - 1;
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
    let cut = comp.len() >= cap;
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
        // NUMB4: a variable an equality (two opposite rows) names goes first, exactly and without growth
        let mut q = 0;
        let mut hit = vs.len();
        while q < vs.len() && hit == vs.len()
            invariant q <= vs.len(), best < vs.len(), hit == vs.len() || hit < q,
            decreases vs.len() - q,
        {
            s.dead = None;
            if epivot(&mut s, vs[q]) { hit = q; }
            q += 1;
        }
        if hit < vs.len() {
            vs.remove(hit);
        } else {
            let v = vs.remove(best);
            s.dead = None;
            fm(&mut s, v, cap);
        }
        found = goal_of(&s.dead);
    }
    *fuel = s.fuel;
    // rows were left out of the component: a chain through them
    if found.is_none() && cut && g.len() <= 3 { found = walk(rows, g, gc, fuel); }
    found
}

/// NUMB4: eliminates `v` by a pair of rows `L + c <= 0` and `-L - c <= 0` naming it (an equality, e.g. a window's
/// `G = L` or a fact held both ways): each other row naming `v` combines with the side whose coefficient on `v` has the
/// opposite sign, both multipliers positive (a Farkas combination). Exact, and the row count does not grow, unlike
/// Fourier-Motzkin's pairs. False (and `s` unchanged but its fuel) when no such pair names `v`, or when the pivot
/// would turn a contradiction without the goal into a constant (FM's pairs keep the goal's way to it).
fn epivot(s: &mut Sys, v: EV) -> bool {
    let n = s.ri.len();
    let mut pi = n;
    let mut ni = n;
    let mut k = 0;
    while k < n && pi == n
        invariant n == s.ri.len(), k <= n, pi == n || (pi < n && ni < n),
        decreases n - k,
    {
        let a = coef(&s.ri[k].ts, v);
        if a != 0 && a != i128::MIN && s.ri[k].c != i128::MIN {
            match ev_comb(&s.ri[k].ts, -1, &s.ri[k].ts, 0) {
                Some(nts) => {
                    let nc = -s.ri[k].c;
                    let mut j = k + 1;
                    while j < n && pi == n
                        invariant n == s.ri.len(), j <= n, k < n, pi == n || (pi < n && ni < n),
                        decreases n - j,
                    {
                        if s.ri[j].c == nc && scale_of(&s.ri[j].ts, &nts) == 1 { pi = k; ni = j; }
                        j += 1;
                    }
                },
                None => {},
            }
        }
        k += 1;
    }
    if pi >= n || ni >= n { return false; }
    let p = clone_row(&s.ri[pi]);
    let m = clone_row(&s.ri[ni]);
    let bp = coef(&p.ts, v);
    let bm = coef(&m.ts, v);
    if bp == 0 || bm == 0 || bp == i128::MIN || bm == i128::MIN || (bp > 0) == (bm > 0) { return false; }
    let mut out: Vec<Row> = Vec::new();
    let mut dead: Option<Row> = None;
    let mut q = 0;
    while q < n
        invariant n == s.ri.len(), q <= n, bp != 0, bm != 0, bp != i128::MIN, bm != i128::MIN,
        decreases n - q,
    {
        if q != pi && q != ni {
            let r = clone_row(&s.ri[q]);
            let a = coef(&r.ts, v);
            if a == 0 {
                out.push(r);
            } else if a != i128::MIN && s.fuel > 0 {
                s.fuel = s.fuel - 1;
                let (side, b) = if (a > 0) == (bp > 0) { (&m, bm) } else { (&p, bp) };
                let ab = if b < 0 { -b } else { b };
                let aa = if a < 0 { -a } else { a };
                match row_comb(&r, ab, side, aa) { Some(x) => keep(&mut out, &mut dead, x), None => {} }
            }
        }
        q += 1;
    }
    // a contradiction without the goal would be consumed here, while `goal_of` needs one that uses it: leave `v` to FM
    let free = match &dead { Some(d) => !uses_goal(&d.li), None => false };
    if free { return false; }
    s.ri = out;
    if dead.is_some() { s.dead = dead; }
    let mut cs: Vec<CRow> = Vec::new();
    let mut q = 0;
    while q < s.rc.len()
        invariant q <= s.rc.len(),
        decreases s.rc.len() - q,
    {
        if coef(&s.rc[q].ts, v) == 0 { cs.push(clone_crow(&s.rc[q])); }
        q += 1;
    }
    s.rc = cs;
    true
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

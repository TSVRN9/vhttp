//! CT-ASM GDOM (docs/design/ct-asm.md §16.2): what `check_cert` checks of the certificate's gdom part (`Cert::g`,
//! `Cert::g0`). An empty `g` is no gdom part (`gcert_ok` holds); otherwise every entry has one, the seed's facts
//! follow from its windows, and every successor of every entry is dead or covered by the entry its witness names:
//! that entry covers it in the window order (`le_cert`), each of its facts and congruences follows from the edge's
//! premises (`gdom_prem::gprem`, plus j2's), and each of their variables means there what it means in the successor
//! (`tgt_ok`, R-A1).
use crate::elf::Image;
use crate::gdom_check_x::{cwit_x, dead_x, farkas_x, j2_prem_x};
use crate::gdom_edge_x::{ne_lin_x, p_bound_x, p_link_x};
use crate::gdom_prem_x::{gprem_x, pcat_x};
use crate::infer_call::{seed_state_x, wf_x};
use crate::isa::Instr;
use crate::judge_x::insn_at_x;
use crate::post_x::{post_x, ranges_ok_x};
use crate::rel::{NumRel, Var};
use crate::rel_x::{compat_x, rel_le_cert_x, rel_post_x};
use crate::taint_ops::le_base_x;
use crate::gdom::*;
use crate::seed::Seed;
use crate::taint::*;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::gdom_prem::*;
#[cfg(verus_keep_ghost)]
use crate::judge::{env, insn_at, seed_state};
#[cfg(verus_keep_ghost)]
use crate::judge_mem::Env;
#[cfg(verus_keep_ghost)]
use crate::judge_post::post;
#[cfg(verus_keep_ghost)]
use crate::rel::{compat, rel_none, rel_post};
#[cfg(verus_keep_ghost)]
use crate::post_x::succ_v;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::le_cert;

verus! {

/// Every variable of `ts` means in `c` what it means in `b` (R-A1).
pub open spec fn tgt_ok(b: AbsSt, c: AbsSt, ts: Seq<(Var, int)>) -> bool {
    forall|q: int| 0 <= q < ts.len() ==> compat(b.gpr, b.stk, c.gpr, c.stk, (#[trigger] ts[q]).0)
}

/// Entry `k2`'s facts and congruences follow from `p` by `fw` and `cw`, over variables meaning the same in `b` and in
/// its state `c`.
pub open spec fn tgt_cov(p: Prem, b: AbsSt, c: AbsSt, gt: GRelS, fw: Seq<FWit>, cw: Seq<CWit>) -> bool {
    &&& fw.len() == gt.fs.len() && cw.len() == gt.cs.len()
    &&& forall|q: int| 0 <= q < gt.fs.len() ==> tgt_ok(b, c, (#[trigger] gt.fs[q]).ts) && farkas_ok(p, fw[q], lpost(gt.fs[q]))
    &&& forall|q: int| 0 <= q < gt.cs.len() ==> tgt_ok(b, c, (#[trigger] gt.cs[q]).ts) && cwit_ok(p, cw[q], cpost(gt.cs[q]))
}

/// Successor `j` (of `succ`, `post`'s successors of entry `k`'s instruction `i`, length `n`) meets its witness.
pub open spec fn gedge_ok(e: Env, at: Seq<(u64, AbsState)>, g: Seq<GEnt>, k: int, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, j: int) -> bool {
    let (pc, a, b) = (at[k].0, at[k].1@, succ[j].1);
    let p = gprem(e, i, pc, n, a, g[k].rel@, j, b);
    match g[k].wit@[j] {
        EdgeWit::Dead(w) => farkas_dead(p, w),
        EdgeWit::To { k: k2, j2, fw, cw } => {
            &&& (k2 as int) < at.len() && at[k2 as int].0 == succ[j].0
            &&& le_cert(b, rel_post(e, i, pc, n, a, j, b), at[k2 as int].1@)
            &&& tgt_cov(j2_prem(p, ne_lin(i, pc, n, a, j, b), j2), b, at[k2 as int].1@, g[k2 as int].rel@, fw@, cw@)
        },
    }
}

/// Entry `k`'s instruction has a witness for each successor, and each meets it.
pub open spec fn gok_at(e: Env, at: Seq<(u64, AbsState)>, g: Seq<GEnt>, k: int) -> bool {
    match insn_at(e.img, at[k].0) {
        None => false,
        Some((i, n)) => match post(e, i, at[k].0, n, at[k].1@) {
            None => false,
            Some(succ) => g[k].wit@.len() == succ.len()
                && forall|j: int| 0 <= j < succ.len() ==> #[trigger] gedge_ok(e, at, g, k, i, n, succ, j),
        },
    }
}

/// The seed's premises: its windows (`p_bound` of the seed state with itself, so `Pre` and `Post` both read it; L8)
/// and its scaled length links (`p_link`, C5).
pub open spec fn seed_prem(seed: Seed) -> Prem {
    pcat(p_bound(seed_state(seed), seed_state(seed)), p_link(seed_state(seed), seed.views@))
}

/// The entry `w` names covers the seed at `sym`, and its facts follow from the seed's windows.
pub open spec fn gseed_ok(sym: u64, seed: Seed, at: Seq<(u64, AbsState)>, g: Seq<GEnt>, w: Option<EdgeWit>) -> bool {
    match w {
        Some(EdgeWit::To { k, j2: None, fw, cw }) => {
            &&& (k as int) < at.len() && at[k as int].0 == sym
            &&& le_cert(seed_state(seed), rel_none(), at[k as int].1@)
            &&& tgt_cov(seed_prem(seed), seed_state(seed), at[k as int].1@, g[k as int].rel@, fw@, cw@)
        },
        _ => false,
    }
}

/// §16.2: no gdom part, or a gdom part every entry and the seed meet.
pub open spec fn gcert_ok(img: Image, sym: u64, seed: Seed, cert: Cert) -> bool {
    let (e, at, g) = (env(img, seed, cert.depth as nat), cert.at@, cert.g@);
    g.len() == 0 || {
        &&& g.len() == at.len() && gseed_ok(sym, seed, at, g, cert.g0)
        &&& forall|k: int| 0 <= k < at.len() ==> #[trigger] gok_at(e, at, g, k)
    }
}

// ---- exec ----

/// `succ`'s view as `post` gives it.
pub open spec fn sv(succ: Seq<(u64, AbsState)>) -> Seq<(u64, AbsSt)> { succ.map_values(|p: (u64, AbsState)| (p.0, p.1@)) }

/// `lpost`.
pub fn lpost_x(f: &GF) -> (r: LFX)
    ensures r@ == lpost(f@),
{
    let mut ts: Vec<(EV, i128)> = Vec::new();
    let mut x = 0;
    while x < f.ts.len()
        invariant x <= f.ts@.len(), ts@.len() == x, forall|q: int| 0 <= q < x ==> #[trigger] ts@[q] == (EV::Post(f.ts@[q].0), f.ts@[q].1),
        decreases f.ts.len() - x,
    {
        ts.push((EV::Post(f.ts[x].0), f.ts[x].1));
        x += 1;
    }
    let r = LFX { ts, c: f.c };
    assert(etsv(r.ts@) =~= post_ts(tsv(f.ts@)));
    r
}

/// `cpost`.
pub fn cpost_x(c: &GC) -> (r: LCX)
    ensures r@ == cpost(c@),
{
    let mut ts: Vec<(EV, i128)> = Vec::new();
    let mut x = 0;
    while x < c.ts.len()
        invariant x <= c.ts@.len(), ts@.len() == x, forall|q: int| 0 <= q < x ==> #[trigger] ts@[q] == (EV::Post(c.ts@[q].0), c.ts@[q].1),
        decreases c.ts.len() - x,
    {
        ts.push((EV::Post(c.ts[x].0), c.ts[x].1));
        x += 1;
    }
    let r = LCX { ts, t: c.t, r: c.r };
    assert(etsv(r.ts@) =~= post_ts(tsv(c.ts@)));
    r
}

/// `tgt_ok`.
pub fn tgt_ok_x(b: &AbsState, c: &AbsState, ts: &Vec<(Var, i128)>) -> (r: bool)
    requires b.gpr@.len() == 16, c.gpr@.len() == 16,
    ensures r == tgt_ok(b@, c@, tsv(ts@)),
{
    let mut x = 0;
    while x < ts.len()
        invariant b.gpr@.len() == 16, c.gpr@.len() == 16, x <= ts@.len(), forall|q: int| 0 <= q < x ==> compat(b@.gpr, b@.stk, c@.gpr, c@.stk, (#[trigger] tsv(ts@)[q]).0),
        decreases ts.len() - x,
    {
        if !compat_x(&b.gpr, &b.stk, &c.gpr, &c.stk, ts[x].0) {
            assert(!compat(b@.gpr, b@.stk, c@.gpr, c@.stk, tsv(ts@)[x as int].0));
            return false;
        }
        x += 1;
    }
    true
}

/// `tgt_cov`.
pub fn tgt_cov_x(q: &PremX, b: &AbsState, c: &AbsState, gt: &GRel, fw: &Vec<FWit>, cw: &Vec<CWit>) -> (r: bool)
    requires b.gpr@.len() == 16, c.gpr@.len() == 16,
    ensures r ==> tgt_cov(q@, b@, c@, gt@, fw@, cw@),
{
    if fw.len() != gt.fs.len() || cw.len() != gt.cs.len() { return false; }
    let mut x = 0;
    while x < gt.fs.len()
        invariant b.gpr@.len() == 16, c.gpr@.len() == 16, x <= gt.fs@.len(), fw@.len() == gt.fs@.len(),
            forall|q2: int| 0 <= q2 < x ==> tgt_ok(b@, c@, (#[trigger] gt@.fs[q2]).ts) && farkas_ok(q@, fw@[q2], lpost(gt@.fs[q2])),
        decreases gt.fs.len() - x,
    {
        assert(gt@.fs[x as int] == gt.fs@[x as int]@);
        if !tgt_ok_x(b, c, &gt.fs[x].ts) { return false; }
        let lf = lpost_x(&gt.fs[x]);
        if !farkas_x(q, &fw[x], &lf) { return false; }
        x += 1;
    }
    let mut x = 0;
    while x < gt.cs.len()
        invariant b.gpr@.len() == 16, c.gpr@.len() == 16, x <= gt.cs@.len(), cw@.len() == gt.cs@.len(),
            forall|q2: int| 0 <= q2 < x ==> tgt_ok(b@, c@, (#[trigger] gt@.cs[q2]).ts) && cwit_ok(q@, cw@[q2], cpost(gt@.cs[q2])),
        decreases gt.cs.len() - x,
    {
        assert(gt@.cs[x as int] == gt.cs@[x as int]@);
        if !tgt_ok_x(b, c, &gt.cs[x].ts) { return false; }
        let lc = cpost_x(&gt.cs[x]);
        if !cwit_x(q, &cw[x], &lc) { return false; }
        x += 1;
    }
    true
}

/// `gseed_ok`.
pub fn gseed_x(sym: u64, seed: &Seed, cert: &Cert) -> (r: bool)
    ensures r ==> gseed_ok(sym, *seed, cert.at@, cert.g@, cert.g0),
{
    if cert.g.len() != cert.at.len() { return false; }
    match &cert.g0 {
        Some(EdgeWit::To { k, j2: None, fw, cw }) => {
            let k = *k;
            if k >= cert.at.len() as u64 || cert.at[k as usize].0 != sym { return false; }
            let s0 = seed_state_x(seed);
            let c = &cert.at[k as usize].1;
            if s0.gpr.len() != 16 || c.gpr.len() != 16 { return false; }
            let none = NumRel { facts: Vec::new(), cong: Vec::new() };
            assert(none@ =~= rel_none());
            if !(le_base_x(&s0, c) && rel_le_cert_x(&s0, &none, c)) { return false; }
            let p = match p_bound_x(&s0, &s0) { Some(p) => p, None => { return false; } };
            let p = match p_link_x(&s0, &seed.views) { Some(l) => pcat_x(p, l), None => { return false; } };
            tgt_cov_x(&p, &s0, c, &cert.g[k as usize].rel, fw, cw)
        },
        _ => false,
    }
}

/// Successor `j` of entry `k` (instruction `i` of length `n` at `pc`, successors `succ`) meets its witness.
fn gedge_x(img: &Image, seed: &Seed, cert: &Cert, k: usize, i: Instr, pc: u64, n: u64, succ: &Vec<(u64, AbsState)>, j: usize) -> (r: bool)
    requires
        k < cert.at@.len(), cert.g@.len() == cert.at@.len(), j < succ@.len(), pc == cert.at@[k as int].0, pc + n <= u64::MAX,
        crate::taint_ops::wf(cert.at@[k as int].1@), crate::post_xm::ranges_ok(cert.at@[k as int].1@),
    ensures r ==> gedge_ok(env(*img, *seed, cert.depth as nat), cert.at@, cert.g@, k as int, i, n as nat, sv(succ@), j as int),
{
    let a = &cert.at[k].1;
    let b = &succ[j].1;
    if j >= cert.g[k].wit.len() { return false; }
    let p = match gprem_x(img, seed, cert.depth, i, pc, n, a, &cert.g[k].rel, j, b) { Some(p) => p, None => { return false; } };
    match &cert.g[k].wit[j] {
        EdgeWit::Dead(w) => dead_x(&p, w),
        EdgeWit::To { k: k2, j2, fw, cw } => {
            let k2 = *k2;
            if k2 >= cert.at.len() as u64 || cert.at[k2 as usize].0 != succ[j].0 { return false; }
            let c = &cert.at[k2 as usize].1;
            if b.gpr.len() != 16 || c.gpr.len() != 16 { return false; }
            let rp = rel_post_x(img, seed, cert.depth, i, pc, n, a, j, b);
            if !(le_base_x(b, c) && rel_le_cert_x(b, &rp, c)) { return false; }
            let d = match ne_lin_x(i, pc, n, a, j, b) { Some(d) => d, None => { return false; } };
            let q = match j2_prem_x(p, &d, j2) { Some(q) => q, None => { return false; } };
            tgt_cov_x(&q, b, c, &cert.g[k2 as usize].rel, fw, cw)
        },
    }
}

/// `gok_at` for entry `k`. An entry `wf_x` or `ranges_ok_x` refuses is rejected (as `ok_at_x`).
pub fn gok_at_x(img: &Image, seed: &Seed, cert: &Cert, k: usize) -> (r: bool)
    requires k < cert.at@.len(), cert.g@.len() == cert.at@.len(),
    ensures r ==> gok_at(env(*img, *seed, cert.depth as nat), cert.at@, cert.g@, k as int),
{
    let pc = cert.at[k].0;
    let a = &cert.at[k].1;
    if !wf_x(a) || !ranges_ok_x(a) { return false; }
    let (i, n) = match insn_at_x(img, pc) { Some(p) => p, None => { return false; } };
    if n as u64 > u64::MAX - pc { return false; }
    let r = post_x(img, seed, cert.depth, i, pc, n as u64, a);
    let succ = match &r { Some(v) => v, None => { return false; } };
    if cert.g[k].wit.len() != succ.len() { return false; }
    let mut j = 0;
    while j < succ.len()
        invariant j <= succ@.len(), k < cert.at@.len(), cert.g@.len() == cert.at@.len(), pc == cert.at@[k as int].0,
            pc + n <= u64::MAX, crate::taint_ops::wf(a@), crate::post_xm::ranges_ok(a@), a == &cert.at@[k as int].1,
            forall|q: int| 0 <= q < j ==> #[trigger] gedge_ok(env(*img, *seed, cert.depth as nat), cert.at@, cert.g@, k as int, i, n as nat, sv(succ@), q),
        decreases succ.len() - j,
    {
        if !gedge_x(img, seed, cert, k, i, pc, n as u64, succ, j) { return false; }
        j += 1;
    }
    assert(succ_v(r)->Some_0 == sv(succ@));
    true
}

/// `gcert_ok`.
pub fn gcert_x(img: &Image, sym: u64, seed: &Seed, cert: &Cert) -> (r: bool)
    ensures r ==> gcert_ok(*img, sym, *seed, *cert),
{
    hide(gok_at);
    if cert.g.len() == 0 { return true; }
    if cert.g.len() != cert.at.len() || !gseed_x(sym, seed, cert) { return false; }
    let mut k = 0;
    while k < cert.at.len()
        invariant k <= cert.at@.len(), cert.g@.len() == cert.at@.len(), forall|j: int| 0 <= j < k ==> #[trigger] gok_at(env(*img, *seed, cert.depth as nat), cert.at@, cert.g@, j),
        decreases cert.at.len() - k,
    {
        if !gok_at_x(img, seed, cert, k) { return false; }
        k += 1;
    }
    true
}

} // verus!

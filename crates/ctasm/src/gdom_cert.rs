//! CT-ASM GDOM (docs/design/ct-asm.md §16.2): what `check_cert` checks of the certificate's gdom part (`Cert::g`,
//! `Cert::g0`). An empty `g` is no gdom part (`gcert_ok` holds); otherwise every entry has one, the seed's facts
//! follow from its windows, and every successor of every entry is dead or covered by the entry its witness names:
//! that entry covers it in the window order (`le_cert`), each of its facts and congruences follows from the edge's
//! premises (`gdom_prem::gprem`, plus j2's), and each of their variables means there what it means in the successor
//! (`tgt_ok`, R-A1).
use crate::elf::Image;
use crate::gdom_check_x::{cwit_x, dead_x, farkas_x, j2_prem_x, jprem_x};
use crate::post_xm::set_gpr_x;
use crate::taint_ops::{clone_state, gi};
use crate::gdom_edge_x::{ne_lin_x, p_bound_x, p_link_x};
use crate::gdom_prem_x::{gprem_x, pcat_x};
use crate::infer_call::{seed_state_x, wf_x};
use crate::isa::Instr;
use crate::judge_x::insn_at_x;
use crate::post_x::{post_x, ranges_ok_x};
use crate::rel::{Fact, NumRel, Var};
use crate::rel_x::{compat_x, var_av_x};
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
use crate::judge_mem::{set_gpr, Env};
#[cfg(verus_keep_ghost)]
use crate::isa::gpr_index;
#[cfg(verus_keep_ghost)]
use crate::judge_post::post;
#[cfg(verus_keep_ghost)]
use crate::rel::{compat, var_av, NumRelS};
#[cfg(verus_keep_ghost)]
use crate::post_x::succ_v;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::le_base;

verus! {

/// Every variable of `ts` means in `c` what it means in `b` (R-A1).
pub open spec fn tgt_ok(b: AbsSt, c: AbsSt, ts: Seq<(Var, int)>) -> bool {
    forall|q: int| 0 <= q < ts.len() ==> compat(b.gpr, b.stk, c.gpr, c.stk, (#[trigger] ts[q]).0)
}

/// `x` and `y` read one value mod 2^64: two numbers, or two offsets into one region, whatever their windows (CONG-MOD).
pub open spec fn same_mod(x: AbsVal, y: AbsVal) -> bool {
    match (x.kind, y.kind) { (Kind::Num, Kind::Num) => true, (Kind::Ptr(r), Kind::Ptr(q)) => r == q, _ => false }
}

/// Every variable of a congruence means in `c` what it means in `b`, mod 2^64: a window that changes a number's
/// representative (`dec` past 0) moves it by a multiple of 2^64, which no congruence (`t <= 64`) sees.
pub open spec fn ctgt_ok(b: AbsSt, c: AbsSt, ts: Seq<(Var, int)>) -> bool {
    forall|q: int| 0 <= q < ts.len() ==> cmp_mod(b, c, (#[trigger] ts[q]).0)
}

pub open spec fn cmp_mod(b: AbsSt, c: AbsSt, v: Var) -> bool {
    compat(b.gpr, b.stk, c.gpr, c.stk, v) || same_mod(var_av(b.gpr, b.stk, v), var_av(c.gpr, c.stk, v))
}

/// Entry `k2`'s facts and congruences follow from `p` by `fw` and `cw`, over variables meaning the same in `b` and in
/// its state `c`.
pub open spec fn tgt_cov(p: Prem, b: AbsSt, c: AbsSt, gt: GRelS, fw: Seq<FWit>, cw: Seq<CWit>) -> bool {
    &&& fw.len() == gt.fs.len() && cw.len() == gt.cs.len()
    &&& forall|q: int| 0 <= q < gt.fs.len() ==> tgt_ok(b, c, (#[trigger] gt.fs[q]).ts) && farkas_ok(p, fw[q], lpost(gt.fs[q]))
    &&& forall|q: int| 0 <= q < gt.cs.len() ==> ctgt_ok(b, c, (#[trigger] gt.cs[q]).ts) && cwit_ok(p, cw[q], cpost(gt.cs[q]))
}

/// J's window use (COORD-CT57): `w` bounds the successor `b`'s number `r` by premises `q` to a window in `[0, 2^64)`.
/// `r`'s window may be signed if it is narrower than 2^64: its representative is then the one the premises read, and a
/// representative `>= 0` is the value itself (NUMB2); a new window that starts no lower keeps the representative
/// (NUMB5: a counter run down from 0, `[-512, 0]`). An upper end at or above the window's own needs no witness.
#[verifier::opaque]
pub open spec fn nar_ok(q: Prem, b: AbsSt, w: Narrow) -> bool {
    let v = b.gpr[gpr_index(w.r) as int];
    let x = EV::Post(Var::G(w.r));
    &&& (v.kind is Num && (0 <= v.range.lo || v.range.hi < v.range.lo + 0x1_0000_0000_0000_0000int) && (0 <= w.lo || v.range.lo <= w.lo))
        || (nar_reg(v.kind) && v.range.lo <= w.lo)
    &&& v.range.hi <= w.hi || farkas_ok(q, w.fh, LF { ts: seq![(x, 1int)], c: -(w.hi as int) })
    &&& farkas_ok(q, w.fl, LF { ts: seq![(x, -1int)], c: w.lo as int })
}

/// A pointer kind `nar_ok` narrows: into one view or the image, whose value is its least offset in the window (§16
/// PTR-NARROW).
/// Its new window starts no lower (NUMB4), so the representative stays the same offset (`lemma_nar1_ok`).
pub open spec fn nar_reg(k: Kind) -> bool {
    match k { Kind::Ptr(r) => r is Image || r is View, _ => false }
}

/// `b`'s value of `w.r` with the window `[w.lo, w.hi]`.
pub open spec fn nar1(b: AbsSt, w: Narrow) -> AbsVal {
    let v = b.gpr[gpr_index(w.r) as int];
    AbsVal { range: Range { lo: w.lo, hi: w.hi, lt: v.range.lt }, ..v }
}

/// `b` with each window `ws` names narrowed (`nar_ok` makes it describe what `b` does).
pub open spec fn wnar(b: AbsSt, ws: Seq<Narrow>) -> AbsSt
    decreases ws.len(),
{
    if ws.len() == 0 { b } else { set_gpr(wnar(b, ws.drop_last()), ws.last().r, nar1(b, ws.last())) }
}

/// Successor `j` (of `succ`, `post`'s successors of entry `k`'s instruction `i`, length `n`) meets its witness.
pub open spec fn gedge_ok(e: Env, at: Seq<(u64, AbsState)>, g: Seq<GEnt>, k: int, i: Instr, n: nat, succ: Seq<(u64, AbsSt)>, j: int) -> bool {
    let (pc, a, b) = (at[k].0, at[k].1@, succ[j].1);
    let p = gprem(e, i, pc, n, a, g[k].rel@, j, b);
    match g[k].wit@[j] {
        EdgeWit::Dead { w, js, j2 } => farkas_dead(j2_prem(jprem(p, js@), ne_lin(i, pc, n, a, j, b), j2), w),
        EdgeWit::To { k: k2, j2, js, ws, fw, cw } => {
            let q = j2_prem(jprem(p, js@), ne_lin(i, pc, n, a, j, b), j2);
            &&& (k2 as int) < at.len() && at[k2 as int].0 == succ[j].0
            &&& forall|x: int| 0 <= x < ws@.len() ==> nar_ok(q, b, #[trigger] ws@[x])
            &&& le_base(wnar(b, ws@), at[k2 as int].1@)
            &&& tgt_cov(q, wnar(b, ws@), at[k2 as int].1@, g[k2 as int].rel@, fw@, cw@)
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
    pcat(p_bound(seed_state(seed), seed_state(seed)), p_link(seed_state(seed), seed.views@, seed.stack_args as nat))
}

/// The entry `w` names covers the seed at `sym`, and its facts follow from the seed's windows.
pub open spec fn gseed_ok(sym: u64, seed: Seed, at: Seq<(u64, AbsState)>, g: Seq<GEnt>, w: Option<EdgeWit>) -> bool {
    match w {
        Some(EdgeWit::To { k, j2: None, fw, cw, .. }) => {
            &&& (k as int) < at.len() && at[k as int].0 == sym
            &&& le_base(seed_state(seed), at[k as int].1@)
            &&& tgt_cov(seed_prem(seed), seed_state(seed), at[k as int].1@, g[k as int].rel@, fw@, cw@)
        },
        _ => false,
    }
}

/// A NUM fact as a general one (`lin` is `glin` of its three terms).
pub open spec fn fact_lf(g: Fact) -> LF<Var> {
    LF { ts: seq![(g.t0.v, g.t0.a as int), (g.t1.v, g.t1.a as int), (g.t2.v, g.t2.a as int)], c: g.c as int }
}

/// §16.7 cutover: an entry's NUM facts (what `judge_mem::span_rel` and `judge_sse::rep_rel` read) are facts of its
/// `GRel`, and it has no NUM congruence; so `grel_ok` gives `rel_ok`.
pub open spec fn rel_in(r: NumRelS, ga: GRelS) -> bool {
    r.cong.len() == 0 && forall|j: int| 0 <= j < r.facts.len() ==> ga.fs.contains(fact_lf(#[trigger] r.facts[j]))
}

/// §16.2: no gdom part, or a gdom part every entry and the seed meet. With one, the gdom part carries the induction
/// (§16.7): each successor is dead or below an entry in the window order (`le_base`) with that entry's facts, and the
/// NUM facts are the `GRel`'s (`rel_in`); `judge::cert_ok` drops the NUM path's `ok_at` then.
pub open spec fn gcert_ok(img: Image, sym: u64, seed: Seed, cert: Cert) -> bool {
    let (e, at, g) = (env(img, seed, cert.depth as nat), cert.at@, cert.g@);
    g.len() == 0 || {
        &&& g.len() == at.len() && gseed_ok(sym, seed, at, g, cert.g0)
        &&& forall|k: int| 0 <= k < at.len() ==> #[trigger] gent(e, at, g, k)
    }
}

/// Entry `k` meets its gdom part, and its NUM facts are `GRel` facts.
pub open spec fn gent(e: Env, at: Seq<(u64, AbsState)>, g: Seq<GEnt>, k: int) -> bool {
    gok_at(e, at, g, k) && rel_in(at[k].1@.rel, g[k].rel@)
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

/// `ctgt_ok`.
pub fn ctgt_ok_x(b: &AbsState, c: &AbsState, ts: &Vec<(Var, i128)>) -> (r: bool)
    requires b.gpr@.len() == 16, c.gpr@.len() == 16,
    ensures r == ctgt_ok(b@, c@, tsv(ts@)),
{
    let mut x = 0;
    while x < ts.len()
        invariant b.gpr@.len() == 16, c.gpr@.len() == 16, x <= ts@.len(), forall|q: int| 0 <= q < x ==> cmp_mod(b@, c@, (#[trigger] tsv(ts@)[q]).0),
        decreases ts.len() - x,
    {
        let v = ts[x].0;
        if !compat_x(&b.gpr, &b.stk, &c.gpr, &c.stk, v) {
            let ok = match (var_av_x(&b.gpr, &b.stk, v).kind, var_av_x(&c.gpr, &c.stk, v).kind) {
                (Kind::Num, Kind::Num) => true,
                (Kind::Ptr(r), Kind::Ptr(q)) => crate::taint_ops::eq_region(r, q),
                _ => false,
            };
            if !ok {
                assert(!cmp_mod(b@, c@, tsv(ts@)[x as int].0));
                return false;
            }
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
            forall|q2: int| 0 <= q2 < x ==> ctgt_ok(b@, c@, (#[trigger] gt@.cs[q2]).ts) && cwit_ok(q@, cw@[q2], cpost(gt@.cs[q2])),
        decreases gt.cs.len() - x,
    {
        assert(gt@.cs[x as int] == gt.cs@[x as int]@);
        if !ctgt_ok_x(b, c, &gt.cs[x].ts) { return false; }
        let lc = cpost_x(&gt.cs[x]);
        if !cwit_x(q, &cw[x], &lc) { return false; }
        x += 1;
    }
    true
}

/// `seed_prem`, built here for both the checker (`gseed_x`) and infer (`infer_g`'s seeding and seed witness), so
/// infer cannot witness the seed against a premise other than the one checked (docs/rca/2026-12-18-ctasm-seed-prem.md).
pub fn seed_prem_x(seed: &Seed) -> (r: Option<PremX>)
    ensures r matches Some(p) ==> p@ == seed_prem(*seed),
{
    let s0 = seed_state_x(seed);
    let p = match p_bound_x(&s0, &s0) { Some(p) => p, None => { return None; } };
    match p_link_x(&s0, &seed.views, seed.stack_args) { Some(l) => Some(pcat_x(p, l)), None => None }
}

/// `gseed_ok`.
pub fn gseed_x(sym: u64, seed: &Seed, cert: &Cert) -> (r: bool)
    ensures r ==> gseed_ok(sym, *seed, cert.at@, cert.g@, cert.g0),
{
    if cert.g.len() != cert.at.len() { return false; }
    match &cert.g0 {
        Some(EdgeWit::To { k, j2: None, fw, cw, .. }) => {
            let k = *k;
            if k >= cert.at.len() as u64 || cert.at[k as usize].0 != sym { return false; }
            let s0 = seed_state_x(seed);
            let c = &cert.at[k as usize].1;
            if s0.gpr.len() != 16 || c.gpr.len() != 16 { return false; }
            if !le_base_x(&s0, c) { return false; }
            let p = match seed_prem_x(seed) { Some(p) => p, None => { return false; } };
            tgt_cov_x(&p, &s0, c, &cert.g[k as usize].rel, fw, cw)
        },
        _ => false,
    }
}

/// `nar_ok` of each of `ws`.
pub fn nars_x(q: &PremX, b: &AbsState, ws: &Vec<Narrow>) -> (r: bool)
    requires b.gpr@.len() == 16,
    ensures r ==> forall|x: int| 0 <= x < ws@.len() ==> nar_ok(q@, b@, #[trigger] ws@[x]),
{
    let mut k: usize = 0;
    while k < ws.len()
        invariant b.gpr@.len() == 16, k <= ws@.len(), forall|x: int| 0 <= x < k ==> nar_ok(q@, b@, #[trigger] ws@[x]),
        decreases ws.len() - k,
    {
        let w = &ws[k];
        let v = b.gpr[gi(w.r) as usize];
        let num = matches!(v.kind, Kind::Num) && (v.range.lo >= 0 || v.range.hi < v.range.lo + 0x1_0000_0000_0000_0000i128) && (w.lo >= 0 || v.range.lo <= w.lo);
        let ptr = matches!(v.kind, Kind::Ptr(Region::Image) | Kind::Ptr(Region::View(_))) && v.range.lo <= w.lo;
        if !(num || ptr) || w.hi == i128::MIN { return false; }
        let x = EV::Post(Var::G(w.r));
        let mut th: Vec<(EV, i128)> = Vec::new();
        th.push((x, 1i128));
        let mut tl: Vec<(EV, i128)> = Vec::new();
        tl.push((x, -1i128));
        let gh = LFX { ts: th, c: -w.hi };
        let gl = LFX { ts: tl, c: w.lo };
        proof {
            assert(gh@.ts =~= seq![(x, 1int)]);
            assert(gl@.ts =~= seq![(x, -1int)]);
        }
        if !((v.range.hi <= w.hi || farkas_x(q, &w.fh, &gh)) && farkas_x(q, &w.fl, &gl)) { return false; }
        proof { reveal(nar_ok); }
        k += 1;
    }
    true
}

/// `wnar`.
pub fn wnar_x(b: &AbsState, ws: &Vec<Narrow>) -> (r: AbsState)
    requires crate::taint_ops::wf(b@),
    ensures r@ == wnar(b@, ws@),
{
    let mut c = clone_state(b);
    let mut k: usize = 0;
    while k < ws.len()
        invariant k <= ws@.len(), crate::taint_ops::wf(c@), crate::taint_ops::wf(b@), c@ == wnar(b@, ws@.subrange(0, k as int)),
        decreases ws.len() - k,
    {
        let w = &ws[k];
        let v = b.gpr[gi(w.r) as usize];
        let nv = AbsVal { sec: v.sec, kind: v.kind, range: Range { lo: w.lo, hi: w.hi, lt: v.range.lt } };
        proof {
            let s1 = ws@.subrange(0, k + 1);
            assert(s1.drop_last() =~= ws@.subrange(0, k as int));
            assert(s1.last() == ws@[k as int]);
        }
        set_gpr_x(&mut c, w.r, nv);
        k += 1;
    }
    proof { assert(ws@.subrange(0, ws@.len() as int) =~= ws@); }
    c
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
        EdgeWit::Dead { w, js, j2 } => {
            let p = match jprem_x(p, js) { Some(q) => q, None => { return false; } };
            if j2.is_none() { return dead_x(&p, w); }
            let d = match ne_lin_x(i, pc, n, a, j, b) { Some(d) => d, None => { return false; } };
            match j2_prem_x(p, &d, j2) { Some(q) => dead_x(&q, w), None => false }
        },
        EdgeWit::To { k: k2, j2, js, ws, fw, cw } => {
            let k2 = *k2;
            if k2 >= cert.at.len() as u64 || cert.at[k2 as usize].0 != succ[j].0 { return false; }
            let c = &cert.at[k2 as usize].1;
            if b.gpr.len() != 16 || c.gpr.len() != 16 { return false; }
            let d = match ne_lin_x(i, pc, n, a, j, b) { Some(d) => d, None => { return false; } };
            let p = match jprem_x(p, js) { Some(q) => q, None => { return false; } };
            let q = match j2_prem_x(p, &d, j2) { Some(q) => q, None => { return false; } };
            if !wf_x(b) || !nars_x(&q, b, ws) { return false; }
            let b1 = wnar_x(b, ws);
            if !le_base_x(&b1, c) { return false; }
            tgt_cov_x(&q, &b1, c, &cert.g[k2 as usize].rel, fw, cw)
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

/// `fact_lf(f)` is `g`.
fn is_lf_x(f: Fact, g: &GF) -> (r: bool)
    ensures r ==> g@ == fact_lf(f),
{
    if g.ts.len() != 3 || g.c != f.c { return false; }
    let ts = [f.t0, f.t1, f.t2];
    let mut x = 0;
    while x < 3
        invariant x <= 3, g.ts@.len() == 3, ts@ == seq![f.t0, f.t1, f.t2],
            forall|q: int| 0 <= q < x ==> #[trigger] tsv(g.ts@)[q] == fact_lf(f).ts[q],
        decreases 3 - x,
    {
        let t = ts[x];
        if !(crate::rel_x::eq_var(g.ts[x].0, t.v) && g.ts[x].1 == t.a as i128) { return false; }
        x += 1;
    }
    assert(tsv(g.ts@) =~= fact_lf(f).ts);
    true
}

/// `rel_in`.
fn rel_in_x(r: &NumRel, ga: &GRel) -> (res: bool)
    ensures res ==> rel_in(r@, ga@),
{
    if r.cong.len() != 0 { return false; }
    let mut j = 0;
    while j < r.facts.len()
        invariant j <= r.facts@.len(), forall|q: int| 0 <= q < j ==> ga@.fs.contains(fact_lf(#[trigger] r@.facts[q])),
        decreases r.facts.len() - j,
    {
        let f = r.facts[j];
        let mut x = 0;
        while x < ga.fs.len() && !is_lf_x(f, &ga.fs[x])
            invariant x <= ga.fs@.len(),
            decreases ga.fs.len() - x,
        { x += 1; }
        if x == ga.fs.len() { return false; }
        assert(ga@.fs[x as int] == fact_lf(f));
        j += 1;
    }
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
        invariant k <= cert.at@.len(), cert.g@.len() == cert.at@.len(),
            forall|j: int| 0 <= j < k ==> #[trigger] gent(env(*img, *seed, cert.depth as nat), cert.at@, cert.g@, j),
        decreases cert.at.len() - k,
    {
        if !gok_at_x(img, seed, cert, k) { return false; }
        if !rel_in_x(&cert.at[k].1.rel, &cert.g[k].rel) { return false; }
        assert(cert.at@[k as int].1@.rel == cert.at[k as int].1.rel@);
        assert(gent(env(*img, *seed, cert.depth as nat), cert.at@, cert.g@, k as int));
        k += 1;
    }
    true
}

} // verus!

//! CT-ASM GDOM (docs/design/ct-asm.md §16.2): what `check_cert` checks of the certificate's gdom part (`Cert::g`,
//! `Cert::g0`). An empty `g` is no gdom part (`gcert_ok` holds); otherwise every entry has one, the seed's facts
//! follow from its windows, and every successor of every entry is dead or covered by the entry its witness names:
//! that entry covers it in the window order (`le_cert`), each of its facts and congruences follows from the edge's
//! premises (`gdom_prem::gprem`, plus j2's), and each of their variables means there what it means in the successor
//! (`tgt_ok`, R-A1).
use crate::elf::Image;
use crate::gdom::*;
use crate::seed::Seed;
use crate::taint::*;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::gdom_prem::*;
#[cfg(verus_keep_ghost)]
use crate::isa::Instr;
#[cfg(verus_keep_ghost)]
use crate::judge::{env, insn_at, seed_state};
#[cfg(verus_keep_ghost)]
use crate::judge_mem::Env;
#[cfg(verus_keep_ghost)]
use crate::judge_post::post;
#[cfg(verus_keep_ghost)]
use crate::rel::{compat, rel_none, rel_post, Var};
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

/// The seed's premises: its windows, over `Post`.
pub open spec fn seed_prem(seed: Seed) -> Prem {
    let s0 = seed_state(seed);
    Prem { pi: bnds(s0, gvars(s0), tpost()), pe: seq![], pc: seq![] }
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

/// `gseed_ok`.
// SC-STUB: sc-ct-asm
pub fn gseed_x(sym: u64, seed: &Seed, cert: &Cert) -> (r: bool)
    ensures r ==> gseed_ok(sym, *seed, cert.at@, cert.g@, cert.g0),
{
    false
}

/// `gok_at` for entry `k`.
// SC-STUB: sc-ct-asm
pub fn gok_at_x(img: &Image, seed: &Seed, cert: &Cert, k: usize) -> (r: bool)
    requires k < cert.at@.len(),
    ensures r ==> gok_at(env(*img, *seed, cert.depth as nat), cert.at@, cert.g@, k as int),
{
    false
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
        invariant k <= cert.at@.len(), forall|j: int| 0 <= j < k ==> #[trigger] gok_at(env(*img, *seed, cert.depth as nat), cert.at@, cert.g@, j),
        decreases cert.at.len() - k,
    {
        if !gok_at_x(img, seed, cert, k) { return false; }
        k += 1;
    }
    true
}

} // verus!

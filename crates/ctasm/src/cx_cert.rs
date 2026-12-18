//! CT-ASM CTX (docs/design/ct-asm.md §17): call-string contexts in the certificate. Each entry names its context, a
//! node of a call-string tree (`CxNode`: the parent context and the return address the call pushed), and each edge
//! moves the context as its instruction does: a call pushes the call site's return address, a `ret` pops it (and
//! returns to it), anything else keeps it (Sharir-Pnueli's interprocedurally valid paths). The contexts carry no
//! soundness weight: `cx_cert_ok` is one more conjunct of `judge::cert_ok`, which `theorem_cert_ct` does not read. They
//! key the entries, so inference never joins states of two call strings and the checker finds an edge's target entry
//! by its key.
use crate::elf::Image;
use crate::seed::Seed;
use crate::taint::*;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::gdom::EdgeWit;
#[cfg(verus_keep_ghost)]
use crate::isa::Instr;
#[cfg(verus_keep_ghost)]
use crate::judge::{env, insn_at, seed_state};
#[cfg(verus_keep_ghost)]
use crate::judge_mem::Env;
#[cfg(verus_keep_ghost)]
use crate::judge_post::post;
#[cfg(verus_keep_ghost)]
use crate::rel::{rel_none, rel_post, NumRelS};
#[cfg(verus_keep_ghost)]
use crate::taint_ops::le_cert;

verus! {

/// A context: the call string of its parent plus the return address `ret` (an image offset) of one more pending call.
/// Node 0 is the root's empty call string.
pub struct CxNode { pub parent: u32, pub ret: u64 }

/// How an edge moves the call string.
pub enum CxEdge { Same, Push(u64), Pop }

/// The edge kind of `i` at `pc` (length `n`): a call (direct, indirect or to a declassify shim) pushes `next`, a
/// `ret` pops; a `jmp` (a tail call included) keeps the context, as a terminal call has no successor.
pub open spec fn cx_edge(i: Instr, pc: u64, n: nat) -> CxEdge {
    match i {
        Instr::Call { .. } => CxEdge::Push((pc + n) as u64),
        Instr::Ret => CxEdge::Pop,
        _ => CxEdge::Same,
    }
}

/// The contexts form a tree rooted at node 0, every parent listed before its children.
pub open spec fn cx_wf(cxs: Seq<CxNode>) -> bool {
    &&& 1 <= cxs.len() <= u32::MAX as int
    &&& cxs[0].parent == 0
    &&& forall|c: int| 1 <= c < cxs.len() ==> (#[trigger] cxs[c]).parent < c
}

/// Context `c2` at `pc2` follows context `c` over an edge `ed`. A `ret` in context `c` must go to `c`'s return address.
pub open spec fn cx_step(cxs: Seq<CxNode>, c: u32, ed: CxEdge, pc2: u64, c2: u32) -> bool {
    match ed {
        CxEdge::Same => c2 == c,
        CxEdge::Push(r) => c2 != 0 && (c2 as int) < cxs.len() && cxs[c2 as int].parent == c && cxs[c2 as int].ret == r,
        CxEdge::Pop => c != 0 && (c as int) < cxs.len() && cxs[c as int].ret == pc2 && c2 == cxs[c as int].parent,
    }
}

/// Some entry at `pc2` in the context the edge leads to is above `s` with the facts `r` (`judge::covered` with the key).
pub open spec fn cx_cov(at: Seq<(u64, AbsState)>, cx: Seq<u32>, cxs: Seq<CxNode>, c: u32, ed: CxEdge, pc2: u64, s: AbsSt,
    r: NumRelS) -> bool
{
    exists|k: int| 0 <= k < at.len() && #[trigger] at[k].0 == pc2 && cx_step(cxs, c, ed, pc2, cx[k]) && le_cert(s, r, at[k].1@)
}

/// Entry `k`'s successors are covered in the contexts their edges lead to, and its gdom witnesses (§16.2) name entries
/// in those contexts. `judge::ok_at` rejects the entry when its instruction or `post` fails.
pub open spec fn cx_ok_at(e: Env, at: Seq<(u64, AbsState)>, g: Seq<crate::gdom::GEnt>, cx: Seq<u32>, cxs: Seq<CxNode>,
    k: int) -> bool
{
    match insn_at(e.img, at[k].0) {
        None => true,
        Some((i, n)) => match post(e, i, at[k].0, n, at[k].1@) {
            None => true,
            Some(succ) => {
                &&& forall|j: int| 0 <= j < succ.len() ==> cx_cov(at, cx, cxs, cx[k], cx_edge(i, at[k].0, n),
                    #[trigger] succ[j].0, succ[j].1, rel_post(e, i, at[k].0, n, at[k].1@, j, succ[j].1))
                &&& k < g.len() ==> forall|j: int| 0 <= j < succ.len() && j < g[k].wit@.len() ==>
                    match #[trigger] g[k].wit@[j] {
                        EdgeWit::To { k: k2, .. } => (k2 as int) < cx.len()
                            && cx_step(cxs, cx[k], cx_edge(i, at[k].0, n), succ[j].0, cx[k2 as int]),
                        EdgeWit::Dead(_) => true,
                    }
            },
        },
    }
}

/// §17: none when `cxs` is empty (a certificate without contexts, until inference emits them); else every entry has a
/// context, the seed is covered at the root's empty call string, and every edge follows the call string.
pub open spec fn cx_cert_ok(img: Image, sym: u64, seed: Seed, cert: Cert) -> bool {
    let e = env(img, seed, cert.depth as nat);
    let (at, cx, cxs) = (cert.at@, cert.cx@, cert.cxs@);
    cxs.len() == 0 || {
        &&& cx_wf(cxs) && cx.len() == at.len()
        &&& forall|k: int| 0 <= k < cx.len() ==> (#[trigger] cx[k] as int) < cxs.len()
        &&& cx_cov(at, cx, cxs, 0, CxEdge::Same, sym, seed_state(seed), rel_none())
        &&& forall|k: int| 0 <= k < at.len() ==> #[trigger] cx_ok_at(e, at, cert.g@, cx, cxs, k)
    }
}

/// The exec check of `cx_cert_ok` (fill CTX-C, §17.7).
// SC-STUB: sc-ct-asm
pub fn cx_cert_x(img: &Image, sym: u64, seed: &Seed, cert: &Cert) -> (r: bool)
    ensures r ==> cx_cert_ok(*img, sym, *seed, *cert),
{
    cert.cxs.len() == 0
}

} // verus!

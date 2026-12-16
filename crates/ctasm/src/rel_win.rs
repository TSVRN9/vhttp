//! CT-ASM NUM-A (ruling COORD-CT34 (a)): a successor's register windows as unary facts. Each register whose value is a
//! number or a pointer into a fixed-base region (`rel_alu::plain`) with a window under 2^64 wide (`rel_alu::narrow`)
//! gets `G(r) - hi <= 0` and `lo - G(r) <= 0`: its representative lies in its window (`sound_rel_alu::lemma_rep_in`).
//! A number's full unsigned window `[0, 2^64 - 1]` says nothing and gives none. They join `rel::rel_post`'s facts in
//! `rel_succ`, the facts `judge::ok_at` checks a successor with, so one combination (§15.3) can relate a register to
//! another's window bound. Soundness: `sound_rel_win`.
use crate::isa::Gpr;
use crate::rel::*;
use crate::rel_alu::{narrow_x, plain_x};
#[cfg(verus_keep_ghost)]
use crate::isa::Instr;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::Env;
#[cfg(verus_keep_ghost)]
use crate::rel_alu::{narrow, plain};
#[cfg(verus_keep_ghost)]
use crate::seed_wit::gpr_of;
use crate::taint::*;
use vstd::prelude::*;

verus! {

/// `v`'s window gives facts.
pub open spec fn wuse(v: AbsVal) -> bool {
    plain(v) && narrow(v) && !(v.kind is Num && v.range.lo == 0 && v.range.hi == 0xffff_ffff_ffff_ffff)
}

/// An unused term.
pub open spec fn tz() -> Term { Term { v: Var::L(0), a: 0 } }

/// `r`'s window `v` as two facts.
pub open spec fn win1(r: Gpr, v: AbsVal) -> Seq<Fact> {
    if wuse(v) {
        seq![
            Fact { t0: Term { v: Var::G(r), a: 1 }, t1: tz(), t2: tz(), c: (-v.range.hi) as i128 },
            Fact { t0: Term { v: Var::G(r), a: -1i64 }, t1: tz(), t2: tz(), c: v.range.lo },
        ]
    } else {
        seq![]
    }
}

/// The window facts of the registers `0..k` of `g`.
pub open spec fn win_facts(g: Seq<AbsVal>, k: nat) -> Seq<Fact>
    decreases k,
{
    if k == 0 { seq![] } else { win_facts(g, (k - 1) as nat) + win1(gpr_of((k - 1) as nat), g[k - 1]) }
}

/// The facts successor `j` (state `b`) is checked with: `rel_post`'s, and `b`'s window facts.
pub open spec fn rel_succ(e: Env, i: Instr, pc: u64, n: nat, a: AbsSt, j: int, b: AbsSt) -> NumRelS {
    let r = rel_post(e, i, pc, n, a, j, b);
    if b.gpr.len() == 16 { NumRelS { facts: r.facts + win_facts(b.gpr, 16), cong: r.cong } } else { r }
}

/// A state's facts with its own window facts: what a rewrite through an update may start from.
pub open spec fn facts_w(a: AbsSt) -> Seq<Fact> {
    if a.gpr.len() == 16 { a.rel.facts + win_facts(a.gpr, 16) } else { a.rel.facts }
}

/// `facts_w(a)` as a fact set, for `judge_mem::unit_got` (a span check reads the state's window facts too).
pub open spec fn rel_w(a: AbsSt) -> NumRelS { NumRelS { facts: facts_w(a), cong: seq![] } }

// ---- exec ----

/// `rel_w`.
pub fn rel_w_x(a: &AbsState) -> (r: NumRel)
    ensures r@ == rel_w(a@),
{
    let r = NumRel { facts: facts_w_x(a), cong: Vec::new() };
    proof { assert(r@.cong =~= seq![]); }
    r
}

/// `facts_w`.
pub fn facts_w_x(a: &AbsState) -> (r: Vec<Fact>)
    ensures r@ == facts_w(a@),
{
    let mut r = a.rel.facts.clone();
    proof { assert(r@ == a.rel.facts@); }
    if a.gpr.len() == 16 { win_facts_x(&a.gpr, &mut r); }
    r
}

fn wuse_x(v: AbsVal) -> (r: bool)
    ensures r == wuse(v),
{
    plain_x(v) && narrow_x(v) && !(matches!(v.kind, Kind::Num) && v.range.lo == 0 && v.range.hi == 0xffff_ffff_ffff_ffffi128)
}

fn gpr_k(k: usize) -> (r: Gpr)
    ensures r == gpr_of(k as nat),
{
    if k == 0 { Gpr::Rax } else if k == 1 { Gpr::Rcx } else if k == 2 { Gpr::Rdx } else if k == 3 { Gpr::Rbx }
    else if k == 4 { Gpr::Rsp } else if k == 5 { Gpr::Rbp } else if k == 6 { Gpr::Rsi } else if k == 7 { Gpr::Rdi }
    else if k == 8 { Gpr::R8 } else if k == 9 { Gpr::R9 } else if k == 10 { Gpr::R10 } else if k == 11 { Gpr::R11 }
    else if k == 12 { Gpr::R12 } else if k == 13 { Gpr::R13 } else if k == 14 { Gpr::R14 } else { Gpr::R15 }
}

/// Appends `win_facts(g, 16)`.
pub fn win_facts_x(g: &Vec<AbsVal>, out: &mut Vec<Fact>)
    requires g@.len() == 16,
    ensures final(out)@ == old(out)@ + win_facts(g@, 16),
{
    let ghost o = old(out)@;
    let mut k: usize = 0;
    while k < 16
        invariant k <= 16, g@.len() == 16, out@ == o + win_facts(g@, k as nat),
        decreases 16 - k,
    {
        let v = g[k];
        let r = gpr_k(k);
        if wuse_x(v) {
            let tz = Term { v: Var::L(0), a: 0 };
            out.push(Fact { t0: Term { v: Var::G(r), a: 1 }, t1: tz, t2: tz, c: -v.range.hi });
            out.push(Fact { t0: Term { v: Var::G(r), a: -1i64 }, t1: tz, t2: tz, c: v.range.lo });
        }
        proof {
            assert(win_facts(g@, (k + 1) as nat) == win_facts(g@, k as nat) + win1(gpr_of(k as nat), g@[k as int]));
            assert(out@ =~= o + win_facts(g@, (k + 1) as nat));
        }
        k += 1;
    }
}

/// `rel_succ`.
pub fn rel_succ_x(img: &crate::elf::Image, seed: &crate::seed::Seed, depth: u64, i: crate::isa::Instr, pc: u64, n: u64,
    a: &AbsState, j: usize, b: &AbsState) -> (r: NumRel)
    requires crate::taint_ops::wf(a@), crate::post_xm::ranges_ok(a@), pc + n <= u64::MAX,
    ensures r@ == rel_succ(crate::judge::env(*img, *seed, depth as nat), i, pc, n as nat, a@, j as int, b@),
{
    let mut r = crate::rel_x::rel_post_x(img, seed, depth, i, pc, n, a, j, b);
    if b.gpr.len() == 16 {
        win_facts_x(&b.gpr, &mut r.facts);
    }
    r
}

} // verus!

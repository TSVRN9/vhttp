//! CT-ASM NUM (docs/design/ct-asm.md §15.2 N3 and N4, §15.3, ruling COORD-CT20): the relational part of an abstract
//! state, `AbsState.rel`. Linear facts `a0*v0 + a1*v1 + a2*v2 + c <= 0` and congruences `v ≡ r (mod 2^t)` over the
//! variables `G(r)` (a GPR), `S(o)` (the 8-byte stack slot at offset `o`) and `L(k)` (view `k`'s length).
//!
//! What a variable's value is (`val`, R-A1): a GPR's or a slot's representative under its `AbsVal` (`rep`), so the
//! kind and the window are part of a fact's meaning; `L(k)` is view `k`'s length. The semantics are over the integers:
//! a fact says what it says with no wrap arithmetic. `rel_ok` (opaque, revealed only in `sound_rel*`) says every fact
//! and congruence holds. Bounds (`|a_i| <= 2^16`, `|c| < 2^70`, at most 64 facts and 64 congruences, `t <= 6`) are
//! the checker's (`rel_x::rel_wf_x`); the meaning needs none.
use crate::isa::Gpr;
#[cfg(verus_keep_ghost)]
use crate::isa::{gpr_index, Instr};
#[cfg(verus_keep_ghost)]
use crate::judge_mem::Env;
#[cfg(verus_keep_ghost)]
use crate::seed::read64;
#[cfg(verus_keep_ghost)]
use crate::sem::MState;
#[cfg(verus_keep_ghost)]
use crate::sound::{addr, base, in_reg, Frame};
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::{slot_at, two64};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// A variable: a GPR, the 8-byte stack slot at offset `o` (from the root's entry `rsp`), or view `k`'s length.
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum Var { G(Gpr), S(i128), L(u64) }

/// `a * v`; `a == 0` is an unused slot of a fact.
#[derive(PartialEq, Eq, Clone, Copy)]
pub struct Term { pub v: Var, pub a: i64 }

/// `t0 + t1 + t2 + c <= 0`.
#[derive(PartialEq, Eq, Clone, Copy)]
pub struct Fact { pub t0: Term, pub t1: Term, pub t2: Term, pub c: i128 }

/// `v ≡ r (mod 2^t)`.
#[derive(PartialEq, Eq, Clone, Copy)]
pub struct Cong { pub v: Var, pub t: u8, pub r: u8 }

/// The relational part of an abstract state.
pub struct NumRel { pub facts: Vec<Fact>, pub cong: Vec<Cong> }

/// `NumRel`'s view.
pub struct NumRelS { pub facts: Seq<Fact>, pub cong: Seq<Cong> }

impl View for NumRel {
    type V = NumRelS;

    open spec fn view(&self) -> NumRelS { NumRelS { facts: self.facts@, cong: self.cong@ } }
}

/// No facts: what the seed has, and what every successor gets until R1-R3's generators exist.
pub open spec fn rel_none() -> NumRelS { NumRelS { facts: seq![], cong: seq![] } }

/// `a` with the facts `r`.
pub open spec fn with_rel(a: AbsSt, r: NumRelS) -> AbsSt { AbsSt { rel: r, ..a } }

// ---- what a variable is ----

/// A number with no window: `[0, 2^64)`; a slot no `stk` entry names reads as it.
pub open spec fn rep_top() -> AbsVal { AbsVal { sec: 0xff, kind: Kind::Num, range: Range { lo: 0, hi: 0xffff_ffff_ffff_ffff, lt: None } } }

/// The representative of the 64-bit value `x` under `v`, anchored at its window's `lo`: a number's integer congruent
/// to `x` in `[lo, lo + 2^64)`; a pointer's offset congruent to `x - base` in `[lo, lo + 2^64)` (for `Len(k)`,
/// `len_k` plus it); a code or return address, `x`. When `v` describes `x` (`val_ok`) and its window is under 2^64
/// wide, it is the one the window holds (`sound_rel::lemma_rep_eq`).
pub open spec fn rep(f: Frame, v: AbsVal, x: u64) -> int {
    match v.kind {
        Kind::Num => v.range.lo + (x as int - v.range.lo) % two64(),
        Kind::Ptr(r) => {
            let o = v.range.lo + (x as int - base(f, r) - v.range.lo) % two64();
            if r is Len { base(f, r) + o } else { o }
        },
        _ => x as int,
    }
}

/// The slot at `o` (the last `stk` entry there), or `rep_top`.
pub open spec fn slot_av(stk: Seq<(i128, AbsVal)>, o: int) -> AbsVal {
    match slot_at(stk, o) { Some(v) => v, None => rep_top() }
}

/// The `AbsVal` that fixes `v`'s representative in a state with registers `g` and slots `stk`.
pub open spec fn var_av(g: Seq<AbsVal>, stk: Seq<(i128, AbsVal)>, v: Var) -> AbsVal {
    match v { Var::G(r) => g[gpr_index(r) as int], Var::S(o) => slot_av(stk, o as int), Var::L(_) => rep_top() }
}

/// Slot `o`'s 8 bytes lie inside the stack.
pub open spec fn in_slot(e: Env, f: Frame, o: int) -> bool { in_reg(e, f, Region::Stack, o) && in_reg(e, f, Region::Stack, o + 7) }

/// `v`'s value in the state `s` that `a` describes (a slot outside the stack is 0).
pub open spec fn val(e: Env, f: Frame, a: AbsSt, s: MState, v: Var) -> int {
    match v {
        Var::G(r) => rep(f, a.gpr[gpr_index(r) as int], s.gpr[gpr_index(r) as int]),
        Var::S(o) => if in_slot(e, f, o as int) {
            rep(f, slot_av(a.stk, o as int), read64(s, addr(f, Region::Stack, o as int))->Some_0)
        } else {
            0
        },
        Var::L(k) => if k < f.views.len() { f.views[k as int].1 as int } else { 0 },
    }
}

/// The valuation `val` as a function.
pub open spec fn nu(e: Env, f: Frame, a: AbsSt, s: MState) -> spec_fn(Var) -> int { |v: Var| val(e, f, a, s, v) }

// ---- what a fact and a congruence mean ----

pub open spec fn lin(n: spec_fn(Var) -> int, g: Fact) -> int {
    g.t0.a as int * n(g.t0.v) + g.t1.a as int * n(g.t1.v) + g.t2.a as int * n(g.t2.v)
}

pub open spec fn holds(n: spec_fn(Var) -> int, g: Fact) -> bool { lin(n, g) + g.c <= 0 }

pub open spec fn cong_holds(n: spec_fn(Var) -> int, c: Cong) -> bool { n(c.v) % pow2(c.t as nat) as int == c.r as int }

/// Every fact and congruence of `a.rel` holds of `s` (§15.3). Opaque: revealed only in `sound_rel*` (R-A3).
#[verifier::opaque]
pub open spec fn rel_ok(e: Env, f: Frame, a: AbsSt, s: MState) -> bool {
    &&& forall|j: int| 0 <= j < a.rel.facts.len() ==> holds(nu(e, f, a, s), #[trigger] a.rel.facts[j])
    &&& forall|j: int| 0 <= j < a.rel.cong.len() ==> cong_holds(nu(e, f, a, s), #[trigger] a.rel.cong[j])
}

// ---- when a variable means the same in two states (R-A1) ----

/// `y`'s representative of a value `x` describes is `x`'s: the same kind, and `y`'s window holds `x`'s with `x`'s top
/// under `y`'s `lo + 2^64` (no re-normalisation). `y`'s window is itself under 2^64 wide, so a variable whose window
/// is wider (NUM-W's R-W5: a join such as `[-1, 2^64 - 1]`) keeps no fact on either side.
pub open spec fn win_le(x: AbsVal, y: AbsVal) -> bool {
    ||| x.kind == y.kind && ((x.kind is Num || x.kind is Ptr) ==> y.range.lo <= x.range.lo && x.range.hi < y.range.lo + two64()
        && y.range.hi < y.range.lo + two64())
    ||| len_num(x, y)
}

/// LEN-NUM: `x` is a view's length plus an offset in `[0, 2^63)` and `y` a number read in `[0, 2^64)`. A length is at
/// most `user_top` (`frame_ok`), so both read the unsigned value: a loop that compares a length register makes it a
/// number on one path into its head and leaves it a length on the other.
pub open spec fn len_num(x: AbsVal, y: AbsVal) -> bool {
    x.kind matches Kind::Ptr(r) && r is Len && y.kind is Num && 0 <= x.range.lo && x.range.hi < 0x8000_0000_0000_0000
        && y.range.lo == 0 && y.range.hi < two64()
}

/// `v` means in the state with `(gb, sb)` what it means in the state with `(ga, sa)`.
pub open spec fn compat(ga: Seq<AbsVal>, sa: Seq<(i128, AbsVal)>, gb: Seq<AbsVal>, sb: Seq<(i128, AbsVal)>, v: Var) -> bool {
    win_le(var_av(ga, sa, v), var_av(gb, sb, v))
}

/// Every variable `g` uses (a nonzero coefficient) is `compat`.
pub open spec fn fact_compat(ga: Seq<AbsVal>, sa: Seq<(i128, AbsVal)>, gb: Seq<AbsVal>, sb: Seq<(i128, AbsVal)>, g: Fact) -> bool {
    &&& g.t0.a == 0 || compat(ga, sa, gb, sb, g.t0.v)
    &&& g.t1.a == 0 || compat(ga, sa, gb, sb, g.t1.v)
    &&& g.t2.a == 0 || compat(ga, sa, gb, sb, g.t2.v)
}

// ---- the successor's facts (R1-R3 fill this) ----

/// The facts successor `j` (state `b`) of instruction `i` at `pc` (length `n`) gets from the state `a` before it:
/// what `a.rel` keeps through `i` plus what `i` generates (§15.2 N3, N4); none for an instruction no arm covers.
/// `judge::ok_at` checks each successor with them (`judge::succ_at`); `sound::rel_steps` is their obligation.
/// - `jcc`, `cmovcc`: `rel_ref::rel_ref` (NUM-R3).
/// - loads, stores and control (`rel_mem::mem_cls`): `rel_mem::rel_post_mem` (NUM-R2).
/// - ALU, register `mov`, `lea`, shifts, unary, `imul` (`rel_alu::alu_cls`): `rel_alu::rel_post_alu` (NUM-R1).
/// - SSE, `setcc`, `bt*`, `shd`, `mul`/`div`, `xchg`, `rep` (`rel_keep::kcls`): `rel_keep::rel_post_keep` (NUM-K).
pub open spec fn rel_post(e: Env, i: Instr, pc: u64, n: nat, a: AbsSt, j: int, b: AbsSt) -> NumRelS {
    match i {
        Instr::Jcc { .. } | Instr::Cmov { .. } => crate::rel_ref::rel_ref(i, pc, n, a, j, b),
        _ => if crate::rel_mem::mem_cls(i) { crate::rel_mem::rel_post_mem(e, i, pc, n, a, b) }
            else if crate::rel_alu::alu_cls(i) { crate::rel_alu::rel_post_alu(i, a, b) }
            else if crate::rel_keep::kcls(i) { crate::rel_keep::rel_post_keep(e, i, pc, n, a, b) } else { rel_none() },
    }
}

} // verus!

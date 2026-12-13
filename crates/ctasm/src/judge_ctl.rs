//! The control rule (docs/design/ct-asm.md §6.2 items 1 and 4, §8): branches read public defined flags and split
//! into both edges, refined by the flags' recorded comparison; indirect targets are public code addresses; `call`
//! pushes its return address as a stack slot and `ret` pops one. A direct call to a terminal entry point halts
//! (CTASM-R10); one to a declassify shim emits `Declass(rdi)` (CTASM-R13): after it either the two runs' traces have
//! parted at two different values, which the theorem allows, or `rdi` agrees, so the shim is entered with `rdi`
//! public and analysed like any callee.
#[cfg(verus_keep_ghost)]
use crate::elf::{v0_path, Image};
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::*;
#[cfg(verus_keep_ghost)]
use crate::judge_post::cond_t;
#[cfg(verus_keep_ghost)]
use crate::sem_core::wmod;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::{is_declassify, terminal_paths};
use vstd::prelude::*;

verus! {

/// Image offset `t` is a terminal std entry point's symbol value (`theorem::ctx_of`'s `term` at any base).
pub open spec fn is_term(img: Image, t: u64) -> bool {
    exists|k: int| 0 <= k < img.syms@.len() && #[trigger] img.syms@[k].value == t
        && (v0_path(img.syms@[k].name@) matches Some(p) && terminal_paths().contains(p))
}

/// Image offset `t` is a declassify shim's symbol value (`ctx_of`'s `declass`).
pub open spec fn is_declass(img: Image, t: u64) -> bool {
    exists|k: int| 0 <= k < img.syms@.len() && #[trigger] img.syms@[k].value == t
        && (v0_path(img.syms@[k].name@) matches Some(p) && is_declassify(p))
}

/// A public code address: a return address `call` pushed, or an exact image pointer.
pub open spec fn target_pc(v: AbsVal) -> Option<u64> {
    if v.sec != 0 {
        None
    } else {
        match v.kind {
            Kind::Code(x) => Some(x),
            Kind::Ptr(Region::Image) => if exact(v.range) && 0 <= v.range.lo < two64() { Some(v.range.lo as u64) } else { None },
            _ => None,
        }
    }
}

/// An indirect target (`sem_ctl::target_of`): a register holding a public code address, or a RELRO slot read through
/// an exact image address (no import slot within 8 bytes of it, `rel_slot`).
pub open spec fn ind_target(e: Env, a: AbsSt, o: Opnd, next: u64) -> Option<u64> {
    match o {
        Opnd::Reg(r) => target_pc(gpr(a, r)),
        Opnd::Mem(m) => match acc(e, a, m, next, 8, false) {
            Some((Region::Image, rg)) => match rel_slot(e.img, rg.lo as int) {
                Some(x) => if exact(rg) && x >= 0 { Some(x as u64) } else { None },
                None => None,
            },
            _ => None,
        },
        _ => None,
    }
}

/// A `call`: push the return address `next` as a code slot, then go to `t`.
pub open spec fn call_to(e: Env, a: AbsSt, t: u64, next: u64, declass: bool) -> Option<Seq<(u64, AbsSt)>> {
    match push(e, AbsSt { cmp: None, ..a }, AbsVal { sec: 0, kind: Kind::Code(next), range: rng(0, 0, None) }, next) {
        Some(a1) => Some(seq![(t, if declass { set_gpr(a1, Gpr::Rdi, AbsVal { sec: 0, ..gpr(a1, Gpr::Rdi) }) } else { a1 })]),
        None => None,
    }
}

#[verifier::opaque]
pub open spec fn post_ctl(e: Env, i: Instr, next: u64, a: AbsSt) -> Option<Seq<(u64, AbsSt)>> {
    match i {
        Instr::Call { t: Target::Direct(x) } => if is_term(e.img, x) { Some(seq![]) } else { call_to(e, a, x, next, is_declass(e.img, x)) },
        Instr::Call { t: Target::Ind(o) } => match ind_target(e, a, o, next) { Some(x) => call_to(e, a, x, next, false), None => None },
        Instr::Jmp { t: Target::Direct(x) } => Some(seq![(x, a)]),
        Instr::Jmp { t: Target::Ind(o) } => match ind_target(e, a, o, next) { Some(x) => Some(seq![(x, a)]), None => None },
        Instr::Jcc { c, t } => if cond_t(a.flags, c) is Pub { Some(seq![(t, refine(a, c, true)), (next, refine(a, c, false))]) } else { None },
        Instr::Ret => match pop(e, AbsSt { cmp: None, ..a }, next) {
            Some((v, a1)) => if v.sec == 0 && v.kind == Kind::RetAddr(0) && gpr(a, Gpr::Rsp).sec == 0
                && gpr(a, Gpr::Rsp).kind == Kind::Ptr(Region::Stack) && gpr(a, Gpr::Rsp).range.lo == 0 && gpr(a, Gpr::Rsp).range.hi == 0 {
                Some(seq![])
            } else {
                match target_pc(v) { Some(x) => Some(seq![(x, a1)]), None => None }
            },
            None => None,
        },
        Instr::Nop => Some(seq![(next, a)]),
        _ => None,
    }
}

// ---- refinement by the recorded comparison ----

/// What a taken (or not taken) branch on `c` says of `x cmp y` (unsigned): `B`/`Ae`, `E`/`Ne`, `Be`/`A`.
pub enum Rel { Lt, Le, Gt, Ge, Eq, Ne, No }

pub open spec fn rel_of(c: Cond, taken: bool) -> Rel {
    match (c, taken) {
        (Cond::B, true) | (Cond::Ae, false) => Rel::Lt,
        (Cond::Ae, true) | (Cond::B, false) => Rel::Ge,
        (Cond::E, true) | (Cond::Ne, false) => Rel::Eq,
        (Cond::Ne, true) | (Cond::E, false) => Rel::Ne,
        (Cond::Be, true) | (Cond::A, false) => Rel::Le,
        (Cond::A, true) | (Cond::Be, false) => Rel::Gt,
        _ => Rel::No,
    }
}

/// `[lo, hi]` with `lt`, or `old` if an end leaves i128.
pub open spec fn rng_or(lo: int, hi: int, lt: Option<(Sym, i64)>, old: Range) -> Range {
    if i128_min() <= lo && hi <= i128_max() { Range { lo: lo as i128, hi: hi as i128, lt } } else { old }
}

pub open spec fn imin(x: int, y: int) -> int { if x < y { x } else { y } }

pub open spec fn imax(x: int, y: int) -> int { if x > y { x } else { y } }

/// `x` given `x rel k`.
pub open spec fn cut_imm(r: Range, rel: Rel, k: int) -> Range {
    match rel {
        Rel::Lt => rng_or(r.lo as int, imin(r.hi as int, k - 1), r.lt, r),
        Rel::Le => rng_or(r.lo as int, imin(r.hi as int, k), r.lt, r),
        Rel::Gt => rng_or(imax(r.lo as int, k + 1), r.hi as int, r.lt, r),
        Rel::Ge => rng_or(imax(r.lo as int, k), r.hi as int, r.lt, r),
        Rel::Eq => rng_or(imax(r.lo as int, k), imin(r.hi as int, k), r.lt, r),
        Rel::Ne => if r.lo == k { rng_or(k + 1, r.hi as int, r.lt, r) } else if r.hi == k { rng_or(r.lo as int, k - 1, r.lt, r) } else { r },
        Rel::No => r,
    }
}

/// `x` given `x < y` (`strict`) or `x <= y`: below `y`'s upper end, and below `y`'s symbolic bound (a length
/// register seeded `len < len_k + 1` gives `x < len_k`).
pub open spec fn below(x: Range, y: Range, strict: bool) -> Range {
    let d: int = if strict { 1 } else { 0 };
    rng_or(x.lo as int, imin(x.hi as int, y.hi - d), if y.lt is Some { lt_add(y.lt, -d) } else { x.lt }, x)
}

/// `y` given `x < y` (`strict`) or `x <= y`: above `x`'s lower end.
pub open spec fn above(y: Range, x: Range, strict: bool) -> Range {
    rng_or(imax(y.lo as int, x.lo + if strict { 1int } else { 0int }), y.hi as int, y.lt, y)
}

/// `(x, y)` given `x rel y`.
pub open spec fn cut2(x: Range, y: Range, rel: Rel) -> (Range, Range) {
    match rel {
        Rel::Lt => (below(x, y, true), above(y, x, true)),
        Rel::Le => (below(x, y, false), above(y, x, false)),
        Rel::Gt => (above(x, y, true), below(y, x, true)),
        Rel::Ge => (above(x, y, false), below(y, x, false)),
        Rel::Eq => (below(above(x, y, false), y, false), below(above(y, x, false), x, false)),
        _ => (x, y),
    }
}

pub open spec fn with_range(v: AbsVal, r: Range) -> AbsVal { AbsVal { range: r, ..v } }

/// `a` on the edge where `c` is `taken`, refined by its `CmpFact`: only number registers whose `w`-wide reading is
/// themselves.
pub open spec fn refine(a: AbsSt, c: Cond, taken: bool) -> AbsSt {
    let rel = rel_of(c, taken);
    match a.cmp {
        Some(CmpFact::Cmp { w, a: x, b: Opnd::Imm(k) }) => if fits(w, gpr(a, x)) {
            set_gpr(a, x, with_range(gpr(a, x), cut_imm(gpr(a, x).range, rel, k as int % wmod(w) as int)))
        } else { a },
        Some(CmpFact::Cmp { w, a: x, b: Opnd::Reg(y) }) => if fits(w, gpr(a, x)) && fits(w, gpr(a, y)) && x != y {
            let (rx, ry) = cut2(gpr(a, x).range, gpr(a, y).range, rel);
            set_gpr(set_gpr(a, x, with_range(gpr(a, x), rx)), y, with_range(gpr(a, y), ry))
        } else { a },
        Some(CmpFact::Test { w, a: x }) => if fits(w, gpr(a, x)) {
            match rel {
                Rel::Eq => set_gpr(a, x, with_range(gpr(a, x), cut_imm(gpr(a, x).range, Rel::Eq, 0))),
                Rel::Ne => set_gpr(a, x, with_range(gpr(a, x), cut_imm(gpr(a, x).range, Rel::Ge, 1))),
                _ => a,
            }
        } else { a },
        _ => a,
    }
}

} // verus!

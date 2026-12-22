//! The control rule (docs/design/ct-asm.md §6.2 items 1 and 4, §8): branches read public defined flags and split
//! into both edges, refined by the flags' recorded comparison; indirect targets are public code addresses; `call`
//! pushes its return address as a stack slot and `ret` pops one. A direct call to a terminal entry point halts
//! (CTASM-R10); one to a declassify shim of argument width `w` emits `Declass` of `rdi`'s low `w` bytes (CTASM-R13):
//! after it either the two runs' traces have parted at two different values, which the theorem allows, or those bytes
//! agree, so the shim is entered with `rdi`'s low `w` lanes public (the rest as before) and analysed like any callee.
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
use crate::theorem::{ar_rows, decl_w, term_n, terminal_paths};
use vstd::prelude::*;

verus! {

/// Image offset `t` is a terminal std entry point's symbol value (`theorem::ctx_of`'s `term` at any base).
pub open spec fn is_term(img: Image, t: u64) -> bool {
    exists|k: int| 0 <= k < img.syms@.len() && #[trigger] img.syms@[k].value == t
        && (v0_path(img.syms@[k].name@) matches Some(p) && terminal_paths().contains(p))
}

/// The first `n` argument registers, the ones a terminal call leaks (`sem::term_args`), are public.
pub open spec fn term_args_pub(a: AbsSt, n: nat) -> bool {
    &&& n > 0 ==> gpr(a, Gpr::Rdi).sec == 0
    &&& n > 1 ==> gpr(a, Gpr::Rsi).sec == 0
    &&& n > 2 ==> gpr(a, Gpr::Rdx).sec == 0
    &&& n > 3 ==> gpr(a, Gpr::Rcx).sec == 0
    &&& n > 4 ==> gpr(a, Gpr::R8).sec == 0
    &&& n > 5 ==> gpr(a, Gpr::R9).sec == 0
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

/// `rdi` after a call to a declassify shim of argument width `w`: its low `w` lanes public, the rest as before.
pub open spec fn decl_rdi(a1: AbsSt, w: Width) -> AbsSt {
    set_gpr(a1, Gpr::Rdi, AbsVal { sec: gpr(a1, Gpr::Rdi).sec & !wmask(w), ..gpr(a1, Gpr::Rdi) })
}

/// A `call`: push the return address `next` as a code slot, then go to `t`; `dw` is the declassify width at `t`.
pub open spec fn call_to(e: Env, a: AbsSt, t: u64, next: u64, dw: Option<Width>) -> Option<Seq<(u64, AbsSt)>> {
    match push(e, AbsSt { cmp: None, ..a }, AbsVal { sec: 0, kind: Kind::Code(next), range: rng(0, 0, None) }, next) {
        Some(a1) => Some(seq![(t, match dw { Some(w) => decl_rdi(a1, w), None => a1 })]),
        None => None,
    }
}

#[verifier::opaque]
pub open spec fn post_ctl(e: Env, i: Instr, next: u64, a: AbsSt) -> Option<Seq<(u64, AbsSt)>> {
    match i {
        Instr::Call { t: Target::Direct(x) } => if is_term(e.img, x) {
            if term_args_pub(a, term_n(e.img, ar_rows(e.seed), x, e.img.syms@.len())) { Some(seq![]) } else { None }
        } else { call_to(e, a, x, next, decl_w(e.img, x)) },
        Instr::Call { t: Target::Ind(o) } => match ind_target(e, a, o, next) { Some(x) => call_to(e, a, x, next, None), None => None },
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

/// `x` given `x != y`: cut when `y` is a point (NE-PT: `cmp %r12, %rbx; jne` with `rbx` a constant length).
pub open spec fn ne_pt(x: Range, y: Range) -> Range { if y.lo == y.hi { cut_imm(x, Rel::Ne, y.lo as int) } else { x } }

/// `(x, y)` given `x rel y`.
pub open spec fn cut2(x: Range, y: Range, rel: Rel) -> (Range, Range) {
    match rel {
        Rel::Lt => (below(x, y, true), above(y, x, true)),
        Rel::Le => (below(x, y, false), above(y, x, false)),
        Rel::Gt => (above(x, y, true), below(y, x, true)),
        Rel::Ge => (above(x, y, false), below(y, x, false)),
        Rel::Eq => (below(above(x, y, false), y, false), below(above(y, x, false), x, false)),
        Rel::Ne => (ne_pt(x, y), ne_pt(y, x)),
        Rel::No => (x, y),
    }
}

pub open spec fn with_range(v: AbsVal, r: Range) -> AbsVal { AbsVal { range: r, ..v } }

/// `[x.lo - o.hi + q 2^64, x.hi - o.lo + q 2^64]` inside `[l.0, l.1]`.
pub open spec fn len_iv(l: (i128, i128), o: Range, x: Range, q: int) -> (int, int) {
    (imax(l.0 as int, x.lo - o.hi + q * two64()), imin(l.1 as int, x.hi - o.lo + q * two64()))
}

/// A length `len` in `l` whose value `len + o` (mod 2^64, `o` in `o`'s range) reads in `x`'s range: `len` is
/// `x - o + q 2^64` for one `q` in `-1..=1` (`|o| < 2^64`, `0 <= len < 2^64`), so the hull of the three windows that
/// meet `l`; `l` itself if `o` is wider or none meets (the edge is then dead).
pub open spec fn len_cut(l: (i128, i128), o: Range, x: Range) -> (i128, i128) {
    let (a0, b0) = len_iv(l, o, x, -1);
    let (a1, b1) = len_iv(l, o, x, 0);
    let (a2, b2) = len_iv(l, o, x, 1);
    if !(-two64() < o.lo && o.lo <= o.hi && o.hi < two64()) || (a0 > b0 && a1 > b1 && a2 > b2) {
        l
    } else {
        (
            (if a0 <= b0 { a0 } else if a1 <= b1 { a1 } else { a2 }) as i128,
            (if a2 <= b2 { b2 } else if a1 <= b1 { b1 } else { b0 }) as i128,
        )
    }
}

/// Register `r` given its value reads in `rg`: a number takes the range; a length-relative value becomes the number
/// in `rg` (its `nvw` reading, refined) and also cuts its view's length range.
pub open spec fn put(a: AbsSt, r: Gpr, rg: Range) -> AbsSt {
    let v = gpr(a, r);
    match v.kind {
        Kind::Ptr(Region::Len(k)) => {
            let a1 = set_gpr(a, r, num(v.sec, rg));
            if k < a.lens.len() { AbsSt { lens: a.lens.update(k as int, len_cut(a.lens[k as int], v.range, rg)), ..a1 } } else { a1 }
        },
        _ => set_gpr(a, r, with_range(v, rg)),
    }
}

/// `a` on the edge where `c` is `taken`, refined by its `CmpFact`: only registers whose `w`-wide reading (`nvw`)
/// is a number that is itself.
pub open spec fn refine(a: AbsSt, c: Cond, taken: bool) -> AbsSt {
    let rel = rel_of(c, taken);
    match a.cmp {
        Some(CmpFact::Cmp { w, a: x, b: Opnd::Imm(k) }) => refine_imm(a, w, x, k, rel),
        Some(CmpFact::Cmp { w, a: x, b: Opnd::Reg(y) }) => refine_reg(a, w, x, y, rel),
        Some(CmpFact::Test { w, a: x }) | Some(CmpFact::Res { w, a: x }) => refine_test(a, w, x, rel),
        Some(CmpFact::Slot { a: x, o, swap }) => refine_slot(a, x, o, swap, rel),
        Some(CmpFact::Car { a: x, .. }) => refine_test(a, Width::W8, x, rel),
        Some(CmpFact::SlotImm { o, k }) => refine_simm(a, o, k, rel),
        _ => a,
    }
}

/// `refine` after `cmp x, [o]` (`swap`: `cmp [o], x`) against stack slot `o`: `x` cut by the slot's claim (§15.2
/// N1). The slot itself keeps its claim.
#[verifier::opaque]
pub open spec fn refine_slot(a: AbsSt, x: Gpr, o: i128, swap: bool, rel: Rel) -> AbsSt {
    match slot_at(a.stk, o as int) {
        Some(v) => {
            let (vx, vy) = (nvw(a.lens, gpr(a, x), Width::W8), nvw(a.lens, v, Width::W8));
            if fits(Width::W8, vx) && fits(Width::W8, vy) {
                putk(a, x, vx.range, if swap { cut2(vy.range, vx.range, rel).1 } else { cut2(vx.range, vy.range, rel).0 })
            } else { a }
        },
        None => a,
    }
}

/// `refine` after `cmp [o], k` against stack slot `o` holding a length-relative value (LLVM leaves a length argument
/// in its slot and tests it there: `cmpq $0, len; je; movzbl (ptr)`): its view's length range is cut as `put` cuts it.
/// The slot keeps its claim, which is relative to that length; a slot of any other kind refines nothing.
#[verifier::opaque]
pub open spec fn refine_simm(a: AbsSt, o: i128, k: i64, rel: Rel) -> AbsSt {
    match slot_at(a.stk, o as int) {
        Some(v) => match v.kind {
            Kind::Ptr(Region::Len(j)) => {
                let vy = nvw(a.lens, v, Width::W8);
                if j < a.lens.len() && fits(Width::W8, vy) {
                    let rg = cut_imm(vy.range, rel, k as int % wmod(Width::W8) as int);
                    AbsSt { lens: a.lens.update(j as int, len_cut(a.lens[j as int], v.range, rg)), ..a }
                } else { a }
            },
            _ => a,
        },
        None => a,
    }
}

/// `put` of the cut `c` of `x`'s unsigned reading `u`, but a compare that cuts nothing off the reading of a number whose
/// window starts below 0 leaves the window (CMP-KEEP: a counter run down from 0, `[-8, 0]`, against a `$-0x200` it is not
/// at; a bound `n - 3` in `[-3, 64]` against a counter).
pub open spec fn putk(a: AbsSt, x: Gpr, u: Range, c: Range) -> AbsSt {
    if gpr(a, x).kind is Num && gpr(a, x).range.lo < 0 && c.lo == u.lo && c.hi == u.hi { a } else { put(a, x, c) }
}

/// `refine` after `cmp x, k`.
#[verifier::opaque]
pub open spec fn refine_imm(a: AbsSt, w: Width, x: Gpr, k: i64, rel: Rel) -> AbsSt {
    let vx = nvw(a.lens, gpr(a, x), w);
    if fits(w, vx) {
        let c = cut_imm(vx.range, rel, k as int % wmod(w) as int);
        putk(a, x, vx.range, c)
    } else { a }
}

/// `refine` after `cmp x, y`.
#[verifier::opaque]
pub open spec fn refine_reg(a: AbsSt, w: Width, x: Gpr, y: Gpr, rel: Rel) -> AbsSt {
    let (vx, vy) = (nvw(a.lens, gpr(a, x), w), nvw(a.lens, gpr(a, y), w));
    if fits(w, vx) && fits(w, vy) && x != y {
        let (rx, ry) = cut2(vx.range, vy.range, rel);
        putk(putk(a, x, vx.range, rx), y, vy.range, ry)
    } else { a }
}

/// `refine` after `test x, x`.
#[verifier::opaque]
pub open spec fn refine_test(a: AbsSt, w: Width, x: Gpr, rel: Rel) -> AbsSt {
    let vx = nvw(a.lens, gpr(a, x), w);
    if fits(w, vx) {
        match rel {
            Rel::Eq => put(a, x, cut_imm(vx.range, Rel::Eq, 0)),
            Rel::Ne => put(a, x, cut_imm(vx.range, Rel::Ge, 1)),
            _ => a,
        }
    } else { a }
}

} // verus!

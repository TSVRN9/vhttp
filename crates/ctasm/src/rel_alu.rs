//! CT-ASM NUM-R1 (docs/design/ct-asm.md §15.2 N3 and N4, §15.4 `lemma_rel_gen` move/arith and shift groups,
//! `lemma_cong_alu`, `lemma_rel_inc_rewrite`, ruling COORD-CT20): the facts an ALU instruction, a register `mov`,
//! `movzx`/`movsx`, `lea`, a shift, a unary instruction or `imul` keeps and generates (`rel::rel_post` for `alu_cls`).
//! - Kill: none of these writes memory; a fact or congruence on the register `wd(i)` is dropped unless rewritten, and
//!   every other variable must keep its meaning (`rel::compat`, R-A1), as in `rel_mem::kept`.
//! - Affine values (`aff`): `mov`, `add`/`sub $k`, `inc`, `dec`, `lea`, `shl $t` and `imul $k` set the 64-bit
//!   destination to `sy*y + sz*z + c` mod 2^64. It is an integer equation over the representatives (`exact`) when
//!   the destination's window is the source's moved by `c` (`ex1`, any `Num` or pointer kind), or when the sources'
//!   windows put the sum inside the destination's window and the pointer bases cancel (`ex2`).
//!   - A destination that is not a source gets `d = sy*y + sz*z + c` (two facts).
//!   - A self-update (`inc d`, `add $k, d`, `shl $t, d`, `lea c(d), d`) rewrites the facts on `d` instead (`upd`,
//!     `rw`, N4's kill rule): `ms*d_old` lies in `[p*d + ql, p*d + qh]`, so a fact `a*d_old + rest + c <= 0` becomes
//!     `a*p*d + ms*rest + ms*c + a*q <= 0`. `shr $t, d` on unsigned values is the same rewrite with `ms = 1`,
//!     `p = 2^t`, `q in [0, 2^t - 1]`: the floor fact `2^t*x <= y <= 2^t*x + 2^t - 1` (§15.2 N4).
//!   - Congruences (N3): an exact affine value gets the sources' congruences moved through it (`aff_cong`, a scale
//!     `2^u` adds `u` bits); `and $-2^t` gives `d ≡ 0 (mod 2^t)`; a constant window gives `d ≡ c (mod 64)` and
//!     `d = c`.
//! Soundness: `sound_rel_alu`.
use crate::isa::*;
use crate::rel::*;
#[cfg(verus_keep_ghost)]
use crate::rel_mem::{keep_f, keep_v, kept};
#[cfg(verus_keep_ghost)]
use crate::rel_ops::cong_at;
#[cfg(verus_keep_ghost)]
use crate::rel_ref::uv;
use crate::rel_x::{compat_x, cong_at_x, eq_var, fact_wf_x};
#[cfg(verus_keep_ghost)]
use crate::rel_x::{fact_wf, small};
use crate::taint::*;
use crate::taint_ops::{eq_gpr, eq_kind};
#[cfg(verus_keep_ghost)]
use crate::taint_ops::two64;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma_pow2_unfold, pow2};
use vstd::prelude::*;

verus! {

pub open spec fn gi(r: Gpr) -> int { gpr_index(r) as int }

// ---- which instructions, what they write ----

/// The register `i` writes (`None`: none), for `alu_cls`.
pub open spec fn wd(i: Instr) -> Option<Gpr> {
    match i {
        Instr::Alu { op, dst, .. } => if op == Alu::Cmp || op == Alu::Test { None } else {
            match dst { Opnd::Reg(d) => Some(d), _ => None }
        },
        Instr::Mov { dst, .. } => match dst { Opnd::Reg(d) => Some(d), Opnd::RegH(d) => Some(d), _ => None },
        Instr::Movx { dst, .. } => Some(dst),
        Instr::Lea { dst, .. } => Some(dst),
        Instr::Imul { dst, .. } => Some(dst),
        Instr::Sh { dst, .. } => match dst { Opnd::Reg(d) => Some(d), _ => None },
        Instr::Un { dst, .. } => match dst { Opnd::Reg(d) => Some(d), _ => None },
        _ => None,
    }
}

/// The instructions whose facts this file gives: no memory write, at most the register `wd(i)` written. Disjoint
/// from `rel_mem::mem_cls` (a `mov` with a memory operand is R2's) and from `jcc`/`cmovcc`.
pub open spec fn alu_cls(i: Instr) -> bool {
    match i {
        Instr::Alu { op, dst, .. } => op == Alu::Cmp || op == Alu::Test || dst is Reg,
        Instr::Mov { dst, src, .. } => (dst is Reg || dst is RegH) && !(src is Mem),
        Instr::Movx { .. } => true,
        Instr::Lea { .. } => true,
        Instr::Imul { .. } => true,
        Instr::Sh { dst, .. } => dst is Reg,
        Instr::Un { dst, .. } => dst is Reg,
        _ => false,
    }
}

/// The variables `i` writes.
pub open spec fn kill_alu(i: Instr) -> spec_fn(Var) -> bool {
    |v: Var| wd(i) matches Some(d) && v == Var::G(d)
}

// ---- affine values ----

/// The 64-bit value `sy*y + sz*z + c` (mod 2^64).
#[derive(PartialEq, Eq, Clone, Copy)]
pub struct Aff { pub y: Gpr, pub sy: i64, pub z: Gpr, pub sz: i64, pub c: i128 }

pub open spec fn aff1(y: Gpr, sy: i64, c: i128) -> Aff { Aff { y, sy, z: y, sz: 0, c } }

/// A shift count's 64-bit masked value, when it is an immediate (or the implicit 1) at most 16.
pub open spec fn cnt16(c: Count) -> Option<u8> {
    match c {
        Count::Imm(k) => if k % 64 <= 16 { Some((k % 64) as u8) } else { None },
        Count::One => Some(1u8),
        Count::Cl => None,
    }
}

/// `lea m` into `d`.
pub open spec fn lea_aff(d: Gpr, m: Mem) -> Option<Aff> {
    if m.rip {
        None
    } else {
        let sc = m.scale as i64;
        let c = m.disp as i128;
        match m.base {
            Some(b) => match m.index {
                Some(x) => if b == x { Some(aff1(b, (1 + sc) as i64, c)) } else { Some(Aff { y: b, sy: 1, z: x, sz: sc, c }) },
                None => Some(aff1(b, 1, c)),
            },
            None => match m.index {
                Some(x) => Some(aff1(x, sc, c)),
                None => Some(aff1(d, 0, c)),
            },
        }
    }
}

/// The affine value `i` writes to `wd(i)` (64-bit forms only).
pub open spec fn aff(i: Instr) -> Option<Aff> {
    match i {
        Instr::Mov { w: Width::W8, dst: Opnd::Reg(_), src: Opnd::Reg(y) } => Some(aff1(y, 1, 0)),
        Instr::Alu { op: Alu::Add, w: Width::W8, dst: Opnd::Reg(d), src: Opnd::Imm(k) } => Some(aff1(d, 1, k as i128)),
        Instr::Alu { op: Alu::Sub, w: Width::W8, dst: Opnd::Reg(d), src: Opnd::Imm(k) } => Some(aff1(d, 1, (-(k as int)) as i128)),
        Instr::Alu { op: Alu::Add, w: Width::W8, dst: Opnd::Reg(d), src: Opnd::Reg(z) } => Some(Aff { y: d, sy: 1, z, sz: 1, c: 0 }),
        Instr::Alu { op: Alu::Sub, w: Width::W8, dst: Opnd::Reg(d), src: Opnd::Reg(z) } => Some(Aff { y: d, sy: 1, z, sz: -1i64, c: 0 }),
        Instr::Un { op: Unary::Inc, w: Width::W8, dst: Opnd::Reg(d) } => Some(aff1(d, 1, 1)),
        Instr::Un { op: Unary::Dec, w: Width::W8, dst: Opnd::Reg(d) } => Some(aff1(d, 1, -1i128)),
        Instr::Un { op: Unary::Neg, w: Width::W8, dst: Opnd::Reg(d) } => Some(aff1(d, -1i64, 0)),
        Instr::Lea { w: Width::W8, dst, m } => lea_aff(dst, m),
        Instr::Sh { op: Shift::Shl, w: Width::W8, dst: Opnd::Reg(d), count } => match cnt16(count) {
            Some(t) => Some(aff1(d, pow2(t as nat) as i64, 0)),
            None => None,
        },
        Instr::Imul { w: Width::W8, src: Opnd::Reg(y), imm: Some(k), .. } => Some(aff1(y, k, 0)),
        _ => None,
    }
}

/// `shr $t, d` (64-bit, `1 <= t <= 16`).
pub open spec fn shr_t(i: Instr) -> Option<u8> {
    match i {
        Instr::Sh { op: Shift::Shr, w: Width::W8, dst: Opnd::Reg(_), count } => match cnt16(count) {
            Some(t) => if t >= 1 { Some(t) } else { None },
            None => None,
        },
        _ => None,
    }
}

/// `k == -2^t` for `1 <= t <= 6`.
pub open spec fn neg_p2(k: i64) -> Option<u8> {
    if k == -2 { Some(1u8) } else if k == -4 { Some(2u8) } else if k == -8 { Some(3u8) } else if k == -16 { Some(4u8) }
    else if k == -32 { Some(5u8) } else if k == -64 { Some(6u8) } else { None }
}

/// `and $-2^t, d` (32- or 64-bit).
pub open spec fn and_t(i: Instr) -> Option<u8> {
    match i {
        Instr::Alu { op: Alu::And, w, dst: Opnd::Reg(_), src: Opnd::Imm(k) } => if w == Width::W8 || w == Width::W4 { neg_p2(k) } else { None },
        _ => None,
    }
}

// ---- when an affine value is an integer equation over the representatives ----

/// A number or a pointer into a region with a fixed base (not `Len`): its representative is `x - base` mod 2^64.
pub open spec fn plain(v: AbsVal) -> bool { v.kind is Num || (v.kind matches Kind::Ptr(r) && !(r is Len)) }

/// A window under 2^64 wide, its bounds small enough for the checker's arithmetic.
pub open spec fn narrow(v: AbsVal) -> bool {
    -0x2_0000_0000_0000_0000 < v.range.lo < 0x2_0000_0000_0000_0000 && v.range.lo <= v.range.hi && v.range.hi < v.range.lo + two64()
}

pub open spec fn src_ok(s: i64, v: AbsVal) -> bool { s == 0 || (plain(v) && narrow(v)) }

pub open spec fn lin_lo(s: i64, v: AbsVal) -> int { if s >= 0 { s * v.range.lo } else { s * v.range.hi } }

pub open spec fn lin_hi(s: i64, v: AbsVal) -> int { if s >= 0 { s * v.range.hi } else { s * v.range.lo } }

/// The pointer bases cancel: `sy*base(y) + sz*base(z) == base(d)` (a number's base is 0).
pub open spec fn bal(vd: AbsVal, x: Aff, vy: AbsVal, vz: AbsVal) -> bool {
    let py = x.sy != 0 && vy.kind is Ptr;
    let pz = x.sz != 0 && vz.kind is Ptr;
    ||| !(vd.kind is Ptr) && !py && !pz
    ||| vd.kind is Ptr && x.sy == 1 && vy.kind == vd.kind && !pz
    ||| vd.kind is Ptr && x.sz == 1 && vz.kind == vd.kind && !py
    ||| !(vd.kind is Ptr) && x.sy + x.sz == 0 && py && vz.kind == vy.kind
}

pub open spec fn cbound(c: i128) -> bool { -0x1_0000_0000_0000_0000_0000 < c < 0x1_0000_0000_0000_0000_0000 }

/// The destination's window is the source's moved by `c`, same kind.
pub open spec fn ex1(vd: AbsVal, x: Aff, vy: AbsVal) -> bool {
    &&& x.sz == 0 && x.sy == 1 && vd.kind == vy.kind && (vd.kind is Num || vd.kind is Ptr) && cbound(x.c)
    &&& -0x2_0000_0000_0000_0000 < vy.range.lo < 0x2_0000_0000_0000_0000 && vd.range.lo == vy.range.lo + x.c
}

/// The sources' windows put the value inside the destination's window, and the bases cancel.
pub open spec fn ex2(vd: AbsVal, x: Aff, vy: AbsVal, vz: AbsVal) -> bool {
    &&& plain(vd) && src_ok(x.sy, vy) && src_ok(x.sz, vz) && small(x.sy) && small(x.sz) && cbound(x.c)
    &&& bal(vd, x, vy, vz)
    &&& vd.range.lo <= (if x.sy == 0 { 0 } else { lin_lo(x.sy, vy) }) + (if x.sz == 0 { 0 } else { lin_lo(x.sz, vz) }) + x.c
    &&& (if x.sy == 0 { 0 } else { lin_hi(x.sy, vy) }) + (if x.sz == 0 { 0 } else { lin_hi(x.sz, vz) }) + x.c < vd.range.lo + two64()
}

/// `d`'s representative in `b` is `sy*y + sz*z + c` over the representatives in `a`.
pub open spec fn ex(a: AbsSt, b: AbsSt, d: Gpr, x: Aff) -> bool {
    ex1(b.gpr[gi(d)], x, a.gpr[gi(x.y)]) || ex2(b.gpr[gi(d)], x, a.gpr[gi(x.y)], a.gpr[gi(x.z)])
}

// ---- §16 L5 by entailment: the no-wrap bounds from `a`'s NUM facts ----

/// `ex2` without its window bounds.
pub open spec fn ex2s(vd: AbsVal, x: Aff, vy: AbsVal, vz: AbsVal) -> bool {
    plain(vd) && src_ok(x.sy, vy) && src_ok(x.sz, vz) && small(x.sy) && small(x.sz) && cbound(x.c) && bal(vd, x, vy, vz)
}

/// `lo <= sy*y + sz*z + c`.
pub open spec fn lo_fact(x: Aff, lo: int) -> Fact {
    Fact { t0: Term { v: Var::G(x.y), a: (-x.sy) as i64 }, t1: Term { v: Var::G(x.z), a: (-x.sz) as i64 }, t2: Term { v: Var::G(x.y), a: 0 },
        c: (lo - x.c) as i128 }
}

/// `sy*y + sz*z + c < lo + 2^64`.
pub open spec fn hi_fact(x: Aff, lo: int) -> Fact {
    Fact { t0: Term { v: Var::G(x.y), a: x.sy }, t1: Term { v: Var::G(x.z), a: x.sz }, t2: Term { v: Var::G(x.y), a: 0 },
        c: (x.c - lo - two64() + 1) as i128 }
}

/// A fact of `a` is `g` with a constant at least `g`'s, so it implies `g`.
pub open spec fn has_f(a: AbsSt, g: Fact) -> bool {
    exists|k: int| 0 <= k < a.rel.facts.len() && #[trigger] a.rel.facts[k].t0 == g.t0 && a.rel.facts[k].t1 == g.t1
        && a.rel.facts[k].t2 == g.t2 && a.rel.facts[k].c >= g.c
}

/// `ex2` with each window bound from the windows or from a fact of `a` (§16 L5: "checked by window or by entailment";
/// `infer_g::mirror` adds the fact when the entry's facts entail it, so the cert's Farkas witnesses carry it).
pub open spec fn exr(a: AbsSt, b: AbsSt, d: Gpr, x: Aff) -> bool {
    let (vd, vy, vz) = (b.gpr[gi(d)], a.gpr[gi(x.y)], a.gpr[gi(x.z)]);
    let lo = vd.range.lo as int;
    &&& ex2s(vd, x, vy, vz) && -0x2_0000_0000_0000_0000 < lo < 0x2_0000_0000_0000_0000
    &&& lo <= (if x.sy == 0 { 0 } else { lin_lo(x.sy, vy) }) + (if x.sz == 0 { 0 } else { lin_lo(x.sz, vz) }) + x.c
        || has_f(a, lo_fact(x, lo))
    &&& (if x.sy == 0 { 0 } else { lin_hi(x.sy, vy) }) + (if x.sz == 0 { 0 } else { lin_hi(x.sz, vz) }) + x.c < lo + two64()
        || has_f(a, hi_fact(x, lo))
}

// ---- the self-update rewrite ----

/// `ms*d_old` lies in `[p*d + ql, p*d + qh]`.
#[derive(PartialEq, Eq, Clone, Copy)]
pub struct Upd { pub ms: i128, pub p: i128, pub ql: i128, pub qh: i128 }

/// The invertible self-update of `d` `i` makes, if any.
pub open spec fn upd(i: Instr, a: AbsSt, b: AbsSt, d: Gpr) -> Option<Upd> {
    match aff(i) {
        Some(x) => if x.y == d && x.sz == 0 && x.sy > 0 && ex(a, b, d, x) {
            Some(Upd { ms: x.sy as i128, p: 1, ql: (-x.c) as i128, qh: (-x.c) as i128 })
        } else {
            None
        },
        None => match shr_t(i) {
            Some(t) => if uv(a.gpr[gi(d)]) && uv(b.gpr[gi(d)]) {
                Some(Upd { ms: 1, p: pow2(t as nat) as i128, ql: 0, qh: (pow2(t as nat) - 1) as i128 })
            } else {
                None
            },
            None => None,
        },
    }
}

pub open spec fn on(t: Term, d: Gpr) -> bool { t.a != 0 && t.v == Var::G(d) }

/// Exactly one term reads `d`.
pub open spec fn one_on(g: Fact, d: Gpr) -> bool {
    ||| on(g.t0, d) && !on(g.t1, d) && !on(g.t2, d)
    ||| !on(g.t0, d) && on(g.t1, d) && !on(g.t2, d)
    ||| !on(g.t0, d) && !on(g.t1, d) && on(g.t2, d)
}

/// The coefficient of `d`'s term.
pub open spec fn ad(g: Fact, d: Gpr) -> int { if on(g.t0, d) { g.t0.a as int } else if on(g.t1, d) { g.t1.a as int } else { g.t2.a as int } }

pub open spec fn rw_a(t: Term, d: Gpr, u: Upd) -> int { if on(t, d) { t.a * u.p } else { t.a * u.ms } }

pub open spec fn smi(x: int) -> bool { -0x1_0000 <= x <= 0x1_0000 }

pub open spec fn upd_wf(u: Upd) -> bool {
    0 < u.ms <= 0x1_0000 && 0 < u.p <= 0x1_0000 && cbound(u.ql) && cbound(u.qh)
}

/// `g` with `d`'s old value replaced through `u` (§15.4 `lemma_rel_inc_rewrite`).
pub open spec fn rw(g: Fact, d: Gpr, u: Upd) -> Option<Fact> {
    if fact_wf(g) && one_on(g, d) && upd_wf(u) && smi(rw_a(g.t0, d, u)) && smi(rw_a(g.t1, d, u)) && smi(rw_a(g.t2, d, u)) {
        let q = if ad(g, d) > 0 { u.ql } else { u.qh };
        Some(Fact {
            t0: Term { v: g.t0.v, a: rw_a(g.t0, d, u) as i64 },
            t1: Term { v: g.t1.v, a: rw_a(g.t1, d, u) as i64 },
            t2: Term { v: g.t2.v, a: rw_a(g.t2, d, u) as i64 },
            c: (u.ms * g.c + ad(g, d) * q) as i128,
        })
    } else {
        None
    }
}

/// Every variable of `g` but `d` is kept.
pub open spec fn rest_keep(a: AbsSt, b: AbsSt, k: spec_fn(Var) -> bool, g: Fact, d: Gpr) -> bool {
    &&& g.t0.a == 0 || on(g.t0, d) || keep_v(a, b, k, g.t0.v)
    &&& g.t1.a == 0 || on(g.t1, d) || keep_v(a, b, k, g.t1.v)
    &&& g.t2.a == 0 || on(g.t2, d) || keep_v(a, b, k, g.t2.v)
}

pub open spec fn rw_ok(a: AbsSt, b: AbsSt, i: Instr, d: Gpr, u: Upd, g: Fact) -> bool {
    rw(g, d, u) is Some && rest_keep(a, b, kill_alu(i), g, d)
}

pub open spec fn rws_u(a: AbsSt, b: AbsSt, i: Instr, d: Gpr, u: Upd) -> Seq<Fact> {
    a.rel.facts.filter(|g: Fact| rw_ok(a, b, i, d, u, g)).map_values(|g: Fact| rw(g, d, u)->Some_0)
}

/// `a`'s facts on `d`, rewritten through the self-update.
pub open spec fn rws(a: AbsSt, b: AbsSt, i: Instr, d: Gpr) -> Seq<Fact> {
    match upd(i, a, b, d) {
        Some(u) => rws_u(a, b, i, d, u),
        None => seq![],
    }
}

// ---- generated facts ----

/// `d = sy*y + sz*z + c` as two facts.
pub open spec fn eq_aff(d: Gpr, x: Aff) -> Seq<Fact> {
    seq![
        Fact { t0: Term { v: Var::G(d), a: 1 }, t1: Term { v: Var::G(x.y), a: (-x.sy) as i64 },
            t2: Term { v: Var::G(x.z), a: (-x.sz) as i64 }, c: (-x.c) as i128 },
        Fact { t0: Term { v: Var::G(d), a: -1i64 }, t1: Term { v: Var::G(x.y), a: x.sy }, t2: Term { v: Var::G(x.z), a: x.sz }, c: x.c },
    ]
}

/// The sources are kept (so not `d`).
pub open spec fn src_keep(a: AbsSt, b: AbsSt, i: Instr, x: Aff) -> bool {
    (x.sy == 0 || keep_v(a, b, kill_alu(i), Var::G(x.y))) && (x.sz == 0 || keep_v(a, b, kill_alu(i), Var::G(x.z)))
}

pub open spec fn gen_eq(i: Instr, a: AbsSt, b: AbsSt, d: Gpr) -> Seq<Fact> {
    match aff(i) {
        Some(x) => if src_keep(a, b, i, x) && small(x.sy) && small(x.sz) && ex(a, b, d, x) { eq_aff(d, x) } else { seq![] },
        None => seq![],
    }
}

/// A constant number.
pub open spec fn cst_v(v: AbsVal) -> bool { v.kind is Num && v.range.lo == v.range.hi && cbound(v.range.lo) }

pub open spec fn const_facts(b: AbsSt, d: Gpr) -> Seq<Fact> {
    let v = b.gpr[gi(d)];
    if cst_v(v) {
        seq![
            Fact { t0: Term { v: Var::G(d), a: 1 }, t1: Term { v: Var::G(d), a: 0 }, t2: Term { v: Var::G(d), a: 0 }, c: (-v.range.lo) as i128 },
            Fact { t0: Term { v: Var::G(d), a: -1i64 }, t1: Term { v: Var::G(d), a: 0 }, t2: Term { v: Var::G(d), a: 0 }, c: v.range.lo },
        ]
    } else {
        seq![]
    }
}

// ---- generated congruences (N3, §15.4 `lemma_cong_alu`) ----

pub open spec fn iabs(s: int) -> int { if s < 0 { -s } else { s } }

/// The largest `u <= 6` with `2^u | s`.
pub open spec fn tz6(s: int) -> nat {
    let n = iabs(s);
    if n % 64 == 0 { 6 } else if n % 32 == 0 { 5 } else if n % 16 == 0 { 4 } else if n % 8 == 0 { 3 }
    else if n % 4 == 0 { 2 } else if n % 2 == 0 { 1 } else { 0 }
}

pub open spec fn min6(t: nat) -> nat { if t > 6 { 6 } else { t } }

/// `s*y` is `s*r` mod `2^t`, from `y`'s congruence (or none) and `s`'s factor of two.
pub open spec fn ct(cs: Seq<Cong>, s: i64, y: Gpr) -> (nat, int) {
    match cong_at(cs, Var::G(y)) {
        Some(c) => if c.t <= 6 { (min6((c.t + tz6(s as int)) as nat), s * c.r) } else { (tz6(s as int), 0) },
        None => (tz6(s as int), 0),
    }
}

/// `d`'s congruence from the sources'.
pub open spec fn aff_cong(cs: Seq<Cong>, d: Gpr, x: Aff) -> Seq<Cong> {
    let (ty, ry) = ct(cs, x.sy, x.y);
    let (tz, rz) = ct(cs, x.sz, x.z);
    let t = if ty < tz { ty } else { tz };
    if t == 0 { seq![] } else { seq![Cong { v: Var::G(d), t: t as u8, r: ((ry + rz + x.c) % (pow2(t) as int)) as u8 }] }
}

/// `v`'s representative is the 64-bit value mod 2^64 (no fixed base).
pub open spec fn pure(v: AbsVal) -> bool { !(v.kind matches Kind::Ptr(r) && !(r is Len)) }

pub open spec fn gen_cong(i: Instr, a: AbsSt, b: AbsSt, d: Gpr) -> Seq<Cong> {
    let c1 = match aff(i) {
        Some(x) => if ex(a, b, d, x) { aff_cong(a.rel.cong, d, x) } else { seq![] },
        None => seq![],
    };
    let c2 = match and_t(i) {
        Some(t) => if pure(b.gpr[gi(d)]) { seq![Cong { v: Var::G(d), t, r: 0 }] } else { seq![] },
        None => seq![],
    };
    c1 + c2
}

pub open spec fn const_cong(b: AbsSt, d: Gpr) -> Seq<Cong> {
    let v = b.gpr[gi(d)];
    if cst_v(v) { seq![Cong { v: Var::G(d), t: 6, r: (v.range.lo % 64) as u8 }] } else { seq![] }
}

/// `rel::rel_post` for `alu_cls(i)`: what `a`'s facts keep through `i` into the successor `b`, plus what `i`
/// generates.
pub open spec fn rel_post_alu(i: Instr, a: AbsSt, b: AbsSt) -> NumRelS {
    let k = kept(a, b, kill_alu(i));
    if b.gpr.len() != 16 {
        rel_none()
    } else {
        match wd(i) {
            None => k,
            Some(d) => NumRelS {
                facts: k.facts + rws(a, b, i, d) + gen_eq(i, a, b, d) + const_facts(b, d),
                cong: k.cong + gen_cong(i, a, b, d) + const_cong(b, d),
            },
        }
    }
}

// ---- exec ----

pub fn alu_cls_x(i: Instr) -> (r: bool)
    ensures r == alu_cls(i),
{
    match i {
        Instr::Alu { op, dst, .. } => matches!(op, Alu::Cmp | Alu::Test) || matches!(dst, Opnd::Reg(_)),
        Instr::Mov { dst, src, .. } => matches!(dst, Opnd::Reg(_) | Opnd::RegH(_)) && !matches!(src, Opnd::Mem(_)),
        Instr::Movx { .. } | Instr::Lea { .. } | Instr::Imul { .. } => true,
        Instr::Sh { dst, .. } => matches!(dst, Opnd::Reg(_)),
        Instr::Un { dst, .. } => matches!(dst, Opnd::Reg(_)),
        _ => false,
    }
}

pub fn wd_x(i: Instr) -> (r: Option<Gpr>)
    ensures r == wd(i),
{
    match i {
        Instr::Alu { op, dst, .. } => if matches!(op, Alu::Cmp | Alu::Test) { None } else {
            match dst { Opnd::Reg(d) => Some(d), _ => None }
        },
        Instr::Mov { dst, .. } => match dst { Opnd::Reg(d) => Some(d), Opnd::RegH(d) => Some(d), _ => None },
        Instr::Movx { dst, .. } => Some(dst),
        Instr::Lea { dst, .. } => Some(dst),
        Instr::Imul { dst, .. } => Some(dst),
        Instr::Sh { dst, .. } => match dst { Opnd::Reg(d) => Some(d), _ => None },
        Instr::Un { dst, .. } => match dst { Opnd::Reg(d) => Some(d), _ => None },
        _ => None,
    }
}

fn cnt16_x(c: Count) -> (r: Option<u8>)
    ensures r == cnt16(c),
{
    match c {
        Count::Imm(k) => if k % 64 <= 16 { Some(k % 64) } else { None },
        Count::One => Some(1),
        Count::Cl => None,
    }
}

/// `2^t` for `t <= 16`.
pub fn p2s_x(t: u8) -> (r: i64)
    requires t <= 16,
    ensures r as int == pow2(t as nat), 1 <= r <= 0x1_0000,
{
    let mut r: i64 = 1;
    let mut k: u8 = 0;
    proof { vstd::arithmetic::power2::lemma2_to64(); }
    while k < t
        invariant k <= t, t <= 16, r as int == pow2(k as nat), 1 <= r,
        decreases t - k,
    {
        proof {
            lemma_pow2_unfold((k + 1) as nat);
            if k + 1 < 16 { vstd::arithmetic::power2::lemma_pow2_strictly_increases((k + 1) as nat, 16); }
            vstd::arithmetic::power2::lemma2_to64();
        }
        r = r * 2;
        k = k + 1;
    }
    proof { if t < 16 { vstd::arithmetic::power2::lemma_pow2_strictly_increases(t as nat, 16); } vstd::arithmetic::power2::lemma2_to64(); }
    r
}

fn lea_aff_x(d: Gpr, m: Mem) -> (r: Option<Aff>)
    ensures r == lea_aff(d, m),
{
    if m.rip {
        None
    } else {
        let sc = m.scale as i64;
        let c = m.disp as i128;
        match m.base {
            Some(b) => match m.index {
                Some(x) => if eq_gpr(b, x) { Some(Aff { y: b, sy: 1 + sc, z: b, sz: 0, c }) } else { Some(Aff { y: b, sy: 1, z: x, sz: sc, c }) },
                None => Some(Aff { y: b, sy: 1, z: b, sz: 0, c }),
            },
            None => match m.index {
                Some(x) => Some(Aff { y: x, sy: sc, z: x, sz: 0, c }),
                None => Some(Aff { y: d, sy: 0, z: d, sz: 0, c }),
            },
        }
    }
}

pub fn aff_x(i: Instr) -> (r: Option<Aff>)
    ensures r == aff(i),
{
    match i {
        Instr::Mov { w: Width::W8, dst: Opnd::Reg(_), src: Opnd::Reg(y) } => Some(Aff { y, sy: 1, z: y, sz: 0, c: 0 }),
        Instr::Alu { op: Alu::Add, w: Width::W8, dst: Opnd::Reg(d), src: Opnd::Imm(k) } => Some(Aff { y: d, sy: 1, z: d, sz: 0, c: k as i128 }),
        Instr::Alu { op: Alu::Sub, w: Width::W8, dst: Opnd::Reg(d), src: Opnd::Imm(k) } => Some(Aff { y: d, sy: 1, z: d, sz: 0, c: -(k as i128) }),
        Instr::Alu { op: Alu::Add, w: Width::W8, dst: Opnd::Reg(d), src: Opnd::Reg(z) } => Some(Aff { y: d, sy: 1, z, sz: 1, c: 0 }),
        Instr::Alu { op: Alu::Sub, w: Width::W8, dst: Opnd::Reg(d), src: Opnd::Reg(z) } => Some(Aff { y: d, sy: 1, z, sz: -1, c: 0 }),
        Instr::Un { op: Unary::Inc, w: Width::W8, dst: Opnd::Reg(d) } => Some(Aff { y: d, sy: 1, z: d, sz: 0, c: 1 }),
        Instr::Un { op: Unary::Dec, w: Width::W8, dst: Opnd::Reg(d) } => Some(Aff { y: d, sy: 1, z: d, sz: 0, c: -1 }),
        Instr::Un { op: Unary::Neg, w: Width::W8, dst: Opnd::Reg(d) } => Some(Aff { y: d, sy: -1, z: d, sz: 0, c: 0 }),
        Instr::Lea { w: Width::W8, dst, m } => lea_aff_x(dst, m),
        Instr::Sh { op: Shift::Shl, w: Width::W8, dst: Opnd::Reg(d), count } => match cnt16_x(count) {
            Some(t) => Some(Aff { y: d, sy: p2s_x(t), z: d, sz: 0, c: 0 }),
            None => None,
        },
        Instr::Imul { w: Width::W8, src: Opnd::Reg(y), imm: Some(k), .. } => Some(Aff { y, sy: k, z: y, sz: 0, c: 0 }),
        _ => None,
    }
}

pub fn shr_t_x(i: Instr) -> (r: Option<u8>)
    ensures r == shr_t(i),
{
    match i {
        Instr::Sh { op: Shift::Shr, w: Width::W8, dst: Opnd::Reg(_), count } => match cnt16_x(count) {
            Some(t) => if t >= 1 { Some(t) } else { None },
            None => None,
        },
        _ => None,
    }
}

fn and_t_x(i: Instr) -> (r: Option<u8>)
    ensures r == and_t(i),
{
    match i {
        Instr::Alu { op: Alu::And, w, dst: Opnd::Reg(_), src: Opnd::Imm(k) } => if matches!(w, Width::W8 | Width::W4) {
            if k == -2 { Some(1) } else if k == -4 { Some(2) } else if k == -8 { Some(3) } else if k == -16 { Some(4) }
            else if k == -32 { Some(5) } else if k == -64 { Some(6) } else { None }
        } else {
            None
        },
        _ => None,
    }
}

fn plain_x(v: AbsVal) -> (r: bool)
    ensures r == plain(v),
{
    match v.kind { Kind::Num => true, Kind::Ptr(Region::Len(_)) => false, Kind::Ptr(_) => true, _ => false }
}

pub fn narrow_x(v: AbsVal) -> (r: bool)
    ensures r == narrow(v),
{
    -0x2_0000_0000_0000_0000i128 < v.range.lo && v.range.lo < 0x2_0000_0000_0000_0000i128 && v.range.lo <= v.range.hi
        && v.range.hi < v.range.lo + 0x1_0000_0000_0000_0000i128
}

fn is_ptr_x(v: AbsVal) -> (r: bool)
    ensures r == v.kind is Ptr,
{
    matches!(v.kind, Kind::Ptr(_))
}

fn cbound_x(c: i128) -> (r: bool)
    ensures r == cbound(c),
{
    -0x1_0000_0000_0000_0000_0000i128 < c && c < 0x1_0000_0000_0000_0000_0000i128
}

fn small_x(s: i64) -> (r: bool)
    ensures r == small(s),
{
    -0x1_0000 <= s && s <= 0x1_0000
}

/// `lin_lo` and `lin_hi` of a used source (0 when unused).
fn lin_x(s: i64, v: AbsVal) -> (r: (i128, i128))
    requires small(s), s != 0 ==> narrow(v),
    ensures
        r.0 == (if s == 0 { 0 } else { lin_lo(s, v) }), r.1 == (if s == 0 { 0 } else { lin_hi(s, v) }),
        -0x8_0000_0000_0000_0000_0000 < r.0 < 0x8_0000_0000_0000_0000_0000,
        -0x8_0000_0000_0000_0000_0000 < r.1 < 0x8_0000_0000_0000_0000_0000,
{
    if s == 0 {
        return (0, 0);
    }
    let (lo, hi) = (v.range.lo, v.range.hi);
    proof {
        assert(-0x4_0000_0000_0000_0000 < hi < 0x4_0000_0000_0000_0000);
        assert(-0x8_0000_0000_0000_0000_0000 < s * lo < 0x8_0000_0000_0000_0000_0000) by (nonlinear_arith)
            requires -0x1_0000 <= s <= 0x1_0000, -0x2_0000_0000_0000_0000 < lo < 0x2_0000_0000_0000_0000;
        assert(-0x8_0000_0000_0000_0000_0000 < s * hi < 0x8_0000_0000_0000_0000_0000) by (nonlinear_arith)
            requires -0x1_0000 <= s <= 0x1_0000, -0x4_0000_0000_0000_0000 < hi < 0x4_0000_0000_0000_0000;
    }
    let (a, b) = (s as i128 * lo, s as i128 * hi);
    if s >= 0 { (a, b) } else { (b, a) }
}

pub fn ex_x(a: &AbsState, b: &AbsState, d: Gpr, x: Aff) -> (r: bool)
    requires a.gpr@.len() == 16, b.gpr@.len() == 16,
    ensures r == ex(a@, b@, d, x),
{
    let vd = b.gpr[crate::infer_call::gx(d)];
    let vy = a.gpr[crate::infer_call::gx(x.y)];
    let vz = a.gpr[crate::infer_call::gx(x.z)];
    if !cbound_x(x.c) {
        return false;
    }
    let e1 = x.sz == 0 && x.sy == 1 && eq_kind(vd.kind, vy.kind) && (matches!(vd.kind, Kind::Num) || is_ptr_x(vd))
        && -0x2_0000_0000_0000_0000i128 < vy.range.lo && vy.range.lo < 0x2_0000_0000_0000_0000i128 && vd.range.lo == vy.range.lo + x.c;
    if e1 {
        return true;
    }
    ex2_x(vd, x, vy, vz)
}

pub fn ex2_x(vd: AbsVal, x: Aff, vy: AbsVal, vz: AbsVal) -> (r: bool)
    ensures r == ex2(vd, x, vy, vz),
{
    if !cbound_x(x.c) {
        return false;
    }
    if !(plain_x(vd) && (x.sy == 0 || (plain_x(vy) && narrow_x(vy))) && (x.sz == 0 || (plain_x(vz) && narrow_x(vz)))
        && small_x(x.sy) && small_x(x.sz)) {
        return false;
    }
    let py = x.sy != 0 && is_ptr_x(vy);
    let pz = x.sz != 0 && is_ptr_x(vz);
    let pd = is_ptr_x(vd);
    let bl = (!pd && !py && !pz) || (pd && x.sy == 1 && eq_kind(vy.kind, vd.kind) && !pz)
        || (pd && x.sz == 1 && eq_kind(vz.kind, vd.kind) && !py) || (!pd && x.sy as i128 + x.sz as i128 == 0 && py && eq_kind(vz.kind, vy.kind));
    if !bl {
        return false;
    }
    let (ly, hy) = lin_x(x.sy, vy);
    let (lz, hz) = lin_x(x.sz, vz);
    let mn = ly + lz + x.c;
    let mx = hy + hz + x.c;
    vd.range.lo <= mn && mx - 0x1_0000_0000_0000_0000i128 < vd.range.lo
}

pub fn lo_fact_x(x: Aff, lo: i128) -> (r: Fact)
    requires small(x.sy), small(x.sz), cbound(x.c), -0x2_0000_0000_0000_0000 < lo < 0x2_0000_0000_0000_0000,
    ensures r == lo_fact(x, lo as int),
{
    Fact { t0: Term { v: Var::G(x.y), a: -x.sy }, t1: Term { v: Var::G(x.z), a: -x.sz }, t2: Term { v: Var::G(x.y), a: 0 }, c: lo - x.c }
}

pub fn hi_fact_x(x: Aff, lo: i128) -> (r: Fact)
    requires small(x.sy), small(x.sz), cbound(x.c), -0x2_0000_0000_0000_0000 < lo < 0x2_0000_0000_0000_0000,
    ensures r == hi_fact(x, lo as int),
{
    Fact { t0: Term { v: Var::G(x.y), a: x.sy }, t1: Term { v: Var::G(x.z), a: x.sz }, t2: Term { v: Var::G(x.y), a: 0 },
        c: x.c - lo - 0x1_0000_0000_0000_0000i128 + 1 }
}

fn eq_term(p: Term, q: Term) -> (r: bool)
    ensures r == (p == q),
{
    eq_var(p.v, q.v) && p.a == q.a
}

pub fn has_f_x(a: &AbsState, g: Fact) -> (r: bool)
    ensures r == has_f(a@, g),
{
    let fs = &a.rel.facts;
    let mut k = 0;
    while k < fs.len()
        invariant k <= fs.len(), fs@ == a@.rel.facts,
            forall|q: int| 0 <= q < k ==> !(#[trigger] fs@[q].t0 == g.t0 && fs@[q].t1 == g.t1 && fs@[q].t2 == g.t2 && fs@[q].c >= g.c),
        decreases fs.len() - k,
    {
        let f = fs[k];
        if eq_term(f.t0, g.t0) && eq_term(f.t1, g.t1) && eq_term(f.t2, g.t2) && f.c >= g.c {
            return true;
        }
        k += 1;
    }
    false
}

/// `exr`'s structure and its window bounds (`None`: the structure fails).
pub fn wins_x(a: &AbsState, b: &AbsState, d: Gpr, x: Aff) -> (r: Option<(bool, bool)>)
    requires a.gpr@.len() == 16, b.gpr@.len() == 16,
    ensures ({
        let (vd, vy, vz) = (b@.gpr[gi(d)], a@.gpr[gi(x.y)], a@.gpr[gi(x.z)]);
        let lo = vd.range.lo as int;
        match r {
            None => !(ex2s(vd, x, vy, vz) && -0x2_0000_0000_0000_0000 < lo < 0x2_0000_0000_0000_0000),
            Some((wl, wh)) => ex2s(vd, x, vy, vz) && -0x2_0000_0000_0000_0000 < lo < 0x2_0000_0000_0000_0000
                && wl == (lo <= (if x.sy == 0 { 0 } else { lin_lo(x.sy, vy) }) + (if x.sz == 0 { 0 } else { lin_lo(x.sz, vz) }) + x.c)
                && wh == ((if x.sy == 0 { 0 } else { lin_hi(x.sy, vy) }) + (if x.sz == 0 { 0 } else { lin_hi(x.sz, vz) }) + x.c < lo + two64()),
        }
    }),
{
    let vd = b.gpr[crate::infer_call::gx(d)];
    let vy = a.gpr[crate::infer_call::gx(x.y)];
    let vz = a.gpr[crate::infer_call::gx(x.z)];
    let lo = vd.range.lo;
    if !cbound_x(x.c) || !(-0x2_0000_0000_0000_0000i128 < lo && lo < 0x2_0000_0000_0000_0000i128) {
        return None;
    }
    if !(plain_x(vd) && (x.sy == 0 || (plain_x(vy) && narrow_x(vy))) && (x.sz == 0 || (plain_x(vz) && narrow_x(vz)))
        && small_x(x.sy) && small_x(x.sz)) {
        return None;
    }
    let py = x.sy != 0 && is_ptr_x(vy);
    let pz = x.sz != 0 && is_ptr_x(vz);
    let pd = is_ptr_x(vd);
    let bl = (!pd && !py && !pz) || (pd && x.sy == 1 && eq_kind(vy.kind, vd.kind) && !pz)
        || (pd && x.sz == 1 && eq_kind(vz.kind, vd.kind) && !py) || (!pd && x.sy as i128 + x.sz as i128 == 0 && py && eq_kind(vz.kind, vy.kind));
    if !bl {
        return None;
    }
    let (ly, hy) = lin_x(x.sy, vy);
    let (lz, hz) = lin_x(x.sz, vz);
    Some((lo <= ly + lz + x.c, hy + hz + x.c - 0x1_0000_0000_0000_0000i128 < lo))
}

pub fn exr_x(a: &AbsState, b: &AbsState, d: Gpr, x: Aff) -> (r: bool)
    requires a.gpr@.len() == 16, b.gpr@.len() == 16,
    ensures r == exr(a@, b@, d, x),
{
    let (wl, wh) = match wins_x(a, b, d, x) { Some(w) => w, None => return false };
    let lo = b.gpr[crate::infer_call::gx(d)].range.lo;
    (wl || has_f_x(a, lo_fact_x(x, lo))) && (wh || has_f_x(a, hi_fact_x(x, lo)))
}

pub fn uv_x(v: AbsVal) -> (r: bool)
    ensures r == uv(v),
{
    eq_kind(v.kind, Kind::Num) && 0 <= v.range.lo && v.range.hi <= 0xffff_ffff_ffff_ffff
}

pub fn upd_x(i: Instr, a: &AbsState, b: &AbsState, d: Gpr) -> (r: Option<Upd>)
    requires a.gpr@.len() == 16, b.gpr@.len() == 16,
    ensures r == upd(i, a@, b@, d),
{
    match aff_x(i) {
        Some(x) => if eq_gpr(x.y, d) && x.sz == 0 && x.sy > 0 && ex_x(a, b, d, x) {
            Some(Upd { ms: x.sy as i128, p: 1, ql: -x.c, qh: -x.c })
        } else {
            None
        },
        None => match shr_t_x(i) {
            Some(t) => if uv_x(a.gpr[crate::infer_call::gx(d)]) && uv_x(b.gpr[crate::infer_call::gx(d)]) {
                let p = p2s_x(t) as i128;
                Some(Upd { ms: 1, p, ql: 0, qh: p - 1 })
            } else {
                None
            },
            None => None,
        },
    }
}

fn on_x(t: Term, d: Gpr) -> (r: bool)
    ensures r == on(t, d),
{
    t.a != 0 && eq_var(t.v, Var::G(d))
}

/// `rw_a`, when it is small.
fn rw_a_x(t: Term, d: Gpr, u: Upd) -> (r: Option<i64>)
    requires small(t.a), upd_wf(u),
    ensures r matches Some(v) ==> v as int == rw_a(t, d, u), r is None <==> !smi(rw_a(t, d, u)),
{
    proof {
        assert(-0x1_0000_0000 <= t.a * u.p <= 0x1_0000_0000) by (nonlinear_arith) requires small(t.a), 0 < u.p <= 0x1_0000;
        assert(-0x1_0000_0000 <= t.a * u.ms <= 0x1_0000_0000) by (nonlinear_arith) requires small(t.a), 0 < u.ms <= 0x1_0000;
    }
    let v = if on_x(t, d) { t.a as i128 * u.p } else { t.a as i128 * u.ms };
    if -0x1_0000 <= v && v <= 0x1_0000 { Some(v as i64) } else { None }
}

pub fn rw_x(g: Fact, d: Gpr, u: Upd) -> (r: Option<Fact>)
    ensures r == rw(g, d, u),
{
    if !(fact_wf_x(g) && 0 < u.ms && u.ms <= 0x1_0000 && 0 < u.p && u.p <= 0x1_0000 && cbound_x(u.ql) && cbound_x(u.qh)) {
        return None;
    }
    let (o0, o1, o2) = (on_x(g.t0, d), on_x(g.t1, d), on_x(g.t2, d));
    if !((o0 && !o1 && !o2) || (!o0 && o1 && !o2) || (!o0 && !o1 && o2)) {
        return None;
    }
    let a0 = match rw_a_x(g.t0, d, u) { Some(v) => v, None => return None };
    let a1 = match rw_a_x(g.t1, d, u) { Some(v) => v, None => return None };
    let a2 = match rw_a_x(g.t2, d, u) { Some(v) => v, None => return None };
    let k: i64 = if o0 { g.t0.a } else if o1 { g.t1.a } else { g.t2.a };
    let q = if k > 0 { u.ql } else { u.qh };
    proof {
        assert(-0x40_0000_0000_0000_0000_0000 < u.ms * g.c < 0x40_0000_0000_0000_0000_0000) by (nonlinear_arith)
            requires 0 < u.ms <= 0x1_0000, -0x40_0000_0000_0000_0000 < g.c < 0x40_0000_0000_0000_0000;
        assert(-0x2_0000_0000_0000_0000_0000_0000 <= k * q <= 0x2_0000_0000_0000_0000_0000_0000) by (nonlinear_arith)
            requires -0x1_0000 <= k <= 0x1_0000, cbound(q);
    }
    let c = u.ms * g.c + k as i128 * q;
    Some(Fact { t0: Term { v: g.t0.v, a: a0 }, t1: Term { v: g.t1.v, a: a1 }, t2: Term { v: g.t2.v, a: a2 }, c })
}

/// `keep_v` under `kill_alu(i)`.
fn keep_v_x(a: &AbsState, b: &AbsState, kd: Option<Gpr>, v: Var, Ghost(i): Ghost<Instr>) -> (r: bool)
    requires kd == wd(i), a.gpr@.len() == 16, b.gpr@.len() == 16,
    ensures r == keep_v(a@, b@, kill_alu(i), v),
{
    let k = match kd { Some(d) => eq_var(v, Var::G(d)), None => false };
    !k && compat_x(&a.gpr, &a.stk, &b.gpr, &b.stk, v)
}

fn keep_f_x(a: &AbsState, b: &AbsState, kd: Option<Gpr>, x: Fact, Ghost(i): Ghost<Instr>) -> (r: bool)
    requires kd == wd(i), a.gpr@.len() == 16, b.gpr@.len() == 16,
    ensures r == keep_f(a@, b@, kill_alu(i), x),
{
    (x.t0.a == 0 || keep_v_x(a, b, kd, x.t0.v, Ghost(i))) && (x.t1.a == 0 || keep_v_x(a, b, kd, x.t1.v, Ghost(i)))
        && (x.t2.a == 0 || keep_v_x(a, b, kd, x.t2.v, Ghost(i)))
}

fn kept_x(i: Instr, a: &AbsState, b: &AbsState) -> (r: NumRel)
    requires a.gpr@.len() == 16, b.gpr@.len() == 16,
    ensures r@ == kept(a@, b@, kill_alu(i)),
{
    let kd = wd_x(i);
    let ghost kl = kill_alu(i);
    let mut facts: Vec<Fact> = Vec::new();
    let mut j = 0;
    while j < a.rel.facts.len()
        invariant
            j <= a.rel.facts@.len(), a.gpr@.len() == 16, b.gpr@.len() == 16, kd == wd(i), kl == kill_alu(i),
            facts@ == a@.rel.facts.take(j as int).filter(|x: Fact| keep_f(a@, b@, kl, x)),
        decreases a.rel.facts.len() - j,
    {
        let x = a.rel.facts[j];
        if keep_f_x(a, b, kd, x, Ghost(i)) {
            facts.push(x);
        }
        proof {
            reveal(Seq::filter);
            assert(a@.rel.facts.take(j as int + 1).drop_last() =~= a@.rel.facts.take(j as int));
            assert(a@.rel.facts.take(j as int + 1).last() == x);
        }
        j += 1;
    }
    proof { assert(a@.rel.facts.take(a.rel.facts@.len() as int) =~= a@.rel.facts); }
    let mut cong: Vec<Cong> = Vec::new();
    let mut j = 0;
    while j < a.rel.cong.len()
        invariant
            j <= a.rel.cong@.len(), a.gpr@.len() == 16, b.gpr@.len() == 16, kd == wd(i), kl == kill_alu(i),
            cong@ == a@.rel.cong.take(j as int).filter(|c: Cong| keep_v(a@, b@, kl, c.v)),
        decreases a.rel.cong.len() - j,
    {
        let c = a.rel.cong[j];
        if keep_v_x(a, b, kd, c.v, Ghost(i)) {
            cong.push(c);
        }
        proof {
            reveal(Seq::filter);
            assert(a@.rel.cong.take(j as int + 1).drop_last() =~= a@.rel.cong.take(j as int));
            assert(a@.rel.cong.take(j as int + 1).last() == c);
        }
        j += 1;
    }
    proof { assert(a@.rel.cong.take(a.rel.cong@.len() as int) =~= a@.rel.cong); }
    NumRel { facts, cong }
}

fn rws_x(i: Instr, a: &AbsState, b: &AbsState, d: Gpr, u: Upd) -> (r: Vec<Fact>)
    requires a.gpr@.len() == 16, b.gpr@.len() == 16,
    ensures r@ == rws_u(a@, b@, i, d, u),
{
    let kd = wd_x(i);
    let ghost p = |g: Fact| rw_ok(a@, b@, i, d, u, g);
    let ghost m = |g: Fact| rw(g, d, u)->Some_0;
    let mut out: Vec<Fact> = Vec::new();
    let mut j = 0;
    while j < a.rel.facts.len()
        invariant
            j <= a.rel.facts@.len(), a.gpr@.len() == 16, b.gpr@.len() == 16, kd == wd(i),
            p == (|g: Fact| rw_ok(a@, b@, i, d, u, g)), m == (|g: Fact| rw(g, d, u)->Some_0),
            out@ == a@.rel.facts.take(j as int).filter(p).map_values(m),
        decreases a.rel.facts.len() - j,
    {
        let g = a.rel.facts[j];
        let ghost before = a@.rel.facts.take(j as int).filter(p);
        let r = rw_x(g, d, u);
        if let Some(h) = r {
            if (g.t0.a == 0 || on_x(g.t0, d) || keep_v_x(a, b, kd, g.t0.v, Ghost(i)))
                && (g.t1.a == 0 || on_x(g.t1, d) || keep_v_x(a, b, kd, g.t1.v, Ghost(i)))
                && (g.t2.a == 0 || on_x(g.t2, d) || keep_v_x(a, b, kd, g.t2.v, Ghost(i))) {
                proof { assert(before.push(g).map_values(m) =~= before.map_values(m).push(h)); }
                out.push(h);
            }
        }
        proof {
            reveal(Seq::filter);
            assert(a@.rel.facts.take(j as int + 1).drop_last() =~= a@.rel.facts.take(j as int));
            assert(a@.rel.facts.take(j as int + 1).last() == g);
        }
        j += 1;
    }
    proof { assert(a@.rel.facts.take(a.rel.facts@.len() as int) =~= a@.rel.facts); }
    out
}

fn gen_eq_x(i: Instr, a: &AbsState, b: &AbsState, d: Gpr, out: &mut Vec<Fact>)
    requires a.gpr@.len() == 16, b.gpr@.len() == 16,
    ensures final(out)@ == old(out)@ + gen_eq(i, a@, b@, d),
{
    let kd = wd_x(i);
    if let Some(x) = aff_x(i) {
        if (x.sy == 0 || keep_v_x(a, b, kd, Var::G(x.y), Ghost(i))) && (x.sz == 0 || keep_v_x(a, b, kd, Var::G(x.z), Ghost(i)))
            && small_x(x.sy) && small_x(x.sz) && ex_x(a, b, d, x) {
            let ghost o = out@;
            out.push(Fact { t0: Term { v: Var::G(d), a: 1 }, t1: Term { v: Var::G(x.y), a: -x.sy }, t2: Term { v: Var::G(x.z), a: -x.sz }, c: -x.c });
            out.push(Fact { t0: Term { v: Var::G(d), a: -1 }, t1: Term { v: Var::G(x.y), a: x.sy }, t2: Term { v: Var::G(x.z), a: x.sz }, c: x.c });
            proof { assert(out@ =~= o + eq_aff(d, x)); }
            return;
        }
    }
    proof { assert(old(out)@ + gen_eq(i, a@, b@, d) =~= old(out)@); }
}

fn const_x(b: &AbsState, d: Gpr, facts: &mut Vec<Fact>, cong: &mut Vec<Cong>)
    requires b.gpr@.len() == 16,
    ensures final(facts)@ == old(facts)@ + const_facts(b@, d), final(cong)@ == old(cong)@ + const_cong(b@, d),
{
    let v = b.gpr[crate::infer_call::gx(d)];
    let ghost f0 = facts@;
    let ghost c0 = cong@;
    if matches!(v.kind, Kind::Num) && v.range.lo == v.range.hi && cbound_x(v.range.lo) {
        let lo = v.range.lo;
        facts.push(Fact { t0: Term { v: Var::G(d), a: 1 }, t1: Term { v: Var::G(d), a: 0 }, t2: Term { v: Var::G(d), a: 0 }, c: -lo });
        facts.push(Fact { t0: Term { v: Var::G(d), a: -1 }, t1: Term { v: Var::G(d), a: 0 }, t2: Term { v: Var::G(d), a: 0 }, c: lo });
        let r = emod_x(lo, 64);
        cong.push(Cong { v: Var::G(d), t: 6, r });
        proof { assert(facts@ =~= f0 + const_facts(b@, d)); assert(cong@ =~= c0 + const_cong(b@, d)); }
    } else {
        proof { assert(f0 + const_facts(b@, d) =~= f0); assert(c0 + const_cong(b@, d) =~= c0); }
    }
}

/// `v mod p` (Euclidean).
fn emod_x(v: i128, p: u8) -> (r: u8)
    requires 1 <= p <= 64,
    ensures r as int == (v as int) % (p as int), r < p,
{
    if v >= 0 {
        ((v as u128) % (p as u128)) as u8
    } else {
        let w = (-(v + 1)) as u128 + 1;
        let q = (w % (p as u128)) as u8;
        proof {
            let (pi, wi) = (p as int, w as int);
            assert(wi == -v);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(wi, pi);
            let k = wi / pi;
            if q == 0 {
                assert(v == pi * (-k) + 0) by (nonlinear_arith) requires wi == pi * k + 0, v == -wi;
                vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(-k, 0, pi);
                vstd::arithmetic::div_mod::lemma_small_mod(0, pi as nat);
            } else {
                assert(v == pi * (-k - 1) + (pi - q)) by (nonlinear_arith) requires wi == pi * k + q, v == -wi;
                vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(-k - 1, pi - q, pi);
                vstd::arithmetic::div_mod::lemma_small_mod((pi - q) as nat, pi as nat);
            }
        }
        if q == 0 { 0 } else { p - q }
    }
}

fn tz6_x(s: i64) -> (r: u8)
    ensures r as nat == tz6(s as int),
{
    let n: u64 = if s < 0 { (-(s as i128)) as u64 } else { s as u64 };
    if n % 64 == 0 { 6 } else if n % 32 == 0 { 5 } else if n % 16 == 0 { 4 } else if n % 8 == 0 { 3 }
    else if n % 4 == 0 { 2 } else if n % 2 == 0 { 1 } else { 0 }
}

fn ct_x(cs: &Vec<Cong>, s: i64, y: Gpr) -> (r: (u8, i128))
    ensures r.0 as nat == ct(cs@, s, y).0, r.1 as int == ct(cs@, s, y).1, r.0 <= 6,
        -0x100_0000_0000_0000_0000 < r.1 < 0x100_0000_0000_0000_0000,
{
    let u = tz6_x(s);
    match cong_at_x(cs, Var::G(y)) {
        Some(c) => if c.t <= 6 {
            let t = if c.t + u > 6 { 6 } else { c.t + u };
            proof {
                assert(-0x100_0000_0000_0000_0000 < s * c.r < 0x100_0000_0000_0000_0000) by (nonlinear_arith)
                    requires i64::MIN <= s <= i64::MAX, 0 <= c.r <= 255;
            }
            (t, s as i128 * c.r as i128)
        } else {
            (u, 0)
        },
        None => (u, 0),
    }
}

fn gen_cong_x(i: Instr, a: &AbsState, b: &AbsState, d: Gpr, out: &mut Vec<Cong>)
    requires a.gpr@.len() == 16, b.gpr@.len() == 16,
    ensures final(out)@ == old(out)@ + gen_cong(i, a@, b@, d),
{
    let ghost o = out@;
    let ghost c1 = match aff(i) {
        Some(x) => if ex(a@, b@, d, x) { aff_cong(a@.rel.cong, d, x) } else { seq![] },
        None => seq![],
    };
    if let Some(x) = aff_x(i) {
        if ex_x(a, b, d, x) {
            let (ty, ry) = ct_x(&a.rel.cong, x.sy, x.y);
            let (tz, rz) = ct_x(&a.rel.cong, x.sz, x.z);
            let t = if ty < tz { ty } else { tz };
            if t > 0 {
                proof { vstd::arithmetic::power2::lemma2_to64(); }
                let p = crate::rel_x::p2_x(t);
                let r = emod_x(ry + rz + x.c, p);
                out.push(Cong { v: Var::G(d), t, r });
            }
        }
    }
    proof { assert(out@ =~= o + c1); }
    let ghost o1 = out@;
    if let Some(t) = and_t_x(i) {
        let vd = b.gpr[crate::infer_call::gx(d)];
        let pu = match vd.kind { Kind::Ptr(Region::Len(_)) => true, Kind::Ptr(_) => false, _ => true };
        if pu {
            out.push(Cong { v: Var::G(d), t, r: 0 });
        }
    }
    proof {
        let c2 = match and_t(i) {
            Some(t) => if pure(b@.gpr[gi(d)]) { seq![Cong { v: Var::G(d), t, r: 0 }] } else { seq![] },
            None => seq![],
        };
        assert(out@ =~= o1 + c2);
        assert(gen_cong(i, a@, b@, d) == c1 + c2);
        assert(out@ =~= o + gen_cong(i, a@, b@, d));
    }
}

/// `rel_post_alu`.
pub fn rel_post_alu_x(i: Instr, a: &AbsState, b: &AbsState) -> (r: NumRel)
    requires a.gpr@.len() == 16,
    ensures r@ == rel_post_alu(i, a@, b@),
{
    if b.gpr.len() != 16 {
        let r = NumRel { facts: Vec::new(), cong: Vec::new() };
        proof { assert(r@.facts =~= rel_none().facts); assert(r@.cong =~= rel_none().cong); }
        return r;
    }
    let k = kept_x(i, a, b);
    match wd_x(i) {
        None => k,
        Some(d) => {
            let NumRel { mut facts, mut cong } = k;
            if let Some(u) = upd_x(i, a, b, d) {
                let mut rf = rws_x(i, a, b, d, u);
                facts.append(&mut rf);
            } else {
                proof { assert(facts@ + rws(a@, b@, i, d) =~= facts@); }
            }
            gen_eq_x(i, a, b, d, &mut facts);
            gen_cong_x(i, a, b, d, &mut cong);
            const_x(b, d, &mut facts, &mut cong);
            NumRel { facts, cong }
        },
    }
}

} // verus!

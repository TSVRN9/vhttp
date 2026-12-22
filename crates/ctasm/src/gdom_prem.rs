//! CT-ASM GDOM (docs/design/ct-asm.md §16.3): an edge's premises, the one place the instruction's effect enters.
//! Each part is one lemma's obligation (`gdom_sound::GdomProof`).
//! - `p_pre` (L4): the entry's facts and congruences over `Pre`.
//! - `p_frame` (L6): `Post(v) = Pre(v)` for every variable the instruction leaves (`gkill`) that keeps its meaning, or
//!   that goes from `Len(k)` to a number with no renormalisation (`len_keep`).
//! - `p_xfer` (L5): `Post(d) = sy·Pre(y) + sz·Pre(z) + c` for an exact affine effect (`rel_alu::ex`), spills and
//!   reloads, `rep`'s `rdi`/`rsi` updates, and a slot added to a register (`slot_sum`).
//! - `p_edge` (L7): a `jcc`'s compare outcome (and `cmovcc`'s), an `add`'s or `sub`'s carry (C1), and `ne_lin`, the
//!   `!=` an edge gives (j2's input).
//! - `p_bound` (L8): each variable's window as facts, before (from `a`) and after (from `b`), with view-length links;
//!   `p_link`, the seed's scaled length links (C5).
//! - `p_rem` (L9): `and $2^q-1` remainders, `shr`'s quotient, and the affine value mod 2^64.
use crate::rel::Var;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::gdom::*;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_ctl::{rel_of, Rel};
#[cfg(verus_keep_ghost)]
use crate::judge_mem::Env;
#[cfg(verus_keep_ghost)]
use crate::rel::var_av;
#[cfg(verus_keep_ghost)]
use crate::rel_alu::{aff, alu_cls, ex, ex2, exr, gi, kill_alu, narrow, shr_t, wd, Aff};
#[cfg(verus_keep_ghost)]
use crate::rel_keep::{kcls, kill_keep};
#[cfg(verus_keep_ghost)]
use crate::rel_mem::{eq_mem, keep_v, kill_mem, mem_cls, reload};
#[cfg(verus_keep_ghost)]
use crate::rel_ref::{cmov_pair, cmp_vars, uv, uvl, weak};
#[cfg(verus_keep_ghost)]
use crate::seed::{ArgView, Loc, ViewLen};
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::{slot_at, two64};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

verus! {

/// `p·1 + q·(-1) + c` as one term list (`p - q`).
pub open spec fn d2(p: EV, q: EV) -> Seq<(EV, int)> { seq![(p, 1int), (q, -1int)] }

/// `x == 0` as an equality premise.
pub open spec fn eq0(ts: Seq<(EV, int)>, c: int) -> LF<EV> { LF { ts, c } }

// ---- the variables ----

/// The variables an edge's frame and bounds range over: the 16 GPRs, `a`'s named stack slots, the view lengths.
pub open spec fn gvars(a: AbsSt) -> Seq<Var> {
    Seq::new(16, |k: int| Var::G(crate::decode_core::gpr_of(k as u8)))
        + a.stk.map_values(|p: (i128, AbsVal)| Var::S(p.0))
        + Seq::new(a.lens.len(), |k: int| Var::L(k as u64))
}

/// The variables `i` may write (every one for an instruction no class covers).
pub open spec fn gkill(e: Env, i: Instr, pc: u64, n: nat, a: AbsSt) -> spec_fn(Var) -> bool {
    let next = (pc + n) as u64;
    match i {
        Instr::Jcc { .. } => |v: Var| false,
        Instr::Cmov { dst, .. } => |v: Var| v == Var::G(dst),
        _ => if mem_cls(i) { kill_mem(e, i, next, a) } else if alu_cls(i) { kill_alu(i) }
            else if kcls(i) { kill_keep(e, i, next, a) } else { |v: Var| !(v is L) },
    }
}

// ---- L4: the entry's facts ----

pub open spec fn p_pre(ga: GRelS) -> Prem {
    Prem { pi: ga.fs.map_values(|f: LF<Var>| lpre(f)), pe: seq![], pc: ga.cs.map_values(|c: LC<Var>| cpre(c)) }
}

// ---- L6: the frame ----

/// `|z| < 2^96`: sums of three such bounds fit an `i128`.
pub open spec fn sm96(z: i128) -> bool { -0x1_0000_0000_0000_0000_0000_0000i128 < z < 0x1_0000_0000_0000_0000_0000_0000i128 }

/// LENREL2: register `v` goes from `Len(k)` (representative `len_k + o`, `o` in `x`'s window) to a number (`y`'s
/// window) with no renormalisation: both representatives are congruent to the register mod 2^64, and `len_k`'s range
/// with the two windows keeps them under 2^64 apart, so they are equal.
pub open spec fn len_num(a: AbsSt, b: AbsSt, v: Var) -> bool {
    match v {
        Var::G(r) => {
            let (x, y) = (a.gpr[gi(r)], b.gpr[gi(r)]);
            match x.kind {
                Kind::Ptr(Region::Len(k)) => {
                    let l = a.lens[k as int];
                    &&& k < a.lens.len() && y.kind is Num
                    &&& sm96(l.0) && sm96(l.1) && sm96(x.range.lo) && sm96(x.range.hi) && sm96(y.range.lo) && sm96(y.range.hi)
                    &&& x.range.hi - x.range.lo < two64() && y.range.hi - y.range.lo < two64()
                    &&& l.1 + x.range.hi - y.range.lo < two64() && y.range.hi - l.0 - x.range.lo < two64()
                },
                _ => false,
            }
        },
        _ => false,
    }
}

/// L6's second case: a register the instruction leaves that `len_num` relates.
pub open spec fn len_keep(a: AbsSt, b: AbsSt, kill: spec_fn(Var) -> bool, v: Var) -> bool { !kill(v) && len_num(a, b, v) }

/// A variable the frame keeps: `i` does not write it and its window, of one kind, widens (`keep_v`) or narrows (the
/// new window inside the old: a compare's refinement). Either way one window holds the other, below `2^64` wide, so
/// the same raw value means the same number in both.
pub open spec fn gkeep(a: AbsSt, b: AbsSt, k: spec_fn(Var) -> bool, v: Var) -> bool {
    keep_v(a, b, k, v) || (!k(v) && crate::rel::compat(b.gpr, b.stk, a.gpr, a.stk, v))
}

pub open spec fn p_frame(e: Env, i: Instr, pc: u64, n: nat, a: AbsSt, b: AbsSt) -> Prem {
    let k = gkill(e, i, pc, n, a);
    Prem {
        pi: seq![],
        pe: gvars(a).filter(|v: Var| gkeep(a, b, k, v) || len_keep(a, b, k, v)).map_values(|v: Var| eq0(d2(EV::Post(v), EV::Pre(v)), 0)),
        pc: seq![],
    }
}

// ---- L5: exact effects ----

/// `Post(d) - sy·Pre(y) - sz·Pre(z) - c == 0`.
pub open spec fn aff_eq(d: Gpr, x: Aff) -> LF<EV> {
    eq0(seq![(EV::Post(Var::G(d)), 1int), (EV::Pre(Var::G(x.y)), -(x.sy as int)), (EV::Pre(Var::G(x.z)), -(x.sz as int))], -(x.c as int))
}

/// `rep`'s update of `r` by `rcx` elements of `w` bytes, when exact.
pub open spec fn rep_eq(a: AbsSt, b: AbsSt, r: Gpr, w: Width) -> Seq<LF<EV>> {
    let x = Aff { y: r, sy: 1, z: Gpr::Rcx, sz: width_bytes(w) as i64, c: 0 };
    if ex(a, b, r, x) { seq![aff_eq(r, x)] } else { seq![] }
}

/// ADD-SLOT: 64-bit `add m, d` or `sub m, d` with `m` a slot `stk` names, exactly (SDM ADD, SUB): `Post(d) = Pre(d) ±
/// Pre(S(o))`, when the windows keep the sum in `d`'s new one (`rel_alu::ex2`): LLVM adds a spilled base to an offset.
pub open spec fn slot_sum(e: Env, i: Instr, next: u64, a: AbsSt, b: AbsSt) -> Seq<LF<EV>> {
    match i {
        Instr::Alu { op, w: Width::W8, dst: Opnd::Reg(d), src: Opnd::Mem(m) } => if op == Alu::Add || op == Alu::Sub {
            let sz: i64 = if op == Alu::Add { 1 } else { -1i64 };
            match (reload(e, a, m, next, d), slot_at(a.stk, reload_o(e, a, m, next, d))) {
                (Some((_, Var::S(o))), Some(v)) => if ex2(b.gpr[gi(d)], Aff { y: d, sy: 1, z: d, sz, c: 0 }, a.gpr[gi(d)], v) {
                    seq![eq0(seq![(EV::Post(Var::G(d)), 1int), (EV::Pre(Var::G(d)), -1int), (EV::Pre(Var::S(o)), -(sz as int))], 0)]
                } else { seq![] },
                _ => seq![],
            }
        } else { seq![] },
        _ => seq![],
    }
}

/// The offset of the slot `reload` names.
pub open spec fn reload_o(e: Env, a: AbsSt, m: Mem, next: u64, d: Gpr) -> int {
    match reload(e, a, m, next, d) { Some((_, Var::S(o))) => o as int, _ => 0 }
}

pub open spec fn p_xfer(e: Env, i: Instr, pc: u64, n: nat, a: AbsSt, b: AbsSt) -> Prem {
    let x1 = match (wd(i), aff(i)) {
        (Some(d), Some(x)) => if ex(a, b, d, x) || exr(a, b, d, x) { seq![aff_eq(d, x)] } else { seq![] },
        _ => seq![],
    };
    let x2 = match eq_mem(e, i, (pc + n) as u64, a) {
        Some((d, x)) => if var_av(b.gpr, b.stk, d) == var_av(a.gpr, a.stk, x) { seq![eq0(d2(EV::Post(d), EV::Pre(x)), 0)] } else { seq![] },
        None => seq![],
    };
    let x3 = match i {
        Instr::RepMovs { w } => rep_eq(a, b, Gpr::Rdi, w) + rep_eq(a, b, Gpr::Rsi, w),
        Instr::RepStos { w } => rep_eq(a, b, Gpr::Rdi, w),
        _ => seq![],
    };
    Prem { pi: seq![], pe: x1 + x2 + x3 + slot_sum(e, i, (pc + n) as u64, a, b), pc: seq![] }
}

// ---- L7: the edge ----

/// `p r q` over `Post` (the `rel_ref::rel_facts` shapes).
pub open spec fn rel_lf(r: Rel, p: Var, q: Var) -> Seq<LF<EV>> {
    let (pp, qq) = (EV::Post(p), EV::Post(q));
    match r {
        Rel::Lt => seq![LF { ts: d2(pp, qq), c: 1 }],
        Rel::Le => seq![LF { ts: d2(pp, qq), c: 0 }],
        Rel::Gt => seq![LF { ts: d2(qq, pp), c: 1 }],
        Rel::Ge => seq![LF { ts: d2(qq, pp), c: 0 }],
        Rel::Eq => seq![LF { ts: d2(pp, qq), c: 0 }, LF { ts: d2(qq, pp), c: 0 }],
        _ => seq![],
    }
}

/// The relation edge `j` of `jcc c, t` at `pc` gives (`None` when the target is the fall-through).
pub open spec fn jrel(i: Instr, pc: u64, n: nat, j: int) -> Option<Rel> {
    match i {
        Instr::Jcc { c, t } => if pc + n >= two64() || t == (pc + n) as u64 { None } else { Some(rel_of(c, j == 0)) },
        _ => None,
    }
}

/// The single register a `test x, x` or an ALU result set the flags from (64-bit).
pub open spec fn zvar(c: Option<CmpFact>) -> Option<Gpr> {
    match c {
        Some(CmpFact::Test { w: Width::W8, a: x }) => Some(x),
        Some(CmpFact::Res { w: Width::W8, a: x }) => Some(x),
        Some(CmpFact::Car { a: x, .. }) => Some(x),
        _ => None,
    }
}

/// C1: a carry fact's CF on an edge whose relation is `Lt` (CF set: `jb` taken, `jae` not) or `Ge` (CF clear), over
/// `Post` (SDM ADD, SUB): after `add x, o`, `x < o` or `x >= o`; after `sub x, o`, `x + o >= 2^64` or `x + o < 2^64`.
/// `ax·x + ay·o + c <= 0`, an immediate `o` read as its 64-bit value.
pub open spec fn car_lf(r: Rel, x: Gpr, o: Opnd, sub: bool) -> Seq<LF<EV>> {
    let lt = r is Lt;
    let ax: int = if lt != sub { 1 } else { -1 };
    let ay: int = if sub { ax } else { -ax };
    let c: int = if sub { if lt { two64() } else { 1 - two64() } } else { if lt { 1 } else { 0 } };
    if !(r is Lt || r is Ge) {
        seq![]
    } else {
        match o {
            Opnd::Reg(y) => seq![LF { ts: seq![(EV::Post(Var::G(x)), ax), (EV::Post(Var::G(y)), ay)], c }],
            Opnd::Imm(k) => seq![LF { ts: seq![(EV::Post(Var::G(x)), ax)], c: if ay == 1 { c + k as int % two64() } else { c - k as int % two64() } }],
            _ => seq![],
        }
    }
}

/// CAR-LEN: `v` is a view's length less `k` (`sub $k, x` of a length: `len - k`, not `uvl` as it may be negative).
pub open spec fn len_less(v: AbsVal, o: Opnd, sub: bool) -> bool {
    sub && crate::judge_mem::is_len(v) && (o matches Opnd::Imm(k) && k >= 0 && v.range.lo == -k && v.range.hi == -k)
}

/// CAR-LEN: after `sub $k, x` of a length, no borrow (`Ge`) says `len - k >= 0`, a borrow (`Lt`) `len - k <= -1`.
pub open spec fn car_len_lf(r: Rel, x: Gpr) -> Seq<LF<EV>> {
    match r {
        Rel::Lt => seq![LF { ts: seq![(EV::Post(Var::G(x)), 1int)], c: 1 }],
        Rel::Ge => seq![LF { ts: seq![(EV::Post(Var::G(x)), -1int)], c: 0 }],
        _ => seq![],
    }
}

/// C1: edge `j`'s carry facts, when the result and a register operand read their unsigned values (`uvl`); CAR-LEN's
/// when the result is a length less an immediate.
pub open spec fn p_car(i: Instr, pc: u64, n: nat, a: AbsSt, j: int, b: AbsSt) -> Seq<LF<EV>> {
    match (jrel(i, pc, n, j), a.cmp) {
        (Some(r), Some(CmpFact::Car { a: x, b: o, sub })) => {
            let ok = match o { Opnd::Reg(y) => uvl(b.gpr[gi(y)]), _ => true };
            if uvl(b.gpr[gi(x)]) && ok { car_lf(r, x, o, sub) } else if len_less(b.gpr[gi(x)], o, sub) { car_len_lf(r, x) } else { seq![] }
        },
        _ => seq![],
    }
}

/// L7-IMM: a `w`-wide compare reads `v`'s value itself: an unsigned window below `2^w` (at 64 bits also a length
/// plus an offset, `uvl`).
pub open spec fn fits_w(v: AbsVal, w: Width) -> bool {
    w != Width::W16 && if w == Width::W8 { uvl(v) } else { uv(v) && v.range.hi < crate::sem_core::wmod(w) }
}

/// `x r k` over `Post`.
pub open spec fn imm_lf(r: Rel, x: Gpr, k: int) -> Seq<LF<EV>> {
    let (xx, nx) = (seq![(EV::Pre(Var::G(x)), 1int)], seq![(EV::Pre(Var::G(x)), -1int)]);
    match r {
        Rel::Lt => seq![LF { ts: xx, c: 1 - k }],
        Rel::Le => seq![LF { ts: xx, c: -k }],
        Rel::Gt => seq![LF { ts: nx, c: k + 1 }],
        Rel::Ge => seq![LF { ts: nx, c: k }],
        Rel::Eq => seq![LF { ts: xx, c: -k }, LF { ts: nx, c: k }],
        _ => seq![],
    }
}

/// `x r y` over two chosen sides (`rel_lf`'s forms).
pub open spec fn rel_ev(r: Rel, x: EV, y: EV) -> Seq<LF<EV>> {
    match r {
        Rel::Lt => seq![LF { ts: d2(x, y), c: 1 }],
        Rel::Le => seq![LF { ts: d2(x, y), c: 0 }],
        Rel::Gt => seq![LF { ts: d2(y, x), c: 1 }],
        Rel::Ge => seq![LF { ts: d2(y, x), c: 0 }],
        Rel::Eq => seq![LF { ts: d2(x, y), c: 0 }, LF { ts: d2(y, x), c: 0 }],
        _ => seq![],
    }
}

/// L7-IMM: a `jcc` edge's relation after `cmp x, k` (any width but 128; `k` at its `w`-wide unsigned value, SDM CMP),
/// and `x == 0` on the `==` edge of a narrower `test x, x` or result (64-bit ones are `edge_pi`'s).
/// Over `Pre(x)` (a `jcc` changes no register): on an infeasible edge the NUM refinement leaves `x`'s successor window
/// empty, so no frame equality links `Post(x)`, while `x`'s `Pre` window contradicts the relation (eliminated by FM).
pub open spec fn p_imm(i: Instr, pc: u64, n: nat, a: AbsSt, j: int, b: AbsSt) -> Seq<LF<EV>> {
    match (jrel(i, pc, n, j), a.cmp) {
        (Some(r), Some(CmpFact::Cmp { w, a: x, b: Opnd::Imm(k) })) =>
            if fits_w(a.gpr[gi(x)], w) { imm_lf(r, x, k as int % crate::sem_core::wmod(w) as int) } else { seq![] },
        (Some(r), Some(CmpFact::Test { w, a: x })) | (Some(r), Some(CmpFact::Res { w, a: x })) =>
            if w != Width::W8 && r is Eq && fits_w(a.gpr[gi(x)], w) { imm_lf(Rel::Eq, x, 0) } else { seq![] },
        _ => seq![],
    }
}

/// CMOV-MIN: `cmovcc d, y` after a compare of `d` and `y`, the result against each old operand. Taken, `Post(d)` is
/// `Pre(y)` and the taken relation held of the old values, so `Post(d)` stands in for `y` in it against `Pre(d)`; not
/// taken, `Post(d)` is `Pre(d)` and stands in for `d` in the not-taken one against `Pre(y)`. The other branch makes
/// each side equal, so `weak` holds of both (a min: `Post(d) <= Pre(d)`, `Post(d) <= Pre(y)`).
pub open spec fn cmov_mm(c: Cond, p: Var, q: Var, d: Gpr, y: Gpr) -> Seq<LF<EV>> {
    let (pd, ad, ay) = (EV::Post(Var::G(d)), EV::Pre(Var::G(d)), EV::Pre(Var::G(y)));
    rel_ev(weak(rel_of(c, true)), if p == Var::G(y) { pd } else { ad }, if q == Var::G(y) { pd } else { ad })
        + rel_ev(weak(rel_of(c, false)), if p == Var::G(d) { pd } else { ay }, if q == Var::G(d) { pd } else { ay })
}

/// The compare, `test`/`Res` and `cmovcc` facts of edge `j`.
pub open spec fn edge_pi(i: Instr, pc: u64, n: nat, a: AbsSt, j: int, b: AbsSt) -> Seq<LF<EV>> {
    match jrel(i, pc, n, j) {
        Some(r) => match cmp_vars(a.cmp) {
            Some((p, q)) => if uvl(var_av(b.gpr, b.stk, p)) && uvl(var_av(b.gpr, b.stk, q)) { rel_lf(r, p, q) } else { seq![] },
            None => match zvar(a.cmp) {
                Some(x) => if r is Eq && uv(b.gpr[gi(x)]) { seq![LF { ts: seq![(EV::Post(Var::G(x)), 1int)], c: 0 }] } else { seq![] },
                None => seq![],
            },
        },
        None => match i {
            Instr::Cmov { c, w: Width::W8, dst, src: Opnd::Reg(y) } => match cmp_vars(a.cmp) {
                Some((p, q)) => if cmov_pair(cmp_vars(a.cmp), dst, y) && uvl(var_av(b.gpr, b.stk, p))
                    && uvl(var_av(b.gpr, b.stk, q)) {
                    rel_lf(weak(rel_of(c, false)), p, q) + if a.gpr.len() == 16 && uvl(var_av(a.gpr, a.stk, p)) && uvl(var_av(a.gpr, a.stk, q)) {
                        cmov_mm(c, p, q, dst, y)
                    } else {
                        seq![]
                    }
                } else { seq![] },
                None => seq![],
            },
            _ => seq![],
        },
    }
}

pub open spec fn p_edge(i: Instr, pc: u64, n: nat, a: AbsSt, j: int, b: AbsSt) -> Prem {
    Prem { pi: edge_pi(i, pc, n, a, j, b) + p_car(i, pc, n, a, j, b) + p_imm(i, pc, n, a, j, b), pe: seq![], pc: seq![] }
}

/// The nonzero linear form edge `j` gives (`p - q` on a `!=` edge of a compare, `x` of a `test`), for j2.
pub open spec fn ne_lin(i: Instr, pc: u64, n: nat, a: AbsSt, j: int, b: AbsSt) -> Option<LF<EV>> {
    match jrel(i, pc, n, j) {
        Some(Rel::Ne) => match cmp_vars(a.cmp) {
            Some((p, q)) => if uvl(var_av(b.gpr, b.stk, p)) && uvl(var_av(b.gpr, b.stk, q)) { Some(LF { ts: d2(EV::Post(p), EV::Post(q)), c: 0 }) } else { None },
            None => match zvar(a.cmp) {
                Some(x) => if uv(b.gpr[gi(x)]) { Some(LF { ts: seq![(EV::Post(Var::G(x)), 1int)], c: 0 }) } else { None },
                // L7-IMM: `x != k` after `cmp x, k`, `k` at its `w`-wide value
                None => match a.cmp {
                    Some(CmpFact::Cmp { w, a: x, b: Opnd::Imm(k) }) => if fits_w(b.gpr[gi(x)], w) {
                        Some(LF { ts: seq![(EV::Post(Var::G(x)), 1int)], c: -(k as int % crate::sem_core::wmod(w) as int) })
                    } else { None },
                    _ => None,
                },
            },
        },
        _ => None,
    }
}

// ---- L8: the windows ----

/// `x <= hi` and `lo <= x` for the term list `x`.
pub open spec fn win2(x: Seq<(EV, int)>, lo: int, hi: int) -> Seq<LF<EV>> { seq![LF { ts: x, c: -hi }, LF { ts: sc(x, -1), c: lo }] }

/// `x < len_k + c` (`Range::lt`).
pub open spec fn lt_lf(lt: Option<(Sym, i64)>, x: EV, tg: spec_fn(Var) -> EV) -> Seq<LF<EV>> {
    match lt {
        Some((Sym::ViewLen(k), c)) => seq![LF { ts: seq![(x, 1int), (tg(Var::L(k)), -1int)], c: 1 - c }],
        None => seq![],
    }
}

/// `v`'s window in `a` as facts over `tg(v)`: a register's value (a number's; under a signed window
/// its representative, without `lt`: BND-SIGNED) or offset (a pointer's) in `[lo, hi]` and its `lt`, a `Len(k)` pointer's `v - len_k` in `[lo, hi]`, a view length in its `lens`
/// range. A stack slot outside the stack reads as 0 (`rel::val`), so a slot's window is widened to hold 0, with no
/// `lt` and no `Len` form.
/// EMPTY (COORD-CT65): an unsigned number's or a pointer's window with `lo > hi` describes no value (`sound::val_ok`),
/// e.g. NUM's refinement on an infeasible `jcc` edge; its premise is `1 <= 0`, so the edge is dead.
pub open spec fn empty_w(av: AbsVal) -> bool {
    av.range.lo > av.range.hi && (av.kind is Ptr || (av.kind is Num && av.range.lo >= 0))
}

pub open spec fn bnd(a: AbsSt, v: Var, tg: spec_fn(Var) -> EV) -> Seq<LF<EV>> {
    match v {
        Var::L(k) => if k < a.lens.len() { win2(seq![(tg(v), 1int)], a.lens[k as int].0 as int, a.lens[k as int].1 as int) } else { seq![] },
        Var::G(_) => {
            let av = var_av(a.gpr, a.stk, v);
            let (lo, hi) = (av.range.lo as int, av.range.hi as int);
            if empty_w(av) {
                seq![LF { ts: seq![], c: 1 }]
            } else if !narrow(av) {
                seq![]
            } else {
                match av.kind {
                    Kind::Num => if lo >= 0 { win2(seq![(tg(v), 1int)], lo, hi) + lt_lf(av.range.lt, tg(v), tg) } else { win2(seq![(tg(v), 1int)], lo, hi) },
                    Kind::Ptr(Region::Len(k)) => win2(seq![(tg(v), 1int), (tg(Var::L(k)), -1int)], lo, hi),
                    Kind::Ptr(_) => win2(seq![(tg(v), 1int)], lo, hi) + lt_lf(av.range.lt, tg(v), tg),
                    _ => seq![],
                }
            }
        },
        Var::S(_) => {
            let av = var_av(a.gpr, a.stk, v);
            let (lo, hi) = (av.range.lo as int, av.range.hi as int);
            if narrow(av) && (av.kind is Num || (av.kind matches Kind::Ptr(r) && !(r is Len))) {
                win2(seq![(tg(v), 1int)], if lo < 0 { lo } else { 0 }, if hi > 0 { hi } else { 0 })
            } else {
                seq![]
            }
        },
    }
}

pub open spec fn bnds(a: AbsSt, vs: Seq<Var>, tg: spec_fn(Var) -> EV) -> Seq<LF<EV>>
    decreases vs.len(),
{
    if vs.len() == 0 { seq![] } else { bnds(a, vs.drop_last(), tg) + bnd(a, vs.last(), tg) }
}

/// A `Len(k)` register's point window (`lo == hi`) as the equality `r - len_k == lo`: `bnd`'s two facts as one row,
/// so a length's identity can enter a congruence (`cwit_ok` combines equalities and congruences, not inequalities).
pub open spec fn beq(a: AbsSt, r: Gpr, tg: spec_fn(Var) -> EV) -> Seq<LF<EV>> {
    let av = var_av(a.gpr, a.stk, Var::G(r));
    match av.kind {
        Kind::Ptr(Region::Len(k)) => if narrow(av) && av.range.lo == av.range.hi {
            seq![LF { ts: seq![(tg(Var::G(r)), 1int), (tg(Var::L(k)), -1int)], c: -(av.range.lo as int) }]
        } else {
            seq![]
        },
        _ => seq![],
    }
}

/// `beq` over the first `n` registers.
pub open spec fn beqs(a: AbsSt, n: nat, tg: spec_fn(Var) -> EV) -> Seq<LF<EV>>
    decreases n,
{
    if n == 0 { seq![] } else { beqs(a, (n - 1) as nat, tg) + beq(a, crate::decode_core::gpr_of((n - 1) as u8), tg) }
}

pub open spec fn tpre() -> spec_fn(Var) -> EV { |v: Var| EV::Pre(v) }

pub open spec fn tpost() -> spec_fn(Var) -> EV { |v: Var| EV::Post(v) }

pub open spec fn p_bound(a: AbsSt, b: AbsSt) -> Prem {
    Prem { pi: bnds(a, gvars(a), tpre()) + bnds(b, gvars(b), tpost()), pe: beqs(a, 16, tpre()) + beqs(b, 16, tpost()), pc: seq![] }
}

/// C5 (the seed's scaled length link): view `k` of `At(Reg(r), z)` holds `z` bytes per element, so at the root's entry
/// `z·r == L(k)` (`seed::view_at`), when the seed reads `r` as its unsigned value. An index `i < r` then bounds
/// `z·i + z <= L(k)`. Stated over `Post`: the seed's targets are `Post` facts and its premise has no `Pre == Post`
/// equality (docs/rca/2026-12-18-ctasm-c5-link-vacuous.md). NUMB5: a count passed on the stack (`At(Stack(o), z)`, an
/// argument slot: `o <= 8·sa` of the seed's `sa` stack words) links its slot the same way, `z·S(o) == L(k)`
/// (key_cert_fill_into's `es: &mut [u16]`, its 4th slice).
pub open spec fn link_k(ss: AbsSt, v: ArgView, k: int, sa: nat) -> Seq<LF<EV>> {
    match v.len {
        ViewLen::At(Loc::Reg(r), z) => if uv(ss.gpr[gi(r)]) {
            seq![LF { ts: seq![(EV::Post(Var::G(r)), z as int), (EV::Post(Var::L(k as u64)), -1int)], c: 0 }]
        } else {
            seq![]
        },
        ViewLen::At(Loc::Stack(o), z) => if o <= 8 * sa && uv(crate::rel::slot_av(ss.stk, o as int)) {
            seq![LF { ts: seq![(EV::Post(Var::S(o as i128)), z as int), (EV::Post(Var::L(k as u64)), -1int)], c: 0 }]
        } else {
            seq![]
        },
        _ => seq![],
    }
}

pub open spec fn links(ss: AbsSt, vs: Seq<ArgView>, sa: nat) -> Seq<LF<EV>>
    decreases vs.len(),
{
    if vs.len() == 0 { seq![] } else { links(ss, vs.drop_last(), sa) + link_k(ss, vs.last(), vs.len() - 1, sa) }
}

/// The seed state `ss`'s links for the views `vs` (`sa` stack words), as equalities.
pub open spec fn p_link(ss: AbsSt, vs: Seq<ArgView>, sa: nat) -> Prem { Prem { pi: seq![], pe: links(ss, vs, sa), pc: seq![] } }

// ---- L9: remainders, quotients, wrap ----

/// `and $2^q - 1, d` (64-bit `q <= 62`, 32-bit `q <= 31`): `(d, q)`.
pub open spec fn andm(i: Instr) -> Option<(Gpr, nat)> {
    match i {
        Instr::Alu { op: Alu::And, w, dst: Opnd::Reg(d), src: Opnd::Imm(k) } =>
            if exists|q: nat| 1 <= q && (if w == Width::W8 { q <= 62 } else { w == Width::W4 && q <= 31 }) && k == pow2(q) - 1 {
                Some((d, choose|q: nat| 1 <= q && (if w == Width::W8 { q <= 62 } else { w == Width::W4 && q <= 31 }) && k == pow2(q) - 1))
            } else {
                None
            },
        _ => None,
    }
}

/// AND-EFF (NUMC): a register that reads as one constant, an unsigned number's point window.
pub open spec fn kpt(v: AbsVal) -> bool { v.kind is Num && 0 <= v.range.lo && v.range.lo == v.range.hi && v.range.hi < two64() }

/// A negative immediate's 64-bit value (SDM AND: sign-extended).
pub open spec fn neg64(k: i64) -> u64 { (k as int + two64()) as u64 }

/// An immediate's low 32 bits, a 32-bit AND's mask.
pub open spec fn low32(k: i64) -> u64 { (k as int % 0x1_0000_0000) as u64 }

/// AND-EFF: `and y, d` (64-bit registers) with one operand a constant `m` (`kpt` in `a`): `(d, x, m)`, `x` the other.
/// Of two constants the larger is the mask: a masked length is often one at a loop's first visit.
/// AND-IMM: also `and $k, d` for `k < 0` (a rounding mask, `and $-8`; `rem_r1` has the low masks).
/// AND-32: a 32-bit write zero-extends (SDM Vol. 1 §3.4.1.1), so 32-bit `and $k, d` is `d & low32(k)` and 32-bit
/// `mov y, d` is `y & 0xffffffff`, on the whole registers: LLVM narrows a length it knows is short.
pub open spec fn andk(i: Instr, a: AbsSt) -> Option<(Gpr, Gpr, u64)> {
    match i {
        Instr::Alu { op: Alu::And, w: Width::W8, dst: Opnd::Reg(d), src: Opnd::Reg(y) } =>
            if kpt(a.gpr[gi(y)]) && !(kpt(a.gpr[gi(d)]) && a.gpr[gi(d)].range.lo > a.gpr[gi(y)].range.lo) { Some((d, d, a.gpr[gi(y)].range.lo as u64)) }
            else if kpt(a.gpr[gi(d)]) { Some((d, y, a.gpr[gi(d)].range.lo as u64)) }
            else { None },
        Instr::Alu { op: Alu::And, w: Width::W8, dst: Opnd::Reg(d), src: Opnd::Imm(k) } =>
            if k < 0 { Some((d, d, neg64(k))) } else { None },
        Instr::Alu { op: Alu::And, w: Width::W4, dst: Opnd::Reg(d), src: Opnd::Imm(k) } =>
            if andm(i) is None { Some((d, d, low32(k))) } else { None },
        Instr::Mov { w: Width::W4, dst: Opnd::Reg(d), src: Opnd::Reg(y) } => Some((d, y, 0xffff_ffff)),
        _ => None,
    }
}

/// `m`'s trailing zero bits, at most `k`.
pub open spec fn tzc(m: u64, k: nat) -> nat
    decreases k,
{
    if k == 0 || m == 0 || m % 2 == 1 { 0 } else { 1 + tzc(m / 2, (k - 1) as nat) }
}

/// `m` with its low `t` bits set covers every value up to `hi`: it is `2^h - 1` (each bit's lower neighbour set) and
/// at least `hi`. Then `x & m` clears only `x`'s low `t` bits.
pub open spec fn mcov(m: u64, t: nat, hi: int) -> bool {
    let mm = m | ((pow2(t) - 1) as u64);
    hi <= mm as int && (mm >> 1u64) & !mm == 0u64
}

/// AND-EFF's facts (SDM AND): `d' = x & m` is at most `x`, and a multiple of `2^t` when `m`'s low `t` bits are 0; when
/// `m` covers `x`'s window above them (`mcov`), `d' = x - x mod 2^t`, so `x - d' <= 2^t - 1`.
pub open spec fn rem_and(i: Instr, a: AbsSt, b: AbsSt) -> (Seq<LF<EV>>, Seq<LC<EV>>) {
    match andk(i, a) {
        Some((d, x, m)) => if uvl(a.gpr[gi(x)]) && uv(b.gpr[gi(d)]) {
            let t = tzc(m, 63);
            let (pd, px) = (EV::Post(Var::G(d)), EV::Pre(Var::G(x)));
            (seq![LF { ts: d2(pd, px), c: 0 }]
                + if uv(a.gpr[gi(x)]) && mcov(m, t, a.gpr[gi(x)].range.hi as int) { seq![LF { ts: d2(px, pd), c: -(pow2(t) - 1) }] } else { seq![] },
                if t >= 1 { seq![LC { ts: seq![(pd, 1int)], t, r: 0 }] } else { seq![] })
        } else {
            (seq![], seq![])
        },
        None => (seq![], seq![]),
    }
}

/// A value whose representative is its 64-bit value mod 2^64: a number or a length (`rel::rep`).
pub open spec fn mrep(v: AbsVal) -> bool { v.kind is Num || v.kind matches Kind::Ptr(Region::Len(_)) }

/// The affine value's pointer bases cancel mod 2^64 (ADD-MOD): all of its variables numbers or lengths (`mrep`); or a
/// pointer moved by one (`src + (len - k)`, whose sum the windows cannot keep under 2^64); or two pointers' difference.
pub open spec fn wbal(vd: AbsVal, x: Aff, vy: AbsVal, vz: AbsVal) -> bool {
    ||| mrep(vd) && mrep(vy) && mrep(vz)
    ||| vd.kind is Ptr && !mrep(vd) && vy.kind == vd.kind && x.sy == 1 && (x.sz == 0 || mrep(vz))
    ||| vd.kind is Ptr && !mrep(vd) && vz.kind == vd.kind && x.sz == 1 && (x.sy == 0 || mrep(vy))
    ||| mrep(vd) && vy.kind is Ptr && !mrep(vy) && vz.kind == vy.kind && x.sy + x.sz == 0
}

/// The 64-bit affine value mod 2^64, its pointer bases cancelling.
pub open spec fn wrap_cong(i: Instr, a: AbsSt, b: AbsSt) -> Seq<LC<EV>> {
    match (wd(i), aff(i)) {
        (Some(d), Some(x)) => if wbal(b.gpr[gi(d)], x, a.gpr[gi(x.y)], a.gpr[gi(x.z)]) {
            let f = aff_eq(d, x);
            seq![LC { ts: f.ts, t: 64, r: -f.c }]
        } else {
            seq![]
        },
        _ => seq![],
    }
}

/// `p_rem`'s AND rows: `Post(d) - Pre(d) <= 0`, `Post(d) <= 2^q - 1`, and `Post(d) ≡ Pre(d) (mod 2^q)`.
pub open spec fn rem_r1(i: Instr, a: AbsSt, b: AbsSt) -> (Seq<LF<EV>>, Seq<LC<EV>>) {
    match andm(i) {
    Some((d, q)) => if uv(a.gpr[gi(d)]) && uv(b.gpr[gi(d)]) {
        let x = d2(EV::Post(Var::G(d)), EV::Pre(Var::G(d)));
        (seq![LF { ts: x, c: 0 }, LF { ts: seq![(EV::Post(Var::G(d)), 1int)], c: -(pow2(q) - 1) }], seq![LC { ts: x, t: q, r: 0 }])
    } else {
        (seq![], seq![])
    },
    None => (seq![], seq![]),
}
}

/// `p_rem`'s shift rows: `2^k Post(d) - Pre(d)` in `[0, 2^k - 1]`.
pub open spec fn rem_r2(i: Instr, a: AbsSt, b: AbsSt) -> Seq<LF<EV>> {
    match (shr_t(i), wd(i)) {
    (Some(t), Some(d)) => if uv(a.gpr[gi(d)]) && uv(b.gpr[gi(d)]) {
        let m = pow2(t as nat) as int;
        let x = seq![(EV::Post(Var::G(d)), m), (EV::Pre(Var::G(d)), -1int)];
        seq![LF { ts: x, c: 0 }, LF { ts: sc(x, -1), c: -(m - 1) }]
    } else {
        seq![]
    },
    _ => seq![],
}
}

pub open spec fn p_rem(i: Instr, a: AbsSt, b: AbsSt) -> Prem {
    let r1 = rem_r1(i, a, b);
    let r2 = rem_r2(i, a, b);
    let r4 = rem_and(i, a, b);
    Prem { pi: r1.0 + r2 + r4.0, pe: seq![], pc: r1.1 + wrap_cong(i, a, b) + r4.1 }
}

// ---- all of them ----

/// Edge `j`'s premises: successor `b` of `i` (length `n`) at `pc` from `a` with the entry's facts `ga`.
pub open spec fn gprem(e: Env, i: Instr, pc: u64, n: nat, a: AbsSt, ga: GRelS, j: int, b: AbsSt) -> Prem {
    pcat(p_pre(ga), pcat(p_frame(e, i, pc, n, a, b), pcat(p_xfer(e, i, pc, n, a, b), pcat(p_edge(i, pc, n, a, j, b),
        pcat(crate::gdom_bor::p_bor(i, pc, n, a, ga, j), pcat(p_bound(a, b), p_rem(i, a, b)))))))
}

} // verus!

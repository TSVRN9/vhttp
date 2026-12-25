//! **A bound on the stack** (docs/x86/runtime.md §7): how far below its first value `rsp` can come in any run of the image, from a
//! certificate that is checked on the image's bytes (`stk_ck::check_stack`) and that nothing is trusted to have made right.
//!
//! The certificate has a point for each instruction that can run (`Pt`): how much lower the stack may still come from there, how far `rsp`
//! is below its value at the entry of the activation, and the registers that hold known constants (the targets of indirect calls). Every
//! edge of the control flow is checked against the decoded instruction. A function that calls itself has a row that bounds its nested
//! activations (`Rec`); any other cycle of calls has no certificate.
//!
//! What the bytes of one instruction do not say is assumed of the run, step by step, and named (`fair`): a RET goes back to its CALL with
//! the callee-saved registers as they were; a jump through a table lands on one of the table's targets; a function that calls itself is
//! not nested deeper than its row says. The first two are what a `tv` row proves of its function.
use crate::elf::*;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::decode::dec;
#[cfg(verus_keep_ghost)]
use crate::mem_code::at15;
#[cfg(verus_keep_ghost)]
use crate::mem_img::*;
#[cfg(verus_keep_ghost)]
use crate::mem_run::{lemma_fetch, Fix};
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::grp_alu::{alu_flags, alu_val, exec_alu};
#[cfg(verus_keep_ghost)]
use crate::{grp_arith::exec_arith, grp_ctl::exec_ctl, grp_flag::exec_flag, grp_mov::exec_mov, grp_shift::exec_shift, grp_sse::exec_sse};
#[cfg(verus_keep_ghost)]
use crate::grp_ctl::target_of;
#[cfg(verus_keep_ghost)]
use crate::step::*;
use crate::stk_fx::*;
#[cfg(verus_keep_ghost)]
use crate::sys::*;
#[cfg(verus_keep_ghost)]
use crate::tv_rom::rom_at;
use vstd::prelude::*;

verus! {

// ---- the certificate ----

/// The instruction at `at`: `left` more bytes of stack at most, `d` bytes used by the activation so far, in an activation of the
/// self-calling function `f` (0: not known to be), a return from the activation is possible (`ret`), and `(r, v)`: register `r` holds `v`.
/// `b`, `(r, n)`: register `r` holds the value `rsp` has when `n` bytes are in use, and `z`: ZF says whether that is now. LLVM's loop that
/// touches each page of a large frame ends on that comparison; its passes are points at one address and different depths.
pub struct Pt { pub at: u64, pub left: u64, pub d: u64, pub f: u64, pub ret: bool, pub k: Vec<(u8, u64)>, pub b: Option<(u8, u64)>, pub z: bool }

/// The function at `f` calls itself, at most `max` activations deep and `per` bytes apart; the last needs `need`.
pub struct Rec { pub f: u64, pub max: u64, pub per: u64, pub need: u64 }

/// The indirect jump at `at` goes to one of `to`.
pub struct Tab { pub at: u64, pub to: Vec<u64> }

pub struct Cert { pub pts: Vec<Pt>, pub recs: Vec<Rec>, pub tabs: Vec<Tab> }

pub open spec fn rec_at(recs: Seq<Rec>, a: u64) -> Option<Rec>
    decreases recs.len(),
{
    if recs.len() == 0 { None } else if recs.last().f == a { Some(recs.last()) } else { rec_at(recs.drop_last(), a) }
}

// ---- the machine with its activations ----

/// An activation: where it returns to, the address of the return address, the registers at its CALL, and the self-calling function that
/// was entered last in it (0: none).
pub ghost struct Fr { pub ret: u64, pub sp: u64, pub g: Seq<u64>, pub f: u64 }

/// A state of a run, the number of system calls made, and the activations, the current one last.
pub ghost struct Cf { pub s: MState, pub k: nat, pub fr: Seq<Fr> }

pub open spec fn enter(recs: Seq<Rec>, a: u64, f: u64) -> u64 { if rec_at(recs, a) is Some { a } else { f } }

/// The activations after instruction `i`, `l` bytes long, took `x` to `s2`.
pub open spec fn moved(recs: Seq<Rec>, i: Instr, l: nat, x: Cf, s2: MState, k: nat) -> Cf {
    let fr = match i {
        Instr::Call { .. } => x.fr.push(Fr { ret: wrap(x.s.rip + l), sp: s2.gpr[4], g: x.s.gpr, f: enter(recs, s2.rip, 0) }),
        Instr::Ret => x.fr.drop_last(),
        _ => x.fr.drop_last().push(Fr { f: enter(recs, s2.rip, x.fr.last().f), ..x.fr.last() }),
    };
    Cf { s: s2, k, fr }
}

/// One step of `step::run`.
pub open spec fn nxt(ctx: Ctx, e: Env, recs: Seq<Rec>, x: Cf) -> Option<Cf> {
    match dec(window(ctx, x.s), x.s.rip) {
        Some((Instr::Syscall, l)) => {
            let s1 = at_rip(x.s, wrap(x.s.rip + l));
            if sys_pre(s1) { Some(moved(recs, Instr::Syscall, l, x, (e.ans)(x.k, s1), x.k + 1)) } else { None }
        },
        Some((i, l)) => match step(ctx, x.s) { Some((s2, _)) => Some(moved(recs, i, l, x, s2, x.k)), None => None },
        None => None,
    }
}

/// `n` steps.
pub open spec fn follow(ctx: Ctx, e: Env, recs: Seq<Rec>, x: Cf, n: nat) -> Option<Cf>
    decreases n,
{
    if n == 0 { Some(x) } else { match nxt(ctx, e, recs, x) { Some(y) => follow(ctx, e, recs, y, (n - 1) as nat), None => None } }
}

/// How many activations at the end of `fr` are of the same self-calling function.
pub open spec fn deep(fr: Seq<Fr>) -> nat
    decreases fr.len(),
{
    if fr.len() == 0 { 0 } else if fr.len() > 1 && fr[fr.len() - 2].f == fr.last().f { 1 + deep(fr.drop_last()) } else { 1 }
}

/// rbx, rbp, r12 to r15 (psABI §3.2.1).
pub open spec fn saved(r: int) -> bool { r == 3 || r == 5 || 12 <= r < 16 }

/// What is assumed of the step from `x` to `y`.
pub open spec fn fair(ctx: Ctx, c: Cert, x: Cf, y: Cf) -> bool {
    &&& dec(window(ctx, x.s), x.s.rip) matches Some((Instr::Ret, _)) ==> x.fr.len() > 0 ==>
        y.s.rip == x.fr.last().ret && forall|r: int| saved(r) ==> #[trigger] y.s.gpr[r] == x.fr.last().g[r]
    &&& dec(window(ctx, x.s), x.s.rip) matches Some((Instr::Jmp { t: Target::Ind(_) }, _)) ==>
        forall|j: int| 0 <= j < c.tabs@.len() && (#[trigger] c.tabs@[j]).at == x.s.rip ==> c.tabs@[j].to@.contains(y.s.rip)
    &&& y.fr.len() > 0 ==> (rec_at(c.recs@, y.fr.last().f) matches Some(r) ==> deep(y.fr) <= r.max)
}

/// The first `n` steps are `fair`.
pub open spec fn all_fair(ctx: Ctx, e: Env, c: Cert, x: Cf, n: nat) -> bool
    decreases n,
{
    n > 0 ==> (nxt(ctx, e, c.recs@, x) matches Some(y) ==> fair(ctx, c, x, y) && all_fair(ctx, e, c, y, (n - 1) as nat))
}

// ---- the check of a point ----

/// The memory operands of `i`; the address a LEA computes is not one.
pub open spec fn opnds(i: Instr) -> Seq<Opnd> {
    match i {
        Instr::Alu { dst, src, .. } | Instr::Mov { dst, src, .. } | Instr::Sse { dst, src, .. } => seq![dst, src],
        Instr::Movx { src, .. } | Instr::MulDiv { src, .. } | Instr::Imul { src, .. } | Instr::Cmov { src, .. } | Instr::Scan { src, .. }
            | Instr::Push { src } => seq![src],
        Instr::Sh { dst, .. } | Instr::Shd { dst, .. } | Instr::Un { dst, .. } | Instr::Bit { dst, .. } | Instr::Setcc { dst, .. } => seq![dst],
        Instr::Xchg { a, .. } => seq![a],
        Instr::Call { t: Target::Ind(o) } | Instr::Jmp { t: Target::Ind(o) } => seq![o],
        _ => seq![],
    }
}

/// `o` is `[rsp + disp]` with a displacement of at least `-left`, or not an operand of that form.
pub open spec fn near(o: Opnd, left: int) -> bool {
    o matches Opnd::Mem(m) ==> !m.rip && m.base == Some(Gpr::Rsp) && m.index is None ==> m.disp >= -left
}

pub open spec fn nears(i: Instr, left: int) -> bool { forall|j: int| 0 <= j < opnds(i).len() ==> near(#[trigger] opnds(i)[j], left) }

/// `i` may change register `r`, which is not `rsp`.
pub open spec fn kills(i: Instr, r: int) -> bool {
    match i { Instr::Syscall => r == 0 || r == 1 || r == 11, Instr::Pop { dst } => names(dst, r), _ => writes(i, r) }
}

/// Operand `o` of an instruction that ends at `next` is `v`, by the constants `k`.
pub open spec fn val_is(img: Image, k: Seq<(u8, u64)>, o: Opnd, next: u64, v: u64) -> bool {
    match o {
        Opnd::Reg(g) => k.contains((gpr_index(g) as u8, v)),
        Opnd::Mem(m) => m.rip && (rom_at(img, wrap(next + m.disp), 8, v, false) || rom_at(img, wrap(next + m.disp), 8, v, true)),
        _ => false,
    }
}

/// `i` puts `v` in register `r`.
pub open spec fn puts(img: Image, k: Seq<(u8, u64)>, i: Instr, next: u64, r: u8, v: u64) -> bool {
    match i {
        Instr::Lea { w, dst, m } => w == Width::W8 && gpr_index(dst) == r && m.rip && v == wrap(next + m.disp),
        Instr::Mov { w, dst: Opnd::Reg(g), src } => w == Width::W8 && gpr_index(g) == r && val_is(img, k, src, next, v),
        _ => false,
    }
}

/// Register `r` holds `v` after `i`.
pub open spec fn holds_v(img: Image, k: Seq<(u8, u64)>, i: Instr, next: u64, x: (u8, u64)) -> bool {
    (!kills(i, x.0 as int) && k.contains(x)) || puts(img, k, i, next, x.0, x.1)
}

/// `i` at `p` puts in register `r` the value of `rsp` at depth `n`.
pub open spec fn marks(p: Pt, i: Instr, r: u8, n: u64) -> bool {
    match i {
        Instr::Mov { w: Width::W8, dst: Opnd::Reg(g), src: Opnd::Reg(Gpr::Rsp) } => gpr_index(g) == r && n == p.d,
        Instr::Alu { op: Alu::Sub, w: Width::W8, dst: Opnd::Reg(g), src: Opnd::Imm(m) } => gpr_index(g) == r && m >= 0 && (p.b matches Some((r0, n0)) && r0 == r && n == n0 + m),
        _ => false,
    }
}

/// `q.b` and `q.z` are right after `i` at `p`.
pub open spec fn keeps_b(p: Pt, i: Instr, q: Pt) -> bool {
    &&& q.b matches Some((r, n)) ==> r < 16 && r != 4 && ((!kills(i, r as int) && p.b == q.b) || marks(p, i, r, n))
    &&& q.z ==> q.b == p.b && (q.b matches Some((r, _)) && i matches Instr::Alu { op: Alu::Cmp, w: Width::W8, dst: Opnd::Reg(Gpr::Rsp), src: Opnd::Reg(g) } && gpr_index(g) == r)
}

/// The activation goes on from `p` to `q` with `d` bytes in use.
pub open spec fn on(c: Cert, p: Pt, q: Pt, d: int) -> bool {
    &&& q.d == d && p.left >= d - p.d + q.left && (q.ret ==> p.ret)
    &&& match rec_at(c.recs@, q.at) {
        Some(r) => q.f == q.at && q.left <= r.need && (p.f == q.f || (d == 0 && p.left >= d - p.d + r.need + (r.max - 1) * r.per)),
        None => q.f == 0 || q.f == p.f,
    }
}

pub open spec fn to(img: Image, c: Cert, p: Pt, i: Instr, next: u64, d: int, a: u64) -> bool {
    exists|j: int| 0 <= j < c.pts@.len() && (#[trigger] c.pts@[j]).at == a && on(c, p, c.pts@[j], d) && keeps_b(p, i, c.pts@[j])
        && forall|h: int| 0 <= h < c.pts@[j].k@.len() ==> holds_v(img, p.k@, i, next, #[trigger] c.pts@[j].k@[h])
}

/// `q` is the entry of a function that `p` calls.
pub open spec fn into(c: Cert, p: Pt, q: Pt) -> bool {
    &&& q.d == 0 && q.b is None && !q.z && forall|h: int| 0 <= h < q.k@.len() ==> p.k@.contains(#[trigger] q.k@[h])
    &&& match rec_at(c.recs@, q.at) {
        Some(r) => q.f == q.at && q.left <= r.need && if p.f == q.at { p.d + 8 <= r.per } else { p.left >= 8 + r.need + (r.max - 1) * r.per },
        None => q.f == 0 && p.left >= 8 + q.left,
    }
}

/// `q` is where the callee returns to.
pub open spec fn back_at(p: Pt, q: Pt) -> bool {
    &&& q.b is None && !q.z && q.d == p.d && q.left <= p.left && (q.f == 0 || q.f == p.f) && (q.ret ==> p.ret)
    &&& forall|h: int| 0 <= h < q.k@.len() ==> saved((#[trigger] q.k@[h]).0 as int) && p.k@.contains(q.k@[h])
}

pub open spec fn call_ok(c: Cert, p: Pt, next: u64, a: u64) -> bool {
    exists|j: int| 0 <= j < c.pts@.len() && (#[trigger] c.pts@[j]).at == a && into(c, p, c.pts@[j])
        && (c.pts@[j].ret ==> exists|h: int| 0 <= h < c.pts@.len() && (#[trigger] c.pts@[h]).at == next && back_at(p, c.pts@[h]))
}

pub open spec fn tab_ok(img: Image, c: Cert, p: Pt, i: Instr, next: u64) -> bool {
    exists|j: int| 0 <= j < c.tabs@.len() && (#[trigger] c.tabs@[j]).at == p.at
        && forall|h: int| 0 <= h < c.tabs@[j].to@.len() ==> to(img, c, p, i, next, p.d as int, #[trigger] c.tabs@[j].to@[h])
}

/// Everything `i`, which is at `p` and ends at `next`, can do is within the certificate.
pub open spec fn step_ok(img: Image, c: Cert, p: Pt, i: Instr, next: u64) -> bool {
    let d = p.d as int;
    nears(i, p.left as int) && match i {
        Instr::Push { .. } => to(img, c, p, i, next, d + 8, next),
        Instr::Pop { dst: Opnd::Reg(g) } => g != Gpr::Rsp && d >= 8 && to(img, c, p, i, next, d - 8, next),
        Instr::Alu { op, w: Width::W8, dst: Opnd::Reg(Gpr::Rsp), src: Opnd::Imm(n) } =>
            (op is Add && 0 <= n <= d && to(img, c, p, i, next, d - n, next)) || (op is Sub && 0 <= n && to(img, c, p, i, next, d + n, next)),
        Instr::Jcc { c: Cond::Ne, t } if p.z => to(img, c, p, i, next, d, if p.b->Some_0.1 == p.d { next } else { t }),
        Instr::Jcc { t, .. } => to(img, c, p, i, next, d, next) && to(img, c, p, i, next, d, t),
        Instr::Jmp { t: Target::Direct(a) } => to(img, c, p, i, next, d, a),
        Instr::Jmp { t: Target::Ind(o) } => (exists|a: u64| val_is(img, p.k@, o, next, a) && #[trigger] to(img, c, p, i, next, d, a)) || tab_ok(img, c, p, i, next),
        Instr::Call { t: Target::Direct(a) } => call_ok(c, p, next, a),
        Instr::Call { t: Target::Ind(o) } => exists|a: u64| val_is(img, p.k@, o, next, a) && #[trigger] call_ok(c, p, next, a),
        Instr::Ret => p.ret && d == 0,
        Instr::Ud2 => true,
        Instr::Syscall => to(img, c, p, i, next, d, next),
        _ => plain(i) && !writes(i, 4) && to(img, c, p, i, next, d, next),
    }
}

/// The instruction at `p`, off the image, and its check.
pub open spec fn pt_ok(img: Image, c: Cert, p: Pt) -> bool {
    &&& forall|h: int| 0 <= h < p.k@.len() ==> (#[trigger] p.k@[h]).0 < 16 && p.k@[h].0 != 4
    &&& exists|bs: Seq<u8>| bs.len() == 15 && #[trigger] holds(img, p.at, bs) && match dec(bs, p.at) { Some((i, l)) => step_ok(img, c, p, i, wrap(p.at + l)), None => false }
}

pub open spec fn recs_ok(recs: Seq<Rec>) -> bool { forall|j: int| 0 <= j < recs.len() ==> (#[trigger] recs[j]).f != 0 && recs[j].max >= 1 }

/// **The certificate is right** for the entry `at`, with `bound` bytes.
pub open spec fn cert_ok(img: Image, c: Cert, at: u64, bound: u64) -> bool {
    &&& img.fixed && recs_ok(c.recs@) && rec_at(c.recs@, at) is None
    &&& forall|j: int| 0 <= j < c.pts@.len() ==> pt_ok(img, c, #[trigger] c.pts@[j])
    &&& exists|j: int| 0 <= j < c.pts@.len() && {
        let p = #[trigger] c.pts@[j];
        p.at == at && p.d == 0 && p.b is None && !p.z && !p.ret && p.f == 0 && p.k@.len() == 0 && p.left <= bound
    }
}

// ---- the claim ----

/// The run's first state: one activation, which has nowhere to return to.
pub open spec fn first(s: MState) -> Cf { Cf { s, k: 0, fr: seq![Fr { ret: 0, sp: s.gpr[4], g: s.gpr, f: 0 }] } }

/// `rsp` is not below `low`, and neither is an operand `[rsp + disp]` of the instruction at `rip`.
pub open spec fn above(ctx: Ctx, s: MState, low: int) -> bool {
    &&& s.gpr[4] >= low
    &&& dec(window(ctx, s), s.rip) matches Some((i, _)) ==> forall|j: int| 0 <= j < opnds(i).len() ==> near(#[trigger] opnds(i)[j], s.gpr[4] - low)
}

/// **The stack never comes lower than `bound` bytes** below where the run found it.
pub open spec fn bounded(img: Image, c: Cert, at: u64, bound: u64) -> bool {
    forall|e: Env, fs: u64, s: MState, n: nat| #![trigger follow(Ctx { fs, code: code_of(img, 0) }, e, c.recs@, first(s), n)]
        env_ok(e) && loaded(img, 0, s) && state_ok(s) && s.rip == at && s.gpr[4] >= bound && all_fair(Ctx { fs, code: code_of(img, 0) }, e, c, first(s), n)
            ==> (follow(Ctx { fs, code: code_of(img, 0) }, e, c.recs@, first(s), n) matches Some(y) ==> above(Ctx { fs, code: code_of(img, 0) }, y.s, s.gpr[4] - bound))
}

// ---- the proof ----

/// `s`'s registers hold the constants.
pub open spec fn has(k: Seq<(u8, u64)>, s: MState) -> bool {
    forall|h: int| 0 <= h < k.len() ==> (#[trigger] k[h]).0 < 16 && k[h].0 != 4 && s.gpr[k[h].0 as int] == k[h].1
}

/// Activation `t`, the last of `fr`, starts high enough for the rest of a self-calling function's.
pub open spec fn room(recs: Seq<Rec>, fr: Seq<Fr>, low: int) -> bool {
    fr.last().f != 0 ==> (rec_at(recs, fr.last().f) matches Some(r) && fr.last().sp - r.need >= low + (r.max - deep(fr)) * r.per)
}

/// What `p.b` and `p.z` say of a state of an activation that starts at `sp`.
pub open spec fn has_b(p: Pt, s: MState, sp: u64) -> bool {
    &&& p.b matches Some((r, n)) ==> r < 16 && r != 4 && s.gpr[r as int] == wrap(sp - n)
    &&& p.z ==> (p.b matches Some((_, n)) && s.flags.zf == Some(p.d == n))
}

/// The state at `p` in the last activation, which can return if `m`.
pub open spec fn at_pt(c: Cert, p: Pt, s: MState, t: Fr, m: bool, low: int) -> bool {
    &&& p.at == s.rip && has(p.k@, s) && has_b(p, s, t.sp)
    &&& s.gpr[4] + p.d == t.sp && s.gpr[4] - p.left >= low
    &&& (p.ret ==> m) && (p.f != 0 ==> t.f == p.f)
}

/// After `t` returned, its caller `u` goes on at `q`.
pub open spec fn resumes(q: Pt, t: Fr, u: Fr, m: bool, low: int) -> bool {
    &&& q.at == t.ret && forall|h: int| 0 <= h < q.k@.len() ==> saved((#[trigger] q.k@[h]).0 as int) && t.g[q.k@[h].0 as int] == q.k@[h].1
    &&& t.sp + 8 + q.d == u.sp && t.sp + 8 - q.left >= low
    &&& (q.ret ==> m) && (q.f != 0 ==> u.f == q.f) && q.b is None && !q.z
}

/// Activation `j` is placed right, and if it can return (`ms`) its caller has a point.
pub open spec fn fr_ok(c: Cert, fr: Seq<Fr>, ms: Seq<bool>, low: int, j: int) -> bool {
    &&& room(c.recs@, fr.take(j + 1), low)
    &&& ms[j] ==> j > 0 && exists|h: int| 0 <= h < c.pts@.len() && resumes(#[trigger] c.pts@[h], fr[j], fr[j - 1], ms[j - 1], low)
}

pub open spec fn frs_ok(c: Cert, fr: Seq<Fr>, ms: Seq<bool>, low: int) -> bool {
    ms.len() == fr.len() && fr.len() > 0 && forall|j: int| 0 <= j < fr.len() ==> #[trigger] fr_ok(c, fr, ms, low, j)
}

pub open spec fn inv(img: Image, c: Cert, x: Cf, ms: Seq<bool>, low: int) -> bool {
    &&& state_ok(x.s) && loaded(img, 0, x.s) && frs_ok(c, x.fr, ms, low)
    &&& exists|j: int| 0 <= j < c.pts@.len() && at_pt(c, #[trigger] c.pts@[j], x.s, x.fr.last(), ms.last(), low)
}

/// The image stays in place over what changes neither what is mapped nor the bytes that are not writable.
pub proof fn lemma_kept(img: Image, s: MState, t: MState)
    requires loaded(img, 0, s), quiet(s, t),
    ensures loaded(img, 0, t),
{
    hide(rel_byte);
    hide(file_byte);
}

/// And over a system call.
pub proof fn lemma_kept_sys(img: Image, s: MState, t: MState)
    requires loaded(img, 0, s), sys_pre(s), sys_post(s, t),
    ensures loaded(img, 0, t),
{
    hide(rel_byte);
    hide(file_byte);
    hide(sys_pre);
    hide(sys_post);
    assert forall|k: int, a: u64| 0 <= k < img.segs@.len() && #[trigger] seg_hit(img.segs@[k], 0, a as int) implies {
        let g = img.segs@[k];
        &&& t.mem.dom().contains(a)
        &&& t.wr.contains(a) <==> stays_w(img, 0, g, a as int)
        &&& !stays_w(img, 0, g, a as int) ==> t.mem[a] == rel_byte(img.rels@, 0, a as int, file_byte(g, 0, a as int), img.rels@.len())
    } by {
        crate::rt_sys::lemma_answer(s, t, a);
        if s.wr.contains(a) { lemma_wr_grows(s, t, a); }
    }
}

proof fn lemma_wr_grows(s: MState, t: MState, a: u64)
    requires sys_post(s, t), s.wr.contains(a),
    ensures t.wr.contains(a),
{
}

/// The last activation changes, or keeps, the self-calling function it is in; the others stay.
proof fn lemma_frs_last(c: Cert, fr: Seq<Fr>, ms: Seq<bool>, low: int, f: u64)
    requires
        frs_ok(c, fr, ms, low), f == fr.last().f || (rec_at(c.recs@, f) matches Some(r) && r.max >= 1 && fr.last().sp - r.need >= low + (r.max - 1) * r.per),
    ensures frs_ok(c, fr.drop_last().push(Fr { f, ..fr.last() }), ms, low),
{
    let g = fr.drop_last().push(Fr { f, ..fr.last() });
    let n = fr.len() as int;
    if f == fr.last().f { assert(g =~= fr); } else {
        assert forall|j: int| 0 <= j < g.len() implies #[trigger] fr_ok(c, g, ms, low, j) by {
            assert(fr_ok(c, fr, ms, low, j));
            if j < n - 1 { assert(g.take(j + 1) =~= fr.take(j + 1)); } else {
                assert(g.take(j + 1) =~= g);
                assert(deep(g) >= 1);
                let r = rec_at(c.recs@, f)->Some_0;
                assert((r.max - deep(g)) * r.per <= (r.max - 1) * r.per) by (nonlinear_arith) requires deep(g) >= 1, r.per >= 0;
            }
        }
    }
}

/// The activation of a call on top.
proof fn lemma_frs_push(c: Cert, fr: Seq<Fr>, ms: Seq<bool>, low: int, t: Fr, m: bool)
    requires
        frs_ok(c, fr, ms, low), room(c.recs@, fr.push(t), low),
        m ==> exists|h: int| 0 <= h < c.pts@.len() && resumes(#[trigger] c.pts@[h], t, fr.last(), ms.last(), low),
    ensures frs_ok(c, fr.push(t), ms.push(m), low),
{
    let (g, ns) = (fr.push(t), ms.push(m));
    assert forall|j: int| 0 <= j < g.len() implies #[trigger] fr_ok(c, g, ns, low, j) by {
        if j < fr.len() { assert(fr_ok(c, fr, ms, low, j)); assert(g.take(j + 1) =~= fr.take(j + 1)); } else { assert(g.take(j + 1) =~= g); }
    }
}

proof fn lemma_frs_pop(c: Cert, fr: Seq<Fr>, ms: Seq<bool>, low: int)
    requires frs_ok(c, fr, ms, low), fr.len() > 1,
    ensures frs_ok(c, fr.drop_last(), ms.drop_last(), low),
{
    let (g, ns) = (fr.drop_last(), ms.drop_last());
    assert forall|j: int| 0 <= j < g.len() implies #[trigger] fr_ok(c, g, ns, low, j) by { assert(fr_ok(c, fr, ms, low, j)); assert(g.take(j + 1) =~= fr.take(j + 1)); }
}

proof fn lemma_room(c: Cert, fr: Seq<Fr>, ms: Seq<bool>, low: int)
    requires frs_ok(c, fr, ms, low),
    ensures room(c.recs@, fr, low),
{
    assert(fr_ok(c, fr, ms, low, fr.len() - 1));
    assert(fr.take(fr.len() as int) =~= fr);
}

/// What `val_is` says of a state with the constants.
proof fn lemma_val(img: Image, k: Seq<(u8, u64)>, o: Opnd, next: u64, v: u64, s: MState)
    requires val_is(img, k, o, next, v), has(k, s), loaded(img, 0, s), state_ok(s),
    ensures read_opnd(s, o, Width::W8, next) matches Some((x, _)) ==> x == v,
{
    hide(loaded);
    match o {
        Opnd::Reg(g) => { let h = choose|h: int| 0 <= h < k.len() && k[h] == (gpr_index(g) as u8, v); assert(s.gpr[k[h].0 as int] == v); },
        Opnd::Mem(m) => {
            let at = wrap(next + m.disp);
            let lay = crate::abi::Layout { base: 0, fs: 0, ret: 0, rsp: 0, stk: 0, ptrs: seq![], args: seq![] };
            let rel = rom_at(img, at, 8, v, true);
            crate::tv_rom::lemma_rom(img, at, 8, v, rel, lay, s);
            assert(wrap(0 + v) == v);
            assert(wrap(0 + at) == at);
        },
        _ => {},
    }
}

/// `t`, reached from `s` by `i`, keeps what `i` does not kill.
pub open spec fn rest(i: Instr, s: MState, t: MState) -> bool { forall|r: int| 0 <= r < 16 && r != 4 && !kills(i, r) ==> #[trigger] t.gpr[r] == s.gpr[r] }

pub open spec fn put_ok(img: Image, k: Seq<(u8, u64)>, i: Instr, next: u64, t: MState) -> bool {
    forall|r: u8, v: u64| r < 16 && #[trigger] puts(img, k, i, next, r, v) ==> t.gpr[r as int] == v
}

/// What the next point may say of `b` and `z` holds in `t`.
pub open spec fn b_ok(p: Pt, i: Instr, d: int, t: MState, sp: u64) -> bool { forall|q: Pt| #[trigger] keeps_b(p, i, q) && q.d == d ==> has_b(q, t, sp) }

/// **Inside an activation**: the state after `i` is at the point the check found.
proof fn lemma_to(img: Image, c: Cert, p: Pt, i: Instr, next: u64, d: int, x: Cf, t: MState, k: nat, ms: Seq<bool>, low: int, l: nat)
    requires
        to(img, c, p, i, next, d, t.rip), inv(img, c, x, ms, low), at_pt(c, p, x.s, x.fr.last(), ms.last(), low), recs_ok(c.recs@),
        forall|j: int| 0 <= j < c.pts@.len() ==> pt_ok(img, c, #[trigger] c.pts@[j]),
        state_ok(t), loaded(img, 0, t), rest(i, x.s, t), put_ok(img, p.k@, i, next, t), t.gpr[4] == x.s.gpr[4] + p.d - d, !(i is Call), !(i is Ret),
        b_ok(p, i, d, t, x.fr.last().sp),
    ensures inv(img, c, moved(c.recs@, i, l, x, t, k), ms, low),
{
    hide(loaded);
    hide(puts);
    hide(kills);
    let y = moved(c.recs@, i, l, x, t, k);
    let j = choose|j: int| 0 <= j < c.pts@.len() && (#[trigger] c.pts@[j]).at == t.rip && on(c, p, c.pts@[j], d) && keeps_b(p, i, c.pts@[j])
        && forall|h: int| 0 <= h < c.pts@[j].k@.len() ==> holds_v(img, p.k@, i, next, #[trigger] c.pts@[j].k@[h]);
    let q = c.pts@[j];
    assert(pt_ok(img, c, q));
    assert(has(q.k@, t)) by {
        assert forall|h: int| 0 <= h < q.k@.len() implies (#[trigger] q.k@[h]).0 < 16 && q.k@[h].0 != 4 && t.gpr[q.k@[h].0 as int] == q.k@[h].1 by {
            let e = q.k@[h];
            assert(holds_v(img, p.k@, i, next, e));
            if !kills(i, e.0 as int) && p.k@.contains(e) { let g = choose|g: int| 0 <= g < p.k@.len() && p.k@[g] == e; assert(x.s.gpr[p.k@[g].0 as int] == p.k@[g].1); }
        }
    }
    assert(has_b(q, t, x.fr.last().sp));
    let f = enter(c.recs@, t.rip, x.fr.last().f);
    assert(y.fr == x.fr.drop_last().push(Fr { f, ..x.fr.last() }));
    if let Some(r) = rec_at(c.recs@, q.at) {
        lemma_rec(c.recs@, q.at);
        if p.f == q.f { assert(f == x.fr.last().f); }
    }
    lemma_frs_last(c, x.fr, ms, low, f);
    assert(at_pt(c, q, t, y.fr.last(), ms.last(), low));
}

proof fn lemma_rec(recs: Seq<Rec>, a: u64)
    requires recs_ok(recs), rec_at(recs, a) is Some,
    ensures a != 0, rec_at(recs, a)->Some_0.max >= 1,
    decreases recs.len(),
{
    if recs.last().f == a { assert(recs[recs.len() - 1] == recs.last()); } else {
        assert forall|j: int| 0 <= j < recs.drop_last().len() implies (#[trigger] recs.drop_last()[j]).f != 0 && recs.drop_last()[j].max >= 1 by { assert(recs[j].f != 0); }
        lemma_rec(recs.drop_last(), a);
    }
}

/// Constants among others that hold, hold.
proof fn lemma_among(k: Seq<(u8, u64)>, q: Seq<(u8, u64)>, s: MState)
    requires has(k, s), forall|h: int| 0 <= h < q.len() ==> k.contains(#[trigger] q[h]),
    ensures has(q, s),
{
    assert forall|h: int| 0 <= h < q.len() implies (#[trigger] q[h]).0 < 16 && q[h].0 != 4 && s.gpr[q[h].0 as int] == q[h].1 by {
        let z = choose|z: int| 0 <= z < k.len() && k[z] == q[h];
        assert(s.gpr[k[z].0 as int] == k[z].1);
    }
}

/// The callee's activation has room, and the stack at its entry too.
proof fn lemma_into_room(c: Cert, p: Pt, q: Pt, s: MState, fr: Seq<Fr>, u: Fr, m: bool, low: int)
    requires
        into(c, p, q), recs_ok(c.recs@), at_pt(c, p, s, fr.last(), m, low), low >= 0, room(c.recs@, fr, low), fr.len() > 0,
        u.f == enter(c.recs@, q.at, 0), s.gpr[4] >= 8 ==> u.sp == s.gpr[4] - 8,
        rec_at(c.recs@, u.f) matches Some(r) ==> deep(fr.push(u)) <= r.max,
    ensures s.gpr[4] >= 8, room(c.recs@, fr.push(u), low), u.sp - q.left >= low, q.f != 0 ==> u.f == q.f,
{
    let g = fr.push(u);
    assert(g.drop_last() =~= fr);
    let n = deep(g);
    if let Some(r) = rec_at(c.recs@, q.at) {
        lemma_rec(c.recs@, q.at);
        assert(0 <= (r.max - n) * r.per) by (nonlinear_arith) requires n <= r.max, r.per >= 0;
        if p.f == q.at {
            assert(g[g.len() - 2] == fr.last());
            assert(n == 1 + deep(fr));
            assert((r.max - (n - 1)) * r.per == (r.max - n) * r.per + r.per) by (nonlinear_arith);
        } else {
            assert(n >= 1);
            assert((r.max - n) * r.per <= (r.max - 1) * r.per) by (nonlinear_arith) requires n >= 1, r.per >= 0;
        }
    }
}

/// Where the callee returns to.
proof fn lemma_back(c: Cert, p: Pt, b: Pt, s: MState, t: Fr, u: Fr, m: bool, low: int)
    requires back_at(p, b), at_pt(c, p, s, t, m, low), u.g == s.gpr, u.sp == s.gpr[4] - 8, u.ret == b.at,
    ensures resumes(b, u, t, m, low),
{
    assert forall|g: int| 0 <= g < b.k@.len() implies saved((#[trigger] b.k@[g]).0 as int) && u.g[b.k@[g].0 as int] == b.k@[g].1 by {
        let z = choose|z: int| 0 <= z < p.k@.len() && p.k@[z] == b.k@[g];
        assert(s.gpr[p.k@[z].0 as int] == p.k@[z].1);
    }
}

/// **A call.**
#[verifier::spinoff_prover]
proof fn lemma_into(img: Image, c: Cert, p: Pt, i: Instr, next: u64, x: Cf, t: MState, k: nat, ms: Seq<bool>, low: int, l: nat) -> (ns: Seq<bool>)
    requires
        call_ok(c, p, next, t.rip), inv(img, c, x, ms, low), at_pt(c, p, x.s, x.fr.last(), ms.last(), low), recs_ok(c.recs@), i is Call, next == wrap(x.s.rip + l),
        state_ok(t), loaded(img, 0, t), forall|r: int| 0 <= r < 16 && r != 4 ==> #[trigger] t.gpr[r] == x.s.gpr[r],
        x.s.gpr[4] >= 8 ==> t.gpr[4] == x.s.gpr[4] - 8, low >= 0,
        ({ let y = moved(c.recs@, i, l, x, t, k); rec_at(c.recs@, y.fr.last().f) matches Some(r) ==> deep(y.fr) <= r.max }),
    ensures inv(img, c, moved(c.recs@, i, l, x, t, k), ns, low),
{
    hide(loaded);
    hide(deep);
    hide(room);
    hide(resumes);
    hide(back_at);
    hide(rec_at);
    hide(frs_ok);
    let y = moved(c.recs@, i, l, x, t, k);
    let j = choose|j: int| 0 <= j < c.pts@.len() && (#[trigger] c.pts@[j]).at == t.rip && into(c, p, c.pts@[j])
        && (c.pts@[j].ret ==> exists|h: int| 0 <= h < c.pts@.len() && (#[trigger] c.pts@[h]).at == next && back_at(p, c.pts@[h]));
    let q = c.pts@[j];
    let u = y.fr.last();
    assert(x.fr.len() > 0) by { reveal(frs_ok); }
    assert(y.fr == x.fr.push(u));
    lemma_room(c, x.fr, ms, low);
    lemma_into_room(c, p, q, x.s, x.fr, u, ms.last(), low);
    if q.ret {
        let h = choose|h: int| 0 <= h < c.pts@.len() && (#[trigger] c.pts@[h]).at == next && back_at(p, c.pts@[h]);
        lemma_back(c, p, c.pts@[h], x.s, x.fr.last(), u, ms.last(), low);
    }
    lemma_frs_push(c, x.fr, ms, low, u, q.ret);
    lemma_among(p.k@, q.k@, x.s);
    assert(has(q.k@, t));
    let ns = ms.push(q.ret);
    assert(ns.last() == q.ret);
    assert(at_pt(c, q, t, u, ns.last(), low));
    ns
}

/// **A return.**
#[verifier::spinoff_prover]
proof fn lemma_out(img: Image, c: Cert, p: Pt, i: Instr, x: Cf, t: MState, k: nat, ms: Seq<bool>, low: int, l: nat) -> (ns: Seq<bool>)
    requires
        p.ret, p.d == 0, inv(img, c, x, ms, low), at_pt(c, p, x.s, x.fr.last(), ms.last(), low), i is Ret,
        state_ok(t), loaded(img, 0, t), t.gpr[4] == wrap(x.s.gpr[4] + 8), low >= 0,
        t.rip == x.fr.last().ret, forall|r: int| saved(r) ==> #[trigger] t.gpr[r] == x.fr.last().g[r],
    ensures inv(img, c, moved(c.recs@, i, l, x, t, k), ns, low),
{
    hide(loaded);
    hide(room);
    hide(deep);
    let n = x.fr.len() - 1;
    assert(fr_ok(c, x.fr, ms, low, n));
    let h = choose|h: int| 0 <= h < c.pts@.len() && resumes(#[trigger] c.pts@[h], x.fr[n], x.fr[n - 1], ms[n - 1], low);
    let q = c.pts@[h];
    lemma_frs_pop(c, x.fr, ms, low);
    let ns = ms.drop_last();
    assert(ns.last() == ms[n - 1]);
    assert(has(q.k@, t)) by {
        assert forall|h: int| 0 <= h < q.k@.len() implies (#[trigger] q.k@[h]).0 < 16 && q.k@[h].0 != 4 && t.gpr[q.k@[h].0 as int] == q.k@[h].1 by {
            assert(saved(q.k@[h].0 as int));
        }
    }
    assert(at_pt(c, q, t, x.fr[n - 1], ms[n - 1], low));
    assert(moved(c.recs@, i, l, x, t, k).fr.last() == x.fr[n - 1]);
    ns
}

// ---- a step, by the form of its instruction ----

/// `s1` is `x.s` at the end of the instruction, whose effect is `t`.
pub open spec fn did(fs: u64, i: Instr, s1: MState, t: MState) -> bool { exec_instr(fs, i, s1) matches Some((u, _)) && u == t }

/// What a step inside the activation needs.
pub open spec fn within(img: Image, k: Seq<(u8, u64)>, i: Instr, next: u64, s: MState, t: MState) -> bool {
    state_ok(t) && loaded(img, 0, t) && rest(i, s, t) && put_ok(img, k, i, next, t)
}

proof fn lemma_puts(img: Image, k: Seq<(u8, u64)>, i: Instr, fs: u64, next: u64, s: MState, t: MState)
    requires did(fs, i, s, t), s.rip == next, state_ok(s), has(k, s), loaded(img, 0, s),
    ensures put_ok(img, k, i, next, t),
{
    hide(loaded);
    hide(read_opnd);
    assert forall|r: u8, v: u64| r < 16 && #[trigger] puts(img, k, i, next, r, v) implies t.gpr[r as int] == v by {
        match i {
            Instr::Lea { .. } => { lemma_lea(fs, i, s); },
            Instr::Mov { dst: Opnd::Reg(g), src, .. } => { lemma_val(img, k, src, next, v, s); lemma_mov_reg(fs, g, src, s); },
            _ => {},
        }
    }
}

/// LEA and a 64-bit MOV into a register: its new value.
proof fn lemma_lea(fs: u64, i: Instr, s: MState)
    requires state_ok(s),
    ensures i matches Instr::Lea { w: Width::W8, dst, m } ==> (exec_instr(fs, i, s) matches Some((t, _)) ==> t.gpr[gpr_index(dst) as int] == ea(s, m, s.rip)),
{
}

proof fn lemma_mov_reg(fs: u64, g: Gpr, src: Opnd, s: MState)
    requires state_ok(s), src is Reg || src is Mem,
    ensures
        exec_instr(fs, Instr::Mov { w: Width::W8, dst: Opnd::Reg(g), src }, s) matches Some((t, _)) ==>
            (read_opnd(s, src, Width::W8, s.rip) matches Some((v, _)) && t.gpr[gpr_index(g) as int] == v),
{
    hide(read_opnd);
}

/// SUB of an immediate from a register.
#[verifier::spinoff_prover]
proof fn lemma_sub_imm(fs: u64, g: Gpr, n: i64, s: MState)
    requires state_ok(s),
    ensures exec_instr(fs, Instr::Alu { op: Alu::Sub, w: Width::W8, dst: Opnd::Reg(g), src: Opnd::Imm(n) }, s) matches Some((t, _)) ==> t.gpr[gpr_index(g) as int] == wrap(s.gpr[gpr_index(g) as int] - n),
{
    hide(exec_ctl);
    hide(exec_mov);
    hide(exec_shift);
    hide(exec_arith);
    hide(exec_flag);
    hide(exec_sse);
    hide(crate::grp_str::exec_str);
    hide(crate::grp_atomic::exec_atomic);
    hide(write_mem);
    hide(read_mem);
    hide(alu_flags);
    hide(alu_val);
    let k = gpr_index(g) as int;
    let (a, b) = (s.gpr[k], wrap(n as int));
    lemma_bump_val(true, a, n);
    assert(read_opnd(s, Opnd::Reg(g), Width::W8, s.rip)->Some_0.0 == a);
    assert(read_opnd(s, Opnd::Imm(n), Width::W8, s.rip)->Some_0.0 == b);
    let r = alu_val(Alu::Sub, Width::W8, a, b, false);
    assert(merge_gpr(a, Width::W8, r) == r);
    assert(exec_alu(fs, Instr::Alu { op: Alu::Sub, w: Width::W8, dst: Opnd::Reg(g), src: Opnd::Imm(n) }, s) matches Some((t, _)) ==> t.gpr == s.gpr.update(k, r));
}

#[verifier::spinoff_prover]
proof fn lemma_diff0(a: int, b: int, m: int)
    requires 0 <= a < m, 0 <= b < m,
    ensures (a - b) % m == 0 <==> a == b,
{
    if a >= b { vstd::arithmetic::div_mod::lemma_small_mod((a - b) as nat, m as nat); } else {
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(a - b, m);
        vstd::arithmetic::div_mod::lemma_small_mod((a - b + m) as nat, m as nat);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_sub_zf(a: u64, b: u64)
    ensures forall|r: u64| #[trigger] alu_flags(Alu::Cmp, Width::W8, a, b, false, r).zf == Some(a == b),
{
    let m = 0x1_0000_0000_0000_0000int;
    lemma_diff0(a as int, b as int, m);
    vstd::arithmetic::div_mod::lemma_small_mod(a as nat, m as nat);
    vstd::arithmetic::div_mod::lemma_small_mod(b as nat, m as nat);
    vstd::arithmetic::div_mod::lemma_mod_twice(a as int - b as int, m);
    let f = flags_sub(Width::W8, a, b, false);
    let d = (a as int - b as int) % m;
    assert(wmod(Width::W8) == m);
    assert(f.zf == Some((d as nat) % (m as nat) == 0));
    assert(forall|r: u64| #[trigger] alu_flags(Alu::Cmp, Width::W8, a, b, false, r) == f);
}

/// CMP, by the values it reads.
#[verifier::spinoff_prover]
proof fn lemma_cmp_vals(fs: u64, x: Opnd, y: Opnd, s: MState, a: u64, b: u64)
    requires read_opnd(s, x, Width::W8, s.rip) matches Some((v, _)) && v == a, read_opnd(s, y, Width::W8, s.rip) matches Some((v, _)) && v == b,
    ensures exec_alu(fs, Instr::Alu { op: Alu::Cmp, w: Width::W8, dst: x, src: y }, s) matches Some((t, _))
        ==> t.gpr == s.gpr && t.flags == alu_flags(Alu::Cmp, Width::W8, a, b, false, alu_val(Alu::Cmp, Width::W8, a, b, false)),
{
    hide(read_opnd);
    hide(write_opnd);
    hide(alu_flags);
    hide(alu_val);
}

#[verifier::spinoff_prover]
proof fn lemma_read_reg(g: Gpr, s: MState)
    ensures read_opnd(s, Opnd::Reg(g), Width::W8, s.rip) matches Some((v, _)) && v == s.gpr[gpr_index(g) as int],
{
}

/// ZF after a comparison of `rsp` with a register.
#[verifier::spinoff_prover]
proof fn lemma_cmp0(fs: u64, g: Gpr, s: MState)
    ensures exec_alu(fs, Instr::Alu { op: Alu::Cmp, w: Width::W8, dst: Opnd::Reg(Gpr::Rsp), src: Opnd::Reg(g) }, s) matches Some((t, _))
        ==> t.gpr == s.gpr && t.flags.zf == Some(s.gpr[4] == s.gpr[gpr_index(g) as int]),
{
    hide(read_opnd);
    hide(exec_alu);
    hide(alu_flags);
    hide(alu_val);
    let (a, b) = (s.gpr[4], s.gpr[gpr_index(g) as int]);
    lemma_read_reg(Gpr::Rsp, s);
    lemma_read_reg(g, s);
    lemma_cmp_vals(fs, Opnd::Reg(Gpr::Rsp), Opnd::Reg(g), s, a, b);
    lemma_sub_zf(a, b);
}

/// The same of `exec_instr`.
#[verifier::spinoff_prover]
proof fn lemma_cmp(fs: u64, g: Gpr, s: MState)
    requires state_ok(s),
    ensures exec_instr(fs, Instr::Alu { op: Alu::Cmp, w: Width::W8, dst: Opnd::Reg(Gpr::Rsp), src: Opnd::Reg(g) }, s) matches Some((t, _))
        ==> t.gpr == s.gpr && t.flags.zf == Some(s.gpr[4] == s.gpr[gpr_index(g) as int]),
{
    lemma_cmp0(fs, g, s);
}

/// JNE goes by ZF.
#[verifier::spinoff_prover]
proof fn lemma_jne(fs: u64, a: u64, s: MState, z: bool)
    requires s.flags.zf == Some(z),
    ensures exec_instr(fs, Instr::Jcc { c: Cond::Ne, t: a }, s) matches Some((t, _)) ==> t.rip == if z { s.rip } else { a },
{
}

/// `q`'s `b` holds after a MOV or an ALU instruction that writes its register.
#[verifier::spinoff_prover]
proof fn lemma_b_new(fs: u64, p: Pt, i: Instr, q: Pt, s: MState, t: MState, sp: u64)
    requires did(fs, i, s, t), i is Alu || i is Mov, state_ok(s), has_b(p, s, sp), s.gpr[4] + p.d == sp, keeps_b(p, i, q), q.b matches Some((r, n)) && (kills(i, r as int) || p.b != q.b),
    ensures q.b matches Some((r, n)) ==> t.gpr[r as int] == wrap(sp - n),
{
    hide(exec_instr);
    match i {
        Instr::Mov { dst: Opnd::Reg(g), src, .. } => { lemma_mov_reg(fs, g, src, s); },
        Instr::Alu { dst: Opnd::Reg(g), src: Opnd::Imm(m), .. } => {
            lemma_sub_imm(fs, g, m, s);
            let n0 = p.b->Some_0.1;
            crate::tv_step_opnd::lemma_add_wrap_l(sp - n0, -m as int);
        },
        _ => {},
    }
}

/// `q` has what it says of the point's `b` and `z`, for an instruction that goes on.
#[verifier::spinoff_prover]
proof fn lemma_b_one(fs: u64, p: Pt, i: Instr, q: Pt, s: MState, t: MState, sp: u64)
    requires
        did(fs, i, s, t) || !(i is Alu || i is Mov), rest(i, s, t), state_ok(s), has_b(p, s, sp), s.gpr[4] + p.d == sp, keeps_b(p, i, q),
        i matches Instr::Alu { op: Alu::Cmp, .. } ==> q.d == p.d,
    ensures has_b(q, t, sp),
{
    hide(exec_instr);
    hide(kills);
    if let Some((r, n)) = q.b {
        if !kills(i, r as int) && p.b == q.b { assert(t.gpr[r as int] == s.gpr[r as int]); } else { lemma_b_new(fs, p, i, q, s, t, sp); }
    }
    if q.z {
        if let Instr::Alu { src: Opnd::Reg(g), .. } = i { lemma_cmp(fs, g, s); assert(!kills(i, q.b->Some_0.0 as int)) by { reveal(kills); } }
    }
}

proof fn lemma_b(fs: u64, p: Pt, i: Instr, d: int, s: MState, t: MState, sp: u64)
    requires
        did(fs, i, s, t) || !(i is Alu || i is Mov), rest(i, s, t), state_ok(s), has_b(p, s, sp), s.gpr[4] + p.d == sp,
        i matches Instr::Alu { op: Alu::Cmp, .. } ==> d == p.d,
    ensures b_ok(p, i, d, t, sp),
{
    hide(did);
    hide(rest);
    hide(kills);
    hide(keeps_b);
    hide(has_b);
    assert forall|q: Pt| #[trigger] keeps_b(p, i, q) && q.d == d implies has_b(q, t, sp) by { lemma_b_one(fs, p, i, q, s, t, sp); }
}

/// The step lemmas' common ground: `x` is right, `p` is its point, and `i` took it to `t`.
pub open spec fn ready(img: Image, c: Cert, fs: u64, p: Pt, i: Instr, l: nat, x: Cf, t: MState, ms: Seq<bool>, low: int) -> bool {
    &&& inv(img, c, x, ms, low) && at_pt(c, p, x.s, x.fr.last(), ms.last(), low) && recs_ok(c.recs@) && low >= 0
    &&& forall|j: int| 0 <= j < c.pts@.len() ==> pt_ok(img, c, #[trigger] c.pts@[j])
    &&& step_ok(img, c, p, i, wrap(x.s.rip + l)) && did(fs, i, at_rip(x.s, wrap(x.s.rip + l)), t)
}

proof fn lemma_to_left(img: Image, c: Cert, p: Pt, i: Instr, next: u64, d: int, a: u64)
    requires to(img, c, p, i, next, d, a),
    ensures p.left >= d - p.d, d >= 0,
{
}

proof fn lemma_at_rip(img: Image, s: MState, r: u64)
    requires loaded(img, 0, s),
    ensures loaded(img, 0, at_rip(s, r)),
{
    hide(rel_byte);
    hide(file_byte);
}

#[verifier::spinoff_prover]
proof fn lemma_case_plain(img: Image, c: Cert, fs: u64, p: Pt, i: Instr, l: nat, x: Cf, t: MState, ms: Seq<bool>, low: int, k: nat)
    requires ready(img, c, fs, p, i, l, x, t, ms, low), plain(i), !writes(i, 4), to(img, c, p, i, wrap(x.s.rip + l), p.d as int, wrap(x.s.rip + l)),
    ensures inv(img, c, moved(c.recs@, i, l, x, t, k), ms, low),
{
    hide(loaded);
    hide(to);
    hide(step_ok);
    hide(pt_ok);
    hide(frs_ok);
    hide(quiet);
    hide(exec_instr);
    let next = wrap(x.s.rip + l);
    let s1 = at_rip(x.s, next);
    lemma_at_rip(img, x.s, next);
    lemma_plain(fs, i, s1);
    lemma_kept(img, s1, t);
    lemma_puts(img, p.k@, i, fs, next, s1, t);
    assert(rest(i, x.s, t));
    lemma_b(fs, p, i, p.d as int, s1, t, x.fr.last().sp);
    lemma_to(img, c, p, i, next, p.d as int, x, t, k, ms, low, l);
}

#[verifier::spinoff_prover]
proof fn lemma_case_rsp(img: Image, c: Cert, fs: u64, p: Pt, i: Instr, l: nat, x: Cf, t: MState, ms: Seq<bool>, low: int, k: nat)
    requires ready(img, c, fs, p, i, l, x, t, ms, low), i is Push || i is Pop || (i matches Instr::Alu { dst, .. } && dst == Opnd::Reg(Gpr::Rsp)), !(plain(i) && !writes(i, 4)),
    ensures inv(img, c, moved(c.recs@, i, l, x, t, k), ms, low),
{
    hide(loaded);
    hide(to);
    hide(pt_ok);
    hide(frs_ok);
    hide(quiet);
    hide(exec_instr);
    let next = wrap(x.s.rip + l);
    let s1 = at_rip(x.s, next);
    let d = p.d as int;
    lemma_at_rip(img, x.s, next);
    match i {
        Instr::Push { src } => {
            lemma_push(fs, src, s1);
            lemma_kept(img, s1, t);
            lemma_to_left(img, c, p, i, next, d + 8, next);
            lemma_b(fs, p, i, d + 8, s1, t, x.fr.last().sp);
            lemma_to(img, c, p, i, next, d + 8, x, t, k, ms, low, l);
        },
        Instr::Pop { dst: Opnd::Reg(g) } => {
            lemma_pop(fs, g, s1);
            lemma_kept(img, s1, t);
            lemma_b(fs, p, i, d - 8, s1, t, x.fr.last().sp);
            lemma_to(img, c, p, i, next, d - 8, x, t, k, ms, low, l);
        },
        Instr::Alu { op, w: Width::W8, dst: Opnd::Reg(Gpr::Rsp), src: Opnd::Imm(n) } => {
            let sub = op is Sub;
            lemma_bump(fs, op, n, s1);
            lemma_kept(img, s1, t);
            let e = if sub { d + n } else { d - n };
            lemma_to_left(img, c, p, i, next, e, next);
            lemma_b(fs, p, i, e, s1, t, x.fr.last().sp);
            lemma_to(img, c, p, i, next, e, x, t, k, ms, low, l);
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_case_jump(img: Image, c: Cert, fs: u64, p: Pt, i: Instr, l: nat, x: Cf, t: MState, ms: Seq<bool>, low: int, k: nat)
    requires
        ready(img, c, fs, p, i, l, x, t, ms, low), i is Jmp || i is Jcc,
        i matches Instr::Jmp { t: Target::Ind(_) } ==> forall|j: int| 0 <= j < c.tabs@.len() && (#[trigger] c.tabs@[j]).at == x.s.rip ==> c.tabs@[j].to@.contains(t.rip),
    ensures inv(img, c, moved(c.recs@, i, l, x, t, k), ms, low),
{
    hide(loaded);
    hide(to);
    hide(pt_ok);
    hide(frs_ok);
    hide(quiet);
    hide(exec_instr);
    hide(val_is);
    hide(read_opnd);
    let next = wrap(x.s.rip + l);
    let s1 = at_rip(x.s, next);
    let d = p.d as int;
    lemma_at_rip(img, x.s, next);
    lemma_jumps(fs, i, s1);
    lemma_kept(img, s1, t);
    if let Instr::Jmp { t: Target::Ind(o) } = i {
        if exists|a: u64| val_is(img, p.k@, o, next, a) && #[trigger] to(img, c, p, i, next, d, a) {
            let a = choose|a: u64| val_is(img, p.k@, o, next, a) && #[trigger] to(img, c, p, i, next, d, a);
            lemma_val(img, p.k@, o, next, a, s1);
        } else {
            let j = choose|j: int| 0 <= j < c.tabs@.len() && (#[trigger] c.tabs@[j]).at == p.at
                && forall|h: int| 0 <= h < c.tabs@[j].to@.len() ==> to(img, c, p, i, next, p.d as int, #[trigger] c.tabs@[j].to@[h]);
            assert(c.tabs@[j].to@.contains(t.rip));
        }
    }
    if let Instr::Jcc { c: Cond::Ne, t: a } = i { if p.z { lemma_jne(fs, a, s1, p.b->Some_0.1 == p.d); } }
    assert(to(img, c, p, i, next, d, t.rip));
    lemma_b(fs, p, i, d, s1, t, x.fr.last().sp);
    lemma_to(img, c, p, i, next, d, x, t, k, ms, low, l);
}

#[verifier::spinoff_prover]
proof fn lemma_case_call(img: Image, c: Cert, fs: u64, p: Pt, i: Instr, l: nat, x: Cf, t: MState, ms: Seq<bool>, low: int, k: nat) -> (ns: Seq<bool>)
    requires
        ready(img, c, fs, p, i, l, x, t, ms, low), i is Call,
        ({ let y = moved(c.recs@, i, l, x, t, k); rec_at(c.recs@, y.fr.last().f) matches Some(r) ==> deep(y.fr) <= r.max }),
    ensures inv(img, c, moved(c.recs@, i, l, x, t, k), ns, low),
{
    hide(loaded);
    hide(call_ok);
    hide(pt_ok);
    hide(frs_ok);
    hide(quiet);
    hide(exec_instr);
    hide(val_is);
    hide(read_opnd);
    let next = wrap(x.s.rip + l);
    let s1 = at_rip(x.s, next);
    lemma_at_rip(img, x.s, next);
    if let Instr::Call { t: g } = i {
        lemma_call(fs, g, s1);
        if let Target::Ind(o) = g {
            let a = choose|a: u64| val_is(img, p.k@, o, next, a) && #[trigger] call_ok(c, p, next, a);
            lemma_val(img, p.k@, o, next, a, s1);
        }
    }
    lemma_kept(img, s1, t);
    assert(call_ok(c, p, next, t.rip));
    lemma_into(img, c, p, i, next, x, t, k, ms, low, l)
}

#[verifier::spinoff_prover]
proof fn lemma_case_ret(img: Image, c: Cert, fs: u64, p: Pt, i: Instr, l: nat, x: Cf, t: MState, ms: Seq<bool>, low: int, k: nat) -> (ns: Seq<bool>)
    requires
        ready(img, c, fs, p, i, l, x, t, ms, low), i is Ret,
        t.rip == x.fr.last().ret, forall|r: int| saved(r) ==> #[trigger] t.gpr[r] == x.fr.last().g[r],
    ensures inv(img, c, moved(c.recs@, i, l, x, t, k), ns, low),
{
    hide(loaded);
    hide(pt_ok);
    hide(frs_ok);
    hide(quiet);
    hide(exec_instr);
    let s1 = at_rip(x.s, wrap(x.s.rip + l));
    lemma_at_rip(img, x.s, wrap(x.s.rip + l));
    lemma_jumps(fs, i, s1);
    lemma_kept(img, s1, t);
    lemma_out(img, c, p, i, x, t, k, ms, low, l)
}

/// A system call: `t` is an answer the kernel may give.
#[verifier::spinoff_prover]
proof fn lemma_case_sys(img: Image, c: Cert, p: Pt, l: nat, x: Cf, t: MState, ms: Seq<bool>, low: int, k: nat)
    requires
        inv(img, c, x, ms, low), at_pt(c, p, x.s, x.fr.last(), ms.last(), low), recs_ok(c.recs@),
        forall|j: int| 0 <= j < c.pts@.len() ==> pt_ok(img, c, #[trigger] c.pts@[j]),
        step_ok(img, c, p, Instr::Syscall, wrap(x.s.rip + l)),
        ({ let s1 = at_rip(x.s, wrap(x.s.rip + l)); sys_pre(s1) && state_ok(t) && sys_ret(s1, t) && sys_post(s1, t) }),
    ensures inv(img, c, moved(c.recs@, Instr::Syscall, l, x, t, k), ms, low),
{
    hide(loaded);
    hide(to);
    hide(pt_ok);
    hide(frs_ok);
    hide(sys_pre);
    hide(sys_post);
    let next = wrap(x.s.rip + l);
    let s1 = at_rip(x.s, next);
    lemma_at_rip(img, x.s, next);
    lemma_kept_sys(img, s1, t);
    lemma_b(0, p, Instr::Syscall, p.d as int, s1, t, x.fr.last().sp);
    lemma_to(img, c, p, Instr::Syscall, next, p.d as int, x, t, k, ms, low, l);
}

/// The instruction at `p` is the one the step decodes.
proof fn lemma_dec(img: Image, ctx: Ctx, c: Cert, p: Pt, s: MState) -> (r: (Instr, nat))
    requires pt_ok(img, c, p), loaded(img, 0, s), s.rip == p.at, ctx.code == code_of(img, 0),
    ensures dec(window(ctx, s), s.rip) == Some(r), step_ok(img, c, p, r.0, wrap(s.rip + r.1)),
{
    hide(dec);
    hide(step_ok);
    hide(holds);
    hide(loaded);
    let bs = choose|bs: Seq<u8>| bs.len() == 15 && #[trigger] holds(img, p.at, bs) && match dec(bs, p.at) { Some((i, l)) => step_ok(img, c, p, i, wrap(p.at + l)), None => false };
    let z = Fix { ctx, e: arbitrary(), ret: 0, rsp0: 0, sp: 0, at: s.rip, bs };
    assert(wrap(0 + p.at) == p.at);
    lemma_holds(img, p.at, z, 0, s);
    lemma_fetch(z, s, 0);
    assert(at15(bs, 0) =~= bs);
    dec(bs, p.at)->Some_0
}

/// `lemma_fwd` for an instruction that stays in the function and is no jump.
#[verifier::spinoff_prover]
proof fn lemma_fwd_in(img: Image, c: Cert, ctx: Ctx, e: Env, p: Pt, i: Instr, l: nat, x: Cf, y: Cf, ms: Seq<bool>, low: int)
    requires
        ready(img, c, ctx.fs, p, i, l, x, y.s, ms, low), !(i is Syscall || i is Jmp || i is Jcc || i is Call || i is Ret || i is Ud2),
        y == moved(c.recs@, i, l, x, y.s, y.k),
    ensures inv(img, c, y, ms, low),
{
    hide(exec_instr);
    hide(pt_ok);
    match i {
        Instr::Push { .. } | Instr::Pop { .. } | Instr::Alu { dst: Opnd::Reg(Gpr::Rsp), .. } => {
            if plain(i) && !writes(i, 4) {
                lemma_case_plain(img, c, ctx.fs, p, i, l, x, y.s, ms, low, y.k);
            } else { lemma_case_rsp(img, c, ctx.fs, p, i, l, x, y.s, ms, low, y.k); }
        },
        _ => { lemma_case_plain(img, c, ctx.fs, p, i, l, x, y.s, ms, low, y.k); },
    }
}

/// **One step keeps the invariant.**
#[verifier::spinoff_prover]
proof fn lemma_fwd(img: Image, c: Cert, ctx: Ctx, e: Env, x: Cf, y: Cf, ms: Seq<bool>, low: int) -> (ns: Seq<bool>)
    requires
        inv(img, c, x, ms, low), low >= 0, recs_ok(c.recs@), forall|j: int| 0 <= j < c.pts@.len() ==> pt_ok(img, c, #[trigger] c.pts@[j]),
        ctx.code == code_of(img, 0), env_ok(e), nxt(ctx, e, c.recs@, x) == Some(y), fair(ctx, c, x, y),
    ensures inv(img, c, y, ns, low),
{
    hide(dec);
    hide(exec_instr);
    hide(pt_ok);
    hide(sys_pre);
    hide(sys_post);
    hide(sys_ret);
    let j = choose|j: int| 0 <= j < c.pts@.len() && at_pt(c, #[trigger] c.pts@[j], x.s, x.fr.last(), ms.last(), low);
    let p = c.pts@[j];
    assert(p.at == x.s.rip) by { reveal(at_pt); }
    let (i, l) = lemma_dec(img, ctx, c, p, x.s);
    assert(x.fr.len() > 0) by { reveal(frs_ok); }
    match i {
        Instr::Syscall => { lemma_case_sys(img, c, p, l, x, y.s, ms, low, y.k); ms },
        Instr::Jmp { .. } | Instr::Jcc { .. } => { lemma_case_jump(img, c, ctx.fs, p, i, l, x, y.s, ms, low, y.k); ms },
        Instr::Call { .. } => lemma_case_call(img, c, ctx.fs, p, i, l, x, y.s, ms, low, y.k),
        Instr::Ret => lemma_case_ret(img, c, ctx.fs, p, i, l, x, y.s, ms, low, y.k),
        Instr::Ud2 => { assert(false) by { reveal(exec_instr); } ms },
        _ => { lemma_fwd_in(img, c, ctx, e, p, i, l, x, y, ms, low); ms },
    }
}

/// The invariant is `above`.
proof fn lemma_above(img: Image, c: Cert, ctx: Ctx, x: Cf, ms: Seq<bool>, low: int)
    requires inv(img, c, x, ms, low), forall|j: int| 0 <= j < c.pts@.len() ==> pt_ok(img, c, #[trigger] c.pts@[j]), ctx.code == code_of(img, 0),
    ensures above(ctx, x.s, low),
{
    hide(loaded);
    hide(pt_ok);
    hide(frs_ok);
    hide(dec);
    let j = choose|j: int| 0 <= j < c.pts@.len() && at_pt(c, #[trigger] c.pts@[j], x.s, x.fr.last(), ms.last(), low);
    let p = c.pts@[j];
    let (i, l) = lemma_dec(img, ctx, c, p, x.s);
    assert(nears(i, p.left as int));
    assert forall|j: int| 0 <= j < opnds(i).len() implies near(#[trigger] opnds(i)[j], x.s.gpr[4] - low) by { assert(near(opnds(i)[j], p.left as int)); }
}

proof fn lemma_run(img: Image, c: Cert, ctx: Ctx, e: Env, x: Cf, ms: Seq<bool>, low: int, n: nat)
    requires
        inv(img, c, x, ms, low), low >= 0, recs_ok(c.recs@), forall|j: int| 0 <= j < c.pts@.len() ==> pt_ok(img, c, #[trigger] c.pts@[j]),
        ctx.code == code_of(img, 0), env_ok(e), all_fair(ctx, e, c, x, n),
    ensures follow(ctx, e, c.recs@, x, n) matches Some(y) ==> above(ctx, y.s, low),
    decreases n,
{
    hide(inv);
    hide(pt_ok);
    hide(nxt);
    hide(fair);
    if n == 0 { lemma_above(img, c, ctx, x, ms, low); } else if let Some(y) = nxt(ctx, e, c.recs@, x) {
        let ns = lemma_fwd(img, c, ctx, e, x, y, ms, low);
        lemma_run(img, c, ctx, e, y, ns, low, (n - 1) as nat);
    }
}

/// **A right certificate bounds the stack.**
pub proof fn lemma_bounded(img: Image, c: Cert, at: u64, bound: u64)
    requires cert_ok(img, c, at, bound),
    ensures bounded(img, c, at, bound),
{
    hide(loaded);
    hide(pt_ok);
    hide(above);
    hide(follow);
    hide(all_fair);
    assert forall|e: Env, fs: u64, s: MState, n: nat| #![trigger follow(Ctx { fs, code: code_of(img, 0) }, e, c.recs@, first(s), n)]
        env_ok(e) && loaded(img, 0, s) && state_ok(s) && s.rip == at && s.gpr[4] >= bound && all_fair(Ctx { fs, code: code_of(img, 0) }, e, c, first(s), n)
            implies (follow(Ctx { fs, code: code_of(img, 0) }, e, c.recs@, first(s), n) matches Some(y) ==> above(Ctx { fs, code: code_of(img, 0) }, y.s, s.gpr[4] - bound)) by {
        let (x, ms, low) = (first(s), seq![false], s.gpr[4] - bound);
        let j = choose|j: int| 0 <= j < c.pts@.len() && {
            let p = #[trigger] c.pts@[j];
            p.at == at && p.d == 0 && p.b is None && !p.z && !p.ret && p.f == 0 && p.k@.len() == 0 && p.left <= bound
        };
        assert(x.fr.take(1) =~= x.fr);
        assert(fr_ok(c, x.fr, ms, low, 0));
        assert(at_pt(c, c.pts@[j], x.s, x.fr.last(), ms.last(), low));
        assert(inv(img, c, x, ms, low));
        lemma_run(img, c, Ctx { fs, code: code_of(img, 0) }, e, x, ms, low, n);
    }
}

} // verus!

//! Soundness of the judgement (docs/design/ct-asm.md §10, plan Tasks B3a-e): `cert_ok ==> ct_asm`, by lockstep
//! induction over `run_root` on a relation of concrete pairs to the certificate.
//!
//! The relation (B3a). A run's root fixes a `Frame`: the load base, the return address, the entry `rsp` and each
//! view's base and length, all equal between the two runs (`seed::pub_eq`). An abstract state `a` then
//! - describes one state `s` (`desc`): the frame's mappings hold of `s` (`frame_ok`), every register's kind and
//!   range hold of its value (`val_ok`), every defined flag is defined, every stack slot inside the stack holds a
//!   value its `AbsVal` describes, and the recorded comparison is the flags' (`cmp_ok`);
//! - relates two (`agree`): `Pub` lanes, `Pub` flags, public XMM lanes, public memory intervals inside their regions,
//!   public slot lanes and the image's bytes are equal.
//!
//! The obligations. Each instruction group's step is one predicate, `steps_ok(e, g)`: from `desc` (one run) the step
//! does not fault and lands in a successor state `post` gave, or returns, or halts; from `desc` and `agree` (two runs)
//! both steps leak the same events and land at one successor, both described and agreeing, or their events part at
//! two different `Declass` values (the theorem allows it; each run then goes on alone, which `desc` covers). The
//! operand layer the groups share is `opnd_ok`. Each is proved by a lemma of its own (B3a: the operand layer, the
//! order, the entry and the decoding at a load base; B3b-e: the groups, one `sound_<g>.rs` each), with the frozen
//! signatures listed at `steps_all`. `lemma_cert_ct_given` is the induction: it holds now, given those predicates,
//! and `theorem_cert_ct` (`cert_ok ==> ct_asm`, no other premise) is its corollary once every lemma exists.
//!
//! Declassify (design §6.4, obligation of B3): after the traces part at a `Declass` event, `ct_asm` still demands no
//! fault in either run. `lemma_run1` carries the unary invariant `desc` alone, whatever the taint, so either run
//! keeps the guarantee of no fault on its own.
#[cfg(verus_keep_ghost)]
use crate::elf::{byte_of, loaded, Image};
#[cfg(verus_keep_ghost)]
use crate::seed_wit::lemma_bytes_sum;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge::{covered, insn_at, ok_at, cert_ok, env, seed_state};
#[cfg(verus_keep_ghost)]
use crate::judge_mem::{abs_ea, acc, rd, wr, gpr, Env};
#[cfg(verus_keep_ghost)]
use crate::judge_post::post;
#[cfg(verus_keep_ghost)]
use crate::seed::{entry_ok, in_image, pub_eq, read64, rsp, user_top, view_at, wrap, Seed};
#[cfg(verus_keep_ghost)]
use crate::sem::{decoded, run_root, step, Flags, Leak, MState, Outcome, RunOut, StepOut};
#[cfg(verus_keep_ghost)]
use crate::sem_core::{ea, mapped, read_opnd, wmod, writable, write_opnd};
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::{bit16, bit8, le, pub_at, wf};
#[cfg(verus_keep_ghost)]
use crate::theorem::{ct_asm, ctx_of, parts_at_declass, same_end, same_obs};
use vstd::prelude::*;

verus! {

// ---- the frame ----

/// What a root run fixes and both runs share: the load base, the return address, the entry `rsp`, and each view's
/// base and length at entry.
pub struct Frame { pub b: u64, pub ret: u64, pub rsp0: u64, pub views: Seq<(u64, nat)> }

/// The frame of a run entered at `s` (`entry_ok`): `pub_eq` makes it the same for both runs.
pub open spec fn frame_of(seed: Seed, b: u64, ret: u64, s: MState) -> Frame {
    let vs = seed.views@;
    Frame { b, ret, rsp0: rsp(s), views: Seq::new(vs.len(), |k: int| view_at(s, vs[k])->Some_0) }
}

/// Region `r`'s base address.
pub open spec fn base(f: Frame, r: Region) -> int {
    match r {
        Region::View(k) => if k < f.views.len() { f.views[k as int].0 as int } else { 0 },
        Region::Stack => f.rsp0 as int,
        Region::Image => f.b as int,
    }
}

/// The address of offset `o` of region `r`.
pub open spec fn addr(f: Frame, r: Region, o: int) -> u64 { wrap(base(f, r) + o) }

/// Offset `o` lies inside region `r`: a view's `[0, len)`, the stack's `[-d, 8 + 8 * stack_args)`, an image address.
pub open spec fn in_reg(e: Env, f: Frame, r: Region, o: int) -> bool {
    match r {
        Region::View(k) => k < f.views.len() && 0 <= o < f.views[k as int].1,
        Region::Stack => -(e.depth as int) <= o < 8 + 8 * e.seed.stack_args as int,
        Region::Image => in_image(e.img, f.b, addr(f, r, o)),
    }
}

/// `x` is the address of offset `o` of `r`.
pub open spec fn ptr_off(f: Frame, r: Region, o: int, x: u64) -> bool { x == addr(f, r, o) }

/// `a` is an address of the stack the run may use.
pub open spec fn in_stack_f(e: Env, f: Frame, a: u64) -> bool {
    f.rsp0 as int - e.depth as int <= a as int && (a as int) < f.rsp0 as int + 8 + 8 * e.seed.stack_args as int
}

/// `a` is an address of view `k`.
pub open spec fn in_view_f(f: Frame, k: int, a: u64) -> bool {
    f.views[k].0 as int <= a as int && (a as int) < f.views[k].0 as int + f.views[k].1 as int
}

/// `entry_ok`'s mappings, restated against the frame so that they hold all along a run: the image as loaded, the
/// stack mapped, writable and apart from the image, each view mapped (writable ones writable, apart from the image
/// and every other view) and apart from the stack, and no region wrapping 2^64.
pub open spec fn frame_ok(e: Env, f: Frame, s: MState) -> bool {
    let vs = e.seed.views@;
    let sa = e.seed.stack_args as int;
    &&& s.gpr.len() == 16 && s.xmm.len() == 16
    &&& f.views.len() == vs.len()
    &&& forall|a: u64| #[trigger] s.mem.dom().contains(a) ==> (a as int) < user_top()
    &&& loaded(e.img, f.b, s.mem, s.wr) && f.b % 4096 == 0
    &&& in_image(e.img, f.b, f.ret)
    &&& (f.rsp0 + 8) % 16 == 0 && e.depth <= f.rsp0 && f.rsp0 + 8 + 8 * sa <= user_top()
    &&& forall|a: u64| #[trigger] in_stack_f(e, f, a) ==> s.mem.dom().contains(a) && s.wr.contains(a) && !in_image(e.img, f.b, a)
    &&& forall|k: int| 0 <= k < vs.len() ==> (f.views[k].0 + f.views[k].1 <= 0x1_0000_0000_0000_0000int
        && ((#[trigger] f.views[k]).1 > 0 ==> f.views[k].0 + f.views[k].1 <= user_top()))
    &&& forall|k: int, a: u64| 0 <= k < vs.len() && #[trigger] in_view_f(f, k, a) ==> {
        &&& s.mem.dom().contains(a) && (vs[k].writable ==> s.wr.contains(a))
        &&& !in_stack_f(e, f, a)
        &&& vs[k].writable ==> !in_image(e.img, f.b, a)
        &&& forall|j: int| 0 <= j < vs.len() && j != k && vs[k].writable ==> !#[trigger] in_view_f(f, j, a)
    }
}

// ---- what an abstract value means ----

/// The bound `x < len_k + c`.
pub open spec fn lt_ok(f: Frame, lt: Option<(Sym, i64)>, x: int) -> bool {
    match lt {
        None => true,
        Some((Sym::ViewLen(k), c)) => k < f.views.len() && x < f.views[k as int].1 + c,
    }
}

/// `v` describes the 64-bit value `x` in one run: a number in its range, a pointer at an offset in its range, the
/// code address `b + a`, or the root's return address.
pub open spec fn val_ok(f: Frame, v: AbsVal, x: u64) -> bool {
    match v.kind {
        Kind::Num => v.range.lo <= x as int <= v.range.hi && lt_ok(f, v.range.lt, x as int),
        Kind::Ptr(r) => exists|o: int| #[trigger] ptr_off(f, r, o, x) && v.range.lo <= o <= v.range.hi && lt_ok(f, v.range.lt, o),
        Kind::Code(c) => x == wrap(f.b + c),
        Kind::RetAddr(d) => d == 0 && x == f.ret,
    }
}

/// The public lanes of mask `m` are equal in `x1` and `x2`.
pub open spec fn lanes_eq(m: u8, x1: u64, x2: u64) -> bool {
    forall|j: int| #![trigger byte_of(x1 as int, j)] 0 <= j < 8 && !bit8(m, j) ==> byte_of(x1 as int, j) == byte_of(x2 as int, j)
}

pub open spec fn lanes16_eq(m: u16, x1: u128, x2: u128) -> bool {
    forall|j: int| #![trigger byte_of(x1 as int, j)] 0 <= j < 16 && !bit16(m, j) ==> byte_of(x1 as int, j) == byte_of(x2 as int, j)
}

/// Flag `k` in `cf pf af zf sf of` order.
pub open spec fn flag_at(fl: Flags, k: int) -> Option<bool> {
    if k == 0 { fl.cf } else if k == 1 { fl.pf } else if k == 2 { fl.af } else if k == 3 { fl.zf } else if k == 4 { fl.sf } else { fl.of }
}

/// `Pub` and `Sec` flags are defined.
pub open spec fn flag_ok(t: FlagT, x: Option<bool>) -> bool { t is Undef || x is Some }

/// The flags are those of the recorded comparison on the named registers' current values: `cmp a, b` sets CF to
/// `a < b` and ZF to `a == b` (unsigned, `w`-wide), `test a, a` sets ZF to `a == 0`. What `judge_ctl::refine` reads.
pub open spec fn cmp_ok(c: Option<CmpFact>, s: MState) -> bool {
    match c {
        None => true,
        Some(CmpFact::Cmp { w, a, b }) => {
            let x = s.gpr[gpr_index(a) as int] as int % wmod(w) as int;
            match b {
                Opnd::Reg(r) => {
                    let y = s.gpr[gpr_index(r) as int] as int % wmod(w) as int;
                    s.flags.cf == Some(x < y) && s.flags.zf == Some(x == y)
                },
                Opnd::Imm(k) => {
                    let y = k as int % wmod(w) as int;
                    s.flags.cf == Some(x < y) && s.flags.zf == Some(x == y)
                },
                _ => true,
            }
        },
        Some(CmpFact::Test { w, a }) => s.flags.zf == Some(s.gpr[gpr_index(a) as int] as int % wmod(w) as int == 0),
    }
}

/// A stack slot inside the stack holds a value its `AbsVal` describes.
pub open spec fn slot_ok(e: Env, f: Frame, sl: (i128, AbsVal), s: MState) -> bool {
    (in_reg(e, f, Region::Stack, sl.0 as int) && in_reg(e, f, Region::Stack, sl.0 + 7)) ==> match read64(s, addr(f, Region::Stack, sl.0 as int)) {
        Some(x) => val_ok(f, sl.1, x),
        None => false,
    }
}

/// `a` describes the state `s` of one run.
pub open spec fn desc(e: Env, f: Frame, a: AbsSt, s: MState) -> bool {
    &&& wf(a) && frame_ok(e, f, s)
    &&& forall|k: int| 0 <= k < 16 ==> val_ok(f, #[trigger] a.gpr[k], s.gpr[k])
    &&& forall|k: int| 0 <= k < 6 ==> flag_ok(#[trigger] a.flags[k], flag_at(s.flags, k))
    &&& forall|j: int| 0 <= j < a.stk.len() ==> slot_ok(e, f, #[trigger] a.stk[j], s)
    &&& cmp_ok(a.cmp, s)
}

/// A slot's public lanes agree (inside the stack).
pub open spec fn slot_eq(e: Env, f: Frame, sl: (i128, AbsVal), s1: MState, s2: MState) -> bool {
    (in_reg(e, f, Region::Stack, sl.0 as int) && in_reg(e, f, Region::Stack, sl.0 + 7)) ==> lanes_eq(sl.1.sec,
        read64(s1, addr(f, Region::Stack, sl.0 as int))->Some_0, read64(s2, addr(f, Region::Stack, sl.0 as int))->Some_0)
}

/// `a` relates the states `s1` and `s2` of two runs: what it marks public agrees.
pub open spec fn agree(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState) -> bool {
    &&& forall|k: int| 0 <= k < 16 ==> lanes_eq((#[trigger] a.gpr[k]).sec, s1.gpr[k], s2.gpr[k])
    &&& forall|k: int| 0 <= k < 6 ==> (#[trigger] a.flags[k]) is Pub ==> flag_at(s1.flags, k) == flag_at(s2.flags, k)
    &&& forall|k: int| 0 <= k < 16 ==> lanes16_eq(#[trigger] a.xmm[k], s1.xmm[k], s2.xmm[k])
    &&& forall|r: Region, o: int| #[trigger] pub_at(a, r, o) && in_reg(e, f, r, o) ==> s1.mem[addr(f, r, o)] == s2.mem[addr(f, r, o)]
    &&& forall|j: int| 0 <= j < a.stk.len() ==> slot_eq(e, f, #[trigger] a.stk[j], s1, s2)
    &&& forall|x: u64| #[trigger] in_image(e.img, f.b, x) ==> s1.mem[x] == s2.mem[x]
}

/// The pair relation at an abstract state: both described, agreeing, at one `rip`.
pub open spec fn rel(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState) -> bool {
    desc(e, f, a, s1) && desc(e, f, a, s2) && agree(e, f, a, s1, s2) && s1.rip == s2.rip
}

/// The root has returned (`run_root`'s stop).
pub open spec fn returned(f: Frame, t: MState) -> bool { t.rip == f.ret && t.gpr[4] == f.rsp0 + 8 }

// ---- the step obligations ----

/// The instruction groups of B3b-e.
pub enum Grp { AluMov, Ctl, ShArFl, SseStr }

pub open spec fn grp(i: Instr) -> Grp {
    match i {
        Instr::Alu { .. } | Instr::Mov { .. } | Instr::Movx { .. } | Instr::Lea { .. } | Instr::Xchg { .. } => Grp::AluMov,
        Instr::Push { .. } | Instr::Pop { .. } | Instr::Call { .. } | Instr::Jmp { .. } | Instr::Jcc { .. } | Instr::Ret
            | Instr::Ud2 | Instr::Nop => Grp::Ctl,
        Instr::Sh { .. } | Instr::Shd { .. } | Instr::Un { .. } | Instr::MulDiv { .. } | Instr::Imul { .. }
            | Instr::Bit { .. } | Instr::Setcc { .. } | Instr::Cmov { .. } => Grp::ShArFl,
        Instr::Sse { .. } | Instr::RepMovs { .. } | Instr::RepStos { .. } => Grp::SseStr,
    }
}

/// `i` (image offsets) as the run decodes it at load base `b`: direct targets moved by `b`.
pub open spec fn moved(i: Instr, b: u64) -> Instr {
    match i {
        Instr::Call { t: Target::Direct(x) } => Instr::Call { t: Target::Direct(wrap(b + x)) },
        Instr::Jmp { t: Target::Direct(x) } => Instr::Jmp { t: Target::Direct(wrap(b + x)) },
        Instr::Jcc { c, t } => Instr::Jcc { c, t: wrap(b + t) },
        _ => i,
    }
}

/// `s` is at image offset `pc` and decodes the certificate's instruction there (B3a's `lemma_at_pc`).
pub open spec fn at_pc(e: Env, f: Frame, pc: u64, s: MState) -> bool {
    s.rip == wrap(f.b + pc) && match insn_at(e.img, pc) {
        Some((i, n)) => decoded(s) == Some((moved(i, f.b), n)),
        None => false,
    }
}

/// `t` is at successor `j` and `succ[j]`'s state describes it.
pub open spec fn at_succ(e: Env, f: Frame, succ: Seq<(u64, AbsSt)>, j: int, t: MState) -> bool {
    0 <= j < succ.len() && t.rip == wrap(f.b + succ[j].0) && desc(e, f, succ[j].1, t)
}

/// One run, one step of group `g` at `pc` from a state `a` describes: no fault; a halt, a return, or a successor's
/// state describes the next state.
pub open spec fn one_ok(e: Env, g: Grp, f: Frame, pc: u64, a: AbsSt, s: MState) -> bool {
    match insn_at(e.img, pc) {
        None => true,
        Some((i, n)) => match post(e, i, pc, n, a) {
            None => true,
            Some(succ) => (grp(i) == g && at_pc(e, f, pc, s) && desc(e, f, a, s)) ==> match step(ctx_of(e.img, f.b), s) {
                StepOut::Fault => false,
                StepOut::Halt(_) => true,
                StepOut::Next(t, _) => returned(f, t) || exists|j: int| #[trigger] at_succ(e, f, succ, j, t),
            },
        },
    }
}

/// Two runs, one step of group `g` at `pc` from a related pair: both halt with the same events; or both step with
/// events that part at two different `Declass` values; or both step with the same events and both return, or land
/// at one successor whose state describes both and relates them.
pub open spec fn two_ok(e: Env, g: Grp, f: Frame, pc: u64, a: AbsSt, s1: MState, s2: MState) -> bool {
    match insn_at(e.img, pc) {
        None => true,
        Some((i, n)) => match post(e, i, pc, n, a) {
            None => true,
            Some(succ) => (grp(i) == g && at_pc(e, f, pc, s1) && at_pc(e, f, pc, s2) && desc(e, f, a, s1) && desc(e, f, a, s2)
                && agree(e, f, a, s1, s2)) ==> match (step(ctx_of(e.img, f.b), s1), step(ctx_of(e.img, f.b), s2)) {
                (StepOut::Halt(l1), StepOut::Halt(l2)) => l1 == l2,
                (StepOut::Next(t1, l1), StepOut::Next(t2, l2)) => parts_at_declass(l1, l2) || (l1 == l2 && (
                    (returned(f, t1) && returned(f, t2))
                    || exists|j: int| #[trigger] at_succ(e, f, succ, j, t1) && at_succ(e, f, succ, j, t2) && agree(e, f, succ[j].1, t1, t2))),
                _ => false,
            },
        },
    }
}

/// Group `g`'s steps are sound under `e`.
pub open spec fn steps_ok(e: Env, g: Grp) -> bool {
    &&& forall|f: Frame, pc: u64, a: AbsSt, s: MState| #[trigger] one_ok(e, g, f, pc, a, s)
    &&& forall|f: Frame, pc: u64, a: AbsSt, s1: MState, s2: MState| #[trigger] two_ok(e, g, f, pc, a, s1, s2)
}

/// Every group's steps are sound. The frozen lemmas (B3b-e, each in `sound_<g>.rs`, each free to `requires
/// opnd_ok(e)`):
/// - `pub proof fn lemma_step_alu_mov(e: Env) requires opnd_ok(e) ensures steps_ok(e, Grp::AluMov)` (B3b: ALU, MOV,
///   MOVZX/MOVSX, LEA, XCHG);
/// - `pub proof fn lemma_step_ctl(e: Env) requires opnd_ok(e) ensures steps_ok(e, Grp::Ctl)` (B3c: PUSH, POP, CALL,
///   JMP, Jcc, RET, UD2, NOP; terminal calls and declassify);
/// - `pub proof fn lemma_step_sh_ar_fl(e: Env) requires opnd_ok(e) ensures steps_ok(e, Grp::ShArFl)` (B3d: shifts,
///   unary and multiply, BT*, SETcc, CMOVcc);
/// - `pub proof fn lemma_step_sse_str(e: Env) requires opnd_ok(e) ensures steps_ok(e, Grp::SseStr)` (B3e: SSE and
///   `rep movs`/`rep stos`).
pub open spec fn steps_all(e: Env) -> bool {
    steps_ok(e, Grp::AluMov) && steps_ok(e, Grp::Ctl) && steps_ok(e, Grp::ShArFl) && steps_ok(e, Grp::SseStr)
}

// ---- the operand layer (B3a proves `opnd_ok`; B3b-e may assume it) ----

/// The effective address `abs_ea` abstracts: one run's value, two runs' public lanes.
pub open spec fn ea1(e: Env, f: Frame, a: AbsSt, s: MState, m: Mem, nx: u64) -> bool {
    desc(e, f, a, s) ==> val_ok(f, abs_ea(a, m, nx), ea(s, m, wrap(f.b + nx)))
}

pub open spec fn ea2(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, m: Mem, nx: u64) -> bool {
    (desc(e, f, a, s1) && desc(e, f, a, s2) && agree(e, f, a, s1, s2))
        ==> lanes_eq(abs_ea(a, m, nx).sec, ea(s1, m, wrap(f.b + nx)), ea(s2, m, wrap(f.b + nx)))
}

/// An access `acc` allows: its `n` bytes are mapped (writable if `w`), its address is an offset of `rg` into `r`, and
/// every byte is inside `r`; two runs access the same address.
pub open spec fn acc1(e: Env, f: Frame, a: AbsSt, s: MState, m: Mem, nx: u64, n: nat, w: bool) -> bool {
    match acc(e, a, m, nx, n, w) {
        None => true,
        Some((r, rg)) => desc(e, f, a, s) ==> {
            let x = ea(s, m, wrap(f.b + nx));
            &&& mapped(s, x, n) && (w ==> writable(s, x, n))
            &&& exists|o: int| #[trigger] ptr_off(f, r, o, x) && rg.lo <= o <= rg.hi
                && forall|j: int| 0 <= j < n ==> #[trigger] in_reg(e, f, r, o + j)
        },
    }
}

pub open spec fn acc2(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, m: Mem, nx: u64, n: nat, w: bool) -> bool {
    acc(e, a, m, nx, n, w) is Some ==> (desc(e, f, a, s1) && desc(e, f, a, s2) && agree(e, f, a, s1, s2))
        ==> ea(s1, m, wrap(f.b + nx)) == ea(s2, m, wrap(f.b + nx))
}

/// A read `rd` allows does not fault and reads a value its result describes; two runs leak the same and read equal
/// public lanes.
pub open spec fn rd1(e: Env, f: Frame, a: AbsSt, s: MState, o: Opnd, w: Width, nx: u64) -> bool {
    match rd(e, a, o, w, nx) {
        None => true,
        Some(v) => desc(e, f, a, s) ==> match read_opnd(s, o, w, wrap(f.b + nx)) {
            Some((x, _)) => val_ok(f, v, x),
            None => false,
        },
    }
}

pub open spec fn rd2(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, o: Opnd, w: Width, nx: u64) -> bool {
    match rd(e, a, o, w, nx) {
        None => true,
        Some(v) => (desc(e, f, a, s1) && desc(e, f, a, s2) && agree(e, f, a, s1, s2))
            ==> match (read_opnd(s1, o, w, wrap(f.b + nx)), read_opnd(s2, o, w, wrap(f.b + nx))) {
            (Some((x1, l1)), Some((x2, l2))) => l1 == l2 && lanes_eq(v.sec, x1, x2),
            _ => false,
        },
    }
}

/// A write `wr` allows (the flags' origin already cleared) of a value `v` describes does not fault and leaves a
/// state `wr`'s result describes; two runs writing values with equal public lanes leak the same and stay related.
pub open spec fn wr1(e: Env, f: Frame, a: AbsSt, s: MState, o: Opnd, w: Width, v: AbsVal, x: u64, nx: u64) -> bool {
    match wr(e, a, o, w, v, nx) {
        None => true,
        Some(a2) => (desc(e, f, a, s) && a.cmp is None && val_ok(f, v, x)) ==> match write_opnd(s, o, w, x, wrap(f.b + nx)) {
            Some((t, _)) => desc(e, f, a2, t),
            None => false,
        },
    }
}

pub open spec fn wr2(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, o: Opnd, w: Width, v: AbsVal, x1: u64, x2: u64,
    nx: u64) -> bool {
    match wr(e, a, o, w, v, nx) {
        None => true,
        Some(a2) => (desc(e, f, a, s1) && desc(e, f, a, s2) && agree(e, f, a, s1, s2) && a.cmp is None
            && val_ok(f, v, x1) && val_ok(f, v, x2) && lanes_eq(v.sec, x1, x2))
            ==> match (write_opnd(s1, o, w, x1, wrap(f.b + nx)), write_opnd(s2, o, w, x2, wrap(f.b + nx))) {
            (Some((t1, l1)), Some((t2, l2))) => l1 == l2 && agree(e, f, a2, t1, t2),
            _ => false,
        },
    }
}

/// The operand layer is sound under `e` (B3a).
pub open spec fn opnd_ok(e: Env) -> bool {
    &&& forall|f: Frame, a: AbsSt, s: MState, m: Mem, nx: u64| #[trigger] ea1(e, f, a, s, m, nx)
    &&& forall|f: Frame, a: AbsSt, s1: MState, s2: MState, m: Mem, nx: u64| #[trigger] ea2(e, f, a, s1, s2, m, nx)
    &&& forall|f: Frame, a: AbsSt, s: MState, m: Mem, nx: u64, n: nat, w: bool| #[trigger] acc1(e, f, a, s, m, nx, n, w)
    &&& forall|f: Frame, a: AbsSt, s1: MState, s2: MState, m: Mem, nx: u64, n: nat, w: bool|
        #[trigger] acc2(e, f, a, s1, s2, m, nx, n, w)
    &&& forall|f: Frame, a: AbsSt, s: MState, o: Opnd, w: Width, nx: u64| #[trigger] rd1(e, f, a, s, o, w, nx)
    &&& forall|f: Frame, a: AbsSt, s1: MState, s2: MState, o: Opnd, w: Width, nx: u64| #[trigger] rd2(e, f, a, s1, s2, o, w, nx)
    &&& forall|f: Frame, a: AbsSt, s: MState, o: Opnd, w: Width, v: AbsVal, x: u64, nx: u64| #[trigger] wr1(e, f, a, s, o, w, v, x, nx)
    &&& forall|f: Frame, a: AbsSt, s1: MState, s2: MState, o: Opnd, w: Width, v: AbsVal, x1: u64, x2: u64, nx: u64|
        #[trigger] wr2(e, f, a, s1, s2, o, w, v, x1, x2, nx)
}

// ---- B3a's own obligations, proved below or pending (each named for the lemma that proves it) ----

/// `lemma_le_desc`, `lemma_le_agree`: the order is sound.
pub open spec fn le_sound(e: Env) -> bool {
    &&& forall|f: Frame, a: AbsSt, b: AbsSt, s: MState| le(a, b) && #[trigger] desc(e, f, a, s) ==> #[trigger] desc(e, f, b, s)
    &&& forall|f: Frame, a: AbsSt, b: AbsSt, s1: MState, s2: MState| le(a, b) && #[trigger] agree(e, f, a, s1, s2)
        ==> #[trigger] agree(e, f, b, s1, s2)
}

/// `lemma_at_pc`: a described state at `wrap(b + pc)` decodes the certificate's instruction.
pub open spec fn dec_sound(e: Env) -> bool {
    forall|f: Frame, pc: u64, s: MState| #![trigger at_pc(e, f, pc, s)]
        frame_ok(e, f, s) && s.rip == wrap(f.b + pc) && insn_at(e.img, pc) is Some ==> at_pc(e, f, pc, s)
}

/// `lemma_entry`: the seed's state describes and relates two entry states.
pub open spec fn entry_sound(img: Image, seed: Seed, d: nat) -> bool {
    forall|b: u64, sym: u64, ret: u64, s1: MState, s2: MState| #![trigger entry_ok(img, b, sym, ret, seed, d, s1), entry_ok(img, b, sym, ret, seed, d, s2)]
        entry_ok(img, b, sym, ret, seed, d, s1) && entry_ok(img, b, sym, ret, seed, d, s2) && pub_eq(img, b, seed, s1, s2) ==> {
            let e = env(img, seed, d);
            let f = frame_of(seed, b, ret, s1);
            rel(e, f, seed_state(seed), s1, s2)
        }
}

// ---- the induction ----

pub open spec fn all_ok(e: Env, at: Seq<(u64, AbsState)>) -> bool { forall|k: int| 0 <= k < at.len() ==> #[trigger] ok_at(e, at, k) }

pub proof fn lemma_steps_grp(e: Env, i: Instr)
    requires steps_all(e),
    ensures steps_ok(e, grp(i)),
{
}

/// A run from a state an entry describes never faults (the unary invariant; after two runs' traces part at a
/// `Declass` event each goes on under it alone).
pub proof fn lemma_run1(e: Env, f: Frame, at: Seq<(u64, AbsState)>, k: int, s: MState, n: nat)
    requires
        all_ok(e, at), steps_all(e), le_sound(e), dec_sound(e),
        0 <= k < at.len(), s.rip == wrap(f.b + at[k].0), desc(e, f, at[k].1@, s),
    ensures !(run_root(ctx_of(e.img, f.b), s, f.ret, f.rsp0, n).outcome is Faulted),
    decreases n,
{
    let c = ctx_of(e.img, f.b);
    if returned(f, s) || n == 0 {
    } else {
        let pc = at[k].0;
        let a = at[k].1@;
        assert(ok_at(e, at, k));
        let (i, len) = insn_at(e.img, pc)->Some_0;
        let succ = post(e, i, pc, len, a)->Some_0;
        assert(at_pc(e, f, pc, s));
        lemma_steps_grp(e, i);
        assert(one_ok(e, grp(i), f, pc, a, s));
        match step(c, s) {
            StepOut::Next(t, l) => {
                if returned(f, t) {
                    assert(run_root(c, t, f.ret, f.rsp0, (n - 1) as nat).outcome is Returned);
                } else {
                    let j = choose|j: int| #[trigger] at_succ(e, f, succ, j, t);
                    assert(covered(at, succ[j].0, succ[j].1));
                    let k2 = choose|k2: int| 0 <= k2 < at.len() && #[trigger] at[k2].0 == succ[j].0 && le(succ[j].1, at[k2].1@);
                    assert(desc(e, f, at[k2].1@, t));
                    lemma_run1(e, f, at, k2, t, (n - 1) as nat);
                }
            },
            _ => {},
        }
    }
}

/// All 8 lanes public: the values are equal.
pub proof fn lemma_lanes_all(x1: u64, x2: u64)
    requires lanes_eq(0u8, x1, x2),
    ensures x1 == x2,
{
    assert forall|j: int| 0 <= j < 8 implies byte_of(x1 as int, j) == byte_of(x2 as int, j) by {
        let k = j as u8;
        assert((0u8 >> k) & 1u8 == 0u8) by (bit_vector);
    }
    lemma_bytes_sum(x1);
    lemma_bytes_sum(x2);
}

/// Events that part at a `Declass` still part with anything appended.
pub proof fn lemma_parts_ext(l1: Seq<Leak>, l2: Seq<Leak>, x: Seq<Leak>, y: Seq<Leak>)
    requires parts_at_declass(l1, l2),
    ensures parts_at_declass(l1 + x, l2 + y),
{
    let k = choose|k: int| #![trigger l1[k], l2[k]] 0 <= k < l1.len() && k < l2.len() && l1.subrange(0, k) == l2.subrange(0, k)
        && l1[k] is Declass && l2[k] is Declass && l1[k] != l2[k];
    assert((l1 + x).subrange(0, k) == l1.subrange(0, k));
    assert((l2 + y).subrange(0, k) == l2.subrange(0, k));
    assert((l1 + x)[k] == l1[k] && (l2 + y)[k] == l2[k]);
}

/// The same events before two runs that observe alike: they still do.
pub proof fn lemma_obs_prefix(l: Seq<Leak>, r1: RunOut, r2: RunOut)
    requires same_obs(r1, r2),
    ensures same_obs(RunOut { trace: l + r1.trace, outcome: r1.outcome }, RunOut { trace: l + r2.trace, outcome: r2.outcome }),
{
    if !(r1.trace == r2.trace && same_end(r1.outcome, r2.outcome)) {
        let (t1, t2) = (r1.trace, r2.trace);
        let k = choose|k: int| #![trigger t1[k], t2[k]] 0 <= k < t1.len() && k < t2.len() && t1.subrange(0, k) == t2.subrange(0, k)
            && t1[k] is Declass && t2[k] is Declass && t1[k] != t2[k];
        let k2 = l.len() + k;
        assert((l + t1).subrange(0, k2) == l + t1.subrange(0, k));
        assert((l + t2).subrange(0, k2) == l + t2.subrange(0, k));
        assert((l + t1)[k2] == t1[k] && (l + t2)[k2] == t2[k]);
    }
}

/// Two runs from a related pair at an entry never fault and observe alike (the lockstep induction).
pub proof fn lemma_run2(e: Env, f: Frame, at: Seq<(u64, AbsState)>, k: int, s1: MState, s2: MState, n: nat)
    requires
        all_ok(e, at), steps_all(e), le_sound(e), dec_sound(e),
        0 <= k < at.len(), s1.rip == wrap(f.b + at[k].0), rel(e, f, at[k].1@, s1, s2),
    ensures ({
        let r1 = run_root(ctx_of(e.img, f.b), s1, f.ret, f.rsp0, n);
        let r2 = run_root(ctx_of(e.img, f.b), s2, f.ret, f.rsp0, n);
        !(r1.outcome is Faulted) && !(r2.outcome is Faulted) && same_obs(r1, r2)
    }),
    decreases n,
{
    let c = ctx_of(e.img, f.b);
    let pc = at[k].0;
    let a = at[k].1@;
    assert(ok_at(e, at, k));
    let (i, len) = insn_at(e.img, pc)->Some_0;
    let succ = post(e, i, pc, len, a)->Some_0;
    // `post` demands a public `rsp`, so both runs return together
    assert(a.gpr[4].sec == 0);
    assert(lanes_eq(a.gpr[4].sec, s1.gpr[4], s2.gpr[4]));
    lemma_lanes_all(s1.gpr[4], s2.gpr[4]);
    lemma_run1(e, f, at, k, s1, n);
    lemma_run1(e, f, at, k, s2, n);
    if returned(f, s1) || n == 0 {
    } else {
        assert(at_pc(e, f, pc, s1));
        assert(at_pc(e, f, pc, s2));
        lemma_steps_grp(e, i);
        assert(two_ok(e, grp(i), f, pc, a, s1, s2));
        match (step(c, s1), step(c, s2)) {
            (StepOut::Next(t1, l1), StepOut::Next(t2, l2)) => {
                let r1 = run_root(c, t1, f.ret, f.rsp0, (n - 1) as nat);
                let r2 = run_root(c, t2, f.ret, f.rsp0, (n - 1) as nat);
                if parts_at_declass(l1, l2) {
                    lemma_parts_ext(l1, l2, r1.trace, r2.trace);
                } else if returned(f, t1) && returned(f, t2) {
                    assert(r1.trace == Seq::<Leak>::empty() && r2.trace == Seq::<Leak>::empty());
                } else {
                    let j = choose|j: int| #[trigger] at_succ(e, f, succ, j, t1) && at_succ(e, f, succ, j, t2)
                        && agree(e, f, succ[j].1, t1, t2);
                    assert(covered(at, succ[j].0, succ[j].1));
                    let k2 = choose|k2: int| 0 <= k2 < at.len() && #[trigger] at[k2].0 == succ[j].0 && le(succ[j].1, at[k2].1@);
                    assert(desc(e, f, at[k2].1@, t1));
                    assert(desc(e, f, at[k2].1@, t2));
                    assert(agree(e, f, at[k2].1@, t1, t2));
                    lemma_run2(e, f, at, k2, t1, t2, (n - 1) as nat);
                    lemma_obs_prefix(l1, r1, r2);
                }
            },
            _ => {},
        }
    }
}

/// The theorem, given the step obligations and B3a's pending ones (`le_sound`, `dec_sound`, `entry_sound`).
/// `theorem_cert_ct` is this with every premise but `cert_ok` discharged by its lemma.
pub proof fn lemma_cert_ct_given(img: Image, sym: u64, seed: Seed, cert: Cert)
    requires
        cert_ok(img, sym, seed, cert),
        steps_all(env(img, seed, cert.depth as nat)),
        le_sound(env(img, seed, cert.depth as nat)),
        dec_sound(env(img, seed, cert.depth as nat)),
        entry_sound(img, seed, cert.depth as nat),
    ensures ct_asm(img, sym, seed, cert.depth as nat),
{
    let d = cert.depth as nat;
    let e = env(img, seed, d);
    let at = cert.at@;
    assert forall|b: u64, ret: u64, s1: MState, s2: MState, n: nat|
        #![trigger run_root(ctx_of(img, b), s1, ret, rsp(s1), n), run_root(ctx_of(img, b), s2, ret, rsp(s2), n)]
        entry_ok(img, b, sym, ret, seed, d, s1) && entry_ok(img, b, sym, ret, seed, d, s2) && pub_eq(img, b, seed, s1, s2) implies
            !(run_root(ctx_of(img, b), s1, ret, rsp(s1), n).outcome is Faulted)
            && !(run_root(ctx_of(img, b), s2, ret, rsp(s2), n).outcome is Faulted)
            && same_obs(run_root(ctx_of(img, b), s1, ret, rsp(s1), n), run_root(ctx_of(img, b), s2, ret, rsp(s2), n)) by {
        let f = frame_of(seed, b, ret, s1);
        assert(rel(e, f, seed_state(seed), s1, s2));
        let k = choose|k: int| 0 <= k < at.len() && #[trigger] at[k].0 == sym && le(seed_state(seed), at[k].1@);
        assert(desc(e, f, at[k].1@, s1));
        assert(desc(e, f, at[k].1@, s2));
        assert(agree(e, f, at[k].1@, s1, s2));
        assert(all_ok(e, at));
        lemma_run2(e, f, at, k, s1, s2, n);
    }
}

} // verus!

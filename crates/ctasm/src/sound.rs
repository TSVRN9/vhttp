//! Soundness of the judgement (docs/design/ct-asm.md §10, plan Tasks B3a-e): `cert_ok ==> ct_asm`, by lockstep
//! induction over `run_root` on a relation of concrete pairs to the certificate.
//!
//! The relation (B3a). A run's root fixes a `Frame`: the load base, the return address, the entry `rsp` and each
//! view's base and length, all equal between the two runs (`seed::pub_eq`). An abstract state `a` then
//! - describes one state `s` (`desc`): the frame's mappings hold of `s` (`frame_ok`), every register's kind and
//!   range hold of its value (`val_ok`), every defined flag is defined, every stack slot inside the stack holds a
//!   value its `AbsVal` describes, and the recorded comparison is the flags' (`cmp_ok`);
//! - with its facts holds of `s` (`rel::rel_ok`, NUM): kept beside `desc` in the induction, the step premises and
//!   `le_sound`, not inside `desc`, since a step's lemmas build `desc` of new states whose old facts no longer hold;
//!   a successor's facts are `rel::rel_post`'s, their obligation `rel_steps`;
//! - relates two (`agree`): `Pub` lanes, `Pub` flags, public XMM lanes, public memory intervals inside their regions,
//!   public slot lanes and the image's bytes are equal.
//!
//! The obligations. Each instruction group's step is one predicate, `steps_ok(e, g)`: from `desc` (one run) the step
//! does not fault and lands in a successor state `post` gave, or returns, or halts; from `desc` and `agree` (two runs)
//! both steps leak the same events and land at one successor, both described and agreeing, or their events part at
//! two different `Declass` values (the theorem allows it; each run then goes on alone, which `desc` covers). The
//! operand layer the groups share is `opnd_ok`. Each is proved by a lemma of its own (B3a: the operand layer, the
//! order, the entry and the decoding at a load base; B3b-e: the groups, one `sound_<g>.rs` each), with the frozen
//! signatures listed at `steps_all`. `lemma_cert_ct_given` is the induction, given `steps_all`. The operand layer is
//! proved (`sound_opnd::lemma_opnd_ok`, over `sound_val`, `sound_acc`, `sound_rd` and `sound_wr`), so
//! `sound_opnd::lemma_cert_ct_steps` needs only `cert_ok` and `opnd_ok ==> steps_all`; `theorem_cert_ct`
//! (`cert_ok ==> ct_asm`, no other premise) is its corollary once the four group lemmas exist.
//!
//! Declassify (design §6.4, obligation of B3): after the traces part at a `Declass` event, `ct_asm` still demands no
//! fault in either run. `lemma_run1` carries the unary invariant `desc` (with `rel_ok`) alone, whatever the taint, so either run
//! keeps the guarantee of no fault on its own.
#[cfg(verus_keep_ghost)]
use crate::elf::{byte_of, covers, loaded, mem_byte, seg_hit, seg_idx, Image};
#[cfg(verus_keep_ghost)]
use crate::decode::{encodes, lemma_unambiguous, rebase, sub64, MAX_LEN};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_mod_sub_multiples_vanish;
#[cfg(verus_keep_ghost)]
use crate::seed_wit::lemma_bytes_sum;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge::{cert_ok, code_at, code_byte, covered, env, insn_at, ok_at, seed_state, succ_at};
#[cfg(verus_keep_ghost)]
use crate::rel::{rel_none, rel_ok, rel_post, with_rel, NumRelS};
#[cfg(verus_keep_ghost)]
use crate::judge_mem::{abs_ea, acc, rd, wr, gpr, Env};
#[cfg(verus_keep_ghost)]
use crate::judge_post::post;
#[cfg(verus_keep_ghost)]
use crate::seed::{entry_ok, in_image, pub_eq, read64, rsp, user_top, view_at, wrap, ArgView, Seed, ViewLen};
#[cfg(verus_keep_ghost)]
use crate::sem::{decoded, fetch, run_root, step, Flags, Leak, MState, Outcome, RunOut, StepOut};
#[cfg(verus_keep_ghost)]
use crate::sem_core::{ea, mapped, read_opnd, wmod, writable, write_opnd};
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::{bit16, bit8, le_base, le_cert, le_flag, le_range, le_sec16, le_sec8, le_val, pub_at, stk_slot_ok, wf};
#[cfg(verus_keep_ghost)]
use crate::theorem::{ct_asm, ctx_of, parts_at_declass, same_end, same_obs};
use vstd::prelude::*;

verus! {

// ---- the frame ----

/// What a root run fixes and both runs share: the load base, the return address, the entry `rsp`, and each view's
/// base and length at entry.
pub struct Frame { pub b: u64, pub ret: u64, pub rsp0: u64, pub views: Seq<(u64, nat)> }

/// The frame of a run entered at `s` (`entry_ok`): `pub_eq` makes it the same for both runs. Opaque: read it through
/// `lemma_frame_of`.
#[verifier::opaque]
pub open spec fn frame_of(seed: Seed, b: u64, ret: u64, s: MState) -> Frame {
    let vs = seed.views@;
    Frame { b, ret, rsp0: rsp(s), views: Seq::new(vs.len(), |k: int| va(s, vs[k])->Some_0) }
}

/// `view_at`, opaque (its stack reads unfold into `read64`'s quantifier).
#[verifier::opaque]
pub open spec fn va(s: MState, v: ArgView) -> Option<(u64, nat)> { view_at(s, v) }

pub proof fn lemma_frame_of(seed: Seed, b: u64, ret: u64, s: MState)
    ensures ({
        let f = frame_of(seed, b, ret, s);
        &&& f.b == b && f.ret == ret && f.rsp0 == rsp(s) && f.views.len() == seed.views@.len()
        &&& forall|k: int| 0 <= k < seed.views@.len() ==> #[trigger] f.views[k] == va(s, seed.views@[k])->Some_0
    }),
{
    reveal(frame_of);
}

/// Region `r`'s base address.
pub open spec fn base(f: Frame, r: Region) -> int {
    match r {
        Region::View(k) => if k < f.views.len() { f.views[k as int].0 as int } else { 0 },
        Region::Stack => f.rsp0 as int,
        Region::Image => f.b as int,
        Region::Len(k) => if k < f.views.len() && f.views[k as int].1 < 0x1_0000_0000_0000_0000int { f.views[k as int].1 as int } else { 0 },
    }
}

/// The address of offset `o` of region `r`.
pub open spec fn addr(f: Frame, r: Region, o: int) -> u64 { wrap(base(f, r) + o) }

/// Offset `o` lies inside region `r`: a view's `[0, len)`, the stack's `[-d, 8 + 8 * stack_args)`, an image address.
pub open spec fn in_reg(e: Env, f: Frame, r: Region, o: int) -> bool {
    match r {
        Region::View(k) => k < f.views.len() && 0 <= o < f.views[k as int].1,
        Region::Stack => -(e.depth as int) <= o < 8 + 8 * e.seed.stack_args as int,
        Region::Image => crate::seed::in_image_ro(e.img, f.b, addr(f, r, o)),
        Region::Len(_) => false,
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
/// and every other view) and apart from the stack, no region wrapping 2^64, and a fixed-size view's length its size.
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
        && ((#[trigger] f.views[k]).1 > 0 ==> f.views[k].0 + f.views[k].1 <= user_top())
        && (vs[k].len matches ViewLen::Fixed(n) ==> f.views[k].1 == n))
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
        Kind::Num => if v.range.lo < 0 { num_win(f, v.range, x) } else { v.range.lo <= x as int <= v.range.hi && lt_ok(f, v.range.lt, x as int) },
        Kind::Ptr(r) => exists|o: int| #[trigger] ptr_off(f, r, o, x) && v.range.lo <= o <= v.range.hi && lt_ok(f, v.range.lt, o),
        Kind::Code(c) => x == wrap(f.b + c),
        Kind::RetAddr(d) => d == 0 && x == f.ret,
    }
}

/// `o` lies in `r` and meets its bound.
pub open spec fn win_at(f: Frame, r: Range, o: int) -> bool { r.lo <= o <= r.hi && lt_ok(f, r.lt, o) }

/// A number in a signed window (§15.2 N2): its representative, `x` or `x - 2^64`, lies in `r` (a window inside
/// `(-2^64, 2^64)` holds one value per representative). Opaque: a number read in `[0, 2^64)` never needs it.
#[verifier::opaque]
pub open spec fn num_win(f: Frame, r: Range, x: u64) -> bool { win_at(f, r, x as int) || win_at(f, r, x - 0x1_0000_0000_0000_0000int) }

/// `x`'s representative in `r` (`lemma_win_val`): `x - 2^64` if the window reaches it, else `x` (the lower one, as a
/// bound `lt` that holds of `x` holds of it).
pub open spec fn num_rep(r: Range, x: u64) -> int { if x - 0x1_0000_0000_0000_0000int >= r.lo { x - 0x1_0000_0000_0000_0000int } else { x as int } }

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
/// `a < b` and ZF to `a == b` (unsigned, `w`-wide), `test a, a` and a result in `a` set ZF to `a == 0`, a slot
/// comparison is `slot_cmp`, a carry fact (`Car`) ZF as a result and CF by `car_cf`, `test a, k` (`TestK`) ZF as
/// `alu_val`'s `a & k`. What `judge_ctl::refine` reads.
pub open spec fn cmp_ok(e: Env, f: Frame, c: Option<CmpFact>, s: MState) -> bool {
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
        Some(CmpFact::Test { w, a }) | Some(CmpFact::Res { w, a }) =>
            s.flags.zf == Some(s.gpr[gpr_index(a) as int] as int % wmod(w) as int == 0),
        Some(CmpFact::Slot { a, o, swap }) => slot_cmp(e, f, o as int, swap, s.gpr[gpr_index(a) as int], s.flags, s.mem),
        Some(CmpFact::Car { a, b, sub }) => car_ok(sub, s.gpr[gpr_index(a) as int], opv(b, s.gpr), s.flags),
        Some(CmpFact::TestK { w, a, k }) => s.flags.zf == Some(tst_z(w, s.gpr[gpr_index(a) as int], k)),
    }
}

/// `test x, k` (an immediate, `w`-wide) sets ZF: `x & k` is 0 at width `w` (SDM TEST, `sem_alu::alu_exec`'s reads).
pub open spec fn tst_z(w: Width, x: u64, k: i64) -> bool {
    crate::sem_alu::alu_val(Alu::Test, w, (x as nat % wmod(w)) as u64, (k as int % wmod(w) as int) as u64, false) as nat % wmod(w) == 0
}

/// A carry fact's second operand: a register's value or an immediate's 64-bit value.
pub open spec fn opv(b: Opnd, g: Seq<u64>) -> Option<int> {
    match b { Opnd::Reg(r) => Some(g[gpr_index(r) as int] as int), Opnd::Imm(k) => Some(k as int % wmod(Width::W8) as int), _ => None }
}

/// C1: the flags after a 64-bit `add` (`sub`: `sub`) whose result is `x`, second operand `y`: ZF as `Res`, CF by
/// `car_cf`. Opaque (`desc` carries it everywhere; only the carry rules read it).
#[verifier::opaque]
pub open spec fn car_ok(sub: bool, x: u64, y: Option<int>, fl: Flags) -> bool {
    &&& fl.zf == Some(x as int % wmod(Width::W8) as int == 0)
    &&& match y { Some(v) => fl.cf == Some(car_cf(sub, x as int, v)), None => true }
}

/// C1: CF after a 64-bit `add` (`sub`: `sub`) whose result is `x` and whose second operand is `y` (SDM ADD, SUB: the
/// carry out, the borrow): `x < y` after `add`, `x + y >= 2^64` after `sub`.
pub open spec fn car_cf(sub: bool, x: int, y: int) -> bool { if sub { x + y >= 0x1_0000_0000_0000_0000int } else { x < y } }

/// `cmp x, [o]` (`swap`: `cmp [o], x`), `x`'s value `xv`, on the 8 bytes of stack slot `o` in `mem`, which lie
/// inside the stack: CF is the unsigned `<`, ZF the `==`, of the two 64-bit values in `fl`. Opaque, and over the
/// parts of the state it reads, so a step that keeps them keeps it unrevealed.
#[verifier::opaque]
pub open spec fn slot_cmp(e: Env, f: Frame, o: int, swap: bool, xv: u64, fl: Flags, mem: Map<u64, u8>) -> bool {
    &&& in_reg(e, f, Region::Stack, o) && in_reg(e, f, Region::Stack, o + 7)
    &&& read64(mem_st(mem), addr(f, Region::Stack, o)) matches Some(y) && {
        let (p, q) = if swap { (y as int, xv as int) } else { (xv as int, y as int) };
        fl.cf == Some(p < q) && fl.zf == Some(p == q)
    }
}

/// A state with memory `mem` alone (`read64` reads nothing else).
pub open spec fn mem_st(mem: Map<u64, u8>) -> MState {
    MState { rip: 0, gpr: Seq::empty(), xmm: Seq::empty(), flags: Flags { cf: None, pf: None, af: None, zf: None, sf: None, of: None },
        mem, wr: Set::empty() }
}

pub proof fn lemma_mem_st(s: MState, a: u64)
    ensures read64(mem_st(s.mem), a) == read64(s, a),
{
}

/// A stack slot inside the stack holds a value its `AbsVal` describes.
pub open spec fn slot_ok(e: Env, f: Frame, sl: (i128, AbsVal), s: MState) -> bool {
    (in_reg(e, f, Region::Stack, sl.0 as int) && in_reg(e, f, Region::Stack, sl.0 + 7)) ==> match read64(s, addr(f, Region::Stack, sl.0 as int)) {
        Some(x) => val_ok(f, sl.1, x),
        None => false,
    }
}

/// Each length range holds view `k`'s length (DOM-LEN). Opaque: it depends on the frame alone, so a step that keeps
/// `lens` keeps it without looking inside.
#[verifier::opaque]
pub open spec fn lens_ok(f: Frame, l: Seq<(i128, i128)>) -> bool {
    l.len() <= f.views.len() && forall|k: int| 0 <= k < l.len() ==> (#[trigger] l[k]).0 <= f.views[k].1 <= l[k].1
        && f.views[k].1 < 0x1_0000_0000_0000_0000int
}

/// `a` describes the state `s` of one run.
pub open spec fn desc(e: Env, f: Frame, a: AbsSt, s: MState) -> bool {
    &&& wf(a) && frame_ok(e, f, s) && lens_ok(f, a.lens)
    &&& forall|k: int| 0 <= k < 16 ==> val_ok(f, #[trigger] a.gpr[k], s.gpr[k])
    &&& forall|k: int| 0 <= k < 6 ==> flag_ok(#[trigger] a.flags[k], flag_at(s.flags, k))
    &&& forall|j: int| 0 <= j < a.stk.len() ==> slot_ok(e, f, #[trigger] a.stk[j], s)
    &&& cmp_ok(e, f, a.cmp, s)
}

/// New length ranges that hold leave a description holding.
pub proof fn lemma_desc_lens(e: Env, f: Frame, a: AbsSt, l: Seq<(i128, i128)>, s: MState)
    requires desc(e, f, a, s), lens_ok(f, l),
    ensures desc(e, f, AbsSt { lens: l, ..a }, s),
{
    let b = AbsSt { lens: l, ..a };
    assert forall|j: int| 0 <= j < b.stk.len() implies slot_ok(e, f, #[trigger] b.stk[j], s) by {
        assert(slot_ok(e, f, a.stk[j], s));
    }
}

/// Two runs' agreement does not look at the length ranges.
pub proof fn lemma_agree_lens(e: Env, f: Frame, a: AbsSt, l: Seq<(i128, i128)>, s1: MState, s2: MState)
    requires agree(e, f, a, s1, s2),
    ensures agree(e, f, AbsSt { lens: l, ..a }, s1, s2),
{
    let b = AbsSt { lens: l, ..a };
    assert forall|r: Region, o: int| #[trigger] pub_at(b, r, o) && in_reg(e, f, r, o) implies s1.mem[addr(f, r, o)] == s2.mem[addr(f, r, o)] by {
        assert(pub_at(a, r, o));
    }
    assert forall|j: int| 0 <= j < b.stk.len() implies slot_eq(e, f, #[trigger] b.stk[j], s1, s2) by {
        assert(slot_eq(e, f, a.stk[j], s1, s2));
    }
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
    &&& forall|x: u64| #[trigger] crate::seed::in_image_ro(e.img, f.b, x) ==> s1.mem[x] == s2.mem[x]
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
            Some(succ) => (grp(i) == g && at_pc(e, f, pc, s) && desc(e, f, a, s) && rel_ok(e, f, a, s)) ==> match step(ctx_of(e.img, e.seed, f.b), s) {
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
                && rel_ok(e, f, a, s1) && rel_ok(e, f, a, s2) && agree(e, f, a, s1, s2)) ==> match (step(ctx_of(e.img, e.seed, f.b), s1), step(ctx_of(e.img, e.seed, f.b), s2)) {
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

/// One run's step at `pc` from a state `a` describes, with its facts holding: at each successor the next state lands
/// at, the facts `rel::rel_post` gives hold (`judge::succ_at`). Unary: the facts constrain values, not taint.
pub open spec fn rel_one(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState) -> bool {
    match insn_at(e.img, pc) {
        None => true,
        Some((i, n)) => match post(e, i, pc, n, a) {
            None => true,
            Some(succ) => (at_pc(e, f, pc, s) && desc(e, f, a, s) && rel_ok(e, f, a, s)) ==> match step(ctx_of(e.img, e.seed, f.b), s) {
                StepOut::Next(t, _) => forall|j: int| #[trigger] at_succ(e, f, succ, j, t) ==> rel_ok(e, f, succ_at(e, i, pc, n, a, succ, j), t),
                _ => true,
            },
        },
    }
}

/// The facts' obligation (NUM, §15.4): `sound_rel::lemma_rel_steps`.
pub open spec fn rel_steps(e: Env) -> bool {
    forall|f: Frame, pc: u64, a: AbsSt, s: MState| #[trigger] rel_one(e, f, pc, a, s)
}

// ---- the operand layer (proved by `sound_opnd::lemma_opnd_ok`; B3b-e require it) ----

/// The effective address `abs_ea` abstracts: one run's value, two runs' public lanes.
pub open spec fn ea1(e: Env, f: Frame, a: AbsSt, s: MState, m: Mem, nx: u64) -> bool {
    desc(e, f, a, s) ==> val_ok(f, abs_ea(a, m, nx), ea(s, m, wrap(f.b + nx)))
}

pub open spec fn ea2(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, m: Mem, nx: u64) -> bool {
    (desc(e, f, a, s1) && desc(e, f, a, s2) && agree(e, f, a, s1, s2))
        ==> lanes_eq(abs_ea(a, m, nx).sec, ea(s1, m, wrap(f.b + nx)), ea(s2, m, wrap(f.b + nx)))
}

/// An access `acc` allows (with the state's facts holding: `span_rel` reads them): its `n` bytes are mapped (writable if `w`), its address is an offset of `rg` into `r`, and
/// every byte is inside `r`; two runs access the same address.
pub open spec fn acc1(e: Env, f: Frame, a: AbsSt, s: MState, m: Mem, nx: u64, n: nat, w: bool) -> bool {
    match acc(e, a, m, nx, n, w) {
        None => true,
        Some((r, rg)) => (desc(e, f, a, s) && rel_ok(e, f, a, s)) ==> {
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
        Some(v) => (desc(e, f, a, s) && (o is Mem ==> rel_ok(e, f, a, s))) ==> match read_opnd(s, o, w, wrap(f.b + nx)) {
            Some((x, _)) => val_ok(f, v, x),
            None => false,
        },
    }
}

pub open spec fn rd2(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, o: Opnd, w: Width, nx: u64) -> bool {
    match rd(e, a, o, w, nx) {
        None => true,
        Some(v) => (desc(e, f, a, s1) && desc(e, f, a, s2) && (o is Mem ==> rel_ok(e, f, a, s1) && rel_ok(e, f, a, s2))
            && agree(e, f, a, s1, s2))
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
        Some(a2) => (desc(e, f, a, s) && (o is Mem ==> rel_ok(e, f, a, s)) && a.cmp is None && val_ok(f, v, x))
            ==> match write_opnd(s, o, w, x, wrap(f.b + nx)) {
            Some((t, _)) => desc(e, f, a2, t),
            None => false,
        },
    }
}

pub open spec fn wr2(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, o: Opnd, w: Width, v: AbsVal, x1: u64, x2: u64,
    nx: u64) -> bool {
    match wr(e, a, o, w, v, nx) {
        None => true,
        Some(a2) => (desc(e, f, a, s1) && desc(e, f, a, s2) && (o is Mem ==> rel_ok(e, f, a, s1) && rel_ok(e, f, a, s2))
            && agree(e, f, a, s1, s2) && a.cmp is None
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

// ---- B3a's own obligations (each named for the lemma that proves it) ----

/// `lemma_le_desc`, `sound_rel::lemma_rel_le`, `lemma_le_agree`: the certificate's order is sound.
pub open spec fn le_sound(e: Env) -> bool {
    &&& forall|f: Frame, a: AbsSt, r: NumRelS, b: AbsSt, s: MState| #![trigger le_cert(a, r, b), desc(e, f, a, s)]
        le_cert(a, r, b) && desc(e, f, a, s) && rel_ok(e, f, with_rel(a, r), s) ==> desc(e, f, b, s) && rel_ok(e, f, b, s)
    &&& forall|f: Frame, a: AbsSt, r: NumRelS, b: AbsSt, s1: MState, s2: MState| #![trigger le_cert(a, r, b), agree(e, f, a, s1, s2)]
        le_cert(a, r, b) && agree(e, f, a, s1, s2) ==> agree(e, f, b, s1, s2)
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
        all_ok(e, at), steps_all(e), rel_steps(e), le_sound(e), dec_sound(e),
        0 <= k < at.len(), s.rip == wrap(f.b + at[k].0), desc(e, f, at[k].1@, s), rel_ok(e, f, at[k].1@, s),
    ensures !(run_root(ctx_of(e.img, e.seed, f.b), s, f.ret, f.rsp0, n).outcome is Faulted),
    decreases n,
{
    let c = ctx_of(e.img, e.seed, f.b);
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
                    let r = rel_post(e, i, pc, len, a, j, succ[j].1);
                    assert(rel_one(e, f, pc, a, s));
                    assert(rel_ok(e, f, succ_at(e, i, pc, len, a, succ, j), t));
                    assert(covered(at, succ[j].0, succ[j].1, r));
                    let k2 = choose|k2: int| 0 <= k2 < at.len() && #[trigger] at[k2].0 == succ[j].0 && le_cert(succ[j].1, r, at[k2].1@);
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
#[verifier::spinoff_prover]
pub proof fn lemma_run2(e: Env, f: Frame, at: Seq<(u64, AbsState)>, k: int, s1: MState, s2: MState, n: nat)
    requires
        all_ok(e, at), steps_all(e), rel_steps(e), le_sound(e), dec_sound(e),
        0 <= k < at.len(), s1.rip == wrap(f.b + at[k].0), rel(e, f, at[k].1@, s1, s2), rel_ok(e, f, at[k].1@, s1),
        rel_ok(e, f, at[k].1@, s2),
    ensures ({
        let r1 = run_root(ctx_of(e.img, e.seed, f.b), s1, f.ret, f.rsp0, n);
        let r2 = run_root(ctx_of(e.img, e.seed, f.b), s2, f.ret, f.rsp0, n);
        !(r1.outcome is Faulted) && !(r2.outcome is Faulted) && same_obs(r1, r2)
    }),
    decreases n,
{
    let c = ctx_of(e.img, e.seed, f.b);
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
                    let r = rel_post(e, i, pc, len, a, j, succ[j].1);
                    assert(rel_one(e, f, pc, a, s1));
                    assert(rel_one(e, f, pc, a, s2));
                    assert(rel_ok(e, f, succ_at(e, i, pc, len, a, succ, j), t1));
                    assert(rel_ok(e, f, succ_at(e, i, pc, len, a, succ, j), t2));
                    assert(covered(at, succ[j].0, succ[j].1, r));
                    let k2 = choose|k2: int| 0 <= k2 < at.len() && #[trigger] at[k2].0 == succ[j].0 && le_cert(succ[j].1, r, at[k2].1@);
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

/// The theorem, given the step obligations (`le_sound`, `dec_sound` and `entry_sound` are proved here and in
/// `sound_entry`).
/// `theorem_cert_ct` is this with every premise but `cert_ok` discharged by its lemma.
pub proof fn lemma_cert_ct_given(img: Image, sym: u64, seed: Seed, cert: Cert)
    requires
        cert_ok(img, sym, seed, cert),
        steps_all(env(img, seed, cert.depth as nat)),
    ensures ct_asm(img, sym, seed, cert.depth as nat),
{
    if cert.g@.len() > 0 {
        crate::sound_gthm::lemma_cert_ct_g(img, sym, seed, cert);
        return;
    }
    let d = cert.depth as nat;
    let e = env(img, seed, d);
    let at = cert.at@;
    lemma_le_sound(e);
    lemma_dec_sound(e);
    crate::sound_rel::lemma_rel_steps(e);
    crate::sound_entry::lemma_entry_sound(img, seed, d);
    assert forall|b: u64, ret: u64, s1: MState, s2: MState, n: nat|
        #![trigger run_root(ctx_of(img, seed, b), s1, ret, rsp(s1), n), run_root(ctx_of(img, seed, b), s2, ret, rsp(s2), n)]
        entry_ok(img, b, sym, ret, seed, d, s1) && entry_ok(img, b, sym, ret, seed, d, s2) && pub_eq(img, b, seed, s1, s2) implies
            !(run_root(ctx_of(img, seed, b), s1, ret, rsp(s1), n).outcome is Faulted)
            && !(run_root(ctx_of(img, seed, b), s2, ret, rsp(s2), n).outcome is Faulted)
            && same_obs(run_root(ctx_of(img, seed, b), s1, ret, rsp(s1), n), run_root(ctx_of(img, seed, b), s2, ret, rsp(s2), n)) by {
        let f = frame_of(seed, b, ret, s1);
        lemma_frame_of(seed, b, ret, s1);
        assert(rel(e, f, seed_state(seed), s1, s2));
        crate::sound_rel::lemma_seed_rel(e, f, with_rel(seed_state(seed), rel_none()), s1);
        crate::sound_rel::lemma_seed_rel(e, f, with_rel(seed_state(seed), rel_none()), s2);
        let k = choose|k: int| 0 <= k < at.len() && #[trigger] at[k].0 == sym && le_cert(seed_state(seed), rel_none(), at[k].1@);
        assert(desc(e, f, at[k].1@, s1));
        assert(desc(e, f, at[k].1@, s2));
        assert(agree(e, f, at[k].1@, s1, s2));
        assert(all_ok(e, at));
        lemma_run2(e, f, at, k, s1, s2, n);
    }
}

// ---- the order is sound (`le_sound`) ----

pub proof fn lemma_le_val(f: Frame, v: AbsVal, w: AbsVal, x: u64)
    requires le_val(v, w), val_ok(f, v, x),
    ensures val_ok(f, w, x),
{
    if v.kind == w.kind && ((v.kind is Num || v.kind is Ptr) ==> le_range(v.range, w.range)) {
        if v.kind is Ptr {
            let o = choose|o: int| #[trigger] ptr_off(f, v.kind->Ptr_0, o, x) && v.range.lo <= o <= v.range.hi && lt_ok(f, v.range.lt, o);
            assert(ptr_off(f, w.kind->Ptr_0, o, x));
        } else if v.kind is Num {
            reveal(num_win);
        }
    } else if w.range.lo < 0 {
        reveal(num_win);
    }
}

/// A lane public under the wider mask is public under the narrower.
pub proof fn lemma_le_sec8(m1: u8, m2: u8, j: int)
    requires le_sec8(m1, m2), 0 <= j < 8, !bit8(m2, j),
    ensures !bit8(m1, j),
{
    let k = j as u8;
    assert(m1 & !m2 == 0u8 && (m2 >> k) & 1u8 != 1u8 && k < 8 ==> (m1 >> k) & 1u8 != 1u8) by (bit_vector);
}

pub proof fn lemma_le_sec16(m1: u16, m2: u16, j: int)
    requires le_sec16(m1, m2), 0 <= j < 16, !bit16(m2, j),
    ensures !bit16(m1, j),
{
    let k = j as u16;
    assert(m1 & !m2 == 0u16 && (m2 >> k) & 1u16 != 1u16 && k < 16 ==> (m1 >> k) & 1u16 != 1u16) by (bit_vector);
}

pub proof fn lemma_le_lanes(m1: u8, m2: u8, x1: u64, x2: u64)
    requires le_sec8(m1, m2), lanes_eq(m1, x1, x2),
    ensures lanes_eq(m2, x1, x2),
{
    assert forall|j: int| #![trigger byte_of(x1 as int, j)] 0 <= j < 8 && !bit8(m2, j) implies byte_of(x1 as int, j) == byte_of(x2 as int, j) by {
        lemma_le_sec8(m1, m2, j);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_le_desc(e: Env, f: Frame, a: AbsSt, b: AbsSt, s: MState)
    requires le_base(a, b), desc(e, f, a, s),
    ensures desc(e, f, b, s),
{
    reveal(lens_ok);
    assert forall|k: int| 0 <= k < b.lens.len() implies (#[trigger] b.lens[k]).0 <= f.views[k].1 <= b.lens[k].1
        && f.views[k].1 < 0x1_0000_0000_0000_0000int by {
        assert(a.lens[k].0 <= f.views[k].1 <= a.lens[k].1);
    }
    assert forall|k: int| 0 <= k < 16 implies val_ok(f, #[trigger] b.gpr[k], s.gpr[k]) by {
        lemma_le_val(f, a.gpr[k], b.gpr[k], s.gpr[k]);
    }
    assert forall|k: int| 0 <= k < 6 implies flag_ok(#[trigger] b.flags[k], flag_at(s.flags, k)) by {
        assert(le_flag(a.flags[k], b.flags[k]));
    }
    assert forall|j: int| 0 <= j < b.stk.len() implies slot_ok(e, f, #[trigger] b.stk[j], s) by {
        assert(stk_slot_ok(a, b.stk[j].0, b.stk[j].1));
        let i = choose|i: int| #![trigger a.stk[i]] 0 <= i < a.stk.len() && a.stk[i].0 == b.stk[j].0 && le_val(a.stk[i].1, b.stk[j].1);
        assert(slot_ok(e, f, a.stk[i], s));
        let o = b.stk[j].0 as int;
        if in_reg(e, f, Region::Stack, o) && in_reg(e, f, Region::Stack, b.stk[j].0 + 7) {
            lemma_le_val(f, a.stk[i].1, b.stk[j].1, read64(s, addr(f, Region::Stack, o))->Some_0);
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_le_agree(e: Env, f: Frame, a: AbsSt, b: AbsSt, s1: MState, s2: MState)
    requires le_base(a, b), agree(e, f, a, s1, s2),
    ensures agree(e, f, b, s1, s2),
{
    assert forall|k: int| 0 <= k < 16 implies lanes_eq((#[trigger] b.gpr[k]).sec, s1.gpr[k], s2.gpr[k]) by {
        assert(le_val(a.gpr[k], b.gpr[k]));
        lemma_le_lanes(a.gpr[k].sec, b.gpr[k].sec, s1.gpr[k], s2.gpr[k]);
    }
    assert forall|k: int| 0 <= k < 6 && (#[trigger] b.flags[k]) is Pub implies flag_at(s1.flags, k) == flag_at(s2.flags, k) by {
        assert(le_flag(a.flags[k], b.flags[k]));
    }
    assert forall|k: int| 0 <= k < 16 implies lanes16_eq(#[trigger] b.xmm[k], s1.xmm[k], s2.xmm[k]) by {
        assert(le_sec16(a.xmm[k], b.xmm[k]));
        assert forall|j: int| #![trigger byte_of(s1.xmm[k] as int, j)] 0 <= j < 16 && !bit16(b.xmm[k], j)
            implies byte_of(s1.xmm[k] as int, j) == byte_of(s2.xmm[k] as int, j) by {
            lemma_le_sec16(a.xmm[k], b.xmm[k], j);
        }
    }
    assert forall|j: int| 0 <= j < b.stk.len() implies slot_eq(e, f, #[trigger] b.stk[j], s1, s2) by {
        assert(stk_slot_ok(a, b.stk[j].0, b.stk[j].1));
        let i = choose|i: int| #![trigger a.stk[i]] 0 <= i < a.stk.len() && a.stk[i].0 == b.stk[j].0 && le_val(a.stk[i].1, b.stk[j].1);
        assert(slot_eq(e, f, a.stk[i], s1, s2));
        let o = b.stk[j].0 as int;
        if in_reg(e, f, Region::Stack, o) && in_reg(e, f, Region::Stack, b.stk[j].0 + 7) {
            lemma_le_lanes(a.stk[i].1.sec, b.stk[j].1.sec, read64(s1, addr(f, Region::Stack, o))->Some_0,
                read64(s2, addr(f, Region::Stack, o))->Some_0);
        }
    }
}

pub proof fn lemma_le_sound(e: Env)
    ensures le_sound(e),
{
    assert forall|f: Frame, a: AbsSt, r: NumRelS, b: AbsSt, s: MState| #![trigger le_cert(a, r, b), desc(e, f, a, s)]
        le_cert(a, r, b) && desc(e, f, a, s) && rel_ok(e, f, with_rel(a, r), s) implies desc(e, f, b, s) && rel_ok(e, f, b, s) by {
        lemma_le_desc(e, f, a, b, s);
        crate::sound_rel::lemma_rel_le(e, f, a, r, b, s);
    }
    assert forall|f: Frame, a: AbsSt, r: NumRelS, b: AbsSt, s1: MState, s2: MState| #![trigger le_cert(a, r, b), agree(e, f, a, s1, s2)]
        le_cert(a, r, b) && agree(e, f, a, s1, s2) implies agree(e, f, b, s1, s2) by {
        lemma_le_agree(e, f, a, b, s1, s2);
    }
}

// ---- decoding at a load base (`dec_sound`) ----

pub proof fn lemma_seg_idx_shift(img: Image, b: u64, o: int, n: nat)
    ensures seg_idx(img, b, b + o, n) == seg_idx(img, 0, o, n),
    decreases n,
{
    if n > 0 {
        lemma_seg_idx_shift(img, b, o, (n - 1) as nat);
        if n <= img.segs@.len() {
            assert(seg_hit(img, b, (n - 1) as int, b + o) == seg_hit(img, 0, (n - 1) as int, o));
        }
    }
}

pub proof fn lemma_seg_idx_hit(img: Image, b: u64, a: int, n: nat)
    requires seg_idx(img, b, a, n) >= 0,
    ensures seg_idx(img, b, a, n) < img.segs@.len(), seg_hit(img, b, seg_idx(img, b, a, n), a),
    decreases n,
{
    if n > 0 && !(n <= img.segs@.len() && seg_hit(img, b, (n - 1) as int, a)) {
        lemma_seg_idx_hit(img, b, a, (n - 1) as nat);
    }
}

/// A byte no relocation covers is the same at every base.
pub proof fn lemma_mem_byte_shift(img: Image, b: u64, o: int, n: nat)
    requires
        forall|k: int| 0 <= k < img.rels@.len() ==> !(#[trigger] img.rels@[k].off as int <= o && o < img.rels@[k].off as int + 8),
    ensures mem_byte(img, b, b + o, n) == mem_byte(img, 0, o, 0),
    decreases n,
{
    lemma_seg_idx_shift(img, b, o, img.segs@.len());
    if !(n == 0 || n > img.rels@.len()) {
        assert(!(img.rels@[n - 1].off as int <= o && o < img.rels@[n - 1].off as int + 8));
        lemma_mem_byte_shift(img, b, o, (n - 1) as nat);
    }
}

/// A code byte of the image sits at `b + o` (no wrap) in a state the frame describes.
pub proof fn lemma_code_byte(e: Env, f: Frame, s: MState, o: int)
    requires frame_ok(e, f, s), code_byte(e.img, o) is Some,
    ensures
        0 <= o, f.b + o < user_top(), wrap(f.b + o) == f.b + o, s.mem.dom().contains(wrap(f.b + o)),
        s.mem[wrap(f.b + o)] == code_byte(e.img, o)->Some_0,
{
    let img = e.img;
    let b = f.b;
    lemma_seg_idx_shift(img, b, o, img.segs@.len());
    lemma_seg_idx_hit(img, 0, o, img.segs@.len());
    let k = seg_idx(img, 0, o, img.segs@.len());
    assert(img.segs@[k].vaddr as int + img.segs@[k].memsz as int + b as int <= 0x1_0000_0000_0000_0000int);
    let a = (b + o) as u64;
    assert(wrap(b + o) == a);
    assert(covers(img, b, a as int));
    lemma_mem_byte_shift(img, b, o, img.rels@.len());
    assert(!crate::elf::img_w(img, b, b + o));
}

pub proof fn lemma_sub64_moved(b: u64, x: u64, c: int)
    requires 0 <= c, b + c < 0x1_0000_0000_0000_0000int,
    ensures sub64(wrap(b + x), (b + c) as u64) == sub64(x, c as u64),
{
    let m = 0x1_0000_0000_0000_0000int;
    if b + x < m {
        assert(wrap(b + x) as int == b + x);
    } else {
        lemma_mod_sub_multiples_vanish(b + x, m);
        assert(wrap(b + x) as int == b + x - m);
        lemma_mod_sub_multiples_vanish(x - c, m);
    }
}

/// An encoding at image offset `pc` is one at `b + pc` with its direct targets moved by `b`.
#[verifier::spinoff_prover]
pub proof fn lemma_encodes_moved(i: Instr, pc: u64, b: u64, bs: Seq<u8>)
    requires encodes(i, pc, bs), b + pc + bs.len() <= u64::MAX,
    ensures encodes(moved(i, b), (b + pc) as u64, bs),
{
    let c = pc + bs.len();
    match i {
        Instr::Call { t: Target::Direct(x) } => lemma_sub64_moved(b, x, c),
        Instr::Jmp { t: Target::Direct(x) } => lemma_sub64_moved(b, x, c),
        Instr::Jcc { c: cc, t } => lemma_sub64_moved(b, t, c),
        _ => {},
    }
    assert(rebase(moved(i, b), (b + pc + bs.len()) as u64) == rebase(i, c as u64));
}

/// `fetch`'s shorter reading is a prefix of its longer one.
pub proof fn lemma_fetch_prefix(s: MState, m1: nat, m2: nat)
    requires m1 <= m2, fetch(s, m2) is Some,
    ensures fetch(s, m1) is Some, fetch(s, m1)->Some_0 == (fetch(s, m2)->Some_0).subrange(0, m1 as int),
{
    assert(fetch(s, m1)->Some_0 =~= (fetch(s, m2)->Some_0).subrange(0, m1 as int));
}

/// The `n` code bytes at image offset `pc` are what a described state at `b + pc` fetches, below 2^47.
#[verifier::spinoff_prover]
pub proof fn lemma_fetch_code(e: Env, f: Frame, pc: u64, n: nat, s: MState)
    requires frame_ok(e, f, s), s.rip == wrap(f.b + pc), 1 <= n, code_at(e.img, pc, n) is Some,
    ensures fetch(s, n) == code_at(e.img, pc, n), f.b + pc + n <= user_top(),
{
    let img = e.img;
    let bs = code_at(img, pc, n)->Some_0;
    assert(forall|k: int| 0 <= k < n ==> #[trigger] code_byte(img, pc + k) is Some);
    let l = n - 1;
    assert(code_byte(img, pc + l) is Some);
    lemma_code_byte(e, f, s, pc + l);
    assert(s.rip as int == f.b + pc);
    assert forall|k: int| 0 <= k < n implies s.mem.dom().contains(#[trigger] ((s.rip + k) % 0x1_0000_0000_0000_0000) as u64)
        && s.mem[((s.rip + k) % 0x1_0000_0000_0000_0000) as u64] == bs[k] by {
        assert(code_byte(img, pc + k) is Some);
        lemma_code_byte(e, f, s, pc + k);
    }
    assert(fetch(s, n)->Some_0 =~= bs);
}

/// A described state at `b + pc` decodes the certificate's instruction there, moved to base `b`.
#[verifier::spinoff_prover]
pub proof fn lemma_at_pc(e: Env, f: Frame, pc: u64, s: MState)
    requires frame_ok(e, f, s), s.rip == wrap(f.b + pc), insn_at(e.img, pc) is Some,
    ensures at_pc(e, f, pc, s),
{
    hide(encodes);
    let img = e.img;
    let b = f.b;
    let (wi, wn) = choose|i: Instr, n: nat| 1 <= n <= MAX_LEN && code_at(img, pc, n) is Some && #[trigger] encodes(i, pc, code_at(img, pc, n)->Some_0);
    let w = (wi, wn);
    assert(1 <= w.1 <= MAX_LEN && code_at(img, pc, w.1) is Some && encodes(w.0, pc, code_at(img, pc, w.1)->Some_0));
    let (i, n) = insn_at(img, pc)->Some_0;
    assert(1 <= n <= MAX_LEN && code_at(img, pc, n) is Some && encodes(i, pc, code_at(img, pc, n)->Some_0));
    let bs = code_at(img, pc, n)->Some_0;
    lemma_fetch_code(e, f, pc, n, s);
    lemma_encodes_moved(i, pc, b, bs);
    assert(s.rip == (b + pc) as u64);
    lemma_decoded_unique(s, moved(i, b), n);
}

/// The one encoding at `rip` is what `decoded` gives (`decode::lemma_unambiguous`).
#[verifier::spinoff_prover]
pub proof fn lemma_decoded_unique(s: MState, mi: Instr, n: nat)
    requires 1 <= n <= MAX_LEN, fetch(s, n) is Some, encodes(mi, s.rip, fetch(s, n)->Some_0),
    ensures decoded(s) == Some((mi, n)),
{
    hide(encodes);
    let bs = fetch(s, n)->Some_0;
    let w = (mi, n);
    assert(1 <= w.1 <= MAX_LEN && fetch(s, w.1) is Some && encodes(w.0, s.rip, fetch(s, w.1)->Some_0));
    let p = choose|p: (Instr, nat)| 1 <= p.1 <= MAX_LEN && fetch(s, p.1) is Some && encodes(p.0, s.rip, fetch(s, p.1)->Some_0);
    assert(decoded(s) == Some(p));
    if p.1 <= n {
        lemma_fetch_prefix(s, p.1, n);
        lemma_unambiguous(p.0, mi, s.rip, fetch(s, p.1)->Some_0, bs);
    } else {
        lemma_fetch_prefix(s, n, p.1);
        lemma_unambiguous(mi, p.0, s.rip, bs, fetch(s, p.1)->Some_0);
    }
}

pub proof fn lemma_dec_sound(e: Env)
    ensures dec_sound(e),
{
    assert forall|f: Frame, pc: u64, s: MState| #![trigger at_pc(e, f, pc, s)]
        frame_ok(e, f, s) && s.rip == wrap(f.b + pc) && insn_at(e.img, pc) is Some implies at_pc(e, f, pc, s) by {
        lemma_at_pc(e, f, pc, s);
    }
}

} // verus!

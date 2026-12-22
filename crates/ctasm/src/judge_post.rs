//! The abstract transfer (docs/design/ct-asm.md §6.2): `post` gives the successors of one instruction with their
//! states, or `None` where a rule fails or the step may fault. This module holds the dispatch, the variable-time
//! rule and the data groups (ALU, moves, shifts, arithmetic, flag readers); `judge_ctl` holds control and
//! `judge_sse` the SSE and string groups. Each group mirrors its `sem_*` spec: a read or write that may fault there
//! is `None` here.
#[cfg(verus_keep_ghost)]
use crate::doit::doit;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_ctl::post_ctl;
#[cfg(verus_keep_ghost)]
use crate::judge_fact::fin;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::*;
#[cfg(verus_keep_ghost)]
use crate::judge_sse::*;
#[cfg(verus_keep_ghost)]
use crate::sem_core::{shift_count, wbits, wmod};
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
use vstd::prelude::*;

verus! {

/// The successors of `i` (at image offset `pc`, `len` bytes long) from state `a`, each with its state: none after a
/// `Halt` or the root's return; `None` if a rule of §6.2 fails. `rsp` is public at every entry: `run_root` stops
/// on its value, so two runs return at the same step only if it agrees (`sound::lemma_run2`).
pub open spec fn post(e: Env, i: Instr, pc: u64, len: nat, a: AbsSt) -> Option<Seq<(u64, AbsSt)>> {
    let next = (pc + len) as u64;
    if !wf(a) || gpr(a, Gpr::Rsp).sec != 0 || !vt_ok(e, a, i, next) {
        None
    } else {
        match i {
            Instr::Call { .. } | Instr::Jmp { .. } | Instr::Jcc { .. } | Instr::Ret | Instr::Ud2 | Instr::Nop =>
                post_ctl(e, i, next, a),
            _ => match post_data(e, i, next, AbsSt { cmp: None, ..a }) {
                Some(a1) => Some(seq![(next, fin(e, i, next, a, a1))]),
                None => None,
            },
        }
    }
}

/// §6.2 item 3: an instruction off the DOIT list leaks its data operands (`sem_data::data_operands`), so they are
/// public. Indirect transfers are checked by their own rule (a public target).
pub open spec fn vt_ok(e: Env, a: AbsSt, i: Instr, next: u64) -> bool {
    doit(i) || match i {
        Instr::Sh { w, dst, count, .. } => (rd(e, a, dst, w, next) matches Some(p) && p.sec & wmask(w) == 0)
            && (count is Cl ==> !bit8(gpr(a, Gpr::Rcx).sec, 0)),
        Instr::Xchg { w, a: x, b } => (rd(e, a, x, w, next) matches Some(p) && p.sec & wmask(w) == 0)
            && gpr(a, b).sec & wmask(w) == 0,
        Instr::Sse { dst, src, .. } => xop_pub(e, a, dst, next) && xop_pub(e, a, src, next),
        Instr::RepMovs { .. } => gpr(a, Gpr::Rcx).sec == 0,
        Instr::RepStos { .. } => gpr(a, Gpr::Rcx).sec == 0 && gpr(a, Gpr::Rax).sec == 0,
        Instr::MulDiv { .. } => false,
        _ => true,
    }
}

/// `sem_data::xv`'s operand is public: an XMM register whole, or the 8 bytes at a memory operand.
pub open spec fn xop_pub(e: Env, a: AbsSt, o: Opnd, next: u64) -> bool {
    match o {
        Opnd::Xmm(y) => y < 16 && a.xmm[y as int] == 0,
        Opnd::Reg(r) => gpr(a, r).sec == 0,
        Opnd::Imm(_) => true,
        Opnd::RegH(_) => false,
        Opnd::Mem(m) => acc(e, a, m, next, 8, false) matches Some((r, rg)) && forall|j: int| 0 <= j < 8 ==> !#[trigger] mem_sec(a, r, rg, j),
    }
}

/// One instruction other than a transfer, its state after (the flags' origin already cleared).
pub open spec fn post_data(e: Env, i: Instr, next: u64, a: AbsSt) -> Option<AbsSt> {
    match i {
        Instr::Alu { op, w, dst, src } => post_alu(e, a, op, w, dst, src, next),
        Instr::Mov { w, dst, src } => match rd(e, a, src, w, next) { Some(v) => wr(e, a, dst, w, simm(w, src, v), next), None => None },
        Instr::Movx { signed, w, src_w, dst, src } => match rd(e, a, src, src_w, next) {
            Some(v) => wr(e, a, Opnd::Reg(dst), w, if signed { sext(src_w, v) } else { v }, next),
            None => None,
        },
        Instr::Lea { w, dst, m } => wr(e, a, Opnd::Reg(dst), w, abs_ea(a, m, next), next),
        Instr::Xchg { w, a: x, b } => match (rd(e, a, x, w, next), rd(e, a, Opnd::Reg(b), w, next)) {
            (Some(vx), Some(vb)) => match wr(e, a, x, w, vb, next) { Some(a1) => wr(e, a1, Opnd::Reg(b), w, vx, next), None => None },
            _ => None,
        },
        Instr::Sh { op, w, dst, count } => post_sh(e, a, op, w, dst, count, next),
        Instr::Shd { left, w, dst, src, count } => post_shd(e, a, w, dst, src, count, next),
        Instr::Un { op, w, dst } => post_un(e, a, op, w, dst, next),
        Instr::MulDiv { op, w, src } => post_mul(e, a, op, w, src, next),
        Instr::Imul { w, dst, src, imm } => post_imul(e, a, w, dst, src, imm, next),
        Instr::Bit { op, w, dst, bit } => post_bit(e, a, op, w, dst, bit, next),
        Instr::Setcc { c, dst } => {
            let t = cond_t(a.flags, c);
            if t is Undef { None } else { wr(e, a, dst, Width::W1, num(if t is Sec { 1 } else { 0 }, num_w(Width::W1, 0, 1, None)), next) }
        },
        Instr::Cmov { c, w, dst, src } => {
            let t = cond_t(a.flags, c);
            match rd(e, a, src, w, next) {
                Some(q) => if t is Undef { None } else {
                    let v = join_val(trunc(w, gpr(a, dst)), q);
                    wr(e, a, Opnd::Reg(dst), w, AbsVal { sec: v.sec | (if t is Sec { wmask(w) } else { 0 }), ..v }, next)
                },
                None => None,
            }
        },
        Instr::Push { src } => match rd(e, a, src, Width::W8, next) { Some(v) => push(e, a, v, next), None => None },
        Instr::Pop { dst } => match pop(e, a, next) { Some((v, a1)) => wr(e, a1, dst, Width::W8, v, next), None => None },
        Instr::Sse { op, ps, dst, src, imm } => post_sse(e, a, op, ps, dst, src, imm, next),
        Instr::RepMovs { w } => post_rep(e, a, w, true),
        Instr::RepStos { w } => post_rep(e, a, w, false),
        _ => None,
    }
}

/// A 64-bit move of a negative immediate writes its signed window (§15.2 N2: `mov $-1` starts a counter at `-1`).
pub open spec fn simm(w: Width, src: Opnd, v: AbsVal) -> AbsVal {
    match src {
        Opnd::Imm(i) => if w == Width::W8 && i < 0 { num(0, Range { lo: i as i128, hi: i as i128, lt: None }) } else { v },
        _ => v,
    }
}

/// `neg`: a 64-bit number's window is `0` minus it (§15.2 N2: `sub_range`'s window), else every `w`-wide value.
pub open spec fn neg_val(w: Width, p: AbsVal) -> AbsVal {
    num(pfx8(p.sec) & wmask(w), if w == Width::W8 && p.kind is Num { sub_range(Width::W8, cst(Width::W8, 0).range, p.range, false) }
        else { full_w(w) })
}

/// The sign extension of a `w`-wide value to 64 bits: its upper lanes are its top lane's.
pub open spec fn sext(w: Width, v: AbsVal) -> AbsVal {
    num(v.sec | (if bit8(v.sec, width_bytes(w) - 1) { !wmask(w) } else { 0 }),
        if v.kind is Num && 0 <= v.range.lo && v.range.hi < wmod(w) / 2 { v.range } else { full_w(Width::W8) })
}

// ---- flags ----

pub open spec fn ft(sec: bool) -> FlagT { if sec { FlagT::Sec } else { FlagT::Pub } }

/// The flags in `cf pf af zf sf of` order.
pub open spec fn fl6(cf: FlagT, pf: FlagT, af: FlagT, zf: FlagT, sf: FlagT, of: FlagT) -> Seq<FlagT> { seq![cf, pf, af, zf, sf, of] }

pub open spec fn with_flags(a: AbsSt, f: Seq<FlagT>) -> AbsSt { AbsSt { flags: f, ..a } }

/// The add/subtract family (`flags_add`, `flags_sub`): all defined; AF and PF read lane 0 only, the rest every lane.
pub open spec fn fl_arith(all: bool, lo: bool) -> Seq<FlagT> { fl6(ft(all), ft(lo), ft(lo), ft(all), ft(all), ft(all)) }

/// The logic family (`flags_logic`) on result lanes `r`: CF, OF clear; AF undefined; ZF every lane, SF the top lane,
/// PF lane 0.
pub open spec fn fl_logic(w: Width, r: u8) -> Seq<FlagT> {
    fl6(FlagT::Pub, ft(bit8(r, 0)), FlagT::Undef, ft(r & wmask(w) != 0), ft(bit8(r, width_bytes(w) - 1)), FlagT::Pub)
}

/// The join of the flags condition `c` reads (`sem_core::cond`).
pub open spec fn cond_t(f: Seq<FlagT>, c: Cond) -> FlagT {
    match c {
        Cond::O | Cond::No => f[5],
        Cond::B | Cond::Ae => f[0],
        Cond::E | Cond::Ne => f[3],
        Cond::Be | Cond::A => join_flag(f[0], f[3]),
        Cond::S | Cond::Ns => f[4],
        Cond::P | Cond::Np => f[1],
        Cond::L | Cond::Ge => join_flag(f[4], f[5]),
        Cond::Le | Cond::G => join_flag(f[3], join_flag(f[4], f[5])),
    }
}

// ---- ALU ----

/// Lanes of the constant `c` that are not zero.
pub open spec fn nz8(c: int) -> u8 { mk8(|j: int| (c / pow2_8(j)) % 256 != 0) }

pub open spec fn pow2_8(j: int) -> int { vstd::arithmetic::power2::pow2((8 * j) as nat) as int }

/// A public exact number.
pub open spec fn known(v: AbsVal) -> bool { v.sec == 0 && v.kind is Num && 0 <= v.range.lo && exact(v.range) }

/// The largest `w`-wide value `v` may read as: a number's bound when its window lies in `[0, 2^64)` (§15.2 N2).
pub open spec fn uhi(w: Width, v: AbsVal) -> int { if v.kind is Num && 0 <= v.range.lo { v.range.hi as int } else { wmod(w) - 1 } }

/// `p & q`: a lane is public when either side's byte is a known zero.
pub open spec fn and_val(w: Width, p: AbsVal, q: AbsVal) -> AbsVal {
    let sec = if known(q) { p.sec & nz8(q.range.lo as int) } else if known(p) { q.sec & nz8(p.range.lo as int) } else { p.sec | q.sec };
    let hi: int = if uhi(w, p) < uhi(w, q) { uhi(w, p) } else { uhi(w, q) };
    num(sec & wmask(w), num_w(w, 0, hi, None))
}

/// `n` with every bit below its top bit set: the least `2^k - 1 >= n`.
pub open spec fn smear(n: u64) -> u64 {
    let a = n | (n >> 1u64);
    let b = a | (a >> 2u64);
    let c = b | (b >> 4u64);
    let d = c | (c >> 8u64);
    let e = d | (d >> 16u64);
    e | (e >> 32u64)
}

/// The bound of `p ^ q` (C7): two numbers in `[0, 2^k)` XOR to one in `[0, 2^k)`, `2^k - 1` the smear of the larger
/// bound; else the `w`-wide maximum.
pub open spec fn xor_hi(w: Width, p: AbsVal, q: AbsVal) -> int {
    let n: int = if uhi(w, p) < uhi(w, q) { uhi(w, q) } else { uhi(w, p) };
    if 0 <= n < wmod(w) && (smear(n as u64) as int) < wmod(w) { smear(n as u64) as int } else { wmod(w) - 1 }
}

/// The value `op` writes (`sem_alu::alu_val`); `same` is a register with itself (`xor eax, eax` and `sub` give 0).
pub open spec fn alu_abs(op: Alu, w: Width, p: AbsVal, q: AbsVal, csec: bool, same: bool) -> AbsVal {
    match op {
        Alu::Add => add_val(w, p, q),
        Alu::Sub | Alu::Cmp => if same { cst(w, 0) } else { sub_val(w, p, q) },
        Alu::Xor => if same { cst(w, 0) } else { num((p.sec | q.sec) & wmask(w), num_w(w, 0, xor_hi(w, p, q), None)) },
        Alu::And | Alu::Test => and_val(w, p, q),
        Alu::Or => num((p.sec | q.sec) & wmask(w), full_w(w)),
        Alu::Adc | Alu::Sbb => num(pfx8(p.sec | q.sec | (if csec { 1u8 } else { 0u8 })) & wmask(w), full_w(w)),
    }
}

/// C3 (DOM-LEN): a 64-bit `add` of a memory pointer and a length reads the length as the number `nvw` gives under the
/// length ranges `l`, so the sum is a pointer at that offset (as `ea_base` does for an address).
pub open spec fn len_add(op: Alu, w: Width, p: AbsVal, q: AbsVal) -> bool {
    op is Add && w == Width::W8 && ((is_mptr(p) && is_len(q)) || (is_len(p) && is_mptr(q)))
}

/// The value `post_alu` writes: `alu_abs`, with C3's length read.
pub open spec fn alu_res(l: Seq<(i128, i128)>, op: Alu, w: Width, p: AbsVal, q: AbsVal, csec: bool, same: bool) -> AbsVal {
    if len_add(op, w, p, q) { alu_abs(op, w, nvw(l, p, Width::W8), nvw(l, q, Width::W8), csec, same) } else { alu_abs(op, w, p, q, csec, same) }
}

/// The flags `op` sets (`sem_alu::alu_flags`).
pub open spec fn alu_fl(op: Alu, w: Width, p: AbsVal, q: AbsVal, csec: bool, same: bool, r: AbsVal) -> Seq<FlagT> {
    match op {
        Alu::And | Alu::Or | Alu::Xor | Alu::Test => fl_logic(w, r.sec),
        _ => if same && (op is Sub || op is Cmp) { fl_arith(false, false) } else {
            fl_arith((p.sec | q.sec) & wmask(w) != 0 || csec, bit8(p.sec, 0) || bit8(q.sec, 0) || csec)
        },
    }
}

/// `cmp r, r/imm` and `test r, r` record what the flags compare.
pub open spec fn fact(op: Alu, w: Width, dst: Opnd, src: Opnd) -> Option<CmpFact> {
    match (op, dst, src) {
        (Alu::Cmp, Opnd::Reg(x), Opnd::Reg(_)) | (Alu::Cmp, Opnd::Reg(x), Opnd::Imm(_)) => Some(CmpFact::Cmp { w, a: x, b: src }),
        (Alu::Test, Opnd::Reg(x), Opnd::Reg(y)) => if x == y { Some(CmpFact::Test { w, a: x }) } else { None },
        _ => None,
    }
}

#[verifier::opaque]
pub open spec fn post_alu(e: Env, a: AbsSt, op: Alu, w: Width, dst: Opnd, src: Opnd, next: u64) -> Option<AbsSt> {
    let carry = op is Adc || op is Sbb;
    match (rd(e, a, dst, w, next), rd(e, a, src, w, next)) {
        (Some(p), Some(q)) => if carry && a.flags[0] is Undef { None } else {
            let csec = carry && a.flags[0] is Sec;
            let same = dst is Reg && dst == src;
            let r = alu_abs(op, w, p, q, csec, same);
            let a1 = AbsSt { flags: alu_fl(op, w, p, q, csec, same, r), cmp: fact(op, w, dst, src), ..a };
            if op is Cmp || op is Test { Some(a1) } else { wr(e, a1, dst, w, alu_res(a.lens, op, w, p, q, csec, same), next) }
        },
        _ => None,
    }
}

// ---- shifts ----

/// A shift count known before the step: an immediate or the implicit 1.
pub open spec fn count_imm(c: Count) -> Option<nat> {
    match c { Count::Imm(k) => Some(k as nat), Count::One => Some(1), Count::Cl => None }
}

/// The result lanes of shift `op` of `p` (`w`-wide): a left shift by a known count moves lanes up, a logical right
/// shift moves them down, anything else (or a secret count or carry in) spreads over the operand.
pub open spec fn sh_sec(op: Shift, w: Width, p: u8, count: Count, spread: bool) -> u8 {
    let m = p & wmask(w);
    match count_imm(count) {
        Some(k) if !spread => {
            let t = shift_count(w, k);
            match op {
                Shift::Shl => (pfx8(m) << ((t / 8) as u8)) & wmask(w),
                Shift::Shr => (sfx8(m) >> ((t / 8) as u8)) & wmask(w),
                _ => if m != 0 { wmask(w) } else { 0 },
            }
        },
        _ => if m != 0 || spread { wmask(w) } else { 0 },
    }
}

/// `flags_shift` abstracted: unchanged for a masked count of 0; CF undefined for SHL/SHR by the operand size or
/// more, OF for counts other than 1, AF always; the rotates touch CF and OF only. A `cl` count leaves all undefined.
pub open spec fn sh_flags(op: Shift, w: Width, count: Count, f: Seq<FlagT>, s: bool) -> Seq<FlagT> {
    match count_imm(count) {
        None => fl6(FlagT::Undef, FlagT::Undef, FlagT::Undef, FlagT::Undef, FlagT::Undef, FlagT::Undef),
        Some(k) => {
            let t = shift_count(w, k);
            let of = if t == 1 { ft(s) } else { FlagT::Undef };
            if t == 0 {
                f
            } else {
                match op {
                    Shift::Shl | Shift::Shr => fl6(if t < wbits(w) { ft(s) } else { FlagT::Undef }, ft(s), FlagT::Undef, ft(s), ft(s), of),
                    Shift::Sar => fl6(ft(s), ft(s), FlagT::Undef, ft(s), ft(s), of),
                    _ => fl6(ft(s), f[1], f[2], f[3], f[4], of),
                }
            }
        },
    }
}

/// The range of shift `op` of the number `p` (`w`-wide, read in `[lo, hi]`) by a known count `t`: a left shift that
/// cannot carry out (`hi < 2^w / 2^t`) multiplies the ends, a logical right shift (or an arithmetic one of a value
/// below the sign bit) divides them and keeps `x < len + c` (the result is at most `x`); anything else is every
/// `w`-wide value.
pub open spec fn sh_range(op: Shift, w: Width, p: AbsVal, count: Count) -> Range {
    match count_imm(count) {
        Some(k) => {
            let d = vstd::arithmetic::power2::pow2(shift_count(w, k)) as int;
            let (lo, hi) = (p.range.lo as int, p.range.hi as int);
            if !(p.kind is Num) || lo < 0 || lo > hi || hi >= wmod(w) {
                full_w(w)
            } else {
                match op {
                    Shift::Shl => if hi < wmod(w) as int / d { Range { lo: (lo * d) as i128, hi: (hi * d) as i128, lt: None } } else { full_w(w) },
                    Shift::Shr => Range { lo: (lo / d) as i128, hi: (hi / d) as i128, lt: p.range.lt },
                    Shift::Sar => if hi < wmod(w) as int / 2 { Range { lo: (lo / d) as i128, hi: (hi / d) as i128, lt: p.range.lt } } else { full_w(w) },
                    _ => full_w(w),
                }
            }
        },
        None => full_w(w),
    }
}

#[verifier::opaque]
pub open spec fn post_sh(e: Env, a: AbsSt, op: Shift, w: Width, dst: Opnd, count: Count, next: u64) -> Option<AbsSt> {
    let rc = op is Rcl || op is Rcr;
    if rc && a.flags[0] is Undef {
        None
    } else {
        match rd(e, a, dst, w, next) {
            Some(p) => {
                let cs = (count is Cl && bit8(gpr(a, Gpr::Rcx).sec, 0)) || (rc && a.flags[0] is Sec);
                let sec = sh_sec(op, w, p.sec, count, cs);
                let s = p.sec & wmask(w) != 0 || cs;
                wr(e, with_flags(a, sh_flags(op, w, count, a.flags, s)), dst, w, num(sec, sh_range(op, w, p, count)), next)
            },
            None => None,
        }
    }
}

/// SHLD/SHRD: the result is undefined (a fault) for a count above the operand size, which a 32- or 64-bit operand
/// never has (`shift_count` masks to 31 or 63).
#[verifier::opaque]
pub open spec fn post_shd(e: Env, a: AbsSt, w: Width, dst: Opnd, src: Gpr, count: Count, next: u64) -> Option<AbsSt> {
    let defined = match count_imm(count) { Some(k) => shift_count(w, k) <= wbits(w), None => w == Width::W4 || w == Width::W8 };
    match (rd(e, a, dst, w, next), rd(e, a, Opnd::Reg(src), w, next)) {
        (Some(p), Some(q)) => if !defined { None } else {
            let s = (p.sec | q.sec) & wmask(w) != 0 || (count is Cl && bit8(gpr(a, Gpr::Rcx).sec, 0));
            let f = match count_imm(count) {
                None => fl6(FlagT::Undef, FlagT::Undef, FlagT::Undef, FlagT::Undef, FlagT::Undef, FlagT::Undef),
                Some(k) => {
                    let t = shift_count(w, k);
                    if t == 0 { a.flags } else { fl6(ft(s), ft(s), FlagT::Undef, ft(s), ft(s), if t == 1 { ft(s) } else { FlagT::Undef }) }
                },
            };
            wr(e, with_flags(a, f), dst, w, num(if s { wmask(w) } else { 0 }, full_w(w)), next)
        },
        _ => None,
    }
}

// ---- arithmetic ----

/// NOT, NEG, INC, DEC, BSWAP (`sem_arith::un_val`).
#[verifier::opaque]
pub open spec fn post_un(e: Env, a: AbsSt, op: Unary, w: Width, dst: Opnd, next: u64) -> Option<AbsSt> {
    match rd(e, a, dst, w, next) {
        Some(p) => {
            let all = p.sec & wmask(w) != 0;
            let lo = bit8(p.sec, 0);
            match op {
                Unary::Not => wr(e, a, dst, w, num(p.sec & wmask(w), full_w(w)), next),
                Unary::Neg => wr(e, with_flags(a, fl_arith(all, lo)), dst, w, neg_val(w, p), next),
                Unary::Inc | Unary::Dec => {
                    let f = fl6(a.flags[0], ft(lo), ft(lo), ft(all), ft(all), ft(all));
                    let v = if op is Inc { add_val(w, p, cst(w, 1)) } else { sub_val(w, p, cst(w, 1)) };
                    wr(e, with_flags(a, f), dst, w, v, next)
                },
                Unary::Bswap => if dst is Reg && (w == Width::W4 || w == Width::W8) {
                    let n = width_bytes(w) as int;
                    wr(e, a, dst, w, num(mk8(|j: int| j < n && bit8(p.sec, n - 1 - j)), full_w(w)), next)
                } else {
                    None
                },
            }
        },
        None => None,
    }
}

/// MUL/IMUL r/m: every result lane depends on every operand lane; DIV/IDIV fault (CTASM-R4).
#[verifier::opaque]
pub open spec fn post_mul(e: Env, a: AbsSt, op: MulDiv, w: Width, src: Opnd, next: u64) -> Option<AbsSt> {
    if op is Div || op is Idiv {
        None
    } else {
        match rd(e, a, src, w, next) {
            Some(q) => {
                let all = (gpr(a, Gpr::Rax).sec | q.sec) & wmask(w) != 0;
                let f = fl6(ft(all), FlagT::Undef, FlagT::Undef, FlagT::Undef, FlagT::Undef, ft(all));
                let a1 = with_flags(a, f);
                if w == Width::W1 {
                    Some(set_gpr(a1, Gpr::Rax, merge(Width::W2, gpr(a, Gpr::Rax), num(if all { 3 } else { 0 }, full_w(Width::W2)))))
                } else {
                    let v = num(if all { wmask(w) } else { 0 }, full_w(w));
                    Some(set_gpr(set_gpr(a1, Gpr::Rax, merge(w, gpr(a, Gpr::Rax), v)), Gpr::Rdx, merge(w, gpr(a, Gpr::Rdx), v)))
                }
            },
            None => None,
        }
    }
}

/// IMUL r, r/m[, imm]: a non-negative source times a non-negative immediate whose product stays below half the
/// modulus keeps a range (an index scaled by an element size).
#[verifier::opaque]
pub open spec fn post_imul(e: Env, a: AbsSt, w: Width, dst: Gpr, src: Opnd, imm: Option<i64>, next: u64) -> Option<AbsSt> {
    if w == Width::W1 || w == Width::W16 {
        None
    } else {
        match rd(e, a, src, w, next) {
            Some(q) => {
                let x = match imm { None => trunc(w, gpr(a, dst)), Some(_) => q };
                let all = (x.sec | q.sec) & wmask(w) != 0;
                let r = match imm {
                    Some(k) => if 0 <= k && k < wmod(w) / 2 && q.kind is Num && 0 <= q.range.lo && q.range.hi * k < wmod(w) / 2 {
                        num_w(w, q.range.lo * k, q.range.hi * k, None)
                    } else { full_w(w) },
                    None => full_w(w),
                };
                let f = fl6(ft(all), FlagT::Undef, FlagT::Undef, FlagT::Undef, FlagT::Undef, ft(all));
                wr(e, with_flags(a, f), Opnd::Reg(dst), w, num(if all { wmask(w) } else { 0 }, r), next)
            },
            None => None,
        }
    }
}

// ---- flag readers and the bit tests ----

/// BT/BTS/BTR/BTC (`sem_flag::exec_flag`): CF is the bit's lane (an immediate index) or every lane of both operands
/// (a register index); ZF is unchanged; the others are undefined (`bt_flags`). A register index into memory may reach
/// any word, so it is refused.
#[verifier::opaque]
pub open spec fn post_bit(e: Env, a: AbsSt, op: BitOp, w: Width, dst: Opnd, bo: Opnd, next: u64) -> Option<AbsSt> {
    if w == Width::W1 || w == Width::W16 || !(bo is Imm || bo is Reg) || !(dst is Reg || dst is Mem) || (dst is Mem && bo is Reg) {
        None
    } else {
        let bsec = match bo { Opnd::Reg(r) => gpr(a, r).sec & wmask(w) != 0, _ => false };
        match rd(e, a, dst, w, next) {
            Some(p) => {
                let cf = match bo {
                    Opnd::Imm(k) => bit8(p.sec, ((k as int % 256) % wbits(w) as int) / 8),
                    _ => bsec || p.sec & wmask(w) != 0,
                };
                let a1 = with_flags(a, fl6(ft(cf), FlagT::Undef, FlagT::Undef, a.flags[3], FlagT::Undef, FlagT::Undef));
                if op is Bt {
                    Some(a1)
                } else {
                    wr(e, a1, dst, w, num((p.sec | (if bsec { 0xffu8 } else { 0u8 })) & wmask(w), full_w(w)), next)
                }
            },
            None => None,
        }
    }
}

} // verus!

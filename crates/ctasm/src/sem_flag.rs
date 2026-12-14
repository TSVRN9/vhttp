//! BT/BTS/BTR/BTC, SETcc and CMOVcc semantics (docs/design/ct-asm.md §5.3, plan Task A7c): `sem::exec_flag`.
//! BT leaves ZF unchanged and OF, SF, AF, PF undefined (SDM Vol. 2 BT, Flags Affected; coordinator ruling). A memory
//! operand with a register bit offset addresses the bit string (SDM Vol. 2 BT, Operation), so the secret offset shows
//! in the `Rd`/`Wr` address. SETcc, CMOVcc and a flag read fault on an undefined flag (CTASM-R22).
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{Ctx, Flags, Leak, MState};
#[cfg(verus_keep_ghost)]
use crate::sem_core::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

pub open spec fn bit_set(x: nat, k: nat) -> nat { if bit(x, k) { x } else { x + pow2(k) } }

pub open spec fn bit_clr(x: nat, k: nat) -> nat { if bit(x, k) { (x - pow2(k)) as nat } else { x } }

/// `x` after `op` on bit `k`.
pub open spec fn bit_new(op: BitOp, x: nat, k: nat) -> nat {
    match op {
        BitOp::Bt => x,
        BitOp::Bts => bit_set(x, k),
        BitOp::Btr => bit_clr(x, k),
        BitOp::Btc => if bit(x, k) { bit_clr(x, k) } else { bit_set(x, k) },
    }
}

/// The (operand-sized word offset, bit index) a bit operand selects: an imm8 is taken modulo the size; a register
/// offset is signed and, against memory, reaches `off div size` words away (SDM Vol. 2 BT).
pub open spec fn bit_loc(s: MState, w: Width, bo: Opnd, mem_dst: bool) -> Option<(int, nat)> {
    let n = wbits(w) as int;
    match bo {
        Opnd::Imm(k) => Some((0, ((k as int % 256) % n) as nat)),
        Opnd::Reg(r) => {
            let off = sx(w, s.gpr[gpr_index(r) as int] as nat);
            Some((if mem_dst { off / n } else { 0 }, (off % n) as nat))
        },
        _ => None,
    }
}

/// BT's flags: CF the bit, ZF unchanged, OF SF AF PF undefined.
pub open spec fn bt_flags(f: Flags, c: bool) -> Flags {
    Flags { cf: Some(c), pf: None, af: None, zf: f.zf, sf: None, of: None }
}

pub open spec fn exec_flag(ctx: Ctx, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> {
    match i {
        Instr::Bit { op, w, dst, bit: bo } => {
            if w == Width::W1 || w == Width::W16 {
                None
            } else {
                match bit_loc(s, w, bo, dst is Mem) {
                    None => None,
                    Some((word, k)) => match dst {
                        Opnd::Reg(_) => match read_opnd(s, dst, w, s.rip) {
                            None => None,
                            Some((v, rl)) => {
                                let c = bit(v as nat, k);
                                if op == BitOp::Bt {
                                    Some((crate::sem_shift::with_flags(s, bt_flags(s.flags, c)), rl))
                                } else {
                                    match write_opnd(s, dst, w, bit_new(op, v as nat, k) as u64, s.rip) {
                                        None => None,
                                        Some((s2, wl)) => Some((crate::sem_shift::with_flags(s2, bt_flags(s.flags, c)), rl + wl)),
                                    }
                                }
                            },
                        },
                        Opnd::Mem(m) => {
                            let a = wrap(ea(s, m, s.rip) as int + word * width_bytes(w) as int);
                            let nb = width_bytes(w);
                            match read_mem(s, a, nb) {
                                None => None,
                                Some(x) => {
                                    let c = bit(x, k);
                                    if op == BitOp::Bt {
                                        Some((crate::sem_shift::with_flags(s, bt_flags(s.flags, c)), seq![Leak::Rd(a, nb)]))
                                    } else {
                                        match write_mem(s, a, nb, bit_new(op, x, k)) {
                                            None => None,
                                            Some(s2) => Some((crate::sem_shift::with_flags(s2, bt_flags(s.flags, c)),
                                                seq![Leak::Rd(a, nb), Leak::Wr(a, nb)])),
                                        }
                                    }
                                },
                            }
                        },
                        _ => None,
                    },
                }
            }
        },
        Instr::Setcc { c, dst } => match cond(c, s.flags) {
            None => None,
            Some(b) => write_opnd(s, dst, Width::W1, if b { 1 } else { 0 }, s.rip),
        },
        // CMOVcc reads its source whatever the condition; a false 32-bit move still zero-extends the destination.
        Instr::Cmov { c, w, dst, src } => match (cond(c, s.flags), read_opnd(s, src, w, s.rip)) {
            (Some(b), Some((v, rl))) => {
                let old = (s.gpr[gpr_index(dst) as int] as nat % wmod(w)) as u64;
                match write_opnd(s, Opnd::Reg(dst), w, if b { v } else { old }, s.rip) {
                    None => None,
                    Some((s2, wl)) => Some((s2, rl + wl)),
                }
            },
            _ => None,
        },
        _ => None,
    }
}

// ---- witnesses (plan Task A7c Step 1; no `requires`) ----

/// `bt %rax, %r12` (rax = 2, r12 = 4): CF = bit 2 of r12 = 1, ZF unchanged, OF SF AF PF undefined, no leak.
proof fn witness_bt(ctx: Ctx, s: MState)
    ensures
        s.gpr.len() == 16 && s.gpr[0] == 2 && s.gpr[12] == 4 ==> match exec_flag(ctx, Instr::Bit { op: BitOp::Bt,
            w: Width::W8, dst: Opnd::Reg(Gpr::R12), bit: Opnd::Reg(Gpr::Rax) }, s) {
            Some((s2, lk)) => s2.flags == Flags { cf: Some(true), pf: None, af: None, zf: s.flags.zf, sf: None, of: None }
                && lk == Seq::<Leak>::empty() && s2.gpr == s.gpr,
            None => false,
        },
{
    vstd::arithmetic::power2::lemma2_to64();
    if s.gpr.len() == 16 && s.gpr[0] == 2 && s.gpr[12] == 4 {
        assert(wbits(Width::W8) == 64);
        assert(sx(Width::W8, 2) == 2);
        assert(s.gpr[gpr_index(Gpr::Rax) as int] as nat == 2);
        assert(bit_loc(s, Width::W8, Opnd::Reg(Gpr::Rax), false) == Some((0int, 2nat)));
        assert(read_opnd(s, Opnd::Reg(Gpr::R12), Width::W8, s.rip) == Some((4u64, Seq::<Leak>::empty())));
        assert(bit(4, 2)) by (compute);
    }
}

/// `setae` and `cmovae` on an undefined CF fault.
proof fn witness_undef(ctx: Ctx, s: MState)
    ensures
        s.flags.cf is None ==> exec_flag(ctx, Instr::Setcc { c: Cond::Ae, dst: Opnd::Reg(Gpr::Rax) }, s) is None
            && exec_flag(ctx, Instr::Cmov { c: Cond::Ae, w: Width::W8, dst: Gpr::Rax, src: Opnd::Reg(Gpr::Rcx) }, s) is None,
{
}

} // verus!

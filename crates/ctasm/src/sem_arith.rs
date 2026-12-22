//! One-operand, MUL/IMUL and two/three-operand IMUL semantics (docs/design/ct-asm.md §5.3, plan Task A7c):
//! `sem::exec_arith`. DIV and IDIV fault (CTASM-R4: absent from the subset). MUL/IMUL leave SF, ZF, AF, PF undefined
//! (SDM Vol. 2 MUL, IMUL: Flags Affected), INC/DEC leave CF as it was, NOT touches no flag.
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

/// The `n` low bytes of `x` in reverse order (SDM Vol. 2 BSWAP).
pub open spec fn bsw(x: nat, n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { (x % 256) * pow2(((n - 1) * 8) as nat) + bsw(x / 256, (n - 1) as nat) }
}

/// CF = OF = `c`; the SDM leaves SF, ZF, AF and PF undefined.
pub open spec fn mul_flags(c: bool) -> Flags {
    Flags { cf: Some(c), pf: None, af: None, zf: None, sf: None, of: Some(c) }
}

/// The result and flags of a one-operand `op` on the `w`-wide `v` (SDM Vol. 2 NOT, NEG, INC, DEC, BSWAP).
pub open spec fn un_val(op: Unary, w: Width, v: u64, f: Flags, reg: bool) -> Option<(u64, Flags)> {
    let x = v as nat % wmod(w);
    match op {
        Unary::Not => Some(((wmod(w) - 1 - x) as u64, f)),
        Unary::Neg => Some(((((wmod(w) - x) as nat) % wmod(w)) as u64, flags_sub(w, 0, v, false))),
        Unary::Inc => {
            let g = flags_add(w, v, 1, false);
            Some((((x + 1) % wmod(w)) as u64, Flags { cf: f.cf, pf: g.pf, af: g.af, zf: g.zf, sf: g.sf, of: g.of }))
        },
        Unary::Dec => {
            let g = flags_sub(w, v, 1, false);
            Some(((((x + wmod(w) - 1) as nat) % wmod(w)) as u64, Flags { cf: f.cf, pf: g.pf, af: g.af, zf: g.zf, sf: g.sf, of: g.of }))
        },
        Unary::Bswap => if reg && (w == Width::W4 || w == Width::W8) { Some((bsw(x, width_bytes(w)) as u64, f)) } else { None },
    }
}

pub open spec fn exec_arith(ctx: Ctx, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> {
    match i {
        Instr::Un { op, w, dst } => match read_opnd(s, dst, w, s.rip) {
            None => None,
            Some((v, rl)) => match un_val(op, w, v, s.flags, dst is Reg) {
                None => None,
                Some((r, f)) => match write_opnd(s, dst, w, r, s.rip) {
                    None => None,
                    Some((s2, wl)) => Some((crate::sem_shift::with_flags(s2, f), rl + wl)),
                },
            },
        },
        // MUL, IMUL r/m: AL*r/m -> AX, AX*r/m -> DX:AX, EAX -> EDX:EAX, RAX -> RDX:RAX (SDM Vol. 2 MUL, IMUL).
        Instr::MulDiv { op, w, src } => {
            if op == MulDiv::Div || op == MulDiv::Idiv {
                None
            } else {
                match read_opnd(s, src, w, s.rip) {
                    None => None,
                    Some((b, rl)) => {
                        let signed = op == MulDiv::Imul;
                        let m = wmod(w) as int;
                        let a = s.gpr[0] as nat % wmod(w);
                        let p: int = if signed { sx(w, a) * sx(w, b as nat) } else { a as int * (b as nat % wmod(w)) as int };
                        let lo = (p % m) as nat;
                        let hi = ((p / m) % m) as nat;
                        let c = if signed { p != sx(w, lo) } else { hi != 0 };
                        let g = if w == Width::W1 {
                            s.gpr.update(0, merge_gpr(s.gpr[0], Width::W2, (hi * 256 + lo) as u64))
                        } else {
                            s.gpr.update(0, merge_gpr(s.gpr[0], w, lo as u64)).update(2, merge_gpr(s.gpr[2], w, hi as u64))
                        };
                        Some((MState { rip: s.rip, gpr: g, xmm: s.xmm, flags: mul_flags(c), mem: s.mem, wr: s.wr }, rl))
                    },
                }
            }
        },
        // IMUL r, r/m and IMUL r, r/m, imm: the signed product truncated to `w`; CF = OF = the product did not fit.
        Instr::Imul { w, dst, src, imm } => {
            if w == Width::W1 || w == Width::W16 {
                None
            } else {
                match read_opnd(s, src, w, s.rip) {
                    None => None,
                    Some((b, rl)) => {
                        let a: u64 = match imm { None => (s.gpr[gpr_index(dst) as int] as nat % wmod(w)) as u64, Some(_) => b };
                        let y: u64 = match imm { None => b, Some(k) => (k as int % wmod(w) as int) as u64 };
                        let p = sx(w, a as nat) * sx(w, y as nat);
                        let r = (p % wmod(w) as int) as u64;
                        match write_opnd(s, Opnd::Reg(dst), w, r, s.rip) {
                            None => None,
                            Some((s2, wl)) => Some((crate::sem_shift::with_flags(s2, mul_flags(p != sx(w, r as nat))), rl + wl)),
                        }
                    },
                }
            }
        },
        _ => None,
    }
}

} // verus!

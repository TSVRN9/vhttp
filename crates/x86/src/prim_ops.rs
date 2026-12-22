//! What the opcode groups share above `prim` (docs/x86/design.md §3): the operand size, the prefixes a row tolerates, the
//! ModRM read with its byte-register check, the condition numbering. Part of the CPU spec. The bodies are phase ctasm's
//! `decode_ops` and `decode_help` (18ce0032); `row_ok` also refuses FS and LOCK.
use crate::isa::*;
use crate::prim::*;
use vstd::prelude::*;

verus! {

/// The operand size of a non-byte instruction (SDM Vol. 2 §2.2.1.2: REX.W gives 64 bits, else the 66 prefix gives 16,
/// else 32).
pub open spec fn opsz(p: Pfx) -> Width {
    if rex_bit(p, 3) == 1 { Width::W8 } else if p.opsize { Width::W2 } else { Width::W4 }
}

/// Odd opcodes of the `op r/m, r` families are the full-size form, even ones the byte form (SDM Vol. 2 Appendix A).
pub open spec fn wsel(p: Pfx, o: u8) -> Width { if o & 1 == 0 { Width::W1 } else { opsz(p) } }

/// The immediate `iz` of a width: 8 bits for a byte op, 16 with 66, else 32 (sign-extended under REX.W) (§2.1.6).
pub open spec fn iz_w(w: Width) -> Width {
    if w == Width::W1 { Width::W1 } else if w == Width::W2 { Width::W2 } else { Width::W4 }
}

/// The register of the `+rd` opcodes (B0-BF, 90-97, 50-5F), REX.B extended (SDM Vol. 2 §3.1.1.1 "+rb, +rw, +rd").
pub open spec fn plus_reg(p: Pfx, o: u8) -> Gpr { gpr_of((o & 7) | (rex_bit(p, 0) << 3u8)) }

/// The condition of `tttn` (SDM Vol. 1 Appendix B, Table B-1).
pub open spec fn cond_of(t: u8) -> Cond {
    match t % 16 {
        0 => Cond::O, 1 => Cond::No, 2 => Cond::B, 3 => Cond::Ae, 4 => Cond::E, 5 => Cond::Ne, 6 => Cond::Be,
        7 => Cond::A, 8 => Cond::S, 9 => Cond::Ns, 10 => Cond::P, 11 => Cond::Np, 12 => Cond::L, 13 => Cond::Ge,
        14 => Cond::Le, _ => Cond::G,
    }
}

/// The width of a row that has a byte form (`byte`) and a `v` form: opcode bit 0 clear selects the byte form.
pub open spec fn sz_w(p: Pfx, byte: bool) -> Width { if byte { Width::W1 } else { opsz(p) } }

/// A byte row takes no legacy prefix; a `v` row takes 66 only (F3, F2 and 2E would be other instructions or
/// padding the subset does not read, so they reject).
pub open spec fn row_ok(p: Pfx, byte: bool) -> bool {
    !(byte && p.opsize) && !p.rep && !p.repne && !p.cs && !p.fs && !p.lock
}

/// A mod-11 r/m the SSE rows name: `Opnd::Reg(g)` is `xmm(g)`, a memory operand is itself.
pub open spec fn xmm_of(o: Opnd) -> Opnd {
    match o { Opnd::Reg(g) => Opnd::Xmm(gpr_index(g) as u8), _ => o }
}

/// A signed displacement as a 64-bit two's complement number (a `Target::Direct` before `decode::abs_target`).
pub open spec fn u64_of(v: i64) -> u64 { ((v as int) % 0x1_0000_0000_0000_0000int) as u64 }

/// ModRM at `bs[at]` for an instruction of width `w`: the reg field (REX.R folded in), the r/m operand and the index
/// after the ModRM, SIB and displacement. A byte-wide form refuses `ah`..`bh`; `regop` says the reg
/// field names a register operand (not a /digit), which the check then covers too.
pub open spec fn mrm(bs: Seq<u8>, at: nat, p: Pfx, w: Width, regop: bool) -> Option<(u8, Opnd, nat)> {
    match modrm(bs, at, p) {
        Some((reg, o, l)) => if w == Width::W1 && !(byte_reg_ok(p, o) && (!regop || byte_reg_ok(p, Opnd::Reg(gpr_of(reg))))) {
            None
        } else {
            Some((reg, o, at + l))
        },
        None => None,
    }
}

/// The ModRM fields of a row that decodes `ah`..`bh` : no byte register is refused, and at `w` = W1
/// the r/m register goes through `byte_opnd` (`mrm` at W8 is `modrm` unrestricted).
pub open spec fn mrm_h(bs: Seq<u8>, at: nat, p: Pfx, w: Width) -> Option<(u8, Opnd, nat)> {
    match mrm(bs, at, p, Width::W8, false) {
        Some((reg, o, end)) => Some((reg, wopnd(p, w, o), end)),
        None => None,
    }
}

/// A register operand of width `w`: `byte_opnd` at W1, unchanged otherwise.
pub open spec fn wopnd(p: Pfx, w: Width, o: Opnd) -> Opnd { if w == Width::W1 { byte_opnd(p, o) } else { o } }

// ---- exec mirrors ----

pub fn opsz_x(p: Pfx) -> (w: Width)
    ensures w == opsz(p),
{
    if rex_bit_x(p, 3) == 1 { Width::W8 } else if p.opsize { Width::W2 } else { Width::W4 }
}

pub fn wsel_x(p: Pfx, o: u8) -> (w: Width)
    ensures w == wsel(p, o),
{
    if o & 1 == 0 { Width::W1 } else { opsz_x(p) }
}

pub fn iz_w_x(w: Width) -> (r: Width)
    ensures r == iz_w(w),
{
    match w { Width::W1 => Width::W1, Width::W2 => Width::W2, _ => Width::W4 }
}

pub fn cond_of_x(t: u8) -> (c: Cond)
    ensures c == cond_of(t),
{
    match t % 16 {
        0 => Cond::O, 1 => Cond::No, 2 => Cond::B, 3 => Cond::Ae, 4 => Cond::E, 5 => Cond::Ne, 6 => Cond::Be,
        7 => Cond::A, 8 => Cond::S, 9 => Cond::Ns, 10 => Cond::P, 11 => Cond::Np, 12 => Cond::L, 13 => Cond::Ge,
        14 => Cond::Le, _ => Cond::G,
    }
}

pub fn plus_reg_x(p: Pfx, o: u8) -> (g: Gpr)
    ensures g == plus_reg(p, o),
{
    gpr_of_x((o & 7) | (rex_bit_x(p, 0) << 3u8))
}

pub fn u64_of_x(v: i64) -> (r: u64)
    ensures r == u64_of(v),
{
    proof {
        let m = 0x1_0000_0000_0000_0000int;
        let x = (v as int) % m;
        assert(0 <= x && x < m) by (nonlinear_arith) requires x == (v as int) % m, m > 0;
        if v >= 0 {
            vstd::arithmetic::div_mod::lemma_small_mod(v as nat, m as nat);
        } else {
            vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(v as int, m);
            vstd::arithmetic::div_mod::lemma_small_mod((v as int + m) as nat, m as nat);
        }
        if v >= 0 {
            assert(((v as u64) as i128) == (v as i128)) by (bit_vector) requires v >= 0;
        } else {
            assert(((v as u64) as i128) == (v as i128) + 18446744073709551616i128) by (bit_vector) requires v < 0;
        }
        assert(((v as u64) as int) == x);
    }
    v as u64
}

pub fn sz_w_x(p: Pfx, byte: bool) -> (w: Width)
    ensures w == sz_w(p, byte),
{
    if byte { Width::W1 } else { opsz_x(p) }
}

pub fn row_ok_x(p: Pfx, byte: bool) -> (r: bool)
    ensures r == row_ok(p, byte),
{
    !(byte && p.opsize) && !p.rep && !p.repne && !p.cs && !p.fs && !p.lock
}

pub fn xmm_of_x(o: Opnd) -> (r: Opnd)
    ensures r == xmm_of(o),
{
    match o {
        Opnd::Reg(g) => Opnd::Xmm(match g {
            Gpr::Rax => 0u8, Gpr::Rcx => 1, Gpr::Rdx => 2, Gpr::Rbx => 3, Gpr::Rsp => 4, Gpr::Rbp => 5, Gpr::Rsi => 6,
            Gpr::Rdi => 7, Gpr::R8 => 8, Gpr::R9 => 9, Gpr::R10 => 10, Gpr::R11 => 11, Gpr::R12 => 12, Gpr::R13 => 13,
            Gpr::R14 => 14, Gpr::R15 => 15,
        }),
        _ => o,
    }
}

/// `mrm` on a buffer.
pub fn mrm_x(s: &[u8], at: usize, p: Pfx, w: Width, regop: bool) -> (r: Option<(u8, Opnd, usize)>)
    ensures r matches Some((a, b, c)) ==> mrm(s@, at as nat, p, w, regop) == Some((a, b, c as nat)) && at < c <= s@.len(),
{
    let len = s.len();
    match modrm_x(s, at, p) {
        Some((reg, o, l)) => {
            if matches!(w, Width::W1) && !(byte_reg_ok_x(p, o) && (!regop || byte_reg_ok_x(p, Opnd::Reg(gpr_of_x(reg))))) {
                None
            } else {
                Some((reg, o, at + l))
            }
        },
        None => None,
    }
}

pub fn wopnd_x(p: Pfx, w: Width, o: Opnd) -> (r: Opnd)
    ensures r == wopnd(p, w, o),
{
    if matches!(w, Width::W1) { byte_opnd_x(p, o) } else { o }
}

/// `mrm_h` on a buffer.
pub fn mrm_h_x(s: &[u8], at: usize, p: Pfx, w: Width) -> (r: Option<(u8, Opnd, usize)>)
    ensures r matches Some((a, b, c)) ==> mrm_h(s@, at as nat, p, w) == Some((a, b, c as nat)) && at < c <= s@.len(),
{
    match mrm_x(s, at, p, Width::W8, false) {
        Some((reg, o, end)) => Some((reg, wopnd_x(p, w, o), end)),
        None => None,
    }
}

} // verus!

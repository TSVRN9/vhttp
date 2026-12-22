//! Instruction group `mov` (docs/x86/design.md §3-4): MOV, MOVZX, MOVSX, MOVSXD, LEA, XCHG (63, 86-8B, 8D, 90+r,
//! B0-BF, C6/C7 /0, 0F B6/B7/BE/BF). MOV alone reads `Opnd::MemFs`, at `fs` plus the effective address; XCHG with
//! memory is implicitly locked (SDM Vol. 3A §9.1.2.1), which a single thread cannot see. AST: `Mov`, `Movx`, `Lea`,
//! `Xchg`.
//! Bodies from phase ctasm's sem_mov, decode_mov (18ce0032).
use crate::isa::*;
use crate::prim::*;
use crate::prim_ops::*;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::xops::*;
use crate::xstate::XState;
use vstd::prelude::*;

verus! {

// ---- decoder ----

/// `mov r/m, r` (88, 89: `to_rm`) or `mov r, r/m` (8A, 8B). At W1 either register may be `ah`..`bh` (`mrm_h`).
pub open spec fn mov_row(bs: Seq<u8>, p: Pfx, n: nat, w: Width, to_rm: bool) -> Option<(Instr, nat)> {
    match mrm_h(bs, n + 1, p, w) {
        Some((reg, rm, end)) => {
            let r = wopnd(p, w, Opnd::Reg(gpr_of(reg)));
            Some((if to_rm { Instr::Mov { w, dst: rm, src: r } } else { Instr::Mov { w, dst: r, src: rm } }, end))
        },
        None => None,
    }
}

/// `xchg r/m, r` (86, 87).
pub open spec fn xchg_row(bs: Seq<u8>, p: Pfx, n: nat, w: Width) -> Option<(Instr, nat)> {
    match mrm(bs, n + 1, p, w, true) {
        Some((reg, rm, end)) => Some((Instr::Xchg { w, a: rm, b: gpr_of(reg) }, end)),
        None => None,
    }
}

/// `lea r, m` (8D /r): the r/m operand must be memory (mod 11 is #UD).
pub open spec fn lea_row(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    match mrm(bs, n + 1, p, opsz(p), false) {
        Some((reg, Opnd::Mem(m), end)) => Some((Instr::Lea { w: opsz(p), dst: gpr_of(reg), m }, end)),
        _ => None,
    }
}

/// `mov r8, imm8` (B0+rb).
pub open spec fn movb_row(bs: Seq<u8>, p: Pfx, n: nat, o: u8) -> Option<(Instr, nat)> {
    let dst = Opnd::Reg(plus_reg(p, o));
    if !byte_reg_ok(p, dst) {
        None
    } else {
        match imm(bs, n + 1, Width::W1) {
            Some((v, l)) => Some((Instr::Mov { w: Width::W1, dst, src: Opnd::Imm(v) }, n + 1 + l)),
            None => None,
        }
    }
}

/// `mov r, imm` (B8+rd): imm16 with 66, imm32, imm64 under REX.W.
pub open spec fn movi_row(bs: Seq<u8>, p: Pfx, n: nat, o: u8) -> Option<(Instr, nat)> {
    let w = opsz(p);
    match imm(bs, n + 1, if w == Width::W8 { Width::W8 } else { iz_w(w) }) {
        Some((v, l)) => Some((Instr::Mov { w, dst: Opnd::Reg(plus_reg(p, o)), src: Opnd::Imm(v) }, n + 1 + l)),
        None => None,
    }
}

/// `mov r/m, imm` (C6 /0 ib, C7 /0 iz): the immediate follows the ModRM operand.
pub open spec fn movimm_row(bs: Seq<u8>, p: Pfx, n: nat, w: Width) -> Option<(Instr, nat)> {
    match mrm(bs, n + 1, p, w, false) {
        Some((reg, rm, end)) => if reg % 8 != 0 {
            None
        } else {
            match imm(bs, end, iz_w(w)) {
                Some((v, l)) => Some((Instr::Mov { w, dst: rm, src: Opnd::Imm(v) }, end + l)),
                None => None,
            }
        },
        None => None,
    }
}

/// `xchg r, rax` (90+r, r != 0 or REX.B).
pub open spec fn xchga_row(p: Pfx, n: nat, o: u8) -> Option<(Instr, nat)> {
    Some((Instr::Xchg { w: opsz(p), a: Opnd::Reg(Gpr::Rax), b: plus_reg(p, o) }, n + 1))
}

/// `movzx` (0F B6, B7) and `movsx` (0F BE, BF) `r, r/m` with the second opcode byte `o2`: the source is 8 or 16 bits
/// and narrower than the destination; an 8-bit source register may be `ah`..`bh` (`mrm_h`).
pub open spec fn movx_row(bs: Seq<u8>, p: Pfx, n: nat, o2: u8) -> Option<(Instr, nat)> {
    let src_w = if o2 & 1 == 0 { Width::W1 } else { Width::W2 };
    let w = opsz(p);
    if src_w == Width::W2 && w == Width::W2 {
        None
    } else {
        match mrm_h(bs, n + 2, p, src_w) {
            Some((reg, rm, end)) => Some((Instr::Movx { signed: o2 >= 0xbe, w, src_w, dst: gpr_of(reg), src: rm }, end)),
            None => None,
        }
    }
}

/// `mov r, fs:m` (8A, 8B under 64): the FS override on a memory source (SDM Vol. 1 §3.4.2.1). No other row takes it.
pub open spec fn movfs_row(bs: Seq<u8>, p: Pfx, n: nat, w: Width) -> Option<(Instr, nat)> {
    match mov_row(bs, p, n, w, false) {
        Some((Instr::Mov { w, dst, src: Opnd::Mem(m) }, end)) => Some((Instr::Mov { w, dst, src: Opnd::MemFs(m) }, end)),
        _ => None,
    }
}

/// `movsxd r64, r/m32` (REX.W 63 /r; SDM Vol. 2 MOVSX/MOVSXD). Without REX.W it extends nothing and is refused.
pub open spec fn movsxd_row(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    if opsz(p) != Width::W8 { None } else {
        match mrm(bs, n + 1, p, Width::W4, false) {
            Some((reg, rm, end)) => Some((Instr::Movx { signed: true, w: Width::W8, src_w: Width::W4, dst: gpr_of(reg), src: rm }, end)),
            None => None,
        }
    }
}

/// The move instruction whose opcode byte is `bs[n]`, after prefixes `p`: the instruction and the index after it.
pub open spec fn dec_mov(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    if n >= bs.len() || p.rep || p.repne || p.cs || p.lock {
        None
    } else {
        let o = bs[n as int];
        if p.fs {
            if o == 0x8a || o == 0x8b { movfs_row(bs, p, n, wsel(p, o)) } else { None }
        } else if o == 0x63 {
            movsxd_row(bs, p, n)
        } else if 0x88 <= o && o <= 0x8b {
            mov_row(bs, p, n, wsel(p, o), o < 0x8a)
        } else if o == 0x86 || o == 0x87 {
            xchg_row(bs, p, n, wsel(p, o))
        } else if o == 0x8d {
            lea_row(bs, p, n)
        } else if 0xb0 <= o && o <= 0xb7 {
            movb_row(bs, p, n, o)
        } else if 0xb8 <= o && o <= 0xbf {
            movi_row(bs, p, n, o)
        } else if o == 0xc6 || o == 0xc7 {
            movimm_row(bs, p, n, wsel(p, o))
        } else if 0x90 <= o && o <= 0x97 && (o != 0x90 || rex_bit(p, 0) == 1) {
            xchga_row(p, n, o)
        } else if o == 0x0f && n + 1 < bs.len() && (bs[(n + 1) as int] == 0xb6 || bs[(n + 1) as int] == 0xb7
            || bs[(n + 1) as int] == 0xbe || bs[(n + 1) as int] == 0xbf) {
            movx_row(bs, p, n, bs[(n + 1) as int])
        } else {
            None
        }
    }
}

fn mov_row_x(s: &[u8], p: Pfx, n: usize, w: Width, to_rm: bool) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> mov_row(s@, p, n as nat, w, to_rm) == Some((i, l as nat)) && n < l <= s@.len(),
{
    let len = s.len();
    match mrm_h_x(s, n + 1, p, w) {
        Some((reg, rm, end)) => {
            let r = wopnd_x(p, w, Opnd::Reg(gpr_of_x(reg)));
            Some((if to_rm { Instr::Mov { w, dst: rm, src: r } } else { Instr::Mov { w, dst: r, src: rm } }, end))
        },
        None => None,
    }
}

fn xchg_row_x(s: &[u8], p: Pfx, n: usize, w: Width) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> xchg_row(s@, p, n as nat, w) == Some((i, l as nat)) && n < l <= s@.len(),
{
    let len = s.len();
    match mrm_x(s, n + 1, p, w, true) {
        Some((reg, rm, end)) => Some((Instr::Xchg { w, a: rm, b: gpr_of_x(reg) }, end)),
        None => None,
    }
}

fn lea_row_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> lea_row(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    let len = s.len();
    let w = opsz_x(p);
    match mrm_x(s, n + 1, p, w, false) {
        Some((reg, Opnd::Mem(m), end)) => Some((Instr::Lea { w, dst: gpr_of_x(reg), m }, end)),
        _ => None,
    }
}

fn movb_row_x(s: &[u8], p: Pfx, n: usize, o: u8) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> movb_row(s@, p, n as nat, o) == Some((i, l as nat)) && n < l <= s@.len(),
{
    let len = s.len();
    let dst = Opnd::Reg(plus_reg_x(p, o));
    if !byte_reg_ok_x(p, dst) {
        None
    } else {
        match imm_x(s, n + 1, Width::W1) {
            Some((v, l)) => Some((Instr::Mov { w: Width::W1, dst, src: Opnd::Imm(v) }, n + 1 + l)),
            None => None,
        }
    }
}

fn movi_row_x(s: &[u8], p: Pfx, n: usize, o: u8) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> movi_row(s@, p, n as nat, o) == Some((i, l as nat)) && n < l <= s@.len(),
{
    let len = s.len();
    let w = opsz_x(p);
    match imm_x(s, n + 1, if matches!(w, Width::W8) { Width::W8 } else { iz_w_x(w) }) {
        Some((v, l)) => Some((Instr::Mov { w, dst: Opnd::Reg(plus_reg_x(p, o)), src: Opnd::Imm(v) }, n + 1 + l)),
        None => None,
    }
}

fn movimm_row_x(s: &[u8], p: Pfx, n: usize, w: Width) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> movimm_row(s@, p, n as nat, w) == Some((i, l as nat)) && n < l <= s@.len(),
{
    let len = s.len();
    match mrm_x(s, n + 1, p, w, false) {
        Some((reg, rm, end)) => if reg % 8 != 0 {
            None
        } else {
            match imm_x(s, end, iz_w_x(w)) {
                Some((v, l)) => Some((Instr::Mov { w, dst: rm, src: Opnd::Imm(v) }, end + l)),
                None => None,
            }
        },
        None => None,
    }
}

fn movx_row_x(s: &[u8], p: Pfx, n: usize, o2: u8) -> (r: Option<(Instr, usize)>)
    requires n + 1 < s@.len(),
    ensures r matches Some((i, l)) ==> movx_row(s@, p, n as nat, o2) == Some((i, l as nat)) && n < l <= s@.len(),
{
    let len = s.len();
    let src_w = if o2 & 1 == 0 { Width::W1 } else { Width::W2 };
    let w = opsz_x(p);
    if matches!(src_w, Width::W2) && matches!(w, Width::W2) {
        None
    } else {
        match mrm_h_x(s, n + 2, p, src_w) {
            Some((reg, rm, end)) => Some((Instr::Movx { signed: o2 >= 0xbe, w, src_w, dst: gpr_of_x(reg), src: rm }, end)),
            None => None,
        }
    }
}

fn movfs_row_x(s: &[u8], p: Pfx, n: usize, w: Width) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> movfs_row(s@, p, n as nat, w) == Some((i, l as nat)) && n < l <= s@.len(),
{
    match mov_row_x(s, p, n, w, false) {
        Some((Instr::Mov { w, dst, src: Opnd::Mem(m) }, end)) => Some((Instr::Mov { w, dst, src: Opnd::MemFs(m) }, end)),
        _ => None,
    }
}

fn movsxd_row_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> movsxd_row(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    let len = s.len();
    if !matches!(opsz_x(p), Width::W8) { None } else {
        match mrm_x(s, n + 1, p, Width::W4, false) {
            Some((reg, rm, end)) => Some((Instr::Movx { signed: true, w: Width::W8, src_w: Width::W4, dst: gpr_of_x(reg), src: rm }, end)),
            None => None,
        }
    }
}

/// The move instruction at `s[n]` (opcode offset, prefixes `p`), as `dec_mov` reads it.
pub fn dec_mov_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> dec_mov(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    if p.rep || p.repne || p.cs || p.lock {
        return None;
    }
    let o = s[n];
    let w = wsel_x(p, o);
    let len = s.len();
    if p.fs {
        if o == 0x8a || o == 0x8b { movfs_row_x(s, p, n, w) } else { None }
    } else if o == 0x63 {
        movsxd_row_x(s, p, n)
    } else if 0x88 <= o && o <= 0x8b {
        mov_row_x(s, p, n, w, o < 0x8a)
    } else if o == 0x86 || o == 0x87 {
        xchg_row_x(s, p, n, w)
    } else if o == 0x8d {
        lea_row_x(s, p, n)
    } else if 0xb0 <= o && o <= 0xb7 {
        movb_row_x(s, p, n, o)
    } else if 0xb8 <= o && o <= 0xbf {
        movi_row_x(s, p, n, o)
    } else if o == 0xc6 || o == 0xc7 {
        movimm_row_x(s, p, n, w)
    } else if 0x90 <= o && o <= 0x97 && (o != 0x90 || rex_bit_x(p, 0) == 1) {
        Some((Instr::Xchg { w: opsz_x(p), a: Opnd::Reg(Gpr::Rax), b: plus_reg_x(p, o) }, n + 1))
    } else if o == 0x0f && n + 1 < s.len() {
        let o2 = s[n + 1];
        if o2 == 0xb6 || o2 == 0xb7 || o2 == 0xbe || o2 == 0xbf { movx_row_x(s, p, n, o2) } else { None }
    } else {
        None
    }
}

// ---- effect ----

/// MOV's source: `read_opnd`, and a memory operand under the FS override, at the FS base plus the effective address
/// (SDM Vol. 1 §3.4.2.1).
pub open spec fn mov_src(fs: u64, s: MState, o: Opnd, w: Width) -> Option<(u64, Seq<Leak>)> {
    match o {
        Opnd::MemFs(m) => if w == Width::W16 { None } else {
            let a = wrap(fs as int + ea(s, m, s.rip) as int);
            match read_mem(s, a, width_bytes(w)) { Some(v) => Some((v as u64, seq![Leak::Rd(a, width_bytes(w))])), None => None }
        },
        _ => read_opnd(s, o, w, s.rip),
    }
}

/// Reads precede writes. LEA computes the address and touches no memory (no leak). XCHG with a
/// memory operand reads then writes it (the implicit LOCK changes no access); its destination writes follow both reads.
pub open spec fn exec_mov(fs: u64, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> {
    let next = s.rip;
    match i {
        Instr::Mov { w, dst, src } => match mov_src(fs, s, src, w) {
            Some((v, l1)) => match write_opnd(s, dst, w, v, next) {
                Some((s2, l2)) => Some((s2, l1 + l2)),
                None => None,
            },
            None => None,
        },
        // MOVZX zero-extends, MOVSX sign-extends the `src_w` source into the `w` destination.
        Instr::Movx { signed, w, src_w, dst, src } => match read_opnd(s, src, src_w, next) {
            Some((v, l1)) => {
                let x: u64 = if signed { wrap(sx(src_w, v as nat)) } else { v };
                match write_opnd(s, Opnd::Reg(dst), w, x, next) {
                    Some((s2, l2)) => Some((s2, l1 + l2)),
                    None => None,
                }
            },
            None => None,
        },
        Instr::Lea { w, dst, m } => match write_opnd(s, Opnd::Reg(dst), w, ea(s, m, next), next) {
            Some((s2, l)) => Some((s2, l)),
            None => None,
        },
        Instr::Xchg { w, a, b } => match (read_opnd(s, a, w, next), read_opnd(s, Opnd::Reg(b), w, next)) {
            (Some((va, l1)), Some((vb, _))) => match write_opnd(s, a, w, vb, next) {
                Some((s2, l2)) => match write_opnd(s2, Opnd::Reg(b), w, va, next) {
                    Some((s3, _)) => Some((s3, l1 + l2)),
                    None => None,
                },
                None => None,
            },
            _ => None,
        },
        _ => None,
    }
}

fn mov_src_x(fs: u64, s: &XState, o: Opnd, w: Width) -> (r: Option<u64>)
    requires s.wf(),
    ensures match mov_src(fs, s@, o, w) { Some((v, _)) => r == Some(v), None => r is None },
{
    match o {
        Opnd::MemFs(m) => if matches!(w, Width::W16) { None } else {
            let a = add_wrap(fs as u128 + Ops::ea_x(s, m, s.rip) as u128, 0);
            match Ops::read_mem_x(s, a, Ops::width_bytes_x(w)) {
                Some(v) => {
                    proof { lemma_le_bound(s@.mem, a, width_bytes(w)); lemma_wmod_pow2(w); }
                    Some(v as u64)
                },
                None => None,
            }
        },
        _ => Ops::read_opnd_x(s, o, w, s.rip),
    }
}

/// `exec_mov` run on a concrete state: what the differential test compares with the CPU.
pub fn exec_mov_x(fs: u64, i: &Instr, s: &mut XState) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match exec_mov(fs, *i, old(s)@) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    hide(ea);
    hide(write_opnd);
    hide(mov_src);
    let next = s.rip;
    match i {
        Instr::Mov { w, dst, src } => match mov_src_x(fs, s, *src, *w) {
            Some(v) => Ops::write_opnd_x(s, *dst, *w, v, next),
            None => false,
        },
        Instr::Movx { signed, w, src_w, dst, src } => match Ops::read_opnd_x(s, *src, *src_w, next) {
            Some(v) => {
                let x = if *signed {
                    let t = sx_x(*src_w, v);
                    add_wrap(0, t as i64)
                } else { v };
                Ops::write_opnd_x(s, Opnd::Reg(*dst), *w, x, next)
            },
            None => false,
        },
        Instr::Lea { w, dst, m } => {
            let a = Ops::ea_x(s, *m, next);
            Ops::write_opnd_x(s, Opnd::Reg(*dst), *w, a, next)
        },
        Instr::Xchg { w, a, b } => {
            let va = match Ops::read_opnd_x(s, *a, *w, next) { Some(v) => v, None => return false };
            let vb = match Ops::read_opnd_x(s, Opnd::Reg(*b), *w, next) { Some(v) => v, None => return false };
            Ops::write_opnd_x(s, *a, *w, vb, next) && Ops::write_opnd_x(s, Opnd::Reg(*b), *w, va, next)
        },
        _ => false,
    }
}

// ---- witnesses ----

/// Encodings read by hand from SDM Vol. 2: `mov rax, [rsp+0x10]`, `mov ah, al`, `mov rax, fs:[0]`, `movzx eax, cl`, `movsxd rax, ecx`,
/// `movabs`, `xchg r8, rax`; `lea eax, eax` (mod 11) and a store under FS are refused. `movsx` of 0x80 is 0x..ffffff80.
proof fn witness_mov() {
    assert(dec_mov(seq![0x48u8, 0x8bu8, 0x44u8, 0x24u8, 0x10u8], Pfx { rex: Some(0x48u8), ..no_pfx() }, 1) == Some((Instr::Mov { w: Width::W8,
        dst: Opnd::Reg(Gpr::Rax), src: Opnd::Mem(Mem { base: Some(Gpr::Rsp), index: None, scale: 1, disp: 0x10, rip: false }) }, 5nat))) by (compute);
    assert(dec_mov(seq![0x88u8, 0xc4u8], no_pfx(), 0) == Some((Instr::Mov { w: Width::W1, dst: Opnd::RegH(Gpr::Rax), src: Opnd::Reg(Gpr::Rax) },
        2nat))) by (compute);
    assert(dec_mov(seq![0x64u8, 0x48u8, 0x8bu8, 0x04u8, 0x25u8, 0u8, 0u8, 0u8, 0u8], Pfx { fs: true, rex: Some(0x48u8), ..no_pfx() }, 2)
        == Some((Instr::Mov { w: Width::W8, dst: Opnd::Reg(Gpr::Rax), src: Opnd::MemFs(Mem { base: None, index: None, scale: 1, disp: 0,
        rip: false }) }, 9nat))) by (compute);
    assert(dec_mov(seq![0x0fu8, 0xb6u8, 0xc1u8], no_pfx(), 0) == Some((Instr::Movx { signed: false, w: Width::W4, src_w: Width::W1,
        dst: Gpr::Rax, src: Opnd::Reg(Gpr::Rcx) }, 3nat))) by (compute);
    assert(dec_mov(seq![0x48u8, 0x63u8, 0xc1u8], Pfx { rex: Some(0x48u8), ..no_pfx() }, 1) == Some((Instr::Movx { signed: true, w: Width::W8,
        src_w: Width::W4, dst: Gpr::Rax, src: Opnd::Reg(Gpr::Rcx) }, 3nat))) by (compute);
    assert(dec_mov(seq![0x41u8, 0x90u8], Pfx { rex: Some(0x41u8), ..no_pfx() }, 1) == Some((Instr::Xchg { w: Width::W4, a: Opnd::Reg(Gpr::Rax),
        b: Gpr::R8 }, 2nat))) by (compute);
    assert(dec_mov(seq![0x8du8, 0xc0u8], no_pfx(), 0) is None) by (compute);
    assert(dec_mov(seq![0x64u8, 0x89u8, 0x00u8], Pfx { fs: true, ..no_pfx() }, 1) is None) by (compute);
    assert(wrap(sx(Width::W1, 0x80)) == 0xffff_ffff_ffff_ff80) by (compute_only);
}

} // verus!

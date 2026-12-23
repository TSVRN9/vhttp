//! The move decode group (docs/design/ct-asm.md §2.3, §5.2): 88/89/8A/8B, 8D (lea), B0-BF, C6/C7 /0, 0F B6/B7/BE/BF
//! (movzx, movsx), 86/87 and 90+r (xchg). Same shape as `decode_alu`: `dec_mov` reads one SDM row per arm and
//! `encodes_mov(i, bs)` says `bs` is exactly one such instruction. F2/F3/2E prefixes are refused; 66 and REX.W choose
//! the operand size. A bare `90` is the control group's `nop`: here it is `xchg r8, rax` only with REX.B.
use crate::decode::*;
use crate::decode_core::*;
use crate::decode_ops::*;
use crate::isa::*;
use vstd::prelude::*;

verus! {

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

/// The move instruction whose opcode byte is `bs[n]`, after prefixes `p`: the instruction and the index after it.
pub open spec fn dec_mov(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    if n >= bs.len() || p.rep || p.repne || p.cs {
        None
    } else {
        let o = bs[n as int];
        if 0x88 <= o && o <= 0x8b {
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

/// `bs` is one move instruction.
pub open spec fn encodes_mov(i: Instr, bs: Seq<u8>) -> bool {
    match prefixes(bs) {
        Some((p, n)) => dec_mov(bs, p, n) == Some((i, bs.len())),
        None => false,
    }
}

proof fn lemma_mov_row_sub(s: Seq<u8>, e: nat, p: Pfx, n: nat, w: Width, to_rm: bool)
    requires e <= s.len(),
    ensures
        mov_row(s, p, n, w, to_rm) matches Some((_, l)) ==> n < l && l <= s.len(),
        mov_row(s.subrange(0, e as int), p, n, w, to_rm) is Some ==> mov_row(s, p, n, w, to_rm) == mov_row(
            s.subrange(0, e as int), p, n, w, to_rm),
        mov_row(s, p, n, w, to_rm) matches Some((_, l)) && l <= e ==> mov_row(
            s.subrange(0, e as int), p, n, w, to_rm) == mov_row(s, p, n, w, to_rm),
{
    lemma_reads_sub(s, e);
}

proof fn lemma_xchg_row_sub(s: Seq<u8>, e: nat, p: Pfx, n: nat, w: Width)
    requires e <= s.len(),
    ensures
        xchg_row(s, p, n, w) matches Some((_, l)) ==> n < l && l <= s.len(),
        xchg_row(s.subrange(0, e as int), p, n, w) is Some ==> xchg_row(s, p, n, w) == xchg_row(
            s.subrange(0, e as int), p, n, w),
        xchg_row(s, p, n, w) matches Some((_, l)) && l <= e ==> xchg_row(s.subrange(0, e as int), p, n, w)
            == xchg_row(s, p, n, w),
{
    lemma_reads_sub(s, e);
}

proof fn lemma_lea_row_sub(s: Seq<u8>, e: nat, p: Pfx, n: nat)
    requires e <= s.len(),
    ensures
        lea_row(s, p, n) matches Some((_, l)) ==> n < l && l <= s.len(),
        lea_row(s.subrange(0, e as int), p, n) is Some ==> lea_row(s, p, n) == lea_row(s.subrange(0, e as int), p, n),
        lea_row(s, p, n) matches Some((_, l)) && l <= e ==> lea_row(s.subrange(0, e as int), p, n) == lea_row(
            s, p, n),
{
    lemma_reads_sub(s, e);
}

proof fn lemma_movb_row_sub(s: Seq<u8>, e: nat, p: Pfx, n: nat, o: u8)
    requires e <= s.len(),
    ensures
        movb_row(s, p, n, o) matches Some((_, l)) ==> n < l && l <= s.len(),
        movb_row(s.subrange(0, e as int), p, n, o) is Some ==> movb_row(s, p, n, o) == movb_row(
            s.subrange(0, e as int), p, n, o),
        movb_row(s, p, n, o) matches Some((_, l)) && l <= e ==> movb_row(s.subrange(0, e as int), p, n, o)
            == movb_row(s, p, n, o),
{
    lemma_reads_sub(s, e);
}

proof fn lemma_movi_row_sub(s: Seq<u8>, e: nat, p: Pfx, n: nat, o: u8)
    requires e <= s.len(),
    ensures
        movi_row(s, p, n, o) matches Some((_, l)) ==> n < l && l <= s.len(),
        movi_row(s.subrange(0, e as int), p, n, o) is Some ==> movi_row(s, p, n, o) == movi_row(
            s.subrange(0, e as int), p, n, o),
        movi_row(s, p, n, o) matches Some((_, l)) && l <= e ==> movi_row(s.subrange(0, e as int), p, n, o)
            == movi_row(s, p, n, o),
{
    lemma_reads_sub(s, e);
}

proof fn lemma_movimm_row_sub(s: Seq<u8>, e: nat, p: Pfx, n: nat, w: Width)
    requires e <= s.len(),
    ensures
        movimm_row(s, p, n, w) matches Some((_, l)) ==> n < l && l <= s.len(),
        movimm_row(s.subrange(0, e as int), p, n, w) is Some ==> movimm_row(s, p, n, w) == movimm_row(
            s.subrange(0, e as int), p, n, w),
        movimm_row(s, p, n, w) matches Some((_, l)) && l <= e ==> movimm_row(s.subrange(0, e as int), p, n, w)
            == movimm_row(s, p, n, w),
{
    lemma_reads_sub(s, e);
}

proof fn lemma_movx_row_sub(s: Seq<u8>, e: nat, p: Pfx, n: nat, o2: u8)
    requires e <= s.len(),
    ensures
        movx_row(s, p, n, o2) matches Some((_, l)) ==> n + 2 < l && l <= s.len(),
        movx_row(s.subrange(0, e as int), p, n, o2) is Some ==> movx_row(s, p, n, o2) == movx_row(
            s.subrange(0, e as int), p, n, o2),
        movx_row(s, p, n, o2) matches Some((_, l)) && l <= e ==> movx_row(s.subrange(0, e as int), p, n, o2)
            == movx_row(s, p, n, o2),
{
    lemma_reads_sub(s, e);
}

/// `dec_mov` reads only up to its own length, and that length is inside the buffer: the window `s[0..e]` and `s`
/// give the same answer whenever either succeeds inside the window.
pub proof fn lemma_dec_mov_sub(s: Seq<u8>, e: nat, p: Pfx, n: nat)
    requires e <= s.len(),
    ensures
        dec_mov(s, p, n) matches Some((_, l)) ==> n < l && l <= s.len(),
        n < e && dec_mov(s.subrange(0, e as int), p, n) is Some ==> dec_mov(s, p, n) == dec_mov(
            s.subrange(0, e as int), p, n),
        dec_mov(s, p, n) matches Some((_, l)) && l <= e ==> dec_mov(s.subrange(0, e as int), p, n) == dec_mov(
            s, p, n),
{
    let t = s.subrange(0, e as int);
    if n < s.len() && !p.rep && !p.repne && !p.cs {
        let o = s[n as int];
        if n < e {
            assert(t[n as int] == o);
        }
        if n + 1 < e {
            assert(t[(n + 1) as int] == s[(n + 1) as int]);
        }
        if 0x88 <= o && o <= 0x8b {
            lemma_mov_row_sub(s, e, p, n, wsel(p, o), o < 0x8a);
        } else if o == 0x86 || o == 0x87 {
            lemma_xchg_row_sub(s, e, p, n, wsel(p, o));
        } else if o == 0x8d {
            lemma_lea_row_sub(s, e, p, n);
        } else if 0xb0 <= o && o <= 0xb7 {
            lemma_movb_row_sub(s, e, p, n, o);
        } else if 0xb8 <= o && o <= 0xbf {
            lemma_movi_row_sub(s, e, p, n, o);
        } else if o == 0xc6 || o == 0xc7 {
            lemma_movimm_row_sub(s, e, p, n, wsel(p, o));
        } else if o == 0x0f && n + 1 < s.len() {
            lemma_movx_row_sub(s, e, p, n, s[(n + 1) as int]);
        }
    }
}

/// A successful `dec_mov` on `s`, cut to its own length, is an encoding (the exec decoder's last step).
pub proof fn lemma_win_mov(s: Seq<u8>, i: Instr, p: Pfx, n: nat, l: nat)
    requires prefixes(s) == Some((p, n)), dec_mov(s, p, n) == Some((i, l)),
    ensures encodes_mov(i, s.subrange(0, l as int)),
{
    lemma_dec_mov_sub(s, l, p, n);
    let w = s.subrange(0, l as int);
    assert(n < l && l <= s.len());
    lemma_prefixes_sub(s, l);
    assert(prefixes(w) == Some((p, n)));
    assert(dec_mov(w, p, n) == Some((i, l)));
    assert(w.len() == l);
}

pub proof fn lemma_unambiguous_mov(i1: Instr, i2: Instr, at: u64, b1: Seq<u8>, b2: Seq<u8>)
    requires
        at + b2.len() <= u64::MAX,
        encodes_mov(rebase(i1, (at + b1.len()) as u64), b1),
        encodes_mov(rebase(i2, (at + b2.len()) as u64), b2),
        b1.len() <= b2.len(),
        b1 == b2.subrange(0, b1.len() as int),
    ensures i1 == i2 && b1 == b2,
{
    lemma_prefixes_unique(b1, b2);
    let (p, n) = prefixes(b1).unwrap();
    lemma_prefixes_bound(b1);
    lemma_dec_mov_sub(b2, b1.len(), p, n);
    assert(b1.len() == b2.len());
    assert(b1 =~= b2);
    lemma_rebase_inj(i1, i2, (at + b1.len()) as u64);
}

// ---- exec ----

fn mov_row_x(s: &[u8], p: Pfx, n: usize, w: Width, to_rm: bool) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures
        match mov_row(s@, p, n as nat, w, to_rm) {
            Some((i, l)) => r == Some((i, l as usize)),
            None => r is None,
        },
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
    ensures
        match xchg_row(s@, p, n as nat, w) {
            Some((i, l)) => r == Some((i, l as usize)),
            None => r is None,
        },
{
    let len = s.len();
    match mrm_x(s, n + 1, p, w, true) {
        Some((reg, rm, end)) => Some((Instr::Xchg { w, a: rm, b: gpr_of_x(reg) }, end)),
        None => None,
    }
}

fn lea_row_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures
        match lea_row(s@, p, n as nat) {
            Some((i, l)) => r == Some((i, l as usize)),
            None => r is None,
        },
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
    ensures
        match movb_row(s@, p, n as nat, o) {
            Some((i, l)) => r == Some((i, l as usize)),
            None => r is None,
        },
{
    let len = s.len();
    let dst = Opnd::Reg(plus_reg_x(p, o));
    if !byte_reg_ok_x(p, dst) {
        None
    } else {
        match imm_b(s, n + 1, Width::W1) {
            Some((v, l)) => Some((Instr::Mov { w: Width::W1, dst, src: Opnd::Imm(v) }, n + 1 + l)),
            None => None,
        }
    }
}

fn movi_row_x(s: &[u8], p: Pfx, n: usize, o: u8) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures
        match movi_row(s@, p, n as nat, o) {
            Some((i, l)) => r == Some((i, l as usize)),
            None => r is None,
        },
{
    let len = s.len();
    let w = opsz_x(p);
    match imm_b(s, n + 1, if matches!(w, Width::W8) { Width::W8 } else { iz_w_x(w) }) {
        Some((v, l)) => Some((Instr::Mov { w, dst: Opnd::Reg(plus_reg_x(p, o)), src: Opnd::Imm(v) }, n + 1 + l)),
        None => None,
    }
}

fn movimm_row_x(s: &[u8], p: Pfx, n: usize, w: Width) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures
        match movimm_row(s@, p, n as nat, w) {
            Some((i, l)) => r == Some((i, l as usize)),
            None => r is None,
        },
{
    let len = s.len();
    match mrm_x(s, n + 1, p, w, false) {
        Some((reg, rm, end)) => if reg % 8 != 0 {
            None
        } else {
            match imm_b(s, end, iz_w_x(w)) {
                Some((v, l)) => Some((Instr::Mov { w, dst: rm, src: Opnd::Imm(v) }, end + l)),
                None => None,
            }
        },
        None => None,
    }
}

fn movx_row_x(s: &[u8], p: Pfx, n: usize, o2: u8) -> (r: Option<(Instr, usize)>)
    requires n + 1 < s@.len(),
    ensures
        match movx_row(s@, p, n as nat, o2) {
            Some((i, l)) => r == Some((i, l as usize)),
            None => r is None,
        },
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

/// The move instruction at `s[n]` (opcode offset, prefixes `p`), as `dec_mov` reads it.
pub fn decode_mov(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    ensures
        match dec_mov(s@, p, n as nat) {
            Some((i, l)) => r == Some((i, l as usize)),
            None => r is None,
        },
{
    if n >= s.len() || p.rep || p.repne || p.cs {
        return None;
    }
    let o = s[n];
    let w = wsel_x(p, o);
    if 0x88 <= o && o <= 0x8b {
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

// ---- witnesses ----

/// The group's witness, on SDM byte strings: `48 89 d8` mov rax, rbx; `48 8b 44 24 10` mov rax, [rsp+0x10] (SIB, no
/// index); `4d 8d 04 24` ... is not used; `48 8d 05 f9 ff ff ff` lea rax, [rip-7]; `b8 01 00 00 00` mov eax, 1;
/// `48 b8` movabs; `c7 45 fc 00 00 00 00` mov dword [rbp-4], 0; `0f b6 c1` movzx eax, cl; `48 0f bf c1` movsx rax,
/// cx; `87 d8` xchg; `41 90` xchg r8, rax. Refused: `88 e0` (AH, CTASM-A0-R4), a bare `90`, `66 0f b7 c1`
/// (movzx r16, r/m16), `8d c0` (lea of a register).
proof fn witness_dec_mov() {
    witness_dec_mov_more();
    assert(encodes_mov(Instr::Mov { w: Width::W8, dst: Opnd::Reg(Gpr::Rax), src: Opnd::Reg(Gpr::Rbx) },
        seq![0x48u8, 0x89u8, 0xd8u8])) by (compute);
    let i = Instr::Mov { w: Width::W8, dst: Opnd::Reg(Gpr::Rax), src: Opnd::Reg(Gpr::Rbx) };
    let b = seq![0x48u8, 0x89u8, 0xd8u8];
    assert(b =~= b.subrange(0, b.len() as int));
    assert(rebase(i, (0 + b.len()) as u64) == i);
    lemma_unambiguous_mov(i, i, 0, b, b);
    assert(encodes_mov(Instr::Mov { w: Width::W8, dst: Opnd::Reg(Gpr::Rax),
        src: Opnd::Mem(Mem { base: Some(Gpr::Rsp), index: None, scale: 1, disp: 0x10i64, rip: false }) },
        seq![0x48u8, 0x8bu8, 0x44u8, 0x24u8, 0x10u8])) by (compute);
    assert(encodes_mov(Instr::Lea { w: Width::W8, dst: Gpr::Rax,
        m: Mem { base: None, index: None, scale: 1, disp: -7i64, rip: true } },
        seq![0x48u8, 0x8du8, 0x05u8, 0xf9u8, 0xffu8, 0xffu8, 0xffu8])) by (compute);
    assert(encodes_mov(Instr::Mov { w: Width::W4, dst: Opnd::Reg(Gpr::Rax), src: Opnd::Imm(1i64) },
        seq![0xb8u8, 0x01u8, 0u8, 0u8, 0u8])) by (compute);
}

proof fn witness_dec_mov_more() {
    assert(encodes_mov(Instr::Mov { w: Width::W8, dst: Opnd::Reg(Gpr::Rax), src: Opnd::Imm(0x0807060504030201i64) },
        seq![0x48u8, 0xb8u8, 1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 8u8])) by (compute);
    assert(encodes_mov(Instr::Mov { w: Width::W4,
        dst: Opnd::Mem(Mem { base: Some(Gpr::Rbp), index: None, scale: 1, disp: -4i64, rip: false }), src: Opnd::Imm(0i64) },
        seq![0xc7u8, 0x45u8, 0xfcu8, 0u8, 0u8, 0u8, 0u8])) by (compute);
    assert(encodes_mov(Instr::Movx { signed: false, w: Width::W4, src_w: Width::W1, dst: Gpr::Rax,
        src: Opnd::Reg(Gpr::Rcx) }, seq![0x0fu8, 0xb6u8, 0xc1u8])) by (compute);
    assert(encodes_mov(Instr::Movx { signed: true, w: Width::W8, src_w: Width::W2, dst: Gpr::Rax,
        src: Opnd::Reg(Gpr::Rcx) }, seq![0x48u8, 0x0fu8, 0xbfu8, 0xc1u8])) by (compute);
    assert(encodes_mov(Instr::Xchg { w: Width::W4, a: Opnd::Reg(Gpr::Rax), b: Gpr::R8 },
        seq![0x41u8, 0x90u8])) by (compute);
    // 88 e0 is `mov %ah, %al`: register 4 without REX is ah, never spl; with REX (40 88 e0) it is spl
    assert(!encodes_mov(Instr::Mov { w: Width::W1, dst: Opnd::Reg(Gpr::Rax), src: Opnd::Reg(Gpr::Rsp) },
        seq![0x88u8, 0xe0u8])) by (compute);
    assert(encodes_mov(Instr::Mov { w: Width::W1, dst: Opnd::Reg(Gpr::Rax), src: Opnd::RegH(Gpr::Rax) },
        seq![0x88u8, 0xe0u8])) by (compute);
    assert(encodes_mov(Instr::Mov { w: Width::W1, dst: Opnd::Reg(Gpr::Rax), src: Opnd::Reg(Gpr::Rsp) },
        seq![0x40u8, 0x88u8, 0xe0u8])) by (compute);
    // 88 7c 24 05 is `mov %bh, 0x5(%rsp)` (hkdf_label_w); 0f b6 cd is `movzbl %ch, %ecx`
    assert(encodes_mov(Instr::Mov { w: Width::W1, dst: Opnd::Mem(Mem { base: Some(Gpr::Rsp), index: None, scale: 1,
        disp: 5, rip: false }), src: Opnd::RegH(Gpr::Rbx) }, seq![0x88u8, 0x7cu8, 0x24u8, 0x05u8])) by (compute);
    assert(encodes_mov(Instr::Movx { signed: false, w: Width::W4, src_w: Width::W1, dst: Gpr::Rcx,
        src: Opnd::RegH(Gpr::Rcx) }, seq![0x0fu8, 0xb6u8, 0xcdu8])) by (compute);
    assert(!encodes_mov(Instr::Xchg { w: Width::W4, a: Opnd::Reg(Gpr::Rax), b: Gpr::Rax }, seq![0x90u8]))
        by (compute);
    assert(!encodes_mov(Instr::Movx { signed: false, w: Width::W2, src_w: Width::W2, dst: Gpr::Rax,
        src: Opnd::Reg(Gpr::Rcx) }, seq![0x66u8, 0x0fu8, 0xb7u8, 0xc1u8])) by (compute);
}

} // verus!

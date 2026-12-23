//! The ALU decode group (docs/design/ct-asm.md §2.3, §5.2): 00-3D (op r/m,r / r,r/m / al|eax,imm), 80/81/83 /0-/7,
//! 84/85 and A8/A9 (test). `dec_alu` reads the bytes one SDM row per arm, in `rebase`d form, and
//! `encodes_alu(i, bs)` says `bs` is exactly one such instruction. The F2/F3/2E prefixes are refused (no row of
//! these forms uses them; CTASM-A0-R1's fail-closed stance); 66 and REX.W choose the operand size.
use crate::decode::*;
use crate::decode_core::*;
use crate::decode_ops::*;
use crate::isa::*;
use vstd::prelude::*;

verus! {

/// The `op` of the 00-3D rows and the /digit of the 80-83 group (SDM Vol. 2 ADD, OR, ADC, SBB, AND, SUB, XOR, CMP).
pub open spec fn alu_of(k: u8) -> Alu {
    match k {
        0 => Alu::Add, 1 => Alu::Or, 2 => Alu::Adc, 3 => Alu::Sbb, 4 => Alu::And, 5 => Alu::Sub, 6 => Alu::Xor,
        _ => Alu::Cmp,
    }
}

/// `op r/m, r` (`to_rm`, SDM opcode column "/r" of 00, 01, 08, .. 84, 85) or `op r, r/m` (02, 03, ..).
pub open spec fn rm_row(bs: Seq<u8>, p: Pfx, n: nat, op: Alu, w: Width, to_rm: bool) -> Option<(Instr, nat)> {
    match mrm(bs, n + 1, p, w, true) {
        Some((reg, rm, end)) => {
            let r = Opnd::Reg(gpr_of(reg));
            Some((if to_rm { Instr::Alu { op, w, dst: rm, src: r } } else { Instr::Alu { op, w, dst: r, src: rm } }, end))
        },
        None => None,
    }
}

/// `op al, imm8` (04, 0C, .., A8) and `op rax|eax|ax, imm` (05, 0D, .., A9): the accumulator form.
pub open spec fn acc_row(bs: Seq<u8>, n: nat, op: Alu, w: Width) -> Option<(Instr, nat)> {
    match imm(bs, n + 1, iz_w(w)) {
        Some((v, l)) => Some((Instr::Alu { op, w, dst: Opnd::Reg(Gpr::Rax), src: Opnd::Imm(v) }, n + 1 + l)),
        None => None,
    }
}

/// `op r/m, imm` (80 /d ib, 81 /d iz, 83 /d ib sign-extended): the immediate follows the ModRM operand.
pub open spec fn grp1_row(bs: Seq<u8>, p: Pfx, n: nat, w: Width, iw: Width) -> Option<(Instr, nat)> {
    match mrm(bs, n + 1, p, w, false) {
        Some((reg, rm, end)) => match imm(bs, end, iw) {
            Some((v, l)) => Some((Instr::Alu { op: alu_of(reg % 8), w, dst: rm, src: Opnd::Imm(v) }, end + l)),
            None => None,
        },
        None => None,
    }
}

/// The ALU instruction whose opcode byte is `bs[n]`, after prefixes `p`: the instruction and the index after it.
pub open spec fn dec_alu(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    if n >= bs.len() || p.rep || p.repne || p.cs {
        None
    } else {
        let o = bs[n as int];
        if o < 0x40 && o & 7 < 4 {
            rm_row(bs, p, n, alu_of(o >> 3), wsel(p, o), o & 7 < 2)
        } else if o < 0x40 && o & 7 < 6 {
            acc_row(bs, n, alu_of(o >> 3), wsel(p, o))
        } else if o == 0x80 || o == 0x81 || o == 0x83 {
            grp1_row(bs, p, n, wsel(p, o), if o == 0x83 { Width::W1 } else { iz_w(wsel(p, o)) })
        } else if o == 0x84 || o == 0x85 {
            rm_row(bs, p, n, Alu::Test, wsel(p, o), true)
        } else if o == 0xa8 || o == 0xa9 {
            acc_row(bs, n, Alu::Test, wsel(p, o))
        } else {
            None
        }
    }
}

/// `bs` is one ALU instruction (its relative targets are none).
pub open spec fn encodes_alu(i: Instr, bs: Seq<u8>) -> bool {
    match prefixes(bs) {
        Some((p, n)) => dec_alu(bs, p, n) == Some((i, bs.len())),
        None => false,
    }
}

proof fn lemma_rm_row_sub(s: Seq<u8>, e: nat, p: Pfx, n: nat, op: Alu, w: Width, to_rm: bool)
    requires e <= s.len(),
    ensures
        rm_row(s, p, n, op, w, to_rm) matches Some((_, l)) ==> n < l && l <= s.len(),
        rm_row(s.subrange(0, e as int), p, n, op, w, to_rm) is Some ==> rm_row(s, p, n, op, w, to_rm) == rm_row(
            s.subrange(0, e as int), p, n, op, w, to_rm),
        rm_row(s, p, n, op, w, to_rm) matches Some((_, l)) && l <= e ==> rm_row(
            s.subrange(0, e as int), p, n, op, w, to_rm) == rm_row(s, p, n, op, w, to_rm),
{
    lemma_reads_sub(s, e);
}

proof fn lemma_acc_row_sub(s: Seq<u8>, e: nat, n: nat, op: Alu, w: Width)
    requires e <= s.len(),
    ensures
        acc_row(s, n, op, w) matches Some((_, l)) ==> n < l && l <= s.len(),
        acc_row(s.subrange(0, e as int), n, op, w) is Some ==> acc_row(s, n, op, w) == acc_row(
            s.subrange(0, e as int), n, op, w),
        acc_row(s, n, op, w) matches Some((_, l)) && l <= e ==> acc_row(s.subrange(0, e as int), n, op, w)
            == acc_row(s, n, op, w),
{
    lemma_reads_sub(s, e);
}

proof fn lemma_grp1_row_sub(s: Seq<u8>, e: nat, p: Pfx, n: nat, w: Width, iw: Width)
    requires e <= s.len(),
    ensures
        grp1_row(s, p, n, w, iw) matches Some((_, l)) ==> n < l && l <= s.len(),
        grp1_row(s.subrange(0, e as int), p, n, w, iw) is Some ==> grp1_row(s, p, n, w, iw) == grp1_row(
            s.subrange(0, e as int), p, n, w, iw),
        grp1_row(s, p, n, w, iw) matches Some((_, l)) && l <= e ==> grp1_row(s.subrange(0, e as int), p, n, w, iw)
            == grp1_row(s, p, n, w, iw),
{
    lemma_reads_sub(s, e);
}

/// `dec_alu` reads only up to its own length, and that length is inside the buffer: the window `s[0..e]` and `s`
/// give the same answer whenever either succeeds inside the window.
pub proof fn lemma_dec_alu_sub(s: Seq<u8>, e: nat, p: Pfx, n: nat)
    requires e <= s.len(),
    ensures
        dec_alu(s, p, n) matches Some((_, l)) ==> n < l && l <= s.len(),
        n < e && dec_alu(s.subrange(0, e as int), p, n) is Some ==> dec_alu(s, p, n) == dec_alu(
            s.subrange(0, e as int), p, n),
        dec_alu(s, p, n) matches Some((_, l)) && l <= e ==> dec_alu(s.subrange(0, e as int), p, n) == dec_alu(
            s, p, n),
{
    let t = s.subrange(0, e as int);
    if n < s.len() && n < e && !p.rep && !p.repne && !p.cs {
        let o = s[n as int];
        assert(t[n as int] == o);
        lemma_alu_dispatch(s, e, p, n, o);
    } else if n < s.len() && !p.rep && !p.repne && !p.cs {
        // n >= e: the window has no opcode byte; a successful `dec_alu` on `s` still ends past `n`
        let o = s[n as int];
        lemma_alu_dispatch(s, e, p, n, o);
    }
}

proof fn lemma_alu_dispatch(s: Seq<u8>, e: nat, p: Pfx, n: nat, o: u8)
    requires e <= s.len(), n < s.len(), s[n as int] == o, !p.rep, !p.repne, !p.cs,
    ensures
        dec_alu(s, p, n) matches Some((_, l)) ==> n < l && l <= s.len(),
        n < e && dec_alu(s.subrange(0, e as int), p, n) is Some ==> dec_alu(s, p, n) == dec_alu(
            s.subrange(0, e as int), p, n),
        dec_alu(s, p, n) matches Some((_, l)) && l <= e ==> dec_alu(s.subrange(0, e as int), p, n) == dec_alu(
            s, p, n),
{
    let t = s.subrange(0, e as int);
    if n < e {
        assert(t[n as int] == o);
    }
    if o < 0x40 && o & 7 < 4 {
        lemma_rm_row_sub(s, e, p, n, alu_of(o >> 3), wsel(p, o), o & 7 < 2);
    } else if o < 0x40 && o & 7 < 6 {
        lemma_acc_row_sub(s, e, n, alu_of(o >> 3), wsel(p, o));
    } else if o == 0x80 || o == 0x81 || o == 0x83 {
        lemma_grp1_row_sub(s, e, p, n, wsel(p, o), if o == 0x83 { Width::W1 } else { iz_w(wsel(p, o)) });
    } else if o == 0x84 || o == 0x85 {
        lemma_rm_row_sub(s, e, p, n, Alu::Test, wsel(p, o), true);
    } else if o == 0xa8 || o == 0xa9 {
        lemma_acc_row_sub(s, e, n, Alu::Test, wsel(p, o));
    }
}

/// A successful `dec_alu` on `s`, cut to its own length, is an encoding (the exec decoder's last step).
pub proof fn lemma_win_alu(s: Seq<u8>, i: Instr, p: Pfx, n: nat, l: nat)
    requires prefixes(s) == Some((p, n)), dec_alu(s, p, n) == Some((i, l)),
    ensures encodes_alu(i, s.subrange(0, l as int)),
{
    lemma_dec_alu_sub(s, l, p, n);
    let w = s.subrange(0, l as int);
    assert(n < l && l <= s.len());
    lemma_prefixes_sub(s, l);
    assert(prefixes(w) == Some((p, n)));
    assert(dec_alu(w, p, n) == Some((i, l)));
    assert(w.len() == l);
}

pub proof fn lemma_unambiguous_alu(i1: Instr, i2: Instr, at: u64, b1: Seq<u8>, b2: Seq<u8>)
    requires
        at + b2.len() <= u64::MAX,
        encodes_alu(rebase(i1, (at + b1.len()) as u64), b1),
        encodes_alu(rebase(i2, (at + b2.len()) as u64), b2),
        b1.len() <= b2.len(),
        b1 == b2.subrange(0, b1.len() as int),
    ensures i1 == i2 && b1 == b2,
{
    lemma_prefixes_unique(b1, b2);
    let (p, n) = prefixes(b1).unwrap();
    lemma_prefixes_bound(b1);
    lemma_dec_alu_sub(b2, b1.len(), p, n);
    assert(b1.len() == b2.len());
    assert(b1 =~= b2);
    lemma_rebase_inj(i1, i2, (at + b1.len()) as u64);
}

// ---- exec ----

fn rm_row_x(s: &[u8], p: Pfx, n: usize, op: Alu, w: Width, to_rm: bool) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures
        match rm_row(s@, p, n as nat, op, w, to_rm) {
            Some((i, l)) => r == Some((i, l as usize)),
            None => r is None,
        },
{
    let len = s.len();
    match mrm_x(s, n + 1, p, w, true) {
        Some((reg, rm, end)) => {
            let r = Opnd::Reg(gpr_of_x(reg));
            Some((if to_rm { Instr::Alu { op, w, dst: rm, src: r } } else { Instr::Alu { op, w, dst: r, src: rm } }, end))
        },
        None => None,
    }
}

fn acc_row_x(s: &[u8], n: usize, op: Alu, w: Width) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures
        match acc_row(s@, n as nat, op, w) {
            Some((i, l)) => r == Some((i, l as usize)),
            None => r is None,
        },
{
    let len = s.len();
    match imm_b(s, n + 1, iz_w_x(w)) {
        Some((v, l)) => Some((Instr::Alu { op, w, dst: Opnd::Reg(Gpr::Rax), src: Opnd::Imm(v) }, n + 1 + l)),
        None => None,
    }
}

fn grp1_row_x(s: &[u8], p: Pfx, n: usize, w: Width, iw: Width) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures
        match grp1_row(s@, p, n as nat, w, iw) {
            Some((i, l)) => r == Some((i, l as usize)),
            None => r is None,
        },
{
    let len = s.len();
    match mrm_x(s, n + 1, p, w, false) {
        Some((reg, rm, end)) => match imm_b(s, end, iw) {
            Some((v, l)) => Some((Instr::Alu { op: alu_of_x(reg % 8), w, dst: rm, src: Opnd::Imm(v) }, end + l)),
            None => None,
        },
        None => None,
    }
}

fn alu_of_x(k: u8) -> (a: Alu)
    ensures a == alu_of(k),
{
    match k {
        0 => Alu::Add, 1 => Alu::Or, 2 => Alu::Adc, 3 => Alu::Sbb, 4 => Alu::And, 5 => Alu::Sub, 6 => Alu::Xor,
        _ => Alu::Cmp,
    }
}

/// The ALU instruction at `s[n]` (opcode offset, prefixes `p`), as `dec_alu` reads it.
pub fn decode_alu(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    ensures
        match dec_alu(s@, p, n as nat) {
            Some((i, l)) => r == Some((i, l as usize)),
            None => r is None,
        },
{
    if n >= s.len() || p.rep || p.repne || p.cs {
        return None;
    }
    let o = s[n];
    let w = wsel_x(p, o);
    let len = s.len();
    if o < 0x40 && o & 7 < 4 {
        rm_row_x(s, p, n, alu_of_x(o >> 3), w, o & 7 < 2)
    } else if o < 0x40 && o & 7 < 6 {
        acc_row_x(s, n, alu_of_x(o >> 3), w)
    } else if o == 0x80 || o == 0x81 || o == 0x83 {
        grp1_row_x(s, p, n, w, if o == 0x83 { Width::W1 } else { iz_w_x(w) })
    } else if o == 0x84 || o == 0x85 {
        rm_row_x(s, p, n, Alu::Test, w, true)
    } else if o == 0xa8 || o == 0xa9 {
        acc_row_x(s, n, Alu::Test, w)
    } else {
        None
    }
}

// ---- witnesses ----

spec fn rexw() -> Pfx { Pfx { opsize: false, rep: false, repne: false, cs: false, rex: Some(0x48u8) } }

/// The group's witness (one fn, one uncalled key), on SDM byte strings: `48 01 d8` add rax, rbx; `48 81 ec 08 01 00
/// 00` sub rsp, 0x108 (the census's frame setup); `83 e0 f0` and eax, -16; `a8 01` test al, 1; `3d` with 66 is
/// `cmp ax, imm16`; `00 e0` (add al, ah) and F3-prefixed rows are refused; `85 c0` test eax, eax is the Test row.
proof fn witness_dec_alu() {
    witness_dec_alu_more();
    witness_dec_alu_refused();
    assert(encodes_alu(Instr::Alu { op: Alu::Add, w: Width::W8, dst: Opnd::Reg(Gpr::Rax), src: Opnd::Reg(Gpr::Rbx) },
        seq![0x48u8, 0x01u8, 0xd8u8])) by (compute);
    assert(encodes_alu(Instr::Alu { op: Alu::Sub, w: Width::W8, dst: Opnd::Reg(Gpr::Rsp), src: Opnd::Imm(0x108i64) },
        seq![0x48u8, 0x81u8, 0xecu8, 0x08u8, 0x01u8, 0u8, 0u8])) by (compute);
    assert(encodes_alu(Instr::Alu { op: Alu::And, w: Width::W4, dst: Opnd::Reg(Gpr::Rax), src: Opnd::Imm(-16i64) },
        seq![0x83u8, 0xe0u8, 0xf0u8])) by (compute);
    assert(encodes_alu(Instr::Alu { op: Alu::Test, w: Width::W1, dst: Opnd::Reg(Gpr::Rax), src: Opnd::Imm(1i64) },
        seq![0xa8u8, 0x01u8])) by (compute);
}

proof fn witness_dec_alu_more() {
    assert(encodes_alu(Instr::Alu { op: Alu::Cmp, w: Width::W2, dst: Opnd::Reg(Gpr::Rax), src: Opnd::Imm(-2i64) },
        seq![0x66u8, 0x3du8, 0xfeu8, 0xffu8])) by (compute);
    assert(encodes_alu(Instr::Alu { op: Alu::Test, w: Width::W4, dst: Opnd::Reg(Gpr::Rax), src: Opnd::Reg(Gpr::Rax) },
        seq![0x85u8, 0xc0u8])) by (compute);
}

proof fn witness_dec_alu_refused() {
    assert(!encodes_alu(Instr::Alu { op: Alu::Add, w: Width::W1, dst: Opnd::Reg(Gpr::Rax), src: Opnd::Reg(Gpr::Rsp) },
        seq![0x00u8, 0xe0u8])) by (compute);
    assert(!encodes_alu(Instr::Alu { op: Alu::Add, w: Width::W4, dst: Opnd::Reg(Gpr::Rax), src: Opnd::Reg(Gpr::Rbx) },
        seq![0xf3u8, 0x01u8, 0xd8u8])) by (compute);
    let i = Instr::Alu { op: Alu::Add, w: Width::W8, dst: Opnd::Reg(Gpr::Rax), src: Opnd::Reg(Gpr::Rbx) };
    let b = seq![0x48u8, 0x01u8, 0xd8u8];
    assert(encodes_alu(Instr::Alu { op: Alu::Add, w: Width::W8, dst: Opnd::Reg(Gpr::Rax), src: Opnd::Reg(Gpr::Rbx) },
        seq![0x48u8, 0x01u8, 0xd8u8])) by (compute);
    assert(b =~= b.subrange(0, b.len() as int));
    assert(rebase(i, (0 + b.len()) as u64) == i);
    lemma_unambiguous_alu(i, i, 0, b, b);
}

} // verus!

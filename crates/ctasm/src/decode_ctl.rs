//! The control decode group (docs/design/ct-asm.md §2.3, §5.2): 50-5F (push, pop), 68 (push imm32), FF /2 /4 /6, 8F /0, E8, E9, EB,
//! 70-7F, 0F 80-8F, C3, 0F 0B, 90, 0F 1F /0. `dec_ctl` reads one SDM row per arm (direct targets as the relative
//! displacement, in `rebase`d form) and `encodes_ctl(i, bs)` says `bs` is exactly one such instruction. F2/F3
//! (`bnd`, `repz ret`) are refused; the branches take no prefix at all, and the push/pop/indirect forms take REX
//! without W (REX.W is redundant on a default-64-bit operand; refused rather than assumed ignored). Only the
//! padding `nop`s take 66 and 2E (a multi-byte `nopw`).
use crate::decode::*;
use crate::decode_core::*;
use crate::decode_ops::*;
use crate::isa::*;
use vstd::prelude::*;

verus! {

/// No prefix of any kind.
pub open spec fn bare(p: Pfx) -> bool { !p.opsize && !p.cs && p.rex is None }

/// A default-64-bit operand form: REX for the registers, but no 66, 2E or W.
pub open spec fn ctl_rex_ok(p: Pfx) -> bool { !p.opsize && !p.cs && rex_bit(p, 3) == 0 }

/// A relative transfer (E8 `call`, E9 `jmp`: `f` 0, 1, 2 for `jcc` with condition `c`): the displacement is read at
/// `at` and kept as the two's complement `u64` `rebase` produces. `f` 3 is 68 `push imm32` (SDM PUSH: the immediate
/// sign-extended to 64 bits), read the same way.
pub open spec fn rel_row(bs: Seq<u8>, p: Pfx, at: nat, w: Width, f: u8, c: Cond) -> Option<(Instr, nat)> {
    if !bare(p) {
        None
    } else {
        match imm(bs, at, w) {
            Some((v, l)) => {
                let t = u64_of(v);
                Some((if f == 0 { Instr::Call { t: Target::Direct(t) } } else if f == 1 {
                    Instr::Jmp { t: Target::Direct(t) }
                } else if f == 2 {
                    Instr::Jcc { c, t }
                } else {
                    Instr::Push { src: Opnd::Imm(v) }
                }, at + l))
            },
            None => None,
        }
    }
}

/// FF /2 (`call r/m64`), /4 (`jmp r/m64`), /6 (`push r/m64`).
pub open spec fn ind_row(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    if !ctl_rex_ok(p) {
        None
    } else {
        match mrm(bs, n + 1, p, Width::W8, false) {
            Some((reg, rm, end)) => if reg % 8 == 2 {
                Some((Instr::Call { t: Target::Ind(rm) }, end))
            } else if reg % 8 == 4 {
                Some((Instr::Jmp { t: Target::Ind(rm) }, end))
            } else if reg % 8 == 6 {
                Some((Instr::Push { src: rm }, end))
            } else {
                None
            },
            None => None,
        }
    }
}

/// 8F /0 (`pop r/m64`).
pub open spec fn pop_row(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    if !ctl_rex_ok(p) {
        None
    } else {
        match mrm(bs, n + 1, p, Width::W8, false) {
            Some((reg, rm, end)) => if reg % 8 == 0 { Some((Instr::Pop { dst: rm }, end)) } else { None },
            None => None,
        }
    }
}

/// 0F 1F /0 (`nop r/m`): the operand is parsed for its length only.
pub open spec fn nop1f_row(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    match mrm(bs, n + 2, p, Width::W4, false) {
        Some((reg, _, end)) => if reg % 8 == 0 { Some((Instr::Nop, end)) } else { None },
        None => None,
    }
}

/// The control instruction whose opcode byte is `bs[n]`, after prefixes `p`: the instruction and the index after it.
pub open spec fn dec_ctl(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    if n >= bs.len() || p.rep || p.repne {
        None
    } else {
        let o = bs[n as int];
        if 0x50 <= o && o <= 0x5f {
            if ctl_rex_ok(p) {
                let r = Opnd::Reg(plus_reg(p, o));
                Some((if o < 0x58 { Instr::Push { src: r } } else { Instr::Pop { dst: r } }, n + 1))
            } else {
                None
            }
        } else if o == 0xe8 {
            rel_row(bs, p, n + 1, Width::W4, 0, Cond::O)
        } else if o == 0xe9 {
            rel_row(bs, p, n + 1, Width::W4, 1, Cond::O)
        } else if o == 0xeb {
            rel_row(bs, p, n + 1, Width::W1, 1, Cond::O)
        } else if 0x70 <= o && o <= 0x7f {
            rel_row(bs, p, n + 1, Width::W1, 2, cond_of(o & 15))
        } else if o == 0x68 {
            rel_row(bs, p, n + 1, Width::W4, 3, Cond::O)
        } else if o == 0xc3 {
            if bare(p) { Some((Instr::Ret, n + 1)) } else { None }
        } else if o == 0x90 {
            if rex_bit(p, 0) == 0 { Some((Instr::Nop, n + 1)) } else { None }
        } else if o == 0xff {
            ind_row(bs, p, n)
        } else if o == 0x8f {
            pop_row(bs, p, n)
        } else if o == 0x0f && n + 1 < bs.len() {
            let o2 = bs[(n + 1) as int];
            if 0x80 <= o2 && o2 <= 0x8f {
                rel_row(bs, p, n + 2, Width::W4, 2, cond_of(o2 & 15))
            } else if o2 == 0x0b {
                if bare(p) { Some((Instr::Ud2, n + 2)) } else { None }
            } else if o2 == 0x1f {
                nop1f_row(bs, p, n)
            } else {
                None
            }
        } else {
            None
        }
    }
}

/// `bs` is one control instruction (direct targets relative to its end).
pub open spec fn encodes_ctl(i: Instr, bs: Seq<u8>) -> bool {
    match prefixes(bs) {
        Some((p, n)) => dec_ctl(bs, p, n) == Some((i, bs.len())),
        None => false,
    }
}

proof fn lemma_rel_row_sub(s: Seq<u8>, e: nat, p: Pfx, at: nat, w: Width, f: u8, c: Cond)
    requires e <= s.len(),
    ensures
        rel_row(s, p, at, w, f, c) matches Some((_, l)) ==> at < l && l <= s.len(),
        rel_row(s.subrange(0, e as int), p, at, w, f, c) is Some ==> rel_row(s, p, at, w, f, c) == rel_row(
            s.subrange(0, e as int), p, at, w, f, c),
        rel_row(s, p, at, w, f, c) matches Some((_, l)) && l <= e ==> rel_row(
            s.subrange(0, e as int), p, at, w, f, c) == rel_row(s, p, at, w, f, c),
{
    lemma_reads_sub(s, e);
}

proof fn lemma_ind_row_sub(s: Seq<u8>, e: nat, p: Pfx, n: nat)
    requires e <= s.len(),
    ensures
        ind_row(s, p, n) matches Some((_, l)) ==> n + 1 < l && l <= s.len(),
        ind_row(s.subrange(0, e as int), p, n) is Some ==> ind_row(s, p, n) == ind_row(s.subrange(0, e as int), p, n),
        ind_row(s, p, n) matches Some((_, l)) && l <= e ==> ind_row(s.subrange(0, e as int), p, n) == ind_row(
            s, p, n),
{
    lemma_reads_sub(s, e);
}

proof fn lemma_pop_row_sub(s: Seq<u8>, e: nat, p: Pfx, n: nat)
    requires e <= s.len(),
    ensures
        pop_row(s, p, n) matches Some((_, l)) ==> n + 1 < l && l <= s.len(),
        pop_row(s.subrange(0, e as int), p, n) is Some ==> pop_row(s, p, n) == pop_row(s.subrange(0, e as int), p, n),
        pop_row(s, p, n) matches Some((_, l)) && l <= e ==> pop_row(s.subrange(0, e as int), p, n) == pop_row(
            s, p, n),
{
    lemma_reads_sub(s, e);
}

proof fn lemma_nop1f_row_sub(s: Seq<u8>, e: nat, p: Pfx, n: nat)
    requires e <= s.len(),
    ensures
        nop1f_row(s, p, n) matches Some((_, l)) ==> n + 2 < l && l <= s.len(),
        nop1f_row(s.subrange(0, e as int), p, n) is Some ==> nop1f_row(s, p, n) == nop1f_row(
            s.subrange(0, e as int), p, n),
        nop1f_row(s, p, n) matches Some((_, l)) && l <= e ==> nop1f_row(s.subrange(0, e as int), p, n) == nop1f_row(
            s, p, n),
{
    lemma_reads_sub(s, e);
}

/// `dec_ctl` reads only up to its own length, and that length is inside the buffer: the window `s[0..e]` and `s`
/// give the same answer whenever either succeeds inside the window.
pub proof fn lemma_dec_ctl_sub(s: Seq<u8>, e: nat, p: Pfx, n: nat)
    requires e <= s.len(),
    ensures
        dec_ctl(s, p, n) matches Some((_, l)) ==> n < l && l <= s.len(),
        n < e && dec_ctl(s.subrange(0, e as int), p, n) is Some ==> dec_ctl(s, p, n) == dec_ctl(
            s.subrange(0, e as int), p, n),
        dec_ctl(s, p, n) matches Some((_, l)) && l <= e ==> dec_ctl(s.subrange(0, e as int), p, n) == dec_ctl(
            s, p, n),
{
    let t = s.subrange(0, e as int);
    if n < s.len() && !p.rep && !p.repne {
        let o = s[n as int];
        if n < e {
            assert(t[n as int] == o);
        }
        if n + 1 < e {
            assert(t[(n + 1) as int] == s[(n + 1) as int]);
        }
        if o == 0xe8 || o == 0xe9 {
            lemma_rel_row_sub(s, e, p, n + 1, Width::W4, if o == 0xe8 { 0 } else { 1 }, Cond::O);
        } else if o == 0x68 {
            lemma_rel_row_sub(s, e, p, n + 1, Width::W4, 3, Cond::O);
        } else if o == 0xeb {
            lemma_rel_row_sub(s, e, p, n + 1, Width::W1, 1, Cond::O);
        } else if 0x70 <= o && o <= 0x7f {
            lemma_rel_row_sub(s, e, p, n + 1, Width::W1, 2, cond_of(o & 15));
        } else if o == 0xff {
            lemma_ind_row_sub(s, e, p, n);
        } else if o == 0x8f {
            lemma_pop_row_sub(s, e, p, n);
        } else if o == 0x0f && n + 1 < s.len() {
            let o2 = s[(n + 1) as int];
            if 0x80 <= o2 && o2 <= 0x8f {
                lemma_rel_row_sub(s, e, p, n + 2, Width::W4, 2, cond_of(o2 & 15));
            } else if o2 == 0x1f {
                lemma_nop1f_row_sub(s, e, p, n);
            }
        }
    }
}

/// A successful `dec_ctl` on `s`, cut to its own length, is an encoding (the exec decoder's last step).
pub proof fn lemma_win_ctl(s: Seq<u8>, i: Instr, p: Pfx, n: nat, l: nat)
    requires prefixes(s) == Some((p, n)), dec_ctl(s, p, n) == Some((i, l)),
    ensures encodes_ctl(i, s.subrange(0, l as int)),
{
    lemma_dec_ctl_sub(s, l, p, n);
    let w = s.subrange(0, l as int);
    assert(n < l && l <= s.len());
    lemma_prefixes_sub(s, l);
    assert(prefixes(w) == Some((p, n)));
    assert(dec_ctl(w, p, n) == Some((i, l)));
    assert(w.len() == l);
}

pub proof fn lemma_unambiguous_ctl(i1: Instr, i2: Instr, at: u64, b1: Seq<u8>, b2: Seq<u8>)
    requires
        at + b2.len() <= u64::MAX,
        encodes_ctl(rebase(i1, (at + b1.len()) as u64), b1),
        encodes_ctl(rebase(i2, (at + b2.len()) as u64), b2),
        b1.len() <= b2.len(),
        b1 == b2.subrange(0, b1.len() as int),
    ensures i1 == i2 && b1 == b2,
{
    lemma_prefixes_unique(b1, b2);
    let (p, n) = prefixes(b1).unwrap();
    lemma_prefixes_bound(b1);
    lemma_dec_ctl_sub(b2, b1.len(), p, n);
    assert(b1.len() == b2.len());
    assert(b1 =~= b2);
    lemma_rebase_inj(i1, i2, (at + b1.len()) as u64);
}

// ---- exec ----

fn bare_x(p: Pfx) -> (r: bool)
    ensures r == bare(p),
{
    !p.opsize && !p.cs && p.rex.is_none()
}

fn ctl_rex_ok_x(p: Pfx) -> (r: bool)
    ensures r == ctl_rex_ok(p),
{
    !p.opsize && !p.cs && rex_bit_x(p, 3) == 0
}

fn rel_row_x(s: &[u8], p: Pfx, at: usize, w: Width, f: u8, c: Cond) -> (r: Option<(Instr, usize)>)
    requires at <= s@.len(),
    ensures
        match rel_row(s@, p, at as nat, w, f, c) {
            Some((i, l)) => r == Some((i, l as usize)),
            None => r is None,
        },
{
    let len = s.len();
    if !bare_x(p) {
        None
    } else {
        match imm_b(s, at, w) {
            Some((v, l)) => {
                let t = u64_of_x(v);
                Some((if f == 0 { Instr::Call { t: Target::Direct(t) } } else if f == 1 {
                    Instr::Jmp { t: Target::Direct(t) }
                } else if f == 2 {
                    Instr::Jcc { c, t }
                } else {
                    Instr::Push { src: Opnd::Imm(v) }
                }, at + l))
            },
            None => None,
        }
    }
}

fn ind_row_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures
        match ind_row(s@, p, n as nat) {
            Some((i, l)) => r == Some((i, l as usize)),
            None => r is None,
        },
{
    let len = s.len();
    if !ctl_rex_ok_x(p) {
        None
    } else {
        match mrm_x(s, n + 1, p, Width::W8, false) {
            Some((reg, rm, end)) => if reg % 8 == 2 {
                Some((Instr::Call { t: Target::Ind(rm) }, end))
            } else if reg % 8 == 4 {
                Some((Instr::Jmp { t: Target::Ind(rm) }, end))
            } else if reg % 8 == 6 {
                Some((Instr::Push { src: rm }, end))
            } else {
                None
            },
            None => None,
        }
    }
}

fn pop_row_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures
        match pop_row(s@, p, n as nat) {
            Some((i, l)) => r == Some((i, l as usize)),
            None => r is None,
        },
{
    let len = s.len();
    if !ctl_rex_ok_x(p) {
        None
    } else {
        match mrm_x(s, n + 1, p, Width::W8, false) {
            Some((reg, rm, end)) => if reg % 8 == 0 { Some((Instr::Pop { dst: rm }, end)) } else { None },
            None => None,
        }
    }
}

fn nop1f_row_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n + 1 < s@.len(),
    ensures
        match nop1f_row(s@, p, n as nat) {
            Some((i, l)) => r == Some((i, l as usize)),
            None => r is None,
        },
{
    let len = s.len();
    match mrm_x(s, n + 2, p, Width::W4, false) {
        Some((reg, _, end)) => if reg % 8 == 0 { Some((Instr::Nop, end)) } else { None },
        None => None,
    }
}

/// The control instruction at `s[n]` (opcode offset, prefixes `p`), as `dec_ctl` reads it.
pub fn decode_ctl(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    ensures
        match dec_ctl(s@, p, n as nat) {
            Some((i, l)) => r == Some((i, l as usize)),
            None => r is None,
        },
{
    if n >= s.len() || p.rep || p.repne {
        return None;
    }
    let len = s.len();
    let o = s[n];
    if 0x50 <= o && o <= 0x5f {
        if ctl_rex_ok_x(p) {
            let r = Opnd::Reg(plus_reg_x(p, o));
            Some((if o < 0x58 { Instr::Push { src: r } } else { Instr::Pop { dst: r } }, n + 1))
        } else {
            None
        }
    } else if o == 0xe8 {
        rel_row_x(s, p, n + 1, Width::W4, 0, Cond::O)
    } else if o == 0xe9 {
        rel_row_x(s, p, n + 1, Width::W4, 1, Cond::O)
    } else if o == 0xeb {
        rel_row_x(s, p, n + 1, Width::W1, 1, Cond::O)
    } else if 0x70 <= o && o <= 0x7f {
        rel_row_x(s, p, n + 1, Width::W1, 2, cond_of_x(o & 15))
    } else if o == 0x68 {
        rel_row_x(s, p, n + 1, Width::W4, 3, Cond::O)
    } else if o == 0xc3 {
        if bare_x(p) { Some((Instr::Ret, n + 1)) } else { None }
    } else if o == 0x90 {
        if rex_bit_x(p, 0) == 0 { Some((Instr::Nop, n + 1)) } else { None }
    } else if o == 0xff {
        ind_row_x(s, p, n)
    } else if o == 0x8f {
        pop_row_x(s, p, n)
    } else if o == 0x0f && n + 1 < s.len() {
        let o2 = s[n + 1];
        if 0x80 <= o2 && o2 <= 0x8f {
            rel_row_x(s, p, n + 2, Width::W4, 2, cond_of_x(o2 & 15))
        } else if o2 == 0x0b {
            if bare_x(p) { Some((Instr::Ud2, n + 2)) } else { None }
        } else if o2 == 0x1f {
            nop1f_row_x(s, p, n)
        } else {
            None
        }
    } else {
        None
    }
}

// ---- witnesses ----

/// The group's witness, on SDM byte strings: the census's `0f 83 0b ff ff ff` (jae at 0x8773f, next 0x87745, target
/// 0x87650) through the whole `encodes`; `55` push rbp; `41 57` push r15; `5b` pop rbx; `ff d0` call rax; `c3`; `0f
/// 0b`; `eb fe`; a `66 2e 0f 1f 84 00 00 00 00 00` padded nopw and `0f 1f 44 00 00`. Refused: `f3 c3`, `66 50`, `48 50`.
proof fn witness_dec_ctl() {
    witness_dec_ctl_more();
    witness_dec_ctl_jcc();
    assert(encodes_ctl(Instr::Push { src: Opnd::Reg(Gpr::Rbp) }, seq![0x55u8])) by (compute);
    assert(encodes_ctl(Instr::Push { src: Opnd::Reg(Gpr::R15) }, seq![0x41u8, 0x57u8])) by (compute);
    assert(encodes_ctl(Instr::Pop { dst: Opnd::Reg(Gpr::Rbx) }, seq![0x5bu8])) by (compute);
    // rsa_arith_ok's 582ad `push $0x601`, and a negative immediate sign-extended.
    assert(encodes_ctl(Instr::Push { src: Opnd::Imm(0x601) }, seq![0x68u8, 0x01u8, 0x06u8, 0u8, 0u8])) by (compute);
    assert(encodes_ctl(Instr::Push { src: Opnd::Imm(-2i64) }, seq![0x68u8, 0xfeu8, 0xffu8, 0xffu8, 0xffu8])) by (compute);
    assert(encodes_ctl(Instr::Call { t: Target::Ind(Opnd::Reg(Gpr::Rax)) }, seq![0xffu8, 0xd0u8])) by (compute);
    witness_dec_ctl_jmp();
    assert(encodes_ctl(Instr::Ret, seq![0xc3u8])) by (compute);
    let r = seq![0xc3u8];
    assert(r =~= r.subrange(0, r.len() as int));
    assert(rebase(Instr::Ret, (0u64 + r.len()) as u64) == Instr::Ret);
    lemma_unambiguous_ctl(Instr::Ret, Instr::Ret, 0u64, r, r);
}

proof fn witness_dec_ctl_jmp() {
    assert(encodes_ctl(Instr::Jmp { t: Target::Direct(0xffff_ffff_ffff_fffeu64) }, seq![0xebu8, 0xfeu8]))
        by (compute);
    assert(rebase(Instr::Jmp { t: Target::Direct(0x10u64) }, 0x12u64) == Instr::Jmp {
        t: Target::Direct(0xffff_ffff_ffff_fffeu64),
    }) by (compute);
    assert(unrebase(Instr::Jmp { t: Target::Direct(0xffff_ffff_ffff_fffeu64) }, 0x12u64) == Instr::Jmp {
        t: Target::Direct(0x10u64),
    }) by (compute);
}

proof fn witness_dec_ctl_jcc() {
    assert(encodes(Instr::Jcc { c: Cond::Ae, t: 0x87650u64 }, 0x8773fu64,
        seq![0x0fu8, 0x83u8, 0x0bu8, 0xffu8, 0xffu8, 0xffu8])) by (compute);
}

proof fn witness_dec_ctl_more() {
    assert(encodes_ctl(Instr::Ud2, seq![0x0fu8, 0x0bu8])) by (compute);
    assert(encodes_ctl(Instr::Nop, seq![0x66u8, 0x2eu8, 0x0fu8, 0x1fu8, 0x84u8, 0u8, 0u8, 0u8, 0u8, 0u8]))
        by (compute);
    assert(encodes_ctl(Instr::Nop, seq![0x0fu8, 0x1fu8, 0x44u8, 0u8, 0u8])) by (compute);
    assert(!encodes_ctl(Instr::Ret, seq![0xf3u8, 0xc3u8])) by (compute);
    assert(!encodes_ctl(Instr::Push { src: Opnd::Reg(Gpr::Rax) }, seq![0x66u8, 0x50u8])) by (compute);
    assert(!encodes_ctl(Instr::Push { src: Opnd::Reg(Gpr::Rax) }, seq![0x48u8, 0x50u8])) by (compute);
}

} // verus!

//! Shared pieces of the decode groups (docs/design/ct-asm.md §5.2): the operand size, the ModRM read with its
//! byte-register check, the `rebase` inverse, and the window facts every group's sub lemma instantiates. A group is a
//! spec `dec_G(bs, p, n) -> Option<(Instr, nat)>` (bytes, prefixes, opcode offset -> instruction in `rebase`d form and
//! its length) with `encodes_G(i, bs) := dec_G(..) == Some((i, bs.len()))` and an exec mirror on the same bytes.
use crate::decode::*;
use crate::decode_core::*;
use crate::isa::*;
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

/// A signed displacement as the 64-bit two's complement `rebase` produces.
pub open spec fn u64_of(v: i64) -> u64 { ((v as int) % 0x1_0000_0000_0000_0000int) as u64 }

pub open spec fn add64(a: u64, b: u64) -> u64 { ((a as int + b as int) % 0x1_0000_0000_0000_0000int) as u64 }

/// The inverse of `rebase`: the instruction with its relative targets made absolute against `next`.
pub open spec fn unrebase(i: Instr, next: u64) -> Instr {
    match i {
        Instr::Call { t: Target::Direct(a) } => Instr::Call { t: Target::Direct(add64(a, next)) },
        Instr::Jmp { t: Target::Direct(a) } => Instr::Jmp { t: Target::Direct(add64(a, next)) },
        Instr::Jcc { c, t } => Instr::Jcc { c, t: add64(t, next) },
        _ => i,
    }
}

pub proof fn lemma_unrebase(i: Instr, next: u64)
    ensures rebase(unrebase(i, next), next) == i,
{
    match i {
        Instr::Call { t: Target::Direct(a) } => { lemma_sub_add(a, next); },
        Instr::Jmp { t: Target::Direct(a) } => { lemma_sub_add(a, next); },
        Instr::Jcc { c, t } => { lemma_sub_add(t, next); },
        _ => {},
    }
}

proof fn lemma_sub_add(a: u64, n: u64)
    ensures sub64(add64(a, n), n) == a,
{
    let m = 0x1_0000_0000_0000_0000int;
    let (x, y) = (a as int, n as int);
    let s = (x + y) % m;
    assert(0 <= x && x < m && 0 <= y && y < m);
    assert(s == x + y || s == x + y - m) by (nonlinear_arith)
        requires 0 <= x && x < m && 0 <= y && y < m, s == (x + y) % m;
    assert((s - y) % m == x) by (nonlinear_arith)
        requires 0 <= x && x < m && 0 <= y && y < m, s == x + y || s == x + y - m;
}

/// `rebase` at a fixed `next` is injective, so equal rebased instructions are the same instruction.
pub proof fn lemma_rebase_inj(i1: Instr, i2: Instr, next: u64)
    requires rebase(i1, next) == rebase(i2, next),
    ensures i1 == i2,
{
    lemma_unrebase(i1, next);
    lemma_unrebase(i2, next);
    assert(unrebase(rebase(i1, next), next) == i1) by { lemma_rebase_unrebase(i1, next); }
    assert(unrebase(rebase(i2, next), next) == i2) by { lemma_rebase_unrebase(i2, next); }
}

proof fn lemma_rebase_unrebase(i: Instr, next: u64)
    ensures unrebase(rebase(i, next), next) == i,
{
    let m = 0x1_0000_0000_0000_0000int;
    match i {
        Instr::Call { t: Target::Direct(a) } => { lemma_add_sub(a, next); },
        Instr::Jmp { t: Target::Direct(a) } => { lemma_add_sub(a, next); },
        Instr::Jcc { c, t } => { lemma_add_sub(t, next); },
        _ => {},
    }
}

proof fn lemma_add_sub(a: u64, n: u64)
    ensures add64(sub64(a, n), n) == a,
{
    let m = 0x1_0000_0000_0000_0000int;
    let (x, y) = (a as int, n as int);
    let d = (x - y) % m;
    assert(d == x - y || d == x - y + m) by (nonlinear_arith)
        requires 0 <= x && x < m && 0 <= y && y < m, d == (x - y) % m;
    assert((d + y) % m == x) by (nonlinear_arith)
        requires 0 <= x && x < m && 0 <= y && y < m, d == x - y || d == x - y + m;
}

/// ModRM at `bs[at]` for an instruction of width `w`: the reg field (REX.R folded in), the r/m operand and the index
/// after the ModRM, SIB and displacement. A byte-wide form (CTASM-A0-R4) refuses `ah`..`bh`; `regop` says the reg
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

/// The ModRM fields of a row that decodes `ah`..`bh` (CT-ASM DEC-HI8): no byte register is refused, and at `w` = W1
/// the r/m register goes through `byte_opnd` (`mrm` at W8 is `modrm` unrestricted).
pub open spec fn mrm_h(bs: Seq<u8>, at: nat, p: Pfx, w: Width) -> Option<(u8, Opnd, nat)> {
    match mrm(bs, at, p, Width::W8, false) {
        Some((reg, o, end)) => Some((reg, wopnd(p, w, o), end)),
        None => None,
    }
}

/// A register operand of width `w`: `byte_opnd` at W1, unchanged otherwise.
pub open spec fn wopnd(p: Pfx, w: Width, o: Opnd) -> Opnd { if w == Width::W1 { byte_opnd(p, o) } else { o } }

pub proof fn lemma_modrm_bound(bs: Seq<u8>, at: nat, p: Pfx)
    ensures modrm(bs, at, p) matches Some((_, _, l)) ==> 1 <= l && at + l <= bs.len(),
{
}

pub proof fn lemma_imm_bound(bs: Seq<u8>, at: nat, w: Width)
    ensures imm(bs, at, w) matches Some((_, l)) ==> 1 <= l && at + l <= bs.len(),
{
}

pub proof fn lemma_pfx_bound(s: Seq<u8>, i: nat, p: Pfx)
    ensures prefixes_from(s, i, p) matches Some((_, n)) ==> i <= n && n < s.len(),
    decreases s.len() - i,
{
    if i < s.len() && is_legacy(s[i as int]) {
        lemma_pfx_bound(s, i + 1, add_legacy(p, s[i as int]));
    }
}

/// The reads of a group against the window `s[0..e]`: a read that succeeds in the window is the same in `s`, and a
/// read in `s` that ends inside the window is the same in the window; every successful read ends past its start and
/// inside its buffer.
pub proof fn lemma_reads_sub(s: Seq<u8>, e: nat)
    requires e <= s.len(),
    ensures
        forall|k: nat, p: Pfx, w: Width, r: bool|
            #[trigger] mrm(s.subrange(0, e as int), k, p, w, r) is Some ==> mrm(s, k, p, w, r) == mrm(
                s.subrange(0, e as int), k, p, w, r),
        forall|k: nat, p: Pfx, w: Width, r: bool|
            #[trigger] mrm(s, k, p, w, r) matches Some((_, _, end)) && end <= e ==> mrm(
                s.subrange(0, e as int), k, p, w, r) == mrm(s, k, p, w, r),
        forall|k: nat, p: Pfx, w: Width, r: bool|
            #[trigger] mrm(s, k, p, w, r) matches Some((_, _, end)) ==> k < end && end <= s.len(),
        forall|k: nat, w: Width| #[trigger] imm(s.subrange(0, e as int), k, w) is Some ==> imm(s, k, w) == imm(
            s.subrange(0, e as int), k, w),
        forall|k: nat, w: Width| #[trigger] imm(s, k, w) matches Some((_, l)) && k + l <= e ==> imm(
            s.subrange(0, e as int), k, w) == imm(s, k, w),
        forall|k: nat, w: Width| #[trigger] imm(s, k, w) matches Some((_, l)) ==> 1 <= l && k + l <= s.len(),
{
    let t = s.subrange(0, e as int);
    assert forall|k: nat, p: Pfx, w: Width, r: bool| #[trigger] mrm(t, k, p, w, r) is Some implies mrm(s, k, p, w, r)
        == mrm(t, k, p, w, r) by { lemma_modrm_sub(s, 0, e, k, p); }
    assert forall|k: nat, p: Pfx, w: Width, r: bool|
        #[trigger] mrm(s, k, p, w, r) matches Some((_, _, end)) && end <= e implies mrm(t, k, p, w, r) == mrm(
        s, k, p, w, r) by { lemma_modrm_sub(s, 0, e, k, p); }
    assert forall|k: nat, p: Pfx, w: Width, r: bool|
        #[trigger] mrm(s, k, p, w, r) matches Some((_, _, end)) ==> k < end && end <= s.len() by {
        lemma_modrm_bound(s, k, p);
    }
    assert forall|k: nat, w: Width| #[trigger] imm(t, k, w) is Some implies imm(s, k, w) == imm(t, k, w) by {
        lemma_imm_sub(s, 0, e, k, w);
    }
    assert forall|k: nat, w: Width| #[trigger] imm(s, k, w) matches Some((_, l)) && k + l <= e implies imm(t, k, w)
        == imm(s, k, w) by { lemma_imm_sub(s, 0, e, k, w); }
    assert forall|k: nat, w: Width| #[trigger] imm(s, k, w) matches Some((_, l)) ==> 1 <= l && k + l <= s.len() by {
        lemma_imm_bound(s, k, w);
    }
}

/// What `decode` needs of a prefix parse: the opcode byte is inside the buffer.
pub proof fn lemma_prefixes_bound(s: Seq<u8>)
    ensures prefixes(s) matches Some((_, n)) ==> n < s.len(),
{
    lemma_pfx_bound(s, 0, no_pfx());
}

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

/// `mrm` on a buffer, the end index counted in the buffer.
pub fn mrm_x(s: &[u8], at: usize, p: Pfx, w: Width, regop: bool) -> (r: Option<(u8, Opnd, usize)>)
    ensures
        match mrm(s@, at as nat, p, w, regop) {
            Some((a, b, c)) => r == Some((a, b, c as usize)),
            None => r is None,
        },
{
    proof { lemma_modrm_bound(s@, at as nat, p); }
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
    ensures
        match mrm_h(s@, at as nat, p, w) {
            Some((a, b, c)) => r == Some((a, b, c as usize)),
            None => r is None,
        },
{
    match mrm_x(s, at, p, Width::W8, false) {
        Some((reg, o, end)) => Some((reg, wopnd_x(p, w, o), end)),
        None => None,
    }
}

/// `imm` on a buffer.
pub fn imm_b(s: &[u8], at: usize, w: Width) -> (r: Option<(i64, usize)>)
    ensures
        match imm(s@, at as nat, w) {
            Some((v, l)) => r == Some((v, l as usize)) && at + l <= s@.len(),
            None => r is None,
        },
{
    proof { lemma_imm_bound(s@, at as nat, w); }
    imm_x(s, at, w)
}

/// `rebase`'s inverse on an exec instruction.
pub fn unrebase_x(i: Instr, next: u64) -> (r: Instr)
    ensures r == unrebase(i, next),
{
    match i {
        Instr::Call { t: Target::Direct(a) } => Instr::Call { t: Target::Direct(a.wrapping_add(next)) },
        Instr::Jmp { t: Target::Direct(a) } => Instr::Jmp { t: Target::Direct(a.wrapping_add(next)) },
        Instr::Jcc { c, t } => Instr::Jcc { c, t: t.wrapping_add(next) },
        _ => i,
    }
}

} // verus!

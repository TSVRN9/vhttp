//! The byte decoder (docs/x86/design.md §3): `dec` is a function of the bytes, so an address has one instruction. The
//! prefixes are read once, the opcode picks the group (`fam`), and the group's `dec_*` reads the rest: no two groups
//! can claim the same bytes. The exec `decode` is filled over the groups' exec contracts.
use crate::grp_alu::*;
use crate::grp_arith::*;
use crate::grp_atomic::*;
use crate::grp_ctl::*;
use crate::grp_flag::*;
use crate::grp_mov::*;
use crate::grp_shift::*;
use crate::grp_sse::*;
use crate::grp_str::*;
use crate::isa::*;
use crate::prim::*;
use vstd::prelude::*;

verus! {

/// The longest x86 instruction (SDM Vol. 2 §2.3.11).
pub const MAX_LEN: usize = 15;

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum Fam { Alu, Mov, Ctl, Shift, Arith, Flag, Sse, Str, Atomic, No }

/// The group of one-byte opcode `o` (SDM Vol. 2 Appendix A, Table A-2), `d` the /digit byte's reg field where FF needs it.
pub open spec fn fam1(o: u8, d: u8, p: Pfx) -> Fam {
    if o < 0x40 && o % 8 < 6 || o == 0x80 || o == 0x81 || 0x83 <= o <= 0x85 || o == 0xa8 || o == 0xa9 { Fam::Alu }
    else if o == 0x90 { if rex_bit(p, 0) == 1 { Fam::Mov } else { Fam::Ctl } }
    else if o == 0x63 || 0x86 <= o <= 0x8b || o == 0x8d || 0x91 <= o <= 0x97 || 0xb0 <= o <= 0xbf || o == 0xc6 || o == 0xc7 { Fam::Mov }
    else if 0x50 <= o <= 0x5f || o == 0x68 || o == 0x6a || 0x70 <= o <= 0x7f || o == 0x8f || o == 0xc3 || o == 0xe8 || o == 0xe9
        || o == 0xeb { Fam::Ctl }
    else if o == 0xc0 || o == 0xc1 || 0xd0 <= o <= 0xd3 { Fam::Shift }
    else if o == 0x69 || o == 0x6b || o == 0x98 || o == 0x99 || o == 0xf6 || o == 0xf7 || o == 0xfe { Fam::Arith }
    else if o == 0xff { if d < 2 { Fam::Arith } else { Fam::Ctl } }
    else if o == 0xa4 || o == 0xa5 || o == 0xaa || o == 0xab || o == 0xfc || o == 0xfd { Fam::Str }
    else { Fam::No }
}

/// The group of two-byte opcode 0F `o` (SDM Vol. 2 Appendix A, Table A-3).
pub open spec fn fam2(o: u8) -> Fam {
    if o == 0xb6 || o == 0xb7 || o == 0xbe || o == 0xbf { Fam::Mov }
    else if o == 0x05 || o == 0x0b || o == 0x1e || o == 0x1f || 0x80 <= o <= 0x8f { Fam::Ctl }
    else if o == 0xa4 || o == 0xa5 || o == 0xac || o == 0xad { Fam::Shift }
    else if o == 0xaf || 0xc8 <= o <= 0xcf { Fam::Arith }
    else if 0x40 <= o <= 0x4f || 0x90 <= o <= 0x9f || o == 0xa3 || o == 0xab || o == 0xb3 || 0xba <= o <= 0xbd { Fam::Flag }
    else if 0x10 <= o <= 0x17 || o == 0x28 || o == 0x29 || 0x50 <= o <= 0x7f || o == 0xc4 || o == 0xc5 || 0xd0 <= o { Fam::Sse }
    else { Fam::No }
}

/// The group of the instruction whose opcode byte is `bs[n]`: LOCK decides first, and TEST's rows F6/F7 /0 /1 are `Alu`'s.
pub open spec fn fam(bs: Seq<u8>, p: Pfx, n: nat) -> Fam {
    let o = bs[n as int];
    let d = if n + 1 < bs.len() { bs[(n + 1) as int] / 8 % 8 } else { 0 };
    if p.lock { Fam::Atomic }
    else if o == 0x0f { if n + 1 < bs.len() { fam2(bs[(n + 1) as int]) } else { Fam::No } }
    else if (o == 0xf6 || o == 0xf7) && d < 2 { Fam::Alu }
    else { fam1(o, d, p) }
}

pub fn fam_x(s: &[u8], p: Pfx, n: usize) -> (r: Fam)
    requires n < s@.len() < usize::MAX,
    ensures r == fam(s@, p, n as nat),
{
    let o = s[n];
    let d = if n + 1 < s.len() { s[n + 1] / 8 % 8 } else { 0 };
    if p.lock { Fam::Atomic }
    else if o == 0x0f { if n + 1 < s.len() { fam2_x(s[n + 1]) } else { Fam::No } }
    else if (o == 0xf6 || o == 0xf7) && d < 2 { Fam::Alu }
    else { fam1_x(o, d, p) }
}

fn fam1_x(o: u8, d: u8, p: Pfx) -> (r: Fam)
    ensures r == fam1(o, d, p),
{
    if o < 0x40 && o % 8 < 6 || o == 0x80 || o == 0x81 || 0x83 <= o && o <= 0x85 || o == 0xa8 || o == 0xa9 { Fam::Alu }
    else if o == 0x90 { if rex_bit_x(p, 0) == 1 { Fam::Mov } else { Fam::Ctl } }
    else if o == 0x63 || 0x86 <= o && o <= 0x8b || o == 0x8d || 0x91 <= o && o <= 0x97 || 0xb0 <= o && o <= 0xbf || o == 0xc6 || o == 0xc7 { Fam::Mov }
    else if 0x50 <= o && o <= 0x5f || o == 0x68 || o == 0x6a || 0x70 <= o && o <= 0x7f || o == 0x8f || o == 0xc3 || o == 0xe8 || o == 0xe9
        || o == 0xeb { Fam::Ctl }
    else if o == 0xc0 || o == 0xc1 || 0xd0 <= o && o <= 0xd3 { Fam::Shift }
    else if o == 0x69 || o == 0x6b || o == 0x98 || o == 0x99 || o == 0xf6 || o == 0xf7 || o == 0xfe { Fam::Arith }
    else if o == 0xff { if d < 2 { Fam::Arith } else { Fam::Ctl } }
    else if o == 0xa4 || o == 0xa5 || o == 0xaa || o == 0xab || o == 0xfc || o == 0xfd { Fam::Str }
    else { Fam::No }
}

fn fam2_x(o: u8) -> (r: Fam)
    ensures r == fam2(o),
{
    if o == 0xb6 || o == 0xb7 || o == 0xbe || o == 0xbf { Fam::Mov }
    else if o == 0x05 || o == 0x0b || o == 0x1e || o == 0x1f || 0x80 <= o && o <= 0x8f { Fam::Ctl }
    else if o == 0xa4 || o == 0xa5 || o == 0xac || o == 0xad { Fam::Shift }
    else if o == 0xaf || 0xc8 <= o && o <= 0xcf { Fam::Arith }
    else if 0x40 <= o && o <= 0x4f || 0x90 <= o && o <= 0x9f || o == 0xa3 || o == 0xab || o == 0xb3 || 0xba <= o && o <= 0xbd { Fam::Flag }
    else if 0x10 <= o && o <= 0x17 || o == 0x28 || o == 0x29 || 0x50 <= o && o <= 0x7f || o == 0xc4 || o == 0xc5 || 0xd0 <= o { Fam::Sse }
    else { Fam::No }
}

fn rex_bit_x(p: Pfx, k: u8) -> (r: u8)
    requires k < 8,
    ensures r == rex_bit(p, k),
{
    match p.rex { Some(r) => (r >> k) & 1u8, None => 0u8 }
}

/// A direct target relative to the next instruction's address `next`, made absolute (SDM Vol. 2 CALL, JMP, Jcc).
pub open spec fn abs_target(i: Instr, next: u64) -> Instr {
    let at = |t: u64| ((next + t) % 0x1_0000_0000_0000_0000) as u64;
    match i {
        Instr::Call { t: Target::Direct(t) } => Instr::Call { t: Target::Direct(at(t)) },
        Instr::Jmp { t: Target::Direct(t) } => Instr::Jmp { t: Target::Direct(at(t)) },
        Instr::Jcc { c, t } => Instr::Jcc { c, t: at(t) },
        _ => i,
    }
}

/// The instruction at the start of `bs`, which lies at address `at`, and its length: 1 to 15 bytes, all in `bs`, that do not
/// wrap the address space.
pub open spec fn dec(bs: Seq<u8>, at: u64) -> Option<(Instr, nat)> {
    match prefixes(bs) {
        Some((p, n)) => match dec_fam(fam(bs, p, n), bs, p, n) {
            Some((i, l)) => if 1 <= l <= MAX_LEN && l <= bs.len() && at + l <= u64::MAX { Some((abs_target(i, (at + l) as u64), l)) } else { None },
            None => None,
        },
        None => None,
    }
}

pub open spec fn dec_fam(f: Fam, bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> {
    match f {
        Fam::Alu => dec_alu(bs, p, n), Fam::Mov => dec_mov(bs, p, n), Fam::Ctl => dec_ctl(bs, p, n),
        Fam::Shift => dec_shift(bs, p, n), Fam::Arith => dec_arith(bs, p, n), Fam::Flag => dec_flag(bs, p, n),
        Fam::Sse => dec_sse(bs, p, n), Fam::Str => dec_str(bs, p, n), Fam::Atomic => dec_atomic(bs, p, n),
        Fam::No => None,
    }
}

/// `dec` on the bytes `s` at address `at`; `None` is a refusal.
pub fn decode(s: &[u8], at: u64) -> (r: Option<(Instr, usize)>)
    requires s@.len() < usize::MAX,
    ensures r matches Some((i, l)) ==> dec(s@, at) == Some((i, l as nat)),
{
    hide(prefixes);
    hide(dec_alu);
    hide(dec_mov);
    hide(dec_ctl);
    hide(dec_shift);
    hide(dec_arith);
    hide(dec_flag);
    hide(dec_sse);
    hide(dec_str);
    hide(dec_atomic);
    hide(fam);
    let (p, n) = match prefixes_x(s) { Some(v) => v, None => return None };
    let (i, l) = match match fam_x(s, p, n) {
        Fam::Alu => dec_alu_x(s, p, n), Fam::Mov => dec_mov_x(s, p, n), Fam::Ctl => dec_ctl_x(s, p, n),
        Fam::Shift => dec_shift_x(s, p, n), Fam::Arith => dec_arith_x(s, p, n), Fam::Flag => dec_flag_x(s, p, n),
        Fam::Sse => dec_sse_x(s, p, n), Fam::Str => dec_str_x(s, p, n), Fam::Atomic => dec_atomic_x(s, p, n),
        Fam::No => None,
    } { Some(v) => v, None => return None };
    if l > MAX_LEN || at > u64::MAX - l as u64 {
        return None;
    }
    let next = at + l as u64;
    let j = match i {
        Instr::Call { t: Target::Direct(t) } => Instr::Call { t: Target::Direct(next.wrapping_add(t)) },
        Instr::Jmp { t: Target::Direct(t) } => Instr::Jmp { t: Target::Direct(next.wrapping_add(t)) },
        Instr::Jcc { c, t } => Instr::Jcc { c, t: next.wrapping_add(t) },
        _ => i,
    };
    Some((j, l))
}

} // verus!

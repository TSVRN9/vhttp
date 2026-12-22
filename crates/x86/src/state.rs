//! The machine state and its leakage events (docs/x86/design.md §2, §5), with the operand and flag
//! functions every instruction group is written over. Part of the CPU spec (P-CPU); each fn cites its Intel SDM
//! section. Values are little-endian unsigned integers of their width; a flag the SDM leaves undefined is `None`, and
//! a condition that reads one is `None`. The operand and flag fns are phase ctasm's `sem_core` (18ce0032) unchanged but
//! for `MemFs`; the shift and rotate helpers there go to `grp_shift`.
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// CF, PF, AF, ZF, SF, OF (SDM Vol. 1 §3.4.3.1); `None` is the SDM's "undefined".
#[derive(PartialEq, Eq, Clone, Copy)]
pub struct Flags { pub cf: Option<bool>, pub pf: Option<bool>, pub af: Option<bool>, pub zf: Option<bool>,
    pub sf: Option<bool>, pub of: Option<bool> }

/// The constant-time mode as user code meets it (Intel document 370550-001 §7.1.2-7.1.3): `Nop` where its instructions are
/// not enabled (the CPU has none, or the kernel left IA32_SPEC_CTRL[USER_DOITM_EN] clear), else the bit DOITM_U.
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum Doitm { Nop, Off, On }

/// The user state of the one thread: 16 GPRs in `gpr_index` order (SDM Vol. 1 §3.4.1), 16 XMM registers (§10.2.2),
/// the mapped bytes, the writable addresses, DF (SDM Vol. 1 §3.4.3.2) and the constant-time mode. MXCSR is not modelled: nothing in the subset
/// reads or sets it.
pub struct MState { pub rip: u64, pub gpr: Seq<u64>, pub xmm: Seq<u128>, pub flags: Flags, pub mem: Map<u64, u8>,
    pub wr: Set<u64>, pub df: bool, pub doitm: Doitm }

/// What a step lets an observer see: the address of the executed instruction, each access's address and width, and
/// the data operands of an instruction whose latency may depend on them (`leak::doit`).
pub enum Leak { Pc(u64), Rd(u64, nat), Wr(u64, nat), Vt(Seq<u64>) }

pub open spec fn state_ok(s: MState) -> bool { s.gpr.len() == 16 && s.xmm.len() == 16 }

/// Addresses and `rip` wrap modulo 2^64 (SDM Vol. 1 §3.3.7: 64-bit mode address arithmetic).
pub open spec fn wrap(x: int) -> u64 {
    (x % 0x1_0000_0000_0000_0000) as u64
}

/// 2^(8 * width): the modulus of a `w`-wide value.
pub open spec fn wmod(w: Width) -> nat {
    match w {
        Width::W1 => 0x100,
        Width::W2 => 0x1_0000,
        Width::W4 => 0x1_0000_0000,
        Width::W8 => 0x1_0000_0000_0000_0000,
        Width::W16 => 0x1_0000_0000_0000_0000 * 0x1_0000_0000_0000_0000,
    }
}

/// The operand size in bits (the SDM's `SIZE`/`OperandSize`).
pub open spec fn wbits(w: Width) -> nat {
    8 * width_bytes(w)
}

/// The two's-complement reading of a `w`-wide value (SDM Vol. 1 §4.2.1.2).
pub open spec fn sx(w: Width, x: nat) -> int {
    if x % wmod(w) >= wmod(w) / 2 { (x % wmod(w)) as int - wmod(w) as int } else { (x % wmod(w)) as int }
}

/// Bit `i` of `x` (SDM Vol. 1 §1.3.1, bit 0 least significant).
pub open spec fn bit(x: nat, i: nat) -> bool {
    (x / pow2(i)) % 2 == 1
}

/// The most significant bit of a `w`-wide value.
pub open spec fn msb(w: Width, x: nat) -> bool {
    x % wmod(w) >= wmod(w) / 2
}

// ---- memory ----

/// The `n` bytes at `a` are mapped.
pub open spec fn mapped(s: MState, a: u64, n: nat) -> bool {
    forall|k: int| 0 <= k < n ==> s.mem.dom().contains(#[trigger] wrap(a + k))
}

/// The `n` bytes at `a` are writable.
pub open spec fn writable(s: MState, a: u64, n: nat) -> bool {
    forall|k: int| 0 <= k < n ==> s.wr.contains(#[trigger] wrap(a + k))
}

/// The little-endian value of the `n` bytes at `a` (SDM Vol. 1 §1.3.1: x86 is little-endian).
pub open spec fn le_bytes(m: Map<u64, u8>, a: u64, n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { m[a] as nat + 0x100 * le_bytes(m, wrap(a + 1), (n - 1) as nat) }
}

/// `m` with the `n` little-endian bytes of `v` stored at `a` (`v`'s bits above `8n` dropped).
pub open spec fn put_bytes(m: Map<u64, u8>, a: u64, n: nat, v: nat) -> Map<u64, u8>
    decreases n,
{
    if n == 0 { m } else { put_bytes(m.insert(a, (v % 0x100) as u8), wrap(a + 1), (n - 1) as nat, v / 0x100) }
}

/// An `n`-byte load: `None` if any byte is unmapped. Leak-free; the operand layer emits `Rd`.
pub open spec fn read_mem(s: MState, a: u64, n: nat) -> Option<nat> {
    if mapped(s, a, n) { Some(le_bytes(s.mem, a, n)) } else { None }
}

/// An `n`-byte store: `None` if any byte is not writable. Leak-free; the operand layer emits `Wr`.
pub open spec fn write_mem(s: MState, a: u64, n: nat, v: nat) -> Option<MState> {
    if writable(s, a, n) {
        Some(MState { rip: s.rip, gpr: s.gpr, xmm: s.xmm, flags: s.flags, mem: put_bytes(s.mem, a, n, v), wr: s.wr, df: s.df, doitm: s.doitm })
    } else {
        None
    }
}

// ---- operands ----

/// The effective address of `m` (SDM Vol. 1 §3.7.5, 64-bit address size): `base + index * scale + disp`, or
/// `next + disp` for a RIP-relative operand (SDM Vol. 2 §2.2.1.6), `next` being the following instruction's address.
pub open spec fn ea(s: MState, m: Mem, next: u64) -> u64 {
    if m.rip {
        wrap(next as int + m.disp as int)
    } else {
        let b: int = match m.base { Some(r) => s.gpr[gpr_index(r) as int] as int, None => 0 };
        let x: int = match m.index { Some(r) => s.gpr[gpr_index(r) as int] as int * m.scale as int, None => 0 };
        wrap(b + x + m.disp as int)
    }
}

/// The value of operand `o` read at width `w` (at most 8 bytes; a 16-byte operand is `sem`'s SSE group's), and
/// `Rd(address, width)` for a memory operand. A register or XMM register read at width `w` is its low `w` bytes; an
/// immediate is the sign-extended immediate truncated to `w`; a high-byte register (a byte operand only) is bits 8-15
/// of its GPR. `None` if a memory byte is unmapped, and for `MemFs`, which only MOV reads (`grp_mov`, given the FS base).
pub open spec fn read_opnd(s: MState, o: Opnd, w: Width, next: u64) -> Option<(u64, Seq<Leak>)> {
    if w == Width::W16 {
        None
    } else {
        match o {
            Opnd::Reg(r) => Some(((s.gpr[gpr_index(r) as int] as nat % wmod(w)) as u64, seq![])),
            Opnd::Imm(i) => Some(((i as int % wmod(w) as int) as u64, seq![])),
            Opnd::Xmm(x) => if x >= 16 { None } else { Some(((s.xmm[x as int] as nat % wmod(w)) as u64, seq![])) },
            Opnd::MemFs(_) => None,
            Opnd::RegH(r) => if w == Width::W1 { Some(((s.gpr[gpr_index(r) as int] as nat / 0x100 % 0x100) as u64, seq![])) } else { None },
            Opnd::Mem(m) => {
                let a = ea(s, m, next);
                match read_mem(s, a, width_bytes(w)) {
                    Some(v) => Some((v as u64, seq![Leak::Rd(a, width_bytes(w))])),
                    None => None,
                }
            },
        }
    }
}

/// A GPR after a `w`-wide write of `v` (SDM Vol. 1 §3.4.1.1): a 32-bit write zero-extends to 64 bits; an 8- or
/// 16-bit write leaves the upper 56 or 48 bits unchanged.
pub open spec fn merge_gpr(old: u64, w: Width, v: u64) -> u64 {
    match w {
        Width::W1 => (old as nat - old as nat % 0x100 + v as nat % 0x100) as u64,
        Width::W2 => (old as nat - old as nat % 0x1_0000 + v as nat % 0x1_0000) as u64,
        Width::W4 => (v as nat % 0x1_0000_0000) as u64,
        _ => v,
    }
}

/// A GPR after a write of `v` to its high byte (bits 8-15; SDM Vol. 1 §3.4.1.1): the other 56 bits unchanged.
pub open spec fn merge_gprh(old: u64, v: u64) -> u64 {
    (old as nat - old as nat % 0x1_0000 + (v as nat % 0x100) * 0x100 + old as nat % 0x100) as u64
}

/// The state after writing `v` to operand `o` at width `w`, and `Wr(address, width)` for a memory operand. `None`
/// for an immediate, a 16-byte width, a memory byte that is not writable, and an XMM register: an XMM destination's
/// untouched bits depend on the instruction (MOVD/MOVQ zero them, MOVSD xmm, xmm and PINSRW keep them; SDM Vol. 2),
/// so `sem`'s SSE group writes it itself.
pub open spec fn write_opnd(s: MState, o: Opnd, w: Width, v: u64, next: u64) -> Option<(MState, Seq<Leak>)> {
    if w == Width::W16 {
        None
    } else {
        match o {
            Opnd::Reg(r) => {
                let i = gpr_index(r) as int;
                Some((MState { rip: s.rip, gpr: s.gpr.update(i, merge_gpr(s.gpr[i], w, v)), xmm: s.xmm,
                    flags: s.flags, mem: s.mem, wr: s.wr, df: s.df, doitm: s.doitm }, seq![]))
            },
            Opnd::RegH(r) => if w == Width::W1 {
                let i = gpr_index(r) as int;
                Some((MState { rip: s.rip, gpr: s.gpr.update(i, merge_gprh(s.gpr[i], v)), xmm: s.xmm,
                    flags: s.flags, mem: s.mem, wr: s.wr, df: s.df, doitm: s.doitm }, seq![]))
            } else { None },
            Opnd::Mem(m) => {
                let a = ea(s, m, next);
                match write_mem(s, a, width_bytes(w), v as nat) {
                    Some(s2) => Some((s2, seq![Leak::Wr(a, width_bytes(w))])),
                    None => None,
                }
            },
            _ => None,
        }
    }
}

// ---- flags ----

/// PF: set iff the least significant byte of the result has an even number of 1 bits (SDM Vol. 1 §3.4.3.1).
pub open spec fn ones(x: nat, k: nat) -> nat
    decreases k,
{
    if k == 0 { 0 } else { x % 2 + ones(x / 2, (k - 1) as nat) }
}

pub open spec fn pf_of(r: nat) -> bool {
    ones(r % 0x100, 8) % 2 == 0
}

/// Flags with ZF, SF and PF set from the `w`-wide result `r` and the others as given.
pub open spec fn flags_res(w: Width, r: nat, cf: Option<bool>, of: Option<bool>, af: Option<bool>) -> Flags {
    Flags { cf, pf: Some(pf_of(r)), af, zf: Some(r % wmod(w) == 0), sf: Some(msb(w, r)), of }
}

/// ADD/ADC/INC (SDM Vol. 2 ADD, ADC; Vol. 1 Appendix A): `a + b + c` at width `w`, `c` the carry in. CF is the
/// unsigned carry out, OF the signed overflow, AF the carry out of bit 3.
pub open spec fn flags_add(w: Width, a: u64, b: u64, c: bool) -> Flags {
    let x = a as nat % wmod(w);
    let y = b as nat % wmod(w);
    let ci: nat = if c { 1 } else { 0 };
    let t = sx(w, x) + sx(w, y) + ci;
    flags_res(w, (x + y + ci) % wmod(w), Some(x + y + ci >= wmod(w)),
        Some(t < -((wmod(w) / 2) as int) || t >= (wmod(w) / 2) as int), Some(x % 16 + y % 16 + ci >= 16))
}

/// SUB/SBB/CMP/DEC/NEG (SDM Vol. 2 SUB, SBB, CMP, NEG as `0 - b`): `a - b - c` at width `w`, `c` the borrow in. CF
/// is the unsigned borrow, OF the signed overflow, AF the borrow out of bit 3.
pub open spec fn flags_sub(w: Width, a: u64, b: u64, c: bool) -> Flags {
    let x = a as nat % wmod(w);
    let y = b as nat % wmod(w);
    let ci: nat = if c { 1 } else { 0 };
    let t = sx(w, x) - sx(w, y) - ci;
    flags_res(w, ((x as int - y as int - ci as int) % wmod(w) as int) as nat, Some(x < y + ci),
        Some(t < -((wmod(w) / 2) as int) || t >= (wmod(w) / 2) as int), Some(x % 16 < y % 16 + ci))
}

/// AND/OR/XOR/TEST with result `r` (SDM Vol. 2 AND, OR, XOR, TEST): CF and OF cleared, AF undefined.
pub open spec fn flags_logic(w: Width, r: u64) -> Flags {
    flags_res(w, r as nat, Some(false), Some(false), None)
}

/// Whether condition `c` holds (SDM Vol. 1 Appendix B, Table B-1); `None` if any flag it reads is undefined, even
/// where the others would decide it (design D5).
pub open spec fn cond(c: Cond, f: Flags) -> Option<bool> {
    match c {
        Cond::O => match f.of { Some(o) => Some(o), None => None },
        Cond::No => match f.of { Some(o) => Some(!o), None => None },
        Cond::B => match f.cf { Some(x) => Some(x), None => None },
        Cond::Ae => match f.cf { Some(x) => Some(!x), None => None },
        Cond::E => match f.zf { Some(z) => Some(z), None => None },
        Cond::Ne => match f.zf { Some(z) => Some(!z), None => None },
        Cond::Be => match (f.cf, f.zf) { (Some(x), Some(z)) => Some(x || z), _ => None },
        Cond::A => match (f.cf, f.zf) { (Some(x), Some(z)) => Some(!x && !z), _ => None },
        Cond::S => match f.sf { Some(v) => Some(v), None => None },
        Cond::Ns => match f.sf { Some(v) => Some(!v), None => None },
        Cond::P => match f.pf { Some(p) => Some(p), None => None },
        Cond::Np => match f.pf { Some(p) => Some(!p), None => None },
        Cond::L => match (f.sf, f.of) { (Some(v), Some(o)) => Some(v != o), _ => None },
        Cond::Ge => match (f.sf, f.of) { (Some(v), Some(o)) => Some(v == o), _ => None },
        Cond::Le => match (f.zf, f.sf, f.of) { (Some(z), Some(v), Some(o)) => Some(z || v != o), _ => None },
        Cond::G => match (f.zf, f.sf, f.of) { (Some(z), Some(v), Some(o)) => Some(!z && v == o), _ => None },
    }
}

} // verus!

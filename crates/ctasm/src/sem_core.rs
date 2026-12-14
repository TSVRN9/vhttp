//! The semantics core (docs/design/ct-asm.md §5.3-5.4, plan Task S0): operand reads and writes with their leakage,
//! effective addresses, the status-flag results of the add, subtract, logic and shift families, and condition codes.
//! Trusted spec under premise (v), like `sem`: each fn is a transcription of the Intel SDM and cites its section. The
//! `exec_*` groups of `sem` are written over these fns. Every value is a little-endian unsigned integer of its width;
//! a flag the SDM leaves undefined is `None` (CTASM-R22), and a condition that reads one is `None`.
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{Flags, Leak, MState};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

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
        Some(MState { rip: s.rip, gpr: s.gpr, xmm: s.xmm, flags: s.flags, mem: put_bytes(s.mem, a, n, v), wr: s.wr })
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
/// of its GPR. `None` if a memory byte is unmapped.
pub open spec fn read_opnd(s: MState, o: Opnd, w: Width, next: u64) -> Option<(u64, Seq<Leak>)> {
    if w == Width::W16 {
        None
    } else {
        match o {
            Opnd::Reg(r) => Some(((s.gpr[gpr_index(r) as int] as nat % wmod(w)) as u64, seq![])),
            Opnd::Imm(i) => Some(((i as int % wmod(w) as int) as u64, seq![])),
            Opnd::Xmm(x) => Some(((s.xmm[x as int] as nat % wmod(w)) as u64, seq![])),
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
                    flags: s.flags, mem: s.mem, wr: s.wr }, seq![]))
            },
            Opnd::RegH(r) => if w == Width::W1 {
                let i = gpr_index(r) as int;
                Some((MState { rip: s.rip, gpr: s.gpr.update(i, merge_gprh(s.gpr[i], v)), xmm: s.xmm,
                    flags: s.flags, mem: s.mem, wr: s.wr }, seq![]))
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

/// `f` with CF and OF replaced (the rotates leave SF, ZF, AF and PF unaffected).
pub open spec fn set_cf_of(f: Flags, cf: Option<bool>, of: Option<bool>) -> Flags {
    Flags { cf, pf: f.pf, af: f.af, zf: f.zf, sf: f.sf, of }
}

/// The masked shift or rotate count (SDM Vol. 2 SAL/SAR/SHL/SHR, RCL/RCR/ROL/ROR, SHLD, SHRD: `COUNT AND 3FH` with
/// REX.W, else `COUNT AND 1FH`).
pub open spec fn shift_count(w: Width, cnt: nat) -> nat {
    if w == Width::W8 { cnt % 64 } else { cnt % 32 }
}

/// RCL/RCR rotate `SIZE + 1` bits, CF above the most significant bit: `(x, cf)` as one value.
pub open spec fn rc_ext(w: Width, x: nat, cf: bool) -> nat {
    x % wmod(w) + if cf { wmod(w) } else { 0 }
}

/// The `SIZE + 1`-bit rotation of `rc_ext` left by `t` (SDM RCL's `tempCOUNT` loop), `t <= SIZE`.
pub open spec fn rcl_ext(w: Width, e: nat, t: nat) -> nat {
    (e * pow2(t)) % (2 * wmod(w)) + e / pow2((wbits(w) + 1 - t) as nat)
}

/// The SDM's `tempCOUNT` for RCL/RCR: the masked count mod `SIZE + 1` (only reducing for 8- and 16-bit operands).
pub open spec fn rc_count(w: Width, cnt: nat) -> nat {
    shift_count(w, cnt) % (wbits(w) + 1)
}

/// The result of shift or rotate `op` of the `w`-wide `v` by the raw count `cnt`, `cf` being the carry flag in
/// (read only by RCL/RCR). SDM Vol. 2 SAL/SAR/SHL/SHR and RCL/RCR/ROL/ROR, Operation sections; SAR divides rounding
/// toward negative infinity.
pub open spec fn shift_val(op: Shift, w: Width, v: u64, cnt: nat, cf: bool) -> u64 {
    let x = v as nat % wmod(w);
    let n = wbits(w);
    let t = shift_count(w, cnt);
    let r: nat = match op {
        Shift::Shl => (x * pow2(t)) % wmod(w),
        Shift::Shr => x / pow2(t),
        Shift::Sar => ((sx(w, x) / pow2(t) as int) % wmod(w) as int) as nat,
        Shift::Rol => (x * pow2(t % n)) % wmod(w) + x / pow2((n - t % n) as nat),
        Shift::Ror => x / pow2(t % n) + (x * pow2((n - t % n) as nat)) % wmod(w),
        Shift::Rcl => rcl_ext(w, rc_ext(w, x, cf), rc_count(w, cnt)) % wmod(w),
        Shift::Rcr => rcl_ext(w, rc_ext(w, x, cf), (n + 1 - rc_count(w, cnt)) as nat) % wmod(w),
    };
    r as u64
}

/// The flags after shift or rotate `op` of the `w`-wide `v` by the raw count `cnt` from flags `f` (SDM Vol. 2,
/// Flags Affected of SAL/SAR/SHL/SHR and RCL/RCR/ROL/ROR):
/// - a masked count of 0 leaves every flag unchanged;
/// - shifts: CF is the last bit shifted out, undefined for SHL/SHR when the count is at least the operand size; OF
///   is defined only for a count of 1 (SHL: MSB(result) XOR CF; SAR: 0; SHR: MSB(original)); SF, ZF, PF follow the
///   result; AF is undefined;
/// - rotates change only CF and OF: ROL's CF is LSB(result), ROR's MSB(result), RCL/RCR's the bit rotated into it;
///   OF is defined only for a count of 1 (ROL, RCL: MSB(result) XOR CF; ROR: MSB(result) XOR MSB-1(result); RCR:
///   MSB(original) XOR the old CF). RCL/RCR read CF, so with `f.cf` undefined both are undefined.
pub open spec fn flags_shift(op: Shift, w: Width, v: u64, cnt: nat, f: Flags) -> Flags {
    let x = v as nat % wmod(w);
    let n = wbits(w);
    let t = shift_count(w, cnt);
    let r = shift_val(op, w, v, cnt, f.cf == Some(true)) as nat;
    if t == 0 {
        f
    } else {
        match op {
            Shift::Shl => {
                let c = bit(x, (n - t) as nat);
                flags_res(w, r, if t < n { Some(c) } else { None }, if t == 1 { Some(msb(w, r) != c) } else { None },
                    None)
            },
            Shift::Shr => flags_res(w, r, if t < n { Some(bit(x, (t - 1) as nat)) } else { None },
                if t == 1 { Some(msb(w, x)) } else { None }, None),
            Shift::Sar => flags_res(w, r, Some(bit(x, if t <= n { (t - 1) as nat } else { (n - 1) as nat })),
                if t == 1 { Some(false) } else { None }, None),
            Shift::Rol => {
                let c = bit(r, 0);
                set_cf_of(f, Some(c), if t == 1 { Some(msb(w, r) != c) } else { None })
            },
            Shift::Ror => set_cf_of(f, Some(msb(w, r)),
                if t == 1 { Some(msb(w, r) != bit(r, (n - 2) as nat)) } else { None }),
            Shift::Rcl | Shift::Rcr => match f.cf {
                None => set_cf_of(f, None, None),
                Some(c0) => {
                    let tc = rc_count(w, cnt);
                    let e = rcl_ext(w, rc_ext(w, x, c0), if op == Shift::Rcl { tc } else { (n + 1 - tc) as nat });
                    let c = e >= wmod(w);
                    set_cf_of(f, Some(c), if t != 1 { None } else if op == Shift::Rcl { Some(msb(w, r) != c) }
                        else { Some(msb(w, x) != c0) })
                },
            },
        }
    }
}

/// SHLD/SHRD's result (SDM Vol. 2 SHLD, SHRD, Operation): `dst` shifted by the masked count with `src`'s bits shifted
/// in; `None` (undefined) when the count exceeds the operand size.
pub open spec fn shd_val(left: bool, w: Width, v: u64, src: u64, cnt: nat) -> Option<u64> {
    let x = v as nat % wmod(w);
    let y = src as nat % wmod(w);
    let n = wbits(w);
    let t = shift_count(w, cnt);
    if t > n {
        None
    } else if left {
        Some(((x * pow2(t)) % wmod(w) + y / pow2((n - t) as nat)) as u64)
    } else {
        Some((x / pow2(t) + (y * pow2((n - t) as nat)) % wmod(w)) as u64)
    }
}

/// SHLD/SHRD's flags (SDM Vol. 2 SHLD, SHRD, Flags Affected): unchanged for a masked count of 0; all undefined for a
/// count above the operand size; otherwise CF is the last bit shifted out of `dst`, OF (count 1 only) whether the
/// sign changed, SF, ZF, PF follow the result and AF is undefined.
pub open spec fn flags_shd(left: bool, w: Width, v: u64, src: u64, cnt: nat, f: Flags) -> Flags {
    let x = v as nat % wmod(w);
    let n = wbits(w);
    let t = shift_count(w, cnt);
    if t == 0 {
        f
    } else {
        match shd_val(left, w, v, src, cnt) {
            None => Flags { cf: None, pf: None, af: None, zf: None, sf: None, of: None },
            Some(r) => flags_res(w, r as nat, Some(bit(x, if left { (n - t) as nat } else { (t - 1) as nat })),
                if t == 1 { Some(msb(w, r as nat) != msb(w, x)) } else { None }, None),
        }
    }
}

/// Whether condition `c` holds (SDM Vol. 1 Appendix B, Table B-1); `None` if any flag it reads is undefined, even
/// where the others would decide it (CTASM-R22: no flag the checker cannot prove defined is ever read).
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

// ---- witnesses (plan Task S0 Step 1); none has a `requires`, so none can verify vacuously ----

/// `jae`'s condition on an undefined CF is undefined, and a condition reading one undefined flag is undefined even
/// when another flag would decide it.
proof fn witness_cond(f: Flags)
    ensures
        f.cf is None ==> cond(Cond::Ae, f) is None,
        cond(Cond::Be, Flags { cf: Some(true), pf: None, af: None, zf: None, sf: None, of: None }) is None,
{
}

/// A 32-bit register write clears bits 32-63 and emits no leak; 8- and 16-bit writes keep the bits above them; a
/// memory read leaks `Rd(address, width)`, and one from an unmapped byte faults.
proof fn witness_operands(s: MState, r: Gpr, v: u64, m: Mem, next: u64)
    ensures
        s.gpr.len() == 16 ==> (write_opnd(s, Opnd::Reg(r), Width::W4, v, next) matches Some((s2, ev)) && ev.len() == 0
            && s2.gpr[gpr_index(r) as int] == v % 0x1_0000_0000 && s2.gpr[gpr_index(r) as int] / 0x1_0000_0000 == 0
            && s2.gpr.len() == 16),
        merge_gpr(0x1122_3344_5566_7788, Width::W1, 0xffff_ffff_ffff_ffab) == 0x1122_3344_5566_77ab,
        merge_gpr(0x1122_3344_5566_7788, Width::W2, 0xffff_ffff_ffff_abcd) == 0x1122_3344_5566_abcd,
        merge_gpr(0xffff_ffff_ffff_ffff, Width::W4, 0xffff_ffff_ffff_ffff) == 0xffff_ffff,
        mapped(s, ea(s, m, next), 2) ==> (read_opnd(s, Opnd::Mem(m), Width::W2, next) matches Some((_, ev))
            && ev == seq![Leak::Rd(ea(s, m, next), 2)]),
        !s.mem.dom().contains(ea(s, m, next)) ==> read_opnd(s, Opnd::Mem(m), Width::W2, next) is None,
{
    if !s.mem.dom().contains(ea(s, m, next)) {
        assert(wrap(ea(s, m, next) + 0) == ea(s, m, next));
    }
    witness_high_byte(s, next);
}

/// `ah` is bits 8-15 of rax: a read gives them, a write replaces them and keeps the other 56 bits; it is a byte
/// operand only (called from `witness_operands`, which `tools/proof-uncalled.txt` lists).
proof fn witness_high_byte(s: MState, next: u64)
    ensures
        s.gpr.len() == 16 && s.gpr[0] == 0x1122_3344_5566_7788 ==> read_opnd(s, Opnd::RegH(Gpr::Rax), Width::W1, next)
            == Some((0x77u64, Seq::<Leak>::empty())),
        merge_gprh(0x1122_3344_5566_7788, 0xffff_ffff_ffff_ffab) == 0x1122_3344_5566_ab88,
        read_opnd(s, Opnd::RegH(Gpr::Rbx), Width::W2, next) is None,
        write_opnd(s, Opnd::RegH(Gpr::Rbx), Width::W4, 0, next) is None,
{
}


/// Flags with only CF defined (0, 1) or none, for the witnesses below.
spec fn fz() -> Flags { Flags { cf: Some(false), pf: None, af: None, zf: None, sf: None, of: None } }
spec fn fo() -> Flags { Flags { cf: Some(true), pf: None, af: None, zf: None, sf: None, of: None } }
spec fn fu() -> Flags { Flags { cf: None, pf: None, af: None, zf: None, sf: None, of: None } }

/// Flag instances: `add al, 1` on 0x7f overflows signed, sets SF and AF, not CF; `cmp` of equal values sets ZF and
/// clears CF; logic leaves AF undefined. Then shifts against the SDM's Operation pseudocode (SAL/SAR/SHL/SHR), 8-
/// and 32-bit.
proof fn witness_flags() {
    assert(flags_add(Width::W1, 0x7f, 1, false) == (Flags { cf: Some(false), pf: Some(false), af: Some(true),
        zf: Some(false), sf: Some(true), of: Some(true) })) by (compute_only);
    assert(flags_sub(Width::W8, 5, 5, false).zf == Some(true) && flags_sub(Width::W8, 5, 5, false).cf == Some(false))
        by (compute_only);
    assert(flags_logic(Width::W4, 0).af is None);
    reveal(vstd::arithmetic::power::pow);
    // shl al, 1 on 0x81: 0x02, CF 1, OF = MSB(result) XOR CF = 1
    assert(shift_val(Shift::Shl, Width::W1, 0x81, 1, false) == 0x02
        && flags_shift(Shift::Shl, Width::W1, 0x81, 1, fz()).cf == Some(true)
        && flags_shift(Shift::Shl, Width::W1, 0x81, 1, fz()).of == Some(true)) by (compute_only);
    // shl al, 8: CF undefined (count >= size)
    assert(flags_shift(Shift::Shl, Width::W1, 0x81, 8, fz()).cf is None) by (compute_only);
    // sar al, 3 on 0x80: 0xf0, CF = bit 2 = 0; sar al, 9 on 0x80: 0xff, CF = sign
    assert(shift_val(Shift::Sar, Width::W1, 0x80, 3, false) == 0xf0
        && flags_shift(Shift::Sar, Width::W1, 0x80, 3, fz()).cf == Some(false)
        && shift_val(Shift::Sar, Width::W1, 0x80, 9, false) == 0xff
        && flags_shift(Shift::Sar, Width::W1, 0x80, 9, fz()).cf == Some(true)) by (compute_only);
    // shr eax, 1 on 0x8000_0001: 0x4000_0000, CF 1, OF = MSB(original) = 1
    assert(shift_val(Shift::Shr, Width::W4, 0x8000_0001, 1, false) == 0x4000_0000
        && flags_shift(Shift::Shr, Width::W4, 0x8000_0001, 1, fz()) == (Flags { cf: Some(true), pf: Some(true),
            af: None, zf: Some(false), sf: Some(false), of: Some(true) })) by (compute_only);
}

/// Rotate (RCL/RCR/ROL/ROR, 8- and 64-bit) and SHLD/SHRD (16- and 32-bit) instances against the SDM's Operation
/// pseudocode.
proof fn witness_rotates() {
    reveal(vstd::arithmetic::power::pow);
    // ror al, 1 on 0x01: 0x80, CF = MSB = 1, OF = MSB XOR MSB-1 = 1, SF/ZF/PF untouched
    assert(shift_val(Shift::Ror, Width::W1, 0x01, 1, false) == 0x80 && flags_shift(Shift::Ror, Width::W1, 0x01, 1, fz())
        == (Flags { cf: Some(true), pf: None, af: None, zf: None, sf: None, of: Some(true) })) by (compute_only);
    // rol rax, 4 on 0xf000_0000_0000_0001: 0x0000_0000_0000_001f, CF = LSB = 1, OF undefined
    assert(shift_val(Shift::Rol, Width::W8, 0xf000_0000_0000_0001, 4, false) == 0x1f
        && flags_shift(Shift::Rol, Width::W8, 0xf000_0000_0000_0001, 4, fz()).cf == Some(true)
        && flags_shift(Shift::Rol, Width::W8, 0xf000_0000_0000_0001, 4, fz()).of is None) by (compute_only);
    // a masked count of 0 (rol rax, 64) changes nothing
    assert(shift_val(Shift::Rol, Width::W8, 0x1234, 64, false) == 0x1234
        && flags_shift(Shift::Rol, Width::W8, 0x1234, 64, fz()) == fz()) by (compute_only);
    // rcl al, 1 on 0x80 with CF 0: 0x00, CF 1, OF = MSB XOR CF = 1; rcl al, 9 rotates fully: value and CF back
    assert(shift_val(Shift::Rcl, Width::W1, 0x80, 1, false) == 0 && flags_shift(Shift::Rcl, Width::W1, 0x80, 1, fz()).cf
        == Some(true) && flags_shift(Shift::Rcl, Width::W1, 0x80, 1, fz()).of == Some(true)
        && shift_val(Shift::Rcl, Width::W1, 0x80, 9, false) == 0x80
        && flags_shift(Shift::Rcl, Width::W1, 0x80, 9, fz()).cf == Some(false)) by (compute_only);
    // rcr al, 1 on 0x01 with CF 1: 0x80, CF 1, OF = MSB(original) XOR old CF = 1
    assert(shift_val(Shift::Rcr, Width::W1, 0x01, 1, true) == 0x80
        && flags_shift(Shift::Rcr, Width::W1, 0x01, 1, fo()).cf == Some(true)
        && flags_shift(Shift::Rcr, Width::W1, 0x01, 1, fo()).of == Some(true)) by (compute_only);
    // rcl with CF undefined: CF and OF undefined
    assert(flags_shift(Shift::Rcl, Width::W1, 0x80, 1, fu()).cf is None) by (compute_only);
    // shld ax, cx, 2 (0x8001, 0xc000): 0x0007, CF = bit 14 = 0; shld ax, cx, 17: undefined
    assert(shd_val(true, Width::W2, 0x8001, 0xc000, 2) == Some(0x0007u64)
        && flags_shd(true, Width::W2, 0x8001, 0xc000, 2, fz()).cf == Some(false)
        && shd_val(true, Width::W2, 0x8001, 0xc000, 17) is None) by (compute_only);
    // shrd eax, ecx, 1 (1, 3): 0x8000_0000, CF 1, OF (sign changed) 1
    assert(shd_val(false, Width::W4, 1, 3, 1) == Some(0x8000_0000u64) && flags_shd(false, Width::W4, 1, 3, 1, fz()).cf
        == Some(true) && flags_shd(false, Width::W4, 1, 3, 1, fz()).of == Some(true)) by (compute_only);
}

} // verus!

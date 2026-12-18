//! SSE2 semantics (docs/design/ct-asm.md §5.3, CTASM-R21, plan Task A7d): `sem::exec_sse` over 128-bit lane
//! arithmetic. A legacy-SSE 128-bit memory operand must be 16-byte aligned except for MOVUPS/MOVDQU/MOVUPD (SDM Vol. 1
//! §10.4.1.2), else #GP: a fault here. Every access emits its own `Rd`/`Wr` (reads before writes).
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

/// Lane `k` of width `bw` bits of `x`.
pub open spec fn lane(x: u128, bw: nat, k: nat) -> nat { (x as nat / pow2(bw * k)) % pow2(bw) }

/// The value whose lane `j < n` of width `bw` is `f(j)` (reduced modulo the lane).
pub open spec fn pack(bw: nat, n: nat, f: spec_fn(nat) -> nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { pack(bw, (n - 1) as nat, f) + (f((n - 1) as nat) % pow2(bw)) * pow2((bw * (n - 1)) as nat) }
}

/// The two's-complement reading of a `bw`-bit lane.
pub open spec fn sxn(bw: nat, x: nat) -> int { if x < pow2((bw - 1) as nat) { x as int } else { x as int - pow2(bw) as int } }

pub open spec fn usat8(v: int) -> nat { if v < 0 { 0 } else if v > 255 { 255 } else { v as nat } }

/// PUNPCKL*/PUNPCKH* (SDM Vol. 2): the low (or high) half's lanes of `d` and `s` interleaved, `d` first.
pub open spec fn unpack(hi: bool, bw: nat, d: u128, s: u128) -> u128 {
    let n = 128nat / bw;
    pack(bw, n, |j: nat| {
        let k = j / 2 + if hi { n / 2 } else { 0 };
        if j % 2 == 0 { lane(d, bw, k) } else { lane(s, bw, k) }
    }) as u128
}

/// A 2-bit field `j` of `imm` (PSHUFD, PSHUFLW, PSHUFHW selectors).
pub open spec fn sel(imm: u8, j: nat) -> nat { (imm as nat / pow2(2 * j)) % 4 }

/// The 128-bit register-register result of the lane-wise `op` on destination `d`, source `s` and `imm` (SDM Vol. 2
/// entry of each mnemonic); `None` for forms handled elsewhere.
pub open spec fn sse_val(op: Sse, d: u128, s: u128, imm: u8) -> Option<u128> {
    match op {
        Sse::Pxor | Sse::Xorps | Sse::Xorpd => Some(d ^ s),
        Sse::Pand => Some(d & s),
        Sse::Pandn => Some((!d) & s),
        Sse::Por => Some(d | s),
        Sse::Punpcklbw => Some(unpack(false, 8, d, s)),
        Sse::Punpcklwd => Some(unpack(false, 16, d, s)),
        Sse::Punpckldq => Some(unpack(false, 32, d, s)),
        Sse::Punpcklqdq => Some(unpack(false, 64, d, s)),
        Sse::Punpckhbw => Some(unpack(true, 8, d, s)),
        Sse::Punpckhdq => Some(unpack(true, 32, d, s)),
        Sse::Pcmpeqb => Some(pack(8, 16, |j: nat| if lane(d, 8, j) == lane(s, 8, j) { 255 } else { 0 }) as u128),
        Sse::Pcmpeqd => Some(pack(32, 4, |j: nat| if lane(d, 32, j) == lane(s, 32, j) { 0xffff_ffff } else { 0 }) as u128),
        Sse::Pcmpgtb => Some(pack(8, 16, |j: nat| if sxn(8, lane(d, 8, j)) > sxn(8, lane(s, 8, j)) { 255 } else { 0 }) as u128),
        Sse::Packuswb => Some(pack(8, 16, |j: nat| if j < 8 { usat8(sxn(16, lane(d, 16, j))) }
            else { usat8(sxn(16, lane(s, 16, (j - 8) as nat))) }) as u128),
        Sse::Paddb => Some(pack(8, 16, |j: nat| lane(d, 8, j) + lane(s, 8, j)) as u128),
        Sse::Paddq => Some(pack(64, 2, |j: nat| lane(d, 64, j) + lane(s, 64, j)) as u128),
        Sse::Pshufd => Some(pack(32, 4, |j: nat| lane(s, 32, sel(imm, j))) as u128),
        Sse::Pshuflw => Some(pack(16, 8, |j: nat| if j < 4 { lane(s, 16, sel(imm, j)) } else { lane(s, 16, j) }) as u128),
        Sse::Pshufhw => Some(pack(16, 8, |j: nat| if j >= 4 { lane(s, 16, 4 + sel(imm, (j - 4) as nat)) } else { lane(s, 16, j) }) as u128),
        _ => None,
    }
}

/// PSLL*/PSRL*/PSRA* by `c` (SDM Vol. 2: a count above the lane width zeroes, or for PSRA sign-fills), PSLLDQ/PSRLDQ
/// shift whole bytes (a count above 15 zeroes).
pub open spec fn ps_val(k: PsKind, d: u128, c: nat) -> Option<u128> {
    match k {
        PsKind::Sll(b) => if b == 2 || b == 4 || b == 8 {
            Some(pack(b as nat * 8, 128nat / (b as nat * 8), |j: nat| lane(d, b as nat * 8, j) * pow2(c)) as u128)
        } else { None },
        PsKind::Srl(b) => if b == 2 || b == 4 || b == 8 {
            Some(pack(b as nat * 8, 128nat / (b as nat * 8), |j: nat| lane(d, b as nat * 8, j) / pow2(c)) as u128)
        } else { None },
        PsKind::Sra(b) => if b == 2 || b == 4 {
            let bw = b as nat * 8;
            let m: nat = if c < bw { c } else { (bw - 1) as nat };
            Some(pack(bw, 128nat / bw, |j: nat| ((sxn(bw, lane(d, bw, j)) / pow2(m) as int) % pow2(bw) as int) as nat) as u128)
        } else { None },
        PsKind::Slldq => Some(((d as nat * pow2(8 * c)) % pow2(128)) as u128),
        PsKind::Srldq => Some((d as nat / pow2(8 * c)) as u128),
    }
}

pub open spec fn set_xmm(s: MState, x: u8, v: u128) -> MState {
    MState { rip: s.rip, gpr: s.gpr, xmm: s.xmm.update(x as int, v), flags: s.flags, mem: s.mem, wr: s.wr }
}

/// A 128-bit source: an XMM register, or a memory operand (16-byte aligned when `aligned`).
pub open spec fn sse_src(s: MState, o: Opnd, aligned: bool) -> Option<(u128, Seq<Leak>)> {
    match o {
        Opnd::Xmm(y) => if y < 16 { Some((s.xmm[y as int], seq![])) } else { None },
        Opnd::Mem(m) => {
            let a = ea(s, m, s.rip);
            if aligned && a % 16 != 0 {
                None
            } else {
                match read_mem(s, a, 16) { Some(v) => Some((v as u128, seq![Leak::Rd(a, 16)])), None => None }
            }
        },
        _ => None,
    }
}

/// The low `n` bytes of an XMM register.
pub open spec fn xlow(s: MState, y: u8, n: nat) -> nat { s.xmm[y as int] as nat % pow2(8 * n) }

/// MOVD/MOVQ (`n` = 4/8): into an XMM register (zero-extended) from a GPR, XMM register or memory, or out of one.
pub open spec fn mov_gx(s: MState, dst: Opnd, src: Opnd, n: nat) -> Option<(MState, Seq<Leak>)> {
    match dst {
        Opnd::Xmm(x) => if x >= 16 { None } else {
            match src {
                Opnd::Xmm(y) => if y < 16 { Some((set_xmm(s, x, xlow(s, y, n) as u128), seq![])) } else { None },
                Opnd::Reg(r) => Some((set_xmm(s, x, (s.gpr[gpr_index(r) as int] as nat % pow2(8 * n)) as u128), seq![])),
                Opnd::Mem(m) => {
                    let a = ea(s, m, s.rip);
                    match read_mem(s, a, n) { Some(v) => Some((set_xmm(s, x, v as u128), seq![Leak::Rd(a, n)])), None => None }
                },
                _ => None,
            }
        },
        _ => match src {
            Opnd::Xmm(y) => if y < 16 {
                write_opnd(s, dst, if n == 4 { Width::W4 } else { Width::W8 }, xlow(s, y, n) as u64, s.rip)
            } else { None },
            _ => None,
        },
    }
}

/// MOVAPS/MOVDQA (`aligned`) and MOVUPS/MOVDQU/MOVUPD: 128-bit loads, stores and register moves.
pub open spec fn mov128(s: MState, dst: Opnd, src: Opnd, aligned: bool) -> Option<(MState, Seq<Leak>)> {
    match dst {
        Opnd::Xmm(x) => if x >= 16 { None } else {
            match sse_src(s, src, aligned) { Some((v, lk)) => Some((set_xmm(s, x, v), lk)), None => None }
        },
        Opnd::Mem(m) => match src {
            Opnd::Xmm(y) => {
                let a = ea(s, m, s.rip);
                if y >= 16 || (aligned && a % 16 != 0) {
                    None
                } else {
                    match write_mem(s, a, 16, s.xmm[y as int] as nat) {
                        Some(s2) => Some((s2, seq![Leak::Wr(a, 16)])),
                        None => None,
                    }
                }
            },
            _ => None,
        },
        _ => None,
    }
}

/// MOVSD (F2 0F 10/11): from memory zero-extends, register to register keeps the upper 64 bits, to memory stores the
/// low 64.
pub open spec fn movsd(s: MState, dst: Opnd, src: Opnd) -> Option<(MState, Seq<Leak>)> {
    match (dst, src) {
        (Opnd::Xmm(x), Opnd::Xmm(y)) => if x < 16 && y < 16 {
            let d = s.xmm[x as int] as nat;
            Some((set_xmm(s, x, (d - d % pow2(64) + xlow(s, y, 8)) as u128), seq![]))
        } else { None },
        (Opnd::Xmm(x), Opnd::Mem(m)) => {
            let a = ea(s, m, s.rip);
            if x >= 16 { None } else {
                match read_mem(s, a, 8) { Some(v) => Some((set_xmm(s, x, v as u128), seq![Leak::Rd(a, 8)])), None => None }
            }
        },
        (Opnd::Mem(m), Opnd::Xmm(y)) => {
            let a = ea(s, m, s.rip);
            if y >= 16 { None } else {
                match write_mem(s, a, 8, xlow(s, y, 8)) { Some(s2) => Some((s2, seq![Leak::Wr(a, 8)])), None => None }
            }
        },
        _ => None,
    }
}

/// PINSRW xmm, r32/m16, imm8: word `imm8 mod 8` of the destination replaced by the low 16 bits of the source.
pub open spec fn pinsrw(s: MState, dst: Opnd, src: Opnd, imm: u8) -> Option<(MState, Seq<Leak>)> {
    match dst {
        Opnd::Xmm(x) => if x >= 16 { None } else {
            let k = imm as nat % 8;
            let d = s.xmm[x as int];
            let ins = |v: nat| (d as nat - lane(d, 16, k) * pow2(16 * k) + v * pow2(16 * k)) as u128;
            match src {
                Opnd::Reg(r) => Some((set_xmm(s, x, ins(s.gpr[gpr_index(r) as int] as nat % 0x1_0000)), seq![])),
                Opnd::Mem(m) => {
                    let a = ea(s, m, s.rip);
                    match read_mem(s, a, 2) { Some(v) => Some((set_xmm(s, x, ins(v)), seq![Leak::Rd(a, 2)])), None => None }
                },
                _ => None,
            }
        },
        _ => None,
    }
}

pub open spec fn exec_sse(ctx: Ctx, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> {
    match i {
        Instr::Sse { op, ps, dst, src, imm } => match op {
            Sse::Movd => mov_gx(s, dst, src, 4),
            Sse::Movq => mov_gx(s, dst, src, 8),
            Sse::Movaps | Sse::Movdqa => mov128(s, dst, src, true),
            Sse::Movups | Sse::Movdqu | Sse::Movupd => mov128(s, dst, src, false),
            Sse::Movsd => movsd(s, dst, src),
            Sse::Pinsrw => pinsrw(s, dst, src, imm),
            // PMOVMSKB r32, xmm: bit j is the sign bit of byte j; the upper bits are zero.
            Sse::Pmovmskb => match (dst, src) {
                (Opnd::Reg(_), Opnd::Xmm(y)) => if y < 16 {
                    write_opnd(s, dst, Width::W4, pack(1, 16, |j: nat| if lane(s.xmm[y as int], 8, j) >= 128 { 1 } else { 0 }) as u64, s.rip)
                } else { None },
                _ => None,
            },
            Sse::PsImm => match dst {
                Opnd::Xmm(x) => if x < 16 {
                    match ps_val(ps, s.xmm[x as int], imm as nat) { Some(v) => Some((set_xmm(s, x, v), seq![])), None => None }
                } else { None },
                _ => None,
            },
            _ => match dst {
                Opnd::Xmm(x) => if x < 16 {
                    match sse_src(s, src, true) {
                        None => None,
                        Some((sv, lk)) => match sse_val(op, s.xmm[x as int], sv, imm) {
                            Some(v) => Some((set_xmm(s, x, v), lk)),
                            None => None,
                        },
                    }
                } else { None },
                _ => None,
            },
        },
        _ => None,
    }
}

/// SDM witnesses on concrete 128-bit inputs: PCMPEQB (0xff per equal byte), PCMPEQD (per equal dword), PXOR/PAND/PANDN/POR, PADDB/PADDQ (lane
/// wraparound), PSHUFD (`imm` 0x1b reverses the dwords), PUNPCKLBW, and the lane and whole-register shifts.
proof fn witness_sse_lanes()
    ensures
        sse_val(Sse::Pcmpeqb, 0x00112233445566778899aabbccddeeff, 0x00112233445566770099aabbccdd00ff, 0)
            == Some(0xffffffffffffffff00ffffffffff00ffu128),
        sse_val(Sse::Pcmpeqd, 0x00112233445566778899aabbccddeeff, 0x00112233445566770099aabbccddeeff, 0)
            == Some(0xffffffffffffffff00000000ffffffffu128),
        sse_val(Sse::Pxor, 0x0123456789abcdeffedcba9876543210, 0xffffffffffffffff0000000000000000, 0)
            == Some(0xfedcba9876543210fedcba9876543210u128),
        sse_val(Sse::Pand, 0x0123456789abcdeffedcba9876543210, 0xffffffffffffffff0000000000000000, 0)
            == Some(0x0123456789abcdef0000000000000000u128),
        sse_val(Sse::Pandn, 0x0123456789abcdeffedcba9876543210, 0xffffffffffffffff0000000000000000, 0)
            == Some(0xfedcba98765432100000000000000000u128),
        sse_val(Sse::Por, 0x0123456789abcdeffedcba9876543210, 0xffffffffffffffff0000000000000000, 0)
            == Some(0xfffffffffffffffffedcba9876543210u128),
        sse_val(Sse::Paddb, 0x80ff, 0x8002, 0) == Some(1u128),
        sse_val(Sse::Paddq, 0xffffffffffffffff0000000000000001, 0x00000000000000020000000000000005, 0)
            == Some(0x00000000000000010000000000000006u128),
        sse_val(Sse::Pshufd, 0, 0x44444444333333332222222211111111, 0x1b) == Some(0x11111111222222223333333344444444u128),
        sse_val(Sse::Punpcklbw, 0x0f0e0d0c0b0a09080706050403020100, 0xf0f1f2f3f4f5f6f7f8f9fafbfcfdfeff, 0)
            == Some(0xf807f906fa05fb04fc03fd02fe01ff00u128),
        ps_val(PsKind::Sll(2), 0x00018000, 1) == Some(0x00020000u128),
        ps_val(PsKind::Srldq, 0xff00, 1) == Some(0xffu128),
{
    reveal(vstd::arithmetic::power::pow);
    assert(sse_val(Sse::Pcmpeqb, 0x00112233445566778899aabbccddeeff, 0x00112233445566770099aabbccdd00ff, 0) == Some(0xffffffffffffffff00ffffffffff00ffu128)) by (compute_only);
    assert(sse_val(Sse::Pcmpeqd, 0x00112233445566778899aabbccddeeff, 0x00112233445566770099aabbccddeeff, 0) == Some(0xffffffffffffffff00000000ffffffffu128)) by (compute_only);
    assert(sse_val(Sse::Pxor, 0x0123456789abcdeffedcba9876543210, 0xffffffffffffffff0000000000000000, 0) == Some(0xfedcba9876543210fedcba9876543210u128)) by (compute_only);
    assert(sse_val(Sse::Pand, 0x0123456789abcdeffedcba9876543210, 0xffffffffffffffff0000000000000000, 0) == Some(0x0123456789abcdef0000000000000000u128)) by (compute_only);
    assert(sse_val(Sse::Pandn, 0x0123456789abcdeffedcba9876543210, 0xffffffffffffffff0000000000000000, 0) == Some(0xfedcba98765432100000000000000000u128)) by (compute_only);
    assert(sse_val(Sse::Por, 0x0123456789abcdeffedcba9876543210, 0xffffffffffffffff0000000000000000, 0) == Some(0xfffffffffffffffffedcba9876543210u128)) by (compute_only);
    assert(sse_val(Sse::Paddb, 0x80ff, 0x8002, 0) == Some(1u128)) by (compute_only);
    assert(sse_val(Sse::Paddq, 0xffffffffffffffff0000000000000001, 0x00000000000000020000000000000005, 0) == Some(0x00000000000000010000000000000006u128)) by (compute_only);
    assert(sse_val(Sse::Pshufd, 0, 0x44444444333333332222222211111111, 0x1b) == Some(0x11111111222222223333333344444444u128)) by (compute_only);
    assert(sse_val(Sse::Punpcklbw, 0x0f0e0d0c0b0a09080706050403020100, 0xf0f1f2f3f4f5f6f7f8f9fafbfcfdfeff, 0) == Some(0xf807f906fa05fb04fc03fd02fe01ff00u128)) by (compute_only);
    assert(ps_val(PsKind::Sll(2), 0x00018000, 1) == Some(0x00020000u128)) by (compute_only);
    assert(ps_val(PsKind::Srldq, 0xff00, 1) == Some(0xffu128)) by (compute_only);
}

/// SDM witnesses on states: PMOVMSKB collects the byte sign bits into the low 16 bits and zeroes the rest; a
/// 16-byte MOVDQA load from an address not 16-byte aligned faults (#GP, SDM Vol. 1 §10.4.1.2), while MOVDQU from the
/// same mapped address succeeds and leaks `Rd(address, 16)`.
proof fn witness_sse_state(ctx: Ctx, s: MState, r: Gpr, m: Mem)
    ensures
        (s.gpr.len() == 16 && s.xmm.len() == 16 && s.xmm[3] == 0x80000000000000000000000000000081u128) ==> (
            exec_sse(ctx, Instr::Sse { op: Sse::Pmovmskb, ps: PsKind::Sll(2), dst: Opnd::Reg(r), src: Opnd::Xmm(3), imm: 0 }, s)
            matches Some((s2, ev)) && s2.gpr[gpr_index(r) as int] == 0x8001u64 && ev.len() == 0),
        ea(s, m, s.rip) % 16 != 0 ==> exec_sse(ctx, Instr::Sse { op: Sse::Movdqa, ps: PsKind::Sll(2), dst: Opnd::Xmm(0),
            src: Opnd::Mem(m), imm: 0 }, s) is None,
        (s.xmm.len() == 16 && mapped(s, ea(s, m, s.rip), 16)) ==> (
            exec_sse(ctx, Instr::Sse { op: Sse::Movdqu, ps: PsKind::Sll(2), dst: Opnd::Xmm(0), src: Opnd::Mem(m), imm: 0 }, s)
            matches Some((_, ev)) && ev == seq![Leak::Rd(ea(s, m, s.rip), 16)]),
{
    reveal(vstd::arithmetic::power::pow);
    assert(pack(1, 16, |j: nat| if lane(0x80000000000000000000000000000081u128, 8, j) >= 128 { 1 } else { 0 }) == 0x8001nat)
        by (compute_only);
}

} // verus!

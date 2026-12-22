//! Instruction group `sse` (docs/x86/design.md §3-4): the SSE and SSE2 moves, logic, integer lanes, shuffles and
//! masks of `isa::Sse`. No row computes on floating-point values, and an aligned form at an unaligned address is
//! `None` (#GP). AST: `Sse`. This module holds the effects on the state; `grp_sse_val` the register values
//! (`grp_sse_lane` their exec twins) and `grp_sse_dec` the bytes. Specs and bodies from phase ctasm's sem_sse (18ce0032); the last row of `isa::Sse` is new.
use crate::grp_sse_dec::*;
use crate::grp_sse_lane::*;
use crate::grp_sse_val::*;
use crate::isa::*;
#[allow(unused_imports)]
use crate::prim::*;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::xops::{Ops, XOps};
#[cfg(verus_keep_ghost)]
use crate::xops::lemma_le_bound;
use crate::xstate::XState;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma_pow2_adds, lemma_pow2_pos, pow2};
use vstd::prelude::*;

verus! {

/// The instruction whose opcode byte is `bs[n]`, after the prefixes `p`, and its whole length; `None` outside the rows.
pub open spec fn dec_sse(bs: Seq<u8>, p: Pfx, n: nat) -> Option<(Instr, nat)> { dec_sse_at(bs, p, n) }

pub fn dec_sse_x(s: &[u8], p: Pfx, n: usize) -> (r: Option<(Instr, usize)>)
    requires n < s@.len(),
    ensures r matches Some((i, l)) ==> dec_sse(s@, p, n as nat) == Some((i, l as nat)) && n < l <= s@.len(),
{
    dec_sse_at_x(s, p, n)
}

pub open spec fn set_xmm(s: MState, x: u8, v: u128) -> MState { MState { xmm: s.xmm.update(x as int, v), ..s } }

/// A 128-bit source: an XMM register, or a memory operand, 16-byte aligned when `aligned` (SDM Vol. 1 §10.4.1.2 and
/// Vol. 2 §2.4: a legacy-SSE 128-bit memory operand that is not aligned is #GP, except in MOVUPS, MOVUPD, MOVDQU).
pub open spec fn sse_src128(s: MState, o: Opnd, aligned: bool) -> Option<(u128, Seq<Leak>)> {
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

/// `d` with its low `n` bytes replaced by `v`, `v` below 2^(8n).
pub open spec fn low_merge(d: u128, n: nat, v: nat) -> u128 { (d as nat - d as nat % pow2(8 * n) + v) as u128 }

/// MOVD/MOVQ (`n` = 4/8; SDM Vol. 2 "MOVD/MOVQ—Move Doubleword/Move Quadword", "MOVQ—Move Quadword"): into an XMM
/// register, zero-extended, from a GPR, XMM register or memory, or out of one to a GPR or memory.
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

/// MOVAPS/MOVDQA (`aligned`) and MOVUPS/MOVDQU/MOVUPD (SDM Vol. 2 "MOVAPS—Move Aligned Packed Single Precision
/// Floating-Point Values", "MOVDQA—Move Aligned Packed Integer Values", "MOVUPS—Move Unaligned Packed Single Precision
/// Floating-Point Values", "MOVDQU—Move Unaligned Packed Integer Values", "MOVUPD—Move Unaligned Packed Double Precision
/// Floating-Point Values"): 128-bit loads, stores and register moves.
pub open spec fn mov128(s: MState, dst: Opnd, src: Opnd, aligned: bool) -> Option<(MState, Seq<Leak>)> {
    match dst {
        Opnd::Xmm(x) => if x >= 16 { None } else {
            match sse_src128(s, src, aligned) { Some((v, lk)) => Some((set_xmm(s, x, v), lk)), None => None }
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

/// The scalar moves MOVSS (`n` = 4) and MOVSD (`n` = 8) (SDM Vol. 2 "MOVSS—Move or Merge Scalar Single Precision
/// Floating-Point Value", "MOVSD—Move or Merge Scalar Double Precision Floating-Point Value"): from memory zero-extends,
/// register to register keeps the upper bytes, to memory stores the low `n`. No alignment.
pub open spec fn mov_scalar(s: MState, dst: Opnd, src: Opnd, n: nat) -> Option<(MState, Seq<Leak>)> {
    match (dst, src) {
        (Opnd::Xmm(x), Opnd::Xmm(y)) => if x < 16 && y < 16 {
            Some((set_xmm(s, x, low_merge(s.xmm[x as int], n, xlow(s, y, n))), seq![]))
        } else { None },
        (Opnd::Xmm(x), Opnd::Mem(m)) => {
            let a = ea(s, m, s.rip);
            if x >= 16 { None } else {
                match read_mem(s, a, n) { Some(v) => Some((set_xmm(s, x, v as u128), seq![Leak::Rd(a, n)])), None => None }
            }
        },
        (Opnd::Mem(m), Opnd::Xmm(y)) => {
            let a = ea(s, m, s.rip);
            if y >= 16 { None } else {
                match write_mem(s, a, n, xlow(s, y, n)) { Some(s2) => Some((s2, seq![Leak::Wr(a, n)])), None => None }
            }
        },
        _ => None,
    }
}

/// MOVLPS (SDM Vol. 2 "MOVLPS—Move Low Packed Single Precision Floating-Point Values"): `xmm, m64` replaces the low
/// quadword and keeps the upper one, `m64, xmm` stores the low quadword. No alignment; no register form (0F 12 with
/// mod 11 is MOVHLPS).
pub open spec fn movlps(s: MState, dst: Opnd, src: Opnd) -> Option<(MState, Seq<Leak>)> {
    match (dst, src) {
        (Opnd::Xmm(x), Opnd::Mem(m)) => {
            let a = ea(s, m, s.rip);
            if x >= 16 { None } else {
                match read_mem(s, a, 8) {
                    Some(v) => Some((set_xmm(s, x, low_merge(s.xmm[x as int], 8, v)), seq![Leak::Rd(a, 8)])),
                    None => None,
                }
            }
        },
        (Opnd::Mem(m), Opnd::Xmm(y)) => mov_scalar(s, dst, src, 8),
        _ => None,
    }
}

/// Word `k` of `d` replaced by `v` below 2^16.
pub open spec fn ins_word(d: u128, k: nat, v: nat) -> u128 {
    (d as nat - lane(d, 16, k) * pow2(16 * k) + v * pow2(16 * k)) as u128
}

/// PINSRW xmm, r32/m16, imm8 (SDM Vol. 2 "PINSRW—Insert Word"): word `imm8 mod 8` of the destination replaced by the
/// low 16 bits of the source; no alignment.
pub open spec fn pinsrw(s: MState, dst: Opnd, src: Opnd, imm: u8) -> Option<(MState, Seq<Leak>)> {
    match dst {
        Opnd::Xmm(x) => if x >= 16 { None } else {
            let k = imm as nat % 8;
            let d = s.xmm[x as int];
            match src {
                Opnd::Reg(r) => Some((set_xmm(s, x, ins_word(d, k, s.gpr[gpr_index(r) as int] as nat % 0x1_0000)), seq![])),
                Opnd::Mem(m) => {
                    let a = ea(s, m, s.rip);
                    match read_mem(s, a, 2) { Some(v) => Some((set_xmm(s, x, ins_word(d, k, v)), seq![Leak::Rd(a, 2)])), None => None }
                },
                _ => None,
            }
        },
        _ => None,
    }
}

/// PMOVMSKB, MOVMSKPS and PEXTRW: a GPR gets, as a 32-bit write, a value read from an XMM register.
pub open spec fn xmm_to_gpr(s: MState, dst: Opnd, src: Opnd, f: spec_fn(u128) -> u64) -> Option<(MState, Seq<Leak>)> {
    match (dst, src) {
        (Opnd::Reg(_), Opnd::Xmm(y)) => if y < 16 { write_opnd(s, dst, Width::W4, f(s.xmm[y as int]), s.rip) } else { None },
        _ => None,
    }
}

/// The effect of `i` on `s`, whose `rip` is already the next instruction's address, and its `Rd`/`Wr` events in
/// order; `fs` is the FS base. `None` is a fault, an undefined value read, or an `i` of another group. No row touches
/// the flags.
pub open spec fn exec_sse(fs: u64, i: Instr, s: MState) -> Option<(MState, Seq<Leak>)> {
    match i {
        Instr::Sse { op, ps, dst, src, imm } => match op {
            Sse::Movd => mov_gx(s, dst, src, 4),
            Sse::Movq => mov_gx(s, dst, src, 8),
            Sse::Movaps | Sse::Movdqa => mov128(s, dst, src, true),
            Sse::Movups | Sse::Movdqu | Sse::Movupd => mov128(s, dst, src, false),
            Sse::Movss => mov_scalar(s, dst, src, 4),
            Sse::Movsd => mov_scalar(s, dst, src, 8),
            Sse::Movlps => movlps(s, dst, src),
            Sse::Pinsrw => pinsrw(s, dst, src, imm),
            // "PMOVMSKB—Move Byte Mask"
            Sse::Pmovmskb => xmm_to_gpr(s, dst, src, |v: u128| msk(v, 8, 16) as u64),
            // "MOVMSKPS—Extract Packed Single Precision Floating-Point Sign Mask"
            Sse::Movmskps => xmm_to_gpr(s, dst, src, |v: u128| msk(v, 32, 4) as u64),
            // "PEXTRW—Extract Word": word `imm8 mod 8`, zero-extended
            Sse::Pextrw => xmm_to_gpr(s, dst, src, |v: u128| lane(v, 16, imm as nat % 8) as u64),
            // "MOVLHPS—Move Packed Single Precision Floating-Point Values Low to High": registers only
            Sse::Movlhps => match (dst, src) {
                (Opnd::Xmm(x), Opnd::Xmm(y)) => if x < 16 && y < 16 {
                    match sse_val(op, s.xmm[x as int], s.xmm[y as int], imm) {
                        Some(v) => Some((set_xmm(s, x, v), seq![])),
                        None => None,
                    }
                } else { None },
                _ => None,
            },
            Sse::PsImm => match dst {
                Opnd::Xmm(x) => if x < 16 {
                    match ps_val(ps, s.xmm[x as int], imm as nat) { Some(v) => Some((set_xmm(s, x, v), seq![])), None => None }
                } else { None },
                _ => None,
            },
            // the two-operand rows, `xmm, xmm/m128`
            _ => match dst {
                Opnd::Xmm(x) => if x < 16 {
                    match sse_src128(s, src, true) {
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

// ---- exec ----

fn set_xmm_x(s: &mut XState, x: u8, v: u128)
    requires old(s).wf(), x < 16,
    ensures final(s).wf(), final(s)@ == set_xmm(old(s)@, x, v),
{
    s.xmm[x as usize] = v;
}

fn sse_src128_x(s: &XState, o: Opnd, aligned: bool) -> (r: Option<u128>)
    requires s.wf(),
    ensures match sse_src128(s@, o, aligned) { Some((v, _)) => r == Some(v), None => r is None },
{
    match o {
        Opnd::Xmm(y) => if y < 16 { Some(s.xmm[y as usize]) } else { None },
        Opnd::Mem(m) => {
            let a = Ops::ea_x(s, m, s.rip);
            if aligned && a % 16 != 0 { None } else { Ops::read_mem_x(s, a, 16) }
        },
        _ => None,
    }
}

/// `v`'s low `n` bytes.
fn low_x(v: u128, n: usize) -> (r: u128)
    requires n == 4 || n == 8,
    ensures r == v as nat % pow2(8 * (n as nat)), r < pow2(8 * (n as nat)), r <= u64::MAX,
{
    proof { lemma2_to64(); }
    if n == 4 { v % 0x1_0000_0000 } else { v % 0x1_0000_0000_0000_0000 }
}

fn low_merge_x(d: u128, n: usize, v: u128) -> (r: u128)
    requires n == 4 || n == 8, v < pow2(8 * (n as nat)),
    ensures r == low_merge(d, n as nat, v as nat),
{
    let low = low_x(d, n);
    proof {
        lemma2_to64();
        let p = pow2(8 * (n as nat)) as int;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(d as int, p);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(u128::MAX as int, p);
        assert(u128::MAX as int % p == p - 1);
        let q = d as int / p;
        let t = u128::MAX as int / p;
        vstd::arithmetic::div_mod::lemma_div_is_ordered(d as int, u128::MAX as int, p);
        assert(p * q <= p * t) by (nonlinear_arith) requires q <= t, p > 0;
    }
    d - low + v
}

/// The bytes at `a` as `read_mem_x` gives them, with their bound.
fn load_x(s: &XState, a: u64, n: usize) -> (r: Option<u128>)
    requires s.wf(), n <= 16,
    ensures
        match read_mem(s@, a, n as nat) { Some(v) => r is Some && r->Some_0 == v, None => r is None },
        r matches Some(v) ==> v < pow2(8 * (n as nat)),
{
    proof { lemma_le_bound(s@.mem, a, n as nat); }
    Ops::read_mem_x(s, a, n)
}

fn mov_gx_x(s: &mut XState, dst: Opnd, src: Opnd, n: usize) -> (r: bool)
    requires old(s).wf(), n == 4 || n == 8,
    ensures
        final(s).wf(),
        match mov_gx(old(s)@, dst, src, n as nat) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    match dst {
        Opnd::Xmm(x) => {
            if x >= 16 {
                return false;
            }
            let v = match src {
                Opnd::Xmm(y) => if y < 16 { low_x(s.xmm[y as usize], n) } else { return false },
                Opnd::Reg(g) => low_x(s.gpr[Ops::gpr_index_x(g)] as u128, n),
                Opnd::Mem(m) => {
                    let a = Ops::ea_x(s, m, s.rip);
                    match load_x(s, a, n) { Some(v) => v, None => return false }
                },
                _ => return false,
            };
            set_xmm_x(s, x, v);
            true
        },
        _ => match src {
            Opnd::Xmm(y) => if y < 16 {
                let v = low_x(s.xmm[y as usize], n) as u64;
                let next = s.rip;
                Ops::write_opnd_x(s, dst, if n == 4 { Width::W4 } else { Width::W8 }, v, next)
            } else { false },
            _ => false,
        },
    }
}

fn mov128_x(s: &mut XState, dst: Opnd, src: Opnd, aligned: bool) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match mov128(old(s)@, dst, src, aligned) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    match dst {
        Opnd::Xmm(x) => {
            if x >= 16 {
                return false;
            }
            match sse_src128_x(s, src, aligned) {
                Some(v) => { set_xmm_x(s, x, v); true },
                None => false,
            }
        },
        Opnd::Mem(m) => match src {
            Opnd::Xmm(y) => {
                let a = Ops::ea_x(s, m, s.rip);
                if y >= 16 || (aligned && a % 16 != 0) {
                    false
                } else {
                    let v = s.xmm[y as usize];
                    Ops::write_mem_x(s, a, 16, v)
                }
            },
            _ => false,
        },
        _ => false,
    }
}

fn mov_scalar_x(s: &mut XState, dst: Opnd, src: Opnd, n: usize) -> (r: bool)
    requires old(s).wf(), n == 4 || n == 8,
    ensures
        final(s).wf(),
        match mov_scalar(old(s)@, dst, src, n as nat) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    match (dst, src) {
        (Opnd::Xmm(x), Opnd::Xmm(y)) => if x < 16 && y < 16 {
            let v = low_x(s.xmm[y as usize], n);
            let w = low_merge_x(s.xmm[x as usize], n, v);
            set_xmm_x(s, x, w);
            true
        } else { false },
        (Opnd::Xmm(x), Opnd::Mem(m)) => {
            let a = Ops::ea_x(s, m, s.rip);
            if x >= 16 {
                return false;
            }
            match load_x(s, a, n) {
                Some(v) => { set_xmm_x(s, x, v); true },
                None => false,
            }
        },
        (Opnd::Mem(m), Opnd::Xmm(y)) => {
            let a = Ops::ea_x(s, m, s.rip);
            if y >= 16 {
                return false;
            }
            let v = low_x(s.xmm[y as usize], n);
            Ops::write_mem_x(s, a, n, v)
        },
        _ => false,
    }
}

fn movlps_x(s: &mut XState, dst: Opnd, src: Opnd) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match movlps(old(s)@, dst, src) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    match (dst, src) {
        (Opnd::Xmm(x), Opnd::Mem(m)) => {
            let a = Ops::ea_x(s, m, s.rip);
            if x >= 16 {
                return false;
            }
            match load_x(s, a, 8) {
                Some(v) => {
                    let w = low_merge_x(s.xmm[x as usize], 8, v);
                    set_xmm_x(s, x, w);
                    true
                },
                None => false,
            }
        },
        (Opnd::Mem(_), Opnd::Xmm(_)) => mov_scalar_x(s, dst, src, 8),
        _ => false,
    }
}

fn ins_word_x(d: u128, k: u32, v: u128) -> (r: u128)
    requires k < 8, v < 0x1_0000,
    ensures r == ins_word(d, k as nat, v as nat),
{
    let old_w = lane_x(d, 16, k) as u128;
    proof {
        lemma2_to64();
        lemma_word_split(d, k as nat, v as nat);
    }
    let p = pow2_x(16 * k);
    assert(old_w * p <= d) by (nonlinear_arith)
        requires old_w as int == lane(d, 16, k as nat), p == pow2(16 * (k as nat)), lane(d, 16, k as nat) * pow2(16 * (k as nat)) <= d;
    assert(d - old_w * p + v * p <= u128::MAX);
    d - old_w * p + v * p
}

/// Word `k` of `d` in place is at most `d`, and replacing it stays in 128 bits.
proof fn lemma_word_split(d: u128, k: nat, v: nat)
    requires k < 8, v < 0x1_0000,
    ensures
        lane(d, 16, k) * pow2(16 * k) <= d,
        d - lane(d, 16, k) * pow2(16 * k) + v * pow2(16 * k) <= u128::MAX,
{
    lemma2_to64();
    let p = pow2(16 * k) as int;
    lemma_pow2_pos(16 * k);
    // d = hi * 2^16 * p + w * p + lo, and hi < h = 2^(128 - 16 (k + 1))
    let e = (112 - 16 * k) as nat;
    lemma_pow2_adds(16 * k, 16);
    lemma_pow2_adds(16 * k + 16, e);
    lemma_pow2_adds(64, 64);
    lemma_pow2_pos(e);
    let h = pow2(e) as int;
    let x = d as int;
    let q = x / p;
    let lo = x % p;
    let w = q % 0x1_0000;
    let hi = q / 0x1_0000;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x, p);
    vstd::arithmetic::div_mod::lemma_mod_bound(x, p);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(q, 0x1_0000);
    vstd::arithmetic::div_mod::lemma_div_pos_is_pos(x, p);
    assert(lane(d, 16, k) == w);
    assert(w * p <= x) by (nonlinear_arith)
        requires x == p * q + lo, lo >= 0, q == 0x1_0000 * hi + w, hi >= 0, w >= 0, p > 0;
    assert(p * 0x1_0000 * h == pow2(128));
    assert(hi < h) by (nonlinear_arith)
        requires x < p * 0x1_0000 * h, x == p * q + lo, lo >= 0, q == 0x1_0000 * hi + w, w >= 0, p > 0, h > 0;
    assert(x - w * p + v * p <= p * 0x1_0000 * h - 1) by (nonlinear_arith)
        requires x == p * q + lo, lo < p, q == 0x1_0000 * hi + w, hi <= h - 1, 0 <= v < 0x1_0000, p > 0;
}

fn pinsrw_x(s: &mut XState, dst: Opnd, src: Opnd, imm: u8) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match pinsrw(old(s)@, dst, src, imm) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    match dst {
        Opnd::Xmm(x) => {
            if x >= 16 {
                return false;
            }
            let v: u128 = match src {
                Opnd::Reg(g) => s.gpr[Ops::gpr_index_x(g)] as u128 % 0x1_0000,
                Opnd::Mem(m) => {
                    let a = Ops::ea_x(s, m, s.rip);
                    proof { lemma2_to64(); }
                    match load_x(s, a, 2) { Some(v) => v, None => return false }
                },
                _ => return false,
            };
            let w = ins_word_x(s.xmm[x as usize], (imm % 8) as u32, v);
            set_xmm_x(s, x, w);
            true
        },
        _ => false,
    }
}

/// The `xmm_to_gpr` rows: `op` is PMOVMSKB, MOVMSKPS or PEXTRW.
fn xmm_to_gpr_x(s: &mut XState, op: Sse, dst: Opnd, src: Opnd, imm: u8) -> (r: bool)
    requires old(s).wf(), op is Pmovmskb || op is Movmskps || op is Pextrw,
    ensures
        final(s).wf(),
        match exec_sse(0, Instr::Sse { op, ps: PsKind::Slldq, dst, src, imm }, old(s)@) {
            Some((s2, _)) => r && final(s)@ == s2,
            None => !r,
        },
{
    match (dst, src) {
        (Opnd::Reg(_), Opnd::Xmm(y)) => if y < 16 {
            let x = s.xmm[y as usize];
            let v = match op {
                Sse::Pmovmskb => msk_x(x, 8),
                Sse::Movmskps => msk_x(x, 32),
                _ => lane_x(x, 16, (imm % 8) as u32),
            };
            let next = s.rip;
            Ops::write_opnd_x(s, dst, Width::W4, v, next)
        } else { false },
        _ => false,
    }
}

/// `exec_sse` run on a concrete state: what the differential test compares with the CPU.
pub fn exec_sse_x(fs: u64, i: &Instr, s: &mut XState) -> (r: bool)
    requires old(s).wf(),
    ensures
        final(s).wf(),
        match exec_sse(fs, *i, old(s)@) { Some((s2, _)) => r && final(s)@ == s2, None => !r },
{
    let (op, ps, dst, src, imm) = match *i {
        Instr::Sse { op, ps, dst, src, imm } => (op, ps, dst, src, imm),
        _ => return false,
    };
    match op {
        Sse::Movd => mov_gx_x(s, dst, src, 4),
        Sse::Movq => mov_gx_x(s, dst, src, 8),
        Sse::Movaps | Sse::Movdqa => mov128_x(s, dst, src, true),
        Sse::Movups | Sse::Movdqu | Sse::Movupd => mov128_x(s, dst, src, false),
        Sse::Movss => mov_scalar_x(s, dst, src, 4),
        Sse::Movsd => mov_scalar_x(s, dst, src, 8),
        Sse::Movlps => movlps_x(s, dst, src),
        Sse::Pinsrw => pinsrw_x(s, dst, src, imm),
        Sse::Pmovmskb | Sse::Movmskps | Sse::Pextrw => xmm_to_gpr_x(s, op, dst, src, imm),
        Sse::Movlhps => match (dst, src) {
            (Opnd::Xmm(x), Opnd::Xmm(y)) => if x < 16 && y < 16 {
                match sse_val_x(op, s.xmm[x as usize], s.xmm[y as usize], imm) {
                    Some(v) => { set_xmm_x(s, x, v); true },
                    None => false,
                }
            } else { false },
            _ => false,
        },
        Sse::PsImm => match dst {
            Opnd::Xmm(x) => if x < 16 {
                match ps_val_x(ps, s.xmm[x as usize], imm) {
                    Some(v) => { set_xmm_x(s, x, v); true },
                    None => false,
                }
            } else { false },
            _ => false,
        },
        _ => match dst {
            Opnd::Xmm(x) => if x < 16 {
                match sse_src128_x(s, src, true) {
                    None => false,
                    Some(sv) => match sse_val_x(op, s.xmm[x as usize], sv, imm) {
                        Some(v) => { set_xmm_x(s, x, v); true },
                        None => false,
                    },
                }
            } else { false },
            _ => false,
        },
    }
}

// ---- witnesses ----

/// SDM witnesses on states: PMOVMSKB collects the byte sign bits into the low 16 bits and zeroes the rest; a 16-byte
/// MOVDQA load from an address not 16-byte aligned faults (#GP), while MOVDQU from the same mapped address succeeds and
/// leaks `Rd(address, 16)`; MOVHLPS is not in the group, and MOVLPS has no register form.
proof fn witness_sse_state(fs: u64, s: MState, r: Gpr, m: Mem)
    ensures
        (s.gpr.len() == 16 && s.xmm.len() == 16 && s.xmm[3] == 0x80000000000000000000000000000081u128) ==> (
            exec_sse(fs, Instr::Sse { op: Sse::Pmovmskb, ps: PsKind::Sll(2), dst: Opnd::Reg(r), src: Opnd::Xmm(3), imm: 0 }, s)
            matches Some((s2, ev)) && s2.gpr[gpr_index(r) as int] == 0x8001u64 && ev.len() == 0),
        ea(s, m, s.rip) % 16 != 0 ==> exec_sse(fs, Instr::Sse { op: Sse::Movdqa, ps: PsKind::Sll(2), dst: Opnd::Xmm(0),
            src: Opnd::Mem(m), imm: 0 }, s) is None,
        (s.xmm.len() == 16 && mapped(s, ea(s, m, s.rip), 16)) ==> (
            exec_sse(fs, Instr::Sse { op: Sse::Movdqu, ps: PsKind::Sll(2), dst: Opnd::Xmm(0), src: Opnd::Mem(m), imm: 0 }, s)
            matches Some((_, ev)) && ev == seq![Leak::Rd(ea(s, m, s.rip), 16)]),
        exec_sse(fs, Instr::Sse { op: Sse::Movlps, ps: PsKind::Sll(2), dst: Opnd::Xmm(0), src: Opnd::Xmm(1), imm: 0 }, s) is None,
{
    assert(msk(0x80000000000000000000000000000081u128, 8, 16) == 0x8001) by {
        reveal(vstd::arithmetic::power::pow);
        assert(msk(0x80000000000000000000000000000081u128, 8, 16) == 0x8001) by (compute_only);
    }
}

} // verus!

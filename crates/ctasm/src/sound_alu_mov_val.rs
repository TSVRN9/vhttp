//! B3b's value layer: what an abstract ALU/MOV result says about the concrete one, one run (`val_ok`) and two (public
//! lanes, public flags), over the byte lemmas they need. The kernels in `sound_alu_mov` call these.
#[cfg(verus_keep_ghost)]
use crate::elf::byte_of;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::{add_range, add_val, sub_range, sub_val};
#[cfg(verus_keep_ghost)]
use crate::judge_post::{alu_abs, alu_fl, and_val, fl_arith, fl_logic, ft, known, nz8, pow2_8, sext, smear, uhi, xor_hi};
#[cfg(verus_keep_ghost)]
use crate::sem_alu::{alu_flags, alu_val};
#[cfg(verus_keep_ghost)]
use crate::seed::{pow256, wrap};
#[cfg(verus_keep_ghost)]
use crate::sem_core::{flags_add, flags_logic, flags_sub, pf_of, sx, wmod};
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_bytes::{
    lemma_bit8_or, lemma_bit8_wmask, lemma_byte_trunc, lemma_lanes_low, lemma_pfx_bit, lemma_trunc_lanes, lemma_wmod_pow, lemma_wrap_low,
};
#[cfg(verus_keep_ghost)]
use crate::sound_lane::{lemma_bit8_mk8, lemma_byte_mod, lemma_pow256_pos};
#[cfg(verus_keep_ghost)]
use crate::sound_val::{lemma_add_val, lemma_delta, lemma_ff, lemma_lt_add, lemma_win8, lemma_win_unsigned, lemma_win_val, lemma_wrap_add,
    lemma_wrap_m};
#[cfg(verus_keep_ghost)]
use crate::sound_lane::lemma_wrap_id;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{lemma_add_mod_noop, lemma_mod_add_multiples_vanish, lemma_mod_bound, lemma_mod_mod, lemma_mod_sub_multiples_vanish, lemma_small_mod, lemma_sub_mod_noop};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma_pow2_adds};
use vstd::prelude::*;

verus! {

/// A public `w`-wide value is the same in both runs.
pub proof fn lemma_pub_eq_alu_mov(m: u8, w: Width, x1: u64, x2: u64)
    requires w != Width::W16, lanes_eq(m, x1, x2), m & wmask(w) == 0u8, (x1 as nat) < wmod(w), (x2 as nat) < wmod(w),
    ensures x1 == x2,
{
    lemma_wmod_pow(w);
    let n = width_bytes(w);
    assert forall|i: int| 0 <= i <= n - 1 implies !#[trigger] bit8(m, i) by {
        lemma_bit8_wmask(m, w, i);
        let k = i as u8;
        assert(k < 8 ==> (0u8 >> k) & 1u8 != 1u8) by (bit_vector);
        assert(bit8(m & wmask(w), i) == bit8(0u8, i));
    }
    lemma_lanes_low(m, x1, x2, n - 1);
    lemma_small_mod(x1 as nat, wmod(w));
    lemma_small_mod(x2 as nat, wmod(w));
}

/// A `w`-wide reading of a public register has no secret lane.
pub proof fn lemma_trunc_sec_alu_mov(w: Width, v: AbsVal)
    requires v.sec & wmask(w) == 0u8,
    ensures trunc(w, v).sec & wmask(w) == 0u8,
{
    lemma_and_idem_alu_mov(v.sec, wmask(w));
}

pub proof fn lemma_and_idem_alu_mov(m: u8, k: u8)
    ensures (m & k) & k == m & k,
{
    assert((m & k) & k == m & k) by (bit_vector);
}

/// Byte `j` of a word as a quotient and remainder by constants.
pub proof fn lemma_byte_div_alu_mov(z: u64, j: int)
    requires 0 <= j < 8,
    ensures byte_of(z as int, j) as u64 == if j == 0 { z % 0x100 } else if j == 1 { (z / 0x100) % 0x100 }
        else if j == 2 { (z / 0x1_0000) % 0x100 } else if j == 3 { (z / 0x100_0000) % 0x100 }
        else if j == 4 { (z / 0x1_0000_0000) % 0x100 } else if j == 5 { (z / 0x100_0000_0000) % 0x100 }
        else if j == 6 { (z / 0x1_0000_0000_0000) % 0x100 } else { (z / 0x100_0000_0000_0000) % 0x100 },
{
    reveal_with_fuel(pow256, 9);
}

/// The sign of a `w`-wide value is the top bit of its top byte.
pub proof fn lemma_msb_byte_alu_mov(w: Width, x: u64)
    requires w != Width::W16, (x as nat) < wmod(w),
    ensures crate::sem_core::msb(w, x as nat) == (byte_of(x as int, width_bytes(w) - 1) >= 128u8),
{
    lemma_byte_div_alu_mov(x, width_bytes(w) - 1);
    match w {
        Width::W1 => { assert(x < 0x100u64 ==> ((x >= 0x80u64) == ((x % 0x100u64) >= 128u64))) by (bit_vector); },
        Width::W2 => { assert(x < 0x1_0000u64 ==> ((x >= 0x8000u64) == (((x / 0x100u64) % 0x100u64) >= 128u64))) by (bit_vector); },
        Width::W4 => { assert(x < 0x1_0000_0000u64 ==> ((x >= 0x8000_0000u64) == (((x / 0x100_0000u64) % 0x100u64) >= 128u64))) by (bit_vector); },
        Width::W8 => { assert((x >= 0x8000_0000_0000_0000u64) == (((x / 0x100_0000_0000_0000u64) % 0x100u64) >= 128u64)) by (bit_vector); },
        Width::W16 => {},
    }
}

/// The sign-extended word's bytes: the value's below the width, all sign above it.
pub proof fn lemma_sext_byte_alu_mov(w: Width, x: u64, j: int)
    requires w == Width::W1 || w == Width::W2 || w == Width::W4, (x as nat) < wmod(w), 0 <= j < 8,
    ensures
        byte_of(wrap(sx(w, x as nat)) as int, j) == if j < width_bytes(w) { byte_of(x as int, j) }
            else if crate::sem_core::msb(w, x as nat) { 0xffu8 } else { 0u8 },
{
    match w {
        Width::W1 => lemma_sext_byte1_alu_mov(w, x, j),
        Width::W2 => lemma_sext_byte2_alu_mov(w, x, j),
        _ => lemma_sext_byte4_alu_mov(w, x, j),
    }
}

/// `lemma_sext_byte_alu_mov` at width W1.
#[verifier::spinoff_prover]
proof fn lemma_sext_byte1_alu_mov(w: Width, x: u64, j: int)
    requires w == Width::W1, (x as nat) < wmod(w), 0 <= j < 8,
    ensures
        byte_of(wrap(sx(w, x as nat)) as int, j) == if j < width_bytes(w) { byte_of(x as int, j) }
            else if crate::sem_core::msb(w, x as nat) { 0xffu8 } else { 0u8 },
{
    let z = wrap(sx(w, x as nat));
    lemma_byte_div_alu_mov(z, j);
    lemma_byte_div_alu_mov(x, j);
    lemma_wmod_pow(w);
        if x >= 0x80 {
            assert(z as int == x as int + 0xffff_ffff_ffff_ff00int);
            assert(x < 0x100 ==> (x | 0xffff_ffff_ffff_ff00) == ((x + 0xffff_ffff_ffff_ff00) as u64)) by (bit_vector);
            assert(z == (x | 0xffff_ffff_ffff_ff00));
            assert(x < 0x100 ==> (((x | 0xffff_ffff_ffff_ff00) / 0x1) % 0x100) == ((x / 0x1) % 0x100)) by (bit_vector);
            assert(x < 0x100 ==> (((x | 0xffff_ffff_ffff_ff00) / 0x100) % 0x100) == 0xff) by (bit_vector);
            assert(x < 0x100 ==> (((x | 0xffff_ffff_ffff_ff00) / 0x1_0000) % 0x100) == 0xff) by (bit_vector);
            assert(x < 0x100 ==> (((x | 0xffff_ffff_ffff_ff00) / 0x100_0000) % 0x100) == 0xff) by (bit_vector);
            assert(x < 0x100 ==> (((x | 0xffff_ffff_ffff_ff00) / 0x1_0000_0000) % 0x100) == 0xff) by (bit_vector);
            assert(x < 0x100 ==> (((x | 0xffff_ffff_ffff_ff00) / 0x100_0000_0000) % 0x100) == 0xff) by (bit_vector);
            assert(x < 0x100 ==> (((x | 0xffff_ffff_ffff_ff00) / 0x1_0000_0000_0000) % 0x100) == 0xff) by (bit_vector);
            assert(x < 0x100 ==> (((x | 0xffff_ffff_ffff_ff00) / 0x100_0000_0000_0000) % 0x100) == 0xff) by (bit_vector);
        } else {
            assert(z == x);
            assert(x < 0x80 ==> ((x / 0x100) % 0x100) == 0) by (bit_vector);
            assert(x < 0x80 ==> ((x / 0x1_0000) % 0x100) == 0) by (bit_vector);
            assert(x < 0x80 ==> ((x / 0x100_0000) % 0x100) == 0) by (bit_vector);
            assert(x < 0x80 ==> ((x / 0x1_0000_0000) % 0x100) == 0) by (bit_vector);
            assert(x < 0x80 ==> ((x / 0x100_0000_0000) % 0x100) == 0) by (bit_vector);
            assert(x < 0x80 ==> ((x / 0x1_0000_0000_0000) % 0x100) == 0) by (bit_vector);
            assert(x < 0x80 ==> ((x / 0x100_0000_0000_0000) % 0x100) == 0) by (bit_vector);
        }
}

/// `lemma_sext_byte_alu_mov` at width W2.
#[verifier::spinoff_prover]
proof fn lemma_sext_byte2_alu_mov(w: Width, x: u64, j: int)
    requires w == Width::W2, (x as nat) < wmod(w), 0 <= j < 8,
    ensures
        byte_of(wrap(sx(w, x as nat)) as int, j) == if j < width_bytes(w) { byte_of(x as int, j) }
            else if crate::sem_core::msb(w, x as nat) { 0xffu8 } else { 0u8 },
{
    let z = wrap(sx(w, x as nat));
    lemma_byte_div_alu_mov(z, j);
    lemma_byte_div_alu_mov(x, j);
    lemma_wmod_pow(w);
        if x >= 0x8000 {
            assert(z as int == x as int + 0xffff_ffff_ffff_0000int);
            assert(x < 0x1_0000 ==> (x | 0xffff_ffff_ffff_0000) == ((x + 0xffff_ffff_ffff_0000) as u64)) by (bit_vector);
            assert(z == (x | 0xffff_ffff_ffff_0000));
            assert(x < 0x1_0000 ==> (((x | 0xffff_ffff_ffff_0000) / 0x1) % 0x100) == ((x / 0x1) % 0x100)) by (bit_vector);
            assert(x < 0x1_0000 ==> (((x | 0xffff_ffff_ffff_0000) / 0x100) % 0x100) == ((x / 0x100) % 0x100)) by (bit_vector);
            assert(x < 0x1_0000 ==> (((x | 0xffff_ffff_ffff_0000) / 0x1_0000) % 0x100) == 0xff) by (bit_vector);
            assert(x < 0x1_0000 ==> (((x | 0xffff_ffff_ffff_0000) / 0x100_0000) % 0x100) == 0xff) by (bit_vector);
            assert(x < 0x1_0000 ==> (((x | 0xffff_ffff_ffff_0000) / 0x1_0000_0000) % 0x100) == 0xff) by (bit_vector);
            assert(x < 0x1_0000 ==> (((x | 0xffff_ffff_ffff_0000) / 0x100_0000_0000) % 0x100) == 0xff) by (bit_vector);
            assert(x < 0x1_0000 ==> (((x | 0xffff_ffff_ffff_0000) / 0x1_0000_0000_0000) % 0x100) == 0xff) by (bit_vector);
            assert(x < 0x1_0000 ==> (((x | 0xffff_ffff_ffff_0000) / 0x100_0000_0000_0000) % 0x100) == 0xff) by (bit_vector);
        } else {
            assert(z == x);
            assert(x < 0x8000 ==> ((x / 0x1_0000) % 0x100) == 0) by (bit_vector);
            assert(x < 0x8000 ==> ((x / 0x100_0000) % 0x100) == 0) by (bit_vector);
            assert(x < 0x8000 ==> ((x / 0x1_0000_0000) % 0x100) == 0) by (bit_vector);
            assert(x < 0x8000 ==> ((x / 0x100_0000_0000) % 0x100) == 0) by (bit_vector);
            assert(x < 0x8000 ==> ((x / 0x1_0000_0000_0000) % 0x100) == 0) by (bit_vector);
            assert(x < 0x8000 ==> ((x / 0x100_0000_0000_0000) % 0x100) == 0) by (bit_vector);
        }
}

/// `lemma_sext_byte_alu_mov` at width W4.
#[verifier::spinoff_prover]
proof fn lemma_sext_byte4_alu_mov(w: Width, x: u64, j: int)
    requires w == Width::W4, (x as nat) < wmod(w), 0 <= j < 8,
    ensures
        byte_of(wrap(sx(w, x as nat)) as int, j) == if j < width_bytes(w) { byte_of(x as int, j) }
            else if crate::sem_core::msb(w, x as nat) { 0xffu8 } else { 0u8 },
{
    let z = wrap(sx(w, x as nat));
    lemma_byte_div_alu_mov(z, j);
    lemma_byte_div_alu_mov(x, j);
    lemma_wmod_pow(w);
        if x >= 0x8000_0000 {
            assert(z as int == x as int + 0xffff_ffff_0000_0000int);
            assert(x < 0x1_0000_0000 ==> (x | 0xffff_ffff_0000_0000) == ((x + 0xffff_ffff_0000_0000) as u64)) by (bit_vector);
            assert(z == (x | 0xffff_ffff_0000_0000));
            assert(x < 0x1_0000_0000 ==> (((x | 0xffff_ffff_0000_0000) / 0x1) % 0x100) == ((x / 0x1) % 0x100)) by (bit_vector);
            assert(x < 0x1_0000_0000 ==> (((x | 0xffff_ffff_0000_0000) / 0x100) % 0x100) == ((x / 0x100) % 0x100)) by (bit_vector);
            assert(x < 0x1_0000_0000 ==> (((x | 0xffff_ffff_0000_0000) / 0x1_0000) % 0x100) == ((x / 0x1_0000) % 0x100)) by (bit_vector);
            assert(x < 0x1_0000_0000 ==> (((x | 0xffff_ffff_0000_0000) / 0x100_0000) % 0x100) == ((x / 0x100_0000) % 0x100)) by (bit_vector);
            assert(x < 0x1_0000_0000 ==> (((x | 0xffff_ffff_0000_0000) / 0x1_0000_0000) % 0x100) == 0xff) by (bit_vector);
            assert(x < 0x1_0000_0000 ==> (((x | 0xffff_ffff_0000_0000) / 0x100_0000_0000) % 0x100) == 0xff) by (bit_vector);
            assert(x < 0x1_0000_0000 ==> (((x | 0xffff_ffff_0000_0000) / 0x1_0000_0000_0000) % 0x100) == 0xff) by (bit_vector);
            assert(x < 0x1_0000_0000 ==> (((x | 0xffff_ffff_0000_0000) / 0x100_0000_0000_0000) % 0x100) == 0xff) by (bit_vector);
        } else {
            assert(z == x);
            assert(x < 0x8000_0000 ==> ((x / 0x1_0000_0000) % 0x100) == 0) by (bit_vector);
            assert(x < 0x8000_0000 ==> ((x / 0x100_0000_0000) % 0x100) == 0) by (bit_vector);
            assert(x < 0x8000_0000 ==> ((x / 0x1_0000_0000_0000) % 0x100) == 0) by (bit_vector);
            assert(x < 0x8000_0000 ==> ((x / 0x100_0000_0000_0000) % 0x100) == 0) by (bit_vector);
        }
}

/// A source width `sext` is sound for.
pub open spec fn narrow_alu_mov(w: Width) -> bool { w == Width::W1 || w == Width::W2 || w == Width::W4 }

/// `sext` describes the sign extension of a narrow number.
pub proof fn lemma_sext_val_alu_mov(f: Frame, w: Width, v: AbsVal, x: u64)
    requires narrow_alu_mov(w), v.kind is Num, val_ok(f, v, x), (x as nat) < wmod(w),
    ensures val_ok(f, sext(w, v), wrap(sx(w, x as nat))),
{
    lemma_wmod_pow(w);
    if 0 <= v.range.lo && v.range.hi < wmod(w) / 2 {
        assert((x as nat) < wmod(w) / 2);
        lemma_small_mod(x as nat, wmod(w));
        assert(sx(w, x as nat) == x as int);
        assert(wrap(sx(w, x as nat)) == x);
    }
}

/// Lane `j` of `!wmask(w)` is set iff `j` is at or above the width.
pub proof fn lemma_bit8_notmask_alu_mov(w: Width, j: int)
    requires w != Width::W16, 0 <= j < 8,
    ensures bit8(!wmask(w), j) == (j >= width_bytes(w)),
{
    let k = j as u8;
    lemma_bit8_not_alu_mov(wmask(w), j);
    match w {
        Width::W1 => { assert(k < 8 ==> (((0x01u8 >> k) & 1u8 == 1u8) == (k < 1))) by (bit_vector); },
        Width::W2 => { assert(k < 8 ==> (((0x03u8 >> k) & 1u8 == 1u8) == (k < 2))) by (bit_vector); },
        Width::W4 => { assert(k < 8 ==> (((0x0fu8 >> k) & 1u8 == 1u8) == (k < 4))) by (bit_vector); },
        Width::W8 => { assert(k < 8 ==> (((0xffu8 >> k) & 1u8 == 1u8) == (k < 8))) by (bit_vector); },
        Width::W16 => {},
    }
}

pub proof fn lemma_bit8_not_alu_mov(m: u8, j: int)
    requires 0 <= j < 8,
    ensures bit8(!m, j) == !bit8(m, j),
{
    let k = j as u8;
    assert(k < 8 ==> ((((!m) >> k) & 1u8 == 1u8) == !((m >> k) & 1u8 == 1u8))) by (bit_vector);
}

/// `sext`'s lanes: the value's below the width, the sign's above, secret if the sign is.
pub proof fn lemma_sext_lanes_alu_mov(w: Width, v: AbsVal, x1: u64, x2: u64)
    requires narrow_alu_mov(w), lanes_eq(v.sec, x1, x2), (x1 as nat) < wmod(w), (x2 as nat) < wmod(w),
    ensures lanes_eq(sext(w, v).sec, wrap(sx(w, x1 as nat)), wrap(sx(w, x2 as nat))),
{
    let wb = width_bytes(w);
    let sec = sext(w, v).sec;
    assert forall|j: int| #![trigger byte_of(wrap(sx(w, x1 as nat)) as int, j)] 0 <= j < 8 && !bit8(sec, j)
        implies byte_of(wrap(sx(w, x1 as nat)) as int, j) == byte_of(wrap(sx(w, x2 as nat)) as int, j) by {
        lemma_sext_byte_alu_mov(w, x1, j);
        lemma_sext_byte_alu_mov(w, x2, j);
        let ext = if bit8(v.sec, wb - 1) { !wmask(w) } else { 0u8 };
        lemma_bit8_or(v.sec, ext, j);
        lemma_bit8_notmask_alu_mov(w, j);
        assert(!bit8(v.sec, j));
        if j >= wb {
            assert(!bit8(v.sec, wb - 1));
            assert(byte_of(x1 as int, wb - 1) == byte_of(x2 as int, wb - 1));
            lemma_msb_byte_alu_mov(w, x1);
            lemma_msb_byte_alu_mov(w, x2);
        }
    }
}

// ---- one run: the value an ALU result describes ----

pub proof fn lemma_lt_mono_alu_mov(f: Frame, lt: Option<(Sym, i64)>, o: int, o2: int)
    requires lt_ok(f, lt, o), o2 <= o,
    ensures lt_ok(f, lt, o2),
{
}

/// The delta `add_range` and `sub_range` read from a `w`-wide number `y`: itself, or `y - 2^(8w)` in the upper half.
pub proof fn lemma_delta_w_alu_mov(w: Width, q: Range, y: u64) -> (d: int)
    requires w != Width::W16, (y as nat) < wmod(w), q.lo <= y <= q.hi,
    ensures ({
        let (dl, dh) = if q.lt is None { sdelta(w, q) } else { (q.lo as int, q.hi as int) };
        dl <= d <= dh
    }),
        d == y || d == y - wmod(w) as int,
        q.lt is Some ==> d == y,
{
    if q.lt is None && q.lo >= wmod(w) / 2 && q.hi < wmod(w) {
        y - wmod(w) as int
    } else {
        y as int
    }
}

/// A number plus a number, at width `w` (not 64 bits: `lemma_add_val` has those).
#[verifier::spinoff_prover]
pub proof fn lemma_add_num_w_alu_mov(f: Frame, w: Width, p: AbsVal, q: AbsVal, x: u64, y: u64, sec: u8)
    requires
        w != Width::W16, w != Width::W8, p.kind is Num, q.kind is Num, (x as nat) < wmod(w), (y as nat) < wmod(w), val_ok(f, p, x),
        val_ok(f, q, y),
    ensures val_ok(f, num(sec, add_range(w, p.range, q.range, false)), ((x as nat + y as nat) % wmod(w)) as u64),
{
    reveal(add_range);
    let m = wmod(w) as int;
    let (dl, dh) = if q.range.lt is None { sdelta(w, q.range) } else { (q.range.lo as int, q.range.hi as int) };
    if 0 <= p.range.lo && 0 <= q.range.lo && 0 <= p.range.lo + dl && p.range.hi + dh < m {
        let d = lemma_delta_w_alu_mov(w, q.range, y);
        let z = x as int + d;
        assert(0 <= z < m);
        if d == y {
            lemma_small_mod((x as nat + y as nat) as nat, wmod(w));
        } else {
            lemma_mod_add_multiples_vanish(z, m);
            lemma_small_mod(z as nat, wmod(w));
        }
        if dl == dh && (p.range.lt is Some || !(exact(p.range) && q.range.lt is Some)) {
            lemma_lt_add(f, p.range.lt, x as int, dl);
        } else if exact(p.range) && q.range.lt is Some {
            lemma_lt_add(f, q.range.lt, y as int, p.range.lo as int);
        }
    }
}

/// A number minus a number, at width `w`.
#[verifier::spinoff_prover]
pub proof fn lemma_sub_num_w_alu_mov(f: Frame, w: Width, p: AbsVal, q: AbsVal, x: u64, y: u64, sec: u8)
    requires
        w != Width::W16, p.kind is Num, q.kind is Num, (x as nat) < wmod(w), (y as nat) < wmod(w), val_ok(f, p, x), val_ok(f, q, y),
    ensures val_ok(f, num(sec, sub_range(w, p.range, q.range, false)), ((x as int - y as int) % wmod(w) as int) as u64),
{
    reveal(sub_range);
    let m = wmod(w) as int;
    let (dl, dh) = if q.range.lt is None { sdelta(w, q.range) } else { (q.range.lo as int, q.range.hi as int) };
    if w == Width::W8 {
        lemma_sub_num8_alu_mov(f, p, q, x, y, sec);
    } else if 0 <= p.range.lo && 0 <= q.range.lo && 0 <= p.range.lo - dh && p.range.hi - dl < m {
        let d = lemma_delta_w_alu_mov(w, q.range, y);
        let z = x as int - d;
        assert(0 <= z < m);
        if d == y {
            lemma_small_mod(z as nat, wmod(w));
        } else {
            lemma_mod_sub_multiples_vanish(z, m);
            lemma_small_mod(z as nat, wmod(w));
        }
        lemma_lt_add(f, p.range.lt, x as int, -dl);
        lemma_lt_mono_alu_mov(f, lt_add(p.range.lt, -dl), x as int - dl, z);
    }
}

/// A number minus a number at 64 bits: the representatives subtract (§15.2 N2).
#[verifier::spinoff_prover]
pub proof fn lemma_sub_num8_alu_mov(f: Frame, p: AbsVal, q: AbsVal, x: u64, y: u64, sec: u8)
    requires p.kind is Num, q.kind is Num, val_ok(f, p, x), val_ok(f, q, y),
    ensures val_ok(f, num(sec, sub_range(Width::W8, p.range, q.range, false)), ((x as int - y as int) % wmod(Width::W8) as int) as u64),
{
    reveal(sub_range);
    lemma_win_val(f, p, x);
    let rp = num_rep(p.range, x);
    let d = lemma_delta(f, q, y);
    let o = rp - d;
    let z = x as int - y as int;
    let mm = 0x1_0000_0000_0000_0000int;
    if o == z - mm { lemma_wrap_m(o); } else if o == z + mm { lemma_wrap_m(z); }
    assert(wrap(o) == wrap(z));
    let (dl, dh) = if q.range.lt is None { sdelta(Width::W8, q.range) } else { (q.range.lo as int, q.range.hi as int) };
    lemma_wmod_pow(Width::W8);
    lemma_lt_add(f, p.range.lt, rp, -dl);
    lemma_lt_mono_alu_mov(f, lt_add(p.range.lt, -dl), rp - dl, o);
    crate::sound_val::lemma_win8u(f, sec, exact(q.range) && 0 <= p.range.lo, p.range.lo - dh, p.range.hi - dl, lt_add(p.range.lt, -dl), o, wrap(z));
}

/// A pointer minus a number.
#[verifier::spinoff_prover]
pub proof fn lemma_sub_ptr_alu_mov(f: Frame, r: Region, p: AbsVal, q: AbsVal, x: u64, y: u64, sec: u8)
    requires p.kind == Kind::Ptr(r), val_ok(f, p, x), q.kind is Num, val_ok(f, q, y),
    ensures val_ok(f, AbsVal { sec, kind: Kind::Ptr(r), range: sub_range(Width::W8, p.range, q.range, true) }, wrap(x - y)),
{
    reveal(sub_range);
    let o = choose|o: int| #[trigger] ptr_off(f, r, o, x) && p.range.lo <= o <= p.range.hi && lt_ok(f, p.range.lt, o);
    let d = lemma_delta(f, q, y);
    let o2 = o - d;
    let z = wrap(x - y);
    lemma_wrap_add(base(f, r) + o, -(y as int));
    if d != y {
        lemma_wrap_m(base(f, r) + o - y);
    }
    assert(z == addr(f, r, o2));
    let (dl, dh) = if q.range.lt is None { sdelta(Width::W8, q.range) } else { (q.range.lo as int, q.range.hi as int) };
    let lo = p.range.lo - dh;
    let hi = p.range.hi - dl;
    if i128_min() <= lo && hi <= i128_max() {
        assert(ptr_off(f, r, o2, z));
        lemma_lt_add(f, p.range.lt, o, -dl);
        lemma_lt_mono_alu_mov(f, lt_add(p.range.lt, -dl), o - dl, o2);
    } else {
        let o3 = z as int - base(f, r);
        lemma_wrap_id(z as int);
        assert(ptr_off(f, r, o3, z));
    }
}

/// Two pointers into one region, subtracted: the offsets' difference, a window (§15.2 N2).
#[verifier::spinoff_prover]
pub proof fn lemma_sub_ptrs_alu_mov(f: Frame, r: Region, p: AbsVal, q: AbsVal, x: u64, y: u64, sec: u8)
    requires p.kind == Kind::Ptr(r), q.kind == Kind::Ptr(r), val_ok(f, p, x), val_ok(f, q, y),
    ensures val_ok(f, num(sec, win8(p.range.lo - q.range.hi, p.range.hi - q.range.lo,
        if exact(q.range) { lt_add(p.range.lt, -q.range.lo) } else { None })), wrap(x - y)),
{
    let o1 = choose|o: int| #[trigger] ptr_off(f, r, o, x) && p.range.lo <= o <= p.range.hi && lt_ok(f, p.range.lt, o);
    let o2 = choose|o: int| #[trigger] ptr_off(f, r, o, y) && q.range.lo <= o <= q.range.hi && lt_ok(f, q.range.lt, o);
    let m = 0x1_0000_0000_0000_0000int;
    let a = base(f, r) + o1;
    let b = base(f, r) + o2;
    lemma_sub_mod_noop(a, b, m);
    assert(wrap(x - y) == wrap(o1 - o2));
    if exact(q.range) {
        lemma_lt_add(f, p.range.lt, o1, -(q.range.lo as int));
    }
    lemma_win8(f, sec, p.range.lo - q.range.hi, p.range.hi - q.range.lo,
        if exact(q.range) { lt_add(p.range.lt, -q.range.lo) } else { None }, o1 - o2, wrap(x - y));
}

/// `add_val` describes the sum at width `w`.
pub proof fn lemma_add_val_w_alu_mov(f: Frame, w: Width, p: AbsVal, q: AbsVal, x: u64, y: u64)
    requires w != Width::W16, (x as nat) < wmod(w), (y as nat) < wmod(w), val_ok(f, p, x), val_ok(f, q, y),
    ensures val_ok(f, add_val(w, p, q), ((x as nat + y as nat) % wmod(w)) as u64),
{
    lemma_wmod_pow(w);
    if w == Width::W8 {
        lemma_add_val(f, p, q, x, y);
        assert(wrap(x + y) == ((x as nat + y as nat) % wmod(w)) as u64);
    } else if p.kind is Num && q.kind is Num {
        lemma_add_num_w_alu_mov(f, w, p, q, x, y, pfx8(p.sec | q.sec) & wmask(w));
    }
}

/// `sub_val` describes the difference at width `w`.
pub proof fn lemma_sub_val_w_alu_mov(f: Frame, w: Width, p: AbsVal, q: AbsVal, x: u64, y: u64)
    requires w != Width::W16, (x as nat) < wmod(w), (y as nat) < wmod(w), val_ok(f, p, x), val_ok(f, q, y),
    ensures val_ok(f, sub_val(w, p, q), ((x as int - y as int) % wmod(w) as int) as u64),
{
    lemma_wmod_pow(w);
    let sec = pfx8(p.sec | q.sec) & wmask(w);
    match (p.kind, q.kind) {
        (Kind::Ptr(r), Kind::Num) => if w == Width::W8 { lemma_sub_ptr_alu_mov(f, r, p, q, x, y, sec); },
        (Kind::Ptr(r1), Kind::Ptr(r2)) => if w == Width::W8 && r1 == r2 { lemma_sub_ptrs_alu_mov(f, r1, p, q, x, y, sec); },
        (Kind::Num, Kind::Num) => lemma_sub_num_w_alu_mov(f, w, p, q, x, y, sec),
        _ => {},
    }
    if w == Width::W8 {
        assert(wrap(x - y) == ((x as int - y as int) % wmod(w) as int) as u64);
    }
}

/// Bitwise results of two `w`-wide values stay `w`-wide; an AND is at most either operand.
pub proof fn lemma_bitop_lt_alu_mov(w: Width, x: u64, y: u64)
    requires w != Width::W16, (x as nat) < wmod(w), (y as nat) < wmod(w),
    ensures
        ((x | y) as nat) < wmod(w), ((x ^ y) as nat) < wmod(w), ((x & y) as nat) < wmod(w), (x & y) <= x, (x & y) <= y,
{
    assert((x & y) <= x && (x & y) <= y) by (bit_vector);
    match w {
        Width::W1 => { assert(x < 0x100u64 && y < 0x100u64 ==> (x | y) < 0x100u64 && (x ^ y) < 0x100u64) by (bit_vector); },
        Width::W2 => { assert(x < 0x1_0000u64 && y < 0x1_0000u64 ==> (x | y) < 0x1_0000u64 && (x ^ y) < 0x1_0000u64) by (bit_vector); },
        Width::W4 => {
            assert(x < 0x1_0000_0000u64 && y < 0x1_0000_0000u64 ==> (x | y) < 0x1_0000_0000u64 && (x ^ y) < 0x1_0000_0000u64) by (bit_vector);
        },
        _ => {},
    }
}

/// An ALU result is `w`-wide.
pub proof fn lemma_alu_val_lt_alu_mov(op: Alu, w: Width, x: u64, y: u64, c: bool)
    requires w != Width::W16,
    ensures (alu_val(op, w, x, y, c) as nat) < wmod(w),
{
    let m = wmod(w) as int;
    lemma_wmod_pow(w);
    let ci: int = if c { 1 } else { 0 };
    lemma_mod_bound((x as nat % wmod(w)) as int + (y as nat % wmod(w)) as int, m);
    lemma_mod_bound((x as nat % wmod(w)) as int - (y as nat % wmod(w)) as int, m);
    lemma_mod_bound((x as nat % wmod(w)) as int + (y as nat % wmod(w)) as int + ci, m);
    lemma_mod_bound((x as nat % wmod(w)) as int - (y as nat % wmod(w)) as int - ci, m);
    lemma_mod_bound((x & y) as int, m);
    lemma_mod_bound((x | y) as int, m);
    lemma_mod_bound((x ^ y) as int, m);
}

/// ADD and SUB/CMP.
#[verifier::spinoff_prover]
pub proof fn lemma_alu_val_arith_alu_mov(f: Frame, op: Alu, w: Width, p: AbsVal, q: AbsVal, x: u64, y: u64, csec: bool, same: bool)
    requires
        w != Width::W16, (x as nat) < wmod(w), (y as nat) < wmod(w), val_ok(f, p, x), val_ok(f, q, y), same ==> x == y,
        op is Add || op is Sub || op is Cmp,
    ensures val_ok(f, alu_abs(op, w, p, q, csec, same), alu_val(op, w, x, y, false)),
{
    lemma_wmod_pow(w);
    lemma_small_mod(x as nat, wmod(w));
    lemma_small_mod(y as nat, wmod(w));
    lemma_alu_val_lt_alu_mov(op, w, x, y, false);
    if op is Add {
        lemma_add_val_w_alu_mov(f, w, p, q, x, y);
    } else if !same {
        lemma_sub_val_w_alu_mov(f, w, p, q, x, y);
    } else {
        assert(alu_val(op, w, x, y, false) == 0);
    }
}

/// AND/TEST, OR and XOR.
#[verifier::spinoff_prover]
pub proof fn lemma_alu_val_logic_alu_mov(f: Frame, op: Alu, w: Width, p: AbsVal, q: AbsVal, x: u64, y: u64, csec: bool, same: bool)
    requires
        w != Width::W16, (x as nat) < wmod(w), (y as nat) < wmod(w), val_ok(f, p, x), val_ok(f, q, y), same ==> x == y,
        op is And || op is Test || op is Or || op is Xor,
    ensures val_ok(f, alu_abs(op, w, p, q, csec, same), alu_val(op, w, x, y, false)),
{
    lemma_wmod_pow(w);
    lemma_small_mod(x as nat, wmod(w));
    lemma_small_mod(y as nat, wmod(w));
    lemma_bitop_lt_alu_mov(w, x, y);
    lemma_alu_val_lt_alu_mov(op, w, x, y, false);
    lemma_small_mod((x & y) as nat, wmod(w));
    lemma_small_mod((x | y) as nat, wmod(w));
    lemma_small_mod((x ^ y) as nat, wmod(w));
    let r = alu_val(op, w, x, y, false);
    if op is And || op is Test {
        let hi: int = if uhi(w, p) < uhi(w, q) { uhi(w, p) } else { uhi(w, q) };
        if p.kind is Num && 0 <= p.range.lo { lemma_win_unsigned(f, p, x); }
        if q.kind is Num && 0 <= q.range.lo { lemma_win_unsigned(f, q, y); }
        assert(r == x & y);
        assert((x & y) as int <= hi);
    } else if op is Xor && same {
        assert(x ^ y == 0u64) by (bit_vector) requires x == y;
        assert(r == 0);
    } else if op is Xor {
        lemma_xor_hi(f, w, p, q, x, y);
    }
}

/// C7: two numbers no larger than `n` XOR to one no larger than `smear(n)`, which is `2^k - 1` (SDM XOR: bitwise).
pub proof fn lemma_smear_xor(n: u64, x: u64, y: u64)
    requires x <= n, y <= n,
    ensures (x ^ y) <= smear(n),
{
    let a = n | (n >> 1u64);
    let b = a | (a >> 2u64);
    let c = b | (b >> 4u64);
    let d = c | (c >> 8u64);
    let e = d | (d >> 16u64);
    let m = e | (e >> 32u64);
    assert(m == smear(n));
    assert(n <= m && m & add(m, 1u64) == 0u64) by (bit_vector)
        requires a == n | (n >> 1u64), b == a | (a >> 2u64), c == b | (b >> 4u64), d == c | (c >> 8u64),
            e == d | (d >> 16u64), m == e | (e >> 32u64);
    assert((x ^ y) <= m) by (bit_vector) requires x <= n, y <= n, n <= m, m & add(m, 1u64) == 0u64;
}

/// `xor_hi` bounds the XOR of two values its operands describe.
proof fn lemma_xor_hi(f: Frame, w: Width, p: AbsVal, q: AbsVal, x: u64, y: u64)
    requires w != Width::W16, (x as nat) < wmod(w), (y as nat) < wmod(w), val_ok(f, p, x), val_ok(f, q, y),
    ensures (x ^ y) as int <= xor_hi(w, p, q),
{
    lemma_bitop_lt_alu_mov(w, x, y);
    if p.kind is Num && 0 <= p.range.lo { lemma_win_unsigned(f, p, x); }
    if q.kind is Num && 0 <= q.range.lo { lemma_win_unsigned(f, q, y); }
    let n: int = if uhi(w, p) < uhi(w, q) { uhi(w, q) } else { uhi(w, p) };
    if 0 <= n < wmod(w) && (smear(n as u64) as int) < wmod(w) {
        lemma_smear_xor(n as u64, x, y);
    }
}

/// The value an ALU op writes is described by the abstract one.
pub proof fn lemma_alu_val_ok_alu_mov(f: Frame, op: Alu, w: Width, p: AbsVal, q: AbsVal, x: u64, y: u64, c: bool, csec: bool, same: bool)
    requires
        w != Width::W16, (x as nat) < wmod(w), (y as nat) < wmod(w), val_ok(f, p, x), val_ok(f, q, y), same ==> x == y,
    ensures val_ok(f, alu_abs(op, w, p, q, csec, same), alu_val(op, w, x, y, c)),
{
    lemma_wmod_pow(w);
    lemma_alu_val_lt_alu_mov(op, w, x, y, c);
    match op {
        Alu::Add | Alu::Sub | Alu::Cmp => lemma_alu_val_arith_alu_mov(f, op, w, p, q, x, y, csec, same),
        Alu::And | Alu::Test | Alu::Or | Alu::Xor => lemma_alu_val_logic_alu_mov(f, op, w, p, q, x, y, csec, same),
        Alu::Adc | Alu::Sbb => {},
    }
}

// ---- two runs: lanes ----

pub proof fn lemma_cong_lanes_alu_mov(m: u8, z1: int, z2: int)
    requires forall|j: int| 0 <= j < 8 && !bit8(m, j) ==> z1 % pow256((j + 1) as nat) == z2 % pow256((j + 1) as nat),
    ensures lanes_eq(m, wrap(z1), wrap(z2)),
{
    assert forall|j: int| #![trigger byte_of(wrap(z1) as int, j)] 0 <= j < 8 && !bit8(m, j)
        implies byte_of(wrap(z1) as int, j) == byte_of(wrap(z2) as int, j) by {
        lemma_wrap_low(z1, (j + 1) as nat);
        lemma_wrap_low(z2, (j + 1) as nat);
        lemma_byte_mod(wrap(z1) as int, wrap(z2) as int, (j + 1) as nat, j);
    }
}

pub proof fn lemma_cong_add_alu_mov(a1: int, a2: int, b1: int, b2: int, p: int)
    requires p > 0, a1 % p == a2 % p, b1 % p == b2 % p,
    ensures (a1 + b1) % p == (a2 + b2) % p,
{
    lemma_add_mod_noop(a1, b1, p);
    lemma_add_mod_noop(a2, b2, p);
}

pub proof fn lemma_cong_sub_alu_mov(a1: int, a2: int, b1: int, b2: int, p: int)
    requires p > 0, a1 % p == a2 % p, b1 % p == b2 % p,
    ensures (a1 - b1) % p == (a2 - b2) % p,
{
    lemma_sub_mod_noop(a1, b1, p);
    lemma_sub_mod_noop(a2, b2, p);
}

/// The integer an arithmetic op computes before it is cut to `w` bits.
pub open spec fn zv_alu_mov(op: Alu, x: u64, y: u64, c: bool) -> int {
    let ci: int = if c { 1 } else { 0 };
    match op {
        Alu::Add => x + y,
        Alu::Adc => x + y + ci,
        Alu::Sub | Alu::Cmp => x - y,
        Alu::Sbb => x - y - ci,
        _ => 0,
    }
}

pub open spec fn arith_alu_mov(op: Alu) -> bool { op is Add || op is Adc || op is Sub || op is Cmp || op is Sbb }

/// A carry or borrow moves data up only: the lanes below every secret lane of either operand (or the carry in) agree.
pub proof fn lemma_arith_lanes_alu_mov(op: Alu, mp: u8, mq: u8, x1: u64, x2: u64, y1: u64, y2: u64, c1: bool, c2: bool, csec: bool)
    requires arith_alu_mov(op), lanes_eq(mp, x1, x2), lanes_eq(mq, y1, y2), !csec ==> c1 == c2,
    ensures lanes_eq(pfx8(mp | mq | (if csec { 1u8 } else { 0u8 })), wrap(zv_alu_mov(op, x1, y1, c1)), wrap(zv_alu_mov(op, x2, y2, c2))),
{
    let cb = if csec { 1u8 } else { 0u8 };
    let m = pfx8(mp | mq | cb);
    assert forall|j: int| 0 <= j < 8 && !bit8(m, j)
        implies zv_alu_mov(op, x1, y1, c1) % pow256((j + 1) as nat) == zv_alu_mov(op, x2, y2, c2) % pow256((j + 1) as nat) by {
        assert forall|i: int| 0 <= i <= j implies !bit8(mp, i) && !bit8(mq, i) by {
            lemma_pfx_bit(mp | mq | cb, j, i);
            lemma_bit8_or(mp | mq, cb, i);
            lemma_bit8_or(mp, mq, i);
        }
        lemma_pfx_bit(mp | mq | cb, j, 0);
        lemma_bit8_or(mp | mq, cb, 0);
        if csec {
            assert((1u8 >> 0u8) & 1u8 == 1u8) by (bit_vector);
        }
        lemma_lanes_low(mp, x1, x2, j);
        lemma_lanes_low(mq, y1, y2, j);
        lemma_pow256_pos((j + 1) as nat);
        let p = pow256((j + 1) as nat);
        let ci1: int = if c1 { 1 } else { 0 };
        let ci2: int = if c2 { 1 } else { 0 };
        assert(c1 == c2);
        match op {
            Alu::Add => lemma_cong_add_alu_mov(x1 as int, x2 as int, y1 as int, y2 as int, p),
            Alu::Adc => {
                lemma_cong_add_alu_mov(x1 as int, x2 as int, y1 as int, y2 as int, p);
                lemma_cong_add_alu_mov((x1 + y1) as int, (x2 + y2) as int, ci1, ci2, p);
            },
            Alu::Sub | Alu::Cmp => lemma_cong_sub_alu_mov(x1 as int, x2 as int, y1 as int, y2 as int, p),
            Alu::Sbb => {
                lemma_cong_sub_alu_mov(x1 as int, x2 as int, y1 as int, y2 as int, p);
                lemma_cong_sub_alu_mov((x1 - y1) as int, (x2 - y2) as int, ci1, ci2, p);
            },
            _ => {},
        }
    }
    lemma_cong_lanes_alu_mov(m, zv_alu_mov(op, x1, y1, c1), zv_alu_mov(op, x2, y2, c2));
}

/// The `w`-wide result of an arithmetic op is the cut of its integer.
pub proof fn lemma_alu_val_zv_alu_mov(op: Alu, w: Width, x: u64, y: u64, c: bool)
    requires w != Width::W16, arith_alu_mov(op), (x as nat) < wmod(w), (y as nat) < wmod(w),
    ensures alu_val(op, w, x, y, c) == ((wrap(zv_alu_mov(op, x, y, c)) as nat % wmod(w)) as u64),
{
    lemma_wmod_pow(w);
    lemma_small_mod(x as nat, wmod(w));
    lemma_small_mod(y as nat, wmod(w));
    lemma_wrap_low(zv_alu_mov(op, x, y, c), width_bytes(w) as nat);
    lemma_alu_val_lt_alu_mov(op, w, x, y, c);
}

/// Lanes of a result below the width: those of a wider claim, above them zero in both.
pub proof fn lemma_mask_lanes_alu_mov(s: u8, w: Width, r1: u64, r2: u64)
    requires w != Width::W16, lanes_eq(s, r1, r2), (r1 as nat) < wmod(w), (r2 as nat) < wmod(w),
    ensures lanes_eq(s & wmask(w), r1, r2),
{
    lemma_wmod_pow(w);
    let n = width_bytes(w);
    lemma_small_mod(r1 as nat, wmod(w));
    lemma_small_mod(r2 as nat, wmod(w));
    assert forall|j: int| #![trigger byte_of(r1 as int, j)] 0 <= j < 8 && !bit8(s & wmask(w), j)
        implies byte_of(r1 as int, j) == byte_of(r2 as int, j) by {
        lemma_bit8_wmask(s, w, j);
        lemma_byte_trunc(r1 as int, n as nat, j);
        lemma_byte_trunc(r2 as int, n as nat, j);
    }
}

/// An arithmetic result's secret lanes: the carry-propagated union of the operands' (and the carry in's).
#[verifier::spinoff_prover]
pub proof fn lemma_arith_sec_alu_mov(op: Alu, w: Width, p: AbsVal, q: AbsVal, csec: bool, same: bool)
    requires arith_alu_mov(op), !(same && (op is Sub || op is Cmp)), csec ==> (op is Adc || op is Sbb),
    ensures alu_abs(op, w, p, q, csec, same).sec == pfx8(p.sec | q.sec | (if csec { 1u8 } else { 0u8 })) & wmask(w),
{
    lemma_ff(p.sec | q.sec);
}

/// The lanes of an arithmetic ALU result.
#[verifier::spinoff_prover]
pub proof fn lemma_alu_lanes_arith_alu_mov(op: Alu, w: Width, p: AbsVal, q: AbsVal, x1: u64, x2: u64, y1: u64, y2: u64, c1: bool,
    c2: bool, csec: bool, same: bool)
    requires
        w != Width::W16, arith_alu_mov(op), (x1 as nat) < wmod(w), (x2 as nat) < wmod(w), (y1 as nat) < wmod(w), (y2 as nat) < wmod(w),
        lanes_eq(p.sec, x1, x2), lanes_eq(q.sec, y1, y2), !csec ==> c1 == c2, csec ==> (op is Adc || op is Sbb),
        same ==> (x1 == y1 && x2 == y2),
    ensures lanes_eq(alu_abs(op, w, p, q, csec, same).sec, alu_val(op, w, x1, y1, c1), alu_val(op, w, x2, y2, c2)),
{
    hide(alu_abs);
    hide(alu_val);
    hide(lanes_eq);
    if same && (op is Sub || op is Cmp) {
        assert(alu_val(op, w, x1, y1, c1) == 0u64) by { reveal(alu_val); }
        assert(alu_val(op, w, x2, y2, c2) == 0u64) by { reveal(alu_val); }
        assert(alu_abs(op, w, p, q, csec, same).sec == 0u8) by { reveal(alu_abs); }
        assert(lanes_eq(0u8, 0u64, 0u64)) by { reveal(lanes_eq); }
    } else {
        lemma_alu_lanes_zv_alu_mov(op, w, p, q, x1, x2, y1, y2, c1, c2, csec, same);
    }
}

/// `lemma_alu_lanes_arith_alu_mov` off the `x - x` case: by the zero-extended values' lanes.
#[verifier::spinoff_prover]
proof fn lemma_alu_lanes_zv_alu_mov(op: Alu, w: Width, p: AbsVal, q: AbsVal, x1: u64, x2: u64, y1: u64, y2: u64, c1: bool,
    c2: bool, csec: bool, same: bool)
    requires
        w != Width::W16, arith_alu_mov(op), (x1 as nat) < wmod(w), (x2 as nat) < wmod(w), (y1 as nat) < wmod(w), (y2 as nat) < wmod(w),
        lanes_eq(p.sec, x1, x2), lanes_eq(q.sec, y1, y2), !csec ==> c1 == c2, csec ==> (op is Adc || op is Sbb),
        same ==> (x1 == y1 && x2 == y2), !(same && (op is Sub || op is Cmp)),
    ensures lanes_eq(alu_abs(op, w, p, q, csec, same).sec, alu_val(op, w, x1, y1, c1), alu_val(op, w, x2, y2, c2)),
{
    hide(alu_abs);
    hide(alu_val);
    hide(lanes_eq);
    lemma_alu_val_zv_alu_mov(op, w, x1, y1, c1);
    lemma_alu_val_zv_alu_mov(op, w, x2, y2, c2);
    lemma_arith_lanes_alu_mov(op, p.sec, q.sec, x1, x2, y1, y2, c1, c2, csec);
    let cb = if csec { 1u8 } else { 0u8 };
    lemma_trunc_lanes(pfx8(p.sec | q.sec | cb), wrap(zv_alu_mov(op, x1, y1, c1)), wrap(zv_alu_mov(op, x2, y2, c2)), w);
    lemma_arith_sec_alu_mov(op, w, p, q, csec, same);
}

/// `pow2_8` is `pow256`.
pub proof fn lemma_pow2_8_alu_mov(j: nat)
    ensures pow2_8(j as int) == pow256(j),
    decreases j,
{
    lemma2_to64();
    if j > 0 {
        lemma_pow2_8_alu_mov((j - 1) as nat);
        lemma_pow2_adds((8 * (j - 1)) as nat, 8);
        assert(pow2_8(j as int) == vstd::arithmetic::power2::pow2((8 * j) as nat) as int);
        assert(8 * j == 8 * (j - 1) + 8);
    }
}

/// A bitwise op acts on each byte alone.
pub proof fn lemma_bitop_byte_alu_mov(a: u64, b: u64, j: int)
    requires 0 <= j < 8,
    ensures
        byte_of((a & b) as int, j) as u64 == (byte_of(a as int, j) as u64) & (byte_of(b as int, j) as u64),
        byte_of((a | b) as int, j) as u64 == (byte_of(a as int, j) as u64) | (byte_of(b as int, j) as u64),
        byte_of((a ^ b) as int, j) as u64 == (byte_of(a as int, j) as u64) ^ (byte_of(b as int, j) as u64),
{
    lemma_byte_div_alu_mov(a, j);
    lemma_byte_div_alu_mov(b, j);
    lemma_byte_div_alu_mov(a & b, j);
    lemma_byte_div_alu_mov(a | b, j);
    lemma_byte_div_alu_mov(a ^ b, j);
    if j == 0 {
        assert((((a & b) / 0x1) % 0x100) == (((a / 0x1) % 0x100) & ((b / 0x1) % 0x100))) by (bit_vector);
        assert((((a | b) / 0x1) % 0x100) == (((a / 0x1) % 0x100) | ((b / 0x1) % 0x100))) by (bit_vector);
        assert((((a ^ b) / 0x1) % 0x100) == (((a / 0x1) % 0x100) ^ ((b / 0x1) % 0x100))) by (bit_vector);
    }
    if j == 1 {
        assert((((a & b) / 0x100) % 0x100) == (((a / 0x100) % 0x100) & ((b / 0x100) % 0x100))) by (bit_vector);
        assert((((a | b) / 0x100) % 0x100) == (((a / 0x100) % 0x100) | ((b / 0x100) % 0x100))) by (bit_vector);
        assert((((a ^ b) / 0x100) % 0x100) == (((a / 0x100) % 0x100) ^ ((b / 0x100) % 0x100))) by (bit_vector);
    }
    if j == 2 {
        assert((((a & b) / 0x1_0000) % 0x100) == (((a / 0x1_0000) % 0x100) & ((b / 0x1_0000) % 0x100))) by (bit_vector);
        assert((((a | b) / 0x1_0000) % 0x100) == (((a / 0x1_0000) % 0x100) | ((b / 0x1_0000) % 0x100))) by (bit_vector);
        assert((((a ^ b) / 0x1_0000) % 0x100) == (((a / 0x1_0000) % 0x100) ^ ((b / 0x1_0000) % 0x100))) by (bit_vector);
    }
    if j == 3 {
        assert((((a & b) / 0x100_0000) % 0x100) == (((a / 0x100_0000) % 0x100) & ((b / 0x100_0000) % 0x100))) by (bit_vector);
        assert((((a | b) / 0x100_0000) % 0x100) == (((a / 0x100_0000) % 0x100) | ((b / 0x100_0000) % 0x100))) by (bit_vector);
        assert((((a ^ b) / 0x100_0000) % 0x100) == (((a / 0x100_0000) % 0x100) ^ ((b / 0x100_0000) % 0x100))) by (bit_vector);
    }
    if j == 4 {
        assert((((a & b) / 0x1_0000_0000) % 0x100) == (((a / 0x1_0000_0000) % 0x100) & ((b / 0x1_0000_0000) % 0x100))) by (bit_vector);
        assert((((a | b) / 0x1_0000_0000) % 0x100) == (((a / 0x1_0000_0000) % 0x100) | ((b / 0x1_0000_0000) % 0x100))) by (bit_vector);
        assert((((a ^ b) / 0x1_0000_0000) % 0x100) == (((a / 0x1_0000_0000) % 0x100) ^ ((b / 0x1_0000_0000) % 0x100))) by (bit_vector);
    }
    if j == 5 {
        assert((((a & b) / 0x100_0000_0000) % 0x100) == (((a / 0x100_0000_0000) % 0x100) & ((b / 0x100_0000_0000) % 0x100))) by (bit_vector);
        assert((((a | b) / 0x100_0000_0000) % 0x100) == (((a / 0x100_0000_0000) % 0x100) | ((b / 0x100_0000_0000) % 0x100))) by (bit_vector);
        assert((((a ^ b) / 0x100_0000_0000) % 0x100) == (((a / 0x100_0000_0000) % 0x100) ^ ((b / 0x100_0000_0000) % 0x100))) by (bit_vector);
    }
    if j == 6 {
        assert((((a & b) / 0x1_0000_0000_0000) % 0x100) == (((a / 0x1_0000_0000_0000) % 0x100) & ((b / 0x1_0000_0000_0000) % 0x100))) by (bit_vector);
        assert((((a | b) / 0x1_0000_0000_0000) % 0x100) == (((a / 0x1_0000_0000_0000) % 0x100) | ((b / 0x1_0000_0000_0000) % 0x100))) by (bit_vector);
        assert((((a ^ b) / 0x1_0000_0000_0000) % 0x100) == (((a / 0x1_0000_0000_0000) % 0x100) ^ ((b / 0x1_0000_0000_0000) % 0x100))) by (bit_vector);
    }
    if j == 7 {
        assert((((a & b) / 0x100_0000_0000_0000) % 0x100) == (((a / 0x100_0000_0000_0000) % 0x100) & ((b / 0x100_0000_0000_0000) % 0x100))) by (bit_vector);
        assert((((a | b) / 0x100_0000_0000_0000) % 0x100) == (((a / 0x100_0000_0000_0000) % 0x100) | ((b / 0x100_0000_0000_0000) % 0x100))) by (bit_vector);
        assert((((a ^ b) / 0x100_0000_0000_0000) % 0x100) == (((a / 0x100_0000_0000_0000) % 0x100) ^ ((b / 0x100_0000_0000_0000) % 0x100))) by (bit_vector);
    }
}

pub proof fn lemma_bit8_and_alu_mov(m: u8, n: u8, j: int)
    requires 0 <= j < 8,
    ensures bit8(m & n, j) == (bit8(m, j) && bit8(n, j)),
{
    let k = j as u8;
    assert(k < 8 ==> ((((m & n) >> k) & 1u8 == 1u8) == (((m >> k) & 1u8 == 1u8) && ((n >> k) & 1u8 == 1u8)))) by (bit_vector);
}

/// Equal public bytes give equal bytes of an AND, OR, XOR.
pub proof fn lemma_and_lanes_alu_mov(m1: u8, m2: u8, a1: u64, a2: u64, b1: u64, b2: u64)
    requires lanes_eq(m1, a1, a2), lanes_eq(m2, b1, b2),
    ensures lanes_eq(m1 | m2, a1 & b1, a2 & b2),
{
    assert forall|j: int| #![trigger byte_of((a1 & b1) as int, j)] 0 <= j < 8 && !bit8(m1 | m2, j)
        implies byte_of((a1 & b1) as int, j) == byte_of((a2 & b2) as int, j) by {
        lemma_bit8_or(m1, m2, j);
        lemma_bitop_byte_alu_mov(a1, b1, j);
        lemma_bitop_byte_alu_mov(a2, b2, j);
        assert(byte_of(a1 as int, j) == byte_of(a2 as int, j));
        assert(byte_of(b1 as int, j) == byte_of(b2 as int, j));
    }
}

pub proof fn lemma_or_lanes_alu_mov(m1: u8, m2: u8, a1: u64, a2: u64, b1: u64, b2: u64)
    requires lanes_eq(m1, a1, a2), lanes_eq(m2, b1, b2),
    ensures lanes_eq(m1 | m2, a1 | b1, a2 | b2),
{
    assert forall|j: int| #![trigger byte_of((a1 | b1) as int, j)] 0 <= j < 8 && !bit8(m1 | m2, j)
        implies byte_of((a1 | b1) as int, j) == byte_of((a2 | b2) as int, j) by {
        lemma_bit8_or(m1, m2, j);
        lemma_bitop_byte_alu_mov(a1, b1, j);
        lemma_bitop_byte_alu_mov(a2, b2, j);
        assert(byte_of(a1 as int, j) == byte_of(a2 as int, j));
        assert(byte_of(b1 as int, j) == byte_of(b2 as int, j));
    }
}

pub proof fn lemma_xor_lanes_alu_mov(m1: u8, m2: u8, a1: u64, a2: u64, b1: u64, b2: u64)
    requires lanes_eq(m1, a1, a2), lanes_eq(m2, b1, b2),
    ensures lanes_eq(m1 | m2, a1 ^ b1, a2 ^ b2),
{
    assert forall|j: int| #![trigger byte_of((a1 ^ b1) as int, j)] 0 <= j < 8 && !bit8(m1 | m2, j)
        implies byte_of((a1 ^ b1) as int, j) == byte_of((a2 ^ b2) as int, j) by {
        lemma_bit8_or(m1, m2, j);
        lemma_bitop_byte_alu_mov(a1, b1, j);
        lemma_bitop_byte_alu_mov(a2, b2, j);
        assert(byte_of(a1 as int, j) == byte_of(a2 as int, j));
        assert(byte_of(b1 as int, j) == byte_of(b2 as int, j));
    }
}

/// A lane of `nz8(c)` is set iff the constant's byte is not zero.
pub proof fn lemma_nz8_alu_mov(c: u64, j: int)
    requires 0 <= j < 8,
    ensures bit8(nz8(c as int), j) == (byte_of(c as int, j) != 0u8),
{
    lemma_pow2_8_alu_mov(j as nat);
    lemma_bit8_mk8(|j: int| (c as int / pow2_8(j)) % 256 != 0, j);
}

/// An AND with a known constant: the lanes where the constant is zero are zero.
pub proof fn lemma_and_const_lanes_alu_mov(m: u8, a1: u64, a2: u64, c: u64)
    requires lanes_eq(m, a1, a2),
    ensures lanes_eq(m & nz8(c as int), a1 & c, a2 & c),
{
    assert forall|j: int| #![trigger byte_of((a1 & c) as int, j)] 0 <= j < 8 && !bit8(m & nz8(c as int), j)
        implies byte_of((a1 & c) as int, j) == byte_of((a2 & c) as int, j) by {
        lemma_bit8_and_alu_mov(m, nz8(c as int), j);
        lemma_nz8_alu_mov(c, j);
        lemma_bitop_byte_alu_mov(a1, c, j);
        lemma_bitop_byte_alu_mov(a2, c, j);
        if !bit8(m, j) {
            assert(byte_of(a1 as int, j) == byte_of(a2 as int, j));
        } else {
            assert(byte_of(c as int, j) == 0u8);
            lemma_and_zero_alu_mov(byte_of(a1 as int, j) as u64);
            lemma_and_zero_alu_mov(byte_of(a2 as int, j) as u64);
        }
    }
}

pub proof fn lemma_and_zero_alu_mov(v: u64)
    ensures v & 0u64 == 0u64,
{
    assert(v & 0u64 == 0u64) by (bit_vector);
}

pub open spec fn logic_alu_mov(op: Alu) -> bool { op is And || op is Test || op is Or || op is Xor }

/// The lanes of a logic ALU result.
#[verifier::spinoff_prover]
pub proof fn lemma_alu_lanes_logic_alu_mov(op: Alu, w: Width, p: AbsVal, q: AbsVal, x1: u64, x2: u64, y1: u64, y2: u64, csec: bool,
    same: bool)
    requires
        w != Width::W16, logic_alu_mov(op), (x1 as nat) < wmod(w), (x2 as nat) < wmod(w), (y1 as nat) < wmod(w), (y2 as nat) < wmod(w),
        lanes_eq(p.sec, x1, x2), lanes_eq(q.sec, y1, y2),
        known(q) ==> (y1 as int == q.range.lo && y2 as int == q.range.lo),
        known(p) ==> (x1 as int == p.range.lo && x2 as int == p.range.lo),
        same ==> (x1 == y1 && x2 == y2),
    ensures lanes_eq(alu_abs(op, w, p, q, csec, same).sec, alu_val(op, w, x1, y1, false), alu_val(op, w, x2, y2, false)),
{
    lemma_wmod_pow(w);
    lemma_bitop_lt_alu_mov(w, x1, y1);
    lemma_bitop_lt_alu_mov(w, x2, y2);
    lemma_small_mod((x1 & y1) as nat, wmod(w));
    lemma_small_mod((x2 & y2) as nat, wmod(w));
    lemma_small_mod((x1 | y1) as nat, wmod(w));
    lemma_small_mod((x2 | y2) as nat, wmod(w));
    lemma_small_mod((x1 ^ y1) as nat, wmod(w));
    lemma_small_mod((x2 ^ y2) as nat, wmod(w));
    lemma_small_mod(x1 as nat, wmod(w));
    lemma_small_mod(x2 as nat, wmod(w));
    lemma_small_mod(y1 as nat, wmod(w));
    lemma_small_mod(y2 as nat, wmod(w));
    if op is Or {
        lemma_or_lanes_alu_mov(p.sec, q.sec, x1, x2, y1, y2);
        lemma_mask_lanes_alu_mov(p.sec | q.sec, w, x1 | y1, x2 | y2);
    } else if op is Xor {
        if same {
            assert(x1 ^ y1 == 0u64) by (bit_vector) requires x1 == y1;
            assert(x2 ^ y2 == 0u64) by (bit_vector) requires x2 == y2;
        } else {
            lemma_xor_lanes_alu_mov(p.sec, q.sec, x1, x2, y1, y2);
            lemma_mask_lanes_alu_mov(p.sec | q.sec, w, x1 ^ y1, x2 ^ y2);
        }
    } else {
        if known(q) {
            lemma_and_const_lanes_alu_mov(p.sec, x1, x2, y1);
            assert(nz8(q.range.lo as int) == nz8(y1 as int));
            lemma_mask_lanes_alu_mov(p.sec & nz8(y1 as int), w, x1 & y1, x2 & y2);
        } else if known(p) {
            lemma_and_const_lanes_alu_mov(q.sec, y1, y2, x1);
            assert(x1 & y1 == y1 & x1 && x2 & y2 == y2 & x2) by (bit_vector);
            assert(nz8(p.range.lo as int) == nz8(x1 as int));
            lemma_mask_lanes_alu_mov(q.sec & nz8(x1 as int), w, x1 & y1, x2 & y2);
        } else {
            lemma_and_lanes_alu_mov(p.sec, q.sec, x1, x2, y1, y2);
            lemma_mask_lanes_alu_mov(p.sec | q.sec, w, x1 & y1, x2 & y2);
        }
    }
}

// ---- the flags ----

/// The flags an ALU op sets are defined where the abstract state says they are.
#[verifier::spinoff_prover]
pub proof fn lemma_alu_flags_def_alu_mov(op: Alu, w: Width, p: AbsVal, q: AbsVal, x: u64, y: u64, c: bool, csec: bool, same: bool)
    requires w != Width::W16,
    ensures ({
        let r = alu_val(op, w, x, y, c);
        let fl = alu_fl(op, w, p, q, csec, same, alu_abs(op, w, p, q, csec, same));
        let f = alu_flags(op, w, x, y, c, r);
        &&& fl.len() == 6
        &&& forall|k: int| 0 <= k < 6 ==> flag_ok(#[trigger] fl[k], flag_at(f, k))
    }),
{
    lemma_alu_flags_def_any_alu_mov(op, w, p, q, x, y, c, csec, same, alu_abs(op, w, p, q, csec, same), alu_val(op, w, x, y, c));
}

/// `lemma_alu_flags_def_alu_mov` for any result value and any abstract one: which flags are defined depends on neither.
#[verifier::spinoff_prover]
pub proof fn lemma_alu_flags_def_any_alu_mov(op: Alu, w: Width, p: AbsVal, q: AbsVal, x: u64, y: u64, c: bool, csec: bool, same: bool,
    rv: AbsVal, r: u64)
    requires w != Width::W16,
    ensures ({
        let fl = alu_fl(op, w, p, q, csec, same, rv);
        let f = alu_flags(op, w, x, y, c, r);
        &&& fl.len() == 6
        &&& forall|k: int| 0 <= k < 6 ==> flag_ok(#[trigger] fl[k], flag_at(f, k))
    }),
{
    hide(flags_add);
    hide(flags_sub);
    hide(flags_logic);
    let (fa, fs, fg) = (flags_add(w, x, y, c), flags_sub(w, x, y, c), flags_logic(w, r));
    let (fa0, fs0) = (flags_add(w, x, y, false), flags_sub(w, x, y, false));
    lemma_flags_some_alu_mov(w, x, y, c, r);
    lemma_flags_some_alu_mov(w, x, y, false, r);
    let fl = alu_fl(op, w, p, q, csec, same, rv);
    let f = alu_flags(op, w, x, y, c, r);
    assert(fl.len() == 6);
    assert forall|k: int| 0 <= k < 6 implies flag_ok(#[trigger] fl[k], flag_at(f, k)) by {}
}

/// Every flag of an add or subtract is defined, and all but AF of a logic op.
#[verifier::spinoff_prover]
pub proof fn lemma_flags_some_alu_mov(w: Width, x: u64, y: u64, c: bool, r: u64)
    ensures ({
        let (fa, fs, fg) = (flags_add(w, x, y, c), flags_sub(w, x, y, c), flags_logic(w, r));
        &&& fa.cf is Some && fa.pf is Some && fa.af is Some && fa.zf is Some && fa.sf is Some && fa.of is Some
        &&& fs.cf is Some && fs.pf is Some && fs.af is Some && fs.zf is Some && fs.sf is Some && fs.of is Some
        &&& fg.cf is Some && fg.pf is Some && fg.zf is Some && fg.sf is Some && fg.of is Some
    }),
{
}

/// A logic result's public flags are equal when its public lanes are.
#[verifier::spinoff_prover]
pub proof fn lemma_flags_logic_pub_alu_mov(w: Width, rsec: u8, r1: u64, r2: u64)
    requires w != Width::W16, (r1 as nat) < wmod(w), (r2 as nat) < wmod(w), lanes_eq(rsec, r1, r2),
    ensures forall|k: int| 0 <= k < 6 && #[trigger] fl_logic(w, rsec)[k] is Pub ==> flag_at(flags_logic(w, r1), k) == flag_at(flags_logic(w, r2), k),
{
    assert forall|k: int| 0 <= k < 6 && #[trigger] fl_logic(w, rsec)[k] is Pub
        implies flag_at(flags_logic(w, r1), k) == flag_at(flags_logic(w, r2), k) by {
        if k == 1 {
            assert(!bit8(rsec, 0));
            lemma_lanes_low(rsec, r1, r2, 0);
            reveal_with_fuel(pow256, 2);
            assert((r1 as nat) % 0x100 == (r2 as nat) % 0x100);
        } else if k == 3 {
            assert(rsec & wmask(w) == 0u8);
            lemma_pub_eq_alu_mov(rsec, w, r1, r2);
        } else if k == 4 {
            assert(!bit8(rsec, width_bytes(w) - 1));
            lemma_msb_byte_alu_mov(w, r1);
            lemma_msb_byte_alu_mov(w, r2);
        }
    }
}

/// PF and AF of an add depend on the low byte of each operand and the carry in alone.
#[verifier::spinoff_prover]
pub proof fn lemma_flags_add_pfaf_alu_mov(w: Width, x1: u64, x2: u64, y1: u64, y2: u64, c: bool)
    requires
        w != Width::W16, (x1 as nat) < wmod(w), (x2 as nat) < wmod(w), (y1 as nat) < wmod(w), (y2 as nat) < wmod(w),
        (x1 as int) % 256 == (x2 as int) % 256, (y1 as int) % 256 == (y2 as int) % 256,
    ensures
        flags_add(w, x1, y1, c).pf == flags_add(w, x2, y2, c).pf, flags_add(w, x1, y1, c).af == flags_add(w, x2, y2, c).af,
{
    lemma_wmod_pow(w);
    lemma_small_mod(x1 as nat, wmod(w));
    lemma_small_mod(x2 as nat, wmod(w));
    lemma_small_mod(y1 as nat, wmod(w));
    lemma_small_mod(y2 as nat, wmod(w));
    let ci: int = if c { 1 } else { 0 };
    let m = wmod(w) as int;
    assert(m % 256 == 0) by { reveal_with_fuel(pow256, 9); }
    lemma_mod_mod((x1 + y1) as int + ci, 256, m / 256);
    lemma_mod_mod((x2 + y2) as int + ci, 256, m / 256);
    lemma_cong_add_alu_mov(x1 as int, x2 as int, y1 as int, y2 as int, 256);
    lemma_cong_add_alu_mov((x1 + y1) as int, (x2 + y2) as int, ci, ci, 256);
    lemma_mod_mod(x1 as int, 16, 16);
    lemma_mod_mod(x2 as int, 16, 16);
    lemma_mod_mod(y1 as int, 16, 16);
    lemma_mod_mod(y2 as int, 16, 16);
}

#[verifier::spinoff_prover]
pub proof fn lemma_flags_sub_pfaf_alu_mov(w: Width, x1: u64, x2: u64, y1: u64, y2: u64, c: bool)
    requires
        w != Width::W16, (x1 as nat) < wmod(w), (x2 as nat) < wmod(w), (y1 as nat) < wmod(w), (y2 as nat) < wmod(w),
        (x1 as int) % 256 == (x2 as int) % 256, (y1 as int) % 256 == (y2 as int) % 256,
    ensures
        flags_sub(w, x1, y1, c).pf == flags_sub(w, x2, y2, c).pf, flags_sub(w, x1, y1, c).af == flags_sub(w, x2, y2, c).af,
{
    lemma_wmod_pow(w);
    lemma_small_mod(x1 as nat, wmod(w));
    lemma_small_mod(x2 as nat, wmod(w));
    lemma_small_mod(y1 as nat, wmod(w));
    lemma_small_mod(y2 as nat, wmod(w));
    let ci: int = if c { 1 } else { 0 };
    let m = wmod(w) as int;
    assert(m % 256 == 0) by { reveal_with_fuel(pow256, 9); }
    lemma_mod_mod(x1 as int - y1 as int - ci, 256, m / 256);
    lemma_mod_mod(x2 as int - y2 as int - ci, 256, m / 256);
    lemma_cong_sub_alu_mov(x1 as int, x2 as int, y1 as int, y2 as int, 256);
    lemma_cong_sub_alu_mov((x1 - y1) as int, (x2 - y2) as int, ci, ci, 256);
    lemma_mod_mod(x1 as int, 16, 16);
    lemma_mod_mod(x2 as int, 16, 16);
    lemma_mod_mod(y1 as int, 16, 16);
    lemma_mod_mod(y2 as int, 16, 16);
}

/// `x - x` sets the same flags whatever `x` is.
pub proof fn lemma_flags_sub_same_alu_mov(w: Width, x1: u64, x2: u64)
    requires w != Width::W16, (x1 as nat) < wmod(w), (x2 as nat) < wmod(w),
    ensures flags_sub(w, x1, x1, false) == flags_sub(w, x2, x2, false),
{
    lemma_wmod_pow(w);
    lemma_small_mod(x1 as nat, wmod(w));
    lemma_small_mod(x2 as nat, wmod(w));
}

pub proof fn lemma_or_and_zero_alu_mov(a: u8, b: u8, m: u8)
    requires (a | b) & m == 0u8,
    ensures a & m == 0u8, b & m == 0u8,
{
    assert((a | b) & m == 0u8 ==> a & m == 0u8 && b & m == 0u8) by (bit_vector);
}

pub proof fn lemma_fl_arith_idx_alu_mov(all: bool, lo: bool, k: int)
    requires 0 <= k < 6,
    ensures fl_arith(all, lo)[k] == ft(if k == 1 || k == 2 { lo } else { all }),
{
}

pub proof fn lemma_alu_flags_cong_alu_mov(op: Alu, w: Width, x1: u64, x2: u64, y1: u64, y2: u64, c1: bool, c2: bool)
    requires x1 == x2, y1 == y2, c1 == c2,
    ensures alu_flags(op, w, x1, y1, c1, alu_val(op, w, x1, y1, c1)) == alu_flags(op, w, x2, y2, c2, alu_val(op, w, x2, y2, c2)),
{
}

/// PF and AF of an arithmetic result depend on the low lane of each operand and the carry in.
#[verifier::spinoff_prover]
pub proof fn lemma_flags_pfaf_alu_mov(op: Alu, w: Width, x1: u64, x2: u64, y1: u64, y2: u64, c: bool)
    requires
        w != Width::W16, arith_alu_mov(op), (x1 as nat) < wmod(w), (x2 as nat) < wmod(w), (y1 as nat) < wmod(w), (y2 as nat) < wmod(w),
        (x1 as int) % 256 == (x2 as int) % 256, (y1 as int) % 256 == (y2 as int) % 256,
    ensures
        flag_at(alu_flags(op, w, x1, y1, c, alu_val(op, w, x1, y1, c)), 1) == flag_at(alu_flags(op, w, x2, y2, c, alu_val(op, w, x2, y2, c)), 1),
        flag_at(alu_flags(op, w, x1, y1, c, alu_val(op, w, x1, y1, c)), 2) == flag_at(alu_flags(op, w, x2, y2, c, alu_val(op, w, x2, y2, c)), 2),
{
    if op is Add || op is Adc {
        lemma_flags_add_pfaf_alu_mov(w, x1, x2, y1, y2, if op is Adc { c } else { false });
    } else {
        lemma_flags_sub_pfaf_alu_mov(w, x1, x2, y1, y2, if op is Sbb { c } else { false });
    }
}

/// An arithmetic result's public flags: all of them if the operands are public, PF and AF if their low lanes are.
#[verifier::spinoff_prover]
pub proof fn lemma_flags_arith_pub_alu_mov(op: Alu, w: Width, p: AbsVal, q: AbsVal, x1: u64, x2: u64, y1: u64, y2: u64, c1: bool,
    c2: bool, csec: bool, same: bool)
    requires
        w != Width::W16, arith_alu_mov(op), (x1 as nat) < wmod(w), (x2 as nat) < wmod(w), (y1 as nat) < wmod(w), (y2 as nat) < wmod(w),
        lanes_eq(p.sec, x1, x2), lanes_eq(q.sec, y1, y2), !csec ==> c1 == c2, csec ==> (op is Adc || op is Sbb),
        same ==> (x1 == y1 && x2 == y2),
    ensures
        forall|k: int| 0 <= k < 6 && #[trigger] alu_fl(op, w, p, q, csec, same, alu_abs(op, w, p, q, csec, same))[k] is Pub
            ==> flag_at(alu_flags(op, w, x1, y1, c1, alu_val(op, w, x1, y1, c1)), k)
                == flag_at(alu_flags(op, w, x2, y2, c2, alu_val(op, w, x2, y2, c2)), k),
{
    let r = alu_abs(op, w, p, q, csec, same);
    if same && (op is Sub || op is Cmp) {
        lemma_flags_sub_same_alu_mov(w, x1, x2);
    } else {
        let all = (p.sec | q.sec) & wmask(w) != 0u8 || csec;
        let lo = bit8(p.sec, 0) || bit8(q.sec, 0) || csec;
        assert forall|k: int| 0 <= k < 6 && #[trigger] alu_fl(op, w, p, q, csec, same, r)[k] is Pub
            implies flag_at(alu_flags(op, w, x1, y1, c1, alu_val(op, w, x1, y1, c1)), k)
                == flag_at(alu_flags(op, w, x2, y2, c2, alu_val(op, w, x2, y2, c2)), k) by {
            lemma_fl_arith_idx_alu_mov(all, lo, k);
            if k == 0 || k == 3 || k == 4 || k == 5 {
                assert(!all);
                lemma_or_and_zero_alu_mov(p.sec, q.sec, wmask(w));
                lemma_pub_eq_alu_mov(p.sec, w, x1, x2);
                lemma_pub_eq_alu_mov(q.sec, w, y1, y2);
                lemma_alu_flags_cong_alu_mov(op, w, x1, x2, y1, y2, c1, c2);
            } else {
                assert(!lo);
                lemma_lanes_low(p.sec, x1, x2, 0);
                lemma_lanes_low(q.sec, y1, y2, 0);
                reveal_with_fuel(pow256, 2);
                lemma_flags_pfaf_alu_mov(op, w, x1, x2, y1, y2, c1);
            }
        }
    }
}

/// The two-run facts of an ALU op: the result's lanes, and the flags it makes public.
pub proof fn lemma_alu_two_alu_mov(f: Frame, op: Alu, w: Width, p: AbsVal, q: AbsVal, x1: u64, x2: u64, y1: u64, y2: u64, c1: bool,
    c2: bool, csec: bool, same: bool)
    requires
        w != Width::W16, (x1 as nat) < wmod(w), (x2 as nat) < wmod(w), (y1 as nat) < wmod(w), (y2 as nat) < wmod(w),
        val_ok(f, p, x1), val_ok(f, p, x2), val_ok(f, q, y1), val_ok(f, q, y2),
        lanes_eq(p.sec, x1, x2), lanes_eq(q.sec, y1, y2), !csec ==> c1 == c2, csec ==> (op is Adc || op is Sbb),
        same ==> (x1 == y1 && x2 == y2),
    ensures
        ({
            let r = alu_abs(op, w, p, q, csec, same);
            lanes_eq(r.sec, alu_val(op, w, x1, y1, c1), alu_val(op, w, x2, y2, c2))
        }),
        forall|k: int| 0 <= k < 6 && #[trigger] alu_fl(op, w, p, q, csec, same, alu_abs(op, w, p, q, csec, same))[k] is Pub
            ==> flag_at(alu_flags(op, w, x1, y1, c1, alu_val(op, w, x1, y1, c1)), k)
                == flag_at(alu_flags(op, w, x2, y2, c2, alu_val(op, w, x2, y2, c2)), k),
{
    if arith_alu_mov(op) {
        lemma_alu_lanes_arith_alu_mov(op, w, p, q, x1, x2, y1, y2, c1, c2, csec, same);
        lemma_flags_arith_pub_alu_mov(op, w, p, q, x1, x2, y1, y2, c1, c2, csec, same);
    } else {
        lemma_alu_lanes_logic_alu_mov(op, w, p, q, x1, x2, y1, y2, csec, same);
        let r = alu_abs(op, w, p, q, csec, same);
        let r1 = alu_val(op, w, x1, y1, c1);
        let r2 = alu_val(op, w, x2, y2, c2);
        lemma_alu_val_lt_alu_mov(op, w, x1, y1, c1);
        lemma_alu_val_lt_alu_mov(op, w, x2, y2, c2);
        lemma_flags_logic_pub_alu_mov(w, r.sec, r1, r2);
    }
}

} // verus!

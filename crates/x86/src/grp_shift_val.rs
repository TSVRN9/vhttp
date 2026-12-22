//! The values and flags of group `shift` (SDM Vol. 2 SAL/SAR/SHL/SHR, RCL/RCR/ROL/ROR, SHLD, SHRD), part of the CPU
//! spec, and their exec twins. The specs are phase ctasm's `sem_core` (18ce0032).
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::state::Flags;
use crate::xops::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// The raw count: an immediate, `cl` (the low byte of rcx), or the implicit 1 (SDM Vol. 2 SAL/SAR/SHL/SHR, opcode table).
pub open spec fn count_val(s: MState, c: Count) -> nat {
    match c { Count::Imm(k) => k as nat, Count::Cl => s.gpr[1] as nat % 256, Count::One => 1 }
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

// ---- exec ----

/// `2^t`.
pub fn pow2_x(t: u32) -> (r: u128)
    requires t <= 127,
    ensures r == pow2(t as nat), r >= 1,
{
    proof { vstd::arithmetic::power2::lemma_pow2_pos(t as nat); }
    if t < 64 {
        small_pow2_x(t) as u128
    } else {
        proof {
            vstd::arithmetic::power2::lemma2_to64();
            vstd::arithmetic::power2::lemma_pow2_adds(64, (t - 64) as nat);
            if t < 127 { vstd::arithmetic::power2::lemma_pow2_strictly_increases((t - 64) as nat, 63); }
        }
        let l = small_pow2_x(t - 64);
        0x1_0000_0000_0000_0000u128 * l as u128
    }
}

fn small_pow2_x(t: u32) -> (r: u64)
    requires t < 64,
    ensures r == pow2(t as nat), r <= 0x8000_0000_0000_0000,
{
    proof {
        vstd::arithmetic::power2::lemma2_to64();
        vstd::arithmetic::power2::lemma2_to64_rest();
        vstd::bits::lemma_u64_pow2_no_overflow(t as nat);
        vstd::bits::lemma_u64_shl_is_mul(1, t as u64);
        if t < 63 { vstd::arithmetic::power2::lemma_pow2_strictly_increases(t as nat, 63); }
    }
    1u64 << (t as u64)
}

/// The `n`-bit word `x` shifted left by `k`, the top `n - k` bits of `y` filling the low end: the parts do not overlap.
proof fn lemma_split(x: nat, y: nat, n: nat, k: nat)
    requires k <= n, y < pow2(n),
    ensures
        (x * pow2(k)) % pow2(n) == (x % pow2((n - k) as nat)) * pow2(k),
        y / pow2((n - k) as nat) < pow2(k),
        (x % pow2((n - k) as nat)) * pow2(k) + y / pow2((n - k) as nat) < pow2(n),
{
    let m = (n - k) as nat;
    let a = pow2(k) as int;
    let b = pow2(m) as int;
    vstd::arithmetic::power2::lemma_pow2_pos(k);
    vstd::arithmetic::power2::lemma_pow2_pos(m);
    vstd::arithmetic::power2::lemma_pow2_adds(k, m);
    assert(pow2(n) == a * b);
    vstd::arithmetic::div_mod::lemma_truncate_middle(x as int, a, b);
    assert(x * a == a * x) by (nonlinear_arith);
    assert(a * b == b * a) by (nonlinear_arith);
    vstd::arithmetic::div_mod::lemma_multiply_divide_lt(y as int, b, a);
    let r = x as int % b;
    let q = y as int / b;
    assert(a * r == r * a) by (nonlinear_arith);
    assert(r * a + q < a * b) by (nonlinear_arith)
        requires 0 <= r < b, 0 <= q < a, a > 0;
}

/// `(x * 2^k) % 2^n + y / 2^(n - k)`, which is below `2^n`, without the wide product.
fn join_x(x: u128, y: u128, n: u32, k: u32) -> (r: u128)
    requires k <= n <= 65, y < pow2(n as nat),
    ensures
        r == (x as nat * pow2(k as nat)) % pow2(n as nat) + y as nat / pow2((n - k) as nat),
        r < pow2(n as nat),
{
    let lo = x % pow2_x(n - k);
    let p = pow2_x(k);
    let q = y / pow2_x(n - k);
    let pn = pow2_x(n);
    proof { lemma_split(x as nat, y as nat, n as nat, k as nat); }
    lo * p + q
}

/// `x * 2^t` fits for a 64-bit `x` and `t <= 64`.
proof fn lemma_mul_fits(x: nat, t: nat)
    requires x <= u64::MAX, t <= 64,
    ensures x * pow2(t) <= u128::MAX,
{
    vstd::arithmetic::power2::lemma2_to64();
    if t < 64 { vstd::arithmetic::power2::lemma_pow2_strictly_increases(t, 64); }
    let p = pow2(t);
    assert(x * p <= u128::MAX) by (nonlinear_arith) requires x <= u64::MAX, p <= 0x1_0000_0000_0000_0000;
}

pub fn bit_x(x: u64, i: u32) -> (r: bool)
    requires i <= 127,
    ensures r == bit(x as nat, i as nat),
{
    (x as u128 / pow2_x(i)) % 2 == 1
}

pub fn wbits_x(w: Width) -> (n: u32)
    requires !(w is W16),
    ensures n == wbits(w), 8 <= n <= 64,
{
    match w { Width::W1 => 8, Width::W2 => 16, Width::W4 => 32, _ => 64 }
}

pub fn shift_count_x(w: Width, cnt: u64) -> (t: u32)
    ensures t == shift_count(w, cnt as nat), t < 64,
{
    if matches!(w, Width::W8) { (cnt % 64) as u32 } else { (cnt % 32) as u32 }
}

fn rc_count_x(w: Width, cnt: u64) -> (t: u32)
    requires !(w is W16),
    ensures t == rc_count(w, cnt as nat), t <= wbits(w),
{
    shift_count_x(w, cnt) % (wbits_x(w) + 1)
}

/// `rcl_ext(w, rc_ext(w, x, cf), t)`.
fn rcl_x(w: Width, x: u64, cf: bool, t: u32) -> (r: u128)
    requires !(w is W16), x < wmod(w), t <= wbits(w) + 1,
    ensures r == rcl_ext(w, rc_ext(w, x as nat, cf), t as nat),
{
    let m = wmod_x(w);
    let n = wbits_x(w);
    proof {
        lemma_wmod_pow2(w);
        vstd::arithmetic::power2::lemma_pow2_unfold((n + 1) as nat);
        vstd::arithmetic::div_mod::lemma_small_mod(x as nat, m as nat);
    }
    let e: u128 = x as u128 + if cf { m } else { 0 };
    join_x(e, e, n + 1, t)
}

/// SAR's result: the signed `x` divided by `2^t`, rounded down, modulo the width.
fn sar_x(w: Width, x: u64, t: u32) -> (r: u128)
    requires !(w is W16), x < wmod(w), t < 64,
    ensures r == (sx(w, x as nat) / pow2(t as nat) as int) % wmod(w) as int, r < wmod(w),
{
    let m = wmod_x(w);
    let p = pow2_x(t);
    let s = sx_x(w, x);
    proof { vstd::arithmetic::div_mod::lemma_small_mod(x as nat, m as nat); }
    if s >= 0 {
        assert(s as int / p as int <= s as int && s as int / p as int >= 0) by (nonlinear_arith)
            requires s >= 0, p >= 1;
        proof { vstd::arithmetic::div_mod::lemma_small_mod((s as int / p as int) as nat, m as nat); }
        s as u128 / p
    } else {
        // floor(s / p) is -1 - floor((-1 - s) / p)
        let u = (-1 - s) as u128;
        let q = u / p;
        assert(q <= u) by (nonlinear_arith) requires q == u as int / p as int, u >= 0, p >= 1;
        proof {
            lemma_floor_neg(u as int, p as int);
            vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(-1 - q as int, m as int);
            vstd::arithmetic::div_mod::lemma_small_mod((m - 1 - q) as nat, m as nat);
        }
        m - 1 - q
    }
}

proof fn lemma_floor_neg(u: int, p: int)
    requires u >= 0, p > 0,
    ensures (-1 - u) / p == -1 - u / p,
{
    let q = u / p;
    let r = u % p;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(u, p);
    vstd::arithmetic::div_mod::lemma_mod_bound(u, p);
    assert((-1 - q) * p + (p - 1 - r) == -1 - u) by (nonlinear_arith) requires u == p * q + r;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(-1 - u, p, -1 - q, p - 1 - r);
}

/// ROR's result by `c < n`: the low `c` bits of the `n`-bit `x` above the rest.
fn ror_x(x: u64, n: u32, c: u32) -> (r: u128)
    requires 8 <= n <= 64, c < n, x < pow2(n as nat),
    ensures
        r == x as nat / pow2(c as nat) + (x as nat * pow2((n - c) as nat)) % pow2(n as nat),
        r < pow2(n as nat),
{
    let k = n - c;
    let lo = x as u128 / pow2_x(c);
    proof {
        lemma_split(x as nat, x as nat, n as nat, k as nat);
        assert((n - k) as nat == c as nat);
    }
    let hi = join_x(x as u128, 0, n, k);
    proof {
        assert(0nat / pow2((n - k) as nat) == 0) by {
            vstd::arithmetic::power2::lemma_pow2_pos((n - k) as nat);
            vstd::arithmetic::div_mod::lemma_basic_div(0, pow2((n - k) as nat) as int);
        }
    }
    let pn = pow2_x(n);
    assert(lo + hi < pn);
    lo + hi
}

pub fn shift_val_x(op: Shift, w: Width, v: u64, cnt: u64, cf: bool) -> (r: u64)
    requires !(w is W16),
    ensures r == shift_val(op, w, v, cnt as nat, cf), r < wmod(w),
{
    let m = wmod_x(w);
    let x = trunc_x(w, v);
    let n = wbits_x(w);
    let t = shift_count_x(w, cnt);
    proof {
        lemma_wmod_pow2(w);
        lemma_mul_fits(x as nat, t as nat);
        vstd::arithmetic::power2::lemma_pow2_pos(t as nat);
    }
    let r: u128 = match op {
        Shift::Shl => (x as u128 * pow2_x(t)) % m,
        Shift::Shr => {
            let p = pow2_x(t);
            assert(x as int / p as int <= x as int) by (nonlinear_arith) requires x >= 0, p >= 1;
            x as u128 / p
        },
        Shift::Sar => sar_x(w, x, t),
        Shift::Rol => join_x(x as u128, x as u128, n, t % n),
        Shift::Ror => ror_x(x, n, t % n),
        Shift::Rcl => rcl_x(w, x, cf, rc_count_x(w, cnt)) % m,
        Shift::Rcr => rcl_x(w, x, cf, n + 1 - rc_count_x(w, cnt)) % m,
    };
    r as u64
}

pub fn flags_shift_x(op: Shift, w: Width, v: u64, cnt: u64, f: Flags) -> (g: Flags)
    requires !(w is W16),
    ensures g == flags_shift(op, w, v, cnt as nat, f),
{
    hide(shift_val);
    hide(rcl_ext);
    hide(flags_res);
    let x = trunc_x(w, v);
    let n = wbits_x(w);
    let t = shift_count_x(w, cnt);
    let cf = match f.cf { Some(c) => c, None => false };
    let r = shift_val_x(op, w, v, cnt, cf);
    assert(cf == (f.cf == Some(true)));
    if t == 0 {
        return f;
    }
    match op {
        Shift::Shl => {
            let c = if t <= n { bit_x(x, n - t) } else { false };
            Ops::flags_res_x(w, r, if t < n { Some(c) } else { None }, if t == 1 { Some(msb_x(w, r) != c) } else { None }, None)
        },
        Shift::Shr => Ops::flags_res_x(w, r, if t < n { Some(bit_x(x, t - 1)) } else { None },
            if t == 1 { Some(msb_x(w, x)) } else { None }, None),
        Shift::Sar => Ops::flags_res_x(w, r, Some(bit_x(x, if t <= n { t - 1 } else { n - 1 })),
            if t == 1 { Some(false) } else { None }, None),
        Shift::Rol => {
            let c = bit_x(r, 0);
            set_cf_of_x(f, Some(c), if t == 1 { Some(msb_x(w, r) != c) } else { None })
        },
        Shift::Ror => set_cf_of_x(f, Some(msb_x(w, r)),
            if t == 1 { Some(msb_x(w, r) != bit_x(r, n - 2)) } else { None }),
        Shift::Rcl | Shift::Rcr => flags_rc_x(matches!(op, Shift::Rcl), w, x, cnt, t, r, f),
    }
}

/// RCL's (`left`) and RCR's CF and OF, `r` the result and `t` the masked count.
fn flags_rc_x(left: bool, w: Width, x: u64, cnt: u64, t: u32, r: u64, f: Flags) -> (g: Flags)
    requires !(w is W16), x < wmod(w),
    ensures
        g == (match f.cf {
            None => set_cf_of(f, None, None),
            Some(c0) => {
                let tc = rc_count(w, cnt as nat);
                let e = rcl_ext(w, rc_ext(w, x as nat, c0), if left { tc } else { (wbits(w) + 1 - tc) as nat });
                let c = e >= wmod(w);
                set_cf_of(f, Some(c), if t != 1 { None } else if left { Some(msb(w, r as nat) != c) }
                    else { Some(msb(w, x as nat) != c0) })
            },
        }),
{
    match f.cf {
        None => set_cf_of_x(f, None, None),
        Some(c0) => {
            let n = wbits_x(w);
            let tc = rc_count_x(w, cnt);
            let e = rcl_x(w, x, c0, if left { tc } else { n + 1 - tc });
            let c = e >= wmod_x(w);
            set_cf_of_x(f, Some(c), if t != 1 { None } else if left { Some(msb_x(w, r) != c) } else { Some(msb_x(w, x) != c0) })
        },
    }
}

fn set_cf_of_x(f: Flags, cf: Option<bool>, of: Option<bool>) -> (g: Flags)
    ensures g == set_cf_of(f, cf, of),
{
    Flags { cf, of, ..f }
}

pub fn shd_val_x(left: bool, w: Width, v: u64, src: u64, cnt: u64) -> (r: Option<u64>)
    requires !(w is W16),
    ensures r == shd_val(left, w, v, src, cnt as nat), r matches Some(x) ==> x < wmod(w),
{
    let x = trunc_x(w, v);
    let y = trunc_x(w, src);
    let n = wbits_x(w);
    let t = shift_count_x(w, cnt);
    proof { lemma_wmod_pow2(w); }
    if t > n {
        None
    } else if left {
        Some(join_x(x as u128, y as u128, n, t) as u64)
    } else {
        // the same join with `dst` below: `(y % 2^t) * 2^(n - t) + x / 2^t`
        let r = join_x(y as u128, x as u128, n, n - t);
        assert((n - (n - t)) as nat == t as nat);
        Some(r as u64)
    }
}

pub fn flags_shd_x(left: bool, w: Width, v: u64, src: u64, cnt: u64, f: Flags) -> (g: Flags)
    requires !(w is W16),
    ensures g == flags_shd(left, w, v, src, cnt as nat, f),
{
    let x = trunc_x(w, v);
    let n = wbits_x(w);
    let t = shift_count_x(w, cnt);
    if t == 0 {
        return f;
    }
    match shd_val_x(left, w, v, src, cnt) {
        None => Flags { cf: None, pf: None, af: None, zf: None, sf: None, of: None },
        Some(r) => Ops::flags_res_x(w, r, Some(bit_x(x, if left { n - t } else { t - 1 })),
            if t == 1 { Some(msb_x(w, r) != msb_x(w, x)) } else { None }, None),
    }
}

// ---- witnesses (no `requires`) ----

/// Flags with only CF defined (0, 1) or none, for the witnesses below.
spec fn fz() -> Flags { Flags { cf: Some(false), pf: None, af: None, zf: None, sf: None, of: None } }
spec fn fo() -> Flags { Flags { cf: Some(true), pf: None, af: None, zf: None, sf: None, of: None } }
spec fn fu() -> Flags { Flags { cf: None, pf: None, af: None, zf: None, sf: None, of: None } }

/// Shifts against the SDM's Operation pseudocode (SAL/SAR/SHL/SHR), 8-
/// and 32-bit.
proof fn witness_flags() {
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

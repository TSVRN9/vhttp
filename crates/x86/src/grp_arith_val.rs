//! The values of group `arith` (SDM Vol. 2 NOT, NEG, INC, DEC, BSWAP, MUL, IMUL, DIV, IDIV), part of the CPU spec,
//! and their exec twins. NOT to BSWAP and MUL, IMUL are phase ctasm's `sem_arith` (18ce0032).
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::state::Flags;
use crate::xops::*;
use crate::xstate::XState;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// The `n` low bytes of `x` in reverse order (SDM Vol. 2 BSWAP).
pub open spec fn bsw(x: nat, n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { (x % 256) * pow2(((n - 1) * 8) as nat) + bsw(x / 256, (n - 1) as nat) }
}

/// CF = OF = `c`; SF, ZF, AF and PF undefined (SDM Vol. 2 MUL, IMUL: Flags Affected).
pub open spec fn mul_flags(c: bool) -> Flags {
    Flags { cf: Some(c), pf: None, af: None, zf: None, sf: None, of: Some(c) }
}

/// All six undefined (SDM Vol. 2 DIV, IDIV: Flags Affected).
pub open spec fn div_flags() -> Flags {
    Flags { cf: None, pf: None, af: None, zf: None, sf: None, of: None }
}

/// The result and flags of `op` on the `w`-wide `v` (SDM Vol. 2 NOT: no flags; NEG: as `0 - v`; INC, DEC: CF as it
/// was; BSWAP: a 32- or 64-bit register, no flags).
pub open spec fn un_val(op: Unary, w: Width, v: u64, f: Flags, reg: bool) -> Option<(u64, Flags)> {
    let x = v as nat % wmod(w);
    match op {
        Unary::Not => Some(((wmod(w) - 1 - x) as u64, f)),
        Unary::Neg => Some((((wmod(w) - x) as nat % wmod(w)) as u64, flags_sub(w, 0, v, false))),
        Unary::Inc => {
            let g = flags_add(w, v, 1, false);
            Some((((x + 1) % wmod(w)) as u64, Flags { cf: f.cf, ..g }))
        },
        Unary::Dec => {
            let g = flags_sub(w, v, 1, false);
            Some((((x + wmod(w) - 1) as nat % wmod(w)) as u64, Flags { cf: f.cf, ..g }))
        },
        Unary::Bswap => if reg && (w == Width::W4 || w == Width::W8) { Some((bsw(x, width_bytes(w)) as u64, f)) } else { None },
    }
}

/// IMUL r, r/m[, imm] (SDM Vol. 2 IMUL): the signed product of the `w`-wide `a` and `y` truncated to `w`, and CF = OF =
/// whether it did not fit.
pub open spec fn imul_val(w: Width, a: u64, y: u64) -> (u64, bool) {
    let p = sx(w, a as nat) * sx(w, y as nat);
    let r = (p % wmod(w) as int) as u64;
    (r, p != sx(w, r as nat))
}

/// The high half of the implicit dividend: AH at W1, else DX/EDX/RDX (SDM Vol. 2 DIV, table of operand sizes).
pub open spec fn div_hi(w: Width, rax: u64, rdx: u64) -> nat {
    if w == Width::W1 { rax as nat / 0x100 % 0x100 } else { rdx as nat % wmod(w) }
}

/// AX, DX:AX, EDX:EAX or RDX:RAX as an unsigned value.
pub open spec fn dividend(w: Width, rax: u64, rdx: u64) -> nat {
    div_hi(w, rax, rdx) * wmod(w) + rax as nat % wmod(w)
}

/// MUL (SDM Vol. 2 MUL): the double-width unsigned product of the accumulator and `b`; CF = OF = the high half is not zero.
pub open spec fn mul_val(w: Width, b: u64, rax: u64) -> (nat, nat, Flags) {
    let m = wmod(w) as int;
    let p = (rax as nat % wmod(w)) as int * (b as nat % wmod(w)) as int;
    ((p % m) as nat, ((p / m) % m) as nat, mul_flags((p / m) % m != 0))
}

/// IMUL r/m (SDM Vol. 2 IMUL, one operand): the signed product; CF = OF = it is not the sign extension of its low half.
pub open spec fn imul1_val(w: Width, b: u64, rax: u64) -> (nat, nat, Flags) {
    let m = wmod(w) as int;
    let p = sx(w, rax as nat % wmod(w)) * sx(w, b as nat);
    ((p % m) as nat, ((p / m) % m) as nat, mul_flags(p != sx(w, (p % m) as nat)))
}

/// DIV (SDM Vol. 2 DIV): unsigned; #DE (`None`) on a zero divisor or a quotient of `w`'s modulus or more.
pub open spec fn div_val(w: Width, b: u64, rax: u64, rdx: u64) -> Option<(nat, nat, Flags)> {
    let n = dividend(w, rax, rdx) as int;
    let d = (b as nat % wmod(w)) as int;
    if d == 0 || n / d >= wmod(w) as int { None } else { Some(((n / d) as nat, (n % d) as nat, div_flags())) }
}

/// The signs and magnitudes of IDIV's operands, `m` the modulus: of the signed dividend `hi:lo`, then of the signed `b`.
pub open spec fn idiv_mags(m: int, b: int, hi: int, lo: int) -> (bool, int, bool, int) {
    let u = hi * m + lo;
    let n = if u >= m * m / 2 { u - m * m } else { u };
    let d = if b >= m / 2 { b - m } else { b };
    (n < 0, if n < 0 { -n } else { n }, d < 0, if d < 0 { -d } else { d })
}

/// IDIV's result from the magnitudes' quotient `qa` and remainder `ta`: the quotient negative when the signs differ, the
/// remainder with the dividend's sign; `None` if the quotient is outside `[-m/2, m/2)`; both modulo `m`.
pub open spec fn idiv_fix(m: int, nn: bool, dn: bool, qa: int, ta: int) -> Option<(int, int)> {
    let q = if nn != dn { -qa } else { qa };
    let t = if nn { -ta } else { ta };
    if q < -(m / 2) || q >= m / 2 { None } else { Some((q % m, t % m)) }
}

/// IDIV (SDM Vol. 2 IDIV): signed, the quotient truncated toward zero and the remainder of the dividend's sign, so both
/// by magnitudes; #DE (`None`) on a zero divisor or a quotient outside `[-wmod/2, wmod/2)`.
pub open spec fn idiv_val(w: Width, b: u64, rax: u64, rdx: u64) -> Option<(nat, nat, Flags)> {
    let m = wmod(w) as int;
    let (nn, na, dn, da) = idiv_mags(m, (b as nat % wmod(w)) as int, div_hi(w, rax, rdx) as int, (rax as nat % wmod(w)) as int);
    if da == 0 {
        None
    } else {
        match idiv_fix(m, nn, dn, na / da, na % da) {
            Some((q, r)) => Some((q as nat, r as nat, div_flags())),
            None => None,
        }
    }
}

/// MUL, IMUL, DIV, IDIV of the `w`-wide source `b`: the low result (product, or quotient), the high one (product, or
/// remainder) and the flags; `None` is #DE.
pub open spec fn muldiv_val(op: MulDiv, w: Width, b: u64, rax: u64, rdx: u64) -> Option<(nat, nat, Flags)> {
    match op {
        MulDiv::Mul => Some(mul_val(w, b, rax)),
        MulDiv::Imul => Some(imul1_val(w, b, rax)),
        MulDiv::Div => div_val(w, b, rax, rdx),
        MulDiv::Idiv => idiv_val(w, b, rax, rdx),
    }
}

/// The GPRs after writing `lo` to AL/AX/EAX/RAX and `hi` to AH/DX/EDX/RDX (SDM Vol. 1 §3.4.1.1 for the merge).
pub open spec fn put_pair(g: Seq<u64>, w: Width, lo: nat, hi: nat) -> Seq<u64> {
    if w == Width::W1 {
        g.update(0, merge_gpr(g[0], Width::W2, (hi * 0x100 + lo) as u64))
    } else {
        g.update(0, merge_gpr(g[0], w, lo as u64)).update(2, merge_gpr(g[2], w, hi as u64))
    }
}

/// The source width of CBW (W2), CWDE (W4) and CDQE (W8).
pub open spec fn half(w: Width) -> Option<Width> {
    match w { Width::W2 => Some(Width::W1), Width::W4 => Some(Width::W2), Width::W8 => Some(Width::W4), _ => None }
}

// ---- exec ----

fn bsw_x(x: u64, n: u32) -> (r: u64)
    requires n <= 8,
    ensures r == bsw(x as nat, n as nat),
{
    let mut y = x;
    let mut r: u64 = 0;
    let mut k: u32 = n;
    proof {
        vstd::arithmetic::power2::lemma2_to64();
        assert(0 * pow2((8 * n) as nat) == 0);
    }
    while k > 0
        invariant
            k <= n <= 8, r < pow2((8 * (n - k)) as nat),
            bsw(x as nat, n as nat) == r as nat * pow2((8 * k) as nat) + bsw(y as nat, k as nat),
        decreases k,
    {
        let b = y % 256;
        proof {
            let lo = (8 * (k - 1)) as nat;
            let hi = (8 * (n - k)) as nat;
            vstd::arithmetic::power2::lemma2_to64();
            vstd::arithmetic::power2::lemma2_to64_rest();
            vstd::arithmetic::power2::lemma_pow2_adds(8, lo);
            vstd::arithmetic::power2::lemma_pow2_adds(hi, 8);
            assert((8 * k) as nat == 8 + lo);
            assert((8 * (n - (k - 1))) as nat == hi + 8);
            if hi < 56 { vstd::arithmetic::power2::lemma_pow2_strictly_increases(hi, 56); }
            let p = pow2(lo);
            assert(r as nat * (0x100 * p) + b as nat * p == (r as nat * 0x100 + b as nat) * p) by (nonlinear_arith);
            assert(bsw(y as nat, k as nat) == b as nat * p + bsw(y as nat / 256, (k - 1) as nat)) by {
                assert(((k - 1) * 8) as nat == lo);
            }
        }
        r = r * 256 + b;
        y = y / 256;
        k = k - 1;
    }
    proof {
        vstd::arithmetic::power2::lemma2_to64();
        assert(r as nat * 1 == r as nat);
    }
    r
}

/// `p` modulo `w`, and `floor(p / wmod(w))` modulo `w`, of the signed `p`: those of `p + 2^128`, a multiple of
/// `wmod(w)^2` away.
fn split_signed_x(w: Width, p: i128) -> (r: (u128, u128))
    requires !(w is W16),
    ensures r.0 == p as int % wmod(w) as int, r.1 == (p as int / wmod(w) as int) % wmod(w) as int,
        r.0 < wmod(w), r.1 < wmod(w),
{
    let m = wmod_x(w);
    let u: u128 = if p >= 0 { p as u128 } else { u128::MAX - (-(p + 1)) as u128 };
    proof {
        let mi = m as int;
        let k: int = match w {
            Width::W1 => 0x1_0000_0000_0000_0000_0000_0000_0000,
            Width::W2 => 0x1_0000_0000_0000_0000_0000_0000,
            Width::W4 => 0x1_0000_0000_0000_0000,
            _ => 1,
        };
        let two128: int = 0x1_0000_0000_0000_0000int * 0x1_0000_0000_0000_0000int;
        assert(mi * (mi * k) == two128);
        if p < 0 {
            assert(u as int == mi * (mi * k) + p as int);
            vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(mi * k, p as int, mi);
            vstd::arithmetic::div_mod::lemma_div_multiples_vanish_fancy(mi * k, p as int % mi, mi);
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(p as int, mi);
            vstd::arithmetic::div_mod::lemma_mod_bound(p as int, mi);
            let q = p as int / mi;
            let t = p as int % mi;
            assert(u as int == mi * (mi * k + q) + t) by (nonlinear_arith)
                requires u as int == mi * (mi * k) + p as int, p as int == mi * q + t;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(u as int, mi, mi * k + q, t);
            vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(k, q, mi);
        }
    }
    (u % m, (u / m) % m)
}

pub fn put_pair_x(s: &mut XState, w: Width, lo: u64, hi: u64)
    requires old(s).wf(), !(w is W16), lo < wmod(w), hi < wmod(w),
    ensures
        final(s).wf(),
        final(s)@ == (MState { gpr: put_pair(old(s)@.gpr, w, lo as nat, hi as nat), ..old(s)@ }),
{
    let ghost g0 = s@.gpr;
    if matches!(w, Width::W1) {
        let a = merge_gpr_x(s.gpr[0], Width::W2, hi * 0x100 + lo);
        s.gpr[0] = a;
    } else {
        let a = merge_gpr_x(s.gpr[0], w, lo);
        let d = merge_gpr_x(s.gpr[2], w, hi);
        s.gpr[0] = a;
        s.gpr[2] = d;
    }
    assert(s@.gpr =~= put_pair(g0, w, lo as nat, hi as nat));
}

fn mul_x(w: Width, b: u64, rax: u64) -> (r: (u64, u64, Flags))
    requires !(w is W16), b < wmod(w),
    ensures mul_val(w, b, rax) == (r.0 as nat, r.1 as nat, r.2), r.0 < wmod(w), r.1 < wmod(w),
{
    let m = wmod_x(w);
    let a = trunc_x(w, rax);
    proof { vstd::arithmetic::div_mod::lemma_small_mod(b as nat, m as nat); }
    assert(a as int * b as int <= 0xffff_ffff_ffff_ffff * 0xffff_ffff_ffff_ffff && a as int * b as int >= 0)
        by (nonlinear_arith) requires 0 <= a <= 0xffff_ffff_ffff_ffff, 0 <= b <= 0xffff_ffff_ffff_ffff;
    let p = a as u128 * b as u128;
    let lo = (p % m) as u64;
    let hi = ((p / m) % m) as u64;
    let c = hi != 0;
    (lo, hi, Flags { cf: Some(c), pf: None, af: None, zf: None, sf: None, of: Some(c) })
}

fn imul1_x(w: Width, b: u64, rax: u64) -> (r: (u64, u64, Flags))
    requires !(w is W16),
    ensures imul1_val(w, b, rax) == (r.0 as nat, r.1 as nat, r.2), r.0 < wmod(w), r.1 < wmod(w),
{
    let a = trunc_x(w, rax);
    let p = sprod_x(w, a, b);
    let (l, h) = split_signed_x(w, p);
    let c = p != sx_x(w, l as u64);
    (l as u64, h as u64, Flags { cf: Some(c), pf: None, af: None, zf: None, sf: None, of: Some(c) })
}

/// The signed product of the `w`-wide `a` and `b`: its value and the bounds it keeps.
fn sprod_x(w: Width, a: u64, b: u64) -> (p: i128)
    requires !(w is W16),
    ensures p == sx(w, a as nat) * sx(w, b as nat),
{
    let x = sx_x(w, a);
    let y = sx_x(w, b);
    proof { lemma_sprod(x as int, y as int); }
    x * y
}

/// The product truncated to `w`, and whether it did not fit.
pub fn imul_x(w: Width, a: u64, b: u64) -> (r: (u64, bool))
    requires !(w is W16),
    ensures r == imul_val(w, a, b),
{
    let p = sprod_x(w, a, b);
    let (l, _) = split_signed_x(w, p);
    let m = wmod_x(w);
    let t = l as u64;
    (t, p != sx_x(w, t))
}

fn div_x(w: Width, b: u64, rax: u64, rdx: u64) -> (r: Option<(u64, u64, Flags)>)
    requires !(w is W16), b < wmod(w),
    ensures
        match div_val(w, b, rax, rdx) {
            Some((lo, hi, f)) => r matches Some((a, d, g)) && a == lo && d == hi && g == f && a < wmod(w) && d < wmod(w),
            None => r is None,
        },
{
    let m = wmod_x(w);
    let a = trunc_x(w, rax);
    let hi: u64 = if matches!(w, Width::W1) { rax / 0x100 % 0x100 } else { trunc_x(w, rdx) };
    proof {
        vstd::arithmetic::div_mod::lemma_small_mod(b as nat, m as nat);
        lemma_double(hi as int, a as int, m as int);
    }
    assert(dividend(w, rax, rdx) == hi * m + a);
    let n = hi as u128 * m + a as u128;
    if b == 0 {
        return None;
    }
    let q = n / b as u128;
    if q >= m {
        return None;
    }
    let t = n % b as u128;
    Some((q as u64, t as u64, Flags { cf: None, pf: None, af: None, zf: None, sf: None, of: None }))
}

/// `muldiv_val` in `u128` and `i128`.
pub fn muldiv_x(op: MulDiv, w: Width, b: u64, rax: u64, rdx: u64) -> (r: Option<(u64, u64, Flags)>)
    requires !(w is W16), b < wmod(w),
    ensures
        match muldiv_val(op, w, b, rax, rdx) {
            Some((lo, hi, f)) => r matches Some((a, d, g)) && a == lo && d == hi && g == f && a < wmod(w) && d < wmod(w),
            None => r is None,
        },
{
    match op {
        MulDiv::Mul => Some(mul_x(w, b, rax)),
        MulDiv::Imul => Some(imul1_x(w, b, rax)),
        MulDiv::Div => div_x(w, b, rax, rdx),
        MulDiv::Idiv => idiv_x(w, b, rax, rdx),
    }
}

/// A product of two signed 64-bit values fits `i128`.
proof fn lemma_sprod(x: int, y: int)
    requires -0x8000_0000_0000_0000 <= x < 0x8000_0000_0000_0000, -0x8000_0000_0000_0000 <= y < 0x8000_0000_0000_0000,
    ensures -0x4000_0000_0000_0000_0000_0000_0000_0000 <= x * y <= 0x4000_0000_0000_0000_0000_0000_0000_0000,
{
    let h = 0x8000_0000_0000_0000int;
    assert(-h * h <= x * y <= h * h) by (nonlinear_arith) requires -h <= x <= h, -h <= y <= h, h >= 0;
}

spec fn t2_64() -> int { 0x1_0000_0000_0000_0000 }

/// A double-width value `hi:lo` of an even modulus `m <= 2^64`: it fits `u128`, and its sign is `hi`'s.
proof fn lemma_double(hi: int, lo: int, m: int)
    requires 0 <= hi < m, 0 <= lo < m, m <= 0x1_0000_0000_0000_0000, m % 2 == 0,
    ensures
        0 <= hi * m + lo < m * m <= t2_64() * t2_64(),
        hi * m + lo >= m * m / 2 <==> hi >= m / 2,
{
    let t = 0x1_0000_0000_0000_0000int;
    assert(m * m <= t * t) by (nonlinear_arith) requires 0 <= m <= t;
    assert(0 <= hi * m + lo < m * m) by (nonlinear_arith) requires 0 <= hi < m, 0 <= lo < m;
    let h = m / 2;
    assert(m * m == 2 * (h * m)) by (nonlinear_arith) requires m == 2 * h;
    if hi >= h {
        assert(hi * m >= h * m) by (nonlinear_arith) requires hi >= h, m >= 0;
    } else {
        assert(hi * m + lo < h * m) by (nonlinear_arith) requires hi + 1 <= h, 0 <= lo < m, hi >= 0;
    }
}

fn idiv_mags_x(m: u128, b: u64, hi: u64, lo: u64) -> (r: (bool, u128, bool, u128))
    requires m <= 0x1_0000_0000_0000_0000, m % 2 == 0, b < m, hi < m, lo < m,
    ensures
        idiv_mags(m as int, b as int, hi as int, lo as int) == (r.0, r.1 as int, r.2, r.3 as int),
        r.3 == 0 <==> b == 0,
        r.3 <= m,
{
    proof { lemma_double(hi as int, lo as int, m as int); }
    let nn = hi as u128 >= m / 2;
    let na: u128 = if nn {
        proof {
            assert((m - 1 - hi) * m + (m - lo) == m * m - (hi * m + lo)) by (nonlinear_arith);
            assert((m - 1 - hi) * m >= 0) by (nonlinear_arith) requires hi < m, m >= 0;
        }
        (m - 1 - hi as u128) * m + (m - lo as u128)
    } else {
        hi as u128 * m + lo as u128
    };
    let dn = b as u128 >= m / 2;
    let da: u128 = if dn { m - b as u128 } else { b as u128 };
    (nn, na, dn, da)
}

fn idiv_fix_x(m: u128, nn: bool, dn: bool, qa: u128, ta: u128) -> (r: Option<(u64, u64)>)
    requires 0x100 <= m <= 0x1_0000_0000_0000_0000, m % 2 == 0, ta < m,
    ensures
        match idiv_fix(m as int, nn, dn, qa as int, ta as int) {
            Some((q, t)) => r matches Some((a, c)) && a == q && c == t && a < m && c < m,
            None => r is None,
        },
{
    let qn = nn != dn;
    if (qn && qa > m / 2) || (!qn && qa >= m / 2) {
        return None;
    }
    let q: u128 = if qn { (m - qa) % m } else { qa };
    let t: u128 = if nn { (m - ta) % m } else { ta };
    proof {
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(-(qa as int), m as int);
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(-(ta as int), m as int);
        if !qn { vstd::arithmetic::div_mod::lemma_small_mod(qa as nat, m as nat); }
        if !nn { vstd::arithmetic::div_mod::lemma_small_mod(ta as nat, m as nat); }
    }
    Some((q as u64, t as u64))
}

fn idiv_x(w: Width, b: u64, rax: u64, rdx: u64) -> (r: Option<(u64, u64, Flags)>)
    requires !(w is W16), b < wmod(w),
    ensures
        match idiv_val(w, b, rax, rdx) {
            Some((lo, hi, f)) => r matches Some((a, d, g)) && a == lo && d == hi && g == f && a < wmod(w) && d < wmod(w),
            None => r is None,
        },
{
    let m = wmod_x(w);
    let lo = trunc_x(w, rax);
    let hi: u64 = if matches!(w, Width::W1) { rax / 0x100 % 0x100 } else { trunc_x(w, rdx) };
    proof { vstd::arithmetic::div_mod::lemma_small_mod(b as nat, m as nat); }
    let (nn, na, dn, da) = idiv_mags_x(m, b, hi, lo);
    if da == 0 {
        return None;
    }
    let qa = na / da;
    let ta = na % da;
    assert(da <= m);
    match idiv_fix_x(m, nn, dn, qa, ta) {
        Some((q, t)) => Some((q, t, Flags { cf: None, pf: None, af: None, zf: None, sf: None, of: None })),
        None => None,
    }
}

pub fn un_x(op: Unary, w: Width, v: u64, f: Flags, reg: bool) -> (r: Option<(u64, Flags)>)
    requires !(w is W16),
    ensures r == un_val(op, w, v, f, reg),
{
    let m = wmod_x(w);
    let x = trunc_x(w, v) as u128;
    match op {
        Unary::Not => Some(((m - 1 - x) as u64, f)),
        Unary::Neg => Some((((m - x) % m) as u64, Ops::flags_sub_x(w, 0, v, false))),
        Unary::Inc => {
            let g = Ops::flags_add_x(w, v, 1, false);
            Some((((x + 1) % m) as u64, Flags { cf: f.cf, ..g }))
        },
        Unary::Dec => {
            let g = Ops::flags_sub_x(w, v, 1, false);
            Some((((x + m - 1) % m) as u64, Flags { cf: f.cf, ..g }))
        },
        Unary::Bswap => if reg && matches!(w, Width::W4 | Width::W8) {
            let n: u32 = if matches!(w, Width::W4) { 4 } else { 8 };
            Some((bsw_x(x as u64, n), f))
        } else {
            None
        },
    }
}

/// The `h`-wide low part of `x`, sign-extended to `w`.
pub fn extend_x(h: Width, w: Width, x: u64) -> (r: u64)
    requires !(h is W16), !(w is W16), wmod(h) <= wmod(w),
    ensures r == (sx(h, x as nat % wmod(h)) % wmod(w) as int) as u64,
{
    let t = sx_x(h, trunc_x(h, x));
    let m = wmod_x(w);
    let n = wmod_x(h);
    proof {
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish(t as int, m as int);
        if t >= 0 { vstd::arithmetic::div_mod::lemma_small_mod(t as nat, m as nat); }
        else { vstd::arithmetic::div_mod::lemma_small_mod((m + t) as nat, m as nat); }
    }
    if t >= 0 { t as u64 } else { (m as i128 + t) as u64 }
}

// ---- witnesses ----

/// Divisions by hand: `div` 100 by 7 is 14 rem 2; `idiv` -7 by 2 (AX = 0xfff9) is -3 rem -1; -128 by -1 is #DE.
proof fn witness_div() {
    assert(muldiv_val(MulDiv::Div, Width::W1, 7, 100, 0) == Some((14nat, 2nat, div_flags()))) by (compute_only);
    assert(muldiv_val(MulDiv::Idiv, Width::W1, 2, 0xfff9, 0) == Some((0xfdnat, 0xffnat, div_flags()))) by (compute_only);
    assert(muldiv_val(MulDiv::Idiv, Width::W1, 0xff, 0xff80, 0) is None) by (compute_only);
    assert(muldiv_val(MulDiv::Div, Width::W4, 0, 1, 0) is None) by (compute_only);
}

} // verus!

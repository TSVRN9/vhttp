//! Instruction group `sse`, the exec twins of `grp_sse_val`: each lane of a packed result is computed into an array,
//! which one loop packs (`pack_x`).
use crate::grp_sse_val::*;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma_pow2_adds, lemma_pow2_pos, pow2};
#[cfg(verus_keep_ghost)]
use vstd::bits::*;
use vstd::prelude::*;

verus! {

/// 2^n.
pub fn pow2_x(n: u32) -> (r: u128)
    requires n < 128,
    ensures r == pow2(n as nat), r > 0,
{
    proof {
        lemma2_to64();
        lemma_pow2_pos(n as nat);
    }
    if n < 64 {
        proof {
            lemma_u64_pow2_no_overflow(n as nat);
            lemma_u64_shl_is_mul(1u64, n as u64);
        }
        (1u64 << (n as u64)) as u128
    } else {
        let e: u32 = n - 64;
        proof {
            lemma_u64_pow2_no_overflow(e as nat);
            lemma_u64_shl_is_mul(1u64, e as u64);
            lemma_pow2_adds(64, e as nat);
        }
        let h = 1u64 << (e as u64);
        assert(0x1_0000_0000_0000_0000 * h <= u128::MAX) by (nonlinear_arith) requires h <= u64::MAX;
        0x1_0000_0000_0000_0000u128 * (h as u128)
    }
}

/// Lane `k` of width `bw` of `x`.
pub fn lane_x(x: u128, bw: u32, k: u32) -> (r: u64)
    requires 0 < bw <= 64, k < 128, bw * k + bw <= 128,
    ensures r == lane(x, bw as nat, k as nat), (r as nat) < pow2(bw as nat),
{
    assert(bw * k < 128) by (nonlinear_arith) requires bw * k + bw <= 128, bw > 0;
    let sh = bw * k;
    let t = x >> (sh as u128);
    proof { lemma_u128_shr_is_div(x, sh as u128); }
    let m = pow2_x(bw);
    let r = t % m;
    proof {
        lemma2_to64();
        if bw < 64 {
            vstd::arithmetic::power2::lemma_pow2_strictly_increases(bw as nat, 64);
        }
    }
    r as u64
}

/// The array of lane values as a lane function.
pub open spec fn arr_fn(a: Seq<u64>) -> spec_fn(nat) -> nat { |j: nat| a[j as int] as nat }

/// `pack` of the first `n` entries of `a`.
pub fn pack_x(bw: u32, n: u32, a: &[u64; 16]) -> (r: u128)
    requires 0 < bw <= 64, n <= 16, bw * n <= 128,
    ensures r as nat == pack(bw as nat, n as nat, arr_fn(a@)),
{
    let ghost f = arr_fn(a@);
    let mut acc: u128 = 0;
    let mut j: u32 = 0;
    while j < n
        invariant
            0 < bw <= 64, n <= 16, bw * n <= 128, j <= n, f == arr_fn(a@),
            acc as nat == pack(bw as nat, j as nat, f),
        decreases n - j,
    {
        assert(bw * j + bw <= bw * n && bw * j < 128) by (nonlinear_arith) requires j < n, bw > 0, bw * n <= 128;
        let v = lane_x(a[j as usize] as u128, bw, 0);
        let sh = bw * j;
        proof {
            let b = bw as nat;
            let jj = j as nat;
            assert(b * 0 == 0) by (nonlinear_arith);
            lemma2_to64();
            lemma_pow2_128();
            assert(v as nat == f(jj) % pow2(b));
            lemma_pack_bound(b, jj + 1, f);
            assert(b * (jj + 1) == sh + bw) by (nonlinear_arith) requires sh == b * jj, bw == b;
            if sh + bw < 128 {
                vstd::arithmetic::power2::lemma_pow2_strictly_increases((sh + bw) as nat, 128);
            }
            assert(pack(b, jj + 1, f) == acc + v * pow2(sh as nat));
        }
        let t = pow2_x(sh);
        assert(v * t <= u128::MAX - acc);
        acc = acc + (v as u128) * t;
        j = j + 1;
    }
    acc
}

/// The low dword or lane of `d`/`s` that lane `j` of an unpack takes.
fn unpack_lane_x(hi: bool, bw: u32, d: u128, s: u128, j: u32) -> (r: u64)
    requires bw == 8 || bw == 16 || bw == 32 || bw == 64, j < 128u32 / bw,
    ensures r == unpack_lane(hi, bw as nat, d, s, j as nat),
{
    let k = j / 2 + if hi { (128 / bw) / 2 } else { 0 };
    assert(k < 128u32 / bw);
    assert(bw * k + bw <= 128) by (nonlinear_arith)
        requires k < 128u32 / bw, bw == 8 || bw == 16 || bw == 32 || bw == 64;
    if j % 2 == 0 { lane_x(d, bw, k) } else { lane_x(s, bw, k) }
}

/// The two's-complement reading of a lane of up to 32 bits.
fn sxn_x(bw: u32, x: u64) -> (r: i64)
    requires bw == 8 || bw == 16 || bw == 32, (x as nat) < pow2(bw as nat),
    ensures r == sxn(bw as nat, x as nat), -0x8000_0000 <= r < 0x8000_0000,
{
    proof { lemma2_to64(); }
    let (half, full): (u64, i64) = if bw == 8 { (0x80, 0x100) } else if bw == 16 { (0x8000, 0x1_0000) }
        else { (0x8000_0000, 0x1_0000_0000) };
    if x < half { x as i64 } else { x as i64 - full }
}

fn sel_x(imm: u8, j: u32) -> (r: u32)
    requires j < 4,
    ensures r == sel(imm, j as nat), r < 4,
{
    let sh: u8 = (2 * j) as u8;
    let t = imm >> sh;
    proof {
        lemma_u8_shr_is_div(imm, sh);
    }
    assert(t & 3 == t % 4) by (bit_vector);
    (t & 3) as u32
}

fn usat8_x(v: i64) -> (r: u64)
    ensures r == usat8(v as int),
{
    if v < 0 { 0 } else if v > 255 { 255 } else { v as u64 }
}

fn lane_bw_x(op: Sse) -> (r: Option<u32>)
    ensures
        match lane_bw(op) { Some(b) => r is Some && r->Some_0 == b, None => r is None },
        r matches Some(b) ==> b == 8 || b == 16 || b == 32 || b == 64,
{
    match op {
        Sse::Punpcklbw | Sse::Punpckhbw | Sse::Pcmpeqb | Sse::Pcmpgtb | Sse::Packuswb | Sse::Paddb | Sse::Pminub
            | Sse::Pmaxub => Some(8),
        Sse::Punpcklwd | Sse::Punpckhwd | Sse::Pshuflw | Sse::Pshufhw => Some(16),
        Sse::Punpckldq | Sse::Punpckhdq | Sse::Pcmpeqd | Sse::Pcmpgtd | Sse::Pshufd | Sse::Paddd | Sse::Psubd => Some(32),
        Sse::Punpcklqdq | Sse::Punpckhqdq | Sse::Movlhps | Sse::Paddq | Sse::Pmuludq => Some(64),
        _ => None,
    }
}

/// Lane `j` of a packed row's result, up to the lane's modulus.
fn lane_res_x(op: Sse, d: u128, s: u128, imm: u8, j: u32, bw: u32) -> (r: u64)
    requires lane_bw(op) == Some(bw as nat), bw == 8 || bw == 16 || bw == 32 || bw == 64, j < 128u32 / bw,
    ensures r as nat % pow2(bw as nat) == lane_res(op, d, s, imm, j as nat) % pow2(bw as nat),
{
    proof {
        lemma2_to64();
        assert(bw * j + bw <= 128) by (nonlinear_arith) requires j < 128u32 / bw, bw == 8 || bw == 16 || bw == 32 || bw == 64;
    }
    match op {
        Sse::Punpcklbw => unpack_lane_x(false, 8, d, s, j),
        Sse::Punpcklwd => unpack_lane_x(false, 16, d, s, j),
        Sse::Punpckldq => unpack_lane_x(false, 32, d, s, j),
        Sse::Punpcklqdq | Sse::Movlhps => unpack_lane_x(false, 64, d, s, j),
        Sse::Punpckhbw => unpack_lane_x(true, 8, d, s, j),
        Sse::Punpckhwd => unpack_lane_x(true, 16, d, s, j),
        Sse::Punpckhdq => unpack_lane_x(true, 32, d, s, j),
        Sse::Punpckhqdq => unpack_lane_x(true, 64, d, s, j),
        Sse::Pcmpeqb => if lane_x(d, 8, j) == lane_x(s, 8, j) { 255 } else { 0 },
        Sse::Pcmpeqd => if lane_x(d, 32, j) == lane_x(s, 32, j) { 0xffff_ffff } else { 0 },
        Sse::Pcmpgtb => if sxn_x(8, lane_x(d, 8, j)) > sxn_x(8, lane_x(s, 8, j)) { 255 } else { 0 },
        Sse::Pcmpgtd => if sxn_x(32, lane_x(d, 32, j)) > sxn_x(32, lane_x(s, 32, j)) { 0xffff_ffff } else { 0 },
        Sse::Packuswb => if j < 8 { usat8_x(sxn_x(16, lane_x(d, 16, j))) } else { usat8_x(sxn_x(16, lane_x(s, 16, j - 8))) },
        Sse::Paddb => lane_x(d, 8, j) + lane_x(s, 8, j),
        Sse::Paddd => lane_x(d, 32, j) + lane_x(s, 32, j),
        Sse::Paddq => {
            let a = lane_x(d, 64, j);
            let b = lane_x(s, 64, j);
            let t = a as u128 + b as u128;
            let r = (t % 0x1_0000_0000_0000_0000u128) as u64;
            proof { lemma_mod_twice(t as int, 0x1_0000_0000_0000_0000int); }
            r
        },
        Sse::Psubd => lane_x(d, 32, j) + 0x1_0000_0000 - lane_x(s, 32, j),
        Sse::Pmuludq => {
            let a = lane_x(d, 32, 2 * j);
            let b = lane_x(s, 32, 2 * j);
            assert(a * b <= u64::MAX) by (nonlinear_arith) requires a < 0x1_0000_0000u64, b < 0x1_0000_0000u64;
            a * b
        },
        Sse::Pminub => {
            let a = lane_x(d, 8, j);
            let b = lane_x(s, 8, j);
            if a <= b { a } else { b }
        },
        Sse::Pmaxub => {
            let a = lane_x(d, 8, j);
            let b = lane_x(s, 8, j);
            if a >= b { a } else { b }
        },
        Sse::Pshufd => lane_x(s, 32, sel_x(imm, j)),
        Sse::Pshuflw => if j < 4 { lane_x(s, 16, sel_x(imm, j)) } else { lane_x(s, 16, j) },
        Sse::Pshufhw => if j >= 4 { lane_x(s, 16, 4 + sel_x(imm, j - 4)) } else { lane_x(s, 16, j) },
        _ => 0,
    }
}

/// A packed row's result.
fn packed_x(op: Sse, d: u128, s: u128, imm: u8, bw: u32) -> (r: u128)
    requires lane_bw(op) == Some(bw as nat), bw == 8 || bw == 16 || bw == 32 || bw == 64,
    ensures r == pack(bw as nat, 128nat / (bw as nat), res_fn(op, d, s, imm)) as u128,
{
    let n: u32 = 128u32 / bw;
    assert(n <= 16) by (bit_vector) requires n == 128u32 / bw, bw == 8 || bw == 16 || bw == 32 || bw == 64;
    let mut a = [0u64; 16];
    let mut j: u32 = 0;
    while j < n
        invariant
            lane_bw(op) == Some(bw as nat), bw == 8 || bw == 16 || bw == 32 || bw == 64, n == 128u32 / bw, n <= 16, j <= n,
            forall|i: int| 0 <= i < j ==> #[trigger] a@[i] as nat % pow2(bw as nat)
                == lane_res(op, d, s, imm, i as nat) % pow2(bw as nat),
        decreases n - j,
    {
        a[j as usize] = lane_res_x(op, d, s, imm, j, bw);
        j = j + 1;
    }
    assert(bw * n <= 128) by (nonlinear_arith) requires n == 128u32 / bw, bw > 0;
    let r = pack_x(bw, n, &a);
    proof {
        let f = arr_fn(a@);
        let g = res_fn(op, d, s, imm);
        assert forall|i: nat| i < n as nat implies #[trigger] f(i) % pow2(bw as nat) == g(i) % pow2(bw as nat) by {
            assert(a@[i as int] as nat % pow2(bw as nat) == lane_res(op, d, s, imm, i) % pow2(bw as nat));
        }
        lemma_pack_ext(bw as nat, n as nat, f, g);
        assert(128nat / (bw as nat) == n as nat);
    }
    r
}

pub fn sse_val_x(op: Sse, d: u128, s: u128, imm: u8) -> (r: Option<u128>)
    ensures r == sse_val(op, d, s, imm),
{
    match op {
        Sse::Pxor | Sse::Xorps | Sse::Xorpd => Some(d ^ s),
        Sse::Pand => Some(d & s),
        Sse::Pandn => Some((!d) & s),
        Sse::Por => Some(d | s),
        _ => match lane_bw_x(op) {
            Some(bw) => Some(packed_x(op, d, s, imm, bw)),
            None => None,
        },
    }
}

/// `msk` of lanes of width 8 or 32.
pub fn msk_x(x: u128, bw: u32) -> (r: u64)
    requires bw == 8 || bw == 32,
    ensures r == msk(x, bw as nat, 128nat / (bw as nat)), r < 0x1_0000,
{
    let n: u32 = 128u32 / bw;
    proof { lemma2_to64(); }
    let half: u64 = if bw == 8 { 0x80 } else { 0x8000_0000 };
    assert(half == pow2((bw - 1) as nat));
    let mut a = [0u64; 16];
    let mut j: u32 = 0;
    while j < n
        invariant
            bw == 8 || bw == 32, n == 128u32 / bw, n <= 16, j <= n, half == pow2((bw - 1) as nat),
            forall|i: int| 0 <= i < j ==> #[trigger] a@[i] as nat == (if lane(x, bw as nat, i as nat) >= half {
                1nat } else { 0nat }),
        decreases n - j,
    {
        assert(bw * j + bw <= 128) by (nonlinear_arith) requires j < 128u32 / bw, bw == 8 || bw == 32;
        a[j as usize] = if lane_x(x, bw, j) >= half { 1 } else { 0 };
        j = j + 1;
    }
    let r = pack_x(1, n, &a);
    proof {
        let f = arr_fn(a@);
        let g = msk_fn(x, bw as nat);
        assert forall|i: nat| i < n as nat implies #[trigger] f(i) % pow2(1) == g(i) % pow2(1) by {
            assert(a@[i as int] as nat == (if lane(x, bw as nat, i) >= half { 1nat } else { 0nat }));
        }
        lemma_pack_ext(1, n as nat, f, g);
        assert(128nat / (bw as nat) == n as nat);
        lemma_pack_bound(1, n as nat, f);
        assert(1 * (n as nat) == n as nat);
        if n < 16 {
            vstd::arithmetic::power2::lemma_pow2_strictly_increases(n as nat, 16);
        }
    }
    r as u64
}

/// Floor division of a signed lane by `2^m`, then modulo `2^bw`.
fn sra_x(bw: u32, x: i64, m: u32) -> (r: u64)
    requires bw == 16 || bw == 32, m < bw, -0x8000_0000 <= x < 0x8000_0000, -(pow2(bw as nat) as int) <= 2 * x < pow2(bw as nat),
    ensures r == (x as int / pow2(m as nat) as int) % pow2(bw as nat) as int,
{
    proof {
        lemma2_to64();
        lemma_pow2_pos(m as nat);
    }
    let full: i64 = if bw == 16 { 0x1_0000 } else { 0x1_0000_0000 };
    assert(full == pow2(bw as nat));
    let ghost d = pow2(m as nat) as int;
    let q: i64 = if x >= 0 {
        let u = x as u64;
        proof { lemma_u64_shr_is_div(u, m as u64); }
        (u >> (m as u64)) as i64
    } else {
        let y = (-(x + 1)) as u64;
        proof { lemma_u64_shr_is_div(y, m as u64); }
        let t = (y >> (m as u64)) as i64;
        proof {
            lemma_fundamental_div_mod(y as int, d);
            lemma_mod_bound(y as int, d);
            assert(x as int == (-(t as int) - 1) * d + (d - 1 - (y as int % d))) by (nonlinear_arith)
                requires y as int == d * (t as int) + y as int % d, y as int == -(x as int) - 1;
            lemma_fundamental_div_mod_converse(x as int, d, -(t as int) - 1, d - 1 - (y as int % d));
        }
        -t - 1
    };
    assert(q == x as int / d);
    proof {
        lemma_fundamental_div_mod(x as int, d);
        lemma_mod_bound(x as int, d);
        assert(-full <= q < full) by (nonlinear_arith)
            requires d >= 1, x as int == d * (q as int) + x as int % d, 0 <= x as int % d < d, -full <= 2 * x < full,
                full >= 2;
    }
    if q < 0 {
        proof {
            lemma_mod_add_multiples_vanish(q as int, full as int);
            lemma_small_mod((q + full) as nat, full as nat);
        }
        (q + full) as u64
    } else {
        proof { lemma_small_mod(q as nat, full as nat); }
        q as u64
    }
}

/// Lane `j` of a lane shift, up to the lane's modulus; `bw` is the lane width of `k`.
fn ps_lane_x(k: PsKind, d: u128, c: u8, j: u32, bw: u32) -> (r: u64)
    requires
        match k {
            PsKind::Sll(b) | PsKind::Srl(b) => (b == 2 || b == 4 || b == 8) && bw == b * 8,
            PsKind::Sra(b) => (b == 2 || b == 4) && bw == b * 8,
            _ => false,
        },
        j < 128u32 / bw,
    ensures r as nat % pow2(bw as nat) == ps_lane(k, d, c as nat, j as nat) % pow2(bw as nat),
{
    assert(bw == 16 || bw == 32 || bw == 64);
    assert(bw * j + bw <= 128) by (nonlinear_arith) requires j < 128u32 / bw, bw == 16 || bw == 32 || bw == 64;
    proof {
        lemma2_to64();
        lemma_pow2_128();
        lemma_pow2_pos(bw as nat);
        lemma_pow2_pos(c as nat);
    }
    let x = lane_x(d, bw, j);
    let ghost p = pow2(bw as nat) as int;
    let ghost q = pow2(c as nat) as int;
    match k {
        PsKind::Sll(_) => {
            if c as u32 >= bw {
                proof {
                    lemma_pow2_adds((c - bw) as nat, bw as nat);
                    let t = pow2((c - bw) as nat) as int;
                    assert(x * q == (x * t) * p) by (nonlinear_arith) requires q == t * p;
                    lemma_mod_multiples_basic(x * t, p);
                    lemma_small_mod(0, p as nat);
                }
                0
            } else {
                proof {
                    vstd::arithmetic::power2::lemma_pow2_strictly_increases(c as nat, 64);
                    assert(x * q <= u128::MAX) by (nonlinear_arith)
                        requires 0 <= x <= u64::MAX, 0 <= q <= u64::MAX;
                }
                let t = (x as u128) * pow2_x(c as u32);
                let r = (t % 0x1_0000_0000_0000_0000u128) as u64;
                proof {
                    let w = pow2((64 - bw) as nat) as int;
                    lemma_pow2_adds(bw as nat, (64 - bw) as nat);
                    lemma_pow2_pos((64 - bw) as nat);
                    lemma_mod_mod(t as int, p, w);
                }
                r
            }
        },
        PsKind::Srl(_) => {
            if c as u32 >= bw {
                proof {
                    if (c as u32) > bw {
                        vstd::arithmetic::power2::lemma_pow2_strictly_increases(bw as nat, c as nat);
                    }
                    lemma_basic_div(x as int, q);
                }
                0
            } else {
                proof { lemma_u64_shr_is_div(x, c as u64); }
                x >> (c as u64)
            }
        },
        PsKind::Sra(_) => {
            let m: u32 = if (c as u32) < bw { c as u32 } else { bw - 1 };
            let v = sxn_x(bw, x);
            proof {
                lemma_pow2_adds((bw - 1) as nat, 1);
            }
            let r = sra_x(bw, v, m);
            r
        },
        _ => 0,
    }
}

/// A lane shift of width `bw`.
fn ps_packed_x(k: PsKind, d: u128, c: u8, bw: u32) -> (r: u128)
    requires
        match k {
            PsKind::Sll(b) | PsKind::Srl(b) => (b == 2 || b == 4 || b == 8) && bw == b * 8,
            PsKind::Sra(b) => (b == 2 || b == 4) && bw == b * 8,
            _ => false,
        },
    ensures r == pack(bw as nat, 128nat / (bw as nat), ps_fn(k, d, c as nat)) as u128,
{
    assert(bw == 16 || bw == 32 || bw == 64);
    let n: u32 = 128u32 / bw;
    let mut a = [0u64; 16];
    let mut j: u32 = 0;
    while j < n
        invariant
            match k {
                PsKind::Sll(b) | PsKind::Srl(b) => (b == 2 || b == 4 || b == 8) && bw == b * 8,
                PsKind::Sra(b) => (b == 2 || b == 4) && bw == b * 8,
                _ => false,
            },
            bw == 16 || bw == 32 || bw == 64, n == 128u32 / bw, n <= 16, j <= n,
            forall|i: int| 0 <= i < j ==> #[trigger] a@[i] as nat % pow2(bw as nat)
                == ps_lane(k, d, c as nat, i as nat) % pow2(bw as nat),
        decreases n - j,
    {
        a[j as usize] = ps_lane_x(k, d, c, j, bw);
        j = j + 1;
    }
    assert(bw * n <= 128) by (nonlinear_arith) requires n == 128u32 / bw, bw > 0;
    let r = pack_x(bw, n, &a);
    proof {
        let f = arr_fn(a@);
        let g = ps_fn(k, d, c as nat);
        assert forall|i: nat| i < n as nat implies #[trigger] f(i) % pow2(bw as nat) == g(i) % pow2(bw as nat) by {
            assert(a@[i as int] as nat % pow2(bw as nat) == ps_lane(k, d, c as nat, i) % pow2(bw as nat));
        }
        lemma_pack_ext(bw as nat, n as nat, f, g);
        assert(128nat / (bw as nat) == n as nat);
    }
    r
}

/// PSLLDQ by `c` bytes.
fn slldq_x(d: u128, c: u8) -> (r: u128)
    ensures r == ((d as nat * pow2(8 * (c as nat))) % pow2(128)) as u128,
{
    proof {
        lemma_pow2_128();
    }
    if c == 0 {
        proof {
            lemma2_to64();
            lemma_small_mod(d as nat, pow2(128));
            assert(8 * (c as nat) == 0);
            assert(d as nat * pow2(8 * (c as nat)) == d as nat) by (nonlinear_arith) requires pow2(8 * (c as nat)) == 1;
            assert(((d as nat * pow2(8 * (c as nat))) % pow2(128)) as u128 == d);
        }
        d
    } else if c >= 16 {
        proof {
            let e = 8 * (c as nat);
            lemma_pow2_adds((e - 128) as nat, 128);
            let t = pow2((e - 128) as nat) as int;
            let p = pow2(128) as int;
            assert(d * pow2(e) == (d * t) * p) by (nonlinear_arith) requires pow2(e) as int == t * p;
            lemma_mod_multiples_basic(d * t, p);
            assert((d as nat * pow2(8 * (c as nat))) % pow2(128) == 0);
        }
        0
    } else {
        let sh: u32 = 8 * (c as u32);
        let keep: u32 = 128 - sh;
        proof {
            lemma_pow2_adds(sh as nat, keep as nat);
            lemma_pow2_pos(sh as nat);
            lemma_pow2_pos(keep as nat);
        }
        let low = d % pow2_x(keep);
        let f = pow2_x(sh);
        proof {
            let a = pow2(sh as nat) as int;
            let b = pow2(keep as nat) as int;
            lemma_mod_bound(d as int, b);
            assert(low * a < b * a) by (nonlinear_arith) requires 0 <= low < b, a > 0;
            assert(b * a == pow2(128)) by (nonlinear_arith) requires pow2(128) as int == a * b;
            let x = d as int;
            lemma_truncate_middle(x, a, b);
            assert(a * b == pow2(128)) by (nonlinear_arith) requires pow2(128) as int == b * a;
            assert((a * x) % (a * b) == a * (x % b));
            assert(a * x == x * a) by (nonlinear_arith);
            assert(low as int == x % b);
            assert(a * (x % b) == low * a) by (nonlinear_arith) requires low as int == x % b;
            assert((x * a) % (pow2(128) as int) == low * a);
            assert(8 * (c as nat) == sh as nat);
            assert(d as nat * pow2(8 * (c as nat)) == x * a);
            assert((d as nat * pow2(8 * (c as nat))) % pow2(128) == low as nat * a as nat);
        }
        low * f
    }
}

/// PSRLDQ by `c` bytes.
fn srldq_x(d: u128, c: u8) -> (r: u128)
    ensures r == (d as nat / pow2(8 * (c as nat))) as u128,
{
    if c >= 16 {
        proof {
            lemma_pow2_128();
            let e = 8 * (c as nat);
            if e > 128 {
                vstd::arithmetic::power2::lemma_pow2_strictly_increases(128, e);
            }
            lemma_basic_div(d as int, pow2(e) as int);
        }
        0
    } else {
        let sh: u32 = 8 * (c as u32);
        proof { lemma_u128_shr_is_div(d, sh as u128); }
        d >> (sh as u128)
    }
}

pub fn ps_val_x(k: PsKind, d: u128, c: u8) -> (r: Option<u128>)
    ensures r == ps_val(k, d, c as nat),
{
    match k {
        PsKind::Sll(b) => if b == 2 || b == 4 || b == 8 { Some(ps_packed_x(k, d, c, b as u32 * 8)) } else { None },
        PsKind::Srl(b) => if b == 2 || b == 4 || b == 8 { Some(ps_packed_x(k, d, c, b as u32 * 8)) } else { None },
        PsKind::Sra(b) => if b == 2 || b == 4 { Some(ps_packed_x(k, d, c, b as u32 * 8)) } else { None },
        PsKind::Slldq => Some(slldq_x(d, c)),
        PsKind::Srldq => Some(srldq_x(d, c)),
    }
}

} // verus!

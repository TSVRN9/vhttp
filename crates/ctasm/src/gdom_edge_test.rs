//! CT-ASM GDOM TEST-BIT (NUM-D, COORD-CT109; docs/design/ct-asm.md §16.3 L7): a `jcc` edge after `test x, k` (`k` an
//! immediate, `CmpFact::TestK`) decides `x & k` at its width (SDM TEST), so `x`'s low bits `k` sets are 0 on the `==`
//! edge, and `x` is odd on the `!=` edge of `k == 1` (`gdom_prem::p_tst`). `lemma_edge_test` is L7's obligation for it.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::gdom::*;
#[cfg(verus_keep_ghost)]
use crate::gdom_prem::*;
#[cfg(verus_keep_ghost)]
use crate::gdom_sound::*;
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_ctl::rel_of;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::Env;
#[cfg(verus_keep_ghost)]
use crate::rel::Var;
#[cfg(verus_keep_ghost)]
use crate::rel_alu::gi;
#[cfg(verus_keep_ghost)]
use crate::seed_wit::lemma_gpr_of;
#[cfg(verus_keep_ghost)]
use crate::sem::MState;
#[cfg(verus_keep_ghost)]
use crate::sem_core::{cond, wmod};
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::{lemma_mod_mod, lemma_small_mod};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, lemma2_to64_rest, lemma_pow2_adds, lemma_pow2_pos, pow2};

verus! {

/// `x`'s value mod `2^t` is its `w`-wide reading's, for `t` up to `w`'s bits.
proof fn lemma_mod_w(x: u64, w: Width, t: nat)
    requires w != Width::W16, t <= 8 * width_bytes(w),
    ensures (x as nat % wmod(w)) % pow2(t) == x as nat % pow2(t),
{
    let b = 8 * width_bytes(w);
    lemma2_to64();
    lemma2_to64_rest();
    assert(wmod(w) == pow2(b));
    lemma_pow2_adds(t, (b - t) as nat);
    lemma_pow2_pos(t);
    lemma_pow2_pos((b - t) as nat);
    lemma_mod_mod(x as int, pow2(t) as int, pow2((b - t) as nat) as int);
}

/// A multiple of `2^t0` is one of `2^t` for `t <= t0`.
proof fn lemma_mod_le(x: nat, t: nat, t0: nat)
    requires t <= t0, x % pow2(t0) == 0,
    ensures x % pow2(t) == 0,
{
    let (a, b) = (pow2(t) as int, pow2((t0 - t) as nat) as int);
    lemma_pow2_adds(t, (t0 - t) as nat);
    assert(t + (t0 - t) as nat == t0);
    assert(a * b == pow2(t0) as int);
    lemma_pow2_pos(t);
    lemma_pow2_pos((t0 - t) as nat);
    lemma_mod_mod(x as int, a, b);
    assert((x as int % (a * b)) == 0);
    assert(0int % a == 0);
}

/// TEST-BIT's arithmetic: ZF set clears `x`'s low `tst_t` bits; ZF clear with `km == 1` makes `x` odd.
proof fn lemma_tst_bits(w: Width, x: u64, k: i64)
    requires w != Width::W16,
    ensures ({
        let km = (k as int % wmod(w) as int) as u64;
        &&& tst_z(w, x, k) ==> x as nat % pow2(tst_t(w, km)) == 0
        &&& !tst_z(w, x, k) && km == 1 ==> x as nat % 2 == 1
    }),
{
    let m = wmod(w);
    let km = (k as int % m as int) as u64;
    let xr = (x as nat % m) as u64;
    assert(0 <= (k as int) % (m as int) && (k as int) % (m as int) < m as int);
    assert(km as int == k as int % m as int);
    let v = xr & km;
    assert(xr & km <= km) by (bit_vector);
    lemma_small_mod(v as nat, m);
    assert(tst_z(w, x, k) == (v == 0));
    let t0 = crate::gdom_prem::tzc(!km, 63);
    crate::gdom_edge_and::lemma_tzc(!km, 63);
    let t = tst_t(w, km);
    if v == 0 {
        lemma_pow2_pos(t0);
        vstd::arithmetic::power2::lemma_pow2_strictly_increases(t0, 64);
        lemma2_to64();
        let lm = (pow2(t0) - 1) as u64;
        assert(vstd::bits::low_bits_mask(t0) as u64 == lm);
        vstd::bits::lemma_u64_low_bits_mask_is_mod(!km, t0);
        vstd::bits::lemma_u64_low_bits_mask_is_mod(xr, t0);
        assert(!km & lm == 0u64);
        assert(xr & lm == 0u64) by (bit_vector) requires !km & lm == 0u64, xr & km == 0u64;
        assert(xr as nat % pow2(t0) == 0);
        lemma_mod_le(xr as nat, t, t0);
        lemma_mod_w(x, w, t);
    }
    if v != 0 && km == 1 {
        assert(xr % 2 == 1) by (bit_vector) requires xr & 1u64 != 0u64;
        lemma2_to64();
        lemma_mod_w(x, w, 1);
    }
}

/// What a `jcc` step after `test x, k` gives: `x`'s value is its `Pre` valuation and the edge's relation decides
/// `tst_z` (`cmp_ok`; `jcc` changes no register).
#[verifier::spinoff_prover]
proof fn lemma_tst_state(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, c: Cond, tg: u64, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int,
    r: crate::judge_ctl::Rel, w: Width, x: Gpr, k: i64)
    requires gctx(e, f, pc, a, s, Instr::Jcc { c, t: tg }, n, succ, t, j), jrel(Instr::Jcc { c, t: tg }, pc, n, j) == Some(r),
        a.cmp == Some(CmpFact::TestK { w, a: x, k }), crate::rel_ref::uvl(a.gpr[gi(x)]),
    ensures ({
        let xs = s.gpr[gi(x)];
        &&& nu2(e, f, a, s, succ[j].1, t)(EV::Pre(Var::G(x))) == xs as int
        &&& r is Eq ==> tst_z(w, xs, k)
        &&& r is Ne ==> !tst_z(w, xs, k)
    }),
{
    hide(crate::judge_post::post);
    hide(crate::sem::step);
    hide(at_pc);
    crate::sound_rel_ref::lemma_jcc_t(e, f, pc, a, s, c, tg, n, succ, t, j);
    let tk = j == 0;
    assert(cond(c, s.flags) == Some(tk) && r == rel_of(c, tk));
    lemma_gpr_of(x);
    let xs = s.gpr[gi(x)];
    crate::sound_rel_ref::lemma_val_g(e, f, a, s, x);
    assert(cmp_ok(e, f, a.cmp, s));
    let z = tst_z(w, xs, k);
    crate::sound_ctl_ref::lemma_rel_test_ctl(s.flags, c, tk, if z { 0 } else { 1 });
}

/// TEST-BIT's congruences, from `x`'s valuation and the edge's `tst_z` (no step context).
proof fn lemma_tst_cong(n2: spec_fn(EV) -> int, r: crate::judge_ctl::Rel, w: Width, x: Gpr, xs: u64, k: i64)
    requires w != Width::W16, n2(EV::Pre(Var::G(x))) == xs as int, r is Eq ==> tst_z(w, xs, k), r is Ne ==> !tst_z(w, xs, k),
    ensures ({
        let km = (k as int % wmod(w) as int) as u64;
        let ts = seq![(EV::Pre(Var::G(x)), 1int)];
        &&& r is Eq && tst_t(w, km) >= 1 ==> gcong(n2, LC { ts, t: tst_t(w, km), r: 0 })
        &&& r is Ne && km == 1 ==> gcong(n2, LC { ts, t: 1, r: 1 })
    }),
{
    lemma_tst_bits(w, xs, k);
    crate::gdom_edge::lemma_glin1(n2, EV::Pre(Var::G(x)), 1);
    let km = (k as int % wmod(w) as int) as u64;
    assert(tst_t(w, km) <= 64);
    lemma2_to64();
}

/// TEST-BIT's congruences hold over a `jcc` step (`p_tst`): the flags are `test x, k`'s on `x`'s current value
/// (`cmp_ok`), and `jcc` changes no register.
pub proof fn lemma_edge_test(e: Env, f: Frame, pc: u64, a: AbsSt, s: MState, c: Cond, tg: u64, n: nat, succ: Seq<(u64, AbsSt)>, t: MState, j: int)
    requires gctx(e, f, pc, a, s, Instr::Jcc { c, t: tg }, n, succ, t, j),
    ensures ({
        let l = p_tst(Instr::Jcc { c, t: tg }, pc, n, a, j);
        forall|q: int| 0 <= q < l.len() ==> gcong(nu2(e, f, a, s, succ[j].1, t), #[trigger] l[q])
    }),
{
    let i = Instr::Jcc { c, t: tg };
    if let (Some(r), Some(CmpFact::TestK { w, a: x, k })) = (jrel(i, pc, n, j), a.cmp) {
        if w != Width::W16 && crate::rel_ref::uvl(a.gpr[gi(x)]) {
            lemma_tst_state(e, f, pc, a, s, c, tg, n, succ, t, j, r, w, x, k);
            lemma_tst_cong(nu2(e, f, a, s, succ[j].1, t), r, w, x, s.gpr[gi(x)], k);
        }
    }
}

} // verus!

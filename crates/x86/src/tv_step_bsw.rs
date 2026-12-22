//! BSWAP of 32 and 64 bits: the OR of the bytes, lowest first, each moved to its new place, which is how MIR reads a big-endian word byte
//! by byte. The flags stay.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::grp_arith::*;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::leak::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::exec_instr;
#[cfg(verus_keep_ghost)]
use crate::tv_step::{rebased, Go};
use crate::tv_step_base::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step_ctl::eff_at;
use crate::tv_step_opnd::*;
use crate::tv_step_src::*;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// Byte `i` of `x`, `8 * (n - 1 - i)` bits up.
pub open spec fn part(x: u64, n: u64, i: u64) -> u64 {
    op_val(Op::Shl, op_val(Op::And, op_val(Op::Shr, x, (8 * i) as u64), 255), (8 * (n - 1 - i)) as u64)
}

/// The OR of the first `i + 1` parts.
pub open spec fn parts(x: u64, n: u64, i: nat) -> u64
    decreases i,
{
    if i == 0 { part(x, n, 0) } else { op_val(Op::Or, parts(x, n, (i - 1) as nat), part(x, n, i as u64)) }
}

proof fn lemma_part(x: u64, n: u64, i: u64)
    requires i < n <= 8,
    ensures part(x, n, i) == ((x >> (8 * i) as u64) & 255) << (8 * (n - 1 - i)) as u64,
{
    let (k, j) = ((8 * i) as u64, (8 * (n - 1 - i)) as u64);
    crate::tv_step_rot::lemma_shr_val(x, k);
    vstd::bits::lemma_u64_shr_is_div(x, k);
    let b = (x >> k) & 255;
    assert(op_val(Op::And, op_val(Op::Shr, x, k), 255) == b);
    crate::tv_step_rot::lemma_shl_val(b, j);
    if j > 0 {
        crate::tv_step_rot::lemma_shl64(b, j);
    } else {
        vstd::arithmetic::power2::lemma2_to64();
        assert(b << 0 == b) by (bit_vector);
        assert(b * pow2(0) == b) by (nonlinear_arith) requires pow2(0) == 1;
        assert(wrap(b as int) == b);
    }
}

/// The OR of four parts moved to the top four or the low four places, as a sum.
proof fn lemma_or4(b0: u64, b1: u64, b2: u64, b3: u64)
    requires b0 < 256, b1 < 256, b2 < 256, b3 < 256,
    ensures (((b0 << 24 | b1 << 16) | b2 << 8) | b3 << 0) == b0 * 0x100_0000 + b1 * 0x1_0000 + b2 * 0x100 + b3,
{
    assert((((b0 << 24 | b1 << 16) | b2 << 8) | b3 << 0) == add(add(add(mul(b0, 0x100_0000), mul(b1, 0x1_0000)), mul(b2, 0x100)), b3)) by (bit_vector)
        requires b0 < 256, b1 < 256, b2 < 256, b3 < 256;
}

/// The byte `i` of `x`.
pub open spec fn byt(x: u64, i: nat) -> nat
    decreases i,
{
    if i == 0 { x as nat % 256 } else { byt(x / 256, (i - 1) as nat) }
}

proof fn lemma_bytes(x: u64)
    ensures
        (x >> 0) & 255 == byt(x, 0), (x >> 8) & 255 == byt(x, 1), (x >> 16) & 255 == byt(x, 2), (x >> 24) & 255 == byt(x, 3),
        (x >> 32) & 255 == byt(x, 4), (x >> 40) & 255 == byt(x, 5), (x >> 48) & 255 == byt(x, 6), (x >> 56) & 255 == byt(x, 7),
{
    reveal_with_fuel(byt, 9);
    let x1 = x / 256; let x2 = x1 / 256; let x3 = x2 / 256; let x4 = x3 / 256; let x5 = x4 / 256; let x6 = x5 / 256; let x7 = x6 / 256;
    assert(x1 == x >> 8 && x2 == x >> 16 && x3 == x >> 24 && x4 == x >> 32 && x5 == x >> 40 && x6 == x >> 48 && x7 == x >> 56) by (bit_vector)
        requires x1 == x / 256, x2 == x1 / 256, x3 == x2 / 256, x4 == x3 / 256, x5 == x4 / 256, x6 == x5 / 256, x7 == x6 / 256;
    assert(x >> 0 == x) by (bit_vector);
    assert forall|y: u64| #[trigger] (y & 255) == y % 256 by { assert(y & 255 == y % 256) by (bit_vector); }
}

#[verifier::spinoff_prover]
proof fn lemma_bsw4(x: u64)
    requires x < 0x1_0000_0000,
    ensures parts(x, 4, 3) == crate::grp_arith_val::bsw(x as nat, 4), parts(x, 4, 3) < 0x1_0000_0000,
{
    hide(part);
    hide(op_val);
    reveal_with_fuel(parts, 5);
    lemma_part(x, 4, 0); lemma_part(x, 4, 1); lemma_part(x, 4, 2); lemma_part(x, 4, 3);
    lemma_bytes(x);
    assert forall|y: u64| #[trigger] (y & 255) < 256 by { assert(y & 255 < 256) by (bit_vector); }
    let (b0, b1, b2, b3) = (byt(x, 0) as u64, byt(x, 1) as u64, byt(x, 2) as u64, byt(x, 3) as u64);
    lemma_or4(b0, b1, b2, b3);
    assert(parts(x, 4, 3) == (((b0 << 24 | b1 << 16) | b2 << 8) | b3 << 0)) by { reveal(op_val); }
    lemma_bsw_bytes(x);
}

/// Eight parts are twice four.
proof fn lemma_or8(b0: u64, b1: u64, b2: u64, b3: u64, b4: u64, b5: u64, b6: u64, b7: u64, hi: u64, lo: u64)
    requires
        b0 < 256, b1 < 256, b2 < 256, b3 < 256, b4 < 256, b5 < 256, b6 < 256, b7 < 256,
        hi == (((b0 << 24 | b1 << 16) | b2 << 8) | b3 << 0), lo == (((b4 << 24 | b5 << 16) | b6 << 8) | b7 << 0),
    ensures
        ((((((b0 << 56 | b1 << 48) | b2 << 40) | b3 << 32) | b4 << 24) | b5 << 16) | b6 << 8) | b7 << 0 == add(mul(hi, 0x1_0000_0000), lo),
        hi < 0x1_0000_0000, lo < 0x1_0000_0000,
{
    assert(((((((b0 << 56 | b1 << 48) | b2 << 40) | b3 << 32) | b4 << 24) | b5 << 16) | b6 << 8) | b7 << 0 == add(mul(hi, 0x1_0000_0000), lo)
        && hi < 0x1_0000_0000 && lo < 0x1_0000_0000) by (bit_vector)
        requires
            b0 < 256, b1 < 256, b2 < 256, b3 < 256, b4 < 256, b5 < 256, b6 < 256, b7 < 256,
            hi == (((b0 << 24 | b1 << 16) | b2 << 8) | b3 << 0), lo == (((b4 << 24 | b5 << 16) | b6 << 8) | b7 << 0);
}

/// One byte of the swap; `c` is its place.
proof fn lemma_step(x: u64, n: nat, c: nat)
    requires 0 < n, pow2((8 * (n - 1)) as nat) == c,
    ensures crate::grp_arith_val::bsw(x as nat, n) == byt(x, 0) * c + crate::grp_arith_val::bsw((x / 256) as nat, (n - 1) as nat),
        forall|i: nat| #[trigger] byt(x / 256, i) == byt(x, i + 1),
{
    assert(((n - 1) * 8) as nat == (8 * (n - 1)) as nat);
}

proof fn lemma_bsw_bytes(x: u64)
    ensures
        crate::grp_arith_val::bsw(x as nat, 8) == byt(x, 0) * 0x100_0000_0000_0000 + byt(x, 1) * 0x1_0000_0000_0000 + byt(x, 2) * 0x100_0000_0000
            + byt(x, 3) * 0x1_0000_0000 + byt(x, 4) * 0x100_0000 + byt(x, 5) * 0x1_0000 + byt(x, 6) * 0x100 + byt(x, 7),
        crate::grp_arith_val::bsw(x as nat, 4) == byt(x, 0) * 0x100_0000 + byt(x, 1) * 0x1_0000 + byt(x, 2) * 0x100 + byt(x, 3),
{
    hide(byt);
    hide(crate::grp_arith_val::bsw);
    vstd::arithmetic::power2::lemma2_to64();
    vstd::arithmetic::power2::lemma2_to64_rest();
    let x1 = x / 256; let x2 = x1 / 256; let x3 = x2 / 256; let x4 = x3 / 256; let x5 = x4 / 256; let x6 = x5 / 256; let x7 = x6 / 256;
    let x8 = x7 / 256;
    lemma_step(x, 8, 0x100_0000_0000_0000); lemma_step(x1, 7, 0x1_0000_0000_0000); lemma_step(x2, 6, 0x100_0000_0000);
    lemma_step(x3, 5, 0x1_0000_0000); lemma_step(x4, 4, 0x100_0000); lemma_step(x5, 3, 0x1_0000); lemma_step(x6, 2, 0x100); lemma_step(x7, 1, 1);
    lemma_step(x, 4, 0x100_0000); lemma_step(x1, 3, 0x1_0000); lemma_step(x2, 2, 0x100); lemma_step(x3, 1, 1);
    assert(byt(x1, 0) == byt(x, 0 + 1));
    assert(byt(x2, 0) == byt(x1, 0 + 1) && byt(x1, 1) == byt(x, 1 + 1));
    assert(byt(x3, 0) == byt(x2, 0 + 1) && byt(x2, 1) == byt(x1, 1 + 1) && byt(x1, 2) == byt(x, 2 + 1));
    assert(byt(x4, 0) == byt(x3, 0 + 1) && byt(x3, 1) == byt(x2, 1 + 1) && byt(x2, 2) == byt(x1, 2 + 1) && byt(x1, 3) == byt(x, 3 + 1));
    assert(byt(x5, 0) == byt(x4, 0 + 1) && byt(x4, 1) == byt(x3, 1 + 1) && byt(x3, 2) == byt(x2, 2 + 1) && byt(x2, 3) == byt(x1, 3 + 1) && byt(x1, 4) == byt(x, 4 + 1));
    assert(byt(x6, 0) == byt(x5, 0 + 1) && byt(x5, 1) == byt(x4, 1 + 1) && byt(x4, 2) == byt(x3, 2 + 1) && byt(x3, 3) == byt(x2, 3 + 1)
        && byt(x2, 4) == byt(x1, 4 + 1) && byt(x1, 5) == byt(x, 5 + 1));
    assert(byt(x7, 0) == byt(x6, 0 + 1) && byt(x6, 1) == byt(x5, 1 + 1) && byt(x5, 2) == byt(x4, 2 + 1) && byt(x4, 3) == byt(x3, 3 + 1)
        && byt(x3, 4) == byt(x2, 4 + 1) && byt(x2, 5) == byt(x1, 5 + 1) && byt(x1, 6) == byt(x, 6 + 1));
    assert(crate::grp_arith_val::bsw(x8 as nat, 0) == 0 && crate::grp_arith_val::bsw(x4 as nat, 0) == 0) by { reveal(crate::grp_arith_val::bsw); }
}

#[verifier::spinoff_prover]
proof fn lemma_bsw8(x: u64)
    ensures parts(x, 8, 7) == crate::grp_arith_val::bsw(x as nat, 8),
{
    hide(part);
    hide(op_val);
    hide(byt);
    hide(crate::grp_arith_val::bsw);
    reveal_with_fuel(parts, 9);
    lemma_part(x, 8, 0); lemma_part(x, 8, 1); lemma_part(x, 8, 2); lemma_part(x, 8, 3);
    lemma_part(x, 8, 4); lemma_part(x, 8, 5); lemma_part(x, 8, 6); lemma_part(x, 8, 7);
    lemma_bytes(x);
    assert forall|y: u64| #[trigger] (y & 255) < 256 by { assert(y & 255 < 256) by (bit_vector); }
    let (b0, b1, b2, b3) = (byt(x, 0) as u64, byt(x, 1) as u64, byt(x, 2) as u64, byt(x, 3) as u64);
    let (b4, b5, b6, b7) = (byt(x, 4) as u64, byt(x, 5) as u64, byt(x, 6) as u64, byt(x, 7) as u64);
    let hi = (((b0 << 24 | b1 << 16) | b2 << 8) | b3 << 0);
    let lo = (((b4 << 24 | b5 << 16) | b6 << 8) | b7 << 0);
    lemma_or4(b0, b1, b2, b3);
    lemma_or4(b4, b5, b6, b7);
    lemma_or8(b0, b1, b2, b3, b4, b5, b6, b7, hi, lo);
    assert(parts(x, 8, 7) == ((((((b0 << 56 | b1 << 48) | b2 << 40) | b3 << 32) | b4 << 24) | b5 << 16) | b6 << 8) | b7 << 0) by { reveal(op_val); }
    lemma_bsw_bytes(x);
    assert(hi * 0x1_0000_0000 + lo <= u64::MAX);
}

/// The term of `part`.
#[verifier::spinoff_prover]
fn part_term(a: &mut Arena, x: usize, n: u64, i: u64) -> (r: usize)
    requires old(a).wf(), old(a).has(x), i < n <= 8,
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == part(val(old(a).ns@, q, x), n, i),
{
    hide(op_val);
    let ghost a0 = *a;
    let s = bin_c(a, Op::Shr, x, 8 * i, FUEL);
    let ghost a1 = *a;
    let b = bin_c(a, Op::And, s, 255, FUEL);
    let ghost a2 = *a;
    let r = bin_c(a, Op::Shl, b, 8 * (n - 1 - i), FUEL);
    proof { lemma_ext_trans(a0, a1, a2); lemma_ext_trans(a0, a2, *a); }
    r
}

/// The term of BSWAP's result.
#[verifier::spinoff_prover]
fn bsw_term(a: &mut Arena, x: usize, n: u64) -> (r: usize)
    requires old(a).wf(), old(a).has(x), n == 4 || n == 8,
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| val(old(a).ns@, q, x) < bmod(n as u8) ==>
            #[trigger] val(final(a).ns@, q, r) == crate::grp_arith_val::bsw(val(old(a).ns@, q, x) as nat, n as nat),
{
    hide(op_val);
    hide(part);
    let ghost a0 = *a;
    let mut r = part_term(a, x, n, 0);
    let mut i: u64 = 1;
    while i < n
        invariant
            1 <= i <= n <= 8, a0.wf(), a0.has(x), grew(a0, *a, r),
            forall|q: Rho| #[trigger] val(a.ns@, q, r) == parts(val(a0.ns@, q, x), n, (i - 1) as nat),
        decreases n - i,
    {
        let ghost a1 = *a;
        proof { lemma_ext(a0, a1); }
        let p = part_term(a, x, n, i);
        let ghost a2 = *a;
        proof { lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); }
        let r2 = bin(a, Op::Or, r, p, FUEL);
        proof {
            lemma_ext_trans(a0, a2, *a);
            assert forall|q: Rho| #[trigger] val(a.ns@, q, r2) == parts(val(a0.ns@, q, x), n, i as nat) by {
                assert(a1.has(r) && a1.has(x));
                assert(val(a2.ns@, q, r) == val(a1.ns@, q, r) && val(a2.ns@, q, p) == part(val(a0.ns@, q, x), n, i));
            }
        }
        r = r2;
        i += 1;
    }
    proof {
        assert forall|q: Rho| val(a0.ns@, q, x) < bmod(n as u8) implies
            #[trigger] val(a.ns@, q, r) == crate::grp_arith_val::bsw(val(a0.ns@, q, x) as nat, n as nat) by {
            if n == 8 { lemma_bsw8(val(a0.ns@, q, x)); } else { lemma_bsw4(val(a0.ns@, q, x)); }
        }
    }
    r
}

/// The machine's side of BSWAP, from the read of `u` and the write of the result.
proof fn lemma_bsw_exec(fs: u64, w: Width, dst: Opnd, s: MState, u: u64, n: nat, s2: MState, wl: Seq<Leak>)
    requires
        w is W4 && n == 4 || w is W8 && n == 8, dst is Reg, u as nat % wmod(w) == u, read_opnd(s, dst, w, s.rip) == Some((u, Seq::<Leak>::empty())),
        write_opnd(s, dst, w, crate::grp_arith_val::bsw(u as nat, n) as u64, s.rip) == Some((s2, wl)),
    ensures
        exec_instr(fs, Instr::Un { op: Unary::Bswap, w, dst }, s) == Some((MState { flags: s.flags, ..s2 }, Seq::<Leak>::empty() + wl)),
        doit(Instr::Un { op: Unary::Bswap, w, dst }),
{
    hide(write_opnd);
    hide(crate::grp_arith_val::bsw);
}

#[verifier::spinoff_prover]
pub fn sym_bsw(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, w: Width, dst: Opnd, l: u64)
    -> (r: Option<(Option<Vec<usize>>, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((vt, ev)) ==> done_x(gs@, fs@, *old(a), *old(m), *final(a), *final(m), stk, Instr::Un { op: Unary::Bswap, w, dst }, l as nat, vt, ev@),
{
    hide(op_val);
    hide(mrel);
    hide(facts_ok);
    hide(write_opnd);
    hide(crate::grp_arith_val::bsw);
    hide(sl_vals);
    hide(exec_instr);
    hide(doit);
    let n: u64 = match w { Width::W4 => 4, Width::W8 => 8, _ => return None };
    let Opnd::Reg(g) = dst else { return None };
    let ghost i = Instr::Un { op: Unary::Bswap, w, dst };
    let ghost a0 = *a;
    let ghost m0 = *m;
    let x = read_reg(a, stk, m, g, w);
    let ghost a1 = *a;
    let v = bsw_term(a, x, n);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); }
    let fl = m.fl;
    let ev = finish(a, stk, gs, fs, m, dst, w, v, fl, None, None, l, Ghost(a0), Ghost(i), Ghost(None))?;
    proof {
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
            && #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s) implies eff_at(a.ns@, *m, i, l as nat, Go::On, None, ev@, q, lay, s0, s) by {
            assert(finished(gs@, fs@, a0.ns@, m0, a2.ns@, a.ns@, *m, stk, i, l, dst, w, v, fl, None, None, None, ev@, q, lay, s0, s));
            let s1 = next_of(s, l);
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            assert(rel(a0.ns@, q, lay, s0, m0, stk, s1));
            let u = val(a1.ns@, q, x);
            assert(read_opnd(s1, dst, w, s1.rip) == Some((u, Seq::<Leak>::empty())));
            lemma_read_bound(s1, dst, w, s1.rip);
            assert(u as nat % wmod(w) == u) by { vstd::arithmetic::div_mod::lemma_small_mod(u as nat, wmod(w)); }
            assert(val(a2.ns@, q, v) == crate::grp_arith_val::bsw(u as nat, n as nat));
            assert(fl_ok(a0.ns@, q, m0.fl, s.flags)) by { reveal(mrel); }
            crate::tv_step_alu::lemma_fl_ext(a0, a2, q, fl, s1.flags);
            let (s2, wl) = write_opnd(s1, dst, w, val(a2.ns@, q, v), s1.rip)->Some_0;
            assert(Seq::<Leak>::empty() + Seq::<Leak>::empty() + wl =~= Seq::<Leak>::empty() + wl);
            lemma_bsw_exec(lay.fs, w, dst, s1, u, n as nat, s2, wl);
        }
    }
    Some((None, ev))
}

} // verus!

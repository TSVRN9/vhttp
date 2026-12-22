//! `tv_step`'s flags: the terms a condition reads them as.
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::tv_step_base::*;
use crate::tv_step_opnd::*;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

pub open spec fn fl_has(ns: Seq<Node>, t: Option<usize>) -> bool { t matches Some(i) ==> i < ns.len() }

/// The term of a flag, if it is known and in the arena.
fn known_fl(a: &Arena, t: Option<usize>) -> (r: Option<usize>)
    ensures r matches Some(i) ==> t == r && a.has(i),
{
    match t {
        Some(i) => if i < a.ns.len() { Some(i) } else { None },
        None => None,
    }
}

/// The negation of a 0/1 term.
fn not01(a: &mut Arena, x: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == b2u(val(old(a).ns@, q, x) == 0),
{
    bin_c(a, Op::Eq, x, 0, FUEL)
}

/// The disjunction of two 0/1 terms.
fn or01(a: &mut Arena, x: usize, y: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x), old(a).has(y),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| val(old(a).ns@, q, x) <= 1 && val(old(a).ns@, q, y) <= 1
            ==> #[trigger] val(final(a).ns@, q, r) == b2u(val(old(a).ns@, q, x) == 1 || val(old(a).ns@, q, y) == 1),
{
    let ghost a0 = *a;
    let r = bin(a, Op::Or, x, y, FUEL);
    proof {
        assert(0u64 | 0u64 == 0u64 && 0u64 | 1u64 == 1u64 && 1u64 | 0u64 == 1u64 && 1u64 | 1u64 == 1u64) by (bit_vector);
    }
    r
}

/// Condition `c` as a 0/1 term, if the flags it reads are known. P and NP are refused.
#[verifier::spinoff_prover]
pub fn cond_term(a: &mut Arena, fl: SFl, c: Cond) -> (r: Option<usize>)
    requires old(a).wf(),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(t) ==> final(a).has(t) && forall|q: Rho, f: Flags| #[trigger] fl_ok(old(a).ns@, q, fl, f)
            ==> cond(c, f) is Some && val(final(a).ns@, q, t) == b2u(cond(c, f)->Some_0),
{
    hide(op_val);
    let ghost a0 = *a;
    match c {
        Cond::O => known_fl(a, fl.of),
        Cond::B => known_fl(a, fl.cf),
        Cond::E => known_fl(a, fl.zf),
        Cond::S => known_fl(a, fl.sf),
        Cond::L => known_fl(a, fl.lt),
        Cond::No => { let x = known_fl(a, fl.of)?; Some(not01(a, x)) },
        Cond::Ae => { let x = known_fl(a, fl.cf)?; Some(not01(a, x)) },
        Cond::Ne => { let x = known_fl(a, fl.zf)?; Some(not01(a, x)) },
        Cond::Ns => { let x = known_fl(a, fl.sf)?; Some(not01(a, x)) },
        Cond::Ge => { let x = known_fl(a, fl.lt)?; Some(not01(a, x)) },
        Cond::Be | Cond::A => {
            let x = known_fl(a, fl.cf)?;
            let y = known_fl(a, fl.zf)?;
            let o = or01(a, x, y);
            if matches!(c, Cond::Be) {
                return Some(o);
            }
            let ghost a1 = *a;
            let t = not01(a, o);
            proof { lemma_ext_trans(a0, a1, *a); }
            Some(t)
        },
        Cond::Le | Cond::G => {
            let x = known_fl(a, fl.zf)?;
            let y = known_fl(a, fl.lt)?;
            let o = or01(a, x, y);
            if matches!(c, Cond::Le) {
                return Some(o);
            }
            let ghost a1 = *a;
            let t = not01(a, o);
            proof { lemma_ext_trans(a0, a1, *a); }
            Some(t)
        },
        Cond::P | Cond::Np => None,
    }
}

// ---- the flags of the ALU forms ----

/// The sign bit's position at width `w`.
pub open spec fn top(w: Width) -> u64 {
    match w { Width::W1 => 7, Width::W2 => 15, Width::W4 => 31, _ => 63 }
}

pub fn top_x(w: Width) -> (r: u64)
    ensures r == top(w),
{
    match w { Width::W1 => 7, Width::W2 => 15, Width::W4 => 31, _ => 63 }
}

#[verifier::spinoff_prover]
pub proof fn lemma_msb(w: Width, r: u64)
    requires !(w is W16), r < wmod(w),
    ensures op_val(Op::Shr, r, top(w)) == b2u(msb(w, r as nat)),
{
    lemma_pows();
    assert(r as nat % wmod(w) == r);
    let h: u64 = match w { Width::W1 => 0x80, Width::W2 => 0x8000, Width::W4 => 0x8000_0000, _ => 0x8000_0000_0000_0000 };
    let t = top(w);
    assert(t % 64 == t);
    assert(pow2(t as nat) == h);
    assert(op_val(Op::Shr, r, t) == (r as nat / pow2(t as nat)) as u64);
    assert(msb(w, r as nat) == (r >= h));
    assert(r / h == if r >= h { 1u64 } else { 0u64 }) by {
        match w {
            Width::W1 => { assert(r / 0x80 == if r >= 0x80 { 1u64 } else { 0u64 }); },
            Width::W2 => { assert(r / 0x8000 == if r >= 0x8000 { 1u64 } else { 0u64 }); },
            Width::W4 => { assert(r / 0x8000_0000 == if r >= 0x8000_0000 { 1u64 } else { 0u64 }); },
            _ => { assert(r / 0x8000_0000_0000_0000 == if r >= 0x8000_0000_0000_0000 { 1u64 } else { 0u64 }); },
        }
    }
}

/// The sign bit of `u & v`, with `u` and `v` XORs of `w`-wide values.
#[verifier::spinoff_prover]
pub proof fn lemma_sign2(w: Width, x: u64, y: u64, z: u64, t: u64)
    requires !(w is W16), x < wmod(w), y < wmod(w), z < wmod(w), t < wmod(w),
    ensures
        op_val(Op::Shr, (x ^ y) & (z ^ t), top(w))
            == b2u(msb(w, x as nat) != msb(w, y as nat) && msb(w, z as nat) != msb(w, t as nat)),
{
    hide(op_val);
    let v = (x ^ y) & (z ^ t);
    assert(v < wmod(w) && (v >= half(w) <==> ((x >= half(w)) != (y >= half(w)) && (z >= half(w)) != (t >= half(w))))) by { lemma_sign2_bits(w, x, y, z, t); }
    lemma_msb(w, v);
    lemma_msb_half(w, x);
    lemma_msb_half(w, y);
    lemma_msb_half(w, z);
    lemma_msb_half(w, t);
    lemma_msb_half(w, v);
}

pub open spec fn half(w: Width) -> u64 {
    match w { Width::W1 => 0x80, Width::W2 => 0x8000, Width::W4 => 0x8000_0000, _ => 0x8000_0000_0000_0000 }
}

proof fn lemma_msb_half(w: Width, x: u64)
    requires !(w is W16), x < wmod(w),
    ensures msb(w, x as nat) == (x >= half(w)),
{
    lemma_pows();
    assert(x as nat % wmod(w) == x);
}

proof fn lemma_sign2_bits(w: Width, x: u64, y: u64, z: u64, t: u64)
    requires !(w is W16), x < wmod(w), y < wmod(w), z < wmod(w), t < wmod(w),
    ensures ({
        let v = (x ^ y) & (z ^ t);
        v < wmod(w) && (v >= half(w) <==> ((x >= half(w)) != (y >= half(w)) && (z >= half(w)) != (t >= half(w))))
    }),
{
    lemma_pows();
    match w {
        Width::W1 => {
            assert(x < 0x100 && y < 0x100 && z < 0x100 && t < 0x100 ==> ((x ^ y) & (z ^ t)) < 0x100 && (((x ^ y) & (z ^ t)) >= 0x80
                <==> ((x >= 0x80) != (y >= 0x80) && (z >= 0x80) != (t >= 0x80)))) by (bit_vector);
        },
        Width::W2 => {
            assert(x < 0x1_0000 && y < 0x1_0000 && z < 0x1_0000 && t < 0x1_0000 ==> ((x ^ y) & (z ^ t)) < 0x1_0000 && (((x ^ y) & (z ^ t)) >= 0x8000
                <==> ((x >= 0x8000) != (y >= 0x8000) && (z >= 0x8000) != (t >= 0x8000)))) by (bit_vector);
        },
        Width::W4 => {
            assert(x < 0x1_0000_0000 && y < 0x1_0000_0000 && z < 0x1_0000_0000 && t < 0x1_0000_0000 ==> ((x ^ y) & (z ^ t)) < 0x1_0000_0000 && (((x ^ y) & (z ^ t)) >= 0x8000_0000
                <==> ((x >= 0x8000_0000) != (y >= 0x8000_0000) && (z >= 0x8000_0000) != (t >= 0x8000_0000)))) by (bit_vector);
        },
        _ => {
            assert((((x ^ y) & (z ^ t)) >= 0x8000_0000_0000_0000
                <==> ((x >= 0x8000_0000_0000_0000) != (y >= 0x8000_0000_0000_0000) && (z >= 0x8000_0000_0000_0000) != (t >= 0x8000_0000_0000_0000)))) by (bit_vector);
        },
    }
}

/// The five flag terms, all known.
pub open spec fn fl_at(ns: Seq<Node>, q: Rho, fl: SFl, cf: bool, zf: bool, sf: bool, of: bool) -> bool {
    &&& fl.cf matches Some(i) && i < ns.len() && val(ns, q, i) == b2u(cf)
    &&& fl.zf matches Some(i) && i < ns.len() && val(ns, q, i) == b2u(zf)
    &&& fl.sf matches Some(i) && i < ns.len() && val(ns, q, i) == b2u(sf)
    &&& fl.of matches Some(i) && i < ns.len() && val(ns, q, i) == b2u(of)
    &&& fl.lt matches Some(i) && i < ns.len() && val(ns, q, i) == b2u(sf != of)
}

pub proof fn lemma_fl_at(ns: Seq<Node>, q: Rho, fl: SFl, f: Flags)
    requires
        f.cf is Some, f.zf is Some, f.sf is Some, f.of is Some,
        fl_at(ns, q, fl, f.cf->Some_0, f.zf->Some_0, f.sf->Some_0, f.of->Some_0),
    ensures fl_ok(ns, q, fl, f),
{
}

/// The flags of AND, OR, XOR, TEST with result `r`.
#[verifier::spinoff_prover]
pub fn logic_fl(a: &mut Arena, r: usize, w: Width) -> (fl: SFl)
    requires old(a).wf(), old(a).has(r), !(w is W16),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        forall|q: Rho| val(old(a).ns@, q, r) < wmod(w) ==> fl_ok(final(a).ns@, q, #[trigger] fl_for(fl, q),
            flags_logic(w, val(old(a).ns@, q, r))),
{
    hide(op_val);
    hide(msb);
    hide(flags_logic);
    let ghost a0 = *a;
    let zero = konst(a, 0);
    let ghost a1 = *a;
    let zf = bin_c(a, Op::Eq, r, 0, FUEL);
    let ghost a2 = *a;
    let sf = bin_c(a, Op::Shr, r, top_x(w), FUEL);
    let fl = SFl { cf: Some(zero), zf: Some(zf), sf: Some(sf), of: Some(zero), lt: Some(sf) };
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, *a);
        lemma_ext_trans(a1, a2, *a);
        lemma_ext(a0, a1);
        lemma_ext(a0, a2);
        lemma_ext(a1, *a);
        lemma_ext(a2, *a);
        assert forall|q: Rho| val(a0.ns@, q, r) < wmod(w) implies fl_ok(a.ns@, q, #[trigger] fl_for(fl, q),
            flags_logic(w, val(a0.ns@, q, r))) by {
            let v = val(a0.ns@, q, r);
            assert(a0.has(r));
            assert(a1.has(r) && a1.has(zero) && a2.has(zf));
            assert(val(a.ns@, q, zero) == 0);
            assert(val(a.ns@, q, zf) == b2u(v == 0)) by { reveal(op_val); }
            assert(val(a.ns@, q, sf) == b2u(msb(w, v as nat))) by { lemma_msb(w, v); }
            assert((v as nat % wmod(w) == 0) == (v == 0)) by {
                lemma_mod_once(v as int, wmod(w) as int);
            }
            assert({
                let f = flags_logic(w, v);
                f.cf == Some(false) && f.zf == Some(v == 0) && f.sf == Some(msb(w, v as nat)) && f.of == Some(false)
            }) by { reveal(flags_logic); }
            lemma_fl_at(a.ns@, q, fl, flags_logic(w, v));
        }
    }
    fl
}

/// A handle for a quantifier's trigger.
pub open spec fn fl_for(fl: SFl, q: Rho) -> SFl { fl }

/// The terms CF, ZF, SF, OF and LT of an ADD or SUB of `x` and `y` with result `r`, but for CF and OF's operands.
pub fn rest_fl(a: &mut Arena, cf: usize, ov: usize, r: usize, w: Width) -> (fl: SFl)
    requires old(a).wf(), old(a).has(cf), old(a).has(ov), old(a).has(r), !(w is W16),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        forall|q: Rho, c: bool, o: bool| #![trigger fl_for(fl, q), b2u(c), b2u(o)]
            val(old(a).ns@, q, r) < wmod(w) && val(old(a).ns@, q, cf) == b2u(c) && op_val(Op::Shr, val(old(a).ns@, q, ov), top(w)) == b2u(o)
            ==> fl_at(final(a).ns@, q, fl_for(fl, q), c, val(old(a).ns@, q, r) == 0, msb(w, val(old(a).ns@, q, r) as nat), o),
{
    hide(op_val);
    let ghost a0 = *a;
    let zf = bin_c(a, Op::Eq, r, 0, FUEL);
    let ghost a1 = *a;
    let sf = bin_c(a, Op::Shr, r, top_x(w), FUEL);
    let ghost a2 = *a;
    let of = bin_c(a, Op::Shr, ov, top_x(w), FUEL);
    let ghost a3 = *a;
    let lt = bin(a, Op::Xor, sf, of, FUEL);
    let fl = SFl { cf: Some(cf), zf: Some(zf), sf: Some(sf), of: Some(of), lt: Some(lt) };
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, a3);
        lemma_ext_trans(a0, a3, *a);
        lemma_ext_trans(a1, a2, a3);
        lemma_ext_trans(a1, a3, *a);
        lemma_ext_trans(a2, a3, *a);
        lemma_ext(a0, a1);
        lemma_ext(a0, a2);
        lemma_ext(a0, *a);
        lemma_ext(a1, *a);
        lemma_ext(a2, *a);
        lemma_ext(a3, *a);
        assert forall|q: Rho, c: bool, o: bool| #![trigger fl_for(fl, q), b2u(c), b2u(o)]
            val(a0.ns@, q, r) < wmod(w) && val(a0.ns@, q, cf) == b2u(c) && op_val(Op::Shr, val(a0.ns@, q, ov), top(w)) == b2u(o)
            implies fl_at(a.ns@, q, fl_for(fl, q), c, val(a0.ns@, q, r) == 0, msb(w, val(a0.ns@, q, r) as nat), o) by {
            let v = val(a0.ns@, q, r);
            let s = msb(w, v as nat);
            assert(a0.has(r) && a0.has(cf) && a0.has(ov));
            assert(a1.has(zf) && a2.has(sf) && a3.has(of));
            assert(val(a.ns@, q, zf) == b2u(v == 0)) by { reveal(op_val); }
            assert(val(a.ns@, q, sf) == b2u(s)) by { lemma_msb(w, v); }
            assert(val(a.ns@, q, of) == b2u(o));
            assert(val(a.ns@, q, lt) == b2u(s != o)) by {
                reveal(op_val);
                assert(0u64 ^ 0u64 == 0u64 && 0u64 ^ 1u64 == 1u64 && 1u64 ^ 0u64 == 1u64 && 1u64 ^ 1u64 == 0u64) by (bit_vector);
            }
        }
    }
    fl
}

/// The flags of ADD of `x` and `y` with result `r`.
#[verifier::spinoff_prover]
pub fn add_fl(a: &mut Arena, x: usize, y: usize, r: usize, w: Width) -> (fl: SFl)
    requires old(a).wf(), old(a).has(x), old(a).has(y), old(a).has(r), !(w is W16),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        forall|q: Rho|
            val(old(a).ns@, q, x) < wmod(w) && val(old(a).ns@, q, y) < wmod(w)
            && val(old(a).ns@, q, r) == (val(old(a).ns@, q, x) + val(old(a).ns@, q, y)) % (wmod(w) as int)
            ==> fl_ok(final(a).ns@, q, #[trigger] fl_for(fl, q), flags_add(w, val(old(a).ns@, q, x), val(old(a).ns@, q, y), false)),
{
    hide(op_val);
    hide(msb);
    hide(flags_add);
    hide(wmod);
    let ghost a0 = *a;
    let cf = if matches!(w, Width::W8) { crate::tv_rule_carry::carry(a, r, x, y) } else { bin(a, Op::Lt, r, x, FUEL) };
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let u = bin(a, Op::Xor, x, r, FUEL);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_ext(a0, a2); }
    let v = bin(a, Op::Xor, y, r, FUEL);
    let ghost a3 = *a;
    proof { lemma_ext_trans(a0, a2, a3); lemma_ext(a2, a3); }
    let ov = bin(a, Op::And, u, v, FUEL);
    let ghost a4 = *a;
    proof { lemma_ext_trans(a0, a3, a4); lemma_ext(a1, a2); lemma_ext(a1, a3); lemma_ext(a1, a4); lemma_ext(a3, a4); lemma_ext(a0, a4);
        lemma_ext_trans(a1, a2, a3); lemma_ext_trans(a1, a3, a4); }
    let fl = rest_fl(a, cf, ov, r, w);
    proof {
        lemma_ext_trans(a0, a4, *a);
        assert forall|q: Rho|
            val(a0.ns@, q, x) < wmod(w) && val(a0.ns@, q, y) < wmod(w)
            && val(a0.ns@, q, r) == (val(a0.ns@, q, x) + val(a0.ns@, q, y)) % (wmod(w) as int)
            implies fl_ok(a.ns@, q, #[trigger] fl_for(fl, q), flags_add(w, val(a0.ns@, q, x), val(a0.ns@, q, y), false)) by {
            let (p, s, t) = (val(a0.ns@, q, x), val(a0.ns@, q, y), val(a0.ns@, q, r));
            let f = flags_add(w, p, s, false);
            let c = f.cf->Some_0;
            let o = f.of->Some_0;
            lemma_add_nums(w, p, s, t);
            assert(a0.has(x) && a0.has(y) && a0.has(r));
            assert(a1.has(cf) && a2.has(u) && a3.has(v) && a4.has(ov));
            assert(val(a4.ns@, q, r) == t);
            assert(val(a4.ns@, q, cf) == b2u(c)) by {
                reveal(op_val);
                if w is W8 { assert(t == wrap(p + s)) by { reveal(wmod); } }
                assert(val(a1.ns@, q, cf) == op_val(Op::Lt, t, p));
            }
            assert(val(a4.ns@, q, ov) == (p ^ t) & (s ^ t)) by { reveal(op_val); }
            lemma_sign2(w, p, t, s, t);
            assert(op_val(Op::Shr, val(a4.ns@, q, ov), top(w)) == b2u(o));
            assert(fl_at(a.ns@, q, fl_for(fl, q), c, t == 0, msb(w, t as nat), o)) by {
                assert(b2u(c) == b2u(c) && b2u(o) == b2u(o));
            }
            lemma_fl_at(a.ns@, q, fl, f);
        }
    }
    fl
}

/// Signed overflow of a sum read from the signs, `h` half the modulus.
proof fn lemma_add_of(x: int, y: int, r: int, h: int)
    requires 0 <= x < 2 * h, 0 <= y < 2 * h, r == if x + y >= 2 * h { x + y - 2 * h } else { x + y },
    ensures ({
        let t = (if x >= h { x - 2 * h } else { x }) + (if y >= h { y - 2 * h } else { y });
        (t < -h || t >= h) <==> ((x >= h) != (r >= h) && (y >= h) != (r >= h))
    }),
{
}

proof fn lemma_sub_of(x: int, y: int, r: int, h: int)
    requires 0 <= x < 2 * h, 0 <= y < 2 * h, r == if x < y { x - y + 2 * h } else { x - y },
    ensures ({
        let t = (if x >= h { x - 2 * h } else { x }) - (if y >= h { y - 2 * h } else { y });
        (t < -h || t >= h) <==> ((x >= h) != (y >= h) && (x >= h) != (r >= h))
    }),
{
}

/// A value below the modulus is its own remainder, for proofs that keep `wmod` opaque.
pub proof fn lemma_wmod(w: Width, x: int)
    requires !(w is W16),
    ensures 0 < wmod(w) <= 0x1_0000_0000_0000_0000, 0 <= x < wmod(w) ==> x % (wmod(w) as int) == x,
{
    if 0 <= x < wmod(w) {
        vstd::arithmetic::div_mod::lemma_small_mod(x as nat, wmod(w));
    }
}

/// `k` modulo `2h`, for `k` within one modulus of the range.
pub proof fn lemma_mod_once(k: int, m: int)
    requires 0 < m, -m <= k < 2 * m,
    ensures k % m == if k < 0 { k + m } else if k >= m { k - m } else { k },
{
    if k < 0 {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(k, m, -1, k + m);
    } else if k >= m {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(k, m, 1, k - m);
    } else {
        vstd::arithmetic::div_mod::lemma_small_mod(k as nat, m as nat);
    }
}

pub proof fn lemma_sx_msb(w: Width, x: u64)
    requires x as nat % wmod(w) == x,
    ensures
        sx(w, x as nat) == if x >= (wmod(w) / 2) as int { x - wmod(w) } else { x as int },
        msb(w, x as nat) == (x >= (wmod(w) / 2) as int),
{
}

/// The fields of `flags_add` that `fl_ok` reads, unfolded.
#[verifier::spinoff_prover]
proof fn lemma_add_fields(w: Width, x: u64, y: u64)
    requires x as nat % wmod(w) == x, y as nat % wmod(w) == y,
    ensures ({
        let f = flags_add(w, x, y, false);
        let v = (x as nat + y as nat) % wmod(w);
        let t = sx(w, x as nat) + sx(w, y as nat);
        &&& f.cf == Some(x + y >= wmod(w))
        &&& f.zf == Some(v % wmod(w) == 0)
        &&& f.sf == Some(msb(w, v))
        &&& f.of == Some(t < -((wmod(w) / 2) as int) || t >= (wmod(w) / 2) as int)
    }),
{
    hide(wmod);
    hide(sx);
    hide(msb);
}

/// ADD's flags as facts about the truncated operands.
#[verifier::spinoff_prover]
proof fn lemma_add_nums(w: Width, x: u64, y: u64, r: u64)
    requires !(w is W16), x < wmod(w), y < wmod(w), r == (x + y) % (wmod(w) as int),
    ensures ({
        let f = flags_add(w, x, y, false);
        &&& r < wmod(w)
        &&& f.cf == Some(r < x)
        &&& f.zf == Some(r == 0)
        &&& f.sf == Some(msb(w, r as nat))
        &&& f.of == Some(msb(w, x as nat) != msb(w, r as nat) && msb(w, y as nat) != msb(w, r as nat))
    }),
{
    hide(flags_add);
    hide(sx);
    hide(msb);
    let m = wmod(w) as int;
    let h = m / 2;
    assert(m == 2 * h && h == (wmod(w) / 2) as int);
    lemma_mod_once(x + y, m);
    lemma_mod_once(x as int, m);
    lemma_mod_once(y as int, m);
    lemma_mod_once(r as int, m);
    lemma_add_fields(w, x, y);
    assert((x as nat + y as nat) % wmod(w) == r as nat);
    lemma_sx_msb(w, x);
    lemma_sx_msb(w, y);
    lemma_sx_msb(w, r);
    lemma_add_of(x as int, y as int, r as int, h);
}

/// The flags of SUB and CMP of `x` and `y` with result `r`.
#[verifier::spinoff_prover]
pub fn sub_fl(a: &mut Arena, x: usize, y: usize, r: usize, w: Width) -> (fl: SFl)
    requires old(a).wf(), old(a).has(x), old(a).has(y), old(a).has(r), !(w is W16),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        forall|q: Rho|
            val(old(a).ns@, q, x) < wmod(w) && val(old(a).ns@, q, y) < wmod(w)
            && val(old(a).ns@, q, r) == (val(old(a).ns@, q, x) - val(old(a).ns@, q, y)) % (wmod(w) as int)
            ==> fl_ok(final(a).ns@, q, #[trigger] fl_for(fl, q), flags_sub(w, val(old(a).ns@, q, x), val(old(a).ns@, q, y), false)),
{
    hide(op_val);
    hide(msb);
    hide(flags_sub);
    hide(wmod);
    let ghost a0 = *a;
    let cf = bin(a, Op::Lt, x, y, FUEL);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let u = bin(a, Op::Xor, x, y, FUEL);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_ext(a0, a2); }
    let v = bin(a, Op::Xor, x, r, FUEL);
    let ghost a3 = *a;
    proof { lemma_ext_trans(a0, a2, a3); lemma_ext(a2, a3); }
    let ov = bin(a, Op::And, u, v, FUEL);
    let ghost a4 = *a;
    proof { lemma_ext_trans(a0, a3, a4); lemma_ext(a1, a2); lemma_ext(a1, a3); lemma_ext(a1, a4); lemma_ext(a3, a4); lemma_ext(a0, a4);
        lemma_ext_trans(a1, a2, a3); lemma_ext_trans(a1, a3, a4); }
    let fl = rest_fl(a, cf, ov, r, w);
    proof {
        lemma_ext_trans(a0, a4, *a);
        assert forall|q: Rho|
            val(a0.ns@, q, x) < wmod(w) && val(a0.ns@, q, y) < wmod(w)
            && val(a0.ns@, q, r) == (val(a0.ns@, q, x) - val(a0.ns@, q, y)) % (wmod(w) as int)
            implies fl_ok(a.ns@, q, #[trigger] fl_for(fl, q), flags_sub(w, val(a0.ns@, q, x), val(a0.ns@, q, y), false)) by {
            let (p, s, t) = (val(a0.ns@, q, x), val(a0.ns@, q, y), val(a0.ns@, q, r));
            let f = flags_sub(w, p, s, false);
            let c = f.cf->Some_0;
            let o = f.of->Some_0;
            lemma_sub_nums(w, p, s, t);
            assert(a0.has(x) && a0.has(y) && a0.has(r));
            assert(a1.has(cf) && a2.has(u) && a3.has(v) && a4.has(ov));
            assert(val(a4.ns@, q, r) == t);
            assert(val(a4.ns@, q, cf) == b2u(c)) by { reveal(op_val); }
            assert(val(a4.ns@, q, ov) == (p ^ s) & (p ^ t)) by { reveal(op_val); }
            lemma_sign2(w, p, s, p, t);
            assert(op_val(Op::Shr, val(a4.ns@, q, ov), top(w)) == b2u(o));
            assert(fl_at(a.ns@, q, fl_for(fl, q), c, t == 0, msb(w, t as nat), o)) by {
                assert(b2u(c) == b2u(c) && b2u(o) == b2u(o));
            }
            lemma_fl_at(a.ns@, q, fl, f);
        }
    }
    fl
}

/// The fields of `flags_sub` that `fl_ok` reads, unfolded.
#[verifier::spinoff_prover]
proof fn lemma_sub_fields(w: Width, x: u64, y: u64)
    requires x as nat % wmod(w) == x, y as nat % wmod(w) == y,
    ensures ({
        let f = flags_sub(w, x, y, false);
        let v = ((x - y) % (wmod(w) as int)) as nat;
        let t = sx(w, x as nat) - sx(w, y as nat);
        &&& f.cf == Some(x < y)
        &&& f.zf == Some(v % wmod(w) == 0)
        &&& f.sf == Some(msb(w, v))
        &&& f.of == Some(t < -((wmod(w) / 2) as int) || t >= (wmod(w) / 2) as int)
    }),
{
    hide(wmod);
    hide(sx);
    hide(msb);
}

/// SUB's flags as facts about the truncated operands.
#[verifier::spinoff_prover]
proof fn lemma_sub_nums(w: Width, x: u64, y: u64, r: u64)
    requires !(w is W16), x < wmod(w), y < wmod(w), r == (x - y) % (wmod(w) as int),
    ensures ({
        let f = flags_sub(w, x, y, false);
        &&& r < wmod(w)
        &&& f.cf == Some(x < y)
        &&& f.zf == Some(r == 0)
        &&& f.sf == Some(msb(w, r as nat))
        &&& f.of == Some(msb(w, x as nat) != msb(w, y as nat) && msb(w, x as nat) != msb(w, r as nat))
    }),
{
    hide(flags_sub);
    hide(sx);
    hide(msb);
    let m = wmod(w) as int;
    let h = m / 2;
    assert(m == 2 * h && h == (wmod(w) / 2) as int);
    lemma_mod_once(x - y, m);
    lemma_mod_once(x as int, m);
    lemma_mod_once(y as int, m);
    lemma_mod_once(r as int, m);
    lemma_sub_fields(w, x, y);
    lemma_sx_msb(w, x);
    lemma_sx_msb(w, y);
    lemma_sx_msb(w, r);
    lemma_sub_of(x as int, y as int, r as int, h);
}

/// Hand-derived results: the sign bit read by a shift, and the overflow of `0x7f + 1` at a byte (SDM Vol. 2 ADD: OF).
proof fn witness_flags()
{
    lemma_msb(Width::W1, 0x80);
    lemma_msb(Width::W1, 0x7f);
    assert(msb(Width::W1, 0x80) && !msb(Width::W1, 0x7f)) by (compute);
    assert(op_val(Op::Shr, 0x80, 7) == 1 && op_val(Op::Shr, 0x7f, 7) == 0);
    assert(flags_add(Width::W1, 0x7f, 1, false).of == Some(true)) by (compute);
    assert(flags_add(Width::W1, 0x7f, 1, false).cf == Some(false)) by (compute);
}

} // verus!

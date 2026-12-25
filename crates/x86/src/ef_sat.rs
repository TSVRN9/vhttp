//! **`saturating_add` and `saturating_sub`** of unsigned integers of up to eight bytes (docs/x86/calls.md §2.3): the sum or the greatest value, the difference or 0, as the
//! choice by a comparison that a `cmov` is too.
#[cfg(verus_keep_ghost)]
use crate::ef_args::lemma_cap8;
use crate::ef_callee::*;
use crate::ef_rv::{bytes_of, int_ck, int_of};
#[cfg(verus_keep_ghost)]
use crate::ef_rv::num_ok;
use crate::ef_state::*;
use crate::ef_val::*;
use crate::tv_select::select;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{bits, ival, signed, trunc};
use ctcore::syntax::IntTy as CTy;
#[cfg(verus_keep_ghost)]
use ctmir::mir::MirCrate;
#[cfg(verus_keep_ghost)]
use ctmir::sem::in_range;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_agree_b::{cap, lemma_dec};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::enc_int;
use ctmir::sem_eff_leaf::Leaf;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::{clamp, int_leaf};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::{int_val, pbytes, prim};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::{x_pbytes, x_prim, Cx as Dump};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, pow2};
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use vstd::prelude::*;

verus! {

/// The greatest value of `n` bytes.
pub open spec fn top(n: int) -> u64 { if n == 1 { 0xff } else if n == 2 { 0xffff } else if n == 4 { 0xffff_ffff } else { u64::MAX } }

pub open spec fn n_ok(n: int) -> bool { n == 1 || n == 2 || n == 4 || n == 8 }

/// What the two leaves give as numbers.
pub open spec fn sat(l: Leaf, n: int, x: u64, y: u64) -> u64 { if l is SatAdd { if x + y > top(n) { top(n) } else { (x + y) as u64 } } else if x < y { 0 } else { (x - y) as u64 } }

proof fn lemma_cap_n(n: nat)
    requires n_ok(n as int),
    ensures cap(n) == top(n as int) + 1, pow2(8 * n) == cap(n),
{
    lemma2_to64();
    vstd::arithmetic::power2::lemma2_to64_rest();
    lemma_cap8();
    reveal_with_fuel(cap, 9);
}

/// The leaf on two integers of the type `it`, of which each is `n` bytes.
proof fn lemma_clamp(l: Leaf, it: CTy, n: int, x: u64, y: u64)
    requires l is SatAdd || l is SatSub, n_ok(n), n == pbytes(it), !signed(it), !(it is Bool), x <= top(n), y <= top(n),
    ensures ({
        let (a, c) = (ival(it, x as u128), ival(it, y as u128));
        clamp(it, if l is SatAdd { a + c } else { a - c }) == sat(l, n, x, y)
    }),
{
    lemma_cap_n(n as nat);
    let m = pow2(bits(it)) as int;
    assert(bits(it) == 8 * n);
    assert(m == top(n) + 1);
    vstd::arithmetic::div_mod::lemma_small_mod(x as nat, m as nat);
    vstd::arithmetic::div_mod::lemma_small_mod(y as nat, m as nat);
    let z = if l is SatAdd { x + y } else { x - y };
    if 0 <= z < m { vstd::arithmetic::div_mod::lemma_small_mod(z as nat, m as nat); }
    vstd::arithmetic::div_mod::lemma_small_mod((m - 1) as nat, m as nat);
}

/// The chunks `z` are what the leaf gives.
pub open spec fn sat_is(m: MirCrate, l: Leaf, ns: Seq<Node>, z: Seq<Ck>, v: Vw, q: Rho, xs: Seq<EV>) -> bool {
    match int_leaf(m, l, xs) { Ok(bs) => cks_ok(v, ns, q, z, bs), Err(r) => r is Ub }
}

/// `k` if the condition `o` holds, else the term `s`.
fn sat_pick(a: &mut Arena, o: usize, k: u64, s: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(o), old(a).has(s),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho, b: bool| #![trigger val(final(a).ns@, q, r), b2u(b)] val(old(a).ns@, q, o) == b2u(b) ==> val(final(a).ns@, q, r) == if b { k } else { val(old(a).ns@, q, s) },
{
    let ghost a0 = *a;
    let c = konst(a, k);
    let ghost a1 = *a;
    let r = select(a, o, c, s);
    proof {
        assert forall|q: Rho, b: bool| #![trigger val(a.ns@, q, r), b2u(b)] val(a0.ns@, q, o) == b2u(b) implies val(a.ns@, q, r) == if b { k } else { val(a0.ns@, q, s) } by {
            lemma_ext_val(a0, a1, q, o);
            lemma_ext_val(a0, a1, q, s);
            assert(val(a1.ns@, q, c) == k);
        }
    }
    r
}

fn sat_sub(a: &mut Arena, x: usize, y: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x), old(a).has(y),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == sat(Leaf::SatSub, 8, val(old(a).ns@, q, x), val(old(a).ns@, q, y)),
{
    let ghost a0 = *a;
    let s = bin(a, Op::Sub, x, y, 8);
    let ghost a1 = *a;
    let o = bin(a, Op::Lt, x, y, 8);
    let ghost a2 = *a;
    let r = sat_pick(a, o, 0, s);
    proof {
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == sat(Leaf::SatSub, 8, val(a0.ns@, q, x), val(a0.ns@, q, y)) by {
            let (u, w) = (val(a0.ns@, q, x), val(a0.ns@, q, y));
            lemma_ext_val(a0, a1, q, x);
            lemma_ext_val(a0, a1, q, y);
            lemma_ext_val(a1, a2, q, s);
            assert(val(a2.ns@, q, o) == b2u(u < w));
        }
    }
    r
}

/// The sum is over the greatest value: for eight bytes it is below a part then.
proof fn lemma_carry(u: u64, w: u64)
    ensures (crate::state::wrap(u + w) < u) == (u + w > u64::MAX), u + w <= u64::MAX ==> crate::state::wrap(u + w) == u + w,
{
}

/// Whether the sum `s` of `x` and another is over `k`, the greatest value of `n` bytes.
fn sat_over(a: &mut Arena, n: usize, k: u64, x: usize, s: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x), old(a).has(s), k == top(n as int), n_ok(n as int),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho, w: u64| #![trigger val(final(a).ns@, q, r), crate::state::wrap(val(old(a).ns@, q, x) + w)]
            val(old(a).ns@, q, x) <= k && w <= k && val(old(a).ns@, q, s) == crate::state::wrap(val(old(a).ns@, q, x) + w) ==> val(final(a).ns@, q, r) == b2u(val(old(a).ns@, q, x) + w > k),
{
    let ghost a0 = *a;
    if n == 8 {
        let r = bin(a, Op::Lt, s, x, 8);
        proof {
            assert forall|q: Rho, w: u64| #![trigger val(a.ns@, q, r), crate::state::wrap(val(a0.ns@, q, x) + w)]
                val(a0.ns@, q, x) <= k && w <= k && val(a0.ns@, q, s) == crate::state::wrap(val(a0.ns@, q, x) + w) implies val(a.ns@, q, r) == b2u(val(a0.ns@, q, x) + w > k) by {
                lemma_carry(val(a0.ns@, q, x), w);
            }
        }
        return r;
    }
    let c = konst(a, k);
    let ghost b = *a;
    let r = bin(a, Op::Lt, c, s, 8);
    proof {
        assert forall|q: Rho, w: u64| #![trigger val(a.ns@, q, r), crate::state::wrap(val(a0.ns@, q, x) + w)]
            val(a0.ns@, q, x) <= k && w <= k && val(a0.ns@, q, s) == crate::state::wrap(val(a0.ns@, q, x) + w) implies val(a.ns@, q, r) == b2u(val(a0.ns@, q, x) + w > k) by {
            lemma_ext_val(a0, b, q, s);
            lemma_carry(val(a0.ns@, q, x), w);
        }
    }
    r
}

fn sat_add(a: &mut Arena, n: usize, x: usize, y: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x), old(a).has(y), n_ok(n as int),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| #![trigger val(final(a).ns@, q, r)] val(old(a).ns@, q, x) <= top(n as int) && val(old(a).ns@, q, y) <= top(n as int)
            ==> val(final(a).ns@, q, r) == sat(Leaf::SatAdd, n as int, val(old(a).ns@, q, x), val(old(a).ns@, q, y)),
{
    hide(op_val);
    let ghost a0 = *a;
    let k: u64 = if n == 1 { 0xff } else if n == 2 { 0xffff } else if n == 4 { 0xffff_ffff } else { u64::MAX };
    let s = bin(a, Op::Add, x, y, 8);
    let ghost a1 = *a;
    proof { assert forall|q: Rho| #[trigger] val(a1.ns@, q, s) == crate::state::wrap(val(a0.ns@, q, x) + val(a0.ns@, q, y)) by { reveal(op_val); } }
    let o = sat_over(a, n, k, x, s);
    let ghost a2 = *a;
    let r = sat_pick(a, o, k, s);
    proof {
        assert forall|q: Rho| #![trigger val(a.ns@, q, r)] val(a0.ns@, q, x) <= k && val(a0.ns@, q, y) <= k implies val(a.ns@, q, r) == sat(Leaf::SatAdd, n as int, val(a0.ns@, q, x), val(a0.ns@, q, y)) by {
            let (u, w) = (val(a0.ns@, q, x), val(a0.ns@, q, y));
            lemma_ext_val(a0, a1, q, x);
            assert(val(a1.ns@, q, s) == crate::state::wrap(val(a1.ns@, q, x) + w));
            assert(val(a2.ns@, q, o) == b2u(u + w > k));
            lemma_ext_val(a1, a2, q, s);
            lemma_carry(u, w);
        }
    }
    r
}

/// The number that the terms `x` and `y` give.
fn sat_t(a: &mut Arena, l: &Leaf, n: usize, x: usize, y: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x), old(a).has(y), *l is SatAdd || *l is SatSub, n_ok(n as int),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| #![trigger val(final(a).ns@, q, r)] val(old(a).ns@, q, x) <= top(n as int) && val(old(a).ns@, q, y) <= top(n as int)
            ==> val(final(a).ns@, q, r) == sat(*l, n as int, val(old(a).ns@, q, x), val(old(a).ns@, q, y)),
{
    if matches!(l, Leaf::SatAdd) { sat_add(a, n, x, y) } else { sat_sub(a, x, y) }
}

/// **The result** on the arguments `svs`. Refused: signed integers, and those of sixteen bytes.
pub fn sat_x(a: &mut Arena, c: &Dump, l: &Leaf, svs: &Vec<SV>) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cx_ok(*c), svs_in(old(a).ns@, svs@), *l is SatAdd || *l is SatSub,
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> svs@.len() == 2 && cks_in(final(a).ns@, z@) && forall|v: Vw, q: Rho, xs: Seq<EV>| #[trigger] svs_ok(v, old(a).ns@, q, svs@, xs) ==> sat_is(*c.m, *l, final(a).ns@, z@, v, q, xs),
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(*a); }
    if svs.len() != 2 { return None; }
    let it = x_prim(c, svs[0].ty)?;
    if !matches!(it, CTy::U8 | CTy::U16 | CTy::U32 | CTy::U64 | CTy::Usize) { return None; }
    let n = x_pbytes(&it);
    if bytes_of(&svs[0].cs)? != n || bytes_of(&svs[1].cs)? != n { return None; }
    assert(cks_in(a0.ns@, svs@[0].cs@) && cks_in(a0.ns@, svs@[1].cs@));
    let x = int_of(a, &svs[0].cs)?;
    let ghost a1 = *a;
    proof { lemma_cks_ext(a0, a1, arbitrary(), arbitrary(), svs@[1].cs@, seq![]); }
    let y = match int_of(a, &svs[1].cs) { Some(y) => y, None => { proof { lemma_ext_trans(a0, a1, *a); } return None } };
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); }
    let t = sat_t(a, l, n, x, y);
    let r = int_ck(n, t);
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, *a);
        assert forall|v: Vw, q: Rho, xs: Seq<EV>| #[trigger] svs_ok(v, a0.ns@, q, svs@, xs) implies sat_is(*c.m, *l, a.ns@, r@, v, q, xs) by {
            assert(sv_ok(v, a0.ns@, q, svs@[0], xs[0]) && sv_ok(v, a0.ns@, q, svs@[1], xs[1]));
            lemma_cks_ext(a0, a1, v, q, svs@[1].cs@, xs[1].bs);
            let (u, w) = (val(a2.ns@, q, x), val(a2.ns@, q, y));
            assert(u == val(a1.ns@, q, x));
            assert(num_ok(int_val(xs[0].bs), u) && num_ok(int_val(xs[1].bs), w));
            lemma_dec(xs[0].bs);
            lemma_dec(xs[1].bs);
            lemma_cap_n(n as nat);
            if int_val(xs[0].bs) is Ok && int_val(xs[1].bs) is Ok {
                assert(u <= top(n as int) && w <= top(n as int));
                lemma_clamp(*l, it, n as int, u, w);
                assert(cks_ok(v, a.ns@, q, r@, enc(val(a.ns@, q, t) as nat, n as nat, None)));
            }
        }
    }
    Some(r)
}

} // verus!

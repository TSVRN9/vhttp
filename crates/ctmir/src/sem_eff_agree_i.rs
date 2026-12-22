//! Integers and pointers as bytes, for the proof of `sem_eff_agree`: results fit the bytes they are stored in.
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, int_of, int_ty, layout, rigid, strip_pat, tfuel, vec_elem};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_b::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_c::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_p::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{binop, bits, cast, trunc, unop};
#[allow(unused_imports)]
use ctcore::sem::{Val};
#[allow(unused_imports)]
use ctcore::syntax::{BinOp as COp, IntTy as CTy, UnOp as CUn};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma_pow2_adds, lemma_pow2_pos, pow2};
use vstd::prelude::*;

verus! {

pub proof fn lemma_cap_pow(n: nat)
    ensures cap(n) == pow2(8 * n),
    decreases n,
{
    vstd::arithmetic::power2::lemma2_to64();
    if n > 0 { lemma_cap_pow((n - 1) as nat); lemma_pow2_adds(8, 8 * ((n - 1) as nat)); assert(8 + 8 * (n - 1) == 8 * n); }
}

/// The low bits of a type fit its bytes.
pub proof fn lemma_trunc(it: CTy, x: int)
    ensures trunc(it, x) < cap(pbytes(it)), cap(pbytes(it)) >= 2,
{
    let p = pow2(bits(it));
    lemma_pow2_pos(bits(it));
    lemma_cap_pow(pbytes(it));
    vstd::arithmetic::power2::lemma2_to64();
    assert(0 <= x % (p as int) < p) by (nonlinear_arith) requires p > 0;
    if it is Bool { assert(pow2(1) == 2); }
    if it is U128 || it is I128 { lemma_pow2_adds(64, 64); assert(pow2(64) * pow2(64) == 0x1_0000_0000_0000_0000 * 0x1_0000_0000_0000_0000); }
    assert(bits(it) >= 8 ==> pow2(bits(it)) >= 2) by { if bits(it) >= 8 { lemma_pow2_adds(8, (bits(it) - 8) as nat); lemma_pow2_pos((bits(it) - 8) as nat); assert(pow2(8) * pow2((bits(it) - 8) as nat) >= 2) by (nonlinear_arith) requires pow2(8) == 256, pow2((bits(it) - 8) as nat) >= 1; } }
}

pub open spec fn is_rel(op: COp) -> bool { op is Eq || op is Lt || op is Le || op is Ne || op is Ge || op is Gt }

pub proof fn lemma_binop_fits(op: COp, it: CTy, a: u128, c: u128)
    ensures binop(op, it, a, c) < cap(pbytes(if is_rel(op) { CTy::Bool } else { it })),
{
    reveal(binop);
    let r = binop(op, it, a, c);
    lemma_cap();
    let x = r as int;
    match op {
        _ => { assert forall|y: int| #[trigger] trunc(it, y) < cap(pbytes(it)) by { lemma_trunc(it, y); } lemma_trunc(it, 0); },
    }
}

/// An integer result.
pub proof fn lemma_int_rep(m: MirCrate, mem: Mem, am: AMap, dt: Ty, it: CTy, v: u128)
    requires prim(m, dt) == Some(it), v < cap(pbytes(it)),
    ensures rep(m, mem, am, Val::Int(v), dt, enc_int(it, v), yes(enc_int(it, v).len())), enc_int(it, v).len() == pbytes(it),
{
    lemma_enc(v as nat, pbytes(it), None);
}

/// The integer a value's bytes hold.
pub proof fn lemma_int_of(m: MirCrate, mem: Mem, am: AMap, x: u128, t: Ty, bs: Seq<AB>)
    requires rep(m, mem, am, Val::Int(x), t, bs, yes(bs.len())), int_val(bs) is Ok,
    ensures int_val(bs)->Ok_0 == x,
{
    lemma_yes(bs.len(), 0, 0);
}

/// The value of an array seen as a slice of its elements.
pub proof fn lemma_arr_slice(m: MirCrate, mem: Mem, am: AMap, v: Val, t: Ty, s: Ty, bs: Seq<AB>, w: Seq<bool>)
    requires rep(m, mem, am, v, t, bs, w), rigid(m, t) is Some, rigid(m, t)->Some_0 is Array, rigid(m, s) is Some, rigid(m, s)->Some_0 is Slice, elem(m, t) == elem(m, s),
    ensures rep(m, mem, am, v, s, bs, w), v is Unit || v is Arr, elem(m, t) is Some && v is Arr ==> arr_len(m, t) == Some(v->Arr_0.len()),
{
    if let Val::Arr(vs) = v {
        if let Some((x, z)) = elem(m, t) {
            assert forall|i: int| 0 <= i < vs.len() implies rep_at(m, mem, am, #[trigger] vs[i], x, Some((i * z) as nat), bs, w) by {}
        }
    }
}

// ------------------------------------------------------------------ bytes put together

/// `bs` holds the value `x` at `o`.
pub open spec fn laid(bs: Seq<AB>, o: Option<nat>, x: EV) -> bool { o is Some && part(bs, o->Some_0, x.bs.len()) == x.bs && o->Some_0 + x.bs.len() <= bs.len() }

/// The parts `build` lays down are there.
pub proof fn lemma_build(m: MirCrate, os: Seq<MachineSize>, vs: Seq<EV>, n: nat, k: nat, ts: Seq<Ty>)
    requires build(os, vs, n, k) is Ok, ts.len() == vs.len(), flds_ok(m, ts, os, n), forall|i: int| 0 <= i < vs.len() ==> szal(m, #[trigger] ts[i]) is Some && szal(m, ts[i])->Some_0.0 == vs[i].bs.len(),
    ensures
        build(os, vs, n, k)->Ok_0.len() == n, k <= vs.len(),
        forall|i: int| 0 <= i < k ==> laid(build(os, vs, n, k)->Ok_0, off_at(os, i as nat), #[trigger] vs[i]),
    decreases k,
{
    if k > 0 {
        lemma_build(m, os, vs, n, (k - 1) as nat, ts);
        let acc = build(os, vs, n, (k - 1) as nat)->Ok_0;
        let o = off_at(os, (k - 1) as nat)->Some_0;
        let s = vs[k - 1].bs;
        let r = build(os, vs, n, k)->Ok_0;
        assert(r == over(acc, o, s));
        assert(szal(m, ts[k - 1]) is Some);
        assert forall|i: int| 0 <= i < k implies laid(r, off_at(os, i as nat), #[trigger] vs[i]) by {
            assert(szal(m, ts[i]) is Some);
            if i < k - 1 {
                assert(laid(acc, off_at(os, i as nat), vs[i]));
                assert(off_range(off_at(os, i as nat)->Some_0, vs[i].bs.len(), o, s.len()));
                if vs[i].bs.len() == 0 { assert(part(r, off_at(os, i as nat)->Some_0, 0) =~= vs[i].bs); }
            }
            lemma_over(acc, o, s, off_at(os, i as nat)->Some_0, vs[i].bs.len());
            lemma_part_all(s);
        }
    }
}

pub proof fn lemma_build_arr(z: nat, vs: Seq<EV>, n: nat, k: nat)
    requires build_arr(z, vs, n, k) is Ok,
    ensures
        build_arr(z, vs, n, k)->Ok_0.len() == n, k <= vs.len(),
        forall|i: int| 0 <= i < k ==> (#[trigger] vs[i]).bs.len() == z && part(build_arr(z, vs, n, k)->Ok_0, (i * z) as nat, z) == vs[i].bs && i * z + z <= n,
    decreases k,
{
    if k > 0 {
        lemma_build_arr(z, vs, n, (k - 1) as nat);
        let acc = build_arr(z, vs, n, (k - 1) as nat)->Ok_0;
        let o = ((k - 1) * z) as nat;
        assert((k - 1) * z >= 0) by (nonlinear_arith) requires k > 0;
        assert(k * z == (k - 1) * z + z) by (nonlinear_arith);
        let s = vs[k - 1].bs;
        assert forall|i: int| 0 <= i < k implies (#[trigger] vs[i]).bs.len() == z && part(over(acc, o, s), (i * z) as nat, z) == vs[i].bs && i * z + z <= n by {
            assert(i * z >= 0) by (nonlinear_arith) requires i >= 0;
            if i < k - 1 { assert(i * z + z <= (k - 1) * z) by (nonlinear_arith) requires i < k - 1; }
            lemma_over(acc, o, s, (i * z) as nat, z);
            lemma_part_all(s);
        }
    }
}

} // verus!

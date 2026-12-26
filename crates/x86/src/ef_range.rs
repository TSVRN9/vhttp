//! **What a read says of the number read** (docs/x86/calls.md §2.4a). A typed copy of a value outside its type's range is undefined (`sem_eff_ty::norm`: a pattern type, a `bool`, an enum that is all
//! tag), and LLVM is told so with the load: a `Vec`'s capacity is at most `isize::MAX`, so that twice of it does not overflow and the branch to the panic is not there; an alignment is not 0. So
//! a read gives the facts `t < hi + 1` and `t >= lo`, and, of an enum whose variants are numbered by powers of two, that `t` is one (`ef_pow`). A `NonNull` and what is made of it alone, a `Box` for one,
//! is a pointer that is not 0, which is all that is said of it, since the machine's address is another than MIR's.
use crate::ef_callee::SV;
#[cfg(verus_keep_ghost)]
use crate::ef_callee::sv_ok;
use crate::ef_end::*;
use crate::ef_pow::{lone, one_bit};
#[cfg(verus_keep_ghost)]
use crate::ef_pow::{lemma_one_bit, lemma_pow_bit};
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_state::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use crate::tv_term::*;
use ctmir::mir::{AdtVariant, Body, MachineSize, Operand, Place, RigidTy, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::mir::{LayoutShape, MirCrate, TagEncoding};
#[cfg(verus_keep_ghost)]
use ctmir::sem::{adt_row, tag_variant, layout, rigid, tfuel};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::{x_fld_tys, x_layout, x_off_at, x_prim, x_rigid, x_row, x_scalar_range, x_szal, x_tag_at, x_tag_range, x_var_offs, Cx as Dump};
#[cfg(verus_keep_ghost)]
use crate::ef_way::under;
#[cfg(verus_keep_ghost)]
use heap::model::is_pow2;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// Numbers from `lo` to `hi`; `pow`: and powers of two; `ptr`: the bytes are of one pointer.
#[derive(Clone, Copy)]
pub struct Rg { pub lo: u64, pub hi: u64, pub pow: bool, pub ptr: bool }

pub open spec fn rg_has(g: Rg, x: nat) -> bool { g.lo <= x <= g.hi && (g.pow ==> is_pow2(x as u64)) }

/// Every value of the type `t` is a number of `g`.
#[verifier::opaque]
pub open spec fn among(m: MirCrate, t: Ty, g: Rg) -> bool { forall|bs: Seq<AB>, f: nat| (#[trigger] norm(m, t, bs, f)) matches Ok(y) ==> fits(g, y) }

/// The bytes are a number of `g`.
pub open spec fn fits(g: Rg, y: Seq<AB>) -> bool { (dec(y) matches Some(x) && rg_has(g, x)) && (g.ptr ==> one_prov(y)) }

proof fn lemma_bool(m: MirCrate, t: Ty)
    requires rigid(m, t) == Some(RigidTy::Bool), prim(m, t) is Some,
    ensures among(m, t, Rg { lo: 0, hi: 1, pow: false, ptr: false }),
{
    reveal(among);
    assert forall|bs: Seq<AB>, f: nat| (#[trigger] norm(m, t, bs, f)) is Ok implies (dec(norm(m, t, bs, f)->Ok_0) matches Some(x) && x <= 1) by { lemma_num(m, t, bs, f); }
}

/// An integer as a copy leaves it is the number it was.
proof fn lemma_num(m: MirCrate, t: Ty, bs: Seq<AB>, f: nat)
    requires prim(m, t) is Some, norm(m, t, bs, f) is Ok,
    ensures dec(bs) is Some, prim_ok(m, t, dec(bs)->Some_0), dec(norm(m, t, bs, f)->Ok_0) == dec(bs),
{
    let v = dec(bs)->Some_0;
    ctmir::sem_eff_agree_b::lemma_dec(bs);
    ctmir::sem_eff_agree_b::lemma_enc(v, bs.len(), None);
}

proof fn lemma_pat(m: MirCrate, t: Ty, b: Ty, lo: u128, hi: u128, pow: bool)
    requires prim(m, t) is None, rigid(m, t) matches Some(RigidTy::Pat(x, _)) && x == b, prim(m, b) is Some, scalar_range(layout(m, t)->Some_0) == Ok::<Option<(u128, u128)>, Er>(Some((lo, hi))), lo <= hi <= u64::MAX, !pow,
    ensures among(m, t, Rg { lo: lo as u64, hi: hi as u64, pow, ptr: false }),
{
    reveal(among);
    assert forall|bs: Seq<AB>, f: nat| (#[trigger] norm(m, t, bs, f)) is Ok implies (dec(norm(m, t, bs, f)->Ok_0) matches Some(x) && rg_has(Rg { lo: lo as u64, hi: hi as u64, pow, ptr: false }, x)) by {
        lemma_num(m, b, bs, (f - 1) as nat);
        let n = szal(m, t)->Some_0.0;
        assert(!(rigid(m, b)->Some_0 is RawPtr));
        assert(part(bs, 0, n) =~= bs);
    }
}

/// The range of a `NonNull`.
pub open spec fn some_ptr() -> Rg { Rg { lo: 1, hi: u64::MAX, pow: false, ptr: true } }

/// A thin pointer that is not 0.
proof fn lemma_pat_ptr(m: MirCrate, t: Ty, b: Ty, lo: u128, hi: u128)
    requires
        prim(m, t) is None, rigid(m, t) matches Some(RigidTy::Pat(x, _)) && x == b, prim(m, b) is None, rigid(m, b) matches Some(RigidTy::RawPtr(_, _)), szal(m, t) matches Some((n, _)) && n == 8, szal(m, b) matches Some((n, _)) && n == 8,
        scalar_range(layout(m, t)->Some_0) == Ok::<Option<(u128, u128)>, Er>(Some((lo, hi))), 0 < lo <= hi,
    ensures among(m, t, some_ptr()),
{
    reveal(among);
    assert forall|bs: Seq<AB>, f: nat| (#[trigger] norm(m, t, bs, f)) is Ok implies fits(some_ptr(), norm(m, t, bs, f)->Ok_0) by {
        let y = norm(m, b, bs, (f - 1) as nat)->Ok_0;
        assert(y == norm(m, t, bs, f)->Ok_0);
        assert(norm(m, b, bs, (f - 1) as nat) == norm_ptr(m, b, bs));
        let a = dec_pv(part(bs, 0, 8))->Some_0;
        ctmir::sem_eff_agree_b::lemma_dec(part(bs, 0, 8));
        reveal_with_fuel(ctmir::sem_eff_agree_b::cap, 9);
        assert(bs.len() == 8);
        assert(y == enc_pv(a));
        assert(part(bs, 0, 8) =~= bs);
        ctmir::sem_eff_agree_b::lemma_enc(a.addr, 8, a.prov);
        assert(dec(y) == Some(a.addr));
        assert(dec(part(bs, 0, 8)) == Some(a.addr));
    }
}

/// A field of no bytes, or, if it is field `i`, all `n` bytes of the value.
pub open spec fn fld_alone(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, n: nat, i: int, k: int) -> bool {
    szal(m, ts[k]) matches Some((z, _)) && (if k == i { z == n && off_at(os, k as nat) == Some(0nat) } else { z == 0 })
}

/// The first `k` fields are so.
pub open spec fn flds_alone(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, n: nat, i: int, k: int) -> bool { forall|j: int| 0 <= j < k ==> #[trigger] fld_alone(m, ts, os, n, i, j) }

spec fn ix(at: Option<usize>, n: nat) -> int { match at { Some(i) => i as int, None => n as int } }

proof fn lemma_flds(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, bs: Seq<AB>, f: nat, i: int, n: nat, g: Rg)
    requires
        0 <= i < ts.len(), n <= ts.len(), forall|k: int| 0 <= k < ts.len() ==> #[trigger] fld_alone(m, ts, os, bs.len(), i, k), norm_flds(m, ts, os, bs, f, n) is Ok, among(m, ts[i], g),
    ensures norm_flds(m, ts, os, bs, f, n) matches Ok(y) && y.len() == bs.len() && (n > i ==> fits(g, y)),
    decreases n,
{
    if n > 0 {
        let k = (n - 1) as nat;
        lemma_flds(m, ts, os, bs, f, i, k, g);
        let acc = norm_flds(m, ts, os, bs, f, k)->Ok_0;
        assert(fld_alone(m, ts, os, bs.len(), i, k as int));
        let (o, z) = (off_at(os, k)->Some_0, szal(m, ts[k as int])->Some_0.0);
        let x = norm(m, ts[k as int], part(bs, o, z), f)->Ok_0;
        ctmir::sem_eff_agree_n::lemma_norm_len(m, ts[k as int], part(bs, o, z), f);
        if z == 0 && k != i { assert(over(acc, o, x) =~= acc); } else { reveal(among); assert(over(acc, o, x) =~= x); }
    }
}

proof fn lemma_adt(m: MirCrate, t: Ty, l: LayoutShape, ts: Seq<Ty>, os: Seq<MachineSize>, n: nat, i: int, g: Rg)
    requires
        rigid(m, t) matches Some(RigidTy::Adt(_, _)), prim(m, t) is None, adt_row(m, t) matches Some(a) && a.variants@.len() == 1 && !(a.kind is Union), layout(m, t) == Some(l), l.variants is Single,
        fld_tys(m, t, 0) == Some(ts), var_offs(l, 0) == Some(os), szal(m, t) matches Some((z, _)) && z == n, 0 <= i < ts.len(),
        forall|k: int| 0 <= k < ts.len() ==> #[trigger] fld_alone(m, ts, os, n, i, k), among(m, ts[i], g),
    ensures among(m, t, g),
{
    assert forall|bs: Seq<AB>, f: nat| (#[trigger] norm(m, t, bs, f)) is Ok implies fits(g, norm(m, t, bs, f)->Ok_0) by {
        assert(active(m, t, bs) is Ok);
        assert(active(m, t, bs)->Ok_0 == 0);
        lemma_flds(m, ts, os, bs, (f - 1) as nat, i, ts.len(), g);
    }
    reveal(among);
}

spec fn is_pow(d: Option<u128>) -> bool { d matches Some(d) && d <= u64::MAX && is_pow2(d as u64) }

/// The variants are numbered by powers of two.
spec fn pows(vs: Seq<AdtVariant>) -> bool { forall|i: int| 0 <= i < vs.len() ==> is_pow((#[trigger] vs[i]).discr) }

fn pows_x(vs: &Vec<AdtVariant>) -> (r: bool)
    ensures r ==> pows(vs@),
{
    let mut k: usize = 0;
    while k < vs.len()
        invariant k <= vs@.len(), forall|i: int| 0 <= i < k ==> is_pow((#[trigger] vs@[i]).discr),
        decreases vs@.len() - k,
    {
        match vs[k].discr {
            Some(d) => { if d > u64::MAX as u128 || !one_bit(d as u64) { return false; } proof { lemma_one_bit(d as u64); } },
            None => return false,
        }
        k += 1;
    }
    true
}

/// A tag that names a variant numbered so is a power of two.
proof fn lemma_pow_tag(row: ctmir::mir::Adt, x: nat)
    requires pows(row.variants@), x <= u64::MAX, tag_variant(row, TagEncoding::Direct, x, 64) is Some,
    ensures is_pow2(x as u64),
{
    broadcast use ctmir::look::lemma_find_spec;
    let k = tag_variant(row, TagEncoding::Direct, x, 64)->Some_0;
    let d = row.variants@[k as int].discr;
    assert(is_pow(d));
    vstd::arithmetic::power2::lemma2_to64();
    vstd::arithmetic::power2::lemma2_to64_rest();
    vstd::arithmetic::div_mod::lemma_small_mod(d->Some_0 as nat, pow2(64));
    assert(d->Some_0 == x);
}

/// The bytes of an enum that is all tag are the tag, which is in its range.
proof fn lemma_tag(m: MirCrate, t: Ty, l: LayoutShape, n: nat, lo: u128, hi: u128, pow: bool)
    requires
        rigid(m, t) matches Some(RigidTy::Adt(_, _)), prim(m, t) is None, adt_row(m, t) matches Some(a) && !(a.kind is Union), layout(m, t) == Some(l), l.variants is Multiple,
        tag_at(l) matches Some((o, k, _)) && o == 0 && k == n, szal(m, t) matches Some((z, _)) && z == n, tag_range(l) == (lo, hi), lo <= hi <= u64::MAX, pow ==> n == 8 && tag_at(l)->Some_0.2 is Direct && pows(adt_row(m, t)->Some_0.variants@),
    ensures among(m, t, Rg { lo: lo as u64, hi: hi as u64, pow, ptr: false }),
{
    assert forall|bs: Seq<AB>, f: nat| (#[trigger] norm(m, t, bs, f)) is Ok implies fits(Rg { lo: lo as u64, hi: hi as u64, pow, ptr: false }, norm(m, t, bs, f)->Ok_0) by {
        let y = norm(m, t, bs, f)->Ok_0;
        ctmir::sem_eff_agree_n::lemma_norm_len(m, t, bs, f);
        assert(active(m, t, y) is Ok);
        assert(part(y, 0, n) =~= y);
        assert(tag_at(l) == Some((0nat, n, tag_at(l)->Some_0.2)));
        assert(in_wrap(tag_range(l), dec(y)->Some_0));
        if pow { lemma_pow_tag(adt_row(m, t)->Some_0, dec(y)->Some_0); }
    }
    reveal(among);
}

/// An enum with a tag.
fn tag_x(c: &Dump, t: Ty) -> (r: Option<Rg>)
    requires cx_ok(*c), rigid(*c.m, t) matches Some(RigidTy::Adt(_, _)), prim(*c.m, t) is None,
    ensures r matches Some(g) ==> among(*c.m, t, g),
{
    let (a, l) = (x_row(c, t)?, x_layout(c, t)?);
    if matches!(a.kind, ctmir::mir::AdtKind::Union) || !matches!(l.variants, ctmir::mir::VariantsShape::Multiple { .. }) { return None; }
    let (n, _) = x_szal(c, t)?;
    let (o, k, e) = x_tag_at(l)?;
    let (lo, hi) = x_tag_range(l);
    if o != 0 || k != n || lo > hi || hi > u64::MAX as u128 { return None; }
    let pow = n == 8 && matches!(e, ctmir::mir::TagEncoding::Direct) && pows_x(&a.variants);
    proof { lemma_tag(*c.m, t, *l, n as nat, lo, hi, pow); }
    Some(Rg { lo: lo as u64, hi: hi as u64, pow, ptr: false })
}

fn adt_x(c: &Dump, t: Ty, f: usize) -> (r: Option<Rg>)
    requires cx_ok(*c), rigid(*c.m, t) matches Some(RigidTy::Adt(_, _)), prim(*c.m, t) is None,
    ensures r matches Some(g) ==> among(*c.m, t, g),
    decreases f, 0nat,
{
    if f == 0 { return None; }
    let (a, l) = (x_row(c, t)?, x_layout(c, t)?);
    if a.variants.len() != 1 || matches!(a.kind, ctmir::mir::AdtKind::Union) || !matches!(l.variants, ctmir::mir::VariantsShape::Single { .. }) { return None; }
    let (n, _) = x_szal(c, t)?;
    let (ts, os) = (x_fld_tys(c, t, 0)?, x_var_offs(l, 0)?);
    if n == 0 { return None; }
    let mut at: Option<usize> = None;
    let mut k: usize = 0;
    while k < ts.len()
        invariant
            k <= ts@.len(), cx_ok(*c), n > 0, at matches Some(i) ==> i < k,
            flds_alone(*c.m, ts@, os@, n as nat, ix(at, ts@.len()), k as int),
        decreases ts@.len() - k,
    {
        let ghost (a0, k0) = (at, k);
        let (z, _) = x_szal(c, ts[k])?;
        if z != 0 {
            if z != n || at.is_some() || !matches!(x_off_at(os, k), Some(0)) { return None; }
            at = Some(k);
        }
        k += 1;
        proof {
            let (i0, i1) = (ix(a0, ts@.len()), ix(at, ts@.len()));
            assert forall|j: int| 0 <= j < k implies #[trigger] fld_alone(*c.m, ts@, os@, n as nat, i1, j) by { if j < k0 { assert(fld_alone(*c.m, ts@, os@, n as nat, i0, j)); } }
        }
    }
    let i = at?;
    let g = among_x(c, ts[i], f - 1)?;
    proof { lemma_adt(*c.m, t, *l, ts@, os@, n as nat, i as int, g); }
    Some(g)
}

/// What numbers the values of type `t` are, looking at most `f` wrappers deep, where the type says it.
pub fn among_x(c: &Dump, t: Ty, f: usize) -> (r: Option<Rg>)
    requires cx_ok(*c),
    ensures r matches Some(g) ==> among(*c.m, t, g),
    decreases f, 1nat,
{
    if x_prim(c, t).is_some() {
        if !matches!(x_rigid(c, t), Some(RigidTy::Bool)) { return None; }
        proof { lemma_bool(*c.m, t); }
        return Some(Rg { lo: 0, hi: 1, pow: false, ptr: false });
    }
    match x_rigid(c, t) {
        Some(RigidTy::Pat(b, _)) => {
            let l = x_layout(c, t)?;
            if x_prim(c, *b).is_none() {
                if !matches!(x_rigid(c, *b), Some(RigidTy::RawPtr(_, _))) || !matches!(x_szal(c, t), Some((8, _))) || !matches!(x_szal(c, *b), Some((8, _))) { return None; }
                return match x_scalar_range(l) {
                    Ok(Some((lo, hi))) => {
                        if lo == 0 || lo > hi { return None; }
                        proof { lemma_pat_ptr(*c.m, t, *b, lo, hi); }
                        Some(Rg { lo: 1, hi: u64::MAX, pow: false, ptr: true })
                    },
                    _ => None,
                };
            }
            match x_scalar_range(l) {
                Ok(Some((lo, hi))) => {
                    if lo > hi || hi > u64::MAX as u128 { return None; }
                    proof { lemma_pat(*c.m, t, *b, lo, hi, false); }
                    Some(Rg { lo: lo as u64, hi: hi as u64, pow: false, ptr: false })
                },
                _ => None,
            }
        },
        Some(RigidTy::Adt(_, _)) => match tag_x(c, t) { Some(r) => Some(r), None => adt_x(c, t, f) },
        _ => None,
    }
}

// ---- the read ----

/// What a read gives is a value of the type of the place.
proof fn lemma_got_among(m: MirCrate, e: EEnv, mem: Mem, pl: Pl, g: Rg)
    requires among(m, pl.ty, g),
    ensures get(m, e, mem, pl) matches Ok(r) ==> r.ty == pl.ty && fits(g, r.bs),
{
    hide(gd_ok);
    hide(as_nums);
    hide(stripped);
    reveal(among);
    if let Ok(r) = get(m, e, mem, pl) {
        let (n, al) = szal(m, pl.ty)->Some_0;
        let bs = ctmir::sem_eff::load(e.strict, mem, pl.p, n, al)->Ok_0;
        assert(norm(m, pl.ty, bs, tfuel(m)) is Ok);
        if let Some(f) = e.num {
            let u = as_nums(bs, tnorm(m, pl.ty, bs)->Ok_0, f(mem, pl.p));
            if stripped(bs, tnorm(m, pl.ty, bs)->Ok_0) { assert(norm(m, pl.ty, u, tfuel(m)) is Ok); }
        }
    }
}

proof fn lemma_oper_among(m: MirCrate, e: EEnv, bd: Body, mem: Mem, fr: EFr, x: Operand, y: Place, ty: Ty, g: Rg)
    requires x == Operand::Copy(y) || x == Operand::Move(y), among(m, ty, g),
    ensures oper(m, e, bd, mem, fr, x) matches Ok(r) ==> (r.ty == ty ==> fits(g, r.bs)),
{
    hide(get);
    hide(place);
    if let Ok(pl) = place(m, e, bd, mem, fr, y) { if pl.ty == ty { lemma_got_among(m, e, mem, pl, g); } else { lemma_got_ty(m, e, mem, pl); } }
}

pub proof fn lemma_got_ty(m: MirCrate, e: EEnv, mem: Mem, pl: Pl)
    ensures get(m, e, mem, pl) matches Ok(r) ==> r.ty == pl.ty,
{
}

/// The facts `f1`, and those of `g`, which say that `t` is in the range.
proof fn lemma_among_goes(w: Side, bd: Body, x: Operand, y: Place, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, a1: Arena, a2: Arena, a3: Arena, f1: Seq<Fact>, sv: SV, n: nat, rg: Rg, t: usize, g: Seq<Fact>)
    requires
        x == Operand::Copy(y) || x == Operand::Move(y), ext(a1, a2), ext(a2, a3), st_in(a1.ns@, st), facts_in(a1.ns@, f1), cks_in(a1.ns@, sv.cs@), among(w.m, sv.ty, rg), t < a2.ns@.len(),
        forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a1.ns@, q, sv.cs@, bs) && bs.len() == n ==> (dec(bs) matches Some(x) ==> x == val(a2.ns@, q, t)), sv.cs@.len() == 1 && sv.cs@[0].n == n,
        forall|q: Rho| rg_has(rg, #[trigger] val(a2.ns@, q, t) as nat) ==> facts_ok(a3.ns@, q, g), oper_goes(w, bd, x, n0, f0, st, a1.ns@, f1, sv),
    ensures oper_goes(w, bd, x, n0, f0, st, a3.ns@, f1 + g, sv),
{
    hide(mir_ok);
    hide(oper);
    let f2 = f1 + g;
    lemma_ext_trans(a1, a2, a3);
    lemma_facts_ext(a1, a3, f1);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|ch1: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, x, a3.ns@, f2, st, sv, b, v, p, ch1, o) by {
        reveal(oper_goes);
        let (ch1, o) = choose|ch1: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, x, a1.ns@, f1, st, sv, b, v, p, ch1, o);
        if let Ok(r) = o {
            crate::ef_take::lemma_under_env(w, ch1);
            let e = choose|e: EEnv| #[trigger] under(w, e, ch1);
            assert(oper(w.m, e, bd, p.c.mem, p.c.stk.last(), x) == o);
            lemma_oper_among(w.m, e, bd, p.c.mem, p.c.stk.last(), x, y, sv.ty, rg);
            assert(cks_ok(v, a1.ns@, b.q, sv.cs@, r.bs));
            assert(r.bs.len() == n) by { assert(cks_ok(v, a1.ns@, b.q, sv.cs@.drop_first(), r.bs.skip(n as int))); }
            assert(rg_has(rg, val(a2.ns@, b.q, t) as nat));
            assert(facts_ok(a3.ns@, b.q, f1));
            assert(facts_ok(a3.ns@, b.q, f2)) by { assert forall|i: int| 0 <= i < f2.len() implies val(a3.ns@, b.q, (#[trigger] f2[i]).t) == f2[i].v by { if i < f1.len() { assert(f2[i] == f1[i]); } else { assert(f2[i] == g[i - f1.len()]); } } }
            lemma_mir_ext(a1, a3, st, b, v, Pt { ch: ch1, ..p });
            lemma_cks_ext(a1, a3, v, b.q, sv.cs@, r.bs);
        }
        assert(oper_at(w, bd, x, a3.ns@, f2, st, sv, b, v, p, ch1, o));
    }
    reveal(oper_goes);
}

/// How many wrappers `among_x` looks through.
const DEEP: usize = 8;

/// The fact is there.
fn said(fs: &Vec<Fact>, t: usize, v: u64) -> (r: bool) {
    let mut i: usize = 0;
    while i < fs.len()
        decreases fs.len() - i,
    {
        if fs[i].t == t && fs[i].v == v { return true; }
        i += 1;
    }
    false
}

/// The facts `f1`, and that the pointer read is not 0.
proof fn lemma_null_goes(w: Side, bd: Body, x: Operand, y: Place, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, a1: Arena, a3: Arena, f1: Seq<Fact>, sv: SV, t: usize, z: usize)
    requires
        x == Operand::Copy(y) || x == Operand::Move(y), ext(a1, a3), st_in(a1.ns@, st), facts_in(a1.ns@, f1), cks_in(a1.ns@, sv.cs@), among(w.m, sv.ty, some_ptr()), sv.cs@ == seq![Ck { n: 8, k: CK::Word(t) }],
        forall|q: Rho| #[trigger] val(a3.ns@, q, z) == b2u(val(a1.ns@, q, t) == 0), oper_goes(w, bd, x, n0, f0, st, a1.ns@, f1, sv),
    ensures oper_goes(w, bd, x, n0, f0, st, a3.ns@, f1.push(Fact { t: z, v: 0 }), sv),
{
    hide(mir_ok);
    hide(oper);
    let f2 = f1.push(Fact { t: z, v: 0 });
    lemma_facts_ext(a1, a3, f1);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|ch1: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, x, a3.ns@, f2, st, sv, b, v, p, ch1, o) by {
        reveal(oper_goes);
        let (ch1, o) = choose|ch1: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, x, a1.ns@, f1, st, sv, b, v, p, ch1, o);
        if let Ok(r) = o {
            crate::ef_take::lemma_under_env(w, ch1);
            let e = choose|e: EEnv| #[trigger] under(w, e, ch1);
            assert(oper(w.m, e, bd, p.c.mem, p.c.stk.last(), x) == o);
            lemma_oper_among(w.m, e, bd, p.c.mem, p.c.stk.last(), x, y, sv.ty, some_ptr());
            let p1 = Pt { ch: ch1, ..p };
            assert(cks_ok(v, a1.ns@, b.q, sv.cs@, r.bs));
            crate::ef_tag::lemma_whole(a1.ns@, st, b, v, p1);
            lemma_not_null(v, a1.ns@, b.q, t, sv.cs@, r.bs);
            assert(val(a3.ns@, b.q, z) == 0);
            crate::ef_apart::lemma_push(a3.ns@, b.q, f1, Fact { t: z, v: 0 });
            lemma_mir_ext(a1, a3, st, b, v, p1);
            lemma_cks_ext(a1, a3, v, b.q, sv.cs@, r.bs);
        }
        assert(oper_at(w, bd, x, a3.ns@, f2, st, sv, b, v, p, ch1, o));
    }
    reveal(oper_goes);
}

proof fn lemma_not_null(v: Vw, ns: Seq<Node>, q: Rho, t: usize, cs: Seq<Ck>, bs: Seq<AB>)
    requires cks_ok(v, ns, q, cs, bs), cs == seq![Ck { n: 8, k: CK::Word(t) }], fits(some_ptr(), bs), crate::ef_place::seats(v.kn, v.mem, v.l), crate::ef_place::owned(v),
    ensures val(ns, q, t) != 0,
{
    assert(cks_ok(v, ns, q, cs.drop_first(), bs.skip(8)));
    assert(bs.take(8) =~= bs);
    assert(ck_ok(v, ns, q, cs[0], bs));
    lemma_word_ptr(v, bs, val(ns, q, t));
    reveal(crate::ef_place::seats);
}

/// What the read of `y` says of the pointer read.
fn null_x(a: &mut Arena, c: &Dump, fs: Vec<Fact>, sv: &SV, t: usize, Ghost(st): Ghost<SSt>, Ghost(bd): Ghost<Body>, Ghost(x): Ghost<Operand>, Ghost(y): Ghost<Place>, Ghost(n0): Ghost<Seq<Node>>, Ghost(f0): Ghost<Seq<Fact>>) -> (r: Vec<Fact>)
    requires old(a).wf(), cx_ok(*c), facts_in(old(a).ns@, fs@), cks_in(old(a).ns@, sv.cs@), st_in(old(a).ns@, st), x == Operand::Copy(y) || x == Operand::Move(y), sv.cs@.len() == 1, sv.cs@[0].k == CK::Word(t),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@),
        forall|w: Side| w.m == *c.m && oper_goes(w, bd, x, n0, f0, st, old(a).ns@, fs@, *sv) ==> #[trigger] oper_goes(w, bd, x, n0, f0, st, final(a).ns@, r@, *sv),
{
    let ghost a1 = *a;
    proof { lemma_ext_refl(a1); assert(ck_in(a1.ns@, sv.cs@[0])); }
    if sv.cs[0].n != 8 { return fs; }
    match among_x(c, sv.ty, DEEP) { Some(g) => if !g.ptr || g.lo != 1 || g.hi != u64::MAX || g.pow { return fs; }, None => return fs }
    let z = bin_c(a, Op::Eq, t, 0, 8);
    proof {
        lemma_facts_ext(a1, *a, fs@);
        assert forall|w: Side| w.m == *c.m && oper_goes(w, bd, x, n0, f0, st, a1.ns@, fs@, *sv) implies #[trigger] oper_goes(w, bd, x, n0, f0, st, a.ns@, fs@, *sv) by { lemma_oper_ext(w, bd, x, n0, f0, st, a1, *a, fs@, *sv); }
    }
    if as_const(a, z).is_some() || said(&fs, z, 0) { return fs; }
    let mut r = fs;
    r.push(Fact { t: z, v: 0 });
    proof {
        assert(sv.cs@ =~= seq![Ck { n: 8, k: CK::Word(t) }]);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, z) == b2u(val(a1.ns@, q, t) == 0) by {}
        assert forall|w: Side| w.m == *c.m && oper_goes(w, bd, x, n0, f0, st, a1.ns@, fs@, *sv) implies #[trigger] oper_goes(w, bd, x, n0, f0, st, a.ns@, r@, *sv) by { lemma_null_goes(w, bd, x, y, n0, f0, st, a1, *a, fs@, *sv, t, z); }
    }
    r
}

/// What the read of `y` says of the number read.
pub fn range_x(a: &mut Arena, c: &Dump, fs: Vec<Fact>, sv: &SV, Ghost(st): Ghost<SSt>, Ghost(bd): Ghost<Body>, Ghost(x): Ghost<Operand>, Ghost(y): Ghost<Place>, Ghost(n0): Ghost<Seq<Node>>, Ghost(f0): Ghost<Seq<Fact>>) -> (r: Vec<Fact>)
    requires old(a).wf(), cx_ok(*c), facts_in(old(a).ns@, fs@), cks_in(old(a).ns@, sv.cs@), st_in(old(a).ns@, st), x == Operand::Copy(y) || x == Operand::Move(y),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@),
        forall|w: Side| w.m == *c.m && oper_goes(w, bd, x, n0, f0, st, old(a).ns@, fs@, *sv) ==> #[trigger] oper_goes(w, bd, x, n0, f0, st, final(a).ns@, r@, *sv),
{
    let ghost a1 = *a;
    proof { lemma_ext_refl(a1); }
    if sv.cs.len() != 1 { return fs; }
    if let CK::Word(t) = sv.cs[0].k { return null_x(a, c, fs, sv, t, Ghost(st), Ghost(bd), Ghost(x), Ghost(y), Ghost(n0), Ghost(f0)); }
    let t0 = match sv.cs[0].k { CK::Int(t) => t, _ => return fs };
    assert(ck_in(a1.ns@, sv.cs@[0]));
    // of a constant there is nothing to say
    if let Node::Const(_) = a.ns[t0] { return fs; }
    let rg = match among_x(c, sv.ty, DEEP) { Some(r) => r, None => return fs };
    let Rg { lo, hi, pow, ptr: _ } = rg;
    if hi == u64::MAX && lo == 0 { return fs; }
    let n = sv.cs[0].n;
    let t = match number(a, &sv.cs, n) {
        Some(t) => t,
        None => { proof { assert forall|w: Side| w.m == *c.m && oper_goes(w, bd, x, n0, f0, st, a1.ns@, fs@, *sv) implies #[trigger] oper_goes(w, bd, x, n0, f0, st, a.ns@, fs@, *sv) by { lemma_oper_ext(w, bd, x, n0, f0, st, a1, *a, fs@, *sv); } lemma_facts_ext(a1, *a, fs@); } return fs },
    };
    let ghost a2 = *a;
    let mut r = fs;
    if hi < u64::MAX {
        let z = bin_c(a, Op::Lt, t, hi + 1, 8);
        r.push(Fact { t: z, v: 1 });
    }
    let ghost (a3, g3) = (*a, r@);
    proof { if hi == u64::MAX { lemma_ext_refl(a2); } }
    if lo > 0 {
        let z = if lo == 1 { bin_c(a, Op::Eq, t, 0, 8) } else { bin_c(a, Op::Lt, t, lo, 8) };
        r.push(Fact { t: z, v: 0 });
    } else { proof { lemma_ext_refl(a3); } }
    let ghost (a4, g4) = (*a, r@);
    if pow {
        let z = lone(a, t);
        r.push(Fact { t: z, v: 0 });
    } else { proof { lemma_ext_refl(a4); } }
    proof {
        lemma_ext_trans(a2, a3, a4);
        lemma_ext_trans(a2, a4, *a);
        lemma_ext_trans(a1, a2, *a);
        lemma_facts_ext(a1, *a, fs@);
        let g = r@.skip(fs@.len() as int);
        assert(r@ =~= fs@ + g);
        assert forall|q: Rho| rg_has(rg, #[trigger] val(a2.ns@, q, t) as nat) implies facts_ok(a.ns@, q, g) by {
            lemma_ext_val(a2, a3, q, t);
            lemma_ext_val(a2, a4, q, t);
            if hi < u64::MAX { assert(g[0] == g3.last()); lemma_ext_val(a3, *a, q, g[0].t); }
            if lo > 0 { assert(g[g4.len() - 1 - fs@.len()] == g4.last()); lemma_ext_val(a4, *a, q, g4.last().t); }
            if pow { lemma_pow_bit(val(a2.ns@, q, t)); assert(g.last() == r@.last()); }
        }
        assert forall|w: Side| w.m == *c.m && oper_goes(w, bd, x, n0, f0, st, a1.ns@, fs@, *sv) implies #[trigger] oper_goes(w, bd, x, n0, f0, st, a.ns@, r@, *sv) by {
            lemma_among_goes(w, bd, x, y, n0, f0, st, a1, a2, *a, fs@, *sv, n as nat, rg, t, g);
        }
    }
    r
}

/// The claim over more terms.
pub proof fn lemma_oper_ext(w: Side, bd: Body, x: Operand, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, a1: Arena, a2: Arena, f1: Seq<Fact>, sv: SV)
    requires ext(a1, a2), st_in(a1.ns@, st), facts_in(a1.ns@, f1), cks_in(a1.ns@, sv.cs@), oper_goes(w, bd, x, n0, f0, st, a1.ns@, f1, sv),
    ensures oper_goes(w, bd, x, n0, f0, st, a2.ns@, f1, sv),
{
    hide(mir_ok);
    hide(oper);
    lemma_facts_ext(a1, a2, f1);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|ch1: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, x, a2.ns@, f1, st, sv, b, v, p, ch1, o) by {
        reveal(oper_goes);
        let (ch1, o) = choose|ch1: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, x, a1.ns@, f1, st, sv, b, v, p, ch1, o);
        if let Ok(r) = o { lemma_mir_ext(a1, a2, st, b, v, Pt { ch: ch1, ..p }); lemma_cks_ext(a1, a2, v, b.q, sv.cs@, r.bs); }
        assert(oper_at(w, bd, x, a2.ns@, f1, st, sv, b, v, p, ch1, o));
    }
    reveal(oper_goes);
}

} // verus!

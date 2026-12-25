//! **What a read says of the number read** (docs/x86/calls.md §2.4a). A typed copy of a value outside its type's range is undefined (`sem_eff_ty::norm`: a pattern type, a `bool`), and LLVM
//! is told so with the load: a `Vec`'s capacity is at most `isize::MAX`, so that twice of it does not overflow and the branch to the panic is not there. So a read gives the fact `t < hi + 1`.
use crate::ef_callee::SV;
#[cfg(verus_keep_ghost)]
use crate::ef_callee::sv_ok;
use crate::ef_end::*;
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
use ctmir::mir::{Body, MachineSize, Operand, Place, RigidTy, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::mir::{LayoutShape, MirCrate};
#[cfg(verus_keep_ghost)]
use ctmir::sem::{adt_row, layout, rigid, tfuel};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::{x_fld_tys, x_layout, x_off_at, x_prim, x_rigid, x_row, x_scalar_range, x_szal, x_tag_at, x_var_offs, Cx as Dump};
#[cfg(verus_keep_ghost)]
use crate::ef_way::under;
use vstd::prelude::*;

verus! {

/// Every value of the type `t` is a number, and at most `hi`.
#[verifier::opaque]
pub open spec fn upto(m: MirCrate, t: Ty, hi: nat) -> bool { forall|bs: Seq<AB>, f: nat| (#[trigger] norm(m, t, bs, f)) matches Ok(y) ==> (dec(y) matches Some(x) && x <= hi) }

proof fn lemma_bool(m: MirCrate, t: Ty)
    requires rigid(m, t) == Some(RigidTy::Bool), prim(m, t) is Some,
    ensures upto(m, t, 1),
{
    reveal(upto);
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

proof fn lemma_pat(m: MirCrate, t: Ty, b: Ty, lo: u128, hi: u128)
    requires prim(m, t) is None, rigid(m, t) matches Some(RigidTy::Pat(x, _)) && x == b, prim(m, b) is Some, scalar_range(layout(m, t)->Some_0) == Ok::<Option<(u128, u128)>, Er>(Some((lo, hi))), lo <= hi,
    ensures upto(m, t, hi as nat),
{
    reveal(upto);
    assert forall|bs: Seq<AB>, f: nat| (#[trigger] norm(m, t, bs, f)) is Ok implies (dec(norm(m, t, bs, f)->Ok_0) matches Some(x) && x <= hi) by {
        lemma_num(m, b, bs, (f - 1) as nat);
        let n = szal(m, t)->Some_0.0;
        assert(!(rigid(m, b)->Some_0 is RawPtr));
        assert(part(bs, 0, n) =~= bs);
    }
}

/// A field of no bytes, or, if it is field `i`, all `n` bytes of the value.
pub open spec fn fld_alone(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, n: nat, i: int, k: int) -> bool {
    szal(m, ts[k]) matches Some((z, _)) && (if k == i { z == n && off_at(os, k as nat) == Some(0nat) } else { z == 0 })
}

/// The first `k` fields are so.
pub open spec fn flds_alone(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, n: nat, i: int, k: int) -> bool { forall|j: int| 0 <= j < k ==> #[trigger] fld_alone(m, ts, os, n, i, j) }

spec fn ix(at: Option<usize>, n: nat) -> int { match at { Some(i) => i as int, None => n as int } }

proof fn lemma_flds(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, bs: Seq<AB>, f: nat, i: int, n: nat, hi: nat)
    requires
        0 <= i < ts.len(), n <= ts.len(), forall|k: int| 0 <= k < ts.len() ==> #[trigger] fld_alone(m, ts, os, bs.len(), i, k), norm_flds(m, ts, os, bs, f, n) is Ok, upto(m, ts[i], hi),
    ensures norm_flds(m, ts, os, bs, f, n) matches Ok(y) && y.len() == bs.len() && (n > i ==> (dec(y) matches Some(x) && x <= hi)),
    decreases n,
{
    if n > 0 {
        let k = (n - 1) as nat;
        lemma_flds(m, ts, os, bs, f, i, k, hi);
        let acc = norm_flds(m, ts, os, bs, f, k)->Ok_0;
        assert(fld_alone(m, ts, os, bs.len(), i, k as int));
        let (o, z) = (off_at(os, k)->Some_0, szal(m, ts[k as int])->Some_0.0);
        let x = norm(m, ts[k as int], part(bs, o, z), f)->Ok_0;
        ctmir::sem_eff_agree_n::lemma_norm_len(m, ts[k as int], part(bs, o, z), f);
        if z == 0 && k != i { assert(over(acc, o, x) =~= acc); } else { reveal(upto); assert(over(acc, o, x) =~= x); }
    }
}

proof fn lemma_adt(m: MirCrate, t: Ty, l: LayoutShape, ts: Seq<Ty>, os: Seq<MachineSize>, n: nat, i: int, hi: nat)
    requires
        rigid(m, t) matches Some(RigidTy::Adt(_, _)), prim(m, t) is None, adt_row(m, t) matches Some(a) && a.variants@.len() == 1 && !(a.kind is Union), layout(m, t) == Some(l), l.variants is Single,
        fld_tys(m, t, 0) == Some(ts), var_offs(l, 0) == Some(os), szal(m, t) matches Some((z, _)) && z == n, 0 <= i < ts.len(),
        forall|k: int| 0 <= k < ts.len() ==> #[trigger] fld_alone(m, ts, os, n, i, k), upto(m, ts[i], hi),
    ensures upto(m, t, hi),
{
    assert forall|bs: Seq<AB>, f: nat| (#[trigger] norm(m, t, bs, f)) is Ok implies (dec(norm(m, t, bs, f)->Ok_0) matches Some(x) && x <= hi) by {
        assert(active(m, t, bs) is Ok);
        assert(active(m, t, bs)->Ok_0 == 0);
        lemma_flds(m, ts, os, bs, (f - 1) as nat, i, ts.len(), hi);
    }
    reveal(upto);
}

fn adt_x(c: &Dump, t: Ty, f: usize) -> (r: Option<u64>)
    requires cx_ok(*c), rigid(*c.m, t) matches Some(RigidTy::Adt(_, _)), prim(*c.m, t) is None,
    ensures r matches Some(hi) ==> upto(*c.m, t, hi as nat),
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
    let hi = upto_x(c, ts[i], f - 1)?;
    proof { lemma_adt(*c.m, t, *l, ts@, os@, n as nat, i as int, hi as nat); }
    Some(hi)
}

/// The most that a value of type `t` may be, looking at most `f` wrappers deep, where the type says it.
pub fn upto_x(c: &Dump, t: Ty, f: usize) -> (r: Option<u64>)
    requires cx_ok(*c),
    ensures r matches Some(hi) ==> upto(*c.m, t, hi as nat),
    decreases f, 1nat,
{
    if x_prim(c, t).is_some() {
        if !matches!(x_rigid(c, t), Some(RigidTy::Bool)) { return None; }
        proof { lemma_bool(*c.m, t); }
        return Some(1);
    }
    match x_rigid(c, t) {
        Some(RigidTy::Pat(b, _)) => {
            if x_prim(c, *b).is_none() { return None; }
            let l = x_layout(c, t)?;
            match x_scalar_range(l) {
                Ok(Some((lo, hi))) => {
                    if lo > hi || hi > u64::MAX as u128 { return None; }
                    proof { lemma_pat(*c.m, t, *b, lo, hi); }
                    Some(hi as u64)
                },
                _ => None,
            }
        },
        Some(RigidTy::Adt(_, _)) => adt_x(c, t, f),
        _ => None,
    }
}

// ---- the read ----

/// What a read gives is a value of the type of the place.
proof fn lemma_got_upto(m: MirCrate, e: EEnv, mem: Mem, pl: Pl, hi: nat)
    requires upto(m, pl.ty, hi),
    ensures get(m, e, mem, pl) matches Ok(r) ==> r.ty == pl.ty && (dec(r.bs) matches Some(x) && x <= hi),
{
    hide(gd_ok);
    hide(as_nums);
    hide(stripped);
    reveal(upto);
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

proof fn lemma_oper_upto(m: MirCrate, e: EEnv, bd: Body, mem: Mem, fr: EFr, x: Operand, y: Place, ty: Ty, hi: nat)
    requires x == Operand::Copy(y) || x == Operand::Move(y), upto(m, ty, hi),
    ensures oper(m, e, bd, mem, fr, x) matches Ok(r) ==> (r.ty == ty ==> (dec(r.bs) matches Some(x) && x <= hi)),
{
    hide(get);
    hide(place);
    if let Ok(pl) = place(m, e, bd, mem, fr, y) { if pl.ty == ty { lemma_got_upto(m, e, mem, pl, hi); } else { lemma_got_ty(m, e, mem, pl); } }
}

proof fn lemma_got_ty(m: MirCrate, e: EEnv, mem: Mem, pl: Pl)
    ensures get(m, e, mem, pl) matches Ok(r) ==> r.ty == pl.ty,
{
}

/// The facts `f1`, and that `t` is at most `hi`.
proof fn lemma_upto_goes(w: Side, bd: Body, x: Operand, y: Place, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, a1: Arena, a2: Arena, a3: Arena, f1: Seq<Fact>, sv: SV, n: nat, hi: u64, t: usize, z: usize)
    requires
        x == Operand::Copy(y) || x == Operand::Move(y), ext(a1, a2), ext(a2, a3), st_in(a1.ns@, st), facts_in(a1.ns@, f1), cks_in(a1.ns@, sv.cs@), upto(w.m, sv.ty, hi as nat), t < a2.ns@.len(), hi < u64::MAX,
        forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a1.ns@, q, sv.cs@, bs) && bs.len() == n ==> (dec(bs) matches Some(x) ==> x == val(a2.ns@, q, t)), sv.cs@.len() == 1 && sv.cs@[0].n == n,
        forall|q: Rho| #[trigger] val(a3.ns@, q, z) == op_val(Op::Lt, val(a2.ns@, q, t), (hi + 1) as u64), oper_goes(w, bd, x, n0, f0, st, a1.ns@, f1, sv),
    ensures oper_goes(w, bd, x, n0, f0, st, a3.ns@, f1.push(Fact { t: z, v: 1 }), sv),
{
    hide(mir_ok);
    hide(oper);
    let f2 = f1.push(Fact { t: z, v: 1 });
    lemma_ext_trans(a1, a2, a3);
    lemma_facts_ext(a1, a3, f1);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|ch1: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, x, a3.ns@, f2, st, sv, b, v, p, ch1, o) by {
        reveal(oper_goes);
        let (ch1, o) = choose|ch1: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, x, a1.ns@, f1, st, sv, b, v, p, ch1, o);
        if let Ok(r) = o {
            crate::ef_take::lemma_under_env(w, ch1);
            let e = choose|e: EEnv| #[trigger] under(w, e, ch1);
            assert(oper(w.m, e, bd, p.c.mem, p.c.stk.last(), x) == o);
            lemma_oper_upto(w.m, e, bd, p.c.mem, p.c.stk.last(), x, y, sv.ty, hi as nat);
            assert(cks_ok(v, a1.ns@, b.q, sv.cs@, r.bs));
            assert(r.bs.len() == n) by { assert(cks_ok(v, a1.ns@, b.q, sv.cs@.drop_first(), r.bs.skip(n as int))); }
            assert(val(a3.ns@, b.q, z) == 1);
            assert(facts_ok(a3.ns@, b.q, f1));
            assert(facts_ok(a3.ns@, b.q, f2)) by { assert forall|i: int| 0 <= i < f2.len() implies val(a3.ns@, b.q, (#[trigger] f2[i]).t) == f2[i].v by { if i < f1.len() { assert(f2[i] == f1[i]); } } }
            lemma_mir_ext(a1, a3, st, b, v, Pt { ch: ch1, ..p });
            lemma_cks_ext(a1, a3, v, b.q, sv.cs@, r.bs);
        }
        assert(oper_at(w, bd, x, a3.ns@, f2, st, sv, b, v, p, ch1, o));
    }
    reveal(oper_goes);
}

/// How many wrappers `upto_x` looks through.
const DEEP: usize = 8;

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
    let t0 = match sv.cs[0].k { CK::Int(t) => t, _ => return fs };
    assert(ck_in(a1.ns@, sv.cs@[0]));
    // of a constant there is nothing to say
    if let Node::Const(_) = a.ns[t0] { return fs; }
    let hi = match upto_x(c, sv.ty, DEEP) { Some(hi) => hi, None => return fs };
    if hi == u64::MAX { return fs; }
    let n = sv.cs[0].n;
    let t = match number(a, &sv.cs, n) {
        Some(t) => t,
        None => { proof { assert forall|w: Side| w.m == *c.m && oper_goes(w, bd, x, n0, f0, st, a1.ns@, fs@, *sv) implies #[trigger] oper_goes(w, bd, x, n0, f0, st, a.ns@, fs@, *sv) by { lemma_oper_ext(w, bd, x, n0, f0, st, a1, *a, fs@, *sv); } lemma_facts_ext(a1, *a, fs@); } return fs },
    };
    let ghost a2 = *a;
    let k = konst(a, hi + 1);
    let ghost a3 = *a;
    let z = bin(a, Op::Lt, t, k, 8);
    let mut r = fs;
    r.push(Fact { t: z, v: 1 });
    proof {
        lemma_ext_trans(a2, a3, *a);
        lemma_ext_trans(a1, a2, *a);
        lemma_facts_ext(a1, *a, fs@);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, z) == op_val(Op::Lt, val(a2.ns@, q, t), (hi + 1) as u64) by { lemma_ext_val(a2, a3, q, t); assert(val(a3.ns@, q, k) == (hi + 1) as u64); }
        assert forall|w: Side| w.m == *c.m && oper_goes(w, bd, x, n0, f0, st, a1.ns@, fs@, *sv) implies #[trigger] oper_goes(w, bd, x, n0, f0, st, a.ns@, r@, *sv) by {
            lemma_upto_goes(w, bd, x, y, n0, f0, st, a1, a2, *a, fs@, *sv, n as nat, hi, t, z);
        }
    }
    r
}

/// The claim over more terms.
proof fn lemma_oper_ext(w: Side, bd: Body, x: Operand, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, a1: Arena, a2: Arena, f1: Seq<Fact>, sv: SV)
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

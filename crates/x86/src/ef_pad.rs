//! **Padding has no value** (docs/x86/calls.md §2.4a). MIR's typed copy leaves the bytes of a struct that lie in no field without a value, while a read of a whole word says a number of them. What a
//! function promises of its result (`ef_act::Fun::res`) has no value there, so before a return is checked its value is cut to the parts promised, and those that no field has are said to be unset.
use crate::ef_act::{Rk, Rp};
use crate::ef_callee::SV;
use crate::ef_end::*;
#[cfg(verus_keep_ghost)]
use crate::ef_inner::copied;
use crate::ef_recut::recut;
#[cfg(verus_keep_ghost)]
use crate::ef_recut::cut_as;
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_state::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::under;
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use crate::tv_term::*;
use ctmir::mir::{AdtKind, Body, MachineSize, Operand, Place, RigidTy, Ty, VariantsShape};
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
use ctmir::sem_eff_xt::{x_fld_tys, x_layout, x_off_at, x_offs_of, x_prim, x_rigid, x_row, x_szal, x_tag_at, x_var_offs, Cx as Dump};
#[cfg(verus_keep_ghost)]
use ctmir::sem::offs_of;
use vstd::prelude::*;

verus! {

pub open spec fn unset_in(y: Seq<AB>, lo: int, hi: int) -> bool { 0 <= lo && hi <= y.len() && forall|i: int| lo <= i < hi ==> #[trigger] y[i] is Un }

/// A copy of a value of type `t` has nothing in the bytes from `lo` to `hi`.
#[verifier::opaque]
pub open spec fn pad(m: MirCrate, t: Ty, lo: int, hi: int) -> bool { forall|bs: Seq<AB>, f: nat| (#[trigger] norm(m, t, bs, f)) matches Ok(y) ==> unset_in(y, lo, hi) }

/// Neither does field `k`.
pub open spec fn fld_pad(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, k: int, lo: int, hi: int) -> bool {
    szal(m, ts[k]) matches Some((z, _)) && off_at(os, k as nat) matches Some(o) && (z == 0 || o + z <= lo || hi <= o || (o <= lo && hi <= o + z && pad(m, ts[k], lo - o, hi - o)))
}

pub open spec fn flds_pad(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, n: int, lo: int, hi: int) -> bool { forall|k: int| 0 <= k < n ==> #[trigger] fld_pad(m, ts, os, k, lo, hi) }

proof fn lemma_flds_pad(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, bs: Seq<AB>, f: nat, n: nat, lo: int, hi: int)
    requires n <= ts.len(), flds_pad(m, ts, os, n as int, lo, hi), norm_flds(m, ts, os, bs, f, n) is Ok, 0 <= lo, hi <= bs.len(),
    ensures norm_flds(m, ts, os, bs, f, n) matches Ok(y) && y.len() == bs.len() && unset_in(y, lo, hi),
    decreases n,
{
    if n > 0 {
        let k = (n - 1) as nat;
        lemma_flds_pad(m, ts, os, bs, f, k, lo, hi);
        assert(fld_pad(m, ts, os, k as int, lo, hi));
        let acc = norm_flds(m, ts, os, bs, f, k)->Ok_0;
        let (o, z) = (off_at(os, k)->Some_0, szal(m, ts[k as int])->Some_0.0);
        let x = norm(m, ts[k as int], part(bs, o, z), f)->Ok_0;
        ctmir::sem_eff_agree_n::lemma_norm_len(m, ts[k as int], part(bs, o, z), f);
        let y = over(acc, o, x);
        if o <= lo && hi <= o + z && z != 0 && !(o + z <= lo || hi <= o) {
            assert(unset_in(x, lo - o, hi - o)) by { reveal(pad); }
            assert forall|i: int| lo <= i < hi implies #[trigger] y[i] is Un by { assert(y[i] == x[i - o]); }
        } else {
            assert forall|i: int| lo <= i < hi implies #[trigger] y[i] is Un by { assert(y[i] == acc[i]); }
        }
    }
}

/// Variant `k` has nothing there.
pub open spec fn var_pad(m: MirCrate, t: Ty, l: LayoutShape, k: int, lo: int, hi: int) -> bool {
    match (fld_tys(m, t, k as nat), var_offs(l, k as nat)) { (Some(ts), Some(os)) => flds_pad(m, ts, os, ts.len() as int, lo, hi), _ => true }
}

proof fn lemma_adt_pad(m: MirCrate, t: Ty, l: LayoutShape, lo: int, hi: int)
    requires
        rigid(m, t) matches Some(RigidTy::Adt(_, _)), prim(m, t) is None, adt_row(m, t) matches Some(a) && !(a.kind is Union) && forall|k: int| 0 <= k < a.variants@.len() ==> #[trigger] var_pad(m, t, l, k, lo, hi),
        layout(m, t) == Some(l), l.variants is Multiple ==> (tag_at(l) matches Some((o, z, _)) ==> o + z <= lo || hi <= o), szal(m, t) matches Some((n, _)) && 0 <= lo && hi <= n,
    ensures pad(m, t, lo, hi),
{
    let a = adt_row(m, t)->Some_0;
    assert forall|bs: Seq<AB>, f: nat| (#[trigger] norm(m, t, bs, f)) is Ok implies unset_in(norm(m, t, bs, f)->Ok_0, lo, hi) by {
        let k = active(m, t, bs)->Ok_0;
        assert(k < a.variants@.len());
        assert(var_pad(m, t, l, k as int, lo, hi));
        let (ts, os) = (fld_tys(m, t, k)->Some_0, var_offs(l, k)->Some_0);
        lemma_flds_pad(m, ts, os, bs, (f - 1) as nat, ts.len(), lo, hi);
        let x = norm_flds(m, ts, os, bs, (f - 1) as nat, ts.len())->Ok_0;
        if let Some((o, z, v)) = tag_of(m, t, k)->Ok_0 { ctmir::sem_eff_agree_b::lemma_enc(v, z, None); }
    }
    reveal(pad);
}

proof fn lemma_tup_pad(m: MirCrate, t: Ty, ts: Seq<Ty>, os: Seq<MachineSize>, lo: int, hi: int)
    requires
        rigid(m, t) matches Some(RigidTy::Tuple(_)), prim(m, t) is None, fld_tys(m, t, 0) == Some(ts), offs_of(layout(m, t)->Some_0.fields) == Some(os), flds_pad(m, ts, os, ts.len() as int, lo, hi),
        szal(m, t) matches Some((n, _)) && 0 <= lo && hi <= n,
    ensures pad(m, t, lo, hi),
{
    assert forall|bs: Seq<AB>, f: nat| (#[trigger] norm(m, t, bs, f)) is Ok implies unset_in(norm(m, t, bs, f)->Ok_0, lo, hi) by { lemma_flds_pad(m, ts, os, bs, (f - 1) as nat, ts.len(), lo, hi); }
    reveal(pad);
}

fn flds_x(c: &Dump, ts: &Vec<Ty>, os: &Vec<MachineSize>, lo: usize, hi: usize, f: usize) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> flds_pad(*c.m, ts@, os@, ts@.len() as int, lo as int, hi as int),
    decreases f, 1nat,
{
    let mut k: usize = 0;
    while k < ts.len()
        invariant k <= ts@.len(), cx_ok(*c), flds_pad(*c.m, ts@, os@, k as int, lo as int, hi as int),
        decreases ts@.len() - k,
    {
        let (z, o) = match (x_szal(c, ts[k]), x_off_at(os, k)) { (Some((z, _)), Some(o)) => (z, o), _ => return false };
        if !(z == 0 || hi <= o || (o <= lo && z <= lo - o)) {
            if o > lo || hi < o || hi - o > z || f == 0 || !pad_x(c, ts[k], lo - o, hi - o, f - 1) { return false; }
        }
        assert(fld_pad(*c.m, ts@, os@, k as int, lo as int, hi as int));
        k += 1;
    }
    true
}

/// `pad`, looking at most `f` fields deep.
fn pad_x(c: &Dump, t: Ty, lo: usize, hi: usize, f: usize) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> pad(*c.m, t, lo as int, hi as int),
    decreases f, 2nat,
{
    let n = match x_szal(c, t) { Some((n, _)) => n, None => return false };
    if hi > n || x_prim(c, t).is_some() { return false; }
    let l = match x_layout(c, t) { Some(l) => l, None => return false };
    match x_rigid(c, t) {
        Some(RigidTy::Tuple(_)) => match (x_fld_tys(c, t, 0), x_offs_of(&l.fields)) {
            (Some(ts), Some(os)) => {
                if !flds_x(c, ts, os, lo, hi, f) { return false; }
                proof { lemma_tup_pad(*c.m, t, ts@, os@, lo as int, hi as int); }
                true
            },
            _ => false,
        },
        Some(RigidTy::Adt(_, _)) => {
            let a = match x_row(c, t) { Some(a) => a, None => return false };
            if matches!(a.kind, AdtKind::Union) { return false; }
            if matches!(l.variants, VariantsShape::Multiple { .. }) { match x_tag_at(l) { Some((o, z, _)) => if !(hi <= o || (o <= lo && z <= lo - o)) { return false; }, None => return false } }
            let mut k: usize = 0;
            while k < a.variants.len()
                invariant k <= a.variants@.len(), cx_ok(*c), forall|j: int| 0 <= j < k ==> #[trigger] var_pad(*c.m, t, *l, j, lo as int, hi as int), adt_row(*c.m, t) == Some(*a), rigid(*c.m, t) matches Some(RigidTy::Adt(_, _)),
                decreases a.variants@.len() - k,
            {
                if let (Some(ts), Some(os)) = (x_fld_tys(c, t, k), x_var_offs(l, k)) { if !flds_x(c, ts, os, lo, hi, f) { return false; } }
                assert(var_pad(*c.m, t, *l, k as int, lo as int, hi as int));
                k += 1;
            }
            proof { lemma_adt_pad(*c.m, t, *l, lo as int, hi as int); }
            true
        },
        _ => false,
    }
}

// ---- the value returned ----

/// The bytes of such a value that `cs` describes, `ds` does.
pub open spec fn as_copied(m: MirCrate, t: Ty, n1: Seq<Node>, cs: Seq<Ck>, n2: Seq<Node>, ds: Seq<Ck>) -> bool {
    forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, n1, q, cs, bs) && copied(m, t, bs) ==> cks_ok(v, n2, q, ds, bs)
}

/// Chunk `j`, `lo` bytes in, unset.
proof fn lemma_unset(v: Vw, ns: Seq<Node>, q: Rho, cs: Seq<Ck>, bs: Seq<AB>, j: nat, lo: int)
    requires j < cs.len(), cks_ok(v, ns, q, cs, bs), lo == crate::ef_inner::upto(cs, j), unset_in(bs, lo, lo + cs[j as int].n),
    ensures cks_ok(v, ns, q, cs.update(j as int, Ck { n: cs[j as int].n, k: CK::Un }), bs),
    decreases j,
{
    let n = cs[0].n as int;
    let c = Ck { n: cs[j as int].n, k: CK::Un };
    let ds = cs.update(j as int, c);
    if j == 0 {
        assert(ds.drop_first() =~= cs.drop_first());
        assert(ck_ok(v, ns, q, c, bs.take(n)));
    } else {
        crate::ef_inner::lemma_upto(cs, j);
        let e = bs.skip(n);
        assert(cs.drop_first()[j - 1] == cs[j as int]);
        assert forall|i: int| lo - n <= i < lo - n + c.n implies #[trigger] e[i] is Un by { assert(e[i] == bs[i + n]); }
        lemma_unset(v, ns, q, cs.drop_first(), e, (j - 1) as nat, lo - n);
        assert(ds.drop_first() =~= cs.drop_first().update(j - 1, c));
    }
}

/// How deep `pad_x` looks.
const DEEP: usize = 12;

/// **The value `sv`, in the parts `res`, and unset where they say so and its type has nothing.** As it was, if it cannot be cut so.
pub fn padded(a: &mut Arena, c: &Dump, sv: SV, res: &Vec<Rp>) -> (r: SV)
    requires old(a).wf(), cx_ok(*c), cks_in(old(a).ns@, sv.cs@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r.ty == sv.ty, cks_in(final(a).ns@, r.cs@), as_copied(*c.m, sv.ty, old(a).ns@, sv.cs@, final(a).ns@, r.cs@),
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(a0); }
    let mut some = false;
    let mut i: usize = 0;
    while i < res.len()
        decreases res@.len() - i,
    {
        if matches!(res[i].k, Rk::Un) { some = true; }
        i += 1;
    }
    if !some { return sv; }
    let d = recut(a, &sv.cs, res);
    proof { lemma_all_ext(a0, *a, sv.cs@); }
    let mut ds = match d { Some(d) => d, None => return sv };
    let ghost ns = a.ns@;
    let (mut j, mut at): (usize, usize) = (0, 0);
    while j < ds.len() && j < res.len()
        invariant a0 == *old(a), a.wf(), ext(a0, *a), j <= ds@.len(), at == crate::ef_inner::upto(ds@, j as nat), a.ns@ == ns, cx_ok(*c), cks_in(ns, ds@), as_copied(*c.m, sv.ty, a0.ns@, sv.cs@, ns, ds@),
        decreases ds@.len() - j,
    {
        let n = ds[j].n;
        if n > usize::MAX - at { return SV { ty: sv.ty, cs: ds }; }
        let ghost d0 = ds@;
        if matches!(res[j].k, Rk::Un) && !matches!(ds[j].k, CK::Un) && pad_x(c, sv.ty, at, at + n, DEEP) {
            let e = Ck { n, k: CK::Un };
            ds.set(j, e);
            proof {
                assert forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a0.ns@, q, sv.cs@, bs) && copied(*c.m, sv.ty, bs) implies cks_ok(v, ns, q, ds@, bs) by {
                    assert(unset_in(bs, at as int, at + n)) by { reveal(pad); }
                    lemma_unset(v, ns, q, d0, bs, j as nat, at as int);
                }
                assert forall|i: int| 0 <= i < ds@.len() implies ck_in(ns, #[trigger] ds@[i]) by { if i != j { assert(ds@[i] == d0[i]); } }
                lemma_upto_same(d0, ds@, j as nat);
            }
        }
        at += n;
        j += 1;
    }
    SV { ty: sv.ty, cs: ds }
}

proof fn lemma_upto_same(cs: Seq<Ck>, ds: Seq<Ck>, j: nat)
    requires j <= cs.len(), cs.len() == ds.len(), forall|i: int| 0 <= i < j ==> cs[i] == ds[i],
    ensures crate::ef_inner::upto(cs, j) == crate::ef_inner::upto(ds, j),
    decreases j,
{
    if j > 0 { lemma_upto_same(cs, ds, (j - 1) as nat); }
}

/// The claim of the operand, for the value so changed.
pub proof fn lemma_padded_goes(w: Side, bd: Body, x: Operand, y: Place, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, a1: Arena, a2: Arena, f1: Seq<Fact>, sv: SV, r: SV)
    requires
        x == Operand::Copy(y) || x == Operand::Move(y), ext(a1, a2), st_in(a1.ns@, st), facts_in(a1.ns@, f1), cks_in(a1.ns@, sv.cs@), r.ty == sv.ty, as_copied(w.m, sv.ty, a1.ns@, sv.cs@, a2.ns@, r.cs@),
        oper_goes(w, bd, x, n0, f0, st, a1.ns@, f1, sv),
    ensures oper_goes(w, bd, x, n0, f0, st, a2.ns@, f1, r),
{
    hide(mir_ok);
    hide(oper);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|ch1: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, x, a2.ns@, f1, st, r, b, v, p, ch1, o) by {
        reveal(oper_goes);
        let (ch1, o) = choose|ch1: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, x, a1.ns@, f1, st, sv, b, v, p, ch1, o);
        if let Ok(z) = o {
            crate::ef_take::lemma_under_env(w, ch1);
            let e = choose|e: EEnv| #[trigger] under(w, e, ch1);
            assert(oper(w.m, e, bd, p.c.mem, p.c.stk.last(), x) == o);
            crate::ef_inner::lemma_oper_copied(w.m, e, bd, p.c.mem, p.c.stk.last(), x, y);
            assert(cks_ok(v, a1.ns@, b.q, sv.cs@, z.bs));
            crate::tv_cut::lemma_facts_ext(a1, a2, f1);
            lemma_mir_ext(a1, a2, st, b, v, Pt { ch: ch1, ..p });
        }
        assert(oper_at(w, bd, x, a2.ns@, f1, st, r, b, v, p, ch1, o));
    }
    reveal(oper_goes);
}

} // verus!

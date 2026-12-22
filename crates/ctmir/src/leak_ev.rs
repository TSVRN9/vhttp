//! **Two runs' evaluations**: places, operands and rvalues. Each has a rule, a predicate on the first run alone and the
//! classes of its memory, and a lemma: where the rule holds, the second run evaluates to the same place, or to bytes that agree
//! at the classes named, up to an undefined run. A place's address, a length and an enum's variant are never secret.
#[allow(unused_imports)]
use crate::leak_mem::*;
#[allow(unused_imports)]
use crate::leak_val::*;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, layout, offs_of, rigid, tfuel};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_b::lemma_enc;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use vstd::prelude::*;

verus! {

/// The two environments: they differ in what the kernel answers, and nowhere else.
pub open spec fn ee(e: EEnv, f: EEnv) -> bool { !e.strict && f == (EEnv { io: f.io, ..e }) }

/// The bytes of `r` have classes `k`, as one run sees it: uninitialised or without provenance where a number is.
pub open spec fn out_to(k: Seq<Cb>, r: Result<Seq<AB>, Er>) -> bool { r matches Ok(x) ==> lo(k, x, x) }

/// Two evaluations to values of one type and classes `k`.
pub open spec fn rv(k: Seq<Cb>, r: Result<EV, Er>, s: Result<EV, Er>) -> bool {
    ub(r) || ub(s) || match (r, s) { (Ok(u), Ok(v)) => u.ty == v.ty && lo(k, u.bs, v.bs), (Err(a), Err(b)) => a == b, _ => false }
}

// ------------------------------------------------------------------ places

/// All of the value at `pl` is public.
pub open spec fn pl_pub(m: MirCrate, lm: Lm, mem: Mem, pl: Pl) -> bool { szal(m, pl.ty) matches Some((n, _)) ==> at_pub(lm, mem, pl.p, n) }

pub open spec fn meta_pub(lm: Lm, mem: Mem, d: Option<PV>) -> bool { d matches Some(d) ==> vt_pub(lm, mem, d, 1) && vt_pub(lm, mem, d, 2) }

/// What a projection reads is public: a pointer it follows, an index, a vtable.
pub open spec fn proj_pub(m: MirCrate, lm: Lm, b: Body, mem: Mem, fr: EFr, pl: Pl, pe: ProjectionElem) -> bool {
    match pe {
        ProjectionElem::Deref => pl_pub(m, lm, mem, pl),
        ProjectionElem::Field(_, _) => meta_pub(lm, mem, pl.meta),
        ProjectionElem::Index(x) => loc_pl(b, mem, fr, x as nat) matches Ok(ip) ==> pl_pub(m, lm, mem, ip),
        _ => true,
    }
}

pub open spec fn projs_pub(m: MirCrate, e: EEnv, lm: Lm, b: Body, mem: Mem, fr: EFr, base: Pl, ps: Seq<ProjectionElem>, n: nat) -> bool
    decreases n,
{
    n == 0 || n > ps.len() || projs_pub(m, e, lm, b, mem, fr, base, ps, (n - 1) as nat)
        && (projs(m, e, b, mem, fr, base, ps, (n - 1) as nat) matches Ok(pl) ==> proj_pub(m, lm, b, mem, fr, pl, ps[n - 1]))
}

pub open spec fn place_pub(m: MirCrate, e: EEnv, lm: Lm, b: Body, mem: Mem, fr: EFr, p: Place) -> bool {
    loc_pl(b, mem, fr, p.local as nat) matches Ok(base) ==> projs_pub(m, e, lm, b, mem, fr, base, p.projection@, p.projection@.len())
}

pub proof fn lemma_loc_pl(lm: Lm, a: Mem, c: Mem, b: Body, fr: EFr, x: nat)
    requires
        ml(lm, a, c),
    ensures
        loc_pl(b, a, fr, x) == loc_pl(b, c, fr, x),
{
    if x < fr.locs.len() && fr.locs[x as int] < lm.len() { let k = fr.locs[x as int] as int; assert(ob(lm[k], a.objs[k], c.objs[k])); }
}

/// Moving into a variant reads only where objects are.
pub proof fn lemma_guard(lm: Lm, a: Mem, c: Mem, p: PV, t: Ty, k: nat)
    requires
        ml(lm, a, c),
    ensures
        guard(a, p, t, k) == guard(c, p, t, k),
{
    if let Some(Prov::Obj { id, .. }) = p.prov { if id < lm.len() { assert(ob(lm[id as int], a.objs[id as int], c.objs[id as int])); } }
}

pub proof fn lemma_fld_pl(m: MirCrate, lm: Lm, a: Mem, c: Mem, pl: Pl, i: nat, ft: Ty)
    requires
        ml(lm, a, c),
        meta_pub(lm, a, pl.meta),
    ensures
        fld_pl(m, a, pl, i, ft) == fld_pl(m, c, pl, i, ft),
{
    lemma_dsz(m, lm, a, c, ft, pl.meta, tfuel(m));
    if let Some(k) = pl.var { lemma_guard(lm, a, c, pl.p, pl.ty, k); }
    let q = match pl.var { Some(k) => guard(a, pl.p, pl.ty, k), None => pl.p };
    assert forall|d: int| #[trigger] shift(a, q, d) == shift(c, q, d) by { lemma_shift(lm, a, c, q, d); }
}

pub proof fn lemma_elem_pl(m: MirCrate, lm: Lm, a: Mem, c: Mem, pl: Pl, i: nat)
    requires
        ml(lm, a, c),
    ensures
        elem_pl(m, a, pl, i) == elem_pl(m, c, pl, i),
{
    if let Some((_, z)) = elem(m, pl.ty) { lemma_shift(lm, a, c, pl.p, (i * z) as int); }
}

/// A load of public bytes, whatever the kernel answers.
pub proof fn lemma_get_same(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, pl: Pl)
    requires
        ml(lm, a, c),
        ee(e, f),
        pl_pub(m, lm, a, pl),
    ensures
        get(m, e, a, pl) == get(m, f, c, pl),
{
    lemma_get_pub(m, e, lm, a, c, pl);
}

pub proof fn lemma_proj(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, pl: Pl, pe: ProjectionElem)
    requires
        ml(lm, a, c),
        ee(e, f),
        proj_pub(m, lm, b, a, fr, pl, pe),
    ensures
        proj(m, e, b, a, fr, pl, pe) == proj(m, f, b, c, fr, pl, pe),
{
    match pe {
        ProjectionElem::Deref => lemma_get_same(m, e, f, lm, a, c, pl),
        ProjectionElem::Field(i, ft) => lemma_fld_pl(m, lm, a, c, pl, i as nat, ft),
        ProjectionElem::Index(x) => {
            lemma_loc_pl(lm, a, c, b, fr, x as nat);
            if let Ok(ip) = loc_pl(b, a, fr, x as nat) {
                lemma_get_same(m, e, f, lm, a, c, ip);
                if let Ok(v) = get(m, e, a, ip) { if let Ok(i) = int_val(v.bs) { lemma_elem_pl(m, lm, a, c, pl, i as nat); } }
            }
        },
        ProjectionElem::ConstantIndex { offset, min_length, from_end } => if let Ok(n) = pl_len(m, pl) {
            lemma_elem_pl(m, lm, a, c, pl, if from_end { (n - offset) as nat } else { offset as nat });
        },
        ProjectionElem::Subslice { from, .. } => if let Some((_, z)) = elem(m, pl.ty) { lemma_shift(lm, a, c, pl.p, (from as nat * z) as int); },
        _ => {},
    }
}

pub proof fn lemma_projs(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, base: Pl, ps: Seq<ProjectionElem>, n: nat)
    requires
        ml(lm, a, c),
        ee(e, f),
        projs_pub(m, e, lm, b, a, fr, base, ps, n),
    ensures
        projs(m, e, b, a, fr, base, ps, n) == projs(m, f, b, c, fr, base, ps, n),
    decreases n,
{
    if n > 0 && n <= ps.len() {
        lemma_projs(m, e, f, lm, b, a, c, fr, base, ps, (n - 1) as nat);
        if let Ok(pl) = projs(m, e, b, a, fr, base, ps, (n - 1) as nat) { lemma_proj(m, e, f, lm, b, a, c, fr, pl, ps[n - 1]); }
    }
}

/// **A place is the same in both runs.**
pub proof fn lemma_place(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, p: Place)
    requires
        ml(lm, a, c),
        ee(e, f),
        place_pub(m, e, lm, b, a, fr, p),
    ensures
        place(m, e, b, a, fr, p) == place(m, f, b, c, fr, p),
{
    lemma_loc_pl(lm, a, c, b, fr, p.local as nat);
    if let Ok(base) = loc_pl(b, a, fr, p.local as nat) { lemma_projs(m, e, f, lm, b, a, c, fr, base, p.projection@, p.projection@.len()); }
}

// ------------------------------------------------------------------ operands

/// The value at `pl` goes to classes `k`.
pub open spec fn get_to(m: MirCrate, lm: Lm, mem: Mem, pl: Pl, k: Seq<Cb>) -> bool {
    szal(m, pl.ty) matches Some((n, _)) ==> k.len() == n && (n > 0 && target(mem, pl.p, n) is Some ==> nl(m, pl.ty, cl_at(lm, mem, pl.p, n), k, tfuel(m)))
}

pub proof fn lemma_get_to(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, a: Mem, c: Mem, pl: Pl, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        get_to(m, lm, a, pl, k),
    ensures
        rv(k, get(m, e, a, pl), get(m, f, c, pl)),
        get(m, e, a, pl) matches Ok(u) ==> u.ty == pl.ty,
{
    if let Some((n, al)) = szal(m, pl.ty) {
        lemma_load(lm, a, c, pl.p, n, al);
        if n == 0 {
            if let Ok(x) = load(false, a, pl.p, n, al) {
                crate::sem_eff_agree_n::lemma_norm_len(m, pl.ty, x, tfuel(m));
                if let Ok(y) = tnorm(m, pl.ty, x) { lemma_lo_blank(k, 0); assert(y =~= blank(0)); }
            }
        } else if load(false, a, pl.p, n, al) is Ok {
            lemma_norm(m, pl.ty, cl_at(lm, a, pl.p, n), k, load(false, a, pl.p, n, al)->Ok_0, load(false, c, pl.p, n, al)->Ok_0, tfuel(m));
        }
    }
}

/// The value of `x` goes to classes `k`.
pub open spec fn oper_to(m: MirCrate, e: EEnv, lm: Lm, b: Body, mem: Mem, fr: EFr, x: Operand, k: Seq<Cb>) -> bool {
    match x {
        Operand::Copy(p) => place_pub(m, e, lm, b, mem, fr, p) && (place(m, e, b, mem, fr, p) matches Ok(pl) ==> get_to(m, lm, mem, pl, k)),
        Operand::Move(p) => place_pub(m, e, lm, b, mem, fr, p) && (place(m, e, b, mem, fr, p) matches Ok(pl) ==> get_to(m, lm, mem, pl, k)),
        _ => oper(m, e, b, mem, fr, x) matches Ok(v) ==> lo(k, v.bs, v.bs),
    }
}

pub proof fn lemma_oper(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, x: Operand, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        oper_to(m, e, lm, b, a, fr, x, k),
    ensures
        rv(k, oper(m, e, b, a, fr, x), oper(m, f, b, c, fr, x)),
{
    match x {
        Operand::Copy(p) | Operand::Move(p) => {
            lemma_place(m, e, f, lm, b, a, c, fr, p);
            if let Ok(pl) = place(m, e, b, a, fr, p) { lemma_get_to(m, e, f, lm, a, c, pl, k); }
        },
        Operand::Constant(o) => lemma_const(m, e, f, o),
        _ => {},
    }
}

pub proof fn lemma_const(m: MirCrate, e: EEnv, f: EEnv, o: ConstOperand)
    requires
        ee(e, f),
    ensures
        const_ev(m, e, o) == const_ev(m, f, o),
{
    if let ConstantKind::Allocated(a) = o.const_.kind { lemma_alloc_bytes(m, e, f, a); }
}

pub proof fn lemma_alloc_bytes(m: MirCrate, e: EEnv, f: EEnv, a: Allocation)
    requires
        ee(e, f),
    ensures
        alloc_bytes(m, e, a) == alloc_bytes(m, f, a),
{
    assert forall|i: nat| #[trigger] abyte(m, e, a, i) == abyte(m, f, a, i) by {
        if let Some(k) = prov_row(a, i) { assert(alloc_pv(m, e, a.provenance.ptrs@[k as int].1) == alloc_pv(m, f, a.provenance.ptrs@[k as int].1)); }
    }
    if alloc_ok(m, e, a) { assert forall|i: nat| i < a.bytes@.len() implies (#[trigger] abyte(m, f, a, i)) is Some by { assert(abyte(m, e, a, i) is Some); } }
    if alloc_ok(m, f, a) { assert forall|i: nat| i < a.bytes@.len() implies (#[trigger] abyte(m, e, a, i)) is Some by { assert(abyte(m, f, a, i) is Some); } }
    if alloc_ok(m, e, a) {
        let (x, y) = (alloc_bytes(m, e, a)->Ok_0, alloc_bytes(m, f, a)->Ok_0);
        assert forall|i: int| 0 <= i < x.len() implies x[i] == y[i] by { assert(abyte(m, e, a, i as nat) == abyte(m, f, a, i as nat)); }
        assert(x =~= y);
    }
}

/// The first `n` operands go to classes `ks`.
pub open spec fn opers_to(m: MirCrate, e: EEnv, lm: Lm, b: Body, mem: Mem, fr: EFr, xs: Seq<Operand>, ks: Seq<Seq<Cb>>) -> bool {
    ks.len() == xs.len() && forall|i: int| 0 <= i < xs.len() ==> oper_to(m, e, lm, b, mem, fr, #[trigger] xs[i], ks[i])
}

/// Two lists of values.
pub open spec fn vls(ks: Seq<Seq<Cb>>, us: Seq<EV>, vs: Seq<EV>) -> bool {
    us.len() == ks.len() && vs.len() == ks.len() && forall|i: int| 0 <= i < ks.len() ==> (#[trigger] us[i]).ty == vs[i].ty && lo(ks[i], us[i].bs, vs[i].bs)
}

pub open spec fn rvs(ks: Seq<Seq<Cb>>, r: Result<Seq<EV>, Er>, s: Result<Seq<EV>, Er>) -> bool {
    ub(r) || ub(s) || match (r, s) { (Ok(u), Ok(v)) => vls(ks, u, v), (Err(a), Err(b)) => a == b, _ => false }
}

pub proof fn lemma_vls_push(ks: Seq<Seq<Cb>>, k: Seq<Cb>, us: Seq<EV>, vs: Seq<EV>, u: EV, v: EV)
    requires
        vls(ks, us, vs),
        u.ty == v.ty,
        lo(k, u.bs, v.bs),
    ensures
        vls(ks.push(k), us.push(u), vs.push(v)),
{
    hide(lo);
    assert forall|i: int| 0 <= i < ks.len() + 1 implies (#[trigger] us.push(u)[i]).ty == vs.push(v)[i].ty && lo(ks.push(k)[i], us.push(u)[i].bs, vs.push(v)[i].bs) by {
        if i < ks.len() { assert(us[i].ty == vs[i].ty && lo(ks[i], us[i].bs, vs[i].bs)); }
    }
}

pub proof fn lemma_opers(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, xs: Seq<Operand>, ks: Seq<Seq<Cb>>, n: nat)
    requires
        ml(lm, a, c),
        ee(e, f),
        opers_to(m, e, lm, b, a, fr, xs, ks),
        n <= xs.len(),
    ensures
        rvs(ks.take(n as int), opers(m, e, b, a, fr, xs, n), opers(m, f, b, c, fr, xs, n)),
    decreases n,
{
    hide(oper);
    hide(oper_to);
    hide(lo);
    hide(ml);
    hide(vls);
    if n == 0 { reveal(vls); } else {
        lemma_opers(m, e, f, lm, b, a, c, fr, xs, ks, (n - 1) as nat);
        lemma_oper(m, e, f, lm, b, a, c, fr, xs[n - 1], ks[n - 1]);
        let (r, s) = (opers(m, e, b, a, fr, xs, (n - 1) as nat), opers(m, f, b, c, fr, xs, (n - 1) as nat));
        if let (Ok(us), Ok(vs), Ok(u), Ok(v)) = (r, s, oper(m, e, b, a, fr, xs[n - 1]), oper(m, f, b, c, fr, xs[n - 1])) {
            lemma_vls_push(ks.take(n - 1), ks[n - 1], us, vs, u, v);
            assert(ks.take(n - 1).push(ks[n - 1]) =~= ks.take(n as int));
        }
    }
}

} // verus!

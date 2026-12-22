//! Array values and pointer coercions of `tv_mir` (docs/x86/design.md §8.3): `Repeat` and `Aggregate(Array)` of ints, reads and
//! writes at a last index of an array held in a local, and the casts `ctmir::sem::rv_cast` gives the operand's own value for.
//! An array in a local is a constant array under one `SV::Upd` for each element written; a read gives the newest write at an index equal
//! as a term, past writes at other constant indices, and is refused at any write it cannot tell apart.
use crate::tv_mir_rv::*;
use crate::tv_mir_val::*;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{get, put, read_at, write_at, Event, Frame, Loc, Root, Val, PE};
use ctmir::eval_const::repeat;
use ctmir::eval_tab::{t_const_usize, Tabs};
#[cfg(verus_keep_ghost)]
use ctmir::eval_tab::tabs_ok;
use ctmir::interp_val::{cclone, CVal};
#[cfg(verus_keep_ghost)]
use ctmir::interp_val::{cv, cvs, lemma_cv};
use ctmir::mir::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem::*;
use vstd::prelude::*;

verus! {

/// The longest array built of terms.
pub const ARR_MAX: usize = 256;

/// The longest array built of one constant.
pub const REP_MAX: u64 = 0x1000;

// ---- elements ----

/// `w` is element `i` of `v`, if `v` is an array that long.
pub open spec fn el(v: Val, i: int, w: Val) -> bool { v matches Val::Arr(vs) ==> (i < vs.len() ==> w == vs[i]) }

/// `r` is element `t` of the array `v`, wherever `v` is an array that long.
pub open spec fn elem_is(ns: Seq<Node>, v: SV, t: usize, r: SV) -> bool {
    sv_in(ns, r) && forall|q: Rho| el(#[trigger] sval(ns, q, v), val(ns, q, t) as int, sval(ns, q, r))
}

proof fn lemma_elem_ext(a: Arena, b: Arena, v: SV, t: usize, r: SV)
    requires ext(a, b), elem_is(a.ns@, v, t, r), sv_in(a.ns@, v), t < a.ns@.len(),
    ensures elem_is(b.ns@, v, t, r),
{
    lemma_sval_ext(a, b, rho0(), r);
    assert forall|q: Rho| true implies el(#[trigger] sval(b.ns@, q, v), val(b.ns@, q, t) as int, sval(b.ns@, q, r)) by {
        lemma_sval_ext(a, b, q, v);
        lemma_sval_ext(a, b, q, r);
        lemma_ext_val(a, b, q, t);
    }
}

pub fn as_const(a: &Arena, t: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(t),
    ensures r matches Some(c) ==> forall|q: Rho| #[trigger] val(a.ns@, q, t) == c,
{
    match a.ns[t] { Node::Const(c) => Some(c), _ => None }
}

/// Element `t` of the array `v`.
pub fn arr_get(a: &mut Arena, v: &SV, t: usize) -> (r: Option<SV>)
    requires old(a).wf(), old(a).has(t), sv_in(old(a).ns@, *v),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(x) ==> elem_is(final(a).ns@, *v, t, x),
    decreases v,
{
    let ghost a0 = *a;
    match v {
        SV::Arr { p, n, w } => {
            if !(*w == 1 || *w == 2 || *w == 4 || *w == 8) { return None; }
            let r = e_elem(a, *p, *w, t);
            proof {
                assert forall|q: Rho| true implies el(#[trigger] sval(a.ns@, q, *v), val(a.ns@, q, t) as int, sval(a.ns@, q, SV::Int(r))) by {
                    lemma_ext_val(a0, *a, q, *p);
                    lemma_ext_val(a0, *a, q, t);
                    assert(sval(a.ns@, q, SV::Int(r)) == elem(q, val(a0.ns@, q, *p), *w, val(a0.ns@, q, t) as int));
                }
            }
            Some(SV::Int(r))
        },
        SV::C(CVal::Arr(cs)) => {
            let k = match as_const(a, t) { Some(k) => k, None => return None };
            if k >= cs.len() as u64 { return None; }
            proof { lemma_cv(CVal::Arr(*cs)); }
            let c = &cs[k as usize];
            let r = match c {
                CVal::Int(x) if *x <= 0xffff_ffff_ffff_ffff => SV::Int(konst(a, *x as u64)),
                _ => SV::C(cclone(c)),
            };
            proof {
                lemma_cv(*c);
                assert(sv_in(a.ns@, r));
                assert forall|q: Rho| true implies el(#[trigger] sval(a.ns@, q, *v), val(a.ns@, q, t) as int, sval(a.ns@, q, r)) by {
                    lemma_ext_val(a0, *a, q, t);
                    assert(sval(a.ns@, q, *v) == Val::Arr(cvs(cs@)));
                    assert(val(a0.ns@, q, t) == k);
                }
            }
            Some(r)
        },
        SV::Upd(b, i, x) => {
            if *i == t {
                proof {
                    assert forall|q: Rho| true implies el(#[trigger] sval(a.ns@, q, *v), val(a.ns@, q, t) as int, sval(a.ns@, q, SV::Int(*x))) by { let _ = sval(a.ns@, q, **b); }
                }
                return Some(SV::Int(*x));
            }
            let (ci, ct) = match (as_const(a, *i), as_const(a, t)) { (Some(x), Some(y)) => (x, y), _ => return None };
            if ci == ct { return None; }
            let r = match arr_get(a, &**b, t) { Some(r) => r, None => return None };
            proof {
                assert forall|q: Rho| true implies el(#[trigger] sval(a.ns@, q, *v), val(a.ns@, q, t) as int, sval(a.ns@, q, r)) by {
                    lemma_ext_val(a0, *a, q, t);
                    lemma_ext_val(a0, *a, q, *i);
                    assert(val(a0.ns@, q, *i) == ci && val(a0.ns@, q, t) == ct);
                    let bv = sval(a.ns@, q, **b);
                    assert(el(bv, val(a.ns@, q, t) as int, sval(a.ns@, q, r)));
                    if bv is Arr { assert(sval(a.ns@, q, *v) == Val::Arr(bv->Arr_0.update(ci as int, Val::Int(val(a.ns@, q, *x) as u128)))); } else { assert(sval(a.ns@, q, *v) == bv); }
                }
            }
            Some(r)
        },
        _ => None,
    }
}

/// `v` is an array of `n` elements.
pub open spec fn len_is(ns: Seq<Node>, v: SV, n: u64) -> bool { forall|q: Rho| (#[trigger] sval(ns, q, v)) matches Val::Arr(vs) && vs.len() == n }

/// The length of an array, when it is known.
pub fn arr_len(a: &Arena, v: &SV) -> (r: Option<u64>)
    requires a.wf(), sv_in(a.ns@, *v),
    ensures r matches Some(n) ==> len_is(a.ns@, *v, n),
    decreases v,
{
    match v {
        SV::Arr { p: _, n, w: _ } => as_const(a, *n),
        SV::C(CVal::Arr(cs)) => { proof { lemma_cv(CVal::Arr(*cs)); } Some(cs.len() as u64) },
        SV::Upd(b, _, _) => {
            let r = arr_len(a, &**b);
            proof {
                if let Some(n) = r {
                    assert forall|q: Rho| (#[trigger] sval(a.ns@, q, *v)) matches Val::Arr(vs) && vs.len() == n by { let _ = sval(a.ns@, q, **b); }
                }
            }
            r
        },
        _ => None,
    }
}

/// `t` is the length of the array `v`.
pub open spec fn count_is(ns: Seq<Node>, v: SV, t: usize) -> bool {
    t < ns.len() && forall|q: Rho| (#[trigger] sval(ns, q, v)) matches Val::Arr(vs) && vs.len() == val(ns, q, t)
}

/// The length of an array, as a term.
pub fn arr_n(a: &mut Arena, v: &SV) -> (r: Option<usize>)
    requires old(a).wf(), sv_in(old(a).ns@, *v),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(t) ==> count_is(final(a).ns@, *v, t),
{
    let ghost a0 = *a;
    if let SV::Arr { p: _, n, w: _ } = v { return Some(*n); }
    let k = match arr_len(a, v) { Some(k) => k, None => return None };
    let t = konst(a, k);
    proof {
        assert forall|q: Rho| (#[trigger] sval(a.ns@, q, *v)) matches Val::Arr(vs) && vs.len() == val(a.ns@, q, t) by {
            lemma_sval_ext(a0, *a, q, *v);
            assert(sval(a0.ns@, q, *v) is Arr);
        }
    }
    Some(t)
}

/// The length of the array a shared reference points to.
pub fn shr_n(a: &mut Arena, v: &SV) -> (r: Option<usize>)
    requires old(a).wf(), sv_in(old(a).ns@, *v),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(t) ==> t < final(a).ns@.len()
            && forall|q: Rho| (#[trigger] sval(final(a).ns@, q, *v)) matches Val::Shr(x) && (*x matches Val::Arr(vs) && vs.len() == val(final(a).ns@, q, t)),
{
    match v {
        SV::Shr(b) => {
            let r = arr_n(a, &**b);
            proof {
                if let Some(t) = r {
                    assert forall|q: Rho| (#[trigger] sval(a.ns@, q, *v)) matches Val::Shr(x) && (*x matches Val::Arr(vs) && vs.len() == val(a.ns@, q, t)) by {
                        assert(sval(a.ns@, q, **b) is Arr);
                    }
                }
            }
            r
        },
        SV::C(CVal::Shr(b)) => match &**b {
            CVal::Arr(cs) => {
                proof { lemma_cv(CVal::Shr(*b)); lemma_cv(**b); }
                Some(konst(a, cs.len() as u64))
            },
            _ => None,
        },
        _ => None,
    }
}

// ---- arrays built ----

/// `n` ints 0.
fn zeros_sv(n: u64) -> (r: SV)
    ensures forall|ns: Seq<Node>, q: Rho| #[trigger] sval(ns, q, r) == Val::Arr(Seq::new(n as nat, |_i: int| Val::Int(0))), forall|ns: Seq<Node>| #[trigger] sv_in(ns, r),
{
    let z = CVal::Int(0);
    let c = CVal::Arr(repeat(&z, n));
    proof {
        lemma_cv(c);
        lemma_cv(z);
        assert(cv(c)->Arr_0 =~= Seq::new(n as nat, |_i: int| Val::Int(0)));
    }
    SV::C(c)
}

/// The array of the ints `ts`.
pub fn arr_of(a: &mut Arena, ts: &Vec<usize>) -> (r: SV)
    requires old(a).wf(), forall|i: int| 0 <= i < ts@.len() ==> old(a).has(#[trigger] ts@[i]),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), sv_in(final(a).ns@, r),
        forall|q: Rho| #[trigger] sval(final(a).ns@, q, r) == Val::Arr(Seq::new(ts@.len(), |i: int| Val::Int(val(old(a).ns@, q, ts@[i]) as u128))),
{
    let ghost a0 = *a;
    let mut r = zeros_sv(ts.len() as u64);
    let mut i: usize = 0;
    proof {
        assert forall|q: Rho| #[trigger] sval(a.ns@, q, r)
            == Val::Arr(Seq::new(ts@.len(), |j: int| if j < i { Val::Int(val(a0.ns@, q, ts@[j]) as u128) } else { Val::Int(0) })) by {
            assert(sval(a.ns@, q, r)->Arr_0 =~= Seq::new(ts@.len(), |j: int| if j < i { Val::Int(val(a0.ns@, q, ts@[j]) as u128) } else { Val::Int(0) }));
        }
    }
    while i < ts.len()
        invariant
            i <= ts@.len(), a0 == *old(a), a.wf(), ext(a0, *a), sv_in(a.ns@, r), forall|i: int| 0 <= i < ts@.len() ==> a0.has(#[trigger] ts@[i]),
            forall|q: Rho| #[trigger] sval(a.ns@, q, r)
                == Val::Arr(Seq::new(ts@.len(), |j: int| if j < i { Val::Int(val(a0.ns@, q, ts@[j]) as u128) } else { Val::Int(0) })),
        decreases ts@.len() - i,
    {
        let ghost (a1, r1) = (*a, r);
        let k = konst(a, i as u64);
        proof { lemma_ext(a0, a1); lemma_sval_ext(a1, *a, rho0(), r1); lemma_ext_trans(a0, a1, *a); lemma_ext(a0, *a); assert(a0.has(ts@[i as int])); }
        r = SV::Upd(Box::new(r), k, ts[i]);
        proof {
            assert forall|q: Rho| #[trigger] sval(a.ns@, q, r)
                == Val::Arr(Seq::new(ts@.len(), |j: int| if j < i + 1 { Val::Int(val(a0.ns@, q, ts@[j]) as u128) } else { Val::Int(0) })) by {
                lemma_sval_ext(a1, *a, q, r1);
                lemma_ext_val(a0, *a, q, ts@[i as int]);
                assert(sval(a1.ns@, q, r1) is Arr);
                assert(sval(a.ns@, q, r)->Arr_0 =~= Seq::new(ts@.len(), |j: int| if j < i + 1 { Val::Int(val(a0.ns@, q, ts@[j]) as u128) } else { Val::Int(0) }));
            }
        }
        i += 1;
    }
    proof {
        assert forall|q: Rho| #[trigger] sval(a.ns@, q, r) == Val::Arr(Seq::new(ts@.len(), |i: int| Val::Int(val(a0.ns@, q, ts@[i]) as u128))) by {
            assert(sval(a.ns@, q, r)->Arr_0 =~= Seq::new(ts@.len(), |i: int| Val::Int(val(a0.ns@, q, ts@[i]) as u128)));
        }
    }
    r
}

/// `Aggregate(Array)` of ints.
pub fn e_arr(m: &MirCrate, tb: &Tabs, b: &Body, a: &mut Arena, f: &SF, Ghost(rv): Ghost<Rvalue>, ops: &Vec<Operand>) -> (r: Option<(SV, Option<SE>)>)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *f), rv matches Rvalue::Aggregate(k, o) && k is Array && o@ == ops@,
    ensures rv_done(*m, *b, rv, *old(a), *f, *final(a), r),
{
    let ghost a0 = *a;
    if ops.len() > ARR_MAX { return None; }
    let vs = match e_ops(m, tb, a, f, ops) { Some(v) => v, None => return None };
    let ghost a1 = *a;
    let mut ts: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < vs.len()
        invariant i <= vs@.len(), ts@.len() == i, svs_in(a1.ns@, vs@), forall|j: int| 0 <= j < i ==> vs@[j] == SV::Int(#[trigger] ts@[j]) && a1.has(ts@[j]), a1 == *a, ext(a0, *a), a.wf(), a0 == *old(a),
        decreases vs@.len() - i,
    {
        proof { assert(sv_in(a1.ns@, vs@[i as int])); }
        match &vs[i] { SV::Int(t) => ts.push(*t), _ => return None }
        i += 1;
    }
    let r = arr_of(a, &ts);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho| (#[trigger] eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv)) is Some implies (eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv) matches Some((w, evs, k)) ==> (w == sval(a.ns@, q, r) && evs == opt_ev(a.ns@, q, None))) by {
            assert(eval_ops(*m, sframe(a0.ns@, q, *f), ops@, ops@.len()) is Some);
            assert(sval(a.ns@, q, r)->Arr_0 =~= svals(a1.ns@, q, vs@)) by {
                assert forall|j: int| 0 <= j < vs@.len() implies svals(a1.ns@, q, vs@)[j] == Val::Int(val(a1.ns@, q, ts@[j]) as u128) by { assert(vs@[j] == SV::Int(ts@[j])); }
            }
        }
    }
    Some((r, None))
}

/// `Repeat` of an int, or of any constant.
pub fn e_repeat(m: &MirCrate, tb: &Tabs, b: &Body, a: &mut Arena, f: &SF, Ghost(rv): Ghost<Rvalue>, x: &Operand, c: &TyConst) -> (r: Option<(SV, Option<SE>)>)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *f), rv == Rvalue::Repeat(*x, *c),
    ensures rv_done(*m, *b, rv, *old(a), *f, *final(a), r),
{
    let ghost a0 = *a;
    let n = match t_const_usize(m, tb, c.id) { Some(n) => n, None => return None };
    let v = match e_op(m, tb, a, f, x) { Some(v) => v, None => return None };
    let ghost a1 = *a;
    let one: Option<CVal> = match &v {
        SV::C(c) => Some(cclone(c)),
        SV::Int(t) => match as_const(a, *t) { Some(k) => Some(CVal::Int(k as u128)), None => None },
        _ => return None,
    };
    let r = match one {
        Some(k) => {
            if n > REP_MAX { return None; }
            let w = CVal::Arr(repeat(&k, n));
            proof {
                lemma_cv(w);
                lemma_cv(k);
                assert forall|q: Rho| #[trigger] sval(a.ns@, q, v) == cv(k) by { match v { SV::Int(t) => { assert(val(a.ns@, q, t) == k->Int_0); }, _ => {} } }
                assert forall|q: Rho| #[trigger] sval(a.ns@, q, SV::C(w)) == Val::Arr(Seq::new(n as nat, |_i: int| sval(a1.ns@, q, v))) by {
                    assert(cv(w)->Arr_0 =~= Seq::new(n as nat, |_i: int| sval(a1.ns@, q, v)));
                }
            }
            SV::C(w)
        },
        None => {
            let t = match &v { SV::Int(t) => *t, _ => return None };
            if n > ARR_MAX as u64 { return None; }
            let mut ts: Vec<usize> = Vec::new();
            while (ts.len() as u64) < n
                invariant ts@.len() <= n, forall|j: int| 0 <= j < ts@.len() ==> #[trigger] ts@[j] == t,
                decreases n - ts@.len(),
            {
                ts.push(t);
            }
            let r = arr_of(a, &ts);
            proof {
                lemma_ext_trans(a0, a1, *a);
                assert forall|q: Rho| #[trigger] sval(a.ns@, q, r) == Val::Arr(Seq::new(n as nat, |_i: int| sval(a1.ns@, q, v))) by {
                    assert(sval(a.ns@, q, r)->Arr_0 =~= Seq::new(n as nat, |_i: int| sval(a1.ns@, q, v)));
                }
            }
            r
        },
    };
    proof {
        assert forall|q: Rho| (#[trigger] eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv)) is Some implies (eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv) matches Some((w, evs, k)) ==> (w == sval(a.ns@, q, r) && evs == opt_ev(a.ns@, q, None))) by {
            assert(eval_op(*m, sframe(a0.ns@, q, *f), *x) is Some);
            let v1 = sval(a1.ns@, q, v);
            assert(Seq::new(n as nat, |_i: int| v1) =~= Seq::new(n as nat, |_i: int| sval(a1.ns@, q, v)));
        }
    }
    Some((r, None))
}

/// The casts that keep the operand's value: `Unsize` of an array reference (its value carries the length), a closure or a fn item as a fn
/// pointer (all `Unit`), and `Subtype`.
pub fn e_keep(m: &MirCrate, tb: &Tabs, b: &Body, a: &mut Arena, f: &SF, Ghost(rv): Ghost<Rvalue>, ck: &CastKind, x: &Operand) -> (r: Option<(SV, Option<SE>)>)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *f), rv matches Rvalue::Cast(c, y, to) && c == *ck && y == *x,
    ensures rv_done(*m, *b, rv, *old(a), *f, *final(a), r),
{
    let ghost a0 = *a;
    match ck {
        CastKind::PointerCoercion(PointerCoercion::Unsize) | CastKind::PointerCoercion(PointerCoercion::ClosureFnPointer(_))
        | CastKind::PointerCoercion(PointerCoercion::ReifyFnPointer(_)) | CastKind::Subtype => {},
        _ => return None,
    }
    let v = match e_op(m, tb, a, f, x) { Some(v) => v, None => return None };
    proof {
        assert forall|q: Rho| (#[trigger] eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv)) is Some implies (eval_rv(*m, *b, sframe(a0.ns@, q, *f), rv) matches Some((w, evs, k)) ==> (w == sval(a.ns@, q, v) && evs == opt_ev(a.ns@, q, None))) by {
            assert(eval_op(*m, sframe(a0.ns@, q, *f), *x) is Some);
        }
    }
    Some((v, None))
}

// ---- a last index ----

/// The term of a last index, and its event.
pub open spec fn ix_is(f: SF, e: ProjectionElem, n1: Seq<Node>, t: usize, ev: Option<SE>) -> bool {
    match e {
        ProjectionElem::Index(x) => x < f.locals@.len() && f.locals@[x as int] == SV::Int(t) && ev == Some(SE { k: EK::Idx, a: t, b: t }),
        ProjectionElem::ConstantIndex { offset, min_length, from_end } => !from_end && ev == None::<SE> && forall|q: Rho| #[trigger] val(n1, q, t) == offset,
        _ => false,
    }
}

fn e_ix(a: &mut Arena, f: &SF, e: &ProjectionElem) -> (r: Option<(usize, Option<SE>)>)
    requires old(a).wf(), sf_in(old(a).ns@, *f),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some((t, ev)) ==> final(a).has(t) && opt_in(final(a).ns@, ev) && ix_is(*f, *e, final(a).ns@, t, ev),
{
    match e {
        ProjectionElem::Index(x) => {
            if *x >= f.locals.len() { return None; }
            proof { assert(sv_in(a.ns@, f.locals@[*x as int])); }
            let t = match &f.locals[*x] { SV::Int(t) => *t, _ => return None };
            Some((t, Some(SE { k: EK::Idx, a: t, b: t })))
        },
        ProjectionElem::ConstantIndex { offset, min_length: _, from_end } => {
            if *from_end { return None; }
            let t = konst(a, *offset);
            Some((t, None))
        },
        _ => None,
    }
}

/// The last step of a place, from the array `vs`: the index is inside it, with the events of `ev`.
proof fn lemma_ix(a0: Arena, a1: Arena, q: Rho, f: SF, p: Place, n: nat, vs: Seq<Val>, t: usize, ev: Option<SE>)
    requires
        ext(a0, a1), sf_in(a0.ns@, f), p.projection@.len() == n + 1, ix_is(f, p.projection@[n as int], a1.ns@, t, ev), t < a1.ns@.len(),
        places(sframe(a0.ns@, q, f), PRes::At(Loc { root: Root::Local(p.local as nat), path: seq![] }), p.projection@, n) matches Some((pr, e)) ==>
            e == Seq::<Event>::empty() && pres_val(sframe(a0.ns@, q, f), pr) == Some(Val::Arr(vs)),
    ensures
        eval_place(sframe(a0.ns@, q, f), p) matches Some((pr, e)) ==> {
            &&& val(a1.ns@, q, t) < vs.len() && e == opt_ev(a1.ns@, q, ev)
            &&& places(sframe(a0.ns@, q, f), PRes::At(Loc { root: Root::Local(p.local as nat), path: seq![] }), p.projection@, n) matches Some((p0, e0))
                && pr == extend(p0, PE::Index(val(a1.ns@, q, t) as nat))
            &&& pres_val(sframe(a0.ns@, q, f), pr) == Some(vs[val(a1.ns@, q, t) as int])
        },
{
    let fr = sframe(a0.ns@, q, f);
    let base = PRes::At(Loc { root: Root::Local(p.local as nat), path: seq![] });
    let i = val(a1.ns@, q, t);
    if let ProjectionElem::Index(x) = p.projection@[n as int] {
        assert(sv_in(a0.ns@, f.locals@[x as int]));
        lemma_local(a0.ns@, q, f, x as int);
        lemma_ext_val(a0, a1, q, t);
        assert(opt_ev(a1.ns@, q, ev) =~= seq![Event::Idx(i as u128)]);
    } else {
        assert(opt_ev(a1.ns@, q, ev) =~= Seq::<Event>::empty());
    }
    match places(fr, base, p.projection@, n) {
        Some((p0, e0)) => {
            if i < vs.len() { lemma_extend(fr, p0, PE::Index(i as nat), Val::Arr(vs)); }
            assert(e0 + opt_ev(a1.ns@, q, ev) =~= opt_ev(a1.ns@, q, ev));
        },
        None => {},
    }
}

/// `e_index` for an array held in a local: `v`, the value of the place without its last index.
pub fn e_index_val(a: &mut Arena, f: &SF, p: &Place, v: &SV) -> (r: Option<(SV, Option<SE>)>)
    requires
        old(a).wf(), sf_in(old(a).ns@, *f), indexed(*p), sv_in(old(a).ns@, *v),
        forall|q: Rho| (#[trigger] places(sframe(old(a).ns@, q, *f), PRes::At(Loc { root: Root::Local(p.local as nat), path: seq![] }), p.projection@, (p.projection@.len() - 1) as nat))
            matches Some((pr, e)) ==> e == Seq::<Event>::empty() && pres_val(sframe(old(a).ns@, q, *f), pr) == Some(sval(old(a).ns@, q, *v)),
    ensures
        final(a).wf() && ext(*old(a), *final(a)),
        r matches Some((w, ev)) ==> sv_in(final(a).ns@, w) && opt_in(final(a).ns@, ev) && forall|q: Rho|
            (#[trigger] eval_place(sframe(old(a).ns@, q, *f), *p)) matches Some((pr, e)) ==>
                e == opt_ev(final(a).ns@, q, ev) && pres_val(sframe(old(a).ns@, q, *f), pr) == Some(sval(final(a).ns@, q, w)),
{
    let ghost a0 = *a;
    let n = p.projection.len() - 1;
    let (t, ev) = match e_ix(a, f, &p.projection[n]) { Some(x) => x, None => return None };
    let ghost a1 = *a;
    proof { lemma_sval_ext(a0, a1, rho0(), *v); }
    let r = match arr_get(a, v, t) { Some(r) => r, None => { proof { lemma_ext_trans(a0, a1, *a); } return None } };
    proof {
        lemma_ext_trans(a0, a1, *a);
        lemma_ext(a1, *a);
        assert forall|q: Rho| true implies ((#[trigger] eval_place(sframe(a0.ns@, q, *f), *p)) matches Some((pr, e)) ==>
            e == opt_ev(a.ns@, q, ev) && pres_val(sframe(a0.ns@, q, *f), pr) == Some(sval(a.ns@, q, r))) by {
            let fr = sframe(a0.ns@, q, *f);
            lemma_sval_ext(a0, *a, q, *v);
            lemma_ext_val(a1, *a, q, t);
            assert(opt_ev(a.ns@, q, ev) =~= opt_ev(a1.ns@, q, ev)) by { if let Some(e) = ev { lemma_ext_val(a1, *a, q, e.a); lemma_ext_val(a1, *a, q, e.b); } }
            if eval_place(fr, *p) is Some {
                assert(places(fr, PRes::At(Loc { root: Root::Local(p.local as nat), path: seq![] }), p.projection@, n as nat) is Some);
                let vv = sval(a0.ns@, q, *v);
                assert(vv is Arr);
                lemma_ix(a0, a1, q, *f, *p, n as nat, vv->Arr_0, t, ev);
                assert(sval(a.ns@, q, *v) is Arr);
            }
        }
    }
    Some((r, ev))
}

proof fn lemma_write_push(v: Val, path: Seq<PE>, e: PE, w: Val)
    ensures write_at(v, path.push(e), w) == write_at(v, path, put(read_at(v, path), e, w)),
    decreases path.len(),
{
    reveal_with_fuel(read_at, 2);
    reveal_with_fuel(write_at, 3);
    if path.len() == 0 {
        assert(path.push(e).drop_first() =~= Seq::<PE>::empty());
    } else {
        assert(path.push(e).drop_first() =~= path.drop_first().push(e));
        lemma_write_push(get(v, path[0]), path.drop_first(), e, w);
    }
}

/// Stores the int `w` at the place `p`, an element of an array of a local under fields and variants; gives the index's event.
pub fn e_write_index(a: &mut Arena, f: &mut SF, p: &Place, w: SV) -> (r: Option<Option<SE>>)
    requires old(a).wf(), sf_in(old(a).ns@, *old(f)), sv_in(old(a).ns@, w), indexed(*p),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(ev) ==> sf_in(final(a).ns@, *final(f)) && opt_in(final(a).ns@, ev) && forall|q: Rho|
            (#[trigger] eval_place(sframe(old(a).ns@, q, *old(f)), *p)) matches Some((pr, e)) ==> (e == opt_ev(final(a).ns@, q, ev)
                && (pr matches PRes::At(l) && (store(sframe(old(a).ns@, q, *old(f)), l, sval(old(a).ns@, q, w)) matches Some(f2)
                ==> f2 == sframe(final(a).ns@, q, *final(f))))),
{
    let ghost (a0, f0) = (*a, *f);
    let x = match w { SV::Int(x) => x, _ => return None };
    if p.local >= f.locals.len() { return None; }
    let n = p.projection.len() - 1;
    let mut k: usize = 0;
    while k < n
        invariant n < p.projection@.len(), k <= n, forall|i: int| 0 <= i < k ==> pe_of(#[trigger] p.projection@[i]) is Some, *a == a0, a0.wf(), a0 == *old(a),
        decreases n - k,
    {
        if x_pe(&p.projection[k]).is_none() { return None; }
        k += 1;
    }
    let v = match e_read_to(Ghost(a.ns@), f, p, n) { Some(v) => v, None => return None };
    match v { SV::C(_) | SV::Upd(_, _, _) | SV::Arr { .. } => {}, _ => return None }
    let (t, ev) = match e_ix(a, f, &p.projection[n]) { Some(x) => x, None => return None };
    proof {
        lemma_ext(a0, *a);
        lemma_sframe_ext(a0, *a, f0);
        lemma_sval_ext(a0, *a, rho0(), v);
        assert(sv_in(a.ns@, f.locals@[p.local as int]));
    }
    let ghost gv = v;
    let nv = SV::Upd(Box::new(v), t, x);
    let y = match write_sv(&f.locals[p.local], &p.projection, 0, n, nv) { Some(y) => y, None => return None };
    f.locals.set(p.local, y);
    proof {
        assert(sv_in(a.ns@, nv));
        assert(sv_in(a.ns@, y));
        assert forall|i: int| 0 <= i < f.locals@.len() implies sv_in(a.ns@, #[trigger] f.locals@[i]) by { if i != p.local { assert(sv_in(a.ns@, f0.locals@[i])); } }
        assert forall|i: int| 0 <= i < f.slots@.len() implies sv_in(a.ns@, #[trigger] f.slots@[i]) by { assert(sv_in(a.ns@, f0.slots@[i])); }
        assert forall|q: Rho| true implies ((#[trigger] eval_place(sframe(a0.ns@, q, f0), *p)) matches Some((pr, e)) ==> (e == opt_ev(a.ns@, q, ev)
            && (pr matches PRes::At(l) && (store(sframe(a0.ns@, q, f0), l, sval(a0.ns@, q, w)) matches Some(f2) ==> f2 == sframe(a.ns@, q, *f))))) by {
            lemma_write_q(a0, *a, q, f0, *f, *p, n as nat, gv, nv, y, x, t, ev);
        }
    }
    Some(ev)
}

/// `e_write_index` under one valuation.
#[verifier::spinoff_prover]
proof fn lemma_write_q(a0: Arena, a1: Arena, q: Rho, f0: SF, f1: SF, p: Place, n: nat, v: SV, nv: SV, y: SV, x: usize, t: usize, ev: Option<SE>)
    requires
        ext(a0, a1), sf_in(a0.ns@, f0), p.projection@.len() == n + 1, plain_to(p.projection@, n as int), p.local < f0.locals@.len(),
        ix_is(f0, p.projection@[n as int], a1.ns@, t, ev), t < a1.ns@.len(), sv_in(a0.ns@, v), x < a0.ns@.len(),
        nv matches SV::Upd(b, i, z) && *b == v && i == t && z == x,
        places(sframe(a0.ns@, q, f0), PRes::At(Loc { root: Root::Local(p.local as nat), path: seq![] }), p.projection@, n) matches Some((pr, e)) ==>
            e == Seq::<Event>::empty() && pres_val(sframe(a0.ns@, q, f0), pr) == Some(sval(a0.ns@, q, v)),
        sval(a1.ns@, q, y) == write_at(sval(a1.ns@, q, f0.locals@[p.local as int]), path_of(p.projection@).subrange(0, n as int), sval(a1.ns@, q, nv)),
        f1.locals@ == f0.locals@.update(p.local as int, y), f1.slots@ == f0.slots@,
    ensures
        eval_place(sframe(a0.ns@, q, f0), p) matches Some((pr, e)) ==> (e == opt_ev(a1.ns@, q, ev)
            && (pr matches PRes::At(l) && (store(sframe(a0.ns@, q, f0), l, sval(a0.ns@, q, SV::Int(x))) matches Some(f2) ==> f2 == sframe(a1.ns@, q, f1)))),
{
    let fr = sframe(a0.ns@, q, f0);
    let base = PRes::At(Loc { root: Root::Local(p.local as nat), path: seq![] });
    if eval_place(fr, p) is Some {
        assert(places(fr, base, p.projection@, n) is Some);
        let vv = sval(a0.ns@, q, v);
        assert(vv is Arr);
        lemma_ix(a0, a1, q, f0, p, n, vv->Arr_0, t, ev);
        lemma_places_path(fr, p.local as nat, p.projection@, n);
        let path = path_of(p.projection@).take(n as int);
        assert(path =~= path_of(p.projection@).subrange(0, n as int));
        let l0 = f0.locals@[p.local as int];
        assert(sv_in(a0.ns@, l0));
        lemma_sval_ext(a0, a1, q, l0);
        lemma_sval_ext(a0, a1, q, v);
        lemma_ext_val(a0, a1, q, x);
        let v0 = sval(a0.ns@, q, l0);
        assert(root_val(fr, Root::Local(p.local as nat)) == Some(v0)) by { lemma_local(a0.ns@, q, f0, p.local as int); }
        assert(read_at(v0, path) == vv);
        let i = val(a1.ns@, q, t) as nat;
        let xv = Val::Int(val(a0.ns@, q, x) as u128);
        lemma_write_push(v0, path, PE::Index(i), xv);
        assert(sval(a1.ns@, q, nv) == put(vv, PE::Index(i), xv));
        lemma_sframe_ext(a0, a1, f0);
        assert(sframe(a1.ns@, q, f0) == fr);
        assert(svals(a1.ns@, q, f1.locals@) =~= svals(a1.ns@, q, f0.locals@).update(p.local as int, sval(a1.ns@, q, y)));
        assert(sframe(a1.ns@, q, f1).locals == fr.locals.update(p.local as int, sval(a1.ns@, q, y)));
        assert(sframe(a1.ns@, q, f1).slots == fr.slots);
    }
}

} // verus!

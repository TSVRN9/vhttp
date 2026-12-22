//! Places and operands of `tv_mir`: reads and writes of a symbolic frame, as `ctmir::sem`'s `eval_place`, `store` and
//! `eval_op` do them on the frame it means. Supported projections are `Field` and `Downcast`, `Deref` of a `Shr` on
//! reads, and a last index into a slice or array of ints read at entry; anything else is refused.
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use crate::tv_mir_rv::opt_in;
#[cfg(verus_keep_ghost)]
use crate::tv_mir_rv::opt_ev;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{get, nth, pad, put, read_at, write_at, Frame, Loc, Root, Val, PE};
use ctmir::eval_const::e_const_val;
use ctmir::eval_tab::Tabs;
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

/// `w` means what `v` does, under every valuation, and is in every arena `v` is.
pub open spec fn sv_same(v: SV, w: SV) -> bool {
    &&& forall|ns: Seq<Node>, q: Rho| #[trigger] sval(ns, q, w) == sval(ns, q, v)
    &&& forall|ns: Seq<Node>| sv_in(ns, v) ==> #[trigger] sv_in(ns, w)
}

pub fn sv_clone(v: &SV) -> (r: SV)
    ensures sv_same(*v, r),
    decreases v,
{
    match v {
        SV::Int(i) => SV::Int(*i),
        SV::C(c) => {
            let r = SV::C(cclone(c));
            assert forall|ns: Seq<Node>, q: Rho| #[trigger] sval(ns, q, r) == sval(ns, q, *v) by {}
            r
        },
        SV::Tup(vs) => {
            let r = SV::Tup(sv_clone_vec(vs));
            proof { lemma_same_agg(*v, r); }
            r
        },
        SV::Adt(k, vs) => {
            let r = SV::Adt(*k, sv_clone_vec(vs));
            proof { lemma_same_agg(*v, r); }
            r
        },
        SV::Shr(b) => {
            let x = sv_clone(&**b);
            let r = SV::Shr(Box::new(x));
            assert forall|ns: Seq<Node>, q: Rho| #[trigger] sval(ns, q, r) == sval(ns, q, *v) by { assert(sval(ns, q, x) == sval(ns, q, **b)); }
            assert forall|ns: Seq<Node>| sv_in(ns, *v) implies #[trigger] sv_in(ns, r) by { assert(sv_in(ns, x)); }
            r
        },
        SV::Free(k) => SV::Free(*k),
        SV::Wide(l, h) => SV::Wide(*l, *h),
        SV::Arr { p, n, w } => SV::Arr { p: *p, n: *n, w: *w },
        SV::Upd(b, i, t) => {
            let x = sv_clone(&**b);
            let r = SV::Upd(Box::new(x), *i, *t);
            assert forall|ns: Seq<Node>, q: Rho| #[trigger] sval(ns, q, r) == sval(ns, q, *v) by { assert(sval(ns, q, x) == sval(ns, q, **b)); }
            assert forall|ns: Seq<Node>| sv_in(ns, *v) implies #[trigger] sv_in(ns, r) by { assert(sv_in(ns, x)); }
            r
        },
        SV::Sel(c, b, d) => {
            let x = sv_clone(&**b);
            let y = sv_clone(&**d);
            let r = SV::Sel(*c, Box::new(x), Box::new(y));
            assert forall|ns: Seq<Node>, q: Rho| #[trigger] sval(ns, q, r) == sval(ns, q, *v) by {
                assert(sval(ns, q, x) == sval(ns, q, **b));
                assert(sval(ns, q, y) == sval(ns, q, **d));
            }
            assert forall|ns: Seq<Node>| sv_in(ns, *v) implies #[trigger] sv_in(ns, r) by { assert(sv_in(ns, x)); assert(sv_in(ns, y)); }
            r
        },
    }
}

pub open spec fn svs_same(v: Seq<SV>, w: Seq<SV>) -> bool {
    v.len() == w.len() && forall|i: int| 0 <= i < v.len() ==> sv_same(v[i], #[trigger] w[i])
}

proof fn lemma_same_agg(v: SV, w: SV)
    requires
        v matches SV::Tup(x) ==> w matches SV::Tup(y) && svs_same(x@, y@),
        v matches SV::Adt(k, x) ==> w matches SV::Adt(j, y) && j == k && svs_same(x@, y@),
        v is Tup || v is Adt,
    ensures sv_same(v, w),
{
    let (x, y) = match (v, w) { (SV::Tup(x), SV::Tup(y)) => (x, y), _ => (v->Adt_1, w->Adt_1) };
    assert forall|ns: Seq<Node>, q: Rho| #[trigger] sval(ns, q, w) == sval(ns, q, v) by {
        lemma_sval_agg(ns, q, v);
        lemma_sval_agg(ns, q, w);
        assert forall|i: int| 0 <= i < x@.len() implies sval(ns, q, #[trigger] y@[i]) == sval(ns, q, x@[i]) by { assert(sv_same(x@[i], y@[i])); }
        assert(svals(ns, q, y@) =~= svals(ns, q, x@));
    }
    assert forall|ns: Seq<Node>| sv_in(ns, v) implies #[trigger] sv_in(ns, w) by {
        assert forall|i: int| 0 <= i < y@.len() implies sv_in(ns, #[trigger] y@[i]) by { assert(sv_in(ns, x@[i])); assert(sv_same(x@[i], y@[i])); }
    }
}

pub fn sv_clone_vec(vs: &Vec<SV>) -> (r: Vec<SV>)
    ensures svs_same(vs@, r@),
    decreases vs,
{
    let mut r: Vec<SV> = Vec::new();
    let mut i: usize = 0;
    while i < vs.len()
        invariant i <= vs@.len(), svs_same(vs@.take(i as int), r@),
        decreases vs.len() - i,
    {
        let x = sv_clone(&vs[i]);
        r.push(x);
        i += 1;
        proof {
            assert forall|j: int| 0 <= j < i implies sv_same(vs@.take(i as int)[j], #[trigger] r@[j]) by {
                if j < i - 1 { assert(vs@.take(i - 1)[j] == vs@[j]); }
            }
        }
    }
    proof { assert(vs@.take(vs@.len() as int) =~= vs@); }
    r
}

// ---- one projection ----

/// A supported path element.
#[derive(Clone, Copy)]
pub enum SPE { Field(usize), Variant(usize) }

pub open spec fn spe(e: SPE) -> PE {
    match e { SPE::Field(i) => PE::Field(i as nat), SPE::Variant(k) => PE::Variant(k as nat) }
}

pub open spec fn pe_of(e: ProjectionElem) -> Option<SPE> {
    match e {
        ProjectionElem::Field(i, _) => Some(SPE::Field(i)),
        ProjectionElem::Downcast(k) => Some(SPE::Variant(k)),
        _ => None,
    }
}

pub fn x_pe(e: &ProjectionElem) -> (r: Option<SPE>)
    ensures r == pe_of(*e),
{
    match e {
        ProjectionElem::Field(i, _) => Some(SPE::Field(*i)),
        ProjectionElem::Downcast(k) => Some(SPE::Variant(*k)),
        _ => None,
    }
}

/// The value `get` gives, as a relation on every arena and valuation.
pub open spec fn got(v: SV, e: PE, r: SV) -> bool {
    &&& forall|ns: Seq<Node>, q: Rho| #[trigger] sval(ns, q, r) == get(sval(ns, q, v), e)
    &&& forall|ns: Seq<Node>| sv_in(ns, v) ==> #[trigger] sv_in(ns, r)
}

fn sv_unit() -> (r: SV)
    ensures forall|ns: Seq<Node>, q: Rho| #[trigger] sval(ns, q, r) == Val::Unit, forall|ns: Seq<Node>| #[trigger] sv_in(ns, r),
{
    SV::C(CVal::Unit)
}

/// Element `i` of an aggregate's parts, or `Unit` past them (`nth`).
fn sv_nth(vs: &Vec<SV>, i: usize) -> (r: SV)
    ensures
        forall|ns: Seq<Node>, q: Rho| #[trigger] sval(ns, q, r) == nth(svals(ns, q, vs@), i as nat),
        forall|ns: Seq<Node>| svs_in(ns, vs@) ==> #[trigger] sv_in(ns, r),
{
    if i < vs.len() { sv_clone(&vs[i]) } else { sv_unit() }
}

fn c_nth(vs: &Vec<CVal>, i: usize) -> (r: SV)
    ensures
        forall|ns: Seq<Node>, q: Rho| #[trigger] sval(ns, q, r) == nth(cvs(vs@), i as nat),
        forall|ns: Seq<Node>| #[trigger] sv_in(ns, r),
{
    if i < vs.len() { SV::C(cclone(&vs[i])) } else { sv_unit() }
}

pub fn get_sv(v: &SV, e: SPE) -> (r: Option<SV>)
    ensures r matches Some(w) ==> got(*v, spe(e), w),
{
    proof {
        assert forall|ns: Seq<Node>, q: Rho| true implies #[trigger] sval(ns, q, *v) == sval(ns, q, *v) by {}
        match v { SV::C(c) => lemma_cv(*c), _ => {} }
    }
    match (v, e) {
        (SV::Tup(vs), SPE::Field(i)) | (SV::Adt(_, vs), SPE::Field(i)) => {
            let r = sv_nth(vs, i);
            proof {
                assert forall|ns: Seq<Node>, q: Rho| #[trigger] sval(ns, q, r) == get(sval(ns, q, *v), spe(e)) by { lemma_sval_agg(ns, q, *v); }
            }
            Some(r)
        },
        (SV::Adt(_, vs), SPE::Variant(k)) => {
            let r = SV::Adt(k, sv_clone_vec(vs));
            proof {
                let ws = r->Adt_1;
                assert forall|ns: Seq<Node>, q: Rho| #[trigger] sval(ns, q, r) == get(sval(ns, q, *v), spe(e)) by {
                    lemma_sval_agg(ns, q, *v);
                    lemma_sval_agg(ns, q, r);
                    assert forall|i: int| 0 <= i < vs@.len() implies sval(ns, q, #[trigger] ws@[i]) == sval(ns, q, vs@[i]) by { assert(sv_same(vs@[i], ws@[i])); }
                    assert(svals(ns, q, ws@) =~= svals(ns, q, vs@));
                }
                assert forall|ns: Seq<Node>| sv_in(ns, *v) implies #[trigger] sv_in(ns, r) by {
                    assert forall|i: int| 0 <= i < ws@.len() implies sv_in(ns, #[trigger] ws@[i]) by { assert(sv_in(ns, vs@[i])); assert(sv_same(vs@[i], ws@[i])); }
                }
            }
            Some(r)
        },
        (SV::C(CVal::Tup(vs)), SPE::Field(i)) | (SV::C(CVal::Adt(_, vs)), SPE::Field(i)) => Some(c_nth(vs, i)),
        (SV::C(CVal::Adt(_, vs)), SPE::Variant(k)) => {
            let c = CVal::Adt(k, ctmir::interp_val::clone_vec(vs));
            proof { lemma_cv(c); }
            Some(SV::C(c))
        },
        _ => None,
    }
}

// ---- writes ----

/// The value `put` gives.
pub open spec fn was_put(v: SV, e: PE, w: SV, r: SV) -> bool {
    &&& forall|ns: Seq<Node>, q: Rho| #[trigger] sval(ns, q, r) == put(sval(ns, q, v), e, sval(ns, q, w))
    &&& forall|ns: Seq<Node>| sv_in(ns, v) && sv_in(ns, w) ==> #[trigger] sv_in(ns, r)
}

/// `vs` padded with `Unit` to hold index `i`, with `w` there.
fn put_at(vs: Vec<SV>, i: usize, w: SV) -> (r: Vec<SV>)
    requires i < 0x1000,
    ensures
        forall|ns: Seq<Node>, q: Rho| #[trigger] svals(ns, q, r@) == pad(svals(ns, q, vs@), (i + 1) as nat).update(i as int, sval(ns, q, w)),
        forall|ns: Seq<Node>| svs_in(ns, vs@) && sv_in(ns, w) ==> #[trigger] svs_in(ns, r@),
{
    let ghost v0 = vs@;
    let mut r = vs;
    while r.len() <= i
        invariant
            i < 0x1000, r@.len() >= v0.len(), r@.len() <= v0.len() || r@.len() <= i + 1,
            forall|ns: Seq<Node>, q: Rho| #[trigger] svals(ns, q, r@) == pad(svals(ns, q, v0), r@.len()),
            forall|ns: Seq<Node>| svs_in(ns, v0) ==> #[trigger] svs_in(ns, r@),
        decreases i + 1 - r.len(),
    {
        let ghost o = r@;
        let u = sv_unit();
        r.push(u);
        proof {
            assert forall|ns: Seq<Node>, q: Rho| #[trigger] svals(ns, q, r@) == pad(svals(ns, q, v0), r@.len()) by {
                assert(svals(ns, q, o) == pad(svals(ns, q, v0), o.len()));
                assert(svals(ns, q, r@) =~= svals(ns, q, o).push(Val::Unit));
                assert(svals(ns, q, r@) =~= pad(svals(ns, q, v0), r@.len()));
            }
            assert forall|ns: Seq<Node>| svs_in(ns, v0) implies #[trigger] svs_in(ns, r@) by {
                assert(svs_in(ns, o));
                assert forall|k: int| 0 <= k < r@.len() implies sv_in(ns, #[trigger] r@[k]) by { if k < o.len() { assert(sv_in(ns, o[k])); } }
            }
        }
    }
    let ghost mid = r@;
    r.set(i, w);
    proof {
        assert forall|ns: Seq<Node>, q: Rho| #[trigger] svals(ns, q, r@) == pad(svals(ns, q, v0), (i + 1) as nat).update(i as int, sval(ns, q, w)) by {
            assert(svals(ns, q, mid) == pad(svals(ns, q, v0), mid.len()));
            assert(pad(svals(ns, q, v0), mid.len()) =~= pad(svals(ns, q, v0), (i + 1) as nat));
            assert(svals(ns, q, r@) =~= svals(ns, q, mid).update(i as int, sval(ns, q, w)));
        }
        assert forall|ns: Seq<Node>| svs_in(ns, v0) && sv_in(ns, w) implies #[trigger] svs_in(ns, r@) by {
            assert(svs_in(ns, mid));
            assert forall|k: int| 0 <= k < r@.len() implies sv_in(ns, #[trigger] r@[k]) by { if k != i { assert(sv_in(ns, mid[k])); } }
        }
    }
    r
}

/// `v` with `w` as its field `e`; only tuples and ADTs of symbolic parts.
pub fn put_sv(v: &SV, e: SPE, w: SV) -> (r: Option<SV>)
    ensures r matches Some(x) ==> was_put(*v, spe(e), w, x),
{
    match (v, e) {
        (SV::Tup(vs), SPE::Field(i)) => {
            if i >= 0x1000 { return None; }
            let c = sv_clone_vec(vs);
            let ghost cs = c@;
            let n = put_at(c, i, w);
            let r = SV::Tup(n);
            proof { lemma_put_agg(*v, vs@, cs, i, w, r, n@); }
            Some(r)
        },
        (SV::Adt(k, vs), SPE::Field(i)) => {
            if i >= 0x1000 { return None; }
            let c = sv_clone_vec(vs);
            let ghost cs = c@;
            let n = put_at(c, i, w);
            let r = SV::Adt(*k, n);
            proof { lemma_put_agg(*v, vs@, cs, i, w, r, n@); }
            Some(r)
        },
        _ => None,
    }
}

proof fn lemma_put_agg(v: SV, vs: Seq<SV>, cs: Seq<SV>, i: usize, w: SV, r: SV, n: Seq<SV>)
    requires
        match (v, r) {
            (SV::Tup(x), SV::Tup(y)) => x@ == vs && y@ == n,
            (SV::Adt(k, x), SV::Adt(j, y)) => x@ == vs && j == k && y@ == n,
            _ => false,
        },
        svs_same(vs, cs),
        forall|ns: Seq<Node>, q: Rho| #[trigger] svals(ns, q, n) == pad(svals(ns, q, cs), (i + 1) as nat).update(i as int, sval(ns, q, w)),
        forall|ns: Seq<Node>| svs_in(ns, cs) && sv_in(ns, w) ==> #[trigger] svs_in(ns, n),
    ensures was_put(v, PE::Field(i as nat), w, r),
{
    assert forall|ns: Seq<Node>, q: Rho| #[trigger] sval(ns, q, r) == put(sval(ns, q, v), PE::Field(i as nat), sval(ns, q, w)) by {
        lemma_sval_agg(ns, q, v);
        lemma_sval_agg(ns, q, r);
        assert forall|k: int| 0 <= k < vs.len() implies sval(ns, q, #[trigger] cs[k]) == sval(ns, q, vs[k]) by { assert(sv_same(vs[k], cs[k])); }
        assert(svals(ns, q, cs) =~= svals(ns, q, vs));
    }
    assert forall|ns: Seq<Node>| sv_in(ns, v) && sv_in(ns, w) implies #[trigger] sv_in(ns, r) by {
        assert(svs_in(ns, vs)) by { assert forall|k: int| 0 <= k < vs.len() implies sv_in(ns, #[trigger] vs[k]) by {} }
        assert(svs_in(ns, cs)) by {
            assert forall|k: int| 0 <= k < cs.len() implies sv_in(ns, #[trigger] cs[k]) by { assert(sv_in(ns, vs[k])); assert(sv_same(vs[k], cs[k])); }
        }
        assert(svs_in(ns, n));
    }
}

// ---- places ----

pub open spec fn path_of(ps: Seq<ProjectionElem>) -> Seq<PE> {
    Seq::new(ps.len(), |i: int| spe(pe_of(ps[i])->Some_0))
}

pub open spec fn plain_path(ps: Seq<ProjectionElem>) -> bool { plain_to(ps, ps.len() as int) }

/// The first `n` steps are fields and variants.
pub open spec fn plain_to(ps: Seq<ProjectionElem>, n: int) -> bool { forall|i: int| 0 <= i < n ==> pe_of(#[trigger] ps[i]) is Some }

proof fn lemma_read_push(v: Val, path: Seq<PE>, e: PE)
    ensures read_at(v, path.push(e)) == get(read_at(v, path), e),
    decreases path.len(),
{
    reveal_with_fuel(read_at, 2);
    if path.len() == 0 {
        assert(path.push(e).drop_first() =~= Seq::<PE>::empty());
    } else {
        assert(path.push(e).drop_first() =~= path.drop_first().push(e));
        lemma_read_push(get(v, path[0]), path.drop_first(), e);
    }
}

pub proof fn lemma_extend(fr: Frame, p: PRes, e: PE, v: Val)
    requires pres_val(fr, p) == Some(v),
    ensures pres_val(fr, extend(p, e)) == Some(get(v, e)),
{
    match p {
        PRes::At(l) => lemma_read_push(root_val(fr, l.root)->Some_0, l.path, e),
        PRes::Snap(_) => {},
    }
}

/// Field and variant projections of a local give its location, with no events.
pub proof fn lemma_places_path(fr: Frame, local: nat, ps: Seq<ProjectionElem>, n: nat)
    requires n <= ps.len(), plain_to(ps, n as int),
    ensures
        places(fr, PRes::At(Loc { root: Root::Local(local), path: seq![] }), ps, n) matches Some((pr, e)) ==>
            e == Seq::<ctcore::sem::Event>::empty() && pr == PRes::At(Loc { root: Root::Local(local), path: path_of(ps).take(n as int) }),
    decreases n,
{
    let base = PRes::At(Loc { root: Root::Local(local), path: seq![] });
    if n == 0 {
        assert(path_of(ps).take(0) =~= Seq::<PE>::empty());
    } else {
        lemma_places_path(fr, local, ps, (n - 1) as nat);
        assert(pe_of(ps[n - 1]) is Some);
        assert(path_of(ps).take(n as int) =~= path_of(ps).take(n - 1).push(spe(pe_of(ps[n - 1])->Some_0)));
        match places(fr, base, ps, (n - 1) as nat) {
            Some((pr, e)) => {
                assert(e + Seq::<ctcore::sem::Event>::empty() =~= Seq::<ctcore::sem::Event>::empty());
            },
            None => {},
        }
    }
}

/// The value of the first `n` projections of place `p`, if each is a field, a variant or a `&` deref; no event.
pub fn e_read_to(Ghost(ns): Ghost<Seq<Node>>, f: &SF, p: &Place, n: usize) -> (r: Option<SV>)
    requires sf_in(ns, *f), n <= p.projection@.len(),
    ensures
        r matches Some(v) ==> sv_in(ns, v) && p.local < f.locals@.len() && forall|q: Rho|
            (#[trigger] places(sframe(ns, q, *f), PRes::At(Loc { root: Root::Local(p.local as nat), path: seq![] }), p.projection@, n as nat))
                matches Some((pr, e)) ==> e == Seq::<ctcore::sem::Event>::empty() && pres_val(sframe(ns, q, *f), pr) == Some(sval(ns, q, v)),
{
    if p.local >= f.locals.len() { return None; }
    let ghost base = PRes::At(Loc { root: Root::Local(p.local as nat), path: seq![] });
    let ghost ps = p.projection@;
    let mut cur = sv_clone(&f.locals[p.local]);
    proof {
        assert(sv_in(ns, f.locals@[p.local as int]));
        assert forall|q: Rho| #[trigger] pres_val(sframe(ns, q, *f), base) == Some(sval(ns, q, cur)) by {
            reveal_with_fuel(read_at, 1);
        }
    }
    let mut k: usize = 0;
    while k < n
        invariant
            n <= ps.len(), ps == p.projection@, k <= n, p.local < f.locals@.len(), sf_in(ns, *f), sv_in(ns, cur),
            base == (PRes::At(Loc { root: Root::Local(p.local as nat), path: seq![] })),
            forall|q: Rho| (#[trigger] places(sframe(ns, q, *f), base, ps, k as nat)) matches Some((pr, e)) ==>
                e == Seq::<ctcore::sem::Event>::empty() && pres_val(sframe(ns, q, *f), pr) == Some(sval(ns, q, cur)),
        decreases n - k,
    {
        let ghost old_cur = cur;
        let next = match &p.projection[k] {
            ProjectionElem::Deref => match &cur {
                SV::Shr(b) => sv_clone(&**b),
                SV::C(CVal::Shr(b)) => SV::C(cclone(&**b)),
                _ => return None,
            },
            e => match x_pe(e) {
                Some(s) => match get_sv(&cur, s) { Some(v) => v, None => return None },
                None => return None,
            },
        };
        proof {
            assert forall|q: Rho| true implies ((#[trigger] places(sframe(ns, q, *f), base, ps, (k + 1) as nat)) matches Some((pr, e)) ==>
                e == Seq::<ctcore::sem::Event>::empty() && pres_val(sframe(ns, q, *f), pr) == Some(sval(ns, q, next))) by {
                let fr = sframe(ns, q, *f);
                match places(fr, base, ps, k as nat) {
                    Some((pr, e)) => {
                        assert(pres_val(fr, pr) == Some(sval(ns, q, old_cur)));
                        assert(e + Seq::<ctcore::sem::Event>::empty() =~= Seq::<ctcore::sem::Event>::empty());
                        match ps[k as int] {
                            ProjectionElem::Deref => {
                                match old_cur { SV::C(c) => lemma_cv(c), _ => {} }
                            },
                            x => if pe_of(x) is Some { lemma_extend(fr, pr, spe(pe_of(x)->Some_0), sval(ns, q, old_cur)); },
                        }
                    },
                    None => {},
                }
            }
        }
        cur = next;
        k += 1;
    }
    Some(cur)
}

/// The value of place `p`, if every projection is supported; reading it emits no event.
pub fn e_read(Ghost(ns): Ghost<Seq<Node>>, f: &SF, p: &Place) -> (r: Option<SV>)
    requires sf_in(ns, *f),
    ensures
        r matches Some(v) ==> sv_in(ns, v) && forall|q: Rho|
            (#[trigger] eval_place(sframe(ns, q, *f), *p)) matches Some((pr, e)) ==> e == Seq::<ctcore::sem::Event>::empty()
                && pres_val(sframe(ns, q, *f), pr) == Some(sval(ns, q, v)),
{
    e_read_to(Ghost(ns), f, p, p.projection.len())
}

// ---- elements of a slice or array of ints ----

/// The place ends in an index.
pub open spec fn indexed(p: Place) -> bool {
    p.projection@.len() > 0 && (p.projection@.last() is Index || p.projection@.last() is ConstantIndex)
}

pub fn x_indexed(p: &Place) -> (r: bool)
    ensures r == indexed(*p),
{
    let n = p.projection.len();
    n > 0 && match &p.projection[n - 1] {
        ProjectionElem::Index(_) => true,
        ProjectionElem::ConstantIndex { .. } => true,
        _ => false,
    }
}

/// The term of the element at index `t` of the ints of `w` bytes at `p`: `Load(w, p + t * w)`, as the machine builds it.
pub fn e_elem(a: &mut Arena, p: usize, w: u8, t: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(p), old(a).has(t), n_ok(w),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| #[trigger] sval(final(a).ns@, q, SV::Int(r)) == elem(q, val(old(a).ns@, q, p), w, val(old(a).ns@, q, t) as int),
{
    let ghost a0 = *a;
    let off = bin_c(a, Op::Mul, t, w as u64, 4);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let addr = bin(a, Op::Add, p, off, 4);
    let ghost a2 = *a;
    let r = crate::tv_term::load(a, w, addr);
    proof {
        lemma_ext(a1, a2);
        lemma_ext(a2, *a);
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, *a);
        assert forall|q: Rho| #[trigger] sval(a.ns@, q, SV::Int(r)) == elem(q, val(a0.ns@, q, p), w, val(a0.ns@, q, t) as int) by {
            let (vp, vt) = (val(a0.ns@, q, p), val(a0.ns@, q, t));
            lemma_ext_val(a0, a1, q, p);
            assert(val(a1.ns@, q, off) == wrap(vt * w));
            assert(val(a2.ns@, q, addr) == wrap(vp + wrap(vt * w)));
            vstd::arithmetic::div_mod::lemma_add_mod_noop_right(vp as int, vt * w, 0x1_0000_0000_0000_0000);
            assert(val(a2.ns@, q, addr) == wrap(vp + vt * w));
        }
    }
    r
}

pub proof fn lemma_local(ns: Seq<Node>, q: Rho, f: SF, x: int)
    requires 0 <= x < f.locals@.len(),
    ensures root_val(sframe(ns, q, f), Root::Local(x as nat)) == Some(sval(ns, q, f.locals@[x])),
{
    reveal_with_fuel(read_at, 1);
}

/// The last step of a place: `Index` or `ConstantIndex` of the array `vs` gives element `i`, with the events `evs`.
proof fn lemma_index_step(fr: Frame, p: Place, n: nat, vs: Seq<Val>, i: nat, evs: Seq<ctcore::sem::Event>)
    requires
        p.projection@.len() == n + 1,
        places(fr, PRes::At(Loc { root: Root::Local(p.local as nat), path: seq![] }), p.projection@, n) matches Some((pr, e)) ==>
            e == Seq::<ctcore::sem::Event>::empty() && pres_val(fr, pr) == Some(Val::Arr(vs)),
        match p.projection@[n as int] {
            ProjectionElem::Index(x) => root_val(fr, Root::Local(x as nat)) == Some(Val::Int(i as u128))
                && i < 0x1_0000_0000_0000_0000 && evs == seq![ctcore::sem::Event::Idx(i as u128)],
            ProjectionElem::ConstantIndex { offset, min_length, from_end } => evs == Seq::<ctcore::sem::Event>::empty()
                && ((if from_end { 1 <= offset <= vs.len() } else { offset < vs.len() }) ==>
                    i == if from_end { vs.len() - offset } else { offset as int }),
            _ => false,
        },
    ensures
        eval_place(fr, p) matches Some((pr, e)) ==> i < vs.len() && e == evs && pres_val(fr, pr) == Some(vs[i as int]),
{
    let base = PRes::At(Loc { root: Root::Local(p.local as nat), path: seq![] });
    let ps = p.projection@;
    match places(fr, base, ps, n) {
        Some((pr, e)) => {
            if i < vs.len() { lemma_extend(fr, pr, PE::Index(i), Val::Arr(vs)); }
            assert(e + evs =~= evs);
            assert(e + Seq::<ctcore::sem::Event>::empty() =~= Seq::<ctcore::sem::Event>::empty());
        },
        None => {},
    }
}

/// The array of `SV::Arr`: its length and its elements.
proof fn lemma_arr_vs(ns: Seq<Node>, q: Rho, p: usize, n: usize, w: u8, i: u64) -> (vs: Seq<Val>)
    ensures sval(ns, q, SV::Arr { p, n, w }) == Val::Arr(vs), vs.len() == val(ns, q, n), i < vs.len() ==> vs[i as int] == elem(q, val(ns, q, p), w, i as int),
{
    sval(ns, q, SV::Arr { p, n, w })->Arr_0
}

/// The index term `t` of the last step of `p`, and its event, are what MIR has there; `len` is the array's length.
#[verifier::spinoff_prover]
proof fn lemma_index_at(a0: Arena, a1: Arena, a2: Arena, q: Rho, f: SF, p: Place, n: nat, len: u64, t: usize, ev: Option<SE>)
    requires
        ext(a0, a1), ext(a1, a2), sf_in(a0.ns@, f), t < a1.ns@.len(), p.projection@.len() == n + 1,
        match p.projection@[n as int] {
            ProjectionElem::Index(x) => x < f.locals@.len() && f.locals@[x as int] == SV::Int(t) && ev == Some(SE { k: EK::Idx, a: t, b: t }),
            ProjectionElem::ConstantIndex { offset, min_length, from_end } => ev == None::<SE> && val(a1.ns@, q, t) == if from_end { wrap(len - offset) } else { offset },
            _ => false,
        },
    ensures
        match p.projection@[n as int] {
            ProjectionElem::Index(x) => root_val(sframe(a0.ns@, q, f), Root::Local(x as nat)) == Some(Val::Int(val(a1.ns@, q, t) as u128))
                && opt_ev(a2.ns@, q, ev) == seq![ctcore::sem::Event::Idx(val(a1.ns@, q, t) as u128)],
            ProjectionElem::ConstantIndex { offset, min_length, from_end } => opt_ev(a2.ns@, q, ev) == Seq::<ctcore::sem::Event>::empty()
                && ((if from_end { 1 <= offset <= len } else { offset < len }) ==> val(a1.ns@, q, t) == if from_end { len - offset } else { offset as int }),
            _ => false,
        },
{
    let vt = val(a1.ns@, q, t);
    match p.projection@[n as int] {
        ProjectionElem::Index(x) => {
            assert(sv_in(a0.ns@, f.locals@[x as int]));
            lemma_local(a0.ns@, q, f, x as int);
            assert(vt == val(a0.ns@, q, t)) by { lemma_ext_val(a0, a1, q, t); }
            assert(val(a2.ns@, q, t) == vt) by { lemma_ext_val(a1, a2, q, t); }
            assert(opt_ev(a2.ns@, q, ev) =~= seq![ctcore::sem::Event::Idx(vt as u128)]);
        },
        ProjectionElem::ConstantIndex { offset, min_length, from_end } => {
            assert(opt_ev(a2.ns@, q, ev) =~= Seq::<ctcore::sem::Event>::empty());
            if from_end && 1 <= offset <= len { assert(wrap(len - offset) == len - offset); }
        },
        _ => {},
    }
}

/// `e_index`'s result under one valuation: `a0` the arena it was given, `a1` with the index, `a2` with the element.
#[verifier::spinoff_prover]
proof fn lemma_index_q(a0: Arena, a1: Arena, a2: Arena, q: Rho, f: SF, p: Place, n: nat, ap: usize, an: usize, w: u8, t: usize, ev: Option<SE>,
    r: usize)
    requires
        ext(a0, a1), ext(a1, a2), sf_in(a0.ns@, f), ap < a0.ns@.len(), an < a0.ns@.len(), t < a1.ns@.len(), p.projection@.len() == n + 1,
        places(sframe(a0.ns@, q, f), PRes::At(Loc { root: Root::Local(p.local as nat), path: seq![] }), p.projection@, n) matches Some((pr, e)) ==>
            e == Seq::<ctcore::sem::Event>::empty()
            && pres_val(sframe(a0.ns@, q, f), pr) == Some(sval(a0.ns@, q, SV::Arr { p: ap, n: an, w })),
        match p.projection@[n as int] {
            ProjectionElem::Index(x) => x < f.locals@.len() && f.locals@[x as int] == SV::Int(t) && ev == Some(SE { k: EK::Idx, a: t, b: t }),
            ProjectionElem::ConstantIndex { offset, min_length, from_end } => ev == None::<SE>
                && val(a1.ns@, q, t) == if from_end { wrap(val(a0.ns@, q, an) - offset) } else { offset },
            _ => false,
        },
        sval(a2.ns@, q, SV::Int(r)) == elem(q, val(a0.ns@, q, ap), w, val(a1.ns@, q, t) as int),
    ensures
        eval_place(sframe(a0.ns@, q, f), p) matches Some((pr, e)) ==>
            e == opt_ev(a2.ns@, q, ev) && pres_val(sframe(a0.ns@, q, f), pr) == Some(sval(a2.ns@, q, SV::Int(r))),
{
    hide(op_val);
    hide(places);
    hide(eval_place);
    hide(pres_val);
    hide(sframe);
    hide(root_val);
    hide(elem);
    let vt = val(a1.ns@, q, t);
    let vs = lemma_arr_vs(a0.ns@, q, ap, an, w, vt);
    lemma_index_at(a0, a1, a2, q, f, p, n, val(a0.ns@, q, an), t, ev);
    lemma_index_step(sframe(a0.ns@, q, f), p, n, vs, vt as nat, opt_ev(a2.ns@, q, ev));
}

/// A read of `(..)[i]`, `i` a local or a constant index: the element, and `Idx(i)` for a local one. The prefix must be
/// a slice or array of ints read from the memory at entry.
pub fn e_index(a: &mut Arena, f: &SF, p: &Place) -> (r: Option<(SV, Option<SE>)>)
    requires old(a).wf(), sf_in(old(a).ns@, *f), indexed(*p),
    ensures
        final(a).wf() && ext(*old(a), *final(a)),
        r matches Some((v, ev)) ==> sv_in(final(a).ns@, v) && opt_in(final(a).ns@, ev) && forall|q: Rho|
            (#[trigger] eval_place(sframe(old(a).ns@, q, *f), *p)) matches Some((pr, e)) ==>
                e == opt_ev(final(a).ns@, q, ev) && pres_val(sframe(old(a).ns@, q, *f), pr) == Some(sval(final(a).ns@, q, v)),
{
    let ghost a0 = *a;
    let n = p.projection.len() - 1;
    let v = match e_read_to(Ghost(a.ns@), f, p, n) { Some(v) => v, None => return None };
    let (ap, an, w) = match v { SV::Arr { p, n, w } => (p, n, w), _ => return crate::tv_mir_agg::e_index_val(a, f, p, &v) };
    if !(w == 1 || w == 2 || w == 4 || w == 8) { return None; }
    let (t, ev) = match &p.projection[n] {
        ProjectionElem::Index(x) => {
            if *x >= f.locals.len() { return None; }
            proof { assert(sv_in(a.ns@, f.locals@[*x as int])); }
            let t = match &f.locals[*x] { SV::Int(t) => *t, _ => return None };
            (t, Some(SE { k: EK::Idx, a: t, b: t }))
        },
        ProjectionElem::ConstantIndex { offset, min_length: _, from_end } => {
            let t = if *from_end { bin_c(a, Op::Sub, an, *offset, 4) } else { konst(a, *offset) };
            (t, None)
        },
        _ => return None,
    };
    let ghost a1 = *a;
    proof { assert(ext(a0, a1)); lemma_ext(a0, a1); }
    let r = e_elem(a, ap, w, t);
    proof {
        lemma_ext(a1, *a);
        lemma_ext_trans(a0, a1, *a);
        assert(sv_in(a.ns@, SV::Int(r)));
        assert(t < a1.ns@.len() && a1.ns@.len() <= a.ns@.len());
        assert(opt_in(a.ns@, ev));
        assert forall|q: Rho| true implies ((#[trigger] eval_place(sframe(a0.ns@, q, *f), *p)) matches Some((pr, e)) ==>
            e == opt_ev(a.ns@, q, ev) && pres_val(sframe(a0.ns@, q, *f), pr) == Some(sval(a.ns@, q, SV::Int(r)))) by {
            lemma_index_q(a0, a1, *a, q, *f, *p, n as nat, ap, an, w, t, ev, r);
        }
    }
    Some((SV::Int(r), ev))
}

/// `old` with `w` written along `ps[k..n]`.
pub fn write_sv(old_v: &SV, ps: &Vec<ProjectionElem>, k: usize, n: usize, w: SV) -> (r: Option<SV>)
    requires k <= n <= ps@.len(), plain_to(ps@, n as int),
    ensures
        r matches Some(x) ==> {
            &&& forall|ns: Seq<Node>, q: Rho| #[trigger] sval(ns, q, x) == write_at(sval(ns, q, *old_v), path_of(ps@).subrange(k as int, n as int), sval(ns, q, w))
            &&& forall|ns: Seq<Node>| sv_in(ns, *old_v) && sv_in(ns, w) ==> #[trigger] sv_in(ns, x)
        },
    decreases n - k,
{
    if k == n {
        proof { assert(path_of(ps@).subrange(k as int, n as int) =~= Seq::<PE>::empty()); }
        return Some(w);
    }
    assert(pe_of(ps@[k as int]) is Some);
    let s = match x_pe(&ps[k]) { Some(s) => s, None => return None };
    let child = match get_sv(old_v, s) { Some(c) => c, None => return None };
    let ghost w0 = w;
    let nc = match write_sv(&child, ps, k + 1, n, w) { Some(c) => c, None => return None };
    let r = match put_sv(old_v, s, nc) { Some(x) => x, None => return None };
    proof {
        let path = path_of(ps@).subrange(k as int, n as int);
        assert(path[0] == spe(s));
        assert(path.drop_first() =~= path_of(ps@).subrange(k + 1, n as int));
        assert forall|ns: Seq<Node>, q: Rho| #[trigger] sval(ns, q, r) == write_at(sval(ns, q, *old_v), path, sval(ns, q, w0)) by {
            assert(sval(ns, q, child) == get(sval(ns, q, *old_v), spe(s)));
        }
        assert forall|ns: Seq<Node>| sv_in(ns, *old_v) && sv_in(ns, w0) implies #[trigger] sv_in(ns, r) by {
            assert(sv_in(ns, child));
            assert(sv_in(ns, nc));
        }
    }
    Some(r)
}

/// Stores `w` at the place `p`, a local under fields and variants.
pub fn e_write(Ghost(ns): Ghost<Seq<Node>>, f: &mut SF, p: &Place, w: SV) -> (r: bool)
    requires sf_in(ns, *old(f)), sv_in(ns, w),
    ensures
        r ==> sf_in(ns, *final(f)) && forall|q: Rho|
            (#[trigger] eval_place(sframe(ns, q, *old(f)), *p)) matches Some((pr, e)) ==> (e == Seq::<ctcore::sem::Event>::empty()
                && (pr matches PRes::At(l) && (store(sframe(ns, q, *old(f)), l, sval(ns, q, w)) matches Some(f2)
                ==> f2 == sframe(ns, q, *final(f))))),
{
    if p.local >= f.locals.len() { return false; }
    let n = p.projection.len();
    let mut k: usize = 0;
    while k < n
        invariant n == p.projection@.len(), k <= n, forall|i: int| 0 <= i < k ==> pe_of(#[trigger] p.projection@[i]) is Some,
        decreases n - k,
    {
        if x_pe(&p.projection[k]).is_none() { return false; }
        k += 1;
    }
    let ghost f0 = *f;
    let ghost w0 = w;
    proof { assert(sv_in(ns, f.locals@[p.local as int])); }
    let x = match write_sv(&f.locals[p.local], &p.projection, 0, n, w) { Some(x) => x, None => return false };
    f.locals.set(p.local, x);
    proof {
        let path = path_of(p.projection@);
        assert(path.subrange(0, n as int) =~= path);
        assert(path.take(n as int) =~= path);
        assert(sv_in(ns, x));
        assert forall|i: int| 0 <= i < f.locals@.len() implies sv_in(ns, #[trigger] f.locals@[i]) by {
            if i != p.local { assert(sv_in(ns, f0.locals@[i])); }
        }
        assert forall|i: int| 0 <= i < f.slots@.len() implies sv_in(ns, #[trigger] f.slots@[i]) by { assert(sv_in(ns, f0.slots@[i])); }
        assert forall|q: Rho| true implies ((#[trigger] eval_place(sframe(ns, q, f0), *p)) matches Some((pr, e)) ==>
            (e == Seq::<ctcore::sem::Event>::empty() && (pr matches PRes::At(l)
                && (store(sframe(ns, q, f0), l, sval(ns, q, w0)) matches Some(f2) ==> f2 == sframe(ns, q, *f))))) by {
            lemma_places_path(sframe(ns, q, f0), p.local as nat, p.projection@, n as nat);
            assert(svals(ns, q, f.locals@) =~= svals(ns, q, f0.locals@).update(p.local as int, sval(ns, q, x)));
            assert(sframe(ns, q, *f).locals == sframe(ns, q, f0).locals.update(p.local as int, sval(ns, q, x)));
        }
    }
    true
}

// ---- operands ----

/// A constant int below 2^64, as the field of a constant is, becomes a term.
fn int_term(a: &mut Arena, v: SV) -> (r: SV)
    requires old(a).wf(), sv_in(old(a).ns@, v),
    ensures final(a).wf(), ext(*old(a), *final(a)), sv_in(final(a).ns@, r), forall|q: Rho| #[trigger] sval(final(a).ns@, q, r) == sval(old(a).ns@, q, v),
{
    if let SV::C(CVal::Int(n)) = v {
        if n <= u64::MAX as u128 {
            let t = konst(a, n as u64);
            proof { lemma_cv(CVal::Int(n)); }
            return SV::Int(t);
        }
    }
    v
}

/// An operand's value: a place read, or a constant (an int below 2^64 becomes a term). Operands emit no event.
pub fn e_op(m: &MirCrate, tb: &Tabs, a: &mut Arena, f: &SF, x: &Operand) -> (r: Option<SV>)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *f),
    ensures
        final(a).wf() && ext(*old(a), *final(a)),
        r matches Some(v) ==> sv_in(final(a).ns@, v) && forall|q: Rho|
            (#[trigger] eval_op(*m, sframe(old(a).ns@, q, *f), *x)) matches Some((w, e, k)) ==>
                e == Seq::<ctcore::sem::Event>::empty() && w == sval(final(a).ns@, q, v),
{
    let ghost a0 = *a;
    match x {
        Operand::Copy(p) | Operand::Move(p) => match e_read(Ghost(a.ns@), f, p) { Some(v) => Some(int_term(a, v)), None => None },
        Operand::Constant(c) => match e_const_val(m, tb, c) {
            Ok((v, _)) => {
                proof { lemma_cv(v); }
                match v {
                    CVal::Int(n) => if n <= u64::MAX as u128 {
                        let t = konst(a, n as u64);
                        Some(SV::Int(t))
                    } else {
                        Some(SV::C(CVal::Int(n)))
                    },
                    v => Some(SV::C(v)),
                }
            },
            Err(_) => None,
        },
        _ => None,
    }
}

} // verus!

//! Locations of a symbolic frame (docs/x86/design.md §8.5): a place under fields, variants and derefs of `&mut` is a `ctcore::sem::Loc`
//! known before the run, in a local or in the slot of a `&mut` parameter. Reads and writes at it are those of `ctmir::sem`.
use crate::tv_mir_val::{get_sv, put_sv, sv_clone, x_pe, SPE};
#[cfg(verus_keep_ghost)]
use crate::tv_mir_val::{lemma_extend, pe_of, spe, sv_same};
use crate::tv_sym::*;
use crate::tv_term::Node;
#[cfg(verus_keep_ghost)]
use crate::tv_term::Rho;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{get, put, read_at, write_at, Event, Frame, Loc, Root, Val, PE};
use ctmir::interp_val::{clone_loc, CLoc, CRoot, CVal, CPE};
#[cfg(verus_keep_ghost)]
use ctmir::interp_val::{cv, lemma_cv, loc_v, pe_v, pes, root_v};
use ctmir::mir::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem::*;
use vstd::prelude::*;

verus! {

/// A step of a location, without `Index`: an element of a symbolic array is not a value of its own.
fn step(e: &CPE) -> (r: Option<SPE>)
    ensures r matches Some(s) ==> spe(s) == pe_v(*e),
{
    match e { CPE::Field(i) => Some(SPE::Field(*i)), CPE::Variant(k) => Some(SPE::Variant(*k)), CPE::Index(_) => None }
}

/// The value the root of a location holds.
pub open spec fn root_sv(f: SF, r: CRoot) -> Option<SV> {
    match r {
        CRoot::Local(i) => if i < f.locals@.len() { Some(f.locals@[i as int]) } else { None },
        CRoot::Slot(j) => if j < f.slots@.len() { Some(f.slots@[j as int]) } else { None },
    }
}

proof fn lemma_root(ns: Seq<Node>, q: Rho, f: SF, r: CRoot)
    ensures root_val(sframe(ns, q, f), root_v(r)) == match root_sv(f, r) { Some(v) => Some(sval(ns, q, v)), None => None },
{
}

/// The value at the location `l`.
pub fn read_loc(Ghost(ns): Ghost<Seq<Node>>, f: &SF, l: &CLoc) -> (r: Option<SV>)
    requires sf_in(ns, *f),
    ensures r matches Some(v) ==> sv_in(ns, v) && forall|q: Rho| #[trigger] load(sframe(ns, q, *f), loc_v(*l)) == Some(sval(ns, q, v)),
{
    let mut cur = match &l.root {
        CRoot::Local(i) => { if *i >= f.locals.len() { return None; } proof { assert(sv_in(ns, f.locals@[*i as int])); } sv_clone(&f.locals[*i]) },
        CRoot::Slot(j) => { if *j >= f.slots.len() { return None; } proof { assert(sv_in(ns, f.slots@[*j as int])); } sv_clone(&f.slots[*j]) },
    };
    let ghost top = cur;
    let mut k: usize = 0;
    proof {
        assert forall|q: Rho| #[trigger] read_at(sval(ns, q, top), pes(l.path@).take(0)) == sval(ns, q, cur) by { reveal_with_fuel(read_at, 1); }
    }
    while k < l.path.len()
        invariant
            k <= l.path@.len(), sv_in(ns, cur),
            forall|q: Rho| #[trigger] read_at(sval(ns, q, top), pes(l.path@).take(k as int)) == sval(ns, q, cur),
        decreases l.path@.len() - k,
    {
        let ghost old_cur = cur;
        let s = match step(&l.path[k]) { Some(s) => s, None => return None };
        cur = match get_sv(&cur, s) { Some(v) => v, None => return None };
        proof {
            assert forall|q: Rho| #[trigger] read_at(sval(ns, q, top), pes(l.path@).take(k + 1)) == sval(ns, q, cur) by {
                assert(pes(l.path@).take(k + 1) =~= pes(l.path@).take(k as int).push(spe(s)));
                crate::tv_mir_val::lemma_read_push(sval(ns, q, top), pes(l.path@).take(k as int), spe(s));
                assert(read_at(sval(ns, q, top), pes(l.path@).take(k as int)) == sval(ns, q, old_cur));
                assert(sval(ns, q, cur) == get(sval(ns, q, old_cur), spe(s)));
            }
        }
        k += 1;
    }
    proof {
        assert(pes(l.path@).take(k as int) =~= pes(l.path@));
        assert forall|q: Rho| #[trigger] load(sframe(ns, q, *f), loc_v(*l)) == Some(sval(ns, q, cur)) by {
            lemma_root(ns, q, *f, l.root);
            let v = root_sv(*f, l.root)->Some_0;
            assert(sv_same(v, top));
            assert(sval(ns, q, top) == sval(ns, q, v));
            assert(read_at(sval(ns, q, top), pes(l.path@).take(k as int)) == sval(ns, q, cur));
        }
    }
    Some(cur)
}

/// Where the first `n` projections of `p` lead, if to a location; no event.
pub open spec fn led(ns: Seq<Node>, f: SF, p: Place, n: nat, l: CLoc) -> bool {
    forall|q: Rho| (#[trigger] places(sframe(ns, q, f), PRes::At(Loc { root: Root::Local(p.local as nat), path: seq![] }), p.projection@, n)) matches Some((pr, e))
        ==> e == Seq::<Event>::empty() && pr == PRes::At(loc_v(l))
}

/// The location the first `n` projections of `p` lead to.
pub fn x_loc(Ghost(ns): Ghost<Seq<Node>>, f: &SF, p: &Place, n: usize) -> (r: Option<CLoc>)
    requires sf_in(ns, *f), n <= p.projection@.len(),
    ensures r matches Some(l) ==> led(ns, *f, *p, n as nat, l),
{
    let ghost base = PRes::At(Loc { root: Root::Local(p.local as nat), path: seq![] });
    let ghost ps = p.projection@;
    let mut cur = CLoc { root: CRoot::Local(p.local), path: Vec::new() };
    let mut k: usize = 0;
    proof { assert(pes(cur.path@) =~= Seq::<PE>::empty()); }
    while k < n
        invariant n <= ps.len(), ps == p.projection@, k <= n, sf_in(ns, *f), led(ns, *f, *p, k as nat, cur), base == (PRes::At(Loc { root: Root::Local(p.local as nat), path: seq![] })),
        decreases n - k,
    {
        let ghost old_cur = cur;
        if let ProjectionElem::Deref = &p.projection[k] {
            let l = match read_loc(Ghost(ns), f, &cur) { Some(SV::C(CVal::Mut(l))) => l, _ => return None };
            proof {
                assert forall|q: Rho| (#[trigger] places(sframe(ns, q, *f), base, ps, (k + 1) as nat)) matches Some((pr, e))
                    ==> e == Seq::<Event>::empty() && pr == PRes::At(loc_v(l)) by {
                    let fr = sframe(ns, q, *f);
                    lemma_cv(CVal::Mut(l));
                    assert(load(fr, loc_v(old_cur)) == Some(sval(ns, q, SV::C(CVal::Mut(l)))));
                    if let Some((pr, e)) = places(fr, base, ps, k as nat) { assert(e + Seq::<Event>::empty() =~= Seq::<Event>::empty()); }
                }
            }
            cur = l;
        } else {
            let s = match x_pe(&p.projection[k]) { Some(s) => s, None => return None };
            let CLoc { root, path } = cur;
            let mut path = path;
            path.push(match s { SPE::Field(i) => CPE::Field(i), SPE::Variant(v) => CPE::Variant(v) });
            cur = CLoc { root, path };
            proof {
                assert(pes(cur.path@) =~= pes(old_cur.path@).push(spe(s)));
                assert forall|q: Rho| (#[trigger] places(sframe(ns, q, *f), base, ps, (k + 1) as nat)) matches Some((pr, e))
                    ==> e == Seq::<Event>::empty() && pr == PRes::At(loc_v(cur)) by {
                    let fr = sframe(ns, q, *f);
                    if let Some((pr, e)) = places(fr, base, ps, k as nat) { assert(e + Seq::<Event>::empty() =~= Seq::<Event>::empty()); }
                }
            }
        }
        k += 1;
    }
    Some(cur)
}

/// `old_v` with `w` written along `path[k..]`.
fn write_path(old_v: &SV, path: &Vec<CPE>, k: usize, w: SV) -> (r: Option<SV>)
    requires k <= path@.len(),
    ensures
        r matches Some(x) ==> {
            &&& forall|ns: Seq<Node>, q: Rho| #[trigger] sval(ns, q, x) == write_at(sval(ns, q, *old_v), pes(path@).skip(k as int), sval(ns, q, w))
            &&& forall|ns: Seq<Node>| sv_in(ns, *old_v) && sv_in(ns, w) ==> #[trigger] sv_in(ns, x)
        },
    decreases path@.len() - k,
{
    if k == path.len() {
        proof { assert(pes(path@).skip(k as int) =~= Seq::<PE>::empty()); }
        return Some(w);
    }
    let s = match step(&path[k]) { Some(s) => s, None => return None };
    let child = match get_sv(old_v, s) { Some(c) => c, None => return None };
    let ghost w0 = w;
    let nc = match write_path(&child, path, k + 1, w) { Some(c) => c, None => return None };
    let r = match put_sv(old_v, s, nc) { Some(x) => x, None => return None };
    proof {
        let tail = pes(path@).skip(k as int);
        assert(tail[0] == spe(s));
        assert(tail.drop_first() =~= pes(path@).skip(k + 1));
        assert forall|ns: Seq<Node>, q: Rho| #[trigger] sval(ns, q, r) == write_at(sval(ns, q, *old_v), tail, sval(ns, q, w0)) by {
            assert(sval(ns, q, child) == get(sval(ns, q, *old_v), spe(s)));
        }
        assert forall|ns: Seq<Node>| sv_in(ns, *old_v) && sv_in(ns, w0) implies #[trigger] sv_in(ns, r) by {
            assert(sv_in(ns, child));
            assert(sv_in(ns, nc));
        }
    }
    Some(r)
}

/// Stores `w` at the location `l`.
pub fn write_loc(Ghost(ns): Ghost<Seq<Node>>, f: &mut SF, l: &CLoc, w: SV) -> (r: bool)
    requires sf_in(ns, *old(f)), sv_in(ns, w),
    ensures r ==> sf_in(ns, *final(f)) && forall|q: Rho| #[trigger] store(sframe(ns, q, *old(f)), loc_v(*l), sval(ns, q, w)) == Some(sframe(ns, q, *final(f))),
{
    let ghost (f0, w0) = (*f, w);
    proof { assert(pes(l.path@).skip(0) =~= pes(l.path@)); }
    match &l.root {
        CRoot::Local(i) => {
            if *i >= f.locals.len() { return false; }
            proof { assert(sv_in(ns, f.locals@[*i as int])); }
            let x = match write_path(&f.locals[*i], &l.path, 0, w) { Some(x) => x, None => return false };
            f.locals.set(*i, x);
            proof {
                assert forall|k: int| 0 <= k < f.locals@.len() implies sv_in(ns, #[trigger] f.locals@[k]) by { if k != *i { assert(sv_in(ns, f0.locals@[k])); } }
                assert forall|k: int| 0 <= k < f.slots@.len() implies sv_in(ns, #[trigger] f.slots@[k]) by { assert(sv_in(ns, f0.slots@[k])); }
                assert forall|q: Rho| #[trigger] store(sframe(ns, q, f0), loc_v(*l), sval(ns, q, w0)) == Some(sframe(ns, q, *f)) by {
                    assert(svals(ns, q, f.locals@) =~= svals(ns, q, f0.locals@).update(*i as int, sval(ns, q, x)));
                }
            }
        },
        CRoot::Slot(j) => {
            if *j >= f.slots.len() { return false; }
            proof { assert(sv_in(ns, f.slots@[*j as int])); }
            let x = match write_path(&f.slots[*j], &l.path, 0, w) { Some(x) => x, None => return false };
            f.slots.set(*j, x);
            proof {
                assert forall|k: int| 0 <= k < f.slots@.len() implies sv_in(ns, #[trigger] f.slots@[k]) by { if k != *j { assert(sv_in(ns, f0.slots@[k])); } }
                assert forall|k: int| 0 <= k < f.locals@.len() implies sv_in(ns, #[trigger] f.locals@[k]) by { assert(sv_in(ns, f0.locals@[k])); }
                assert forall|q: Rho| #[trigger] store(sframe(ns, q, f0), loc_v(*l), sval(ns, q, w0)) == Some(sframe(ns, q, *f)) by {
                    assert(svals(ns, q, f.slots@) =~= svals(ns, q, f0.slots@).update(*j as int, sval(ns, q, x)));
                }
            }
        },
    }
    true
}

/// `&mut p`: its location.
pub fn e_mut_ref(Ghost(ns): Ghost<Seq<Node>>, f: &SF, p: &Place) -> (r: Option<SV>)
    requires sf_in(ns, *f),
    ensures
        r matches Some(v) ==> (forall|n2: Seq<Node>| #[trigger] sv_in(n2, v)) && forall|q: Rho|
            (#[trigger] eval_place(sframe(ns, q, *f), *p)) matches Some((PRes::At(l), e)) ==> e == Seq::<Event>::empty() && forall|n2: Seq<Node>| #[trigger] sval(n2, q, v) == Val::Mut(l),
{
    let l = match x_loc(Ghost(ns), f, p, p.projection.len()) { Some(l) => l, None => return None };
    let v = CVal::Mut(l);
    proof { lemma_cv(v); }
    Some(SV::C(v))
}

} // verus!

//! The deep tables' exec (CT-PROVE9 S2): paths. A place's typed steps (`x_dfull`), apartness of two paths (`x_ddisj`),
//! prefixes and `Deref` tests, each equal to its spec in `taint_deep`.
#[allow(unused_imports)]
use crate::look::*;
use crate::mir::*;
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[allow(unused_imports)]
use crate::taint::*;
use crate::taint_deep::*;
use crate::taint_x::x_tproj_ty;
use vstd::prelude::*;

verus! {

/// Two steps are equal.
pub fn x_step_eq(a: &DStep, b: &DStep) -> (r: bool)
    ensures r == (*a == *b),
{
    match (a, b) {
        (DStep::Deref, DStep::Deref) => true,
        (DStep::Field(u, f), DStep::Field(w, g)) => *u == *w && *f == *g,
        (DStep::Var(v), DStep::Var(w)) => *v == *w,
        _ => false,
    }
}

pub fn x_step_copy(a: &DStep) -> (r: DStep)
    ensures r == *a,
{
    match a { DStep::Deref => DStep::Deref, DStep::Field(u, f) => DStep::Field(*u, *f), DStep::Var(v) => DStep::Var(*v) }
}

/// A copy of a path.
pub fn x_path_copy(a: &Vec<DStep>) -> (r: Vec<DStep>)
    ensures r@ == a@,
{
    let mut r: Vec<DStep> = Vec::new();
    let mut k: usize = 0;
    while k < a.len()
        invariant k <= a@.len(), r@ == a@.take(k as int),
        decreases a.len() - k,
    {
        r.push(x_step_copy(&a[k]));
        proof { assert(a@.take(k as int + 1) == a@.take(k as int).push(a@[k as int])); }
        k += 1;
    }
    proof { assert(a@.take(a@.len() as int) == a@); }
    r
}

// ------------------------------------------------------------------ a place's steps

/// The `n`-th step's own condition in `dok`.
pub open spec fn dok_step(m: MirCrate, t: Ty, ps: Seq<ProjectionElem>, n: nat) -> bool {
    match ps[n as int] {
        ProjectionElem::Field(_, _) => ttys_along(m, t, ps, n) is Some,
        ProjectionElem::Unknown(_) => false,
        _ => true,
    }
}

/// Place `p`'s steps uncut (`dfull`), and whether every projection is one the mirror knows (`dok`).
pub fn x_dfull(m: &MirCrate, b: &Body, p: &Place) -> (r: (Vec<DStep>, bool))
    ensures
        r.0@ == dfull(*m, *b, *p),
        r.1 == (p.local < b.locals@.len() && dok(*m, b.locals@[p.local as int].ty, p.projection@, p.projection@.len())),
{
    if p.local >= b.locals.len() { return (Vec::new(), false); }
    let t = b.locals[p.local].ty;
    let ps = &p.projection;
    let n = ps.len();
    let mut acc: Vec<DStep> = Vec::new();
    let mut ok = true;
    let mut u: Option<Ty> = Some(t);
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n, n == ps@.len(), t == b.locals@[p.local as int].ty, ps@ == p.projection@,
            ok == dok(*m, t, ps@, k as nat), acc@ == dsteps(*m, t, ps@, k as nat), u == ttys_along(*m, t, ps@, k as nat),
        decreases n - k,
    {
        let e = &ps[k];
        let st: bool = match e {
            ProjectionElem::Field(_, _) => u.is_some(),
            ProjectionElem::Unknown(_) => false,
            _ => true,
        };
        let ok2 = ok && st;
        proof {
            assert(dok(*m, t, ps@, (k + 1) as nat) == (dok(*m, t, ps@, k as nat) && dok_step(*m, t, ps@, k as nat)));
            assert(ok2 == dok(*m, t, ps@, (k + 1) as nat));
        }
        if ok2 {
            match e {
                ProjectionElem::Deref => acc.push(DStep::Deref),
                ProjectionElem::Field(f, _) => { match u { Some(w) => acc.push(DStep::Field(w, *f)), None => {} } },
                ProjectionElem::Downcast(v) => acc.push(DStep::Var(*v)),
                _ => {},
            }
        }
        proof {
            assert(dsteps(*m, t, ps@, (k + 1) as nat) == if !dok(*m, t, ps@, (k + 1) as nat) { dsteps(*m, t, ps@, k as nat) } else {
                match ps@[k as int] {
                    ProjectionElem::Deref => dsteps(*m, t, ps@, k as nat).push(DStep::Deref),
                    ProjectionElem::Field(f, _) => match ttys_along(*m, t, ps@, k as nat) {
                        Some(w) => dsteps(*m, t, ps@, k as nat).push(DStep::Field(w, f)),
                        None => dsteps(*m, t, ps@, k as nat),
                    },
                    ProjectionElem::Downcast(v) => dsteps(*m, t, ps@, k as nat).push(DStep::Var(v)),
                    _ => dsteps(*m, t, ps@, k as nat),
                }
            });
        }
        u = match u { Some(w) => x_tproj_ty(m, w, e), None => None };
        ok = ok2;
        k += 1;
    }
    (acc, ok)
}

/// Place `p`'s path (`dpath`) and whether it lost steps (`dtrunc`).
pub fn x_dpath(m: &MirCrate, b: &Body, p: &Place) -> (r: (Vec<DStep>, bool))
    ensures r.0@ == dpath(*m, *b, *p), r.1 == dtrunc(*m, *b, *p),
{
    let (mut s, ok) = x_dfull(m, b, p);
    let long = s.len() > 24;
    if long { s.truncate(24); }
    (s, !ok || long)
}

// ------------------------------------------------------------------ apartness

pub fn x_fdisj(m: &MirCrate, u: Ty) -> (r: bool)
    ensures r == fdisj(*m, u),
{
    match x_rigid(m, u) {
        Some(RigidTy::Tuple(_)) => true,
        Some(RigidTy::Adt(_, _)) => match x_adt_row(m, u) {
            Some(a) => matches!(a.kind, AdtKind::Struct | AdtKind::Enum),
            None => false,
        },
        _ => false,
    }
}

/// The index of the first step where two paths differ, or the shorter length.
pub fn x_first_diff(a: &Vec<DStep>, b: &Vec<DStep>) -> (r: usize)
    ensures
        r <= a@.len() && r <= b@.len(), a@.take(r as int) == b@.take(r as int),
        r < a@.len() && r < b@.len() ==> a@[r as int] != b@[r as int],
{
    let mut k: usize = 0;
    while k < a.len() && k < b.len() && x_step_eq(&a[k], &b[k])
        invariant k <= a@.len() && k <= b@.len(), a@.take(k as int) == b@.take(k as int),
        decreases a.len() - k,
    {
        proof { assert(a@.take(k as int + 1) == a@.take(k as int).push(a@[k as int])); assert(b@.take(k as int + 1) == b@.take(k as int).push(b@[k as int])); }
        k += 1;
    }
    k
}

/// `ddisj`: the paths part at their first difference, in two fields of one struct, tuple or enum type.
pub fn x_ddisj(m: &MirCrate, a: &Vec<DStep>, b: &Vec<DStep>) -> (r: bool)
    ensures r == ddisj(*m, a@, b@),
{
    let d = x_first_diff(a, b);
    let r = if d < a.len() && d < b.len() {
        match (&a[d], &b[d]) {
            (DStep::Field(u, f), DStep::Field(w, g)) => *u == *w && *f != *g && x_fdisj(m, *u),
            _ => false,
        }
    } else { false };
    proof {
        if r { assert(fsep(*m, a@[d as int], b@[d as int])); }
        else {
            assert forall|j: int| 0 <= j < a@.len() && j < b@.len() && a@.take(j) == b@.take(j) implies !#[trigger] fsep(*m, a@[j], b@[j]) by {
                if j < d {
                    assert(a@.take(d as int)[j] == a@[j]); assert(b@.take(d as int)[j] == b@[j]);
                } else if j > d {
                    assert(a@.take(j)[d as int] == a@[d as int]); assert(b@.take(j)[d as int] == b@[d as int]);
                }
            }
        }
    }
    r
}

/// `a` is a prefix of `b`.
pub fn x_dpre(a: &Vec<DStep>, b: &Vec<DStep>) -> (r: bool)
    ensures r == dpre(a@, b@),
{
    let d = x_first_diff(a, b);
    let r = d == a.len();
    proof {
        if r { assert(a@.take(a@.len() as int) == a@); }
        if !r && a@.len() <= b@.len() {
            assert(d < a@.len());
            assert(b@.take(a@.len() as int)[d as int] == b@[d as int]);
        }
    }
    r
}

/// `a` from step `from` on has a `Deref`.
pub fn x_has_deref_from(a: &Vec<DStep>, from: usize) -> (r: bool)
    requires from <= a@.len(),
    ensures r == has_deref(a@.skip(from as int)),
{
    let mut k = from;
    while k < a.len()
        invariant from <= k <= a@.len(), forall|j: int| from <= j < k ==> a@[j] != DStep::Deref,
        decreases a.len() - k,
    {
        if matches!(a[k], DStep::Deref) {
            proof { assert(a@.skip(from as int)[k - from] == DStep::Deref); }
            return true;
        }
        k += 1;
    }
    proof {
        assert forall|j: int| 0 <= j < a@.skip(from as int).len() implies a@.skip(from as int)[j] != DStep::Deref by {
            assert(a@.skip(from as int)[j] == a@[j + from]);
        }
    }
    false
}

} // verus!

verus! {

// ------------------------------------------------------------------ facts and nodes

pub fn x_dk_copy(k: &DK) -> (r: DK)
    ensures r == *k,
{
    match k { DK::O => DK::O, DK::N => DK::N, DK::Z => DK::Z, DK::I => DK::I, DK::K => DK::K, DK::M => DK::M, DK::A => DK::A, DK::C => DK::C, DK::X => DK::X }
}

pub fn x_dk_eq(a: &DK, b: &DK) -> (r: bool)
    ensures r == (*a == *b),
{
    match (a, b) {
        (DK::O, DK::O) | (DK::N, DK::N) | (DK::Z, DK::Z) | (DK::I, DK::I) | (DK::K, DK::K) | (DK::M, DK::M)
        | (DK::A, DK::A) | (DK::C, DK::C) | (DK::X, DK::X) => true,
        _ => false,
    }
}

pub fn x_dsk(k: &DK) -> (r: bool)
    ensures r == dsk(*k),
{
    matches!(k, DK::O | DK::N | DK::Z | DK::I | DK::K | DK::M)
}

/// One fact: a secrecy fact of kind `k` at path `p` (from the secret), or a link of kind `k` at `p` to location
/// `(l, lp)` (its source's kind `lk`).
pub struct XFact { pub p: Vec<DStep>, pub k: DK, pub l: usize, pub lp: Vec<DStep>, pub lk: DK }

pub open spec fn xf_view(x: XFact) -> DF {
    DF { p: x.p@, k: x.k, l: if dsk(x.k) { dsrc() } else { DL { src: false, l: x.l as nat, p: x.lp@, k: x.lk } } }
}

/// The facts of a list.
pub open spec fn xs_view(v: Seq<XFact>) -> ISet<DF> {
    ISet::new(|g: DF| exists|i: int| 0 <= i < v.len() && xf_view(#[trigger] v[i]) == g)
}

/// Every path of the list is cut.
pub open spec fn xs_wf(v: Seq<XFact>) -> bool {
    forall|i: int| 0 <= i < v.len() ==> (#[trigger] v[i]).p@.len() <= dlim() && v[i].lp@.len() <= dlim()
}

pub fn x_fact_copy(x: &XFact) -> (r: XFact)
    ensures r.p@ == x.p@, r.k == x.k, r.l == x.l, r.lp@ == x.lp@, r.lk == x.lk, xf_view(r) == xf_view(*x),
{
    XFact { p: x_path_copy(&x.p), k: x_dk_copy(&x.k), l: x.l, lp: x_path_copy(&x.lp), lk: x_dk_copy(&x.lk) }
}

/// `dheld`: the list holds the fact (a secrecy fact at its path or a prefix).
pub fn x_held(n: &Vec<XFact>, g: &XFact) -> (r: bool)
    ensures r == dheld(xs_view(n@), xf_view(*g)),
{
    let sk = x_dsk(&g.k);
    let mut i: usize = 0;
    while i < n.len()
        invariant
            i <= n@.len(), sk == dsk(g.k),
            forall|q: int| 0 <= q < i ==> !(if sk { (#[trigger] n@[q]).k == g.k && dpre(n@[q].p@, g.p@) } else { xf_view(n@[q]) == xf_view(*g) }),
        decreases n.len() - i,
    {
        let x = &n[i];
        let hit = if sk { x_dk_eq(&x.k, &g.k) && x_dpre(&x.p, &g.p) }
            else { x_dk_eq(&x.k, &g.k) && x.l == g.l && x_step_vec_eq(&x.p, &g.p) && x_step_vec_eq(&x.lp, &g.lp) && x_dk_eq(&x.lk, &g.lk) };
        if hit {
            proof {
                if sk {
                    let j = x.p@.len() as int;
                    assert(xf_view(n@[i as int]) == DF { p: g.p@.take(j), k: g.k, l: xf_view(*g).l });
                    assert(xs_view(n@).contains(DF { p: g.p@.take(j), k: g.k, l: xf_view(*g).l }));
                } else {
                    assert(xs_view(n@).contains(xf_view(*g)));
                }
            }
            return true;
        }
        proof {
            if !sk { assert(xf_view(n@[i as int]) == xf_view(*g) ==> x.p@ == g.p@ && x.lp@ == g.lp@ && x.l == g.l && x.lk == g.lk); }
        }
        i += 1;
    }
    proof {
        if sk {
            assert forall|j: int| 0 <= j <= xf_view(*g).p.len() implies !#[trigger] xs_view(n@).contains(DF { p: xf_view(*g).p.take(j), k: g.k, l: xf_view(*g).l }) by {
                if xs_view(n@).contains(DF { p: xf_view(*g).p.take(j), k: g.k, l: xf_view(*g).l }) {
                    let q = choose|q: int| 0 <= q < n@.len() && xf_view(#[trigger] n@[q]) == DF { p: g.p@.take(j), k: g.k, l: xf_view(*g).l };
                    assert(n@[q].p@ == g.p@.take(j));
                    assert(dpre(n@[q].p@, g.p@));
                }
            }
        } else {
            if xs_view(n@).contains(xf_view(*g)) {
                let q = choose|q: int| 0 <= q < n@.len() && xf_view(#[trigger] n@[q]) == xf_view(*g);
            }
        }
    }
    false
}

/// Two paths are equal.
pub fn x_step_vec_eq(a: &Vec<DStep>, b: &Vec<DStep>) -> (r: bool)
    ensures r == (a@ == b@),
{
    if a.len() != b.len() { return false; }
    let d = x_first_diff(a, b);
    proof {
        if d == a@.len() { assert(a@.take(d as int) == a@); assert(b@.take(d as int) == b@); }
    }
    d == a.len()
}

/// Add fact `g` to the list unless it is held; `ch` records a change.
pub fn x_add(n: &mut Vec<XFact>, g: XFact, ch: &mut bool)
    requires xs_wf(old(n)@), g.p@.len() <= dlim(), g.lp@.len() <= dlim(),
    ensures
        xs_wf(final(n)@), dheld(xs_view(final(n)@), xf_view(g)),
        *final(ch) == (*old(ch) || final(n)@ != old(n)@),
        final(n)@ == old(n)@ || final(n)@ == old(n)@.push(g),
{
    if x_held(n, &g) { return; }
    let ghost gv = xf_view(g);
    n.push(g);
    proof {
        assert(n@[n@.len() - 1] == g);
        assert(xs_view(n@).contains(gv));
        if dsk(gv.k) { assert(gv.p.take(gv.p.len() as int) == gv.p); }
        assert(n@.len() == old(n)@.len() + 1);
    }
    *ch = true;
}

} // verus!

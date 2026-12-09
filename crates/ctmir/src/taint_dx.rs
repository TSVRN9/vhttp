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
#[allow(unused_imports)]
use crate::taint_kind::*;
use crate::taint_x::{x_tproj_ty, x_tplace_ty};
use crate::taint_len::x_len_place;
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
    match k { DK::O => DK::O, DK::N => DK::N, DK::Z => DK::Z, DK::I => DK::I, DK::K => DK::K, DK::M => DK::M, DK::A => DK::A, DK::C => DK::C, DK::X => DK::X, DK::Y => DK::Y }
}

pub fn x_dk_eq(a: &DK, b: &DK) -> (r: bool)
    ensures r == (*a == *b),
{
    match (a, b) {
        (DK::O, DK::O) | (DK::N, DK::N) | (DK::Z, DK::Z) | (DK::I, DK::I) | (DK::K, DK::K) | (DK::M, DK::M)
        | (DK::A, DK::A) | (DK::C, DK::C) | (DK::X, DK::X) | (DK::Y, DK::Y) => true,
        _ => false,
    }
}

pub fn x_dik(k: &DK) -> (r: bool)
    ensures r == dik(*k),
{
    matches!(k, DK::O | DK::N | DK::Z | DK::I | DK::K)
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
            forall|q: int| 0 <= q < i ==> !(if sk { (#[trigger] n@[q]).k == g.k && dpre(n@[q].p@, g.p@) } else {
                xf_view(n@[q]) == xf_view(*g) || dcover(xf_view(n@[q]), xf_view(*g)) }),
        decreases n.len() - i,
    {
        let x = &n[i];
        let hit = if sk { x_dk_eq(&x.k, &g.k) && x_dpre(&x.p, &g.p) }
            else { (x_dk_eq(&x.k, &g.k) && x.l == g.l && x_step_vec_eq(&x.p, &g.p) && x_step_vec_eq(&x.lp, &g.lp) && x_dk_eq(&x.lk, &g.lk))
                || (matches!(x.k, DK::Y) && x.l == g.l && x_dpre(&x.p, &g.p) && x_dpre(&x.lp, &g.lp)) };
        if hit {
            proof {
                if sk {
                    let j = x.p@.len() as int;
                    assert(xf_view(n@[i as int]) == DF { p: g.p@.take(j), k: g.k, l: xf_view(*g).l });
                    assert(xs_view(n@).contains(DF { p: g.p@.take(j), k: g.k, l: xf_view(*g).l }));
                } else if xf_view(n@[i as int]) == xf_view(*g) {
                    assert(xs_view(n@).contains(xf_view(*g)));
                } else {
                    assert(dcover(xf_view(n@[i as int]), xf_view(*g)));
                    assert(xs_view(n@).contains(xf_view(n@[i as int])));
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
            assert forall|e: DF| #[trigger] xs_view(n@).contains(e) implies !dcover(e, xf_view(*g)) by {
                let q = choose|q: int| 0 <= q < n@.len() && xf_view(#[trigger] n@[q]) == e;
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

verus! {

// ------------------------------------------------------------------ path prefixes of bounded length

/// The first difference of `a.take(na)` and `b.take(nb)`.
pub fn x_first_diff_n(a: &Vec<DStep>, na: usize, b: &Vec<DStep>, nb: usize) -> (r: usize)
    requires na <= a@.len(), nb <= b@.len(),
    ensures
        r <= na && r <= nb, a@.take(na as int).take(r as int) == b@.take(nb as int).take(r as int),
        r < na && r < nb ==> a@[r as int] != b@[r as int],
{
    let mut k: usize = 0;
    while k < na && k < nb && x_step_eq(&a[k], &b[k])
        invariant k <= na && k <= nb, na <= a@.len(), nb <= b@.len(), a@.take(na as int).take(k as int) == b@.take(nb as int).take(k as int),
        decreases na - k,
    {
        proof {
            assert(a@.take(na as int).take(k as int + 1) == a@.take(na as int).take(k as int).push(a@[k as int]));
            assert(b@.take(nb as int).take(k as int + 1) == b@.take(nb as int).take(k as int).push(b@[k as int]));
        }
        k += 1;
    }
    k
}

/// `ddisj(a.take(na), b.take(nb))`.
pub fn x_ddisj_n(m: &MirCrate, a: &Vec<DStep>, na: usize, b: &Vec<DStep>, nb: usize) -> (r: bool)
    requires na <= a@.len(), nb <= b@.len(),
    ensures r == ddisj(*m, a@.take(na as int), b@.take(nb as int)),
{
    let ghost x = a@.take(na as int);
    let ghost y = b@.take(nb as int);
    let d = x_first_diff_n(a, na, b, nb);
    let r = if d < na && d < nb {
        match (&a[d], &b[d]) {
            (DStep::Field(u, f), DStep::Field(w, g)) => *u == *w && *f != *g && x_fdisj(m, *u),
            _ => false,
        }
    } else { false };
    proof {
        if r { assert(x[d as int] == a@[d as int]); assert(y[d as int] == b@[d as int]); assert(fsep(*m, x[d as int], y[d as int])); }
        else {
            assert forall|j: int| 0 <= j < x.len() && j < y.len() && x.take(j) == y.take(j) implies !#[trigger] fsep(*m, x[j], y[j]) by {
                if j < d {
                    assert(x.take(d as int)[j] == x[j]); assert(y.take(d as int)[j] == y[j]);
                } else if j > d {
                    assert(x.take(j)[d as int] == x[d as int]); assert(y.take(j)[d as int] == y[d as int]);
                } else {
                    assert(x[j] == a@[j]); assert(y[j] == b@[j]);
                }
            }
        }
    }
    r
}

/// `dpre(a.take(na), b.take(nb))`.
pub fn x_dpre_n(a: &Vec<DStep>, na: usize, b: &Vec<DStep>, nb: usize) -> (r: bool)
    requires na <= a@.len(), nb <= b@.len(),
    ensures r == dpre(a@.take(na as int), b@.take(nb as int)),
{
    let ghost x = a@.take(na as int);
    let ghost y = b@.take(nb as int);
    let d = x_first_diff_n(a, na, b, nb);
    let r = d == na;
    proof {
        if r { assert(x.take(na as int) == x); }
        if !r && x.len() <= y.len() {
            assert(d < x.len());
            assert(y.take(x.len() as int)[d as int] == y[d as int]);
            assert(x[d as int] == a@[d as int]); assert(y[d as int] == b@[d as int]);
            assert(x.take(d as int + 1)[d as int] == x[d as int]);
            assert(x[d as int] != y.take(x.len() as int)[d as int]);
        }
    }
    r
}

// ------------------------------------------------------------------ an instance's nodes

pub open spec fn xt_view(t: Seq<Vec<XFact>>) -> Seq<ISet<DF>> { Seq::new(t.len(), |l: int| xs_view(t[l]@)) }

pub open spec fn xt_wf(t: Seq<Vec<XFact>>) -> bool { forall|l: int| 0 <= l < t.len() ==> xs_wf((#[trigger] t[l])@) }

/// Node `z` has a fact of kind `O`, `N`, `Z` or `I` on its own bytes.
pub fn x_own_bits(t: &Vec<Vec<XFact>>, z: usize) -> (r: bool)
    ensures r == exists|h: DF| #[trigger] dnode(xt_view(t@), z as nat).contains(h) && down(h) && dbits(h.k),
{
    if z >= t.len() { return false; }
    let n = &t[z];
    let mut i: usize = 0;
    while i < n.len()
        invariant i <= n@.len(), *n == t@[z as int], z < t@.len(),
            forall|q: int| 0 <= q < i ==> !(down(xf_view(#[trigger] n@[q])) && dbits(n@[q].k)),
        decreases n.len() - i,
    {
        let x = &n[i];
        if matches!(x.k, DK::O | DK::N | DK::Z | DK::I) && !x_has_deref_from(&x.p, 0) {
            proof {
                assert(x.p@.skip(0) == x.p@);
                assert(dnode(xt_view(t@), z as nat) == xs_view(n@));
                assert(xs_view(n@).contains(xf_view(n@[i as int])));
            }
            return true;
        }
        proof { assert(x.p@.skip(0) == x.p@); }
        i += 1;
    }
    proof {
        assert(dnode(xt_view(t@), z as nat) == xs_view(n@));
        assert forall|h: DF| #[trigger] dnode(xt_view(t@), z as nat).contains(h) implies !(down(h) && dbits(h.k)) by {
            let q = choose|q: int| 0 <= q < n@.len() && xf_view(#[trigger] n@[q]) == h;
        }
    }
    false
}

/// Some index local of projection `ps` has a fact of kind `O`, `N`, `Z` or `I` on its own bytes.
pub fn x_idx_bits(t: &Vec<Vec<XFact>>, ps: &Vec<ProjectionElem>) -> (r: bool)
    ensures r == exists|q: int, h: DF| 0 <= q < idx_locals(ps@).len() && #[trigger] dnode(xt_view(t@), idx_locals(ps@)[q]).contains(h) && down(h) && dbits(h.k),
{
    let mut v: Vec<usize> = Vec::new();
    crate::taint_x::x_idx_locals(ps, &mut v);
    proof { assert(crate::taint_x::nv(v@) == idx_locals(ps@)); }
    let mut k: usize = 0;
    while k < v.len()
        invariant k <= v@.len(), crate::taint_x::nv(v@) == idx_locals(ps@),
            forall|q: int, h: DF| 0 <= q < k && #[trigger] dnode(xt_view(t@), idx_locals(ps@)[q]).contains(h) ==> !(down(h) && dbits(h.k)),
        decreases v.len() - k,
    {
        proof { assert(idx_locals(ps@)[k as int] == v@[k as int] as nat); }
        if x_own_bits(t, v[k]) { return true; }
        k += 1;
    }
    false
}

} // verus!

verus! {

// ------------------------------------------------------------------ reads

pub fn x_loc_hit(m: &MirCrate, hp: &Vec<DStep>, r: &Vec<DStep>, tr: bool) -> (b: bool)
    ensures b == dloc_hit(*m, hp@, r@, tr),
{
    if tr { return true; }
    proof { assert(hp@.take(hp@.len() as int) == hp@); }
    let mut j: usize = 0;
    while j < r.len()
        invariant j <= r@.len(), !tr, hp@.take(hp@.len() as int) == hp@,
            forall|q: int| 0 <= q < j ==> !#[trigger] dloc_at(*m, hp@, r@, q),
        decreases r.len() - j,
    {
        if matches!(r[j], DStep::Deref) {
            let ov = !x_ddisj_n(m, hp, hp.len(), r, j);
            let pr = x_dpre_n(r, j, hp, hp.len());
            let hd = if pr { x_has_deref_from(hp, j) } else { false };
            if ov && !(pr && hd) {
                proof { assert(dloc_at(*m, hp@, r@, j as int)); }
                return true;
            }
            proof { assert(!dloc_at(*m, hp@, r@, j as int)); }
        } else {
            proof { assert(!dloc_at(*m, hp@, r@, j as int)); }
        }
        j += 1;
    }
    false
}

/// `dloc_r`'s sources: the secret or none (every secrecy fact the exec keeps is from the secret).
pub fn x_loc_r(m: &MirCrate, t: &Vec<Vec<XFact>>, z: usize, r: &Vec<DStep>, ps: &Vec<ProjectionElem>, tr: bool) -> (b: bool)
    ensures
        forall|i: nat, l: DL| #[trigger] dloc_r(*m, xt_view(t@), i, z as nat, r@, ps@, tr).contains(l) <==> (b && l == dsrc()),
{
    let mut hit = false;
    let ghost mut w: int = 0;
    if z < t.len() {
        let n = &t[z];
        let mut k: usize = 0;
        while k < n.len() && !hit
            invariant k <= n@.len(), z < t@.len(), *n == t@[z as int],
                hit ==> 0 <= w < n@.len() && n@[w].k == DK::I && dloc_hit(*m, n@[w].p@, r@, tr),
                !hit ==> forall|q: int| 0 <= q < k ==> !((#[trigger] n@[q]).k == DK::I && dloc_hit(*m, n@[q].p@, r@, tr)),
            decreases n.len() - k,
        {
            if matches!(n[k].k, DK::I) && x_loc_hit(m, &n[k].p, r, tr) { hit = true; proof { w = k as int; } }
            k += 1;
        }
    }
    let ib = x_idx_bits(t, ps);
    let b = hit || ib;
    proof {
        let v = xt_view(t@);
        if hit {
            assert(v[z as int] == xs_view(t@[z as int]@));
            assert(dnode(v, z as nat).contains(xf_view(t@[z as int]@[w])));
        }
        if !hit && z < t@.len() {
            assert forall|h: DF| #[trigger] dnode(v, z as nat).contains(h) implies !(h.k == DK::I && dloc_hit(*m, h.p, r@, tr)) by {
                let q = choose|q: int| 0 <= q < t@[z as int]@.len() && xf_view(#[trigger] t@[z as int]@[q]) == h;
            }
        }
        assert forall|i: nat, l: DL| #[trigger] dloc_r(*m, v, i, z as nat, r@, ps@, tr).contains(l) <==> (b && l == dsrc()) by {
            if dloc_r(*m, v, i, z as nat, r@, ps@, tr).contains(l) {
                if exists|h: DF| #[trigger] dnode(v, z as nat).contains(h) && h.k == DK::I && h.l == l && dloc_hit(*m, h.p, r@, tr) {
                    let h = choose|h: DF| #[trigger] dnode(v, z as nat).contains(h) && h.k == DK::I && h.l == l && dloc_hit(*m, h.p, r@, tr);
                    let q = choose|q: int| 0 <= q < t@[z as int]@.len() && xf_view(#[trigger] t@[z as int]@[q]) == h;
                } else {
                    let (q, h) = choose|q: int, h: DF| 0 <= q < idx_locals(ps@).len() && #[trigger] dnode(v, idx_locals(ps@)[q]).contains(h)
                        && down(h) && dbits(h.k) && h.l == l;
                    let y = idx_locals(ps@)[q];
                    let w2 = choose|w2: int| 0 <= w2 < t@[y as int]@.len() && xf_view(#[trigger] t@[y as int]@[w2]) == h;
                }
            }
            if b && l == dsrc() {
                if hit { assert(dnode(v, z as nat).contains(xf_view(t@[z as int]@[w]))); }
            }
        }
    }
    b
}

} // verus!

verus! {

pub proof fn lemma_view_push(v: Seq<XFact>, x: XFact)
    ensures forall|g: DF| #[trigger] xs_view(v.push(x)).contains(g) <==> xs_view(v).contains(g) || g == xf_view(x),
{
    assert forall|g: DF| #[trigger] xs_view(v.push(x)).contains(g) <==> xs_view(v).contains(g) || g == xf_view(x) by {
        if xs_view(v.push(x)).contains(g) {
            let q = choose|q: int| 0 <= q < v.push(x).len() && xf_view(#[trigger] v.push(x)[q]) == g;
            if q < v.len() { assert(v.push(x)[q] == v[q]); }
        }
        if xs_view(v).contains(g) {
            let q = choose|q: int| 0 <= q < v.len() && xf_view(#[trigger] v[q]) == g;
            assert(v.push(x)[q] == v[q]);
        }
        if g == xf_view(x) { assert(v.push(x)[v.len() as int] == x); }
    }
}

pub fn x_kind(c: usize) -> (k: DK)
    requires c < 6,
    ensures dsk(k), c == 0 ==> k == DK::O, c == 1 ==> k == DK::N, c == 2 ==> k == DK::Z, c == 3 ==> k == DK::I,
        c == 4 ==> k == DK::K, c == 5 ==> k == DK::M,
{
    if c == 0 { DK::O } else if c == 1 { DK::N } else if c == 2 { DK::Z } else if c == 3 { DK::I } else if c == 4 { DK::K } else { DK::M }
}

/// A secrecy fact from the secret.
pub fn x_sf(p: Vec<DStep>, k: DK) -> (r: XFact)
    requires dsk(k),
    ensures xf_view(r) == (DF { p: p@, k, l: dsrc() }), r.p@ == p@, r.lp@.len() == 0,
{
    XFact { p, k, l: 0, lp: Vec::new(), lk: DK::O }
}

/// Push every secrecy kind at path `[]`.
pub fn x_push_all(out: &mut Vec<XFact>)
    requires xs_wf(old(out)@),
    ensures xs_wf(final(out)@),
        forall|g: DF| #[trigger] xs_view(final(out)@).contains(g) <==> xs_view(old(out)@).contains(g) || (g.p == Seq::<DStep>::empty() && dsk(g.k) && g.l == dsrc()),
{
    let ghost o = out@;
    let mut c: usize = 0;
    while c < 6
        invariant c <= 6, xs_wf(out@),
            forall|g: DF| #[trigger] xs_view(out@).contains(g) <==> xs_view(o).contains(g)
                || (g.p == Seq::<DStep>::empty() && dsk(g.k) && g.l == dsrc() && kcode(g.k) < c),
        decreases 6 - c,
    {
        let x = x_sf(Vec::new(), x_kind(c));
        proof { lemma_view_push(out@, x); }
        out.push(x);
        c += 1;
    }
    proof { assert forall|g: DF| dsk(g.k) implies #[trigger] kcode(g.k) < 6 by {} }
}

/// A secrecy kind's code.
pub open spec fn kcode(k: DK) -> int {
    match k { DK::O => 0, DK::N => 1, DK::Z => 2, DK::I => 3, DK::K => 4, DK::M => 5, DK::A => 6, DK::C => 7, DK::X => 8, DK::Y => 9 }
}

pub fn x_path_skip(a: &Vec<DStep>, n: usize) -> (r: Vec<DStep>)
    requires n <= a@.len(),
    ensures r@ == a@.skip(n as int),
{
    let mut r: Vec<DStep> = Vec::new();
    let mut k = n;
    while k < a.len()
        invariant n <= k <= a@.len(), r@ == a@.subrange(n as int, k as int),
        decreases a.len() - k,
    {
        r.push(x_step_copy(&a[k]));
        proof { assert(a@.subrange(n as int, k as int + 1) == a@.subrange(n as int, k as int).push(a@[k as int])); }
        k += 1;
    }
    proof { assert(a@.subrange(n as int, a@.len() as int) == a@.skip(n as int)); }
    r
}

/// What a read of place `p` yields (`dread`), exactly.
pub fn x_dread(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<Vec<XFact>>, p: &Place) -> (r: Vec<XFact>)
    requires xt_wf(t@),
    ensures xs_wf(r@), forall|i: nat, g: DF| xs_view(r@).contains(g) <==> #[trigger] dread(*m, *tp, *b, xt_view(t@), i, *p).contains(g),
{
    let mut out: Vec<XFact> = Vec::new();
    let ghost v = xt_view(t@);
    if x_len_place(m, tp, b, p) {
        if x_idx_bits(t, &p.projection) { x_push_all(&mut out); }
        proof {
            assert forall|i: nat, g: DF| xs_view(out@).contains(g) <==> #[trigger] dread(*m, *tp, *b, v, i, *p).contains(g) by {
                if xs_view(out@).contains(g) { let q = choose|q: int| 0 <= q < out@.len() && xf_view(#[trigger] out@[q]) == g; }
                if dread(*m, *tp, *b, v, i, *p).contains(g) {
                    let (q, h) = choose|q: int, h: DF| 0 <= q < idx_locals(p.projection@).len()
                        && #[trigger] dnode(v, idx_locals(p.projection@)[q]).contains(h) && down(h) && dbits(h.k) && h.l == g.l;
                    let y = idx_locals(p.projection@)[q];
                    let w = choose|w: int| 0 <= w < t@[y as int]@.len() && xf_view(#[trigger] t@[y as int]@[w]) == h;
                }
            }
        }
        return out;
    }
    let (full, ok) = x_dfull(m, b, p);
    let (r, tr) = x_dpath(m, b, p);
    let loc = x_loc_r(m, t, p.local, &full, &p.projection, tr);
    if p.local < t.len() {
        let n = &t[p.local];
        let mut k: usize = 0;
        while k < n.len()
            invariant
                k <= n@.len(), p.local < t@.len(), *n == t@[p.local as int], xt_wf(t@), xs_wf(out@), r@ == dpath(*m, *b, *p),
                forall|g: DF| #[trigger] xs_view(out@).contains(g) <==> exists|q: int| 0 <= q < k && dsk((#[trigger] n@[q]).k)
                    && dov(*m, n@[q].p@, r@) && g == drebase(xf_view(n@[q]), r@),
            decreases n.len() - k,
        {
            let x = &n[k];
            if x_dsk(&x.k) && !x_ddisj(m, &x.p, &r) {
                let pre = x_dpre(&r, &x.p);
                let np = if pre { x_path_skip(&x.p, r.len()) } else { Vec::new() };
                let f = x_sf(np, x_dk_copy(&x.k));
                proof {
                    assert(xs_wf(t@[p.local as int]@));
                    assert(x.p@.len() <= dlim());
                    assert(xf_view(f) == drebase(xf_view(n@[k as int]), r@));
                    lemma_view_push(out@, f);
                }
                out.push(f);
            }
            k += 1;
        }
        proof {
            assert(dnode(v, p.local as nat) == xs_view(t@[p.local as int]@));
            assert forall|g: DF| #[trigger] xs_view(out@).contains(g) <==> exists|h: DF| #[trigger] dnode(v, p.local as nat).contains(h)
                && dsk(h.k) && dov(*m, h.p, r@) && g == drebase(h, r@) by {
                if xs_view(out@).contains(g) {
                    let q = choose|q: int| 0 <= q < k && dsk((#[trigger] n@[q]).k) && dov(*m, n@[q].p@, r@) && g == drebase(xf_view(n@[q]), r@);
                    assert(xs_view(n@).contains(xf_view(n@[q])));
                }
                if exists|h: DF| #[trigger] dnode(v, p.local as nat).contains(h) && dsk(h.k) && dov(*m, h.p, r@) && g == drebase(h, r@) {
                    let h = choose|h: DF| #[trigger] dnode(v, p.local as nat).contains(h) && dsk(h.k) && dov(*m, h.p, r@) && g == drebase(h, r@);
                    let q = choose|q: int| 0 <= q < n@.len() && xf_view(#[trigger] n@[q]) == h;
                }
            }
        }
    }
    let ghost o1 = out@;
    proof {
        assert forall|g: DF| #[trigger] xs_view(o1).contains(g) <==> exists|h: DF| #[trigger] dnode(v, p.local as nat).contains(h)
            && dsk(h.k) && dov(*m, h.p, r@) && g == drebase(h, r@) by {
            if p.local >= t@.len() {
                if xs_view(o1).contains(g) { let q = choose|q: int| 0 <= q < o1.len() && xf_view(#[trigger] o1[q]) == g; }
            }
        }
    }
    if loc { x_push_all(&mut out); }
    proof {
        assert forall|i: nat, g: DF| xs_view(out@).contains(g) <==> #[trigger] dread(*m, *tp, *b, v, i, *p).contains(g) by {
            assert(dloc(*m, *b, v, i, *p) == dloc_r(*m, v, i, p.local as nat, full@, p.projection@, tr));
            assert(dcut(Seq::<DStep>::empty()) == Seq::<DStep>::empty());
            assert(dloc_r(*m, v, i, p.local as nat, full@, p.projection@, tr).contains(g.l) <==> (loc && g.l == dsrc()));
            assert(xs_view(o1).contains(g) <==> exists|h: DF| #[trigger] dnode(v, p.local as nat).contains(h)
                && dsk(h.k) && dov(*m, h.p, r@) && g == drebase(h, r@));
        }
    }
    out
}

} // verus!

verus! {

// ------------------------------------------------------------------ values

/// What operand `o` yields (`dop`), exactly.
pub fn x_dop(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<Vec<XFact>>, o: &Operand) -> (r: Vec<XFact>)
    requires xt_wf(t@),
    ensures xs_wf(r@), forall|i: nat, g: DF| xs_view(r@).contains(g) <==> #[trigger] dop(*m, *tp, *b, xt_view(t@), i, *o).contains(g),
{
    match o {
        Operand::Copy(p) | Operand::Move(p) => x_dread(m, tp, b, t, p),
        _ => {
            let r: Vec<XFact> = Vec::new();
            proof { assert forall|g: DF| !xs_view(r@).contains(g) by {} }
            r
        },
    }
}

/// The list has an own-byte fact of kind `O`, `N`, `Z` or `I` (`dscal` holds the secret).
pub fn x_scal(v: &Vec<XFact>) -> (r: bool)
    ensures forall|l: DL| #[trigger] dscal(xs_view(v@)).contains(l) ==> r && l == dsrc(),
        r ==> dscal(xs_view(v@)).contains(dsrc()),
{
    let mut k: usize = 0;
    while k < v.len()
        invariant k <= v@.len(), forall|q: int| 0 <= q < k ==> !(down(xf_view(#[trigger] v@[q])) && dbits(v@[q].k)),
        decreases v.len() - k,
    {
        if matches!(v[k].k, DK::O | DK::N | DK::Z | DK::I) && !x_has_deref_from(&v[k].p, 0) {
            proof { assert(v@[k as int].p@.skip(0) == v@[k as int].p@); assert(xs_view(v@).contains(xf_view(v@[k as int]))); }
            return true;
        }
        proof { assert(v@[k as int].p@.skip(0) == v@[k as int].p@); }
        k += 1;
    }
    proof {
        assert forall|l: DL| #[trigger] dscal(xs_view(v@)).contains(l) implies false by {
            let h = choose|h: DF| #[trigger] xs_view(v@).contains(h) && down(h) && dbits(h.k) && h.l == l;
            let q = choose|q: int| 0 <= q < v@.len() && xf_view(#[trigger] v@[q]) == h;
        }
    }
    false
}

/// The list has a fact of secrecy kind `k` (`dkind_srcs` holds the secret).
pub fn x_ksrc(v: &Vec<XFact>, k: &DK) -> (r: bool)
    requires dsk(*k),
    ensures forall|l: DL| #[trigger] dkind_srcs(xs_view(v@), *k).contains(l) ==> r && l == dsrc(),
        r ==> dkind_srcs(xs_view(v@), *k).contains(dsrc()),
{
    let mut q: usize = 0;
    while q < v.len()
        invariant q <= v@.len(), dsk(*k), forall|w: int| 0 <= w < q ==> (#[trigger] v@[w]).k != *k,
        decreases v.len() - q,
    {
        if x_dk_eq(&v[q].k, k) {
            proof { assert(xs_view(v@).contains(xf_view(v@[q as int]))); }
            return true;
        }
        q += 1;
    }
    proof {
        assert forall|l: DL| #[trigger] dkind_srcs(xs_view(v@), *k).contains(l) implies false by {
            let h = choose|h: DF| #[trigger] xs_view(v@).contains(h) && h.k == *k && h.l == l;
            let w = choose|w: int| 0 <= w < v@.len() && xf_view(#[trigger] v@[w]) == h;
        }
    }
    false
}

/// Push a secrecy fact of kind code `c` at `[]`.
pub fn x_push0(out: &mut Vec<XFact>, c: usize)
    requires c < 6, xs_wf(old(out)@),
    ensures xs_wf(final(out)@),
        forall|g: DF| #[trigger] xs_view(final(out)@).contains(g) <==> xs_view(old(out)@).contains(g) || g == sf0(c as int),
{
    let x = x_sf(Vec::new(), x_kind(c));
    proof { lemma_view_push(out@, x); }
    out.push(x);
}

pub open spec fn kind_of(c: int) -> DK {
    if c == 0 { DK::O } else if c == 1 { DK::N } else if c == 2 { DK::Z } else if c == 3 { DK::I } else if c == 4 { DK::K } else { DK::M }
}

/// The secrecy fact of kind code `c` at `[]`.
pub open spec fn sf0(c: int) -> DF { DF { p: Seq::<DStep>::empty(), k: kind_of(c), l: dsrc() } }

/// A computed scalar (`dbin`), a superset.
pub fn x_dbin(v: &Vec<XFact>) -> (r: Vec<XFact>)
    ensures xs_wf(r@), forall|g: DF| #[trigger] dbin(xs_view(v@)).contains(g) ==> xs_view(r@).contains(g),
{
    let mut r: Vec<XFact> = Vec::new();
    let sc = x_scal(v);
    let kk = x_ksrc(v, &DK::K);
    if sc { x_push0(&mut r, 0); x_push0(&mut r, 1); x_push0(&mut r, 2); }
    if kk { x_push0(&mut r, 4); }
    proof {
        assert forall|g: DF| #[trigger] dbin(xs_view(v@)).contains(g) implies xs_view(r@).contains(g) by {
            if (g.k == DK::O || g.k == DK::N || g.k == DK::Z) && dscal(xs_view(v@)).contains(g.l) {
                assert(g.l == dsrc());
                if g.k == DK::O { assert(g == sf0(0)); }
                if g.k == DK::N { assert(g == sf0(1)); }
                if g.k == DK::Z { assert(g == sf0(2)); }
            } else {
                assert(g == sf0(4));
            }
        }
    }
    r
}

/// A copy of a cut path (at most `dlim` steps).
pub fn x_path_cut(a: &Vec<DStep>) -> (r: Vec<DStep>)
    ensures r@ == dcut(a@),
{
    let mut r = x_path_copy(a);
    if r.len() > 24 { r.truncate(24); }
    r
}

/// `dlink(p, k, q, r)`.
pub fn x_link(p: &Vec<DStep>, k: DK, q: usize, r: &Vec<DStep>) -> (x: XFact)
    requires !dsk(k),
    ensures xf_view(x) == dlink(p@, k, q as nat, r@), x.p@.len() <= dlim(), x.lp@.len() <= dlim(),
{
    let long = p.len() > 24;
    let kk = if long { DK::Y } else { x_dk_copy(&k) };
    XFact { p: x_path_cut(p), k: kk, l: q, lp: x_path_cut(r), lk: k }
}

/// `dcopy(o, p)`.
pub fn x_dcopy(m: &MirCrate, b: &Body, o: &Operand, p: &Vec<DStep>, out: &mut Vec<XFact>)
    requires xs_wf(old(out)@),
    ensures xs_wf(final(out)@),
        forall|g: DF| #[trigger] xs_view(final(out)@).contains(g) <==> xs_view(old(out)@).contains(g) || dcopy(*m, *b, *o, p@).contains(g),
{
    match o {
        Operand::Copy(q) | Operand::Move(q) => {
            let (r, _) = x_dpath(m, b, q);
            let x = x_link(p, DK::C, q.local, &r);
            proof { lemma_view_push(out@, x); }
            out.push(x);
        },
        _ => {},
    }
}

} // verus!

verus! {

pub open spec fn kind10(c: int) -> DK {
    if c == 0 { DK::O } else if c == 1 { DK::N } else if c == 2 { DK::Z } else if c == 3 { DK::I } else if c == 4 { DK::K }
    else if c == 5 { DK::M } else if c == 6 { DK::A } else if c == 7 { DK::C } else if c == 8 { DK::X } else { DK::Y }
}

pub fn x_kind10(c: usize) -> (k: DK)
    requires c < 10,
    ensures k == kind10(c as int),
{
    if c == 0 { DK::O } else if c == 1 { DK::N } else if c == 2 { DK::Z } else if c == 3 { DK::I } else if c == 4 { DK::K }
    else if c == 5 { DK::M } else if c == 6 { DK::A } else if c == 7 { DK::C } else if c == 8 { DK::X } else { DK::Y }
}

pub proof fn lemma_kind10(k: DK)
    ensures 0 <= kcode(k) < 10, kind10(kcode(k)) == k,
{
}

/// The kind condition of `dcast` for an own-byte fact of kind `hk` yielding kind `gk`.
pub open spec fn dcast_k(ck: CastKind, pn: bool, gk: DK, hk: DK) -> bool {
    ((gk == DK::O || gk == DK::N) && (hk == DK::O || hk == DK::N || (hk == DK::I && !cptr(ck))))
    || (gk == DK::Z && (if ckeep(ck) { hk == DK::Z || (hk == DK::I && !cptr(ck)) } else { dbits(hk) }))
    || (gk == DK::I && (hk == DK::I || (ck is PointerWithExposedProvenance && (hk == DK::O || hk == DK::N))))
    || (gk == hk && (hk == DK::M || hk == DK::A || hk == DK::C || hk == DK::X || hk == DK::Y || hk == DK::K))
    || (gk == DK::K && pn && dik(hk))
}

pub fn x_dcast_k(ck: &CastKind, pn: bool, gk: &DK, hk: &DK) -> (r: bool)
    ensures r == dcast_k(*ck, pn, *gk, *hk),
{
    let cp = matches!(ck, CastKind::PtrToPtr | CastKind::PointerCoercion(_));
    let kp = matches!(ck, CastKind::Transmute | CastKind::PtrToPtr | CastKind::PointerExposeAddress | CastKind::PointerCoercion(_));
    let ex = matches!(ck, CastKind::PointerWithExposedProvenance);
    let on = matches!(hk, DK::O | DK::N);
    let hi = matches!(hk, DK::I);
    (matches!(gk, DK::O | DK::N) && (on || (hi && !cp)))
    || (matches!(gk, DK::Z) && (if kp { matches!(hk, DK::Z) || (hi && !cp) } else { matches!(hk, DK::O | DK::N | DK::Z | DK::I) }))
    || (matches!(gk, DK::I) && (hi || (ex && on)))
    || (x_dk_eq(gk, hk) && matches!(hk, DK::M | DK::A | DK::C | DK::X | DK::Y | DK::K))
    || (matches!(gk, DK::K) && pn && x_dik(hk))
}

/// What a cast yields (`dcast`), a superset (the pun test is an over-approximation).
pub fn x_dcast(m: &MirCrate, b: &Body, ck: &CastKind, o: &Operand, ty: Ty, x: &Vec<XFact>, tm: &mut crate::taint_kx::TyM) -> (r: Vec<XFact>)
    requires xs_wf(x@), crate::taint_kx::tym_ok(*m, *old(tm)),
    ensures xs_wf(r@), crate::taint_kx::tym_ok(*m, *final(tm)),
        forall|g: DF| #[trigger] dcast(*m, *b, *ck, *o, ty, xs_view(x@)).contains(g) ==> xs_view(r@).contains(g),
{
    let pn = crate::taint_kx::x_pun(m, b, o, ty, tm);
    let mut out: Vec<XFact> = Vec::new();
    let mut q: usize = 0;
    while q < x.len()
        invariant q <= x@.len(), xs_wf(x@), xs_wf(out@), pun(*m, *b, *o, ty) ==> pn,
            forall|w: int, g: DF| #![trigger x@[w], xs_view(out@).contains(g)] 0 <= w < q && xf_view(x@[w]).l == g.l && (
                (!down(xf_view(x@[w])) && g == xf_view(x@[w]))
                || (down(xf_view(x@[w])) && g.p == Seq::<DStep>::empty() && dcast_k(*ck, pun(*m, *b, *o, ty), g.k, x@[w].k)))
                ==> xs_view(out@).contains(g),
        decreases x.len() - q,
    {
        let h = &x[q];
        if x_has_deref_from(&h.p, 0) {
            let c = x_fact_copy(h);
            proof { lemma_view_push(out@, c); }
            out.push(c);
        } else {
            let mut c: usize = 0;
            while c < 10
                invariant c <= 10, q < x@.len(), *h == x@[q as int], xs_wf(x@), xs_wf(out@), pun(*m, *b, *o, ty) ==> pn,
                    !has_deref(h.p@.skip(0)),
                    forall|w: int, g: DF| #![trigger x@[w], xs_view(out@).contains(g)] 0 <= w < q && xf_view(x@[w]).l == g.l && (
                        (!down(xf_view(x@[w])) && g == xf_view(x@[w]))
                        || (down(xf_view(x@[w])) && g.p == Seq::<DStep>::empty() && dcast_k(*ck, pun(*m, *b, *o, ty), g.k, x@[w].k)))
                        ==> xs_view(out@).contains(g),
                    forall|g: DF| xf_view(x@[q as int]).l == g.l && g.p == Seq::<DStep>::empty() && 0 <= #[trigger] kcode(g.k) < c
                        && dcast_k(*ck, pun(*m, *b, *o, ty), g.k, x@[q as int].k) ==> xs_view(out@).contains(g),
                decreases 10 - c,
            {
                let gk = x_kind10(c);
                if x_dcast_k(ck, pn, &gk, &h.k) {
                    let f = XFact { p: Vec::new(), k: gk, l: h.l, lp: x_path_copy(&h.lp), lk: x_dk_copy(&h.lk) };
                    proof { lemma_view_push(out@, f); }
                    out.push(f);
                    proof {
                        assert forall|g: DF| xf_view(x@[q as int]).l == g.l && g.p == Seq::<DStep>::empty() && kcode(g.k) == c
                            && dcast_k(*ck, pun(*m, *b, *o, ty), g.k, x@[q as int].k) implies xs_view(out@).contains(g) by {
                            lemma_kind10(g.k);
                            assert(dsk(g.k) <==> dsk(h.k) || dsk(g.k)) ;
                            if dsk(g.k) { assert(dsk(h.k)); } else { assert(g.k == h.k); }
                            assert(xf_view(f) == g);
                        }
                    }
                } else {
                    proof {
                        assert forall|g: DF| xf_view(x@[q as int]).l == g.l && g.p == Seq::<DStep>::empty() && kcode(g.k) == c
                            && dcast_k(*ck, pun(*m, *b, *o, ty), g.k, x@[q as int].k) implies false by {
                            lemma_kind10(g.k);
                        }
                    }
                }
                c += 1;
            }
            proof {
                assert forall|g: DF| xf_view(x@[q as int]).l == g.l && g.p == Seq::<DStep>::empty()
                    && dcast_k(*ck, pun(*m, *b, *o, ty), g.k, x@[q as int].k) implies xs_view(out@).contains(g) by {
                    lemma_kind10(g.k);
                }
            }
        }
        proof { assert(h.p@.skip(0) == h.p@); }
        q += 1;
    }
    let ghost o1 = out@;
    x_dcopy(m, b, o, &Vec::new(), &mut out);
    proof {
        assert forall|g: DF| #[trigger] dcast(*m, *b, *ck, *o, ty, xs_view(x@)).contains(g) implies xs_view(out@).contains(g) by {
            if !dcopy(*m, *b, *o, Seq::<DStep>::empty()).contains(g) {
                let h = choose|h: DF| #[trigger] xs_view(x@).contains(h) && h.l == g.l && (
                    (!down(h) && g == h) || (down(h) && g.p == Seq::<DStep>::empty() && dcast_k(*ck, pun(*m, *b, *o, ty), g.k, h.k)));
                let w = choose|w: int| 0 <= w < x@.len() && xf_view(#[trigger] x@[w]) == h;
                assert(xs_view(o1).contains(g));
            }
        }
    }
    out
}

} // verus!

verus! {

/// `df(p, h.k, h.l)` for fact `h`.
pub fn x_df(p: &Vec<DStep>, h: &XFact) -> (r: XFact)
    requires h.lp@.len() <= dlim(),
    ensures xf_view(r) == df(p@, xf_view(*h).k, xf_view(*h).l), r.p@.len() <= dlim(), r.lp@.len() <= dlim(),
{
    let long = p.len() > 24;
    let k = if long && !x_dsk(&h.k) { DK::Y } else { x_dk_copy(&h.k) };
    XFact { p: x_path_cut(p), k, l: h.l, lp: x_path_copy(&h.lp), lk: x_dk_copy(&h.lk) }
}

pub fn x_path_cat(a: &Vec<DStep>, b: &Vec<DStep>) -> (r: Vec<DStep>)
    ensures r@ == a@ + b@,
{
    let mut r = x_path_copy(a);
    let mut k: usize = 0;
    while k < b.len()
        invariant k <= b@.len(), r@ == a@ + b@.take(k as int),
        decreases b.len() - k,
    {
        r.push(x_step_copy(&b[k]));
        proof { assert(b@.take(k as int + 1) == b@.take(k as int).push(b@[k as int])); assert(a@ + b@.take(k as int + 1) == (a@ + b@.take(k as int)).push(b@[k as int])); }
        k += 1;
    }
    proof { assert(b@.take(b@.len() as int) == b@); }
    r
}

/// `dagg_step`.
pub fn x_dagg_step(m: &MirCrate, b: &Body, ak: &AggregateKind, p: &Place, k: usize) -> (r: Option<Vec<DStep>>)
    ensures match r { Some(s) => dagg_step(*m, *b, *ak, *p, k as nat) == Some(s@), None => dagg_step(*m, *b, *ak, *p, k as nat) is None },
{
    if crate::taint_kx::x_agg_pun(m, b, ak, p) { return None; }
    match x_tplace_ty(m, b, p) {
        Some(u) => {
            let mut s: Vec<DStep> = Vec::new();
            match ak {
                AggregateKind::Adt(_, v, _, _, _) => {
                    let en = match x_adt_row(m, u) { Some(a) => matches!(a.kind, AdtKind::Enum), None => false };
                    if en { s.push(DStep::Var(*v)); }
                },
                _ => {},
            }
            s.push(DStep::Field(u, k));
            proof {
                match *ak {
                    AggregateKind::Adt(_, v, _, _, _) => {
                        if adt_row(*m, u) matches Some(a) && a.kind is Enum { assert(s@ == seq![DStep::Var(v), DStep::Field(u, k)]); }
                        else { assert(s@ == seq![DStep::Field(u, k)]); }
                    },
                    _ => { assert(s@ == seq![DStep::Field(u, k)]); },
                }
            }
            Some(s)
        },
        None => None,
    }
}

/// `dxlink(o)`.
pub fn x_dxlink(m: &MirCrate, b: &Body, o: &Operand, out: &mut Vec<XFact>)
    requires xs_wf(old(out)@),
    ensures xs_wf(final(out)@),
        forall|g: DF| #[trigger] xs_view(final(out)@).contains(g) <==> xs_view(old(out)@).contains(g) || dxlink(*m, *b, *o).contains(g),
{
    match o {
        Operand::Copy(q) | Operand::Move(q) => {
            let (r, _) = x_dpath(m, b, q);
            let x = x_link(&Vec::new(), DK::X, q.local, &r);
            proof { lemma_view_push(out@, x); }
            out.push(x);
        },
        _ => {},
    }
}

/// What operand `k` of an aggregate adds (its facts under its step and its copy link).
pub open spec fn dagg_k(m: MirCrate, tp: TPol, b: Body, f: Seq<ISet<DF>>, i: nat, ak: AggregateKind, os: Seq<Operand>, p: Place, k: int, g: DF) -> bool {
    (exists|h: DF| #[trigger] dop(m, tp, b, f, i, os[k]).contains(h) && h.l == g.l && match dagg_step(m, b, ak, p, k as nat) {
        Some(s) => g == df(s + h.p, h.k, h.l),
        None => (ak is RawPtr && k == 0 && !down(h) && g == h) || (g.p == seq![] && (g.k == h.k || g.k == DK::K && dik(h.k))),
    }) || dagg_copy(m, b, ak, os, p, k).contains(g)
}

/// What an aggregate yields (`dagg`), a superset.
pub fn x_dagg(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<Vec<XFact>>, ak: &AggregateKind, os: &Vec<Operand>, p: &Place) -> (r: Vec<XFact>)
    requires xt_wf(t@),
    ensures xs_wf(r@), forall|i: nat, g: DF| #[trigger] dagg(*m, *tp, *b, xt_view(t@), i, *ak, os@, *p).contains(g) ==> xs_view(r@).contains(g),
{
    let ghost v = xt_view(t@);
    let mut out: Vec<XFact> = Vec::new();
    let raw = matches!(ak, AggregateKind::RawPtr(_, _));
    let mut k: usize = 0;
    while k < os.len()
        invariant k <= os@.len(), xt_wf(t@), xs_wf(out@), v == xt_view(t@), raw == (ak is RawPtr),
            forall|i: nat, w: int, g: DF| 0 <= w < k && #[trigger] dagg_k(*m, *tp, *b, v, i, *ak, os@, *p, w, g) ==> xs_view(out@).contains(g),
        decreases os.len() - k,
    {
        let hs = x_dop(m, tp, b, t, &os[k]);
        let st = x_dagg_step(m, b, ak, p, k);
        let ghost o0 = out@;
        let mut q: usize = 0;
        while q < hs.len()
            invariant q <= hs@.len(), xs_wf(hs@), xs_wf(out@), raw == (ak is RawPtr), k < os@.len(),
                match st { Some(s) => dagg_step(*m, *b, *ak, *p, k as nat) == Some(s@), None => dagg_step(*m, *b, *ak, *p, k as nat) is None },
                forall|g: DF| #[trigger] xs_view(o0).contains(g) ==> xs_view(out@).contains(g),
                forall|w: int, g: DF| #![trigger hs@[w], xs_view(out@).contains(g)] 0 <= w < q && xf_view(hs@[w]).l == g.l && match dagg_step(*m, *b, *ak, *p, k as nat) {
                    Some(s) => g == df(s + xf_view(hs@[w]).p, hs@[w].k, xf_view(hs@[w]).l),
                    None => (ak is RawPtr && k == 0 && !down(xf_view(hs@[w])) && g == xf_view(hs@[w]))
                        || (g.p == Seq::<DStep>::empty() && (g.k == hs@[w].k || g.k == DK::K && dik(hs@[w].k))),
                } ==> xs_view(out@).contains(g),
            decreases hs.len() - q,
        {
            let h = &hs[q];
            let ghost oq = out@;
            proof { assert(xs_wf(hs@)); assert(h.lp@.len() <= dlim()); }
            match &st {
                Some(s) => {
                    let np = x_path_cat(s, &h.p);
                    let f = x_df(&np, h);
                    proof { lemma_view_push(out@, f); }
                    out.push(f);
                    proof {
                        assert(dagg_step(*m, *b, *ak, *p, k as nat) == Some(s@));
                        assert forall|g: DF| g == df(s@ + xf_view(hs@[q as int]).p, hs@[q as int].k, xf_view(hs@[q as int]).l)
                            implies #[trigger] xs_view(out@).contains(g) by { assert(g == xf_view(f)); }
                    }
                },
                None => {
                    if raw && k == 0 && x_has_deref_from(&h.p, 0) {
                        let f = x_fact_copy(h);
                        proof { lemma_view_push(out@, f); }
                        out.push(f);
                    }
                    let f = XFact { p: Vec::new(), k: x_dk_copy(&h.k), l: h.l, lp: x_path_copy(&h.lp), lk: x_dk_copy(&h.lk) };
                    proof { lemma_view_push(out@, f); }
                    out.push(f);
                    if x_dik(&h.k) && !matches!(h.k, DK::K) {
                        let f2 = x_sf(Vec::new(), DK::K);
                        proof { lemma_view_push(out@, f2); }
                        out.push(f2);
                    }
                    proof {
                        assert(h.p@.skip(0) == h.p@);
                        assert forall|g: DF| xf_view(hs@[q as int]).l == g.l && g.p == Seq::<DStep>::empty()
                            && (g.k == hs@[q as int].k || g.k == DK::K && dik(hs@[q as int].k)) implies #[trigger] xs_view(out@).contains(g) by {
                            if g.k == h.k { assert(g == xf_view(f)); }
                        }
                    }
                },
            }
            proof {
                assert forall|g: DF| #[trigger] xs_view(oq).contains(g) implies xs_view(out@).contains(g) by {}
                assert forall|w: int, g: DF| #![trigger hs@[w], xs_view(out@).contains(g)] 0 <= w < q + 1 && xf_view(hs@[w]).l == g.l && match dagg_step(*m, *b, *ak, *p, k as nat) {
                    Some(s) => g == df(s + xf_view(hs@[w]).p, hs@[w].k, xf_view(hs@[w]).l),
                    None => (ak is RawPtr && k == 0 && !down(xf_view(hs@[w])) && g == xf_view(hs@[w]))
                        || (g.p == Seq::<DStep>::empty() && (g.k == hs@[w].k || g.k == DK::K && dik(hs@[w].k))),
                } implies xs_view(out@).contains(g) by {
                    if w < q { assert(xs_view(oq).contains(g)); }
                }
            }
            q += 1;
        }
        let ghost o1 = out@;
        match &st {
            Some(s) => x_dcopy(m, b, &os[k], s, &mut out),
            None => if raw && k == 0 { x_dcopy(m, b, &os[k], &Vec::new(), &mut out) } else { x_dxlink(m, b, &os[k], &mut out) },
        }
        proof {
            assert forall|i: nat, w: int, g: DF| 0 <= w < k + 1 && #[trigger] dagg_k(*m, *tp, *b, v, i, *ak, os@, *p, w, g) implies xs_view(out@).contains(g) by {
                if w == k {
                    if !dagg_copy(*m, *b, *ak, os@, *p, w).contains(g) {
                        let h = choose|h: DF| #[trigger] dop(*m, *tp, *b, v, i, os@[w]).contains(h) && h.l == g.l && match dagg_step(*m, *b, *ak, *p, k as nat) {
                            Some(s) => g == df(s + h.p, h.k, h.l),
                            None => (ak is RawPtr && k == 0 && !down(h) && g == h) || (g.p == Seq::<DStep>::empty() && (g.k == h.k || g.k == DK::K && dik(h.k))),
                        };
                        assert(xs_view(hs@).contains(h));
                        let q2 = choose|q2: int| 0 <= q2 < hs@.len() && xf_view(#[trigger] hs@[q2]) == h;
                        assert(xs_view(o1).contains(g));
                    }
                } else {
                    assert(xs_view(o0).contains(g));
                }
            }
        }
        k += 1;
    }
    proof {
        assert forall|i: nat, g: DF| #[trigger] dagg(*m, *tp, *b, v, i, *ak, os@, *p).contains(g) implies xs_view(out@).contains(g) by {
            if exists|w: int| 0 <= w < os@.len() && #[trigger] dagg_copy(*m, *b, *ak, os@, *p, w).contains(g) {
                let w = choose|w: int| 0 <= w < os@.len() && #[trigger] dagg_copy(*m, *b, *ak, os@, *p, w).contains(g);
                assert(dagg_k(*m, *tp, *b, v, i, *ak, os@, *p, w, g));
            } else {
                let (w, h) = choose|w: int, h: DF| 0 <= w < os@.len() && #[trigger] dop(*m, *tp, *b, v, i, os@[w]).contains(h) && h.l == g.l
                    && match dagg_step(*m, *b, *ak, *p, w as nat) {
                        Some(s) => g == df(s + h.p, h.k, h.l),
                        None => (ak is RawPtr && w == 0 && !down(h) && g == h) || (g.p == Seq::<DStep>::empty() && (g.k == h.k || g.k == DK::K && dik(h.k))),
                    };
                assert(dagg_k(*m, *tp, *b, v, i, *ak, os@, *p, w, g));
            }
        }
    }
    out
}

} // verus!

verus! {

/// Move every fact of `v` onto `out`.
pub fn x_extend(out: &mut Vec<XFact>, v: Vec<XFact>)
    requires xs_wf(old(out)@), xs_wf(v@),
    ensures xs_wf(final(out)@),
        forall|g: DF| #[trigger] xs_view(final(out)@).contains(g) <==> xs_view(old(out)@).contains(g) || xs_view(v@).contains(g),
{
    let ghost o = out@;
    let ghost v0 = v@;
    let mut k: usize = 0;
    let n = v.len();
    while k < n
        invariant n == v0.len(), k <= n, xs_wf(out@), xs_wf(v0), v@ == v0,
            forall|g: DF| #[trigger] xs_view(out@).contains(g) <==> xs_view(o).contains(g)
                || exists|w: int| 0 <= w < k && xf_view(#[trigger] v0[w]) == g,
        decreases n - k,
    {
        let x = x_fact_copy(&v[k]);
        proof { lemma_view_push(out@, x); assert(v0[k as int].p@.len() <= dlim()); }
        out.push(x);
        k += 1;
    }
}

/// Push `O`, `N` and `Z` at `[]` from the secret.
pub fn x_push_onz(out: &mut Vec<XFact>)
    requires xs_wf(old(out)@),
    ensures xs_wf(final(out)@),
        forall|g: DF| #[trigger] xs_view(final(out)@).contains(g) <==> xs_view(old(out)@).contains(g)
            || (g.p == Seq::<DStep>::empty() && (g.k == DK::O || g.k == DK::N || g.k == DK::Z) && g.l == dsrc()),
{
    x_push0(out, 0); x_push0(out, 1); x_push0(out, 2);
}

/// What a borrow or address of `q` yields (`dref`), a superset.
pub fn x_dref(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<Vec<XFact>>, q: &Place) -> (r: Vec<XFact>)
    requires xt_wf(t@),
    ensures xs_wf(r@), forall|i: nat, g: DF| #[trigger] dref(*m, *tp, *b, xt_view(t@), i, *q).contains(g) ==> xs_view(r@).contains(g),
{
    let ghost v = xt_view(t@);
    let (r, tr) = x_dpath(m, b, q);
    let (full, _) = x_dfull(m, b, q);
    let mut out: Vec<XFact> = Vec::new();
    let e: Vec<DStep> = Vec::new();
    let a = x_link(&e, DK::A, q.local, &r);
    proof { lemma_view_push(out@, a); }
    out.push(a);
    let hs = x_dread(m, tp, b, t, q);
    let ghost o1 = out@;
    let mut k: usize = 0;
    while k < hs.len()
        invariant k <= hs@.len(), xs_wf(hs@), xs_wf(out@),
            forall|g: DF| #[trigger] xs_view(o1).contains(g) ==> xs_view(out@).contains(g),
            forall|w: int| 0 <= w < k ==> #[trigger] xs_view(out@).contains(df(seq![DStep::Deref] + xf_view(hs@[w]).p, hs@[w].k, xf_view(hs@[w]).l)),
        decreases hs.len() - k,
    {
        let mut dp: Vec<DStep> = Vec::new();
        dp.push(DStep::Deref);
        let np = x_path_cat(&dp, &hs[k].p);
        proof { assert(xs_wf(hs@)); assert(dp@ == seq![DStep::Deref]); }
        let f = x_df(&np, &hs[k]);
        proof { lemma_view_push(out@, f); }
        out.push(f);
        k += 1;
    }
    let ghost o2 = out@;
    if x_loc_r(m, t, q.local, &full, &q.projection, tr) { x_push0(&mut out, 3); x_push0(&mut out, 1); }
    proof {
        assert forall|i: nat, g: DF| #[trigger] dref(*m, *tp, *b, v, i, *q).contains(g) implies xs_view(out@).contains(g) by {
            assert(dloc(*m, *b, v, i, *q) == dloc_r(*m, v, i, q.local as nat, full@, q.projection@, tr));
            if g == dlink(seq![], DK::A, q.local as nat, dpath(*m, *b, *q)) {
                assert(r@ =~= dpath(*m, *b, *q));
                assert(e@ =~= Seq::<DStep>::empty());
                assert(xs_view(o1).contains(xf_view(a)));
            } else if exists|h: DF| #[trigger] dread(*m, *tp, *b, v, i, *q).contains(h) && g == df(seq![DStep::Deref] + h.p, h.k, h.l) {
                let h = choose|h: DF| #[trigger] dread(*m, *tp, *b, v, i, *q).contains(h) && g == df(seq![DStep::Deref] + h.p, h.k, h.l);
                assert(xs_view(hs@).contains(h));
                let w = choose|w: int| 0 <= w < hs@.len() && xf_view(#[trigger] hs@[w]) == h;
                assert(xs_view(o2).contains(df(seq![DStep::Deref] + xf_view(hs@[w]).p, hs@[w].k, xf_view(hs@[w]).l)));
            } else {
                assert(g.l == dsrc());
                if g.k == DK::I { assert(g == sf0(3)); } else { assert(g == sf0(1)); }
            }
        }
    }
    out
}

} // verus!

verus! {

/// `dop(o) ∪ dcopy(o, [])`: a use or a repeat.
pub fn x_drv_use(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<Vec<XFact>>, o: &Operand) -> (r: Vec<XFact>)
    requires xt_wf(t@),
    ensures xs_wf(r@), forall|i: nat, g: DF| #[trigger] dop(*m, *tp, *b, xt_view(t@), i, *o).union(dcopy(*m, *b, *o, seq![])).contains(g)
        ==> xs_view(r@).contains(g),
{
    let mut r = x_dop(m, tp, b, t, o);
    let e: Vec<DStep> = Vec::new();
    x_dcopy(m, b, o, &e, &mut r);
    proof { assert(e@ =~= Seq::<DStep>::empty()); }
    r
}

/// A pointer offset (`BinaryOp(Offset, x, y)`).
pub fn x_drv_off(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<Vec<XFact>>, rv: &Rvalue, p: &Place) -> (r: Vec<XFact>)
    requires xt_wf(t@), rv matches Rvalue::BinaryOp(op, _, _) && op is Offset,
    ensures xs_wf(r@), forall|i: nat, g: DF| #[trigger] drv(*m, *tp, *b, xt_view(t@), i, *rv, *p).contains(g) ==> xs_view(r@).contains(g),
{
    let (x, y) = match rv { Rvalue::BinaryOp(_, x, y) => (x, y), _ => { proof { assert(false); } return Vec::new(); } };
    let mut r = x_drv_use(m, tp, b, t, x);
    x_push0(&mut r, 5);
    let ys = x_dop(m, tp, b, t, y);
    if x_scal(&ys) { x_push0(&mut r, 3); x_push0(&mut r, 1); x_push0(&mut r, 2); }
    proof {
        assert forall|i: nat, g: DF| #[trigger] drv(*m, *tp, *b, xt_view(t@), i, *rv, *p).contains(g) implies xs_view(r@).contains(g) by {
            assert(dcut(Seq::<DStep>::empty()) == Seq::<DStep>::empty());
            if g == df(seq![], DK::M, dsrc()) { assert(g == sf0(5)); }
            else if !dop(*m, *tp, *b, xt_view(t@), i, *x).union(dcopy(*m, *b, *x, seq![])).contains(g) {
                assert(dscal(xs_view(ys@)) == dscal(dop(*m, *tp, *b, xt_view(t@), i, *y)));
                if g.k == DK::I { assert(g == sf0(3)); } else if g.k == DK::N { assert(g == sf0(1)); } else { assert(g == sf0(2)); }
            }
        }
    }
    r
}

/// A computed scalar from two operands.
pub fn x_drv_bin(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<Vec<XFact>>, x: &Operand, y: &Operand) -> (r: Vec<XFact>)
    requires xt_wf(t@),
    ensures xs_wf(r@), forall|i: nat, g: DF| #[trigger] dbin(dop(*m, *tp, *b, xt_view(t@), i, *x).union(dop(*m, *tp, *b, xt_view(t@), i, *y))).contains(g)
        ==> xs_view(r@).contains(g),
{
    let mut xs = x_dop(m, tp, b, t, x);
    let ys = x_dop(m, tp, b, t, y);
    x_extend(&mut xs, ys);
    let r = x_dbin(&xs);
    proof {
        assert forall|i: nat| dop(*m, *tp, *b, xt_view(t@), i, *x).union(dop(*m, *tp, *b, xt_view(t@), i, *y)) == xs_view(xs@) by {
            assert(dop(*m, *tp, *b, xt_view(t@), i, *x).union(dop(*m, *tp, *b, xt_view(t@), i, *y)) =~= xs_view(xs@));
        }
    }
    r
}

/// The scalar triple from a set of index locals' own bits (`PtrMetadata`, `Len`).
pub fn x_drv_idx(t: &Vec<Vec<XFact>>, ps: &Vec<ProjectionElem>) -> (r: Vec<XFact>)
    ensures xs_wf(r@), forall|g: DF| #[trigger] xs_view(r@).contains(g) <==> g.p == seq![] && (g.k == DK::O || g.k == DK::N || g.k == DK::Z)
        && exists|q: int, h: DF| 0 <= q < idx_locals(ps@).len() && #[trigger] dnode(xt_view(t@), idx_locals(ps@)[q]).contains(h)
            && down(h) && dbits(h.k) && h.l == g.l,
{
    let mut r: Vec<XFact> = Vec::new();
    if x_idx_bits(t, ps) { x_push_onz(&mut r); }
    proof {
        assert forall|g: DF| #[trigger] xs_view(r@).contains(g) <==> g.p == seq![] && (g.k == DK::O || g.k == DK::N || g.k == DK::Z)
            && exists|q: int, h: DF| 0 <= q < idx_locals(ps@).len() && #[trigger] dnode(xt_view(t@), idx_locals(ps@)[q]).contains(h)
                && down(h) && dbits(h.k) && h.l == g.l by {
            if xs_view(r@).contains(g) {
                if !(xs_view(Seq::<XFact>::empty()).contains(g)) {}
                let (q, h) = choose|q: int, h: DF| 0 <= q < idx_locals(ps@).len() && #[trigger] dnode(xt_view(t@), idx_locals(ps@)[q]).contains(h) && down(h) && dbits(h.k);
                let y = idx_locals(ps@)[q];
                let w = choose|w: int| 0 <= w < t@[y as int]@.len() && xf_view(#[trigger] t@[y as int]@[w]) == h;
            }
            if exists|q: int, h: DF| 0 <= q < idx_locals(ps@).len() && #[trigger] dnode(xt_view(t@), idx_locals(ps@)[q]).contains(h)
                && down(h) && dbits(h.k) && h.l == g.l {
                let (q, h) = choose|q: int, h: DF| 0 <= q < idx_locals(ps@).len() && #[trigger] dnode(xt_view(t@), idx_locals(ps@)[q]).contains(h)
                    && down(h) && dbits(h.k) && h.l == g.l;
                let y = idx_locals(ps@)[q];
                let w = choose|w: int| 0 <= w < t@[y as int]@.len() && xf_view(#[trigger] t@[y as int]@[w]) == h;
            }
        }
    }
    r
}

/// `Discriminant(q)`: the scalar triple from the tag facts at the read's root.
pub fn x_drv_disc(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<Vec<XFact>>, rv: &Rvalue, p: &Place) -> (r: Vec<XFact>)
    requires xt_wf(t@), rv is Discriminant,
    ensures xs_wf(r@), forall|i: nat, g: DF| #[trigger] drv(*m, *tp, *b, xt_view(t@), i, *rv, *p).contains(g) ==> xs_view(r@).contains(g),
{
    let q = match rv { Rvalue::Discriminant(q) => q, _ => { proof { assert(false); } return Vec::new(); } };
    let hs = x_dread(m, tp, b, t, q);
    let mut r: Vec<XFact> = Vec::new();
    let mut k: usize = 0;
    let mut hit = false;
    while k < hs.len()
        invariant k <= hs@.len(), !hit ==> forall|w: int| 0 <= w < k ==> !((#[trigger] hs@[w]).k == DK::K && hs@[w].p@.len() == 0),
        decreases hs.len() - k,
    {
        if matches!(hs[k].k, DK::K) && hs[k].p.len() == 0 { hit = true; }
        k += 1;
    }
    if hit { x_push_onz(&mut r); }
    proof {
        assert forall|i: nat, g: DF| #[trigger] drv(*m, *tp, *b, xt_view(t@), i, *rv, *p).contains(g) implies xs_view(r@).contains(g) by {
            let h = choose|h: DF| #[trigger] dread(*m, *tp, *b, xt_view(t@), i, *q).contains(h) && h.p == seq![] && h.k == DK::K && h.l == g.l;
            assert(xs_view(hs@).contains(h));
            let w = choose|w: int| 0 <= w < hs@.len() && xf_view(#[trigger] hs@[w]) == h;
        }
    }
    r
}

/// What rvalue `rv`, assigned to `p`, yields (`drv`), a superset.
pub fn x_drv(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<Vec<XFact>>, rv: &Rvalue, p: &Place, tm: &mut crate::taint_kx::TyM) -> (r: Vec<XFact>)
    requires xt_wf(t@), crate::taint_kx::tym_ok(*m, *old(tm)),
    ensures xs_wf(r@), crate::taint_kx::tym_ok(*m, *final(tm)),
        forall|i: nat, g: DF| #[trigger] drv(*m, *tp, *b, xt_view(t@), i, *rv, *p).contains(g) ==> xs_view(r@).contains(g),
{
    let ghost v = xt_view(t@);
    match rv {
        Rvalue::Use(o, _) => x_drv_use(m, tp, b, t, o),
        Rvalue::Repeat(o, _) => x_drv_use(m, tp, b, t, o),
        Rvalue::CopyForDeref(q) => {
            let mut r = x_dread(m, tp, b, t, q);
            let (s, _) = x_dpath(m, b, q);
            let e: Vec<DStep> = Vec::new();
            let x = x_link(&e, DK::C, q.local, &s);
            proof { lemma_view_push(r@, x); assert(e@ =~= Seq::<DStep>::empty()); }
            r.push(x);
            r
        },
        Rvalue::Cast(ck, o, ty) => {
            let x = x_dop(m, tp, b, t, o);
            let r = x_dcast(m, b, ck, o, *ty, &x, tm);
            proof {
                assert forall|i: nat, g: DF| #[trigger] drv(*m, *tp, *b, v, i, *rv, *p).contains(g) implies xs_view(r@).contains(g) by {
                    assert(dop(*m, *tp, *b, v, i, *o) =~= xs_view(x@));
                }
            }
            r
        },
        Rvalue::UnaryOp(UnOp::PtrMetadata, o) => match o {
            Operand::Copy(q) | Operand::Move(q) => {
                let r = x_drv_idx(t, &q.projection);
                proof { assert(op_idx(*o) == idx_locals(q.projection@)); }
                r
            },
            _ => {
                let r: Vec<XFact> = Vec::new();
                proof { assert(op_idx(*o).len() == 0); }
                r
            },
        },
        Rvalue::UnaryOp(_, o) => {
            let x = x_dop(m, tp, b, t, o);
            let r = x_dbin(&x);
            proof {
                assert forall|i: nat, g: DF| #[trigger] drv(*m, *tp, *b, v, i, *rv, *p).contains(g) implies xs_view(r@).contains(g) by {
                    assert(dop(*m, *tp, *b, v, i, *o) =~= xs_view(x@));
                }
            }
            r
        },
        Rvalue::BinaryOp(op, x, y) => if matches!(op, BinOp::Offset) { x_drv_off(m, tp, b, t, rv, p) } else { x_drv_bin(m, tp, b, t, x, y) },
        Rvalue::CheckedBinaryOp(_, x, y) => x_drv_bin(m, tp, b, t, x, y),
        Rvalue::Aggregate(ak, os) => x_dagg(m, tp, b, t, ak, os, p),
        Rvalue::Ref(_, _, q) => x_dref(m, tp, b, t, q),
        Rvalue::AddressOf(_, q) => x_dref(m, tp, b, t, q),
        Rvalue::Reborrow(_, _, q) => x_dref(m, tp, b, t, q),
        Rvalue::Discriminant(_) => x_drv_disc(m, tp, b, t, rv, p),
        Rvalue::Len(q) => x_drv_idx(t, &q.projection),
        Rvalue::ThreadLocalRef(_) => {
            let r: Vec<XFact> = Vec::new();
            r
        },
        Rvalue::Unknown(_) => {
            let mut r: Vec<XFact> = Vec::new();
            x_push_all(&mut r);
            proof { assert(dcut(Seq::<DStep>::empty()) == Seq::<DStep>::empty()); }
            r
        },
    }
}

} // verus!

verus! {

/// Take row `z` out of the table (leaving it empty), to grow it in place and put it back with `x_put_row`.
pub fn x_take_row(t: &mut Vec<Vec<XFact>>, z: usize) -> (r: Vec<XFact>)
    requires z < old(t)@.len(),
    ensures r == old(t)@[z as int], final(t)@.len() == old(t)@.len(), final(t)@[z as int]@.len() == 0,
        forall|y: int| 0 <= y < old(t)@.len() && y != z ==> final(t)@[y] == old(t)@[y],
{
    let mut n: Vec<XFact> = Vec::new();
    std::mem::swap(&mut n, &mut t[z]);
    n
}

} // verus!

verus! {

// ------------------------------------------------------------------ writes

/// List `b` extends list `a`.
pub open spec fn xs_ext(a: Seq<XFact>, b: Seq<XFact>) -> bool { a.len() <= b.len() && b.subrange(0, a.len() as int) == a }

pub proof fn lemma_ext_view(a: Seq<XFact>, b: Seq<XFact>)
    requires xs_ext(a, b),
    ensures forall|g: DF| #[trigger] xs_view(a).contains(g) ==> xs_view(b).contains(g),
{
    assert forall|g: DF| #[trigger] xs_view(a).contains(g) implies xs_view(b).contains(g) by {
        let q = choose|q: int| 0 <= q < a.len() && xf_view(#[trigger] a[q]) == g;
        assert(b.subrange(0, a.len() as int)[q] == b[q]);
    }
}

/// Holding is kept by a larger set.
pub proof fn lemma_held_mono(a: ISet<DF>, b: ISet<DF>, g: DF)
    requires forall|h: DF| #[trigger] a.contains(h) ==> b.contains(h), dheld(a, g),
    ensures dheld(b, g),
{
    if dsk(g.k) {
        let j = choose|j: int| 0 <= j <= g.p.len() && #[trigger] a.contains(DF { p: g.p.take(j), k: g.k, l: g.l });
        assert(b.contains(DF { p: g.p.take(j), k: g.k, l: g.l }));
    } else if !a.contains(g) {
        let e = choose|e: DF| #[trigger] a.contains(e) && dcover(e, g);
        assert(b.contains(e));
    }
}

pub proof fn lemma_ext_held(a: Seq<XFact>, b: Seq<XFact>)
    requires xs_ext(a, b),
    ensures forall|g: DF| #[trigger] dheld(xs_view(a), g) ==> dheld(xs_view(b), g),
{
    lemma_ext_view(a, b);
    assert forall|g: DF| #[trigger] dheld(xs_view(a), g) implies dheld(xs_view(b), g) by { lemma_held_mono(xs_view(a), xs_view(b), g); }
}

/// `x_add`, as an extension.
pub fn x_add_e(n: &mut Vec<XFact>, g: XFact, ch: &mut bool)
    requires xs_wf(old(n)@), g.p@.len() <= dlim(), g.lp@.len() <= dlim(),
    ensures
        xs_wf(final(n)@), dheld(xs_view(final(n)@), xf_view(g)), xs_ext(old(n)@, final(n)@),
        *final(ch) == (*old(ch) || final(n)@ != old(n)@),
        forall|h: DF| #[trigger] dheld(xs_view(old(n)@), h) ==> dheld(xs_view(final(n)@), h),
{
    let ghost o = n@;
    x_add(n, g, ch);
    proof {
        if n@ != o { assert(n@.subrange(0, o.len() as int) =~= o); } else { assert(n@.subrange(0, o.len() as int) =~= o); }
        lemma_ext_held(o, n@);
    }
}

/// Add every secrecy kind at path `r` from the secret.
pub fn x_add_all(n: &mut Vec<XFact>, r: &Vec<DStep>, ch: &mut bool)
    requires xs_wf(old(n)@),
    ensures xs_wf(final(n)@), xs_ext(old(n)@, final(n)@), *final(ch) == (*old(ch) || final(n)@ != old(n)@),
        forall|h: DF| #[trigger] dheld(xs_view(old(n)@), h) ==> dheld(xs_view(final(n)@), h),
        forall|k: DK| dsk(k) ==> #[trigger] dheld(xs_view(final(n)@), df(r@, k, dsrc())),
{
    let ghost o = n@;
    proof { assert(o.subrange(0, o.len() as int) =~= o); }
    let mut c: usize = 0;
    while c < 6
        invariant c <= 6, xs_wf(n@), xs_ext(o, n@), *ch == (*old(ch) || n@ != o),
            forall|h: DF| #[trigger] dheld(xs_view(o), h) ==> dheld(xs_view(n@), h),
            forall|k: DK| dsk(k) && kcode(k) < c ==> #[trigger] dheld(xs_view(n@), df(r@, k, dsrc())),
        decreases 6 - c,
    {
        let ghost n0 = n@;
        let x = x_sf(x_path_cut(r), x_kind(c));
        x_add_e(n, x, ch);
        proof {
            assert(n@.subrange(0, o.len() as int) =~= n@.subrange(0, n0.len() as int).subrange(0, o.len() as int));
            assert forall|k: DK| dsk(k) && kcode(k) < c + 1 implies #[trigger] dheld(xs_view(n@), df(r@, k, dsrc())) by {
                if kcode(k) == c { assert(x.k == k) by { lemma_kind10(k); } assert(df(r@, k, dsrc()) == xf_view(x)); }
                else { assert(dheld(xs_view(n0), df(r@, k, dsrc()))); }
            }
            if n@ == o { assert(n0 == o) by { assert(n0.len() <= n@.len()); assert(o.len() <= n0.len()); assert(n0 =~= n@.subrange(0, n0.len() as int)); } }
        }
        c += 1;
    }
}

/// `dwr` on node row `n` (its own pub test left to the caller): `v` at `r`; under a pun every secrecy kind of `v`'s
/// sources at `r`; and every kind of the location's sources (`loc`: the secret is one) at `r`.
pub fn x_dwr(n: &mut Vec<XFact>, r: &Vec<DStep>, pn: bool, loc: bool, v: &Vec<XFact>, ch: &mut bool)
    requires xs_wf(old(n)@), xs_wf(v@),
    ensures xs_wf(final(n)@), xs_ext(old(n)@, final(n)@), *final(ch) == (*old(ch) || final(n)@ != old(n)@),
        forall|h: DF| #[trigger] dheld(xs_view(old(n)@), h) ==> dheld(xs_view(final(n)@), h),
        forall|g: DF| #[trigger] xs_view(v@).contains(g) ==> dheld(xs_view(final(n)@), df(r@ + g.p, g.k, g.l)),
        pn ==> forall|g: DF, k: DK| xs_view(v@).contains(g) && dik(g.k) && dsk(k) ==> #[trigger] dheld(xs_view(final(n)@), df(r@, k, g.l)),
        loc ==> forall|k: DK| dsk(k) ==> #[trigger] dheld(xs_view(final(n)@), df(r@, k, dsrc())),
{
    let ghost o = n@;
    proof { assert(o.subrange(0, o.len() as int) =~= o); }
    let mut q: usize = 0;
    let mut sec = false;
    while q < v.len()
        invariant q <= v@.len(), xs_wf(v@), xs_wf(n@), xs_ext(o, n@), *ch == (*old(ch) || n@ != o),
            forall|h: DF| #[trigger] dheld(xs_view(o), h) ==> dheld(xs_view(n@), h),
            forall|w: int| 0 <= w < q ==> #[trigger] dheld(xs_view(n@), df(r@ + xf_view(v@[w]).p, v@[w].k, xf_view(v@[w]).l)),
            sec == exists|w: int| 0 <= w < q && dik(#[trigger] v@[w].k),
        decreases v.len() - q,
    {
        let ghost n0 = n@;
        let np = x_path_cat(r, &v[q].p);
        let x = x_df(&np, &v[q]);
        x_add_e(n, x, ch);
        if x_dik(&v[q].k) { sec = true; }
        proof {
            assert(n@.subrange(0, o.len() as int) =~= n@.subrange(0, n0.len() as int).subrange(0, o.len() as int));
            if n@ == o { assert(n0 =~= n@.subrange(0, n0.len() as int)); }
            assert forall|w: int| 0 <= w < q + 1 implies #[trigger] dheld(xs_view(n@), df(r@ + xf_view(v@[w]).p, v@[w].k, xf_view(v@[w]).l)) by {
                if w < q { assert(dheld(xs_view(n0), df(r@ + xf_view(v@[w]).p, v@[w].k, xf_view(v@[w]).l))); }
            }
            if sec { if !dik(v@[q as int].k) { let w = choose|w: int| 0 <= w < q && dik(#[trigger] v@[w].k); assert(0 <= w < q + 1); } }
        }
        q += 1;
    }
    let ghost n1 = n@;
    if (pn && sec) || loc { x_add_all(n, r, ch); }
    proof {
        if n@ != n1 { assert(n@.subrange(0, o.len() as int) =~= n@.subrange(0, n1.len() as int).subrange(0, o.len() as int)); }
        if n@ == o { assert(n1 =~= n@.subrange(0, n1.len() as int)); }
        assert forall|g: DF| #[trigger] xs_view(v@).contains(g) implies dheld(xs_view(n@), df(r@ + g.p, g.k, g.l)) by {
            let w = choose|w: int| 0 <= w < v@.len() && xf_view(#[trigger] v@[w]) == g;
            assert(dheld(xs_view(n1), df(r@ + xf_view(v@[w]).p, v@[w].k, xf_view(v@[w]).l)));
        }
        if pn {
            assert forall|g: DF, k: DK| xs_view(v@).contains(g) && dik(g.k) && dsk(k) implies #[trigger] dheld(xs_view(n@), df(r@, k, g.l)) by {
                let w = choose|w: int| 0 <= w < v@.len() && xf_view(#[trigger] v@[w]) == g;
                assert(dik(v@[w].k));
            }
        }
    }
}

pub open spec fn x_dsk_spec(k: DK) -> bool { dsk(k) }

} // verus!

verus! {

/// Tables `a` and `b` have the same rows.
pub open spec fn xt_same(a: Seq<Vec<XFact>>, b: Seq<Vec<XFact>>) -> bool {
    a.len() == b.len() && forall|l: int| 0 <= l < a.len() ==> (#[trigger] a[l])@ == b[l]@
}

/// Table `b` extends table `a` row by row.
pub open spec fn xt_ext(a: Seq<Vec<XFact>>, b: Seq<Vec<XFact>>) -> bool {
    a.len() == b.len() && forall|l: int| 0 <= l < a.len() ==> xs_ext((#[trigger] a[l])@, b[l]@)
}

pub proof fn lemma_xt_ext_refl(a: Seq<Vec<XFact>>)
    ensures xt_ext(a, a),
{
    assert forall|l: int| 0 <= l < a.len() implies xs_ext((#[trigger] a[l])@, a[l]@) by { assert(a[l]@.subrange(0, a[l]@.len() as int) =~= a[l]@); }
}

pub proof fn lemma_xt_ext_trans(a: Seq<Vec<XFact>>, b: Seq<Vec<XFact>>, c: Seq<Vec<XFact>>)
    requires xt_ext(a, b), xt_ext(b, c),
    ensures xt_ext(a, c),
{
    assert forall|l: int| 0 <= l < a.len() implies xs_ext((#[trigger] a[l])@, c[l]@) by {
        assert(xs_ext(a[l]@, b[l]@)); assert(xs_ext(b[l]@, c[l]@));
        assert(c[l]@.subrange(0, a[l]@.len() as int) =~= c[l]@.subrange(0, b[l]@.len() as int).subrange(0, a[l]@.len() as int));
    }
}

/// Holding in a table is kept by an extension.
pub proof fn lemma_xt_ext_has(a: Seq<Vec<XFact>>, b: Seq<Vec<XFact>>)
    requires xt_ext(a, b),
    ensures forall|z: nat, g: DF| #[trigger] dhas(xt_view(a), z, g) ==> dhas(xt_view(b), z, g),
{
    assert forall|z: nat, g: DF| #[trigger] dhas(xt_view(a), z, g) implies dhas(xt_view(b), z, g) by {
        if z < a.len() { assert(xs_ext(a[z as int]@, b[z as int]@)); lemma_ext_held(a[z as int]@, b[z as int]@); }
    }
}

/// `dwr` with a stronger pun flag implies it with a weaker one.
pub proof fn lemma_dwr_pn(m: MirCrate, tp: TPol, f: Seq<ISet<DF>>, i: nat, z: nat, r: Seq<DStep>, pn: bool, xpn: bool, ls: ISet<DL>, v: ISet<DF>)
    requires dwr(m, tp, f, i, z, r, xpn, ls, v), pn ==> xpn,
    ensures dwr(m, tp, f, i, z, r, pn, ls, v),
{
}

/// Grow row `z` of table `t` by `dwr` (`pubn`: the node is public, so `dwr` holds as it is).
pub fn x_dwr_at(t: &mut Vec<Vec<XFact>>, z: usize, pubn: bool, r: &Vec<DStep>, pn: bool, loc: bool, v: &Vec<XFact>, ch: &mut bool)
    requires xt_wf(old(t)@), xs_wf(v@),
    ensures xt_wf(final(t)@), xt_ext(old(t)@, final(t)@), *final(ch) == (*old(ch) || !xt_same(old(t)@, final(t)@)),
        !pubn && z < old(t)@.len() ==> {
            let n = xs_view(final(t)@[z as int]@);
            &&& forall|g: DF| #[trigger] xs_view(v@).contains(g) ==> dheld(n, df(r@ + g.p, g.k, g.l))
            &&& pn ==> forall|g: DF, k: DK| xs_view(v@).contains(g) && dik(g.k) && dsk(k) ==> #[trigger] dheld(n, df(r@, k, g.l))
            &&& loc ==> forall|k: DK| dsk(k) ==> #[trigger] dheld(n, df(r@, k, dsrc()))
        },
{
    if pubn || z >= t.len() { proof { lemma_xt_ext_refl(t@); } return; }
    let ghost ch0 = *ch;
    let ghost t0 = t@;
    let mut n = x_take_row(t, z);
    let ghost n0 = n@;
    proof { assert(xs_wf(t0[z as int]@)); }
    x_dwr(&mut n, r, pn, loc, v, ch);
    t.set(z, n);
    proof {
        assert forall|l: int| 0 <= l < t0.len() implies xs_ext((#[trigger] t0[l])@, t@[l]@) by {
            if l == z as int { } else { assert(t@[l] == t0[l]); assert(t0[l]@.subrange(0, t0[l]@.len() as int) =~= t0[l]@); }
        }
        assert forall|l: int| 0 <= l < t@.len() implies xs_wf((#[trigger] t@[l])@) by { if l != z as int { assert(t@[l] == t0[l]); } }
        if n@ == n0 { assert forall|l: int| 0 <= l < t0.len() implies (#[trigger] t0[l])@ == t@[l]@ by { if l != z as int { assert(t@[l] == t0[l]); } } }
        if n@ != n0 { assert(t@[z as int]@ != t0[z as int]@); }
    }
}

} // verus!

verus! {

/// The public-node bits of fn `i` imply `pub_node`.
pub open spec fn pb_ok(m: MirCrate, tp: TPol, i: nat, pb: Seq<bool>) -> bool {
    forall|l: int| 0 <= l < pb.len() && #[trigger] pb[l] ==> pub_node(m, tp, i, l as nat)
}

/// A write of `v` to place `p` (`dwrite`), its location's sources taken from the table before the write.
pub fn x_dwrite(m: &MirCrate, tp: &TPol, b: &Body, t: &mut Vec<Vec<XFact>>, pb: &Vec<bool>, i: usize, p: &Place, v: &Vec<XFact>, ch: &mut bool)
    requires xt_wf(old(t)@), xs_wf(v@), pb_ok(*m, *tp, i as nat, pb@),
    ensures xt_wf(final(t)@), xt_ext(old(t)@, final(t)@), *final(ch) == (*old(ch) || !xt_same(old(t)@, final(t)@)),
        dwr(*m, *tp, xt_view(final(t)@), i as nat, p.local as nat, dpath(*m, *b, *p), wpun(*m, *b, *p),
            dloc(*m, *b, xt_view(old(t)@), i as nat, *p), xs_view(v@)),
{
    let ghost t0 = t@;
    let z = p.local;
    let pubn = z < pb.len() && pb[z];
    let (r, tr) = x_dpath(m, b, p);
    let (full, _) = x_dfull(m, b, p);
    let pn = crate::taint_kx::x_wpun(m, b, p);
    let loc = x_loc_r(m, t, z, &full, &p.projection, tr);
    x_dwr_at(t, z, pubn, &r, pn, loc, v, ch);
    proof {
        let f = xt_view(t@);
        let ls = dloc(*m, *b, xt_view(t0), i as nat, *p);
        assert(ls == dloc_r(*m, xt_view(t0), i as nat, z as nat, full@, p.projection@, tr));
        if !pub_node(*m, *tp, i as nat, z as nat) && z < t0.len() {
            assert(f[z as int] == xs_view(t@[z as int]@));
            assert forall|l: DL, k: DK| #[trigger] ls.contains(l) && dsk(k) implies #[trigger] dhas(f, z as nat, df(r@, k, l)) by {
                assert(ls.contains(l) <==> (loc && l == dsrc()));
            }
        }
        lemma_dwr_pn(*m, *tp, f, i as nat, z as nat, r@, wpun(*m, *b, *p), pn, ls, xs_view(v@));
    }
}

/// A write of `v` through the pointer at place `q` (`dwrite_thru`), its location's sources from the table before.
pub fn x_dwrite_thru(m: &MirCrate, tp: &TPol, b: &Body, t: &mut Vec<Vec<XFact>>, pb: &Vec<bool>, i: usize, q: &Place, v: &Vec<XFact>, ch: &mut bool)
    requires xt_wf(old(t)@), xs_wf(v@), pb_ok(*m, *tp, i as nat, pb@),
    ensures xt_wf(final(t)@), xt_ext(old(t)@, final(t)@), *final(ch) == (*old(ch) || !xt_same(old(t)@, final(t)@)),
        ({
            let r = dfull(*m, *b, *q).push(DStep::Deref);
            dwr(*m, *tp, xt_view(final(t)@), i as nat, q.local as nat, dcut(r), false,
                dloc_r(*m, xt_view(old(t)@), i as nat, q.local as nat, r, q.projection@, dtrunc(*m, *b, *q)), xs_view(v@))
        }),
{
    let ghost t0 = t@;
    let z = q.local;
    let pubn = z < pb.len() && pb[z];
    let (_, tr) = x_dpath(m, b, q);
    let (mut full, _) = x_dfull(m, b, q);
    full.push(DStep::Deref);
    let r = x_path_cut(&full);
    let loc = x_loc_r(m, t, z, &full, &q.projection, tr);
    x_dwr_at(t, z, pubn, &r, false, loc, v, ch);
    proof {
        let f = xt_view(t@);
        let ls = dloc_r(*m, xt_view(t0), i as nat, z as nat, full@, q.projection@, tr);
        if !pub_node(*m, *tp, i as nat, z as nat) && z < t0.len() {
            assert(f[z as int] == xs_view(t@[z as int]@));
            assert forall|l: DL, k: DK| #[trigger] ls.contains(l) && dsk(k) implies #[trigger] dhas(f, z as nat, df(r@, k, l)) by {
                assert(ls.contains(l) <==> (loc && l == dsrc()));
            }
        }
    }
}

} // verus!

verus! {

// ------------------------------------------------------------------ dback

/// A `Y` link at `p` with fact `g`'s label (`g` a link).
pub fn x_ylink(p: &Vec<DStep>, g: &XFact) -> (r: XFact)
    requires !dsk(g.k), g.lp@.len() <= dlim(),
    ensures xf_view(r) == df(p@, DK::Y, xf_view(*g).l), r.p@.len() <= dlim(), r.lp@.len() <= dlim(),
{
    XFact { p: x_path_cut(p), k: DK::Y, l: g.l, lp: x_path_copy(&g.lp), lk: x_dk_copy(&g.lk) }
}

/// The conclusions of `dback` for link `a` and fact `g` of one node, as a predicate on (target, fact).
pub open spec fn dback_c(a: DF, g: DF, y: nat, e: DF) -> bool {
    let xa = a.k == DK::X || a.k == DK::Y;
    let base = if a.k == DK::A { a.p.push(DStep::Deref) } else { a.p };
    y == a.l.l && (
        (dsk(g.k) && !xa && dpre(base, g.p) && e == df(a.l.p + g.p.skip(base.len() as int), g.k, g.l))
        || (dsk(g.k) && (xa || !dpre(base, g.p)) && dcmp(g.p, a.p) && e == df(a.l.p, g.k, g.l))
        || (!dsk(g.k) && !xa && dpre(base, g.p) && (a.k == DK::A || has_deref(g.p.skip(base.len() as int)))
            && e == df(a.l.p + g.p.skip(base.len() as int), g.k, g.l))
        || (!dsk(g.k) && (xa && dpre(a.p, g.p) && has_deref(g.p.skip(a.p.len() as int)) || (g.k == DK::Y || a.k == DK::Y) && dcmp(g.p, a.p))
            && e == df(a.l.p, DK::Y, g.l)))
}

/// The adds list holds pair (y, e).
pub open spec fn ad_has(ad: Seq<(usize, XFact)>, y: nat, e: DF) -> bool {
    exists|w: int| 0 <= w < ad.len() && (#[trigger] ad[w]).0 as nat == y && xf_view(ad[w].1) == e
}

pub open spec fn ad_wf(ad: Seq<(usize, XFact)>) -> bool {
    forall|w: int| 0 <= w < ad.len() ==> (#[trigger] ad[w]).1.p@.len() <= dlim() && ad[w].1.lp@.len() <= dlim()
}

pub proof fn lemma_ad_push(ad: Seq<(usize, XFact)>, x: (usize, XFact))
    ensures forall|y: nat, e: DF| #[trigger] ad_has(ad, y, e) ==> ad_has(ad.push(x), y, e), ad_has(ad.push(x), x.0 as nat, xf_view(x.1)),
{
    assert forall|y: nat, e: DF| #[trigger] ad_has(ad, y, e) implies ad_has(ad.push(x), y, e) by {
        let w = choose|w: int| 0 <= w < ad.len() && (#[trigger] ad[w]).0 as nat == y && xf_view(ad[w].1) == e;
        assert(ad.push(x)[w] == ad[w]);
    }
    assert(ad.push(x)[ad.len() as int] == x);
}

/// The `dback` conclusions of link `a` with fact `g`, onto `ad`.
pub fn x_dback1(a: &XFact, g: &XFact, ad: &mut Vec<(usize, XFact)>)
    requires !dsk(a.k), a.p@.len() <= dlim(), a.lp@.len() <= dlim(), g.p@.len() <= dlim(), g.lp@.len() <= dlim(), ad_wf(old(ad)@),
    ensures ad_wf(final(ad)@), forall|y: nat, e: DF| #[trigger] ad_has(old(ad)@, y, e) ==> ad_has(final(ad)@, y, e),
        forall|y: nat, e: DF| #[trigger] dback_c(xf_view(*a), xf_view(*g), y, e) ==> ad_has(final(ad)@, y, e),
{
    let ghost av = xf_view(*a);
    let ghost gv = xf_view(*g);
    let xa = matches!(a.k, DK::X | DK::Y);
    let mut base = x_path_copy(&a.p);
    if matches!(a.k, DK::A) { base.push(DStep::Deref); }
    proof { assert(base@ == (if av.k == DK::A { av.p.push(DStep::Deref) } else { av.p })); }
    let pre = x_dpre(&base, &g.p);
    let cmp = x_dpre(&g.p, &a.p) || x_dpre(&a.p, &g.p);
    let sec = x_dsk(&g.k);
    let ghost o = ad@;
    if pre && !xa && (sec || matches!(a.k, DK::A) || x_has_deref_from(&g.p, base.len())) {
        let rest = x_path_skip(&g.p, base.len());
        let np = x_path_cat(&a.lp, &rest);
        let e = x_df(&np, g);
        proof { lemma_ad_push(ad@, (a.l, e)); }
        ad.push((a.l, e));
    }
    if sec && (xa || !pre) && cmp {
        let e = x_df(&a.lp, g);
        proof { lemma_ad_push(ad@, (a.l, e)); }
        ad.push((a.l, e));
    }
    if !sec && ((xa && x_dpre(&a.p, &g.p) && x_has_deref_from(&g.p, a.p.len())) || (matches!(g.k, DK::Y) || matches!(a.k, DK::Y)) && cmp) {
        let e = x_ylink(&a.lp, g);
        proof { lemma_ad_push(ad@, (a.l, e)); }
        ad.push((a.l, e));
    }
    proof {
        assert forall|y: nat, e: DF| #[trigger] dback_c(av, gv, y, e) implies ad_has(ad@, y, e) by {
            assert(av.l.l == a.l as nat);
            assert(av.l.p == a.lp@);
            assert(gv.k == g.k);
            if pre { assert(g.p@.skip(base@.len() as int) == gv.p.skip(base@.len() as int)); }
            if xa && dpre(av.p, gv.p) { assert(g.p@.skip(a.p@.len() as int) == gv.p.skip(av.p.len() as int)); }
        }
    }
}

} // verus!

verus! {

/// Add fact `x` to row `y` of the table.
pub fn x_add_at(t: &mut Vec<Vec<XFact>>, y: usize, x: XFact, ch: &mut bool)
    requires xt_wf(old(t)@), x.p@.len() <= dlim(), x.lp@.len() <= dlim(),
    ensures xt_wf(final(t)@), xt_ext(old(t)@, final(t)@), *final(ch) == (*old(ch) || !xt_same(old(t)@, final(t)@)),
        dhas(xt_view(final(t)@), y as nat, xf_view(x)),
{
    if y >= t.len() { proof { lemma_xt_ext_refl(t@); } return; }
    let ghost t0 = t@;
    let mut n = x_take_row(t, y);
    let ghost n0 = n@;
    proof { assert(xs_wf(t0[y as int]@)); }
    x_add_e(&mut n, x, ch);
    t.set(y, n);
    proof {
        assert forall|l: int| 0 <= l < t0.len() implies xs_ext((#[trigger] t0[l])@, t@[l]@) by {
            if l != y as int { assert(t@[l] == t0[l]); assert(t0[l]@.subrange(0, t0[l]@.len() as int) =~= t0[l]@); }
        }
        assert forall|l: int| 0 <= l < t@.len() implies xs_wf((#[trigger] t@[l])@) by { if l != y as int { assert(t@[l] == t0[l]); } }
        if n@ == n0 { assert forall|l: int| 0 <= l < t0.len() implies (#[trigger] t0[l])@ == t@[l]@ by { if l != y as int { assert(t@[l] == t0[l]); } } }
        if n@ != n0 { assert(t@[y as int]@ != t0[y as int]@); }
        assert(xt_view(t@)[y as int] == xs_view(t@[y as int]@));
    }
}

/// Apply every add of `ad` to the table.
pub fn x_apply(t: &mut Vec<Vec<XFact>>, ad: &Vec<(usize, XFact)>, ch: &mut bool)
    requires xt_wf(old(t)@), ad_wf(ad@),
    ensures xt_wf(final(t)@), xt_ext(old(t)@, final(t)@), *final(ch) == (*old(ch) || !xt_same(old(t)@, final(t)@)),
        forall|y: nat, e: DF| #[trigger] ad_has(ad@, y, e) ==> dhas(xt_view(final(t)@), y, e),
{
    let ghost t0 = t@;
    let ghost ch0 = *ch;
    proof { lemma_xt_ext_refl(t0); }
    let mut w: usize = 0;
    while w < ad.len()
        invariant w <= ad@.len(), ad_wf(ad@), xt_wf(t@), xt_ext(t0, t@), *ch == (ch0 || !xt_same(t0, t@)),
            forall|q: int| 0 <= q < w ==> dhas(xt_view(t@), (#[trigger] ad@[q]).0 as nat, xf_view(ad@[q].1)),
        decreases ad.len() - w,
    {
        let ghost t1 = t@;
        let x = x_fact_copy(&ad[w].1);
        proof { assert(ad_wf(ad@)); assert(ad@[w as int].1.p@.len() <= dlim()); }
        x_add_at(t, ad[w].0, x, ch);
        proof {
            lemma_xt_ext_trans(t0, t1, t@);
            lemma_xt_ext_has(t1, t@);
            assert forall|q: int| 0 <= q < w + 1 implies dhas(xt_view(t@), (#[trigger] ad@[q]).0 as nat, xf_view(ad@[q].1)) by {
                if q < w { assert(dhas(xt_view(t1), ad@[q].0 as nat, xf_view(ad@[q].1))); }
            }
            if xt_same(t0, t@) {
                assert(xt_same(t0, t1)) by {
                    assert forall|l: int| 0 <= l < t0.len() implies (#[trigger] t0[l])@ == t1[l]@ by {
                        assert(xs_ext(t0[l]@, t1[l]@)); assert(xs_ext(t1[l]@, t@[l]@));
                        assert(t1[l]@ =~= t@[l]@.subrange(0, t1[l]@.len() as int));
                    }
                }
                assert(xt_same(t1, t@)) by {
                    assert forall|l: int| 0 <= l < t1.len() implies (#[trigger] t1[l])@ == t@[l]@ by {
                        assert(xs_ext(t1[l]@, t@[l]@)); assert(t0[l]@ == t@[l]@); assert(xs_ext(t0[l]@, t1[l]@));
                        assert(t1[l]@ =~= t@[l]@.subrange(0, t1[l]@.len() as int));
                    }
                }
            }
            if !xt_same(t1, t@) && xt_same(t0, t@) {}
            if !xt_same(t0, t1) {
                assert(!xt_same(t0, t@)) by {
                    let l = choose|l: int| 0 <= l < t0.len() && (#[trigger] t0[l])@ != t1[l]@;
                    assert(xs_ext(t0[l]@, t1[l]@)); assert(xs_ext(t1[l]@, t@[l]@));
                    assert(t0[l]@.len() < t1[l]@.len());
                }
            }
            if !xt_same(t1, t@) {
                assert(!xt_same(t0, t@)) by {
                    let l = choose|l: int| 0 <= l < t1.len() && (#[trigger] t1[l])@ != t@[l]@;
                    assert(xs_ext(t0[l]@, t1[l]@)); assert(xs_ext(t1[l]@, t@[l]@));
                    if t1[l]@.len() == t@[l]@.len() { assert(t@[l]@.subrange(0, t@[l]@.len() as int) =~= t@[l]@); }
                    assert(t1[l]@.len() < t@[l]@.len());
                }
            }
        }
        w += 1;
    }
    proof {
        assert forall|y: nat, e: DF| #[trigger] ad_has(ad@, y, e) implies dhas(xt_view(t@), y, e) by {
            let q = choose|q: int| 0 <= q < ad@.len() && (#[trigger] ad@[q]).0 as nat == y && xf_view(ad@[q].1) == e;
        }
    }
}

} // verus!

verus! {

/// `dback` of node `z`'s old facts, concluded in table `f`.
pub open spec fn dback_into(m: MirCrate, tp: TPol, n: ISet<DF>, f: Seq<ISet<DF>>, i: nat) -> bool {
    forall|a: DF, g: DF, y: nat, e: DF| n.contains(a) && n.contains(g) && !dsk(a.k) && !a.l.src && !pub_node(m, tp, i, a.l.l)
        && #[trigger] dback_c(a, g, y, e) ==> dhas(f, y, e)
}

pub proof fn lemma_dback_into(m: MirCrate, tp: TPol, f: Seq<ISet<DF>>, i: nat, z: nat)
    requires dback_into(m, tp, dnode(f, z), f, i),
    ensures dback(m, tp, f, i, z),
{
    assert forall|a: DF, g: DF| #[trigger] dnode(f, z).contains(a) && #[trigger] dnode(f, z).contains(g) && !dsk(a.k) && !a.l.src
        && !pub_node(m, tp, i, a.l.l) implies {
        let xa = a.k == DK::X || a.k == DK::Y;
        let base = if a.k == DK::A { a.p.push(DStep::Deref) } else { a.p };
        &&& dsk(g.k) && !xa && dpre(base, g.p) ==> dhas(f, a.l.l, df(a.l.p + g.p.skip(base.len() as int), g.k, g.l))
        &&& dsk(g.k) && (xa || !dpre(base, g.p)) && dcmp(g.p, a.p) ==> dhas(f, a.l.l, df(a.l.p, g.k, g.l))
        &&& !dsk(g.k) && !xa && dpre(base, g.p) && (a.k == DK::A || has_deref(g.p.skip(base.len() as int)))
            ==> dhas(f, a.l.l, df(a.l.p + g.p.skip(base.len() as int), g.k, g.l))
        &&& !dsk(g.k) && (xa && dpre(a.p, g.p) && has_deref(g.p.skip(a.p.len() as int)) || (g.k == DK::Y || a.k == DK::Y) && dcmp(g.p, a.p))
            ==> dhas(f, a.l.l, df(a.l.p, DK::Y, g.l))
    } by {
        let base = if a.k == DK::A { a.p.push(DStep::Deref) } else { a.p };
        assert(dback_c(a, g, a.l.l, df(a.l.p + g.p.skip(base.len() as int), g.k, g.l)) ==> dhas(f, a.l.l, df(a.l.p + g.p.skip(base.len() as int), g.k, g.l)));
        assert(dback_c(a, g, a.l.l, df(a.l.p, g.k, g.l)) ==> dhas(f, a.l.l, df(a.l.p, g.k, g.l)));
        assert(dback_c(a, g, a.l.l, df(a.l.p, DK::Y, g.l)) ==> dhas(f, a.l.l, df(a.l.p, DK::Y, g.l)));
    }
}

/// `dback` of node `z` (link targets that `pb` marks public are left out, as `dback` exempts them).
pub fn x_dback(t: &mut Vec<Vec<XFact>>, m: &MirCrate, tp: &TPol, pb: &Vec<bool>, i: usize, z: usize, ch: &mut bool)
    requires xt_wf(old(t)@), pb_ok(*m, *tp, i as nat, pb@),
    ensures xt_wf(final(t)@), xt_ext(old(t)@, final(t)@), *final(ch) == (*old(ch) || !xt_same(old(t)@, final(t)@)),
        dback_into(*m, *tp, dnode(xt_view(old(t)@), z as nat), xt_view(final(t)@), i as nat),
{
    let ghost t0 = t@;
    let ghost n0 = dnode(xt_view(t0), z as nat);
    let mut ad: Vec<(usize, XFact)> = Vec::new();
    if z < t.len() {
        let n = &t[z];
        proof { assert(xs_wf(t0[z as int]@)); assert(n0 == xs_view(n@)); }
        let mut q: usize = 0;
        while q < n.len()
            invariant q <= n@.len(), xs_wf(n@), ad_wf(ad@), n0 == xs_view(n@), pb_ok(*m, *tp, i as nat, pb@),
                forall|w: int, g: DF, y: nat, e: DF| #![trigger dback_c(xf_view(n@[w]), g, y, e)] 0 <= w < q && n0.contains(g) && !dsk(n@[w].k) && !pub_node(*m, *tp, i as nat, n@[w].l as nat)
                    && dback_c(xf_view(n@[w]), g, y, e) ==> ad_has(ad@, y, e),
            decreases n.len() - q,
        {
            let a = &n[q];
            let ghost ad0 = ad@;
            if !x_dsk(&a.k) && !(a.l < pb.len() && pb[a.l]) {
                let mut k: usize = 0;
                while k < n.len()
                    invariant k <= n@.len(), q < n@.len(), *a == n@[q as int], xs_wf(n@), ad_wf(ad@), !dsk(a.k),
                        forall|y: nat, e: DF| #[trigger] ad_has(ad0, y, e) ==> ad_has(ad@, y, e),
                        forall|w: int, y: nat, e: DF| 0 <= w < k && #[trigger] dback_c(xf_view(*a), xf_view(n@[w]), y, e) ==> ad_has(ad@, y, e),
                    decreases n.len() - k,
                {
                    let ghost ad1 = ad@;
                    x_dback1(a, &n[k], &mut ad);
                    proof {
                        assert forall|w: int, y: nat, e: DF| 0 <= w < k + 1 && #[trigger] dback_c(xf_view(*a), xf_view(n@[w]), y, e) implies ad_has(ad@, y, e) by {
                            if w < k { assert(ad_has(ad1, y, e)); }
                        }
                    }
                    k += 1;
                }
                proof {
                    assert forall|w: int, g: DF, y: nat, e: DF| #![trigger dback_c(xf_view(n@[w]), g, y, e)] 0 <= w < q + 1 && n0.contains(g) && !dsk(n@[w].k) && !pub_node(*m, *tp, i as nat, n@[w].l as nat)
                        && dback_c(xf_view(n@[w]), g, y, e) implies ad_has(ad@, y, e) by {
                        if w < q { assert(ad_has(ad0, y, e)); }
                        else {
                            let k2 = choose|k2: int| 0 <= k2 < n@.len() && xf_view(#[trigger] n@[k2]) == g;
                            assert(dback_c(xf_view(*a), xf_view(n@[k2]), y, e));
                        }
                    }
                }
            } else {
                proof {
                    assert forall|w: int, g: DF, y: nat, e: DF| #![trigger dback_c(xf_view(n@[w]), g, y, e)] 0 <= w < q + 1 && n0.contains(g) && !dsk(n@[w].k) && !pub_node(*m, *tp, i as nat, n@[w].l as nat)
                        && dback_c(xf_view(n@[w]), g, y, e) implies ad_has(ad@, y, e) by {
                        if w < q { assert(ad_has(ad0, y, e)); }
                        else if !dsk(a.k) {
                            assert(a.l < pb@.len() && pb@[a.l as int]);
                            assert(pub_node(*m, *tp, i as nat, (a.l as int) as nat));
                        }
                    }
                }
            }
            q += 1;
        }
    }
    x_apply(t, &ad, ch);
    proof {
        assert forall|a: DF, g: DF, y: nat, e: DF| n0.contains(a) && n0.contains(g) && !dsk(a.k) && !a.l.src && !pub_node(*m, *tp, i as nat, a.l.l)
            && #[trigger] dback_c(a, g, y, e) implies dhas(xt_view(t@), y, e) by {
            let w = choose|w: int| 0 <= w < t0[z as int]@.len() && xf_view(#[trigger] t0[z as int]@[w]) == a;
            assert(!dsk(t0[z as int]@[w].k));
            assert(a.l.l == t0[z as int]@[w].l as nat);
            assert(ad_has(ad@, y, e));
        }
    }
}

} // verus!

verus! {

// ------------------------------------------------------------------ statements

/// `dwr` holds for any smaller value set and location sources.
pub proof fn lemma_dwr_sub(m: MirCrate, tp: TPol, f: Seq<ISet<DF>>, i: nat, z: nat, r: Seq<DStep>, pn: bool, ls: ISet<DL>, ls2: ISet<DL>, v: ISet<DF>, v2: ISet<DF>)
    requires dwr(m, tp, f, i, z, r, pn, ls2, v2), forall|g: DF| #[trigger] v.contains(g) ==> v2.contains(g),
        forall|l: DL| #[trigger] ls.contains(l) ==> ls2.contains(l),
    ensures dwr(m, tp, f, i, z, r, pn, ls, v),
{
    if !pub_node(m, tp, i, z) {
        assert forall|g: DF| #[trigger] v.contains(g) implies dhas(f, z, df(r + g.p, g.k, g.l)) by { assert(v2.contains(g)); }
        if pn {
            assert forall|g: DF, k: DK| v.contains(g) && dik(g.k) && dsk(k) implies #[trigger] dhas(f, z, df(r, k, g.l)) by { assert(v2.contains(g)); }
        }
        assert forall|l: DL, k: DK| #[trigger] ls.contains(l) && dsk(k) implies #[trigger] dhas(f, z, df(r, k, l)) by { assert(ls2.contains(l)); }
    }
}

/// Same rows, same view.
pub proof fn lemma_same_view(a: Seq<Vec<XFact>>, b: Seq<Vec<XFact>>)
    requires xt_same(a, b),
    ensures xt_view(a) == xt_view(b),
{
    assert(xt_view(a) =~= xt_view(b)) by {
        assert forall|l: int| 0 <= l < a.len() implies xt_view(a)[l] == xt_view(b)[l] by { assert(a[l]@ == b[l]@); }
    }
}

/// `dmis(o)`, exactly.
pub fn x_dmis(v: &Vec<XFact>) -> (r: bool)
    ensures r == exists|h: DF| #[trigger] xs_view(v@).contains(h) && down(h) && h.k == DK::M,
{
    let mut k: usize = 0;
    while k < v.len()
        invariant k <= v@.len(), forall|q: int| 0 <= q < k ==> !(down(xf_view(#[trigger] v@[q])) && v@[q].k == DK::M),
        decreases v.len() - k,
    {
        if matches!(v[k].k, DK::M) && !x_has_deref_from(&v[k].p, 0) {
            proof { assert(v@[k as int].p@.skip(0) == v@[k as int].p@); assert(xs_view(v@).contains(xf_view(v@[k as int]))); }
            return true;
        }
        proof { assert(v@[k as int].p@.skip(0) == v@[k as int].p@); }
        k += 1;
    }
    proof {
        assert forall|h: DF| #[trigger] xs_view(v@).contains(h) implies !(down(h) && h.k == DK::M) by {
            let q = choose|q: int| 0 <= q < v@.len() && xf_view(#[trigger] v@[q]) == h;
        }
    }
    false
}

/// What a `copy_nonoverlapping` writes through its destination (the union of `dcno_into`'s four sets).
pub open spec fn dcno_v(m: MirCrate, b: Body, s: ISet<DF>, mis: bool, cnt: ISet<DL>, src: Operand) -> ISet<DF> {
    ISet::new(|g: DF| exists|h: DF| #[trigger] s.contains(h) && h.p.len() > 0 && h.p[0] == DStep::Deref
        && (if mis { g == DF { p: seq![], k: h.k, l: h.l } } else { g == DF { p: h.p.skip(1), k: h.k, l: h.l } }))
    .union(ISet::new(|g: DF| exists|h: DF| #[trigger] s.contains(h) && h.p == Seq::<DStep>::empty() && dsk(h.k) && g == h))
    .union(dmem_link(m, b, seq![], src, mis))
    .union(dalls(seq![], cnt))
}

pub proof fn lemma_dcno_v(m: MirCrate, tp: TPol, b: Body, f: Seq<ISet<DF>>, i: nat, q: Place, s: ISet<DF>, mis: bool, cnt: ISet<DL>, src: Operand)
    requires dwrite_thru(m, tp, b, f, i, q, dcno_v(m, b, s, mis, cnt, src)),
    ensures dcno_into(m, tp, b, f, i, q, s, mis, cnt, dmem_link(m, b, seq![], src, mis)),
{
    let r = dfull(m, b, q).push(DStep::Deref);
    let ls = dloc_r(m, f, i, q.local as nat, r, q.projection@, dtrunc(m, b, q));
    let all = dcno_v(m, b, s, mis, cnt, src);
    let v1 = ISet::new(|g: DF| exists|h: DF| #[trigger] s.contains(h) && h.p.len() > 0 && h.p[0] == DStep::Deref
        && (if mis { g == DF { p: seq![], k: h.k, l: h.l } } else { g == DF { p: h.p.skip(1), k: h.k, l: h.l } }));
    let v2 = ISet::new(|g: DF| exists|h: DF| #[trigger] s.contains(h) && h.p == Seq::<DStep>::empty() && dsk(h.k) && g == h);
    lemma_dwr_sub(m, tp, f, i, q.local as nat, dcut(r), false, ls, ls, v1, all);
    lemma_dwr_sub(m, tp, f, i, q.local as nat, dcut(r), false, ls, ls, v2, all);
    lemma_dwr_sub(m, tp, f, i, q.local as nat, dcut(r), false, ls, ls, dmem_link(m, b, seq![], src, mis), all);
    lemma_dwr_sub(m, tp, f, i, q.local as nat, dcut(r), false, ls, ls, dalls(seq![], cnt), all);
}

/// `dcno_v`, a superset.
pub fn x_dcno_v(m: &MirCrate, b: &Body, s: &Vec<XFact>, mis: bool, cnt: bool, src: &Operand) -> (r: Vec<XFact>)
    requires xs_wf(s@),
    ensures xs_wf(r@), forall|cn: ISet<DL>, g: DF| (forall|l: DL| #[trigger] cn.contains(l) ==> cnt && l == dsrc())
        && #[trigger] dcno_v(*m, *b, xs_view(s@), mis, cn, *src).contains(g) ==> xs_view(r@).contains(g),
{
    let mut out: Vec<XFact> = Vec::new();
    let mut k: usize = 0;
    while k < s.len()
        invariant k <= s@.len(), xs_wf(s@), xs_wf(out@),
            forall|w: int, g: DF| #![trigger s@[w], xs_view(out@).contains(g)] 0 <= w < k && ((
                s@[w].p@.len() > 0 && s@[w].p@[0] == DStep::Deref && (if mis { g == DF { p: seq![], k: s@[w].k, l: xf_view(s@[w]).l } }
                    else { g == DF { p: s@[w].p@.skip(1), k: s@[w].k, l: xf_view(s@[w]).l } }))
                || (s@[w].p@.len() == 0 && dsk(s@[w].k) && g == xf_view(s@[w]))) ==> xs_view(out@).contains(g),
        decreases s.len() - k,
    {
        let h = &s[k];
        if h.p.len() > 0 && matches!(h.p[0], DStep::Deref) {
            let np = if mis { Vec::new() } else { x_path_skip(&h.p, 1) };
            let x = XFact { p: np, k: x_dk_copy(&h.k), l: h.l, lp: x_path_copy(&h.lp), lk: x_dk_copy(&h.lk) };
            proof { lemma_view_push(out@, x); }
            out.push(x);
        } else if h.p.len() == 0 && x_dsk(&h.k) {
            let x = x_fact_copy(h);
            proof { lemma_view_push(out@, x); }
            out.push(x);
        }
        k += 1;
    }
    let ghost o1 = out@;
    match src {
        Operand::Copy(q) | Operand::Move(q) => {
            let (pr, tr) = x_dpath(m, b, q);
            let e: Vec<DStep> = Vec::new();
            let x = if mis || tr { x_link(&e, DK::X, q.local, &pr) } else {
                let (mut fl, _) = x_dfull(m, b, q);
                fl.push(DStep::Deref);
                x_link(&e, DK::C, q.local, &fl)
            };
            proof { lemma_view_push(out@, x); assert(e@ =~= Seq::<DStep>::empty()); }
            out.push(x);
        },
        _ => {},
    }
    let ghost o2 = out@;
    if cnt { x_push_all(&mut out); }
    proof {
        assert forall|cn: ISet<DL>, g: DF| (forall|l: DL| #[trigger] cn.contains(l) ==> cnt && l == dsrc())
            && #[trigger] dcno_v(*m, *b, xs_view(s@), mis, cn, *src).contains(g) implies xs_view(out@).contains(g) by {
            assert(dcut(Seq::<DStep>::empty()) == Seq::<DStep>::empty());
            if exists|h: DF| #[trigger] xs_view(s@).contains(h) && h.p.len() > 0 && h.p[0] == DStep::Deref
                && (if mis { g == DF { p: seq![], k: h.k, l: h.l } } else { g == DF { p: h.p.skip(1), k: h.k, l: h.l } }) {
                let h = choose|h: DF| #[trigger] xs_view(s@).contains(h) && h.p.len() > 0 && h.p[0] == DStep::Deref
                    && (if mis { g == DF { p: seq![], k: h.k, l: h.l } } else { g == DF { p: h.p.skip(1), k: h.k, l: h.l } });
                let w = choose|w: int| 0 <= w < s@.len() && xf_view(#[trigger] s@[w]) == h;
                assert(xs_view(o1).contains(g));
            } else if exists|h: DF| #[trigger] xs_view(s@).contains(h) && h.p == Seq::<DStep>::empty() && dsk(h.k) && g == h {
                let h = choose|h: DF| #[trigger] xs_view(s@).contains(h) && h.p == Seq::<DStep>::empty() && dsk(h.k) && g == h;
                let w = choose|w: int| 0 <= w < s@.len() && xf_view(#[trigger] s@[w]) == h;
                assert(xs_view(o1).contains(g));
            } else if dmem_link(*m, *b, seq![], *src, mis).contains(g) {
                assert(xs_view(o2).contains(g));
            }
        }
    }
    out
}

/// Statement `s` of fn `i`: its rule's conclusions are added; when the table did not change, `d_stmt` holds.
pub fn x_dstmt(m: &MirCrate, tp: &TPol, b: &Body, t: &mut Vec<Vec<XFact>>, pb: &Vec<bool>, i: usize, s: &Statement,
    tm: &mut crate::taint_kx::TyM, ch: &mut bool)
    requires xt_wf(old(t)@), pb_ok(*m, *tp, i as nat, pb@), crate::taint_kx::tym_ok(*m, *old(tm)),
    ensures xt_wf(final(t)@), xt_ext(old(t)@, final(t)@), *final(ch) == (*old(ch) || !xt_same(old(t)@, final(t)@)),
        crate::taint_kx::tym_ok(*m, *final(tm)),
        xt_same(old(t)@, final(t)@) ==> d_stmt(*m, *tp, *b, xt_view(final(t)@), i as nat, *s),
{
    let ghost t0 = t@;
    match &s.kind {
        StatementKind::Assign(p, rv) => {
            let v = x_drv(m, tp, b, t, rv, p, tm);
            x_dwrite(m, tp, b, t, pb, i, p, &v, ch);
            proof {
                if xt_same(t0, t@) {
                    lemma_same_view(t0, t@);
                    let f = xt_view(t@);
                    lemma_dwr_sub(*m, *tp, f, i as nat, p.local as nat, dpath(*m, *b, *p), wpun(*m, *b, *p),
                        dloc(*m, *b, f, i as nat, *p), dloc(*m, *b, f, i as nat, *p), drv(*m, *tp, *b, f, i as nat, *rv, *p), xs_view(v@));
                }
            }
        },
        StatementKind::SetDiscriminant { place, variant_index: _ } => {
            let v: Vec<XFact> = Vec::new();
            x_dwrite(m, tp, b, t, pb, i, place, &v, ch);
            proof {
                if xt_same(t0, t@) {
                    lemma_same_view(t0, t@);
                    let f = xt_view(t@);
                    lemma_dwr_sub(*m, *tp, f, i as nat, place.local as nat, dpath(*m, *b, *place), wpun(*m, *b, *place),
                        dloc(*m, *b, f, i as nat, *place), dloc(*m, *b, f, i as nat, *place), ISet::empty(), xs_view(v@));
                }
            }
        },
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(x)) => {
            let sv = x_dop(m, tp, b, t, &x.src);
            let dv = x_dop(m, tp, b, t, &x.dst);
            let cv = x_dop(m, tp, b, t, &x.count);
            let mis = x_dmis(&sv) || x_dmis(&dv);
            let cnt = x_scal(&cv);
            let v = x_dcno_v(m, b, &sv, mis, cnt, &x.src);
            match &x.dst {
                Operand::Copy(q) | Operand::Move(q) => {
                    x_dwrite_thru(m, tp, b, t, pb, i, q, &v, ch);
                    proof {
                        if xt_same(t0, t@) {
                            lemma_same_view(t0, t@);
                            let f = xt_view(t@);
                            let s0 = dop(*m, *tp, *b, f, i as nat, x.src);
                            let cn = dscal(dop(*m, *tp, *b, f, i as nat, x.count));
                            let mis0 = dmis(*m, *tp, *b, f, i as nat, x.src) || dmis(*m, *tp, *b, f, i as nat, x.dst);
                            assert(s0 =~= xs_view(sv@));
                            assert(dop(*m, *tp, *b, f, i as nat, x.dst) =~= xs_view(dv@));
                            assert(mis0 == mis);
                            assert(dop(*m, *tp, *b, f, i as nat, x.count) =~= xs_view(cv@));
                            assert(cn =~= dscal(xs_view(cv@)));
                            let r = dfull(*m, *b, *q).push(DStep::Deref);
                            let ls = dloc_r(*m, f, i as nat, q.local as nat, r, q.projection@, dtrunc(*m, *b, *q));
                            lemma_dwr_sub(*m, *tp, f, i as nat, q.local as nat, dcut(r), false, ls, ls, dcno_v(*m, *b, s0, mis, cn, x.src), xs_view(v@));
                            lemma_dcno_v(*m, *tp, *b, f, i as nat, *q, s0, mis, cn, x.src);
                        }
                    }
                },
                _ => { proof { lemma_xt_ext_refl(t@); } },
            }
        },
        _ => { proof { lemma_xt_ext_refl(t@); assert(xt_same(t0, t@)) by { assert forall|l: int| 0 <= l < t0.len() implies (#[trigger] t0[l])@ == t@[l]@ by {} } } },
    }
}

} // verus!

verus! {

// ------------------------------------------------------------------ calls

/// `dredir(n, lp)`, exactly.
pub fn x_dredir(n: &Vec<XFact>, lp: &Vec<DStep>) -> (r: bool)
    ensures r == dredir(xs_view(n@), lp@),
{
    let mut k: usize = 0;
    while k < n.len()
        invariant k <= n@.len(), forall|q: int| 0 <= q < k ==> !(!dsk((#[trigger] n@[q]).k) && dpre(n@[q].p@, lp@) && has_deref(lp@.skip(n@[q].p@.len() as int))),
        decreases n.len() - k,
    {
        let e = &n[k];
        if !x_dsk(&e.k) && x_dpre(&e.p, lp) && x_has_deref_from(lp, e.p.len()) {
            proof { assert(xs_view(n@).contains(xf_view(n@[k as int]))); }
            return true;
        }
        k += 1;
    }
    proof {
        assert forall|e: DF| #[trigger] xs_view(n@).contains(e) implies !(!dsk(e.k) && dpre(e.p, lp@) && has_deref(lp@.skip(e.p.len() as int))) by {
            let q = choose|q: int| 0 <= q < n@.len() && xf_view(#[trigger] n@[q]) == e;
        }
    }
    false
}

/// `dopq(args, dest, p)` onto `out`.
pub fn x_dopq(m: &MirCrate, b: &Body, args: &Vec<Operand>, dest: &Place, p: &Vec<DStep>, out: &mut Vec<XFact>)
    requires xs_wf(old(out)@),
    ensures xs_wf(final(out)@), forall|g: DF| #[trigger] xs_view(old(out)@).contains(g) ==> xs_view(final(out)@).contains(g),
        forall|g: DF| #[trigger] dopq(*m, *b, args@, *dest, p@).contains(g) ==> xs_view(final(out)@).contains(g),
{
    let ghost o = out@;
    let (dr, _) = x_dpath(m, b, dest);
    let x = x_link(p, DK::X, dest.local, &dr);
    proof { lemma_view_push(out@, x); }
    out.push(x);
    let mut k: usize = 0;
    while k < args.len()
        invariant k <= args@.len(), xs_wf(out@), forall|g: DF| #[trigger] xs_view(o).contains(g) ==> xs_view(out@).contains(g),
            xs_view(out@).contains(dlink(p@, DK::X, dest.local as nat, dpath(*m, *b, *dest))),
            forall|w: int| 0 <= w < k ==> match #[trigger] args@[w] {
                Operand::Copy(q) => xs_view(out@).contains(dlink(p@, DK::X, q.local as nat, dpath(*m, *b, q))),
                Operand::Move(q) => xs_view(out@).contains(dlink(p@, DK::X, q.local as nat, dpath(*m, *b, q))),
                _ => true,
            },
        decreases args.len() - k,
    {
        match &args[k] {
            Operand::Copy(q) | Operand::Move(q) => {
                let (qr, _) = x_dpath(m, b, q);
                let x = x_link(p, DK::X, q.local, &qr);
                proof { lemma_view_push(out@, x); }
                out.push(x);
            },
            _ => {},
        }
        k += 1;
    }
    proof {
        assert forall|g: DF| #[trigger] dopq(*m, *b, args@, *dest, p@).contains(g) implies xs_view(out@).contains(g) by {
            if g != dlink(p@, DK::X, dest.local as nat, dpath(*m, *b, *dest)) {
                let w = choose|w: int| 0 <= w < args@.len() && match #[trigger] args@[w] {
                    Operand::Copy(q) => g == dlink(p@, DK::X, q.local as nat, dpath(*m, *b, q)),
                    Operand::Move(q) => g == dlink(p@, DK::X, q.local as nat, dpath(*m, *b, q)),
                    _ => false,
                };
            }
        }
    }
}

/// `dret1(args, dest, fy, g)` onto `out`, a superset (`fy`: the callee instance's nodes).
pub fn x_dret1(m: &MirCrate, b: &Body, args: &Vec<Operand>, dest: &Place, fy: &Vec<Vec<XFact>>, g: &XFact, out: &mut Vec<XFact>)
    requires xs_wf(old(out)@), g.p@.len() <= dlim(), g.lp@.len() <= dlim(),
    ensures xs_wf(final(out)@), forall|e: DF| #[trigger] xs_view(old(out)@).contains(e) ==> xs_view(final(out)@).contains(e),
        forall|e: DF| #[trigger] dret1(*m, *b, args@, *dest, xt_view(fy@), xf_view(*g)).contains(e) ==> xs_view(final(out)@).contains(e),
{
    let ghost gv = xf_view(*g);
    if x_dsk(&g.k) {
        let x = x_fact_copy(g);
        proof { lemma_view_push(out@, x); }
        out.push(x);
        return;
    }
    let l = g.l;
    if 1 <= l && l <= args.len() {
        let rd = if l < fy.len() { x_dredir(&fy[l], &g.lp) } else { false };
        proof {
            if l < fy@.len() { assert(dnode(xt_view(fy@), l as nat) == xs_view(fy@[l as int]@)); }
            else { assert(dnode(xt_view(fy@), l as nat) == ISet::<DF>::empty()); assert(!dredir(ISet::<DF>::empty(), g.lp@)); }
        }
        if !rd {
            match &args[l - 1] {
                Operand::Copy(q) | Operand::Move(q) => {
                    let (fl, _) = x_dfull(m, b, q);
                    let (_, tr) = x_dpath(m, b, q);
                    if !tr {
                        let np = x_path_cat(&fl, &g.lp);
                        let x = XFact { p: x_path_copy(&g.p), k: x_dk_copy(&g.k), l: q.local, lp: x_path_cut(&np), lk: x_dk_copy(&g.k) };
                        proof {
                            lemma_view_push(out@, x);
                            assert(g.p@.len() <= dlim());
                            assert(dcut(g.p@) == g.p@);
                            assert(xf_view(x) == df(gv.p, gv.k, dlab(q.local as nat, dfull(*m, *b, *q) + gv.l.p, gv.k)));
                        }
                        out.push(x);
                        return;
                    }
                },
                _ => {},
            }
        }
    }
    if matches!(g.k, DK::A) && !x_has_deref_from(&g.lp, 0) {
        proof { assert(g.lp@.skip(0) == g.lp@); }
        return;
    }
    proof { assert(g.lp@.skip(0) == g.lp@); }
    x_dopq(m, b, args, dest, &g.p, out);
}

} // verus!

verus! {

/// `dret` of node `l` of the callee (`back`: only `dback_set`'s part), a superset.
pub fn x_dret_node(m: &MirCrate, b: &Body, args: &Vec<Operand>, dest: &Place, fy: &Vec<Vec<XFact>>, l: usize, back: bool) -> (r: Vec<XFact>)
    requires xt_wf(fy@),
    ensures xs_wf(r@),
        !back ==> forall|e: DF| #[trigger] dret(*m, *b, args@, *dest, xt_view(fy@), dnode(xt_view(fy@), l as nat)).contains(e) ==> xs_view(r@).contains(e),
        back ==> forall|e: DF| #[trigger] dret(*m, *b, args@, *dest, xt_view(fy@), dback_set(xt_view(fy@), l as nat)).contains(e) ==> xs_view(r@).contains(e),
{
    let mut out: Vec<XFact> = Vec::new();
    if l >= fy.len() {
        proof {
            assert forall|e: DF| #[trigger] dret(*m, *b, args@, *dest, xt_view(fy@), dnode(xt_view(fy@), l as nat)).contains(e) implies false by {}
            assert forall|e: DF| #[trigger] dret(*m, *b, args@, *dest, xt_view(fy@), dback_set(xt_view(fy@), l as nat)).contains(e) implies false by {}
        }
        return out;
    }
    let n = &fy[l];
    proof { assert(xs_wf(fy@[l as int]@)); assert(dnode(xt_view(fy@), l as nat) == xs_view(n@)); }
    let mut k: usize = 0;
    while k < n.len()
        invariant k <= n@.len(), xs_wf(n@), xs_wf(out@), xt_wf(fy@), l < fy@.len(), *n == fy@[l as int],
            forall|w: int, e: DF| #![trigger n@[w], xs_view(out@).contains(e)] 0 <= w < k && (!back || dsk(n@[w].k) || has_deref(n@[w].p@))
                && dret1(*m, *b, args@, *dest, xt_view(fy@), xf_view(n@[w])).contains(e) ==> xs_view(out@).contains(e),
        decreases n.len() - k,
    {
        let ghost o = out@;
        if !back || x_dsk(&n[k].k) || x_has_deref_from(&n[k].p, 0) {
            proof { assert(n@[k as int].p@.skip(0) == n@[k as int].p@); }
            x_dret1(m, b, args, dest, fy, &n[k], &mut out);
        } else {
            proof { assert(n@[k as int].p@.skip(0) == n@[k as int].p@); }
        }
        proof {
            assert forall|w: int, e: DF| #![trigger n@[w], xs_view(out@).contains(e)] 0 <= w < k + 1 && (!back || dsk(n@[w].k) || has_deref(n@[w].p@))
                && dret1(*m, *b, args@, *dest, xt_view(fy@), xf_view(n@[w])).contains(e) implies xs_view(out@).contains(e) by {
                if w < k { assert(xs_view(o).contains(e)); }
            }
        }
        k += 1;
    }
    proof {
        assert forall|e: DF| #[trigger] dret(*m, *b, args@, *dest, xt_view(fy@), dnode(xt_view(fy@), l as nat)).contains(e) && !back implies xs_view(out@).contains(e) by {
            let g = choose|g: DF| #[trigger] dnode(xt_view(fy@), l as nat).contains(g) && dret1(*m, *b, args@, *dest, xt_view(fy@), g).contains(e);
            let w = choose|w: int| 0 <= w < n@.len() && xf_view(#[trigger] n@[w]) == g;
        }
        assert forall|e: DF| #[trigger] dret(*m, *b, args@, *dest, xt_view(fy@), dback_set(xt_view(fy@), l as nat)).contains(e) && back implies xs_view(out@).contains(e) by {
            let g = choose|g: DF| #[trigger] dback_set(xt_view(fy@), l as nat).contains(g) && dret1(*m, *b, args@, *dest, xt_view(fy@), g).contains(e);
            let w = choose|w: int| 0 <= w < n@.len() && xf_view(#[trigger] n@[w]) == g;
        }
    }
    out
}

} // verus!

verus! {

// ------------------------------------------------------------------ contexts and instances

pub type XPair = (Vec<DStep>, DK);

pub open spec fn xc_view(v: Seq<XPair>) -> ISet<(Seq<DStep>, DK)> {
    ISet::new(|x: (Seq<DStep>, DK)| exists|q: int| 0 <= q < v.len() && (#[trigger] v[q]).0@ == x.0 && v[q].1 == x.1)
}

pub open spec fn xc_wf(v: Seq<XPair>) -> bool { forall|q: int| 0 <= q < v.len() ==> (#[trigger] v[q]).0@.len() <= dlim() && dsk(v[q].1) }

/// `cheld(c, (p, k))`, exactly: some pair of kind `k` lies at a prefix of `p`.
pub fn x_cheld(c: &Vec<XPair>, p: &Vec<DStep>, k: &DK) -> (r: bool)
    ensures r == cheld(xc_view(c@), (p@, *k)),
{
    let mut q: usize = 0;
    while q < c.len()
        invariant q <= c@.len(), forall|w: int| 0 <= w < q ==> !((#[trigger] c@[w]).1 == *k && dpre(c@[w].0@, p@)),
        decreases c.len() - q,
    {
        if x_dk_eq(&c[q].1, k) && x_dpre(&c[q].0, p) {
            proof {
                let j = c@[q as int].0@.len() as int;
                assert(p@.take(j) == c@[q as int].0@);
                assert(c@[q as int].1 == *k);
                assert(xc_view(c@).contains((p@.take(j), *k)));
                assert(0 <= j <= p@.len());
                let x = (p@, *k);
                assert(x.0.take(j) == p@.take(j));
                assert(xc_view(c@).contains((x.0.take(j), x.1)));
                assert(cheld(xc_view(c@), x));
            }
            return true;
        }
        q += 1;
    }
    proof {
        assert forall|j: int| 0 <= j <= p@.len() implies !#[trigger] xc_view(c@).contains((p@.take(j), *k)) by {
            if xc_view(c@).contains((p@.take(j), *k)) {
                let w = choose|w: int| 0 <= w < c@.len() && (#[trigger] c@[w]).0@ == p@.take(j) && c@[w].1 == *k;
                assert(dpre(c@[w].0@, p@));
            }
        }
    }
    false
}

/// Add pair `(p, k)` to a context row unless it is held.
pub fn x_cadd(c: &mut Vec<XPair>, p: &Vec<DStep>, k: &DK, ch: &mut bool)
    requires xc_wf(old(c)@), p@.len() <= dlim(), dsk(*k),
    ensures xc_wf(final(c)@), cheld(xc_view(final(c)@), (p@, *k)), *final(ch) == (*old(ch) || final(c)@.len() != old(c)@.len()),
        forall|x: (Seq<DStep>, DK)| #[trigger] xc_view(old(c)@).contains(x) ==> xc_view(final(c)@).contains(x),
        final(c)@.len() >= old(c)@.len(),
        final(c)@.len() == old(c)@.len() ==> final(c)@ == old(c)@,
        final(c)@.len() != old(c)@.len() ==> xc_view(final(c)@).contains((p@, *k)) && !xc_view(old(c)@).contains((p@, *k)),
{
    if x_cheld(c, p, k) { return; }
    proof {
        assert(p@.take(p@.len() as int) == p@);
        if xc_view(c@).contains((p@, *k)) { assert(xc_view(c@).contains((p@.take(p@.len() as int), *k))); }
    }
    let ghost o = c@;
    c.push((x_path_copy(p), x_dk_copy(k)));
    proof {
        assert(c@[o.len() as int].0@ == p@);
        assert(p@.take(p@.len() as int) == p@);
        assert(xc_view(c@).contains((p@.take(p@.len() as int), *k)));
        assert forall|x: (Seq<DStep>, DK)| #[trigger] xc_view(o).contains(x) implies xc_view(c@).contains(x) by {
            let w = choose|w: int| 0 <= w < o.len() && (#[trigger] o[w]).0@ == x.0 && o[w].1 == x.1;
            assert(c@[w] == o[w]);
        }
    }
    *ch = true;
}

} // verus!

verus! {

// ------------------------------------------------------------------ one instance's own rules

/// An extension chain that ends where it began stood still at every step.
pub proof fn lemma_sandwich(a: Seq<Vec<XFact>>, b: Seq<Vec<XFact>>, c: Seq<Vec<XFact>>)
    requires xt_ext(a, b), xt_ext(b, c), xt_same(a, c),
    ensures xt_same(a, b), xt_same(b, c),
{
    assert forall|l: int| 0 <= l < a.len() implies (#[trigger] a[l])@ == b[l]@ by {
        assert(xs_ext(a[l]@, b[l]@)); assert(xs_ext(b[l]@, c[l]@)); assert(a[l]@ == c[l]@);
        assert(b[l]@ =~= c[l]@.subrange(0, b[l]@.len() as int));
    }
    assert forall|l: int| 0 <= l < b.len() implies (#[trigger] b[l])@ == c[l]@ by {
        assert(xs_ext(a[l]@, b[l]@)); assert(xs_ext(b[l]@, c[l]@)); assert(a[l]@ == c[l]@);
        assert(b[l]@ =~= c[l]@.subrange(0, b[l]@.len() as int));
    }
}

/// One step of a pass: the change flag and the extension carry over.
pub proof fn lemma_step(t0: Seq<Vec<XFact>>, t1: Seq<Vec<XFact>>, t2: Seq<Vec<XFact>>, ch0: bool, ch1: bool, ch2: bool)
    requires xt_ext(t0, t1), xt_ext(t1, t2), ch1 == (ch0 || !xt_same(t0, t1)), ch2 == (ch1 || !xt_same(t1, t2)),
    ensures xt_ext(t0, t2), ch2 == (ch0 || !xt_same(t0, t2)), xt_same(t0, t2) ==> xt_same(t0, t1) && xt_same(t1, t2),
{
    lemma_xt_ext_trans(t0, t1, t2);
    if xt_same(t0, t2) { lemma_sandwich(t0, t1, t2); }
    if !xt_same(t0, t1) || !xt_same(t1, t2) {
        if xt_same(t0, t2) { lemma_sandwich(t0, t1, t2); }
    }
}

/// Every statement of body `b`: when the table stood still, `d_stmt` holds of each.
pub fn x_stmts(m: &MirCrate, tp: &TPol, b: &Body, t: &mut Vec<Vec<XFact>>, pb: &Vec<bool>, i: usize,
    tm: &mut crate::taint_kx::TyM, ch: &mut bool)
    requires xt_wf(old(t)@), pb_ok(*m, *tp, i as nat, pb@), crate::taint_kx::tym_ok(*m, *old(tm)),
    ensures xt_wf(final(t)@), xt_ext(old(t)@, final(t)@), *final(ch) == (*old(ch) || !xt_same(old(t)@, final(t)@)),
        crate::taint_kx::tym_ok(*m, *final(tm)),
        xt_same(old(t)@, final(t)@) ==> forall|bb: int, k: int| 0 <= bb < b.blocks@.len() && 0 <= k < b.blocks@[bb].statements@.len()
            ==> d_stmt(*m, *tp, *b, xt_view(final(t)@), i as nat, #[trigger] b.blocks@[bb].statements@[k]),
{
    hide(d_stmt);
    let ghost t0 = t@;
    let ghost ch0 = *ch;
    proof { lemma_xt_ext_refl(t0); }
    let mut bb: usize = 0;
    while bb < b.blocks.len()
        invariant bb <= b.blocks@.len(), xt_wf(t@), xt_ext(t0, t@), *ch == (ch0 || !xt_same(t0, t@)), pb_ok(*m, *tp, i as nat, pb@),
            crate::taint_kx::tym_ok(*m, *tm),
            xt_same(t0, t@) ==> forall|x: int, k: int| 0 <= x < bb && 0 <= k < b.blocks@[x].statements@.len()
                ==> d_stmt(*m, *tp, *b, xt_view(t@), i as nat, #[trigger] b.blocks@[x].statements@[k]),
        decreases b.blocks.len() - bb,
    {
        let mut k: usize = 0;
        while k < b.blocks[bb].statements.len()
            invariant bb < b.blocks@.len(), k <= b.blocks@[bb as int].statements@.len(), xt_wf(t@), xt_ext(t0, t@),
                *ch == (ch0 || !xt_same(t0, t@)), pb_ok(*m, *tp, i as nat, pb@), crate::taint_kx::tym_ok(*m, *tm),
                xt_same(t0, t@) ==> forall|x: int, w: int| 0 <= x < bb && 0 <= w < b.blocks@[x].statements@.len()
                    ==> d_stmt(*m, *tp, *b, xt_view(t@), i as nat, #[trigger] b.blocks@[x].statements@[w]),
                xt_same(t0, t@) ==> forall|w: int| 0 <= w < k ==> d_stmt(*m, *tp, *b, xt_view(t@), i as nat, #[trigger] b.blocks@[bb as int].statements@[w]),
            decreases b.blocks@[bb as int].statements@.len() - k,
        {
            let ghost t1 = t@;
            let ghost ch1 = *ch;
            x_dstmt(m, tp, b, t, pb, i, &b.blocks[bb].statements[k], tm, ch);
            proof {
                lemma_step(t0, t1, t@, ch0, ch1, *ch);
                if xt_same(t0, t@) { lemma_same_view(t1, t@); }
            }
            k += 1;
        }
        bb += 1;
    }
}

} // verus!

verus! {

/// `dback` of every local `z < n`.
pub fn x_backs(m: &MirCrate, tp: &TPol, t: &mut Vec<Vec<XFact>>, pb: &Vec<bool>, i: usize, n: usize, ch: &mut bool)
    requires xt_wf(old(t)@), pb_ok(*m, *tp, i as nat, pb@),
    ensures xt_wf(final(t)@), xt_ext(old(t)@, final(t)@), *final(ch) == (*old(ch) || !xt_same(old(t)@, final(t)@)),
        xt_same(old(t)@, final(t)@) ==> forall|z: nat| z < n ==> #[trigger] dback(*m, *tp, xt_view(final(t)@), i as nat, z),
{
    hide(dback);
    let ghost t0 = t@;
    let ghost ch0 = *ch;
    proof { lemma_xt_ext_refl(t0); }
    let mut z: usize = 0;
    while z < n
        invariant z <= n, xt_wf(t@), xt_ext(t0, t@), *ch == (ch0 || !xt_same(t0, t@)), pb_ok(*m, *tp, i as nat, pb@),
            xt_same(t0, t@) ==> forall|y: nat| y < z ==> #[trigger] dback(*m, *tp, xt_view(t@), i as nat, y),
        decreases n - z,
    {
        let ghost t1 = t@;
        let ghost ch1 = *ch;
        x_dback(t, m, tp, pb, i, z, ch);
        proof {
            lemma_step(t0, t1, t@, ch0, ch1, *ch);
            if xt_same(t0, t@) {
                lemma_same_view(t1, t@);
                reveal(dback);
                lemma_dback_into(*m, *tp, xt_view(t@), i as nat, z as nat);
            }
        }
        z += 1;
    }
}

/// Entry facts: every pair of parameter `l`'s context row, from the secret, at node `l`; every kind at a source node's
/// root (`sn`: the source bits).
pub fn x_entry(m: &MirCrate, tp: &TPol, t: &mut Vec<Vec<XFact>>, pb: &Vec<bool>, sn: &Vec<bool>, i: usize, ctx: &Vec<Vec<XPair>>, ch: &mut bool)
    requires xt_wf(old(t)@), pb_ok(*m, *tp, i as nat, pb@), forall|q: int| 0 <= q < ctx@.len() ==> xc_wf((#[trigger] ctx@[q])@),
        forall|l: nat| #[trigger] src_node(*m, *tp, i as nat, l) ==> l < sn@.len() && sn@[l as int],
    ensures xt_wf(final(t)@), xt_ext(old(t)@, final(t)@), *final(ch) == (*old(ch) || !xt_same(old(t)@, final(t)@)),
        forall|l: nat, x2: (Seq<DStep>, DK)| 1 <= l <= ctx@.len() && !pub_node(*m, *tp, i as nat, l) && #[trigger] xc_view(ctx@[l - 1]@).contains(x2)
            ==> dhas(xt_view(final(t)@), l, df(x2.0, x2.1, dsrc())),
        forall|l: nat, k: DK| src_node(*m, *tp, i as nat, l) && dsk(k) ==> #[trigger] dhas(xt_view(final(t)@), l, df(seq![], k, dsrc())),
{
    let ghost t0 = t@;
    let ghost ch0 = *ch;
    proof { lemma_xt_ext_refl(t0); }
    let nc = ctx.len();
    let mut q: usize = 0;
    while q < nc
        invariant nc == ctx@.len(), q <= ctx@.len(), xt_wf(t@), xt_ext(t0, t@), *ch == (ch0 || !xt_same(t0, t@)),
            forall|w: int| 0 <= w < ctx@.len() ==> xc_wf((#[trigger] ctx@[w])@),
            forall|l: nat, x2: (Seq<DStep>, DK)| 1 <= l <= q && !pub_node(*m, *tp, i as nat, l) && #[trigger] xc_view(ctx@[l - 1]@).contains(x2)
                ==> dhas(xt_view(t@), l, df(x2.0, x2.1, dsrc())),
        decreases nc - q,
    {
        let row = &ctx[q];
        let mut w: usize = 0;
        while w < row.len()
            invariant nc == ctx@.len(), q < ctx@.len(), *row == ctx@[q as int], w <= row@.len(), xc_wf(row@), xt_wf(t@), xt_ext(t0, t@), *ch == (ch0 || !xt_same(t0, t@)),
                forall|l: nat, x2: (Seq<DStep>, DK)| 1 <= l <= q && !pub_node(*m, *tp, i as nat, l) && #[trigger] xc_view(ctx@[l - 1]@).contains(x2)
                    ==> dhas(xt_view(t@), l, df(x2.0, x2.1, dsrc())),
                forall|v: int| 0 <= v < w ==> #[trigger] dhas(xt_view(t@), (q + 1) as nat, df(row@[v].0@, row@[v].1, dsrc())),
            decreases row.len() - w,
        {
            let ghost t1 = t@;
            let ghost ch1 = *ch;
            let x = x_sf(x_path_copy(&row[w].0), x_dk_copy(&row[w].1));
            proof { assert(xc_wf(row@)); assert(dcut(row@[w as int].0@) == row@[w as int].0@); }
            x_add_at(t, q + 1, x, ch);
            proof {
                lemma_step(t0, t1, t@, ch0, ch1, *ch);
                lemma_xt_ext_has(t1, t@);
                assert forall|v: int| 0 <= v < w + 1 implies #[trigger] dhas(xt_view(t@), (q + 1) as nat, df(row@[v].0@, row@[v].1, dsrc())) by {
                    if v < w { assert(dhas(xt_view(t1), (q + 1) as nat, df(row@[v].0@, row@[v].1, dsrc()))); }
                }
                assert forall|l: nat, x2: (Seq<DStep>, DK)| 1 <= l <= q && !pub_node(*m, *tp, i as nat, l) && #[trigger] xc_view(ctx@[l - 1]@).contains(x2)
                    implies dhas(xt_view(t@), l, df(x2.0, x2.1, dsrc())) by { assert(dhas(xt_view(t1), l, df(x2.0, x2.1, dsrc()))); }
            }
            w += 1;
        }
        proof {
            assert forall|l: nat, x2: (Seq<DStep>, DK)| 1 <= l <= q + 1 && !pub_node(*m, *tp, i as nat, l) && #[trigger] xc_view(ctx@[l - 1]@).contains(x2)
                implies dhas(xt_view(t@), l, df(x2.0, x2.1, dsrc())) by {
                if l == q + 1 {
                    let v = choose|v: int| 0 <= v < row@.len() && (#[trigger] row@[v]).0@ == x2.0 && row@[v].1 == x2.1;
                    assert(dhas(xt_view(t@), (q + 1) as nat, df(row@[v].0@, row@[v].1, dsrc())));
                }
            }
        }
        q += 1;
    }
    let ghost t2 = t@;
    proof { lemma_xt_ext_refl(t2); }
    let mut l: usize = 0;
    while l < sn.len()
        invariant l <= sn@.len(), xt_wf(t@), xt_ext(t0, t@), xt_ext(t2, t@), *ch == (ch0 || !xt_same(t0, t@)),
            forall|y: nat, x2: (Seq<DStep>, DK)| 1 <= y <= ctx@.len() && !pub_node(*m, *tp, i as nat, y) && #[trigger] xc_view(ctx@[y - 1]@).contains(x2)
                ==> dhas(xt_view(t2), y, df(x2.0, x2.1, dsrc())),
            forall|y: nat, k: DK| y < l && sn@[y as int] && dsk(k) ==> #[trigger] dhas(xt_view(t@), y, df(seq![], k, dsrc())),
        decreases sn.len() - l,
    {
        if sn[l] && l < t.len() {
            let ghost t1 = t@;
            let ghost ch1 = *ch;
            let mut n = x_take_row(t, l);
            let ghost n0 = n@;
            proof { assert(xs_wf(t1[l as int]@)); }
            let e: Vec<DStep> = Vec::new();
            x_add_all(&mut n, &e, ch);
            t.set(l, n);
            proof {
                assert forall|y: int| 0 <= y < t1.len() implies xs_ext((#[trigger] t1[y])@, t@[y]@) by {
                    if y != l as int { assert(t@[y] == t1[y]); assert(t1[y]@.subrange(0, t1[y]@.len() as int) =~= t1[y]@); }
                }
                assert forall|y: int| 0 <= y < t@.len() implies xs_wf((#[trigger] t@[y])@) by { if y != l as int { assert(t@[y] == t1[y]); } }
                if n@ == n0 { assert forall|y: int| 0 <= y < t1.len() implies (#[trigger] t1[y])@ == t@[y]@ by { if y != l as int { assert(t@[y] == t1[y]); } } }
                if n@ != n0 { assert(t@[l as int]@ != t1[l as int]@); }
                lemma_step(t0, t1, t@, ch0, ch1, *ch);
                lemma_xt_ext_trans(t2, t1, t@);
                lemma_xt_ext_has(t1, t@);
                assert(e@ =~= Seq::<DStep>::empty());
                assert(xt_view(t@)[l as int] == xs_view(t@[l as int]@));
                assert forall|y: nat, k: DK| y < l + 1 && sn@[y as int] && dsk(k) implies #[trigger] dhas(xt_view(t@), y, df(seq![], k, dsrc())) by {
                    if y < l { assert(dhas(xt_view(t1), y, df(seq![], k, dsrc()))); }
                }
            }
        } else {
            proof {
                assert forall|y: nat, k: DK| y < l + 1 && sn@[y as int] && dsk(k) implies #[trigger] dhas(xt_view(t@), y, df(seq![], k, dsrc())) by {}
            }
        }
        l += 1;
    }
    proof { lemma_xt_ext_has(t2, t@); }
}

} // verus!

verus! {

// ------------------------------------------------------------------ the instance table

/// One instance (exec `DInst`).
pub struct XInst {
    pub j: usize,
    pub ctx: Vec<Vec<XPair>>,
    pub f: Vec<Vec<XFact>>,
    pub cs: Vec<usize>,
}

pub open spec fn xcs_view(c: Seq<Vec<XPair>>) -> Seq<ISet<(Seq<DStep>, DK)>> { Seq::new(c.len(), |k: int| xc_view(c[k]@)) }

pub open spec fn xi_view(x: XInst) -> DInst {
    DInst { j: x.j as nat, ctx: xcs_view(x.ctx@), f: xt_view(x.f@), cs: Seq::new(x.cs@.len(), |q: int| x.cs@[q] as nat) }
}

pub open spec fn xi_wf(x: XInst) -> bool {
    xt_wf(x.f@) && forall|k: int| 0 <= k < x.ctx@.len() ==> xc_wf((#[trigger] x.ctx@[k])@)
}

pub open spec fn xis_view(v: Seq<XInst>) -> Seq<DInst> { Seq::new(v.len(), |x: int| xi_view(v[x])) }

pub open spec fn xis_wf(v: Seq<XInst>) -> bool { forall|x: int| 0 <= x < v.len() ==> xi_wf(#[trigger] v[x]) }

/// Two instance tables have the same view.
pub open spec fn xis_same(a: Seq<XInst>, b: Seq<XInst>) -> bool { xis_view(a) == xis_view(b) }

/// Take instance `x`'s nodes out (to write them), leaving an empty table there.
pub fn x_take_f(ins: &mut Vec<XInst>, x: usize) -> (r: Vec<Vec<XFact>>)
    requires x < old(ins)@.len(),
    ensures r == old(ins)@[x as int].f, final(ins)@.len() == old(ins)@.len(),
        final(ins)@[x as int].j == old(ins)@[x as int].j, final(ins)@[x as int].ctx == old(ins)@[x as int].ctx,
        final(ins)@[x as int].cs == old(ins)@[x as int].cs, final(ins)@[x as int].f@.len() == 0,
        forall|y: int| 0 <= y < old(ins)@.len() && y != x ==> final(ins)@[y] == old(ins)@[y],
{
    let mut f: Vec<Vec<XFact>> = Vec::new();
    std::mem::swap(&mut f, &mut ins[x].f);
    f
}

/// Put nodes `f` back as instance `x`'s.
pub fn x_put_f(ins: &mut Vec<XInst>, x: usize, f: Vec<Vec<XFact>>)
    requires x < old(ins)@.len(),
    ensures final(ins)@.len() == old(ins)@.len(), final(ins)@[x as int].f == f,
        final(ins)@[x as int].j == old(ins)@[x as int].j, final(ins)@[x as int].ctx == old(ins)@[x as int].ctx,
        final(ins)@[x as int].cs == old(ins)@[x as int].cs,
        forall|y: int| 0 <= y < old(ins)@.len() && y != x ==> final(ins)@[y] == old(ins)@[y],
{
    let mut f = f;
    std::mem::swap(&mut f, &mut ins[x].f);
}

} // verus!

verus! {

/// The per-fn index lists instances of that fn.
pub open spec fn byfn_ok(ins: Seq<XInst>, byfn: Seq<Vec<usize>>) -> bool {
    forall|j: int, w: int| 0 <= j < byfn.len() && 0 <= w < byfn[j]@.len() ==> (#[trigger] byfn[j]@[w]) < ins.len() && ins[byfn[j]@[w] as int].j == j
}

/// Every pair of `pairs` is held by context `ctx` (same row count).
pub open spec fn ctx_covers(ctx: Seq<Vec<XPair>>, pairs: Seq<Vec<XPair>>) -> bool {
    ctx.len() == pairs.len() && forall|k: int, q: int| 0 <= k < pairs.len() && 0 <= q < pairs[k]@.len()
        ==> cheld(xc_view(ctx[k]@), ((#[trigger] pairs[k]@[q]).0@, pairs[k]@[q].1))
}

pub open spec fn pairs_wf(pairs: Seq<Vec<XPair>>) -> bool { forall|k: int| 0 <= k < pairs.len() ==> xc_wf((#[trigger] pairs[k])@) }

/// `ctx_covers`, exactly.
pub fn x_covers(ctx: &Vec<Vec<XPair>>, pairs: &Vec<Vec<XPair>>) -> (r: bool)
    ensures r == ctx_covers(ctx@, pairs@),
{
    if ctx.len() != pairs.len() { return false; }
    let mut k: usize = 0;
    while k < pairs.len()
        invariant k <= pairs@.len(), ctx@.len() == pairs@.len(),
            forall|k2: int, q: int| 0 <= k2 < k && 0 <= q < pairs@[k2]@.len() ==> cheld(xc_view(ctx@[k2]@), ((#[trigger] pairs@[k2]@[q]).0@, pairs@[k2]@[q].1)),
        decreases pairs.len() - k,
    {
        let mut q: usize = 0;
        while q < pairs[k].len()
            invariant k < pairs@.len(), q <= pairs@[k as int]@.len(), ctx@.len() == pairs@.len(),
                forall|k2: int, q2: int| 0 <= k2 < k && 0 <= q2 < pairs@[k2]@.len() ==> cheld(xc_view(ctx@[k2]@), ((#[trigger] pairs@[k2]@[q2]).0@, pairs@[k2]@[q2].1)),
                forall|q2: int| 0 <= q2 < q ==> cheld(xc_view(ctx@[k as int]@), ((#[trigger] pairs@[k as int]@[q2]).0@, pairs@[k as int]@[q2].1)),
            decreases pairs@[k as int]@.len() - q,
        {
            if !x_cheld(&ctx[k], &pairs[k][q].0, &pairs[k][q].1) { return false; }
            q += 1;
        }
        k += 1;
    }
    true
}

/// Add every pair to the context (row counts equal).
pub fn x_ctx_add(ctx: &mut Vec<Vec<XPair>>, pairs: &Vec<Vec<XPair>>, ch: &mut bool)
    requires old(ctx)@.len() == pairs@.len(), pairs_wf(pairs@), pairs_wf(old(ctx)@),
    ensures final(ctx)@.len() == old(ctx)@.len(), pairs_wf(final(ctx)@), ctx_covers(final(ctx)@, pairs@),
        forall|k2: int, x: (Seq<DStep>, DK)| 0 <= k2 < old(ctx)@.len() && #[trigger] xc_view(old(ctx)@[k2]@).contains(x) ==> xc_view(final(ctx)@[k2]@).contains(x),
        *final(ch) == (*old(ch) || xcs_view(final(ctx)@) != xcs_view(old(ctx)@)),
{
    let ghost c0 = ctx@;
    let ghost ch0 = *ch;
    let mut k: usize = 0;
    while k < pairs.len()
        invariant k <= pairs@.len(), ctx@.len() == pairs@.len(), pairs_wf(pairs@), pairs_wf(ctx@), c0.len() == ctx@.len(),
            forall|k2: int, q: int| 0 <= k2 < k && 0 <= q < pairs@[k2]@.len() ==> cheld(xc_view(ctx@[k2]@), ((#[trigger] pairs@[k2]@[q]).0@, pairs@[k2]@[q].1)),
            forall|k2: int| k <= k2 < ctx@.len() ==> #[trigger] ctx@[k2] == c0[k2],
            forall|k2: int, x: (Seq<DStep>, DK)| 0 <= k2 < ctx@.len() && #[trigger] xc_view(c0[k2]@).contains(x) ==> xc_view(ctx@[k2]@).contains(x),
            *ch == (ch0 || exists|k2: int| 0 <= k2 < k && xc_view((#[trigger] ctx@[k2])@) != xc_view(c0[k2]@)),
        decreases pairs.len() - k,
    {
        let ghost cs0 = ctx@;
        let ghost chs = *ch;
        let mut row: Vec<XPair> = Vec::new();
        std::mem::swap(&mut row, &mut ctx[k]);
        let ghost r0 = row@;
        proof { assert(r0 == c0[k as int]@); assert(xc_wf(r0)); }
        let mut q: usize = 0;
        let mut rch = false;
        while q < pairs[k].len()
            invariant k < pairs@.len(), q <= pairs@[k as int]@.len(), xc_wf(row@), pairs_wf(pairs@),
                forall|q2: int| 0 <= q2 < q ==> cheld(xc_view(row@), ((#[trigger] pairs@[k as int]@[q2]).0@, pairs@[k as int]@[q2].1)),
                forall|x: (Seq<DStep>, DK)| #[trigger] xc_view(r0).contains(x) ==> xc_view(row@).contains(x),
                !rch ==> row@ == r0,
                rch ==> exists|x: (Seq<DStep>, DK)| #[trigger] xc_view(row@).contains(x) && !xc_view(r0).contains(x),
            decreases pairs@[k as int]@.len() - q,
        {
            let ghost rw = row@;
            let ghost rc = rch;
            proof { assert(xc_wf(pairs@[k as int]@)); }
            let mut g = false;
            x_cadd(&mut row, &pairs[k][q].0, &pairs[k][q].1, &mut g);
            if g { rch = true; }
            proof {
                assert forall|q2: int| 0 <= q2 < q + 1 implies cheld(xc_view(row@), ((#[trigger] pairs@[k as int]@[q2]).0@, pairs@[k as int]@[q2].1)) by {
                    if q2 < q {
                        let x2 = (pairs@[k as int]@[q2].0@, pairs@[k as int]@[q2].1);
                        let j = choose|j: int| 0 <= j <= x2.0.len() && #[trigger] xc_view(rw).contains((x2.0.take(j), x2.1));
                        assert(xc_view(row@).contains((x2.0.take(j), x2.1)));
                    }
                }
                if rc {
                    let x = choose|x: (Seq<DStep>, DK)| #[trigger] xc_view(rw).contains(x) && !xc_view(r0).contains(x);
                    assert(xc_view(row@).contains(x));
                } else if g {
                    let x = (pairs@[k as int]@[q as int].0@, pairs@[k as int]@[q as int].1);
                    assert(xc_view(row@).contains(x));
                }
            }
            q += 1;
        }
        let ghost c1 = ctx@;
        ctx.set(k, row);
        if rch { *ch = true; }
        proof {
            assert forall|k2: int, q2: int| 0 <= k2 < k + 1 && 0 <= q2 < pairs@[k2]@.len() implies cheld(xc_view(ctx@[k2]@), ((#[trigger] pairs@[k2]@[q2]).0@, pairs@[k2]@[q2].1)) by {
                if k2 < k { assert(ctx@[k2] == c1[k2]); }
            }
            assert forall|k2: int, x: (Seq<DStep>, DK)| 0 <= k2 < ctx@.len() && #[trigger] xc_view(c0[k2]@).contains(x) implies xc_view(ctx@[k2]@).contains(x) by {
                if k2 != k as int { assert(ctx@[k2] == c1[k2]); }
            }
            if rch {
                let x = choose|x: (Seq<DStep>, DK)| #[trigger] xc_view(ctx@[k as int]@).contains(x) && !xc_view(r0).contains(x);
                assert(xc_view(ctx@[k as int]@) != xc_view(c0[k as int]@));
            }
            if !rch { assert(ctx@[k as int]@ == c0[k as int]@); }
            assert(chs == (ch0 || exists|k2: int| 0 <= k2 < k && xc_view((#[trigger] cs0[k2])@) != xc_view(c0[k2]@)));
            assert forall|k2: int| 0 <= k2 < k implies #[trigger] cs0[k2] == c1[k2] by {}
            let eo = exists|k2: int| 0 <= k2 < k && xc_view((#[trigger] c1[k2])@) != xc_view(c0[k2]@);
            if eo { let k2 = choose|k2: int| 0 <= k2 < k && xc_view((#[trigger] c1[k2])@) != xc_view(c0[k2]@); assert(cs0[k2] == c1[k2]); }
            if exists|k2: int| 0 <= k2 < k && xc_view((#[trigger] cs0[k2])@) != xc_view(c0[k2]@) {
                let k2 = choose|k2: int| 0 <= k2 < k && xc_view((#[trigger] cs0[k2])@) != xc_view(c0[k2]@); assert(cs0[k2] == c1[k2]); assert(eo);
            }
            let en = exists|k2: int| 0 <= k2 < k + 1 && xc_view((#[trigger] ctx@[k2])@) != xc_view(c0[k2]@);
            if en {
                let k2 = choose|k2: int| 0 <= k2 < k + 1 && xc_view((#[trigger] ctx@[k2])@) != xc_view(c0[k2]@);
                if k2 < k { assert(ctx@[k2] == c1[k2]); assert(eo); } else { assert(rch); }
            }
            if eo {
                let k2 = choose|k2: int| 0 <= k2 < k && xc_view((#[trigger] c1[k2])@) != xc_view(c0[k2]@);
                assert(ctx@[k2] == c1[k2]);
                assert(xc_view(ctx@[k2]@) != xc_view(c0[k2]@));
                assert(en);
            }
            if rch { assert(en); }
        }
        k += 1;
    }
    proof {
        if xcs_view(ctx@) != xcs_view(c0) {
            assert(!(xcs_view(ctx@) =~= xcs_view(c0)));
            let k2 = choose|k2: int| 0 <= k2 < ctx@.len() && xcs_view(ctx@)[k2] != xcs_view(c0)[k2];
            assert(xc_view(ctx@[k2]@) != xc_view(c0[k2]@));
        }
        if exists|k2: int| 0 <= k2 < ctx@.len() && xc_view((#[trigger] ctx@[k2])@) != xc_view(c0[k2]@) {
            let k2 = choose|k2: int| 0 <= k2 < ctx@.len() && xc_view((#[trigger] ctx@[k2])@) != xc_view(c0[k2]@);
            assert(xcs_view(ctx@)[k2] != xcs_view(c0)[k2]);
        }
    }
}

} // verus!

verus! {

/// A copy of a pairs table.
pub fn x_pairs_copy(p: &Vec<Vec<XPair>>) -> (r: Vec<Vec<XPair>>)
    ensures r@.len() == p@.len(), forall|k: int| 0 <= k < p@.len() ==> xc_view((#[trigger] r@[k])@) == xc_view(p@[k]@) && r@[k]@.len() == p@[k]@.len(),
        pairs_wf(p@) ==> pairs_wf(r@),
{
    let mut r: Vec<Vec<XPair>> = Vec::new();
    let mut k: usize = 0;
    while k < p.len()
        invariant k <= p@.len(), r@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> xc_view((#[trigger] r@[k2])@) == xc_view(p@[k2]@) && r@[k2]@.len() == p@[k2]@.len()
                && (xc_wf(p@[k2]@) ==> xc_wf(r@[k2]@)),
        decreases p.len() - k,
    {
        let mut row: Vec<XPair> = Vec::new();
        let mut q: usize = 0;
        while q < p[k].len()
            invariant k < p@.len(), q <= p@[k as int]@.len(), row@.len() == q,
                forall|w: int| 0 <= w < q ==> (#[trigger] row@[w]).0@ == p@[k as int]@[w].0@ && row@[w].1 == p@[k as int]@[w].1,
            decreases p@[k as int]@.len() - q,
        {
            row.push((x_path_copy(&p[k][q].0), x_dk_copy(&p[k][q].1)));
            q += 1;
        }
        proof {
            assert(xc_view(row@) =~= xc_view(p@[k as int]@)) by {
                assert forall|x: (Seq<DStep>, DK)| xc_view(row@).contains(x) <==> xc_view(p@[k as int]@).contains(x) by {
                    if xc_view(row@).contains(x) { let w = choose|w: int| 0 <= w < row@.len() && (#[trigger] row@[w]).0@ == x.0 && row@[w].1 == x.1; assert(p@[k as int]@[w].0@ == x.0); }
                    if xc_view(p@[k as int]@).contains(x) { let w = choose|w: int| 0 <= w < p@[k as int]@.len() && (#[trigger] p@[k as int]@[w]).0@ == x.0 && p@[k as int]@[w].1 == x.1; assert(row@[w].0@ == x.0); }
                }
            }
            if xc_wf(p@[k as int]@) { assert forall|w: int| 0 <= w < row@.len() implies (#[trigger] row@[w]).0@.len() <= dlim() && dsk(row@[w].1) by { assert(xc_wf(p@[k as int]@)); } }
        }
        r.push(row);
        k += 1;
    }
    r
}

/// A table of `n` empty rows.
pub fn x_rows(n: usize) -> (r: Vec<Vec<XFact>>)
    ensures r@.len() == n, xt_wf(r@), forall|l: int| 0 <= l < n ==> (#[trigger] r@[l])@.len() == 0,
{
    let mut r: Vec<Vec<XFact>> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant k <= n, r@.len() == k, xt_wf(r@), forall|l: int| 0 <= l < k ==> (#[trigger] r@[l])@.len() == 0,
        decreases n - k,
    {
        r.push(Vec::new());
        k += 1;
    }
    r
}

/// The frame of an instance pick: no instance's nodes, fn or block choices change, contexts only grow, and new instances
/// have the callee's shape.
pub open spec fn pick_frame(a: Seq<XInst>, b: Seq<XInst>, j: usize, nloc: usize, nblk: usize, na: nat) -> bool {
    &&& a.len() <= b.len()
    &&& forall|z: int| 0 <= z < a.len() ==> (#[trigger] b[z]).f == a[z].f && b[z].j == a[z].j && b[z].cs == a[z].cs
        && b[z].ctx@.len() == a[z].ctx@.len()
        && forall|k: int, x: (Seq<DStep>, DK)| 0 <= k < a[z].ctx@.len() && #[trigger] xc_view(a[z].ctx@[k]@).contains(x) ==> xc_view(b[z].ctx@[k]@).contains(x)
    &&& forall|z: int| a.len() <= z < b.len() ==> (#[trigger] b[z]).j == j && b[z].f@.len() == nloc && b[z].cs@.len() == nblk
        && b[z].ctx@.len() == na && forall|l: int| 0 <= l < nloc ==> (#[trigger] b[z].f@[l])@.len() == 0
}

/// Pick the instance of fn `j` a call with argument pairs `pairs` runs: `cur` when it is one of `j` and holds them,
/// else one of `j`'s that holds them, else a new one (at most `kmax` per fn), else `j`'s last, widened to hold them.
pub fn x_pick(ins: &mut Vec<XInst>, byfn: &mut Vec<Vec<usize>>, j: usize, pairs: &Vec<Vec<XPair>>, nloc: usize, nblk: usize,
    kmax: usize, cur: usize, ch: &mut bool) -> (y: usize)
    requires byfn_ok(old(ins)@, old(byfn)@), j < old(byfn)@.len(), xis_wf(old(ins)@), pairs_wf(pairs@),
    ensures y < final(ins)@.len(), final(ins)@[y as int].j == j, ctx_covers(final(ins)@[y as int].ctx@, pairs@),
        byfn_ok(final(ins)@, final(byfn)@), final(byfn)@.len() == old(byfn)@.len(), xis_wf(final(ins)@),
        pick_frame(old(ins)@, final(ins)@, j, nloc, nblk, pairs@.len()),
        *final(ch) == (*old(ch) || !xis_same(old(ins)@, final(ins)@)),
{
    let ghost i0 = ins@;
    proof { lemma_pick_refl(i0, j, nloc, nblk, pairs@.len()); }
    if cur < ins.len() && ins[cur].j == j && x_covers(&ins[cur].ctx, pairs) { return cur; }
    let mut w: usize = 0;
    while w < byfn[j].len()
        invariant w <= byfn@[j as int]@.len(), ins@ == i0, byfn_ok(ins@, byfn@), j < byfn@.len(), xis_wf(ins@), pairs_wf(pairs@),
        decreases byfn@[j as int]@.len() - w,
    {
        let y = byfn[j][w];
        if x_covers(&ins[y].ctx, pairs) { return y; }
        w += 1;
    }
    let n = byfn[j].len();
    if n < kmax || n == 0 || ins[byfn[j][n - 1]].ctx.len() != pairs.len() {
        let x = XInst { j, ctx: x_pairs_copy(pairs), f: x_rows(nloc), cs: vec_zeros(nblk) };
        let y = ins.len();
        ins.push(x);
        let mut bl: Vec<usize> = Vec::new();
        std::mem::swap(&mut bl, &mut byfn[j]);
        bl.push(y);
        byfn.set(j, bl);
        *ch = true;
        proof {
            assert(ins@[y as int] == x);
            assert(xis_view(ins@).len() != xis_view(i0).len());
            assert forall|j2: int, w2: int| 0 <= j2 < byfn@.len() && 0 <= w2 < byfn@[j2]@.len() implies (#[trigger] byfn@[j2]@[w2]) < ins@.len() && ins@[byfn@[j2]@[w2] as int].j == j2 by {}
            assert forall|k: int, q: int| 0 <= k < pairs@.len() && 0 <= q < pairs@[k]@.len()
                implies cheld(xc_view(ins@[y as int].ctx@[k]@), ((#[trigger] pairs@[k]@[q]).0@, pairs@[k]@[q].1)) by {
                let p = pairs@[k]@[q].0@;
                assert(p.take(p.len() as int) == p);
                assert(xc_view(pairs@[k]@).contains((p, pairs@[k]@[q].1)));
                assert(xc_view(ins@[y as int].ctx@[k]@).contains((p.take(p.len() as int), pairs@[k]@[q].1)));
            }
            assert forall|x2: int| 0 <= x2 < ins@.len() implies xi_wf(#[trigger] ins@[x2]) by { if x2 < y { assert(ins@[x2] == i0[x2]); } }
        }
        return y;
    }
    let y = byfn[j][n - 1];
    let mut c: Vec<Vec<XPair>> = Vec::new();
    std::mem::swap(&mut c, &mut ins[y].ctx);
    let ghost c0 = c;
    proof { assert(xi_wf(i0[y as int])); assert(pairs_wf(c@)); }
    let ghost chb = *ch;
    x_ctx_add(&mut c, pairs, ch);
    std::mem::swap(&mut c, &mut ins[y].ctx);
    proof {
        assert(ins@[y as int].ctx == c0 ==> true);
        if xcs_view(ins@[y as int].ctx@) != xcs_view(c0@) { assert(xis_view(ins@)[y as int] != xis_view(i0)[y as int]); }
        if xcs_view(ins@[y as int].ctx@) == xcs_view(c0@) {
            assert(xis_view(ins@) =~= xis_view(i0)) by { assert forall|z: int| 0 <= z < ins@.len() implies xis_view(ins@)[z] == xis_view(i0)[z] by { if z != y as int { assert(ins@[z] == i0[z]); } } }
        }
        assert forall|x2: int| 0 <= x2 < ins@.len() implies xi_wf(#[trigger] ins@[x2]) by { if x2 != y as int { assert(ins@[x2] == i0[x2]); } }
        assert forall|z: int| 0 <= z < i0.len() implies (#[trigger] ins@[z]).f == i0[z].f && ins@[z].j == i0[z].j && ins@[z].cs == i0[z].cs
            && ins@[z].ctx@.len() == i0[z].ctx@.len()
            && forall|k: int, x: (Seq<DStep>, DK)| 0 <= k < i0[z].ctx@.len() && #[trigger] xc_view(i0[z].ctx@[k]@).contains(x) ==> xc_view(ins@[z].ctx@[k]@).contains(x) by {
            if z != y as int { assert(ins@[z] == i0[z]); }
        }
    }
    y
}

pub proof fn lemma_pick_refl(a: Seq<XInst>, j: usize, nloc: usize, nblk: usize, na: nat)
    ensures pick_frame(a, a, j, nloc, nblk, na), xis_same(a, a),
{
}

/// `n` zeros.
pub fn vec_zeros(n: usize) -> (r: Vec<usize>)
    ensures r@.len() == n,
{
    let mut r: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant k <= n, r@.len() == k,
        decreases n - k,
    {
        r.push(0);
        k += 1;
    }
    r
}

} // verus!

verus! {

// ------------------------------------------------------------------ a followed call

/// The secrecy pairs of every argument's value (`dctx_ok`'s demand), one row per argument.
pub fn x_arg_pairs(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<Vec<XFact>>, args: &Vec<Operand>) -> (r: Vec<Vec<XPair>>)
    requires xt_wf(t@),
    ensures r@.len() == args@.len(), pairs_wf(r@),
        forall|i: nat, k: int, h: DF| 0 <= k < args@.len() && #[trigger] dop(*m, *tp, *b, xt_view(t@), i, args@[k]).contains(h) && dsk(h.k)
            ==> xc_view(r@[k]@).contains((h.p, h.k)),
{
    let mut r: Vec<Vec<XPair>> = Vec::new();
    let mut k: usize = 0;
    while k < args.len()
        invariant k <= args@.len(), r@.len() == k, pairs_wf(r@), xt_wf(t@),
            forall|i: nat, k2: int, h: DF| 0 <= k2 < k && #[trigger] dop(*m, *tp, *b, xt_view(t@), i, args@[k2]).contains(h) && dsk(h.k)
                ==> xc_view(r@[k2]@).contains((h.p, h.k)),
        decreases args.len() - k,
    {
        let v = x_dop(m, tp, b, t, &args[k]);
        let mut row: Vec<XPair> = Vec::new();
        let mut q: usize = 0;
        while q < v.len()
            invariant q <= v@.len(), xs_wf(v@), xc_wf(row@),
                forall|w: int| 0 <= w < q && dsk((#[trigger] v@[w]).k) ==> xc_view(row@).contains((v@[w].p@, v@[w].k)),
            decreases v.len() - q,
        {
            if x_dsk(&v[q].k) {
                let ghost r0 = row@;
                row.push((x_path_copy(&v[q].p), x_dk_copy(&v[q].k)));
                proof {
                    assert(row@[r0.len() as int].0@ == v@[q as int].p@);
                    assert forall|w: int| 0 <= w < q + 1 && dsk((#[trigger] v@[w]).k) implies xc_view(row@).contains((v@[w].p@, v@[w].k)) by {
                        if w < q { let z = choose|z: int| 0 <= z < r0.len() && (#[trigger] r0[z]).0@ == v@[w].p@ && r0[z].1 == v@[w].k; assert(row@[z] == r0[z]); }
                    }
                }
            }
            q += 1;
        }
        let ghost r1 = r@;
        r.push(row);
        proof {
            assert forall|i: nat, k2: int, h: DF| 0 <= k2 < k + 1 && #[trigger] dop(*m, *tp, *b, xt_view(t@), i, args@[k2]).contains(h) && dsk(h.k)
                implies xc_view(r@[k2]@).contains((h.p, h.k)) by {
                if k2 < k { assert(r@[k2] == r1[k2]); }
                else {
                    assert(xs_view(v@).contains(h));
                    let w = choose|w: int| 0 <= w < v@.len() && xf_view(#[trigger] v@[w]) == h;
                }
            }
        }
        k += 1;
    }
    r
}

/// The followed-callee part of `d_call`, over instance views `ins`.
pub open spec fn follow_ok(m: MirCrate, tp: TPol, b: Body, ins: Seq<DInst>, f: Seq<ISet<DF>>, i: nat, j: nat, y: nat,
    args: Seq<Operand>, dest: Place) -> bool
{
    &&& y < ins.len() && ins[y as int].j == j && ins[y as int].ctx.len() == args.len()
    &&& forall|k: int, h: DF| 0 <= k < args.len() && #[trigger] dop(m, tp, b, f, i, args[k]).contains(h) && dsk(h.k)
        ==> cheld(ins[y as int].ctx[k], (h.p, h.k))
    &&& dwrite(m, tp, b, f, i, dest, dret(m, b, args, dest, ins[y as int].f, dnode(ins[y as int].f, 0)))
    &&& forall|k: int| 0 <= k < args.len() ==> match #[trigger] args[k] {
        Operand::Copy(q) => dwrite(m, tp, b, f, i, q, dret(m, b, args, dest, ins[y as int].f, dback_set(ins[y as int].f, (k + 1) as nat))),
        Operand::Move(q) => dwrite(m, tp, b, f, i, q, dret(m, b, args, dest, ins[y as int].f, dback_set(ins[y as int].f, (k + 1) as nat))),
        _ => true,
    }
}

} // verus!

verus! {

/// The shape an instance-table step keeps: no instance disappears, and each keeps its fn and its row counts.
pub open spec fn ins_keep(a: Seq<XInst>, b: Seq<XInst>) -> bool {
    a.len() <= b.len() && forall|z: int| 0 <= z < a.len() ==> (#[trigger] b[z]).j == a[z].j && b[z].f@.len() == a[z].f@.len()
        && b[z].cs@.len() == a[z].cs@.len() && b[z].ctx@.len() == a[z].ctx@.len()
}

/// Writes `vals` (the result) to `dest` and `backs[k]` to each argument place, on table `t`.
pub fn x_call_writes(m: &MirCrate, tp: &TPol, b: &Body, t: &mut Vec<Vec<XFact>>, pb: &Vec<bool>, i: usize, args: &Vec<Operand>,
    dest: &Place, vals: &Vec<XFact>, backs: &Vec<Vec<XFact>>, ch: &mut bool)
    requires xt_wf(old(t)@), pb_ok(*m, *tp, i as nat, pb@), xs_wf(vals@), backs@.len() == args@.len(),
        forall|k: int| 0 <= k < backs@.len() ==> xs_wf((#[trigger] backs@[k])@),
    ensures xt_wf(final(t)@), xt_ext(old(t)@, final(t)@), *final(ch) == (*old(ch) || !xt_same(old(t)@, final(t)@)),
        xt_same(old(t)@, final(t)@) ==> {
            let f = xt_view(final(t)@);
            &&& dwr(*m, *tp, f, i as nat, dest.local as nat, dpath(*m, *b, *dest), wpun(*m, *b, *dest), dloc(*m, *b, f, i as nat, *dest), xs_view(vals@))
            &&& forall|k: int| 0 <= k < args@.len() ==> match #[trigger] args@[k] {
                Operand::Copy(q) => dwr(*m, *tp, f, i as nat, q.local as nat, dpath(*m, *b, q), wpun(*m, *b, q), dloc(*m, *b, f, i as nat, q), xs_view(backs@[k]@)),
                Operand::Move(q) => dwr(*m, *tp, f, i as nat, q.local as nat, dpath(*m, *b, q), wpun(*m, *b, q), dloc(*m, *b, f, i as nat, q), xs_view(backs@[k]@)),
                _ => true,
            }
        },
{
    hide(dwr);
    let ghost t0 = t@;
    let ghost ch0 = *ch;
    x_dwrite(m, tp, b, t, pb, i, dest, vals, ch);
    let ghost t1 = t@;
    let ghost ch1 = *ch;
    proof { lemma_xt_ext_refl(t1); }
    let mut k: usize = 0;
    while k < args.len()
        invariant k <= args@.len(), backs@.len() == args@.len(), forall|k2: int| 0 <= k2 < backs@.len() ==> xs_wf((#[trigger] backs@[k2])@),
            xt_wf(t@), xt_ext(t1, t@), *ch == (ch1 || !xt_same(t1, t@)), pb_ok(*m, *tp, i as nat, pb@),
            xt_same(t1, t@) ==> forall|k2: int| 0 <= k2 < k ==> match #[trigger] args@[k2] {
                Operand::Copy(q) => dwr(*m, *tp, xt_view(t@), i as nat, q.local as nat, dpath(*m, *b, q), wpun(*m, *b, q), dloc(*m, *b, xt_view(t@), i as nat, q), xs_view(backs@[k2]@)),
                Operand::Move(q) => dwr(*m, *tp, xt_view(t@), i as nat, q.local as nat, dpath(*m, *b, q), wpun(*m, *b, q), dloc(*m, *b, xt_view(t@), i as nat, q), xs_view(backs@[k2]@)),
                _ => true,
            },
        decreases args.len() - k,
    {
        let ghost t2 = t@;
        let ghost ch2 = *ch;
        match &args[k] {
            Operand::Copy(q) | Operand::Move(q) => {
                x_dwrite(m, tp, b, t, pb, i, q, &backs[k], ch);
                proof {
                    lemma_step(t1, t2, t@, ch1, ch2, *ch);
                    if xt_same(t1, t@) { lemma_same_view(t2, t@); }
                }
            },
            _ => { proof { lemma_xt_ext_refl(t@); assert(xt_same(t2, t@)) by { assert forall|l: int| 0 <= l < t2.len() implies (#[trigger] t2[l])@ == t@[l]@ by {} } } },
        }
        k += 1;
    }
    proof {
        lemma_step(t0, t1, t@, ch0, ch1, *ch);
        if xt_same(t0, t@) { lemma_same_view(t0, t1); lemma_same_view(t1, t@); }
    }
}

} // verus!

verus! {

/// Every argument's write-back set from instance nodes `fy` (`dret` of `dback_set`).
pub fn x_backs_of(m: &MirCrate, b: &Body, args: &Vec<Operand>, dest: &Place, fy: &Vec<Vec<XFact>>) -> (r: Vec<Vec<XFact>>)
    requires xt_wf(fy@),
    ensures r@.len() == args@.len(), forall|k: int| 0 <= k < r@.len() ==> xs_wf((#[trigger] r@[k])@),
        forall|k: int, e: DF| 0 <= k < args@.len() && #[trigger] dret(*m, *b, args@, *dest, xt_view(fy@), dback_set(xt_view(fy@), (k + 1) as nat)).contains(e)
            ==> xs_view(r@[k]@).contains(e),
{
    let mut r: Vec<Vec<XFact>> = Vec::new();
    let mut k: usize = 0;
    while k < args.len()
        invariant k <= args@.len(), r@.len() == k, xt_wf(fy@), forall|k2: int| 0 <= k2 < r@.len() ==> xs_wf((#[trigger] r@[k2])@),
            forall|k2: int, e: DF| 0 <= k2 < k && #[trigger] dret(*m, *b, args@, *dest, xt_view(fy@), dback_set(xt_view(fy@), (k2 + 1) as nat)).contains(e)
                ==> xs_view(r@[k2]@).contains(e),
        decreases args.len() - k,
    {
        let v = x_dret_node(m, b, args, dest, fy, k + 1, true);
        let ghost r0 = r@;
        r.push(v);
        proof {
            assert forall|k2: int, e: DF| 0 <= k2 < k + 1 && #[trigger] dret(*m, *b, args@, *dest, xt_view(fy@), dback_set(xt_view(fy@), (k2 + 1) as nat)).contains(e)
                implies xs_view(r@[k2]@).contains(e) by { if k2 < k { assert(r@[k2] == r0[k2]); } }
        }
        k += 1;
    }
    r
}

} // verus!

verus! {

/// Set block `bb`'s choice of instance `x` to `y`.
pub fn x_set_cs(ins: &mut Vec<XInst>, x: usize, bb: usize, y: usize, ch: &mut bool)
    requires x < old(ins)@.len(), bb < old(ins)@[x as int].cs@.len(),
    ensures final(ins)@.len() == old(ins)@.len(), final(ins)@[x as int].cs@[bb as int] == y,
        final(ins)@[x as int].cs@.len() == old(ins)@[x as int].cs@.len(),
        final(ins)@[x as int].f == old(ins)@[x as int].f, final(ins)@[x as int].j == old(ins)@[x as int].j,
        final(ins)@[x as int].ctx == old(ins)@[x as int].ctx,
        forall|z: int| 0 <= z < old(ins)@.len() && z != x ==> final(ins)@[z] == old(ins)@[z],
        *old(ch) ==> *final(ch), !*final(ch) ==> final(ins)@ == old(ins)@,
{
    if ins[x].cs[bb] == y { return; }
    let mut c: Vec<usize> = Vec::new();
    std::mem::swap(&mut c, &mut ins[x].cs);
    c.set(bb, y);
    std::mem::swap(&mut c, &mut ins[x].cs);
    *ch = true;
}

pub open spec fn calls_req(ins: Seq<XInst>, byfn: Seq<Vec<usize>>, x: usize, bb: usize, j: usize) -> bool {
    x < ins.len() && bb < ins[x as int].cs@.len() && xis_wf(ins) && byfn_ok(ins, byfn) && j < byfn.len()
}

/// A call to followed fn `j` (block `bb` of instance `x`, fn `i`, body `b`): pick its instance, write back its result
/// and argument write-backs. When nothing changed, `follow_ok` holds of the table.
pub fn x_call_follow(m: &MirCrate, tp: &TPol, b: &Body, ins: &mut Vec<XInst>, byfn: &mut Vec<Vec<usize>>, pb: &Vec<bool>,
    x: usize, bb: usize, i: usize, j: usize, args: &Vec<Operand>, dest: &Place, nloc: usize, nblk: usize, kmax: usize, ch: &mut bool)
    requires calls_req(old(ins)@, old(byfn)@, x, bb, j), pb_ok(*m, *tp, i as nat, pb@),
    ensures xis_wf(final(ins)@), byfn_ok(final(ins)@, final(byfn)@), final(byfn)@.len() == old(byfn)@.len(), ins_keep(old(ins)@, final(ins)@),
        *old(ch) ==> *final(ch),
        !*final(ch) ==> xis_same(old(ins)@, final(ins)@) && follow_ok(*m, *tp, *b, xis_view(final(ins)@), xis_view(final(ins)@)[x as int].f,
            i as nat, j as nat, final(ins)@[x as int].cs@[bb as int] as nat, args@, *dest),
{
    let ghost i0 = ins@;
    proof { assert(xi_wf(ins@[x as int])); }
    let pairs = x_arg_pairs(m, tp, b, &ins[x].f, args);
    let cur = ins[x].cs[bb];
    let mut c = false;
    let y = x_pick(ins, byfn, j, &pairs, nloc, nblk, kmax, cur, &mut c);
    let ghost i1 = ins@;
    proof { assert(i1[x as int].cs == i0[x as int].cs); }
    x_set_cs(ins, x, bb, y, &mut c);
    let ghost i2 = ins@;
    proof { assert(xi_wf(ins@[y as int])); }
    let r0 = x_dret_node(m, b, args, dest, &ins[y].f, 0, false);
    let backs = x_backs_of(m, b, args, dest, &ins[y].f);
    let mut t = x_take_f(ins, x);
    let ghost t0 = t;
    proof { assert(xi_wf(i2[x as int])); }
    x_call_writes(m, tp, b, &mut t, pb, i, args, dest, &r0, &backs, &mut c);
    x_put_f(ins, x, t);
    if c { *ch = true; }
    proof {
        assert forall|z: int| 0 <= z < ins@.len() implies xi_wf(#[trigger] ins@[z]) by {
            if z != x as int { assert(ins@[z] == i2[z]); assert(xis_wf(i2)); } else { assert(xi_wf(i2[x as int])); }
        }
        assert forall|j2: int, w2: int| 0 <= j2 < byfn@.len() && 0 <= w2 < byfn@[j2]@.len() implies (#[trigger] byfn@[j2]@[w2]) < ins@.len() && ins@[byfn@[j2]@[w2] as int].j == j2 by {
            assert(byfn_ok(i1, byfn@));
        }
        assert forall|z: int| 0 <= z < i0.len() implies (#[trigger] ins@[z]).j == i0[z].j && ins@[z].f@.len() == i0[z].f@.len()
            && ins@[z].cs@.len() == i0[z].cs@.len() && ins@[z].ctx@.len() == i0[z].ctx@.len() by {
            assert(i1[z].f == i0[z].f);
            if z == x as int { assert(xt_ext(t0@, t@)); }
        }
        if !c {
            // every step stood still
            assert(xis_same(i0, i1));
            assert(i2 == i1);
            assert(xt_same(t0@, t@));
            lemma_same_view(t0@, t@);
            assert(xis_view(ins@) =~= xis_view(i2)) by {
                assert forall|z: int| 0 <= z < ins@.len() implies xis_view(ins@)[z] == xis_view(i2)[z] by { if z != x as int { assert(ins@[z] == i2[z]); } }
            }
            let v = xis_view(ins@);
            assert(v == xis_view(i0));
            let f = v[x as int].f;
            assert(f == xt_view(i0[x as int].f@));
            assert(f == xt_view(t@));
            assert(v[y as int].f == xt_view(i2[y as int].f@));
            // the context holds every argument pair
            assert forall|k: int, h: DF| 0 <= k < args@.len() && #[trigger] dop(*m, *tp, *b, f, i as nat, args@[k]).contains(h) && dsk(h.k)
                implies cheld(v[y as int].ctx[k], (h.p, h.k)) by {
                let q = choose|q: int| 0 <= q < pairs@[k]@.len() && (#[trigger] pairs@[k]@[q]).0@ == h.p && pairs@[k]@[q].1 == h.k;
                assert(ctx_covers(i1[y as int].ctx@, pairs@));
                assert(cheld(xc_view(i1[y as int].ctx@[k]@), (pairs@[k]@[q].0@, pairs@[k]@[q].1)));
                assert(v[y as int].ctx[k] == xc_view(i1[y as int].ctx@[k]@));
            }
            let fy = v[y as int].f;
            lemma_dwr_sub(*m, *tp, f, i as nat, dest.local as nat, dpath(*m, *b, *dest), wpun(*m, *b, *dest), dloc(*m, *b, f, i as nat, *dest),
                dloc(*m, *b, f, i as nat, *dest), dret(*m, *b, args@, *dest, fy, dnode(fy, 0)), xs_view(r0@));
            assert forall|k: int| 0 <= k < args@.len() implies match #[trigger] args@[k] {
                Operand::Copy(q) => dwrite(*m, *tp, *b, f, i as nat, q, dret(*m, *b, args@, *dest, fy, dback_set(fy, (k + 1) as nat))),
                Operand::Move(q) => dwrite(*m, *tp, *b, f, i as nat, q, dret(*m, *b, args@, *dest, fy, dback_set(fy, (k + 1) as nat))),
                _ => true,
            } by {
                match args@[k] {
                    Operand::Copy(q) => lemma_dwr_sub(*m, *tp, f, i as nat, q.local as nat, dpath(*m, *b, q), wpun(*m, *b, q), dloc(*m, *b, f, i as nat, q),
                        dloc(*m, *b, f, i as nat, q), dret(*m, *b, args@, *dest, fy, dback_set(fy, (k + 1) as nat)), xs_view(backs@[k]@)),
                    Operand::Move(q) => lemma_dwr_sub(*m, *tp, f, i as nat, q.local as nat, dpath(*m, *b, q), wpun(*m, *b, q), dloc(*m, *b, f, i as nat, q),
                        dloc(*m, *b, f, i as nat, q), dret(*m, *b, args@, *dest, fy, dback_set(fy, (k + 1) as nat)), xs_view(backs@[k]@)),
                    _ => {},
                }
            }
        }
    }
}

} // verus!

verus! {

// ------------------------------------------------------------------ opaque callees

/// Some argument carries an information fact, or the callee may originate the secret (`orig`): `denter` holds the
/// secret (and nothing else).
pub fn x_denter(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<Vec<XFact>>, args: &Vec<Operand>, orig: bool,
    Ghost(o): Ghost<Seq<bool>>, Ghost(func): Ghost<Operand>) -> (r: bool)
    requires xt_wf(t@), orig == call_orig(*m, o, func),
    ensures forall|i: nat, l: DL| #[trigger] denter(*m, *tp, *b, xt_view(t@), o, i, func, args@).contains(l) <==> (r && l == dsrc()),
{
    let mut en = orig;
    let mut k: usize = 0;
    while k < args.len()
        invariant k <= args@.len(), xt_wf(t@), orig == call_orig(*m, o, func),
            en == (orig || exists|i: nat, k2: int| 0 <= k2 < k && #[trigger] dsrcs(dop(*m, *tp, *b, xt_view(t@), i, args@[k2])).contains(dsrc())),
            forall|i: nat, k2: int, l: DL| 0 <= k2 < args@.len() && #[trigger] dsrcs(dop(*m, *tp, *b, xt_view(t@), i, args@[k2])).contains(l) ==> l == dsrc(),
        decreases args.len() - k,
    {
        let v = x_dop(m, tp, b, t, &args[k]);
        let mut q: usize = 0;
        let mut hit = false;
        while q < v.len()
            invariant q <= v@.len(), hit == exists|w: int| 0 <= w < q && dik((#[trigger] v@[w]).k),
            decreases v.len() - q,
        {
            if x_dik(&v[q].k) { hit = true; }
            q += 1;
        }
        proof {
            assert forall|i: nat| dsrcs(dop(*m, *tp, *b, xt_view(t@), i, args@[k as int])).contains(dsrc()) <==> hit by {
                if hit {
                    let w = choose|w: int| 0 <= w < v@.len() && dik((#[trigger] v@[w]).k);
                    assert(xs_view(v@).contains(xf_view(v@[w])));
                    assert(dop(*m, *tp, *b, xt_view(t@), i, args@[k as int]).contains(xf_view(v@[w])));
                    assert(xf_view(v@[w]).l == dsrc());
                }
                if dsrcs(dop(*m, *tp, *b, xt_view(t@), i, args@[k as int])).contains(dsrc()) {
                    let h = choose|h: DF| #[trigger] dop(*m, *tp, *b, xt_view(t@), i, args@[k as int]).contains(h) && dik(h.k) && h.l == dsrc();
                    assert(xs_view(v@).contains(h));
                    let w = choose|w: int| 0 <= w < v@.len() && xf_view(#[trigger] v@[w]) == h;
                }
            }
            if hit { assert(dsrcs(dop(*m, *tp, *b, xt_view(t@), 0, args@[k as int])).contains(dsrc())); }
        }
        if hit { en = true; }
        proof {
            if exists|i: nat, k2: int| 0 <= k2 < k + 1 && #[trigger] dsrcs(dop(*m, *tp, *b, xt_view(t@), i, args@[k2])).contains(dsrc()) {
                let (i2, k2) = choose|i: nat, k2: int| 0 <= k2 < k + 1 && #[trigger] dsrcs(dop(*m, *tp, *b, xt_view(t@), i, args@[k2])).contains(dsrc());
                if k2 == k as int { assert(hit); }
            }
        }
        k += 1;
    }
    proof {
        assert forall|i: nat, l: DL| #[trigger] denter(*m, *tp, *b, xt_view(t@), o, i, func, args@).contains(l) <==> (en && l == dsrc()) by {
            if en && l == dsrc() && !orig {
                let (i2, k2) = choose|i2: nat, k2: int| 0 <= k2 < args@.len() && #[trigger] dsrcs(dop(*m, *tp, *b, xt_view(t@), i2, args@[k2])).contains(dsrc());
                assert(dsrcs(dop(*m, *tp, *b, xt_view(t@), i, args@[k2])).contains(dsrc()));
            }
        }
    }
    en
}

} // verus!

verus! {

/// `dxlinks(args)` onto `out`.
pub fn x_dxlinks(m: &MirCrate, b: &Body, args: &Vec<Operand>, out: &mut Vec<XFact>)
    requires xs_wf(old(out)@),
    ensures xs_wf(final(out)@), forall|g: DF| #[trigger] xs_view(old(out)@).contains(g) ==> xs_view(final(out)@).contains(g),
        forall|g: DF| #[trigger] dxlinks(*m, *b, args@).contains(g) ==> xs_view(final(out)@).contains(g),
{
    let ghost o = out@;
    let mut k: usize = 0;
    while k < args.len()
        invariant k <= args@.len(), xs_wf(out@), forall|g: DF| #[trigger] xs_view(o).contains(g) ==> xs_view(out@).contains(g),
            forall|w: int| 0 <= w < k ==> match #[trigger] args@[w] {
                Operand::Copy(q) => xs_view(out@).contains(dlink(seq![], DK::X, q.local as nat, dpath(*m, *b, q))),
                Operand::Move(q) => xs_view(out@).contains(dlink(seq![], DK::X, q.local as nat, dpath(*m, *b, q))),
                _ => true,
            },
        decreases args.len() - k,
    {
        x_dxlink(m, b, &args[k], out);
        proof {
            match args@[k as int] {
                Operand::Copy(q) => { assert(dxlink(*m, *b, args@[k as int]).contains(dlink(seq![], DK::X, q.local as nat, dpath(*m, *b, q)))); },
                Operand::Move(q) => { assert(dxlink(*m, *b, args@[k as int]).contains(dlink(seq![], DK::X, q.local as nat, dpath(*m, *b, q)))); },
                _ => {},
            }
        }
        k += 1;
    }
    proof {
        assert forall|g: DF| #[trigger] dxlinks(*m, *b, args@).contains(g) implies xs_view(out@).contains(g) by {
            let w = choose|w: int| 0 <= w < args@.len() && match #[trigger] args@[w] {
                Operand::Copy(q) => g == dlink(seq![], DK::X, q.local as nat, dpath(*m, *b, q)),
                Operand::Move(q) => g == dlink(seq![], DK::X, q.local as nat, dpath(*m, *b, q)),
                _ => false,
            };
        }
    }
}

/// Every secrecy kind at `[]` when `en`, else nothing.
pub fn x_all_if(en: bool) -> (r: Vec<XFact>)
    ensures xs_wf(r@), forall|g: DF| #[trigger] xs_view(r@).contains(g) <==> (en && g.p == Seq::<DStep>::empty() && dsk(g.k) && g.l == dsrc()),
{
    let mut r: Vec<XFact> = Vec::new();
    if en { x_push_all(&mut r); }
    proof { assert forall|g: DF| !#[trigger] xs_view(Seq::<XFact>::empty()).contains(g) by {} }
    r
}

/// An opaque callee (excluded, bodiless and not modeled, or unknown), on the caller's table: its result carries every
/// kind of what enters and `X` links to the arguments; when it may write (`wc`), every argument place takes every kind of
/// what enters.
pub fn x_call_other(m: &MirCrate, tp: &TPol, b: &Body, t: &mut Vec<Vec<XFact>>, pb: &Vec<bool>, i: usize, args: &Vec<Operand>,
    dest: &Place, en: bool, wc: bool, Ghost(ls): Ghost<ISet<DL>>, ch: &mut bool)
    requires xt_wf(old(t)@), pb_ok(*m, *tp, i as nat, pb@), forall|l: DL| #[trigger] ls.contains(l) ==> en && l == dsrc(),
    ensures xt_wf(final(t)@), xt_ext(old(t)@, final(t)@), *final(ch) == (*old(ch) || !xt_same(old(t)@, final(t)@)),
        xt_same(old(t)@, final(t)@) ==> {
            let f = xt_view(final(t)@);
            &&& dwrite(*m, *tp, *b, f, i as nat, *dest, dalls(seq![], ls).union(dxlinks(*m, *b, args@)))
            &&& wc ==> dpollute(*m, *tp, *b, f, i as nat, args@, ls)
        },
{
    let mut vals = x_all_if(en);
    let ghost v0 = vals@;
    x_dxlinks(m, b, args, &mut vals);
    proof {
        assert(dcut(Seq::<DStep>::empty()) == Seq::<DStep>::empty());
        assert forall|g: DF| #[trigger] dalls(seq![], ls).union(dxlinks(*m, *b, args@)).contains(g) implies xs_view(vals@).contains(g) by {
            if dalls(seq![], ls).contains(g) { assert(seq![] == Seq::<DStep>::empty()); assert(xs_view(v0).contains(g)); }
        }
    }
    x_call_opq(m, tp, b, t, pb, i, args, dest, &vals, Ghost(dalls(seq![], ls).union(dxlinks(*m, *b, args@))), en, wc, Ghost(ls), ch);
}

/// An opaque callee's effects: result values `vals` (covering `v`, a fact exactly or a secrecy fact by a prefix), and when
/// it may write (`wc`), every kind of what enters in every argument place.
pub fn x_call_opq(m: &MirCrate, tp: &TPol, b: &Body, t: &mut Vec<Vec<XFact>>, pb: &Vec<bool>, i: usize, args: &Vec<Operand>,
    dest: &Place, vals: &Vec<XFact>, Ghost(v): Ghost<ISet<DF>>, en: bool, wc: bool, Ghost(ls): Ghost<ISet<DL>>, ch: &mut bool)
    requires xt_wf(old(t)@), pb_ok(*m, *tp, i as nat, pb@), forall|l: DL| #[trigger] ls.contains(l) ==> en && l == dsrc(), xs_wf(vals@),
        forall|g: DF| #[trigger] v.contains(g) ==> xs_view(vals@).contains(g)
            || dsk(g.k) && exists|g2: DF| #[trigger] xs_view(vals@).contains(g2) && g2.k == g.k && g2.l == g.l && dpre(g2.p, g.p),
    ensures xt_wf(final(t)@), xt_ext(old(t)@, final(t)@), *final(ch) == (*old(ch) || !xt_same(old(t)@, final(t)@)),
        xt_same(old(t)@, final(t)@) ==> {
            let f = xt_view(final(t)@);
            &&& dwrite(*m, *tp, *b, f, i as nat, *dest, v)
            &&& wc ==> dpollute(*m, *tp, *b, f, i as nat, args@, ls)
        },
{
    let mut backs: Vec<Vec<XFact>> = Vec::new();
    let mut k: usize = 0;
    while k < args.len()
        invariant k <= args@.len(), backs@.len() == k,
            forall|k2: int| 0 <= k2 < k ==> xs_wf((#[trigger] backs@[k2])@)
                && forall|g: DF| #[trigger] xs_view(backs@[k2]@).contains(g) <==> (en && g.p == Seq::<DStep>::empty() && dsk(g.k) && g.l == dsrc()),
        decreases args.len() - k,
    {
        backs.push(x_all_if(en));
        k += 1;
    }
    let ghost t0 = t@;
    if wc {
        x_call_writes(m, tp, b, t, pb, i, args, dest, vals, &backs, ch);
    } else {
        x_dwrite(m, tp, b, t, pb, i, dest, vals, ch);
    }
    proof {
        if xt_same(t0, t@) {
            let f = xt_view(t@);
            assert(dcut(Seq::<DStep>::empty()) == Seq::<DStep>::empty());
            assert forall|g: DF| #[trigger] dalls(seq![], ls).contains(g) ==> (en && g.p == Seq::<DStep>::empty() && dsk(g.k) && g.l == dsrc()) by {
                assert(seq![] == Seq::<DStep>::empty());
            }
            if !wc { lemma_same_view(t0, t@); }
            lemma_dwr_sub(*m, *tp, f, i as nat, dest.local as nat, dpath(*m, *b, *dest), wpun(*m, *b, *dest), dloc(*m, *b, f, i as nat, *dest),
                dloc(*m, *b, f, i as nat, *dest), xs_view(vals@), xs_view(vals@));
            lemma_dwr_pre(*m, *tp, f, i as nat, dest.local as nat, dpath(*m, *b, *dest), wpun(*m, *b, *dest), dloc(*m, *b, f, i as nat, *dest),
                v, xs_view(vals@));
            if wc {
                assert forall|k2: int| 0 <= k2 < args@.len() implies match #[trigger] args@[k2] {
                    Operand::Copy(q) => dwrite(*m, *tp, *b, f, i as nat, q, dalls(seq![], ls)),
                    Operand::Move(q) => dwrite(*m, *tp, *b, f, i as nat, q, dalls(seq![], ls)),
                    _ => true,
                } by {
                    match args@[k2] {
                        Operand::Copy(q) => lemma_dwr_sub(*m, *tp, f, i as nat, q.local as nat, dpath(*m, *b, q), wpun(*m, *b, q), dloc(*m, *b, f, i as nat, q),
                            dloc(*m, *b, f, i as nat, q), dalls(seq![], ls), xs_view(backs@[k2]@)),
                        Operand::Move(q) => lemma_dwr_sub(*m, *tp, f, i as nat, q.local as nat, dpath(*m, *b, q), wpun(*m, *b, q), dloc(*m, *b, f, i as nat, q),
                            dloc(*m, *b, f, i as nat, q), dalls(seq![], ls), xs_view(backs@[k2]@)),
                        _ => {},
                    }
                }
            }
        }
    }
}

} // verus!

verus! {

/// A prefix of a path, cut, is a prefix of the path cut.
pub proof fn lemma_dcut_pre(a: Seq<DStep>, b: Seq<DStep>, j: int)
    requires dpre(a, b), 0 <= j <= dcut(a).len(),
    ensures j <= dcut(b).len(), dcut(a).take(j) == dcut(b).take(j),
{
    assert(dcut(a).take(j) =~= b.take(j));
    assert(dcut(b).take(j) =~= b.take(j));
}

/// A write of `v2` covers a write of `v` when every fact of `v` is a secrecy fact with a fact of `v2` of the same kind
/// and source at a prefix of its path.
pub proof fn lemma_dwr_pre(m: MirCrate, tp: TPol, f: Seq<ISet<DF>>, i: nat, z: nat, r: Seq<DStep>, pn: bool, ls: ISet<DL>,
    v: ISet<DF>, v2: ISet<DF>)
    requires dwr(m, tp, f, i, z, r, pn, ls, v2),
        forall|g: DF| #[trigger] v.contains(g) ==> v2.contains(g) || dsk(g.k) && exists|g2: DF| #[trigger] v2.contains(g2) && g2.k == g.k && g2.l == g.l && dpre(g2.p, g.p),
    ensures dwr(m, tp, f, i, z, r, pn, ls, v),
{
    if !pub_node(m, tp, i, z) {
        assert forall|g: DF| #[trigger] v.contains(g) implies dhas(f, z, df(r + g.p, g.k, g.l)) by {
            let g2 = choose|g2: DF| #[trigger] v2.contains(g2) && g2.k == g.k && g2.l == g.l && dpre(g2.p, g.p);
            if !v2.contains(g) && z < f.len() {
                assert(dhas(f, z, df(r + g2.p, g2.k, g2.l)));
                let a = r + g2.p;
                let b = r + g.p;
                assert(dpre(a, b)) by { assert(b.take(a.len() as int) =~= a); }
                let j = choose|j: int| 0 <= j <= dcut(a).len() && #[trigger] f[z as int].contains(DF { p: dcut(a).take(j), k: g.k, l: g.l });
                lemma_dcut_pre(a, b, j);
                assert(f[z as int].contains(DF { p: df(b, g.k, g.l).p.take(j), k: df(b, g.k, g.l).k, l: g.l }));
            }
        }
        if pn {
            assert forall|g: DF, k: DK| v.contains(g) && dik(g.k) && dsk(k) implies #[trigger] dhas(f, z, df(r, k, g.l)) by {
                let g2 = choose|g2: DF| #[trigger] v2.contains(g2) && g2.k == g.k && g2.l == g.l && dpre(g2.p, g.p);
            }
        }
    }
}

} // verus!

verus! {

// ------------------------------------------------------------------ a root callee

/// The sources of kind `k` among the arguments' values (`droot_ret`'s `ids` and `tags`).
pub open spec fn akind(m: MirCrate, tp: TPol, b: Body, f: Seq<ISet<DF>>, i: nat, args: Seq<Operand>, k: DK) -> ISet<DL> {
    akind_n(m, tp, b, f, i, args, k, args.len())
}

pub open spec fn akind_n(m: MirCrate, tp: TPol, b: Body, f: Seq<ISet<DF>>, i: nat, args: Seq<Operand>, k: DK, n: nat) -> ISet<DL> {
    ISet::new(|l: DL| exists|q: int| 0 <= q < n && q < args.len() && #[trigger] dkind_srcs(dop(m, tp, b, f, i, args[q]), k).contains(l))
}

/// Some fact of `v` has kind `kd`.
pub fn x_has_kind(v: &Vec<XFact>, kd: &DK) -> (r: bool)
    ensures r == exists|w: int| 0 <= w < v@.len() && (#[trigger] v@[w]).k == *kd,
{
    let mut w: usize = 0;
    while w < v.len()
        invariant w <= v@.len(), forall|w2: int| 0 <= w2 < w ==> (#[trigger] v@[w2]).k != *kd,
        decreases v.len() - w,
    {
        if x_dk_eq(&v[w].k, kd) { return true; }
        w += 1;
    }
    false
}

/// One argument's sources of secrecy kind `kc`: the secret, iff its value has a fact of that kind.
proof fn lemma_kind_one(m: MirCrate, tp: TPol, b: Body, f: Seq<ISet<DF>>, a: Operand, v: Seq<XFact>, kc: DK, h1: bool)
    requires dsk(kc), forall|i: nat, g: DF| #[trigger] dop(m, tp, b, f, i, a).contains(g) <==> xs_view(v).contains(g),
        h1 == exists|w: int| 0 <= w < v.len() && (#[trigger] v[w]).k == kc,
    ensures forall|i: nat, l: DL| #[trigger] dkind_srcs(dop(m, tp, b, f, i, a), kc).contains(l) <==> (h1 && l == dsrc()),
{
    hide(dop);
    assert forall|i: nat, l: DL| #[trigger] dkind_srcs(dop(m, tp, b, f, i, a), kc).contains(l) <==> (h1 && l == dsrc()) by {
        if dkind_srcs(dop(m, tp, b, f, i, a), kc).contains(l) {
            let h = choose|h: DF| #[trigger] dop(m, tp, b, f, i, a).contains(h) && h.k == kc && h.l == l;
            assert(xs_view(v).contains(h));
            let w2 = choose|w2: int| 0 <= w2 < v.len() && xf_view(#[trigger] v[w2]) == h;
        }
        if h1 && l == dsrc() {
            let w2 = choose|w2: int| 0 <= w2 < v.len() && (#[trigger] v[w2]).k == kc;
            assert(xs_view(v).contains(xf_view(v[w2])));
            assert(dop(m, tp, b, f, i, a).contains(xf_view(v[w2])));
        }
    }
}

proof fn lemma_akind_step(m: MirCrate, tp: TPol, b: Body, f: Seq<ISet<DF>>, args: Seq<Operand>, kc: DK, q: nat, hit: bool, h1: bool)
    requires q < args.len(),
        forall|i: nat, l: DL| #[trigger] akind_n(m, tp, b, f, i, args, kc, q).contains(l) <==> (hit && l == dsrc()),
        forall|i: nat, l: DL| #[trigger] dkind_srcs(dop(m, tp, b, f, i, args[q as int]), kc).contains(l) <==> (h1 && l == dsrc()),
    ensures forall|i: nat, l: DL| #[trigger] akind_n(m, tp, b, f, i, args, kc, q + 1).contains(l) <==> ((hit || h1) && l == dsrc()),
{
    hide(dop);
    assert forall|i: nat, l: DL| #[trigger] akind_n(m, tp, b, f, i, args, kc, q + 1).contains(l) <==> ((hit || h1) && l == dsrc()) by {
        if h1 && l == dsrc() { assert(dkind_srcs(dop(m, tp, b, f, i, args[q as int]), kc).contains(l)); }
        if hit && l == dsrc() { assert(akind_n(m, tp, b, f, i, args, kc, q).contains(l)); }
        if akind_n(m, tp, b, f, i, args, kc, q + 1).contains(l) {
            let q2 = choose|q2: int| 0 <= q2 < q + 1 && q2 < args.len() && #[trigger] dkind_srcs(dop(m, tp, b, f, i, args[q2]), kc).contains(l);
            if q2 < q { assert(akind_n(m, tp, b, f, i, args, kc, q).contains(l)); }
        }
    }
}

/// Some argument's value carries kind code `c` (from the secret, the only source a secrecy fact has).
pub fn x_args_kind(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<Vec<XFact>>, args: &Vec<Operand>, c: usize) -> (r: bool)
    requires xt_wf(t@), c < 6,
    ensures forall|i: nat, l: DL| #[trigger] akind(*m, *tp, *b, xt_view(t@), i, args@, kind_of(c as int)).contains(l) <==> (r && l == dsrc()),
{
    hide(dop);
    let ghost kc = kind_of(c as int);
    let ghost f = xt_view(t@);
    let kd = x_kind(c);
    let mut hit = false;
    let mut q: usize = 0;
    proof { assert forall|i: nat, l: DL| !#[trigger] akind_n(*m, *tp, *b, f, i, args@, kc, 0).contains(l) by {} }
    while q < args.len()
        invariant q <= args@.len(), xt_wf(t@), f == xt_view(t@), kd == kc, dsk(kc),
            forall|i: nat, l: DL| #[trigger] akind_n(*m, *tp, *b, f, i, args@, kc, q as nat).contains(l) <==> (hit && l == dsrc()),
        decreases args.len() - q,
    {
        let v = x_dop(m, tp, b, t, &args[q]);
        let h1 = x_has_kind(&v, &kd);
        proof {
            lemma_kind_one(*m, *tp, *b, f, args@[q as int], v@, kc, h1);
            lemma_akind_step(*m, *tp, *b, f, args@, kc, q as nat, hit, h1);
        }
        let ghost hit0 = hit;
        let ghost qn: nat = q as nat + 1;
        if h1 { hit = true; }
        proof {
            assert forall|i: nat, l: DL| #[trigger] akind_n(*m, *tp, *b, f, i, args@, kc, qn).contains(l) <==> (hit && l == dsrc()) by {
                assert(akind_n(*m, *tp, *b, f, i, args@, kc, q as nat + 1).contains(l) <==> ((hit0 || h1) && l == dsrc()));
            }
        }
        q += 1;
        proof { assert(qn == q as nat); }
    }
    proof { assert forall|i: nat, l: DL| #[trigger] akind(*m, *tp, *b, f, i, args@, kc).contains(l) <==> (hit && l == dsrc()) by {
        assert(akind_n(*m, *tp, *b, f, i, args@, kc, q as nat).contains(l) <==> (hit && l == dsrc()));
    } }
    hit
}

/// `droot_ret`'s `all`: kind `I` from the arguments' `I`, `K` from their `K`, every other kind from what enters.
pub open spec fn rall(hi: bool, hk: bool, en: bool) -> ISet<DF> {
    ISet::new(|g: DF| g.p == Seq::<DStep>::empty() && dsk(g.k) && g.l == dsrc() && (if g.k == DK::I { hi } else if g.k == DK::K { hk } else { en }))
}

/// `rall` at path `p` (each kind as `x_sf`) onto `out`.
pub fn x_push_rall(out: &mut Vec<XFact>, p: &Vec<DStep>, hi: bool, hk: bool, en: bool)
    requires xs_wf(old(out)@), p@.len() <= dlim(),
    ensures xs_wf(final(out)@),
        forall|g: DF| #[trigger] xs_view(final(out)@).contains(g) <==> xs_view(old(out)@).contains(g)
            || (g.p == p@ && dsk(g.k) && g.l == dsrc() && (if g.k == DK::I { hi } else if g.k == DK::K { hk } else { en })),
{
    let ghost o = out@;
    let mut c: usize = 0;
    while c < 6
        invariant c <= 6, xs_wf(out@), p@.len() <= dlim(),
            forall|g: DF| #[trigger] xs_view(out@).contains(g) <==> xs_view(o).contains(g)
                || (g.p == p@ && dsk(g.k) && g.l == dsrc() && kcode(g.k) < c && (if g.k == DK::I { hi } else if g.k == DK::K { hk } else { en })),
        decreases 6 - c,
    {
        let on = if c == 3 { hi } else if c == 4 { hk } else { en };
        if on {
            let x = x_sf(x_path_copy(p), x_kind(c));
            proof { lemma_view_push(out@, x); }
            out.push(x);
        }
        c += 1;
    }
    proof { assert forall|g: DF| dsk(g.k) implies #[trigger] kcode(g.k) < 6 by {} }
}

} // verus!

verus! {

/// Every fact of `v` is a secrecy fact with one of `out` of its kind and source at a prefix of its path.
pub open spec fn pcover(v: ISet<DF>, out: ISet<DF>) -> bool {
    forall|g: DF| #[trigger] v.contains(g) ==> dsk(g.k) && exists|g2: DF| #[trigger] out.contains(g2) && g2.k == g.k && g2.l == g.l && dpre(g2.p, g.p)
}

/// A root callee's result facts (`droot_ret`), covered: none for a verdict root; for an accept root (`va`), each of
/// `rall` at each non-bool field of its result tuple; else `rall` at `[]`.
pub fn x_droot_vals(m: &MirCrate, pol: &crate::policy::Policy, tp: &TPol, b: &Body, t: &Vec<Vec<XFact>>, j: usize, func: &Operand, args: &Vec<Operand>,
    vr: bool, va: bool, en: bool, Ghost(o): Ghost<Seq<bool>>) -> (r: Vec<XFact>)
    requires xt_wf(t@), vr == vroot(*m, *pol, *tp, j as nat), va ==> crate::taint_acc::vacc(*m, *pol, *tp, j as nat),
        forall|i: nat, l: DL| #[trigger] denter(*m, *tp, *b, xt_view(t@), o, i, *func, args@).contains(l) <==> (en && l == dsrc()),
    ensures xs_wf(r@), forall|i: nat| #[trigger] pcover(droot_ret(*m, *pol, *tp, *b, xt_view(t@), o, i, j as nat, *func, args@), xs_view(r@)),
{
    let mut r: Vec<XFact> = Vec::new();
    proof { assert forall|g: DF| !#[trigger] xs_view(Seq::<XFact>::empty()).contains(g) by {} }
    if vr { return r; }
    let hi = x_args_kind(m, tp, b, t, args, 3);
    let hk = x_args_kind(m, tp, b, t, args, 4);
    let ghost f = xt_view(t@);
    proof {
        assert forall|i: nat| #[trigger] droot_all(*m, *tp, *b, f, o, i, *func, args@) == rall(hi, hk, en) by {
            assert(akind(*m, *tp, *b, f, i, args@, kind_of(3)).contains(dsrc()) <==> hi);
            assert(akind(*m, *tp, *b, f, i, args@, kind_of(4)).contains(dsrc()) <==> hk);
            assert forall|g: DF| #[trigger] droot_all(*m, *tp, *b, f, o, i, *func, args@).contains(g) <==> rall(hi, hk, en).contains(g) by {
                assert(akind(*m, *tp, *b, f, i, args@, kind_of(3)).contains(g.l) <==> (hi && g.l == dsrc()));
                assert(akind(*m, *tp, *b, f, i, args@, kind_of(4)).contains(g.l) <==> (hk && g.l == dsrc()));
                assert(seq![] == Seq::<DStep>::empty());
            }
            assert(droot_all(*m, *tp, *b, f, o, i, *func, args@) =~= rall(hi, hk, en));
        }
    }
    if va {
        match x_inst_body(m, j) {
            Some(cb) => if cb.locals.len() > 0 {
                let u = cb.locals[0].ty;
                if let Some(RigidTy::Tuple(ts)) = x_rigid(m, u) {
                    let mut q: usize = 0;
                    while q < ts.len()
                        invariant q <= ts@.len(), xs_wf(r@), rigid(*m, u) == Some(RigidTy::Tuple(*ts)),
                            forall|g: DF| #[trigger] xs_view(r@).contains(g) <==> exists|q2: int| 0 <= q2 < q && rigid(*m, ts@[q2]) != Some(RigidTy::Bool)
                                && g.p == seq![DStep::Field(u, q2 as usize)] && dsk(g.k) && g.l == dsrc() && (if g.k == DK::I { hi } else if g.k == DK::K { hk } else { en }),
                        decreases ts@.len() - q,
                    {
                        let ghost r0 = r@;
                        let isb = match x_rigid(m, ts[q]) { Some(RigidTy::Bool) => true, _ => false };
                        if !isb {
                            let mut p: Vec<DStep> = Vec::new();
                            p.push(DStep::Field(u, q));
                            x_push_rall(&mut r, &p, hi, hk, en);
                        }
                        proof {
                            assert forall|g: DF| #[trigger] xs_view(r@).contains(g) <==> exists|q2: int| 0 <= q2 < q + 1 && rigid(*m, ts@[q2]) != Some(RigidTy::Bool)
                                && g.p == seq![DStep::Field(u, q2 as usize)] && dsk(g.k) && g.l == dsrc() && (if g.k == DK::I { hi } else if g.k == DK::K { hk } else { en }) by {
                                if !isb && g.p == seq![DStep::Field(u, q)] && dsk(g.k) && g.l == dsrc() && (if g.k == DK::I { hi } else if g.k == DK::K { hk } else { en }) {
                                    assert(xs_view(r@).contains(g));
                                }
                                if xs_view(r@).contains(g) && !xs_view(r0).contains(g) {
                                    assert(g.p == seq![DStep::Field(u, q)]);
                                }
                                if exists|q2: int| 0 <= q2 < q + 1 && rigid(*m, ts@[q2]) != Some(RigidTy::Bool)
                                    && g.p == seq![DStep::Field(u, q2 as usize)] && dsk(g.k) && g.l == dsrc() && (if g.k == DK::I { hi } else if g.k == DK::K { hk } else { en }) {
                                    let q2 = choose|q2: int| 0 <= q2 < q + 1 && rigid(*m, ts@[q2]) != Some(RigidTy::Bool)
                                        && g.p == seq![DStep::Field(u, q2 as usize)] && dsk(g.k) && g.l == dsrc() && (if g.k == DK::I { hi } else if g.k == DK::K { hk } else { en });
                                    if q2 == q as int { assert(!isb); }
                                }
                            }
                        }
                        q += 1;
                    }
                    proof {
                        assert forall|i: nat| #[trigger] pcover(droot_ret(*m, *pol, *tp, *b, f, o, i, j as nat, *func, args@), xs_view(r@)) by {
                            let d = droot_ret(*m, *pol, *tp, *b, f, o, i, j as nat, *func, args@);
                            assert forall|g: DF| #[trigger] d.contains(g) implies dsk(g.k) && exists|g2: DF| #[trigger] xs_view(r@).contains(g2) && g2.k == g.k && g2.l == g.l && dpre(g2.p, g.p) by {
                                lemma_droot_ret(*m, *pol, *tp, *b, f, o, i, j as nat, *func, args@);
                                let (h, q2) = choose|h: DF, q2: int| #[trigger] droot_all(*m, *tp, *b, f, o, i, *func, args@).contains(h)
                                    && #[trigger] dacc_field(*m, inst_body(*m, j as nat)->Some_0.locals@[0].ty, q2)
                                    && g == df(seq![DStep::Field(inst_body(*m, j as nat)->Some_0.locals@[0].ty, q2 as usize)], h.k, h.l);
                                let g2 = DF { p: seq![DStep::Field(u, q2 as usize)], k: h.k, l: h.l };
                                assert(xs_view(r@).contains(g2));
                                assert(g.p == g2.p);
                                assert(dpre(g2.p, g.p)) by { assert(g.p.take(g2.p.len() as int) =~= g2.p); }
                            }
                        }
                    }
                    return r;
                }
            } else {},
            None => {},
        }
    }
    x_push_rall(&mut r, &Vec::new(), hi, hk, en);
    proof {
        assert forall|i: nat| #[trigger] pcover(droot_ret(*m, *pol, *tp, *b, f, o, i, j as nat, *func, args@), xs_view(r@)) by {
            let d = droot_ret(*m, *pol, *tp, *b, f, o, i, j as nat, *func, args@);
            assert forall|g: DF| #[trigger] d.contains(g) implies dsk(g.k) && exists|g2: DF| #[trigger] xs_view(r@).contains(g2) && g2.k == g.k && g2.l == g.l && dpre(g2.p, g.p) by {
                if crate::taint_acc::vacc(*m, *pol, *tp, j as nat) {
                    lemma_droot_ret(*m, *pol, *tp, *b, f, o, i, j as nat, *func, args@);
                                let (h, q2) = choose|h: DF, q2: int| #[trigger] droot_all(*m, *tp, *b, f, o, i, *func, args@).contains(h)
                        && #[trigger] dacc_field(*m, inst_body(*m, j as nat)->Some_0.locals@[0].ty, q2)
                        && g == df(seq![DStep::Field(inst_body(*m, j as nat)->Some_0.locals@[0].ty, q2 as usize)], h.k, h.l);
                    assert(xs_view(r@).contains(h));
                    assert(h.p == Seq::<DStep>::empty());
                    assert(dpre(h.p, g.p)) by { assert(g.p.take(0) =~= h.p); }
                } else {
                    lemma_droot_ret(*m, *pol, *tp, *b, f, o, i, j as nat, *func, args@);
                    assert(droot_all(*m, *tp, *b, f, o, i, *func, args@).contains(g));
                    assert(xs_view(r@).contains(g));
                    assert(dpre(g.p, g.p)) by { assert(g.p.take(g.p.len() as int) =~= g.p); }
                }
            }
        }
    }
    r
}

} // verus!

verus! {

/// `droot_ret`'s `all`.
pub open spec fn droot_all(m: MirCrate, tp: TPol, b: Body, f: Seq<ISet<DF>>, o: Seq<bool>, i: nat, func: Operand, args: Seq<Operand>) -> ISet<DF> {
    let en = denter(m, tp, b, f, o, i, func, args);
    let ids = akind(m, tp, b, f, i, args, DK::I);
    let tags = akind(m, tp, b, f, i, args, DK::K);
    ISet::new(|g: DF| g.p == seq![] && dsk(g.k) && (if g.k == DK::I { ids.contains(g.l) } else if g.k == DK::K { tags.contains(g.l) } else { en.contains(g.l) }))
}

/// `droot_ret` over `droot_all`.
pub proof fn lemma_droot_ret(m: MirCrate, pol: crate::policy::Policy, tp: TPol, b: Body, f: Seq<ISet<DF>>, o: Seq<bool>, i: nat, j: nat,
    func: Operand, args: Seq<Operand>)
    ensures droot_ret(m, pol, tp, b, f, o, i, j, func, args) == (if vroot(m, pol, tp, j) { ISet::empty() }
        else if crate::taint_acc::vacc(m, pol, tp, j) {
            ISet::new(|g: DF| exists|h: DF, q: int| #[trigger] droot_all(m, tp, b, f, o, i, func, args).contains(h)
                && #[trigger] dacc_field(m, inst_body(m, j)->Some_0.locals@[0].ty, q)
                && g == df(seq![DStep::Field(inst_body(m, j)->Some_0.locals@[0].ty, q as usize)], h.k, h.l))
        } else { droot_all(m, tp, b, f, o, i, func, args) }),
{
    let ids = ISet::new(|l: DL| exists|k: int| 0 <= k < args.len() && #[trigger] dkind_srcs(dop(m, tp, b, f, i, args[k]), DK::I).contains(l));
    let tags = ISet::new(|l: DL| exists|k: int| 0 <= k < args.len() && #[trigger] dkind_srcs(dop(m, tp, b, f, i, args[k]), DK::K).contains(l));
    assert(ids =~= akind(m, tp, b, f, i, args, DK::I));
    assert(tags =~= akind(m, tp, b, f, i, args, DK::K));
    let en = denter(m, tp, b, f, o, i, func, args);
    let all = ISet::new(|g: DF| g.p == seq![] && dsk(g.k) && (if g.k == DK::I { ids.contains(g.l) } else if g.k == DK::K { tags.contains(g.l) } else { en.contains(g.l) }));
    assert(all =~= droot_all(m, tp, b, f, o, i, func, args));
    if !vroot(m, pol, tp, j) && crate::taint_acc::vacc(m, pol, tp, j) {
        assert(droot_ret(m, pol, tp, b, f, o, i, j, func, args) =~= ISet::new(|g: DF| exists|h: DF, q: int| #[trigger] droot_all(m, tp, b, f, o, i, func, args).contains(h)
                && #[trigger] dacc_field(m, inst_body(m, j)->Some_0.locals@[0].ty, q)
                && g == df(seq![DStep::Field(inst_body(m, j)->Some_0.locals@[0].ty, q as usize)], h.k, h.l)));
    }
}

} // verus!

verus! {

/// A root callee (`root_fn`, not followed): its result facts (`droot_ret`) and `X` links; when it may write (`wc`), every
/// argument place takes every kind of what enters.
pub fn x_call_root(m: &MirCrate, pol: &crate::policy::Policy, tp: &TPol, b: &Body, t: &mut Vec<Vec<XFact>>, pb: &Vec<bool>, i: usize,
    j: usize, func: &Operand, args: &Vec<Operand>, dest: &Place, vr: bool, va: bool, en: bool, wc: bool, Ghost(o): Ghost<Seq<bool>>, ch: &mut bool)
    requires xt_wf(old(t)@), pb_ok(*m, *tp, i as nat, pb@), vr == vroot(*m, *pol, *tp, j as nat), va ==> crate::taint_acc::vacc(*m, *pol, *tp, j as nat),
        forall|i2: nat, l: DL| #[trigger] denter(*m, *tp, *b, xt_view(old(t)@), o, i2, *func, args@).contains(l) <==> (en && l == dsrc()),
    ensures xt_wf(final(t)@), xt_ext(old(t)@, final(t)@), *final(ch) == (*old(ch) || !xt_same(old(t)@, final(t)@)),
        xt_same(old(t)@, final(t)@) ==> {
            let f = xt_view(final(t)@);
            &&& dwrite(*m, *tp, *b, f, i as nat, *dest, droot_ret(*m, *pol, *tp, *b, f, o, i as nat, j as nat, *func, args@).union(dxlinks(*m, *b, args@)))
            &&& wc ==> dpollute(*m, *tp, *b, f, i as nat, args@, denter(*m, *tp, *b, f, o, i as nat, *func, args@))
        },
{
    let ghost f0 = xt_view(t@);
    let mut vals = x_droot_vals(m, pol, tp, b, t, j, func, args, vr, va, en, Ghost(o));
    let ghost v0 = vals@;
    x_dxlinks(m, b, args, &mut vals);
    let ghost v = droot_ret(*m, *pol, *tp, *b, f0, o, i as nat, j as nat, *func, args@).union(dxlinks(*m, *b, args@));
    proof {
        assert(pcover(droot_ret(*m, *pol, *tp, *b, f0, o, i as nat, j as nat, *func, args@), xs_view(v0)));
        assert forall|g: DF| #[trigger] v.contains(g) implies xs_view(vals@).contains(g)
            || dsk(g.k) && exists|g2: DF| #[trigger] xs_view(vals@).contains(g2) && g2.k == g.k && g2.l == g.l && dpre(g2.p, g.p) by {
            if !dxlinks(*m, *b, args@).contains(g) {
                let g2 = choose|g2: DF| #[trigger] xs_view(v0).contains(g2) && g2.k == g.k && g2.l == g.l && dpre(g2.p, g.p);
                assert(xs_view(vals@).contains(g2));
            }
        }
    }
    let ghost t0 = t@;
    x_call_opq(m, tp, b, t, pb, i, args, dest, &vals, Ghost(v), en, wc, Ghost(denter(*m, *tp, *b, f0, o, i as nat, *func, args@)), ch);
    proof { if xt_same(t0, t@) { lemma_same_view(t0, t@); } }
}

} // verus!

verus! {

// ------------------------------------------------------------------ heap-model callees

/// `realloc`'s carried facts from its pointer argument's value `s`: below its `Deref` as they are, and its own secrecy
/// facts below a `Deref`; plus the `N` and `Z` of what enters (`en`), and the memory link.
pub open spec fn rea_v(s: ISet<DF>) -> ISet<DF> {
    ISet::new(|g: DF| exists|x: DF| #[trigger] s.contains(x) && (x.p.len() > 0 && x.p[0] == DStep::Deref && g == x
        || x.p == Seq::<DStep>::empty() && dsk(x.k) && g == df(seq![DStep::Deref], x.k, x.l)))
}

pub fn x_rea_v(s: &Vec<XFact>) -> (r: Vec<XFact>)
    requires xs_wf(s@),
    ensures xs_wf(r@), forall|g: DF| #[trigger] rea_v(xs_view(s@)).contains(g) ==> xs_view(r@).contains(g),
{
    let mut out: Vec<XFact> = Vec::new();
    let mut k: usize = 0;
    while k < s.len()
        invariant k <= s@.len(), xs_wf(s@), xs_wf(out@),
            forall|w: int, g: DF| #![trigger s@[w], xs_view(out@).contains(g)] 0 <= w < k && (
                (s@[w].p@.len() > 0 && s@[w].p@[0] == DStep::Deref && g == xf_view(s@[w]))
                || (s@[w].p@.len() == 0 && dsk(s@[w].k) && g == df(seq![DStep::Deref], s@[w].k, dsrc()))) ==> xs_view(out@).contains(g),
        decreases s.len() - k,
    {
        let h = &s[k];
        if h.p.len() > 0 && matches!(h.p[0], DStep::Deref) {
            let x = x_fact_copy(h);
            proof { lemma_view_push(out@, x); }
            out.push(x);
        } else if h.p.len() == 0 && x_dsk(&h.k) {
            let mut p: Vec<DStep> = Vec::new();
            p.push(DStep::Deref);
            let x = x_sf(p, x_dk_copy(&h.k));
            proof { lemma_view_push(out@, x); assert(df(seq![DStep::Deref], h.k, dsrc()) == xf_view(x)); }
            out.push(x);
        }
        k += 1;
    }
    proof {
        assert forall|g: DF| #[trigger] rea_v(xs_view(s@)).contains(g) implies xs_view(out@).contains(g) by {
            let x = choose|x: DF| #[trigger] xs_view(s@).contains(x) && (x.p.len() > 0 && x.p[0] == DStep::Deref && g == x
                || x.p == Seq::<DStep>::empty() && dsk(x.k) && g == df(seq![DStep::Deref], x.k, x.l));
            let w = choose|w: int| 0 <= w < s@.len() && xf_view(#[trigger] s@[w]) == x;
        }
    }
    out
}

/// A heap-model callee `h` (`dheap`).
pub fn x_call_heap(m: &MirCrate, tp: &TPol, b: &Body, t: &mut Vec<Vec<XFact>>, pb: &Vec<bool>, i: usize, h: &crate::sem_heap::HeapFn,
    func: &Operand, args: &Vec<Operand>, dest: &Place, en: bool, Ghost(o): Ghost<Seq<bool>>, ch: &mut bool)
    requires xt_wf(old(t)@), pb_ok(*m, *tp, i as nat, pb@),
        forall|i2: nat, l: DL| #[trigger] denter(*m, *tp, *b, xt_view(old(t)@), o, i2, *func, args@).contains(l) <==> (en && l == dsrc()),
    ensures xt_wf(final(t)@), xt_ext(old(t)@, final(t)@), *final(ch) == (*old(ch) || !xt_same(old(t)@, final(t)@)),
        xt_same(old(t)@, final(t)@) ==> dheap(*m, *tp, *b, xt_view(final(t)@), o, i as nat, *h, *func, args@, *dest),
{
    let ghost t0 = t@;
    let ghost f0 = xt_view(t@);
    let ghost nb = ISet::new(|g: DF| g.p == seq![] && (g.k == DK::N || g.k == DK::Z) && denter(*m, *tp, *b, f0, o, i as nat, *func, args@).contains(g.l));
    let mut vals: Vec<XFact> = Vec::new();
    if en { x_push0(&mut vals, 1); x_push0(&mut vals, 2); }
    proof {
        assert forall|g: DF| #[trigger] nb.contains(g) implies xs_view(vals@).contains(g) by {
            assert(seq![] == Seq::<DStep>::empty());
            if g.k == DK::N { assert(g == sf0(1)); } else { assert(g == sf0(2)); }
        }
    }
    match h {
        crate::sem_heap::HeapFn::Alloc | crate::sem_heap::HeapFn::AllocZeroed => {
            x_dwrite(m, tp, b, t, pb, i, dest, &vals, ch);
            proof {
                if xt_same(t0, t@) {
                    let f = xt_view(t@);
                    lemma_same_view(t0, t@);
                    lemma_dwr_sub(*m, *tp, f, i as nat, dest.local as nat, dpath(*m, *b, *dest), wpun(*m, *b, *dest), dloc(*m, *b, f, i as nat, *dest),
                        dloc(*m, *b, f, i as nat, *dest), nb, xs_view(vals@));
                }
            }
        },
        crate::sem_heap::HeapFn::Realloc => {
            if args.len() >= 1 {
                let s = x_dop(m, tp, b, t, &args[0]);
                let rv = x_rea_v(&s);
                let ghost v1 = vals@;
                let ghost v2;
                x_extend(&mut vals, rv);
                proof { v2 = vals@; }
                match &args[0] {
                    Operand::Copy(q) | Operand::Move(q) => {
                        let (pr, tr) = x_dpath(m, b, q);
                        let mut e: Vec<DStep> = Vec::new();
                        e.push(DStep::Deref);
                        let x = if tr { x_link(&e, DK::X, q.local, &pr) } else {
                            let (mut fl, _) = x_dfull(m, b, q);
                            fl.push(DStep::Deref);
                            x_link(&e, DK::C, q.local, &fl)
                        };
                        proof { lemma_view_push(vals@, x); assert(e@ =~= seq![DStep::Deref]); }
                        vals.push(x);
                    },
                    _ => {},
                }
                let ghost v = nb.union(rea_v(dop(*m, *tp, *b, f0, i as nat, args@[0]))).union(dmem_link(*m, *b, seq![DStep::Deref], args@[0], false));
                proof {
                    assert(dop(*m, *tp, *b, f0, i as nat, args@[0]) =~= xs_view(s@));
                    assert forall|g: DF| #[trigger] v.contains(g) implies xs_view(vals@).contains(g) by {
                        if nb.contains(g) { assert(xs_view(v1).contains(g)); assert(xs_view(v2).contains(g)); }
                        else if rea_v(xs_view(s@)).contains(g) { assert(xs_view(v2).contains(g)); }
                    }
                }
                x_dwrite(m, tp, b, t, pb, i, dest, &vals, ch);
                proof {
                    if xt_same(t0, t@) {
                        let f = xt_view(t@);
                        lemma_same_view(t0, t@);
                        lemma_dwr_sub(*m, *tp, f, i as nat, dest.local as nat, dpath(*m, *b, *dest), wpun(*m, *b, *dest), dloc(*m, *b, f, i as nat, *dest),
                            dloc(*m, *b, f, i as nat, *dest), v, xs_view(vals@));
                        assert(v =~= nb.union(ISet::new(|g: DF| exists|x: DF| #[trigger] dop(*m, *tp, *b, f, i as nat, args@[0]).contains(x)
                            && (x.p.len() > 0 && x.p[0] == DStep::Deref && g == x || x.p == Seq::<DStep>::empty() && dsk(x.k) && g == df(seq![DStep::Deref], x.k, x.l))))
                            .union(dmem_link(*m, *b, seq![DStep::Deref], args@[0], false)));
                    }
                }
            } else { proof { lemma_xt_ext_refl(t@); lemma_same_refl(t@); } }
        },
        crate::sem_heap::HeapFn::WriteBytes => {
            if args.len() >= 2 {
                match &args[0] {
                    Operand::Copy(q) | Operand::Move(q) => {
                        let s1 = x_dop(m, tp, b, t, &args[1]);
                        let sc = x_scal(&s1);
                        let w = x_all_if(sc);
                        x_dwrite_thru(m, tp, b, t, pb, i, q, &w, ch);
                        proof {
                            if xt_same(t0, t@) {
                                let f = xt_view(t@);
                                lemma_same_view(t0, t@);
                                let r = dfull(*m, *b, *q).push(DStep::Deref);
                                let ls = dloc_r(*m, f, i as nat, q.local as nat, r, q.projection@, dtrunc(*m, *b, *q));
                                let dv = dalls(seq![], dscal(dop(*m, *tp, *b, f, i as nat, args@[1])));
                                assert(dop(*m, *tp, *b, f, i as nat, args@[1]) =~= xs_view(s1@));
                                assert forall|g: DF| #[trigger] dv.contains(g) implies xs_view(w@).contains(g) by {
                                    assert(dcut(Seq::<DStep>::empty()) == Seq::<DStep>::empty());
                                    assert(seq![] == Seq::<DStep>::empty());
                                }
                                lemma_dwr_sub(*m, *tp, f, i as nat, q.local as nat, dcut(r), false, ls, ls, dv, xs_view(w@));
                            }
                        }
                    },
                    _ => { proof { lemma_xt_ext_refl(t@); lemma_same_refl(t@); } },
                }
            } else { proof { lemma_xt_ext_refl(t@); lemma_same_refl(t@); } }
        },
        _ => { proof { lemma_xt_ext_refl(t@); lemma_same_refl(t@); } },
    }
}

pub proof fn lemma_same_refl(t: Seq<Vec<XFact>>)
    ensures xt_same(t, t),
{
    assert forall|l: int| 0 <= l < t.len() implies (#[trigger] t[l])@ == t[l]@ by {}
}

} // verus!

verus! {

// ------------------------------------------------------------------ drops

/// Place `p`'s location carries the secret (`dloc`), exactly.
pub fn x_dloc(m: &MirCrate, b: &Body, t: &Vec<Vec<XFact>>, p: &Place) -> (r: bool)
    ensures forall|i: nat, l: DL| #[trigger] dloc(*m, *b, xt_view(t@), i, *p).contains(l) <==> (r && l == dsrc()),
{
    let (full, _) = x_dfull(m, b, p);
    let (_, tr) = x_dpath(m, b, p);
    let r = x_loc_r(m, t, p.local, &full, &p.projection, tr);
    proof {
        assert forall|i: nat, l: DL| #[trigger] dloc(*m, *b, xt_view(t@), i, *p).contains(l) <==> (r && l == dsrc()) by {
            assert(dloc(*m, *b, xt_view(t@), i, *p) == dloc_r(*m, xt_view(t@), i, p.local as nat, full@, p.projection@, tr));
        }
    }
    r
}

/// What a drop of `p` hands its glue's parameter: `p`'s secrecy facts below a `Deref`, and its location's `I` and `N`.
pub open spec fn drop_ok(m: MirCrate, tp: TPol, b: Body, ins: Seq<DInst>, f: Seq<ISet<DF>>, i: nat, g: nat, y: nat, p: Place) -> bool {
    &&& y < ins.len() && ins[y as int].j == g
    &&& ins[y as int].ctx.len() >= 1 ==> forall|h: DF| #[trigger] dread(m, tp, b, f, i, p).contains(h) && dsk(h.k)
        ==> cheld(ins[y as int].ctx[0], (dcut(seq![DStep::Deref] + h.p), h.k))
    &&& ins[y as int].ctx.len() >= 1 ==> forall|h: DF| #[trigger] dlocf(dloc(m, b, f, i, p)).contains(h)
        ==> cheld(ins[y as int].ctx[0], (h.p, h.k))
}

/// The one-row pairs table of a drop of `p`.
pub fn x_drop_pairs(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<Vec<XFact>>, p: &Place) -> (r: Vec<Vec<XPair>>)
    requires xt_wf(t@),
    ensures r@.len() == 1, pairs_wf(r@),
        forall|i: nat, h: DF| #[trigger] dread(*m, *tp, *b, xt_view(t@), i, *p).contains(h) && dsk(h.k)
            ==> xc_view(r@[0]@).contains((dcut(seq![DStep::Deref] + h.p), h.k)),
        forall|i: nat, h: DF| #[trigger] dlocf(dloc(*m, *b, xt_view(t@), i, *p)).contains(h) ==> xc_view(r@[0]@).contains((h.p, h.k)),
{
    let v = x_dread(m, tp, b, t, p);
    let mut row: Vec<XPair> = Vec::new();
    let mut d: Vec<DStep> = Vec::new();
    d.push(DStep::Deref);
    let mut q: usize = 0;
    while q < v.len()
        invariant q <= v@.len(), xs_wf(v@), xc_wf(row@), d@ == seq![DStep::Deref],
            forall|w: int| 0 <= w < q && dsk((#[trigger] v@[w]).k) ==> xc_view(row@).contains((dcut(seq![DStep::Deref] + v@[w].p@), v@[w].k)),
        decreases v.len() - q,
    {
        if x_dsk(&v[q].k) {
            let ghost r0 = row@;
            let pc = x_path_cat(&d, &v[q].p);
            let pp = x_path_cut(&pc);
            proof { lemma_dcut(pc@); }
            row.push((pp, x_dk_copy(&v[q].k)));
            proof {
                assert forall|w: int| 0 <= w < q + 1 && dsk((#[trigger] v@[w]).k) implies xc_view(row@).contains((dcut(seq![DStep::Deref] + v@[w].p@), v@[w].k)) by {
                    if w < q { let z = choose|z: int| 0 <= z < r0.len() && (#[trigger] r0[z]).0@ == dcut(seq![DStep::Deref] + v@[w].p@) && r0[z].1 == v@[w].k; assert(row@[z] == r0[z]); }
                    else { assert(row@[r0.len() as int].0@ == dcut(seq![DStep::Deref] + v@[w].p@)); }
                }
            }
        }
        q += 1;
    }
    let loc = x_dloc(m, b, t, p);
    let ghost r1 = row@;
    if loc {
        row.push((Vec::new(), DK::I));
        row.push((Vec::new(), DK::N));
    }
    proof {
        assert forall|i: nat, h: DF| #[trigger] dread(*m, *tp, *b, xt_view(t@), i, *p).contains(h) && dsk(h.k)
            implies xc_view(row@).contains((dcut(seq![DStep::Deref] + h.p), h.k)) by {
            assert(xs_view(v@).contains(h));
            let w = choose|w: int| 0 <= w < v@.len() && xf_view(#[trigger] v@[w]) == h;
            let z = choose|z: int| 0 <= z < r1.len() && (#[trigger] r1[z]).0@ == dcut(seq![DStep::Deref] + v@[w].p@) && r1[z].1 == v@[w].k;
            assert(row@[z] == r1[z]);
        }
        assert forall|i: nat, h: DF| #[trigger] dlocf(dloc(*m, *b, xt_view(t@), i, *p)).contains(h) implies xc_view(row@).contains((h.p, h.k)) by {
            assert(h.p == Seq::<DStep>::empty()) by { assert(seq![] == Seq::<DStep>::empty()); }
            if h.k == DK::I { assert(row@[r1.len() as int].0@ == h.p); } else { assert(row@[r1.len() as int + 1].0@ == h.p); }
        }
    }
    let mut r: Vec<Vec<XPair>> = Vec::new();
    r.push(row);
    proof { assert forall|k: int| 0 <= k < r@.len() implies xc_wf((#[trigger] r@[k])@) by {} }
    r
}

/// A drop of `p` whose glue `g` has a body (block `bb` of instance `x`, fn `i`): pick its instance and hand it the pairs.
pub fn x_call_drop(m: &MirCrate, tp: &TPol, b: &Body, ins: &mut Vec<XInst>, byfn: &mut Vec<Vec<usize>>, x: usize, bb: usize, i: usize,
    g: usize, p: &Place, nloc: usize, nblk: usize, kmax: usize, ch: &mut bool)
    requires calls_req(old(ins)@, old(byfn)@, x, bb, g),
    ensures xis_wf(final(ins)@), byfn_ok(final(ins)@, final(byfn)@), final(byfn)@.len() == old(byfn)@.len(), ins_keep(old(ins)@, final(ins)@),
        *old(ch) ==> *final(ch),
        !*final(ch) ==> xis_same(old(ins)@, final(ins)@) && drop_ok(*m, *tp, *b, xis_view(final(ins)@), xis_view(final(ins)@)[x as int].f,
            i as nat, g as nat, final(ins)@[x as int].cs@[bb as int] as nat, *p),
{
    let ghost i0 = ins@;
    proof { assert(xi_wf(ins@[x as int])); }
    let pairs = x_drop_pairs(m, tp, b, &ins[x].f, p);
    let cur = ins[x].cs[bb];
    let mut c = false;
    let y = x_pick(ins, byfn, g, &pairs, nloc, nblk, kmax, cur, &mut c);
    let ghost i1 = ins@;
    proof { assert(i1[x as int].cs == i0[x as int].cs); }
    x_set_cs(ins, x, bb, y, &mut c);
    if c { *ch = true; }
    proof {
        let i2 = ins@;
        assert forall|z: int| 0 <= z < ins@.len() implies xi_wf(#[trigger] ins@[z]) by {
            if z != x as int { assert(ins@[z] == i1[z]); }
        }
        assert forall|j2: int, w2: int| 0 <= j2 < byfn@.len() && 0 <= w2 < byfn@[j2]@.len() implies (#[trigger] byfn@[j2]@[w2]) < ins@.len() && ins@[byfn@[j2]@[w2] as int].j == j2 by {
            assert(byfn_ok(i1, byfn@));
        }
        assert forall|z: int| 0 <= z < i0.len() implies (#[trigger] ins@[z]).j == i0[z].j && ins@[z].f@.len() == i0[z].f@.len()
            && ins@[z].cs@.len() == i0[z].cs@.len() && ins@[z].ctx@.len() == i0[z].ctx@.len() by {
            assert(i1[z].f == i0[z].f);
        }
        if !c {
            assert(xis_same(i0, i1));
            assert(i2 == i1);
            let v = xis_view(ins@);
            let f = v[x as int].f;
            assert(f == xt_view(i0[x as int].f@));
            assert(ctx_covers(i1[y as int].ctx@, pairs@));
            assert forall|h: DF| #[trigger] dread(*m, *tp, *b, f, i as nat, *p).contains(h) && dsk(h.k)
                implies cheld(v[y as int].ctx[0], (dcut(seq![DStep::Deref] + h.p), h.k)) by {
                let pr = (dcut(seq![DStep::Deref] + h.p), h.k);
                let q = choose|q: int| 0 <= q < pairs@[0]@.len() && (#[trigger] pairs@[0]@[q]).0@ == pr.0 && pairs@[0]@[q].1 == pr.1;
                assert(cheld(xc_view(i1[y as int].ctx@[0]@), (pairs@[0]@[q].0@, pairs@[0]@[q].1)));
            }
            assert forall|h: DF| #[trigger] dlocf(dloc(*m, *b, f, i as nat, *p)).contains(h)
                implies cheld(v[y as int].ctx[0], (h.p, h.k)) by {
                let q = choose|q: int| 0 <= q < pairs@[0]@.len() && (#[trigger] pairs@[0]@[q]).0@ == h.p && pairs@[0]@[q].1 == h.k;
                assert(cheld(xc_view(i1[y as int].ctx@[0]@), (pairs@[0]@[q].0@, pairs@[0]@[q].1)));
            }
        }
    }
}

} // verus!

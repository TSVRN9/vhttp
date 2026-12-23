//! The checker of `guard::guarded_in`. For each body of a translated root, `flow` (an unverified forward pass) finds the
//! facts at each block's entry, and `x_body_g` checks them: every projection, division and `Unreachable` of a block a run
//! can reach stands under its guard. `guarded_root` then gives `never_ub`: no run from well-typed arguments meets the UB
//! `ub::run_ub` names. An operation outside the rules (a signed or unchecked operator, an index bound from no `Lt`, a call
//! with no return target) is refused, whatever its runs do. Nothing here is trusted: what `never_ub` means rests on `sem`'s
//! and `ub`'s definitions and on the dump.
use crate::eval_const::e_const_val;
use crate::eval_tab::*;
use crate::guard::*;
use crate::interp_val::CVal;
#[cfg(verus_keep_ghost)]
use crate::interp_val::cv;
use crate::lower::FnInfo;
#[cfg(verus_keep_ghost)]
use crate::lower_fn::*;
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::rel::marks;
#[allow(unused_imports)]
use crate::sem::*;
#[cfg(verus_keep_ghost)]
use crate::sim_entry::wt_args;
#[cfg(verus_keep_ghost)]
use crate::typed::*;
#[cfg(verus_keep_ghost)]
use crate::typed_loc::*;
use crate::typed_x::*;
#[cfg(verus_keep_ghost)]
use crate::ub::*;
use ctcore::syntax::IntTy as CTy;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{bits, binop, ival, read_at, signed, Frame, Val, PE};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ facts

fn s_eq(a: &St, b: &St) -> (r: bool)
    ensures r == (*a == *b),
{
    match (a, b) { (St::D, St::D) => true, (St::F(i), St::F(j)) => *i == *j, (St::V(i), St::V(j)) => *i == *j, _ => false }
}

fn a_eq(a: &Atom, b: &Atom) -> (r: bool)
    ensures r == (*a == *b),
{
    match (a, b) { (Atom::L(i), Atom::L(j)) => *i == *j, (Atom::C(i), Atom::C(j)) => *i == *j, _ => false }
}

fn p_eq(a: &Vec<St>, b: &Vec<St>) -> (r: bool)
    ensures r ==> a@ == b@,
{
    if a.len() != b.len() { return false; }
    let mut k: usize = 0;
    while k < a.len()
        invariant k <= a@.len(), a@.len() == b@.len(), forall|j: int| 0 <= j < k ==> a@[j] == b@[j],
        decreases a.len() - k,
    {
        if !s_eq(&a[k], &b[k]) { return false; }
        k += 1;
    }
    assert(a@ =~= b@);
    true
}

fn p_copy(a: &Vec<St>) -> (r: Vec<St>)
    ensures r@ == a@,
{
    let mut r: Vec<St> = Vec::new();
    while r.len() < a.len()
        invariant r@.len() <= a@.len(), forall|j: int| 0 <= j < r@.len() ==> r@[j] == a@[j],
        decreases a.len() - r.len(),
    {
        let k = r.len();
        r.push(a[k]);
    }
    assert(r@ =~= a@);
    r
}

/// The facts say the same of every frame.
pub open spec fn same(a: Fact, b: Fact) -> bool { forall|m: MirCrate, c: Body, fr: Frame| #![trigger says(m, c, a, fr)] #![trigger says(m, c, b, fr)] says(m, c, a, fr) == says(m, c, b, fr) }

fn f_eq(a: &Fact, b: &Fact) -> (r: bool)
    ensures r ==> same(*a, *b),
{
    match (a, b) {
        (Fact::Var { l, path, k }, Fact::Var { l: l2, path: p2, k: k2 }) => *l == *l2 && *k == *k2 && p_eq(path, p2),
        (Fact::Len { n, l, path }, Fact::Len { n: n2, l: l2, path: p2 }) => *n == *n2 && *l == *l2 && p_eq(path, p2),
        (Fact::Dis { d, l, path, t }, Fact::Dis { d: d2, l: l2, path: p2, t: t2 }) => *d == *d2 && *l == *l2 && *t == *t2 && p_eq(path, p2),
        (Fact::CLt { c, i, n }, Fact::CLt { c: c2, i: i2, n: n2 }) => *c == *c2 && a_eq(i, i2) && a_eq(n, n2),
        (Fact::CZ { c, x }, Fact::CZ { c: c2, x: x2 }) => *c == *c2 && *x == *x2,
        (Fact::Lt { i, n }, Fact::Lt { i: i2, n: n2 }) => a_eq(i, i2) && a_eq(n, n2),
        (Fact::Nz { x }, Fact::Nz { x: x2 }) => *x == *x2,
        (Fact::Param { n, l }, Fact::Param { n: n2, l: l2 }) => *n == *n2 && *l == *l2,
        _ => false,
    }
}

fn f_copy(a: &Fact) -> (r: Fact)
    ensures same(r, *a),
{
    match a {
        Fact::Var { l, path, k } => Fact::Var { l: *l, path: p_copy(path), k: *k },
        Fact::Len { n, l, path } => Fact::Len { n: *n, l: *l, path: p_copy(path) },
        Fact::Dis { d, l, path, t } => Fact::Dis { d: *d, l: *l, path: p_copy(path), t: *t },
        Fact::CLt { c, i, n } => Fact::CLt { c: *c, i: *i, n: *n },
        Fact::CZ { c, x } => Fact::CZ { c: *c, x: *x },
        Fact::Lt { i, n } => Fact::Lt { i: *i, n: *n },
        Fact::Nz { x } => Fact::Nz { x: *x },
        Fact::Param { n, l } => Fact::Param { n: *n, l: *l },
    }
}

fn x_atom_on(a: &Atom, x: usize) -> (r: bool)
    ensures r == atom_on(*a, x),
{
    a_eq(a, &Atom::L(x))
}

fn x_mentions(f: &Fact, x: usize) -> (r: bool)
    ensures r == mentions(*f, x),
{
    match f {
        Fact::Var { l, .. } => *l == x,
        Fact::Len { n, l, .. } => *n == x || *l == x,
        Fact::Dis { d, l, .. } => *d == x || *l == x,
        Fact::CLt { c, i, n } => *c == x || x_atom_on(i, x) || x_atom_on(n, x),
        Fact::CZ { c, x: y } => *c == x || *y == x,
        Fact::Lt { i, n } => x_atom_on(i, x) || x_atom_on(n, x),
        Fact::Nz { x: y } => *y == x,
        Fact::Param { n, .. } => *n == x,
    }
}

/// Where `a` holds, so does `b`.
pub open spec fn gives(a: Seq<Fact>, b: Seq<Fact>) -> bool { forall|m: MirCrate, c: Body, fr: Frame| #[trigger] holds(m, c, a, fr) ==> holds(m, c, b, fr) }

/// Whether `f` is one of `fs`.
fn x_in(f: &Fact, fs: &Vec<Fact>) -> (r: bool)
    ensures r ==> exists|i: int| 0 <= i < fs@.len() && same(*f, #[trigger] fs@[i]),
{
    let mut k: usize = 0;
    while k < fs.len()
        invariant k <= fs@.len(),
        decreases fs.len() - k,
    {
        if f_eq(f, &fs[k]) { assert(same(*f, fs@[k as int])); return true; }
        k += 1;
    }
    false
}

/// Each of `need` is one of `fs`.
fn x_sub(need: &Vec<Fact>, fs: &Vec<Fact>) -> (r: bool)
    ensures r ==> gives(fs@, need@),
{
    let mut k: usize = 0;
    while k < need.len()
        invariant k <= need@.len(), forall|j: int| 0 <= j < k ==> exists|i: int| 0 <= i < fs@.len() && same(#[trigger] need@[j], #[trigger] fs@[i]),
        decreases need.len() - k,
    {
        if !x_in(&need[k], fs) { return false; }
        k += 1;
    }
    proof {
        assert forall|m: MirCrate, b: Body, fr: Frame| #[trigger] holds(m, b, fs@, fr) implies holds(m, b, need@, fr) by {
            assert forall|j: int| 0 <= j < need@.len() implies says(m, b, #[trigger] need@[j], fr) by {
                let i = choose|i: int| 0 <= i < fs@.len() && same(need@[j], #[trigger] fs@[i]);
                assert(says(m, b, fs@[i], fr));
            }
        }
    }
    true
}

fn fs_copy(fs: &Vec<Fact>) -> (r: Vec<Fact>)
    ensures gives(fs@, r@),
{
    let mut r: Vec<Fact> = Vec::new();
    while r.len() < fs.len()
        invariant r@.len() <= fs@.len(), forall|j: int| 0 <= j < r@.len() ==> same(#[trigger] r@[j], fs@[j]),
        decreases fs.len() - r.len(),
    {
        let k = r.len();
        r.push(f_copy(&fs[k]));
    }
    proof {
        assert forall|m: MirCrate, b: Body, fr: Frame| #[trigger] holds(m, b, fs@, fr) implies holds(m, b, r@, fr) by {
            assert forall|j: int| 0 <= j < r@.len() implies says(m, b, #[trigger] r@[j], fr) by { assert(says(m, b, fs@[j], fr)); }
        }
    }
    r
}

/// Where `a` held before a write (`rest_same`), `r` holds after it.
pub open spec fn survive(b: Body, a: Seq<Fact>, r: Seq<Fact>, x: Option<usize>, mu: bool) -> bool {
    forall|m: MirCrate, f1: Frame, f2: Frame| #[trigger] holds(m, b, a, f1) && #[trigger] rest_same(b, x, mu, f1, f2) && slens(m, b, f1, f2) && f1.locals.len() == b.locals@.len() ==> holds(m, b, r, f2)
}

/// Whether a write hits a local `f` mentions.
fn x_hits(Ghost(b): Ghost<Body>, lb: &Vec<bool>, f: &Fact, x: Option<usize>, mu: bool) -> (r: bool)
    requires lent_is(b, lb@),
    ensures !r ==> !hits(b, *f, x, mu),
{
    if let Some(y) = x { if x_mentions(f, y) { return true; } }
    if mu {
        let mut k: usize = 0;
        while k < lb.len()
            invariant k <= lb@.len(), forall|j: usize| j < k && lb@[j as int] ==> !#[trigger] mentions(*f, j),
            decreases lb.len() - k,
        {
            if lb[k] && x_mentions(f, k) { return true; }
            k += 1;
        }
        proof {
            assert forall|j: usize| #[trigger] mentions(*f, j) && j < b.locals@.len() implies !lent(b, j as nat) by { lemma_marks(lb@, j as nat); }
        }
    }
    false
}

/// The facts that mention no local a write hits.
fn kill(Ghost(b): Ghost<Body>, lb: &Vec<bool>, fs: &Vec<Fact>, x: Option<usize>, mu: bool) -> (r: Vec<Fact>)
    requires lent_is(b, lb@),
    ensures survive(b, fs@, r@, x, mu),
{
    hide(rest_same);
    hide(hits);
    hide(lent_is);
    let mut r: Vec<Fact> = Vec::new();
    let mut k: usize = 0;
    while k < fs.len()
        invariant k <= fs@.len(), survive(b, fs@, r@, x, mu), lent_is(b, lb@),
        decreases fs.len() - k,
    {
        if !x_hits(Ghost(b), lb, &fs[k], x, mu) {
            let ghost r0 = r@;
            let f = f_copy(&fs[k]);
            r.push(f);
            proof {
                assert forall|m: MirCrate, f1: Frame, f2: Frame| #[trigger] holds(m, b, fs@, f1) && #[trigger] rest_same(b, x, mu, f1, f2) && slens(m, b, f1, f2) && f1.locals.len() == b.locals@.len()
                    implies holds(m, b, r@, f2) by {
                    assert(says(m, b, fs@[k as int], f1));
                    lemma_keep(m, b, fs@[k as int], f1, f2, x, mu);
                    assert(holds(m, b, r0, f2));
                    lemma_push(m, b, r0, f, f2);
                }
            }
        }
        k += 1;
    }
    r
}

proof fn lemma_push(m: MirCrate, b: Body, fs: Seq<Fact>, f: Fact, fr: Frame)
    requires holds(m, b, fs, fr), says(m, b, f, fr),
    ensures holds(m, b, fs.push(f), fr),
{
    assert forall|i: int| 0 <= i < fs.push(f).len() implies says(m, b, #[trigger] fs.push(f)[i], fr) by { if i < fs.len() { assert(says(m, b, fs[i], fr)); } }
}

// ------------------------------------------------------------------ places

/// Whether `path` is the first `n` projections of `p`.
fn x_path_is(path: &Vec<St>, p: &Place, n: usize) -> (r: bool)
    ensures r ==> path_is(path@, *p, n as nat),
{
    if path.len() != n || n > p.projection.len() { return false; }
    let mut k: usize = 0;
    while k < n
        invariant k <= n, path@.len() == n, n <= p.projection@.len(), forall|j: int| 0 <= j < k ==> st_is(#[trigger] path@[j], p.projection@[j]),
        decreases n - k,
    {
        let ok = match &p.projection[k] {
            ProjectionElem::Deref => s_eq(&path[k], &St::D),
            ProjectionElem::Field(i, _) => s_eq(&path[k], &St::F(*i)),
            ProjectionElem::Downcast(v) => s_eq(&path[k], &St::V(*v)),
            _ => false,
        };
        if !ok { return false; }
        k += 1;
    }
    true
}

/// `p`'s projections as a path, unless one is an index.
fn x_path(p: &Place) -> (r: Option<Vec<St>>)
    ensures r matches Some(v) ==> path_is(v@, *p, p.projection@.len()),
{
    let mut v: Vec<St> = Vec::new();
    while v.len() < p.projection.len()
        invariant v@.len() <= p.projection@.len(), forall|j: int| 0 <= j < v@.len() ==> st_is(#[trigger] v@[j], p.projection@[j]),
        decreases p.projection.len() - v.len(),
    {
        let k = v.len();
        match &p.projection[k] {
            ProjectionElem::Deref => v.push(St::D),
            ProjectionElem::Field(i, _) => v.push(St::F(*i)),
            ProjectionElem::Downcast(j) => v.push(St::V(*j)),
            _ => return None,
        }
    }
    Some(v)
}

/// The type after the first `n` projections of `p`.
fn x_ty_at(m: &MirCrate, tb: &Tabs, b: &Body, p: &Place, n: usize) -> (r: Option<Ty>)
    requires tabs_ok(*m, *tb), n <= p.projection@.len(), p.local < b.locals@.len(),
    ensures r is Some ==> tys_along(*m, b.locals@[p.local as int].ty, p.projection@, n as nat) == r,
{
    let mut u = b.locals[p.local].ty;
    let mut k: usize = 0;
    while k < n
        invariant k <= n, n <= p.projection@.len(), tabs_ok(*m, *tb), p.local < b.locals@.len(),
            tys_along(*m, b.locals@[p.local as int].ty, p.projection@, k as nat) == Some(u),
        decreases n - k,
    {
        u = t_proj_ty(m, tb, u, &p.projection[k])?;
        k += 1;
    }
    Some(u)
}

/// The sequence `n` projections of `p` reach, where `fs` holds, has length `aval(y)`.
pub open spec fn len_is(m: MirCrate, b: Body, fs: Seq<Fact>, p: Place, n: nat, y: Atom) -> bool {
    forall|fr: Frame, ini: Set<nat>| #[trigger] at_place(m, b, fs, p, fr, ini, n)
        ==> (reach_val(fr, p, n) matches Some(Val::Arr(vs)) ==> (aval(fr, y) matches Some(x) && x as nat == vs.len()))
}

proof fn lemma_len_fact(m: MirCrate, b: Body, fs: Seq<Fact>, p: Place, n: nat, i: int, y: usize, path: Vec<St>)
    requires 0 <= i < fs.len(), fs[i] == (Fact::Len { n: y, l: p.local, path }), path_is(path@, p, n), !is_mut_ref(m, b.locals@[p.local as int].ty),
    ensures len_is(m, b, fs, p, n, Atom::L(y)),
{
    hide(fr_ok);
    hide(place_t);
    assert forall|fr: Frame, ini: Set<nat>| #[trigger] at_place(m, b, fs, p, fr, ini, n)
        implies (reach_val(fr, p, n) matches Some(Val::Arr(vs)) ==> (aval(fr, Atom::L(y)) matches Some(x) && x as nat == vs.len())) by {
        assert(says(m, b, fs[i], fr));
        lemma_part(m, b, fs, p, fr, ini, path@);
    }
}

/// The slice behind a `&mut` parameter is as long as its fact says.
proof fn lemma_len_param(m: MirCrate, b: Body, fs: Seq<Fact>, p: Place, i: int, y: usize)
    requires 0 <= i < fs.len(), fs[i] == (Fact::Param { n: y, l: p.local }), p.projection@.len() > 0, p.projection@[0] is Deref,
    ensures len_is(m, b, fs, p, 1, Atom::L(y)),
{
    hide(place_t);
    assert forall|fr: Frame, ini: Set<nat>| #[trigger] at_place(m, b, fs, p, fr, ini, 1)
        implies (reach_val(fr, p, 1) matches Some(Val::Arr(vs)) ==> (aval(fr, Atom::L(y)) matches Some(x) && x as nat == vs.len())) by {
        assert(says(m, b, fs[i], fr));
        assert(mut_par(m, b, p.local as nat));
        reveal_with_fuel(places, 2);
        assert(fr.locals[p.local as int] == Val::Mut(slot_loc(p.local as nat)));
        assert(read_at(fr.slots[p.local - 1], Seq::<PE>::empty()) == fr.slots[p.local - 1]);
    }
}

/// An array's length is its type's.
proof fn lemma_len_arr(m: MirCrate, b: Body, fs: Seq<Fact>, p: Place, n: nat, k: u64)
    requires tys_along(m, b.locals@[p.local as int].ty, p.projection@, n) matches Some(t) && (rigid(m, t) matches Some(RigidTy::Array(e, c)) && const_usize(m, c.id) == Some(k)),
    ensures len_is(m, b, fs, p, n, Atom::C(k as u128)),
{
    assert forall|fr: Frame, ini: Set<nat>| #[trigger] at_place(m, b, fs, p, fr, ini, n)
        implies (reach_val(fr, p, n) matches Some(Val::Arr(vs)) ==> k as nat == vs.len()) by {
        lemma_places(m, b, fr, ini, p, n);
        let t = tys_along(m, b.locals@[p.local as int].ty, p.projection@, n)->Some_0;
        if n == 0 { assert(ini.contains(p.local as nat)); }
        assert(strip_pat(m, t) == t);
        assert(vt(m, t, reach_val(fr, p, n)->Some_0));
    }
}

/// The length of the array or slice `n` projections of `p` reach: a constant, or a local a fact names.
fn x_len(m: &MirCrate, tb: &Tabs, b: &Body, fs: &Vec<Fact>, p: &Place, n: usize) -> (r: Vec<Atom>)
    requires tabs_ok(*m, *tb), n <= p.projection@.len(),
    ensures forall|i: int| 0 <= i < r@.len() ==> len_is(*m, *b, fs@, *p, n as nat, #[trigger] r@[i]),
{
    let mut r: Vec<Atom> = Vec::new();
    if p.local >= b.locals.len() { return r; }
    if let Some(t) = x_ty_at(m, tb, b, p, n) {
        if let Some(RigidTy::Array(_, c)) = t_rigid(m, tb, t) {
            if let Some(k) = t_const_usize(m, tb, c.id) {
                proof { lemma_len_arr(*m, *b, fs@, *p, n as nat, k); }
                r.push(Atom::C(k as u128));
            }
        }
    }
    let mut i: usize = 0;
    if t_is_mut_ref(m, tb, b.locals[p.local].ty) {
        if n != 1 || !matches!(p.projection[0], ProjectionElem::Deref) { return r; }
        while i < fs.len()
            invariant i <= fs@.len(), n == 1, n <= p.projection@.len(), p.projection@[0] is Deref,
                forall|j: int| 0 <= j < r@.len() ==> len_is(*m, *b, fs@, *p, n as nat, #[trigger] r@[j]),
            decreases fs.len() - i,
        {
            if let Fact::Param { n: y, l } = &fs[i] {
                if *l == p.local {
                    proof { lemma_len_param(*m, *b, fs@, *p, i as int, *y); }
                    r.push(Atom::L(*y));
                }
            }
            i += 1;
        }
        return r;
    }
    while i < fs.len()
        invariant i <= fs@.len(), n <= p.projection@.len(), !is_mut_ref(*m, b.locals@[p.local as int].ty),
            forall|j: int| 0 <= j < r@.len() ==> len_is(*m, *b, fs@, *p, n as nat, #[trigger] r@[j]),
        decreases fs.len() - i,
    {
        if let Fact::Len { n: y, l, path } = &fs[i] {
            if *l == p.local && x_path_is(path, p, n) {
                proof { lemma_len_fact(*m, *b, fs@, *p, n as nat, i as int, *y, *path); }
                r.push(Atom::L(*y));
            }
        }
        i += 1;
    }
    r
}

/// `less(i, y)` where `fs` holds.
pub open spec fn lt_g(m: MirCrate, b: Body, fs: Seq<Fact>, i: Atom, y: Atom) -> bool { forall|fr: Frame| #[trigger] holds(m, b, fs, fr) ==> less(fr, i, y) }

/// An `Lt` fact, or two constants, put `i` below `y`.
fn x_lt(Ghost(m): Ghost<MirCrate>, Ghost(b): Ghost<Body>, fs: &Vec<Fact>, i: &Atom, y: &Atom) -> (r: bool)
    ensures r ==> lt_g(m, b, fs@, *i, *y),
{
    if let (Atom::C(a), Atom::C(c)) = (i, y) { return *a < *c; }
    let mut k: usize = 0;
    while k < fs.len()
        invariant k <= fs@.len(),
        decreases fs.len() - k,
    {
        if let Fact::Lt { i: i2, n } = &fs[k] {
            if a_eq(i, i2) && a_eq(n, y) {
                proof { assert forall|fr: Frame| #[trigger] holds(m, b, fs@, fr) implies less(fr, *i, *y) by { assert(says(m, b, fs@[k as int], fr)); } }
                return true;
            }
        }
        k += 1;
    }
    false
}

/// The sequence `n` projections of `p` reach is longer than `i`.
pub open spec fn below(m: MirCrate, b: Body, fs: Seq<Fact>, p: Place, n: nat, i: Atom) -> bool {
    forall|fr: Frame, ini: Set<nat>| #[trigger] at_place(m, b, fs, p, fr, ini, n)
        ==> (reach_val(fr, p, n) matches Some(Val::Arr(vs)) ==> (aval(fr, i) matches Some(a) && (a as nat) < vs.len()))
}

proof fn lemma_below(m: MirCrate, b: Body, fs: Seq<Fact>, p: Place, n: nat, i: Atom, y: Atom)
    requires len_is(m, b, fs, p, n, y), lt_g(m, b, fs, i, y),
    ensures below(m, b, fs, p, n, i),
{
    hide(fr_ok);
    hide(place_t);
    hide(says);
}

fn x_below(m: &MirCrate, tb: &Tabs, b: &Body, fs: &Vec<Fact>, p: &Place, n: usize, i: &Atom) -> (r: bool)
    requires tabs_ok(*m, *tb), n <= p.projection@.len(),
    ensures r ==> below(*m, *b, fs@, *p, n as nat, *i),
{
    let ys = x_len(m, tb, b, fs, p, n);
    let mut k: usize = 0;
    while k < ys.len()
        invariant k <= ys@.len(), forall|j: int| 0 <= j < ys@.len() ==> len_is(*m, *b, fs@, *p, n as nat, #[trigger] ys@[j]),
        decreases ys.len() - k,
    {
        if x_lt(Ghost(*m), Ghost(*b), fs, i, &ys[k]) {
            proof { lemma_below(*m, *b, fs@, *p, n as nat, *i, ys@[k as int]); }
            return true;
        }
        k += 1;
    }
    false
}

/// `below` for some constant `a >= k - 1`: at least `k` elements.
fn x_atleast(m: &MirCrate, tb: &Tabs, b: &Body, fs: &Vec<Fact>, p: &Place, n: usize, k: u64) -> (r: bool)
    requires tabs_ok(*m, *tb), n <= p.projection@.len(), k > 0,
    ensures r ==> exists|a: u128| k <= a + 1 && #[trigger] below(*m, *b, fs@, *p, n as nat, Atom::C(a)),
{
    let a = (k - 1) as u128;
    if x_below(m, tb, b, fs, p, n, &Atom::C(a)) { return true; }
    let mut j: usize = 0;
    while j < fs.len()
        invariant j <= fs@.len(), tabs_ok(*m, *tb), n <= p.projection@.len(), k > 0, a == k - 1,
        decreases fs.len() - j,
    {
        if let Fact::Lt { i: Atom::C(c), .. } = &fs[j] {
            if *c >= a && x_below(m, tb, b, fs, p, n, &Atom::C(*c)) { return true; }
        }
        j += 1;
    }
    false
}

proof fn lemma_var_fact(m: MirCrate, b: Body, fs: Seq<Fact>, p: Place, n: nat, i: int, k: usize, path: Vec<St>)
    requires 0 <= i < fs.len(), fs[i] == (Fact::Var { l: p.local, path, k }), path_is(path@, p, n), !is_mut_ref(m, b.locals@[p.local as int].ty),
        n < p.projection@.len(), p.projection@[n as int] == ProjectionElem::Downcast(k),
    ensures proj_g(m, b, fs, p, n),
{
    hide(fr_ok);
    hide(place_t);
    assert forall|fr: Frame, ini: Set<nat>| #[trigger] at_place(m, b, fs, p, fr, ini, n)
        implies !proj_ub(fr, places(fr, place_base(p), p.projection@, n)->Some_0.0, p.projection@[n as int]) by {
        assert(says(m, b, fs[i], fr));
        lemma_part(m, b, fs, p, fr, ini, path@);
    }
}

/// `p`'s value after `n` projections is of variant `k` or stores none, by a `Var` fact.
fn x_var(m: &MirCrate, tb: &Tabs, b: &Body, fs: &Vec<Fact>, p: &Place, n: usize, k: usize) -> (r: bool)
    requires tabs_ok(*m, *tb), n < p.projection@.len(), p.projection@[n as int] == ProjectionElem::Downcast(k),
    ensures r ==> proj_g(*m, *b, fs@, *p, n as nat),
{
    if p.local >= b.locals.len() || t_is_mut_ref(m, tb, b.locals[p.local].ty) { return false; }
    let mut i: usize = 0;
    while i < fs.len()
        invariant i <= fs@.len(), n < p.projection@.len(), p.projection@[n as int] == ProjectionElem::Downcast(k), !is_mut_ref(*m, b.locals@[p.local as int].ty),
        decreases fs.len() - i,
    {
        if let Fact::Var { l, path, k: k2 } = &fs[i] {
            if *l == p.local && *k2 == k && x_path_is(path, p, n) {
                proof { lemma_var_fact(*m, *b, fs@, *p, n as nat, i as int, k, *path); }
                return true;
            }
        }
        i += 1;
    }
    false
}

proof fn lemma_idx_g(m: MirCrate, b: Body, fs: Seq<Fact>, p: Place, n: nat, a: Atom)
    requires n < p.projection@.len(), below(m, b, fs, p, n, a), match p.projection@[n as int] {
        ProjectionElem::Index(x) => a == Atom::L(x),
        ProjectionElem::ConstantIndex { offset, min_length, from_end } => a matches Atom::C(c) && min_length <= c + 1
            && if from_end { 1 <= offset <= min_length } else { offset < min_length },
        _ => false,
    },
    ensures proj_g(m, b, fs, p, n),
{
    hide(fr_ok);
    hide(place_t);
    hide(holds);
    assert forall|fr: Frame, ini: Set<nat>| #[trigger] at_place(m, b, fs, p, fr, ini, n)
        implies !proj_ub(fr, places(fr, place_base(p), p.projection@, n)->Some_0.0, p.projection@[n as int]) by {
        lemma_places(m, b, fr, ini, p, n);
    }
}

/// Projection `n` of `p` is guarded.
fn x_proj_g(m: &MirCrate, tb: &Tabs, b: &Body, fs: &Vec<Fact>, p: &Place, n: usize) -> (r: bool)
    requires tabs_ok(*m, *tb), n < p.projection@.len(),
    ensures r ==> proj_g(*m, *b, fs@, *p, n as nat),
{
    hide(at_place);
    match &p.projection[n] {
        ProjectionElem::Index(x) => {
            let ok = x_below(m, tb, b, fs, p, n, &Atom::L(*x));
            proof { if ok { lemma_idx_g(*m, *b, fs@, *p, n as nat, Atom::L(*x)); } }
            ok
        },
        ProjectionElem::ConstantIndex { offset, min_length, from_end } => {
            if *min_length == 0 || !(if *from_end { 1 <= *offset && *offset <= *min_length } else { *offset < *min_length }) { return false; }
            let ok = x_atleast(m, tb, b, fs, p, n, *min_length);
            proof {
                if ok {
                    let a = choose|a: u128| *min_length <= a + 1 && #[trigger] below(*m, *b, fs@, *p, n as nat, Atom::C(a));
                    lemma_idx_g(*m, *b, fs@, *p, n as nat, Atom::C(a));
                }
            }
            ok
        },
        ProjectionElem::Downcast(k) => x_var(m, tb, b, fs, p, n, *k),
        _ => true,
    }
}

fn x_place_g(m: &MirCrate, tb: &Tabs, b: &Body, fs: &Vec<Fact>, p: &Place) -> (r: bool)
    requires tabs_ok(*m, *tb),
    ensures r ==> place_g(*m, *b, fs@, *p),
{
    hide(proj_g);
    let mut n: usize = 0;
    while n < p.projection.len()
        invariant n <= p.projection@.len(), tabs_ok(*m, *tb), forall|k: nat| k < n ==> #[trigger] proj_g(*m, *b, fs@, *p, k),
        decreases p.projection.len() - n,
    {
        if !x_proj_g(m, tb, b, fs, p, n) { return false; }
        n += 1;
    }
    proof { lemma_place_g(*m, *b, fs@, *p); }
    true
}

// ------------------------------------------------------------------ operands and rvalues

/// Operand `x` is not UB where `fs` holds.
pub open spec fn op_g(m: MirCrate, b: Body, fs: Seq<Fact>, x: Operand) -> bool {
    forall|fr: Frame, ini: Set<nat>| #![trigger fr_ok(m, b, fr, ini), aop_t(m, b, ini, x)]
        fr_ok(m, b, fr, ini) && aop_t(m, b, ini, x) is Some && holds(m, b, fs, fr) ==> !op_ub(fr, x)
}

proof fn lemma_op_g(m: MirCrate, b: Body, fs: Seq<Fact>, x: Operand)
    requires match x { Operand::Copy(p) => place_g(m, b, fs, p), Operand::Move(p) => place_g(m, b, fs, p), _ => true },
    ensures op_g(m, b, fs, x),
{
    hide(fr_ok);
    hide(place_t);
    hide(place_ub);
    hide(holds);
    assert forall|fr: Frame, ini: Set<nat>| #![trigger fr_ok(m, b, fr, ini), aop_t(m, b, ini, x)]
        fr_ok(m, b, fr, ini) && aop_t(m, b, ini, x) is Some && holds(m, b, fs, fr) implies !op_ub(fr, x) by {
        if mop_t(m, b, ini, x) is Some { lemma_mop(m, b, fr, ini, x); }
        else { match x {
            Operand::Copy(p) => assert(at_place(m, b, fs, p, fr, ini, 0)),
            Operand::Move(p) => assert(at_place(m, b, fs, p, fr, ini, 0)),
            _ => {},
        } }
    }
}

/// A whole `&mut` local is no UB to read.
proof fn lemma_whole_ub(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, p: Place)
    requires mwhole(m, b, ini, p) is Some,
    ensures !place_ub(fr, p),
{
}

fn x_op_g(m: &MirCrate, tb: &Tabs, b: &Body, fs: &Vec<Fact>, x: &Operand) -> (r: bool)
    requires tabs_ok(*m, *tb),
    ensures r ==> op_g(*m, *b, fs@, *x),
{
    hide(place_g);
    hide(op_g);
    let r = match x { Operand::Copy(p) | Operand::Move(p) => x_place_g(m, tb, b, fs, p), _ => true };
    proof { if r { lemma_op_g(*m, *b, fs@, *x); } }
    r
}

fn x_ops_g(m: &MirCrate, tb: &Tabs, b: &Body, fs: &Vec<Fact>, xs: &Vec<Operand>) -> (r: bool)
    requires tabs_ok(*m, *tb),
    ensures r ==> forall|k: int| 0 <= k < xs@.len() ==> op_g(*m, *b, fs@, #[trigger] xs@[k]),
{
    hide(op_g);
    let mut k: usize = 0;
    while k < xs.len()
        invariant k <= xs@.len(), tabs_ok(*m, *tb), forall|j: int| 0 <= j < k ==> op_g(*m, *b, fs@, #[trigger] xs@[j]),
        decreases xs.len() - k,
    {
        if !x_op_g(m, tb, b, fs, &xs[k]) { return false; }
        k += 1;
    }
    true
}

/// `x`'s value, if an int, is `a`'s.
pub open spec fn atom_is(m: MirCrate, x: Operand, a: Atom) -> bool {
    forall|fr: Frame| #[trigger] eval_op(m, fr, x) matches Some((Val::Int(n), _, _)) ==> aval(fr, a) == Some(n)
}

/// A whole local, or a constant int.
fn x_atom(m: &MirCrate, tb: &Tabs, x: &Operand) -> (r: Option<Atom>)
    requires tabs_ok(*m, *tb),
    ensures r matches Some(a) ==> atom_is(*m, *x, a),
{
    match x {
        Operand::Copy(p) | Operand::Move(p) => if p.projection.len() == 0 { Some(Atom::L(p.local)) } else { None },
        Operand::Constant(c) => match e_const_val(m, tb, c) { Ok((CVal::Int(n), _)) => Some(Atom::C(n)), _ => None },
        _ => None,
    }
}

/// Operand `x`'s type is an unsigned int's (or `bool`).
fn x_uns(m: &MirCrate, tb: &Tabs, b: &Body, x: &Operand) -> (r: Option<CTy>)
    requires tabs_ok(*m, *tb),
    ensures r matches Some(it) ==> !signed(it) && (op_ty(*m, *b, *x) matches Some(t) && int_ty(*m, t) == Some(it)),
{
    let t = t_op_ty(m, tb, b, x)?;
    let it = t_int_ty(m, tb, t)?;
    match it { CTy::I8 | CTy::I16 | CTy::I32 | CTy::I64 | CTy::I128 | CTy::Isize => None, _ => Some(it) }
}

/// Two operands of one unsigned type.
fn x_uns2(m: &MirCrate, tb: &Tabs, b: &Body, x: &Operand, y: &Operand) -> (r: bool)
    requires tabs_ok(*m, *tb),
    ensures r ==> uns2(*m, *b, *x, *y),
{
    match (x_uns(m, tb, b, x), x_uns(m, tb, b, y)) { (Some(i), Some(j)) => ity_eq(&i, &j), _ => false }
}

pub open spec fn uns2(m: MirCrate, b: Body, x: Operand, y: Operand) -> bool {
    op_ty(m, b, x) matches Some(t) && (int_ty(m, t) matches Some(i) && !signed(i) && (op_ty(m, b, y) matches Some(u) && int_ty(m, u) == Some(i)))
}

/// Typed operands of one unsigned type read as themselves.
proof fn lemma_uns(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, x: Operand, y: Operand)
    requires fr_ok(m, b, fr, ini), op_t(m, b, ini, x) is Some, op_t(m, b, ini, y) is Some, !op_ub(fr, x), !op_ub(fr, y), uns2(m, b, x, y),
    ensures ({
        let it = int_ty(m, op_ty(m, b, x)->Some_0)->Some_0;
        &&& eval_op(m, fr, x) matches Some((Val::Int(a), _, _)) && ival(it, a) == a
        &&& eval_op(m, fr, y) matches Some((Val::Int(c), _, _)) && ival(it, c) == c
    }),
{
    hide(fr_ok);
    hide(op_t);
    hide(vt);
    hide(op_ub);
    hide(eval_op);
    hide(op_ty);
    lemma_op(m, b, fr, ini, x);
    lemma_op(m, b, fr, ini, y);
    lemma_int_val(m, op_t(m, b, ini, x)->Some_0, eval_op(m, fr, x)->Some_0.0);
    lemma_int_val(m, op_t(m, b, ini, y)->Some_0, eval_op(m, fr, y)->Some_0.0);
    let it = int_ty(m, op_ty(m, b, x)->Some_0)->Some_0;
    let a = eval_op(m, fr, x)->Some_0.0->Int_0;
    let c = eval_op(m, fr, y)->Some_0.0->Int_0;
    vstd::arithmetic::div_mod::lemma_small_mod(a as nat, pow2(bits(it)));
    vstd::arithmetic::div_mod::lemma_small_mod(c as nat, pow2(bits(it)));
}

/// The value `a` stands for is not 0 where `fs` holds.
pub open spec fn nz_g(m: MirCrate, b: Body, fs: Seq<Fact>, a: Atom) -> bool { forall|fr: Frame| #[trigger] holds(m, b, fs, fr) ==> nonzero(fr, a) }

fn x_nz(Ghost(m): Ghost<MirCrate>, Ghost(b): Ghost<Body>, fs: &Vec<Fact>, a: &Atom) -> (r: bool)
    ensures r ==> nz_g(m, b, fs@, *a),
{
    match a {
        Atom::C(c) => *c != 0,
        Atom::L(y) => {
            let mut k: usize = 0;
            while k < fs.len()
                invariant k <= fs@.len(), *a == Atom::L(*y),
                decreases fs.len() - k,
            {
                if let Fact::Nz { x } = &fs[k] {
                    if *x == *y {
                        proof { assert forall|fr: Frame| #[trigger] holds(m, b, fs@, fr) implies nonzero(fr, *a) by { assert(says(m, b, fs@[k as int], fr)); } }
                        return true;
                    }
                }
                k += 1;
            }
            false
        },
    }
}

/// A division of unsigned ints by a nonzero one is defined; so is any operator but `/`, `%` and the unchecked ones.
proof fn lemma_bin_g(m: MirCrate, b: Body, fs: Seq<Fact>, op: BinOp, x: Operand, y: Operand, a: Atom)
    requires op_g(m, b, fs, x), op_g(m, b, fs, y), match op {
        BinOp::Div | BinOp::Rem => uns2(m, b, x, y) && atom_is(m, y, a) && nz_g(m, b, fs, a),
        BinOp::AddUnchecked | BinOp::SubUnchecked | BinOp::MulUnchecked | BinOp::ShlUnchecked | BinOp::ShrUnchecked => false,
        _ => true,
    },
    ensures rv_g(m, b, fs, Rvalue::BinaryOp(op, x, y)),
{
    hide(fr_ok);
    hide(op_t);
    hide(op_ub);
    hide(eval_op);
    hide(op_ty);
    hide(holds);
    hide(ival);
    hide(aval);
    let rv = Rvalue::BinaryOp(op, x, y);
    assert forall|fr: Frame, ini: Set<nat>, t: Ty| #![trigger fr_ok(m, b, fr, ini), arv_t(m, b, ini, rv, t)]
        fr_ok(m, b, fr, ini) && arv_t(m, b, ini, rv, t) && rv_ok(m, b, rv) && holds(m, b, fs, fr) implies !rv_ub(m, b, fr, rv) by {
        assert(op_t(m, b, ini, x) is Some && op_t(m, b, ini, y) is Some);
        assert(aop_t(m, b, ini, x) is Some && aop_t(m, b, ini, y) is Some);
        if op is Div || op is Rem {
            lemma_uns(m, b, fr, ini, x, y);
            assert(nonzero(fr, a));
        }
    }
}

/// Every other rvalue is UB only in its operands and places.
proof fn lemma_rv_g(m: MirCrate, b: Body, fs: Seq<Fact>, rv: Rvalue)
    requires match rv {
        Rvalue::Use(x, _) => op_g(m, b, fs, x),
        Rvalue::UnaryOp(_, x) => op_g(m, b, fs, x),
        Rvalue::Cast(_, x, _) => op_g(m, b, fs, x),
        Rvalue::Repeat(x, _) => op_g(m, b, fs, x),
        Rvalue::Aggregate(_, xs) => forall|k: int| 0 <= k < xs@.len() ==> op_g(m, b, fs, #[trigger] xs@[k]),
        Rvalue::Ref(_, _, p) => place_g(m, b, fs, p),
        Rvalue::Discriminant(p) => place_g(m, b, fs, p),
        Rvalue::CopyForDeref(p) => place_g(m, b, fs, p),
        _ => false,
    },
    ensures rv_g(m, b, fs, rv),
{
    hide(fr_ok);
    hide(op_t);
    hide(place_t);
    hide(op_ub);
    hide(place_ub);
    hide(holds);
    hide(unit_like);
    assert forall|fr: Frame, ini: Set<nat>, t: Ty| #![trigger fr_ok(m, b, fr, ini), arv_t(m, b, ini, rv, t)]
        fr_ok(m, b, fr, ini) && arv_t(m, b, ini, rv, t) && rv_ok(m, b, rv) && holds(m, b, fs, fr) implies !rv_ub(m, b, fr, rv) by {
        match rv {
            Rvalue::Aggregate(_, xs) => {
                assert forall|k: int| 0 <= k < xs@.len() implies !op_ub(fr, #[trigger] xs@[k]) by {
                    assert(op_t(m, b, ini, xs@[k]) is Some);
                    assert(aop_t(m, b, ini, xs@[k]) is Some);
                    assert(op_g(m, b, fs, xs@[k]));
                }
            },
            Rvalue::Ref(_, _, p) => assert(at_place(m, b, fs, p, fr, ini, 0)),
            Rvalue::Discriminant(p) => assert(at_place(m, b, fs, p, fr, ini, 0)),
            Rvalue::CopyForDeref(p) => if place_t(m, b, ini, p) is Some { assert(at_place(m, b, fs, p, fr, ini, 0)); } else { lemma_whole_ub(m, b, fr, ini, p); },
            Rvalue::Use(x, _) => assert(aop_t(m, b, ini, x) is Some),
            Rvalue::UnaryOp(_, x) => assert(aop_t(m, b, ini, x) is Some),
            Rvalue::Cast(_, x, _) => assert(aop_t(m, b, ini, x) is Some),
            Rvalue::Repeat(x, _) => assert(aop_t(m, b, ini, x) is Some),
            _ => {},
        }
    }
}

fn x_bin_g(m: &MirCrate, tb: &Tabs, b: &Body, fs: &Vec<Fact>, op: &BinOp, x: &Operand, y: &Operand) -> (r: bool)
    requires tabs_ok(*m, *tb), op_g(*m, *b, fs@, *x), op_g(*m, *b, fs@, *y),
    ensures r ==> rv_g(*m, *b, fs@, Rvalue::BinaryOp(*op, *x, *y)),
{
    hide(rv_g);
    hide(op_g);
    hide(atom_is);
    hide(uns2);
    hide(nz_g);
    match op {
        BinOp::Div | BinOp::Rem => {
            if !x_uns2(m, tb, b, x, y) { return false; }
            match x_atom(m, tb, y) {
                Some(a) => {
                    if !x_nz(Ghost(*m), Ghost(*b), fs, &a) { return false; }
                    proof { lemma_bin_g(*m, *b, fs@, *op, *x, *y, a); }
                    true
                },
                None => false,
            }
        },
        BinOp::AddUnchecked | BinOp::SubUnchecked | BinOp::MulUnchecked | BinOp::ShlUnchecked | BinOp::ShrUnchecked => false,
        _ => { proof { lemma_bin_g(*m, *b, fs@, *op, *x, *y, Atom::C(0)); } true },
    }
}

fn x_rv_g(m: &MirCrate, tb: &Tabs, b: &Body, fs: &Vec<Fact>, rv: &Rvalue) -> (r: bool)
    requires tabs_ok(*m, *tb),
    ensures r ==> rv_g(*m, *b, fs@, *rv),
{
    hide(rv_g);
    hide(op_g);
    hide(place_g);
    let r = match rv {
        Rvalue::BinaryOp(op, x, y) => return x_op_g(m, tb, b, fs, x) && x_op_g(m, tb, b, fs, y) && x_bin_g(m, tb, b, fs, op, x, y),
        Rvalue::Use(x, _) => x_op_g(m, tb, b, fs, x),
        Rvalue::UnaryOp(_, x) | Rvalue::Cast(_, x, _) | Rvalue::Repeat(x, _) => x_op_g(m, tb, b, fs, x),
        Rvalue::Aggregate(_, xs) => x_ops_g(m, tb, b, fs, xs),
        Rvalue::Ref(_, _, p) | Rvalue::Discriminant(p) | Rvalue::CopyForDeref(p) => x_place_g(m, tb, b, fs, p),
        _ => false,
    };
    proof { if r { lemma_rv_g(*m, *b, fs@, *rv); } }
    r
}

// ------------------------------------------------------------------ what an assignment tells

/// After local `c` takes `rv`'s value, evaluated where it is typed and not UB, `f` holds.
pub open spec fn tells(m: MirCrate, b: Body, rv: Rvalue, c: usize, f: Fact) -> bool {
    forall|fr: Frame, ini: Set<nat>, t: Ty, f2: Frame| #![trigger rv_t(m, b, ini, rv, t), same_but(fr, f2, c as nat)]
        fr_ok(m, b, fr, ini) && rv_t(m, b, ini, rv, t) && !rv_ub(m, b, fr, rv) && same_but(fr, f2, c as nat) && slens(m, b, fr, f2) && c < f2.locals.len()
            && (eval_rv(m, b, fr, rv) matches Some((v, _, _)) && f2.locals[c as int] == v) ==> says(m, b, f, f2)
}

/// A read place's value is `part`'s along its path.
proof fn lemma_read(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, p: Place, path: Seq<St>)
    requires fr_ok(m, b, fr, ini), place_t(m, b, ini, p) is Some, !place_ub(fr, p), path_is(path, p, p.projection@.len()), !is_mut_ref(m, b.locals@[p.local as int].ty),
    ensures read_place(fr, p) matches Some((v, _)) && v == part(fr, p.local, path), p.local < fr.locals.len(),
{
    hide(fr_ok);
    hide(place_t);
    hide(proj_ub);
    let n = p.projection@.len();
    assert(no_ub_to(fr, p, n));
    assert(at_place(m, b, Seq::empty(), p, fr, ini, n));
    lemma_part(m, b, Seq::empty(), p, fr, ini, path);
}

proof fn lemma_tell_dis(m: MirCrate, b: Body, p: Place, c: usize, path: Vec<St>, t: Ty)
    requires path_is(path@, p, p.projection@.len()), p.local != c, !is_mut_ref(m, b.locals@[p.local as int].ty), place_ty(m, b, p) == Some(t),
    ensures tells(m, b, Rvalue::Discriminant(p), c, Fact::Dis { d: c, l: p.local, path, t }),
{
    hide(fr_ok);
    hide(place_t);
    hide(place_ub);
    hide(read_place);
    hide(walk);
    hide(unit_like);
    hide(place_ty);
    let rv = Rvalue::Discriminant(p);
    let f = Fact::Dis { d: c, l: p.local, path, t };
    assert forall|fr: Frame, ini: Set<nat>, u: Ty, f2: Frame| #![trigger rv_t(m, b, ini, rv, u), same_but(fr, f2, c as nat)]
        fr_ok(m, b, fr, ini) && rv_t(m, b, ini, rv, u) && !rv_ub(m, b, fr, rv) && same_but(fr, f2, c as nat) && slens(m, b, fr, f2) && c < f2.locals.len()
            && (eval_rv(m, b, fr, rv) matches Some((v, _, _)) && f2.locals[c as int] == v) implies says(m, b, f, f2) by {
        lemma_read(m, b, fr, ini, p, path@);
        lemma_place(m, b, fr, ini, p);
        let a = adt_row(m, t)->Some_0;
        let k = match part(fr, p.local, path@) { Val::Adt(k, _) => k as int, _ => 0 };
        assert(f2.locals[p.local as int] == fr.locals[p.local as int]);
        assert(discr_at(a, k, aval(f2, Atom::L(c))->Some_0));
    }
}

proof fn lemma_tell_len(m: MirCrate, b: Body, x: Operand, p: Place, c: usize, path: Vec<St>)
    requires x == Operand::Copy(p) || x == Operand::Move(p), path@.len() == p.projection@.len() + 1, path@.last() == St::D,
        path_is(path@.drop_last(), p, p.projection@.len()), p.local != c, !is_mut_ref(m, b.locals@[p.local as int].ty),
    ensures tells(m, b, Rvalue::UnaryOp(UnOp::PtrMetadata, x), c, Fact::Len { n: c, l: p.local, path }),
{
    hide(fr_ok);
    hide(place_t);
    hide(place_ub);
    hide(read_place);
    hide(vt);
    hide(elem_ty);
    let rv = Rvalue::UnaryOp(UnOp::PtrMetadata, x);
    let f = Fact::Len { n: c, l: p.local, path };
    let q = path@.drop_last();
    assert(path@ =~= q.push(St::D));
    assert forall|fr: Frame, ini: Set<nat>, u: Ty, f2: Frame| #![trigger rv_t(m, b, ini, rv, u), same_but(fr, f2, c as nat)]
        fr_ok(m, b, fr, ini) && rv_t(m, b, ini, rv, u) && !rv_ub(m, b, fr, rv) && same_but(fr, f2, c as nat) && slens(m, b, fr, f2) && c < f2.locals.len()
            && (eval_rv(m, b, fr, rv) matches Some((v, _, _)) && f2.locals[c as int] == v) implies says(m, b, f, f2) by {
        lemma_read(m, b, fr, ini, p, q);
        lemma_op(m, b, fr, ini, x);
        let v = eval_op(m, fr, x)->Some_0.0;
        let tx = op_t(m, b, ini, x)->Some_0;
        lemma_slice_seq(m, tx);
        lemma_seq_ref(m, tx, v);
        lemma_walk_push(fr.locals[p.local as int], q, St::D, q.len());
        assert(f2.locals[p.local as int] == fr.locals[p.local as int]);
        assert(part(fr, p.local, path@) == *v->Shr_0);
    }
}

/// The metadata of a `&mut` parameter to a slice is the slice's length.
#[verifier::spinoff_prover]
proof fn lemma_param_meta(m: MirCrate, b: Body, fr: Frame, ini: Set<nat>, x: Operand, p: Place)
    requires fr_ok(m, b, fr, ini), x == Operand::Copy(p) || x == Operand::Move(p), p.projection@.len() == 0, mut_par(m, b, p.local as nat), is_slice(m, pte(m, b.locals@[p.local as int].ty)),
        eval_rv(m, b, fr, Rvalue::UnaryOp(UnOp::PtrMetadata, x)) is Some,
    ensures eval_rv(m, b, fr, Rvalue::UnaryOp(UnOp::PtrMetadata, x))->Some_0.0 == Val::Int(alen(fr.slots[p.local - 1]) as u128), alen(fr.slots[p.local - 1]) <= USZ,
{
    hide(vt);
    hide(rigid);
    let l = p.local as int;
    assert(fr.locals[l] == Val::Mut(slot_loc(l as nat)) && vt(m, pte(m, b.locals@[l].ty), fr.slots[l - 1]));
    lemma_seq_val(m, pte(m, b.locals@[l].ty), fr.slots[l - 1]);
    lemma_whole(fr, p);
    assert(read_at(fr.slots[l - 1], Seq::<PE>::empty()) == fr.slots[l - 1]);
}

proof fn lemma_whole(fr: Frame, p: Place)
    requires p.projection@.len() == 0, p.local < fr.locals.len(),
    ensures read_place(fr, p) matches Some((v, _)) && v == fr.locals[p.local as int],
{
    assert(read_at(fr.locals[p.local as int], Seq::<PE>::empty()) == fr.locals[p.local as int]);
}

#[verifier::spinoff_prover]
proof fn lemma_tell_param(m: MirCrate, b: Body, x: Operand, p: Place, c: usize)
    requires x == Operand::Copy(p) || x == Operand::Move(p), p.projection@.len() == 0, mut_par(m, b, p.local as nat), is_slice(m, pte(m, b.locals@[p.local as int].ty)),
    ensures tells(m, b, Rvalue::UnaryOp(UnOp::PtrMetadata, x), c, Fact::Param { n: c, l: p.local }),
{
    hide(fr_ok);
    hide(rv_t);
    hide(rv_ub);
    hide(eval_rv);
    hide(same_but);
    hide(is_slice);
    let rv = Rvalue::UnaryOp(UnOp::PtrMetadata, x);
    assert forall|fr: Frame, ini: Set<nat>, u: Ty, f2: Frame| #![trigger rv_t(m, b, ini, rv, u), same_but(fr, f2, c as nat)]
        fr_ok(m, b, fr, ini) && rv_t(m, b, ini, rv, u) && !rv_ub(m, b, fr, rv) && same_but(fr, f2, c as nat) && slens(m, b, fr, f2) && c < f2.locals.len()
            && (eval_rv(m, b, fr, rv) matches Some((v, _, _)) && f2.locals[c as int] == v) implies says(m, b, Fact::Param { n: c, l: p.local }, f2) by {
        lemma_param_meta(m, b, fr, ini, x, p);
        let l = p.local as nat;
        assert(mut_par(m, b, l));
        assert(alen(f2.slots[l - 1]) == alen(fr.slots[l - 1]));
        assert(aval(f2, Atom::L(c)) == Some(alen(fr.slots[l - 1]) as u128));
    }
}

proof fn lemma_slice_seq(m: MirCrate, t: Ty)
    requires slice_ref(m, t) is Some,
    ensures seq_ref(m, t) is Some,
{
}

proof fn lemma_tell_lt(m: MirCrate, b: Body, x: Operand, y: Operand, i: Atom, n: Atom, c: usize)
    requires uns2(m, b, x, y), atom_is(m, x, i), atom_is(m, y, n), !atom_on(i, c), !atom_on(n, c),
    ensures tells(m, b, Rvalue::BinaryOp(BinOp::Lt, x, y), c, Fact::CLt { c, i, n }),
{
    hide(fr_ok);
    hide(op_t);
    hide(op_ub);
    hide(eval_op);
    hide(op_ty);
    hide(ival);
    let rv = Rvalue::BinaryOp(BinOp::Lt, x, y);
    assert forall|fr: Frame, ini: Set<nat>, u: Ty, f2: Frame| #![trigger rv_t(m, b, ini, rv, u), same_but(fr, f2, c as nat)]
        fr_ok(m, b, fr, ini) && rv_t(m, b, ini, rv, u) && !rv_ub(m, b, fr, rv) && same_but(fr, f2, c as nat) && slens(m, b, fr, f2) && c < f2.locals.len()
            && (eval_rv(m, b, fr, rv) matches Some((v, _, _)) && f2.locals[c as int] == v) implies says(m, b, Fact::CLt { c, i, n }, f2) by {
        reveal(ctcore::sem::binop);
        lemma_uns(m, b, fr, ini, x, y);
        assert(aval(fr, i) == aval(f2, i) && aval(fr, n) == aval(f2, n));
    }
}

proof fn lemma_tell_eq(m: MirCrate, b: Body, x: Operand, y: Operand, i: usize, c: usize)
    requires uns2(m, b, x, y), atom_is(m, x, Atom::L(i)), atom_is(m, y, Atom::C(0)), i != c,
    ensures tells(m, b, Rvalue::BinaryOp(BinOp::Eq, x, y), c, Fact::CZ { c, x: i }),
{
    hide(fr_ok);
    hide(op_t);
    hide(op_ub);
    hide(eval_op);
    hide(op_ty);
    hide(ival);
    let rv = Rvalue::BinaryOp(BinOp::Eq, x, y);
    assert forall|fr: Frame, ini: Set<nat>, u: Ty, f2: Frame| #![trigger rv_t(m, b, ini, rv, u), same_but(fr, f2, c as nat)]
        fr_ok(m, b, fr, ini) && rv_t(m, b, ini, rv, u) && !rv_ub(m, b, fr, rv) && same_but(fr, f2, c as nat) && slens(m, b, fr, f2) && c < f2.locals.len()
            && (eval_rv(m, b, fr, rv) matches Some((v, _, _)) && f2.locals[c as int] == v) implies says(m, b, Fact::CZ { c, x: i }, f2) by {
        reveal(ctcore::sem::binop);
        lemma_uns(m, b, fr, ini, x, y);
        assert(aval(fr, Atom::C(0)) == Some(0u128));
        assert(aval(fr, Atom::L(i)) == aval(f2, Atom::L(i)));
    }
}

/// The fact an assignment of `rv` to local `c` tells, if it is a guard's.
fn x_tell(m: &MirCrate, tb: &Tabs, b: &Body, rv: &Rvalue, c: usize) -> (r: Option<Fact>)
    requires tabs_ok(*m, *tb),
    ensures r matches Some(f) ==> tells(*m, *b, *rv, c, f),
{
    hide(tells);
    hide(atom_is);
    hide(uns2);
    match rv {
        Rvalue::Discriminant(p) => {
            if p.local == c || p.local >= b.locals.len() || t_is_mut_ref(m, tb, b.locals[p.local].ty) { return None; }
            let path = x_path(p)?;
            let t = t_place_ty(m, tb, b, p)?;
            proof { lemma_tell_dis(*m, *b, *p, c, path, t); }
            Some(Fact::Dis { d: c, l: p.local, path, t })
        },
        Rvalue::UnaryOp(UnOp::PtrMetadata, x) => match x {
            Operand::Copy(p) | Operand::Move(p) => {
                if p.local == c || p.local >= b.locals.len() { return None; }
                if t_is_mut_ref(m, tb, b.locals[p.local].ty) {
                    if p.projection.len() > 0 || !x_mut_par(m, tb, b, p.local) || !x_mslice(m, tb, Some(b.locals[p.local].ty)) { return None; }
                    proof { lemma_tell_param(*m, *b, *x, *p, c); }
                    return Some(Fact::Param { n: c, l: p.local });
                }
                let mut path = x_path(p)?;
                let ghost q = path@;
                path.push(St::D);
                proof {
                    assert(path@.drop_last() =~= q);
                    lemma_tell_len(*m, *b, *x, *p, c, path);
                }
                Some(Fact::Len { n: c, l: p.local, path })
            },
            _ => None,
        },
        Rvalue::BinaryOp(op, x, y) => {
            if !x_uns2(m, tb, b, x, y) { return None; }
            let i = x_atom(m, tb, x)?;
            let n = x_atom(m, tb, y)?;
            if x_atom_on(&i, c) || x_atom_on(&n, c) { return None; }
            match op {
                BinOp::Lt => { proof { lemma_tell_lt(*m, *b, *x, *y, i, n, c); } Some(Fact::CLt { c, i, n }) },
                BinOp::Eq => match (i, n) {
                    (Atom::L(j), Atom::C(0)) => { proof { lemma_tell_eq(*m, *b, *x, *y, j, c); } Some(Fact::CZ { c, x: j }) },
                    _ => None,
                },
                _ => None,
            }
        },
        _ => None,
    }
}

// ------------------------------------------------------------------ statements

/// What an assignment to `p` of a typed value needs, and what it leaves of `f0`: the rvalue's and the place's guards.
pub open spec fn assign_g(m: MirCrate, b: Body, f0: Seq<Fact>, f1: Seq<Fact>, p: Place, rv: Rvalue) -> bool {
    &&& rv_g(m, b, f0, rv) && place_g(m, b, f0, p)
    &&& if p.projection@.len() == 0 && !is_mut_ref(m, b.locals@[p.local as int].ty) { leaves(m, b, f0, f1, rv, p.local) }
        else { survive(b, f0, f1, if starts_deref(p) { None } else { Some(p.local) }, starts_deref(p)) }
}

proof fn lemma_dest_g(m: MirCrate, b: Body, fs: Seq<Fact>, fr: Frame, ini: Set<nat>, p: Place)
    requires fr_ok(m, b, fr, ini), dest_t(m, b, ini, p) is Some, holds(m, b, fs, fr), place_g(m, b, fs, p),
    ensures !place_ub(fr, p),
{
    hide(fr_ok);
    hide(holds);
    if p.projection@.len() > 0 { assert(at_place(m, b, fs, p, fr, ini, 0)); }
}

/// What a write (`wrote`) leaves unchanged.
proof fn lemma_wrote_rest(b: Body, f1: Frame, f2: Frame, p: Place, v: Val)
    requires wrote(b, f1, f2, p, v),
    ensures rest_same(b, if starts_deref(p) { None } else { Some(p.local) }, starts_deref(p), f1, f2),
{
}

proof fn lemma_assign_at(m: MirCrate, b: Body, f0: Seq<Fact>, f1: Seq<Fact>, s: Statement, p: Place, rv: Rvalue, fr: Frame, ini: Set<nat>)
    requires s.kind == StatementKind::Assign(p, rv), assign_g(m, b, f0, f1, p, rv), fr_ok(m, b, fr, ini), stmt_t(m, b, ini, s), stmt_ok(m, b, s), holds(m, b, f0, fr),
    ensures !stmt_ub(m, b, fr, s), exec_stmt(m, b, fr, s) matches Some((f2, _, _)) && holds(m, b, f1, f2),
{
    hide(fr_ok);
    hide(rv_t);
    hide(mrv_t);
    hide(rv_ok);
    hide(rv_ub);
    hide(place_ub);
    hide(place_g);
    hide(rv_g);
    hide(dest_t);
    hide(holds);
    hide(eval_rv);
    hide(survive);
    hide(leaves);
    hide(rest_same);
    let t = if mut_dest(m, b, p) { b.locals@[p.local as int].ty } else { dest_t(m, b, ini, p)->Some_0 };
    assert(arv_t(m, b, ini, rv, t));
    assert(!rv_ub(m, b, fr, rv)) by { reveal(rv_g); }
    if mut_dest(m, b, p) { assert(!place_ub(fr, p)) by { reveal(place_ub); } } else { lemma_dest_g(m, b, f0, fr, ini, p); }
    lemma_stmt(m, b, fr, ini, s);
    let f2 = exec_stmt(m, b, fr, s)->Some_0.0;
    lemma_wrote_rest(b, fr, f2, p, eval_rv(m, b, fr, rv)->Some_0.0);
    assert(fr.locals.len() == b.locals@.len()) by { reveal(fr_ok); }
    if p.projection@.len() == 0 && !is_mut_ref(m, b.locals@[p.local as int].ty) {
        reveal(leaves);
        assert(rv_t(m, b, ini, rv, t));
        assert(same_but(fr, f2, p.local as nat));
    } else { reveal(survive); }
}

/// An assignment to a destination: its guards, then what `f1` keeps and gains.
proof fn lemma_assign_g(m: MirCrate, b: Body, f0: Seq<Fact>, f1: Seq<Fact>, s: Statement, p: Place, rv: Rvalue)
    requires s.kind == StatementKind::Assign(p, rv), assign_g(m, b, f0, f1, p, rv),
    ensures stmt_g(m, b, f0, f1, s),
{
    hide(fr_ok);
    hide(stmt_t);
    hide(stmt_ok);
    hide(stmt_ub);
    hide(holds);
    hide(assign_g);
    hide(exec_stmt);
    assert forall|fr: Frame, ini: Set<nat>| #![trigger fr_ok(m, b, fr, ini), stmt_t(m, b, ini, s)]
        fr_ok(m, b, fr, ini) && stmt_t(m, b, ini, s) && stmt_ok(m, b, s) && holds(m, b, f0, fr)
            implies !stmt_ub(m, b, fr, s) && (exec_stmt(m, b, fr, s) matches Some((f2, _, _)) && holds(m, b, f1, f2)) by {
        lemma_assign_at(m, b, f0, f1, s, p, rv, fr, ini);
    }
}

/// Where `f0` held and `rv` was typed, `f1` holds once local `c` has taken its value.
pub open spec fn leaves(m: MirCrate, b: Body, f0: Seq<Fact>, f1: Seq<Fact>, rv: Rvalue, c: usize) -> bool {
    forall|fr: Frame, ini: Set<nat>, t: Ty, f2: Frame| #![trigger rv_t(m, b, ini, rv, t), same_but(fr, f2, c as nat)]
        holds(m, b, f0, fr) && fr_ok(m, b, fr, ini) && rv_t(m, b, ini, rv, t) && !rv_ub(m, b, fr, rv) && same_but(fr, f2, c as nat) && slens(m, b, fr, f2) && c < f2.locals.len()
            && (eval_rv(m, b, fr, rv) matches Some((v, _, _)) && f2.locals[c as int] == v) ==> holds(m, b, f1, f2)
}

pub open spec fn plus(fs: Seq<Fact>, f: Option<Fact>) -> Seq<Fact> { match f { Some(g) => fs.push(g), None => fs } }

proof fn lemma_leaves(m: MirCrate, b: Body, f0: Seq<Fact>, f1: Seq<Fact>, rv: Rvalue, c: usize, f: Option<Fact>)
    requires survive(b, f0, f1, Some(c), false), f matches Some(g) ==> tells(m, b, rv, c, g),
    ensures leaves(m, b, f0, plus(f1, f), rv, c),
{
    hide(fr_ok);
    hide(rv_t);
    hide(rv_ub);
    hide(eval_rv);
    hide(same_but);
    hide(says);
    hide(holds);
    let fz = plus(f1, f);
    assert forall|fr: Frame, ini: Set<nat>, t: Ty, f2: Frame| #![trigger rv_t(m, b, ini, rv, t), same_but(fr, f2, c as nat)]
        holds(m, b, f0, fr) && fr_ok(m, b, fr, ini) && rv_t(m, b, ini, rv, t) && !rv_ub(m, b, fr, rv) && same_but(fr, f2, c as nat) && slens(m, b, fr, f2) && c < f2.locals.len()
            && (eval_rv(m, b, fr, rv) matches Some((v, _, _)) && f2.locals[c as int] == v) implies holds(m, b, fz, f2) by {
        assert(fr.locals.len() == b.locals@.len()) by { reveal(fr_ok); }
        assert(rest_same(b, Some(c), false, fr, f2)) by { reveal(same_but); }
        assert(holds(m, b, f1, f2));
        if let Some(g) = f { lemma_push(m, b, f1, g, f2); }
    }
}

proof fn lemma_other_g(m: MirCrate, b: Body, f0: Seq<Fact>, s: Statement)
    requires !(s.kind is Assign), !(s.kind is SetDiscriminant), !(s.kind is Intrinsic),
    ensures stmt_g(m, b, f0, f0, s),
{
    hide(fr_ok);
    hide(holds);
    reveal(exec_stmt);
}

/// Statement `s` after `fs`: guarded, and the facts it leaves.
fn x_stmt(m: &MirCrate, tb: &Tabs, b: &Body, lb: &Vec<bool>, fs: Vec<Fact>, s: &Statement) -> (r: Option<Vec<Fact>>)
    requires tabs_ok(*m, *tb), lent_is(*b, lb@),
    ensures r matches Some(f1) ==> stmt_g(*m, *b, fs@, f1@, *s),
{
    hide(rv_g);
    hide(place_g);
    hide(stmt_g);
    hide(survive);
    hide(leaves);
    hide(tells);
    hide(lent_is);
    match &s.kind {
        StatementKind::Assign(p, rv) => {
            if p.local >= b.locals.len() || !x_rv_g(m, tb, b, &fs, rv) || !x_place_g(m, tb, b, &fs, p) { return None; }
            let mu = p.projection.len() > 0 && matches!(p.projection[0], ProjectionElem::Deref);
            let mut f1 = kill(Ghost(*b), lb, &fs, if mu { None } else { Some(p.local) }, mu);
            if p.projection.len() > 0 || t_is_mut_ref(m, tb, b.locals[p.local].ty) {
                proof { lemma_assign_g(*m, *b, fs@, f1@, *s, *p, *rv); }
                return Some(f1);
            }
            let f = x_tell(m, tb, b, rv, p.local);
            proof {
                lemma_leaves(*m, *b, fs@, f1@, *rv, p.local, f);
                lemma_assign_g(*m, *b, fs@, plus(f1@, f), *s, *p, *rv);
            }
            if let Some(g) = f { f1.push(g); }
            Some(f1)
        },
        StatementKind::SetDiscriminant { .. } | StatementKind::Intrinsic(_) => None,
        _ => { proof { lemma_other_g(*m, *b, fs@, *s); } Some(fs) },
    }
}

proof fn lemma_stmts_0(m: MirCrate, b: Body, f0: Seq<Fact>, f1: Seq<Fact>, ss: Seq<Statement>)
    requires gives(f0, f1),
    ensures stmts_g(m, b, f0, f1, ss, 0),
{
    hide(fr_ok);
    hide(stmts_typed);
    hide(holds);
}

/// The block's statements from `f0`: guarded, and the facts they leave.
fn x_stmts(m: &MirCrate, tb: &Tabs, b: &Body, lb: &Vec<bool>, f0: &Vec<Fact>, ss: &Vec<Statement>) -> (r: Option<Vec<Fact>>)
    requires tabs_ok(*m, *tb), lent_is(*b, lb@),
    ensures r matches Some(f1) ==> stmts_g(*m, *b, f0@, f1@, ss@, ss@.len()),
{
    hide(stmts_g);
    hide(stmt_g);
    hide(gives);
    hide(lent_is);
    let mut fs = fs_copy(f0);
    proof { lemma_stmts_0(*m, *b, f0@, fs@, ss@); }
    let mut n: usize = 0;
    while n < ss.len()
        invariant n <= ss@.len(), tabs_ok(*m, *tb), lent_is(*b, lb@), stmts_g(*m, *b, f0@, fs@, ss@, n as nat),
        decreases ss.len() - n,
    {
        let ghost g0 = fs@;
        match x_stmt(m, tb, b, lb, fs, &ss[n]) {
            Some(f1) => { proof { lemma_stmts_g(*m, *b, f0@, g0, f1@, ss@, n as nat); } fs = f1; },
            None => return None,
        }
        n += 1;
    }
    Some(fs)
}

// ------------------------------------------------------------------ terminators

/// Where `fs` holds and local `d` (if known) is `v`, so does `out`.
pub open spec fn arm(m: MirCrate, b: Body, fs: Seq<Fact>, d: Option<usize>, v: u128, out: Seq<Fact>) -> bool {
    forall|fr: Frame| #[trigger] holds(m, b, fs, fr) && (d matches Some(x) ==> aval(fr, Atom::L(x)) == Some(v)) ==> holds(m, b, out, fr)
}

/// The one variant with discriminant `v`.
fn x_only(a: &Adt, v: u128) -> (r: Option<usize>)
    ensures r matches Some(k) ==> forall|j: int| #[trigger] discr_at(*a, j, v) ==> j == k,
{
    let mut r: Option<usize> = None;
    let mut k: usize = 0;
    while k < a.variants.len()
        invariant k <= a.variants@.len(), forall|j: int| j < k && #[trigger] discr_at(*a, j, v) ==> r == Some(j as usize),
        decreases a.variants.len() - k,
    {
        if let Some(x) = a.variants[k].discr {
            if x == v {
                if r.is_some() { return None; }
                r = Some(k);
            }
        }
        k += 1;
    }
    r
}

/// What fact `f` adds once local `d` is `v`.
fn x_learn(m: &MirCrate, tb: &Tabs, Ghost(b): Ghost<Body>, f: &Fact, d: usize, v: u128) -> (r: Option<Fact>)
    requires tabs_ok(*m, *tb),
    ensures r matches Some(g) ==> forall|fr: Frame| #[trigger] says(*m, b, *f, fr) && aval(fr, Atom::L(d)) == Some(v) ==> says(*m, b, g, fr),
{
    match f {
        Fact::Dis { d: d2, l, path, t } => {
            if *d2 != d { return None; }
            let a = t_adt_row(m, tb, *t)?;
            let k = x_only(a, v)?;
            Some(Fact::Var { l: *l, path: p_copy(path), k })
        },
        Fact::CLt { c, i, n } => if *c == d && v == 1 { Some(Fact::Lt { i: *i, n: *n }) } else { None },
        Fact::CZ { c, x } => if *c == d && v == 0 { Some(Fact::Nz { x: *x }) } else { None },
        _ => None,
    }
}

proof fn lemma_arm(m: MirCrate, b: Body, fs: Seq<Fact>, d: usize, v: u128, out: Seq<Fact>, k: int, g: Fact)
    requires arm(m, b, fs, Some(d), v, out), 0 <= k < fs.len(), forall|fr: Frame| #[trigger] says(m, b, fs[k], fr) && aval(fr, Atom::L(d)) == Some(v) ==> says(m, b, g, fr),
    ensures arm(m, b, fs, Some(d), v, out.push(g)),
{
    assert forall|fr: Frame| #[trigger] holds(m, b, fs, fr) && aval(fr, Atom::L(d)) == Some(v) implies holds(m, b, out.push(g), fr) by {
        assert(says(m, b, fs[k], fr));
        lemma_push(m, b, out, g, fr);
    }
}

fn x_arm(m: &MirCrate, tb: &Tabs, Ghost(b): Ghost<Body>, fs: &Vec<Fact>, d: Option<usize>, v: u128) -> (r: Vec<Fact>)
    requires tabs_ok(*m, *tb),
    ensures arm(*m, b, fs@, d, v, r@),
{
    let mut r = fs_copy(fs);
    if let Some(x) = d {
        let mut k: usize = 0;
        while k < fs.len()
            invariant k <= fs@.len(), tabs_ok(*m, *tb), arm(*m, b, fs@, Some(x), v, r@),
            decreases fs.len() - k,
        {
            if let Some(g) = x_learn(m, tb, Ghost(b), &fs[k], x, v) {
                proof { lemma_arm(*m, b, fs@, x, v, r@, k as int, g); }
                r.push(g);
            }
            k += 1;
        }
    }
    r
}

/// Some branch takes value `v`.
pub open spec fn taken(bs: Seq<(u128, BasicBlockIdx)>, v: u128) -> bool { exists|j: int| 0 <= j < bs.len() && (#[trigger] bs[j]).0 == v }

fn x_taken(bs: &Vec<(u128, BasicBlockIdx)>, v: u128) -> (r: bool)
    ensures r ==> taken(bs@, v),
{
    let mut k: usize = 0;
    while k < bs.len()
        invariant k <= bs@.len(),
        decreases bs.len() - k,
    {
        if bs[k].0 == v { assert(bs@[k as int].0 == v); return true; }
        k += 1;
    }
    false
}

/// Where `fs` holds, local `d` is one of the branches' values.
pub open spec fn covered(m: MirCrate, b: Body, fs: Seq<Fact>, d: usize, bs: Seq<(u128, BasicBlockIdx)>) -> bool {
    forall|fr: Frame| #[trigger] holds(m, b, fs, fr) ==> (aval(fr, Atom::L(d)) matches Some(v) && taken(bs, v))
}

/// Each variant's discriminant is a branch's.
fn x_all_taken(a: &Adt, bs: &Vec<(u128, BasicBlockIdx)>) -> (r: bool)
    ensures r ==> forall|k: int, x: u128| #[trigger] discr_at(*a, k, x) ==> taken(bs@, x),
{
    let mut k: usize = 0;
    while k < a.variants.len()
        invariant k <= a.variants@.len(), forall|j: int, x: u128| j < k && #[trigger] discr_at(*a, j, x) ==> taken(bs@, x),
        decreases a.variants.len() - k,
    {
        if let Some(x) = a.variants[k].discr { if !x_taken(bs, x) { return false; } }
        k += 1;
    }
    true
}

fn x_covered(m: &MirCrate, tb: &Tabs, Ghost(b): Ghost<Body>, fs: &Vec<Fact>, d: usize, bs: &Vec<(u128, BasicBlockIdx)>) -> (r: bool)
    requires tabs_ok(*m, *tb),
    ensures r ==> covered(*m, b, fs@, d, bs@),
{
    let mut k: usize = 0;
    while k < fs.len()
        invariant k <= fs@.len(), tabs_ok(*m, *tb),
        decreases fs.len() - k,
    {
        if let Fact::Dis { d: d2, l: _, path: _, t } = &fs[k] {
            if *d2 == d {
                if let Some(a) = t_adt_row(m, tb, *t) {
                    if x_all_taken(a, bs) {
                        proof {
                            assert forall|fr: Frame| #[trigger] holds(*m, b, fs@, fr) implies (aval(fr, Atom::L(d)) matches Some(v) && taken(bs@, v)) by {
                                assert(says(*m, b, fs@[k as int], fr));
                            }
                        }
                        return true;
                    }
                }
            }
        }
        k += 1;
    }
    false
}

/// `x` is local `d`, if `d` is known.
pub open spec fn var_is(m: MirCrate, x: Operand, d: Option<usize>) -> bool { d matches Some(y) ==> atom_is(m, x, Atom::L(y)) }

fn x_var_of(m: &MirCrate, tb: &Tabs, x: &Operand) -> (r: Option<usize>)
    requires tabs_ok(*m, *tb),
    ensures var_is(*m, *x, r),
{
    match x_atom(m, tb, x) { Some(Atom::L(d)) => Some(d), _ => None }
}

/// The edges of a switch: each branch's, then the default one unless the branches cover every value.
pub open spec fn arms(m: MirCrate, b: Body, fs: Seq<Fact>, d: Option<usize>, tg: SwitchTargets, es: Seq<Edge>) -> bool {
    &&& es.len() >= tg.branches@.len()
    &&& forall|j: int| 0 <= j < tg.branches@.len() ==> (#[trigger] es[j]).0 == tg.branches@[j].1 && arm(m, b, fs, d, tg.branches@[j].0, es[j].1@)
    &&& if es.len() == tg.branches@.len() { d matches Some(y) && covered(m, b, fs, y, tg.branches@) }
        else { es[tg.branches@.len() as int].0 == tg.otherwise && gives(fs, es[tg.branches@.len() as int].1@) }
}

fn x_arms(m: &MirCrate, tb: &Tabs, Ghost(b): Ghost<Body>, fs: &Vec<Fact>, d: Option<usize>, tg: &SwitchTargets) -> (es: Vec<Edge>)
    requires tabs_ok(*m, *tb),
    ensures arms(*m, b, fs@, d, *tg, es@),
{
    hide(arm);
    hide(covered);
    hide(gives);
    let mut es: Vec<Edge> = Vec::new();
    while es.len() < tg.branches.len()
        invariant es@.len() <= tg.branches@.len(), tabs_ok(*m, *tb),
            forall|j: int| 0 <= j < es@.len() ==> (#[trigger] es@[j]).0 == tg.branches@[j].1 && arm(*m, b, fs@, d, tg.branches@[j].0, es@[j].1@),
        decreases tg.branches.len() - es.len(),
    {
        let (v, x) = tg.branches[es.len()];
        es.push((x, x_arm(m, tb, Ghost(b), fs, d, v)));
    }
    if let Some(y) = d { if x_covered(m, tb, Ghost(b), fs, y, &tg.branches) { return es; } }
    es.push((tg.otherwise, fs_copy(fs)));
    es
}

proof fn lemma_find_none<T>(s: Seq<T>, p: spec_fn(T) -> bool, k: nat, j: int)
    requires find_from(s, p, k) is None, k <= j < s.len(),
    ensures !p(s[j]),
    decreases s.len() - k,
{
    if k < j { lemma_find_none(s, p, k + 1, j); }
}

proof fn lemma_switch(m: MirCrate, pol: CallPolicy, b: Body, fs: Seq<Fact>, x: Operand, tg: SwitchTargets, d: Option<usize>, es: Seq<Edge>)
    requires op_g(m, b, fs, x), var_is(m, x, d), arms(m, b, fs, d, tg, es),
    ensures term_g(m, pol, b, fs, TerminatorKind::SwitchInt { discr: x, targets: tg }, es),
{
    hide(fr_ok);
    hide(op_t);
    hide(op_ub);
    hide(eval_op);
    hide(holds);
    hide(aval);
    let t = TerminatorKind::SwitchInt { discr: x, targets: tg };
    let bs = tg.branches@;
    assert forall|fr: Frame, ini: Set<nat>| #![trigger fr_ok(m, b, fr, ini), term_t(m, pol, b, ini, t)]
        fr_ok(m, b, fr, ini) && term_t(m, pol, b, ini, t) && term_ok(m, pol, b, t) && holds(m, b, fs, fr) implies term_at(m, pol, b, t, es, fr) by {
        assert(op_t(m, b, ini, x) is Some);
        assert(aop_t(m, b, ini, x) is Some);
        assert forall|fuel: nat| (#[trigger] step_term(m, pol, b, t, fr, fuel) matches Step::Jump(z, f2, _, _) && moved(m, b, t, fr, f2))
            implies goes(m, b, es, step_term(m, pol, b, t, fr, fuel)->Jump_0, step_term(m, pol, b, t, fr, fuel)->Jump_1) by {
            let v = eval_op(m, fr, x)->Some_0.0->Int_0;
            let p = |br: (u128, BasicBlockIdx)| br.0 == v;
            crate::sem_subset::lemma_find(bs, p, 0);
            match find(bs, p) {
                Some(j) => {
                    assert(bs[j as int].0 == v);
                    assert(edge_to(m, b, es[j as int], bs[j as int].1 as nat, fr));
                },
                None => {
                    if es.len() == bs.len() {
                        assert(taken(bs, v));
                        let j = choose|j: int| 0 <= j < bs.len() && (#[trigger] bs[j]).0 == v;
                        lemma_find_none(bs, p, 0, j);
                    } else {
                        assert(edge_to(m, b, es[bs.len() as int], tg.otherwise as nat, fr));
                    }
                },
            }
        }
    }
}

proof fn lemma_assert(m: MirCrate, pol: CallPolicy, b: Body, fs: Seq<Fact>, t: TerminatorKind, d: Option<usize>, es: Seq<Edge>)
    requires t matches TerminatorKind::Assert { cond, expected, msg: _, target, unwind: _ } && op_g(m, b, fs, cond) && var_is(m, cond, d)
        && es.len() == 1 && es[0].0 == target && arm(m, b, fs, d, if expected { 1 } else { 0 }, es[0].1@),
    ensures term_g(m, pol, b, fs, t, es),
{
    hide(fr_ok);
    hide(op_t);
    hide(op_ub);
    hide(eval_op);
    hide(holds);
    hide(aval);
    let x = t->Assert_cond;
    assert forall|fr: Frame, ini: Set<nat>| #![trigger fr_ok(m, b, fr, ini), term_t(m, pol, b, ini, t)]
        fr_ok(m, b, fr, ini) && term_t(m, pol, b, ini, t) && term_ok(m, pol, b, t) && holds(m, b, fs, fr) implies term_at(m, pol, b, t, es, fr) by {
        assert(op_t(m, b, ini, x) is Some);
        assert(aop_t(m, b, ini, x) is Some);
        assert forall|fuel: nat| (#[trigger] step_term(m, pol, b, t, fr, fuel) matches Step::Jump(z, f2, _, _) && moved(m, b, t, fr, f2))
            implies goes(m, b, es, step_term(m, pol, b, t, fr, fuel)->Jump_0, step_term(m, pol, b, t, fr, fuel)->Jump_1) by {
            assert(edge_to(m, b, es[0], es[0].0 as nat, fr));
        }
    }
}

/// `Goto` and a `Drop` without glue change nothing; `Return` and `Abort` make no jump.
proof fn lemma_plain(m: MirCrate, pol: CallPolicy, b: Body, fs: Seq<Fact>, t: TerminatorKind, es: Seq<Edge>)
    requires match t {
        TerminatorKind::Return | TerminatorKind::Abort => true,
        TerminatorKind::Goto { target } => es.len() == 1 && es[0].0 == target && gives(fs, es[0].1@),
        TerminatorKind::Drop { place, target, .. } => es.len() == 1 && es[0].0 == target && gives(fs, es[0].1@) && place_g(m, b, fs, place) && !runs_glue(m, b, place),
        _ => false,
    },
    ensures term_g(m, pol, b, fs, t, es),
{
    hide(fr_ok);
    hide(holds);
    hide(unit_like);
    hide(vec_flat);
    hide(body_call);
    hide(place_t);
    hide(place_ub);
    hide(direct);
    assert forall|fr: Frame, ini: Set<nat>| #![trigger fr_ok(m, b, fr, ini), term_t(m, pol, b, ini, t)]
        fr_ok(m, b, fr, ini) && term_t(m, pol, b, ini, t) && term_ok(m, pol, b, t) && holds(m, b, fs, fr) implies term_at(m, pol, b, t, es, fr) by {
        if let TerminatorKind::Drop { place, .. } = t {
            if place.projection@.len() > 0 { assert(at_place(m, b, fs, place, fr, ini, 0)); } else { assert(!place_ub(fr, place)) by { reveal(place_ub); } }
        }
        assert forall|fuel: nat| (#[trigger] step_term(m, pol, b, t, fr, fuel) matches Step::Jump(z, f2, _, _) && moved(m, b, t, fr, f2))
            implies goes(m, b, es, step_term(m, pol, b, t, fr, fuel)->Jump_0, step_term(m, pol, b, t, fr, fuel)->Jump_1) by {
            assert(edge_to(m, b, es[0], es[0].0 as nat, fr));
        }
    }
}

proof fn lemma_drop_to(m: MirCrate, pol: CallPolicy, b: Body, t: TerminatorKind, fr: Frame, fuel: nat)
    ensures t matches TerminatorKind::Drop { target, .. } ==> (step_term(m, pol, b, t, fr, fuel) matches Step::Jump(x, _, _, _) ==> x == target),
{
    hide(body_call);
    hide(eval_place);
    hide(place_ty);
    hide(drop_row);
    hide(vec_flat);
    hide(glue_of);
}

/// A typed drop of a guarded place finds it.
proof fn lemma_drop_g(m: MirCrate, pol: CallPolicy, b: Body, fs: Seq<Fact>, t: TerminatorKind, p: Place, fr: Frame, ini: Set<nat>)
    requires t matches TerminatorKind::Drop { place, .. } && place == p, place_g(m, b, fs, p), runs_glue(m, b, p), fr_ok(m, b, fr, ini), term_t(m, pol, b, ini, t), holds(m, b, fs, fr),
    ensures !place_ub(fr, p),
{
    hide(fr_ok);
    hide(holds);
    hide(place_t);
    hide(runs_glue);
    hide(glue_of);
    hide(drop_row);
    hide(place_ty);
    hide(place_ub);
    hide(steady_at);
    if p.projection@.len() > 0 { assert(at_place(m, b, fs, p, fr, ini, 0)); } else { reveal(place_ub); }
}

/// A drop that runs glue changes lent locals only.
proof fn lemma_glue_term(m: MirCrate, pol: CallPolicy, b: Body, fs: Seq<Fact>, t: TerminatorKind, es: Seq<Edge>)
    requires t matches TerminatorKind::Drop { place, target, .. } && es.len() == 1 && es[0].0 == target && survive(b, fs, es[0].1@, None, true) && place_g(m, b, fs, place)
        && runs_glue(m, b, place),
    ensures term_g(m, pol, b, fs, t, es),
{
    hide(fr_ok);
    hide(holds);
    hide(place_ub);
    hide(place_g);
    hide(runs_glue);
    hide(rest_same);
    hide(term_t);
    hide(term_ok);
    hide(step_term);
    if let TerminatorKind::Drop { place, target, .. } = t {
        assert forall|fr: Frame, ini: Set<nat>| #![trigger fr_ok(m, b, fr, ini), term_t(m, pol, b, ini, t)]
            fr_ok(m, b, fr, ini) && term_t(m, pol, b, ini, t) && term_ok(m, pol, b, t) && holds(m, b, fs, fr) implies term_at(m, pol, b, t, es, fr) by {
            lemma_drop_g(m, pol, b, fs, t, place, fr, ini);
            assert(fr.locals.len() == b.locals@.len()) by { reveal(fr_ok); }
            assert forall|fuel: nat| (#[trigger] step_term(m, pol, b, t, fr, fuel) matches Step::Jump(z, f2, _, _) && moved(m, b, t, fr, f2))
                implies goes(m, b, es, step_term(m, pol, b, t, fr, fuel)->Jump_0, step_term(m, pol, b, t, fr, fuel)->Jump_1) by {
                let f2 = step_term(m, pol, b, t, fr, fuel)->Jump_1;
                lemma_drop_to(m, pol, b, t, fr, fuel);
                assert(rest_same(b, None, true, fr, f2)) by { reveal(rest_same); }
                assert(edge_to(m, b, es[0], target as nat, f2));
            }
        }
    }
}

proof fn lemma_call_to(m: MirCrate, pol: CallPolicy, b: Body, func: Operand, args: Seq<Operand>, dest: Place, tb: nat, fr: Frame, fuel: nat)
    ensures call_step(m, pol, b, func, args, dest, tb, fr, fuel) matches Step::Jump(x, _, _, _) ==> x == tb,
{
    hide(body_call);
    hide(leaf_call);
    hide(leaf_stop);
    hide(is_leaf);
    hide(eval_ops);
}

/// What a call leaves of the facts: the locals `call_moves` may change are hit.
pub open spec fn call_mu(m: MirCrate, b: Body, args: Seq<Operand>, dest: Place) -> bool { mut_args(m, b, args) || starts_deref(dest) }

proof fn lemma_moves_rest(m: MirCrate, b: Body, args: Seq<Operand>, dest: Place, mu: bool, f1: Frame, f2: Frame)
    requires call_moves(m, b, args, dest, f1, f2), call_mu(m, b, args, dest) ==> mu,
    ensures rest_same(b, if starts_deref(dest) { None } else { Some(dest.local) }, mu, f1, f2),
{
    hide(mut_args);
}

proof fn lemma_call_term(m: MirCrate, pol: CallPolicy, b: Body, fs: Seq<Fact>, t: TerminatorKind, es: Seq<Edge>, mu: bool)
    requires t matches TerminatorKind::Call { func: _, args, destination, target: Some(x), unwind: _ } && (forall|k: int| 0 <= k < args@.len() ==> op_g(m, b, fs, #[trigger] args@[k]))
        && place_g(m, b, fs, destination) && (call_mu(m, b, args@, destination) ==> mu)
        && es.len() == 1 && es[0].0 == x && survive(b, fs, es[0].1@, if starts_deref(destination) { None } else { Some(destination.local) }, mu),
    ensures term_g(m, pol, b, fs, t, es),
{
    hide(fr_ok);
    hide(aop_t);
    hide(op_ub);
    hide(op_g);
    hide(place_g);
    hide(place_ub);
    hide(steady);
    hide(dest_t);
    hide(holds);
    hide(term_ok);
    hide(call_step);
    hide(leaf_t);
    hide(is_leaf);
    hide(call_moves);
    hide(call_mu);
    hide(rest_same);
    if let TerminatorKind::Call { func, args, destination, target: Some(x), unwind: _ } = t {
        assert forall|fr: Frame, ini: Set<nat>| #![trigger fr_ok(m, b, fr, ini), term_t(m, pol, b, ini, t)]
            fr_ok(m, b, fr, ini) && term_t(m, pol, b, ini, t) && term_ok(m, pol, b, t) && holds(m, b, fs, fr) implies term_at(m, pol, b, t, es, fr) by {
            assert forall|k: int| 0 <= k < args@.len() implies !op_ub(fr, #[trigger] args@[k]) by {
                assert(aop_t(m, b, ini, args@[k]) is Some);
                assert(op_g(m, b, fs, args@[k]));
                reveal(op_g);
            }
            lemma_dest_g(m, b, fs, fr, ini, destination);
            assert(fr.locals.len() == b.locals@.len()) by { reveal(fr_ok); }
            assert forall|fuel: nat| (#[trigger] step_term(m, pol, b, t, fr, fuel) matches Step::Jump(z, f2, _, _) && moved(m, b, t, fr, f2))
                implies goes(m, b, es, step_term(m, pol, b, t, fr, fuel)->Jump_0, step_term(m, pol, b, t, fr, fuel)->Jump_1) by {
                let f2 = step_term(m, pol, b, t, fr, fuel)->Jump_1;
                lemma_call_to(m, pol, b, func, args@, destination, x as nat, fr, fuel);
                lemma_moves_rest(m, b, args@, destination, mu, fr, f2);
                assert(edge_to(m, b, es[0], x as nat, f2));
            }
        }
    }
}

/// Whether an argument may be a `&mut`.
fn x_mut_args(m: &MirCrate, tb: &Tabs, b: &Body, args: &Vec<Operand>) -> (r: bool)
    requires tabs_ok(*m, *tb),
    ensures !r ==> !mut_args(*m, *b, args@),
{
    hide(op_ty);
    let mut k: usize = 0;
    while k < args.len()
        invariant k <= args@.len(), tabs_ok(*m, *tb), forall|j: int| 0 <= j < k ==> !(op_ty(*m, *b, #[trigger] args@[j]) matches Some(t) && is_mut_ref(*m, t)),
        decreases args.len() - k,
    {
        match t_op_ty(m, tb, b, &args[k]) { Some(t) => if t_is_mut_ref(m, tb, t) { return true; }, None => return true }
        k += 1;
    }
    false
}

fn one(x: usize, fs: Vec<Fact>) -> (es: Vec<Edge>)
    ensures es@.len() == 1, es@[0] == (x, fs),
{
    let mut es: Vec<Edge> = Vec::new();
    es.push((x, fs));
    es
}

/// Terminator `t` after `fs`: guarded, and its edges.
fn x_term(m: &MirCrate, tb: &Tabs, Ghost(pol): Ghost<CallPolicy>, b: &Body, lb: &Vec<bool>, fs: &Vec<Fact>, t: &TerminatorKind) -> (r: Option<Vec<Edge>>)
    requires tabs_ok(*m, *tb), lent_is(*b, lb@),
    ensures r matches Some(es) ==> term_g(*m, pol, *b, fs@, *t, es@),
{
    hide(op_g);
    hide(term_g);
    hide(arms);
    hide(arm);
    hide(gives);
    hide(survive);
    hide(atom_is);
    hide(place_g);
    hide(lent_is);
    hide(mut_args);
    match t {
        TerminatorKind::Return | TerminatorKind::Abort => {
            let es: Vec<Edge> = Vec::new();
            proof { lemma_plain(*m, pol, *b, fs@, *t, es@); }
            Some(es)
        },
        TerminatorKind::Drop { place, target, .. } => {
            if !x_place_g(m, tb, b, fs, place) { return None; }
            let glue = x_runs_glue(m, tb, b, place)?;
            let es = one(*target, if glue { kill(Ghost(*b), lb, fs, None, true) } else { fs_copy(fs) });
            proof { if glue { lemma_glue_term(*m, pol, *b, fs@, *t, es@); } else { lemma_plain(*m, pol, *b, fs@, *t, es@); } }
            Some(es)
        },
        TerminatorKind::Goto { target } => {
            let es = one(*target, fs_copy(fs));
            proof { lemma_plain(*m, pol, *b, fs@, *t, es@); }
            Some(es)
        },
        TerminatorKind::SwitchInt { discr, targets } => {
            if !x_op_g(m, tb, b, fs, discr) { return None; }
            let d = x_var_of(m, tb, discr);
            let es = x_arms(m, tb, Ghost(*b), fs, d, targets);
            proof { lemma_switch(*m, pol, *b, fs@, *discr, *targets, d, es@); }
            Some(es)
        },
        TerminatorKind::Assert { cond, expected, target, .. } => {
            if !x_op_g(m, tb, b, fs, cond) { return None; }
            let d = x_var_of(m, tb, cond);
            let es = one(*target, x_arm(m, tb, Ghost(*b), fs, d, if *expected { 1 } else { 0 }));
            proof { lemma_assert(*m, pol, *b, fs@, *t, d, es@); }
            Some(es)
        },
        TerminatorKind::Call { args, destination, target: Some(x), .. } => {
            if !x_ops_g(m, tb, b, fs, args) || !x_place_g(m, tb, b, fs, destination) { return None; }
            let sd = destination.projection.len() > 0 && matches!(destination.projection[0], ProjectionElem::Deref);
            let mu = x_mut_args(m, tb, b, args) || sd;
            let es = one(*x, kill(Ghost(*b), lb, fs, if sd { None } else { Some(destination.local) }, mu));
            proof { lemma_call_term(*m, pol, *b, fs@, *t, es@, mu); }
            Some(es)
        },
        _ => None,
    }
}

// ------------------------------------------------------------------ blocks and bodies

pub open spec fn fa_of(ats: Seq<Vec<Fact>>) -> spec_fn(nat) -> Seq<Fact> { |bb: nat| if bb < ats.len() { ats[bb as int]@ } else { Seq::empty() } }

/// Block `i` from the facts `ats[i]`: the edges it leaves by.
pub open spec fn block_e(m: MirCrate, pol: CallPolicy, b: Body, blk: BasicBlock, fs: Seq<Fact>, es: Seq<Edge>) -> bool {
    exists|f1: Seq<Fact>| #[trigger] stmts_g(m, b, fs, f1, blk.statements@, blk.statements@.len()) && term_g(m, pol, b, f1, blk.terminator.kind, es)
}

fn x_edges(m: &MirCrate, tb: &Tabs, Ghost(pol): Ghost<CallPolicy>, b: &Body, lb: &Vec<bool>, blk: &BasicBlock, fs: &Vec<Fact>) -> (r: Option<Vec<Edge>>)
    requires tabs_ok(*m, *tb), lent_is(*b, lb@),
    ensures r matches Some(es) ==> block_e(*m, pol, *b, *blk, fs@, es@),
{
    hide(stmts_g);
    hide(term_g);
    let f1 = x_stmts(m, tb, b, lb, fs, &blk.statements)?;
    x_term(m, tb, Ghost(pol), b, lb, &f1, &blk.terminator.kind)
}

fn x_edges_in(Ghost(m): Ghost<MirCrate>, Ghost(b): Ghost<Body>, es: &Vec<Edge>, r: &Vec<bool>, ats: &Vec<Vec<Fact>>) -> (ok: bool)
    ensures ok ==> edges_in(m, b, es@, marks(r@), fa_of(ats@)),
{
    let mut k: usize = 0;
    while k < es.len()
        invariant k <= es@.len(), forall|i: int| 0 <= i < k ==> marks(r@).contains((#[trigger] es@[i]).0 as nat) && gives(es@[i].1@, fa_of(ats@)(es@[i].0 as nat)),
        decreases es.len() - k,
    {
        let x = es[k].0;
        if !(x < r.len() && r[x]) || x >= ats.len() || !x_sub(&ats[x], &es[k].1) { return false; }
        proof { lemma_marks(r@, x as nat); }
        k += 1;
    }
    true
}

/// Block `bb` is guarded.
pub open spec fn block_gx(m: MirCrate, pol: CallPolicy, b: Body, r: Seq<bool>, ats: Seq<Vec<Fact>>, bb: nat) -> bool {
    bb < b.blocks@.len() && block_g(m, pol, b, b.blocks@[bb as int], fa_of(ats)(bb), marks(r), fa_of(ats))
}

fn x_block_g(m: &MirCrate, tb: &Tabs, Ghost(pol): Ghost<CallPolicy>, b: &Body, lb: &Vec<bool>, r: &Vec<bool>, ats: &Vec<Vec<Fact>>, i: usize) -> (ok: bool)
    requires tabs_ok(*m, *tb), lent_is(*b, lb@), i < b.blocks@.len(), i < ats@.len(),
    ensures ok ==> block_gx(*m, pol, *b, r@, ats@, i as nat),
{
    hide(stmts_g);
    hide(term_g);
    hide(edges_in);
    match x_edges(m, tb, Ghost(pol), b, lb, &b.blocks[i], &ats[i]) { Some(es) => x_edges_in(Ghost(*m), Ghost(*b), &es, r, ats), None => false }
}

/// What `x_body_g` checks: `r` marks the blocks it checked, `ats` the facts at each one's entry.
pub open spec fn body_gx(m: MirCrate, pol: CallPolicy, b: Body, r: Seq<bool>, ats: Seq<Vec<Fact>>) -> bool {
    marks(r).contains(0) && fa_of(ats)(0).len() == 0 && forall|bb: nat| #[trigger] marks(r).contains(bb) ==> block_gx(m, pol, b, r, ats, bb)
}

/// Meet `out` into successor `x`'s facts and reach it; whether anything changed.
fn meet_to(r: &mut Vec<bool>, ats: &mut Vec<Vec<Fact>>, x: usize, out: &Vec<Fact>) -> (ch: bool)
    ensures final(r)@.len() == old(r)@.len(), final(ats)@.len() == old(ats)@.len(),
{
    if x >= r.len() || x >= ats.len() { return false; }
    if !r[x] {
        r.set(x, true);
        ats.set(x, fs_copy(out));
        return true;
    }
    let mut a: Vec<Fact> = Vec::new();
    let mut k: usize = 0;
    while k < ats[x].len()
        invariant k <= ats@[x as int]@.len(), x < ats@.len(),
        decreases ats@[x as int]@.len() - k,
    {
        if x_in(&ats[x][k], out) { a.push(f_copy(&ats[x][k])); }
        k += 1;
    }
    let ch = a.len() != ats[x].len();
    if ch { ats.set(x, a); }
    ch
}

/// The facts at each reached block's entry. A block it cannot check leaves its successors unreached, and `x_body_g` refuses
/// it; so does an unsettled answer (the pass bound).
fn flow(m: &MirCrate, tb: &Tabs, b: &Body, lb: &Vec<bool>) -> (o: (Vec<bool>, Vec<Vec<Fact>>))
    requires tabs_ok(*m, *tb), lent_is(*b, lb@), b.blocks@.len() > 0,
    ensures o.0@.len() == b.blocks@.len(), o.1@.len() == b.blocks@.len(),
{
    let mut r: Vec<bool> = Vec::new();
    let mut ats: Vec<Vec<Fact>> = Vec::new();
    while r.len() < b.blocks.len()
        invariant r@.len() == ats@.len(), r@.len() <= b.blocks@.len(),
        decreases b.blocks.len() - r.len(),
    {
        r.push(false);
        ats.push(Vec::new());
    }
    r.set(0, true);
    let mut n: usize = 0;
    let mut ch = true;
    while ch && n < 4096
        invariant r@.len() == b.blocks@.len(), ats@.len() == b.blocks@.len(), n <= 4096, tabs_ok(*m, *tb), lent_is(*b, lb@),
        decreases 4096 - n,
    {
        ch = false;
        let mut i: usize = 0;
        while i < b.blocks.len()
            invariant i <= b.blocks@.len(), r@.len() == b.blocks@.len(), ats@.len() == b.blocks@.len(), tabs_ok(*m, *tb), lent_is(*b, lb@),
            decreases b.blocks.len() - i,
        {
            if r[i] {
                if let Some(es) = x_edges(m, tb, Ghost(arbitrary()), b, lb, &b.blocks[i], &ats[i]) {
                    let mut k: usize = 0;
                    while k < es.len()
                        invariant k <= es@.len(), r@.len() == b.blocks@.len(), ats@.len() == b.blocks@.len(),
                        decreases es.len() - k,
                    {
                        if meet_to(&mut r, &mut ats, es[k].0, &es[k].1) { ch = true; }
                        k += 1;
                    }
                }
            }
            i += 1;
        }
        n += 1;
    }
    (r, ats)
}

fn x_body_g(m: &MirCrate, tb: &Tabs, Ghost(pol): Ghost<CallPolicy>, b: &Body) -> (o: Option<(Ghost<Seq<bool>>, Ghost<Seq<Vec<Fact>>>)>)
    requires tabs_ok(*m, *tb),
    ensures o matches Some((r, ats)) ==> body_gx(*m, pol, *b, r@, ats@),
{
    hide(block_gx);
    if b.blocks.len() == 0 { return None; }
    let lb = x_lent(b);
    let (r, ats) = flow(m, tb, b, &lb);
    if !r[0] || ats[0].len() != 0 { return None; }
    let mut bb: usize = 0;
    while bb < b.blocks.len()
        invariant bb <= b.blocks@.len(), tabs_ok(*m, *tb), lent_is(*b, lb@), r@.len() == b.blocks@.len(), ats@.len() == b.blocks@.len(),
            forall|i: nat| i < bb && #[trigger] marks(r@).contains(i) ==> block_gx(*m, pol, *b, r@, ats@, i),
        decreases b.blocks.len() - bb,
    {
        proof { lemma_marks(r@, bb as nat); }
        if r[bb] && !x_block_g(m, tb, Ghost(pol), b, &lb, &r, &ats, bb) { return None; }
        bb += 1;
    }
    proof {
        lemma_marks(r@, 0);
        assert forall|i: nat| #[trigger] marks(r@).contains(i) implies i < bb by { lemma_marks(r@, i); }
    }
    Some((Ghost(r@), Ghost(ats@)))
}

// ------------------------------------------------------------------ the root

/// Each fn's body was checked.
pub open spec fn all_gx(m: MirCrate, pol: CallPolicy, infos: Seq<FnInfo>, w: Seq<(Seq<bool>, Seq<Vec<Fact>>)>, n: int) -> bool {
    w.len() == n && forall|g: int| 0 <= g < n ==> (inst_body(m, (#[trigger] infos[g]).inst as nat) matches Some(b) && body_gx(m, pol, b, w[g].0, w[g].1))
}

proof fn lemma_guarded_root(m: MirCrate, pol: CallPolicy, infos: Seq<FnInfo>, w: Seq<(Seq<bool>, Seq<Vec<Fact>>)>)
    requires typed_over(m, pol, infos), infos.len() > 0, all_gx(m, pol, infos, w, infos.len() as int),
    ensures guarded_in(m, pol, infos[0].inst as nat),
{
    hide(typed);
    hide(block_g);
    let (s, rs, at) = choose|s: Set<nat>, rs: spec_fn(nat) -> Set<nat>, at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>| #[trigger] typed(m, pol, s, rs, at) && over(s, infos);
    let rg = |j: nat| marks(w[idx_of(infos, j)].0);
    let fa = |j: nat| fa_of(w[idx_of(infos, j)].1);
    assert forall|j: nat| #[trigger] s.contains(j) implies body_g(m, pol, j, rg(j), fa(j)) by {
        let h = idx_of(infos, j);
        assert(0 <= h < infos.len() && infos[h].inst as nat == j);
        let b = inst_body(m, j)->Some_0;
        assert forall|bb: nat| #[trigger] rg(j).contains(bb) implies bb < b.blocks@.len() && block_g(m, pol, b, b.blocks@[bb as int], fa(j)(bb), rg(j), fa(j)) by {
            assert(block_gx(m, pol, b, w[h].0, w[h].1, bb));
        }
    }
    let c = Cx { m, pol, s, rs, at, rg, fa };
    assert(cx_ok(c));
}

/// Every body of the typed root `infos[0]` is guarded: no run of it from well-typed arguments meets UB.
pub fn guarded_root(m: &MirCrate, tb: &Tabs, Ghost(pol): Ghost<CallPolicy>, infos: &Vec<FnInfo>) -> (r: bool)
    requires tabs_ok(*m, *tb), typed_over(*m, pol, infos@),
    ensures r ==> infos@.len() > 0 && never_ub(*m, pol, infos@[0].inst as nat),
{
    hide(typed_over);
    hide(body_gx);
    let ghost mut w: Seq<(Seq<bool>, Seq<Vec<Fact>>)> = Seq::empty();
    let mut g: usize = 0;
    while g < infos.len()
        invariant g <= infos@.len(), tabs_ok(*m, *tb), all_gx(*m, pol, infos@, w, g as int),
        decreases infos.len() - g,
    {
        let b = match t_inst_body(m, tb, infos[g].inst) { Some(b) => b, None => return false };
        match x_body_g(m, tb, Ghost(pol), b) {
            Some((_r, _ats)) => {
                proof {
                    let w0 = w;
                    w = w.push((_r@, _ats@));
                    assert forall|h: int| 0 <= h < g + 1 implies (inst_body(*m, (#[trigger] infos@[h]).inst as nat) matches Some(b)
                        && body_gx(*m, pol, b, w[h].0, w[h].1)) by { if h < g { assert(w[h] == w0[h]); } }
                }
            },
            None => return false,
        }
        g += 1;
    }
    if infos.len() == 0 { return false; }
    proof {
        lemma_guarded_root(*m, pol, infos@, w);
        let i = infos@[0].inst as nat;
        assert forall|args: Seq<Val>, slots: Seq<Val>, fuel: nat| wt_args(*m, i, args, slots) implies !(#[trigger] run_ub(*m, pol, i, mir_entry(*m, i, args, slots), fuel)) by {
            theorem_guarded(*m, pol, i, args, slots, fuel);
        }
    }
    true
}

} // verus!

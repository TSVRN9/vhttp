//! Locations in a typed frame: the type at a path of a well-typed value, and that a write of a well-typed part keeps the
//! whole well typed (`lemma_write_vt`).
//!
//! A `&mut` local holds a location whose path is stable (`sty`): fields of tuples and one-variant structs, and indices below
//! an array type's own length. So the type at it follows from its root's type, whatever is written in between, and a stale
//! `&mut` (one rustc no longer reads) needs no rule of its own. A `&mut` into an enum's variant, or to an element of a slice
//! or `Vec`, is not stable, and a body that takes one is not typed.
#[cfg(verus_keep_ghost)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[cfg(verus_keep_ghost)]
use crate::typed::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{get, pad, put, read_at, write_at, Frame, Loc, Root, Val, PE};
use vstd::prelude::*;

verus! {

/// The type, and the variant named last, after step `e` from `st`: `typed::pstep` on a location's path.
pub open spec fn petep(m: MirCrate, st: (Ty, Option<nat>), e: PE) -> Option<(Ty, Option<nat>)> {
    match e {
        PE::Field(i) => if structural(m, st.0) { match field_ty(m, st.0, st.1, i) { Some(ft) => Some((ft, None)), None => None } } else { None },
        PE::Index(_) => if st.1 is None { match elem_ty(m, st.0) { Some(el) => Some((el, None)), None => None } } else { None },
        PE::Variant(k) => if st.1 is None && structural(m, st.0) && (rigid(m, st.0) matches Some(RigidTy::Adt(_, _))) && vec_elem(m, st.0) is None {
            Some((st.0, Some(k)))
        } else { None },
    }
}

/// `v` has a part at `e`: an index is in bounds, a variant is the one stored.
pub open spec fn there(v: Val, e: PE) -> bool {
    match e {
        PE::Index(i) => v matches Val::Arr(vs) && i < vs.len(),
        PE::Variant(k) => v matches Val::Adt(j, _) && j == k,
        _ => true,
    }
}

/// The type, and the variant named last, at `path` from a `t`.
pub open spec fn pty(m: MirCrate, t: Ty, path: Seq<PE>) -> Option<(Ty, Option<nat>)>
    decreases path.len(),
{
    if path.len() == 0 { Some((t, None)) } else {
        match pty(m, t, path.drop_last()) { Some(s) => petep(m, s, path.last()), None => None }
    }
}

/// `v` has a part at every step of `path`.
pub open spec fn has(v: Val, path: Seq<PE>) -> bool
    decreases path.len(),
{
    path.len() == 0 || (has(v, path.drop_last()) && there(read_at(v, path.drop_last()), path.last()))
}

/// `path` leads from a `t` to a `st`, along parts `v` has.
pub open spec fn leads(m: MirCrate, t: Ty, v: Val, path: Seq<PE>, st: (Ty, Option<nat>)) -> bool { pty(m, t, path) == Some(st) && has(v, path) }

pub proof fn lemma_read_snoc(v: Val, q: Seq<PE>, e: PE)
    ensures read_at(v, q.push(e)) == get(read_at(v, q), e),
    decreases q.len(),
{
    let p = q.push(e);
    if q.len() == 0 {
        assert(p.drop_first() =~= Seq::<PE>::empty());
        assert(read_at(get(v, e), p.drop_first()) == get(v, e));
    } else {
        assert(p.drop_first() =~= q.drop_first().push(e));
        lemma_read_snoc(get(v, q[0]), q.drop_first(), e);
    }
}

pub proof fn lemma_write_snoc(v: Val, q: Seq<PE>, e: PE, w: Val)
    ensures write_at(v, q.push(e), w) == write_at(v, q, put(read_at(v, q), e, w)),
    decreases q.len(),
{
    let p = q.push(e);
    if q.len() == 0 {
        assert(p.drop_first() =~= Seq::<PE>::empty());
        assert(write_at(get(v, e), p.drop_first(), w) == w);
    } else {
        assert(p.drop_first() =~= q.drop_first().push(e));
        lemma_write_snoc(get(v, q[0]), q.drop_first(), e, w);
    }
}

/// A part of a well-typed value is well typed.
pub proof fn lemma_get_vt(m: MirCrate, st: (Ty, Option<nat>), v: Val, e: PE)
    requires st_ok(m, st, v), petep(m, st, e) is Some, there(v, e),
    ensures st_ok(m, petep(m, st, e)->Some_0, get(v, e)),
{
    assert(strip_pat(m, st.0) == st.0);
}

/// A well-typed value with a well-typed part put in is well typed.
pub proof fn lemma_put_vt(m: MirCrate, st: (Ty, Option<nat>), v: Val, e: PE, w: Val)
    requires st_ok(m, st, v), petep(m, st, e) is Some, there(v, e), st_ok(m, petep(m, st, e)->Some_0, w),
    ensures st_ok(m, st, put(v, e, w)),
        v is Arr ==> put(v, e, w) is Arr && put(v, e, w)->Arr_0.len() == v->Arr_0.len(),
{
    assert(strip_pat(m, st.0) == st.0);
    match (v, e) {
        (Val::Tup(vs), PE::Field(i)) => { assert(pad(vs, i + 1) == vs); },
        (Val::Adt(k, vs), PE::Field(i)) => { assert(pad(vs, i + 1) == vs); },
        (Val::Arr(vs), PE::Index(i)) => {},
        _ => {},
    }
}

/// `leads` gives the part there, well typed.
pub proof fn lemma_leads(m: MirCrate, t: Ty, v: Val, path: Seq<PE>, st: (Ty, Option<nat>))
    requires leads(m, t, v, path, st), vt(m, t, v),
    ensures st_ok(m, st, read_at(v, path)),
    decreases path.len(),
{
    if path.len() > 0 {
        let (q, e) = (path.drop_last(), path.last());
        let s1 = pty(m, t, q)->Some_0;
        lemma_leads(m, t, v, q, s1);
        assert(path =~= q.push(e));
        lemma_read_snoc(v, q, e);
        lemma_get_vt(m, s1, read_at(v, q), e);
    }
}

/// **A write keeps the type**, and the length of a slice, array or `Vec` it goes into.
pub proof fn lemma_write_vt(m: MirCrate, t: Ty, v: Val, path: Seq<PE>, st: (Ty, Option<nat>), w: Val)
    requires leads(m, t, v, path, st), vt(m, t, v), st_ok(m, st, w),
    ensures vt(m, t, write_at(v, path, w)),
        path.len() > 0 && v is Arr ==> write_at(v, path, w) is Arr && write_at(v, path, w)->Arr_0.len() == v->Arr_0.len(),
    decreases path.len(),
{
    if path.len() > 0 {
        let (q, e) = (path.drop_last(), path.last());
        let s1 = pty(m, t, q)->Some_0;
        lemma_leads(m, t, v, q, s1);
        assert(path =~= q.push(e));
        lemma_write_snoc(v, q, e, w);
        lemma_put_vt(m, s1, read_at(v, q), e, w);
        lemma_write_vt(m, t, v, q, s1, put(read_at(v, q), e, w));
    }
}

pub proof fn lemma_leads_push(m: MirCrate, t: Ty, v: Val, q: Seq<PE>, s1: (Ty, Option<nat>), e: PE)
    requires leads(m, t, v, q, s1), petep(m, s1, e) is Some, there(read_at(v, q), e),
    ensures leads(m, t, v, q.push(e), petep(m, s1, e)->Some_0),
{
    assert(q.push(e).drop_last() =~= q);
}

// ------------------------------------------------------------------ stable paths

/// The type after a step whose part every value of `t` has, one of a slice type if it is `n` long.
pub open spec fn sstep(m: MirCrate, t: Ty, e: PE, n: nat) -> Option<Ty> {
    match e {
        PE::Field(_) => match petep(m, (t, None), e) { Some(s) => Some(s.0), None => None },
        PE::Index(i) => match rigid(m, t) {
            Some(RigidTy::Array(el, c)) => if const_usize(m, c.id) matches Some(k) && i < k { Some(el) } else { None },
            Some(RigidTy::Slice(el)) => if i < n { Some(el) } else { None },
            _ => None,
        },
        PE::Variant(_) => None,
    }
}

/// The type at a stable path from a `t`, whose length is `n` if it is a slice. (No slice lies deeper: its length is unknown.)
pub open spec fn sty(m: MirCrate, t: Ty, path: Seq<PE>, n: nat) -> Option<Ty>
    decreases path.len(),
{
    if path.len() == 0 { Some(t) } else {
        match sty(m, t, path.drop_last(), n) { Some(u) => sstep(m, u, path.last(), if path.len() == 1 { n } else { 0 }), None => None }
    }
}

/// Every value of the root's type has a part at a stable path.
pub proof fn lemma_sty(m: MirCrate, t: Ty, v: Val, path: Seq<PE>, n: nat)
    requires sty(m, t, path, n) is Some, vt(m, t, v), is_slice(m, t) ==> n <= alen(v),
    ensures leads(m, t, v, path, (sty(m, t, path, n)->Some_0, None::<nat>)),
    decreases path.len(),
{
    if path.len() > 0 {
        let (q, e) = (path.drop_last(), path.last());
        lemma_sty(m, t, v, q, n);
        let u = sty(m, t, q, n)->Some_0;
        lemma_leads(m, t, v, q, (u, None::<nat>));
        let x = read_at(v, q);
        if let PE::Index(i) = e {
            if is_slice(m, u) { assert(path.len() == 1 && u == t && x == v); lemma_slice_arr(m, u, x); } else { lemma_arr_len(m, u, x); }
        }
        assert(path =~= q.push(e));
        lemma_leads_push(m, t, v, q, (u, None::<nat>), e);
    }
}

/// A value of an array type is an `Arr` of the type's length.
pub proof fn lemma_arr_len(m: MirCrate, t: Ty, v: Val)
    requires vt(m, t, v), rigid(m, t) matches Some(RigidTy::Array(_, _)),
    ensures v matches Val::Arr(vs) && const_usize(m, rigid(m, t)->Some_0->Array_1.id) == Some(vs.len() as u64) && vs.len() <= USZ,
{
    assert(strip_pat(m, t) == t);
    if v is Unit { assert(has_arr(m, t, tfuel(m)) || unit_like(m, t, tfuel(m), true) is None); }
}

// ------------------------------------------------------------------ locations in a frame

/// `*v` of a `v: &mut p` is a `t0` there: a `p`, or for `p` a slice maybe an array of the same elements (an `Unsize`).
pub open spec fn near(m: MirCrate, t0: Ty, p: Ty) -> bool {
    t0 == p || (rigid(m, t0) matches Some(RigidTy::Array(e, _)) && rigid(m, p) == Some(RigidTy::Slice(e)))
}

pub open spec fn nears(m: MirCrate, s0: (Ty, Option<nat>), st: (Ty, Option<nat>)) -> bool {
    s0 == st || (s0.1 is None && st.1 is None && near(m, s0.0, st.0))
}

/// `s` takes `&mut` of local `n` or a part of it.
pub open spec fn lends(s: Statement, n: nat) -> bool {
    s.kind matches StatementKind::Assign(_, Rvalue::Ref(_, BorrowKind::Mut { .. }, p)) && p.local as nat == n && !starts_deref(p)
}

pub open spec fn starts_deref(p: Place) -> bool { p.projection@.len() > 0 && p.projection@[0] is Deref }

/// `t` drops local `n` or a part of it: what frees it is given its `&mut`.
pub open spec fn frees(t: TerminatorKind, n: nat) -> bool { t matches TerminatorKind::Drop { place, .. } && place.local as nat == n && !starts_deref(place) }

/// Some statement of `b` takes `&mut` of local `n` or a part of it, or some block drops one.
pub open spec fn lent(b: Body, n: nat) -> bool {
    (exists|x: int, k: int| 0 <= x < b.blocks@.len() && 0 <= k < b.blocks@[x].statements@.len() && lends(#[trigger] b.blocks@[x].statements@[k], n))
        || exists|x: int| 0 <= x < b.blocks@.len() && frees((#[trigger] b.blocks@[x]).terminator.kind, n)
}

/// What a `&mut` type points to.
pub open spec fn pte(m: MirCrate, t: Ty) -> Ty { rigid(m, t)->Some_0->Ref_1 }

/// The type of what a location's root holds.
pub open spec fn root_t(m: MirCrate, b: Body, r: Root) -> Option<Ty> {
    match r {
        Root::Local(n) => if n < b.locals@.len() && !is_mut_ref(m, b.locals@[n as int].ty) { Some(b.locals@[n as int].ty) } else { None },
        Root::Slot(n) => if mut_par(m, b, n + 1) { Some(pte(m, b.locals@[n as int + 1].ty)) } else { None },
    }
}

/// The root holds a value of its type.
pub open spec fn root_ok(m: MirCrate, b: Body, fr: Frame, r: Root) -> bool {
    root_t(m, b, r) matches Some(rt) && (root_val(fr, r) matches Some(v) && vt(m, rt, v))
}

/// The length of the slice behind a `&mut` parameter.
#[verifier::opaque]
pub open spec fn rlen(fr: Frame, r: Root) -> nat { match r { Root::Slot(n) => if n < fr.slots.len() { alen(fr.slots[n as int]) } else { 0 }, Root::Local(_) => 0 } }

/// `l` is a stable path to a `t0` from a root that holds a value of its type; a slice only as all that a parameter points to.
#[verifier::opaque]
pub open spec fn stab(m: MirCrate, b: Body, fr: Frame, l: Loc, t0: Ty) -> bool {
    root_ok(m, b, fr, l.root) && sty(m, root_t(m, b, l.root)->Some_0, l.path, rlen(fr, l.root)) == Some(t0)
        && (is_slice(m, root_t(m, b, l.root)->Some_0) ==> l.root is Slot) && (is_slice(m, t0) ==> l.path.len() == 0)
}

/// `l` is a location a `&mut p` may hold.
pub open spec fn loc_ok(m: MirCrate, b: Body, fr: Frame, l: Loc, p: Ty) -> bool {
    root_ok(m, b, fr, l.root) && near(m, loc_t(m, b, fr, l), p) && stab(m, b, fr, l, loc_t(m, b, fr, l)) && (l.root matches Root::Local(n) ==> lent(b, n))
}

/// The type at a stable path.
#[verifier::opaque]
pub open spec fn loc_t(m: MirCrate, b: Body, fr: Frame, l: Loc) -> Ty { sty(m, root_t(m, b, l.root)->Some_0, l.path, rlen(fr, l.root))->Some_0 }

/// What is at a stable path: a value of its type, a slice there as long as its root says.
pub proof fn lemma_stab(m: MirCrate, b: Body, fr: Frame, l: Loc, t0: Ty)
    requires stab(m, b, fr, l, t0),
    ensures root_ok(m, b, fr, l.root), t0 == loc_t(m, b, fr, l), leads(m, root_t(m, b, l.root)->Some_0, root_val(fr, l.root)->Some_0, l.path, (t0, None::<nat>)),
        load(fr, l) matches Some(x) && vt(m, t0, x) && (is_slice(m, t0) ==> l.root is Slot && l.path.len() == 0 && alen(x) == rlen(fr, l.root)),
{
    reveal(stab);
    reveal(rlen);
    reveal(loc_t);
    let (rt, v) = (root_t(m, b, l.root)->Some_0, root_val(fr, l.root)->Some_0);
    lemma_sty(m, rt, v, l.path, rlen(fr, l.root));
    lemma_leads(m, rt, v, l.path, (t0, None));
}

/// A step to a part that stays.
pub proof fn lemma_stab_step(m: MirCrate, b: Body, fr: Frame, l: Loc, t0: Ty, pe: PE, t1: Ty)
    requires stab(m, b, fr, l, t0), sstep(m, t0, pe, rlen(fr, l.root)) == Some(t1), !is_slice(m, t1),
    ensures stab(m, b, fr, Loc { root: l.root, path: l.path.push(pe) }, t1),
{
    reveal(stab);
    assert(l.path.push(pe).drop_last() =~= l.path);
}

/// `v` is a value of the `&mut` type `t`.
pub open spec fn mut_ok(m: MirCrate, b: Body, fr: Frame, t: Ty, v: Val) -> bool {
    is_mut_ref(m, t) && (v matches Val::Mut(l) && loc_ok(m, b, fr, l, pte(m, t)))
}

/// The part at `l` is there now, a `st`.
pub open spec fn loc_at(m: MirCrate, b: Body, fr: Frame, l: Loc, st: (Ty, Option<nat>)) -> bool {
    root_ok(m, b, fr, l.root) && (pty(m, root_t(m, b, l.root)->Some_0, l.path) matches Some(s0) && nears(m, s0, st))
        && has(root_val(fr, l.root)->Some_0, l.path)
}

pub open spec fn q_ok(m: MirCrate, b: Body, fr: Frame, q: PRes, st: (Ty, Option<nat>)) -> bool {
    match q { PRes::At(l) => loc_at(m, b, fr, l, st), PRes::Snap(v) => st_ok(m, st, v) }
}

/// An array's value is one of the slice's type.
pub proof fn lemma_near_val(m: MirCrate, t0: Ty, p: Ty, v: Val)
    requires near(m, t0, p), vt(m, t0, v),
    ensures vt(m, p, v),
{
    if t0 != p {
        lemma_arr_len(m, t0, v);
        assert(strip_pat(m, t0) == t0 && strip_pat(m, p) == p);
    }
}

/// A slice's value of the array's length is one of the array's type.
pub proof fn lemma_near_back(m: MirCrate, t0: Ty, p: Ty, v: Val, w: Val)
    requires near(m, t0, p), vt(m, t0, v), vt(m, p, w), rigid(m, p) is Some && rigid(m, p)->Some_0 is Slice ==> alen(w) == alen(v),
    ensures vt(m, t0, w),
{
    if t0 != p {
        lemma_arr_len(m, t0, v);
        lemma_slice_arr(m, p, w);
        assert(strip_pat(m, t0) == t0 && strip_pat(m, p) == p);
    }
}

pub open spec fn alen(v: Val) -> nat { match v { Val::Arr(vs) => vs.len(), _ => 0 } }

/// A value of a slice type is an `Arr`.
pub proof fn lemma_slice_arr(m: MirCrate, t: Ty, v: Val)
    requires vt(m, t, v), rigid(m, t) matches Some(RigidTy::Slice(_)),
    ensures v is Arr,
{
    assert(strip_pat(m, t) == t);
    if v is Unit { assert(unit_like(m, t, tfuel(m), true) is None); }
}

pub proof fn lemma_loc_val(m: MirCrate, b: Body, fr: Frame, l: Loc, st: (Ty, Option<nat>))
    requires loc_at(m, b, fr, l, st),
    ensures load(fr, l) matches Some(x) && st_ok(m, st, x),
{
    let rt = root_t(m, b, l.root)->Some_0;
    let v = root_val(fr, l.root)->Some_0;
    let s0 = pty(m, rt, l.path)->Some_0;
    lemma_leads(m, rt, v, l.path, s0);
    if s0 != st { lemma_near_val(m, s0.0, st.0, read_at(v, l.path)); }
}

pub proof fn lemma_loc_at(m: MirCrate, b: Body, fr: Frame, l: Loc, p: Ty)
    requires loc_ok(m, b, fr, l, p),
    ensures loc_at(m, b, fr, l, (p, None)), load(fr, l) matches Some(x) && vt(m, p, x),
{
    lemma_stab(m, b, fr, l, loc_t(m, b, fr, l));
    lemma_loc_val(m, b, fr, l, (p, None));
}

pub proof fn lemma_q_val(m: MirCrate, b: Body, fr: Frame, q: PRes, st: (Ty, Option<nat>))
    requires q_ok(m, b, fr, q, st),
    ensures pres_val(fr, q) matches Some(x) && st_ok(m, st, x),
{
    if let PRes::At(l) = q { lemma_loc_val(m, b, fr, l, st); }
}

/// A step to a part that is there.
pub proof fn lemma_q_step(m: MirCrate, b: Body, fr: Frame, q: PRes, st: (Ty, Option<nat>), e: PE)
    requires q_ok(m, b, fr, q, st), petep(m, st, e) is Some, there(pres_val(fr, q)->Some_0, e),
    ensures q_ok(m, b, fr, extend(q, e), petep(m, st, e)->Some_0),
{
    let s2 = petep(m, st, e)->Some_0;
    match q {
        PRes::Snap(v) => lemma_get_vt(m, st, v, e),
        PRes::At(l) => {
            let rt = root_t(m, b, l.root)->Some_0;
            let v = root_val(fr, l.root)->Some_0;
            let s0 = pty(m, rt, l.path)->Some_0;
            assert(petep(m, s0, e) == Some(s2)) by { if s0 != st { assert(!structural(m, st.0) || field_ty(m, st.0, st.1, 0) is None); } }
            lemma_leads_push(m, rt, v, l.path, s0, e);
        },
    }
}

// ------------------------------------------------------------------ writes

/// The part at `l`, a `t0` exactly.
pub open spec fn exact(m: MirCrate, b: Body, l: Loc, t0: Ty) -> bool { pty(m, root_t(m, b, l.root)->Some_0, l.path) == Some((t0, None::<nat>)) }

/// Of the roots, only `r` differs.
pub open spec fn only(f1: Frame, f2: Frame, r: Root) -> bool {
    &&& f1.locals.len() == f2.locals.len() && f1.slots.len() == f2.slots.len()
    &&& forall|k: int| 0 <= k < f1.locals.len() && r != Root::Local(k as nat) ==> #[trigger] f2.locals[k] == f1.locals[k]
    &&& forall|k: int| 0 <= k < f1.slots.len() && r != Root::Slot(k as nat) ==> #[trigger] f2.slots[k] == f1.slots[k]
}

pub open spec fn is_slice(m: MirCrate, t: Ty) -> bool { rigid(m, t) matches Some(RigidTy::Slice(_)) }

/// A slice behind a `&mut` parameter keeps its length.
pub open spec fn slens(m: MirCrate, b: Body, f1: Frame, f2: Frame) -> bool {
    f1.slots.len() == f2.slots.len()
    && forall|k: nat| #[trigger] mut_par(m, b, k) && is_slice(m, pte(m, b.locals@[k as int].ty)) ==> alen(f2.slots[k - 1]) == alen(f1.slots[k - 1])
}

/// What held a value of its type still does, a slice behind a parameter one of its length.
#[verifier::opaque]
pub open spec fn keeps(m: MirCrate, b: Body, f1: Frame, f2: Frame) -> bool {
    forall|r: Root| #[trigger] root_ok(m, b, f1, r) ==> root_ok(m, b, f2, r) && (is_slice(m, root_t(m, b, r)->Some_0) ==> rlen(f2, r) == rlen(f1, r))
}

pub proof fn lemma_loc_keep(m: MirCrate, b: Body, f1: Frame, f2: Frame, l: Loc, p: Ty)
    requires keeps(m, b, f1, f2), loc_ok(m, b, f1, l, p),
    ensures loc_ok(m, b, f2, l, p),
{
    lemma_stab_keep(m, b, f1, f2, l, loc_t(m, b, f1, l));
    lemma_stab(m, b, f2, l, loc_t(m, b, f1, l));
}

/// Every root that held a value of its type but `r` is as it was, `r` holds one of its own, and no slot changed.
pub proof fn lemma_keeps_local(m: MirCrate, b: Body, f1: Frame, f2: Frame, k: nat)
    requires f2.slots == f1.slots, root_ok(m, b, f1, Root::Local(k)) ==> root_ok(m, b, f2, Root::Local(k)), f1.locals.len() == f2.locals.len(),
        forall|j: int| 0 <= j < f1.locals.len() && j != k ==> #[trigger] f2.locals[j] == f1.locals[j],
    ensures keeps(m, b, f1, f2),
{
    reveal(keeps);
    reveal(rlen);
    assert forall|r: Root| #[trigger] root_ok(m, b, f1, r) implies root_ok(m, b, f2, r) && (is_slice(m, root_t(m, b, r)->Some_0) ==> rlen(f2, r) == rlen(f1, r)) by {
        if r != Root::Local(k) { assert(root_val(f2, r) == root_val(f1, r)); }
    }
}

pub proof fn lemma_keeps_refl(m: MirCrate, b: Body, f: Frame) ensures keeps(m, b, f, f) { reveal(keeps); }

pub proof fn lemma_keeps_trans(m: MirCrate, b: Body, f1: Frame, f2: Frame, f3: Frame)
    requires keeps(m, b, f1, f2), keeps(m, b, f2, f3),
    ensures keeps(m, b, f1, f3),
{
    reveal(keeps);
    assert forall|r: Root| #[trigger] root_ok(m, b, f1, r) implies root_ok(m, b, f3, r) && (is_slice(m, root_t(m, b, r)->Some_0) ==> rlen(f3, r) == rlen(f1, r)) by { assert(root_ok(m, b, f2, r)); }
}

/// The whole of a root is a stable path.
pub proof fn lemma_stab_root(m: MirCrate, b: Body, fr: Frame, r: Root)
    requires root_ok(m, b, fr, r), r is Local ==> !is_slice(m, root_t(m, b, r)->Some_0),
    ensures ({ let (l, t) = (Loc { root: r, path: seq![] }, root_t(m, b, r)->Some_0); stab(m, b, fr, l, t) && loc_t(m, b, fr, l) == t }),
{
    reveal(stab);
    reveal(loc_t);
}

/// A stable path stays one.
pub proof fn lemma_stab_keep(m: MirCrate, b: Body, f1: Frame, f2: Frame, l: Loc, t0: Ty)
    requires keeps(m, b, f1, f2), stab(m, b, f1, l, t0),
    ensures stab(m, b, f2, l, t0), loc_t(m, b, f2, l) == t0,
{
    reveal(stab);
    reveal(loc_t);
    reveal(keeps);
    assert(root_ok(m, b, f1, l.root));
    lemma_sty_len(m, root_t(m, b, l.root)->Some_0, l.path, rlen(f1, l.root), rlen(f2, l.root));
}

/// Only a slice's path asks for the length.
proof fn lemma_sty_len(m: MirCrate, t: Ty, path: Seq<PE>, n1: nat, n2: nat)
    requires !is_slice(m, t) || n1 == n2,
    ensures sty(m, t, path, n1) == sty(m, t, path, n2),
    decreases path.len(),
{
    if path.len() > 0 { lemma_sty_len(m, t, path.drop_last(), n1, n2); }
}

/// A write of a `t0` where a `t0` is; a slice behind a parameter must keep its length.
pub proof fn lemma_put(m: MirCrate, b: Body, fr: Frame, l: Loc, t0: Ty, w: Val)
    requires root_ok(m, b, fr, l.root), exact(m, b, l, t0), has(root_val(fr, l.root)->Some_0, l.path), vt(m, t0, w),
        l.root is Slot && is_slice(m, t0) && l.path.len() == 0 ==> alen(w) == alen(root_val(fr, l.root)->Some_0),
    ensures store(fr, l, w) matches Some(f2) && only(fr, f2, l.root) && keeps(m, b, fr, f2) && root_ok(m, b, f2, l.root) && slens(m, b, fr, f2),
{
    let rt = root_t(m, b, l.root)->Some_0;
    let v = root_val(fr, l.root)->Some_0;
    reveal(keeps);
    lemma_write_vt(m, rt, v, l.path, (t0, None), w);
    let f2 = store(fr, l, w)->Some_0;
    let v2 = write_at(v, l.path, w);
    assert(root_val(f2, l.root) == Some(v2));
    assert forall|r: Root| #[trigger] root_ok(m, b, fr, r) implies root_ok(m, b, f2, r) && (is_slice(m, root_t(m, b, r)->Some_0) ==> rlen(f2, r) == rlen(fr, r)) by {
        reveal(rlen);
        if r != l.root { assert(root_val(f2, r) == root_val(fr, r)); }
        else if is_slice(m, rt) { lemma_slice_arr(m, rt, v); }
    }
    assert forall|k: nat| #[trigger] mut_par(m, b, k) && is_slice(m, pte(m, b.locals@[k as int].ty)) implies alen(f2.slots[k - 1]) == alen(fr.slots[k - 1]) by {
        if l.root == Root::Slot((k - 1) as nat) { lemma_slice_arr(m, rt, v); }
    }
}

} // verus!

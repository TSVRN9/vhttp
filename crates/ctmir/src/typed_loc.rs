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

/// The type after a step whose part every value of `t` has.
pub open spec fn sstep(m: MirCrate, t: Ty, e: PE) -> Option<Ty> {
    match e {
        PE::Field(_) => match petep(m, (t, None), e) { Some(s) => Some(s.0), None => None },
        PE::Index(i) => match rigid(m, t) {
            Some(RigidTy::Array(el, c)) => if const_usize(m, c.id) matches Some(n) && i < n { Some(el) } else { None },
            _ => None,
        },
        PE::Variant(_) => None,
    }
}

/// The type at a stable path from a `t`.
pub open spec fn sty(m: MirCrate, t: Ty, path: Seq<PE>) -> Option<Ty>
    decreases path.len(),
{
    if path.len() == 0 { Some(t) } else {
        match sty(m, t, path.drop_last()) { Some(u) => sstep(m, u, path.last()), None => None }
    }
}

/// Every value of the root's type has a part at a stable path.
pub proof fn lemma_sty(m: MirCrate, t: Ty, v: Val, path: Seq<PE>)
    requires sty(m, t, path) is Some, vt(m, t, v),
    ensures leads(m, t, v, path, (sty(m, t, path)->Some_0, None::<nat>)),
    decreases path.len(),
{
    if path.len() > 0 {
        let (q, e) = (path.drop_last(), path.last());
        lemma_sty(m, t, v, q);
        let u = sty(m, t, q)->Some_0;
        lemma_leads(m, t, v, q, (u, None::<nat>));
        let x = read_at(v, q);
        if let PE::Index(i) = e { lemma_arr_len(m, u, x); }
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

} // verus!

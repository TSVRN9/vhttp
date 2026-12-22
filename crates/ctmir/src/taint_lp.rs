//! Paths and renamed locations, for the link between `sem::mir_run` and `taint_nr::nrun` (`taint_lk`): what a write at one path
//! does to a read or a write at another, that `taint_nr::ren` commutes with reads and writes, the cells copies stand for (`lay`),
//! and that no constant holds a `&mut`.
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[cfg(verus_keep_ghost)]
use crate::taint_nr::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{get, nth, pad, put, read_at, write_at, Loc, Root, Val, PE};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ paths

/// Every step of `p` is to a part `v` has: a field or an element it holds, or the variant it is, then one of its fields. Not
/// so a field of a zero-sized value held as `Unit` (`sem::ul_val`): a write there is lost.
pub open spec fn solid(v: Val, p: Seq<PE>) -> bool
    decreases p.len(),
{
    p.len() == 0 || (solid(get(v, p[0]), p.drop_first()) && match (v, p[0]) {
        (Val::Tup(vs), PE::Field(i)) => i < vs.len(),
        (Val::Adt(_, vs), PE::Field(i)) => i < vs.len(),
        (Val::Arr(vs), PE::Index(i)) => i < vs.len(),
        (Val::Adt(d, _), PE::Variant(k)) => d == k && p.len() > 1 && p[1] is Field,
        _ => false,
    })
}

pub proof fn lemma_read_cat(v: Val, p: Seq<PE>, q: Seq<PE>)
    ensures read_at(v, p + q) == read_at(read_at(v, p), q),
    decreases p.len(),
{
    if p.len() == 0 { assert(p + q =~= q); } else {
        assert((p + q).drop_first() =~= p.drop_first() + q);
        lemma_read_cat(get(v, p[0]), p.drop_first(), q);
    }
}

pub proof fn lemma_write_cat(v: Val, p: Seq<PE>, q: Seq<PE>, w: Val)
    ensures write_at(v, p + q, w) == write_at(v, p, write_at(read_at(v, p), q, w)),
    decreases p.len(),
{
    if p.len() == 0 { assert(p + q =~= q); } else {
        assert((p + q).drop_first() =~= p.drop_first() + q);
        lemma_write_cat(get(v, p[0]), p.drop_first(), q, w);
    }
}

pub proof fn lemma_solid_cat(v: Val, p: Seq<PE>, q: Seq<PE>)
    requires solid(v, p), solid(read_at(v, p), q),
    ensures solid(v, p + q),
    decreases p.len(),
{
    if p.len() == 0 { assert(p + q =~= q); } else {
        assert((p + q).drop_first() =~= p.drop_first() + q);
        lemma_solid_cat(get(v, p[0]), p.drop_first(), q);
    }
}

/// A write keeps the variant an `Adt` has when it goes on to a field.
proof fn lemma_write_adt(v: Val, p: Seq<PE>, w: Val)
    requires v is Adt, p.len() > 0, p[0] is Field,
    ensures write_at(v, p, w) matches Val::Adt(d, _) && d == v->Adt_0,
{
}

pub proof fn lemma_write_solid(v: Val, p: Seq<PE>, w: Val)
    requires solid(v, p),
    ensures read_at(write_at(v, p, w), p) == w, solid(write_at(v, p, w), p),
    decreases p.len(),
{
    if p.len() > 0 {
        let (g, r) = (get(v, p[0]), p.drop_first());
        lemma_write_solid(g, r, w);
        if p[0] is Variant { lemma_write_adt(g, r, w); }
        assert(get(write_at(v, p, w), p[0]) == write_at(g, r, w));
    }
}

pub proof fn lemma_write_twice(v: Val, p: Seq<PE>, a: Val, w: Val)
    requires solid(v, p),
    ensures write_at(write_at(v, p, a), p, w) == write_at(v, p, w),
    decreases p.len(),
{
    if p.len() > 0 {
        let (g, r) = (get(v, p[0]), p.drop_first());
        lemma_write_twice(g, r, a, w);
        if p[0] is Variant { lemma_write_adt(g, r, a); lemma_write_adt(g, r, w); }
        assert(get(write_at(v, p, a), p[0]) == write_at(g, r, a));
        let (x, y) = (write_at(g, r, a), write_at(g, r, w));
        assert(put(put(v, p[0], x), p[0], y) == put(v, p[0], y)) by {
            match (v, p[0]) {
                (Val::Tup(vs), PE::Field(i)) => { assert(vs.update(i as int, x).update(i as int, y) =~= vs.update(i as int, y)); },
                (Val::Adt(_, vs), PE::Field(i)) => { assert(vs.update(i as int, x).update(i as int, y) =~= vs.update(i as int, y)); },
                (Val::Arr(vs), PE::Index(i)) => { assert(vs.update(i as int, x).update(i as int, y) =~= vs.update(i as int, y)); },
                _ => {},
            }
        }
    }
}

pub proof fn lemma_write_same(v: Val, p: Seq<PE>)
    requires solid(v, p),
    ensures write_at(v, p, read_at(v, p)) == v,
    decreases p.len(),
{
    if p.len() > 0 {
        lemma_write_same(get(v, p[0]), p.drop_first());
        match (v, p[0]) {
            (Val::Tup(vs), PE::Field(i)) => { assert(vs.update(i as int, vs[i as int]) =~= vs); },
            (Val::Adt(_, vs), PE::Field(i)) => { assert(vs.update(i as int, vs[i as int]) =~= vs); },
            (Val::Arr(vs), PE::Index(i)) => { assert(vs.update(i as int, vs[i as int]) =~= vs); },
            _ => {},
        }
    }
}

// ------------------------------------------------------------------ paths apart

pub proof fn lemma_apart_sym(p: Seq<PE>, q: Seq<PE>)
    requires paths_apart(p, q),
    ensures paths_apart(q, p),
    decreases p.len(),
{
    if p[0] == q[0] { lemma_apart_sym(p.drop_first(), q.drop_first()); }
}

/// What a write at `p` leaves at its first step, when it goes on past a variant.
proof fn lemma_put_get(v: Val, p: Seq<PE>, w: Val)
    requires p.len() > 0, p[0] is Variant ==> p.len() > 1,
    ensures get(write_at(v, p, w), p[0]) == write_at(get(v, p[0]), p.drop_first(), w) || (write_at(v, p, w) == v && forall|x: Val| #[trigger] put(v, p[0], x) == v),
{
    let (g, r) = (get(v, p[0]), p.drop_first());
    if v is Adt && p[0] is Variant {
        assert(g is Adt);
        assert(write_at(g, r, w) matches Val::Adt(d, _) && d == g->Adt_0) by { assert(r[0] == p[1]); }
    }
}

pub proof fn lemma_read_apart(v: Val, p: Seq<PE>, a: Val, q: Seq<PE>)
    requires paths_apart(p, q),
    ensures read_at(write_at(v, p, a), q) == read_at(v, q), solid(v, q) ==> solid(write_at(v, p, a), q),
    decreases p.len(),
{
    let (g, r) = (get(v, p[0]), p.drop_first());
    if p[0] == q[0] {
        assert(paths_apart(r, q.drop_first()));
        lemma_read_apart(g, r, a, q.drop_first());
        lemma_put_get(v, p, a);
    } else {
        assert(get(write_at(v, p, a), q[0]) == get(v, q[0]));
    }
}

/// Two puts at one step, each of a write of what is there.
proof fn lemma_put_put(v: Val, e: PE, x: Val, y: Val)
    requires e is Variant && v is Adt ==> x is Adt && y is Adt,
    ensures put(put(v, e, x), e, y) == put(v, e, y),
{
    match (v, e) {
        (Val::Tup(vs), PE::Field(i)) => { assert(pad(pad(vs, i + 1).update(i as int, x), i + 1).update(i as int, y) =~= pad(vs, i + 1).update(i as int, y)); },
        (Val::Adt(_, vs), PE::Field(i)) => { assert(pad(pad(vs, i + 1).update(i as int, x), i + 1).update(i as int, y) =~= pad(vs, i + 1).update(i as int, y)); },
        (Val::Arr(vs), PE::Index(i)) => if i < vs.len() { assert(vs.update(i as int, x).update(i as int, y) =~= vs.update(i as int, y)); },
        _ => {},
    }
}

proof fn lemma_put_swap(v: Val, e: PE, x: Val, d: PE, y: Val)
    requires e != d, !(e is Variant), !(d is Variant),
    ensures put(put(v, e, x), d, y) == put(put(v, d, y), e, x), get(put(v, e, x), d) == get(v, d),
{
    match (v, e, d) {
        (Val::Tup(vs), PE::Field(i), PE::Field(j)) => {
            assert(pad(pad(vs, i + 1).update(i as int, x), j + 1).update(j as int, y) =~= pad(pad(vs, j + 1).update(j as int, y), i + 1).update(i as int, x));
        },
        (Val::Adt(_, vs), PE::Field(i), PE::Field(j)) => {
            assert(pad(pad(vs, i + 1).update(i as int, x), j + 1).update(j as int, y) =~= pad(pad(vs, j + 1).update(j as int, y), i + 1).update(i as int, x));
        },
        (Val::Arr(vs), PE::Index(i), PE::Index(j)) => {
            if i < vs.len() && j < vs.len() { assert(vs.update(i as int, x).update(j as int, y) =~= vs.update(j as int, y).update(i as int, x)); }
        },
        _ => {},
    }
}

pub proof fn lemma_write_apart(v: Val, p: Seq<PE>, a: Val, q: Seq<PE>, w: Val)
    requires paths_apart(p, q),
    ensures write_at(write_at(v, p, a), q, w) == write_at(write_at(v, q, w), p, a),
    decreases p.len(),
{
    let e = p[0];
    let (g, r, s) = (get(v, e), p.drop_first(), q.drop_first());
    if e == q[0] {
        assert(paths_apart(r, s));
        lemma_write_apart(g, r, a, s, w);
        lemma_put_get(v, p, a);
        lemma_put_get(v, q, w);
        let (x, y) = (write_at(g, r, a), write_at(g, s, w));
        let (xy, yx) = (write_at(x, s, w), write_at(y, r, a));
        if e is Variant && v is Adt {
            assert(r[0] == p[1] && s[0] == q[1]);
            assert(x is Adt && y is Adt && xy is Adt && yx is Adt);
        }
        lemma_put_put(v, e, x, xy);
        lemma_put_put(v, e, y, yx);
    } else {
        lemma_put_swap(v, e, write_at(g, r, a), q[0], write_at(get(v, q[0]), s, w));
        lemma_put_swap(v, q[0], write_at(get(v, q[0]), s, w), e, write_at(g, r, a));
    }
}

// ------------------------------------------------------------------ renaming

/// The values of `vs` renamed.
pub open spec fn rsq(r: Ren, vs: Seq<Val>) -> Seq<Val> { Seq::new(vs.len(), |k: int| ren(r, vs[k])) }

/// `ren` of an aggregate renames its parts.
pub proof fn lemma_ren_agg(r: Ren, vs: Seq<Val>)
    ensures ren(r, Val::Tup(vs)) == Val::Tup(rsq(r, vs)), ren(r, Val::Arr(vs)) == Val::Arr(rsq(r, vs)),
        forall|d: nat| #[trigger] ren(r, Val::Adt(d, vs)) == Val::Adt(d, rsq(r, vs)),
{
    assert(ren(r, Val::Tup(vs))->Tup_0 =~= rsq(r, vs));
    assert(ren(r, Val::Arr(vs))->Arr_0 =~= rsq(r, vs));
    assert forall|d: nat| #[trigger] ren(r, Val::Adt(d, vs)) == Val::Adt(d, rsq(r, vs)) by { assert(ren(r, Val::Adt(d, vs))->Adt_1 =~= rsq(r, vs)); }
}

pub proof fn lemma_ren_get(r: Ren, v: Val, e: PE)
    ensures ren(r, get(v, e)) == get(ren(r, v), e),
{
    match v {
        Val::Tup(vs) => lemma_ren_agg(r, vs),
        Val::Adt(_, vs) => lemma_ren_agg(r, vs),
        Val::Arr(vs) => lemma_ren_agg(r, vs),
        _ => {},
    }
}

proof fn lemma_ren_put(r: Ren, v: Val, e: PE, w: Val)
    ensures ren(r, put(v, e, w)) == put(ren(r, v), e, ren(r, w)),
{
    let rw = ren(r, w);
    match v {
        Val::Tup(vs) => { lemma_ren_agg(r, vs); if let PE::Field(i) = e {
            let z = pad(vs, i + 1).update(i as int, w); lemma_ren_agg(r, z); assert(rsq(r, z) =~= pad(rsq(r, vs), i + 1).update(i as int, rw)); } },
        Val::Adt(_, vs) => { lemma_ren_agg(r, vs); match e {
            PE::Field(i) => { let z = pad(vs, i + 1).update(i as int, w); lemma_ren_agg(r, z); assert(rsq(r, z) =~= pad(rsq(r, vs), i + 1).update(i as int, rw)); },
            PE::Variant(_) => if let Val::Adt(_, ws) = w { lemma_ren_agg(r, ws); },
            _ => {},
        } },
        Val::Arr(vs) => { lemma_ren_agg(r, vs); if let PE::Index(i) = e { if i < vs.len() {
            let z = vs.update(i as int, w); lemma_ren_agg(r, z); assert(rsq(r, z) =~= rsq(r, vs).update(i as int, rw)); } } },
        _ => {},
    }
}

pub proof fn lemma_ren_read(r: Ren, v: Val, p: Seq<PE>)
    ensures ren(r, read_at(v, p)) == read_at(ren(r, v), p),
    decreases p.len(),
{
    if p.len() > 0 { lemma_ren_get(r, v, p[0]); lemma_ren_read(r, get(v, p[0]), p.drop_first()); }
}

pub proof fn lemma_ren_write(r: Ren, v: Val, p: Seq<PE>, w: Val)
    ensures ren(r, write_at(v, p, w)) == write_at(ren(r, v), p, ren(r, w)),
    decreases p.len(),
{
    if p.len() > 0 {
        lemma_ren_get(r, v, p[0]);
        lemma_ren_write(r, get(v, p[0]), p.drop_first(), w);
        lemma_ren_put(r, v, p[0], write_at(get(v, p[0]), p.drop_first(), w));
    }
}

pub proof fn lemma_ren_solid(r: Ren, v: Val, p: Seq<PE>)
    requires solid(v, p),
    ensures solid(ren(r, v), p),
    decreases p.len(),
{
    if p.len() > 0 {
        lemma_ren_get(r, v, p[0]);
        lemma_ren_solid(r, get(v, p[0]), p.drop_first());
        match v { Val::Tup(vs) => lemma_ren_agg(r, vs), Val::Adt(_, vs) => lemma_ren_agg(r, vs), Val::Arr(vs) => lemma_ren_agg(r, vs), _ => {} }
    }
}

/// A value with no `&mut` is its own renaming.
pub proof fn lemma_ren_mf(r: Ren, v: Val)
    requires mut_free(v),
    ensures ren(r, v) == v,
    decreases v,
{
    match v {
        Val::Tup(vs) => { assert forall|k: int| 0 <= k < vs.len() implies #[trigger] rsq(r, vs)[k] == vs[k] by { lemma_ren_mf(r, vs[k]); } assert(rsq(r, vs) =~= vs); lemma_ren_agg(r, vs); },
        Val::Adt(_, vs) => { assert forall|k: int| 0 <= k < vs.len() implies #[trigger] rsq(r, vs)[k] == vs[k] by { lemma_ren_mf(r, vs[k]); } assert(rsq(r, vs) =~= vs); lemma_ren_agg(r, vs); },
        Val::Arr(vs) => { assert forall|k: int| 0 <= k < vs.len() implies #[trigger] rsq(r, vs)[k] == vs[k] by { lemma_ren_mf(r, vs[k]); } assert(rsq(r, vs) =~= vs); lemma_ren_agg(r, vs); },
        Val::Shr(b) => lemma_ren_mf(r, *b),
        _ => {},
    }
}

/// Renamed twice.
proof fn lemma_ren_agg2(a: Ren, b: Ren, vs: Seq<Val>)
    ensures ren(b, ren(a, Val::Tup(vs))) == Val::Tup(rsq(b, rsq(a, vs))), ren(b, ren(a, Val::Arr(vs))) == Val::Arr(rsq(b, rsq(a, vs))),
        forall|d: nat| ren(b, #[trigger] ren(a, Val::Adt(d, vs))) == Val::Adt(d, rsq(b, rsq(a, vs))),
{
    lemma_ren_agg(a, vs);
    lemma_ren_agg(b, rsq(a, vs));
}

/// Every place `sg` names is in one of `k` slots.
pub open spec fn in_slots(sg: Seq<Option<Loc>>, k: nat) -> bool {
    forall|j: int| 0 <= j < sg.len() ==> (#[trigger] sg[j] matches Some(l) ==> (l.root matches Root::Slot(n) && n < k))
}

/// Into a callee's frame and back: a value of the caller's.
pub proof fn lemma_back_out(sg: Seq<Option<Loc>>, k: nat, nl: nat, v: Val)
    requires in_slots(sg, k),
    ensures ren(Ren::Back(k), ren(Ren::Out(k, nl), ren(Ren::Sub(sg, nl), v))) == ren(Ren::Sub(sg, nl), v),
    decreases v,
{
    let (s, o, b) = (Ren::Sub(sg, nl), Ren::Out(k, nl), Ren::Back(k));
    match v {
        Val::Tup(vs) => { lemma_ren_agg(s, vs); lemma_ren_agg2(o, b, rsq(s, vs));
            assert forall|j: int| 0 <= j < vs.len() implies #[trigger] rsq(b, rsq(o, rsq(s, vs)))[j] == rsq(s, vs)[j] by { lemma_back_out(sg, k, nl, vs[j]); }
            assert(rsq(b, rsq(o, rsq(s, vs))) =~= rsq(s, vs)); },
        Val::Adt(_, vs) => { lemma_ren_agg(s, vs); lemma_ren_agg2(o, b, rsq(s, vs));
            assert forall|j: int| 0 <= j < vs.len() implies #[trigger] rsq(b, rsq(o, rsq(s, vs)))[j] == rsq(s, vs)[j] by { lemma_back_out(sg, k, nl, vs[j]); }
            assert(rsq(b, rsq(o, rsq(s, vs))) =~= rsq(s, vs)); },
        Val::Arr(vs) => { lemma_ren_agg(s, vs); lemma_ren_agg2(o, b, rsq(s, vs));
            assert forall|j: int| 0 <= j < vs.len() implies #[trigger] rsq(b, rsq(o, rsq(s, vs)))[j] == rsq(s, vs)[j] by { lemma_back_out(sg, k, nl, vs[j]); }
            assert(rsq(b, rsq(o, rsq(s, vs))) =~= rsq(s, vs)); },
        Val::Shr(x) => lemma_back_out(sg, k, nl, *x),
        Val::Mut(l) => if mv(s, l) is Mut {
            let l1 = mv(s, l)->Mut_0;
            let l2 = mv(o, l1)->Mut_0;
            assert(l2.path == l1.path);
            match l1.root {
                Root::Local(x) => { assert(l2.root == Root::Slot(k + x)); },
                Root::Slot(n) => { assert(sg[l.root->Slot_0 as int] is Some); assert(n < k && l2 == l1); },
            }
        },
        _ => {},
    }
}

/// Into a callee's frame and back: a cell the caller itself was given (`Out(k0, n0)` made it one of its `k0 + n0` slots).
pub proof fn lemma_back_out2(k0: nat, n0: nat, nl: nat, v: Val)
    ensures ren(Ren::Back(k0 + n0), ren(Ren::Out(k0 + n0, nl), ren(Ren::Out(k0, n0), v))) == ren(Ren::Out(k0, n0), v),
    decreases v,
{
    let (s, o, b) = (Ren::Out(k0, n0), Ren::Out(k0 + n0, nl), Ren::Back(k0 + n0));
    match v {
        Val::Tup(vs) => { lemma_ren_agg(s, vs); lemma_ren_agg2(o, b, rsq(s, vs));
            assert forall|j: int| 0 <= j < vs.len() implies #[trigger] rsq(b, rsq(o, rsq(s, vs)))[j] == rsq(s, vs)[j] by { lemma_back_out2(k0, n0, nl, vs[j]); }
            assert(rsq(b, rsq(o, rsq(s, vs))) =~= rsq(s, vs)); },
        Val::Adt(_, vs) => { lemma_ren_agg(s, vs); lemma_ren_agg2(o, b, rsq(s, vs));
            assert forall|j: int| 0 <= j < vs.len() implies #[trigger] rsq(b, rsq(o, rsq(s, vs)))[j] == rsq(s, vs)[j] by { lemma_back_out2(k0, n0, nl, vs[j]); }
            assert(rsq(b, rsq(o, rsq(s, vs))) =~= rsq(s, vs)); },
        Val::Arr(vs) => { lemma_ren_agg(s, vs); lemma_ren_agg2(o, b, rsq(s, vs));
            assert forall|j: int| 0 <= j < vs.len() implies #[trigger] rsq(b, rsq(o, rsq(s, vs)))[j] == rsq(s, vs)[j] by { lemma_back_out2(k0, n0, nl, vs[j]); }
            assert(rsq(b, rsq(o, rsq(s, vs))) =~= rsq(s, vs)); },
        Val::Shr(x) => lemma_back_out2(k0, n0, nl, *x),
        _ => {},
    }
}

// ------------------------------------------------------------------ slots laid over the cells they stand for

/// Cells `bs` with `v` written where `o` says.
pub open spec fn put1(bs: Seq<Val>, o: Option<Loc>, v: Val) -> Seq<Val> {
    match o {
        Some(l) => match l.root { Root::Slot(k) => bs.update(k as int, write_at(bs[k as int], l.path, v)), _ => bs },
        None => bs,
    }
}

/// Cells `bs` with the first `n` values of `vs` written where `sg` says.
pub open spec fn lay(bs: Seq<Val>, sg: Seq<Option<Loc>>, vs: Seq<Val>, n: nat) -> Seq<Val>
    decreases n,
{
    if n == 0 { bs } else { put1(lay(bs, sg, vs, (n - 1) as nat), sg[n - 1], vs[n - 1]) }
}

/// The part of cells `bs` at `l`.
pub open spec fn at1(bs: Seq<Val>, l: Loc) -> Val { read_at(bs[l.root->Slot_0 as int], l.path) }

pub open spec fn solid1(bs: Seq<Val>, l: Loc) -> bool { l.root matches Root::Slot(k) && k < bs.len() && solid(bs[k as int], l.path) }

/// Each place `sg` names is a part some cell of `bs` has, and no two meet.
pub open spec fn good(bs: Seq<Val>, sg: Seq<Option<Loc>>) -> bool {
    &&& forall|j: int| 0 <= j < sg.len() ==> (#[trigger] sg[j] matches Some(l) ==> solid1(bs, l))
    &&& forall|i: int, j: int| 0 <= i < j < sg.len() ==> (#[trigger] sg[i] matches Some(a) ==> (#[trigger] sg[j] matches Some(c) ==> locs_apart(a, c)))
}

proof fn lemma_put1_same(bs: Seq<Val>, l: Loc, v: Val)
    requires solid1(bs, l),
    ensures at1(put1(bs, Some(l), v), l) == v, solid1(put1(bs, Some(l), v), l), put1(bs, Some(l), at1(bs, l)) == bs,
        forall|w: Val| #[trigger] put1(put1(bs, Some(l), v), Some(l), w) == put1(bs, Some(l), w),
{
    let k = l.root->Slot_0 as int;
    lemma_write_solid(bs[k], l.path, v);
    lemma_write_same(bs[k], l.path);
    assert(put1(bs, Some(l), at1(bs, l)) =~= bs);
    assert forall|w: Val| #[trigger] put1(put1(bs, Some(l), v), Some(l), w) == put1(bs, Some(l), w) by {
        lemma_write_twice(bs[k], l.path, v, w);
        assert(put1(put1(bs, Some(l), v), Some(l), w) =~= put1(bs, Some(l), w));
    }
}

proof fn lemma_put1_apart(bs: Seq<Val>, a: Loc, v: Val, l: Loc)
    requires solid1(bs, a), solid1(bs, l), locs_apart(a, l),
    ensures at1(put1(bs, Some(a), v), l) == at1(bs, l), solid1(put1(bs, Some(a), v), l),
        forall|w: Val| #[trigger] put1(put1(bs, Some(a), v), Some(l), w) == put1(put1(bs, Some(l), w), Some(a), v),
{
    let (i, k) = (a.root->Slot_0 as int, l.root->Slot_0 as int);
    if i == k { lemma_read_apart(bs[k], a.path, v, l.path); }
    assert forall|w: Val| #[trigger] put1(put1(bs, Some(a), v), Some(l), w) == put1(put1(bs, Some(l), w), Some(a), v) by {
        if i == k { lemma_write_apart(bs[k], a.path, v, l.path, w); }
        assert(put1(put1(bs, Some(a), v), Some(l), w) =~= put1(put1(bs, Some(l), w), Some(a), v));
    }
}

pub proof fn lemma_locs_sym(a: Loc, c: Loc)
    requires locs_apart(a, c),
    ensures locs_apart(c, a),
{
    if a.root == c.root { lemma_apart_sym(a.path, c.path); }
}

/// The laid cells: every place `sg` names is still there, and holds its value once it is written.
pub proof fn lemma_lay(bs: Seq<Val>, sg: Seq<Option<Loc>>, vs: Seq<Val>, n: nat)
    requires good(bs, sg), n <= sg.len(), sg.len() == vs.len(),
    ensures lay(bs, sg, vs, n).len() == bs.len(), good(lay(bs, sg, vs, n), sg),
        forall|j: int| 0 <= j < n ==> (#[trigger] sg[j] matches Some(l) ==> at1(lay(bs, sg, vs, n), l) == vs[j]),
    decreases n,
{
    if n > 0 {
        lemma_lay(bs, sg, vs, (n - 1) as nat);
        let r = lay(bs, sg, vs, (n - 1) as nat);
        if let Some(a) = sg[n - 1] {
            lemma_put1_same(r, a, vs[n - 1]);
            assert forall|j: int| 0 <= j < sg.len() && j != n - 1 implies (#[trigger] sg[j] matches Some(l) ==>
                at1(put1(r, Some(a), vs[n - 1]), l) == at1(r, l) && solid1(put1(r, Some(a), vs[n - 1]), l)) by {
                if let Some(l) = sg[j] { if j < n - 1 { lemma_locs_sym(l, a); } lemma_put1_apart(r, a, vs[n - 1], l); }
            }
        }
    }
}

/// One value changed.
pub proof fn lemma_lay_upd(bs: Seq<Val>, sg: Seq<Option<Loc>>, vs: Seq<Val>, n: nat, j: int, v: Val)
    requires good(bs, sg), n <= sg.len(), sg.len() == vs.len(), 0 <= j < sg.len(),
    ensures lay(bs, sg, vs.update(j, v), n) == (if j < n { put1(lay(bs, sg, vs, n), sg[j], v) } else { lay(bs, sg, vs, n) }),
    decreases n,
{
    if n > 0 {
        let p = (n - 1) as nat;
        lemma_lay_upd(bs, sg, vs, p, j, v);
        lemma_lay(bs, sg, vs, p);
        let r = lay(bs, sg, vs, p);
        if j == p { if let Some(l) = sg[j] { lemma_put1_same(r, l, vs[j]); } }
        else if j < p { if let Some(l) = sg[j] { if let Some(a) = sg[p as int] { lemma_put1_apart(r, l, v, a); } } }
    }
}

/// Laying down what is there changes nothing.
pub proof fn lemma_lay_id(bs: Seq<Val>, sg: Seq<Option<Loc>>, vs: Seq<Val>, n: nat)
    requires good(bs, sg), n <= sg.len(), sg.len() == vs.len(), forall|j: int| 0 <= j < n ==> (#[trigger] sg[j] matches Some(l) ==> vs[j] == at1(bs, l)),
    ensures lay(bs, sg, vs, n) == bs,
    decreases n,
{
    if n > 0 {
        lemma_lay_id(bs, sg, vs, (n - 1) as nat);
        if let Some(l) = sg[n - 1] { lemma_put1_same(bs, l, vs[n - 1]); }
    }
}

pub proof fn lemma_lay_ren(r: Ren, bs: Seq<Val>, sg: Seq<Option<Loc>>, vs: Seq<Val>, n: nat)
    requires good(bs, sg), n <= sg.len(), sg.len() == vs.len(),
    ensures rsq(r, lay(bs, sg, vs, n)) == lay(rsq(r, bs), sg, rsq(r, vs), n),
    decreases n,
{
    if n > 0 {
        let p = (n - 1) as nat;
        lemma_lay_ren(r, bs, sg, vs, p);
        lemma_lay(bs, sg, vs, p);
        let x = lay(bs, sg, vs, p);
        if let Some(l) = sg[p as int] {
            let k = l.root->Slot_0 as int;
            lemma_ren_write(r, x[k], l.path, vs[p as int]);
            assert(rsq(r, put1(x, Some(l), vs[p as int])) =~= put1(rsq(r, x), Some(l), ren(r, vs[p as int])));
        }
    }
}

pub proof fn lemma_good_ren(r: Ren, bs: Seq<Val>, sg: Seq<Option<Loc>>)
    requires good(bs, sg),
    ensures good(rsq(r, bs), sg),
{
    assert forall|j: int| 0 <= j < sg.len() implies (#[trigger] sg[j] matches Some(l) ==> solid1(rsq(r, bs), l)) by {
        if let Some(l) = sg[j] { lemma_ren_solid(r, bs[l.root->Slot_0 as int], l.path); }
    }
}

// ------------------------------------------------------------------ constants hold no `&mut`

proof fn lemma_uls_mf(m: MirCrate, ts: Seq<Ty>, fuel: nat, n: nat, clos: bool)
    ensures unit_likes(m, ts, fuel, n, clos) matches Some((vs, _)) ==> forall|i: int| 0 <= i < vs.len() ==> mut_free(#[trigger] vs[i]),
    decreases fuel, n,
{
    if n > 0 && n <= ts.len() { lemma_uls_mf(m, ts, fuel, (n - 1) as nat, clos); lemma_ul_mf(m, ts[n - 1], fuel, clos); }
}

proof fn lemma_ul_mf(m: MirCrate, t: Ty, fuel: nat, clos: bool)
    ensures unit_like(m, t, fuel, clos) matches Some((v, _)) ==> mut_free(v),
    decreases fuel, 0nat,
{
    if fuel > 0 {
        let f = (fuel - 1) as nat;
        match rigid(m, t) {
            Some(RigidTy::Tuple(ts)) => lemma_uls_mf(m, ts@, f, ts@.len(), clos),
            Some(RigidTy::Adt(_, _)) => if let Some(a) = adt_row(m, t) { if a.variants@.len() == 1 {
                lemma_uls_mf(m, a.variants@[0].fields@, f, a.variants@[0].fields@.len(), clos); } },
            Some(RigidTy::Array(e, _)) => lemma_ul_mf(m, e, f, clos),
            _ => {},
        }
    }
}

pub proof fn lemma_ul_val_mf(m: MirCrate, t: Ty)
    ensures mut_free(ul_val(m, t)),
{
    lemma_ul_mf(m, t, tfuel(m), true);
}

proof fn lemma_dec_fields_mf(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, a: Allocation, base: nat, fuel: nat, n: nat)
    ensures dec_fields(m, ts, os, a, base, fuel, n) matches Some((vs, _)) ==> forall|i: int| 0 <= i < vs.len() ==> mut_free(#[trigger] vs[i]),
    decreases fuel, 1nat, n,
{
    if n > 0 && n <= ts.len() && n <= os.len() {
        lemma_dec_fields_mf(m, ts, os, a, base, fuel, (n - 1) as nat);
        lemma_dec_mf(m, ts[n - 1], a, (base + os[n - 1].num_bits / 8) as nat, fuel);
    }
}

proof fn lemma_dec_elems_mf(m: MirCrate, e: Ty, stride: nat, a: Allocation, base: nat, fuel: nat, n: nat)
    ensures dec_elems(m, e, stride, a, base, fuel, n) matches Some((vs, _)) ==> forall|i: int| 0 <= i < vs.len() ==> mut_free(#[trigger] vs[i]),
    decreases fuel, 1nat, n,
{
    if n > 0 {
        lemma_dec_elems_mf(m, e, stride, a, base, fuel, (n - 1) as nat);
        lemma_dec_mf(m, e, a, (base + (n - 1) * stride) as nat, fuel);
    }
}

/// `v`, if any, holds no `&mut`.
pub open spec fn omf(v: Option<(Val, nat)>) -> bool { v matches Some((x, _)) ==> mut_free(x) }

proof fn lemma_dec_tuple_mf(m: MirCrate, t: Ty, ts: Seq<Ty>, a: Allocation, off: nat, fuel: nat)
    ensures omf(dec_tuple(m, t, ts, a, off, fuel)),
    decreases fuel, 2nat, 0nat,
{
    if let Some(l) = layout(m, t) { if let Some(o) = offs_of(l.fields) { lemma_dec_fields_mf(m, ts, o, a, off, fuel, ts.len()); } }
}

proof fn lemma_dec_array_mf(m: MirCrate, t: Ty, e: Ty, c: TyConstId, a: Allocation, off: nat, fuel: nat)
    ensures omf(dec_array(m, t, e, c, a, off, fuel)),
    decreases fuel, 2nat, 0nat,
{
    if let (Some(n), Some(l)) = (const_usize(m, c), layout(m, t)) {
        if let FieldsShape::Array { stride, count: _ } = l.fields { lemma_dec_elems_mf(m, e, stride.num_bits as nat / 8, a, off, fuel, n as nat); }
    }
}

proof fn lemma_dec_adt_mf(m: MirCrate, t: Ty, a: Allocation, off: nat, fuel: nat)
    ensures omf(dec_adt(m, t, a, off, fuel)),
    decreases fuel, 2nat, 0nat,
{
    if let (Some(row), Some(l)) = (adt_row(m, t), layout(m, t)) {
        if let Some((k, o)) = adt_sel(row, l, a, off) {
            if k < row.variants@.len() { lemma_dec_fields_mf(m, row.variants@[k as int].fields@, o, a, off, fuel, o.len()); }
        }
    }
}

proof fn lemma_dec_ref_mf(m: MirCrate, p: Ty, a: Allocation, off: nat, fuel: nat)
    ensures omf(dec_ref(m, p, a, off, fuel)),
    decreases fuel, 2nat, 0nat,
{
    lemma_ul_mf(m, p, tfuel(m), true);
    assert(omf(dec_zst_ref(m, p)));
    if let (Some(id), Some(addr)) = (prov_at(a, off), le(a, off, 8)) { if let Some(a2) = alloc_mem(m, id) { lemma_dec_mf(m, p, a2, addr, fuel); } }
}

pub proof fn lemma_dec_mf(m: MirCrate, t: Ty, a: Allocation, off: nat, fuel: nat)
    ensures omf(dec(m, t, a, off, fuel)),
    decreases fuel, 0nat, 0nat,
{
    if fuel > 0 {
        let f = (fuel - 1) as nat;
        match rigid(m, t) {
            Some(RigidTy::Pat(base, _)) => lemma_dec_mf(m, base, a, off, f),
            Some(RigidTy::Tuple(ts)) => lemma_dec_tuple_mf(m, t, ts@, a, off, f),
            Some(RigidTy::Array(e, c)) => lemma_dec_array_mf(m, t, e, c.id, a, off, f),
            Some(RigidTy::Adt(_, _)) => lemma_dec_adt_mf(m, t, a, off, f),
            Some(RigidTy::Ref(_, p, Mutability::Not)) => lemma_dec_ref_mf(m, p, a, off, f),
            _ => {},
        }
    }
}

pub proof fn lemma_const_mf(m: MirCrate, c: ConstOperand)
    ensures const_val(m, c) matches Some((v, _)) ==> mut_free(v),
{
    if let ConstantKind::Allocated(a) = c.const_.kind { lemma_dec_mf(m, c.const_.ty, a, 0, dfuel(m)); }
    lemma_ul_val_mf(m, c.const_.ty);
}

} // verus!

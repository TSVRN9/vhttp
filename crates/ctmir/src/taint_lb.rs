//! Labels: what of a value may differ between two runs (docs/areas/cl-taintsem.md). A label is a node of a finite graph
//! (`Lt`), so a recursive type has a finite label: `Pub` (equal in both runs), `Sec` (equal shapes, the integers may differ),
//! or the labels of a value's parts. `la` is the agreement of two values under a label, `ptv` that every `&mut` in a value
//! points where its label says, and `S`, a set of pairs closed under `cp_ok`, the copies that keep both (`lemma_cp_la`,
//! `lemma_cp_ptv`): up in the labels, except below a `&mut`, whose pointee's label is the location's own.
//!
//! A part the label does not have is `Pub` (id 0), so a value of another shape than its label's must be equal in both runs.
//! No value is taken to have its type.
#[cfg(verus_keep_ghost)]
use crate::sem::mut_free;
#[cfg(verus_keep_ghost)]
use ctcore::ct::shape_eq;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{get, nth, pad, put, read_at, write_at, PE};
use ctcore::sem::{Loc, Root, Val};
use vstd::prelude::*;

verus! {

/// A node of the label graph. `Rec(fs)`: a tuple, a struct or one variant's value, field `k` labelled `fs[k]`. `Enum(vs)`: an
/// enum's value, variant `d` labelled `vs[d]` (a `Rec`). `Arr`: every element. `Shr`, `Mut`: the pointee.
pub enum Ln { Pub, Sec, Rec(Vec<u32>), Enum(Vec<u32>), Arr(u32), Shr(u32), Mut(u32) }

pub type Lt = Seq<Ln>;

/// Label `a`'s node; an id past the graph's end is `Pub`.
pub open spec fn nd(t: Lt, a: u32) -> Ln { if a < t.len() { t[a as int] } else { Ln::Pub } }

pub open spec fn lat(xs: Seq<u32>, k: nat) -> u32 { if k < xs.len() { xs[k as int] } else { 0 } }

/// Field `k` of a node that is no enum's.
pub open spec fn fl1(t: Lt, a: u32, k: nat) -> u32 {
    match nd(t, a) { Ln::Rec(fs) => lat(fs@, k), Ln::Sec | Ln::Pub => a, _ => 0 }
}

/// Field `k` of a value in variant `d`.
pub open spec fn fl(t: Lt, a: u32, d: nat, k: nat) -> u32 {
    match nd(t, a) { Ln::Enum(vs) => fl1(t, lat(vs@, d), k), _ => fl1(t, a, k) }
}

pub open spec fn el(t: Lt, a: u32) -> u32 { match nd(t, a) { Ln::Arr(e) => e, Ln::Sec | Ln::Pub => a, _ => 0 } }

pub open spec fn dl(t: Lt, a: u32) -> u32 { match nd(t, a) { Ln::Shr(p) => p, Ln::Mut(p) => p, Ln::Sec | Ln::Pub => a, _ => 0 } }

pub open spec fn is_sec(t: Lt, a: u32) -> bool { nd(t, a) is Sec }

pub open spec fn is_enum(t: Lt, a: u32) -> bool { nd(t, a) is Enum }

/// The label of the part `e` of a value labelled `a`.
pub open spec fn child(t: Lt, a: u32, e: PE) -> u32 {
    match e {
        PE::Field(i) => fl1(t, a, i),
        PE::Index(_) => el(t, a),
        PE::Variant(k) => match nd(t, a) {
            Ln::Enum(vs) => if is_enum(t, lat(vs@, k)) { 0 } else { lat(vs@, k) },
            Ln::Rec(_) | Ln::Sec | Ln::Pub => a,
            _ => 0,
        },
    }
}

/// The label at the end of a path.
pub open spec fn lpath(t: Lt, a: u32, p: Seq<PE>) -> u32
    decreases p.len(),
{
    if p.len() == 0 { a } else { lpath(t, child(t, a, p[0]), p.drop_first()) }
}

/// The path names a variant before it reads a field of an enum's label.
pub open spec fn pok(t: Lt, a: u32, p: Seq<PE>) -> bool
    decreases p.len(),
{
    p.len() == 0 || (!(p[0] is Field && is_enum(t, a)) && pok(t, child(t, a, p[0]), p.drop_first()))
}

/// The path ends in no variant: a write there replaces a whole value.
pub open spec fn pend(p: Seq<PE>) -> bool { p.len() == 0 || !(p.last() is Variant) }

/// Every variant the path names is the one stored there.
pub open spec fn live(v: Val, p: Seq<PE>) -> bool
    decreases p.len(),
{
    p.len() == 0 || ((p[0] matches PE::Variant(k) ==> (v matches Val::Adt(d, _) ==> d == k)) && live(get(v, p[0]), p.drop_first()))
}

// ------------------------------------------------------------------ agreement

/// `x` and `y` agree under label `a`: one shape, and equal integers wherever the label is not `Sec`.
pub open spec fn la(t: Lt, a: u32, x: Val, y: Val) -> bool
    decreases x,
{
    match (x, y) {
        (Val::Int(n), Val::Int(k)) => is_sec(t, a) || n == k,
        (Val::Tup(xs), Val::Tup(ys)) => xs.len() == ys.len() && forall|k: int| 0 <= k < xs.len() ==> la(t, fl(t, a, 0, k as nat), #[trigger] xs[k], ys[k]),
        (Val::Adt(d, xs), Val::Adt(e, ys)) => d == e && xs.len() == ys.len()
            && forall|k: int| 0 <= k < xs.len() ==> la(t, fl(t, a, d, k as nat), #[trigger] xs[k], ys[k]),
        (Val::Arr(xs), Val::Arr(ys)) => xs.len() == ys.len() && forall|k: int| 0 <= k < xs.len() ==> la(t, el(t, a), #[trigger] xs[k], ys[k]),
        (Val::Shr(p), Val::Shr(q)) => la(t, dl(t, a), *p, *q),
        (Val::Mut(l), Val::Mut(k)) => l == k,
        (Val::Unit, Val::Unit) => true,
        _ => false,
    }
}

pub proof fn lemma_la_refl(t: Lt, a: u32, x: Val)
    ensures la(t, a, x, x),
    decreases x,
{
    match x {
        Val::Tup(xs) => { assert forall|k: int| 0 <= k < xs.len() implies la(t, fl(t, a, 0, k as nat), #[trigger] xs[k], xs[k]) by { lemma_la_refl(t, fl(t, a, 0, k as nat), xs[k]); } },
        Val::Adt(d, xs) => { assert forall|k: int| 0 <= k < xs.len() implies la(t, fl(t, a, d, k as nat), #[trigger] xs[k], xs[k]) by { lemma_la_refl(t, fl(t, a, d, k as nat), xs[k]); } },
        Val::Arr(xs) => { assert forall|k: int| 0 <= k < xs.len() implies la(t, el(t, a), #[trigger] xs[k], xs[k]) by { lemma_la_refl(t, el(t, a), xs[k]); } },
        Val::Shr(p) => lemma_la_refl(t, dl(t, a), *p),
        _ => {},
    }
}

/// The graph's node 0 is `Pub`.
pub open spec fn lt_wf(t: Lt) -> bool { nd(t, 0) is Pub }

// ------------------------------------------------------------------ the labels of a frame's cells

/// A frame's labels: one for each local and each slot.
pub ghost struct Sg { pub locals: Seq<u32>, pub slots: Seq<u32> }

pub open spec fn root_in(g: Sg, r: Root) -> bool { match r { Root::Local(x) => x < g.locals.len(), Root::Slot(j) => j < g.slots.len() } }

pub open spec fn root_lb(g: Sg, r: Root) -> u32 { match r { Root::Local(x) => lat(g.locals, x), Root::Slot(j) => lat(g.slots, j) } }

/// Location `l` is a cell's part, labelled `p`.
pub open spec fn loc_lb(t: Lt, g: Sg, l: Loc, p: u32) -> bool {
    root_in(g, l.root) && pok(t, root_lb(g, l.root), l.path) && pend(l.path) && lpath(t, root_lb(g, l.root), l.path) == p
}

/// Every `&mut` in `v` stands under a `Mut` label, that of the location it points to.
pub open spec fn ptv(t: Lt, g: Sg, a: u32, v: Val) -> bool
    decreases v,
{
    match v {
        Val::Mut(l) => nd(t, a) matches Ln::Mut(p) && loc_lb(t, g, l, p),
        Val::Tup(vs) => forall|k: int| 0 <= k < vs.len() ==> ptv(t, g, fl(t, a, 0, k as nat), #[trigger] vs[k]),
        Val::Adt(d, vs) => forall|k: int| 0 <= k < vs.len() ==> ptv(t, g, fl(t, a, d, k as nat), #[trigger] vs[k]),
        Val::Arr(vs) => forall|k: int| 0 <= k < vs.len() ==> ptv(t, g, el(t, a), #[trigger] vs[k]),
        Val::Shr(b) => ptv(t, g, dl(t, a), *b),
        _ => true,
    }
}

/// A value with no `&mut` meets every label.
pub proof fn lemma_ptv_free(t: Lt, g: Sg, a: u32, v: Val)
    requires mut_free(v),
    ensures ptv(t, g, a, v),
    decreases v,
{
    match v {
        Val::Tup(vs) => { assert forall|k: int| 0 <= k < vs.len() implies ptv(t, g, fl(t, a, 0, k as nat), #[trigger] vs[k]) by { lemma_ptv_free(t, g, fl(t, a, 0, k as nat), vs[k]); } },
        Val::Adt(d, vs) => { assert forall|k: int| 0 <= k < vs.len() implies ptv(t, g, fl(t, a, d, k as nat), #[trigger] vs[k]) by { lemma_ptv_free(t, g, fl(t, a, d, k as nat), vs[k]); } },
        Val::Arr(vs) => { assert forall|k: int| 0 <= k < vs.len() implies ptv(t, g, el(t, a), #[trigger] vs[k]) by { lemma_ptv_free(t, g, el(t, a), vs[k]); } },
        Val::Shr(b) => lemma_ptv_free(t, g, dl(t, a), *b),
        _ => {},
    }
}

/// Under `Pub` or `Sec` no value holds a `&mut`.
pub proof fn lemma_ptv_leaf(t: Lt, g: Sg, a: u32, v: Val)
    requires lt_wf(t), nd(t, a) is Pub || is_sec(t, a), ptv(t, g, a, v),
    ensures mut_free(v),
    decreases v,
{
    match v {
        Val::Tup(vs) => { assert forall|k: int| 0 <= k < vs.len() implies mut_free(#[trigger] vs[k]) by { lemma_ptv_leaf(t, g, fl(t, a, 0, k as nat), vs[k]); } },
        Val::Adt(d, vs) => { assert forall|k: int| 0 <= k < vs.len() implies mut_free(#[trigger] vs[k]) by { lemma_ptv_leaf(t, g, fl(t, a, d, k as nat), vs[k]); } },
        Val::Arr(vs) => { assert forall|k: int| 0 <= k < vs.len() implies mut_free(#[trigger] vs[k]) by { lemma_ptv_leaf(t, g, el(t, a), vs[k]); } },
        Val::Shr(b) => lemma_ptv_leaf(t, g, dl(t, a), *b),
        _ => {},
    }
}

// ------------------------------------------------------------------ copies

/// The pairs of labels a certificate claims a value may be copied across.
pub type Sr = spec_fn(u32, u32) -> bool;

/// `a == b`, `a` is `Pub`, or the pair is claimed.
pub open spec fn cp(t: Lt, s: Sr, a: u32, b: u32) -> bool { a == b || nd(t, a) is Pub || s(a, b) }

pub open spec fn all_sub(t: Lt, s: Sr, xs: Seq<u32>, b: u32) -> bool { forall|k: int| 0 <= k < xs.len() ==> cp(t, s, #[trigger] xs[k], b) }

pub open spec fn each_sub(t: Lt, s: Sr, xs: Seq<u32>, ys: Seq<u32>) -> bool {
    xs.len() <= ys.len() && forall|k: int| 0 <= k < xs.len() ==> cp(t, s, #[trigger] xs[k], ys[k])
}

/// Every part of a value labelled `a` may be copied to label `b`, a leaf.
pub open spec fn flat(t: Lt, s: Sr, a: u32, b: u32) -> bool {
    match nd(t, a) {
        Ln::Pub => true,
        Ln::Sec => is_sec(t, b),
        Ln::Rec(fs) => all_sub(t, s, fs@, b),
        Ln::Enum(vs) => all_sub(t, s, vs@, b),
        Ln::Arr(e) => cp(t, s, e, b),
        Ln::Shr(p) => cp(t, s, p, b),
        Ln::Mut(_) => false,
    }
}

/// The rule a claimed pair meets: its parts are pairs, and a `&mut`'s pointee keeps its label.
pub open spec fn cp_ok(t: Lt, s: Sr, a: u32, b: u32) -> bool {
    match (nd(t, a), nd(t, b)) {
        (Ln::Pub, _) => true,
        (_, Ln::Pub) => flat(t, s, a, b),
        (_, Ln::Sec) => flat(t, s, a, b),
        (Ln::Rec(fs), Ln::Rec(gs)) => each_sub(t, s, fs@, gs@),
        (Ln::Enum(vs), Ln::Enum(ws)) => each_sub(t, s, vs@, ws@) && forall|k: int| 0 <= k < vs@.len() ==> !is_enum(t, #[trigger] vs@[k]) && !is_enum(t, ws@[k]),
        (Ln::Arr(e), Ln::Arr(f)) => cp(t, s, e, f),
        (Ln::Shr(p), Ln::Shr(q)) => cp(t, s, p, q),
        (Ln::Mut(p), Ln::Mut(q)) => p == q,
        _ => false,
    }
}

pub open spec fn cp_closed(t: Lt, s: Sr) -> bool { lt_wf(t) && forall|a: u32, b: u32| #[trigger] s(a, b) ==> cp_ok(t, s, a, b) }

/// A leaf `b` holds what `a`'s parts may be copied to.
proof fn lemma_flat_fl1(t: Lt, s: Sr, a: u32, b: u32, k: nat)
    requires cp_closed(t, s), cp(t, s, a, b), nd(t, b) is Pub || is_sec(t, b), !is_enum(t, a),
    ensures cp(t, s, fl1(t, a, k), fl1(t, b, k)),
{
}

proof fn lemma_cp_fl1(t: Lt, s: Sr, a: u32, b: u32, k: nat)
    requires cp_closed(t, s), cp(t, s, a, b), !is_enum(t, a), !is_enum(t, b),
    ensures cp(t, s, fl1(t, a, k), fl1(t, b, k)),
{
    if nd(t, b) is Pub || is_sec(t, b) { lemma_flat_fl1(t, s, a, b, k); }
}

pub proof fn lemma_cp_parts(t: Lt, s: Sr, a: u32, b: u32)
    requires cp_closed(t, s), cp(t, s, a, b),
    ensures
        forall|d: nat, k: nat| cp(t, s, #[trigger] fl(t, a, d, k), fl(t, b, d, k)),
        cp(t, s, el(t, a), el(t, b)),
        cp(t, s, dl(t, a), dl(t, b)),
        is_sec(t, a) ==> is_sec(t, b),
{
    assert forall|d: nat, k: nat| cp(t, s, #[trigger] fl(t, a, d, k), fl(t, b, d, k)) by {
        match (nd(t, a), nd(t, b)) {
            (Ln::Enum(vs), Ln::Enum(ws)) => if a != b && d < vs@.len() { lemma_cp_fl1(t, s, vs@[d as int], ws@[d as int], k); },
            (Ln::Enum(vs), _) => if d < vs@.len() {
                let c = vs@[d as int];
                assert(cp(t, s, c, b));
                if !is_enum(t, c) { lemma_flat_fl1(t, s, c, b, k); }
            },
            (_, Ln::Enum(_)) => {},
            _ => lemma_cp_fl1(t, s, a, b, k),
        }
    }
}

pub proof fn lemma_cp_la(t: Lt, s: Sr, a: u32, b: u32, x: Val, y: Val)
    requires cp_closed(t, s), cp(t, s, a, b), la(t, a, x, y),
    ensures la(t, b, x, y),
    decreases x,
{
    lemma_cp_parts(t, s, a, b);
    match (x, y) {
        (Val::Tup(xs), Val::Tup(ys)) => { assert forall|k: int| 0 <= k < xs.len() implies la(t, fl(t, b, 0, k as nat), #[trigger] xs[k], ys[k]) by { lemma_cp_la(t, s, fl(t, a, 0, k as nat), fl(t, b, 0, k as nat), xs[k], ys[k]); } },
        (Val::Adt(d, xs), Val::Adt(_, ys)) => { assert forall|k: int| 0 <= k < xs.len() implies la(t, fl(t, b, d, k as nat), #[trigger] xs[k], ys[k]) by { lemma_cp_la(t, s, fl(t, a, d, k as nat), fl(t, b, d, k as nat), xs[k], ys[k]); } },
        (Val::Arr(xs), Val::Arr(ys)) => { assert forall|k: int| 0 <= k < xs.len() implies la(t, el(t, b), #[trigger] xs[k], ys[k]) by { lemma_cp_la(t, s, el(t, a), el(t, b), xs[k], ys[k]); } },
        (Val::Shr(p), Val::Shr(q)) => lemma_cp_la(t, s, dl(t, a), dl(t, b), *p, *q),
        _ => {},
    }
}

pub proof fn lemma_cp_ptv(t: Lt, s: Sr, g: Sg, a: u32, b: u32, x: Val)
    requires cp_closed(t, s), cp(t, s, a, b), ptv(t, g, a, x),
    ensures ptv(t, g, b, x),
    decreases x,
{
    lemma_cp_parts(t, s, a, b);
    match x {
        Val::Tup(xs) => { assert forall|k: int| 0 <= k < xs.len() implies ptv(t, g, fl(t, b, 0, k as nat), #[trigger] xs[k]) by { lemma_cp_ptv(t, s, g, fl(t, a, 0, k as nat), fl(t, b, 0, k as nat), xs[k]); } },
        Val::Adt(d, xs) => { assert forall|k: int| 0 <= k < xs.len() implies ptv(t, g, fl(t, b, d, k as nat), #[trigger] xs[k]) by { lemma_cp_ptv(t, s, g, fl(t, a, d, k as nat), fl(t, b, d, k as nat), xs[k]); } },
        Val::Arr(xs) => { assert forall|k: int| 0 <= k < xs.len() implies ptv(t, g, el(t, b), #[trigger] xs[k]) by { lemma_cp_ptv(t, s, g, el(t, a), el(t, b), xs[k]); } },
        Val::Shr(p) => lemma_cp_ptv(t, s, g, dl(t, a), dl(t, b), *p),
        _ => {},
    }
}

// ------------------------------------------------------------------ parts and writes

/// One projection keeps agreement and pointers.
pub proof fn lemma_get(t: Lt, g: Sg, a: u32, x: Val, y: Val, e: PE)
    requires lt_wf(t), la(t, a, x, y), ptv(t, g, a, x), !(e is Field && is_enum(t, a)), e matches PE::Variant(k) ==> (x matches Val::Adt(d, _) ==> d == k),
    ensures la(t, child(t, a, e), get(x, e), get(y, e)), ptv(t, g, child(t, a, e), get(x, e)),
{
    if let (PE::Variant(k), Val::Adt(d, xs)) = (e, x) {
        let c = child(t, a, e);
        assert forall|i: nat| #[trigger] fl(t, c, k, i) == fl(t, a, k, i) by {}
    }
}

proof fn lemma_put_field(t: Lt, g: Sg, a: u32, d: nat, xs: Seq<Val>, ys: Seq<Val>, i: nat, u: Val, w: Val)
    requires
        xs.len() == ys.len(), la(t, fl(t, a, d, i), u, w), ptv(t, g, fl(t, a, d, i), u),
        forall|k: int| 0 <= k < xs.len() ==> la(t, fl(t, a, d, k as nat), #[trigger] xs[k], ys[k]) && ptv(t, g, fl(t, a, d, k as nat), xs[k]),
    ensures ({
        let (p, q) = (pad(xs, i + 1).update(i as int, u), pad(ys, i + 1).update(i as int, w));
        p.len() == q.len() && forall|k: int| 0 <= k < p.len() ==> la(t, fl(t, a, d, k as nat), #[trigger] p[k], q[k]) && ptv(t, g, fl(t, a, d, k as nat), p[k])
    }),
{
    let (p, q) = (pad(xs, i + 1).update(i as int, u), pad(ys, i + 1).update(i as int, w));
    assert forall|k: int| 0 <= k < p.len() implies la(t, fl(t, a, d, k as nat), #[trigger] p[k], q[k]) && ptv(t, g, fl(t, a, d, k as nat), p[k]) by {
        if k != i && k < xs.len() { let _ = xs[k]; }
    }
}

/// A write of a part keeps them; a variant's write must keep the variant.
pub proof fn lemma_put(t: Lt, g: Sg, a: u32, x: Val, y: Val, e: PE, u: Val, w: Val)
    requires
        lt_wf(t), la(t, a, x, y), ptv(t, g, a, x), !(e is Field && is_enum(t, a)), la(t, child(t, a, e), u, w), ptv(t, g, child(t, a, e), u),
        e matches PE::Variant(k) ==> (x matches Val::Adt(d, _) ==> d == k && (u matches Val::Adt(j, _) ==> j == k)),
    ensures la(t, a, put(x, e, u), put(y, e, w)), ptv(t, g, a, put(x, e, u)),
{
    match (e, x, y) {
        (PE::Variant(k), Val::Adt(d, xs), _) => {
            let c = child(t, a, e);
            assert forall|i: nat| #[trigger] fl(t, c, k, i) == fl(t, a, k, i) by {}
        },
        (PE::Field(i), Val::Tup(xs), Val::Tup(ys)) => lemma_put_field(t, g, a, 0, xs, ys, i, u, w),
        (PE::Field(i), Val::Adt(d, xs), Val::Adt(_, ys)) => lemma_put_field(t, g, a, d, xs, ys, i, u, w),
        (PE::Index(i), Val::Arr(xs), Val::Arr(ys)) => if i < xs.len() {
            assert forall|k: int| 0 <= k < xs.len() implies la(t, el(t, a), #[trigger] xs.update(i as int, u)[k], ys.update(i as int, w)[k])
                && ptv(t, g, el(t, a), xs.update(i as int, u)[k]) by { let _ = xs[k]; }
        },
        _ => {},
    }
}

/// The part at the end of a path.
pub proof fn lemma_read(t: Lt, g: Sg, a: u32, x: Val, y: Val, p: Seq<PE>)
    requires lt_wf(t), la(t, a, x, y), ptv(t, g, a, x), pok(t, a, p), live(x, p),
    ensures la(t, lpath(t, a, p), read_at(x, p), read_at(y, p)), ptv(t, g, lpath(t, a, p), read_at(x, p)),
    decreases p.len(),
{
    if p.len() > 0 {
        lemma_get(t, g, a, x, y, p[0]);
        lemma_read(t, g, child(t, a, p[0]), get(x, p[0]), get(y, p[0]), p.drop_first());
    }
}

/// A write past a variant's first part keeps the variant.
proof fn lemma_write_var(v: Val, p: Seq<PE>, w: Val)
    requires p.len() > 0,
    ensures v matches Val::Adt(d, _) ==> (write_at(v, p, w) matches Val::Adt(j, _) && j == d),
{
}

pub proof fn lemma_write(t: Lt, g: Sg, a: u32, x: Val, y: Val, p: Seq<PE>, u: Val, w: Val)
    requires
        lt_wf(t), la(t, a, x, y), ptv(t, g, a, x), pok(t, a, p), pend(p), live(x, p),
        la(t, lpath(t, a, p), u, w), ptv(t, g, lpath(t, a, p), u),
    ensures la(t, a, write_at(x, p, u), write_at(y, p, w)), ptv(t, g, a, write_at(x, p, u)),
    decreases p.len(),
{
    if p.len() > 0 {
        let (e, q) = (p[0], p.drop_first());
        lemma_get(t, g, a, x, y, e);
        if q.len() > 0 {
            assert(q.last() == p.last());
            lemma_write_var(get(x, e), q, u);
        }
        lemma_write(t, g, child(t, a, e), get(x, e), get(y, e), q, u, w);
        lemma_put(t, g, a, x, y, e, write_at(get(x, e), q, u), write_at(get(y, e), q, w));
    }
}

/// A path's end, one step longer.
pub proof fn lemma_path_push(t: Lt, a: u32, p: Seq<PE>, e: PE)
    ensures
        lpath(t, a, p.push(e)) == child(t, lpath(t, a, p), e),
        pok(t, a, p.push(e)) == (pok(t, a, p) && !(e is Field && is_enum(t, lpath(t, a, p)))),
    decreases p.len(),
{
    let q = p.push(e);
    if p.len() == 0 {
        assert(q.drop_first() =~= p);
        assert(lpath(t, child(t, a, e), q.drop_first()) == child(t, a, e));
        assert(pok(t, child(t, a, e), q.drop_first()));
    } else {
        assert(q[0] == p[0] && q.drop_first() =~= p.drop_first().push(e));
        lemma_path_push(t, child(t, a, p[0]), p.drop_first(), e);
    }
}

pub proof fn lemma_live_push(v: Val, p: Seq<PE>, e: PE)
    ensures live(v, p.push(e)) == (live(v, p) && (e matches PE::Variant(k) ==> (read_at(v, p) matches Val::Adt(d, _) ==> d == k))),
    decreases p.len(),
{
    let q = p.push(e);
    if p.len() == 0 {
        assert(q.drop_first() =~= p);
        assert(live(get(v, e), q.drop_first()));
    } else {
        assert(q[0] == p[0] && q.drop_first() =~= p.drop_first().push(e));
        lemma_live_push(get(v, p[0]), p.drop_first(), e);
    }
}

} // verus!

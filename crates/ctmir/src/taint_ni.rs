//! The secret-reach check's theorem over `sem` (carryover sc-ct-taint-sem): closed tables and clean flows give equal
//! leakage traces for runs that differ only in the sources. `taint_ni` below is the statement; it is NOT proved here yet
//! (a spec fn claims nothing: the row stays open until a proof fn ensures it).
//!
//! **The runs** are `taint_nr::nrun`'s: `sem`'s, with one memory for all frames, so that a `&mut` in a struct is followed;
//! which runs it leaves out (`None`), `ni_run` says nothing about, and that file's header lists. `taint_lk`
//! ties the unobserved ones to `sem::mir_run`, under a premise on the run that nothing checks yet (`taint_lk::run_sol`).
//! The two do not compose yet: this theorem speaks of observed worlds, that link of the unobserved one, and no lemma ties an
//! observed run to the unobserved one (the row's point (f)).
//!
//! **The claim** (`ni_run`): two such runs of a followed fn, from frames that agree by the tables (`agree`), have equal
//! traces, or traces that first differ at two different releases (`ctcore::ct::diverge`, as `pipeline::ct_out`).
//!
//! **What it assumes beside the tables** (`sem_sites`, `pubs_free`, `lens_ok`, `anns_ok`), each a static test over the dump that no check makes
//! yet:
//! - `leaf_site`: `sem` runs a std-model fn (`std_model`) as a leaf by its row, and the reach analyses the body the dump
//!   holds for it, which nothing ties to the row: at a call of one, the arguments its row leaks are public and the
//!   destination takes what its row returns;
//! - `tick_site`: a call of `byteq`'s marked `tick` emits `Tick(k)`: `k` is public (`ct::ok_term`'s rule for a root);
//! - `pubs_free`: a `public` node's type holds no `&mut`: its release is all it stands for, and no other local aliases it;
//! - `lens_ok`: a `length` entry's struct is a `Vec`, or a type `sem` has no value of;
//! - `anns_ok`: a `Field` projection's type annotation is the field's type (`sem` never reads it, the kind tables do).
#[cfg(verus_keep_ghost)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::policy::*;
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[cfg(verus_keep_ghost)]
use crate::taint::{analysed, any_t, follows, idx_locals, in_t, len_struct, lfree, op_locals, place_locals, pub_node, t_closed, term_flow_ok, verdict, TPol};
#[cfg(verus_keep_ghost)]
use crate::taint_acc::a_closed;
#[cfg(verus_keep_ghost)]
use crate::taint_kind::{k_closed, kb, km, kown, KTabs};
#[cfg(verus_keep_ghost)]
use crate::taint_nr::*;
#[cfg(verus_keep_ghost)]
use crate::taint_org::g_closed;
#[cfg(verus_keep_ghost)]
use crate::typed::{field_ty, lemma_extend};
#[cfg(verus_keep_ghost)]
use ctcore::ct::diverge;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{get, read_at, Event, Frame, Loc, Root, Val, PE};
#[cfg(verus_keep_ghost)]
use ctcore::syntax::{IntTy as CTy, Mark as CMark};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ agreement by the tables

/// What the tables let differ in a value of a tainted local: `o` its integers that are no bool, and `o` with `a` (the accept
/// bit) its bools; `g` the variants in its own storage; `k` the variants behind its pointers.
pub ghost struct Own { pub o: bool, pub a: bool, pub g: bool, pub k: bool }

/// Behind a pointer (a `Shr`, a `Vec`'s elements, a slot) every integer may differ.
pub open spec fn deep(k: bool) -> Own { Own { o: true, a: true, g: k, k } }

/// The bits of fn `i`'s local `l`. A tag in its own storage is read as secret when an own bit is set beside the tag bit
/// (`taint_kind::kdisc`).
pub open spec fn own_of(t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, l: nat) -> Own {
    let k = kb(t, kt.k, i, l);
    Own { o: kb(t, kt.o, i, l), a: kb(t, at, i, l), g: k && (kb(t, kt.o, i, l) || kb(t, kt.p, i, l)), k }
}

/// **Two values of a tainted local**: one shape (lengths, variants, pointers), except the variants `w` lets differ, and equal
/// in the integers `w` holds public.
pub open spec fn own_eq(m: MirCrate, ty: Option<Ty>, w: Own, x: Val, y: Val) -> bool
    decreases x,
{
    match (x, y) {
        (Val::Int(p), Val::Int(q)) => p == q || (w.o && (w.a || !(ty matches Some(t) && int_ty(m, strip_pat(m, t)) == Some(CTy::Bool)))),
        (Val::Tup(xs), Val::Tup(ys)) => xs.len() == ys.len() && forall|k: int| 0 <= k < xs.len() ==> own_eq(m, part_ty(m, ty, x, k as nat), w, #[trigger] xs[k], ys[k]),
        (Val::Adt(d, xs), Val::Adt(e, ys)) => if d == e {
            xs.len() == ys.len() && forall|k: int| 0 <= k < xs.len() ==> own_eq(m, part_ty(m, ty, x, k as nat), w, #[trigger] xs[k], ys[k])
        } else { w.g && mut_free(x) && mut_free(y) },
        (Val::Arr(xs), Val::Arr(ys)) => {
            let v = if ty matches Some(t) && vec_elem(m, t) is None { w } else { deep(w.k) };
            xs.len() == ys.len() && forall|k: int| 0 <= k < xs.len() ==> own_eq(m, part_ty(m, ty, x, k as nat), v, #[trigger] xs[k], ys[k])
        },
        (Val::Shr(a), Val::Shr(c)) => own_eq(m, part_ty(m, ty, x, 0), deep(w.k), *a, *c),
        (Val::Mut(a), Val::Mut(c)) => a == c,
        (Val::Unit, Val::Unit) => true,
        _ => false,
    }
}

/// Fn `i`'s local `l` in two frames: equal when untainted, else as its bits say.
pub open spec fn loc_agree(m: MirCrate, b: Body, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, l: nat, x: Val, y: Val) -> bool {
    if in_t(t, i as int, l as int) { own_eq(m, Some(b.locals@[l as int].ty), own_of(t, kt, at, i, l), x, y) } else { x == y }
}

/// What a cell of the frames below may hold: a secret, and a secret variant.
pub type Lab = (bool, bool);

/// The label of root `r` of a frame of fn `i` whose slots have labels `sl`.
pub open spec fn rlab(t: Seq<Seq<bool>>, kt: KTabs, i: nat, sl: Seq<Lab>, r: Root) -> Lab {
    match r {
        Root::Local(x) => (in_t(t, i as int, x as int), kb(t, kt.k, i, x)),
        Root::Slot(k) => if k < sl.len() { sl[k as int] } else { (false, false) },
    }
}

/// `v` holds a `&mut` into root `r`.
pub open spec fn has_root(v: Val, r: Root) -> bool { exists|l: Loc| l.root == r && #[trigger] has_loc(v, l) }

/// `v` leads to root `r` by at most `n` `&mut`s.
pub open spec fn reach(fr: Frame, v: Val, r: Root, n: nat) -> bool
    decreases n,
{
    n > 0 && (has_root(v, r) || exists|q: Root| #[trigger] has_root(v, q) && root_val(fr, q) is Some && reach(fr, root_val(fr, q)->Some_0, r, (n - 1) as nat))
}

/// **Two frames of fn `i`, whose slots have labels `sl`, agree by the tables**: every local does; a slot does by its label;
/// and a local leads to no secret, and to no secret variant, that its own bits do not show.
pub open spec fn agree(m: MirCrate, b: Body, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, sl: Seq<Lab>, f1: Frame, f2: Frame) -> bool {
    &&& f1.locals.len() == b.locals@.len() && f2.locals.len() == b.locals@.len() && f1.slots.len() == sl.len() && f2.slots.len() == sl.len()
    &&& forall|l: int| #![trigger f1.locals[l]] #![trigger f2.locals[l]] 0 <= l < f1.locals.len() ==> loc_agree(m, b, t, kt, at, i, l as nat, f1.locals[l], f2.locals[l])
    &&& forall|k: int| #![trigger f1.slots[k]] #![trigger f2.slots[k]] 0 <= k < sl.len()
        ==> if sl[k].0 { own_eq(m, None, deep(sl[k].1), f1.slots[k], f2.slots[k]) } else { f1.slots[k] == f2.slots[k] }
    &&& forall|l: int, r: Root, n: nat| 0 <= l < f1.locals.len() && #[trigger] reach(f1, f1.locals[l], r, n) ==> {
        &&& rlab(t, kt, i, sl, r).0 ==> in_t(t, i as int, l)
        &&& rlab(t, kt, i, sl, r).1 ==> kb(t, kt.k, i, l as nat)
    }
}

/// What a tainted local of fn `i` leads to is tainted: a slot's label says so, and a local (that is not `public`) has the
/// own bits and the accept bit, since any byte may be written through the pointer; and so for the tag bit.
pub open spec fn back(m: MirCrate, tp: TPol, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, sl: Seq<Lab>, f: Frame) -> bool {
    forall|l: int, r: Root, n: nat| 0 <= l < f.locals.len() && #[trigger] reach(f, f.locals[l], r, n) ==> match r {
        Root::Local(x) => pub_node(m, tp, i, x) || x >= f.locals.len() || {
            &&& in_t(t, i as int, l) ==> in_t(t, i as int, x as int) && km(t, kt.o, i, x) && km(t, at, i, x)
            &&& kb(t, kt.k, i, l as nat) ==> kb(t, kt.k, i, x)
        },
        Root::Slot(k) => k >= sl.len() || ((in_t(t, i as int, l) ==> sl[k as int].0) && (kb(t, kt.k, i, l as nat) ==> sl[k as int].1)),
    }
}

// ------------------------------------------------------------------ the static tests no check makes yet

/// At a call of std-model fn `f`: no argument its row leaks (an index, a range, a size, `from_elem`'s element) or cuts a
/// length by has an own byte that may be secret, and the destination takes what the row returns of its arguments.
pub open spec fn leaf_site(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, f: StdFn, args: Seq<Operand>, dest: Place) -> bool {
    let pb = |k: int| k < args.len() ==> !kown(m, tp, b, t, kt, i, args[k]);
    let d = dest.local as nat;
    &&& match f {
        StdFn::VecWithCapacity => pb(0),
        StdFn::VecFromElem => pb(0) && pb(1),
        StdFn::VecTruncate | StdFn::VecSet | StdFn::VecIndex => pb(1),
        StdFn::SliceSubrange => pb(1) && pb(2),
        _ => true,
    }
    &&& (f is VecAsSlice || f is ArrayAsSlice || f is VecIndex || f is SliceSubrange || f is SliceToVec || f is Wrapping)
        && (exists|k: int| 0 <= k < args.len() && any_t(t, i, op_locals(#[trigger] args[k]))) && !pub_node(m, tp, i, d) ==> in_t(t, i as int, d as int)
    &&& (f is VecPush || f is VecExtendFromSlice || f is VecSet) && (exists|k: int| 0 <= k < args.len() && any_t(t, i, op_locals(#[trigger] args[k])))
        ==> args.len() > 0 && forall|q: int| 0 <= q < op_locals(args[0]).len() && !pub_node(m, tp, i, #[trigger] op_locals(args[0])[q])
            && !lfree(m, b, op_locals(args[0])[q]) ==> in_t(t, i as int, op_locals(args[0])[q] as int)
    &&& f is Wrapping && (exists|k: int| 0 <= k < args.len() && kown(m, tp, b, t, kt, i, #[trigger] args[k])) ==> km(t, kt.o, i, d)
}

/// A call of the marked `tick`: its amount, which its `Tick` event shows, is public.
pub open spec fn tick_site(m: MirCrate, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, j: nat, args: Seq<Operand>) -> bool {
    key_mark(m.insts@[j as int]) is Tick && args.len() > 1 ==> !kown(m, tp, b, t, kt, i, args[1])
}

pub open spec fn call_site(m: MirCrate, pol: Policy, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, tk: TerminatorKind) -> bool {
    match tk {
        TerminatorKind::Call { func, args, destination, .. } => match callee_of(m, func) {
            Some((j, g)) => if is_leaf(m, cpol(pol), m.insts@[j as int].key@, g) {
                std_model(m, m.insts@[j as int].key@, g) matches Some(f) ==> leaf_site(m, tp, b, t, kt, i, f, args@, destination)
            } else { tick_site(m, tp, b, t, kt, i, j, args@) },
            None => true,
        },
        _ => true,
    }
}

/// Every call of an analysed fn passes `call_site`.
pub open spec fn sem_sites(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, kt: KTabs) -> bool {
    forall|i: nat, bb: int| i < m.insts@.len() && analysed(m, pol, i) && 0 <= bb < inst_body(m, i)->Some_0.blocks@.len()
        ==> call_site(m, pol, tp, inst_body(m, i)->Some_0, t, kt, i, #[trigger] inst_body(m, i)->Some_0.blocks@[bb].terminator.kind)
}

/// Every struct a `length` entry names is one whose values `sem` holds as an `Arr` (a `Vec`) or has none of (`RawVecInner`,
/// which holds a raw pointer): so equal shapes are equal lengths, and `sem` reads no length field.
pub open spec fn lens_ok(m: MirCrate, tp: TPol) -> bool {
    forall|ty: Ty| #[trigger] adt_row(m, ty) matches Some(a) && a.kind is Struct && len_struct(tp, a.name@)
        ==> vec_elem(m, ty) is Some || !ty_free(m, ty, tfuel(m), true)
}

/// The type of a followed fn's `public` node holds no `&mut` (`lfree`).
pub open spec fn pubs_free(m: MirCrate, pol: Policy, tp: TPol) -> bool {
    forall|i: nat, l: nat| #[trigger] pub_node(m, tp, i, l) && follows(m, pol, tp, i) ==> lfree(m, inst_body(m, i)->Some_0, l)
}

/// Along the first `n` projections of `ps` from type `t`, each `Field`'s annotation is the field's type.
pub open spec fn ann_along(m: MirCrate, t: Ty, ps: Seq<ProjectionElem>, n: nat) -> bool
    decreases n,
{
    if n == 0 { true } else {
        ann_along(m, t, ps, (n - 1) as nat) && match ps[n - 1] {
            ProjectionElem::Field(f, ft) => {
                let var = if n >= 2 { match ps[n - 2] { ProjectionElem::Downcast(k) => Some(k as nat), _ => None } } else { None };
                match tys_along(m, t, ps, (n - 1) as nat) { Some(u) => field_ty(m, u, var, f as nat) == Some(ft), None => false }
            },
            _ => true,
        }
    }
}

pub open spec fn ann_ok(m: MirCrate, b: Body, p: Place) -> bool {
    p.local < b.locals@.len() && ann_along(m, b.locals@[p.local as int].ty, p.projection@, p.projection@.len())
}

pub open spec fn op_ann(m: MirCrate, b: Body, o: Operand) -> bool { match o { Operand::Copy(p) => ann_ok(m, b, p), Operand::Move(p) => ann_ok(m, b, p), _ => true } }

pub open spec fn rv_ann(m: MirCrate, b: Body, rv: Rvalue) -> bool {
    match rv {
        Rvalue::AddressOf(_, p) => ann_ok(m, b, p),
        Rvalue::CopyForDeref(p) => ann_ok(m, b, p),
        Rvalue::Discriminant(p) => ann_ok(m, b, p),
        Rvalue::Len(p) => ann_ok(m, b, p),
        Rvalue::Ref(_, _, p) => ann_ok(m, b, p),
        Rvalue::Reborrow(_, _, p) => ann_ok(m, b, p),
        Rvalue::Aggregate(_, os) => forall|k: int| 0 <= k < os@.len() ==> op_ann(m, b, #[trigger] os@[k]),
        Rvalue::BinaryOp(_, x, y) => op_ann(m, b, x) && op_ann(m, b, y),
        Rvalue::CheckedBinaryOp(_, x, y) => op_ann(m, b, x) && op_ann(m, b, y),
        Rvalue::Cast(_, o, _) => op_ann(m, b, o),
        Rvalue::Repeat(o, _) => op_ann(m, b, o),
        Rvalue::UnaryOp(_, o) => op_ann(m, b, o),
        Rvalue::Use(o, _) => op_ann(m, b, o),
        _ => true,
    }
}

/// Body `b`'s field annotations are its fields' types.
pub open spec fn anns_ok(m: MirCrate, b: Body) -> bool {
    &&& forall|bb: int, k: int| 0 <= bb < b.blocks@.len() && 0 <= k < b.blocks@[bb].statements@.len()
        ==> match (#[trigger] b.blocks@[bb].statements@[k]).kind { StatementKind::Assign(p, rv) => ann_ok(m, b, p) && rv_ann(m, b, rv), _ => true }
    &&& forall|bb: int| 0 <= bb < b.blocks@.len() ==> match (#[trigger] b.blocks@[bb]).terminator.kind {
        TerminatorKind::SwitchInt { discr, .. } => op_ann(m, b, discr),
        TerminatorKind::Assert { cond, .. } => op_ann(m, b, cond),
        TerminatorKind::Drop { place, .. } => ann_ok(m, b, place),
        TerminatorKind::Call { args, destination, .. } => ann_ok(m, b, destination) && forall|k: int| 0 <= k < args@.len() ==> op_ann(m, b, #[trigger] args@[k]),
        _ => true,
    }
}

// ------------------------------------------------------------------ rules proved: untainted reads, branches, asserts

/// What a part of `v` holds, `v` does.
proof fn lemma_read_has(v: Val, p: Seq<PE>, l: Loc)
    requires has_loc(read_at(v, p), l),
    ensures has_loc(v, l),
    decreases p.len(),
{
    if p.len() > 0 {
        lemma_read_has(get(v, p[0]), p.drop_first(), l);
        match (v, p[0]) {
            (Val::Tup(vs), PE::Field(i)) => { if i < vs.len() { assert(has_loc(vs[i as int], l)); } },
            (Val::Adt(_, vs), PE::Field(i)) => { if i < vs.len() { assert(has_loc(vs[i as int], l)); } },
            (Val::Arr(vs), PE::Index(i)) => { if i < vs.len() { assert(has_loc(vs[i as int], l)); } },
            (Val::Adt(_, vs), PE::Variant(d)) => {
                let k = choose|k: int| 0 <= k < vs.len() && has_loc(#[trigger] vs[k], l);
                assert(has_loc(vs[k], l));
            },
            _ => {},
        }
    }
}

/// Root `q` and all its cell leads to hold no secret.
spec fn clean(t: Seq<Seq<bool>>, kt: KTabs, i: nat, sl: Seq<Lab>, fr: Frame, q: Root) -> bool {
    !rlab(t, kt, i, sl, q).0 && (root_val(fr, q) matches Some(u) ==> forall|r: Root, n: nat| #[trigger] reach(fr, u, r, n) ==> !rlab(t, kt, i, sl, r).0)
}

proof fn lemma_reach_in(fr: Frame, v: Val, q: Root, r: Root, n: nat)
    requires has_root(v, q), root_val(fr, q) is Some, reach(fr, root_val(fr, q)->Some_0, r, n),
    ensures reach(fr, v, r, n + 1),
{
    let k = (n + 1) as nat;
    assert((k - 1) as nat == n);
    assert(reach(fr, root_val(fr, q)->Some_0, r, (k - 1) as nat));
    assert(reach(fr, v, r, k));
}

/// A clean root's cell is one value in frames that agree, and a `&mut` it holds leads to a clean root.
proof fn lemma_clean(m: MirCrate, b: Body, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, sl: Seq<Lab>, f1: Frame, f2: Frame, l: Loc)
    requires agree(m, b, t, kt, at, i, sl, f1, f2), clean(t, kt, i, sl, f1, l.root),
    ensures load(f1, l) == load(f2, l), load(f1, l) matches Some(Val::Mut(q)) ==> clean(t, kt, i, sl, f1, q.root),
{
    match l.root {
        Root::Local(x) => if x < f1.locals.len() { assert(loc_agree(m, b, t, kt, at, i, x, f1.locals[x as int], f2.locals[x as int])); },
        Root::Slot(k) => if k < sl.len() { assert(!sl[k as int].0); assert(f1.slots[k as int] == f2.slots[k as int]); },
    }
    if let Some(Val::Mut(q)) = load(f1, l) {
        let u = root_val(f1, l.root)->Some_0;
        lemma_read_has(u, l.path, q);
        assert(has_root(u, q.root));
        assert(reach(f1, u, q.root, 1));
        if let Some(z) = root_val(f1, q.root) {
            assert forall|r: Root, n: nat| #[trigger] reach(f1, z, r, n) implies !rlab(t, kt, i, sl, r).0 by {
                lemma_reach_in(f1, u, q.root, r, n);
            }
        }
    }
}

/// A place none of whose locals is tainted evaluates alike in frames that agree: to one location (or snapshot), which
/// holds equal values, with equal events; every location on the way is clean.
proof fn lemma_places(m: MirCrate, b: Body, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, sl: Seq<Lab>, f1: Frame, f2: Frame, p: Place, n: nat)
    requires agree(m, b, t, kt, at, i, sl, f1, f2), !any_t(t, i, place_locals(p)), n <= p.projection@.len(),
    ensures ({
        let base = PRes::At(Loc { root: Root::Local(p.local as nat), path: seq![] });
        let r = places(f1, base, p.projection@, n);
        &&& r == places(f2, base, p.projection@, n)
        &&& r matches Some((q, _)) ==> pres_val(f1, q) == pres_val(f2, q) && (q is At ==> clean(t, kt, i, sl, f1, q->At_0.root))
    }),
    decreases n,
{
    let l = p.local as nat;
    let base = PRes::At(Loc { root: Root::Local(l), path: seq![] });
    assert(place_locals(p)[0] == l);
    assert(!in_t(t, i as int, l as int));
    if n == 0 {
        assert(clean(t, kt, i, sl, f1, Root::Local(l)));
        lemma_clean(m, b, t, kt, at, i, sl, f1, f2, base->At_0);
    } else {
        lemma_places(m, b, t, kt, at, i, sl, f1, f2, p, (n - 1) as nat);
        let e = p.projection@[n - 1];
        if let Some((q, _)) = places(f1, base, p.projection@, (n - 1) as nat) {
            if let Some(cur) = pres_val(f1, q) {
                match e {
                    ProjectionElem::Deref => {
                        if let Val::Mut(l2) = cur { if q is At {
                            lemma_clean(m, b, t, kt, at, i, sl, f1, f2, q->At_0);
                            lemma_clean(m, b, t, kt, at, i, sl, f1, f2, l2);
                        } }
                    },
                    ProjectionElem::Index(x) => {
                        lemma_idx_in(p.projection@, n - 1);
                        let k = choose|k: int| 0 <= k < idx_locals(p.projection@).len() && idx_locals(p.projection@)[k] == x as nat;
                        assert(place_locals(p)[k + 1] == x as nat);
                        assert(!in_t(t, i as int, x as int));
                        if (x as int) < f1.locals.len() { assert(loc_agree(m, b, t, kt, at, i, x as nat, f1.locals[x as int], f2.locals[x as int])); }
                    },
                    _ => {},
                }
                if let Some((q2, _)) = proj_step(f1, q, e) {
                    if !(e is Deref) {
                        let pe = choose|pe: PE| q2 == extend(q, pe);
                        lemma_extend(f1, q, pe);
                        lemma_extend(f2, q, pe);
                    }
                }
            }
        }
    }
}

proof fn lemma_idx_in(ps: Seq<ProjectionElem>, j: int)
    requires 0 <= j < ps.len(), ps[j] is Index,
    ensures exists|k: int| 0 <= k < idx_locals(ps).len() && #[trigger] idx_locals(ps)[k] == ps[j]->Index_0 as nat,
    decreases ps.len(),
{
    let (a, z) = (idx_locals(ps.drop_last()), idx_locals(ps));
    if j == ps.len() - 1 { assert(z[a.len() as int] == ps[j]->Index_0 as nat); } else {
        assert(ps.drop_last()[j] == ps[j]);
        lemma_idx_in(ps.drop_last(), j);
        let k = choose|k: int| 0 <= k < a.len() && #[trigger] a[k] == ps[j]->Index_0 as nat;
        assert(z[k] == a[k]);
    }
}

/// An operand none of whose locals is tainted has one value and equal events.
proof fn lemma_op_same(m: MirCrate, b: Body, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, sl: Seq<Lab>, f1: Frame, f2: Frame, o: Operand)
    requires agree(m, b, t, kt, at, i, sl, f1, f2), !any_t(t, i, op_locals(o)),
    ensures eval_op(m, f1, o) == eval_op(m, f2, o),
{
    match o {
        Operand::Copy(p) => lemma_places(m, b, t, kt, at, i, sl, f1, f2, p, p.projection@.len()),
        Operand::Move(p) => lemma_places(m, b, t, kt, at, i, sl, f1, f2, p, p.projection@.len()),
        _ => {},
    }
}

/// **The rule of a jump, a branch, an assert and a return**, its test untainted (`taint::term_flow_ok`): from frames that
/// agree, two runs take one step to one block with one trace, and the frames still agree. The other half of
/// `taint_kind::kterm_flow_ok`, a tainted test whose own bytes are public by kind, is open (carryover sc-ct-taint-sem).
pub proof fn lemma_branch(w1: World, w2: World, m: MirCrate, pol: Policy, tp: TPol, b: Body, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, sl: Seq<Lab>,
    f1: Frame, f2: Frame, tk: TerminatorKind, fuel: nat)
    requires agree(m, b, t, kt, at, i, sl, f1, f2), term_flow_ok(t, i, tk),
        tk is Goto || tk is SwitchInt || tk is Assert || tk is Return,
        nterm(w1, m, pol, tp, i, b, tk, f1, fuel) is Some, nterm(w2, m, pol, tp, i, b, tk, f2, fuel) is Some,
    ensures ({
        let (x, y) = (nterm(w1, m, pol, tp, i, b, tk, f1, fuel)->Some_0, nterm(w2, m, pol, tp, i, b, tk, f2, fuel)->Some_0);
        x.0 == y.0 && x.2 == y.2 && x.1 == f1 && y.1 == f2
    }),
{
    match tk {
        TerminatorKind::SwitchInt { discr, .. } => lemma_op_same(m, b, t, kt, at, i, sl, f1, f2, discr),
        TerminatorKind::Assert { cond, .. } => lemma_op_same(m, b, t, kt, at, i, sl, f1, f2, cond),
        _ => {},
    }
}

// ------------------------------------------------------------------ the theorem's statement

/// Completed runs `x` and `y` of fn `i`: equal traces and final frames that agree, or traces that
/// first differ at two different releases.
pub open spec fn ni_out(m: MirCrate, b: Body, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, sl: Seq<Lab>, x: (Frame, Seq<Event>), y: (Frame, Seq<Event>)) -> bool {
    (x.1 == y.1 && agree(m, b, t, kt, at, i, sl, x.0, y.0)) || diverge(x.1, y.1)
}

/// **Noninterference of fn `i`**: completed runs in two worlds, from entry frames that agree by the tables, leak the same. The
/// cells of the frames below may hold secrets anywhere (`sl`), and must be labelled so where a tainted parameter leads (`back`):
/// the run may write one there.
pub open spec fn ni_run(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>, i: nat) -> bool {
    let b = inst_body(m, i)->Some_0;
    forall|w1: World, w2: World, sl: Seq<Lab>, f1: Frame, f2: Frame, fuel: nat|
        #![trigger nrun(w1, m, pol, tp, i, f1, fuel), nrun(w2, m, pol, tp, i, f2, fuel), sl.len()]
        worlds(w1, w2) && agree(m, b, t, kt, at, i, sl, f1, f2) && back(m, tp, t, kt, at, i, sl, f1)
            && nrun(w1, m, pol, tp, i, f1, fuel) is Some && nrun(w2, m, pol, tp, i, f2, fuel) is Some
            ==> ni_out(m, b, t, kt, at, i, sl, nrun(w1, m, pol, tp, i, f1, fuel)->Some_0, nrun(w2, m, pol, tp, i, f2, fuel)->Some_0)
}

/// The tables are closed (`taint_wit`'s conjuncts), the verdict passes, and so do the static tests no check makes yet.
pub open spec fn taint_ok(m: MirCrate, pol: Policy, tp: TPol, rt: Seq<(Seq<u8>, Seq<bool>)>, t: Seq<Seq<bool>>, o: Seq<bool>, h: Seq<bool>,
    g: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>) -> bool
{
    t_closed(m, pol, tp, t, o, h) && g_closed(m, tp, g) && k_closed(m, pol, tp, t, o, kt) && a_closed(m, pol, tp, t, o, kt, at)
        && verdict(m, pol, tp, rt, t, o, h, g, kt, at) && sem_sites(m, pol, tp, t, kt) && pubs_free(m, pol, tp) && lens_ok(m, tp)
        && (forall|i: nat| i < m.insts@.len() && #[trigger] follows(m, pol, tp, i) ==> anns_ok(m, inst_body(m, i)->Some_0))
}

/// **The theorem of the secret-reach check** (the statement; its proof is carryover sc-ct-taint-sem): over a dump that is
/// `taint_ok`, every fn the reach follows is noninterferent.
pub open spec fn taint_ni(m: MirCrate, pol: Policy, tp: TPol, rt: Seq<(Seq<u8>, Seq<bool>)>, t: Seq<Seq<bool>>, o: Seq<bool>, h: Seq<bool>,
    g: Seq<Seq<bool>>, kt: KTabs, at: Seq<Seq<bool>>) -> bool
{
    taint_ok(m, pol, tp, rt, t, o, h, g, kt, at) ==> forall|i: nat| i < m.insts@.len() && #[trigger] follows(m, pol, tp, i) ==> ni_run(m, pol, tp, t, kt, at, i)
}

} // verus!

//! No undefined behaviour behind rustc's guards: facts about a frame (`Fact`) that a guard establishes, the condition on a
//! typed body that every operation which can be UB (`ub::run_ub`) stands under its guard (`guarded`), and the proof that a
//! run of such a body, from well-typed arguments, meets none (`theorem_guarded`).
//!
//! The guards are the ones rustc emits: `Assert(Lt(i, len))` before an index, `len` a `PtrMetadata` of the same reference
//! or an array's constant length; `Assert(!Eq(y, 0))` before an unsigned `/` or `%`; `SwitchInt(Discriminant(p))` before a
//! read of `p`'s fields as a variant, its `otherwise` edge, to `Unreachable`, dead when the branches name every
//! discriminant. `guard_x` checks them. Nothing here is trusted.
#[allow(unused_imports)]
use crate::mir::*;
#[allow(unused_imports)]
use crate::sem::*;
#[cfg(verus_keep_ghost)]
use crate::sim_entry::wt_args;
#[cfg(verus_keep_ghost)]
use crate::typed::*;
#[cfg(verus_keep_ghost)]
use crate::typed_loc::*;
#[cfg(verus_keep_ghost)]
use crate::ub::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{get, read_at, Frame, Val, PE};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ facts

/// A step from a value to a part of it: through a `&`, to a field, to a variant.
#[derive(Clone, Copy)]
pub enum St { D, F(usize), V(usize) }

/// A local's integer, or a constant.
#[derive(Clone, Copy)]
pub enum Atom { L(usize), C(u128) }

pub enum Fact {
    /// The value at `path` of local `l` is not of a variant other than `k`.
    Var { l: usize, path: Vec<St>, k: usize },
    /// Local `n` is the length of the array or slice at `path` of local `l`.
    Len { n: usize, l: usize, path: Vec<St> },
    /// Local `d` is the discriminant of the value, of type `t`, at `path` of local `l`.
    Dis { d: usize, l: usize, path: Vec<St>, t: Ty },
    /// Local `c` is 1 only if `i < n`.
    CLt { c: usize, i: Atom, n: Atom },
    /// Local `c` is 0 only if local `x` is not.
    CZ { c: usize, x: usize },
    Lt { i: Atom, n: Atom },
    Nz { x: usize },
    /// Local `n` is the length of the slice behind the `&mut` parameter `l`.
    Param { n: usize, l: usize },
}

/// The part of `v` after the first `n` steps of `path` (`Unit` where there is none).
pub open spec fn walk(v: Val, path: Seq<St>, n: nat) -> Val
    decreases n,
{
    if n == 0 || n > path.len() { v } else {
        let w = walk(v, path, (n - 1) as nat);
        match path[n - 1] {
            St::D => match w { Val::Shr(b) => *b, _ => Val::Unit },
            St::F(i) => get(w, PE::Field(i as nat)),
            St::V(k) => get(w, PE::Variant(k as nat)),
        }
    }
}

pub open spec fn part(fr: Frame, l: usize, path: Seq<St>) -> Val { walk(fr.locals[l as int], path, path.len()) }

pub open spec fn aval(fr: Frame, a: Atom) -> Option<u128> {
    match a {
        Atom::L(x) => if x < fr.locals.len() { int_arg(fr.locals[x as int]) } else { None },
        Atom::C(n) => Some(n),
    }
}

pub open spec fn less(fr: Frame, i: Atom, n: Atom) -> bool { aval(fr, i) matches Some(a) && (aval(fr, n) matches Some(c) && a < c) }

pub open spec fn nonzero(fr: Frame, y: Atom) -> bool { aval(fr, y) matches Some(a) && a != 0 }

/// Variant `k` of `a` has discriminant `x`.
pub open spec fn discr_at(a: Adt, k: int, x: u128) -> bool { 0 <= k < a.variants@.len() && a.variants@[k].discr == Some(x) }

/// `v`'s variant, if it stores one, is `k`.
pub open spec fn is_var(v: Val, k: int) -> bool { v matches Val::Adt(j, _) ==> j == k }

/// `f` holds of `fr`, a frame of `b`.
pub open spec fn says(m: MirCrate, b: Body, f: Fact, fr: Frame) -> bool {
    match f {
        Fact::Var { l, path, k } => l < fr.locals.len() && is_var(part(fr, l, path@), k as int),
        Fact::Len { n, l, path } => l < fr.locals.len() && (part(fr, l, path@) matches Val::Arr(vs) && (aval(fr, Atom::L(n)) matches Some(x) && x as nat == vs.len())),
        Fact::Dis { d, l, path, t } => l < fr.locals.len() && (adt_row(m, t) matches Some(a) && (aval(fr, Atom::L(d)) matches Some(x)
            && exists|k: int| #[trigger] discr_at(a, k, x) && is_var(part(fr, l, path@), k))),
        Fact::CLt { c, i, n } => aval(fr, Atom::L(c)) == Some(1u128) ==> less(fr, i, n),
        Fact::CZ { c, x } => aval(fr, Atom::L(c)) == Some(0u128) ==> nonzero(fr, Atom::L(x)),
        Fact::Lt { i, n } => less(fr, i, n),
        Fact::Nz { x } => nonzero(fr, Atom::L(x)),
        Fact::Param { n, l } => mut_par(m, b, l as nat) && is_slice(m, pte(m, b.locals@[l as int].ty)) && (aval(fr, Atom::L(n)) matches Some(x) && x as nat == alen(fr.slots[l - 1])),
    }
}

pub open spec fn holds(m: MirCrate, b: Body, fs: Seq<Fact>, fr: Frame) -> bool { forall|i: int| 0 <= i < fs.len() ==> says(m, b, #[trigger] fs[i], fr) }

pub open spec fn atom_on(a: Atom, x: usize) -> bool { a == Atom::L(x) }

/// `f` speaks of local `x`.
pub open spec fn mentions(f: Fact, x: usize) -> bool {
    match f {
        Fact::Var { l, .. } => l == x,
        Fact::Len { n, l, .. } => n == x || l == x,
        Fact::Dis { d, l, .. } => d == x || l == x,
        Fact::CLt { c, i, n } => c == x || atom_on(i, x) || atom_on(n, x),
        Fact::CZ { c, x: y } => c == x || y == x,
        Fact::Lt { i, n } => atom_on(i, x) || atom_on(n, x),
        Fact::Nz { x: y } => y == x,
        Fact::Param { n, .. } => n == x,
    }
}

/// A local that a write of local `x` (if any), and of the lent locals if `mu`, may change.
pub open spec fn hit(b: Body, x: Option<usize>, mu: bool, k: int) -> bool { x == Some(k as usize) || (mu && lent(b, k as nat)) }

/// Of the locals, only those `hit` differ.
pub open spec fn rest_same(b: Body, x: Option<usize>, mu: bool, f1: Frame, f2: Frame) -> bool {
    f1.locals.len() == f2.locals.len() && forall|k: int| 0 <= k < f1.locals.len() && k <= usize::MAX && !hit(b, x, mu, k) ==> #[trigger] f2.locals[k] == f1.locals[k]
}

/// `f` speaks of a local that is hit.
pub open spec fn hits(b: Body, f: Fact, x: Option<usize>, mu: bool) -> bool { exists|k: usize| #[trigger] mentions(f, k) && k < b.locals@.len() && hit(b, x, mu, k as int) }

/// A write that hits no local a fact mentions keeps the fact.
pub proof fn lemma_keep(m: MirCrate, b: Body, f: Fact, f1: Frame, f2: Frame, x: Option<usize>, mu: bool)
    requires says(m, b, f, f1), !hits(b, f, x, mu), rest_same(b, x, mu, f1, f2), slens(m, b, f1, f2), f1.locals.len() == b.locals@.len(),
    ensures says(m, b, f, f2),
{
    assert forall|k: usize| #[trigger] mentions(f, k) && k < f1.locals.len() implies f2.locals[k as int] == f1.locals[k as int] by {}
    let on = |a: Atom| match a { Atom::L(k) => mentions(f, k), _ => true };
    match f {
        Fact::Var { l, .. } => assert(mentions(f, l)),
        Fact::Len { n, l, .. } => assert(mentions(f, l) && mentions(f, n)),
        Fact::Dis { d, l, .. } => assert(mentions(f, l) && mentions(f, d)),
        Fact::CLt { c, i, n } => assert(mentions(f, c) && on(i) && on(n)),
        Fact::CZ { c, x } => assert(mentions(f, c) && mentions(f, x)),
        Fact::Lt { i, n } => assert(on(i) && on(n)),
        Fact::Nz { x } => assert(mentions(f, x)),
        Fact::Param { n, l } => assert(mentions(f, n) && mut_par(m, b, l as nat)),
    }
}

/// A fact reads the locals and a slice's length only.
pub proof fn lemma_locals(m: MirCrate, b: Body, fs: Seq<Fact>, f1: Frame, f2: Frame)
    requires holds(m, b, fs, f1), f1.locals == f2.locals, slens(m, b, f1, f2),
    ensures holds(m, b, fs, f2),
{
    assert forall|i: int| 0 <= i < fs.len() implies says(m, b, #[trigger] fs[i], f2) by { assert(says(m, b, fs[i], f1)); }
}

// ------------------------------------------------------------------ places

/// Step `s` is projection `e`.
pub open spec fn st_is(s: St, e: ProjectionElem) -> bool {
    match e {
        ProjectionElem::Deref => s is D,
        ProjectionElem::Field(i, _) => s == St::F(i),
        ProjectionElem::Downcast(k) => s == St::V(k),
        _ => false,
    }
}

/// `path` is the first `n` projections of `p`.
pub open spec fn path_is(path: Seq<St>, p: Place, n: nat) -> bool {
    path.len() == n && n <= p.projection@.len() && forall|k: int| 0 <= k < n ==> st_is(#[trigger] path[k], p.projection@[k])
}

/// The value the first `n` projections of `p` reach.
pub open spec fn reach_val(fr: Frame, p: Place, n: nat) -> Option<Val> {
    match places(fr, place_base(p), p.projection@, n) { Some((q, _)) => pres_val(fr, q), None => None }
}

/// `p` is readable in a frame where `fs` holds, and its first `n` projections are not UB.
pub open spec fn at_place(m: MirCrate, b: Body, fs: Seq<Fact>, p: Place, fr: Frame, ini: Set<nat>, n: nat) -> bool {
    fr_ok(m, b, fr, ini) && place_t(m, b, ini, p) is Some && holds(m, b, fs, fr) && no_ub_to(fr, p, n) && n <= p.projection@.len()
}

/// Projection `n` of `p` is not UB where `fs` holds.
pub open spec fn proj_g(m: MirCrate, b: Body, fs: Seq<Fact>, p: Place, n: nat) -> bool {
    forall|fr: Frame, ini: Set<nat>| #[trigger] at_place(m, b, fs, p, fr, ini, n)
        ==> !proj_ub(fr, places(fr, place_base(p), p.projection@, n)->Some_0.0, p.projection@[n as int])
}

pub open spec fn place_g(m: MirCrate, b: Body, fs: Seq<Fact>, p: Place) -> bool {
    forall|fr: Frame, ini: Set<nat>| #[trigger] at_place(m, b, fs, p, fr, ini, 0) ==> !place_ub(fr, p)
}

proof fn lemma_to(m: MirCrate, b: Body, fs: Seq<Fact>, p: Place, fr: Frame, ini: Set<nat>, n: nat)
    requires at_place(m, b, fs, p, fr, ini, 0), n <= p.projection@.len(), forall|k: nat| k < p.projection@.len() ==> #[trigger] proj_g(m, b, fs, p, k),
    ensures at_place(m, b, fs, p, fr, ini, n),
    decreases n,
{
    hide(fr_ok);
    hide(place_t);
    hide(holds);
    hide(proj_ub);
    hide(places);
    if n > 0 {
        let k = (n - 1) as nat;
        lemma_to(m, b, fs, p, fr, ini, k);
        assert(proj_g(m, b, fs, p, k));
    }
}

/// A place each of whose projections is guarded is.
pub proof fn lemma_place_g(m: MirCrate, b: Body, fs: Seq<Fact>, p: Place)
    requires forall|k: nat| k < p.projection@.len() ==> #[trigger] proj_g(m, b, fs, p, k),
    ensures place_g(m, b, fs, p),
{
    assert forall|fr: Frame, ini: Set<nat>| #[trigger] at_place(m, b, fs, p, fr, ini, 0) implies !place_ub(fr, p) by {
        lemma_to(m, b, fs, p, fr, ini, p.projection@.len());
    }
}

/// The value the first `n` projections of `p` reach is `walk`'s along their path.
pub proof fn lemma_walk(m: MirCrate, b: Body, fs: Seq<Fact>, p: Place, fr: Frame, ini: Set<nat>, n: nat, path: Seq<St>)
    requires at_place(m, b, fs, p, fr, ini, n), path_is(path.take(n as int), p, n), n <= path.len(), !is_mut_ref(m, b.locals@[p.local as int].ty),
    ensures reach_val(fr, p, n) == Some(walk(fr.locals[p.local as int], path, n)), mut_free(walk(fr.locals[p.local as int], path, n)),
    decreases n,
{
    hide(wt_rec);
    let l = p.local as int;
    lemma_places(m, b, fr, ini, p, n);
    if n > 0 {
        let k = (n - 1) as nat;
        assert forall|j: int| 0 <= j < k implies st_is(#[trigger] path.take(k as int)[j], p.projection@[j]) by { assert(path.take(n as int)[j] == path[j]); }
        lemma_walk(m, b, fs, p, fr, ini, k, path);
        lemma_places(m, b, fr, ini, p, k);
        assert(st_is(path.take(n as int)[k as int], p.projection@[k as int]));
        let q = places(fr, place_base(p), p.projection@, k)->Some_0.0;
        match p.projection@[k as int] {
            ProjectionElem::Field(i, _) => lemma_extend(fr, q, PE::Field(i as nat)),
            ProjectionElem::Downcast(v) => lemma_extend(fr, q, PE::Variant(v as nat)),
            _ => {},
        }
    } else {
        assert(ini.contains(p.local as nat));
    }
}

/// `lemma_walk` along a whole path.
pub proof fn lemma_part(m: MirCrate, b: Body, fs: Seq<Fact>, p: Place, fr: Frame, ini: Set<nat>, path: Seq<St>)
    requires at_place(m, b, fs, p, fr, ini, path.len()), path_is(path, p, path.len()), !is_mut_ref(m, b.locals@[p.local as int].ty),
    ensures reach_val(fr, p, path.len()) == Some(part(fr, p.local, path)), mut_free(part(fr, p.local, path)), p.local < fr.locals.len(),
{
    assert(path.take(path.len() as int) =~= path);
    lemma_walk(m, b, fs, p, fr, ini, path.len(), path);
}

pub proof fn lemma_walk_push(v: Val, path: Seq<St>, s: St, n: nat)
    requires n <= path.len(),
    ensures walk(v, path.push(s), n) == walk(v, path, n),
    decreases n,
{
    if n > 0 { lemma_walk_push(v, path, s, (n - 1) as nat); }
}

// ------------------------------------------------------------------ statements and terminators

/// Rvalue `rv` is not UB where `fs` holds.
pub open spec fn rv_g(m: MirCrate, b: Body, fs: Seq<Fact>, rv: Rvalue) -> bool {
    forall|fr: Frame, ini: Set<nat>, t: Ty| #![trigger fr_ok(m, b, fr, ini), arv_t(m, b, ini, rv, t)]
        fr_ok(m, b, fr, ini) && arv_t(m, b, ini, rv, t) && rv_ok(m, b, rv) && holds(m, b, fs, fr) ==> !rv_ub(m, b, fr, rv)
}

/// Statement `s` is not UB where `f0` holds, and leaves `f1`.
pub open spec fn stmt_g(m: MirCrate, b: Body, f0: Seq<Fact>, f1: Seq<Fact>, s: Statement) -> bool {
    forall|fr: Frame, ini: Set<nat>| #![trigger fr_ok(m, b, fr, ini), stmt_t(m, b, ini, s)]
        fr_ok(m, b, fr, ini) && stmt_t(m, b, ini, s) && stmt_ok(m, b, s) && holds(m, b, f0, fr)
            ==> !stmt_ub(m, b, fr, s) && (exec_stmt(m, b, fr, s) matches Some((f2, _, _)) && holds(m, b, f1, f2))
}

/// The statements `ss` are typed from `ini` and in the subset.
pub open spec fn stmts_typed(m: MirCrate, b: Body, ini: Set<nat>, ss: Seq<Statement>) -> bool {
    (forall|k: int| 0 <= k < ss.len() ==> stmt_t(m, b, ini_after(ini, ss, k as nat), #[trigger] ss[k])) && forall|k: int| 0 <= k < ss.len() ==> stmt_ok(m, b, #[trigger] ss[k])
}

/// The first `n` statements are not UB where `f0` holds, and leave `f1`.
pub open spec fn stmts_g(m: MirCrate, b: Body, f0: Seq<Fact>, f1: Seq<Fact>, ss: Seq<Statement>, n: nat) -> bool {
    forall|fr: Frame, ini: Set<nat>| #![trigger fr_ok(m, b, fr, ini), stmts_typed(m, b, ini, ss)]
        fr_ok(m, b, fr, ini) && stmts_typed(m, b, ini, ss) && holds(m, b, f0, fr)
            ==> !stmts_ub(m, b, fr, ss, n) && (exec_stmts(m, b, fr, ss, n) matches Some((f2, _, _)) && holds(m, b, f1, f2))
}

pub proof fn lemma_stmts_g(m: MirCrate, b: Body, f0: Seq<Fact>, f1: Seq<Fact>, f2: Seq<Fact>, ss: Seq<Statement>, n: nat)
    requires stmts_g(m, b, f0, f1, ss, n), n < ss.len(), stmt_g(m, b, f1, f2, ss[n as int]),
    ensures stmts_g(m, b, f0, f2, ss, n + 1),
{
    hide(fr_ok);
    hide(stmt_t);
    hide(stmt_ok);
    hide(holds);
    hide(stmt_ub);
    assert forall|fr: Frame, ini: Set<nat>| #![trigger fr_ok(m, b, fr, ini), stmts_typed(m, b, ini, ss)]
        fr_ok(m, b, fr, ini) && stmts_typed(m, b, ini, ss) && holds(m, b, f0, fr)
            implies !stmts_ub(m, b, fr, ss, n + 1) && (exec_stmts(m, b, fr, ss, n + 1) matches Some((g, _, _)) && holds(m, b, f2, g)) by {
        lemma_stmts(m, b, fr, ini, ss, n);
        let f = exec_stmts(m, b, fr, ss, n)->Some_0.0;
        assert(fr_ok(m, b, f, ini_after(ini, ss, n)) && stmt_t(m, b, ini_after(ini, ss, n), ss[n as int]));
    }
}

/// `t`'s own operands and places are UB, or it is `Unreachable`; the runs of its callees aside.
pub open spec fn own_ub(fr: Frame, t: TerminatorKind) -> bool {
    match t {
        TerminatorKind::Unreachable => true,
        TerminatorKind::SwitchInt { discr, .. } => op_ub(fr, discr),
        TerminatorKind::Assert { cond, .. } => op_ub(fr, cond),
        TerminatorKind::Drop { place, .. } => place_ub(fr, place),
        TerminatorKind::Call { args, destination, .. } => ops_ub(fr, args@) || place_ub(fr, destination),
        _ => false,
    }
}

/// An edge's target and the facts on it.
pub type Edge = (usize, Vec<Fact>);

/// Edge `e` goes to `x`, and its facts hold there.
pub open spec fn edge_to(m: MirCrate, b: Body, e: Edge, x: nat, fr: Frame) -> bool { e.0 as nat == x && holds(m, b, e.1@, fr) }

/// `t` is not UB where `fs` holds, and each jump it makes is an edge of `es`.
pub open spec fn term_g(m: MirCrate, pol: CallPolicy, b: Body, fs: Seq<Fact>, t: TerminatorKind, es: Seq<Edge>) -> bool {
    forall|fr: Frame, ini: Set<nat>| #![trigger fr_ok(m, b, fr, ini), term_t(m, pol, b, ini, t)]
        fr_ok(m, b, fr, ini) && term_t(m, pol, b, ini, t) && term_ok(m, pol, b, t) && holds(m, b, fs, fr) ==> term_at(m, pol, b, t, es, fr)
}

/// `term_g` at one frame. A call with no return target is refused.
pub open spec fn term_at(m: MirCrate, pol: CallPolicy, b: Body, t: TerminatorKind, es: Seq<Edge>, fr: Frame) -> bool {
    !own_ub(fr, t) && !(t matches TerminatorKind::Call { target: None, .. }) && forall|fuel: nat| (#[trigger] step_term(m, pol, b, t, fr, fuel) matches Step::Jump(x, f2, _, _) && moved(m, b, t, fr, f2))
        ==> goes(m, b, es, step_term(m, pol, b, t, fr, fuel)->Jump_0, step_term(m, pol, b, t, fr, fuel)->Jump_1)
}

pub open spec fn goes(m: MirCrate, b: Body, es: Seq<Edge>, x: nat, fr: Frame) -> bool { exists|i: int| 0 <= i < es.len() && edge_to(m, b, #[trigger] es[i], x, fr) }

/// Each edge's target is in `rg`, and the facts there hold wherever the edge's do.
pub open spec fn edges_in(m: MirCrate, b: Body, es: Seq<Edge>, rg: Set<nat>, at: spec_fn(nat) -> Seq<Fact>) -> bool {
    forall|i: int| 0 <= i < es.len() ==> rg.contains((#[trigger] es[i]).0 as nat) && forall|fr: Frame| #[trigger] holds(m, b, es[i].1@, fr) ==> holds(m, b, at(es[i].0 as nat), fr)
}

/// Block `blk`, entered with `fs`: its statements and terminator are guarded, and each edge gives its target what it needs.
pub open spec fn block_g(m: MirCrate, pol: CallPolicy, b: Body, blk: BasicBlock, fs: Seq<Fact>, rg: Set<nat>, at: spec_fn(nat) -> Seq<Fact>) -> bool {
    exists|f1: Seq<Fact>, es: Seq<Edge>| #![trigger stmts_g(m, b, fs, f1, blk.statements@, blk.statements@.len()), edges_in(m, b, es, rg, at)]
        stmts_g(m, b, fs, f1, blk.statements@, blk.statements@.len()) && term_g(m, pol, b, f1, blk.terminator.kind, es) && edges_in(m, b, es, rg, at)
}

/// The blocks `rg` of `insts[j]` are guarded, with the facts `at(bb)` at each one's entry and none at the body's.
pub open spec fn body_g(m: MirCrate, pol: CallPolicy, j: nat, rg: Set<nat>, at: spec_fn(nat) -> Seq<Fact>) -> bool {
    rg.contains(0) && at(0).len() == 0 && (inst_body(m, j) matches Some(b)
        && forall|bb: nat| #[trigger] rg.contains(bb) ==> bb < b.blocks@.len() && block_g(m, pol, b, b.blocks@[bb as int], at(bb), rg, at))
}

pub open spec fn guarded(m: MirCrate, pol: CallPolicy, s: Set<nat>, rg: spec_fn(nat) -> Set<nat>, at: spec_fn(nat) -> spec_fn(nat) -> Seq<Fact>) -> bool {
    forall|j: nat| #[trigger] s.contains(j) ==> body_g(m, pol, j, rg(j), at(j))
}

// ------------------------------------------------------------------ runs

/// What a run is checked against: `typed`'s sets, then `guarded`'s.
pub ghost struct Cx {
    pub m: MirCrate,
    pub pol: CallPolicy,
    pub s: Set<nat>,
    pub rs: spec_fn(nat) -> Set<nat>,
    pub at: spec_fn(nat) -> spec_fn(nat) -> Set<nat>,
    pub rg: spec_fn(nat) -> Set<nat>,
    pub fa: spec_fn(nat) -> spec_fn(nat) -> Seq<Fact>,
}

pub open spec fn cx_ok(c: Cx) -> bool { typed(c.m, c.pol, c.s, c.rs, c.at) && guarded(c.m, c.pol, c.s, c.rg, c.fa) }

/// Block `bb` of `insts[j]` is checked, and `fr` meets the types and facts at its entry.
pub open spec fn enters(c: Cx, j: nat, bb: nat, fr: Frame) -> bool {
    c.s.contains(j) && (c.rs)(j).contains(bb) && (c.rg)(j).contains(bb) && fr_ok(c.m, inst_body(c.m, j)->Some_0, fr, (c.at)(j)(bb)) && holds(c.m, inst_body(c.m, j)->Some_0, (c.fa)(j)(bb), fr)
}

/// The induction hypothesis at fuel `f`: no run from a checked block meets UB.
pub open spec fn uih(c: Cx, f: nat) -> bool {
    forall|j: nat, bb: nat, fr: Frame| #[trigger] enters(c, j, bb, fr) ==> !block_ub(c.m, c.pol, inst_body(c.m, j)->Some_0, bb, fr, f)
}

/// A callee's run from well-typed arguments meets no UB.
proof fn lemma_entry_ub(c: Cx, j: nat, vs: Seq<Val>, sl: Seq<Val>, f: nat)
    requires cx_ok(c), uih(c, f), c.s.contains(j), inst_body(c.m, j) matches Some(cb) && vs.len() == cb.arg_count && sl.len() == vs.len()
        && forall|k: int| 0 <= k < vs.len() ==> #[trigger] arg_fit(c.m, cb, vs, sl, k),
    ensures !run_ub(c.m, c.pol, j, mir_entry(c.m, j, vs, sl), f),
{
    hide(typed);
    hide(uih);
    hide(fr_ok);
    hide(arg_fit);
    hide(mir_entry);
    hide(block_g);
    hide(run_ub);
    hide(block_ub);
    hide(sig_ok);
    let cb = inst_body(c.m, j)->Some_0;
    lemma_typed_at(c.m, c.pol, c.s, c.rs, c.at, j);
    assert(sig_ok(c.m, cb) ==> cb.arg_count < cb.locals@.len()) by { reveal(sig_ok); }
    lemma_entry_ok(c.m, cb, j, vs, sl, (c.at)(j)(0));
    let ef = mir_entry(c.m, j, vs, sl);
    lemma_run_entry(c.m, c.pol, j, cb, ef, f);
    assert(body_g(c.m, c.pol, j, (c.rg)(j), (c.fa)(j)));
    assert(enters(c, j, 0, ef));
    reveal(uih);
}

proof fn lemma_call_ub(m: MirCrate, pol: CallPolicy, j: nat, cb: Body, vs: Seq<Val>, fr: Frame, fuel: nat)
    requires fuel > 0, !run_ub(m, pol, j, mir_entry(m, j, vs, call_slots(m, cb, fr, vs)), (fuel - 1) as nat),
    ensures !call_ub(m, pol, j, cb, vs, fr, fuel),
{
    hide(mir_entry);
    hide(args_ok);
    hide(call_slots);
}

/// The arguments of a typed call of a body are its parameters' types.
proof fn lemma_call_args(m: MirCrate, pol: CallPolicy, b: Body, ini: Set<nat>, func: Operand, args: Seq<Operand>, dest: Place, fr: Frame)
    requires call_ok(m, pol, b, func, args, dest), call_t(m, pol, b, ini, func, args, dest), fr_ok(m, b, fr, ini), !ops_ub(fr, args), !place_ub(fr, dest),
        callee_of(m, func) matches Some((j, g)) && !is_leaf(m, pol, m.insts@[j as int].key@, g),
    ensures inst_body(m, callee_of(m, func)->Some_0.0) matches Some(cb) && cb.arg_count < cb.locals@.len() && (eval_ops(m, fr, args, args.len()) matches Some((vs, _, _))
        && vs.len() == cb.arg_count && forall|k: int| 0 <= k < vs.len() ==> varg(m, b, fr, cb.locals@[k + 1].ty, #[trigger] vs[k])),
{
    hide(fr_ok);
    hide(call_ok);
    hide(call_t);
    hide(callee_of);
    hide(eval_ops);
    hide(is_leaf);
    hide(varg);
    hide(ops_ub);
    hide(op_tys);
    hide(leaf_ok);
    hide(leaf_t);
    hide(eval_place);
    hide(place_ub);
    hide(inst_body);
    hide(place_ty);
    hide(cdest_t);
    lemma_call_parts(m, pol, b, ini, func, args, dest, fr);
    let cb = inst_body(m, callee_of(m, func)->Some_0.0)->Some_0;
    let vs = eval_ops(m, fr, args, args.len())->Some_0.0;
    let ts = op_tys(m, b, ini, args);
    assert forall|k: int| 0 <= k < vs.len() implies varg(m, b, fr, cb.locals@[k + 1].ty, #[trigger] vs[k]) by { assert(ts[k] == cb.locals@[k + 1].ty); }
}

/// A guarded call's callee meets no UB.
proof fn lemma_call_g(c: Cx, b: Body, ini: Set<nat>, func: Operand, args: Seq<Operand>, dest: Place, fr: Frame, fuel: nat)
    requires fuel > 0, cx_ok(c), uih(c, (fuel - 1) as nat), call_ok(c.m, c.pol, b, func, args, dest), call_t(c.m, c.pol, b, ini, func, args, dest),
        fr_ok(c.m, b, fr, ini), !ops_ub(fr, args), !place_ub(fr, dest), callee_of(c.m, func) matches Some((j, g)) && !is_leaf(c.m, c.pol, c.m.insts@[j as int].key@, g) && c.s.contains(j),
    ensures !call_ub(c.m, c.pol, callee_of(c.m, func)->Some_0.0, inst_body(c.m, callee_of(c.m, func)->Some_0.0)->Some_0,
        eval_ops(c.m, fr, args, args.len())->Some_0.0, fr, fuel),
{
    hide(cx_ok);
    hide(uih);
    hide(fr_ok);
    hide(call_ok);
    hide(call_t);
    hide(callee_of);
    hide(eval_ops);
    hide(is_leaf);
    hide(run_ub);
    hide(call_ub);
    hide(mir_entry);
    hide(varg);
    hide(ops_ub);
    hide(place_ub);
    hide(inst_body);
    hide(args_ok);
    hide(arg_fit);
    hide(call_slots);
    lemma_call_args(c.m, c.pol, b, ini, func, args, dest, fr);
    let j = callee_of(c.m, func)->Some_0.0;
    let cb = inst_body(c.m, j)->Some_0;
    let vs = eval_ops(c.m, fr, args, args.len())->Some_0.0;
    lemma_args_ok(c.m, b, cb, fr, vs);
    assert(call_slots(c.m, cb, fr, vs).len() == vs.len()) by { reveal(call_slots); }
    lemma_entry_ub(c, j, vs, call_slots(c.m, cb, fr, vs), (fuel - 1) as nat);
    lemma_call_ub(c.m, c.pol, j, cb, vs, fr, fuel);
}

/// A call whose operands, destination and callee's run meet no UB meets none.
proof fn lemma_call_join(m: MirCrate, pol: CallPolicy, b: Body, t: TerminatorKind, fr: Frame, fuel: nat)
    requires t matches TerminatorKind::Call { func, args, destination, .. } && !ops_ub(fr, args@) && !place_ub(fr, destination)
        && (callee_of(m, func) matches Some((j, g)) ==> is_leaf(m, pol, m.insts@[j as int].key@, g)
            || !call_ub(m, pol, j, inst_body(m, j)->Some_0, eval_ops(m, fr, args@, args@.len())->Some_0.0, fr, fuel)),
    ensures !term_ub(m, pol, b, t, fr, fuel),
{
    hide(callee_of);
    hide(eval_ops);
    hide(is_leaf);
    hide(ops_ub);
    hide(place_ub);
    hide(inst_body);
    hide(args_ok);
    hide(mir_entry);
    hide(call_slots);
}

/// A terminator that runs no body meets no UB of its own.
proof fn lemma_other_ub(m: MirCrate, pol: CallPolicy, b: Body, t: TerminatorKind, fr: Frame, fuel: nat)
    requires !(t is Call), t matches TerminatorKind::Drop { place, .. } ==> !runs_glue(m, b, place), !own_ub(fr, t),
    ensures !term_ub(m, pol, b, t, fr, fuel),
{
    hide(op_ub);
    hide(place_ub);
    hide(op_t);
    hide(place_ty);
    hide(drop_row);
    hide(vec_int);
    hide(glue_of);
    hide(eval_place);
    hide(is_mut_ref);
}

/// A guarded drop's glue meets no UB.
proof fn lemma_glue_g(c: Cx, b: Body, ini: Set<nat>, t: TerminatorKind, place: Place, fr: Frame, fuel: nat)
    requires fuel > 0, cx_ok(c), uih(c, (fuel - 1) as nat), callees_in(c.m, c.pol, b, t, c.s), t matches TerminatorKind::Drop { place: p, .. } && p == place,
        runs_glue(c.m, b, place), glue_t(c.m, b, ini, place), fr_ok(c.m, b, fr, ini), !place_ub(fr, place),
    ensures !term_ub(c.m, c.pol, b, t, fr, fuel),
{
    hide(cx_ok);
    hide(uih);
    hide(fr_ok);
    hide(place_ub);
    hide(eval_place);
    hide(place_ty);
    hide(drop_row);
    hide(vec_int);
    hide(glue_of);
    hide(inst_body);
    hide(varg);
    hide(step_term);
    hide(term_ub);
    hide(call_ub);
    hide(run_ub);
    hide(mir_entry);
    hide(args_ok);
    hide(arg_fit);
    hide(call_slots);
    hide(borrow_t);
    lemma_glue_arg(c.m, b, ini, place, fr);
    let l = eval_place(fr, place)->Some_0.0->At_0;
    let (j, gb) = glue_of(c.m, drop_row(c.m, place_ty(c.m, b, place)->Some_0)->Some_0.glue)->Some_0;
    let vs = seq![Val::Mut(l)];
    lemma_glue_open(c.m, c.pol, b, t, place, l, fr, fuel);
    assert(gb.locals@[0int + 1].ty == gb.locals@[1].ty);
    lemma_args_ok(c.m, b, gb, fr, vs);
    assert(call_slots(c.m, gb, fr, vs).len() == vs.len()) by { reveal(call_slots); }
    lemma_entry_ub(c, j, vs, call_slots(c.m, gb, fr, vs), (fuel - 1) as nat);
    lemma_call_ub(c.m, c.pol, j, gb, vs, fr, fuel);
}

/// A guarded terminator meets no UB, in its callee either.
proof fn lemma_term_ub(c: Cx, b: Body, ini: Set<nat>, t: TerminatorKind, es: Seq<Edge>, fr: Frame, fuel: nat)
    requires fuel > 0, cx_ok(c), uih(c, (fuel - 1) as nat), term_ok(c.m, c.pol, b, t), term_t(c.m, c.pol, b, ini, t), callees_in(c.m, c.pol, b, t, c.s),
        fr_ok(c.m, b, fr, ini), term_at(c.m, c.pol, b, t, es, fr),
    ensures !term_ub(c.m, c.pol, b, t, fr, fuel),
{
    hide(cx_ok);
    hide(uih);
    hide(fr_ok);
    hide(call_ok);
    hide(call_t);
    hide(callee_of);
    hide(eval_ops);
    hide(is_leaf);
    hide(call_ub);
    hide(term_ub);
    hide(ops_ub);
    hide(op_ub);
    hide(place_ub);
    hide(step_term);
    hide(goes);
    hide(place_ty);
    hide(drop_row);
    hide(inst_body);
    hide(op_t);
    hide(drop_ok);
    if let TerminatorKind::Call { func, args, destination, .. } = t {
        if let Some((j, g)) = callee_of(c.m, func) {
            if !is_leaf(c.m, c.pol, c.m.insts@[j as int].key@, g) { lemma_call_g(c, b, ini, func, args@, destination, fr, fuel); }
        }
        lemma_call_join(c.m, c.pol, b, t, fr, fuel);
    } else {
        if let TerminatorKind::Drop { place, .. } = t { if runs_glue(c.m, b, place) { lemma_glue_g(c, b, ini, t, place, fr, fuel); return; } }
        lemma_other_ub(c.m, c.pol, b, t, fr, fuel);
    }
}

/// A block's run meets UB only in its statements, its terminator or the rest of the run.
proof fn lemma_ub_join(m: MirCrate, pol: CallPolicy, b: Body, bb: nat, fr: Frame, fuel: nat)
    requires ({
        let blk = b.blocks@[bb as int];
        &&& !stmts_ub(m, b, fr, blk.statements@, blk.statements@.len())
        &&& exec_stmts(m, b, fr, blk.statements@, blk.statements@.len()) matches Some((f1, _, _)) ==> !term_ub(m, pol, b, blk.terminator.kind, f1, fuel)
            && (step_term(m, pol, b, blk.terminator.kind, f1, fuel) matches Step::Jump(t, f2, _, _) ==> !block_ub(m, pol, b, t, f2, (fuel - 1) as nat))
    }),
    ensures !block_ub(m, pol, b, bb, fr, fuel),
{
    hide(step_term);
    hide(exec_stmts);
    hide(stmts_ub);
}

/// Where the terminator of a checked block jumps, the target is checked and its facts hold.
proof fn lemma_edge(m: MirCrate, b: Body, es: Seq<Edge>, rg: Set<nat>, at: spec_fn(nat) -> Seq<Fact>, x: nat, fr: Frame)
    requires edges_in(m, b, es, rg, at), goes(m, b, es, x, fr),
    ensures rg.contains(x), holds(m, b, at(x), fr),
{
    hide(holds);
    let i = choose|i: int| 0 <= i < es.len() && edge_to(m, b, #[trigger] es[i], x, fr);
    assert(holds(m, b, es[i].1@, fr));
}

proof fn lemma_stmts_at(m: MirCrate, b: Body, f0: Seq<Fact>, f1: Seq<Fact>, ss: Seq<Statement>, fr: Frame, ini: Set<nat>)
    requires stmts_g(m, b, f0, f1, ss, ss.len()), fr_ok(m, b, fr, ini), stmts_typed(m, b, ini, ss), holds(m, b, f0, fr),
    ensures !stmts_ub(m, b, fr, ss, ss.len()), exec_stmts(m, b, fr, ss, ss.len()) matches Some((f2, _, _)) && holds(m, b, f1, f2),
{
    hide(fr_ok);
    hide(stmts_typed);
    hide(holds);
    hide(stmts_ub);
    hide(exec_stmts);
}

proof fn lemma_term_at(m: MirCrate, pol: CallPolicy, b: Body, fs: Seq<Fact>, t: TerminatorKind, es: Seq<Edge>, fr: Frame, ini: Set<nat>)
    requires term_g(m, pol, b, fs, t, es), fr_ok(m, b, fr, ini), term_t(m, pol, b, ini, t), term_ok(m, pol, b, t), holds(m, b, fs, fr),
    ensures term_at(m, pol, b, t, es, fr),
{
    hide(fr_ok);
    hide(term_t);
    hide(term_ok);
    hide(holds);
    hide(term_at);
}

proof fn lemma_block_typed(m: MirCrate, pol: CallPolicy, b: Body, blk: BasicBlock, ini: Set<nat>, iat: spec_fn(nat) -> Set<nat>)
    requires block_ok(m, pol, b, blk), block_t(m, pol, b, blk, ini, iat),
    ensures stmts_typed(m, b, ini, blk.statements@),
{
    hide(stmt_ok);
    hide(stmt_t);
    hide(term_ok);
    hide(term_t);
    hide(succs_ini);
    reveal(block_ok);
}

/// What `block_g` says of a block's run from a frame it may be entered with.
proof fn lemma_block_at(m: MirCrate, pol: CallPolicy, b: Body, blk: BasicBlock, ini: Set<nat>, iat: spec_fn(nat) -> Set<nat>, fs: Seq<Fact>, rg: Set<nat>,
    at: spec_fn(nat) -> Seq<Fact>, fr: Frame) -> (es: Seq<Edge>)
    requires block_g(m, pol, b, blk, fs, rg, at), block_ok(m, pol, b, blk), block_t(m, pol, b, blk, ini, iat), fr_ok(m, b, fr, ini), holds(m, b, fs, fr),
    ensures edges_in(m, b, es, rg, at), !stmts_ub(m, b, fr, blk.statements@, blk.statements@.len()),
        exec_stmts(m, b, fr, blk.statements@, blk.statements@.len()) matches Some((f1, _, _)) && term_at(m, pol, b, blk.terminator.kind, es, f1),
{
    hide(fr_ok);
    hide(stmt_ok);
    hide(stmt_t);
    hide(term_ok);
    hide(term_t);
    hide(succs_ini);
    hide(exec_stmts);
    hide(stmts_ub);
    hide(holds);
    hide(edges_in);
    hide(term_at);
    hide(stmts_g);
    hide(term_g);
    hide(stmts_typed);
    hide(block_t);
    hide(ini_after);
    let ss = blk.statements@;
    let (f1, es) = choose|f1: Seq<Fact>, es: Seq<Edge>| #![trigger stmts_g(m, b, fs, f1, ss, ss.len()), edges_in(m, b, es, rg, at)]
        stmts_g(m, b, fs, f1, ss, ss.len()) && term_g(m, pol, b, f1, blk.terminator.kind, es) && edges_in(m, b, es, rg, at);
    lemma_block_typed(m, pol, b, blk, ini, iat);
    lemma_stmts_at(m, b, fs, f1, ss, fr, ini);
    lemma_block_stmts(m, pol, b, blk, fr, ini, iat);
    lemma_term_at(m, pol, b, f1, blk.terminator.kind, es, exec_stmts(m, b, fr, ss, ss.len())->Some_0.0, ini_after(ini, ss, ss.len()));
    es
}

/// What `guarded` says of a block.
proof fn lemma_guarded_block(c: Cx, j: nat, bb: nat)
    requires cx_ok(c), c.s.contains(j), (c.rg)(j).contains(bb), inst_body(c.m, j) is Some,
    ensures block_g(c.m, c.pol, inst_body(c.m, j)->Some_0, inst_body(c.m, j)->Some_0.blocks@[bb as int], (c.fa)(j)(bb), (c.rg)(j), (c.fa)(j)),
{
    hide(typed);
    hide(block_g);
    hide(inst_body);
    assert(body_g(c.m, c.pol, j, (c.rg)(j), (c.fa)(j)));
}

/// A jump of a checked terminator goes to a checked block whose facts hold.
proof fn lemma_jump(m: MirCrate, pol: CallPolicy, b: Body, t: TerminatorKind, es: Seq<Edge>, rg: Set<nat>, at: spec_fn(nat) -> Seq<Fact>, f1: Frame, fuel: nat, x: nat, f2: Frame)
    requires term_at(m, pol, b, t, es, f1), edges_in(m, b, es, rg, at), step_term(m, pol, b, t, f1, fuel) matches Step::Jump(y, g, _, _) && y == x && g == f2, moved(m, b, t, f1, f2),
    ensures rg.contains(x), holds(m, b, at(x), f2),
{
    hide(holds);
    hide(step_term);
    hide(edges_in);
    hide(goes);
    hide(own_ub);
    hide(moved);
    assert(goes(m, b, es, x, f2));
    lemma_edge(m, b, es, rg, at, x, f2);
}

/// `uih` at one block.
proof fn lemma_uih_at(c: Cx, j: nat, bb: nat, fr: Frame, f: nat)
    requires uih(c, f), enters(c, j, bb, fr),
    ensures !block_ub(c.m, c.pol, inst_body(c.m, j)->Some_0, bb, fr, f),
{
    hide(enters);
    hide(block_ub);
    hide(inst_body);
}

/// The rest of the run, after a jump, meets no UB.
proof fn lemma_rest(c: Cx, j: nat, t: TerminatorKind, es: Seq<Edge>, out: Set<nat>, f1: Frame, fuel: nat, x: nat, f2: Frame)
    requires fuel > 0, uih(c, (fuel - 1) as nat), c.s.contains(j), term_at(c.m, c.pol, inst_body(c.m, j)->Some_0, t, es, f1), edges_in(c.m, inst_body(c.m, j)->Some_0, es, (c.rg)(j), (c.fa)(j)),
        succs_ini(t, out, (c.at)(j)), succs_in(t, (c.rs)(j)), fr_ok(c.m, inst_body(c.m, j)->Some_0, f2, out), moved(c.m, inst_body(c.m, j)->Some_0, t, f1, f2),
        step_term(c.m, c.pol, inst_body(c.m, j)->Some_0, t, f1, fuel) matches Step::Jump(y, g, _, _) && y == x && g == f2,
    ensures !block_ub(c.m, c.pol, inst_body(c.m, j)->Some_0, x, f2, (fuel - 1) as nat),
{
    hide(fr_ok);
    hide(holds);
    hide(block_ub);
    hide(step_term);
    hide(inst_body);
    hide(edges_in);
    hide(term_at);
    hide(moved);
    hide(succs_in);
    hide(succs_ini);
    hide(uih);
    let b = inst_body(c.m, j)->Some_0;
    lemma_succ(c.m, c.pol, b, t, f1, fuel, out, (c.at)(j), (c.rs)(j));
    lemma_jump(c.m, c.pol, b, t, es, (c.rg)(j), (c.fa)(j), f1, fuel, x, f2);
    lemma_fr_sub(c.m, b, f2, out, (c.at)(j)(x));
    lemma_uih_at(c, j, x, f2, (fuel - 1) as nat);
}

/// A checked terminator and the rest of the run after it meet no UB.
proof fn lemma_uterm(c: Cx, j: nat, t: TerminatorKind, es: Seq<Edge>, ini: Set<nat>, f1: Frame, fuel: nat)
    requires fuel > 0, cx_ok(c), uih(c, (fuel - 1) as nat), tih(c.m, c.pol, c.s, c.rs, c.at, (fuel - 1) as nat), c.s.contains(j),
        term_at(c.m, c.pol, inst_body(c.m, j)->Some_0, t, es, f1), edges_in(c.m, inst_body(c.m, j)->Some_0, es, (c.rg)(j), (c.fa)(j)),
        term_ok(c.m, c.pol, inst_body(c.m, j)->Some_0, t), term_t(c.m, c.pol, inst_body(c.m, j)->Some_0, ini, t),
        callees_in(c.m, c.pol, inst_body(c.m, j)->Some_0, t, c.s), succs_ini(t, ini_term(ini, t), (c.at)(j)), succs_in(t, (c.rs)(j)),
        fr_ok(c.m, inst_body(c.m, j)->Some_0, f1, ini),
    ensures ({
        let b = inst_body(c.m, j)->Some_0;
        !term_ub(c.m, c.pol, b, t, f1, fuel) && (step_term(c.m, c.pol, b, t, f1, fuel) matches Step::Jump(x, f2, _, _) ==> !block_ub(c.m, c.pol, b, x, f2, (fuel - 1) as nat))
    }),
{
    hide(guarded);
    hide(typed);
    hide(tih);
    hide(uih);
    hide(fr_ok);
    hide(block_ub);
    hide(term_ub);
    hide(step_term);
    hide(inst_body);
    hide(edges_in);
    hide(term_at);
    hide(moved);
    hide(succs_in);
    hide(succs_ini);
    hide(term_ok);
    hide(term_t);
    hide(callees_in);
    hide(ini_term);
    hide(out_ok);
    let b = inst_body(c.m, j)->Some_0;
    lemma_term_ub(c, b, ini, t, es, f1, fuel);
    lemma_term(c.m, c.pol, c.s, c.rs, c.at, b, ini, t, f1, fuel);
    if let Step::Jump(x, f2, _, _) = step_term(c.m, c.pol, b, t, f1, fuel) { lemma_rest(c, j, t, es, ini_term(ini, t), f1, fuel, x, f2); }
}

/// A run from a block the checks enter meets no UB.
proof fn lemma_ublock(c: Cx, j: nat, bb: nat, fr: Frame, fuel: nat)
    requires fuel > 0, cx_ok(c), uih(c, (fuel - 1) as nat), tih(c.m, c.pol, c.s, c.rs, c.at, (fuel - 1) as nat), enters(c, j, bb, fr),
    ensures !block_ub(c.m, c.pol, inst_body(c.m, j)->Some_0, bb, fr, fuel),
{
    hide(guarded);
    hide(typed);
    hide(tih);
    hide(uih);
    hide(fr_ok);
    hide(holds);
    hide(block_ub);
    hide(step_term);
    hide(term_ub);
    hide(inst_body);
    hide(block_t);
    hide(block_g);
    hide(exec_stmts);
    hide(stmts_ub);
    hide(edges_in);
    hide(term_at);
    hide(sig_ok);
    hide(entry_set);
    hide(ini_term);
    hide(ini_after);
    hide(term_ok);
    hide(term_t);
    hide(callees_in);
    hide(succs_in);
    hide(succs_ini);
    let b = inst_body(c.m, j)->Some_0;
    let blk = b.blocks@[bb as int];
    let ini = (c.at)(j)(bb);
    let ss = blk.statements@;
    lemma_typed_block(c.m, c.pol, c.s, c.rs, c.at, j, bb);
    lemma_typed_at(c.m, c.pol, c.s, c.rs, c.at, j);
    lemma_guarded_block(c, j, bb);
    let es = lemma_block_at(c.m, c.pol, b, blk, ini, (c.at)(j), (c.fa)(j)(bb), (c.rg)(j), (c.fa)(j), fr);
    lemma_block_stmts(c.m, c.pol, b, blk, fr, ini, (c.at)(j));
    lemma_uterm(c, j, blk.terminator.kind, es, ini_after(ini, ss, ss.len()), exec_stmts(c.m, b, fr, ss, ss.len())->Some_0.0, fuel);
    lemma_ub_join(c.m, c.pol, b, bb, fr, fuel);
}

proof fn lemma_uih(c: Cx, fuel: nat)
    requires cx_ok(c),
    ensures uih(c, fuel),
    decreases fuel,
{
    hide(typed);
    hide(guarded);
    hide(enters);
    if fuel > 0 {
        let f = (fuel - 1) as nat;
        lemma_uih(c, f);
        lemma_tih(c.m, c.pol, c.s, c.rs, c.at, f);
        assert forall|j: nat, bb: nat, fr: Frame| #[trigger] enters(c, j, bb, fr) implies !block_ub(c.m, c.pol, inst_body(c.m, j)->Some_0, bb, fr, fuel) by {
            lemma_ublock(c, j, bb, fr, fuel);
        }
    }
}

/// `insts[i]` is typed and guarded: `typed_in`'s closed set of instances, each block a run reaches under its guards.
pub open spec fn guarded_in(m: MirCrate, pol: CallPolicy, i: nat) -> bool { exists|c: Cx| #[trigger] cx_ok(c) && c.m == m && c.pol == pol && c.s.contains(i) }

/// **No UB.** A run of a typed and guarded instance on well-typed arguments meets no UB (`run_ub`).
pub proof fn theorem_guarded(m: MirCrate, pol: CallPolicy, i: nat, args: Seq<Val>, slots: Seq<Val>, fuel: nat)
    requires guarded_in(m, pol, i), wt_args(m, i, args, slots),
    ensures !run_ub(m, pol, i, mir_entry(m, i, args, slots), fuel),
{
    hide(run_ub);
    hide(typed);
    hide(guarded);
    hide(uih);
    hide(mir_entry);
    let c = choose|c: Cx| #[trigger] cx_ok(c) && c.m == m && c.pol == pol && c.s.contains(i);
    lemma_typed_at(m, pol, c.s, c.rs, c.at, i);
    let b = inst_body(m, i)->Some_0;
    assert forall|j: int| 0 <= j < args.len() implies #[trigger] arg_fit(m, b, args, slots, j) by {
        lemma_args_at(m, i, args, slots, j);
        crate::sim_entry::lemma_param(m, b, args, slots, j);
    }
    lemma_uih(c, fuel);
    lemma_entry_ub(c, i, args, slots, fuel);
}

/// No run of `insts[i]` from well-typed arguments meets UB.
pub open spec fn never_ub(m: MirCrate, pol: CallPolicy, i: nat) -> bool {
    forall|args: Seq<Val>, slots: Seq<Val>, fuel: nat| wt_args(m, i, args, slots) ==> !(#[trigger] run_ub(m, pol, i, mir_entry(m, i, args, slots), fuel))
}

/// No run of `insts[i]` from well-typed arguments gets stuck or leaves the model: at any fuel it returns, panics or runs out of it.
pub open spec fn never_stuck(m: MirCrate, pol: CallPolicy, i: nat) -> bool {
    forall|args: Seq<Val>, slots: Seq<Val>, fuel: nat| wt_args(m, i, args, slots) ==> !(#[trigger] mir_run(m, pol, i, mir_entry(m, i, args, slots), fuel) is Stuck)
        && !(mir_run(m, pol, i, mir_entry(m, i, args, slots), fuel) is Unsup)
}

pub proof fn lemma_never_stuck(m: MirCrate, pol: CallPolicy, i: nat)
    requires crate::typed_x::stuck_ub(m, pol, i), never_ub(m, pol, i), forall|fr: Frame, fuel: nat| !(#[trigger] mir_run(m, pol, i, fr, fuel) is Unsup),
    ensures never_stuck(m, pol, i),
{
    hide(mir_run);
    hide(run_ub);
    hide(wt_args);
    hide(mir_entry);
    assert forall|args: Seq<Val>, slots: Seq<Val>, fuel: nat| wt_args(m, i, args, slots) implies !(#[trigger] mir_run(m, pol, i, mir_entry(m, i, args, slots), fuel) is Stuck)
        && !(mir_run(m, pol, i, mir_entry(m, i, args, slots), fuel) is Unsup) by {
        assert(crate::typed_x::stuck_ub_at(m, pol, i, args, slots, fuel));
        assert(!run_ub(m, pol, i, mir_entry(m, i, args, slots), fuel));
    }
}

/// A run of `insts[i]` from its entry frame at `fuel` returns or panics.
pub open spec fn returns_or_panics(m: MirCrate, pol: CallPolicy, i: nat, args: Seq<Val>, slots: Seq<Val>, fuel: nat) -> bool {
    let o = mir_run(m, pol, i, mir_entry(m, i, args, slots), fuel);
    o is Done || o is Panic
}

/// What a `bounded` line's bound `b` claims of every run on more fuel than it: `Done` or `Panic`, never `Stuck`.
pub open spec fn ends_mir(m: MirCrate, pol: CallPolicy, i: nat, b: ctcore::cost::Poly) -> bool {
    forall|args: Seq<Val>, slots: Seq<Val>, fuel: nat| wt_args(m, i, args, slots) && ctcore::cost::poly_val(mir_entry(m, i, args, slots), b) < fuel
        ==> #[trigger] returns_or_panics(m, pol, i, args, slots, fuel)
}

/// **Never stuck**: termination (`total_mir`), stuck only by UB (`stuck_ub`) and no UB (`never_ub`) together.
pub proof fn theorem_ends(m: MirCrate, pol: CallPolicy, i: nat, b: ctcore::cost::Poly)
    requires crate::pipeline::total_mir(m, pol, i, b), crate::typed_x::stuck_ub(m, pol, i), never_ub(m, pol, i),
    ensures ends_mir(m, pol, i, b),
{
    hide(mir_run);
    hide(run_ub);
    hide(wt_args);
    hide(mir_entry);
    hide(ctcore::cost::poly_val);
    assert forall|args: Seq<Val>, slots: Seq<Val>, fuel: nat| wt_args(m, i, args, slots) && ctcore::cost::poly_val(mir_entry(m, i, args, slots), b) < fuel
        implies #[trigger] returns_or_panics(m, pol, i, args, slots, fuel) by {
        assert(crate::pipeline::run_ends(m, pol, i, args, slots, fuel));
        assert(crate::typed_x::stuck_ub_at(m, pol, i, args, slots, fuel));
    }
}

} // verus!

//! Cost over the control graph alone: no value and no type is read, so no construct is outside it but the few terminators
//! that name no code (`Tk::Bad`), and those are refused.
//!
//! A run may take ANY successor of a branch, so every path of the real program is one of these runs. It may also stop
//! anywhere (`fin` false), so a bound holds of every prefix of an execution, one that never ends included. `n` counts the
//! MIR statements and terminators passed, `t` at least the calls of `tick`, each of which lowers the Budget by one or more.
//! `ctl_ok` says `n <= k1 * t + k0` for all of them: every cycle, in a body or through calls, passes a `tick`.
//!
//! What a run does not read the body of is a line of the rows file: `tick` and `const` (a body or intrinsic of constant
//! cost, by reading) count one step; `bulk` (one fill or block copy of a length it ticks itself, by reading) at most
//! `BULK` per unit it ticks and `BULK` more; `open` is not yet shown and counts one step, so the claim says nothing of the
//! time spent inside. An instance that no line names and that has no body is refused.
//! A statement counts one step whatever it moves, `copy_nonoverlapping` of a length included: that debt and the `open` rows
//! are carryover cat-C15-semantic-cost.
//! A panic ends the program (`panic = "abort"`), so `Assert`'s failure and `unwind` edges are not followed, and nothing is
//! asked of a block that only they lead to (`DEAD`).
use crate::eval_tab::{tabs, t_callee_of, t_drop_row, t_inst_idx, t_adt_row, t_proj_ty, t_rigid, Tabs};
#[cfg(verus_keep_ghost)]
use crate::eval_tab::tabs_ok;
use crate::json::{bytes_eq, parse};
#[cfg(verus_keep_ghost)]
use crate::json::{print, Json};
use crate::look::x_inst_body;
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::rel::views;
#[cfg(verus_keep_ghost)]
use crate::sem::{callee_of, drop_row, inst_body, inst_idx, adt_row, proj_ty, rigid};
use crate::policy::{split_exec, starts_pub, sub};
#[cfg(verus_keep_ghost)]
use crate::policy::{split, starts};
use crate::pipeline::cat;
use crate::schema::decode;
#[cfg(verus_keep_ghost)]
use crate::schema::decode_crate;
use crate::text::{dec, put};
#[cfg(verus_keep_ghost)]
use crate::json::digits;
use vstd::prelude::*;

verus! {

/// What a block's terminator does with the control: `In(j)` runs instance `j` first.
#[derive(Clone, Copy)]
pub enum Tk { Ret, Stop, Go, Tick, Const, Bulk, In(usize), Bad }

/// The steps a `bulk` row takes per unit it ticks, and those it takes besides.
pub const BULK: u64 = 64;

pub ghost struct Blk { pub c: nat, pub tk: Tk, pub ss: Seq<nat> }

/// `kw x.key` or `kw x.name` is a line.
pub open spec fn listed(ls: Seq<Seq<u8>>, kw: Seq<u8>, x: Inst) -> bool {
    ls.contains(kw + x.key@) || ls.contains(kw + x.name@)
}

/// Running instance `j`: by its row, else its body.
pub open spec fn enter(m: MirCrate, ls: Seq<Seq<u8>>, j: nat) -> Tk {
    if j >= m.insts@.len() || j > usize::MAX { Tk::Bad }
    else if listed(ls, b"tick "@, m.insts@[j as int]) { Tk::Tick }
    else if listed(ls, b"bulk "@, m.insts@[j as int]) { Tk::Bulk }
    else if listed(ls, b"const "@, m.insts@[j as int]) || listed(ls, b"open "@, m.insts@[j as int]) { Tk::Const }
    else if inst_body(m, j) is Some { Tk::In(j as usize) }
    else { Tk::Bad }
}

/// `proj_ty`, and through a raw pointer or a `Box` too: drop glue reaches what it drops through them.
pub open spec fn drop_proj(m: MirCrate, t: Ty, e: ProjectionElem) -> Option<Ty> {
    if e is Deref {
        match rigid(m, t) {
            Some(RigidTy::RawPtr(p, _)) => Some(p),
            Some(RigidTy::Adt(_, ga)) => if adt_row(m, t) matches Some(a) && a.is_box && ga.0@.len() >= 1 && ga.0@[0] is Type {
                Some(ga.0@[0]->Type_0)
            } else { None },
            _ => proj_ty(m, t, e),
        }
    } else { proj_ty(m, t, e) }
}

pub open spec fn drop_along(m: MirCrate, t: Ty, ps: Seq<ProjectionElem>) -> Option<Ty>
    decreases ps.len(),
{
    if ps.len() == 0 { Some(t) } else {
        match drop_proj(m, t, ps[0]) { Some(u) => drop_along(m, u, ps.skip(1)), None => None }
    }
}

/// The type of what a `Drop` of `p` drops.
pub open spec fn dropped_ty(m: MirCrate, b: Body, p: Place) -> Option<Ty> {
    if p.local < b.locals@.len() { drop_along(m, b.locals@[p.local as int].ty, p.projection@) } else { None }
}

pub open spec fn tk_of(m: MirCrate, ls: Seq<Seq<u8>>, b: Body, k: TerminatorKind) -> Tk {
    match k {
        TerminatorKind::Goto { .. } | TerminatorKind::SwitchInt { .. } | TerminatorKind::Assert { .. } => Tk::Go,
        TerminatorKind::Return => Tk::Ret,
        TerminatorKind::Resume | TerminatorKind::Abort | TerminatorKind::Unreachable => Tk::Stop,
        TerminatorKind::Drop { place, .. } => match dropped_ty(m, b, place) {
            Some(t) => match drop_row(m, t) {
                Some(d) => if d.empty { Tk::Go } else { match inst_idx(m, d.glue) { Some(j) => enter(m, ls, j), None => Tk::Bad } },
                None => Tk::Bad,
            },
            None => Tk::Bad,
        },
        TerminatorKind::Call { func, .. } => match callee_of(m, func) { Some((j, _)) => enter(m, ls, j), None => Tk::Bad },
        TerminatorKind::InlineAsm { .. } | TerminatorKind::Unknown(_) => Tk::Bad,
    }
}

pub open spec fn succs(k: TerminatorKind) -> Seq<nat> {
    match k {
        TerminatorKind::Goto { target } => seq![target as nat],
        TerminatorKind::SwitchInt { targets, .. } => targets.branches@.map_values(|p: (u128, BasicBlockIdx)| p.1 as nat).push(targets.otherwise as nat),
        TerminatorKind::Assert { target, .. } => seq![target as nat],
        TerminatorKind::Drop { target, .. } => seq![target as nat],
        TerminatorKind::Call { target, .. } => match target { Some(t) => seq![t as nat], None => seq![] },
        _ => seq![],
    }
}

pub open spec fn blk_of(m: MirCrate, ls: Seq<Seq<u8>>, b: Body, k: int) -> Blk {
    let t = b.blocks@[k].terminator.kind;
    Blk { c: b.blocks@[k].statements@.len() + 1, tk: tk_of(m, ls, b, t), ss: succs(t) }
}

/// The runs of a smaller depth: `(instance, block, fin, n, t)`.
pub type Runs = spec_fn(nat, nat, bool, int, int) -> bool;

/// On from some block of `ss`.
pub open spec fn next_in(run: Runs, i: nat, ss: Seq<nat>, fin: bool, n: int, t: int) -> bool {
    exists|q: int| 0 <= q < ss.len() && run(i, #[trigger] ss[q], fin, n, t)
}

/// A `tick` of `t1`, then on.
pub open spec fn ticked(run: Runs, i: nat, ss: Seq<nat>, fin: bool, n: int, t: int, t1: int) -> bool {
    t1 >= 1 && next_in(run, i, ss, fin, n, t - t1)
}

/// A whole run of `j`, of `n1` steps and `t1` ticks, then on.
pub open spec fn called(run: Runs, i: nat, j: nat, ss: Seq<nat>, fin: bool, n: int, t: int, n1: int, t1: int) -> bool {
    run(j, 0, true, n1, t1) && next_in(run, i, ss, fin, n - n1, t - t1)
}

/// A `bulk` row's run, of `n1` steps and `t1` ticks, then on.
pub open spec fn bulked(run: Runs, i: nat, ss: Seq<nat>, fin: bool, n: int, t: int, n1: int, t1: int) -> bool {
    0 <= t1 && n1 <= BULK * t1 + BULK && next_in(run, i, ss, fin, n - n1, t - t1)
}

/// From the start of a block of instance `i`: left inside it, or on as its terminator says.
pub open spec fn from_blk(run: Runs, i: nat, x: Blk, fin: bool, n: int, t: int) -> bool {
    ||| !fin && n <= x.c && t == 0
    ||| match x.tk {
        Tk::Bad => true,
        Tk::Stop => false,
        Tk::Ret => fin && n == x.c && t == 0,
        Tk::Go => next_in(run, i, x.ss, fin, n - x.c, t),
        Tk::Const => next_in(run, i, x.ss, fin, n - x.c - 1, t),
        Tk::Tick => exists|t1: int| #[trigger] ticked(run, i, x.ss, fin, n - x.c - 1, t, t1),
        Tk::Bulk => {
            ||| !fin && 0 <= t && n - x.c <= BULK * t + BULK
            ||| exists|n1: int, t1: int| #[trigger] bulked(run, i, x.ss, fin, n - x.c, t, n1, t1)
        },
        Tk::In(j) => {
            ||| !fin && run(j as nat, 0, false, n - x.c, t)
            ||| exists|n1: int, t1: int| #[trigger] called(run, i, j as nat, x.ss, fin, n - x.c, t, n1, t1)
        },
    }
}

/// The runs of depth `fuel`: instance `i` from the start of block `k`, `n` steps and `t` ticks, that returned (`fin`) or was
/// left anywhere. What the dump does not describe may do anything.
pub open spec fn runs(m: MirCrate, ls: Seq<Seq<u8>>, fuel: nat) -> Runs
    decreases fuel,
{
    if fuel == 0 { |i: nat, k: nat, fin: bool, n: int, t: int| false }
    else {
        let run = runs(m, ls, (fuel - 1) as nat);
        |i: nat, k: nat, fin: bool, n: int, t: int| match inst_body(m, i) {
            None => true,
            Some(b) => k >= b.blocks@.len() || from_blk(run, i, blk_of(m, ls, b, k as int), fin, n, t),
        }
    }
}

pub open spec fn ctl_run(m: MirCrate, ls: Seq<Seq<u8>>, i: nat, k: nat, fin: bool, n: int, t: int, fuel: nat) -> bool {
    runs(m, ls, fuel)(i, k, fin, n, t)
}

/// **Every run of instance `i`, ended or not, takes at most `k1` steps per tick and `k0` more.**
pub open spec fn ctl_ok(m: MirCrate, ls: Seq<Seq<u8>>, i: nat, k1: nat, k0: nat) -> bool {
    forall|fin: bool, n: int, t: int, fuel: nat| #[trigger] ctl_run(m, ls, i, 0, fin, n, t, fuel) ==> n <= k1 * t + k0
}

// ------------------------------------------------------------------ the certificate: a potential per block

/// The potential of a block no run from block 0 comes to (a panic's cleanup): nothing is asked of it, and no other block
/// may lead to it.
pub const DEAD: u64 = 0xFFFF_FFFF_FFFF_FFFF;

/// `p[k]` steps are enough from block `k` when each tick brings `k1`; a run that returns leaves `r` of them.
pub open spec fn edge_ok(p: Seq<Vec<u64>>, r: Seq<u64>, k1: u64, x: Blk, i: int, k: int) -> bool {
    let me = p[i]@[k] as int;
    let on = |w: int| forall|q: int| 0 <= q < x.ss.len() ==> (#[trigger] x.ss[q]) < p[i]@.len() && p[i]@[x.ss[q] as int] != DEAD && me >= w + p[i]@[x.ss[q] as int];
    me == DEAD || {
    &&& me >= x.c
    &&& match x.tk {
        Tk::Bad => false,
        Tk::Stop => true,
        Tk::Ret => me >= x.c + r[i],
        Tk::Go => on(x.c as int),
        Tk::Const => on((x.c + 1) as int),
        Tk::Tick => on(x.c + 1 - k1 as int),
        Tk::Bulk => k1 >= BULK && me >= x.c + BULK && on(x.c + BULK),
        Tk::In(j) => j < p.len() && p[j as int]@.len() > 0 && p[j as int]@[0] != DEAD && me >= x.c + p[j as int]@[0]
            && on(x.c + p[j as int]@[0] - r[j as int]),
    }
    }
}

/// Every instance with potentials has one per block, and each block's covers its step.
pub open spec fn cert_ok(m: MirCrate, ls: Seq<Seq<u8>>, p: Seq<Vec<u64>>, r: Seq<u64>, k1: u64) -> bool {
    &&& p.len() == m.insts@.len() && r.len() == p.len()
    &&& forall|i: int| 0 <= i < p.len() && (#[trigger] p[i])@.len() > 0 ==> inst_ok(m, ls, p, r, k1, i)
}

pub open spec fn inst_ok(m: MirCrate, ls: Seq<Seq<u8>>, p: Seq<Vec<u64>>, r: Seq<u64>, k1: u64, i: int) -> bool {
    inst_body(m, i as nat) matches Some(b) && b.blocks@.len() == p[i]@.len()
        && forall|k: int| 0 <= k < p[i]@.len() ==> edge_ok(p, r, k1, #[trigger] blk_of(m, ls, b, k), i, k)
}

/// What the certificate says of one run.
pub open spec fn paid(p: Seq<Vec<u64>>, r: Seq<u64>, k1: u64, i: nat, k: nat, fin: bool, n: int, t: int) -> bool {
    n + (if fin { r[i as int] as int } else { 0 }) <= k1 * t + p[i as int]@[k as int]
}

/// The certificate holds of every run of `run`.
pub open spec fn all_paid(run: Runs, p: Seq<Vec<u64>>, r: Seq<u64>, k1: u64) -> bool {
    forall|i: nat, k: nat, fin: bool, n: int, t: int| i < p.len() && k < p[i as int]@.len() && p[i as int]@[k as int] != DEAD && #[trigger] run(i, k, fin, n, t)
        ==> paid(p, r, k1, i, k, fin, n, t)
}

/// One block: if every shallower run is paid, so is one from here.
proof fn lemma_blk(run: Runs, p: Seq<Vec<u64>>, r: Seq<u64>, k1: u64, x: Blk, i: nat, k: nat, fin: bool, n: int, t: int)
    requires
        all_paid(run, p, r, k1),
        i < p.len(),
        k < p[i as int]@.len(),
        p[i as int]@[k as int] != DEAD,
        edge_ok(p, r, k1, x, i as int, k as int),
        from_blk(run, i, x, fin, n, t),
    ensures
        paid(p, r, k1, i, k, fin, n, t),
{
    if t == 0 { assert(k1 * t == 0) by (nonlinear_arith) requires t == 0; }
    if fin || n > x.c || t != 0 {
        match x.tk {
            Tk::Go => {
                let q = choose|q: int| 0 <= q < x.ss.len() && run(i, #[trigger] x.ss[q], fin, n - x.c, t);
                assert(paid(p, r, k1, i, x.ss[q], fin, n - x.c, t));
            },
            Tk::Const => {
                let q = choose|q: int| 0 <= q < x.ss.len() && run(i, #[trigger] x.ss[q], fin, n - x.c - 1, t);
                assert(paid(p, r, k1, i, x.ss[q], fin, n - x.c - 1, t));
            },
            Tk::Tick => {
                let t1 = choose|t1: int| #[trigger] ticked(run, i, x.ss, fin, n - x.c - 1, t, t1);
                let q = choose|q: int| 0 <= q < x.ss.len() && run(i, #[trigger] x.ss[q], fin, n - x.c - 1, t - t1);
                assert(paid(p, r, k1, i, x.ss[q], fin, n - x.c - 1, t - t1));
                assert(k1 * (t - t1) + k1 <= k1 * t) by (nonlinear_arith) requires t1 >= 1, k1 >= 0;
            },
            Tk::Bulk => {
                if !fin && 0 <= t && n - x.c <= BULK * t + BULK {
                    assert(BULK * t <= k1 * t) by (nonlinear_arith) requires t >= 0, k1 >= BULK;
                } else {
                    let (n1, t1) = choose|n1: int, t1: int| #[trigger] bulked(run, i, x.ss, fin, n - x.c, t, n1, t1);
                    let q = choose|q: int| 0 <= q < x.ss.len() && run(i, #[trigger] x.ss[q], fin, n - x.c - n1, t - t1);
                    assert(paid(p, r, k1, i, x.ss[q], fin, n - x.c - n1, t - t1));
                    assert(BULK * t1 <= k1 * t1) by (nonlinear_arith) requires t1 >= 0, k1 >= BULK;
                    assert(k1 * (t - t1) + k1 * t1 == k1 * t) by (nonlinear_arith);
                }
            },
            Tk::In(j) => {
                if !fin && run(j as nat, 0, false, n - x.c, t) {
                    assert(paid(p, r, k1, j as nat, 0, false, n - x.c, t));
                } else {
                    let (n1, t1) = choose|n1: int, t1: int| #[trigger] called(run, i, j as nat, x.ss, fin, n - x.c, t, n1, t1);
                    assert(paid(p, r, k1, j as nat, 0, true, n1, t1));
                    let q = choose|q: int| 0 <= q < x.ss.len() && run(i, #[trigger] x.ss[q], fin, n - x.c - n1, t - t1);
                    assert(paid(p, r, k1, i, x.ss[q], fin, n - x.c - n1, t - t1));
                    assert(k1 * (t - t1) + k1 * t1 == k1 * t) by (nonlinear_arith);
                }
            },
            _ => {},
        }
    }
}

pub proof fn lemma_cert(m: MirCrate, ls: Seq<Seq<u8>>, p: Seq<Vec<u64>>, r: Seq<u64>, k1: u64, fuel: nat)
    requires cert_ok(m, ls, p, r, k1),
    ensures all_paid(runs(m, ls, fuel), p, r, k1),
    decreases fuel,
{
    if fuel > 0 {
        let run = runs(m, ls, (fuel - 1) as nat);
        lemma_cert(m, ls, p, r, k1, (fuel - 1) as nat);
        assert forall|i: nat, k: nat, fin: bool, n: int, t: int| i < p.len() && k < p[i as int]@.len() && p[i as int]@[k as int] != DEAD && #[trigger] runs(m, ls, fuel)(i, k, fin, n, t)
            implies paid(p, r, k1, i, k, fin, n, t) by {
            assert(p[i as int]@.len() > 0);
            assert(inst_ok(m, ls, p, r, k1, i as int));
            let x = blk_of(m, ls, inst_body(m, i)->Some_0, k as int);
            assert(edge_ok(p, r, k1, x, i as int, k as int));
            lemma_blk(run, p, r, k1, x, i, k, fin, n, t);
        }
    }
}

/// A certificate bounds every run of an instance it covers.
pub proof fn lemma_ctl(m: MirCrate, ls: Seq<Seq<u8>>, p: Seq<Vec<u64>>, r: Seq<u64>, k1: u64, i: nat)
    requires cert_ok(m, ls, p, r, k1), i < p.len(), p[i as int]@.len() > 0, p[i as int]@[0] != DEAD,
    ensures ctl_ok(m, ls, i, k1 as nat, p[i as int]@[0] as nat),
{
    assert forall|fin: bool, n: int, t: int, fuel: nat| #[trigger] ctl_run(m, ls, i, 0, fin, n, t, fuel) implies n <= k1 * t + p[i as int]@[0] by {
        lemma_cert(m, ls, p, r, k1, fuel);
        assert(paid(p, r, k1, i, 0, fin, n, t));
    }
}

// ------------------------------------------------------------------ the graph, read off the dump

/// A block of the graph.
pub struct Node { pub c: u64, pub tk: Tk, pub ss: Vec<usize> }

pub open spec fn node_is(x: Node, b: Blk) -> bool {
    x.c == b.c && x.tk == b.tk && x.ss@.len() == b.ss.len() && forall|q: int| 0 <= q < x.ss@.len() ==> (#[trigger] x.ss@[q]) as nat == b.ss[q]
}

/// `g` is the graph of instance `i`.
pub open spec fn graph_is(m: MirCrate, ls: Seq<Seq<u8>>, i: nat, g: Seq<Node>) -> bool {
    inst_body(m, i) matches Some(b) && g.len() == b.blocks@.len()
        && forall|k: int| 0 <= k < g.len() ==> node_is(#[trigger] g[k], blk_of(m, ls, b, k))
}

fn has_line(ls: &Vec<Vec<u8>>, l: &Vec<u8>) -> (r: bool)
    ensures r == views(ls@).contains(l@),
{
    let mut k: usize = 0;
    while k < ls.len()
        invariant k <= ls@.len(), forall|q: int| 0 <= q < k ==> views(ls@)[q] != l@,
        decreases ls.len() - k,
    {
        if bytes_eq(ls[k].as_slice(), l.as_slice()) {
            proof { assert(views(ls@)[k as int] == l@); }
            return true;
        }
        k += 1;
    }
    false
}

/// `a + b`.
fn join2(a: &[u8], b: &[u8]) -> (r: Vec<u8>)
    ensures r@ == a@ + b@,
{
    let mut v: Vec<u8> = Vec::new();
    put(&mut v, a);
    put(&mut v, b);
    proof { assert(v@ =~= a@ + b@); }
    v
}

fn x_listed(ls: &Vec<Vec<u8>>, kw: &[u8], x: &Inst) -> (r: bool)
    ensures r == listed(views(ls@), kw@, *x),
{
    has_line(ls, &join2(kw, x.key.as_slice())) || has_line(ls, &join2(kw, x.name.as_slice()))
}

/// `enter` of every instance.
fn enters(m: &MirCrate, ls: &Vec<Vec<u8>>) -> (r: Vec<Tk>)
    ensures r@.len() == m.insts@.len(), forall|j: int| 0 <= j < r@.len() ==> #[trigger] r@[j] == enter(*m, views(ls@), j as nat),
{
    let mut r: Vec<Tk> = Vec::new();
    while r.len() < m.insts.len()
        invariant r@.len() <= m.insts@.len(), forall|j: int| 0 <= j < r@.len() ==> #[trigger] r@[j] == enter(*m, views(ls@), j as nat),
        decreases m.insts.len() - r.len(),
    {
        let j = r.len();
        let x = &m.insts[j];
        let e = if x_listed(ls, b"tick ", x) { Tk::Tick }
            else if x_listed(ls, b"bulk ", x) { Tk::Bulk }
            else if x_listed(ls, b"const ", x) || x_listed(ls, b"open ", x) { Tk::Const }
            else if x_inst_body(m, j).is_some() { Tk::In(j) }
            else { Tk::Bad };
        r.push(e);
    }
    r
}

fn x_drop_proj(m: &MirCrate, tb: &Tabs, t: Ty, e: &ProjectionElem) -> (r: Option<Ty>)
    requires tabs_ok(*m, *tb),
    ensures r == drop_proj(*m, t, *e),
{
    if let ProjectionElem::Deref = e {
        match t_rigid(m, tb, t) {
            Some(RigidTy::RawPtr(p, _)) => Some(*p),
            Some(RigidTy::Adt(_, ga)) => match t_adt_row(m, tb, t) {
                Some(a) => if a.is_box && ga.0.len() >= 1 {
                    match &ga.0[0] { GenericArgKind::Type(x) => Some(*x), _ => None }
                } else { None },
                None => None,
            },
            _ => t_proj_ty(m, tb, t, e),
        }
    } else { t_proj_ty(m, tb, t, e) }
}

fn x_dropped_ty(m: &MirCrate, tb: &Tabs, b: &Body, p: &Place) -> (r: Option<Ty>)
    requires tabs_ok(*m, *tb),
    ensures r == dropped_ty(*m, *b, *p),
{
    if p.local >= b.locals.len() { return None; }
    let mut u = b.locals[p.local].ty;
    let mut k: usize = 0;
    assert(p.projection@.skip(0) =~= p.projection@);
    while k < p.projection.len()
        invariant k <= p.projection@.len(), tabs_ok(*m, *tb),
            dropped_ty(*m, *b, *p) == drop_along(*m, u, p.projection@.skip(k as int)),
        decreases p.projection.len() - k,
    {
        assert(p.projection@.skip(k as int).skip(1) =~= p.projection@.skip(k as int + 1));
        u = match x_drop_proj(m, tb, u, &p.projection[k]) { Some(v) => v, None => return None };
        k += 1;
    }
    Some(u)
}

fn x_tk(m: &MirCrate, tb: &Tabs, Ghost(ls): Ghost<Seq<Seq<u8>>>, en: &Vec<Tk>, b: &Body, k: &TerminatorKind) -> (r: Tk)
    requires tabs_ok(*m, *tb), en@.len() == m.insts@.len(), forall|j: int| 0 <= j < en@.len() ==> #[trigger] en@[j] == enter(*m, ls, j as nat),
    ensures r == tk_of(*m, ls, *b, *k),
{
    match k {
        TerminatorKind::Goto { .. } | TerminatorKind::SwitchInt { .. } | TerminatorKind::Assert { .. } => Tk::Go,
        TerminatorKind::Return => Tk::Ret,
        TerminatorKind::Resume | TerminatorKind::Abort | TerminatorKind::Unreachable => Tk::Stop,
        TerminatorKind::Drop { place, .. } => match x_dropped_ty(m, tb, b, place) {
            Some(t) => match t_drop_row(m, tb, t) {
                Some(d) => if d.empty { Tk::Go } else {
                    match t_inst_idx(m, tb, d.glue) { Some(j) => if j < en.len() { en[j] } else { Tk::Bad }, None => Tk::Bad }
                },
                None => Tk::Bad,
            },
            None => Tk::Bad,
        },
        TerminatorKind::Call { func, .. } => match t_callee_of(m, tb, func) {
            Some((j, _)) => if j < en.len() { en[j] } else { Tk::Bad },
            None => Tk::Bad,
        },
        TerminatorKind::InlineAsm { .. } | TerminatorKind::Unknown(_) => Tk::Bad,
    }
}

fn x_succs(k: &TerminatorKind) -> (r: Vec<usize>)
    ensures r@.len() == succs(*k).len(), forall|q: int| 0 <= q < r@.len() ==> (#[trigger] r@[q]) as nat == succs(*k)[q],
{
    let mut r: Vec<usize> = Vec::new();
    match k {
        TerminatorKind::Goto { target } | TerminatorKind::Assert { target, .. } | TerminatorKind::Drop { target, .. } => { r.push(*target); },
        TerminatorKind::Call { target, .. } => if let Some(t) = target { r.push(*t); },
        TerminatorKind::SwitchInt { targets, .. } => {
            let bs = &targets.branches;
            let mut q: usize = 0;
            while q < bs.len()
                invariant q <= bs@.len(), r@.len() == q, forall|z: int| 0 <= z < q ==> (#[trigger] r@[z]) == bs@[z].1,
                decreases bs.len() - q,
            {
                r.push(bs[q].1);
                q += 1;
            }
            r.push(targets.otherwise);
        },
        _ => {},
    }
    r
}

fn graph(m: &MirCrate, tb: &Tabs, Ghost(ls): Ghost<Seq<Seq<u8>>>, en: &Vec<Tk>, i: usize) -> (r: Option<Vec<Node>>)
    requires tabs_ok(*m, *tb), en@.len() == m.insts@.len(), forall|j: int| 0 <= j < en@.len() ==> #[trigger] en@[j] == enter(*m, ls, j as nat),
    ensures r matches Some(g) ==> graph_is(*m, ls, i as nat, g@),
{
    let b = match x_inst_body(m, i) { Some(b) => b, None => return None };
    let mut g: Vec<Node> = Vec::new();
    while g.len() < b.blocks.len()
        invariant
            inst_body(*m, i as nat) == Some(*b), g@.len() <= b.blocks@.len(), tabs_ok(*m, *tb),
            en@.len() == m.insts@.len(), forall|j: int| 0 <= j < en@.len() ==> #[trigger] en@[j] == enter(*m, ls, j as nat),
            forall|k: int| 0 <= k < g@.len() ==> node_is(#[trigger] g@[k], blk_of(*m, ls, *b, k)),
        decreases b.blocks.len() - g.len(),
    {
        let x = &b.blocks[g.len()];
        let n = x.statements.len();
        if n >= CAP { return None; }
        g.push(Node { c: n as u64 + 1, tk: x_tk(m, tb, Ghost(ls), en, b, &x.terminator.kind), ss: x_succs(&x.terminator.kind) });
    }
    Some(g)
}

// ------------------------------------------------------------------ the checker

pub const CAP: usize = 0x4000_0000;

/// `me >= w + p[s]` for each successor `s`, `w = a - b`.
fn on_x(pi: &Vec<u64>, me: u64, a: u128, b: u64, ss: &Vec<usize>) -> (r: bool)
    requires a < 0x1_0000_0000_0000_0000_0000,
    ensures r ==> forall|q: int| 0 <= q < ss@.len() ==> (#[trigger] ss@[q]) < pi@.len() && pi@[ss@[q] as int] != DEAD
        && me as int >= a - b + pi@[ss@[q] as int],
{
    let mut q: usize = 0;
    while q < ss.len()
        invariant
            q <= ss@.len(), a < 0x1_0000_0000_0000_0000_0000,
            forall|z: int| 0 <= z < q ==> (#[trigger] ss@[z]) < pi@.len() && pi@[ss@[z] as int] != DEAD
                && me as int >= a - b + pi@[ss@[z] as int],
        decreases ss.len() - q,
    {
        let s = ss[q];
        if s >= pi.len() || pi[s] == DEAD || (me as u128) + (b as u128) < a + (pi[s] as u128) { return false; }
        q += 1;
    }
    true
}

fn edge_x(p: &Vec<Vec<u64>>, r: &Vec<u64>, k1: u64, x: &Node, i: usize, k: usize, Ghost(b): Ghost<Blk>) -> (o: bool)
    requires i < p@.len(), k < p@[i as int]@.len(), r@.len() == p@.len(), node_is(*x, b),
    ensures o ==> edge_ok(p@, r@, k1, b, i as int, k as int),
{
    let me = p[i][k];
    let c = x.c as u128;
    if me == DEAD { return true; }
    if me < x.c { return false; }
    let ok = match x.tk {
        Tk::Bad => false,
        Tk::Stop => true,
        Tk::Ret => me as u128 >= c + r[i] as u128,
        Tk::Go => on_x(&p[i], me, c, 0, &x.ss),
        Tk::Const => on_x(&p[i], me, c + 1, 0, &x.ss),
        Tk::Tick => on_x(&p[i], me, c + 1, k1, &x.ss),
        Tk::Bulk => k1 >= BULK && me as u128 >= c + BULK as u128 && on_x(&p[i], me, c + BULK as u128, 0, &x.ss),
        Tk::In(j) => {
            if j >= p.len() || p[j].len() == 0 || p[j][0] == DEAD { return false; }
            let pj = p[j][0] as u128;
            me as u128 >= c + pj && on_x(&p[i], me, c + pj, r[j], &x.ss)
        },
    };
    proof {
        if ok {
            assert forall|q: int| 0 <= q < b.ss.len() && !(x.tk is Bad || x.tk is Stop || x.tk is Ret) implies
                (#[trigger] b.ss[q]) < p@[i as int]@.len() by { assert(x.ss@[q] as nat == b.ss[q]); }
            assert forall|q: int| 0 <= q < b.ss.len() implies x.ss@[q] as nat == #[trigger] b.ss[q] by {}
        }
    }
    ok
}

/// Instance `i`'s potentials cover its graph.
fn inst_x(m: &MirCrate, Ghost(ls): Ghost<Seq<Seq<u8>>>, g: &Vec<Node>, p: &Vec<Vec<u64>>, r: &Vec<u64>, k1: u64, i: usize) -> (o: bool)
    requires graph_is(*m, ls, i as nat, g@), r@.len() == p@.len(), i < p@.len(),
    ensures o ==> inst_ok(*m, ls, p@, r@, k1, i as int),
{
    if g.len() != p[i].len() { return false; }
    let ghost b = inst_body(*m, i as nat)->Some_0;
    let mut k: usize = 0;
    while k < g.len()
        invariant
            inst_body(*m, i as nat) == Some(b), graph_is(*m, ls, i as nat, g@), r@.len() == p@.len(), i < p@.len(),
            g@.len() == p@[i as int]@.len(), k <= g@.len(),
            forall|z: int| 0 <= z < k ==> edge_ok(p@, r@, k1, #[trigger] blk_of(*m, ls, b, z), i as int, z),
        decreases g.len() - k,
    {
        if !edge_x(p, r, k1, &g[k], i, k, Ghost(blk_of(*m, ls, b, k as int))) { return false; }
        k += 1;
    }
    true
}

/// The graph of each instance entered from a root (an empty row: not entered).
pub open spec fn graphs_ok(m: MirCrate, ls: Seq<Seq<u8>>, gs: Seq<Vec<Node>>) -> bool {
    &&& gs.len() == m.insts@.len()
    &&& forall|i: int| 0 <= i < gs.len() && (#[trigger] gs[i])@.len() > 0 ==> graph_is(m, ls, i as nat, gs[i]@)
}

/// The certificate `p`, `r` holds; else the first instance it does not.
fn cert_x(m: &MirCrate, Ghost(ls): Ghost<Seq<Seq<u8>>>, gs: &Vec<Vec<Node>>, p: &Vec<Vec<u64>>, r: &Vec<u64>, k1: u64) -> (o: Result<(), usize>)
    requires graphs_ok(*m, ls, gs@),
    ensures o is Ok ==> cert_ok(*m, ls, p@, r@, k1),
        o matches Err(i) ==> i < m.insts@.len() || p@.len() != m.insts@.len() || r@.len() != p@.len(),
{
    if p.len() != m.insts.len() || r.len() != p.len() { return Err(0); }
    let mut i: usize = 0;
    while i < p.len()
        invariant
            i <= p@.len(), graphs_ok(*m, ls, gs@), p@.len() == m.insts@.len(), r@.len() == p@.len(),
            forall|z: int| 0 <= z < i && (#[trigger] p@[z])@.len() > 0 ==> inst_ok(*m, ls, p@, r@, k1, z),
        decreases p.len() - i,
    {
        if p[i].len() > 0 {
            if gs[i].len() == 0 || !inst_x(m, Ghost(ls), &gs[i], p, r, k1, i) { return Err(i); }
        }
        i += 1;
    }
    Ok(())
}

// ------------------------------------------------------------------ the solver: nothing here is trusted or specified

pub const NO: i64 = -0x1000_0000_0000_0000;
pub const BIG: i64 = 0x0100_0000_0000_0000;

/// `a + b`, `NO` absorbing, capped.
fn add(a: i64, b: i64) -> (r: i64)
    requires NO <= a <= BIG, NO <= b <= BIG,
    ensures NO <= r <= BIG,
{
    if a == NO || b == NO { return NO; }
    let s = a + b;
    if s > BIG { BIG } else if s < -BIG { -BIG } else { s }
}

fn max(a: i64, b: i64) -> (r: i64)
    ensures r == a || r == b, r >= a, r >= b,
{
    if a > b { a } else { b }
}

pub open spec fn in_cap(v: Seq<i64>) -> bool { forall|k: int| 0 <= k < v.len() ==> NO <= #[trigger] v[k] <= BIG }

fn fill(n: usize, x: i64) -> (r: Vec<i64>)
    requires NO <= x <= BIG,
    ensures r@.len() == n, in_cap(r@),
{
    let mut v: Vec<i64> = Vec::new();
    while v.len() < n
        invariant v@.len() <= n, in_cap(v@), NO <= x <= BIG,
        decreases n - v.len(),
    {
        v.push(x);
    }
    v
}

/// Per instance: `net`, the most steps less `k1` per tick from entry to return (`NO`: none found yet), and `peak`, the most
/// of that at any point on the way.
pub struct Sol { pub net: Vec<i64>, pub peak: Vec<i64> }

pub open spec fn sol_ok(s: Sol, n: nat) -> bool { s.net@.len() == n && s.peak@.len() == n && in_cap(s.net@) && in_cap(s.peak@) }

/// The most of `v` over `ss`.
fn best(v: &Vec<i64>, ss: &Vec<usize>) -> (r: i64)
    requires in_cap(v@),
    ensures NO <= r <= BIG,
{
    let mut b = NO;
    let mut q: usize = 0;
    while q < ss.len()
        invariant in_cap(v@), NO <= b <= BIG,
        decreases ss.len() - q,
    {
        if ss[q] < v.len() { b = max(b, v[ss[q]]); }
        q += 1;
    }
    b
}

/// The blocks a run from block 0 can come to.
fn alive(g: &Vec<Node>) -> (r: Vec<bool>)
    ensures r@.len() == g@.len(),
{
    let n = g.len();
    let mut r: Vec<bool> = Vec::new();
    while r.len() < n
        invariant r@.len() <= n,
        decreases n - r.len(),
    { r.push(false); }
    let mut st: Vec<usize> = Vec::new();
    st.push(0);
    let mut fuel: usize = CAP;
    while st.len() > 0 && fuel > 0
        invariant r@.len() == n, n == g@.len(),
        decreases fuel,
    {
        fuel -= 1;
        if let Some(k) = st.pop() {
            if k < n && !r[k] {
                r.set(k, true);
                let ss = &g[k].ss;
                let mut q: usize = 0;
                while q < ss.len()
                    decreases ss.len() - q,
                {
                    st.push(ss[q]);
                    q += 1;
                }
            }
        }
    }
    r
}

/// Longest paths of one graph given the callees': `(q, s, settled)`, per block to the return and to any point.
fn relax(g: &Vec<Node>, lv: &Vec<bool>, so: &Sol, k1: i64) -> (r: (Vec<i64>, Vec<i64>, bool))
    requires sol_ok(*so, so.net@.len()), 0 <= k1 <= BIG, lv@.len() == g@.len(),
    ensures r.0@.len() == g@.len(), r.1@.len() == g@.len(), in_cap(r.0@), in_cap(r.1@),
{
    let n = g.len();
    let mut q = fill(n, NO);
    let mut s = fill(n, 0);
    if n >= CAP { return (q, s, false); }
    let mut pass: usize = 0;
    let mut moved = true;
    while moved && pass < n + 2
        invariant n < CAP, n == g@.len(), lv@.len() == n, q@.len() == n, s@.len() == n, in_cap(q@), in_cap(s@), sol_ok(*so, so.net@.len()), 0 <= k1 <= BIG,
        decreases n + 2 - pass,
    {
        moved = false;
        let mut k = n;
        while k > 0
            invariant k <= n, n == g@.len(), lv@.len() == n, q@.len() == n, s@.len() == n, in_cap(q@), in_cap(s@), sol_ok(*so, so.net@.len()), 0 <= k1 <= BIG,
            decreases k,
        {
            k -= 1;
            if !lv[k] { continue; }
            let x = &g[k];
            let c: i64 = if x.c < 0x1000_0000 { x.c as i64 } else { BIG };
            let (w, top) = match x.tk {
                Tk::Tick => (add(c, 1 - k1), c),
                Tk::Const => (add(c, 1), c),
                Tk::Bulk => (add(c, BULK as i64), add(c, BULK as i64)),
                Tk::In(j) => if j < so.net.len() { (add(c, so.net[j]), add(c, so.peak[j])) } else { (c, c) },
                _ => (c, c),
            };
            let qk = if matches!(x.tk, Tk::Ret) { c } else { add(w, best(&q, &x.ss)) };
            let sk = max(max(c, top), add(w, best(&s, &x.ss)));
            if qk > q[k] { q.set(k, qk); moved = true; }
            if sk > s[k] { s.set(k, sk); moved = true; }
        }
        pass += 1;
    }
    (q, s, !moved)
}

/// The instances `gs` enters, callees before callers where there is no cycle.
fn post_order(gs: &Vec<Vec<Node>>, lv: &Vec<Vec<bool>>, roots: &Vec<usize>) -> (r: Vec<usize>)
    ensures forall|k: int| 0 <= k < r@.len() ==> (#[trigger] r@[k]) < gs@.len(),
{
    let n = gs.len();
    let mut seen: Vec<bool> = Vec::new();
    while seen.len() < n
        invariant seen@.len() <= n,
        decreases n - seen.len(),
    { seen.push(false); }
    let mut out: Vec<usize> = Vec::new();
    // (instance, next block to look at)
    let mut st: Vec<(usize, usize)> = Vec::new();
    let mut a: usize = 0;
    while a < roots.len()
        invariant n == gs@.len(), seen@.len() == n, forall|k: int| 0 <= k < st@.len() ==> (#[trigger] st@[k]).0 < n,
        decreases roots.len() - a,
    {
        if roots[a] < n && !seen[roots[a]] { st.push((roots[a], 0)); seen.set(roots[a], true); }
        a += 1;
    }
    let mut fuel: usize = CAP;
    while st.len() > 0 && fuel > 0
        invariant n == gs@.len(), seen@.len() == n, forall|k: int| 0 <= k < out@.len() ==> (#[trigger] out@[k]) < n,
            forall|k: int| 0 <= k < st@.len() ==> (#[trigger] st@[k]).0 < n,
        decreases fuel,
    {
        fuel -= 1;
        let e = st.len() - 1;
        let (i, k) = st[e];
        if k >= gs[i].len() {
            out.push(i);
            st.pop();
        } else {
            st.set(e, (i, k + 1));
            if !(i < lv.len() && k < lv[i].len() && lv[i][k]) { continue; }
            if let Tk::In(j) = gs[i][k].tk {
                if j < n && !seen[j] { seen.set(j, true); st.push((j, 0)); }
            }
        }
    }
    out
}

pub open spec fn lives_ok(gs: Seq<Vec<Node>>, lv: Seq<Vec<bool>>) -> bool {
    lv.len() == gs.len() && forall|i: int| 0 <= i < gs.len() ==> (#[trigger] lv[i])@.len() == gs[i]@.len()
}

fn lives(gs: &Vec<Vec<Node>>) -> (r: Vec<Vec<bool>>)
    ensures lives_ok(gs@, r@),
{
    let mut r: Vec<Vec<bool>> = Vec::new();
    while r.len() < gs.len()
        invariant r@.len() <= gs@.len(), forall|i: int| 0 <= i < r@.len() ==> (#[trigger] r@[i])@.len() == gs@[i]@.len(),
        decreases gs.len() - r.len(),
    { r.push(alive(&gs[r.len()])); }
    r
}

/// The certificate the paths give, and the instances with a cycle that no tick pays (taken as free where they are called,
/// to find the next): the checker decides.
pub struct Guess { pub p: Vec<Vec<u64>>, pub r: Vec<u64>, pub unpaid: Vec<usize> }

fn up(x: i64) -> u64 { if x > 0 { x as u64 } else { 0 } }

fn solve(gs: &Vec<Vec<Node>>, lv: &Vec<Vec<bool>>, ord: &Vec<usize>, k1: u64) -> (o: Guess)
    requires lives_ok(gs@, lv@),
        forall|k: int| 0 <= k < ord@.len() ==> (#[trigger] ord@[k]) < gs@.len(),
    ensures o.p@.len() == gs@.len(), o.r@.len() == gs@.len(),
{
    let n = gs.len();
    let k1i: i64 = if k1 < 0x1_0000_0000 { k1 as i64 } else { 0x1_0000_0000 };
    let mut so = Sol { net: fill(n, NO), peak: fill(n, 0) };
    let mut off: Vec<bool> = Vec::new();
    while off.len() < n
        invariant off@.len() <= n,
        decreases n - off.len(),
    { off.push(false); }
    let mut unpaid: Vec<usize> = Vec::new();
    let mut fuel: usize = 20000;
    let mut round: usize = 0;
    let mut open = true;  // instances not found to return are still to be taken as net 0
    let mut go = true;
    while go && fuel > 0
        invariant lives_ok(gs@, lv@), n == gs@.len(), off@.len() == n, sol_ok(so, n as nat), 0 <= k1i <= 0x1_0000_0000, round <= 60,
            forall|k: int| 0 <= k < ord@.len() ==> (#[trigger] ord@[k]) < n,
        decreases fuel,
    {
        fuel -= 1;
        let mut moved = false;
        let mut a: usize = 0;
        while a < ord.len()
            invariant lives_ok(gs@, lv@), n == gs@.len(), off@.len() == n, sol_ok(so, n as nat), 0 <= k1i <= 0x1_0000_0000, round <= 60,
                forall|k: int| 0 <= k < ord@.len() ==> (#[trigger] ord@[k]) < n,
            decreases ord.len() - a,
        {
            let i = ord[a];
            if !off[i] && gs[i].len() > 0 {
                let (q, s, settled) = relax(&gs[i], &lv[i], &so, k1i);
                let up1 = q[0] > so.net[i] || s[0] > so.peak[i];
                // an own cycle, or the first of the instances of a recursion that still grow
                if !settled || (up1 && round == 60) {
                    off.set(i, true);
                    unpaid.push(i);
                    so.net.set(i, 0);
                    so.peak.set(i, 0);
                    round = 0;
                    moved = true;
                } else if up1 {
                    so.net.set(i, max(so.net[i], q[0]));
                    so.peak.set(i, max(so.peak[i], s[0]));
                    moved = true;
                }
            }
            a += 1;
        }
        if round < 60 { round += 1; }
        if !moved {
            if open {
                open = false;
                round = 0;
                let mut a: usize = 0;
                while a < ord.len()
                    invariant sol_ok(so, n as nat), forall|k: int| 0 <= k < ord@.len() ==> (#[trigger] ord@[k]) < n,
                    decreases ord.len() - a,
                {
                    if so.net[ord[a]] == NO { so.net.set(ord[a], 0); }
                    a += 1;
                }
            } else { go = false; }
        }
    }
    let mut p: Vec<Vec<u64>> = Vec::new();
    let mut r: Vec<u64> = Vec::new();
    while p.len() < n
        invariant p@.len() <= n, r@.len() == p@.len(),
        decreases n - p.len(),
    { p.push(Vec::new()); r.push(0); }
    let mut a: usize = 0;
    while a < ord.len()
        invariant lives_ok(gs@, lv@), n == gs@.len(), p@.len() == n, r@.len() == n, sol_ok(so, n as nat), 0 <= k1i <= 0x1_0000_0000,
            forall|k: int| 0 <= k < ord@.len() ==> (#[trigger] ord@[k]) < n,
        decreases ord.len() - a,
    {
        let i = ord[a];
        if gs[i].len() > 0 {
            let (q, s, _) = relax(&gs[i], &lv[i], &so, k1i);
            // what is left at a return: `p[0] - r` is the net cost
            let ri = max(0, max(0, s[0]) - (if q[0] < -BIG { 0 } else { q[0] }));
            let mut pi: Vec<u64> = Vec::new();
            while pi.len() < gs[i].len()
                invariant lives_ok(gs@, lv@), pi@.len() <= gs@[i as int]@.len(), q@.len() == gs@[i as int]@.len(), s@.len() == q@.len(), i < gs@.len(),
                    in_cap(q@), in_cap(s@), 0 <= ri <= 2 * BIG,
                decreases gs@[i as int]@.len() - pi@.len(),
            {
                let k = pi.len();
                let v = if q[k] == NO { s[k] } else { max(s[k], q[k] + ri) };
                pi.push(if lv[i][k] { up(v) } else { DEAD });
            }
            p.set(i, pi);
            r.set(i, up(ri));
        }
        a += 1;
    }
    Guess { p, r, unpaid }
}

// ------------------------------------------------------------------ the check of one dump

/// `bound K1 K0`.
pub open spec fn bound_line(k1: nat, k0: nat) -> Seq<u8> { b"bound "@ + digits(k1) + b" "@ + digits(k0) }

/// `l` is a `root` line that names an instance of the dump.
pub open spec fn met(m: MirCrate, l: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < m.insts@.len() && listed(seq![l], b"root "@, #[trigger] m.insts@[i])
}

/// Every `root` line's instances keep `ctl_ok`; there is one, and no `root` line names nothing (a renamed fn is not lost).
pub open spec fn roots_ok(m: MirCrate, ls: Seq<Seq<u8>>, k1: nat, k0: nat) -> bool {
    &&& forall|k: int| 0 <= k < ls.len() && starts(#[trigger] ls[k], b"root "@) ==> met(m, ls[k])
    &&& exists|i: int| 0 <= i < m.insts@.len() && listed(ls, b"root "@, #[trigger] m.insts@[i])
    &&& forall|i: int| 0 <= i < m.insts@.len() && listed(ls, b"root "@, #[trigger] m.insts@[i]) ==> ctl_ok(m, ls, i as nat, k1, k0)
}

/// **The program in `dump` takes at most `K1` steps per tick and `K0` more**, from each instance a `root` line of `rows`
/// names, `K1` and `K0` the numbers of a `bound` line of `rows`.
pub open spec fn ctl_claim(dump: Seq<u8>, rows: Seq<u8>) -> bool {
    let ls = split(rows, 10u8);
    exists|j: Json, m: MirCrate, k1: nat, k0: nat| #![trigger decode_crate(j, m), bound_line(k1, k0)]
        print(j) == dump && decode_crate(j, m) && ls.contains(bound_line(k1, k0)) && roots_ok(m, ls, k1, k0)
}

/// The number at `*k`, which moves past it.
fn num(l: &Vec<u8>, k: &mut usize) -> (n: u64)
    ensures n < 0x1_0000_0000,
{
    let mut n: u64 = 0;
    while *k < l.len() && l[*k] >= 48 && l[*k] <= 57 && n < 0x1000_0000
        invariant n < 0x1_0000_0000,
        decreases l.len() - *k,
    {
        n = n * 10 + (l[*k] - 48) as u64;
        *k += 1;
    }
    n
}

/// The numbers of the first `bound` line.
fn bound(ls: &Vec<Vec<u8>>) -> (r: Option<(u64, u64)>)
    ensures r matches Some((a, b)) ==> views(ls@).contains(bound_line(a as nat, b as nat)),
{
    let mut q: usize = 0;
    while q < ls.len()
        decreases ls.len() - q,
    {
        if starts_pub(&ls[q], b"bound ") {
            let mut k: usize = 6;
            let a = num(&ls[q], &mut k);
            if k < ls[q].len() { k += 1; }
            let b = num(&ls[q], &mut k);
            let t = join2(join2(join2(b"bound ", dec(a).as_slice()).as_slice(), b" ").as_slice(), dec(b).as_slice());
            if bytes_eq(t.as_slice(), ls[q].as_slice()) {
                proof { assert(views(ls@)[q as int] == bound_line(a as nat, b as nat)); }
                return Some((a, b));
            }
            return None;
        }
        q += 1;
    }
    None
}

/// The instances of the `root` lines.
fn roots(m: &MirCrate, ls: &Vec<Vec<u8>>) -> (r: Vec<usize>)
    ensures
        forall|k: int| 0 <= k < r@.len() ==> (#[trigger] r@[k]) < m.insts@.len() && listed(views(ls@), b"root "@, m.insts@[r@[k] as int]),
        forall|i: int| 0 <= i < m.insts@.len() && listed(views(ls@), b"root "@, #[trigger] m.insts@[i]) ==> r@.contains(i as usize),
{
    let mut r: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < m.insts.len()
        invariant
            i <= m.insts@.len(),
            forall|k: int| 0 <= k < r@.len() ==> (#[trigger] r@[k]) < m.insts@.len() && listed(views(ls@), b"root "@, m.insts@[r@[k] as int]),
            forall|z: int| 0 <= z < i && listed(views(ls@), b"root "@, #[trigger] m.insts@[z]) ==> r@.contains(z as usize),
        decreases m.insts.len() - i,
    {
        if x_listed(ls, b"root ", &m.insts[i]) {
            let ghost o = r@;
            r.push(i);
            proof {
                assert(r@[o.len() as int] == i);
                assert forall|z: usize| o.contains(z) implies r@.contains(z) by {
                    let k = choose|k: int| 0 <= k < o.len() && o[k] == z;
                    assert(r@[k] == z);
                }
            }
        }
        i += 1;
    }
    r
}

/// The first `root` line that names nothing.
fn unmet(m: &MirCrate, ls: &Vec<Vec<u8>>) -> (r: Option<usize>)
    ensures
        r is None ==> forall|k: int| 0 <= k < ls@.len() && starts(#[trigger] views(ls@)[k], b"root "@) ==> met(*m, views(ls@)[k]),
        r matches Some(k) ==> k < ls@.len(),
{
    let mut k: usize = 0;
    while k < ls.len()
        invariant
            k <= ls@.len(),
            forall|z: int| 0 <= z < k && starts(#[trigger] views(ls@)[z], b"root "@) ==> met(*m, views(ls@)[z]),
        decreases ls.len() - k,
    {
        if starts_pub(&ls[k], b"root ") {
            let mut one: Vec<Vec<u8>> = Vec::new();
            one.push(join2(ls[k].as_slice(), b""));
            assert(views(one@) =~= seq![views(ls@)[k as int]]) by { assert(one@[0]@ =~= ls@[k as int]@); }
            let mut i: usize = 0;
            while i < m.insts.len() && !x_listed(&one, b"root ", &m.insts[i])
                invariant
                    i <= m.insts@.len(),
                decreases m.insts.len() - i,
            {
                i += 1;
            }
            if i == m.insts.len() { return Some(k); }
            assert(met(*m, views(ls@)[k as int]));
        }
        k += 1;
    }
    None
}

/// The graphs of every instance entered from `roots`.
fn graphs(m: &MirCrate, tb: &Tabs, Ghost(ls): Ghost<Seq<Seq<u8>>>, en: &Vec<Tk>, roots: &Vec<usize>) -> (r: Vec<Vec<Node>>)
    requires tabs_ok(*m, *tb), en@.len() == m.insts@.len(), forall|j: int| 0 <= j < en@.len() ==> #[trigger] en@[j] == enter(*m, ls, j as nat),
    ensures graphs_ok(*m, ls, r@),
{
    let n = m.insts.len();
    let mut gs: Vec<Vec<Node>> = Vec::new();
    let mut seen: Vec<bool> = Vec::new();
    while gs.len() < n
        invariant gs@.len() <= n, seen@.len() == gs@.len(), n == m.insts@.len(), forall|i: int| 0 <= i < gs@.len() ==> (#[trigger] gs@[i])@.len() == 0,
        decreases n - gs.len(),
    { gs.push(Vec::new()); seen.push(false); }
    let mut st: Vec<usize> = Vec::new();
    let mut a: usize = 0;
    while a < roots.len()
        decreases roots.len() - a,
    { st.push(roots[a]); a += 1; }
    let mut fuel: usize = CAP;
    while st.len() > 0 && fuel > 0
        invariant n == m.insts@.len(), seen@.len() == n, graphs_ok(*m, ls, gs@), tabs_ok(*m, *tb), en@.len() == m.insts@.len(),
            forall|j: int| 0 <= j < en@.len() ==> #[trigger] en@[j] == enter(*m, ls, j as nat),
        decreases fuel,
    {
        fuel -= 1;
        if let Some(i) = st.pop() {
            if i < n && !seen[i] {
                seen.set(i, true);
                if let Some(g) = graph(m, tb, Ghost(ls), en, i) {
                    let lv = alive(&g);
                    let mut k: usize = 0;
                    while k < g.len()
                        invariant lv@.len() == g@.len(),
                        decreases g.len() - k,
                    {
                        if lv[k] { if let Tk::In(j) = g[k].tk { st.push(j); } }
                        k += 1;
                    }
                    gs.set(i, g);
                }
            }
        }
    }
    gs
}

fn line(out: &mut Vec<u8>, a: &[u8], b: &[u8]) {
    put(out, a);
    put(out, b);
    out.push(10u8);
}

/// What stands in the way, one line each: a terminator that names no code, an instance without a paid cost, a root with
/// none, an `open` row in use.
fn why(m: &MirCrate, ls: &Vec<Vec<u8>>, gs: &Vec<Vec<Node>>, ord: &Vec<usize>, unpaid: &Vec<usize>, al: &Vec<Vec<bool>>, out: &mut Vec<u8>)
    requires lives_ok(gs@, al@), forall|k: int| 0 <= k < ord@.len() ==> (#[trigger] ord@[k]) < gs@.len(), gs@.len() == m.insts@.len(),
{
    let mut a: usize = 0;
    while a < unpaid.len()
        decreases unpaid.len() - a,
    {
        if unpaid[a] < m.insts.len() { line(out, b"unpaid ", m.insts[unpaid[a]].name.as_slice()); }
        a += 1;
    }
    let mut a: usize = 0;
    while a < ord.len()
        invariant lives_ok(gs@, al@), forall|k: int| 0 <= k < ord@.len() ==> (#[trigger] ord@[k]) < gs@.len(), gs@.len() == m.insts@.len(),
        decreases ord.len() - a,
    {
        let i = ord[a];
        let mut k: usize = 0;
        while k < gs[i].len()
            invariant lives_ok(gs@, al@), i < gs@.len(), gs@.len() == m.insts@.len(),
            decreases gs@[i as int]@.len() - k,
        {
            if !al[i][k] {
            } else if let Tk::Bad = gs[i][k].tk {
                put(out, b"unknown bb");
                put(out, dec(k as u64).as_slice());
                line(out, b" ", m.insts[i].name.as_slice());
            }
            k += 1;
        }
        a += 1;
    }
}

/// The check: the report, and whether the claim holds of the two files.
pub fn ctl_pipeline(dump: &[u8], rows: &[u8]) -> (r: Result<(Vec<u8>, bool), Vec<u8>>)
    ensures r matches Ok((_, true)) ==> ctl_claim(dump@, rows@),
{
    let j = match parse(dump) { Some(j) => j, None => return Err(cat(b"dump: not JSON in the dump's subset", b"")) };
    let ghost jj = j;
    let m = match decode(j) { Some(m) => m, None => return Err(cat(b"dump: does not decode as a MIR crate", b"")) };
    let tb = match tabs(&m) { Some(t) => t, None => return Err(cat(b"dump: a table id past ID_CAP", b"")) };
    let lv = split_exec(rows, 10u8);
    let ghost ls = views(lv@);
    let (k1, k0) = match bound(&lv) { Some(x) => x, None => return Err(cat(b"rows: no line `bound K1 K0`", b"")) };
    let rs = roots(&m, &lv);
    if rs.len() == 0 { return Err(cat(b"rows: no `root` line names an instance", b"")); }
    if let Some(k) = unmet(&m, &lv) { return Err(cat(b"rows: names nothing in the dump: ", lv[k].as_slice())); }
    let en = enters(&m, &lv);
    let gs = graphs(&m, &tb, Ghost(ls), &en, &rs);
    let al = lives(&gs);
    let ord = post_order(&gs, &al, &rs);
    let sol = solve(&gs, &al, &ord, k1);
    let mut out: Vec<u8> = Vec::new();
    let mut ok = match cert_x(&m, Ghost(ls), &gs, &sol.p, &sol.r, k1) {
        Ok(()) => true,
        Err(i) => { if i < m.insts.len() { line(&mut out, b"first refused ", m.insts[i].name.as_slice()); } false },
    };
    let ghost cert = ok;
    let mut a: usize = 0;
    let mut most: u64 = 0;
    while a < rs.len()
        invariant
            a <= rs@.len(), sol.p@.len() == m.insts@.len(),
            forall|k: int| 0 <= k < rs@.len() ==> (#[trigger] rs@[k]) < m.insts@.len(),
            ok ==> cert && forall|z: int| 0 <= z < a ==> sol.p@[(#[trigger] rs@[z]) as int]@.len() > 0 && sol.p@[rs@[z] as int]@[0] != DEAD
                && sol.p@[rs@[z] as int]@[0] <= k0,
        decreases rs.len() - a,
    {
        let i = rs[a];
        if sol.p[i].len() == 0 { line(&mut out, b"no body ", m.insts[i].name.as_slice()); ok = false; }
        else {
            if sol.p[i][0] > most { most = sol.p[i][0]; }
            if sol.p[i][0] == DEAD || sol.p[i][0] > k0 { ok = false; }
        }
        a += 1;
    }
    why(&m, &lv, &gs, &ord, &sol.unpaid, &al, &mut out);
    put(&mut out, b"bodies ");
    line(&mut out, dec(ord.len() as u64).as_slice(), b"");
    put(&mut out, b"steps <= ");
    put(&mut out, dec(k1).as_slice());
    line(&mut out, b" * ticks + ", dec(most).as_slice());
    proof {
        if ok {
            assert(listed(ls, b"root "@, m.insts@[rs@[0] as int]));
            assert forall|i: int| 0 <= i < m.insts@.len() && listed(ls, b"root "@, #[trigger] m.insts@[i]) implies ctl_ok(m, ls, i as nat, k1 as nat, k0 as nat) by {
                assert(rs@.contains(i as usize));
                let z = choose|z: int| 0 <= z < rs@.len() && rs@[z] == i as usize;
                assert(rs@[z] as int == i);
                lemma_ctl(m, ls, sol.p@, sol.r@, k1, i as nat);
                assert forall|fin: bool, n: int, t: int, fuel: nat| #[trigger] ctl_run(m, ls, i as nat, 0, fin, n, t, fuel) implies n <= k1 as nat * t + k0 as nat by {}
            }
            assert(roots_ok(m, ls, k1 as nat, k0 as nat));
            assert(decode_crate(jj, m) && ls.contains(bound_line(k1 as nat, k0 as nat)));
        }
    }
    Ok((out, ok))
}

} // verus!

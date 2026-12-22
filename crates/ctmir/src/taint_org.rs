//! The secret-reach check's pointer origins (verified against `g_closed`): per dump, which locals may hold a pointer into
//! memory the reach cannot follow (a static, a thread-local, an exposed address, or memory a callee with no body hands
//! out). The reach's alias rules follow a pointer only through the locals it passes; a secret written through a pointer
//! of such an origin lands where no rule follows it, so the verdict fails a tainted local that may hold one
//! (`taint::sites_ok`). The table does not depend on the taint and covers every fn with a body, ct-check's roots too.
//!
//! A local is marked (`g`) when, in a fn with a body:
//! - an assignment's rvalue reads a static or a thread-local (`glob_rv`), makes a pointer from an exposed address, or
//!   reads a base local that is marked; and, when the place local is marked and not free, each base local the alias
//!   rule names (`alias_ok`): what is stored through a pointer lands in what it points to;
//! - a `copy_nonoverlapping` (as `*dst = *src`): `dst`'s base when `src`'s is marked, and back as the alias rule;
//! - a call's destination, when an argument or the fn operand is marked, when the callee cannot be seen (`unseen`: no
//!   target, or a target with no body that no `fresh` entry names), or when the callee's return local is; each of its
//!   non-free argument locals, when one of those holds or the destination is marked and not free (the callee may store
//!   what it holds through any of them); each local of argument `k` when the callee's parameter `k + 1` is marked (the
//!   callee stores such a pointer through it); and the callee's parameter `k + 1` when a local of argument `k` is (the
//!   callee writes through what it is handed);
//! - a dropped place's local, when its glue's parameter is marked, its glue cannot be seen, or the glue is not found; and
//!   the glue's parameter when the dropped place's local is.
//!
//! A local whose type holds no pointer (`pfree`) needs no mark: the rules hold of it as marked.
//!
//! A fn with no body is vouched (`vouched`) when the heap model (`sem_heap`: the allocator shims, `write_bytes`,
//! `size_of_val`, `align_of_val`, `handle_error`) has a row for it, whose `lemma_heap_fresh` proves that the pointer it
//! returns is null or into a fresh block and that it writes only into its arguments' blocks and the fresh one, bytes
//! taken from them or from its scalar arguments; or when a `fresh` entry (`tools/ct-driver/taint.txt`, a reviewed claim
//! the ratchet counts) names it, claiming the same.
#[allow(unused_imports)]
use crate::look::*;
use crate::mir::*;
#[allow(unused_imports)]
use crate::policy::*;
#[cfg(verus_keep_ghost)]
use crate::rel::fn_path;
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[allow(unused_imports)]
use crate::taint::*;
use crate::taint_len::{x_op_base, x_op_proj, x_rv_bases, x_rv_proj};
#[allow(unused_imports)]
use crate::taint_run::*;
#[allow(unused_imports)]
use crate::taint_x::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ the rules

/// Fn `j` has no body, and the heap model (`sem_heap::heap_fn`, whose `lemma_heap_fresh` proves what a `fresh` entry
/// claims) has a row for it or a `fresh` entry names it.
pub open spec fn vouched(m: MirCrate, tp: TPol, j: nat) -> bool {
    inst_body(m, j) is None && (crate::sem_heap::heap_fn(fn_path(m, j)) is Some || has(tp.freshes@, fn_path(m, j)))
}

/// The call's callee is one whose results the rules cannot see: no target, or a target with no body and no `fresh` entry.
pub open spec fn unseen(m: MirCrate, tp: TPol, func: Operand, n: nat) -> bool {
    match call_target(m, func, n) { Some(j) => inst_body(m, j) is None && !vouched(m, tp, j), None => true }
}

/// The type holds no pointer (to data): a scalar, a fn, `!`, or a pattern type, an array, a slice, a tuple, a struct or
/// an enum built of such, within `fuel` levels.
pub open spec fn ptr_free(m: MirCrate, t: Ty, fuel: nat) -> bool
    decreases fuel,
{
    if fuel == 0 { false } else {
        let f = (fuel - 1) as nat;
        match rigid(m, t) {
            Some(r) => match r {
                RigidTy::Bool | RigidTy::Char | RigidTy::Int(_) | RigidTy::Uint(_) | RigidTy::Float(_) | RigidTy::Never
                | RigidTy::FnDef(_, _) | RigidTy::FnPtr(_) => true,
                RigidTy::Pat(e, _) => ptr_free(m, e, f),
                RigidTy::Array(e, _) => ptr_free(m, e, f),
                RigidTy::Slice(e) => ptr_free(m, e, f),
                RigidTy::Tuple(ts) => forall|k: int| 0 <= k < ts@.len() ==> ptr_free(m, #[trigger] ts@[k], f),
                RigidTy::Adt(_, _) => match adt_row(m, t) {
                    Some(a) => (a.kind is Struct || a.kind is Enum) && !a.is_box
                        && forall|v: int, k: int| 0 <= v < a.variants@.len() && 0 <= k < a.variants@[v].fields@.len()
                            ==> ptr_free(m, #[trigger] a.variants@[v].fields@[k], f),
                    None => false,
                },
                _ => false,
            },
            None => false,
        }
    }
}

/// The fuel of `ptr_free` in the check.
pub open spec fn pfuel() -> nat { 8 }

/// Local `l` of body `b` holds no pointer: no rule needs to mark it.
pub open spec fn pfree(m: MirCrate, b: Body, l: nat) -> bool { l < b.locals@.len() && ptr_free(m, b.locals@[l as int].ty, pfuel()) }

/// Local `l` of fn `i` is marked, or holds no pointer.
pub open spec fn gm(m: MirCrate, g: Seq<Seq<bool>>, i: nat, b: Body, l: nat) -> bool { pfree(m, b, l) || in_t(g, i as int, l as int) }

/// The rvalue makes a pointer the reach cannot follow: it reads a static or a thread-local, or makes a pointer from an
/// exposed address. A pointer transmuted from an integer has no provenance (`ptr::without_provenance`): it can access no
/// memory, so it needs no mark.
pub open spec fn org_rv(m: MirCrate, rv: Rvalue) -> bool {
    glob_rv(m, rv) || rv matches Rvalue::Cast(CastKind::PointerWithExposedProvenance, _, _)
}

pub open spec fn g_stmt(m: MirCrate, g: Seq<Seq<bool>>, i: nat, b: Body, s: Statement) -> bool {
    match s.kind {
        StatementKind::Assign(p, rv) => {
            &&& (org_rv(m, rv) || any_t(g, i, rv_bases(rv))) ==> gm(m, g, i, b, p.local as nat)
            &&& !lfree(m, b, p.local as nat) && in_t(g, i as int, p.local as int)
                ==> forall|k: int| 0 <= k < rv_bases(rv).len() && alias_ok(m, b, rv, #[trigger] rv_bases(rv)[k])
                    ==> gm(m, g, i, b, rv_bases(rv)[k])
        },
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) => {
            &&& forall|d: int| 0 <= d < op_base(c.dst).len() && any_t(g, i, op_base(c.src)) ==> gm(m, g, i, b, #[trigger] op_base(c.dst)[d])
            &&& forall|d: int, k: int| 0 <= d < op_base(c.dst).len() && 0 <= k < op_base(c.src).len()
                && in_t(g, i as int, #[trigger] op_base(c.dst)[d] as int) && (!lfree(m, b, op_base(c.dst)[d]) || op_proj(c.dst))
                && (!lfree(m, b, #[trigger] op_base(c.src)[k]) || op_proj(c.src)) ==> gm(m, g, i, b, op_base(c.src)[k])
        },
        _ => true,
    }
}

/// Some argument's local is marked.
pub open spec fn g_args(g: Seq<Seq<bool>>, i: nat, args: Seq<Operand>) -> bool {
    exists|k: int| 0 <= k < args.len() && #[trigger] any_t(g, i, op_locals(args[k]))
}

/// The call hands out a pointer the reach cannot follow: an argument or the fn operand holds one, the callee is unseen,
/// or the callee's return local may hold one.
pub open spec fn g_in(m: MirCrate, tp: TPol, g: Seq<Seq<bool>>, i: nat, func: Operand, args: Seq<Operand>) -> bool {
    ||| g_args(g, i, args) || any_t(g, i, op_locals(func)) || unseen(m, tp, func, args.len())
    ||| call_target(m, func, args.len()) matches Some(j) && inst_body(m, j) is Some && in_t(g, j as int, 0)
}

pub open spec fn g_call(m: MirCrate, tp: TPol, g: Seq<Seq<bool>>, i: nat, b: Body, func: Operand, args: Seq<Operand>, dest: Place) -> bool {
    let d = dest.local as nat;
    &&& g_in(m, tp, g, i, func, args) ==> gm(m, g, i, b, d)
    &&& (g_in(m, tp, g, i, func, args) || (in_t(g, i as int, d as int) && !lfree(m, b, d))) ==>
        forall|k: int, q: int| 0 <= k < args.len() && 0 <= q < op_locals(args[k]).len() && !lfree(m, b, #[trigger] op_locals(args[k])[q])
            ==> gm(m, g, i, b, op_locals(args[k])[q])
    &&& forall|k: int, q: int| 0 <= k < args.len() && 0 <= q < op_locals(args[k]).len()
        && (call_target(m, func, args.len()) matches Some(j) && inst_body(m, j) is Some && in_t(g, j as int, k + 1))
        ==> gm(m, g, i, b, #[trigger] op_locals(args[k])[q])
    &&& match call_target(m, func, args.len()) {
        Some(j) => inst_body(m, j) is Some ==> forall|k: int| 0 <= k < args.len() && #[trigger] any_t(g, i, op_locals(args[k]))
            ==> gm(m, g, j, inst_body(m, j)->Some_0, (k + 1) as nat),
        None => true,
    }
}

/// The drop rule: the glue's parameter marked, or the glue unseen (not found, or with no body and no `fresh` entry); and
/// the glue's parameter marked when the dropped place's local is.
pub open spec fn g_drop(m: MirCrate, tp: TPol, g: Seq<Seq<bool>>, i: nat, b: Body, p: Place) -> bool {
    match drop_target(m, b, p) {
        Some(Some(gl)) => {
            &&& ((inst_body(m, gl) is Some && in_t(g, gl as int, 1)) || (inst_body(m, gl) is None && !vouched(m, tp, gl)))
                ==> gm(m, g, i, b, p.local as nat)
            &&& in_t(g, i as int, p.local as int) && inst_body(m, gl) is Some ==> gm(m, g, gl, inst_body(m, gl)->Some_0, 1)
        },
        Some(None) => true,
        None => gm(m, g, i, b, p.local as nat),
    }
}

pub open spec fn g_term(m: MirCrate, tp: TPol, g: Seq<Seq<bool>>, i: nat, b: Body, tk: TerminatorKind) -> bool {
    match tk {
        TerminatorKind::Call { func, args, destination, .. } => g_call(m, tp, g, i, b, func, args@, destination),
        TerminatorKind::Drop { place, .. } => g_drop(m, tp, g, i, b, place),
        _ => true,
    }
}

pub open spec fn g_fn(m: MirCrate, tp: TPol, g: Seq<Seq<bool>>, i: nat, b: Body) -> bool {
    &&& forall|bb: int, k: int| 0 <= bb < b.blocks@.len() && 0 <= k < b.blocks@[bb].statements@.len()
        ==> g_stmt(m, g, i, b, #[trigger] b.blocks@[bb].statements@[k])
    &&& forall|bb: int| 0 <= bb < b.blocks@.len() ==> g_term(m, tp, g, i, b, #[trigger] b.blocks@[bb].terminator.kind)
}

/// **The origins are closed**: `g` is closed under the rules in every fn with a body.
pub open spec fn g_closed(m: MirCrate, tp: TPol, g: Seq<Seq<bool>>) -> bool {
    &&& g.len() == m.insts@.len()
    &&& forall|i: nat| i < m.insts@.len() && (#[trigger] inst_body(m, i)) is Some ==> g_fn(m, tp, g, i, inst_body(m, i)->Some_0)
}

// ------------------------------------------------------------------ the fixpoint

/// `ptr_free` (only implied).
pub fn x_ptr_free(m: &MirCrate, t: Ty, fuel: usize) -> (r: bool)
    ensures r ==> ptr_free(*m, t, fuel as nat),
    decreases fuel,
{
    if fuel == 0 { return false; }
    let f = fuel - 1;
    let r = match x_rigid(m, t) { Some(r) => r, None => return false };
    match r {
        RigidTy::Bool | RigidTy::Char | RigidTy::Int(_) | RigidTy::Uint(_) | RigidTy::Float(_) | RigidTy::Never
        | RigidTy::FnDef(_, _) | RigidTy::FnPtr(_) => true,
        RigidTy::Pat(e, _) | RigidTy::Array(e, _) | RigidTy::Slice(e) => x_ptr_free(m, *e, f),
        RigidTy::Tuple(ts) => {
            let mut k: usize = 0;
            while k < ts.len()
                invariant k <= ts@.len(), f + 1 == fuel, forall|q: int| 0 <= q < k ==> ptr_free(*m, #[trigger] ts@[q], f as nat),
                decreases ts.len() - k,
            {
                if !x_ptr_free(m, ts[k], f) { return false; }
                k += 1;
            }
            true
        },
        RigidTy::Adt(_, _) => match x_adt_row(m, t) {
            Some(a) => {
                if !(matches!(a.kind, AdtKind::Struct) || matches!(a.kind, AdtKind::Enum)) || a.is_box { return false; }
                let mut v: usize = 0;
                while v < a.variants.len()
                    invariant v <= a.variants@.len(), f + 1 == fuel,
                        forall|vv: int, q: int| 0 <= vv < v && 0 <= q < a.variants@[vv].fields@.len()
                            ==> ptr_free(*m, #[trigger] a.variants@[vv].fields@[q], f as nat),
                    decreases a.variants.len() - v,
                {
                    let fs = &a.variants[v].fields;
                    let mut k: usize = 0;
                    while k < fs.len()
                        invariant k <= fs@.len(), v < a.variants@.len(), *fs == a.variants@[v as int].fields, f + 1 == fuel,
                            forall|vv: int, q: int| 0 <= vv < v && 0 <= q < a.variants@[vv].fields@.len()
                                ==> ptr_free(*m, #[trigger] a.variants@[vv].fields@[q], f as nat),
                            forall|q: int| 0 <= q < k ==> ptr_free(*m, #[trigger] fs@[q], f as nat),
                        decreases fs.len() - k,
                    {
                        if !x_ptr_free(m, fs[k], f) { return false; }
                        k += 1;
                    }
                    v += 1;
                }
                true
            },
            None => false,
        },
        _ => false,
    }
}

/// Per fn, which locals hold no pointer (only implied).
pub open spec fn pf_ok(m: MirCrate, pf: Seq<Vec<bool>>) -> bool {
    &&& pf.len() == m.insts@.len()
    &&& forall|i: int, l: int| 0 <= i < pf.len() && 0 <= l < pf[i]@.len() && #[trigger] pf[i]@[l]
        ==> inst_body(m, i as nat) is Some && pfree(m, inst_body(m, i as nat)->Some_0, l as nat)
}

fn pf_table(m: &MirCrate) -> (r: Vec<Vec<bool>>)
    ensures pf_ok(*m, r@),
{
    let mut r: Vec<Vec<bool>> = Vec::new();
    let mut i: usize = 0;
    while i < m.insts.len()
        invariant i <= m.insts@.len(), r@.len() == i,
            forall|ii: int, l: int| 0 <= ii < i && 0 <= l < r@[ii]@.len() && #[trigger] r@[ii]@[l]
                ==> inst_body(*m, ii as nat) is Some && pfree(*m, inst_body(*m, ii as nat)->Some_0, l as nat),
        decreases m.insts.len() - i,
    {
        let mut v: Vec<bool> = Vec::new();
        if let Some(b) = x_inst_body(m, i) {
            let mut l: usize = 0;
            while l < b.locals.len()
                invariant l <= b.locals@.len(), v@.len() == l, inst_body(*m, i as nat) == Some(*b),
                    forall|q: int| 0 <= q < l && #[trigger] v@[q] ==> pfree(*m, *b, q as nat),
                decreases b.locals.len() - l,
            {
                v.push(x_ptr_free(m, b.locals[l].ty, 8));
                l += 1;
            }
        }
        r.push(v);
        i += 1;
    }
    r
}

/// Marks local `x` of fn `i` (body `b`) unless it holds no pointer (`pf`, fn `i`'s row of the `pf` table).
fn mark(Ghost(m): Ghost<MirCrate>, Ghost(b): Ghost<Body>, g: &mut Vec<bool>, off: &Vec<usize>, pf: &Vec<bool>, i: usize, x: usize,
    ch: &mut bool) -> (r: Result<(), ()>)
    requires i + 1 < off@.len(), offs_ok(off@, (off@.len() - 1) as nat, old(g)@.len()),
        forall|l: int| 0 <= l < pf@.len() && #[trigger] pf@[l] ==> pfree(m, b, l as nat),
    ensures final(g)@.len() == old(g)@.len(), *old(ch) ==> *final(ch), !*final(ch) ==> final(g)@ == old(g)@,
        r is Ok ==> gm(m, tview(final(g)@, off@), i as nat, b, x as nat),
{
    if x < pf.len() && pf[x] { return Ok(()); }
    need(g, off, i, x, ch)
}

/// `org_rv` (only implied).
fn org_rv_x(m: &MirCrate, fuel: usize, memo: &mut Vec<u8>, rv: &Rvalue) -> (r: bool)
    requires fuel as nat == tfuel(*m), crate::taint_vd::memo_ok(*m, old(memo)@),
    ensures crate::taint_vd::memo_ok(*m, final(memo)@), final(memo)@.len() == old(memo)@.len(), org_rv(*m, *rv) ==> r,
{
    matches!(rv, Rvalue::Cast(CastKind::PointerWithExposedProvenance, _, _)) || crate::taint_vd::x_glob_rv(m, fuel, memo, rv)
}

/// The rules of one statement of fn `i` (body `b`).
#[allow(unused_variables)]
fn g_stmt_pass(m: &MirCrate, Ghost(pol): Ghost<Policy>, Ghost(tp): Ghost<TPol>, tabs: &Vec<FnTab>, off: &Vec<usize>, i: usize, b: &Body,
    s: &Statement, fuel: usize, memo: &mut Vec<u8>, pf: &Vec<bool>, g: &mut Vec<bool>, ch: &mut bool) -> (r: Result<(), ()>)
    requires tabs_ok(*m, pol, tp, tabs@, off@, old(g)@.len()), i < tabs@.len(), inst_body(*m, i as nat) == Some(*b), forall|l: int| 0 <= l < pf@.len() && #[trigger] pf@[l] ==> pfree(*m, *b, l as nat),
        fuel as nat == tfuel(*m), crate::taint_vd::memo_ok(*m, old(memo)@),
    ensures final(g)@.len() == old(g)@.len(), *old(ch) ==> *final(ch), !*final(ch) ==> final(g)@ == old(g)@,
        crate::taint_vd::memo_ok(*m, final(memo)@), final(memo)@.len() == old(memo)@.len(),
        r is Ok && !*final(ch) ==> g_stmt(*m, tview(final(g)@, off@), i as nat, *b, *s),
{
    let tab = &tabs[i];
    proof { assert(tab_ok(*m, pol, tp, i as nat, *tab)); }
    match &s.kind {
        StatementKind::Assign(p, rv) => {
            let rd = x_rv_bases(rv);
            let pj = x_rv_proj(rv);
            let brw = matches!(rv, Rvalue::AddressOf(_, _) | Rvalue::Ref(_, _, _) | Rvalue::Reborrow(_, _, _));
            proof { assert(brw == rv_borrow(*rv)); }
            let ghost g0 = g@;
            let dl = p.local;
            if org_rv_x(m, fuel, memo, rv) || any_x(g, off, i, &rd) { mark(Ghost(*m), Ghost(*b), g, off, pf, i, dl, ch)?; }
            let ghost ch1 = *ch;
            if !bit(&tab.fr, dl) && get(g, off, i, dl) {
                let mut k: usize = 0;
                while k < rd.len()
                    invariant k <= rd@.len(), nv(rd@) == rv_bases(*rv), brw == rv_borrow(*rv), pj == rv_proj(*rv),
                        tabs_ok(*m, pol, tp, tabs@, off@, old(g)@.len()), g@.len() == old(g)@.len(), i < tabs@.len(), forall|l: int| 0 <= l < pf@.len() && #[trigger] pf@[l] ==> pfree(*m, *b, l as nat),
                        *tab == tabs@[i as int],
                        inst_body(*m, i as nat) == Some(*b),
                        *old(ch) ==> *ch, ch1 ==> *ch, !*ch ==> g@ == g0, g0 == old(g)@,
                        fuel as nat == tfuel(*m), crate::taint_vd::memo_ok(*m, memo@), memo@.len() == old(memo)@.len(),
                        !*ch ==> forall|q: int| 0 <= q < k && alias_ok(*m, *b, *rv, #[trigger] rv_bases(*rv)[q])
                            ==> gm(*m, tview(g@, off@), i as nat, *b, rv_bases(*rv)[q]),
                    decreases rd.len() - k,
                {
                    let x = rd[k];
                    proof { assert(nv(rd@)[k as int] == x as nat); }
                    if brw || pj || !bit(&tab.fr, x) { mark(Ghost(*m), Ghost(*b), g, off, pf, i, x, ch)?; }
                    k += 1;
                }
            }
            proof {
                if !*ch {
                    assert(g@ == g0);
                    if (dl as int) < tab.fr@.len() && tab.fr@[dl as int] { assert(lfree(*m, *b, dl as nat)); }
                }
            }
            Ok(())
        },
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) => {
            let mut sb: Vec<usize> = Vec::new();
            x_op_base(&c.src, &mut sb);
            let mut db: Vec<usize> = Vec::new();
            x_op_base(&c.dst, &mut db);
            proof { assert(nv(sb@) =~= op_base(c.src)); assert(nv(db@) =~= op_base(c.dst)); }
            let ghost g0 = g@;
            let dpj = x_op_proj(&c.dst);
            let spj = x_op_proj(&c.src);
            if db.len() > 0 {
                let d = db[0];
                if any_x(g, off, i, &sb) { mark(Ghost(*m), Ghost(*b), g, off, pf, i, d, ch)?; }
                if sb.len() > 0 {
                    let x = sb[0];
                    if get(g, off, i, d) && (dpj || !bit(&tab.fr, d)) && (spj || !bit(&tab.fr, x)) { mark(Ghost(*m), Ghost(*b), g, off, pf, i, x, ch)?; }
                }
            }
            proof {
                if !*ch {
                    assert(g@ == g0);
                    let gv = tview(g@, off@);
                    assert forall|dd: int, k: int| 0 <= dd < op_base(c.dst).len() && 0 <= k < op_base(c.src).len()
                        && in_t(gv, i as int, #[trigger] op_base(c.dst)[dd] as int) && (!lfree(*m, *b, op_base(c.dst)[dd]) || op_proj(c.dst))
                        && (!lfree(*m, *b, #[trigger] op_base(c.src)[k]) || op_proj(c.src)) implies gm(*m, gv, i as nat, *b, op_base(c.src)[k]) by {
                        let d = db@[0];
                        let x = sb@[0];
                        if (d as int) < tab.fr@.len() && tab.fr@[d as int] { assert(lfree(*m, *b, d as nat)); }
                        if (x as int) < tab.fr@.len() && tab.fr@[x as int] { assert(lfree(*m, *b, x as nat)); }
                    }
                }
            }
            Ok(())
        },
        _ => Ok(()),
    }
}

/// Whether some argument's local is marked (`g_args`, exactly).
fn g_args_x(g: &Vec<bool>, off: &Vec<usize>, i: usize, Ghost(args): Ghost<Seq<Operand>>, al: &Vec<Vec<usize>>) -> (r: bool)
    requires i + 1 < off@.len(), offs_ok(off@, (off@.len() - 1) as nat, g@.len()), al@.len() == args.len(),
        forall|k: int| 0 <= k < args.len() ==> nv((#[trigger] al@[k])@) == op_locals(args[k]),
    ensures r == g_args(tview(g@, off@), i as nat, args),
{
    let mut k: usize = 0;
    while k < al.len()
        invariant k <= al@.len(), i + 1 < off@.len(), offs_ok(off@, (off@.len() - 1) as nat, g@.len()), al@.len() == args.len(),
            forall|q: int| 0 <= q < args.len() ==> nv((#[trigger] al@[q])@) == op_locals(args[q]),
            forall|q: int| 0 <= q < k ==> !#[trigger] any_t(tview(g@, off@), i as nat, op_locals(args[q])),
        decreases al.len() - k,
    {
        if any_x(g, off, i, &al[k]) { return true; }
        k += 1;
    }
    false
}

/// The common premises of a mark into fn `i` (body `b`): `off` cuts `g`, and `pf` holds only locals that hold no pointer.
pub open spec fn mk_ok(m: MirCrate, b: Body, g: Seq<bool>, off: Seq<usize>, pf: Seq<bool>, i: usize) -> bool {
    &&& i + 1 < off.len() && offs_ok(off, (off.len() - 1) as nat, g.len())
    &&& forall|l: int| 0 <= l < pf.len() && #[trigger] pf[l] ==> pfree(m, b, l as nat)
}

/// Marks every local of the arguments that is not free (`fr`: only free locals).
fn g_args_mark(Ghost(m): Ghost<MirCrate>, Ghost(b): Ghost<Body>, off: &Vec<usize>, i: usize, Ghost(args): Ghost<Seq<Operand>>,
    al: &Vec<Vec<usize>>, fr: &Vec<bool>, pf: &Vec<bool>, g: &mut Vec<bool>, ch: &mut bool) -> (r: Result<(), ()>)
    requires mk_ok(m, b, old(g)@, off@, pf@, i), al@.len() == args.len(),
        forall|k: int| 0 <= k < args.len() ==> nv((#[trigger] al@[k])@) == op_locals(args[k]),
        forall|l: int| 0 <= l < fr@.len() && #[trigger] fr@[l] ==> lfree(m, b, l as nat),
    ensures final(g)@.len() == old(g)@.len(), *old(ch) ==> *final(ch), !*final(ch) ==> final(g)@ == old(g)@,
        r is Ok && !*final(ch) ==> forall|k: int, q: int| 0 <= k < args.len() && 0 <= q < op_locals(args[k]).len()
            && !lfree(m, b, #[trigger] op_locals(args[k])[q]) ==> gm(m, tview(final(g)@, off@), i as nat, b, op_locals(args[k])[q]),
{
    let mut k: usize = 0;
    while k < al.len()
        invariant k <= al@.len(), al@.len() == args.len(), forall|q: int| 0 <= q < args.len() ==> nv((#[trigger] al@[q])@) == op_locals(args[q]),
            mk_ok(m, b, g@, off@, pf@, i), g@.len() == old(g)@.len(), *old(ch) ==> *ch, !*ch ==> g@ == old(g)@,
            forall|l: int| 0 <= l < fr@.len() && #[trigger] fr@[l] ==> lfree(m, b, l as nat),
            !*ch ==> forall|kk: int, q: int| 0 <= kk < k && 0 <= q < op_locals(args[kk]).len() && !lfree(m, b, #[trigger] op_locals(args[kk])[q])
                ==> gm(m, tview(g@, off@), i as nat, b, op_locals(args[kk])[q]),
        decreases al.len() - k,
    {
        let ls = &al[k];
        let mut q: usize = 0;
        while q < ls.len()
            invariant q <= ls@.len(), k < al@.len(), *ls == al@[k as int], nv(ls@) == op_locals(args[k as int]),
                mk_ok(m, b, g@, off@, pf@, i), g@.len() == old(g)@.len(), *old(ch) ==> *ch, !*ch ==> g@ == old(g)@,
                forall|l: int| 0 <= l < fr@.len() && #[trigger] fr@[l] ==> lfree(m, b, l as nat),
                !*ch ==> forall|kk: int, qq: int| 0 <= kk < k && 0 <= qq < op_locals(args[kk]).len() && !lfree(m, b, #[trigger] op_locals(args[kk])[qq])
                    ==> gm(m, tview(g@, off@), i as nat, b, op_locals(args[kk])[qq]),
                !*ch ==> forall|qq: int| 0 <= qq < q && !lfree(m, b, #[trigger] op_locals(args[k as int])[qq])
                    ==> gm(m, tview(g@, off@), i as nat, b, op_locals(args[k as int])[qq]),
            decreases ls.len() - q,
        {
            let x = ls[q];
            proof { assert(nv(ls@)[q as int] == x as nat); }
            if !bit(fr, x) { mark(Ghost(m), Ghost(b), g, off, pf, i, x, ch)?; }
            proof { if (x as int) < fr@.len() && fr@[x as int] { assert(lfree(m, b, x as nat)); } }
            q += 1;
        }
        k += 1;
    }
    Ok(())
}

/// Marks each local of argument `k` when the callee's (fn `j`'s) parameter `k + 1` is marked.
fn g_back(Ghost(m): Ghost<MirCrate>, Ghost(b): Ghost<Body>, off: &Vec<usize>, i: usize, j: usize, Ghost(args): Ghost<Seq<Operand>>,
    al: &Vec<Vec<usize>>, pf: &Vec<bool>, g: &mut Vec<bool>, ch: &mut bool) -> (r: Result<(), ()>)
    requires mk_ok(m, b, old(g)@, off@, pf@, i), j + 1 < off@.len(), al@.len() == args.len(),
        forall|k: int| 0 <= k < args.len() ==> nv((#[trigger] al@[k])@) == op_locals(args[k]),
    ensures final(g)@.len() == old(g)@.len(), *old(ch) ==> *final(ch), !*final(ch) ==> final(g)@ == old(g)@,
        r is Ok && !*final(ch) ==> forall|k: int, q: int| 0 <= k < args.len() && 0 <= q < op_locals(args[k]).len()
            && in_t(tview(final(g)@, off@), j as int, k + 1) ==> gm(m, tview(final(g)@, off@), i as nat, b, #[trigger] op_locals(args[k])[q]),
{
    let mut k: usize = 0;
    while k < al.len()
        invariant k <= al@.len(), al@.len() == args.len(), forall|q: int| 0 <= q < args.len() ==> nv((#[trigger] al@[q])@) == op_locals(args[q]),
            mk_ok(m, b, g@, off@, pf@, i), j + 1 < off@.len(), g@.len() == old(g)@.len(), *old(ch) ==> *ch, !*ch ==> g@ == old(g)@,
            !*ch ==> forall|kk: int, q: int| 0 <= kk < k && 0 <= q < op_locals(args[kk]).len() && in_t(tview(g@, off@), j as int, kk + 1)
                ==> gm(m, tview(g@, off@), i as nat, b, #[trigger] op_locals(args[kk])[q]),
        decreases al.len() - k,
    {
        if k < usize::MAX && get(g, off, j, k + 1) {
            let ls = &al[k];
            let mut q: usize = 0;
            while q < ls.len()
                invariant q <= ls@.len(), k < al@.len(), *ls == al@[k as int], nv(ls@) == op_locals(args[k as int]),
                    mk_ok(m, b, g@, off@, pf@, i), j + 1 < off@.len(), g@.len() == old(g)@.len(), *old(ch) ==> *ch, !*ch ==> g@ == old(g)@,
                    !*ch ==> forall|kk: int, qq: int| 0 <= kk < k && 0 <= qq < op_locals(args[kk]).len() && in_t(tview(g@, off@), j as int, kk + 1)
                        ==> gm(m, tview(g@, off@), i as nat, b, #[trigger] op_locals(args[kk])[qq]),
                    !*ch ==> forall|qq: int| 0 <= qq < q ==> gm(m, tview(g@, off@), i as nat, b, #[trigger] op_locals(args[k as int])[qq]),
                decreases ls.len() - q,
            {
                let x = ls[q];
                proof { assert(nv(ls@)[q as int] == x as nat); }
                mark(Ghost(m), Ghost(b), g, off, pf, i, x, ch)?;
                q += 1;
            }
        }
        k += 1;
    }
    Ok(())
}

/// Marks the callee's (fn `j`'s, body `bj`) parameter `k + 1` when a local of argument `k` is marked.
fn g_fwd(Ghost(m): Ghost<MirCrate>, Ghost(bj): Ghost<Body>, off: &Vec<usize>, i: usize, j: usize, Ghost(args): Ghost<Seq<Operand>>,
    al: &Vec<Vec<usize>>, pfj: &Vec<bool>, g: &mut Vec<bool>, ch: &mut bool) -> (r: Result<(), ()>)
    requires mk_ok(m, bj, old(g)@, off@, pfj@, j), i + 1 < off@.len(), al@.len() == args.len(),
        forall|k: int| 0 <= k < args.len() ==> nv((#[trigger] al@[k])@) == op_locals(args[k]),
    ensures final(g)@.len() == old(g)@.len(), *old(ch) ==> *final(ch), !*final(ch) ==> final(g)@ == old(g)@,
        r is Ok && !*final(ch) ==> forall|k: int| 0 <= k < args.len() && #[trigger] any_t(tview(final(g)@, off@), i as nat, op_locals(args[k]))
            ==> gm(m, tview(final(g)@, off@), j as nat, bj, (k + 1) as nat),
{
    let mut k: usize = 0;
    while k < al.len()
        invariant k <= al@.len(), al@.len() == args.len(), forall|q: int| 0 <= q < args.len() ==> nv((#[trigger] al@[q])@) == op_locals(args[q]),
            mk_ok(m, bj, g@, off@, pfj@, j), i + 1 < off@.len(), g@.len() == old(g)@.len(), *old(ch) ==> *ch, !*ch ==> g@ == old(g)@,
            !*ch ==> forall|kk: int| 0 <= kk < k && #[trigger] any_t(tview(g@, off@), i as nat, op_locals(args[kk]))
                ==> gm(m, tview(g@, off@), j as nat, bj, (kk + 1) as nat),
        decreases al.len() - k,
    {
        if k < usize::MAX && any_x(g, off, i, &al[k]) { mark(Ghost(m), Ghost(bj), g, off, pfj, j, k + 1, ch)?; }
        else { proof { if k == usize::MAX { assert(k < al@.len()); } } }
        k += 1;
    }
    Ok(())
}

/// The call rule at one call site of fn `i`.
#[allow(unused_variables)]
#[verifier::spinoff_prover]
fn g_call_pass(m: &MirCrate, Ghost(pol): Ghost<Policy>, Ghost(tp): Ghost<TPol>, tabs: &Vec<FnTab>, off: &Vec<usize>, i: usize, b: &Body,
    func: &Operand, args: &Vec<Operand>, dest: &Place, tgt: Option<usize>, pft: &Vec<Vec<bool>>, pf: &Vec<bool>, g: &mut Vec<bool>, ch: &mut bool)
    -> (r: Result<(), ()>)
    requires tabs_ok(*m, pol, tp, tabs@, off@, old(g)@.len()), i < tabs@.len(), inst_body(*m, i as nat) == Some(*b),
        forall|l: int| 0 <= l < pf@.len() && #[trigger] pf@[l] ==> pfree(*m, *b, l as nat),
        on(tgt) == call_target(*m, *func, args@.len()), tgt matches Some(j) ==> j < tabs@.len(), pf_ok(*m, pft@),
    ensures final(g)@.len() == old(g)@.len(), *old(ch) ==> *final(ch), !*final(ch) ==> final(g)@ == old(g)@,
        r is Ok && !*final(ch) ==> g_call(*m, tp, tview(final(g)@, off@), i as nat, *b, *func, args@, *dest),
{
    let tab = &tabs[i];
    proof { assert(tab_ok(*m, pol, tp, i as nat, *tab)); }
    let ghost g0 = g@;
    let al = args_locals(args);
    let mut fl: Vec<usize> = Vec::new();
    x_op_locals(func, &mut fl);
    proof { assert(nv(fl@) =~= op_locals(*func)); }
    let (unseen_c, ret_g) = match tgt {
        Some(j) => {
            proof { assert(tab_ok(*m, pol, tp, j as nat, tabs@[j as int])); }
            (!tabs[j].has_body && !tabs[j].fv, tabs[j].has_body && get(g, off, j, 0))
        },
        None => (true, false),
    };
    let gin = g_args_x(g, off, i, Ghost(args@), &al) || any_x(g, off, i, &fl) || unseen_c || ret_g;
    proof { if g_in(*m, tp, tview(g0, off@), i as nat, *func, args@) { assert(gin); } }
    let d = dest.local;
    if gin { mark(Ghost(*m), Ghost(*b), g, off, pf, i, d, ch)?; }
    let ghost g1 = g@;
    let dm = get(g, off, i, d);
    if gin || (dm && !bit(&tab.fr, d)) {
        g_args_mark(Ghost(*m), Ghost(*b), off, i, Ghost(args@), &al, &tab.fr, pf, g, ch)?;
    }
    proof { if (d as int) < tab.fr@.len() && tab.fr@[d as int] { assert(lfree(*m, *b, d as nat)); } }
    if let Some(j) = tgt {
        if let Some(bj) = x_inst_body(m, j) {
            proof { assert(pft@.len() == m.insts@.len()); }
            g_back(Ghost(*m), Ghost(*b), off, i, j, Ghost(args@), &al, pf, g, ch)?;
            g_fwd(Ghost(*m), Ghost(*bj), off, i, j, Ghost(args@), &al, &pft[j], g, ch)?;
        }
    }
    proof {
        if !*ch {
            assert(g@ == g0);
            assert(g1 == g0);
        }
    }
    Ok(())
}

/// The drop rule at one drop of fn `i`.
#[allow(unused_variables)]
fn g_drop_pass(m: &MirCrate, Ghost(pol): Ghost<Policy>, Ghost(tp): Ghost<TPol>, tabs: &Vec<FnTab>, off: &Vec<usize>, i: usize, b: &Body,
    place: &Place, d: Option<Option<usize>>, pft: &Vec<Vec<bool>>, pf: &Vec<bool>, g: &mut Vec<bool>, ch: &mut bool) -> (r: Result<(), ()>)
    requires tabs_ok(*m, pol, tp, tabs@, off@, old(g)@.len()), i < tabs@.len(), inst_body(*m, i as nat) == Some(*b), forall|l: int| 0 <= l < pf@.len() && #[trigger] pf@[l] ==> pfree(*m, *b, l as nat),
        match d { Some(x) => drop_target(*m, *b, *place) == Some(on(x)), None => drop_target(*m, *b, *place) is None },
        d matches Some(Some(x)) ==> x < tabs@.len(), pf_ok(*m, pft@),
    ensures final(g)@.len() == old(g)@.len(), *old(ch) ==> *final(ch), !*final(ch) ==> final(g)@ == old(g)@,
        r is Ok && !*final(ch) ==> g_drop(*m, tp, tview(final(g)@, off@), i as nat, *b, *place),
{
    let mk = match d {
        Some(Some(x)) => {
            proof { assert(tab_ok(*m, pol, tp, x as nat, tabs@[x as int])); }
            (tabs[x].has_body && get(g, off, x, 1)) || (!tabs[x].has_body && !tabs[x].fv)
        },
        Some(None) => false,
        None => true,
    };
    if mk { mark(Ghost(*m), Ghost(*b), g, off, pf, i, place.local, ch)?; }
    if let Some(Some(x)) = d {
        if let Some(bx) = x_inst_body(m, x) {
            proof { assert(pft@.len() == m.insts@.len()); }
            if get(g, off, i, place.local) { mark(Ghost(*m), Ghost(*bx), g, off, &pft[x], x, 1, ch)?; }
        }
    }
    Ok(())
}

/// One pass over fn `i`'s blocks.
fn g_fn_pass(m: &MirCrate, Ghost(pol): Ghost<Policy>, Ghost(tp): Ghost<TPol>, tabs: &Vec<FnTab>, off: &Vec<usize>, i: usize, b: &Body,
    fuel: usize, memo: &mut Vec<u8>, pft: &Vec<Vec<bool>>, pf: &Vec<bool>, g: &mut Vec<bool>, ch: &mut bool) -> (r: Result<(), ()>)
    requires tabs_ok(*m, pol, tp, tabs@, off@, old(g)@.len()), i < tabs@.len(), inst_body(*m, i as nat) == Some(*b), forall|l: int| 0 <= l < pf@.len() && #[trigger] pf@[l] ==> pfree(*m, *b, l as nat),
        fuel as nat == tfuel(*m), crate::taint_vd::memo_ok(*m, old(memo)@), pf_ok(*m, pft@),
    ensures final(g)@.len() == old(g)@.len(), *old(ch) ==> *final(ch), !*final(ch) ==> final(g)@ == old(g)@,
        crate::taint_vd::memo_ok(*m, final(memo)@), final(memo)@.len() == old(memo)@.len(),
        r is Ok && !*final(ch) ==> g_fn(*m, tp, tview(final(g)@, off@), i as nat, *b),
{
    let tab = &tabs[i];
    proof { assert(tab_ok(*m, pol, tp, i as nat, *tab)); }
    let mut bb: usize = 0;
    while bb < b.blocks.len()
        invariant bb <= b.blocks@.len(), tabs_ok(*m, pol, tp, tabs@, off@, old(g)@.len()), i < tabs@.len(), *tab == tabs@[i as int],
            inst_body(*m, i as nat) == Some(*b), forall|l: int| 0 <= l < pf@.len() && #[trigger] pf@[l] ==> pfree(*m, *b, l as nat), g@.len() == old(g)@.len(), *old(ch) ==> *ch, !*ch ==> g@ == old(g)@,
            fuel as nat == tfuel(*m), crate::taint_vd::memo_ok(*m, memo@), memo@.len() == old(memo)@.len(), pf_ok(*m, pft@),
            forall|l: int| 0 <= l < pf@.len() && #[trigger] pf@[l] ==> pfree(*m, *b, l as nat),
            !*ch ==> forall|x: int, k: int| 0 <= x < bb && 0 <= k < b.blocks@[x].statements@.len()
                ==> g_stmt(*m, tview(g@, off@), i as nat, *b, #[trigger] b.blocks@[x].statements@[k]),
            !*ch ==> forall|x: int| 0 <= x < bb ==> g_term(*m, tp, tview(g@, off@), i as nat, *b, #[trigger] b.blocks@[x].terminator.kind),
        decreases b.blocks.len() - bb,
    {
        let ss = &b.blocks[bb].statements;
        let mut k: usize = 0;
        while k < ss.len()
            invariant k <= ss@.len(), bb < b.blocks@.len(), *ss == b.blocks@[bb as int].statements,
                tabs_ok(*m, pol, tp, tabs@, off@, old(g)@.len()), i < tabs@.len(), *tab == tabs@[i as int],
                inst_body(*m, i as nat) == Some(*b), forall|l: int| 0 <= l < pf@.len() && #[trigger] pf@[l] ==> pfree(*m, *b, l as nat), g@.len() == old(g)@.len(), *old(ch) ==> *ch, !*ch ==> g@ == old(g)@,
                fuel as nat == tfuel(*m), crate::taint_vd::memo_ok(*m, memo@), memo@.len() == old(memo)@.len(), pf_ok(*m, pft@),
            forall|l: int| 0 <= l < pf@.len() && #[trigger] pf@[l] ==> pfree(*m, *b, l as nat),
                !*ch ==> forall|x: int, kk: int| 0 <= x < bb && 0 <= kk < b.blocks@[x].statements@.len()
                    ==> g_stmt(*m, tview(g@, off@), i as nat, *b, #[trigger] b.blocks@[x].statements@[kk]),
                !*ch ==> forall|x: int| 0 <= x < bb ==> g_term(*m, tp, tview(g@, off@), i as nat, *b, #[trigger] b.blocks@[x].terminator.kind),
                !*ch ==> forall|q: int| 0 <= q < k ==> g_stmt(*m, tview(g@, off@), i as nat, *b, #[trigger] ss@[q]),
            decreases ss.len() - k,
        {
            g_stmt_pass(m, Ghost(pol), Ghost(tp), tabs, off, i, b, &ss[k], fuel, memo, pf, g, ch)?;
            k += 1;
        }
        proof { assert(tgt_ok(*m, *b, b.blocks@[bb as int].terminator.kind, tab.tg@[bb as int])); }
        match &b.blocks[bb].terminator.kind {
            TerminatorKind::Call { func, args, destination, .. } => {
                let tgt = match &tab.tg[bb] { Tgt::Call { cal: _, tgt } => *tgt, _ => { proof { assert(false); } None } };
                g_call_pass(m, Ghost(pol), Ghost(tp), tabs, off, i, b, func, args, destination, tgt, pft, pf, g, ch)?;
            },
            TerminatorKind::Drop { place, .. } => {
                let d = match &tab.tg[bb] { Tgt::Drop { d, .. } => *d, _ => { proof { assert(false); } None } };
                g_drop_pass(m, Ghost(pol), Ghost(tp), tabs, off, i, b, place, d, pft, pf, g, ch)?;
            },
            _ => {},
        }
        bb += 1;
    }
    Ok(())
}

/// The origins over one dump: passes over every fn with a body until one changes nothing.
pub fn org_reach(m: &MirCrate, Ghost(pol): Ghost<Policy>, Ghost(tp): Ghost<TPol>, tabs: &Vec<FnTab>, off: &Vec<usize>)
    -> (r: Result<Vec<bool>, Vec<u8>>)
    requires tabs_ok(*m, pol, tp, tabs@, off@, off@.last() as nat), off@.len() >= 1,
    ensures r matches Ok(g) ==> g@.len() == off@.last() && g_closed(*m, tp, tview(g@, off@)),
{
    let fuel = match x_tfuel(m) { Some(f) => f, None => return Err(crate::pipeline::cat(b"taint: too many types", b"")) };
    let mut memo: Vec<u8> = Vec::new();
    let pft = pf_table(m);
    let n = tabs.len();
    let tl = off[n];
    let mut g: Vec<bool> = Vec::new();
    let mut k: usize = 0;
    while k < tl
        invariant k <= tl, g@.len() == k,
        decreases tl - k,
    {
        g.push(false);
        k += 1;
    }
    // every changing pass sets a node, so tl + 1 passes settle it
    let limit = if tl < usize::MAX - 2 { tl + 2 } else { usize::MAX };
    let mut done = false;
    let mut rounds: usize = 0;
    while !done && rounds < limit
        invariant g@.len() == tl, n == tabs@.len(), tabs_ok(*m, pol, tp, tabs@, off@, tl as nat), fuel as nat == tfuel(*m),
            crate::taint_vd::memo_ok(*m, memo@), pf_ok(*m, pft@),
            done ==> forall|i: nat| i < m.insts@.len() && (#[trigger] inst_body(*m, i)) is Some ==> g_fn(*m, tp, tview(g@, off@), i, inst_body(*m, i)->Some_0),
        decreases limit - rounds,
    {
        let mut ch = false;
        let mut i: usize = 0;
        while i < n
            invariant i <= n, n == tabs@.len(), g@.len() == tl, tabs_ok(*m, pol, tp, tabs@, off@, tl as nat), fuel as nat == tfuel(*m),
                crate::taint_vd::memo_ok(*m, memo@), pf_ok(*m, pft@),
                !ch ==> forall|ii: nat| ii < i && (#[trigger] inst_body(*m, ii)) is Some ==> g_fn(*m, tp, tview(g@, off@), ii, inst_body(*m, ii)->Some_0),
            decreases n - i,
        {
            proof { assert(tab_ok(*m, pol, tp, i as nat, tabs@[i as int])); }
            if let Some(b) = x_inst_body(m, i) {
                proof { assert(pft@.len() == m.insts@.len()); }
                if g_fn_pass(m, Ghost(pol), Ghost(tp), tabs, off, i, b, fuel, &mut memo, &pft, &pft[i], &mut g, &mut ch).is_err() {
                    return Err(crate::pipeline::cat(b"taint: an origin rule needs a local outside its fn's locals", b""));
                }
            }
            i += 1;
        }
        if !ch {
            done = true;
            proof {
                assert forall|i: nat| i < m.insts@.len() && (#[trigger] inst_body(*m, i)) is Some implies g_fn(*m, tp, tview(g@, off@), i, inst_body(*m, i)->Some_0) by {
                    assert(i < n);
                }
            }
        }
        rounds += 1;
    }
    if !done { return Err(crate::pipeline::cat(b"taint: the origins did not settle", b"")); }
    proof { assert(tview(g@, off@).len() == m.insts@.len()); }
    Ok(g)
}

// ------------------------------------------------------------------ hygiene

fn fresh_at(tp: &TPol, p: &[u8]) -> (r: Option<usize>)
    ensures r matches Some(e) ==> e < tp.freshes@.len(),
{
    let mut e: usize = 0;
    while e < tp.freshes.len()
        decreases tp.freshes.len() - e,
    {
        if crate::json::bytes_eq(tp.freshes[e].as_slice(), p) { return Some(e); }
        e += 1;
    }
    None
}

/// Marks `fresh` entries `found`: some fn with no body in `m` has the path.
pub fn freshes_found(m: &MirCrate, tp: &TPol, tabs: &Vec<FnTab>, found: &mut Vec<bool>)
    ensures final(found)@.len() == old(found)@.len(),
{
    let mut i: usize = 0;
    while i < tabs.len() && i < m.insts.len()
        invariant found@.len() == old(found)@.len(),
        decreases tabs.len() - i,
    {
        if !tabs[i].has_body {
            if let Some(e) = fresh_at(tp, crate::taint_x::x_fn_path(m, i).as_slice()) { if e < found.len() { found.set(e, true); } }
        }
        i += 1;
    }
}

/// Some analysed fn of `m` holds a local that is tainted (`t`, cut at `off`), not free, and marked in `g` (cut at `go`).
pub fn glob_hit(m: &MirCrate, tabs: &Vec<FnTab>, off: &Vec<usize>, t: &Vec<bool>, go: &Vec<usize>, g: &Vec<bool>) -> bool {
    let mut i: usize = 0;
    while i < tabs.len() && i + 1 < off.len() && i + 1 < go.len()
        decreases tabs.len() - i,
    {
        let tab = &tabs[i];
        if tab.analysed {
            let (x, y) = (off[i], go[i]);
            let mut l: usize = 0;
            while l < tab.nloc && l < tab.fr.len()
                decreases tab.nloc - l,
            {
                if x < t.len() && l < t.len() - x && y < g.len() && l < g.len() - y && t[x + l] && g[y + l] && !tab.fr[l] { return true; }
                l += 1;
            }
        }
        i += 1;
    }
    false
}

} // verus!


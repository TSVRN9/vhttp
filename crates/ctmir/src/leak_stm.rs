//! **Two runs' statements.** A statement's rule relates run 1's label memory before and after it; frames are the same in both
//! runs, as a frame holds only addresses, block numbers and the pointers of `&mut` arguments, none of them secret.
#[allow(unused_imports)]
use crate::leak_ev::*;
#[allow(unused_imports)]
use crate::leak_leaf::*;
#[allow(unused_imports)]
use crate::leak_leaves::*;
#[allow(unused_imports)]
use crate::leak_mem::*;
#[allow(unused_imports)]
use crate::leak_rval::*;
#[allow(unused_imports)]
use crate::leak_val::*;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::layout;
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[allow(unused_imports)]
use crate::sem_eff_leaf::*;
#[allow(unused_imports)]
use crate::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use vstd::prelude::*;

verus! {

/// What a statement gives the two runs: one frame, and memories alike at `lm`.
pub open spec fn rf(lm: Lm, r: Result<(Mem, EFr), Er>, s: Result<(Mem, EFr), Er>) -> bool {
    ub(r) || ub(s) || match (r, s) { (Ok((a, f)), Ok((c, g))) => f == g && ml(lm, a, c), (Err(x), Err(y)) => x == y, _ => false }
}

// ------------------------------------------------------------------ rules

/// `p = rv`, the value of classes `k`.
pub open spec fn assign_by(m: MirCrate, e: EEnv, lm: Lm, b: Body, mem: Mem, fr: EFr, p: Place, rv: Rvalue, ks: Seq<Seq<Cb>>, k: Seq<Cb>) -> bool {
    place(m, e, b, mem, fr, p) matches Ok(pl) ==> rval_to(m, e, lm, b, mem, fr, rv, pl.ty, ks, k) && store_to(lm, mem, pl.p, k)
}

pub open spec fn assign_to(m: MirCrate, e: EEnv, lm: Lm, b: Body, mem: Mem, fr: EFr, p: Place, rv: Rvalue) -> bool {
    place_pub(m, e, lm, b, mem, fr, p) && exists|ks: Seq<Seq<Cb>>, k: Seq<Cb>| #[trigger] assign_by(m, e, lm, b, mem, fr, p, rv, ks, k)
}

/// The tag of a `t` is inside its `n` bytes.
pub open spec fn tag_fits(m: MirCrate, t: Ty, n: nat) -> bool { layout(m, t) matches Some(l) && (tag_at(l) matches Some((off, z, _)) ==> off + z <= n) }

pub open spec fn discr_to(m: MirCrate, e: EEnv, lm: Lm, b: Body, mem: Mem, fr: EFr, p: Place) -> bool {
    place_pub(m, e, lm, b, mem, fr, p) && (place(m, e, b, mem, fr, p) matches Ok(pl) ==> (szal(m, pl.ty) matches Some((n, _)) ==> tag_fits(m, pl.ty, n)))
}

/// An operand whose bytes are public.
pub open spec fn op_pub(m: MirCrate, e: EEnv, lm: Lm, b: Body, mem: Mem, fr: EFr, x: Operand) -> bool { exists|k: Seq<Cb>| #[trigger] oper_to(m, e, lm, b, mem, fr, x, k) && pb(k) }

pub open spec fn cno_to(m: MirCrate, e: EEnv, lm: Lm, b: Body, mem: Mem, fr: EFr, c: CopyNonOverlapping) -> bool {
    &&& op_pub(m, e, lm, b, mem, fr, c.src)
    &&& op_pub(m, e, lm, b, mem, fr, c.dst)
    &&& op_pub(m, e, lm, b, mem, fr, c.count)
    &&& match (oper(m, e, b, mem, fr, c.src), oper(m, e, b, mem, fr, c.dst), oper(m, e, b, mem, fr, c.count)) {
        (Ok(s), Ok(d), Ok(n)) => match (ptr_arg(s), ptr_arg(d), num_arg(n), pointee(m, s.ty)) {
            (Ok(p), Ok(q), Ok(k), Some(t)) => szal(m, t) matches Some((z, _)) ==> move_to(lm, mem, p, q, k * z),
            _ => true,
        },
        _ => true,
    }
}

/// A new object for a local of `n` bytes.
pub open spec fn grow1(lm: Lm, l2: Lm, n: nat) -> bool { exists|l: Seq<Cb>| l.len() == n && l2 == #[trigger] lm.push(l) }

/// **The rule of a statement**, from classes `lm` to `l2`.
pub open spec fn stmt_to(m: MirCrate, e: EEnv, lm: Lm, b: Body, mem: Mem, fr: EFr, s: StatementKind, l2: Lm) -> bool {
    match s {
        StatementKind::Assign(p, rv) => l2 == lm && assign_to(m, e, lm, b, mem, fr, p, rv),
        StatementKind::SetDiscriminant { place, .. } => l2 == lm && discr_to(m, e, lm, b, mem, fr, place),
        StatementKind::StorageLive(x) => x < b.locals@.len() ==> (szal(m, b.locals@[x as int].ty) matches Some((n, _)) ==> grow1(lm, l2, n)),
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(x)) => l2 == lm && op_pub(m, e, lm, b, mem, fr, x),
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) => l2 == lm && cno_to(m, e, lm, b, mem, fr, c),
        _ => l2 == lm,
    }
}

// ------------------------------------------------------------------ lemmas

pub proof fn lemma_op_pub(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, x: Operand)
    requires
        ml(lm, a, c),
        ee(e, f),
        op_pub(m, e, lm, b, a, fr, x),
    ensures
        same2(oper(m, e, b, a, fr, x), oper(m, f, b, c, fr, x)),
{
    hide(oper);
    hide(oper_to);
    let k = choose|k: Seq<Cb>| #[trigger] oper_to(m, e, lm, b, a, fr, x, k) && pb(k);
    lemma_oper(m, e, f, lm, b, a, c, fr, x, k);
    if let (Ok(u), Ok(v)) = (oper(m, e, b, a, fr, x), oper(m, f, b, c, fr, x)) { lemma_lo_pub(k, u.bs, v.bs); }
}

proof fn lemma_assign(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, p: Place, rv: Rvalue)
    requires
        ml(lm, a, c),
        ee(e, f),
        assign_to(m, e, lm, b, a, fr, p, rv),
    ensures
        rm(lm, assign(m, e, b, a, fr, p, rv), assign(m, f, b, c, fr, p, rv)),
{
    hide(place);
    hide(place_pub);
    hide(rval);
    hide(rval_to);
    hide(set);
    hide(store_to);
    hide(ml);
    let (ks, k) = choose|ks: Seq<Seq<Cb>>, k: Seq<Cb>| #[trigger] assign_by(m, e, lm, b, a, fr, p, rv, ks, k);
    lemma_place(m, e, f, lm, b, a, c, fr, p);
    if let Ok(pl) = place(m, e, b, a, fr, p) {
        lemma_rval(m, e, f, lm, b, a, c, fr, rv, pl.ty, ks, k);
        if let (Ok(x), Ok(y)) = (rval(m, e, b, a, fr, rv, pl.ty), rval(m, f, b, c, fr, rv, pl.ty)) { lemma_store_to(m, e, f, lm, a, c, pl, k, x, y); }
    }
}

proof fn lemma_set_discr(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, p: Place, v: nat)
    requires
        ml(lm, a, c),
        ee(e, f),
        discr_to(m, e, lm, b, a, fr, p),
    ensures
        rm(lm, set_discr(m, e, b, a, fr, p, v), set_discr(m, f, b, c, fr, p, v)),
{
    hide(place);
    hide(place_pub);
    hide(set_tag);
    hide(set);
    hide(store_to);
    lemma_place(m, e, f, lm, b, a, c, fr, p);
    if let Ok(pl) = place(m, e, b, a, fr, p) {
        if let Some((n, al)) = szal(m, pl.ty) {
            lemma_load(lm, a, c, pl.p, n, al);
            if let (Ok(x), Ok(y)) = (load(false, a, pl.p, n, al), load(false, c, pl.p, n, al)) {
                let k: Seq<Cb> = if n == 0 { seq![] } else { cl_at(lm, a, pl.p, n) };
                lemma_target(lm, a, c, pl.p, n);
                assert(lo(k, x, y));
                lemma_set_tag(m, pl.ty, k, v, x, y);
                assert(store_to(lm, a, pl.p, k)) by { reveal(store_to); }
                if let (Ok(x1), Ok(y1)) = (set_tag(m, pl.ty, v, x), set_tag(m, pl.ty, v, y)) { lemma_store_to(m, e, f, lm, a, c, pl, k, x1, y1); }
            }
        }
    }
}

proof fn lemma_copy_no(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, x: CopyNonOverlapping)
    requires
        ml(lm, a, c),
        ee(e, f),
        cno_to(m, e, lm, b, a, fr, x),
    ensures
        rm(lm, copy_no(m, e, b, a, fr, x), copy_no(m, f, b, c, fr, x)),
{
    hide(oper);
    hide(op_pub);
    hide(copy_mem);
    hide(move_to);
    hide(ml);
    hide(split_ptr);
    hide(szal);
    lemma_op_pub(m, e, f, lm, b, a, c, fr, x.src);
    lemma_op_pub(m, e, f, lm, b, a, c, fr, x.dst);
    lemma_op_pub(m, e, f, lm, b, a, c, fr, x.count);
    if let (Ok(s), Ok(d), Ok(n)) = (oper(m, e, b, a, fr, x.src), oper(m, e, b, a, fr, x.dst), oper(m, e, b, a, fr, x.count)) {
        if let (Ok(p), Ok(q), Ok(k), Some(t)) = (ptr_arg(s), ptr_arg(d), num_arg(n), pointee(m, s.ty)) { lemma_copy_mem(m, e, f, lm, a, c, t, p, q, k, true); }
    }
}

proof fn lemma_live(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, l2: Lm, b: Body, a: Mem, c: Mem, fr: EFr, x: nat)
    requires
        ml(lm, a, c),
        ee(e, f),
        x < b.locals@.len() ==> (szal(m, b.locals@[x as int].ty) matches Some((n, _)) ==> grow1(lm, l2, n)),
    ensures
        rf(l2, live(m, e, b, a, fr, x), live(m, f, b, c, fr, x)),
{
    if x < b.locals@.len() && x < fr.locs.len() {
        if let Some((z, al)) = szal(m, b.locals@[x as int].ty) {
            let l = choose|l: Seq<Cb>| l.len() == z && l2 == #[trigger] lm.push(l);
            let id = fr.locs[x as int];
            lemma_kill(lm, a, c, id);
            let (a0, c0) = (kill(a, id), kill(c, id));
            lemma_mshape(lm, a0, c0);
            lemma_new_obj(lm, a0, c0, (e.stack)(mshape(a0), z, al), z, al, OKind::Stack, l, blank(z), blank(z));
        }
    }
}

/// **A statement in two runs.**
pub proof fn lemma_stmt(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, l2: Lm, b: Body, a: Mem, c: Mem, fr: EFr, s: StatementKind)
    requires
        ml(lm, a, c),
        ee(e, f),
        stmt_to(m, e, lm, b, a, fr, s, l2),
    ensures
        rf(l2, stmt(m, e, b, a, fr, s), stmt(m, f, b, c, fr, s)),
{
    hide(assign);
    hide(assign_to);
    hide(set_discr);
    hide(discr_to);
    hide(live);
    hide(copy_no);
    hide(cno_to);
    hide(op_pub);
    hide(oper);
    hide(grow1);
    match s {
        StatementKind::Assign(p, rv) => lemma_assign(m, e, f, lm, b, a, c, fr, p, rv),
        StatementKind::SetDiscriminant { place, variant_index } => lemma_set_discr(m, e, f, lm, b, a, c, fr, place, variant_index as nat),
        StatementKind::StorageLive(x) => lemma_live(m, e, f, lm, l2, b, a, c, fr, x as nat),
        StatementKind::StorageDead(x) => { if x < fr.locs.len() { lemma_kill(lm, a, c, fr.locs[x as int]); } },
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(x)) => lemma_op_pub(m, e, f, lm, b, a, c, fr, x),
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(x)) => lemma_copy_no(m, e, f, lm, b, a, c, fr, x),
        _ => {},
    }
}

/// The label memories `ls[0..=n]` around the first `n` statements.
pub open spec fn stmts_to(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ss: Seq<Statement>, ls: Seq<Lm>, n: nat) -> bool {
    forall|i: int| 0 <= i < n ==> (stmts(m, e, b, mem, fr, ss, i as nat) matches Ok((m1, f1)) ==> stmt_to(m, e, ls[i], b, m1, f1, (#[trigger] ss[i]).kind, ls[i + 1]))
}

/// The rules of the first `n` statements and of one more.
pub proof fn lemma_sto_push(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, ss: Seq<Statement>, l: Seq<Lm>, x: Lm, j: nat)
    requires
        stmts_to(m, e, b, mem, fr, ss, l, j),
        l.len() == j + 1,
        j < ss.len(),
        stmts(m, e, b, mem, fr, ss, j) matches Ok((a, g)) ==> stmt_to(m, e, l[j as int], b, a, g, ss[j as int].kind, x),
    ensures
        stmts_to(m, e, b, mem, fr, ss, l.push(x), j + 1),
{
    let out = l.push(x);
    assert forall|i: int| 0 <= i < j + 1 implies (stmts(m, e, b, mem, fr, ss, i as nat) matches Ok((a, g)) ==> stmt_to(m, e, out[i], b, a, g, (#[trigger] ss[i]).kind, out[i + 1])) by {
        if i < j { assert(out[i] == l[i] && out[i + 1] == l[i + 1]); }
    }
}

/// **The first `n` statements in two runs.**
pub proof fn lemma_stmts(m: MirCrate, e: EEnv, f: EEnv, b: Body, a: Mem, c: Mem, fr: EFr, ss: Seq<Statement>, ls: Seq<Lm>, n: nat)
    requires
        ls.len() == ss.len() + 1,
        n <= ss.len(),
        ml(ls[0], a, c),
        ee(e, f),
        stmts_to(m, e, b, a, fr, ss, ls, n),
    ensures
        rf(ls[n as int], stmts(m, e, b, a, fr, ss, n), stmts(m, f, b, c, fr, ss, n)),
    decreases n,
{
    hide(stmt);
    hide(stmt_to);
    hide(ml);
    if n > 0 {
        let j = (n - 1) as nat;
        lemma_stmts(m, e, f, b, a, c, fr, ss, ls, j);
        if let (Ok((a1, f1)), Ok((c1, _))) = (stmts(m, e, b, a, fr, ss, j), stmts(m, f, b, c, fr, ss, j)) {
            assert(stmt_to(m, e, ls[j as int], b, a1, f1, ss[j as int].kind, ls[n as int]));
            lemma_stmt(m, e, f, ls[j as int], ls[n as int], b, a1, c1, f1, ss[j as int].kind);
        }
    }
}

} // verus!

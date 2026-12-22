//! **Two runs show the same**: `sem_leak`'s observations of a step are equal in two runs, one of which meets the rules, unless one of
//! the steps is undefined.
#[allow(unused_imports)]
use crate::leak_call::*;
#[allow(unused_imports)]
use crate::leak_ev::*;
#[allow(unused_imports)]
use crate::leak_leaves::*;
#[allow(unused_imports)]
use crate::leak_mem::*;
#[allow(unused_imports)]
use crate::leak_rval::*;
#[allow(unused_imports)]
use crate::leak_stm::*;
#[allow(unused_imports)]
use crate::leak_sys::*;
#[allow(unused_imports)]
use crate::leak_val::*;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{drop_row, find, inst_idx, layout, offs_of, rigid};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[allow(unused_imports)]
use crate::sem_eff_leaf::*;
#[allow(unused_imports)]
use crate::sem_eff_run::*;
#[allow(unused_imports)]
use crate::sem_leak::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[allow(unused_imports)]
use crate::leak_term::*;
#[allow(unused_imports)]
use crate::leak_step::*;
#[allow(unused_imports)]
use crate::leak_rv::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ places and operands

proof fn lemma_projs_down(m: MirCrate, e: EEnv, lm: Lm, b: Body, mem: Mem, fr: EFr, base: Pl, ps: Seq<ProjectionElem>, n: nat, k: nat)
    requires
        projs_pub(m, e, lm, b, mem, fr, base, ps, n),
        k <= n <= ps.len(),
    ensures
        projs_pub(m, e, lm, b, mem, fr, base, ps, k),
    decreases n,
{
    if k < n { lemma_projs_down(m, e, lm, b, mem, fr, base, ps, (n - 1) as nat, k); }
}

pub proof fn lemma_place_ob(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, p: Place)
    requires
        ml(lm, a, c),
        ee(e, f),
        place_pub(m, e, lm, b, a, fr, p),
    ensures
        place_ob(m, e, b, a, fr, p) == place_ob(m, f, b, c, fr, p),
{
    hide(projs);
    hide(projs_pub);
    lemma_loc_pl(lm, a, c, b, fr, p.local as nat);
    if let Ok(base) = loc_pl(b, a, fr, p.local as nat) {
        let ps = p.projection@;
        assert forall|n: int| 0 <= n < ps.len() + 1 implies #[trigger] projs(m, e, b, a, fr, base, ps, n as nat) == projs(m, f, b, c, fr, base, ps, n as nat) by {
            lemma_projs_down(m, e, lm, b, a, fr, base, ps, ps.len(), n as nat);
            lemma_projs(m, e, f, lm, b, a, c, fr, base, ps, n as nat);
        }
        assert(place_ob(m, e, b, a, fr, p) =~= place_ob(m, f, b, c, fr, p));
    }
}

pub proof fn lemma_oper_ob(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, x: Operand, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        oper_to(m, e, lm, b, a, fr, x, k),
    ensures
        oper_ob(m, e, b, a, fr, x) == oper_ob(m, f, b, c, fr, x),
{
    hide(place);
    hide(place_ob);
    hide(place_pub);
    hide(get_to);
    match x { Operand::Copy(p) | Operand::Move(p) => lemma_place_ob(m, e, f, lm, b, a, c, fr, p), _ => {} }
}

pub proof fn lemma_op_pub_ob(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, x: Operand)
    requires
        ml(lm, a, c),
        ee(e, f),
        op_pub(m, e, lm, b, a, fr, x),
    ensures
        oper_ob(m, e, b, a, fr, x) == oper_ob(m, f, b, c, fr, x),
{
    hide(oper_to);
    hide(oper_ob);
    let k = choose|k: Seq<Cb>| #[trigger] oper_to(m, e, lm, b, a, fr, x, k) && pb(k);
    lemma_oper_ob(m, e, f, lm, b, a, c, fr, x, k);
}

pub proof fn lemma_opers_ob(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, xs: Seq<Operand>, ks: Seq<Seq<Cb>>, n: nat)
    requires
        ml(lm, a, c),
        ee(e, f),
        opers_to(m, e, lm, b, a, fr, xs, ks),
    ensures
        opers_ob(m, e, b, a, fr, xs, n) == opers_ob(m, f, b, c, fr, xs, n),
    decreases n,
{
    hide(oper_to);
    hide(oper_ob);
    if 0 < n <= xs.len() {
        lemma_opers_ob(m, e, f, lm, b, a, c, fr, xs, ks, (n - 1) as nat);
        assert(oper_to(m, e, lm, b, a, fr, xs[n - 1], ks[n - 1]));
        lemma_oper_ob(m, e, f, lm, b, a, c, fr, xs[n - 1], ks[n - 1]);
    }
}

// ------------------------------------------------------------------ statements

proof fn lemma_bin_ob(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, op: BinOp, x: Operand, y: Operand, dt: Ty, ks: Seq<Seq<Cb>>, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        ks.len() == 2 && oper_to(m, e, lm, b, a, fr, x, ks[0]) && oper_to(m, e, lm, b, a, fr, y, ks[1]) && bin_to(op, ks[0], ks[1], k),
    ensures
        ({
            let rv = Rvalue::BinaryOp(op, x, y);
            ub(rval(m, e, b, a, fr, rv, dt)) || ub(rval(m, f, b, c, fr, rv, dt)) || rval_ob(m, e, b, a, fr, rv) == rval_ob(m, f, b, c, fr, rv)
        }),
{
    hide(rval);
    hide(oper);
    hide(oper_to);
    hide(oper_ob);
    hide(rbin);
    hide(ml);
    hide(lo);
    lemma_open_bin(m, e, b, a, fr, op, x, y, dt);
    lemma_open_bin(m, f, b, c, fr, op, x, y, dt);
    lemma_oper(m, e, f, lm, b, a, c, fr, x, ks[0]);
    lemma_oper(m, e, f, lm, b, a, c, fr, y, ks[1]);
    lemma_oper_ob(m, e, f, lm, b, a, c, fr, x, ks[0]);
    lemma_oper_ob(m, e, f, lm, b, a, c, fr, y, ks[1]);
    if let (Ok(u), Ok(w), Ok(u2), Ok(w2)) = (oper(m, e, b, a, fr, x), oper(m, e, b, a, fr, y), oper(m, f, b, c, fr, x), oper(m, f, b, c, fr, y)) {
        if pb(ks[0]) { lemma_lo_pub(ks[0], u.bs, u2.bs); }
        if pb(ks[1]) { lemma_lo_pub(ks[1], w.bs, w2.bs); }
    }
}

proof fn lemma_rval_ob(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, rv: Rvalue, dt: Ty, ks: Seq<Seq<Cb>>, k: Seq<Cb>)
    requires
        ml(lm, a, c),
        ee(e, f),
        rval_to(m, e, lm, b, a, fr, rv, dt, ks, k),
    ensures
        ub(rval(m, e, b, a, fr, rv, dt)) || ub(rval(m, f, b, c, fr, rv, dt)) || rval_ob(m, e, b, a, fr, rv) == rval_ob(m, f, b, c, fr, rv),
{
    hide(rval);
    hide(oper);
    hide(oper_to);
    hide(oper_ob);
    hide(opers_to);
    hide(opers_ob);
    hide(place);
    hide(place_pub);
    hide(place_ob);
    hide(bin_to);
    hide(un_to);
    hide(cast_to);
    hide(agg_to);
    hide(rep_to);
    hide(pl_tag);
    hide(ml);
    match rv {
        Rvalue::Use(x, _) => { if x is RuntimeChecks { reveal(oper_ob); } else { lemma_oper_ob(m, e, f, lm, b, a, c, fr, x, k); } },
        Rvalue::BinaryOp(op, x, y) => lemma_bin_ob(m, e, f, lm, b, a, c, fr, op, x, y, dt, ks, k),
        Rvalue::CheckedBinaryOp(_, x, y) => { lemma_oper_ob(m, e, f, lm, b, a, c, fr, x, ks[0]); lemma_oper_ob(m, e, f, lm, b, a, c, fr, y, ks[1]); },
        Rvalue::UnaryOp(_, x) | Rvalue::Cast(_, x, _) | Rvalue::Repeat(x, _) => lemma_oper_ob(m, e, f, lm, b, a, c, fr, x, ks[0]),
        Rvalue::Aggregate(_, xs) => lemma_opers_ob(m, e, f, lm, b, a, c, fr, xs@, ks, xs@.len()),
        Rvalue::Ref(_, _, p) | Rvalue::Reborrow(_, _, p) | Rvalue::AddressOf(_, p) | Rvalue::Len(p) | Rvalue::Discriminant(p) => lemma_place_ob(m, e, f, lm, b, a, c, fr, p),
        Rvalue::CopyForDeref(p) => { lemma_oper_ob(m, e, f, lm, b, a, c, fr, Operand::Copy(p), k); reveal(oper_ob); },
        _ => {},
    }
}

proof fn lemma_assign_ob(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, p: Place, rv: Rvalue)
    requires
        ml(lm, a, c),
        ee(e, f),
        assign_to(m, e, lm, b, a, fr, p, rv),
    ensures
        ub(assign(m, e, b, a, fr, p, rv)) || ub(assign(m, f, b, c, fr, p, rv)) || stmt_ob(m, e, b, a, fr, StatementKind::Assign(p, rv)) == stmt_ob(m, f, b, c, fr, StatementKind::Assign(p, rv)),
{
    hide(rval);
    hide(rval_to);
    hide(rval_ob);
    hide(place);
    hide(place_pub);
    hide(place_ob);
    hide(set);
    hide(store_to);
    hide(ml);
    lemma_place_ob(m, e, f, lm, b, a, c, fr, p);
    lemma_place(m, e, f, lm, b, a, c, fr, p);
    let (ks, k) = choose|ks: Seq<Seq<Cb>>, k: Seq<Cb>| #[trigger] assign_by(m, e, lm, b, a, fr, p, rv, ks, k);
    if let Ok(pl) = place(m, e, b, a, fr, p) { lemma_rval_ob(m, e, f, lm, b, a, c, fr, rv, pl.ty, ks, k); }
}

proof fn lemma_cno_ob(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, b: Body, a: Mem, c: Mem, fr: EFr, x: CopyNonOverlapping)
    requires
        ml(lm, a, c),
        ee(e, f),
        cno_to(m, e, lm, b, a, fr, x),
    ensures
        ub(copy_no(m, e, b, a, fr, x)) || ub(copy_no(m, f, b, c, fr, x)) || cno_ob(m, e, b, a, fr, x) == cno_ob(m, f, b, c, fr, x),
{
    hide(oper);
    hide(oper_ob);
    hide(op_pub);
    hide(ml);
    hide(copy_mem);
    hide(crate::leak_leaf::move_to);
    hide(split_ptr);
    hide(szal);
    lemma_op_pub_ob(m, e, f, lm, b, a, c, fr, x.src);
    lemma_op_pub_ob(m, e, f, lm, b, a, c, fr, x.dst);
    lemma_op_pub_ob(m, e, f, lm, b, a, c, fr, x.count);
    lemma_op_pub(m, e, f, lm, b, a, c, fr, x.src);
    lemma_op_pub(m, e, f, lm, b, a, c, fr, x.dst);
    lemma_op_pub(m, e, f, lm, b, a, c, fr, x.count);
}

/// A statement shows the same in the two runs.
pub proof fn lemma_stmt_ob(m: MirCrate, e: EEnv, f: EEnv, lm: Lm, l2: Lm, b: Body, a: Mem, c: Mem, fr: EFr, s: StatementKind)
    requires
        ml(lm, a, c),
        ee(e, f),
        stmt_to(m, e, lm, b, a, fr, s, l2),
    ensures
        ub(stmt(m, e, b, a, fr, s)) || ub(stmt(m, f, b, c, fr, s)) || stmt_ob(m, e, b, a, fr, s) == stmt_ob(m, f, b, c, fr, s),
{
    hide(assign);
    hide(assign_to);
    hide(copy_no);
    hide(cno_to);
    hide(cno_ob);
    hide(rval_ob);
    hide(oper);
    hide(oper_ob);
    hide(op_pub);
    hide(place);
    hide(place_pub);
    hide(place_ob);
    hide(ml);
    hide(live);
    hide(set_discr);
    match s {
        StatementKind::Assign(p, rv) => lemma_assign_ob(m, e, f, lm, b, a, c, fr, p, rv),
        StatementKind::SetDiscriminant { place, .. } => lemma_place_ob(m, e, f, lm, b, a, c, fr, place),
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(x)) => lemma_op_pub_ob(m, e, f, lm, b, a, c, fr, x),
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(x)) => lemma_cno_ob(m, e, f, lm, b, a, c, fr, x),
        _ => {},
    }
}

pub proof fn lemma_stmts_ob(m: MirCrate, e: EEnv, f: EEnv, b: Body, a: Mem, c: Mem, fr: EFr, ss: Seq<Statement>, ls: Seq<Lm>, n: nat)
    requires
        ls.len() == ss.len() + 1,
        n <= ss.len(),
        ml(ls[0], a, c),
        ee(e, f),
        stmts_to(m, e, b, a, fr, ss, ls, n),
    ensures
        ub(stmts(m, e, b, a, fr, ss, n)) || ub(stmts(m, f, b, c, fr, ss, n)) || stmts_ob(m, e, b, a, fr, ss, n) == stmts_ob(m, f, b, c, fr, ss, n),
    decreases n,
{
    hide(stmt);
    hide(stmt_to);
    hide(stmt_ob);
    hide(ml);
    if n > 0 {
        let j = (n - 1) as nat;
        lemma_stmts(m, e, f, b, a, c, fr, ss, ls, j);
        lemma_stmts_ob(m, e, f, b, a, c, fr, ss, ls, j);
        if let (Ok((a1, f1)), Ok((c1, _))) = (stmts(m, e, b, a, fr, ss, j), stmts(m, f, b, c, fr, ss, j)) {
            assert(stmt_to(m, e, ls[j as int], b, a1, f1, ss[j as int].kind, ls[n as int]));
            lemma_stmt_ob(m, e, f, ls[j as int], ls[n as int], b, a1, c1, f1, ss[j as int].kind);
        }
    }
}

// ------------------------------------------------------------------ calls

/// Every argument a leaf shows has public classes, if the leaf has a result.
proof fn lemma_shown(se: Set<nat>, m: MirCrate, e: EEnv, lm: Lm, mem: Mem, io: Io, l: Leaf, g: Option<GenericArgs>, ks: Seq<Seq<Cb>>, vs: Seq<EV>, rt: Ty, k: Seq<Cb>, nw: Seq<Cb>, i: int)
    requires
        leaf_to(se, m, e, lm, mem, io, l, g, ks, vs, rt, k, nw),
        ks.len() == vs.len(),
        !(leaf(m, e, mem, io, l, g, vs, rt) is Err),
        !(l is Nop),
        0 <= i < vs.len(),
        !hidden(l, i),
    ensures
        pb(ks[i]),
{
    lemma_leaf_ok(m, e, mem, io, l, g, vs, rt);
    if on_ty(l) && !(l is Inhabited || l is ZeroValid || l is SizeOf || l is AlignOf) {
        let (t, p) = (ty_arg(g)->Some_0, ptr_arg(vs[0])->Ok_0);
        assert(ptr_to(m, lm, mem, l, t, p, ks, vs, k));
        lemma_shown_p(m, lm, mem, l, t, p, ks, vs, k, i);
    }
}

proof fn lemma_shown_p(m: MirCrate, lm: Lm, mem: Mem, l: Leaf, t: Ty, p: PV, ks: Seq<Seq<Cb>>, vs: Seq<EV>, k: Seq<Cb>, i: int)
    requires
        ptr_to(m, lm, mem, l, t, p, ks, vs, k),
        ks.len() == vs.len() == nargs_of(l),
        pb(ks[0]),
        0 <= i < vs.len(),
        !hidden(l, i),
    ensures
        pb(ks[i]),
{
    hide(pb);
    match l {
        Leaf::WriteBytes => { if i == 2 { assert(pb(ks[2])); } },
        Leaf::Load | Leaf::Store | Leaf::Xchg => {},
        _ => { assert(pbs(ks)); },
    }
}

/// A leaf with a result had its arguments.
proof fn lemma_leaf_ok(m: MirCrate, e: EEnv, mem: Mem, io: Io, l: Leaf, g: Option<GenericArgs>, vs: Seq<EV>, rt: Ty)
    requires
        !(leaf(m, e, mem, io, l, g, vs, rt) is Err),
        !(l is Nop),
    ensures
        vs.len() == nargs_of(l),
        on_ty(l) ==> ty_arg(g) is Some,
        l is SizeOf || l is AlignOf ==> split_ptr(vs[0].bs) is Ok,
        on_ty(l) && !(l is Inhabited || l is ZeroValid || l is SizeOf || l is AlignOf) ==> ptr_arg(vs[0]) is Ok,
{
    hide(leaf);
    hide(split_ptr);
    if vs.len() != nargs_of(l) { lemma_o_nop(m, e, mem, io, l, g, vs, rt); }
    else if l is SizeOf { lemma_o_sizeof(m, e, mem, io, g, vs, rt); }
    else if l is AlignOf { lemma_o_alignof(m, e, mem, io, g, vs, rt); }
    else if l is Inhabited { lemma_o_inhabited(m, e, mem, io, g, vs, rt); }
    else if l is ZeroValid { lemma_o_zerovalid(m, e, mem, io, g, vs, rt); }
    else if on_ty(l) { lemma_open_leaf(m, e, mem, io, l, g, vs, rt); }
}

proof fn lemma_args_ob(se: Set<nat>, m: MirCrate, e: EEnv, lm: Lm, mem: Mem, io: Io, l: Leaf, g: Option<GenericArgs>, ks: Seq<Seq<Cb>>, us: Seq<EV>, vs: Seq<EV>, rt: Ty, k: Seq<Cb>, nw: Seq<Cb>)
    requires
        leaf_to(se, m, e, lm, mem, io, l, g, ks, us, rt, k, nw),
        vls(ks, us, vs),
        !(leaf(m, e, mem, io, l, g, us, rt) is Err),
    ensures
        args_ob(l, us) == args_ob(l, vs),
{
    hide(leaf);
    hide(leaf_to);
    hide(hidden);
    assert forall|i: int| 0 <= i < us.len() implies args_ob(l, us)[i] == args_ob(l, vs)[i] by {
        assert(us[i].ty == vs[i].ty);
        if !hidden(l, i) {
            assert(!(l is Nop)) by { reveal(hidden); }
            lemma_shown(se, m, e, lm, mem, io, l, g, ks, us, rt, k, nw, i);
            lemma_lo_pub(ks[i], us[i].bs, vs[i].bs);
        }
    }
    assert(args_ob(l, us) =~= args_ob(l, vs));
}

proof fn lemma_call_ob(se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, l2: Lm, c: Cfg, d: Cfg, a: Mem, b: Mem, fr: EFr, t: Tgt, u: Tgt, p: Pl, next: Option<nat>, ks: Seq<Seq<Cb>>)
    requires
        ef(se, e, f),
        ioq(se, c.io, d.io),
        ml(lm, a, b),
        t.j == u.j,
        t.g == u.g,
        vls(ks, t.vs, u.vs),
        call_to(se, m, e, lm, a, c.io, t, Some(p), next, ks, l2),
    ensures
        undef(call(m, e, c, a, fr, t, Some(p), next)) || undef(call(m, f, d, b, fr, u, Some(p), next))
            || call_ob(m, e, a, c.io, t, p.ty, next) == call_ob(m, f, b, d.io, u, p.ty, next),
{
    hide(call);
    hide(panics);
    hide(leaf_of);
    hide(leaf);
    hide(leaf_to);
    hide(enter);
    hide(ml);
    hide(vls);
    hide(ioq);
    hide(store_to);
    hide(args_ob);
    if t.j < m.insts@.len() {
        let x = m.insts@[t.j as int];
        if !(panics(x) && next is None) {
            lemma_open_call(m, e, c, a, fr, t, Some(p), next);
            lemma_open_call(m, f, d, b, fr, u, Some(p), next);
            if let Some(l) = leaf_of(x) {
                let (k, nw) = choose|k: Seq<Cb>, nw: Seq<Cb>| #[trigger] leaf_by(se, m, e, lm, a, c.io, l, t, p, ks, k, nw, l2);
                lemma_leaf(se, m, e, f, lm, a, b, c.io, d.io, l, t.g, ks, t.vs, u.vs, p.ty, k, nw);
                if !(leaf(m, e, a, c.io, l, t.g, t.vs, p.ty) is Err) { lemma_args_ob(se, m, e, lm, a, c.io, l, t.g, ks, t.vs, u.vs, p.ty, k, nw); }
            }
        }
    }
}

proof fn lemma_open_tcall_ob(m: MirCrate, e: EEnv, io: Io, b: Body, mem: Mem, fr: EFr, func: Operand, args: Seq<Operand>, dest: Place, next: Option<nat>)
    ensures
        tcall_ob(m, e, io, b, mem, fr, func, args, dest, next) == oper_ob(m, e, b, mem, fr, func) + opers_ob(m, e, b, mem, fr, args, args.len()) + place_ob(m, e, b, mem, fr, dest)
            + match callee(m, e, b, mem, fr, func, args, dest) { Ok((g, d)) => call_ob(m, e, mem, io, g, d.ty, next), Err(_) => seq![] },
{
    hide(oper);
    hide(oper_ob);
    hide(opers);
    hide(opers_ob);
    hide(place);
    hide(place_ob);
    hide(target_of);
    hide(call_ob);
}

proof fn lemma_tcall_ob(se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, l2: Lm, c: Cfg, d: Cfg, b: Body, a: Mem, a2: Mem, fr: EFr, func: Operand, args: Seq<Operand>, dest: Place, next: Option<nat>)
    requires
        ef(se, e, f),
        ioq(se, c.io, d.io),
        ml(lm, a, a2),
        tcall_to(se, m, e, lm, c.io, b, a, fr, func, args, dest, next, l2),
    ensures
        undef(tcall(m, e, c, b, a, fr, func, args, dest, next)) || undef(tcall(m, f, d, b, a2, fr, func, args, dest, next))
            || tcall_ob(m, e, c.io, b, a, fr, func, args, dest, next) == tcall_ob(m, f, d.io, b, a2, fr, func, args, dest, next),
{
    hide(callee);
    hide(call);
    hide(call_to);
    hide(call_ob);
    hide(tcall_ob);
    hide(oper_ob);
    hide(opers_ob);
    hide(place_ob);
    hide(oper_to);
    hide(opers_to);
    hide(place_pub);
    hide(target_to);
    hide(oper);
    hide(opers);
    hide(vls);
    hide(ml);
    hide(ioq);
    let (kf, ks, kt) = choose|kf: Seq<Cb>, ks: Seq<Seq<Cb>>, kt: Seq<Seq<Cb>>| {
        &&& #[trigger] callee_by(m, e, lm, b, a, fr, func, args, dest, kf, ks, kt)
        &&& callee(m, e, b, a, fr, func, args, dest) matches Ok((g, d)) ==> call_to(se, m, e, lm, a, c.io, g, Some(d), next, kt, l2)
    };
    lemma_callee(m, e, f, lm, b, a, a2, fr, func, args, dest, kf, ks, kt);
    lemma_open_tcall_ob(m, e, c.io, b, a, fr, func, args, dest, next);
    lemma_open_tcall_ob(m, f, d.io, b, a2, fr, func, args, dest, next);
    lemma_oper_ob(m, e, f, lm, b, a, a2, fr, func, kf);
    lemma_opers_ob(m, e, f, lm, b, a, a2, fr, args, ks, args.len());
    lemma_place_ob(m, e, f, lm, b, a, a2, fr, dest);
    if let (Ok((g, p)), Ok((h, _))) = (callee(m, e, b, a, fr, func, args, dest), callee(m, f, b, a2, fr, func, args, dest)) {
        lemma_call_ob(se, m, e, f, lm, l2, c, d, a, a2, fr, g, h, p, next, kt);
    }
}

/// A terminator shows the same in the two runs.
pub proof fn lemma_term_ob(dc: Set<nat>, se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, l2: Lm, c: Cfg, d: Cfg, b: Body, a: Mem, a2: Mem, fr: EFr, t: TerminatorKind)
    requires
        ef(se, e, f),
        ioq(se, c.io, d.io),
        ml(lm, a, a2),
        term_to(dc, se, m, e, lm, c.io, b, a, fr, t, l2),
    ensures
        undef(term(m, e, c, b, a, fr, t)) || undef(term(m, f, d, b, a2, fr, t)) || term_ob(m, e, c.io, b, a, fr, t) == term_ob(m, f, d.io, b, a2, fr, t),
{
    hide(term);
    hide(tcall);
    hide(tcall_ob);
    hide(tcall_to);
    hide(oper_ob);
    hide(op_pub);
    hide(place);
    hide(place_ob);
    hide(place_pub);
    hide(ret_by);
    hide(drop_to);
    hide(ml);
    hide(ioq);
    match t {
        TerminatorKind::SwitchInt { discr, .. } => lemma_op_pub_ob(m, e, f, lm, b, a, a2, fr, discr),
        TerminatorKind::Assert { cond, .. } => lemma_op_pub_ob(m, e, f, lm, b, a, a2, fr, cond),
        TerminatorKind::Drop { place: p, .. } => lemma_place_ob(m, e, f, lm, b, a, a2, fr, p),
        TerminatorKind::Call { func, args, destination, target, .. } => {
            lemma_open_tcall(m, e, c, b, a, fr, t);
            lemma_open_tcall(m, f, d, b, a2, fr, t);
            lemma_tcall_ob(se, m, e, f, lm, l2, c, d, b, a, a2, fr, func, args@, destination, next_of(target));
        },
        _ => {},
    }
}

/// **A step shows the same in two runs**, unless one is undefined there.
pub proof fn lemma_step_ob(dc: Set<nat>, se: Set<nat>, m: MirCrate, e: EEnv, f: EEnv, lm: Lm, l2: Lm, c: Cfg, d: Cfg)
    requires
        ef(se, e, f),
        cr(se, lm, c, d),
        step_to(dc, se, m, e, c, lm, l2),
    ensures
        undef(step(m, e, c)) || undef(step(m, f, d)) || step_sh(dc, m, e, c).ob == step_sh(dc, m, f, d).ob,
{
    hide(stmts);
    hide(stmts_ob);
    hide(stmts_to);
    hide(term);
    hide(term_ob);
    hide(term_to);
    hide(freed);
    hide(ml);
    hide(ioq);
    if c.stk.len() > 0 && c.stk.last().inst < m.insts@.len() {
        let fr = c.stk.last();
        if let Some(b) = m.insts@[fr.inst as int].body {
            if fr.bb < b.blocks@.len() {
                let k = b.blocks@[fr.bb as int];
                let ss = k.statements@;
                let ls = choose|ls: Seq<Lm>| #[trigger] block_by(dc, se, m, e, c, b, k, lm, ls, l2);
                lemma_stmts(m, e, f, b, c.mem, d.mem, fr, ss, ls, ss.len());
                lemma_stmts_ob(m, e, f, b, c.mem, d.mem, fr, ss, ls, ss.len());
                if let (Ok((a, f1)), Ok((a2, _))) = (stmts(m, e, b, c.mem, fr, ss, ss.len()), stmts(m, f, b, d.mem, fr, ss, ss.len())) {
                    lemma_term_ob(dc, se, m, e, f, ls.last(), l2, c, d, b, a, a2, f1, k.terminator.kind);
                }
            }
        }
    }
}

} // verus!

//! **A call in its place**: the run of a function above other frames is its run alone (`thm_nested`), until it returns to them. The claim of a row is about
//! `eff_run`, the function alone; this is what its caller's run makes of it.
#[allow(unused_imports)]
use crate::mir::*;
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

// ------------------------------------------------------------------ a frame's way back is not read before it returns

proof fn lemma_proj(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, h: EFr, pl: Pl, pe: ProjectionElem)
    requires h.locs == f.locs,
    ensures proj(m, e, b, mem, f, pl, pe) == proj(m, e, b, mem, h, pl, pe),
{
    hide(get); hide(fld_pl); hide(pl_active); hide(covers); hide(elem_pl); hide(split_ptr); hide(int_val);
}

proof fn lemma_projs(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, h: EFr, base: Pl, ps: Seq<ProjectionElem>, n: nat)
    requires h.locs == f.locs,
    ensures projs(m, e, b, mem, f, base, ps, n) == projs(m, e, b, mem, h, base, ps, n),
    decreases n,
{
    hide(proj); hide(gd_ok);
    if 0 < n <= ps.len() {
        lemma_projs(m, e, b, mem, f, h, base, ps, (n - 1) as nat);
        if let Ok(pl) = projs(m, e, b, mem, f, base, ps, (n - 1) as nat) { lemma_proj(m, e, b, mem, f, h, pl, ps[n - 1]); }
    }
}

proof fn lemma_place(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, h: EFr, p: Place)
    requires h.locs == f.locs,
    ensures place(m, e, b, mem, f, p) == place(m, e, b, mem, h, p),
{
    hide(projs);
    if let Ok(base) = loc_pl(b, mem, f, p.local as nat) { lemma_projs(m, e, b, mem, f, h, base, p.projection@, p.projection@.len()); }
}

proof fn lemma_oper(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, h: EFr, x: Operand)
    requires h.locs == f.locs,
    ensures oper(m, e, b, mem, f, x) == oper(m, e, b, mem, h, x),
{
    hide(place); hide(get); hide(norm); hide(alloc_bytes); hide(bool_ty);
    match x {
        Operand::Copy(p) | Operand::Move(p) => { lemma_place(m, e, b, mem, f, h, p); },
        _ => {},
    }
}

proof fn lemma_opers(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, h: EFr, xs: Seq<Operand>, n: nat)
    requires h.locs == f.locs,
    ensures opers(m, e, b, mem, f, xs, n) == opers(m, e, b, mem, h, xs, n),
    decreases n,
{
    hide(oper);
    if 0 < n <= xs.len() { lemma_opers(m, e, b, mem, f, h, xs, (n - 1) as nat); lemma_oper(m, e, b, mem, f, h, xs[n - 1]); }
}

proof fn lemma_rval_bin(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, h: EFr, op: BinOp, x: Operand, y: Operand, dt: Ty)
    requires h.locs == f.locs,
    ensures rval(m, e, b, mem, f, Rvalue::BinaryOp(op, x, y), dt) == rval(m, e, b, mem, h, Rvalue::BinaryOp(op, x, y), dt),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr); hide(build_arr); hide(get); hide(gd_ok);
    hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    lemma_oper(m, e, b, mem, f, h, x);
    lemma_oper(m, e, b, mem, f, h, y);
}

proof fn lemma_rval_chk(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, h: EFr, op: BinOp, x: Operand, y: Operand, dt: Ty)
    requires h.locs == f.locs,
    ensures rval(m, e, b, mem, f, Rvalue::CheckedBinaryOp(op, x, y), dt) == rval(m, e, b, mem, h, Rvalue::CheckedBinaryOp(op, x, y), dt),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr); hide(build_arr); hide(get); hide(gd_ok);
    hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    lemma_oper(m, e, b, mem, f, h, x);
    lemma_oper(m, e, b, mem, f, h, y);
}

proof fn lemma_rval_op(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, h: EFr, rv: Rvalue, dt: Ty)
    requires h.locs == f.locs, rv is Use || rv is UnaryOp || rv is Repeat || rv is Cast || rv is Aggregate,
    ensures rval(m, e, b, mem, f, rv, dt) == rval(m, e, b, mem, h, rv, dt),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr); hide(build_arr); hide(get); hide(gd_ok);
    hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    match rv {
        Rvalue::Use(x, _) | Rvalue::UnaryOp(_, x) | Rvalue::Repeat(x, _) => lemma_oper(m, e, b, mem, f, h, x),
        Rvalue::Cast(ck, x, to) => { lemma_oper(m, e, b, mem, f, h, x); },
        Rvalue::Aggregate(_, ops) => lemma_opers(m, e, b, mem, f, h, ops@, ops@.len()),
        _ => {},
    }
}

proof fn lemma_rval_pl(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, h: EFr, rv: Rvalue, dt: Ty)
    requires h.locs == f.locs, !(rv is Use || rv is UnaryOp || rv is Repeat || rv is BinaryOp || rv is CheckedBinaryOp || rv is Cast || rv is Aggregate),
    ensures rval(m, e, b, mem, f, rv, dt) == rval(m, e, b, mem, h, rv, dt),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr); hide(build_arr); hide(get); hide(gd_ok);
    hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    match rv {
        Rvalue::Ref(_, _, p) | Rvalue::Reborrow(_, _, p) => {
            lemma_place(m, e, b, mem, f, h, p);
        },
        Rvalue::Discriminant(p) => { lemma_place(m, e, b, mem, f, h, p); },
        Rvalue::AddressOf(_, p) | Rvalue::Len(p) | Rvalue::CopyForDeref(p) => { lemma_place(m, e, b, mem, f, h, p); },
        _ => {},
    }
}

proof fn lemma_rval(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, h: EFr, rv: Rvalue, dt: Ty)
    requires h.locs == f.locs,
    ensures rval(m, e, b, mem, f, rv, dt) == rval(m, e, b, mem, h, rv, dt),
{
    hide(rval);
    if rv is Use || rv is UnaryOp || rv is Repeat || rv is BinaryOp || rv is CheckedBinaryOp || rv is Cast || rv is Aggregate {
        match rv {
            Rvalue::BinaryOp(op, x, y) => lemma_rval_bin(m, e, b, mem, f, h, op, x, y, dt),
            Rvalue::CheckedBinaryOp(op, x, y) => lemma_rval_chk(m, e, b, mem, f, h, op, x, y, dt),
            _ => lemma_rval_op(m, e, b, mem, f, h, rv, dt),
        }
    } else { lemma_rval_pl(m, e, b, mem, f, h, rv, dt); }
}

proof fn lemma_copy_no(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, h: EFr, c: CopyNonOverlapping)
    requires h.locs == f.locs,
    ensures copy_no(m, e, b, mem, f, c) == copy_no(m, e, b, mem, h, c),
{
    hide(oper); hide(copy_mem); hide(ptr_arg); hide(num_arg);
    lemma_oper(m, e, b, mem, f, h, c.src);
    lemma_oper(m, e, b, mem, f, h, c.dst);
    lemma_oper(m, e, b, mem, f, h, c.count);
}

proof fn lemma_set_discr(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, h: EFr, p: Place, k: nat)
    requires h.locs == f.locs,
    ensures set_discr(m, e, b, mem, f, p, k) == set_discr(m, e, b, mem, h, p, k),
{
    hide(place); hide(load); hide(set); hide(set_tag);
    lemma_place(m, e, b, mem, f, h, p);
}

/// `f`, to return to `d` and `k`.
pub open spec fn back_to(f: EFr, d: Option<Pl>, k: Option<nat>) -> EFr { EFr { dest: d, next: k, ..f } }

pub open spec fn both(r: Result<(Mem, EFr), Er>, d: Option<Pl>, k: Option<nat>) -> Result<(Mem, EFr), Er> {
    match r { Ok((m1, f1)) => Ok((m1, back_to(f1, d, k))), Err(x) => Err(x) }
}

proof fn lemma_stmt(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, s: StatementKind, d: Option<Pl>, k: Option<nat>)
    ensures stmt(m, e, b, mem, back_to(f, d, k), s) == both(stmt(m, e, b, mem, f, s), d, k),
        stmt(m, e, b, mem, f, s) matches Ok((_, f1)) ==> f1 == (EFr { locs: f1.locs, ..f }),
{
    hide(place); hide(rval); hide(set); hide(oper); hide(copy_no); hide(set_discr); hide(int_val); hide(new_obj);
    let h = back_to(f, d, k);
    match s {
        StatementKind::Assign(p, rv) => {
            lemma_place(m, e, b, mem, f, h, p);
            if let Ok(pl) = place(m, e, b, mem, f, p) { lemma_rval(m, e, b, mem, f, h, rv, pl.ty); }
        },
        StatementKind::SetDiscriminant { place, variant_index } => lemma_set_discr(m, e, b, mem, f, h, place, variant_index as nat),
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(x)) => lemma_oper(m, e, b, mem, f, h, x),
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) => lemma_copy_no(m, e, b, mem, f, h, c),
        _ => {},
    }
}

proof fn lemma_stmts(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, ss: Seq<Statement>, n: nat, d: Option<Pl>, k: Option<nat>)
    ensures stmts(m, e, b, mem, back_to(f, d, k), ss, n) == both(stmts(m, e, b, mem, f, ss, n), d, k),
        stmts(m, e, b, mem, f, ss, n) matches Ok((_, f1)) ==> f1 == (EFr { locs: f1.locs, ..f }),
    decreases n,
{
    hide(stmt);
    if 0 < n <= ss.len() {
        lemma_stmts(m, e, b, mem, f, ss, (n - 1) as nat, d, k);
        if let Ok((m1, f1)) = stmts(m, e, b, mem, f, ss, (n - 1) as nat) { lemma_stmt(m, e, b, m1, f1, ss[n - 1].kind, d, k); }
    }
}

// ------------------------------------------------------------------ steps

/// The stack `s` above the frames `lo`, its first frame to return to `d` and `k`.
pub open spec fn above(lo: Seq<EFr>, s: Seq<EFr>, d: Option<Pl>, k: Option<nat>) -> Seq<EFr> { lo + s.update(0, back_to(s[0], d, k)) }

pub open spec fn lift(c: Cfg, lo: Seq<EFr>, d: Option<Pl>, k: Option<nat>) -> Cfg { Cfg { stk: above(lo, c.stk, d, k), ..c } }

/// The return of `bs`, by a body of `insts[j]`, to the last frame of `lo`.
pub open spec fn returned(m: MirCrate, e: EEnv, lo: Seq<EFr>, j: nat, d: Option<Pl>, k: Option<nat>, bs: Seq<AB>, mem: Mem, io: Io) -> St {
    let c = Cfg { mem, stk: lo, io };
    let m2 = match d {
        Some(p) => if m.insts@[j as int].body matches Some(b) && p.ty != b.locals@[0].ty { Err(Er::Ub(Uk::Abi)) } else { set(m, e, mem, p, bs) },
        None => Ok(mem),
    };
    match (m2, k) {
        (Ok(m2), Some(k)) => St::Go(Cfg { mem: m2, stk: lo.update(lo.len() - 1, EFr { bb: k, ..lo.last() }), io }),
        (Err(r), _) => stop(c, r),
        (_, None) => stop(c, Er::Ub(Uk::Unreachable)),
    }
}

/// What a step alone, `a`, is above `lo`.
pub open spec fn lifted(m: MirCrate, e: EEnv, a: St, j: nat, lo: Seq<EFr>, d: Option<Pl>, k: Option<nat>) -> St {
    match a {
        St::Go(c1) => St::Go(lift(c1, lo, d, k)),
        St::Halt(EOut::Ret(bs, m1, io)) => returned(m, e, lo, j, d, k, bs, m1, io),
        St::Halt(o) => St::Halt(o),
    }
}

/// A step alone leaves a frame of the same function at the bottom.
pub open spec fn rooted(a: St, j: nat) -> bool { a matches St::Go(c1) ==> c1.stk.len() > 0 && c1.stk[0].inst == j }

/// The last frame of the two stacks, whichever it is.
spec fn top_of(c: Cfg, f: EFr, d: Option<Pl>, k: Option<nat>) -> EFr { if c.stk.len() == 1 { back_to(f, d, k) } else { f } }

/// Replacing the last frame, and what is above it, is the same above `lo`.
proof fn lemma_above(c: Cfg, f: EFr, lo: Seq<EFr>, d: Option<Pl>, k: Option<nat>)
    requires c.stk.len() > 0, f.inst == c.stk.last().inst,
    ensures ({
        let (n, t) = (c.stk.len(), above(lo, c.stk, d, k));
        &&& t.len() == lo.len() + n
        &&& t.update(t.len() - 1, top_of(c, f, d, k)) =~= above(lo, c.stk.update(n - 1, f), d, k)
        &&& c.stk.update(n - 1, f)[0].inst == c.stk[0].inst
        &&& forall|g: EFr| #[trigger] above(lo, c.stk.update(n - 1, f).push(g), d, k) =~= t.update(t.len() - 1, top_of(c, f, d, k)).push(g)
    }),
{
}

proof fn lemma_call(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, f: EFr, t: Tgt, dest: Option<Pl>, next: Option<nat>, lo: Seq<EFr>, d: Option<Pl>, k: Option<nat>)
    requires c.stk.len() > 0, f.inst == c.stk.last().inst,
    ensures ({
        let a = call(m, e, c, mem, f, t, dest, next);
        &&& call(m, e, lift(c, lo, d, k), mem, top_of(c, f, d, k), t, dest, next) == lifted(m, e, a, c.stk[0].inst, lo, d, k)
        &&& rooted(a, c.stk[0].inst) && !(a matches St::Halt(EOut::Ret(_, _, _)))
    }),
{
    hide(leaf); hide(leaf_of); hide(panics); hide(enter); hide(set); hide(above);
    lemma_above(c, f, lo, d, k);
    if let Some(n) = next { let g = EFr { bb: n, ..f }; lemma_above(c, g, lo, d, k); assert(top_of(c, g, d, k) == EFr { bb: n, ..top_of(c, f, d, k) }); }
}

proof fn lemma_at(c: Cfg, mem: Mem, f: EFr, n: nat, lo: Seq<EFr>, d: Option<Pl>, k: Option<nat>)
    requires c.stk.len() > 0, f.inst == c.stk.last().inst,
    ensures at(lift(c, lo, d, k), mem, top_of(c, f, d, k), n) == (match at(c, mem, f, n) { St::Go(c1) => St::Go(lift(c1, lo, d, k)), h => h }), rooted(at(c, mem, f, n), c.stk[0].inst),
{
    let g = EFr { bb: n, ..f };
    lemma_above(c, g, lo, d, k);
    assert(top_of(c, g, d, k) == EFr { bb: n, ..top_of(c, f, d, k) });
}

proof fn lemma_ret(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, f: EFr, lo: Seq<EFr>, d: Option<Pl>, k: Option<nat>)
    requires c.stk.len() > 0, lo.len() > 0, f.inst == c.stk.last().inst, m.insts@[f.inst as int].body == Some(b), c.stk.len() > 1 ==> f.dest == c.stk.last().dest && f.next == c.stk.last().next,
    ensures ({
        let a = ret(m, e, c, b, mem, f);
        &&& ret(m, e, lift(c, lo, d, k), b, mem, top_of(c, f, d, k)) == lifted(m, e, a, c.stk[0].inst, lo, d, k)
        &&& rooted(a, c.stk[0].inst)
    }),
{
    hide(get); hide(set); hide(muts_ok); hide(kill_all);
    let t = above(lo, c.stk, d, k);
    if c.stk.len() == 1 {
        assert(t.drop_last() =~= lo);
    } else {
        let s = c.stk.drop_last();
        assert(t.drop_last() =~= above(lo, s, d, k));
        assert(t.len() == lo.len() + c.stk.len());
        if let Some(n) = f.next {
            let u = above(lo, s, d, k);
            assert(u.update(u.len() - 1, EFr { bb: n, ..u.last() }) =~= above(lo, s.update(s.len() - 1, EFr { bb: n, ..s.last() }), d, k));
        }
    }
}

proof fn lemma_drop(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, f: EFr, pl: Pl, n: nat, lo: Seq<EFr>, d: Option<Pl>, k: Option<nat>)
    requires c.stk.len() > 0, f.inst == c.stk.last().inst,
    ensures ({
        let a = drop(m, e, c, mem, f, pl, n);
        &&& drop(m, e, lift(c, lo, d, k), mem, top_of(c, f, d, k), pl, n) == lifted(m, e, a, c.stk[0].inst, lo, d, k)
        &&& rooted(a, c.stk[0].inst) && !(a matches St::Halt(EOut::Ret(_, _, _)))
    }),
{
    hide(call); hide(vt_word); hide(crate::sem::drop_row); hide(crate::sem::inst_idx); hide(enc_pv); hide(fun_at); hide(at); hide(lift);
    lemma_at(c, mem, f, n, lo, d, k);
    assert(!(at(c, mem, f, n) is Halt)) by { reveal(at); }
    assert(lift(c, lo, d, k).io == c.io) by { reveal(lift); }
    assert forall|t: Tgt| ({
        let a = #[trigger] call(m, e, c, mem, f, t, None, Some(n));
        call(m, e, lift(c, lo, d, k), mem, top_of(c, f, d, k), t, None, Some(n)) == lifted(m, e, a, c.stk[0].inst, lo, d, k) && rooted(a, c.stk[0].inst) && !(a matches St::Halt(EOut::Ret(_, _, _)))
    }) by { lemma_call(m, e, c, mem, f, t, None, Some(n), lo, d, k); }
}

proof fn lemma_term(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, f: EFr, t: TerminatorKind, lo: Seq<EFr>, d: Option<Pl>, k: Option<nat>)
    requires c.stk.len() > 0, lo.len() > 0, f.inst == c.stk.last().inst, m.insts@[f.inst as int].body == Some(b), f.dest == c.stk.last().dest, f.next == c.stk.last().next,
    ensures ({
        let a = term(m, e, c, b, mem, f, t);
        &&& term(m, e, lift(c, lo, d, k), b, mem, top_of(c, f, d, k), t) == lifted(m, e, a, c.stk[0].inst, lo, d, k)
        &&& rooted(a, c.stk[0].inst)
        &&& a matches St::Halt(EOut::Ret(_, _, _)) ==> c.stk.len() == 1 && t is Return
    }),
{
    hide(oper); hide(opers); hide(place); hide(ret); hide(drop); hide(call); hide(target_of); hide(int_val); hide(pick); hide(at); hide(lift);
    let h = top_of(c, f, d, k);
    assert(lift(c, lo, d, k).io == c.io) by { reveal(lift); }
    assert forall|n: nat| ({
        let a = #[trigger] at(c, mem, f, n);
        at(lift(c, lo, d, k), mem, h, n) == lifted(m, e, a, c.stk[0].inst, lo, d, k) && rooted(a, c.stk[0].inst) && a is Go
    }) by { lemma_at(c, mem, f, n, lo, d, k); reveal(at); }
    match t {
        TerminatorKind::SwitchInt { discr, .. } => lemma_oper(m, e, b, mem, f, h, discr),
        TerminatorKind::Return => { lemma_ret(m, e, c, b, mem, f, lo, d, k); assert(ret(m, e, c, b, mem, f) matches St::Halt(EOut::Ret(_, _, _)) ==> c.stk.len() == 1) by { reveal(ret); } },
        TerminatorKind::Drop { place: p, target, .. } => { lemma_place(m, e, b, mem, f, h, p); if let Ok(pl) = place(m, e, b, mem, f, p) { lemma_drop(m, e, c, mem, f, pl, target as nat, lo, d, k); } },
        TerminatorKind::Call { func, args, destination, target, .. } => {
            lemma_oper(m, e, b, mem, f, h, func);
            lemma_opers(m, e, b, mem, f, h, args@, args@.len());
            lemma_place(m, e, b, mem, f, h, destination);
            if let (Ok(g), Ok(vs), Ok(p)) = (oper(m, e, b, mem, f, func), opers(m, e, b, mem, f, args@, args@.len()), place(m, e, b, mem, f, destination)) {
                if let Ok(j) = target_of(m, e, mem, g, vs) { lemma_call(m, e, c, mem, f, j, Some(p), match target { Some(k) => Some(k as nat), None => None }, lo, d, k); }
            }
        },
        TerminatorKind::Assert { cond, .. } => lemma_oper(m, e, b, mem, f, h, cond),
        _ => {},
    }
}

/// The block that the last frame of `c` is at returns.
pub open spec fn at_return(m: MirCrate, c: Cfg) -> bool {
    c.stk.len() > 0 && c.stk.last().inst < m.insts@.len() && (m.insts@[c.stk.last().inst as int].body matches Some(b) && c.stk.last().bb < b.blocks@.len()
        && b.blocks@[c.stk.last().bb as int].terminator.kind is Return)
}

/// **A step above other frames is the step alone**, but for the return to them.
pub proof fn thm_step(m: MirCrate, e: EEnv, c: Cfg, lo: Seq<EFr>, d: Option<Pl>, k: Option<nat>)
    requires c.stk.len() > 0, lo.len() > 0,
    ensures step(m, e, lift(c, lo, d, k)) == lifted(m, e, step(m, e, c), c.stk[0].inst, lo, d, k), rooted(step(m, e, c), c.stk[0].inst),
        step(m, e, c) matches St::Halt(EOut::Ret(_, _, _)) ==> c.stk.len() == 1 && at_return(m, c),
{
    hide(stmts); hide(term);
    let f = c.stk.last();
    let h = top_of(c, f, d, k);
    assert(above(lo, c.stk, d, k).last() == h);
    if f.inst < m.insts@.len() {
        if let Some(b) = m.insts@[f.inst as int].body {
            if f.bb < b.blocks@.len() {
                let q = b.blocks@[f.bb as int];
                lemma_stmts(m, e, b, c.mem, f, q.statements@, q.statements@.len(), d, k);
                if let Ok((m1, f1)) = stmts(m, e, b, c.mem, f, q.statements@, q.statements@.len()) { lemma_term(m, e, c, b, m1, f1, q.terminator.kind, lo, d, k); }
            }
        }
    }
}

// ------------------------------------------------------------------ runs

/// `n` more steps from what a step came to.
pub open spec fn go_on(m: MirCrate, e: EEnv, a: St, n: nat) -> EOut { match a { St::Go(c) => run(m, e, c, n), St::Halt(o) => o } }

proof fn lemma_runs(m: MirCrate, e: EEnv, c: Cfg, n: nat, more: nat, lo: Seq<EFr>, d: Option<Pl>, k: Option<nat>) -> (q: nat)
    requires c.stk.len() > 0, lo.len() > 0,
    ensures match run(m, e, c, n) {
        EOut::Ret(bs, m1, io) => q <= n && run(m, e, lift(c, lo, d, k), q + more) == go_on(m, e, returned(m, e, lo, c.stk[0].inst, d, k, bs, m1, io), more),
        EOut::Fuel(io) => run(m, e, lift(c, lo, d, k), n) == EOut::Fuel(io),
        o => run(m, e, lift(c, lo, d, k), n + more) == o,
    },
    decreases n,
{
    hide(step); hide(lift); hide(returned);
    assert(lift(c, lo, d, k).io == c.io) by { reveal(lift); }
    if n == 0 { 0 } else {
        thm_step(m, e, c, lo, d, k);
        match step(m, e, c) {
            St::Go(c1) => { let q = lemma_runs(m, e, c1, (n - 1) as nat, more, lo, d, k); assert(q + 1 + more - 1 == q + more); assert(n + more - 1 == n - 1 + more); q + 1 },
            St::Halt(_) => { assert((1 + more - 1) as nat == more); 1 },
        }
    }
}

/// **The run of a call above other frames.** `f` is the frame that `enter` made for the call of `insts[j]`, to return to `d` and `k`; alone, the call runs
/// `n` steps to `eff_run`'s outcome. Above `lo` it makes the same steps, and after a return `more` steps are the caller's from there on.
pub proof fn thm_nested(m: MirCrate, e: EEnv, j: nat, vs: Seq<EV>, mem: Mem, io: Io, n: nat, more: nat, lo: Seq<EFr>, d: Option<Pl>, k: Option<nat>) -> (q: nat)
    requires
        lo.len() > 0, j < m.insts@.len(), m.insts@[j as int].kind is Item || m.insts@[j as int].kind is Shim, m.insts@[j as int].body is Some,
        enter(m, e, mem, j, m.insts@[j as int].body->Some_0, vs, d, k) is Ok,
    ensures ({
        let (m1, f) = enter(m, e, mem, j, m.insts@[j as int].body->Some_0, vs, d, k)->Ok_0;
        let c = Cfg { mem: m1, stk: lo.push(f), io };
        match eff_run(m, e, j, vs, mem, io, n) {
            EOut::Ret(bs, m2, io2) => q <= n && run(m, e, c, q + more) == go_on(m, e, returned(m, e, lo, j, d, k, bs, m2, io2), more),
            EOut::Fuel(io2) => run(m, e, c, n) == EOut::Fuel(io2),
            o => run(m, e, c, n + more) == o,
        }
    }),
{
    hide(run); hide(returned);
    let b = m.insts@[j as int].body->Some_0;
    lemma_enter(m, e, mem, j, b, vs, d, k);
    let (m1, f) = enter(m, e, mem, j, b, vs, d, k)->Ok_0;
    let (_, g) = enter(m, e, mem, j, b, vs, None, None)->Ok_0;
    let c = Cfg { mem: m1, stk: seq![g], io };
    assert(above(lo, c.stk, d, k) =~= lo.push(f));
    assert(lift(c, lo, d, k) == Cfg { mem: m1, stk: lo.push(f), io });
    lemma_runs(m, e, c, n, more, lo, d, k)
}

/// Where a frame returns to is only recorded in it.
pub proof fn lemma_enter(m: MirCrate, e: EEnv, mem: Mem, j: nat, b: Body, vs: Seq<EV>, d: Option<Pl>, k: Option<nat>)
    ensures enter(m, e, mem, j, b, vs, d, k) == both(enter(m, e, mem, j, b, vs, None, None), d, k), enter(m, e, mem, j, b, vs, d, k) matches Ok((_, f)) ==> f.inst == j && f.bb == 0,
{
    hide(params); hide(param_bytes); hide(new_locals); hide(args_apart); hide(muts_ok); hide(args_cover);
}

// ------------------------------------------------------------------ functions that do not return

/// No block of `insts[j]` returns.
pub open spec fn no_return(m: MirCrate, j: nat) -> bool {
    m.insts@[j as int].body matches Some(b) ==> forall|i: int| 0 <= i < b.blocks@.len() ==> !((#[trigger] b.blocks@[i]).terminator.kind is Return)
}

proof fn lemma_no_return(m: MirCrate, e: EEnv, c: Cfg, n: nat)
    requires c.stk.len() > 0, no_return(m, c.stk[0].inst),
    ensures !(run(m, e, c, n) is Ret),
    decreases n,
{
    hide(step);
    if n > 0 {
        thm_step(m, e, c, seq![c.stk[0]], None, None);
        if let St::Go(c1) = step(m, e, c) { lemma_no_return(m, e, c1, (n - 1) as nat); }
    }
}

pub proof fn thm_no_return(m: MirCrate, e: EEnv, j: nat, vs: Seq<EV>, mem: Mem, io: Io, n: nat)
    requires no_return(m, j),
    ensures !(eff_run(m, e, j, vs, mem, io, n) is Ret),
{
    hide(run); hide(enter);
    if j < m.insts@.len() {
        if let Some(b) = m.insts@[j as int].body {
            lemma_enter(m, e, mem, j, b, vs, None, None);
            if let Ok((m1, f)) = enter(m, e, mem, j, b, vs, None, None) { lemma_no_return(m, e, Cfg { mem: m1, stk: seq![f], io }, n); }
        }
    }
}

} // verus!

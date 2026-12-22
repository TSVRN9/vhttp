//! What a step reads of its environment (`thm_blank`): the addresses it gives its new objects, and nothing else that is not the same for a whole run. So a
//! step can be looked at under one environment, `u`, that says where these objects lie and has no address (or answer) for anything after them: if it does not
//! ask for more than that, it is the same under every environment that puts them there.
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
use crate::sem_eff_sys::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use crate::sem_heap::BShape;
use vstd::prelude::*;

verus! {

/// `e` with the answers, the places and the numbers of `u`.
pub open spec fn alt(e: EEnv, u: EEnv) -> EEnv { EEnv { io: u.io, map: u.map, heap: u.heap, stack: u.stack, num: u.num, ..e } }

/// `u` puts the objects numbered below `n` where `e` does. It has no room for a later one, and no answer that the kernel may give.
/// Where it has numbers for the bytes of a pointer, they are those of `e`.
#[verifier::opaque]
pub open spec fn up(e: EEnv, u: EEnv, n: nat) -> bool {
    &&& forall|sh: Seq<BShape>, z: nat, al: nat| (#[trigger] (u.heap)(sh, z, al)) == if sh.len() < n { (e.heap)(sh, z, al) } else { Some(0nat) }
    &&& forall|sh: Seq<BShape>, z: nat, al: nat| (#[trigger] (u.stack)(sh, z, al)) == if sh.len() < n { (e.stack)(sh, z, al) } else { None }
    &&& forall|ms: Seq<(nat, nat)>, z: nat| #[trigger] (u.map)(ms, z) > u64::MAX
    &&& forall|io: Io, q: IoCall| #[trigger] (u.io)(io, q) == no_answer()
    &&& match (e.num, u.num) {
        (Some(f), Some(g)) => forall|mem: Mem, p: PV| #[trigger] g(mem, p) == f(mem, p) || g(mem, p).len() == 0,
        (None, None) => true,
        _ => false,
    }
}

/// An error with bytes delivered, which no call gives.
pub open spec fn no_answer() -> IoRet { IoRet { ret: u64::MAX, got: seq![0u8] } }

/// `a` is `c`, unless `c` asked for more.
pub open spec fn upr<T>(a: Result<T, Er>, c: Result<T, Er>) -> bool { a == c || c == Err::<T, Er>(Er::Env) }

/// Both end the process with the same call after `io`, each with its own answer.
pub open spec fn exits(e: EEnv, u: EEnv, io: Io, x: Io, y: Io) -> bool {
    exists|q: IoCall| x == io.push((q, (e.io)(io, q))) && y == io.push((q, #[trigger] (u.io)(io, q)))
}

pub open spec fn up_l(e: EEnv, u: EEnv, io: Io, a: LRes, c: LRes) -> bool {
    match (a, c) { (LRes::Exit(x), LRes::Exit(y)) => exits(e, u, io, x, y), _ => a == c || c == LRes::Err(Er::Env) }
}

pub open spec fn up_s(e: EEnv, u: EEnv, io: Io, a: St, c: St) -> bool {
    match (a, c) { (St::Halt(EOut::Exit(x)), St::Halt(EOut::Exit(y))) => exits(e, u, io, x, y), _ => a == c || (c matches St::Halt(EOut::Stop(r, _)) && r is Env) }
}

// ------------------------------------------------------------------ memory and places

proof fn lemma_get(m: MirCrate, e: EEnv, u: EEnv, mem: Mem, pl: Pl, k0: nat)
    requires up(e, u, k0),
    ensures upr(get(m, e, mem, pl), get(m, alt(e, u), mem, pl)),
{
    hide(norm); hide(gd_ok);
    reveal(up);
    if let Some((n, al)) = szal(m, pl.ty) {
        if let Ok(bs) = load(e.strict, mem, pl.p, n, al) {
            assert(bs.len() == n);
            if let Ok(x) = tnorm(m, pl.ty, bs) { if stripped(bs, x) { assert(n > 0); } }
        }
    }
}

proof fn lemma_set(m: MirCrate, e: EEnv, u: EEnv, mem: Mem, pl: Pl, bs: Seq<AB>)
    ensures set(m, e, mem, pl, bs) == set(m, alt(e, u), mem, pl, bs),
{
    hide(store); hide(gd_ok);
}

proof fn lemma_active(m: MirCrate, e: EEnv, u: EEnv, mem: Mem, pl: Pl)
    ensures pl_active(m, e, mem, pl) == pl_active(m, alt(e, u), mem, pl),
{
    hide(gd_ok);
}

proof fn lemma_proj(m: MirCrate, e: EEnv, u: EEnv, b: Body, mem: Mem, f: EFr, pl: Pl, pe: ProjectionElem, k0: nat)
    requires up(e, u, k0),
    ensures upr(proj(m, e, b, mem, f, pl, pe), proj(m, alt(e, u), b, mem, f, pl, pe)),
{
    hide(get); hide(fld_pl); hide(pl_active); hide(covers); hide(elem_pl); hide(split_ptr); hide(int_val);
    lemma_get(m, e, u, mem, pl, k0);
    lemma_active(m, e, u, mem, pl);
    if let ProjectionElem::Index(x) = pe { if let Ok(ip) = loc_pl(b, mem, f, x as nat) { lemma_get(m, e, u, mem, ip, k0); } }
}

proof fn lemma_projs(m: MirCrate, e: EEnv, u: EEnv, b: Body, mem: Mem, f: EFr, base: Pl, ps: Seq<ProjectionElem>, n: nat, k0: nat)
    requires up(e, u, k0),
    ensures upr(projs(m, e, b, mem, f, base, ps, n), projs(m, alt(e, u), b, mem, f, base, ps, n)),
    decreases n,
{
    hide(proj); hide(gd_ok);
    if 0 < n <= ps.len() {
        lemma_projs(m, e, u, b, mem, f, base, ps, (n - 1) as nat, k0);
        if let Ok(pl) = projs(m, e, b, mem, f, base, ps, (n - 1) as nat) { lemma_proj(m, e, u, b, mem, f, pl, ps[n - 1], k0); }
    }
}

proof fn lemma_place(m: MirCrate, e: EEnv, u: EEnv, b: Body, mem: Mem, f: EFr, p: Place, k0: nat)
    requires up(e, u, k0),
    ensures upr(place(m, e, b, mem, f, p), place(m, alt(e, u), b, mem, f, p)),
{
    hide(projs);
    if let Ok(base) = loc_pl(b, mem, f, p.local as nat) { lemma_projs(m, e, u, b, mem, f, base, p.projection@, p.projection@.len(), k0); }
}

// ------------------------------------------------------------------ operands and rvalues

/// The dump's memory is the same: a global's address does not depend on `strict`.
proof fn lemma_abytes(m: MirCrate, e: EEnv, u: EEnv, a: Allocation)
    ensures alloc_bytes(m, e, a) == alloc_bytes(m, alt(e, u), a),
{
    assert forall|i: nat| #[trigger] abyte(m, e, a, i) == abyte(m, alt(e, u), a, i) by { assert forall|id: AllocId| #[trigger] alloc_pv(m, e, id) == alloc_pv(m, alt(e, u), id) by {}; }
    assert(alloc_ok(m, e, a) == alloc_ok(m, alt(e, u), a)) by {
        if alloc_ok(m, e, a) { assert forall|i: nat| i < a.bytes@.len() implies (#[trigger] abyte(m, alt(e, u), a, i)) is Some by { assert(abyte(m, e, a, i) is Some); } }
        if alloc_ok(m, alt(e, u), a) { assert forall|i: nat| i < a.bytes@.len() implies (#[trigger] abyte(m, e, a, i)) is Some by { assert(abyte(m, alt(e, u), a, i) is Some); } }
    }
    if let (Ok(x), Ok(y)) = (alloc_bytes(m, e, a), alloc_bytes(m, alt(e, u), a)) { assert(x =~= y); }
}

proof fn lemma_oper(m: MirCrate, e: EEnv, u: EEnv, b: Body, mem: Mem, f: EFr, x: Operand, k0: nat)
    requires up(e, u, k0),
    ensures upr(oper(m, e, b, mem, f, x), oper(m, alt(e, u), b, mem, f, x)),
{
    hide(place); hide(get); hide(norm); hide(alloc_bytes); hide(bool_ty);
    match x {
        Operand::Copy(p) | Operand::Move(p) => { lemma_place(m, e, u, b, mem, f, p, k0); if let Ok(pl) = place(m, e, b, mem, f, p) { lemma_get(m, e, u, mem, pl, k0); } },
        Operand::Constant(c) => { if let ConstantKind::Allocated(a) = c.const_.kind { lemma_abytes(m, e, u, a); } },
        _ => {},
    }
}

proof fn lemma_opers(m: MirCrate, e: EEnv, u: EEnv, b: Body, mem: Mem, f: EFr, xs: Seq<Operand>, n: nat, k0: nat)
    requires up(e, u, k0),
    ensures upr(opers(m, e, b, mem, f, xs, n), opers(m, alt(e, u), b, mem, f, xs, n)),
    decreases n,
{
    hide(oper);
    if 0 < n <= xs.len() { lemma_opers(m, e, u, b, mem, f, xs, (n - 1) as nat, k0); lemma_oper(m, e, u, b, mem, f, xs[n - 1], k0); }
}

proof fn lemma_rref(m: MirCrate, e: EEnv, u: EEnv, mem: Mem, pl: Pl, shared: bool, dt: Ty)
    ensures rref(m, e, mem, pl, shared, dt) == rref(m, alt(e, u), mem, pl, shared, dt),
{
    hide(gd_ok); hide(load); hide(dsz);
}

proof fn lemma_rdiscr(m: MirCrate, e: EEnv, u: EEnv, mem: Mem, pl: Pl, dt: Ty)
    ensures rdiscr(m, e, mem, pl, dt) == rdiscr(m, alt(e, u), mem, pl, dt),
{
    hide(pl_active);
    lemma_active(m, e, u, mem, pl);
}

proof fn lemma_rcast(m: MirCrate, e: EEnv, u: EEnv, ck: CastKind, x: EV, to: Ty)
    ensures rcast(m, e, ck, x, to) == rcast(m, alt(e, u), ck, x, to),
{
    hide(norm); hide(vtable_for);
    assert forall|p: Ty, q: Ty| #[trigger] unsize_meta(m, e, p, q) == unsize_meta(m, alt(e, u), p, q) by {}
}

proof fn lemma_rval_bin(m: MirCrate, e: EEnv, u: EEnv, b: Body, mem: Mem, f: EFr, op: BinOp, x: Operand, y: Operand, dt: Ty, k0: nat)
    requires up(e, u, k0),
    ensures upr(rval(m, e, b, mem, f, Rvalue::BinaryOp(op, x, y), dt), rval(m, alt(e, u), b, mem, f, Rvalue::BinaryOp(op, x, y), dt)),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr); hide(build_arr); hide(get); hide(gd_ok);
    hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    lemma_oper(m, e, u, b, mem, f, x, k0);
    lemma_oper(m, e, u, b, mem, f, y, k0);
}

proof fn lemma_rval_chk(m: MirCrate, e: EEnv, u: EEnv, b: Body, mem: Mem, f: EFr, op: BinOp, x: Operand, y: Operand, dt: Ty, k0: nat)
    requires up(e, u, k0),
    ensures upr(rval(m, e, b, mem, f, Rvalue::CheckedBinaryOp(op, x, y), dt), rval(m, alt(e, u), b, mem, f, Rvalue::CheckedBinaryOp(op, x, y), dt)),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr); hide(build_arr); hide(get); hide(gd_ok);
    hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    lemma_oper(m, e, u, b, mem, f, x, k0);
    lemma_oper(m, e, u, b, mem, f, y, k0);
}

/// The other rvalues that read operands.
proof fn lemma_rval_op(m: MirCrate, e: EEnv, u: EEnv, b: Body, mem: Mem, f: EFr, rv: Rvalue, dt: Ty, k0: nat)
    requires up(e, u, k0), rv is Use || rv is UnaryOp || rv is Repeat || rv is Cast || rv is Aggregate,
    ensures upr(rval(m, e, b, mem, f, rv, dt), rval(m, alt(e, u), b, mem, f, rv, dt)),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr); hide(build_arr); hide(get); hide(gd_ok);
    hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    match rv {
        Rvalue::Use(x, _) | Rvalue::UnaryOp(_, x) | Rvalue::Repeat(x, _) => lemma_oper(m, e, u, b, mem, f, x, k0),
        Rvalue::Cast(ck, x, to) => { lemma_oper(m, e, u, b, mem, f, x, k0); if let Ok(v) = oper(m, e, b, mem, f, x) { lemma_rcast(m, e, u, ck, v, to); } },
        Rvalue::Aggregate(_, ops) => lemma_opers(m, e, u, b, mem, f, ops@, ops@.len(), k0),
        _ => {},
    }
}

/// The rvalues of a place.
proof fn lemma_rval_pl(m: MirCrate, e: EEnv, u: EEnv, b: Body, mem: Mem, f: EFr, rv: Rvalue, dt: Ty, k0: nat)
    requires up(e, u, k0), !(rv is Use || rv is UnaryOp || rv is Repeat || rv is BinaryOp || rv is CheckedBinaryOp || rv is Cast || rv is Aggregate),
    ensures upr(rval(m, e, b, mem, f, rv, dt), rval(m, alt(e, u), b, mem, f, rv, dt)),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr); hide(build_arr); hide(get); hide(gd_ok);
    hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    match rv {
        Rvalue::Ref(_, _, p) | Rvalue::Reborrow(_, _, p) => {
            lemma_place(m, e, u, b, mem, f, p, k0);
            if let Ok(pl) = place(m, e, b, mem, f, p) { lemma_rref(m, e, u, mem, pl, true, dt); lemma_rref(m, e, u, mem, pl, false, dt); }
        },
        Rvalue::Discriminant(p) => { lemma_place(m, e, u, b, mem, f, p, k0); if let Ok(pl) = place(m, e, b, mem, f, p) { lemma_rdiscr(m, e, u, mem, pl, dt); } },
        Rvalue::AddressOf(_, p) | Rvalue::Len(p) | Rvalue::CopyForDeref(p) => { lemma_place(m, e, u, b, mem, f, p, k0); if let Ok(pl) = place(m, e, b, mem, f, p) { lemma_get(m, e, u, mem, pl, k0); } },
        _ => {},
    }
}

proof fn lemma_rval(m: MirCrate, e: EEnv, u: EEnv, b: Body, mem: Mem, f: EFr, rv: Rvalue, dt: Ty, k0: nat)
    requires up(e, u, k0),
    ensures upr(rval(m, e, b, mem, f, rv, dt), rval(m, alt(e, u), b, mem, f, rv, dt)),
{
    hide(rval);
    if rv is Use || rv is UnaryOp || rv is Repeat || rv is BinaryOp || rv is CheckedBinaryOp || rv is Cast || rv is Aggregate {
        match rv {
            Rvalue::BinaryOp(op, x, y) => lemma_rval_bin(m, e, u, b, mem, f, op, x, y, dt, k0),
            Rvalue::CheckedBinaryOp(op, x, y) => lemma_rval_chk(m, e, u, b, mem, f, op, x, y, dt, k0),
            _ => lemma_rval_op(m, e, u, b, mem, f, rv, dt, k0),
        }
    } else { lemma_rval_pl(m, e, u, b, mem, f, rv, dt, k0); }
}

// ------------------------------------------------------------------ statements

proof fn lemma_copy_mem(m: MirCrate, e: EEnv, u: EEnv, mem: Mem, t: Ty, p: PV, q: PV, n: nat, a: bool)
    ensures copy_mem(m, e, mem, t, p, q, n, a) == copy_mem(m, alt(e, u), mem, t, p, q, n, a),
{
    hide(load); hide(store);
    if let Some((z, al)) = szal(m, t) {
                if let Ok(bs) = load(e.strict, mem, p, n * z, al) {}
    }
}

proof fn lemma_set_discr(m: MirCrate, e: EEnv, u: EEnv, b: Body, mem: Mem, f: EFr, p: Place, k: nat, k0: nat)
    requires up(e, u, k0),
    ensures upr(set_discr(m, e, b, mem, f, p, k), set_discr(m, alt(e, u), b, mem, f, p, k)),
{
    hide(place); hide(load); hide(set); hide(set_tag);
    lemma_place(m, e, u, b, mem, f, p, k0);
    if let Ok(pl) = place(m, e, b, mem, f, p) {
        if let Some((n, al)) = szal(m, pl.ty) {
                        if let Ok(bs) = load(e.strict, mem, pl.p, n, al) { if let Ok(x) = set_tag(m, pl.ty, k, bs) { lemma_set(m, e, u, mem, pl, x); } }
        }
    }
}

proof fn lemma_copy_no(m: MirCrate, e: EEnv, u: EEnv, b: Body, mem: Mem, f: EFr, c: CopyNonOverlapping, k0: nat)
    requires up(e, u, k0),
    ensures upr(copy_no(m, e, b, mem, f, c), copy_no(m, alt(e, u), b, mem, f, c)),
{
    hide(oper); hide(copy_mem); hide(ptr_arg); hide(num_arg);
    lemma_oper(m, e, u, b, mem, f, c.src, k0);
    lemma_oper(m, e, u, b, mem, f, c.dst, k0);
    lemma_oper(m, e, u, b, mem, f, c.count, k0);
    assert forall|t: Ty, p: PV, q: PV, n: nat| #[trigger] copy_mem(m, e, mem, t, p, q, n, true) == copy_mem(m, alt(e, u), mem, t, p, q, n, true) by { lemma_copy_mem(m, e, u, mem, t, p, q, n, true); }
}

proof fn lemma_stmt(m: MirCrate, e: EEnv, u: EEnv, b: Body, mem: Mem, f: EFr, s: StatementKind, k0: nat)
    requires up(e, u, k0),
    ensures upr(stmt(m, e, b, mem, f, s), stmt(m, alt(e, u), b, mem, f, s)),
{
    hide(place); hide(rval); hide(set); hide(oper); hide(copy_no); hide(set_discr); hide(int_val); hide(room);
    match s {
        StatementKind::StorageLive(_) => { reveal(up); },
        StatementKind::Assign(p, rv) => {
            lemma_place(m, e, u, b, mem, f, p, k0);
            if let Ok(pl) = place(m, e, b, mem, f, p) {
                lemma_rval(m, e, u, b, mem, f, rv, pl.ty, k0);
                if let Ok(bs) = rval(m, e, b, mem, f, rv, pl.ty) { lemma_set(m, e, u, mem, pl, bs); }
            }
        },
        StatementKind::SetDiscriminant { place, variant_index } => lemma_set_discr(m, e, u, b, mem, f, place, variant_index as nat, k0),
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(x)) => lemma_oper(m, e, u, b, mem, f, x, k0),
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) => lemma_copy_no(m, e, u, b, mem, f, c, k0),
        _ => {},
    }
}

proof fn lemma_stmts(m: MirCrate, e: EEnv, u: EEnv, b: Body, mem: Mem, f: EFr, ss: Seq<Statement>, n: nat, k0: nat)
    requires up(e, u, k0),
    ensures upr(stmts(m, e, b, mem, f, ss, n), stmts(m, alt(e, u), b, mem, f, ss, n)),
    decreases n,
{
    hide(stmt);
    if 0 < n <= ss.len() {
        lemma_stmts(m, e, u, b, mem, f, ss, (n - 1) as nat, k0);
        if let Ok((m1, f1)) = stmts(m, e, b, mem, f, ss, (n - 1) as nat) { lemma_stmt(m, e, u, b, m1, f1, ss[n - 1].kind, k0); }
    }
}

// ------------------------------------------------------------------ leaves

proof fn lemma_swap(m: MirCrate, e: EEnv, u: EEnv, mem: Mem, t: Ty, p: PV, q: PV, k0: nat)
    requires up(e, u, k0),
    ensures upr(swap(m, e, mem, t, p, q), swap(m, alt(e, u), mem, t, p, q)),
{
    hide(get); hide(set);
    lemma_get(m, e, u, mem, at_ty(p, t), k0);
    lemma_get(m, e, u, mem, at_ty(q, t), k0);
    if let (Ok(x), Ok(y)) = (get(m, e, mem, at_ty(p, t)), get(m, e, mem, at_ty(q, t))) {
        lemma_set(m, e, u, mem, at_ty(p, t), y.bs);
        if let Ok(m1) = set(m, e, mem, at_ty(p, t), y.bs) { lemma_set(m, e, u, m1, at_ty(q, t), x.bs); }
    }
}

proof fn lemma_cxchg(m: MirCrate, e: EEnv, u: EEnv, mem: Mem, t: Ty, p: PV, old: EV, new: EV, rt: Ty, k0: nat)
    requires up(e, u, k0),
    ensures upr(cxchg(m, e, mem, t, p, old, new, rt), cxchg(m, alt(e, u), mem, t, p, old, new, rt)),
{
    hide(get); hide(set); hide(build); hide(dec);
    lemma_get(m, e, u, mem, at_ty(p, t), k0);
    lemma_set(m, e, u, mem, at_ty(p, t), new.bs);
}

proof fn lemma_cmp(m: MirCrate, e: EEnv, u: EEnv, mem: Mem, p: EV, q: EV, n: EV)
    ensures cmp_mem(e, mem, p, q, n) == cmp_mem(alt(e, u), mem, p, q, n),
{
    hide(load); hide(ptr_arg); hide(num_arg); hide(cmp_bs);
    if let (Ok(p), Ok(q), Ok(n)) = (ptr_arg(p), ptr_arg(q), num_arg(n)) {
                    }
}

proof fn lemma_heap(e: EEnv, u: EEnv, mem: Mem, io: Io, l: Leaf, vs: Seq<EV>, k0: nat)
    requires up(e, u, k0),
    ensures up_l(e, u, io, heap_leaf(e, mem, io, l, vs), heap_leaf(alt(e, u), mem, io, l, vs)),
{
    hide(ptr_arg); hide(num_arg); hide(new_obj); hide(block_of); hide(kill); hide(heap_alloc);
    assert forall|p: PV, n: nat, al: nat| upr(#[trigger] block_of(e, mem, p, n, al), block_of(alt(e, u), mem, p, n, al)) by { reveal(block_of); }
    assert forall|m0: Mem, n: nat, al: nat, fill: Seq<AB>| upr(#[trigger] heap_alloc(e, m0, n, al, fill), heap_alloc(alt(e, u), m0, n, al, fill)) by { reveal(heap_alloc); reveal(up); reveal(new_obj); }
}

proof fn lemma_ptr_leaf(m: MirCrate, e: EEnv, u: EEnv, mem: Mem, io: Io, l: Leaf, t: Ty, p: PV, vs: Seq<EV>, rt: Ty, k0: nat)
    requires up(e, u, k0),
    ensures up_l(e, u, io, ptr_leaf(m, e, mem, io, l, t, p, vs, rt), ptr_leaf(m, alt(e, u), mem, io, l, t, p, vs, rt)),
{
    hide(get); hide(set); hide(load); hide(store); hide(swap); hide(copy_mem); hide(cxchg); hide(ptr_arg); hide(num_arg); hide(int_val); hide(raw_eq); hide(ptr_dist); hide(arith_offset);
    lemma_get(m, e, u, mem, at_ty(p, t), k0);
    assert forall|bs: Seq<AB>| #[trigger] set(m, e, mem, at_ty(p, t), bs) == set(m, alt(e, u), mem, at_ty(p, t), bs) by { lemma_set(m, e, u, mem, at_ty(p, t), bs); }
    assert forall|q: PV| upr(#[trigger] swap(m, e, mem, t, p, q), swap(m, alt(e, u), mem, t, p, q)) by { lemma_swap(m, e, u, mem, t, p, q, k0); }
    assert forall|q: PV, n: nat| #[trigger] copy_mem(m, e, mem, t, p, q, n, false) == copy_mem(m, alt(e, u), mem, t, p, q, n, false) by { lemma_copy_mem(m, e, u, mem, t, p, q, n, false); }
    if l is Cxchg { lemma_cxchg(m, e, u, mem, t, p, vs[1], vs[2], rt, k0); }
}

proof fn lemma_total0(ns: Seq<nat>, z: nat)
    requires forall|i: int| 0 <= i < ns.len() ==> ns[i] == 0,
    ensures total(ns, z) == 0,
    decreases z,
{
    if 0 < z <= ns.len() { lemma_total0(ns, (z - 1) as nat); }
}

proof fn lemma_sys(e: EEnv, u: EEnv, mem: Mem, io: Io, vs: Seq<EV>, k0: nat)
    requires up(e, u, k0),
    ensures up_l(e, u, io, sys_leaf(e, mem, io, vs), sys_leaf(alt(e, u), mem, io, vs)),
{
    hide(scall); hide(named); hide(write_outs); hide(num_arg); hide(is_err);
    reveal(up);
    assert(is_err(u64::MAX as nat)) by { reveal(is_err); }
    assert forall|ns: Seq<nat>, z: nat| (forall|i: int| 0 <= i < ns.len() ==> ns[i] == 0) implies #[trigger] total(ns, z) == 0 by { lemma_total0(ns, z); }
}

proof fn lemma_leaf(m: MirCrate, e: EEnv, u: EEnv, mem: Mem, io: Io, l: Leaf, g: Option<GenericArgs>, vs: Seq<EV>, rt: Ty, k0: nat)
    requires up(e, u, k0),
    ensures up_l(e, u, io, leaf(m, e, mem, io, l, g, vs, rt), leaf(m, alt(e, u), mem, io, l, g, vs, rt)),
{
    hide(ptr_leaf); hide(heap_leaf); hide(sys_leaf); hide(cmp_mem); hide(int_leaf); hide(dsz); hide(inhabited); hide(norm); hide(ty_arg_in); hide(split_ptr); hide(num_arg); hide(int_val);
    if l is Syscall { lemma_sys(e, u, mem, io, vs, k0); }
    lemma_heap(e, u, mem, io, l, vs, k0);
    if l is Cmp { lemma_cmp(m, e, u, mem, vs[0], vs[1], vs[2]); }
    if let (Some(t), Ok(p)) = (ty_arg(g), ptr_arg(vs[0])) { lemma_ptr_leaf(m, e, u, mem, io, l, t, p, vs, rt, k0); }
}

// ------------------------------------------------------------------ calls, steps, runs

proof fn lemma_locals(m: MirCrate, e: EEnv, u: EEnv, mem: Mem, b: Body, args: Seq<Seq<AB>>, n: nat, k0: nat)
    requires up(e, u, k0),
    ensures upr(new_locals(m, e, mem, b, args, n), new_locals(m, alt(e, u), mem, b, args, n)),
    decreases n,
{
    reveal(up);
    if n > 0 { lemma_locals(m, e, u, mem, b, args, (n - 1) as nat, k0); }
}

proof fn lemma_enter(m: MirCrate, e: EEnv, u: EEnv, mem: Mem, j: nat, b: Body, vs: Seq<EV>, dest: Option<Pl>, next: Option<nat>, k0: nat)
    requires up(e, u, k0),
    ensures upr(enter(m, e, mem, j, b, vs, dest, next), enter(m, alt(e, u), mem, j, b, vs, dest, next)),
{
    hide(params); hide(param_bytes); hide(new_locals); hide(args_apart); hide(muts_ok); hide(args_cover);
    assert forall|a: Seq<Seq<AB>>, n: nat| upr(#[trigger] new_locals(m, e, mem, b, a, n), new_locals(m, alt(e, u), mem, b, a, n)) by { lemma_locals(m, e, u, mem, b, a, n, k0); }
}

proof fn lemma_call(m: MirCrate, e: EEnv, u: EEnv, c: Cfg, mem: Mem, f: EFr, t: Tgt, dest: Option<Pl>, next: Option<nat>, k0: nat)
    requires up(e, u, k0),
    ensures up_s(e, u, c.io, call(m, e, c, mem, f, t, dest, next), call(m, alt(e, u), c, mem, f, t, dest, next)),
{
    hide(leaf); hide(leaf_of); hide(panics); hide(enter); hide(set);
    if t.j < m.insts@.len() {
        let x = m.insts@[t.j as int];
        if let Some(l) = leaf_of(x) { lemma_leaf(m, e, u, mem, c.io, l, t.g, t.vs, match dest { Some(d) => d.ty, None => 0 }, k0); }
        if let Some(b) = x.body { lemma_enter(m, e, u, mem, t.j, b, t.vs, dest, next, k0); }
        if let Some(x) = dest { assert forall|m1: Mem, bs: Seq<AB>| upr(#[trigger] set(m, e, m1, x, bs), set(m, alt(e, u), m1, x, bs)) by { lemma_set(m, e, u, m1, x, bs); } }
    }
}

proof fn lemma_ret(m: MirCrate, e: EEnv, u: EEnv, c: Cfg, b: Body, mem: Mem, f: EFr, k0: nat)
    requires up(e, u, k0),
    ensures up_s(e, u, c.io, ret(m, e, c, b, mem, f), ret(m, alt(e, u), c, b, mem, f)),
{
    hide(get); hide(set); hide(muts_ok); hide(kill_all);
    if let Ok(p0) = loc_pl(b, mem, f, 0) {
        lemma_get(m, e, u, mem, p0, k0);
        if let Some(x) = f.dest { assert forall|m1: Mem, bs: Seq<AB>| #[trigger] set(m, e, m1, x, bs) == set(m, alt(e, u), m1, x, bs) by { lemma_set(m, e, u, m1, x, bs); } }
    }
}

proof fn lemma_target(m: MirCrate, e: EEnv, u: EEnv, mem: Mem, func: EV, vs: Seq<EV>)
    ensures target_of(m, e, mem, func, vs) == target_of(m, alt(e, u), mem, func, vs),
{
    hide(crate::sem::find); hide(untuple); hide(vt_word); hide(split_ptr); hide(rust_call); hide(crate::sem::inst_idx); hide(dec_pv); hide(fun_at); hide(devirt);
    assert forall|p: PV| #[trigger] fun_at(m, e, p) == fun_at(m, alt(e, u), p) by { reveal(fun_at); }
    assert forall|k: nat, us: Seq<EV>| #[trigger] devirt(m, e, mem, k, us) == devirt(m, alt(e, u), mem, k, us) by { reveal(devirt); }
}

proof fn lemma_drop(m: MirCrate, e: EEnv, u: EEnv, c: Cfg, mem: Mem, f: EFr, pl: Pl, k: nat, k0: nat)
    requires up(e, u, k0),
    ensures up_s(e, u, c.io, drop(m, e, c, mem, f, pl, k), drop(m, alt(e, u), c, mem, f, pl, k)),
{
    hide(call); hide(vt_word); hide(crate::sem::drop_row); hide(crate::sem::inst_idx); hide(enc_pv);
    assert forall|t: Tgt| up_s(e, u, c.io, #[trigger] call(m, e, c, mem, f, t, None, Some(k)), call(m, alt(e, u), c, mem, f, t, None, Some(k))) by { lemma_call(m, e, u, c, mem, f, t, None, Some(k), k0); }
}

proof fn lemma_term(m: MirCrate, e: EEnv, u: EEnv, c: Cfg, b: Body, mem: Mem, f: EFr, t: TerminatorKind, k0: nat)
    requires up(e, u, k0),
    ensures up_s(e, u, c.io, term(m, e, c, b, mem, f, t), term(m, alt(e, u), c, b, mem, f, t)),
{
    hide(oper); hide(opers); hide(place); hide(ret); hide(drop); hide(call); hide(target_of); hide(int_val); hide(pick);
    match t {
        TerminatorKind::SwitchInt { discr, .. } => lemma_oper(m, e, u, b, mem, f, discr, k0),
        TerminatorKind::Return => lemma_ret(m, e, u, c, b, mem, f, k0),
        TerminatorKind::Drop { place: p, target, .. } => { lemma_place(m, e, u, b, mem, f, p, k0); if let Ok(pl) = place(m, e, b, mem, f, p) { lemma_drop(m, e, u, c, mem, f, pl, target as nat, k0); } },
        TerminatorKind::Call { func, args, destination, target, .. } => {
            lemma_oper(m, e, u, b, mem, f, func, k0);
            lemma_opers(m, e, u, b, mem, f, args@, args@.len(), k0);
            lemma_place(m, e, u, b, mem, f, destination, k0);
            if let (Ok(g), Ok(vs), Ok(to)) = (oper(m, e, b, mem, f, func), opers(m, e, b, mem, f, args@, args@.len()), place(m, e, b, mem, f, destination)) {
                lemma_target(m, e, u, mem, g, vs);
                if let Ok(j) = target_of(m, e, mem, g, vs) { lemma_call(m, e, u, c, mem, f, j, Some(to), match target { Some(k) => Some(k as nat), None => None }, k0); }
            }
        },
        TerminatorKind::Assert { cond, .. } => lemma_oper(m, e, u, b, mem, f, cond, k0),
        _ => {},
    }
}

proof fn lemma_step(m: MirCrate, e: EEnv, u: EEnv, c: Cfg, k0: nat)
    requires up(e, u, k0),
    ensures up_s(e, u, c.io, step(m, e, c), step(m, alt(e, u), c)),
{
    hide(stmts); hide(term);
    if c.stk.len() > 0 && c.stk.last().inst < m.insts@.len() {
        let f = c.stk.last();
        if let Some(b) = m.insts@[f.inst as int].body {
            if f.bb < b.blocks@.len() {
                let k = b.blocks@[f.bb as int];
                lemma_stmts(m, e, u, b, c.mem, f, k.statements@, k.statements@.len(), k0);
                if let Ok((m1, f1)) = stmts(m, e, b, c.mem, f, k.statements@, k.statements@.len()) { lemma_term(m, e, u, c, b, m1, f1, k.terminator.kind, k0); }
            }
        }
    }
}

/// **A step under `e` is the step under `u`**, if that finds an address for every object it makes and makes no system call that returns.
pub proof fn thm_blank(m: MirCrate, e: EEnv, u: EEnv, n: nat, c: Cfg)
    requires up(e, u, n), u.strict == e.strict, u.glob == e.glob, u.func == e.func, u.cmp == e.cmp,
    ensures up_s(e, u, c.io, step(m, e, c), step(m, u, c)),
{
    assert(alt(e, u) == u);
    lemma_step(m, e, u, c, n);
}

} // verus!

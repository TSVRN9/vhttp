//! `EEnv::strict` only stops runs: a strict run is the plain one, or ends as undefined or without a meaning
//! (`thm_strict`). So where a strict run completes, `sem_eff_agree`'s agreement holds of the plain run (`thm_agrees_plain`),
//! which is the one `x86::eff` makes claims about.
#[allow(unused_imports)]
use crate::mir::*;
#[allow(unused_imports)]
use crate::sem::{CallPolicy, Out};
#[cfg(verus_keep_ghost)]
use crate::sem::{inst_body, mir_entry, mir_run};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[allow(unused_imports)]
use crate::sem_eff_agree::*;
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
#[allow(unused_imports)]
use ctcore::sem::Val;
use vstd::prelude::*;

verus! {

/// `e` without the strict checks.
pub open spec fn lax(e: EEnv) -> EEnv { EEnv { strict: false, ..e } }

/// Undefined, or without a meaning.
pub open spec fn out(r: Er) -> bool { r is Ub || r is Unsup }

/// `a` is `c`, or stopped.
pub open spec fn le<T>(a: Result<T, Er>, c: Result<T, Er>) -> bool { a == c || (a matches Err(r) && out(r)) }

pub open spec fn le_l(a: LRes, c: LRes) -> bool { a == c || (a matches LRes::Err(r) && out(r)) }

pub open spec fn le_o(a: EOut, c: EOut) -> bool { a == c || (a matches EOut::Stop(r, _) && out(r)) }

pub open spec fn le_s(a: St, c: St) -> bool { a == c || (a matches St::Halt(o) && le_o(o, o) && (o matches EOut::Stop(r, _) && out(r))) }

// ------------------------------------------------------------------ memory and places

proof fn lemma_load(e: EEnv, mem: Mem, p: PV, n: nat, al: nat)
    ensures le(load(e.strict, mem, p, n, al), load(false, mem, p, n, al)),
{
}

proof fn lemma_store(e: EEnv, mem: Mem, p: PV, bs: Seq<AB>, al: nat)
    ensures le(store(e.strict, mem, p, bs, al), store(false, mem, p, bs, al)),
{
}

proof fn lemma_get(m: MirCrate, e: EEnv, mem: Mem, pl: Pl)
    ensures le(get(m, e, mem, pl), get(m, lax(e), mem, pl)),
{
    hide(load); hide(norm); hide(gd_ok);
    if let Some((n, al)) = szal(m, pl.ty) { lemma_load(e, mem, pl.p, n, al); }
}

proof fn lemma_set(m: MirCrate, e: EEnv, mem: Mem, pl: Pl, bs: Seq<AB>)
    ensures le(set(m, e, mem, pl, bs), set(m, lax(e), mem, pl, bs)),
{
    hide(store); hide(gd_ok);
    if let Some((n, al)) = szal(m, pl.ty) { lemma_store(e, mem, pl.p, bs, al); }
}

proof fn lemma_active(m: MirCrate, e: EEnv, mem: Mem, pl: Pl)
    ensures le(pl_active(m, e, mem, pl), pl_active(m, lax(e), mem, pl)), pl_active(m, e, mem, pl) matches Err(r) ==> out(r),
{
    hide(gd_ok);
    if let Some((n, al)) = szal(m, pl.ty) { lemma_load(e, mem, pl.p, n, al); }
}

proof fn lemma_proj(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, pl: Pl, pe: ProjectionElem)
    ensures le(proj(m, e, b, mem, f, pl, pe), proj(m, lax(e), b, mem, f, pl, pe)),
{
    hide(get); hide(fld_pl); hide(pl_active); hide(covers); hide(elem_pl); hide(split_ptr); hide(int_val);
    lemma_get(m, e, mem, pl);
    lemma_active(m, e, mem, pl);
    if let ProjectionElem::Index(x) = pe { if let Ok(ip) = loc_pl(b, mem, f, x as nat) { lemma_get(m, e, mem, ip); } }
}

proof fn lemma_projs(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, base: Pl, ps: Seq<ProjectionElem>, n: nat)
    ensures le(projs(m, e, b, mem, f, base, ps, n), projs(m, lax(e), b, mem, f, base, ps, n)),
    decreases n,
{
    hide(proj); hide(gd_ok);
    if 0 < n <= ps.len() {
        lemma_projs(m, e, b, mem, f, base, ps, (n - 1) as nat);
        if let Ok(pl) = projs(m, e, b, mem, f, base, ps, (n - 1) as nat) { lemma_proj(m, e, b, mem, f, pl, ps[n - 1]); }
    }
}

proof fn lemma_place(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, p: Place)
    ensures le(place(m, e, b, mem, f, p), place(m, lax(e), b, mem, f, p)),
{
    hide(projs);
    if let Ok(base) = loc_pl(b, mem, f, p.local as nat) { lemma_projs(m, e, b, mem, f, base, p.projection@, p.projection@.len()); }
}

// ------------------------------------------------------------------ operands and rvalues

/// The dump's memory is the same: a global's address does not depend on `strict`.
proof fn lemma_abytes(m: MirCrate, e: EEnv, a: Allocation)
    ensures alloc_bytes(m, e, a) == alloc_bytes(m, lax(e), a),
{
    assert forall|i: nat| #[trigger] abyte(m, e, a, i) == abyte(m, lax(e), a, i) by { assert forall|id: AllocId| #[trigger] alloc_pv(m, e, id) == alloc_pv(m, lax(e), id) by {}; }
    assert(alloc_ok(m, e, a) == alloc_ok(m, lax(e), a)) by {
        if alloc_ok(m, e, a) { assert forall|i: nat| i < a.bytes@.len() implies (#[trigger] abyte(m, lax(e), a, i)) is Some by { assert(abyte(m, e, a, i) is Some); } }
        if alloc_ok(m, lax(e), a) { assert forall|i: nat| i < a.bytes@.len() implies (#[trigger] abyte(m, e, a, i)) is Some by { assert(abyte(m, lax(e), a, i) is Some); } }
    }
    if let (Ok(x), Ok(y)) = (alloc_bytes(m, e, a), alloc_bytes(m, lax(e), a)) { assert(x =~= y); }
}

proof fn lemma_oper(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, x: Operand)
    ensures le(oper(m, e, b, mem, f, x), oper(m, lax(e), b, mem, f, x)),
{
    hide(place); hide(get); hide(norm); hide(alloc_bytes); hide(bool_ty);
    match x {
        Operand::Copy(p) | Operand::Move(p) => { lemma_place(m, e, b, mem, f, p); if let Ok(pl) = place(m, e, b, mem, f, p) { lemma_get(m, e, mem, pl); } },
        Operand::Constant(c) => { if let ConstantKind::Allocated(a) = c.const_.kind { lemma_abytes(m, e, a); } },
        _ => {},
    }
}

proof fn lemma_opers(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, xs: Seq<Operand>, n: nat)
    ensures le(opers(m, e, b, mem, f, xs, n), opers(m, lax(e), b, mem, f, xs, n)),
    decreases n,
{
    hide(oper);
    if 0 < n <= xs.len() { lemma_opers(m, e, b, mem, f, xs, (n - 1) as nat); lemma_oper(m, e, b, mem, f, xs[n - 1]); }
}

proof fn lemma_rref(m: MirCrate, e: EEnv, mem: Mem, pl: Pl, shared: bool, dt: Ty)
    ensures le(rref(m, e, mem, pl, shared, dt), rref(m, lax(e), mem, pl, shared, dt)),
{
    hide(gd_ok); hide(load); hide(dsz);
    assert forall|n: nat, al: nat| le(#[trigger] load(e.strict, mem, pl.p, n, al), load(false, mem, pl.p, n, al)) by { lemma_load(e, mem, pl.p, n, al); }
}

proof fn lemma_rdiscr(m: MirCrate, e: EEnv, mem: Mem, pl: Pl, dt: Ty)
    ensures le(rdiscr(m, e, mem, pl, dt), rdiscr(m, lax(e), mem, pl, dt)),
{
    hide(pl_active);
    lemma_active(m, e, mem, pl);
}

proof fn lemma_rcast(m: MirCrate, e: EEnv, ck: CastKind, x: EV, to: Ty)
    ensures rcast(m, e, ck, x, to) == rcast(m, lax(e), ck, x, to),
{
    hide(norm); hide(vtable_for);
    assert forall|p: Ty, q: Ty| #[trigger] unsize_meta(m, e, p, q) == unsize_meta(m, lax(e), p, q) by {}
}

proof fn lemma_rval_bin(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, op: BinOp, x: Operand, y: Operand, dt: Ty)
    ensures le(rval(m, e, b, mem, f, Rvalue::BinaryOp(op, x, y), dt), rval(m, lax(e), b, mem, f, Rvalue::BinaryOp(op, x, y), dt)),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr); hide(build_arr); hide(get); hide(gd_ok);
    hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    lemma_oper(m, e, b, mem, f, x);
    lemma_oper(m, e, b, mem, f, y);
}

proof fn lemma_rval_chk(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, op: BinOp, x: Operand, y: Operand, dt: Ty)
    ensures le(rval(m, e, b, mem, f, Rvalue::CheckedBinaryOp(op, x, y), dt), rval(m, lax(e), b, mem, f, Rvalue::CheckedBinaryOp(op, x, y), dt)),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr); hide(build_arr); hide(get); hide(gd_ok);
    hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    lemma_oper(m, e, b, mem, f, x);
    lemma_oper(m, e, b, mem, f, y);
}

/// The other rvalues that read operands.
proof fn lemma_rval_op(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, rv: Rvalue, dt: Ty)
    requires rv is Use || rv is UnaryOp || rv is Repeat || rv is Cast || rv is Aggregate,
    ensures le(rval(m, e, b, mem, f, rv, dt), rval(m, lax(e), b, mem, f, rv, dt)),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr); hide(build_arr); hide(get); hide(gd_ok);
    hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    match rv {
        Rvalue::Use(x, _) | Rvalue::UnaryOp(_, x) | Rvalue::Repeat(x, _) => lemma_oper(m, e, b, mem, f, x),
        Rvalue::Cast(ck, x, to) => { lemma_oper(m, e, b, mem, f, x); if let Ok(v) = oper(m, e, b, mem, f, x) { lemma_rcast(m, e, ck, v, to); } },
        Rvalue::Aggregate(_, ops) => lemma_opers(m, e, b, mem, f, ops@, ops@.len()),
        _ => {},
    }
}

/// The rvalues of a place.
proof fn lemma_rval_pl(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, rv: Rvalue, dt: Ty)
    requires !(rv is Use || rv is UnaryOp || rv is Repeat || rv is BinaryOp || rv is CheckedBinaryOp || rv is Cast || rv is Aggregate),
    ensures le(rval(m, e, b, mem, f, rv, dt), rval(m, lax(e), b, mem, f, rv, dt)),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr); hide(build_arr); hide(get); hide(gd_ok);
    hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    match rv {
        Rvalue::Ref(_, _, p) | Rvalue::Reborrow(_, _, p) => {
            lemma_place(m, e, b, mem, f, p);
            if let Ok(pl) = place(m, e, b, mem, f, p) { lemma_rref(m, e, mem, pl, true, dt); lemma_rref(m, e, mem, pl, false, dt); }
        },
        Rvalue::Discriminant(p) => { lemma_place(m, e, b, mem, f, p); if let Ok(pl) = place(m, e, b, mem, f, p) { lemma_rdiscr(m, e, mem, pl, dt); } },
        Rvalue::AddressOf(_, p) | Rvalue::Len(p) | Rvalue::CopyForDeref(p) => { lemma_place(m, e, b, mem, f, p); if let Ok(pl) = place(m, e, b, mem, f, p) { lemma_get(m, e, mem, pl); } },
        _ => {},
    }
}

proof fn lemma_rval(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, rv: Rvalue, dt: Ty)
    ensures le(rval(m, e, b, mem, f, rv, dt), rval(m, lax(e), b, mem, f, rv, dt)),
{
    hide(rval);
    if rv is Use || rv is UnaryOp || rv is Repeat || rv is BinaryOp || rv is CheckedBinaryOp || rv is Cast || rv is Aggregate {
        match rv {
            Rvalue::BinaryOp(op, x, y) => lemma_rval_bin(m, e, b, mem, f, op, x, y, dt),
            Rvalue::CheckedBinaryOp(op, x, y) => lemma_rval_chk(m, e, b, mem, f, op, x, y, dt),
            _ => lemma_rval_op(m, e, b, mem, f, rv, dt),
        }
    } else { lemma_rval_pl(m, e, b, mem, f, rv, dt); }
}

// ------------------------------------------------------------------ statements

proof fn lemma_copy_mem(m: MirCrate, e: EEnv, mem: Mem, t: Ty, p: PV, q: PV, n: nat, a: bool)
    ensures le(copy_mem(m, e, mem, t, p, q, n, a), copy_mem(m, lax(e), mem, t, p, q, n, a)),
{
    hide(load); hide(store);
    if let Some((z, al)) = szal(m, t) {
        lemma_load(e, mem, p, n * z, al);
        if let Ok(bs) = load(e.strict, mem, p, n * z, al) { lemma_store(e, mem, q, bs, al); }
    }
}

proof fn lemma_set_discr(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, p: Place, k: nat)
    ensures le(set_discr(m, e, b, mem, f, p, k), set_discr(m, lax(e), b, mem, f, p, k)),
{
    hide(place); hide(load); hide(set); hide(set_tag);
    lemma_place(m, e, b, mem, f, p);
    if let Ok(pl) = place(m, e, b, mem, f, p) {
        if let Some((n, al)) = szal(m, pl.ty) {
            lemma_load(e, mem, pl.p, n, al);
            if let Ok(bs) = load(e.strict, mem, pl.p, n, al) { if let Ok(x) = set_tag(m, pl.ty, k, bs) { lemma_set(m, e, mem, pl, x); } }
        }
    }
}

proof fn lemma_copy_no(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, c: CopyNonOverlapping)
    ensures le(copy_no(m, e, b, mem, f, c), copy_no(m, lax(e), b, mem, f, c)),
{
    hide(oper); hide(copy_mem); hide(ptr_arg); hide(num_arg);
    lemma_oper(m, e, b, mem, f, c.src);
    lemma_oper(m, e, b, mem, f, c.dst);
    lemma_oper(m, e, b, mem, f, c.count);
    assert forall|t: Ty, p: PV, q: PV, n: nat| le(#[trigger] copy_mem(m, e, mem, t, p, q, n, true), copy_mem(m, lax(e), mem, t, p, q, n, true)) by { lemma_copy_mem(m, e, mem, t, p, q, n, true); }
}

proof fn lemma_stmt(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, s: StatementKind)
    ensures le(stmt(m, e, b, mem, f, s), stmt(m, lax(e), b, mem, f, s)),
{
    hide(place); hide(rval); hide(set); hide(oper); hide(copy_no); hide(set_discr); hide(int_val); hide(new_obj);
    match s {
        StatementKind::Assign(p, rv) => {
            lemma_place(m, e, b, mem, f, p);
            if let Ok(pl) = place(m, e, b, mem, f, p) {
                lemma_rval(m, e, b, mem, f, rv, pl.ty);
                if let Ok(bs) = rval(m, e, b, mem, f, rv, pl.ty) { lemma_set(m, e, mem, pl, bs); }
            }
        },
        StatementKind::SetDiscriminant { place, variant_index } => lemma_set_discr(m, e, b, mem, f, place, variant_index as nat),
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(x)) => lemma_oper(m, e, b, mem, f, x),
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) => lemma_copy_no(m, e, b, mem, f, c),
        _ => {},
    }
}

proof fn lemma_stmts(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, ss: Seq<Statement>, n: nat)
    ensures le(stmts(m, e, b, mem, f, ss, n), stmts(m, lax(e), b, mem, f, ss, n)),
    decreases n,
{
    hide(stmt);
    if 0 < n <= ss.len() {
        lemma_stmts(m, e, b, mem, f, ss, (n - 1) as nat);
        if let Ok((m1, f1)) = stmts(m, e, b, mem, f, ss, (n - 1) as nat) { lemma_stmt(m, e, b, m1, f1, ss[n - 1].kind); }
    }
}

// ------------------------------------------------------------------ leaves

proof fn lemma_swap(m: MirCrate, e: EEnv, mem: Mem, t: Ty, p: PV, q: PV)
    ensures le(swap(m, e, mem, t, p, q), swap(m, lax(e), mem, t, p, q)),
{
    hide(get); hide(set);
    lemma_get(m, e, mem, at_ty(p, t));
    lemma_get(m, e, mem, at_ty(q, t));
    if let (Ok(x), Ok(y)) = (get(m, e, mem, at_ty(p, t)), get(m, e, mem, at_ty(q, t))) {
        lemma_set(m, e, mem, at_ty(p, t), y.bs);
        if let Ok(m1) = set(m, e, mem, at_ty(p, t), y.bs) { lemma_set(m, e, m1, at_ty(q, t), x.bs); }
    }
}

proof fn lemma_cxchg(m: MirCrate, e: EEnv, mem: Mem, t: Ty, p: PV, old: EV, new: EV, rt: Ty)
    ensures le(cxchg(m, e, mem, t, p, old, new, rt), cxchg(m, lax(e), mem, t, p, old, new, rt)),
{
    hide(get); hide(set); hide(build); hide(dec);
    lemma_get(m, e, mem, at_ty(p, t));
    lemma_set(m, e, mem, at_ty(p, t), new.bs);
}

proof fn lemma_cmp(m: MirCrate, e: EEnv, mem: Mem, p: EV, q: EV, n: EV)
    ensures le(cmp_mem(e, mem, p, q, n), cmp_mem(lax(e), mem, p, q, n)),
{
    hide(load); hide(ptr_arg); hide(num_arg); hide(cmp_bs);
    if let (Ok(p), Ok(q), Ok(n)) = (ptr_arg(p), ptr_arg(q), num_arg(n)) {
        lemma_load(e, mem, p, n, 1);
        lemma_load(e, mem, q, n, 1);
    }
}

proof fn lemma_heap(e: EEnv, mem: Mem, io: Io, l: Leaf, vs: Seq<EV>)
    ensures le_l(heap_leaf(e, mem, io, l, vs), heap_leaf(lax(e), mem, io, l, vs)),
{
    hide(ptr_arg); hide(num_arg); hide(new_obj); hide(block_of); hide(kill); hide(heap_alloc);
    assert forall|p: PV, n: nat, al: nat| le(#[trigger] block_of(e, mem, p, n, al), block_of(lax(e), mem, p, n, al)) by { reveal(block_of); }
    assert forall|m0: Mem, n: nat, al: nat, fill: Seq<AB>| #[trigger] heap_alloc(e, m0, n, al, fill) == heap_alloc(lax(e), m0, n, al, fill) by { reveal(heap_alloc); }
}

proof fn lemma_ptr_leaf(m: MirCrate, e: EEnv, mem: Mem, io: Io, l: Leaf, t: Ty, p: PV, vs: Seq<EV>, rt: Ty)
    ensures le_l(ptr_leaf(m, e, mem, io, l, t, p, vs, rt), ptr_leaf(m, lax(e), mem, io, l, t, p, vs, rt)),
{
    hide(get); hide(set); hide(load); hide(store); hide(swap); hide(copy_mem); hide(cxchg); hide(ptr_arg); hide(num_arg); hide(int_val); hide(raw_eq); hide(ptr_dist); hide(arith_offset);
    lemma_get(m, e, mem, at_ty(p, t));
    assert forall|bs: Seq<AB>| le(#[trigger] set(m, e, mem, at_ty(p, t), bs), set(m, lax(e), mem, at_ty(p, t), bs)) by { lemma_set(m, e, mem, at_ty(p, t), bs); }
    assert forall|q: PV| le(#[trigger] swap(m, e, mem, t, p, q), swap(m, lax(e), mem, t, p, q)) by { lemma_swap(m, e, mem, t, p, q); }
    assert forall|q: PV, n: nat| le(#[trigger] copy_mem(m, e, mem, t, p, q, n, false), copy_mem(m, lax(e), mem, t, p, q, n, false)) by { lemma_copy_mem(m, e, mem, t, p, q, n, false); }
    assert forall|q: PV, n: nat, al: nat| le(#[trigger] load(e.strict, mem, q, n, al), load(false, mem, q, n, al)) by { lemma_load(e, mem, q, n, al); }
    assert forall|bs: Seq<AB>, al: nat| le(#[trigger] store(e.strict, mem, p, bs, al), store(false, mem, p, bs, al)) by { lemma_store(e, mem, p, bs, al); }
    if l is Cxchg { lemma_cxchg(m, e, mem, t, p, vs[1], vs[2], rt); }
}

proof fn lemma_sys(e: EEnv, mem: Mem, io: Io, vs: Seq<EV>)
    ensures sys_leaf(e, mem, io, vs) == sys_leaf(lax(e), mem, io, vs),
{
    hide(scall); hide(write_outs); hide(delivered); hide(ret_ok); hide(num_arg);
}

proof fn lemma_leaf(m: MirCrate, e: EEnv, mem: Mem, io: Io, l: Leaf, g: Option<GenericArgs>, vs: Seq<EV>, rt: Ty)
    ensures le_l(leaf(m, e, mem, io, l, g, vs, rt), leaf(m, lax(e), mem, io, l, g, vs, rt)),
{
    hide(ptr_leaf); hide(heap_leaf); hide(sys_leaf); hide(cmp_mem); hide(int_leaf); hide(dsz); hide(inhabited); hide(norm); hide(ty_arg_in); hide(split_ptr); hide(num_arg); hide(int_val);
    if l is Syscall { lemma_sys(e, mem, io, vs); }
    lemma_heap(e, mem, io, l, vs);
    if l is Cmp { lemma_cmp(m, e, mem, vs[0], vs[1], vs[2]); }
    if let (Some(t), Ok(p)) = (ty_arg(g), ptr_arg(vs[0])) { lemma_ptr_leaf(m, e, mem, io, l, t, p, vs, rt); }
}

// ------------------------------------------------------------------ calls, steps, runs

proof fn lemma_locals(m: MirCrate, e: EEnv, mem: Mem, b: Body, args: Seq<Seq<AB>>, n: nat)
    ensures new_locals(m, e, mem, b, args, n) == new_locals(m, lax(e), mem, b, args, n),
    decreases n,
{
    hide(new_obj);
    if n > 0 { lemma_locals(m, e, mem, b, args, (n - 1) as nat); }
}

proof fn lemma_enter(m: MirCrate, e: EEnv, mem: Mem, j: nat, b: Body, vs: Seq<EV>, dest: Option<Pl>, next: Option<nat>)
    ensures le(enter(m, e, mem, j, b, vs, dest, next), enter(m, lax(e), mem, j, b, vs, dest, next)),
{
    hide(params); hide(param_bytes); hide(new_locals); hide(args_apart); hide(muts_ok); hide(args_cover);
    assert forall|a: Seq<Seq<AB>>, n: nat| #[trigger] new_locals(m, e, mem, b, a, n) == new_locals(m, lax(e), mem, b, a, n) by { lemma_locals(m, e, mem, b, a, n); }
}

proof fn lemma_call(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, f: EFr, t: Tgt, dest: Option<Pl>, next: Option<nat>)
    ensures le_s(call(m, e, c, mem, f, t, dest, next), call(m, lax(e), c, mem, f, t, dest, next)),
{
    hide(leaf); hide(leaf_of); hide(panics); hide(enter); hide(set);
    if t.j < m.insts@.len() {
        let x = m.insts@[t.j as int];
        if let Some(l) = leaf_of(x) { lemma_leaf(m, e, mem, c.io, l, t.g, t.vs, match dest { Some(d) => d.ty, None => 0 }); }
        if let Some(b) = x.body { lemma_enter(m, e, mem, t.j, b, t.vs, dest, next); }
        if let Some(d) = dest { assert forall|m1: Mem, bs: Seq<AB>| le(#[trigger] set(m, e, m1, d, bs), set(m, lax(e), m1, d, bs)) by { lemma_set(m, e, m1, d, bs); } }
    }
}

proof fn lemma_ret(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, f: EFr)
    ensures le_s(ret(m, e, c, b, mem, f), ret(m, lax(e), c, b, mem, f)),
{
    hide(get); hide(set); hide(muts_ok); hide(kill_all);
    if let Ok(p0) = loc_pl(b, mem, f, 0) {
        lemma_get(m, e, mem, p0);
        if let Some(d) = f.dest { assert forall|m1: Mem, bs: Seq<AB>| le(#[trigger] set(m, e, m1, d, bs), set(m, lax(e), m1, d, bs)) by { lemma_set(m, e, m1, d, bs); } }
    }
}

proof fn lemma_target(m: MirCrate, e: EEnv, mem: Mem, func: EV, vs: Seq<EV>)
    ensures target_of(m, e, mem, func, vs) == target_of(m, lax(e), mem, func, vs),
{
    hide(crate::sem::find); hide(untuple); hide(vt_word); hide(split_ptr); hide(rust_call); hide(crate::sem::inst_idx); hide(dec_pv); hide(fun_at); hide(devirt);
    assert forall|p: PV| #[trigger] fun_at(m, e, p) == fun_at(m, lax(e), p) by { reveal(fun_at); }
    assert forall|k: nat, us: Seq<EV>| #[trigger] devirt(m, e, mem, k, us) == devirt(m, lax(e), mem, k, us) by { reveal(devirt); }
}

proof fn lemma_drop(m: MirCrate, e: EEnv, c: Cfg, mem: Mem, f: EFr, pl: Pl, k: nat)
    ensures le_s(drop(m, e, c, mem, f, pl, k), drop(m, lax(e), c, mem, f, pl, k)),
{
    hide(call); hide(vt_word); hide(crate::sem::drop_row); hide(crate::sem::inst_idx); hide(enc_pv);
    assert forall|t: Tgt| le_s(#[trigger] call(m, e, c, mem, f, t, None, Some(k)), call(m, lax(e), c, mem, f, t, None, Some(k))) by { lemma_call(m, e, c, mem, f, t, None, Some(k)); }
}

proof fn lemma_term(m: MirCrate, e: EEnv, c: Cfg, b: Body, mem: Mem, f: EFr, t: TerminatorKind)
    ensures le_s(term(m, e, c, b, mem, f, t), term(m, lax(e), c, b, mem, f, t)),
{
    hide(oper); hide(opers); hide(place); hide(ret); hide(drop); hide(call); hide(target_of); hide(int_val); hide(pick);
    match t {
        TerminatorKind::SwitchInt { discr, .. } => lemma_oper(m, e, b, mem, f, discr),
        TerminatorKind::Return => lemma_ret(m, e, c, b, mem, f),
        TerminatorKind::Drop { place: p, target, .. } => { lemma_place(m, e, b, mem, f, p); if let Ok(pl) = place(m, e, b, mem, f, p) { lemma_drop(m, e, c, mem, f, pl, target as nat); } },
        TerminatorKind::Call { func, args, destination, target, .. } => {
            lemma_oper(m, e, b, mem, f, func);
            lemma_opers(m, e, b, mem, f, args@, args@.len());
            lemma_place(m, e, b, mem, f, destination);
            if let (Ok(g), Ok(vs), Ok(d)) = (oper(m, e, b, mem, f, func), opers(m, e, b, mem, f, args@, args@.len()), place(m, e, b, mem, f, destination)) {
                lemma_target(m, e, mem, g, vs);
                if let Ok(j) = target_of(m, e, mem, g, vs) { lemma_call(m, e, c, mem, f, j, Some(d), match target { Some(k) => Some(k as nat), None => None }); }
            }
        },
        TerminatorKind::Assert { cond, .. } => lemma_oper(m, e, b, mem, f, cond),
        _ => {},
    }
}

proof fn lemma_step(m: MirCrate, e: EEnv, c: Cfg)
    ensures le_s(step(m, e, c), step(m, lax(e), c)),
{
    hide(stmts); hide(term);
    if c.stk.len() > 0 && c.stk.last().inst < m.insts@.len() {
        let f = c.stk.last();
        if let Some(b) = m.insts@[f.inst as int].body {
            if f.bb < b.blocks@.len() {
                let k = b.blocks@[f.bb as int];
                lemma_stmts(m, e, b, c.mem, f, k.statements@, k.statements@.len());
                if let Ok((m1, f1)) = stmts(m, e, b, c.mem, f, k.statements@, k.statements@.len()) { lemma_term(m, e, c, b, m1, f1, k.terminator.kind); }
            }
        }
    }
}

proof fn lemma_run(m: MirCrate, e: EEnv, c: Cfg, n: nat)
    ensures le_o(run(m, e, c, n), run(m, lax(e), c, n)),
    decreases n,
{
    hide(step);
    if n > 0 {
        lemma_step(m, e, c);
        if let St::Go(c1) = step(m, e, c) { lemma_run(m, e, c1, (n - 1) as nat); }
    }
}

/// **`strict` only stops runs**: the strict run is the plain one, or ends as undefined or without a meaning.
pub proof fn thm_strict(m: MirCrate, e: EEnv, i: nat, vs: Seq<EV>, mem: Mem, io: Io, n: nat)
    ensures le_o(eff_run(m, e, i, vs, mem, io, n), eff_run(m, lax(e), i, vs, mem, io, n)),
{
    hide(run); hide(enter);
    if i < m.insts@.len() {
        if let Some(b) = m.insts@[i as int].body {
            lemma_enter(m, e, mem, i, b, vs, None, None);
            if let Ok((m1, f)) = enter(m, e, mem, i, b, vs, None, None) { lemma_run(m, e, Cfg { mem: m1, stk: seq![f], io }, n); }
        }
    }
}

/// **Agreement without `strict`**: if `sem` completes, the plain run ends as `ends` says, or the strict checks stop it.
pub proof fn thm_agrees_plain(
    m: MirCrate, pol: CallPolicy, i: nat, e: EEnv, mem: Mem, vs: Seq<EV>, args: Seq<Val>, slots: Seq<Val>, rs: Seq<Option<Rg>>, io: Io, fuel: nat,
) -> (n: nat)
    requires
        agrees(m, pol, i), e.strict, mem_ok(m, e, mem), args_rep(m, mem, inst_body(m, i)->Some_0, vs, args, slots, rs),
        mir_run(m, pol, i, mir_entry(m, i, args, slots), fuel) matches Out::Done(fr, _, _) && fr_free(fr, rs),
    ensures
        ({
            let fr = mir_run(m, pol, i, mir_entry(m, i, args, slots), fuel)->Done_0;
            ||| ends(m, inst_body(m, i)->Some_0, fr, rs, io, eff_run(m, lax(e), i, vs, mem, io, n))
            ||| eff_run(m, e, i, vs, mem, io, n) matches EOut::Stop(r, _) && out(r)
        }),
{
    hide(mir_run); hide(eff_run); hide(ends); hide(args_rep); hide(mem_ok);
    assert(agrees_at(m, pol, i, e, mem, vs, args, slots, rs, io, fuel));
    let fr = mir_run(m, pol, i, mir_entry(m, i, args, slots), fuel)->Done_0;
    let n = choose|n: nat| ends(m, inst_body(m, i)->Some_0, fr, rs, io, #[trigger] eff_run(m, e, i, vs, mem, io, n));
    thm_strict(m, e, i, vs, mem, io, n);
    n
}

} // verus!

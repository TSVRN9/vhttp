//! A run asks its environment each question once: the shape of memory, or the list of `mmap`s, is a new one each time. So what a run did up
//! to a memory of `n` objects depends on the answers below `n` alone (`thm_same`), and the environments of successive calls join into one
//! (`joined`): a claim about a call that says "for some places" can be used where the caller's own claim says it once.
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
#[allow(unused_imports)]
use crate::sem_heap::BShape;
use vstd::prelude::*;

verus! {

/// How far the environment has been asked: the number of objects, and of `mmap`s.
pub struct Upto { pub objs: nat, pub maps: nat }

pub open spec fn reach(mem: Mem) -> Upto { Upto { objs: mem.objs.len(), maps: mem.maps.len() } }

pub open spec fn upto(a: Upto, b: Upto) -> bool { a.objs <= b.objs && a.maps <= b.maps }

/// The parts of the environment that are no question of a run: where globals and functions are, `compare_bytes`'s number, `strict`.
pub open spec fn fixed(e: EEnv, d: EEnv) -> bool { e.glob == d.glob && e.func == d.func && e.cmp == d.cmp && e.strict == d.strict }

/// `d` answers as `e` up to `b`.
pub open spec fn agree(b: Upto, e: EEnv, d: EEnv) -> bool {
    &&& fixed(e, d) && e.io == d.io
    &&& forall|s: Seq<BShape>, n: nat, al: nat| s.len() < b.objs ==> #[trigger] (e.stack)(s, n, al) == (d.stack)(s, n, al)
    &&& forall|s: Seq<BShape>, n: nat, al: nat| s.len() < b.objs ==> #[trigger] (e.heap)(s, n, al) == (d.heap)(s, n, al)
    &&& forall|s: Seq<(nat, nat)>, n: nat| s.len() < b.maps ==> #[trigger] (e.map)(s, n) == (d.map)(s, n)
}

/// `e` up to `b`, and `d` from there on.
pub open spec fn joined(b: Upto, e: EEnv, d: EEnv) -> EEnv {
    EEnv {
        stack: |s: Seq<BShape>, n: nat, al: nat| if s.len() < b.objs { (e.stack)(s, n, al) } else { (d.stack)(s, n, al) },
        heap: |s: Seq<BShape>, n: nat, al: nat| if s.len() < b.objs { (e.heap)(s, n, al) } else { (d.heap)(s, n, al) },
        map: |s: Seq<(nat, nat)>, n: nat| if s.len() < b.maps { (e.map)(s, n) } else { (d.map)(s, n) },
        ..e
    }
}

pub proof fn lemma_joined(b: Upto, e: EEnv, d: EEnv)
    ensures agree(b, e, joined(b, e, d)),
{
}

// ------------------------------------------------------------------ memory and places

proof fn lemma_load(e: EEnv, d: EEnv, mem: Mem, p: PV, n: nat, al: nat)
    requires fixed(e, d),
    ensures load(e.strict, mem, p, n, al) == load(d.strict, mem, p, n, al),
{
}

proof fn lemma_store(e: EEnv, d: EEnv, mem: Mem, p: PV, bs: Seq<AB>, al: nat)
    requires fixed(e, d),
    ensures store(e.strict, mem, p, bs, al) == store(d.strict, mem, p, bs, al),
{
}

proof fn lemma_get(m: MirCrate, e: EEnv, d: EEnv, mem: Mem, pl: Pl)
    requires fixed(e, d),
    ensures get(m, e, mem, pl) == get(m, d, mem, pl),
{
    hide(load); hide(norm); hide(gd_ok);
    if let Some((n, al)) = szal(m, pl.ty) { lemma_load(e, d, mem, pl.p, n, al); }
}

proof fn lemma_set(m: MirCrate, e: EEnv, d: EEnv, mem: Mem, pl: Pl, bs: Seq<AB>)
    requires fixed(e, d),
    ensures set(m, e, mem, pl, bs) == set(m, d, mem, pl, bs),
{
    hide(store); hide(gd_ok);
    if let Some((n, al)) = szal(m, pl.ty) { lemma_store(e, d, mem, pl.p, bs, al); }
}

proof fn lemma_active(m: MirCrate, e: EEnv, d: EEnv, mem: Mem, pl: Pl)
    requires fixed(e, d),
    ensures pl_active(m, e, mem, pl) == pl_active(m, d, mem, pl),
{
    hide(gd_ok);
    if let Some((n, al)) = szal(m, pl.ty) { lemma_load(e, d, mem, pl.p, n, al); }
}

proof fn lemma_proj(m: MirCrate, e: EEnv, d: EEnv, b: Body, mem: Mem, f: EFr, pl: Pl, pe: ProjectionElem)
    requires fixed(e, d),
    ensures proj(m, e, b, mem, f, pl, pe) == proj(m, d, b, mem, f, pl, pe),
{
    hide(get); hide(fld_pl); hide(pl_active); hide(covers); hide(elem_pl); hide(split_ptr); hide(int_val);
    lemma_get(m, e, d, mem, pl);
    lemma_active(m, e, d, mem, pl);
    if let ProjectionElem::Index(x) = pe { if let Ok(ip) = loc_pl(b, mem, f, x as nat) { lemma_get(m, e, d, mem, ip); } }
}

proof fn lemma_projs(m: MirCrate, e: EEnv, d: EEnv, b: Body, mem: Mem, f: EFr, base: Pl, ps: Seq<ProjectionElem>, n: nat)
    requires fixed(e, d),
    ensures projs(m, e, b, mem, f, base, ps, n) == projs(m, d, b, mem, f, base, ps, n),
    decreases n,
{
    hide(proj); hide(gd_ok);
    if 0 < n <= ps.len() {
        lemma_projs(m, e, d, b, mem, f, base, ps, (n - 1) as nat);
        if let Ok(pl) = projs(m, e, b, mem, f, base, ps, (n - 1) as nat) { lemma_proj(m, e, d, b, mem, f, pl, ps[n - 1]); }
    }
}

proof fn lemma_place(m: MirCrate, e: EEnv, d: EEnv, b: Body, mem: Mem, f: EFr, p: Place)
    requires fixed(e, d),
    ensures place(m, e, b, mem, f, p) == place(m, d, b, mem, f, p),
{
    hide(projs);
    if let Ok(base) = loc_pl(b, mem, f, p.local as nat) { lemma_projs(m, e, d, b, mem, f, base, p.projection@, p.projection@.len()); }
}

// ------------------------------------------------------------------ operands and rvalues

proof fn lemma_abytes(m: MirCrate, e: EEnv, d: EEnv, a: Allocation)
    requires fixed(e, d),
    ensures alloc_bytes(m, e, a) == alloc_bytes(m, d, a),
{
    assert forall|i: nat| #[trigger] abyte(m, e, a, i) == abyte(m, d, a, i) by { assert forall|id: AllocId| #[trigger] alloc_pv(m, e, id) == alloc_pv(m, d, id) by {}; }
    assert(alloc_ok(m, e, a) == alloc_ok(m, d, a)) by {
        if alloc_ok(m, e, a) { assert forall|i: nat| i < a.bytes@.len() implies (#[trigger] abyte(m, d, a, i)) is Some by { assert(abyte(m, e, a, i) is Some); } }
        if alloc_ok(m, d, a) { assert forall|i: nat| i < a.bytes@.len() implies (#[trigger] abyte(m, e, a, i)) is Some by { assert(abyte(m, d, a, i) is Some); } }
    }
    if let (Ok(x), Ok(y)) = (alloc_bytes(m, e, a), alloc_bytes(m, d, a)) { assert(x =~= y); }
}

proof fn lemma_oper(m: MirCrate, e: EEnv, d: EEnv, b: Body, mem: Mem, f: EFr, x: Operand)
    requires fixed(e, d),
    ensures oper(m, e, b, mem, f, x) == oper(m, d, b, mem, f, x),
{
    hide(place); hide(get); hide(norm); hide(alloc_bytes); hide(bool_ty);
    match x {
        Operand::Copy(p) | Operand::Move(p) => { lemma_place(m, e, d, b, mem, f, p); if let Ok(pl) = place(m, e, b, mem, f, p) { lemma_get(m, e, d, mem, pl); } },
        Operand::Constant(c) => { if let ConstantKind::Allocated(a) = c.const_.kind { lemma_abytes(m, e, d, a); } },
        _ => {},
    }
}

proof fn lemma_opers(m: MirCrate, e: EEnv, d: EEnv, b: Body, mem: Mem, f: EFr, xs: Seq<Operand>, n: nat)
    requires fixed(e, d),
    ensures opers(m, e, b, mem, f, xs, n) == opers(m, d, b, mem, f, xs, n),
    decreases n,
{
    hide(oper);
    if 0 < n <= xs.len() { lemma_opers(m, e, d, b, mem, f, xs, (n - 1) as nat); lemma_oper(m, e, d, b, mem, f, xs[n - 1]); }
}

proof fn lemma_rref(m: MirCrate, e: EEnv, d: EEnv, mem: Mem, pl: Pl, shared: bool, dt: Ty)
    requires fixed(e, d),
    ensures rref(m, e, mem, pl, shared, dt) == rref(m, d, mem, pl, shared, dt),
{
    hide(gd_ok); hide(load); hide(dsz);
    assert forall|n: nat, al: nat| #[trigger] load(e.strict, mem, pl.p, n, al) == load(d.strict, mem, pl.p, n, al) by { lemma_load(e, d, mem, pl.p, n, al); }
}

proof fn lemma_rdiscr(m: MirCrate, e: EEnv, d: EEnv, mem: Mem, pl: Pl, dt: Ty)
    requires fixed(e, d),
    ensures rdiscr(m, e, mem, pl, dt) == rdiscr(m, d, mem, pl, dt),
{
    hide(pl_active);
    lemma_active(m, e, d, mem, pl);
}

proof fn lemma_rcast(m: MirCrate, e: EEnv, d: EEnv, ck: CastKind, x: EV, to: Ty)
    requires fixed(e, d),
    ensures rcast(m, e, ck, x, to) == rcast(m, d, ck, x, to),
{
    hide(norm); hide(vtable_for);
    assert forall|p: Ty, q: Ty| #[trigger] unsize_meta(m, e, p, q) == unsize_meta(m, d, p, q) by {}
}

proof fn lemma_rval_bin(m: MirCrate, e: EEnv, d: EEnv, b: Body, mem: Mem, f: EFr, op: BinOp, x: Operand, y: Operand, dt: Ty)
    requires fixed(e, d),
    ensures rval(m, e, b, mem, f, Rvalue::BinaryOp(op, x, y), dt) == rval(m, d, b, mem, f, Rvalue::BinaryOp(op, x, y), dt),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr); hide(build_arr); hide(get); hide(gd_ok);
    hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    lemma_oper(m, e, d, b, mem, f, x);
    lemma_oper(m, e, d, b, mem, f, y);
}

proof fn lemma_rval_chk(m: MirCrate, e: EEnv, d: EEnv, b: Body, mem: Mem, f: EFr, op: BinOp, x: Operand, y: Operand, dt: Ty)
    requires fixed(e, d),
    ensures rval(m, e, b, mem, f, Rvalue::CheckedBinaryOp(op, x, y), dt) == rval(m, d, b, mem, f, Rvalue::CheckedBinaryOp(op, x, y), dt),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr); hide(build_arr); hide(get); hide(gd_ok);
    hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    lemma_oper(m, e, d, b, mem, f, x);
    lemma_oper(m, e, d, b, mem, f, y);
}

/// The other rvalues that read operands.
proof fn lemma_rval_op(m: MirCrate, e: EEnv, d: EEnv, b: Body, mem: Mem, f: EFr, rv: Rvalue, dt: Ty)
    requires fixed(e, d), rv is Use || rv is UnaryOp || rv is Repeat || rv is Cast || rv is Aggregate,
    ensures rval(m, e, b, mem, f, rv, dt) == rval(m, d, b, mem, f, rv, dt),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr); hide(build_arr); hide(get); hide(gd_ok);
    hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    match rv {
        Rvalue::Use(x, _) | Rvalue::UnaryOp(_, x) | Rvalue::Repeat(x, _) => lemma_oper(m, e, d, b, mem, f, x),
        Rvalue::Cast(ck, x, to) => { lemma_oper(m, e, d, b, mem, f, x); if let Ok(v) = oper(m, e, b, mem, f, x) { lemma_rcast(m, e, d, ck, v, to); } },
        Rvalue::Aggregate(_, ops) => lemma_opers(m, e, d, b, mem, f, ops@, ops@.len()),
        _ => {},
    }
}

/// The rvalues of a place.
proof fn lemma_rval_pl(m: MirCrate, e: EEnv, d: EEnv, b: Body, mem: Mem, f: EFr, rv: Rvalue, dt: Ty)
    requires fixed(e, d), !(rv is Use || rv is UnaryOp || rv is Repeat || rv is BinaryOp || rv is CheckedBinaryOp || rv is Cast || rv is Aggregate),
    ensures rval(m, e, b, mem, f, rv, dt) == rval(m, d, b, mem, f, rv, dt),
{
    hide(oper); hide(opers); hide(place); hide(ragg); hide(rbin); hide(rchecked); hide(runary); hide(rcast); hide(rref); hide(rdiscr); hide(build_arr); hide(get); hide(gd_ok);
    hide(split_ptr); hide(enc_pv); hide(pl_len); hide(int_res); hide(arr_len); hide(elem);
    match rv {
        Rvalue::Ref(_, _, p) | Rvalue::Reborrow(_, _, p) => {
            lemma_place(m, e, d, b, mem, f, p);
            if let Ok(pl) = place(m, e, b, mem, f, p) { lemma_rref(m, e, d, mem, pl, true, dt); lemma_rref(m, e, d, mem, pl, false, dt); }
        },
        Rvalue::Discriminant(p) => { lemma_place(m, e, d, b, mem, f, p); if let Ok(pl) = place(m, e, b, mem, f, p) { lemma_rdiscr(m, e, d, mem, pl, dt); } },
        Rvalue::AddressOf(_, p) | Rvalue::Len(p) | Rvalue::CopyForDeref(p) => { lemma_place(m, e, d, b, mem, f, p); if let Ok(pl) = place(m, e, b, mem, f, p) { lemma_get(m, e, d, mem, pl); } },
        _ => {},
    }
}

proof fn lemma_rval(m: MirCrate, e: EEnv, d: EEnv, b: Body, mem: Mem, f: EFr, rv: Rvalue, dt: Ty)
    requires fixed(e, d),
    ensures rval(m, e, b, mem, f, rv, dt) == rval(m, d, b, mem, f, rv, dt),
{
    hide(rval);
    if rv is Use || rv is UnaryOp || rv is Repeat || rv is BinaryOp || rv is CheckedBinaryOp || rv is Cast || rv is Aggregate {
        match rv {
            Rvalue::BinaryOp(op, x, y) => lemma_rval_bin(m, e, d, b, mem, f, op, x, y, dt),
            Rvalue::CheckedBinaryOp(op, x, y) => lemma_rval_chk(m, e, d, b, mem, f, op, x, y, dt),
            _ => lemma_rval_op(m, e, d, b, mem, f, rv, dt),
        }
    } else { lemma_rval_pl(m, e, d, b, mem, f, rv, dt); }
}

// ------------------------------------------------------------------ statements

proof fn lemma_copy_mem(m: MirCrate, e: EEnv, d: EEnv, mem: Mem, t: Ty, p: PV, q: PV, n: nat, a: bool)
    requires fixed(e, d),
    ensures copy_mem(m, e, mem, t, p, q, n, a) == copy_mem(m, d, mem, t, p, q, n, a),
{
    hide(load); hide(store);
    if let Some((z, al)) = szal(m, t) {
        lemma_load(e, d, mem, p, n * z, al);
        if let Ok(bs) = load(e.strict, mem, p, n * z, al) { lemma_store(e, d, mem, q, bs, al); }
    }
}

proof fn lemma_set_discr(m: MirCrate, e: EEnv, d: EEnv, b: Body, mem: Mem, f: EFr, p: Place, k: nat)
    requires fixed(e, d),
    ensures set_discr(m, e, b, mem, f, p, k) == set_discr(m, d, b, mem, f, p, k),
{
    hide(place); hide(load); hide(set); hide(set_tag);
    lemma_place(m, e, d, b, mem, f, p);
    if let Ok(pl) = place(m, e, b, mem, f, p) {
        if let Some((n, al)) = szal(m, pl.ty) {
            lemma_load(e, d, mem, pl.p, n, al);
            if let Ok(bs) = load(e.strict, mem, pl.p, n, al) { if let Ok(x) = set_tag(m, pl.ty, k, bs) { lemma_set(m, e, d, mem, pl, x); } }
        }
    }
}

proof fn lemma_copy_no(m: MirCrate, e: EEnv, d: EEnv, b: Body, mem: Mem, f: EFr, c: CopyNonOverlapping)
    requires fixed(e, d),
    ensures copy_no(m, e, b, mem, f, c) == copy_no(m, d, b, mem, f, c),
{
    hide(oper); hide(copy_mem); hide(ptr_arg); hide(num_arg);
    lemma_oper(m, e, d, b, mem, f, c.src);
    lemma_oper(m, e, d, b, mem, f, c.dst);
    lemma_oper(m, e, d, b, mem, f, c.count);
    assert forall|t: Ty, p: PV, q: PV, n: nat| #[trigger] copy_mem(m, e, mem, t, p, q, n, true) == copy_mem(m, d, mem, t, p, q, n, true) by { lemma_copy_mem(m, e, d, mem, t, p, q, n, true); }
}

// ------------------------------------------------------------------ leaves

proof fn lemma_swap(m: MirCrate, e: EEnv, d: EEnv, mem: Mem, t: Ty, p: PV, q: PV)
    requires fixed(e, d),
    ensures swap(m, e, mem, t, p, q) == swap(m, d, mem, t, p, q),
{
    hide(get); hide(set);
    lemma_get(m, e, d, mem, at_ty(p, t));
    lemma_get(m, e, d, mem, at_ty(q, t));
    if let (Ok(x), Ok(y)) = (get(m, e, mem, at_ty(p, t)), get(m, e, mem, at_ty(q, t))) {
        lemma_set(m, e, d, mem, at_ty(p, t), y.bs);
        if let Ok(m1) = set(m, e, mem, at_ty(p, t), y.bs) { lemma_set(m, e, d, m1, at_ty(q, t), x.bs); }
    }
}

proof fn lemma_cxchg(m: MirCrate, e: EEnv, d: EEnv, mem: Mem, t: Ty, p: PV, old: EV, new: EV, rt: Ty)
    requires fixed(e, d),
    ensures cxchg(m, e, mem, t, p, old, new, rt) == cxchg(m, d, mem, t, p, old, new, rt),
{
    hide(get); hide(set); hide(build); hide(dec);
    lemma_get(m, e, d, mem, at_ty(p, t));
    lemma_set(m, e, d, mem, at_ty(p, t), new.bs);
}

proof fn lemma_cmp(m: MirCrate, e: EEnv, d: EEnv, mem: Mem, p: EV, q: EV, n: EV)
    requires fixed(e, d),
    ensures cmp_mem(e, mem, p, q, n) == cmp_mem(d, mem, p, q, n),
{
    hide(load); hide(ptr_arg); hide(num_arg); hide(cmp_bs);
    if let (Ok(p), Ok(q), Ok(n)) = (ptr_arg(p), ptr_arg(q), num_arg(n)) {
        lemma_load(e, d, mem, p, n, 1);
        lemma_load(e, d, mem, q, n, 1);
    }
}

proof fn lemma_ptr_leaf(m: MirCrate, e: EEnv, d: EEnv, mem: Mem, io: Io, l: Leaf, t: Ty, p: PV, vs: Seq<EV>, rt: Ty)
    requires fixed(e, d),
    ensures ptr_leaf(m, e, mem, io, l, t, p, vs, rt) == ptr_leaf(m, d, mem, io, l, t, p, vs, rt),
{
    hide(get); hide(set); hide(load); hide(store); hide(swap); hide(copy_mem); hide(cxchg); hide(ptr_arg); hide(num_arg); hide(int_val); hide(raw_eq); hide(ptr_dist); hide(arith_offset);
    lemma_get(m, e, d, mem, at_ty(p, t));
    assert forall|bs: Seq<AB>| #[trigger] set(m, e, mem, at_ty(p, t), bs) == set(m, d, mem, at_ty(p, t), bs) by { lemma_set(m, e, d, mem, at_ty(p, t), bs); }
    assert forall|q: PV| #[trigger] swap(m, e, mem, t, p, q) == swap(m, d, mem, t, p, q) by { lemma_swap(m, e, d, mem, t, p, q); }
    assert forall|q: PV, n: nat| #[trigger] copy_mem(m, e, mem, t, p, q, n, false) == copy_mem(m, d, mem, t, p, q, n, false) by { lemma_copy_mem(m, e, d, mem, t, p, q, n, false); }
    assert forall|q: PV, n: nat, al: nat| #[trigger] load(e.strict, mem, q, n, al) == load(d.strict, mem, q, n, al) by { lemma_load(e, d, mem, q, n, al); }
    assert forall|bs: Seq<AB>, al: nat| #[trigger] store(e.strict, mem, p, bs, al) == store(d.strict, mem, p, bs, al) by { lemma_store(e, d, mem, p, bs, al); }
    if l is Cxchg { lemma_cxchg(m, e, d, mem, t, p, vs[1], vs[2], rt); }
}

proof fn lemma_target(m: MirCrate, e: EEnv, d: EEnv, mem: Mem, func: EV, vs: Seq<EV>)
    requires fixed(e, d),
    ensures target_of(m, e, mem, func, vs) == target_of(m, d, mem, func, vs),
{
    hide(crate::sem::find); hide(untuple); hide(vt_word); hide(split_ptr); hide(rust_call); hide(crate::sem::inst_idx); hide(dec_pv); hide(fun_at); hide(devirt);
    assert forall|p: PV| #[trigger] fun_at(m, e, p) == fun_at(m, d, p) by { reveal(fun_at); }
    assert forall|k: nat, us: Seq<EV>| #[trigger] devirt(m, e, mem, k, us) == devirt(m, d, mem, k, us) by { reveal(devirt); }
}

// ------------------------------------------------------------------ what asks

/// From `mem`, `a` ends in a memory that only adds to it, and `c` is `a` if that memory is within `b`.
spec fn same_m(b: Upto, mem: Mem, a: Result<Mem, Er>, c: Result<Mem, Er>) -> bool {
    a matches Ok(m1) ==> upto(reach(mem), reach(m1)) && (upto(reach(m1), b) ==> c == a)
}

spec fn same_2<T>(b: Upto, mem: Mem, a: Result<(Mem, T), Er>, c: Result<(Mem, T), Er>) -> bool {
    a matches Ok((m1, _)) ==> upto(reach(mem), reach(m1)) && (upto(reach(m1), b) ==> c == a)
}

spec fn same_l(b: Upto, mem: Mem, a: LRes, c: LRes) -> bool {
    a matches LRes::Val(m1, _, _) ==> upto(reach(mem), reach(m1)) && (upto(reach(m1), b) ==> c == a)
}

spec fn same_s(b: Upto, mem: Mem, a: St, c: St) -> bool {
    match a {
        St::Go(c1) => upto(reach(mem), reach(c1.mem)) && (upto(reach(c1.mem), b) ==> c == a),
        St::Halt(EOut::Ret(_, m1, _)) => upto(reach(mem), reach(m1)) && (upto(reach(m1), b) ==> c == a),
        _ => true,
    }
}

/// A store adds no object.
proof fn lemma_set_len(m: MirCrate, e: EEnv, mem: Mem, pl: Pl, bs: Seq<AB>)
    ensures set(m, e, mem, pl, bs) matches Ok(m1) ==> reach(m1) == reach(mem),
{
    hide(target); hide(gd_ok); hide(over);
}

proof fn lemma_store_len(strict: bool, mem: Mem, p: PV, bs: Seq<AB>, al: nat)
    ensures store(strict, mem, p, bs, al) matches Ok(m1) ==> reach(m1) == reach(mem),
{
    hide(target); hide(over);
}

proof fn lemma_kill_all(mem: Mem, ids: Seq<nat>, n: nat)
    ensures reach(kill_all(mem, ids, n)) == reach(mem),
    decreases n,
{
    if 0 < n <= ids.len() { lemma_kill_all(mem, ids, (n - 1) as nat); }
}

proof fn lemma_stmt(b0: Upto, m: MirCrate, e: EEnv, d: EEnv, b: Body, mem: Mem, f: EFr, s: StatementKind)
    requires agree(b0, e, d),
    ensures same_2(b0, mem, stmt(m, e, b, mem, f, s), stmt(m, d, b, mem, f, s)),
{
    hide(place); hide(rval); hide(set); hide(oper); hide(copy_no); hide(set_discr); hide(int_val); hide(room);
    match s {
        StatementKind::Assign(p, rv) => {
            lemma_place(m, e, d, b, mem, f, p);
            if let Ok(pl) = place(m, e, b, mem, f, p) {
                lemma_rval(m, e, d, b, mem, f, rv, pl.ty);
                if let Ok(bs) = rval(m, e, b, mem, f, rv, pl.ty) { lemma_set(m, e, d, mem, pl, bs); lemma_set_len(m, e, mem, pl, bs); }
            }
        },
        StatementKind::SetDiscriminant { place, variant_index } => { lemma_set_discr(m, e, d, b, mem, f, place, variant_index as nat); lemma_set_discr_len(m, e, b, mem, f, place, variant_index as nat); },
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(x)) => lemma_oper(m, e, d, b, mem, f, x),
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) => { lemma_copy_no(m, e, d, b, mem, f, c); lemma_copy_no_len(m, e, b, mem, f, c); },
        _ => {},
    }
}

proof fn lemma_set_discr_len(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, p: Place, k: nat)
    ensures set_discr(m, e, b, mem, f, p, k) matches Ok(m1) ==> reach(m1) == reach(mem),
{
    hide(place); hide(load); hide(set); hide(set_tag);
    assert forall|pl: Pl, bs: Seq<AB>| (#[trigger] set(m, e, mem, pl, bs)) matches Ok(m1) ==> reach(m1) == reach(mem) by { lemma_set_len(m, e, mem, pl, bs); }
}

proof fn lemma_copy_len(m: MirCrate, e: EEnv, mem: Mem, t: Ty, p: PV, q: PV, n: nat, a: bool)
    ensures copy_mem(m, e, mem, t, p, q, n, a) matches Ok(m1) ==> reach(m1) == reach(mem),
{
    hide(target); hide(load); hide(over);
}

proof fn lemma_copy_no_len(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, c: CopyNonOverlapping)
    ensures copy_no(m, e, b, mem, f, c) matches Ok(m1) ==> reach(m1) == reach(mem),
{
    hide(oper); hide(copy_mem); hide(ptr_arg); hide(num_arg);
    assert forall|t: Ty, p: PV, q: PV, n: nat| (#[trigger] copy_mem(m, e, mem, t, p, q, n, true)) matches Ok(m1) ==> reach(m1) == reach(mem) by { lemma_copy_len(m, e, mem, t, p, q, n, true); }
}

proof fn lemma_stmts(b0: Upto, m: MirCrate, e: EEnv, d: EEnv, b: Body, mem: Mem, f: EFr, ss: Seq<Statement>, n: nat)
    requires agree(b0, e, d),
    ensures same_2(b0, mem, stmts(m, e, b, mem, f, ss, n), stmts(m, d, b, mem, f, ss, n)),
    decreases n,
{
    hide(stmt);
    if 0 < n <= ss.len() {
        lemma_stmts(b0, m, e, d, b, mem, f, ss, (n - 1) as nat);
        if let Ok((m1, f1)) = stmts(m, e, b, mem, f, ss, (n - 1) as nat) { lemma_stmt(b0, m, e, d, b, m1, f1, ss[n - 1].kind); }
    }
}

proof fn lemma_alloc(b0: Upto, e: EEnv, d: EEnv, m0: Mem, n: nat, al: nat, fill: Seq<AB>)
    requires agree(b0, e, d),
    ensures same_2(b0, m0, heap_alloc(e, m0, n, al, fill), heap_alloc(d, m0, n, al, fill)),
        heap_alloc(e, m0, n, al, fill) matches Ok((m1, _)) ==> m1.objs.len() == m0.objs.len() + 1 && m1.maps == m0.maps,
{
    hide(room);
}

proof fn lemma_heap(b0: Upto, e: EEnv, d: EEnv, mem: Mem, io: Io, l: Leaf, vs: Seq<EV>)
    requires agree(b0, e, d),
    ensures same_l(b0, mem, heap_leaf(e, mem, io, l, vs), heap_leaf(d, mem, io, l, vs)),
{
    hide(ptr_arg); hide(num_arg); hide(block_of); hide(heap_alloc);
    assert forall|p: PV, n: nat, al: nat| #[trigger] block_of(e, mem, p, n, al) == block_of(d, mem, p, n, al) by { reveal(block_of); }
    assert forall|m0: Mem, n: nat, al: nat, fill: Seq<AB>| same_2(b0, m0, #[trigger] heap_alloc(e, m0, n, al, fill), heap_alloc(d, m0, n, al, fill))
        && (heap_alloc(e, m0, n, al, fill) matches Ok((m1, _)) ==> m1.objs.len() == m0.objs.len() + 1 && m1.maps == m0.maps) by { lemma_alloc(b0, e, d, m0, n, al, fill); }
}

proof fn lemma_write_outs(mem: Mem, outs: Seq<(nat, nat)>, ns: Seq<nat>, got: Seq<u8>, k: nat)
    ensures reach(write_outs(mem, outs, ns, got, k)) == reach(mem),
    decreases k,
{
    if !(k == 0 || k > outs.len() || k > ns.len()) { lemma_write_outs(mem, outs, ns, got, (k - 1) as nat); }
}

proof fn lemma_sys(b0: Upto, e: EEnv, d: EEnv, mem: Mem, io: Io, vs: Seq<EV>)
    requires agree(b0, e, d),
    ensures same_l(b0, mem, sys_leaf(e, mem, io, vs), sys_leaf(d, mem, io, vs)),
{
    hide(scall); hide(named); hide(write_outs); hide(delivered); hide(ret_ok); hide(num_arg); hide(map_ok);
    assert forall|outs: Seq<(nat, nat)>, ns: Seq<nat>, got: Seq<u8>, k: nat| reach(#[trigger] write_outs(mem, outs, ns, got, k)) == reach(mem) by { lemma_write_outs(mem, outs, ns, got, k); }
}

/// The leaves on a pointer write in place.
proof fn lemma_ptr_len(m: MirCrate, e: EEnv, mem: Mem, io: Io, l: Leaf, t: Ty, p: PV, vs: Seq<EV>, rt: Ty)
    ensures ptr_leaf(m, e, mem, io, l, t, p, vs, rt) matches LRes::Val(m1, _, _) ==> reach(m1) == reach(mem),
{
    hide(get); hide(set); hide(load); hide(store); hide(swap); hide(copy_mem); hide(cxchg); hide(ptr_arg); hide(num_arg); hide(int_val); hide(raw_eq); hide(ptr_dist); hide(arith_offset);
    assert forall|m0: Mem, pl: Pl, bs: Seq<AB>| (#[trigger] set(m, e, m0, pl, bs)) matches Ok(m1) ==> reach(m1) == reach(m0) by { lemma_set_len(m, e, m0, pl, bs); }
    assert forall|q: PV| (#[trigger] swap(m, e, mem, t, p, q)) matches Ok(m1) ==> reach(m1) == reach(mem) by { reveal(swap); }
    assert forall|a: PV, q: PV, n: nat| (#[trigger] copy_mem(m, e, mem, t, a, q, n, false)) matches Ok(m1) ==> reach(m1) == reach(mem) by { lemma_copy_len(m, e, mem, t, a, q, n, false); }
    assert forall|bs: Seq<AB>, al: nat| (#[trigger] store(e.strict, mem, p, bs, al)) matches Ok(m1) ==> reach(m1) == reach(mem) by { lemma_store_len(e.strict, mem, p, bs, al); }
    assert(cxchg(m, e, mem, t, p, vs[1], vs[2], rt) matches Ok((m1, _)) ==> reach(m1) == reach(mem)) by { reveal(cxchg); }
}

proof fn lemma_leaf(b0: Upto, m: MirCrate, e: EEnv, d: EEnv, mem: Mem, io: Io, l: Leaf, g: Option<GenericArgs>, vs: Seq<EV>, rt: Ty)
    requires agree(b0, e, d),
    ensures same_l(b0, mem, leaf(m, e, mem, io, l, g, vs, rt), leaf(m, d, mem, io, l, g, vs, rt)),
{
    hide(ptr_leaf); hide(heap_leaf); hide(sys_leaf); hide(cmp_mem); hide(int_leaf); hide(dsz); hide(inhabited); hide(norm); hide(ty_arg_in); hide(split_ptr); hide(num_arg); hide(int_val);
    if l is Syscall { lemma_sys(b0, e, d, mem, io, vs); }
    lemma_heap(b0, e, d, mem, io, l, vs);
    if l is Cmp { lemma_cmp(m, e, d, mem, vs[0], vs[1], vs[2]); }
    if let (Some(t), Ok(p)) = (ty_arg(g), ptr_arg(vs[0])) { lemma_ptr_leaf(m, e, d, mem, io, l, t, p, vs, rt); lemma_ptr_len(m, e, mem, io, l, t, p, vs, rt); }
}

// ------------------------------------------------------------------ calls, steps, runs

proof fn lemma_locals(b0: Upto, m: MirCrate, e: EEnv, d: EEnv, mem: Mem, b: Body, args: Seq<Seq<AB>>, n: nat)
    requires agree(b0, e, d),
    ensures same_2(b0, mem, new_locals(m, e, mem, b, args, n), new_locals(m, d, mem, b, args, n)),
    decreases n,
{
    hide(room); hide(init_bytes);
    if n > 0 { lemma_locals(b0, m, e, d, mem, b, args, (n - 1) as nat); }
}

proof fn lemma_enter(b0: Upto, m: MirCrate, e: EEnv, d: EEnv, mem: Mem, j: nat, b: Body, vs: Seq<EV>, dest: Option<Pl>, next: Option<nat>)
    requires agree(b0, e, d),
    ensures same_2(b0, mem, enter(m, e, mem, j, b, vs, dest, next), enter(m, d, mem, j, b, vs, dest, next)),
{
    hide(params); hide(param_bytes); hide(new_locals); hide(args_apart); hide(muts_ok); hide(args_cover);
    assert forall|a: Seq<Seq<AB>>, n: nat| same_2(b0, mem, #[trigger] new_locals(m, e, mem, b, a, n), new_locals(m, d, mem, b, a, n)) by { lemma_locals(b0, m, e, d, mem, b, a, n); }
}

proof fn lemma_call(b0: Upto, m: MirCrate, e: EEnv, d: EEnv, c: Cfg, mem: Mem, f: EFr, t: Tgt, dest: Option<Pl>, next: Option<nat>)
    requires agree(b0, e, d),
    ensures same_s(b0, mem, call(m, e, c, mem, f, t, dest, next), call(m, d, c, mem, f, t, dest, next)),
{
    hide(leaf); hide(leaf_of); hide(panics); hide(enter); hide(set);
    if t.j < m.insts@.len() {
        let x = m.insts@[t.j as int];
        if let Some(l) = leaf_of(x) { lemma_leaf(b0, m, e, d, mem, c.io, l, t.g, t.vs, match dest { Some(d) => d.ty, None => 0 }); }
        if let Some(b) = x.body { lemma_enter(b0, m, e, d, mem, t.j, b, t.vs, dest, next); }
        if let Some(p) = dest {
            assert forall|m1: Mem, bs: Seq<AB>| (#[trigger] set(m, e, m1, p, bs)) == set(m, d, m1, p, bs) && (set(m, e, m1, p, bs) matches Ok(m2) ==> reach(m2) == reach(m1)) by {
                lemma_set(m, e, d, m1, p, bs);
                lemma_set_len(m, e, m1, p, bs);
            }
        }
    }
}

proof fn lemma_ret(b0: Upto, m: MirCrate, e: EEnv, d: EEnv, c: Cfg, b: Body, mem: Mem, f: EFr)
    requires agree(b0, e, d),
    ensures same_s(b0, mem, ret(m, e, c, b, mem, f), ret(m, d, c, b, mem, f)),
{
    hide(get); hide(set); hide(muts_ok); hide(kill_all);
    lemma_kill_all(mem, f.locs, f.locs.len());
    if let Ok(p0) = loc_pl(b, mem, f, 0) {
        lemma_get(m, e, d, mem, p0);
        if let Some(p) = f.dest {
            assert forall|m1: Mem, bs: Seq<AB>| (#[trigger] set(m, e, m1, p, bs)) == set(m, d, m1, p, bs) && (set(m, e, m1, p, bs) matches Ok(m2) ==> reach(m2) == reach(m1)) by {
                lemma_set(m, e, d, m1, p, bs);
                lemma_set_len(m, e, m1, p, bs);
            }
        }
    }
}

proof fn lemma_drop(b0: Upto, m: MirCrate, e: EEnv, d: EEnv, c: Cfg, mem: Mem, f: EFr, pl: Pl, k: nat)
    requires agree(b0, e, d),
    ensures same_s(b0, mem, drop(m, e, c, mem, f, pl, k), drop(m, d, c, mem, f, pl, k)),
{
    hide(call); hide(vt_word); hide(crate::sem::drop_row); hide(crate::sem::inst_idx); hide(enc_pv);
    assert forall|t: Tgt| same_s(b0, mem, #[trigger] call(m, e, c, mem, f, t, None, Some(k)), call(m, d, c, mem, f, t, None, Some(k))) by { lemma_call(b0, m, e, d, c, mem, f, t, None, Some(k)); }
}

proof fn lemma_term(b0: Upto, m: MirCrate, e: EEnv, d: EEnv, c: Cfg, b: Body, mem: Mem, f: EFr, t: TerminatorKind)
    requires agree(b0, e, d),
    ensures same_s(b0, mem, term(m, e, c, b, mem, f, t), term(m, d, c, b, mem, f, t)),
{
    hide(oper); hide(opers); hide(place); hide(ret); hide(drop); hide(call); hide(target_of); hide(int_val); hide(pick);
    match t {
        TerminatorKind::SwitchInt { discr, .. } => lemma_oper(m, e, d, b, mem, f, discr),
        TerminatorKind::Return => lemma_ret(b0, m, e, d, c, b, mem, f),
        TerminatorKind::Drop { place: p, target, .. } => { lemma_place(m, e, d, b, mem, f, p); if let Ok(pl) = place(m, e, b, mem, f, p) { lemma_drop(b0, m, e, d, c, mem, f, pl, target as nat); } },
        TerminatorKind::Call { func, args, destination, target, .. } => {
            lemma_oper(m, e, d, b, mem, f, func);
            lemma_opers(m, e, d, b, mem, f, args@, args@.len());
            lemma_place(m, e, d, b, mem, f, destination);
            if let (Ok(g), Ok(vs), Ok(p)) = (oper(m, e, b, mem, f, func), opers(m, e, b, mem, f, args@, args@.len()), place(m, e, b, mem, f, destination)) {
                lemma_target(m, e, d, mem, g, vs);
                if let Ok(j) = target_of(m, e, mem, g, vs) { lemma_call(b0, m, e, d, c, mem, f, j, Some(p), match target { Some(k) => Some(k as nat), None => None }); }
            }
        },
        TerminatorKind::Assert { cond, .. } => lemma_oper(m, e, d, b, mem, f, cond),
        _ => {},
    }
}

proof fn lemma_step(b0: Upto, m: MirCrate, e: EEnv, d: EEnv, c: Cfg)
    requires agree(b0, e, d),
    ensures same_s(b0, c.mem, step(m, e, c), step(m, d, c)),
{
    hide(stmts); hide(term);
    if c.stk.len() > 0 && c.stk.last().inst < m.insts@.len() {
        let f = c.stk.last();
        if let Some(b) = m.insts@[f.inst as int].body {
            if f.bb < b.blocks@.len() {
                let k = b.blocks@[f.bb as int];
                lemma_stmts(b0, m, e, d, b, c.mem, f, k.statements@, k.statements@.len());
                if let Ok((m1, f1)) = stmts(m, e, b, c.mem, f, k.statements@, k.statements@.len()) { lemma_term(b0, m, e, d, c, b, m1, f1, k.terminator.kind); }
            }
        }
    }
}

proof fn lemma_run(b0: Upto, m: MirCrate, e: EEnv, d: EEnv, c: Cfg, n: nat)
    requires agree(b0, e, d),
    ensures run(m, e, c, n) matches EOut::Ret(_, m1, _) ==> upto(reach(c.mem), reach(m1)) && (upto(reach(m1), b0) ==> run(m, d, c, n) == run(m, e, c, n)),
    decreases n,
{
    hide(step);
    if n > 0 {
        lemma_step(b0, m, e, d, c);
        if let St::Go(c1) = step(m, e, c) { lemma_run(b0, m, e, d, c1, (n - 1) as nat); }
    }
}

/// The globals at the start are the same.
pub proof fn lemma_glob_same(m: MirCrate, e: EEnv, d: EEnv)
    requires fixed(e, d),
    ensures glob_mem(m, e) == glob_mem(m, d),
{
    assert forall|k: nat| #[trigger] glob_obj(m, e, k) == glob_obj(m, d, k) by {
        if let GlobalAlloc::Memory(a) = m.allocs@[k as int].alloc { lemma_abytes(m, e, d, a); }
    }
    assert(glob_mem(m, e).objs =~= glob_mem(m, d).objs);
}

/// **A call that returned asked only below its last memory**: it is the same run in any environment that answers so far as this one.
pub proof fn thm_same(m: MirCrate, e: EEnv, d: EEnv, i: nat, vs: Seq<EV>, mem: Mem, io: Io, n: nat)
    requires eff_run(m, e, i, vs, mem, io, n) matches EOut::Ret(_, m1, _) && agree(reach(m1), e, d),
    ensures eff_run(m, d, i, vs, mem, io, n) == eff_run(m, e, i, vs, mem, io, n), upto(reach(mem), reach(eff_run(m, e, i, vs, mem, io, n)->Ret_1)),
{
    hide(run); hide(enter);
    let b0 = reach(eff_run(m, e, i, vs, mem, io, n)->Ret_1);
    if let Some(b) = m.insts@[i as int].body {
        lemma_enter(b0, m, e, d, mem, i, b, vs, None, None);
        if let Ok((m1, f)) = enter(m, e, mem, i, b, vs, None, None) { lemma_run(b0, m, e, d, Cfg { mem: m1, stk: seq![f], io }, n); }
    }
}

} // verus!

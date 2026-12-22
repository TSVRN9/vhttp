//! **There is an environment with room for a whole run** (`thm_room`): where the calls of a witness's bodies go down a rank (`tame`: no recursion, no heap, no
//! system call), at most `rank` locals are alive at once. Give each object a slot of `2^32` bytes; then one of the first `n + 1` slots is free when `n`
//! objects are alive, and `pick(n)` names it. So `contract_sem::ample` is no hypothesis for such functions.
#[cfg(verus_keep_ghost)]
use crate::look::lemma_find_spec;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{drop_row, find, inst_idx, rigid};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_keep::{self, kept, obj_kept};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_noenv::{self, ne};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ok::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_okp::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_oks::*;
#[allow(unused_imports)]
use crate::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use crate::sem_heap::{apart, BShape, HUSZ};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ slots

pub open spec fn slot() -> nat { 0x1_0000_0000 }

/// No live object starts at slot `i`.
pub open spec fn free_at(sh: Seq<BShape>, i: nat) -> bool { forall|q: int| 0 <= q < sh.len() && (#[trigger] sh[q]).live ==> sh[q].addr != slot() * (i + 1) }

/// The address of a free slot among the first `n + 1`.
pub open spec fn pick(n: nat) -> Place3 { |sh: Seq<BShape>, z: nat, al: nat| Some(slot() * ((choose|i: nat| i <= n && #[trigger] free_at(sh, i)) + 1)) }

/// A size and an alignment that fit a slot.
pub open spec fn small(z: nat, al: nat) -> bool { z <= slot() && al > 0 && slot() % al == 0 }

/// Every live object starts a slot and lies in it.
#[verifier::opaque]
pub open spec fn slots(mem: Mem) -> bool { forall|q: int| 0 <= q < mem.objs.len() && (#[trigger] mem.objs[q]).live ==> mem.objs[q].addr % slot() == 0 && mem.objs[q].size <= slot() }

/// The live objects are the first `n0` and `ids`.
#[verifier::opaque]
pub open spec fn own(mem: Mem, n0: nat, ids: Seq<nat>) -> bool { forall|q: int| 0 <= q < mem.objs.len() && (#[trigger] mem.objs[q]).live ==> q < n0 || ids.contains(q as nat) }

/// The live objects are few enough: one of the first `n + 1` slots is free.
proof fn lemma_free(mem: Mem, n0: nat, ids: Seq<nat>, n: nat)
    requires own(mem, n0, ids), n0 + ids.len() <= n,
    ensures exists|i: nat| i <= n && #[trigger] free_at(mshape(mem), i),
{
    reveal(own);
    let sh = mshape(mem);
    if !exists|i: nat| i <= n && #[trigger] free_at(sh, i) {
        let at = |i: int| choose|q: int| 0 <= q < sh.len() && (#[trigger] sh[q]).live && sh[q].addr == slot() * (i + 1);
        assert forall|i: int| 0 <= i <= n implies 0 <= #[trigger] at(i) < sh.len() && sh[at(i)].live && sh[at(i)].addr == slot() * (i + 1) by { assert(!free_at(sh, i as nat)); }
        let dom = vstd::set_lib::set_int_range(0, n as int + 1);
        vstd::set_lib::lemma_int_range(0, n as int + 1);
        let img = dom.map(at);
        assert forall|a: int, c: int| dom.contains(a) && dom.contains(c) && #[trigger] at(a) == #[trigger] at(c) implies a == c by {}
        vstd::set_lib::lemma_map_size(dom, img, at);
        let old = vstd::set_lib::set_int_range(0, n0 as int);
        vstd::set_lib::lemma_int_range(0, n0 as int);
        let js = ids.map_values(|x: nat| x as int);
        js.lemma_cardinality_of_set();
        let all = old.union(js.to_set());
        vstd::set_lib::lemma_len_union(old, js.to_set());
        assert forall|q: int| img.contains(q) implies all.contains(q) by {
            let i = choose|i: int| dom.contains(i) && at(i) == q;
            assert(mem.objs[q].live);
            if q >= n0 {
                let k = choose|k: int| 0 <= k < ids.len() && ids[k] == q as nat;
                assert(js[k] == q);
            }
        }
        vstd::set_lib::lemma_len_subset(img, all);
    }
}

/// `m1` is `mem` and one new object `id`.
pub open spec fn grew(mem: Mem, m1: Mem, id: nat) -> bool {
    id == mem.objs.len() && m1.objs.len() == id + 1 && forall|q: int| 0 <= q < id ==> #[trigger] m1.objs[q] == mem.objs[q]
}

proof fn lemma_new(mem: Mem, n0: nat, ids: Seq<nat>, n: nat, z: nat, al: nat, bs: Seq<AB>)
    requires slots(mem), own(mem, n0, ids), n0 + ids.len() <= n < 0xffff_fffe, small(z, al), bs.len() == z,
    ensures new_obj(mem, pick(n)(mshape(mem), z, al), z, al, OKind::Stack, bs) matches Ok((id, m1)) && grew(mem, m1, id) && slots(m1),
{
    lemma_free(mem, n0, ids, n);
    let sh = mshape(mem);
    let i = choose|i: nat| i <= n && #[trigger] free_at(sh, i);
    let a = slot() * (i + 1);
    reveal(slots);
    assert(a % al == 0) by {
        let c = slot() / al;
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(slot() as int, al as int);
        assert(a == (c * (i + 1)) * al) by (nonlinear_arith) requires a == slot() * (i + 1), slot() == al * c;
        vstd::arithmetic::div_mod::lemma_mod_multiples_basic((c * (i + 1)) as int, al as int);
    }
    assert(a % slot() == 0);
    assert forall|q: int| 0 <= q < mem.objs.len() && (#[trigger] mem.objs[q]).live && mem.objs[q].size > 0 && z > 0 implies apart(a, z, mem.objs[q].addr, mem.objs[q].size) by {
        assert(sh[q].live);
        assert(sh[q].addr != a);
        assert(mem.objs[q].addr % slot() == 0);
    }
    assert(room(mem, a, z, al));
}

/// The state after some steps that made no object.
proof fn lemma_kept(z: nat, mem: Mem, m1: Mem, n0: nat, ids: Seq<nat>)
    requires slots(mem), own(mem, n0, ids), kept(z, mem, m1), m1.objs.len() == mem.objs.len(),
    ensures slots(m1), own(m1, n0, ids),
{
    reveal(slots);
    reveal(own);
    reveal(kept);
    assert forall|q: int| 0 <= q < m1.objs.len() && (#[trigger] m1.objs[q]).live implies mem.objs[q].live && m1.objs[q].addr == mem.objs[q].addr && m1.objs[q].size == mem.objs[q].size by {
        assert(obj_kept(mem.objs[q], m1.objs[q]));
    }
}

// ------------------------------------------------------------------ statements

/// Every local of `b` fits a slot.
pub open spec fn locals_small(m: MirCrate, b: Body) -> bool { forall|i: int| 0 <= i < b.locals@.len() ==> (szal(m, (#[trigger] b.locals@[i]).ty) matches Some((z, al)) && small(z, al)) }

/// Memory whose live objects are the first `n0`, `rest` and the locals `ls`, and room for as many as there are.
pub open spec fn fits_in(mem: Mem, n0: nat, rest: Seq<nat>, ls: Seq<nat>, n: nat) -> bool { slots(mem) && own(mem, n0, rest + ls) && n0 + rest.len() + ls.len() <= n < 0xffff_fffe }

proof fn lemma_live(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, x: nat, n0: nat, rest: Seq<nat>, n: nat)
    requires e.stack == pick(n), locals_small(m, b), fits_in(mem, n0, rest, f.locs, n),
    ensures ne(live(m, e, b, mem, f, x)), live(m, e, b, mem, f, x) matches Ok((m1, f1)) ==> fits_in(m1, n0, rest, f1.locs, n) && f1.locs.len() == f.locs.len(),
{
    if x < f.locs.len() && x < b.locals@.len() {
        let (z, al) = szal(m, b.locals@[x as int].ty)->Some_0;
        let (m0, old, ids) = (kill(mem, f.locs[x as int]), f.locs[x as int], rest + f.locs);
        assert(slots(m0) && own(m0, n0, ids)) by { reveal(slots); reveal(own); }
        lemma_new(m0, n0, ids, n, z, al, blank(z));
        let (id, m1) = new_obj(m0, pick(n)(mshape(m0), z, al), z, al, OKind::Stack, blank(z))->Ok_0;
        let i1 = rest + f.locs.update(x as int, id);
        assert(own(m1, n0, i1)) by {
            reveal(own);
            assert(i1[rest.len() + x as int] == id);
            assert forall|q: int| 0 <= q < m1.objs.len() && (#[trigger] m1.objs[q]).live implies q < n0 || i1.contains(q as nat) by {
                if q < id {
                    assert(m0.objs[q].live && mem.objs[q].live && q != old);
                    if q >= n0 { let k = choose|k: int| 0 <= k < ids.len() && ids[k] == q as nat; assert(i1[k] == q as nat); }
                }
            }
        }
    }
}

proof fn lemma_stmt(m: MirCrate, w: Wit, e: EEnv, b: Body, mem: Mem, f: EFr, s: StatementKind, n0: nat, rest: Seq<nat>, n: nat)
    requires
        e.stack == pick(n), locals_small(m, b), fits_in(mem, n0, rest, f.locs, n), nd_ok(m, w), minv(m, w, mem), lg(m, b, mem, f.locs), sig_st(m, w, b), stmt_st(m, w, b, s),
    ensures ne(stmt(m, e, b, mem, f, s)), stmt(m, e, b, mem, f, s) matches Ok((m1, f1)) ==> fits_in(m1, n0, rest, f1.locs, n) && f1.locs.len() == f.locs.len(),
{
    if let StatementKind::StorageLive(x) = s { lemma_live(m, e, b, mem, f, x as nat, n0, rest, n); } else {
        sem_eff_noenv::lemma_stmt(m, e, b, mem, f, s);
        assert(sem_eff_keep::own_locs(0, f.locs)) by { reveal(sem_eff_keep::own_locs); }
        sem_eff_keep::lemma_stmt(0, m, e, b, mem, f, s);
        lemma_no_new(m, e, b, mem, f, s);
        if let Ok((m1, f1)) = stmt(m, e, b, mem, f, s) { lemma_kept(0, mem, m1, n0, rest + f.locs); }
    }
}

proof fn lemma_set_len(m: MirCrate, e: EEnv, mem: Mem, pl: Pl, bs: Seq<AB>)
    ensures set(m, e, mem, pl, bs) matches Ok(m1) ==> m1.objs.len() == mem.objs.len(),
{
}

proof fn lemma_copy_len(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, c: CopyNonOverlapping)
    ensures copy_no(m, e, b, mem, f, c) matches Ok(m1) ==> m1.objs.len() == mem.objs.len(),
{
    hide(oper); hide(load);
}

/// Such a statement makes no object and keeps the frame.
proof fn lemma_no_new(m: MirCrate, e: EEnv, b: Body, mem: Mem, f: EFr, s: StatementKind)
    requires !(s is StorageLive),
    ensures stmt(m, e, b, mem, f, s) matches Ok((m1, f1)) ==> m1.objs.len() == mem.objs.len() && f1 == f,
{
    hide(place); hide(rval); hide(oper); hide(load); hide(set_tag); hide(live); hide(set); hide(copy_no);
    assert forall|pl: Pl, bs: Seq<AB>| (#[trigger] set(m, e, mem, pl, bs) matches Ok(m1) ==> m1.objs.len() == mem.objs.len()) by { lemma_set_len(m, e, mem, pl, bs); }
    if let StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) = s { lemma_copy_len(m, e, b, mem, f, c); }
}

proof fn lemma_stmts(m: MirCrate, w: Wit, e: EEnv, b: Body, mem: Mem, f: EFr, ss: Seq<Statement>, k: nat, n0: nat, rest: Seq<nat>, n: nat)
    requires
        e.stack == pick(n), locals_small(m, b), fits_in(mem, n0, rest, f.locs, n), nd_ok(m, w), minv(m, w, mem), lg(m, b, mem, f.locs), sig_st(m, w, b), k <= ss.len(),
        forall|i: int| 0 <= i < ss.len() ==> stmt_st(m, w, b, (#[trigger] ss[i]).kind),
    ensures ne(stmts(m, e, b, mem, f, ss, k)), stmts(m, e, b, mem, f, ss, k) matches Ok((m1, f1)) ==> fits_in(m1, n0, rest, f1.locs, n) && f1.locs.len() == f.locs.len(),
    decreases k,
{
    hide(stmt); hide(stmt_st); hide(fits_in); hide(nd_ok); hide(sig_st); hide(locals_small);
    if k > 0 {
        lemma_stmts(m, w, e, b, mem, f, ss, (k - 1) as nat, n0, rest, n);
        crate::sem_eff_oks::lemma_stmts(m, w, e, b, mem, f, ss, (k - 1) as nat);
        if let Ok((m1, f1)) = stmts(m, e, b, mem, f, ss, (k - 1) as nat) { lemma_stmt(m, w, e, b, m1, f1, ss[k - 1].kind, n0, rest, n); }
    }
}

// ------------------------------------------------------------------ frames

/// The locals of all frames.
pub open spec fn flat(stk: Seq<EFr>) -> Seq<nat>
    decreases stk.len(),
{
    if stk.len() == 0 { seq![] } else { flat(stk.drop_last()) + stk.last().locs }
}

/// How many locals `insts[j]` has.
pub open spec fn nl(m: MirCrate, j: nat) -> nat { body_at(m, j).locals@.len() }

/// `rk`, a bound on the locals alive in a call, leaves each caller room for its own.
pub open spec fn chain(m: MirCrate, rk: spec_fn(nat) -> nat, stk: Seq<EFr>) -> bool {
    &&& forall|i: int| 0 <= i < stk.len() ==> nl(m, (#[trigger] stk[i]).inst) <= rk(stk[i].inst) && stk[i].locs.len() == nl(m, stk[i].inst)
    &&& forall|i: int| 1 <= i < stk.len() ==> rk((#[trigger] stk[i]).inst) + nl(m, stk[i - 1].inst) <= rk(stk[i - 1].inst)
}

proof fn lemma_flat_len(m: MirCrate, rk: spec_fn(nat) -> nat, stk: Seq<EFr>)
    requires chain(m, rk, stk), stk.len() > 0,
    ensures flat(stk).len() + rk(stk.last().inst) <= rk(stk[0].inst) + nl(m, stk.last().inst),
    decreases stk.len(),
{
    let s = stk.drop_last();
    if s.len() > 0 {
        assert forall|i: int| 0 <= i < s.len() implies nl(m, (#[trigger] s[i]).inst) <= rk(s[i].inst) && s[i].locs.len() == nl(m, s[i].inst) by { assert(s[i] == stk[i]); }
        assert forall|i: int| 1 <= i < s.len() implies rk((#[trigger] s[i]).inst) + nl(m, s[i - 1].inst) <= rk(s[i - 1].inst) by { assert(s[i] == stk[i]); }
        lemma_flat_len(m, rk, s);
        assert(rk(stk[stk.len() - 1].inst) + nl(m, stk[stk.len() - 2].inst) <= rk(stk[stk.len() - 2].inst));
    } else { assert(flat(s).len() == 0); }
}

/// **What a run keeps**, beside `ci`.
pub open spec fn few(m: MirCrate, rk: spec_fn(nat) -> nat, n0: nat, n: nat, mem: Mem, stk: Seq<EFr>) -> bool {
    stk.len() > 0 && slots(mem) && own(mem, n0, flat(stk)) && chain(m, rk, stk) && n0 + rk(stk[0].inst) <= n < 0xffff_fffe
}

/// Not for want of an address, and `few` again.
pub open spec fn fg(m: MirCrate, rk: spec_fn(nat) -> nat, n0: nat, n: nat, s: St) -> bool {
    match s { St::Go(c) => few(m, rk, n0, n, c.mem, c.stk), St::Halt(o) => !(o matches EOut::Stop(r, _) && r is Env) }
}

/// The last frame goes to another block.
proof fn lemma_at(m: MirCrate, rk: spec_fn(nat) -> nat, n0: nat, n: nat, c: Cfg, mem: Mem, f: EFr, k: nat)
    requires c.stk.len() > 0, few(m, rk, n0, n, mem, top(c, f)),
    ensures fg(m, rk, n0, n, at(c, mem, f, k)),
{
    let (a, z) = (top(c, f), c.stk.update(c.stk.len() - 1, EFr { bb: k, ..f }));
    assert(a.drop_last() =~= z.drop_last());
    assert(flat(a) == flat(z));
    assert forall|i: int| 0 <= i < z.len() implies nl(m, (#[trigger] z[i]).inst) <= rk(z[i].inst) && z[i].locs.len() == nl(m, z[i].inst) by { assert(a[i].inst == z[i].inst && a[i].locs == z[i].locs); }
    assert forall|i: int| 1 <= i < z.len() implies rk((#[trigger] z[i]).inst) + nl(m, z[i - 1].inst) <= rk(z[i - 1].inst) by { assert(a[i].inst == z[i].inst && a[i - 1].inst == z[i - 1].inst); }
}

proof fn lemma_new_locals(m: MirCrate, e: EEnv, mem: Mem, b: Body, args: Seq<Seq<AB>>, k: nat, n0: nat, ids: Seq<nat>, n: nat)
    requires e.stack == pick(n), locals_small(m, b), slots(mem), own(mem, n0, ids), k <= b.locals@.len(), n0 + ids.len() + b.locals@.len() <= n < 0xffff_fffe,
    ensures ne(new_locals(m, e, mem, b, args, k)), new_locals(m, e, mem, b, args, k) matches Ok((m1, ls)) ==> slots(m1) && own(m1, n0, ids + ls) && ls.len() == k,
    decreases k,
{
    if k == 0 { assert(ids + Seq::<nat>::empty() =~= ids); } else {
        lemma_new_locals(m, e, mem, b, args, (k - 1) as nat, n0, ids, n);
        if let Ok((m1, ls)) = new_locals(m, e, mem, b, args, (k - 1) as nat) {
            let (z, al) = szal(m, b.locals@[k - 1].ty)->Some_0;
            let bs = init_bytes(args, (k - 1) as nat, z);
            if bs.len() == z {
                lemma_new(m1, n0, ids + ls, n, z, al, bs);
                let (id, m2) = new_obj(m1, pick(n)(mshape(m1), z, al), z, al, OKind::Stack, bs)->Ok_0;
                lemma_own_push(m1, m2, id, n0, ids + ls);
                assert((ids + ls).push(id) =~= ids + ls.push(id));
            }
        }
    }
}

proof fn lemma_own_push(mem: Mem, m1: Mem, id: nat, n0: nat, ids: Seq<nat>)
    requires own(mem, n0, ids), grew(mem, m1, id),
    ensures own(m1, n0, ids.push(id)),
{
    reveal(own);
    let js = ids.push(id);
    assert(js[ids.len() as int] == id);
    assert forall|q: int| 0 <= q < m1.objs.len() && (#[trigger] m1.objs[q]).live implies q < n0 || js.contains(q as nat) by {
        if n0 <= q < id { assert(mem.objs[q].live); let k = choose|k: int| 0 <= k < ids.len() && ids[k] == q as nat; assert(js[k] == q as nat); }
    }
}

proof fn lemma_enter(m: MirCrate, e: EEnv, mem: Mem, j: nat, b: Body, vs: Seq<EV>, dest: Option<Pl>, next: Option<nat>, n0: nat, ids: Seq<nat>, n: nat)
    requires e.stack == pick(n), locals_small(m, b), slots(mem), own(mem, n0, ids), n0 + ids.len() + b.locals@.len() <= n < 0xffff_fffe,
    ensures ne(enter(m, e, mem, j, b, vs, dest, next)),
        enter(m, e, mem, j, b, vs, dest, next) matches Ok((m1, f)) ==> slots(m1) && own(m1, n0, ids + f.locs) && f.locs.len() == b.locals@.len() && f.inst == j,
{
    hide(params); hide(param_bytes); hide(new_locals); hide(args_apart); hide(muts_ok); hide(args_cover); hide(muts_of);
    sem_eff_noenv::lemma_params(m, b, vs);
    if let Ok(ps) = params(m, b, vs) {
        sem_eff_noenv::lemma_param_bytes(m, b, ps, ps.len());
        if let Ok(a) = param_bytes(m, b, ps, ps.len()) { lemma_new_locals(m, e, mem, b, a, b.locals@.len(), n0, ids, n); }
    }
}

// ------------------------------------------------------------------ terminators

/// A call from `insts[j]` to `insts[g]` goes down the rank.
pub open spec fn down(m: MirCrate, rk: spec_fn(nat) -> nat, j: nat, g: nat) -> bool { rk(g) + nl(m, j) <= rk(j) }

/// The instance the `calls` row of the type `t` names.
pub open spec fn def_of(m: MirCrate, t: Ty) -> Option<nat> {
    match find(m.calls@, |r: Call| r.fn_ty == t) { Some(k) => match m.calls@[k as int].resolved { Some(id) => inst_idx(m, id), None => None }, None => None }
}

/// The calls of a block are of bodies further down, by name, or are panics.
pub open spec fn tame_term(m: MirCrate, w: Wit, rk: spec_fn(nat) -> nat, b: Body, j: nat, t: TerminatorKind) -> bool {
    match t {
        TerminatorKind::Call { func, target, .. } => oper_st(m, w, b, func) matches Some(f) && (rigid(m, f) matches Some(RigidTy::FnDef(_, _))) && (def_of(m, f) matches Some(g)
            && g < m.insts@.len() && !(m.insts@[g as int].kind is Virtual) && ((panics(m.insts@[g as int]) && target is None) || leaf_of(m.insts@[g as int]) is None && down(m, rk, j, g))),
        TerminatorKind::Drop { place, .. } => place_st(m, w, b, place) matches Some(q) && !(rigid(m, q.ty) matches Some(RigidTy::Dynamic(_, _)))
            && (drop_row(m, q.ty) matches Some(d) && (d.empty || (inst_idx(m, d.glue) matches Some(g) && down(m, rk, j, g)))),
        _ => true,
    }
}

pub open spec fn tame_fn(m: MirCrate, w: Wit, rk: spec_fn(nat) -> nat, j: nat) -> bool {
    &&& nl(m, j) <= rk(j) && locals_small(m, body_at(m, j))
    &&& forall|k: nat| #[trigger] rb(w, j, k) ==> tame_term(m, w, rk, body_at(m, j), j, body_at(m, j).blocks@[k as int].terminator.kind)
}

/// **No body of the witness recurses, allocates or calls the kernel**, by the rank `rk`.
pub open spec fn tame(m: MirCrate, w: Wit, rk: spec_fn(nat) -> nat) -> bool { forall|j: nat| #[trigger] on(w.s@, j) ==> tame_fn(m, w, rk, j) }

proof fn lemma_call(m: MirCrate, w: Wit, rk: spec_fn(nat) -> nat, e: EEnv, n0: nat, n: nat, c: Cfg, mem: Mem, f: EFr, t: Tgt, dest: Option<Pl>, next: Option<nat>)
    requires
        e.stack == pick(n), c.stk.len() > 0, few(m, rk, n0, n, mem, top(c, f)), crate::sem_eff_ok::closed(m, w), tame(m, w, rk), t.j < m.insts@.len(),
        (panics(m.insts@[t.j as int]) && next is None) || on(w.s@, t.j) && down(m, rk, f.inst, t.j),
    ensures fg(m, rk, n0, n, call(m, e, c, mem, f, t, dest, next)),
{
    hide(enter); hide(panics); hide(leaf);
    let x = m.insts@[t.j as int];
    if !(panics(x) && next is None) {
        assert(fn_ok(m, w, t.j));
        assert(tame_fn(m, w, rk, t.j));
        let (b, s0) = (body_at(m, t.j), top(c, f));
        lemma_flat_len(m, rk, s0);
        assert(s0.last() == f);
        lemma_enter(m, e, mem, t.j, b, t.vs, dest, next, n0, flat(s0), n);
        if let Ok((m1, f1)) = enter(m, e, mem, t.j, b, t.vs, dest, next) {
            let s1 = s0.push(f1);
            assert(s1.drop_last() =~= s0);
            assert(s1.last() == f1);
            assert forall|i: int| 0 <= i < s1.len() implies nl(m, (#[trigger] s1[i]).inst) <= rk(s1[i].inst) && s1[i].locs.len() == nl(m, s1[i].inst) by { if i < s0.len() { assert(s1[i] == s0[i]); } }
            assert forall|i: int| 1 <= i < s1.len() implies rk((#[trigger] s1[i]).inst) + nl(m, s1[i - 1].inst) <= rk(s1[i - 1].inst) by {
                assert(s1[i - 1] == s0[i - 1]);
                if i < s0.len() { assert(s1[i] == s0[i]); }
            }
        }
    }
}

proof fn lemma_kill_all(mem: Mem, ids: Seq<nat>, k: nat)
    requires k <= ids.len(),
    ensures
        kill_all(mem, ids, k).objs.len() == mem.objs.len(),
        forall|q: int| 0 <= q < mem.objs.len() ==> (#[trigger] kill_all(mem, ids, k).objs[q]) == (Obj { live: kill_all(mem, ids, k).objs[q].live, ..mem.objs[q] }),
        forall|q: int| 0 <= q < mem.objs.len() && (#[trigger] kill_all(mem, ids, k).objs[q]).live ==> mem.objs[q].live && forall|i: int| 0 <= i < k ==> ids[i] != q as nat,
    decreases k,
{
    if k > 0 { lemma_kill_all(mem, ids, (k - 1) as nat); }
}

/// The locals of the last frame are gone.
proof fn lemma_pop(mem: Mem, n0: nat, rest: Seq<nat>, ls: Seq<nat>)
    requires slots(mem), own(mem, n0, rest + ls),
    ensures slots(kill_all(mem, ls, ls.len())), own(kill_all(mem, ls, ls.len()), n0, rest),
{
    reveal(slots);
    reveal(own);
    lemma_kill_all(mem, ls, ls.len());
    let m1 = kill_all(mem, ls, ls.len());
    assert forall|q: int| 0 <= q < m1.objs.len() && (#[trigger] m1.objs[q]).live implies q < n0 || rest.contains(q as nat) by {
        assert(mem.objs[q].live);
        if q >= n0 { let k = choose|k: int| 0 <= k < (rest + ls).len() && (rest + ls)[k] == q as nat; if k >= rest.len() { assert(ls[k - rest.len()] == q as nat); } else { assert(rest[k] == q as nat); } }
    }
}

/// The result is written to the caller's place.
proof fn lemma_ret_set(m: MirCrate, e: EEnv, n0: nat, m1: Mem, ls: Seq<nat>, d: Pl, bs: Seq<AB>)
    requires slots(m1), own(m1, n0, ls),
    ensures ne(set(m, e, m1, d, bs)), set(m, e, m1, d, bs) matches Ok(m2) ==> slots(m2) && own(m2, n0, ls),
{
    hide(set);
    sem_eff_noenv::lemma_set(m, e, m1, d, bs);
    sem_eff_keep::lemma_set(0, m, e, m1, d, bs);
    if let Ok(m2) = set(m, e, m1, d, bs) { lemma_set_len(m, e, m1, d, bs); lemma_kept(0, m1, m2, n0, ls); }
}

/// `chain` of frames with the same instances and locals, of which there may be fewer.
proof fn lemma_chain_same(m: MirCrate, rk: spec_fn(nat) -> nat, s: Seq<EFr>, z: Seq<EFr>)
    requires chain(m, rk, s), z.len() <= s.len(), forall|i: int| 0 <= i < z.len() ==> (#[trigger] z[i]).inst == s[i].inst && z[i].locs == s[i].locs,
    ensures chain(m, rk, z),
{
    hide(nl);
    assert forall|i: int| 0 <= i < z.len() implies nl(m, (#[trigger] z[i]).inst) <= rk(z[i].inst) && z[i].locs.len() == nl(m, z[i].inst) by { assert(s[i].inst == z[i].inst); }
    assert forall|i: int| 1 <= i < z.len() implies rk((#[trigger] z[i]).inst) + nl(m, z[i - 1].inst) <= rk(z[i - 1].inst) by { assert(s[i].inst == z[i].inst && s[i - 1].inst == z[i - 1].inst); }
}

/// The caller goes on, with its own locals.
proof fn lemma_popped(m: MirCrate, rk: spec_fn(nat) -> nat, n0: nat, n: nat, c: Cfg, f: EFr, mem: Mem, m2: Mem)
    requires c.stk.len() > 1, f.next is Some, few(m, rk, n0, n, mem, top(c, f)), slots(m2) && own(m2, n0, flat(c.stk.drop_last())),
    ensures few(m, rk, n0, n, m2, popped(c, f.next->Some_0)),
{
    hide(chain);
    let (s0, r, z) = (top(c, f), c.stk.drop_last(), popped(c, f.next->Some_0));
    assert(s0.drop_last() =~= r);
    assert(z.drop_last() =~= r.drop_last());
    assert(flat(z) == flat(r));
    lemma_chain_same(m, rk, s0, z);
}

proof fn lemma_ret(m: MirCrate, rk: spec_fn(nat) -> nat, e: EEnv, n0: nat, n: nat, c: Cfg, b: Body, mem: Mem, f: EFr)
    requires c.stk.len() > 0, few(m, rk, n0, n, mem, top(c, f)),
    ensures fg(m, rk, n0, n, ret(m, e, c, b, mem, f)),
{
    hide(get); hide(set); hide(muts_ok); hide(kill_all);
    let (s0, r) = (top(c, f), c.stk.drop_last());
    assert(s0.drop_last() =~= r);
    assert(s0.last() == f);
    let m1 = kill_all(mem, f.locs, f.locs.len());
    lemma_pop(mem, n0, flat(r), f.locs);
    if let Ok(p0) = loc_pl(b, mem, f, 0) { sem_eff_noenv::lemma_get(m, e, mem, p0); }
    assert forall|d: Pl, bs: Seq<AB>| ne(#[trigger] set(m, e, m1, d, bs)) && (set(m, e, m1, d, bs) matches Ok(m2) ==> slots(m2) && own(m2, n0, flat(r))) by { lemma_ret_set(m, e, n0, m1, flat(r), d, bs); }
    if c.stk.len() > 1 && f.next is Some {
        assert forall|m2: Mem| #[trigger] slots(m2) && own(m2, n0, flat(r)) implies few(m, rk, n0, n, m2, popped(c, f.next->Some_0)) by { lemma_popped(m, rk, n0, n, c, f, mem, m2); }
    }
}

/// What a terminator starts from: `few` and `ci` of the frame that runs.
pub open spec fn set_up(m: MirCrate, w: Wit, rk: spec_fn(nat) -> nat, e: EEnv, n0: nat, n: nat, c: Cfg, mem: Mem, f: EFr) -> bool {
    &&& e.stack == pick(n) && c.stk.len() > 0 && few(m, rk, n0, n, mem, top(c, f)) && crate::sem_eff_ok::closed(m, w) && tame(m, w, rk)
    &&& ci(m, w, mem, top(c, f)) && on(w.s@, f.inst) && lg(m, body_at(m, f.inst), mem, f.locs)
}

proof fn lemma_term_call(m: MirCrate, w: Wit, rk: spec_fn(nat) -> nat, e: EEnv, n0: nat, n: nat, c: Cfg, mem: Mem, f: EFr, t: TerminatorKind)
    requires set_up(m, w, rk, e, n0, n, c, mem, f), t is Call, term_st(m, w, body_at(m, f.inst), f.inst, t), tame_term(m, w, rk, body_at(m, f.inst), f.inst, t),
    ensures fg(m, rk, n0, n, term(m, e, c, body_at(m, f.inst), mem, f, t)),
{
    hide(oper); hide(opers); hide(place); hide(call); hide(target_of); hide(few); hide(ci); hide(crate::sem_eff_ok::closed); hide(tame); hide(panics); hide(down);
    let b = body_at(m, f.inst);
    if let TerminatorKind::Call { func, args, destination, target, .. } = t {
        sem_eff_noenv::lemma_oper(m, e, b, mem, f, func);
        sem_eff_noenv::lemma_opers(m, e, b, mem, f, args@, args@.len());
        sem_eff_noenv::lemma_place(m, e, b, mem, f, destination);
        if let (Ok(v), Ok(vs), Ok(d)) = (oper(m, e, b, mem, f, func), opers(m, e, b, mem, f, args@, args@.len()), place(m, e, b, mem, f, destination)) {
            assert(nd_ok(m, w)) by { reveal(crate::sem_eff_ok::closed); }
            assert(minv(m, w, mem)) by { reveal(ci); }
            crate::sem_eff_okr::lemma_oper(m, w, e, b, mem, f, func);
            sem_eff_noenv::lemma_target(m, e, mem, v, vs);
            let g = def_of(m, v.ty)->Some_0;
            if let Ok(tg) = target_of(m, e, mem, v, vs) {
                assert(tg.j == g) by { reveal(target_of); }
                let next = match target { Some(k) => Some(k as nat), None => None };
                lemma_call(m, w, rk, e, n0, n, c, mem, f, tg, Some(d), next);
            }
        }
    }
}

proof fn lemma_term_drop(m: MirCrate, w: Wit, rk: spec_fn(nat) -> nat, e: EEnv, n0: nat, n: nat, c: Cfg, mem: Mem, f: EFr, t: TerminatorKind)
    requires set_up(m, w, rk, e, n0, n, c, mem, f), t is Drop, term_st(m, w, body_at(m, f.inst), f.inst, t), tame_term(m, w, rk, body_at(m, f.inst), f.inst, t),
    ensures fg(m, rk, n0, n, term(m, e, c, body_at(m, f.inst), mem, f, t)),
{
    hide(place); hide(call); hide(few); hide(ci); hide(tame); hide(panics); hide(down);
    let b = body_at(m, f.inst);
    if let TerminatorKind::Drop { place: p, target, .. } = t {
        sem_eff_noenv::lemma_place(m, e, b, mem, f, p);
        assert(minv(m, w, mem)) by { reveal(ci); }
        crate::sem_eff_okp::lemma_place(m, w, e, b, mem, f, p);
        lemma_at(m, rk, n0, n, c, mem, f, target as nat);
        if let Ok(pl) = place(m, e, b, mem, f, p) {
            let d = drop_row(m, pl.ty)->Some_0;
            if !d.empty {
                let g = inst_idx(m, d.glue)->Some_0;
                assert(fn_ok(m, w, g));
                assert forall|vs: Seq<EV>| fg(m, rk, n0, n, #[trigger] call(m, e, c, mem, f, Tgt { j: g, vs, g: None }, None, Some(target as nat))) by {
                    lemma_call(m, w, rk, e, n0, n, c, mem, f, Tgt { j: g, vs, g: None }, None, Some(target as nat));
                }
            }
        }
    }
}

proof fn lemma_term(m: MirCrate, w: Wit, rk: spec_fn(nat) -> nat, e: EEnv, n0: nat, n: nat, c: Cfg, mem: Mem, f: EFr, t: TerminatorKind)
    requires set_up(m, w, rk, e, n0, n, c, mem, f), term_st(m, w, body_at(m, f.inst), f.inst, t), tame_term(m, w, rk, body_at(m, f.inst), f.inst, t),
    ensures fg(m, rk, n0, n, term(m, e, c, body_at(m, f.inst), mem, f, t)),
{
    hide(oper); hide(ret); hide(few); hide(ci); hide(pick); hide(at);
    let b = body_at(m, f.inst);
    match t {
        TerminatorKind::Call { .. } => lemma_term_call(m, w, rk, e, n0, n, c, mem, f, t),
        TerminatorKind::Drop { .. } => lemma_term_drop(m, w, rk, e, n0, n, c, mem, f, t),
        TerminatorKind::Return => lemma_ret(m, rk, e, n0, n, c, b, mem, f),
        TerminatorKind::Goto { target } => lemma_at(m, rk, n0, n, c, mem, f, target as nat),
        TerminatorKind::SwitchInt { discr, targets } => {
            sem_eff_noenv::lemma_oper(m, e, b, mem, f, discr);
            assert forall|k: nat| fg(m, rk, n0, n, #[trigger] at(c, mem, f, k)) by { lemma_at(m, rk, n0, n, c, mem, f, k); }
        },
        TerminatorKind::Assert { cond, target, .. } => {
            sem_eff_noenv::lemma_oper(m, e, b, mem, f, cond);
            lemma_at(m, rk, n0, n, c, mem, f, target as nat);
        },
        _ => {},
    }
}

// ------------------------------------------------------------------ steps and runs

proof fn lemma_step(m: MirCrate, w: Wit, rk: spec_fn(nat) -> nat, e: EEnv, n0: nat, n: nat, c: Cfg)
    requires e.stack == pick(n), crate::sem_eff_ok::closed(m, w), tame(m, w, rk), ci(m, w, c.mem, c.stk), few(m, rk, n0, n, c.mem, c.stk),
    ensures fg(m, rk, n0, n, step(m, e, c)),
{
    hide(stmts); hide(term); hide(term_st); hide(tame_term); hide(stmt_st);
    let f = c.stk.last();
    assert(fok(m, w, c.mem, c.stk[c.stk.len() - 1]));
    assert(fn_ok(m, w, f.inst));
    assert(tame_fn(m, w, rk, f.inst));
    let b = body_at(m, f.inst);
    let k = b.blocks@[f.bb as int];
    assert(block_st(m, w, b, f.inst, k));
    let rest = flat(c.stk.drop_last());
    lemma_flat_len(m, rk, c.stk);
    lemma_stmts(m, w, e, b, c.mem, f, k.statements@, k.statements@.len(), n0, rest, n);
    crate::sem_eff_oks::lemma_stmts(m, w, e, b, c.mem, f, k.statements@, k.statements@.len());
    if let Ok((m1, f1)) = stmts(m, e, b, c.mem, f, k.statements@, k.statements@.len()) {
        let s1 = top(c, f1);
        assert(s1.drop_last() =~= c.stk.drop_last());
        assert(s1.last() == f1);
        lemma_chain_top(m, rk, c, f1);
        assert(few(m, rk, n0, n, m1, s1));
        crate::sem_eff_oks::lemma_ci(m, w, c.mem, c.stk, m1, f1);
        lemma_term(m, w, rk, e, n0, n, c, m1, f1, k.terminator.kind);
    }
}

proof fn lemma_chain_top(m: MirCrate, rk: spec_fn(nat) -> nat, c: Cfg, f: EFr)
    requires c.stk.len() > 0, chain(m, rk, c.stk), f.inst == c.stk.last().inst, f.locs.len() == c.stk.last().locs.len(),
    ensures chain(m, rk, top(c, f)), top(c, f)[0].inst == c.stk[0].inst,
{
    let (a, z) = (c.stk, top(c, f));
    assert forall|i: int| 0 <= i < z.len() implies nl(m, (#[trigger] z[i]).inst) <= rk(z[i].inst) && z[i].locs.len() == nl(m, z[i].inst) by { assert(a[i].inst == z[i].inst && a[i].locs.len() == z[i].locs.len()); }
    assert forall|i: int| 1 <= i < z.len() implies rk((#[trigger] z[i]).inst) + nl(m, z[i - 1].inst) <= rk(z[i - 1].inst) by { assert(a[i].inst == z[i].inst && a[i - 1].inst == z[i - 1].inst); }
}

proof fn lemma_run(m: MirCrate, w: Wit, rk: spec_fn(nat) -> nat, e: EEnv, n0: nat, n: nat, c: Cfg, k: nat)
    requires e.stack == pick(n), crate::sem_eff_ok::closed(m, w), tame(m, w, rk), ci(m, w, c.mem, c.stk), few(m, rk, n0, n, c.mem, c.stk),
    ensures !(run(m, e, c, k) matches EOut::Stop(r, _) && r is Env),
    decreases k,
{
    hide(step); hide(few); hide(ci); hide(tame); hide(crate::sem_eff_ok::closed);
    if k > 0 {
        lemma_step(m, w, rk, e, n0, n, c);
        crate::sem_eff_oks::lemma_step(m, w, e, c);
        if let St::Go(c1) = step(m, e, c) { lemma_run(m, w, rk, e, n0, n, c1, (k - 1) as nat); }
    }
}

/// The first frame.
proof fn lemma_first(m: MirCrate, w: Wit, rk: spec_fn(nat) -> nat, n0: nat, n: nat, m1: Mem, f: EFr)
    requires
        slots(m1), own(m1, n0, Seq::<nat>::empty() + f.locs), f.locs.len() == nl(m, f.inst), nl(m, f.inst) <= rk(f.inst), n0 + rk(f.inst) <= n < 0xffff_fffe,
        minv(m, w, m1), fok(m, w, m1, f),
    ensures few(m, rk, n0, n, m1, seq![f]), ci(m, w, m1, seq![f]),
{
    hide(minv); hide(fok);
    let s = seq![f];
    assert(s.drop_last() =~= Seq::<EFr>::empty());
    assert(flat(s.drop_last()) =~= Seq::<nat>::empty());
    assert(s.last() == f);
    assert(flat(s) == Seq::<nat>::empty() + f.locs);
}

/// **A call of a tame function never lacks an address** in an environment that places locals by `pick(n)`, where `n` counts the objects there are and the
/// rank of the function.
pub proof fn thm_room(m: MirCrate, w: Wit, rk: spec_fn(nat) -> nat, e: EEnv, i: nat, vs: Seq<EV>, mem: Mem, io: Io, n: nat, k: nat)
    requires
        crate::sem_eff_ok::closed(m, w), tame(m, w, rk), on(w.s@, i), minv(m, w, mem), cls(m, w, vs), slots(mem),
        e.stack == pick(n), mem.objs.len() + rk(i) <= n < 0xffff_fffe,
    ensures !(eff_run(m, e, i, vs, mem, io, k) matches EOut::Stop(r, _) && r is Env),
{
    hide(run); hide(enter); hide(crate::sem_eff_ok::closed); hide(tame); hide(minv); hide(cls); hide(sig_st); hide(few); hide(ci); hide(fok); hide(locals_small); hide(nd_ok);
    assert(fn_ok(m, w, i) && nd_ok(m, w)) by { reveal(crate::sem_eff_ok::closed); }
    assert(tame_fn(m, w, rk, i)) by { reveal(tame); }
    let (b, n0) = (body_at(m, i), mem.objs.len());
    assert(own(mem, n0, Seq::<nat>::empty())) by { reveal(own); }
    lemma_enter(m, e, mem, i, b, vs, None, None, n0, Seq::<nat>::empty(), n);
    crate::sem_eff_oks::lemma_enter(m, w, e, mem, i, vs, None, None);
    if let Ok((m1, f)) = enter(m, e, mem, i, b, vs, None, None) {
        lemma_first(m, w, rk, n0, n, m1, f);
        lemma_run(m, w, rk, e, n0, n, Cfg { mem: m1, stk: seq![f], io }, k);
    }
}

} // verus!

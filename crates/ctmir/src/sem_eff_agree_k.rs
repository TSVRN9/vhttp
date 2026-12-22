//! Entering a body, for the proof of `sem_eff_agree`: the callee's frame holds the arguments.
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{entry_local, is_mut_ref, layout, mut_free, rigid, root_val, tfuel, ul_val};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_b::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_c::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_f::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_n::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_o::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_p::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_r::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_s::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::mk_frame;
#[allow(unused_imports)]
use ctcore::sem::{Frame, Loc, Root, Val};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ values without locations

/// A value without locations holds whatever the frame.
pub proof fn lemma_free(m: MirCrate, mem: Mem, am: AMap, am2: AMap, v: Val, t: Ty, bs: Seq<AB>, w: Seq<bool>)
    requires rep(m, mem, am, v, t, bs, w), mut_free(v),
    ensures rep(m, mem, am2, v, t, bs, w),
    decreases v, 0nat,
{
    match v {
        Val::Tup(vs) => {
            if let (Some(ts), Some(os)) = (fld_tys(m, t, 0), rg_offs(m, t, None)) {
                assert forall|i: int| 0 <= i < vs.len() && i < ts.len() implies rep_at(m, mem, am2, #[trigger] vs[i], ts[i], off_at(os, i as nat), bs, w) by {
                    lemma_free_at(m, mem, am, am2, vs[i], ts[i], off_at(os, i as nat), bs, w);
                }
            }
        },
        Val::Adt(k, vs) => {
            if let Some(l) = layout(m, t) {
                if let (Some(ts), Some(os)) = (fld_tys(m, t, k), var_offs(l, k)) {
                    assert forall|i: int| 0 <= i < vs.len() && i < ts.len() implies rep_at(m, mem, am2, #[trigger] vs[i], ts[i], off_at(os, i as nat), bs, w) by {
                        lemma_free_at(m, mem, am, am2, vs[i], ts[i], off_at(os, i as nat), bs, w);
                    }
                }
            }
        },
        Val::Arr(vs) => {
            if crate::sem::vec_elem(m, t) is None {
                if let Some((x, z)) = elem(m, t) {
                    assert forall|i: int| 0 <= i < vs.len() implies rep_at(m, mem, am2, #[trigger] vs[i], x, Some((i * z) as nat), bs, w) by {
                        lemma_free_at(m, mem, am, am2, vs[i], x, Some((i * z) as nat), bs, w);
                    }
                }
            }
        },
        Val::Shr(b) => {
            if all(w) && split_ptr(bs) is Ok {
                let q = rigid(m, t)->Some_0->Ref_1;
                let (p, d) = split_ptr(bs)->Ok_0;
                if let Some(n) = rg_size(m, q, match d { Some(c) => Some(c.addr), None => None }) {
                    if n == 0 { lemma_free(m, mem, am, am2, *b, q, seq![], seq![]); } else {
                        let id = p.prov->Some_0->Obj_id;
                        let t0 = p.prov->Some_0->Obj_since->Some_0;
                        let off = (p.addr - mem.objs[id as int].addr) as nat;
                        if mem.objs[id as int].addr <= p.addr && off + n <= mem.objs[id as int].size {
                            lemma_free(m, mem, am, am2, *b, q, part(mem.objs[id as int].bytes, off, n), mask(mem, id, off, n, t0));
                        }
                    }
                }
            }
        },
        _ => {},
    }
}

proof fn lemma_free_at(m: MirCrate, mem: Mem, am: AMap, am2: AMap, v: Val, t: Ty, o: Option<nat>, bs: Seq<AB>, w: Seq<bool>)
    requires rep_at(m, mem, am, v, t, o, bs, w), mut_free(v),
    ensures rep_at(m, mem, am2, v, t, o, bs, w),
    decreases v, 1nat,
{
    if let (Some(o), Some((n, _))) = (o, szal(m, t)) { if o + n <= bs.len() { lemma_free(m, mem, am, am2, v, t, part(bs, o, n), wpart(w, o, n)); } }
}

/// A slot's value, as a region of memory.
pub proof fn lemma_slot_reg(m: MirCrate, mem: Mem, am: AMap, v: Val, r: Rg)
    requires sized_mem(mem), r.var is None,
    ensures
        slot_rep(m, mem, am, v, r) <==> cell(m, mem, am, v, r),
{
    if r.id < mem.objs.len() {
        let n = size0(m, r);
        if r.off + n <= mem.objs[r.id as int].size { lemma_yes(mem.objs[r.id as int].bytes.len(), r.off, n); }
    }
}

// ------------------------------------------------------------------ the new locals

/// `mem2` is `mem` and new objects.
pub open spec fn extends(mem: Mem, mem2: Mem) -> bool {
    mem2.log == mem.log && mem.objs.len() <= mem2.objs.len() && forall|k: int| 0 <= k < mem.objs.len() ==> #[trigger] mem2.objs[k] == mem.objs[k]
}

pub proof fn lemma_new_locals(m: MirCrate, e: EEnv, mem: Mem, b: Body, args: Seq<Seq<AB>>, n: nat)
    requires new_locals(m, e, mem, b, args, n) is Ok, mem_ok(m, e, mem),
    ensures
        ({
            let (m1, ls) = new_locals(m, e, mem, b, args, n)->Ok_0;
            &&& extends(mem, m1) && m1.objs.len() == mem.objs.len() + n && mem_ok(m, e, m1) && ls.len() == n && n <= b.locals@.len()
            &&& forall|k: int| 0 <= k < n ==> #[trigger] ls[k] == mem.objs.len() + k && (szal(m, b.locals@[k].ty) matches Some((z, _)) && m1.objs[ls[k] as int].bytes == init_bytes(args, k as nat, z)
                && m1.objs[ls[k] as int].bytes.len() == z)
        }),
    decreases n,
{
    if n > 0 {
        lemma_new_locals(m, e, mem, b, args, (n - 1) as nat);
        let (m0, l0) = new_locals(m, e, mem, b, args, (n - 1) as nat)->Ok_0;
        let (m1, ls) = new_locals(m, e, mem, b, args, n)->Ok_0;
        assert forall|k: int| 0 <= k < n implies #[trigger] ls[k] == mem.objs.len() + k && (szal(m, b.locals@[k].ty) matches Some((z, _)) && m1.objs[ls[k] as int].bytes == init_bytes(args, k as nat, z)
            && m1.objs[ls[k] as int].bytes.len() == z) by {
            if k < n - 1 { assert(l0[k] == ls[k]); assert(m1.objs[l0[k] as int] == m0.objs[l0[k] as int]); }
        }
    }
}

pub proof fn lemma_param_bytes(m: MirCrate, b: Body, vs: Seq<EV>, n: nat)
    requires param_bytes(m, b, vs, n) is Ok,
    ensures
        n <= vs.len(), param_bytes(m, b, vs, n)->Ok_0.len() == n,
        forall|i: int| 0 <= i < n ==> tnorm(m, b.locals@[i + 1].ty, vs[i].bs) == Ok::<Seq<AB>, Er>(#[trigger] param_bytes(m, b, vs, n)->Ok_0[i]),
    decreases n,
{
    if n > 0 { lemma_param_bytes(m, b, vs, (n - 1) as nat); }
}

// ------------------------------------------------------------------ the callee's frame

/// The arguments of an entry: the bytes `us` hold `args`, and the slots `slots` are at `rs`.
pub open spec fn args_in(m: MirCrate, mem: Mem, b: Body, us: Seq<EV>, args: Seq<Val>, slots: Seq<Val>, rs: Seq<Option<Rg>>) -> bool {
    &&& us.len() == b.arg_count && args.len() == b.arg_count && slots.len() == b.arg_count && rs.len() == b.arg_count && b.arg_count < b.locals@.len()
    &&& us.len() <= 1 || forall|j: int| 0 <= j < us.len() ==> (#[trigger] us[j]).ty == b.locals@[j + 1].ty
    &&& forall|j: int| 0 <= j < us.len() ==> arg_in(m, mem, (#[trigger] us[j]).bs, b.locals@[j + 1].ty, args[j], slots[j], rs[j])
}

/// The size a pointer's metadata gives is the region's.
pub proof fn lemma_seen_size(m: MirCrate, mem: Mem, r: Rg, q: Ty, d: Option<PV>)
    requires seen_at(m, r, q, d), lay_ok(m), dsz(m, mem, q, d, tfuel(m)) is Ok,
    ensures rg_size(m, r.ty, r.len) == Some(dsz(m, mem, q, d, tfuel(m))->Ok_0.0),
{
    lemma_dsz(m, mem, q, d);
    if arr_len(m, r.ty) is Some { assert(rigid(m, r.ty) is Some && layout(m, r.ty) is Some); assert(arr_ok(m, r.ty)); }
}

/// Two `&mut` arguments' regions do not meet.
pub proof fn lemma_args_far(m: MirCrate, e: EEnv, mem: Mem, b: Body, us: Seq<EV>, args: Seq<Val>, slots: Seq<Val>, rs: Seq<Option<Rg>>, i: int, j: int)
    requires
        args_in(m, mem, b, us, args, slots, rs), lay_ok(m), args_apart(m, mem, us), args_cover(m, mem, b, us), 0 <= i < j < us.len(), rs[i] is Some, rs[j] is Some,
    ensures far(m, rs[i]->Some_0, rs[j]->Some_0),
{
    let (ti, tj) = (b.locals@[i + 1].ty, b.locals@[j + 1].ty);
    let (r, s) = (rs[i]->Some_0, rs[j]->Some_0);
    assert(arg_in(m, mem, us[i].bs, ti, args[i], slots[i], rs[i]) && arg_in(m, mem, us[j].bs, tj, args[j], slots[j], rs[j]));
    assert(us[i].ty == ti && us[j].ty == tj);
    let (p, d) = split_ptr(us[i].bs)->Ok_0;
    let (p2, d2) = split_ptr(us[j].bs)->Ok_0;
    assert(covers(m, mem, pointee(m, ti)->Some_0, p, d) && covers(m, mem, pointee(m, tj)->Some_0, p2, d2));
    lemma_seen_size(m, mem, r, pointee(m, ti)->Some_0, d);
    lemma_seen_size(m, mem, s, pointee(m, tj)->Some_0, d2);
    assert(mut_range(m, mem, us[i]) == Some((p.addr, size0(m, r))));
    assert(mut_range(m, mem, us[j]) == Some((p2.addr, size0(m, s))));
}

/// The callee's regions.
pub open spec fn callee_am(b: Body, ls: Seq<nat>, rs: Seq<Option<Rg>>) -> AMap { AMap { locals: Seq::new(b.locals@.len(), |k: int| lrg(ls[k], b.locals@[k].ty)), slots: rs } }

pub open spec fn callee_fr(m: MirCrate, b: Body, args: Seq<Val>, slots: Seq<Val>) -> Frame { mk_frame(Seq::new(b.locals@.len(), |k: int| entry_local(m, b, args, k)), slots) }

/// A `&mut` argument, `bs` of `x`, in the callee's local.
proof fn lemma_entry_mut(m: MirCrate, mem: Mem, m1: Mem, t: Ty, x: Seq<AB>, bs: Seq<AB>, a: Val, slot: Val, j: nat, am: AMap)
    requires is_mut_ref(m, t), arg_in(m, mem, x, t, a, slot, am.slots[j as int]), j < am.slots.len(), tnorm(m, t, x) == Ok::<Seq<AB>, Er>(bs), extends(mem, m1), lay_ok(m), sized_mem(mem),
    ensures rep(m, m1, am, Val::Mut(Loc { root: Root::Slot(j), path: seq![] }), t, bs, yes(bs.len())),
{
    lemma_norm_len(m, t, x, tfuel(m));
    lemma_norm_ref(m, t, x, tfuel(m));
    let l = Loc { root: Root::Slot(j), path: seq![] };
    assert(loc_at(m, am, l) == am.slots[j as int]);
    assert(m1.objs[am.slots[j as int]->Some_0.id as int] == mem.objs[am.slots[j as int]->Some_0.id as int]);
}

/// Any other.
proof fn lemma_entry_val(m: MirCrate, mem: Mem, m1: Mem, t: Ty, x: Seq<AB>, bs: Seq<AB>, a: Val, slot: Val, r: Option<Rg>, am: AMap)
    requires !is_mut_ref(m, t), arg_in(m, mem, x, t, a, slot, r), tnorm(m, t, x) == Ok::<Seq<AB>, Er>(bs), extends(mem, m1), lay_ok(m), sized_mem(mem),
    ensures rep(m, m1, am, a, t, bs, yes(bs.len())),
{
    lemma_norm_len(m, t, x, tfuel(m));
    lemma_norm_rep(m, mem, am0(), a, t, x, tfuel(m));
    lemma_grows_push(mem, m1);
    lemma_rep_mono(m, mem, am0(), m1, am, a, t, bs, yes(bs.len()), bs, yes(bs.len()));
}

/// What a local holds at entry.
proof fn lemma_entry_local(m: MirCrate, e: EEnv, mem: Mem, m1: Mem, b: Body, us: Seq<EV>, args: Seq<Val>, slots: Seq<Val>, rs: Seq<Option<Rg>>, am: AMap, k: int, z: nat, bs: Seq<AB>)
    requires
        args_in(m, mem, b, us, args, slots, rs), lay_ok(m), sized_mem(mem), extends(mem, m1), am.slots == rs, 0 <= k < b.locals@.len(), param_bytes(m, b, us, us.len()) is Ok,
        bs == init_bytes(param_bytes(m, b, us, us.len())->Ok_0, k as nat, z),
    ensures rep(m, m1, am, entry_local(m, b, args, k), b.locals@[k].ty, bs, yes(bs.len())),
{
    let t = b.locals@[k].ty;
    if 1 <= k <= us.len() {
        lemma_param_bytes(m, b, us, us.len());
        let j = k - 1;
        let x = us[j].bs;
        assert(param_bytes(m, b, us, us.len())->Ok_0[j] == bs);
        assert(tnorm(m, b.locals@[j + 1].ty, x) == Ok::<Seq<AB>, Er>(bs));
        assert(arg_in(m, mem, us[j].bs, b.locals@[j + 1].ty, args[j], slots[j], rs[j]));
        if is_mut_ref(m, t) { lemma_entry_mut(m, mem, m1, t, x, bs, args[j], slots[j], j as nat, am); } else { lemma_entry_val(m, mem, m1, t, x, bs, args[j], slots[j], rs[j], am); }
    } else { lemma_ul(m, m1, am, t, bs, yes(bs.len())); }
}

/// **The callee's frame at its entry.**
pub proof fn lemma_enter(
    m: MirCrate, e: EEnv, mem: Mem, j: nat, b: Body, us: Seq<EV>, dest: Option<Pl>, next: Option<nat>, args: Seq<Val>, slots: Seq<Val>, rs: Seq<Option<Rg>>,
) -> (am: AMap)
    requires
        mem_ok(m, e, mem), lay_ok(m), const_mem(m), e.strict, b.spread_arg is None, args_in(m, mem, b, us, args, slots, rs), enter(m, e, mem, j, b, us, dest, next) is Ok,
    ensures
        ({
            let (m1, f1) = enter(m, e, mem, j, b, us, dest, next)->Ok_0;
            ctx(m, e, m1, b, f1, am, callee_fr(m, b, args, slots), mem.objs.len()) && am.slots == rs && extends(mem, m1)
                && f1 == (EFr { inst: j, bb: 0, locs: f1.locs, muts: muts_of(m, b, us), dest, next })
        }),
{
    let lo = mem.objs.len();
    let ps = param_bytes(m, b, us, us.len())->Ok_0;
    let (m1, ls) = new_locals(m, e, mem, b, ps, b.locals@.len())->Ok_0;
    let f1 = enter(m, e, mem, j, b, us, dest, next)->Ok_0.1;
    let am = callee_am(b, ls, rs);
    let fr = callee_fr(m, b, args, slots);
    lemma_new_locals(m, e, mem, b, ps, b.locals@.len());
    assert(sized_mem(mem) && sized_mem(m1));
    assert(shape(m, e, m1, b, f1, am, fr, lo)) by {
        assert forall|k: int| 0 <= k < am.slots.len() implies ((#[trigger] am.slots[k]) matches Some(q) ==> q.id < lo) by { assert(arg_in(m, mem, us[k].bs, b.locals@[k + 1].ty, args[k], slots[k], rs[k])); }
        assert forall|i: int, k: int| 0 <= i < k < am.slots.len() && (#[trigger] am.slots[i]) is Some && (#[trigger] am.slots[k]) is Some implies far(m, am.slots[i]->Some_0, am.slots[k]->Some_0) by {
            lemma_args_far(m, e, mem, b, us, args, slots, rs, i, k);
        }
    }
    assert forall|r: Root| (#[trigger] root_at(am, r)) is Some implies cell(m, m1, am, root_val(fr, r)->Some_0, root_at(am, r)->Some_0) by {
        let q = root_at(am, r)->Some_0;
        match r {
            Root::Local(x) => {
                let bs = m1.objs[ls[x as int] as int].bytes;
                let (z, _) = szal(m, b.locals@[x as int].ty)->Some_0;
                lemma_entry_local(m, e, mem, m1, b, us, args, slots, rs, am, x as int, z, bs);
                lemma_part_all(bs);
                lemma_yes(bs.len(), 0, bs.len());
            },
            Root::Slot(x) => {
                let y = x as int;
                assert(arg_in(m, mem, us[y].bs, b.locals@[y + 1].ty, args[y], slots[y], rs[y]));
                lemma_slot_reg(m, mem, am0(), slots[y], q);
                lemma_cell_mono(m, mem, am0(), m1, am, slots[y], q);
            },
        }
    }
    am
}

/// A cell in memory that only grew.
pub proof fn lemma_cell_mono(m: MirCrate, mem: Mem, am: AMap, m1: Mem, am1: AMap, v: Val, q: Rg)
    requires cell(m, mem, am, v, q), grows(mem, m1), am_grows(m1, am, am1), sized_mem(mem), m1.objs[q.id as int].bytes == mem.objs[q.id as int].bytes,
    ensures cell(m, m1, am1, v, q),
{
    let n = size0(m, q);
    let bs = mem.objs[q.id as int].bytes;
    let w = yes(bs.len());
    lemma_rep_mono(m, mem, am, m1, am1, v, q.ty, part(bs, q.off, n), wpart(w, q.off, n), part(bs, q.off, n), wpart(w, q.off, n));
}

} // verus!

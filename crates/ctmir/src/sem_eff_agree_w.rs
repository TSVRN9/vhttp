//! Around a call, for the proof of `sem_eff_agree`: the arguments a caller passes, and what a return leaves it.
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{arg_ok, args_ok, call_slots, is_mut_ref, layout, load as vload, mut_free, return_to, rigid, root_val, store as vstore, tfuel, write_back};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_b::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_f::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_k::*;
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
use crate::sem_eff_agree_v::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::write_at;
#[allow(unused_imports)]
use ctcore::sem::{Frame, Loc, Root, Val};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ the arguments

/// Where the caller's `&mut` arguments point.
pub open spec fn rgs(m: MirCrate, am: AMap, cb: Body, vs: Seq<Val>) -> Seq<Option<Rg>> {
    Seq::new(vs.len(), |j: int| if is_mut_ref(m, cb.locals@[j + 1].ty) { loc_at(m, am, vs[j]->Mut_0) } else { None })
}

/// `&mut` argument `j` is a place of the caller's whose enums hold their variants in `mem`.
pub open spec fn arg_at(m: MirCrate, mem: Mem, am: AMap, v: Val) -> bool {
    v is Mut && (loc_at(m, am, v->Mut_0) matches Some(r) && r.var is None && gd_ok(m, mem, rg_pv(mem, r)) && rg_size(m, r.ty, r.len) is Some)
}

pub open spec fn args_at(m: MirCrate, mem: Mem, am: AMap, cb: Body, vs: Seq<Val>) -> bool {
    forall|j: int| 0 <= j < vs.len() && is_mut_ref(m, (#[trigger] cb.locals@[j + 1]).ty) ==> arg_at(m, mem, am, vs[j])
}

proof fn lemma_call_arg(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, cb: Body, us: Seq<EV>, vs: Seq<Val>, j: int)
    requires
        ctx(m, e, mem, b, f, am, fr, lo), args_ok(m, cb, fr, vs), us.len() == vs.len(), 0 <= j < us.len(), rep(m, mem, am, vs[j], cb.locals@[j + 1].ty, us[j].bs, yes(us[j].bs.len())),
        param_bytes(m, cb, us, us.len()) is Ok, muts_ok(m, mem, muts_of(m, cb, us)), args_cover(m, mem, cb, us),
    ensures
        arg_in(m, mem, us[j].bs, cb.locals@[j + 1].ty, vs[j], call_slots(m, cb, fr, vs)[j], rgs(m, am, cb, vs)[j]),
        is_mut_ref(m, cb.locals@[j + 1].ty) ==> arg_at(m, mem, am, vs[j]),
{
    let t = cb.locals@[j + 1].ty;
    let bs = us[j].bs;
    assert(arg_ok(m, cb, fr, vs, j));
    if is_mut_ref(m, t) {
        lemma_param_bytes(m, cb, us, us.len());
        assert(tnorm(m, cb.locals@[j + 1].ty, us[j].bs) == Ok::<Seq<AB>, Er>(param_bytes(m, cb, us, us.len())->Ok_0[j]));
        lemma_norm_ref(m, t, bs, tfuel(m));
        lemma_yes(bs.len(), 0, 0);
        let (p, d) = split_ptr(bs)->Ok_0;
        let q = pointee(m, t)->Some_0;
        assert(muts_of(m, cb, us)[j] == Some(p));
        assert(gd_ok(m, mem, p));
        assert(covers(m, mem, q, p, d));
        let l = vs[j]->Mut_0;
        let r = loc_at(m, am, l)->Some_0;
        assert(p == rg_pv(mem, r));
        lemma_seen_size(m, mem, r, q, d);
        lemma_loc_val(m, e, mem, b, f, am, fr, lo, l);
        let x = vload(fr, l)->Some_0;
        let n = size0(m, r);
        assert(cell(m, mem, am, x, r));
        lemma_frel_ok(m, e, mem, b, f, am, fr, lo);
        lemma_slot_reg(m, mem, am, x, r);
        lemma_free(m, mem, am, am0(), x, r.ty, part(mem.objs[r.id as int].bytes, r.off, n), yes(n));
    } else {
        lemma_free(m, mem, am, am0(), vs[j], t, bs, yes(bs.len()));
    }
}

/// **The arguments a caller passes are those an entry expects.**
pub proof fn lemma_call_args(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, cb: Body, us: Seq<EV>, vs: Seq<Val>, i: nat, dest: Option<Pl>, next: Option<nat>)
    requires
        ctx(m, e, mem, b, f, am, fr, lo), args_ok(m, cb, fr, vs), us.len() == vs.len(), cb.spread_arg is None,
        us.len() <= 1 || forall|j: int| 0 <= j < us.len() ==> (#[trigger] us[j]).ty == cb.locals@[j + 1].ty,
        forall|j: int| 0 <= j < us.len() ==> rep(m, mem, am, vs[j], cb.locals@[j + 1].ty, (#[trigger] us[j]).bs, yes(us[j].bs.len())),
        enter(m, e, mem, i, cb, us, dest, next) is Ok,
    ensures args_in(m, mem, cb, us, vs, call_slots(m, cb, fr, vs), rgs(m, am, cb, vs)), args_at(m, mem, am, cb, vs),
{
    assert forall|j: int| 0 <= j < us.len() implies arg_in(m, mem, (#[trigger] us[j]).bs, cb.locals@[j + 1].ty, vs[j], call_slots(m, cb, fr, vs)[j], rgs(m, am, cb, vs)[j]) by {
        lemma_call_arg(m, e, mem, b, f, am, fr, lo, cb, us, vs, j);
    }
    assert forall|j: int| 0 <= j < vs.len() && is_mut_ref(m, (#[trigger] cb.locals@[j + 1]).ty) implies arg_at(m, mem, am, vs[j]) by {
        assert(us[j].bs.len() >= 0);
        lemma_call_arg(m, e, mem, b, f, am, fr, lo, cb, us, vs, j);
    }
}

// ------------------------------------------------------------------ the locals die

pub proof fn lemma_kill_all(m: MirCrate, e: EEnv, mem: Mem, ids: Seq<nat>, n: nat, lo: nat)
    requires mem_ok(m, e, mem), m.allocs@.len() <= lo, forall|k: int| 0 <= k < ids.len() ==> lo <= #[trigger] ids[k], n <= ids.len(),
    ensures
        ({
            let m2 = kill_all(mem, ids, n);
            &&& grows(mem, m2) && mem_ok(m, e, m2) && m2.objs.len() == mem.objs.len()
            &&& forall|k: int| 0 <= k < mem.objs.len() ==> (#[trigger] m2.objs[k]).bytes == mem.objs[k].bytes
            &&& forall|k: int| 0 <= k < lo && k < mem.objs.len() ==> #[trigger] m2.objs[k] == mem.objs[k]
        }),
    decreases n,
{
    if n == 0 { lemma_grows_refl(mem); } else {
        lemma_kill_all(m, e, mem, ids, (n - 1) as nat, lo);
        let a = kill_all(mem, ids, (n - 1) as nat);
        let c = kill(a, ids[n - 1]);
        assert(grows(a, c));
        lemma_grows_trans(mem, a, c);
    }
}

// ------------------------------------------------------------------ writing the slots back

/// All bytes but those of the slots from the `n`-th on.
pub open spec fn rest(m: MirCrate, mem: Mem, rs: Seq<Option<Rg>>, n: nat) -> Ws {
    |id: nat| Seq::new(mem.objs[id as int].bytes.len(), |i: int| !in_slot(m, rs.skip(n as int), id, i))
}

proof fn lemma_rest(m: MirCrate, rs: Seq<Option<Rg>>, n: nat, id: nat, i: int)
    requires n < rs.len(),
    ensures in_slot(m, rs.skip(n as int), id, i) <==> (rs[n as int] is Some && within(m, rs[n as int]->Some_0, id, i)) || in_slot(m, rs.skip((n + 1) as int), id, i),
{
    let (a, c) = (rs.skip(n as int), rs.skip((n + 1) as int));
    if in_slot(m, a, id, i) {
        let j = choose|j: int| 0 <= j < a.len() && (#[trigger] a[j]) is Some && within(m, a[j]->Some_0, id, i);
        if j > 0 { assert(c[j - 1] == a[j]); }
    }
    if in_slot(m, c, id, i) {
        let j = choose|j: int| 0 <= j < c.len() && (#[trigger] c[j]) is Some && within(m, c[j]->Some_0, id, i);
        assert(a[j + 1] == c[j]);
    }
    if rs[n as int] is Some && within(m, rs[n as int]->Some_0, id, i) { assert(a[0] == rs[n as int]); }
}

/// The caller's paths to the slots, and what the slots hold now.
pub open spec fn wb_ok(m: MirCrate, mem: Mem, am: AMap, cb: Body, fr: Frame, vs: Seq<Val>, cs: Seq<Val>) -> bool {
    forall|j: int| 0 <= j < vs.len() && is_mut_ref(m, (#[trigger] cb.locals@[j + 1]).ty) ==> arg_at(m, mem, am, vs[j])
        && cell(m, mem, am, cs[j], loc_at(m, am, vs[j]->Mut_0)->Some_0) && root_val(fr, vs[j]->Mut_0.root) is Some && vpath(root_val(fr, vs[j]->Mut_0.root)->Some_0, vs[j]->Mut_0.path)
}

/// The guards of an argument, those of its root left out.
proof fn lemma_arg_gds(m: MirCrate, mem: Mem, am: AMap, v: Val)
    requires arg_at(m, mem, am, v),
    ensures ({ let r = loc_at(m, am, v->Mut_0)->Some_0; r.id < mem.objs.len() && gds(m, r, root_at(am, v->Mut_0.root)->Some_0.gd.len(), mem.objs[r.id as int].bytes) }),
{
    let l = v->Mut_0;
    lemma_path_gd(m, root_at(am, l.root)->Some_0, l.path, l.path.len());
    lemma_gds(m, mem, loc_at(m, am, l)->Some_0, root_at(am, l.root)->Some_0.gd.len());
}

/// A store to one slot keeps the path to another.
proof fn lemma_wb_path(m: MirCrate, mem: Mem, am: AMap, fr: Frame, a: Val, x: Val, c: Val)
    requires
        lay_ok(m), arg_at(m, mem, am, a), arg_at(m, mem, am, c), cell(m, mem, am, x, loc_at(m, am, a->Mut_0)->Some_0),
        root_val(fr, a->Mut_0.root) is Some, vpath(root_val(fr, a->Mut_0.root)->Some_0, a->Mut_0.path),
        root_val(fr, c->Mut_0.root) is Some, vpath(root_val(fr, c->Mut_0.root)->Some_0, c->Mut_0.path),
    ensures
        ({
            let f2 = vstore(fr, a->Mut_0, x)->Some_0;
            vstore(fr, a->Mut_0, x) is Some && root_val(f2, c->Mut_0.root) is Some && vpath(root_val(f2, c->Mut_0.root)->Some_0, c->Mut_0.path)
        }),
{
    let (l, k) = (a->Mut_0, c->Mut_0);
    if l.root == k.root {
        let r = loc_at(m, am, l)->Some_0;
        let r0 = root_at(am, l.root)->Some_0;
        let bs = mem.objs[r.id as int].bytes;
        lemma_arg_gds(m, mem, am, a);
        lemma_arg_gds(m, mem, am, c);
        lemma_path_gd(m, r0, l.path, l.path.len());
        lemma_path_gd(m, r0, k.path, k.path.len());
        lemma_vpath_put(m, mem, am, root_val(fr, l.root)->Some_0, r0, bs, yes(bs.len()), l.path, x, k.path);
    }
}

pub proof fn lemma_wb(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, cb: Body, vs: Seq<Val>, cs: Seq<Val>, n: nat)
    requires
        frelw(m, e, mem, b, f, am, fr, lo, rest(m, mem, rgs(m, am, cb, vs), 0)), lay_ok(m), wb_ok(m, mem, am, cb, fr, vs, cs), write_back(m, cb, fr, vs, cs, n) is Some,
    ensures
        n <= vs.len(), frelw(m, e, mem, b, f, am, write_back(m, cb, fr, vs, cs, n)->Some_0, lo, rest(m, mem, rgs(m, am, cb, vs), n)),
        wb_ok(m, mem, am, cb, write_back(m, cb, fr, vs, cs, n)->Some_0, vs, cs),
    decreases n,
{
    hide(frelw); hide(lay_ok); hide(cell); hide(arg_at); hide(vpath); hide(vstore); hide(root_val);
    if n > 0 {
        let k = (n - 1) as nat;
        lemma_wb(m, e, mem, b, f, am, fr, lo, cb, vs, cs, k);
        let f1 = write_back(m, cb, fr, vs, cs, k)->Some_0;
        let f2 = write_back(m, cb, fr, vs, cs, n)->Some_0;
        let rs = rgs(m, am, cb, vs);
        assert(cb.locals@[(k + 1) as int] == cb.locals@[n as int]);
        if is_mut_ref(m, cb.locals@[n as int].ty) {
            lemma_wb1(m, e, mem, b, f, am, f1, lo, vs[k as int], cs[k as int], rs, k);
            assert forall|j: int| 0 <= j < vs.len() && is_mut_ref(m, (#[trigger] cb.locals@[j + 1]).ty) implies arg_at(m, mem, am, vs[j])
                && cell(m, mem, am, cs[j], loc_at(m, am, vs[j]->Mut_0)->Some_0) && root_val(f2, vs[j]->Mut_0.root) is Some && vpath(root_val(f2, vs[j]->Mut_0.root)->Some_0, vs[j]->Mut_0.path) by {
                lemma_wb_path(m, mem, am, f1, vs[k as int], cs[k as int], vs[j]);
            }
        } else {
            assert(rs[k as int] is None);
            assert forall|id: nat| #[trigger] rest(m, mem, rs, k)(id) == rest(m, mem, rs, n)(id) by {
                assert forall|i: int| in_slot(m, rs.skip(k as int), id, i) == in_slot(m, rs.skip(n as int), id, i) by { lemma_rest(m, rs, k, id, i); }
                assert(rest(m, mem, rs, k)(id) =~= rest(m, mem, rs, n)(id));
            }
            lemma_ws_eq(m, e, mem, b, f, am, f1, lo, rest(m, mem, rs, k), rest(m, mem, rs, n));
        }
    }
}

proof fn lemma_ws_eq(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, w1: Ws, w2: Ws)
    requires frelw(m, e, mem, b, f, am, fr, lo, w1), forall|id: nat| #[trigger] w1(id) == w2(id),
    ensures frelw(m, e, mem, b, f, am, fr, lo, w2),
{
    assert forall|r: Root| (#[trigger] root_at(am, r)) is Some implies cellw(m, mem, am, root_val(fr, r)->Some_0, root_at(am, r)->Some_0, w2) by {
        let q = root_at(am, r)->Some_0;
        assert(cellw(m, mem, am, root_val(fr, r)->Some_0, q, w1));
        assert(w1(q.id) == w2(q.id));
    }
    assert forall|id: nat| id < mem.objs.len() implies (#[trigger] w2(id)).len() == mem.objs[id as int].bytes.len() by { assert(w1(id) == w2(id)); }
}

/// A cell, where fewer bytes are known.
proof fn lemma_cell_mask(m: MirCrate, mem: Mem, am: AMap, v: Val, r: Rg, w: Seq<bool>)
    requires cell(m, mem, am, v, r), sized_mem(mem), am_ok(mem, am), w.len() == mem.objs[r.id as int].bytes.len(),
    ensures regrep(m, mem, am, v, r, mem.objs[r.id as int].bytes, w),
{
    let bs = mem.objs[r.id as int].bytes;
    let n = size0(m, r);
    let c = part(bs, r.off, n);
    assert(cov(c, wpart(yes(bs.len()), r.off, n), c, wpart(w, r.off, n)));
    lemma_grows_refl(mem);
    lemma_rep_mono(m, mem, am, mem, am, v, r.ty, c, wpart(yes(bs.len()), r.off, n), c, wpart(w, r.off, n));
}

proof fn lemma_wb1(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, v: Val, x: Val, rs: Seq<Option<Rg>>, k: nat)
    requires
        frelw(m, e, mem, b, f, am, fr, lo, rest(m, mem, rs, k)), lay_ok(m), arg_at(m, mem, am, v), k < rs.len(), rs[k as int] == loc_at(m, am, v->Mut_0),
        cell(m, mem, am, x, rs[k as int]->Some_0), vpath(root_val(fr, v->Mut_0.root)->Some_0, v->Mut_0.path),
    ensures vstore(fr, v->Mut_0, x) is Some, frelw(m, e, mem, b, f, am, vstore(fr, v->Mut_0, x)->Some_0, lo, rest(m, mem, rs, k + 1)),
{
    let l = v->Mut_0;
    let r = rs[k as int]->Some_0;
    let (w1, w2) = (rest(m, mem, rs, k), rest(m, mem, rs, k + 1));
    lemma_arg_gds(m, mem, am, v);
    lemma_frelw_ok(m, e, mem, b, f, am, fr, lo, w1);
    lemma_cell_mask(m, mem, am, x, r, w2(r.id));
    assert forall|id: nat| id != r.id implies #[trigger] w2(id) == w1(id) by {
        assert forall|i: int| in_slot(m, rs.skip(k as int), id, i) == in_slot(m, rs.skip((k + 1) as int), id, i) by { lemma_rest(m, rs, k, id, i); }
        assert(w2(id) =~= w1(id));
    }
    assert forall|i: int| 0 <= i < w1(r.id).len() implies (#[trigger] w2(r.id)[i] ==> w1(r.id)[i] || r.off <= i < r.off + size0(m, r)) by { lemma_rest(m, rs, k, r.id, i); }
    lemma_put(m, e, mem, b, f, am, fr, lo, w1, w2, l, x);
}

} // verus!

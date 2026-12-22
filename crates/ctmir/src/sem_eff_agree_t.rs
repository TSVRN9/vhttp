//! A return, for the proof of `sem_eff_agree`: what the caller's frame holds after a call.
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{is_mut_ref, load as vload, mut_free, return_to, root_val, tfuel, write_back};
#[allow(unused_imports)]
use crate::sem::PRes;
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_b::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_f::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_j::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_k::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_o::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_p::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_r::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_s::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_agree_w::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
#[allow(unused_imports)]
use ctcore::sem::{Frame, Loc, Root, Val};
use vstd::prelude::*;

verus! {

/// The slots written back have no locations.
proof fn lemma_wb_free(m: MirCrate, cb: Body, fr: Frame, vs: Seq<Val>, cs: Seq<Val>, n: nat)
    requires write_back(m, cb, fr, vs, cs, n) is Some,
    ensures n <= vs.len(), forall|j: int| 0 <= j < n && is_mut_ref(m, (#[trigger] cb.locals@[j + 1]).ty) ==> j < cs.len() && mut_free(cs[j]) && vs[j] is Mut,
    decreases n,
{
    if n > 0 {
        lemma_wb_free(m, cb, fr, vs, cs, (n - 1) as nat);
        assert(cb.locals@[(n - 1) + 1] == cb.locals@[n as int]);
    }
}

/// The caller's `&mut` arguments are the regions of `rgs`.
pub open spec fn muts_at(m: MirCrate, mem: Mem, cb: Body, us: Seq<EV>, rs: Seq<Option<Rg>>) -> bool {
    us.len() == rs.len() && forall|j: int| 0 <= j < us.len() && is_mut_ref(m, (#[trigger] cb.locals@[j + 1]).ty) ==> rs[j] is Some && (split_ptr(us[j].bs) matches Ok((p, _)) && p == rg_pv(mem, rs[j]->Some_0))
}

pub proof fn lemma_cell_free(m: MirCrate, mem: Mem, am: AMap, am2: AMap, v: Val, r: Rg)
    requires cell(m, mem, am, v, r), mut_free(v),
    ensures cell(m, mem, am2, v, r),
{
    let n = size0(m, r);
    let bs = mem.objs[r.id as int].bytes;
    lemma_free(m, mem, am, am2, v, r.ty, part(bs, r.off, n), wpart(yes(bs.len()), r.off, n));
}

/// What the slots hold, for the caller.
proof fn lemma_back_wb(
    m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, cb: Body, us: Seq<EV>, vs: Seq<Val>, m3: Mem, f3: EFr, am3: AMap, cf: Frame, m4: Mem,
)
    requires
        ctx(m, e, mem, b, f, am, fr, lo), args_at(m, mem, am, cb, vs), muts_at(m, mem, cb, us, rgs(m, am, cb, vs)), ctx(m, e, m3, cb, f3, am3, cf, mem.objs.len()),
        am3.slots == rgs(m, am, cb, vs), grows(mem, m3), grows(m3, m4), am_grows(m4, am, am), muts_ok(m, m4, muts_of(m, cb, us)), return_to(m, cb, fr, vs, cf) is Some,
        forall|k: int| 0 <= k < m3.objs.len() ==> (#[trigger] m4.objs[k]).bytes == m3.objs[k].bytes, grows(mem, m4),
    ensures wb_ok(m, m4, am, cb, fr, vs, cf.slots),
{
    hide(rep); hide(lay_ok);
    let rs = rgs(m, am, cb, vs);
    lemma_wb_free(m, cb, fr, vs, cf.slots, vs.len());
    assert forall|j: int| 0 <= j < vs.len() && is_mut_ref(m, (#[trigger] cb.locals@[j + 1]).ty) implies arg_at(m, m4, am, vs[j])
        && cell(m, m4, am, cf.slots[j], loc_at(m, am, vs[j]->Mut_0)->Some_0) && root_val(fr, vs[j]->Mut_0.root) is Some && vpath(root_val(fr, vs[j]->Mut_0.root)->Some_0, vs[j]->Mut_0.path) by {
        let l = vs[j]->Mut_0;
        let r = rs[j]->Some_0;
        assert(arg_at(m, mem, am, vs[j]));
        assert(muts_of(m, cb, us)[j] == Some(rg_pv(mem, r)));
        assert(r.id < mem.objs.len()) by { assert(gd_ok(m, mem, rg_pv(mem, r))); }
        assert(obj_grows(mem.objs[r.id as int], m4.objs[r.id as int], m4.log, mem.log.len(), r.id));
        assert(rg_pv(m4, r) == rg_pv(mem, r));
        lemma_loc_val(m, e, mem, b, f, am, fr, lo, l);
        assert(root_at(am3, Root::Slot(j as nat)) == Some(r));
        lemma_cell_free(m, m3, am3, am, cf.slots[j], r);
        lemma_cell_mono(m, m3, am, m4, am, cf.slots[j], r);
    }
}

/// A callee's writes to its slots are writes to the caller's slots and locals.
proof fn lemma_back_foot(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, cb: Body, vs: Seq<Val>, m4: Mem)
    requires ctx(m, e, mem, b, f, am, fr, lo), lo <= mem.objs.len(), args_at(m, mem, am, cb, vs), foot(m, mem, m4, rgs(m, am, cb, vs), mem.objs.len()),
    ensures foot(m, mem, m4, am.slots, lo),
{
    hide(lay_ok);
    let rs = rgs(m, am, cb, vs);
    assert forall|id: nat, i: int| id < lo && 0 <= i < mem.objs[id as int].bytes.len() && !in_slot(m, am.slots, id, i)
        implies #[trigger] m4.objs[id as int].bytes[i] == mem.objs[id as int].bytes[i] by {
        if in_slot(m, rs, id, i) {
            let j = choose|j: int| 0 <= j < rs.len() && (#[trigger] rs[j]) is Some && within(m, rs[j]->Some_0, id, i);
            assert(is_mut_ref(m, cb.locals@[j + 1].ty));
            assert(arg_at(m, mem, am, vs[j]));
            let l = vs[j]->Mut_0;
            let r0 = root_at(am, l.root)->Some_0;
            assert(cell(m, mem, am, root_val(fr, l.root)->Some_0, r0));
            lemma_path_in(m, r0, l.path);
            match l.root { Root::Local(k) => { assert(f.locs[k as int] >= lo); }, Root::Slot(k) => { assert(within(m, am.slots[k as int]->Some_0, id, i)); } }
        }
    }
}

/// The caller's frame, but for the slots.
proof fn lemma_back_rest(m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, rs: Seq<Option<Rg>>, m4: Mem)
    requires ctx(m, e, mem, b, f, am, fr, lo), foot(m, mem, m4, rs, mem.objs.len()), mem_ok(m, e, m4),
    ensures frelw(m, e, m4, b, f, am, fr, lo, rest(m, m4, rs, 0)), am_grows(m4, am, am),
{
    let w = rest(m, m4, rs, 0);
    lemma_all_yes(m, e, mem, b, f, am, fr, lo);
    lemma_frel_ok(m, e, mem, b, f, am, fr, lo);
    assert(shape(m, e, m4, b, f, am, fr, lo));
    assert(rs.skip(0) =~= rs);
    assert forall|s: Root| (#[trigger] root_at(am, s)) is Some implies keeps(m, mem, m4, root_at(am, s)->Some_0, root_at(am, s)->Some_0, all_yes(mem), w) by {
        let q = root_at(am, s)->Some_0;
        assert(cell(m, mem, am, root_val(fr, s)->Some_0, q));
        assert(obj_grows(mem.objs[q.id as int], m4.objs[q.id as int], m4.log, mem.log.len(), q.id));
    }
    lemma_later(m, e, mem, m4, b, f, f, am, am, fr, lo, all_yes(mem), w);
}

/// **The caller's frame after the callee's locals died**: the slots are written back.
pub proof fn lemma_back(
    m: MirCrate, e: EEnv, mem: Mem, b: Body, f: EFr, am: AMap, fr: Frame, lo: nat, cb: Body, us: Seq<EV>, vs: Seq<Val>, m3: Mem, f3: EFr, am3: AMap, cf: Frame,
)
    requires
        ctx(m, e, mem, b, f, am, fr, lo), lo <= mem.objs.len(), args_at(m, mem, am, cb, vs), muts_at(m, mem, cb, us, rgs(m, am, cb, vs)),
        ctx(m, e, m3, cb, f3, am3, cf, mem.objs.len()), am3.slots == rgs(m, am, cb, vs), foot(m, mem, m3, rgs(m, am, cb, vs), mem.objs.len()),
        muts_ok(m, kill_all(m3, f3.locs, f3.locs.len()), muts_of(m, cb, us)), return_to(m, cb, fr, vs, cf) is Some,
    ensures
        ({
            let m4 = kill_all(m3, f3.locs, f3.locs.len());
            ctx(m, e, m4, b, f, am, return_to(m, cb, fr, vs, cf)->Some_0.1, lo) && foot(m, mem, m4, am.slots, lo) && am_grows(m4, am, am) && grows(m3, m4)
        }),
{
    hide(rep); hide(cell); hide(wb_ok); hide(muts_ok);
    let m4 = kill_all(m3, f3.locs, f3.locs.len());
    let rs = rgs(m, am, cb, vs);
    let lo2 = mem.objs.len();
    lemma_kill_all(m, e, m3, f3.locs, f3.locs.len(), lo2);
    lemma_grows_trans(mem, m3, m4);
    assert(foot(m, mem, m4, rs, lo2)) by {
        assert forall|id: nat| id < lo2 implies (#[trigger] m4.objs[id as int]).live == mem.objs[id as int].live by { assert(m4.objs[id as int] == m3.objs[id as int]); }
        assert forall|id: nat, i: int| id < lo2 && 0 <= i < mem.objs[id as int].bytes.len() && !in_slot(m, rs, id, i) implies #[trigger] m4.objs[id as int].bytes[i] == mem.objs[id as int].bytes[i] by {
            assert(m4.objs[id as int] == m3.objs[id as int]);
        }
    }
    lemma_back_rest(m, e, mem, b, f, am, fr, lo, rs, m4);
    lemma_back_foot(m, e, mem, b, f, am, fr, lo, cb, vs, m4);
    lemma_back_wb(m, e, mem, b, f, am, fr, lo, cb, us, vs, m3, f3, am3, cf, m4);
    lemma_wb(m, e, m4, b, f, am, fr, lo, cb, vs, cf.slots, vs.len());
    let f2 = write_back(m, cb, fr, vs, cf.slots, vs.len())->Some_0;
    let w = rest(m, m4, rs, vs.len());
    assert forall|r: Root| (#[trigger] root_at(am, r)) is Some implies cellw(m, m4, am, root_val(f2, r)->Some_0, root_at(am, r)->Some_0, all_yes(m4)) by {
        let q = root_at(am, r)->Some_0;
        assert(cellw(m, m4, am, root_val(f2, r)->Some_0, q, w));
        assert(rs.skip(vs.len() as int).len() == 0);
        assert(w(q.id) =~= all_yes(m4)(q.id));
    }
    assert(ws_ok(m4, all_yes(m4)));
    lemma_all_yes(m, e, m4, b, f, am, f2, lo);
}

/// **The result a callee copies out.**
pub proof fn lemma_result(m: MirCrate, e: EEnv, m3: Mem, cb: Body, f3: EFr, am3: AMap, cf: Frame, lo2: nat, m4: Mem, am: AMap)
    requires
        ctx(m, e, m3, cb, f3, am3, cf, lo2), loc_pl(cb, m3, f3, 0) is Ok, get(m, e, m3, loc_pl(cb, m3, f3, 0)->Ok_0) is Ok, cf.locals.len() > 0, mut_free(cf.locals[0]), grows(m3, m4), am_grows(m4, am, am),
    ensures ({ let v = get(m, e, m3, loc_pl(cb, m3, f3, 0)->Ok_0)->Ok_0; rep(m, m4, am, cf.locals[0], cb.locals@[0].ty, v.bs, yes(v.bs.len())) }),
{
    let pl = loc_pl(cb, m3, f3, 0)->Ok_0;
    let l = Loc { root: Root::Local(0), path: seq![] };
    let v = get(m, e, m3, pl)->Ok_0;
    let w = yes(v.bs.len());
    lemma_local(m, e, m3, cb, f3, am3, cf, lo2, 0);
    assert(crate::sem::pres_val(cf, PRes::At(l)) == Some(cf.locals[0]));
    lemma_get(m, e, m3, cb, f3, am3, cf, lo2, PRes::At(l), pl);
    lemma_free(m, m3, am3, am, cf.locals[0], pl.ty, v.bs, w);
    lemma_frel_ok(m, e, m3, cb, f3, am3, cf, lo2);
    assert(cov(v.bs, w, v.bs, w));
    lemma_rep_mono(m, m3, am, m4, am, cf.locals[0], pl.ty, v.bs, w, v.bs, w);
}

} // verus!

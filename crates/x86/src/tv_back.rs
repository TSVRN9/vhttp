//! What a call to another row leaves in its `&mut` parameters (docs/x86/design.md §8.3): the final value of each slot, read by the pointee's
//! shape (`tv_shape::Mu`) out of the words of `tv_wrote`, for the MIR caller to write back (`tv_mir::after_call`). Refused: an argument
//! whose parameter is `&mut` and whose pointee the callee's head does not have.
#[cfg(verus_keep_ghost)]
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::abi_val::mem_rd;
use crate::tv_area::Pl;
use crate::tv_callee::*;
use crate::tv_cut::*;
#[cfg(verus_keep_ghost)]
use crate::tv_entry_max::{bound_ok, lemma_bound_ext};
use crate::tv_entry_max::x_bounds;
use crate::tv_fits::fits_x;
#[cfg(verus_keep_ghost)]
use crate::tv_fits::{agree, lemma_fits};
use crate::tv_kont::*;
#[cfg(verus_keep_ghost)]
use crate::tv_layout::holds;
use crate::tv_mode::RM;
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use crate::tv_mt::Mx;
#[cfg(verus_keep_ghost)]
use crate::tv_mx::at_ret;
#[cfg(verus_keep_ghost)]
use crate::tv_par::{wd_in, wd_rd};
use crate::tv_par::{x_sv, Wd};
use crate::tv_run::*;
use crate::tv_shape::Mu;
use crate::tv_sym::*;
use crate::tv_term::*;
use crate::tv_wrote::*;
#[cfg(verus_keep_ghost)]
use crate::{state::MState, tv_mir::after_call};
#[cfg(verus_keep_ghost)]
use ctcore::sem::{Event, Frame, Val};
#[cfg(verus_keep_ghost)]
use ctmir::eval_tab::tabs_ok;
use ctmir::eval_tab::{t_callee_of, t_inst_body, t_is_mut_ref};
use ctmir::interp_val::CVal;
use ctmir::mir::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem::{callee_of, eval_op, eval_ops, inst_body, is_mut_ref, write_back, CallPolicy};
use vstd::prelude::*;

verus! {

/// Argument `j` of the call `t` may be for a `&mut` parameter.
pub open spec fn mut_arg(m: MirCrate, t: TerminatorKind, j: int) -> bool {
    t matches TerminatorKind::Call { func, args, .. } && (0 <= j < args@.len() && (callee_of(m, func) matches Some((i, _)) && (inst_body(m, i) matches Some(cb)
        && (j + 1 >= cb.locals@.len() || is_mut_ref(m, cb.locals@[j + 1].ty)))))
}

/// The bytes of region `k`, in the variables from `v` on.
pub open spec fn rg_wd(gs: Seq<Rg>, ps: Seq<Pl>, v: int, k: int, ar: Wd) -> bool { ar matches Wd::Vars { v: u, z } && u == vbase(gs, ps, v, k) && z == pz(ps[k]) }

/// `x` is the value the callee left for `u`.
pub open spec fn slot_res(u: Mu, gs: Seq<Rg>, ps: Seq<Pl>, v: int, ns: Seq<Node>, x: SV) -> bool {
    exists|k: int, ar: Wd| 0 <= k < gs.len() && (#[trigger] gs[k]).x && gs[k].arg == u.arg && #[trigger] rg_wd(gs, ps, v, k, ar)
        && forall|q: Rho, y: Val, rd: spec_fn(int) -> u8| #[trigger] holds(u.sh, y, rd, 0) && #[trigger] agree(rd, wd_rd(ns, q, ar), pz(ps[k])) ==> y == sval(ns, q, x)
}

pub open spec fn backed(sg: Sig, ps: Seq<Pl>, v: int, ns: Seq<Node>, j: int, x: SV) -> bool {
    exists|i: int| 0 <= i < sg.ends.muts@.len() && (#[trigger] sg.ends.muts@[i]).arg == j && slot_res(sg.ends.muts@[i], sg.gs@, ps, v, ns, x)
}

/// `sl` has every slot the waiting call `t` reads.
pub open spec fn backs(m: MirCrate, t: TerminatorKind, sg: Sig, ps: Seq<Pl>, v: int, ns: Seq<Node>, sl: Seq<SV>) -> bool {
    sl.len() == sg.rk.slots && forall|j: int| #[trigger] mut_arg(m, t, j) ==> j < sl.len() && backed(sg, ps, v, ns, j, sl[j])
}

pub open spec fn read_or_unit(sg: Sig, ps: Seq<Pl>, v: int, ns: Seq<Node>, sl: Seq<SV>) -> bool {
    forall|j: int| 0 <= j < sl.len() ==> #[trigger] sl[j] is C || backed(sg, ps, v, ns, j, sl[j])
}

/// The bytes of the region of parameter `arg`.
fn find_wd(gs: &Vec<Rg>, ps: &Vec<Pl>, v: usize, arg: usize, Ghost(ns): Ghost<Seq<Node>>) -> (r: Option<(Wd, Ghost<int>)>)
    requires ps@.len() == gs@.len(), vbase(gs@, ps@, v as int, gs@.len() as int) <= usize::MAX,
    ensures r matches Some((ar, k)) ==> wd_in(ns, ar) && 0 <= k@ < gs@.len() && gs@[k@].x && gs@[k@].arg == arg && rg_wd(gs@, ps@, v as int, k@, ar),
{
    let mut u = v;
    let mut k: usize = 0;
    while k < gs.len()
        invariant k <= gs@.len(), ps@.len() == gs@.len(), u == vbase(gs@, ps@, v as int, k as int),
        decreases gs@.len() - k,
    {
        let z = match ps[k].z { Some(z) => if z <= AREA { z as usize } else { return None }, None => 0 };
        if u > usize::MAX - 0x1000 { return None; }
        if gs[k].x && gs[k].arg == arg { return Some((Wd::Vars { v: u, z }, Ghost(k as int))); }
        if gs[k].x { u = u + (z + 7) / 8; }
        k += 1;
    }
    None
}

fn slot_x(a: &mut Arena, sg: &Sig, ps: &Vec<Pl>, v: usize, j: usize) -> (r: Option<SV>)
    requires old(a).wf(), ps@.len() == sg.gs@.len(), vbase(sg.gs@, ps@, v as int, sg.gs@.len() as int) <= usize::MAX,
    ensures r matches Some(x) ==> final(a).wf() && ext(*old(a), *final(a)) && sv_in(final(a).ns@, x) && backed(*sg, ps@, v as int, final(a).ns@, j as int, x),
{
    let mut i: usize = 0;
    while i < sg.ends.muts.len()
        invariant a.wf(), *a == *old(a), ps@.len() == sg.gs@.len(), vbase(sg.gs@, ps@, v as int, sg.gs@.len() as int) <= usize::MAX,
        decreases sg.ends.muts@.len() - i,
    {
        let u = &sg.ends.muts[i];
        if u.arg == j {
            let (ar, k) = match find_wd(&sg.gs, ps, v, j, Ghost(a.ns@)) { Some(x) => x, None => return None };
            let z = match ar { Wd::Vars { z, .. } => z, _ => return None };
            if !fits_x(&u.sh, 0, z) { return None; }
            let x = match x_sv(a, &u.sh, ar, 0) { Some(x) => x, None => return None };
            proof {
                assert forall|q: Rho, y: Val, rd: spec_fn(int) -> u8| #[trigger] holds(u.sh, y, rd, 0) && #[trigger] agree(rd, wd_rd(a.ns@, q, ar), pz(ps@[k@])) implies y == sval(a.ns@, q, x) by {
                    lemma_fits(u.sh, y, rd, wd_rd(a.ns@, q, ar), 0, z as int);
                }
                assert(sg.gs@[k@].x && rg_wd(sg.gs@, ps@, v as int, k@, ar));
                assert(slot_res(sg.ends.muts@[i as int], sg.gs@, ps@, v as int, a.ns@, x));
            }
            return Some(x);
        }
        i += 1;
    }
    None
}

proof fn lemma_backed_ext(sg: Sig, ps: Seq<Pl>, v: int, a: Arena, b: Arena, j: int, x: SV)
    requires backed(sg, ps, v, a.ns@, j, x), ext(a, b), sv_in(a.ns@, x),
    ensures backed(sg, ps, v, b.ns@, j, x),
{
    let i = choose|i: int| 0 <= i < sg.ends.muts@.len() && (#[trigger] sg.ends.muts@[i]).arg == j && slot_res(sg.ends.muts@[i], sg.gs@, ps, v, a.ns@, x);
    let (u, gs) = (sg.ends.muts@[i], sg.gs@);
    let (k, ar) = choose|k: int, ar: Wd| 0 <= k < gs.len() && (#[trigger] gs[k]).x && gs[k].arg == u.arg && #[trigger] rg_wd(gs, ps, v, k, ar)
        && forall|q: Rho, y: Val, rd: spec_fn(int) -> u8| #[trigger] holds(u.sh, y, rd, 0) && #[trigger] agree(rd, wd_rd(a.ns@, q, ar), pz(ps[k])) ==> y == sval(a.ns@, q, x);
    assert forall|q: Rho, y: Val, rd: spec_fn(int) -> u8| #[trigger] holds(u.sh, y, rd, 0) && #[trigger] agree(rd, wd_rd(b.ns@, q, ar), pz(ps[k])) implies y == sval(b.ns@, q, x) by {
        assert(wd_rd(b.ns@, q, ar) == wd_rd(a.ns@, q, ar));
        lemma_sval_ext(a, b, q, x);
    }
    assert(slot_res(u, gs, ps, v, b.ns@, x));
}

pub proof fn lemma_backs_ext(m: MirCrate, t: TerminatorKind, sg: Sig, ps: Seq<Pl>, v: int, a: Arena, b: Arena, sl: Seq<SV>)
    requires backs(m, t, sg, ps, v, a.ns@, sl), ext(a, b), svs_in(a.ns@, sl),
    ensures backs(m, t, sg, ps, v, b.ns@, sl), svs_in(b.ns@, sl),
{
    assert forall|j: int| #[trigger] mut_arg(m, t, j) implies j < sl.len() && backed(sg, ps, v, b.ns@, j, sl[j]) by { assert(sv_in(a.ns@, sl[j])); lemma_backed_ext(sg, ps, v, a, b, j, sl[j]); }
    assert forall|j: int| 0 <= j < sl.len() implies sv_in(b.ns@, #[trigger] sl[j]) by { assert(sv_in(a.ns@, sl[j])); lemma_sval_ext(a, b, rho0(), sl[j]); }
}

pub proof fn lemma_known_ext(sg: Sig, ps: Seq<Pl>, v: int, a: Arena, b: Arena, sl: Seq<SV>)
    requires read_or_unit(sg, ps, v, a.ns@, sl), ext(a, b), svs_in(a.ns@, sl),
    ensures read_or_unit(sg, ps, v, b.ns@, sl),
{
    assert forall|j: int| 0 <= j < sl.len() implies #[trigger] sl[j] is C || backed(sg, ps, v, b.ns@, j, sl[j]) by { assert(sv_in(a.ns@, sl[j])); if !(sl[j] is C) { lemma_backed_ext(sg, ps, v, a, b, j, sl[j]); } }
}

/// The callee's final slots, for the call at the end of the block the last of `ks` waits at; a slot that call does not read is `()`.
pub fn back_slots(x: &Mx, ks: &Vec<KF>, a: &mut Arena, sg: &Sig, ps: &Vec<Pl>, v: usize) -> (r: Option<Vec<SV>>)
    requires tabs_ok(*x.m, *x.tb), ks@.len() > 0, old(a).wf(), ps@.len() == sg.gs@.len(), vbase(sg.gs@, ps@, v as int, sg.gs@.len() as int) <= usize::MAX,
    ensures
        r matches Some(sl) ==> final(a).wf() && ext(*old(a), *final(a)) && svs_in(final(a).ns@, sl@)
            && backs(*x.m, kv(*x.m, final(a).ns@, rho0(), ks@.last()).tk, *sg, ps@, v as int, final(a).ns@, sl@) && read_or_unit(*sg, ps@, v as int, final(a).ns@, sl@),
{
    let ghost a0 = *a;
    let k = &ks[ks.len() - 1];
    let b = match t_inst_body(x.m, x.tb, k.j) { Some(b) => b, None => return None };
    if k.bb >= b.blocks.len() { return None; }
    let t = &b.blocks[k.bb].terminator.kind;
    let (func, args) = match t { TerminatorKind::Call { func, args, .. } => (func, args), _ => return None };
    let (i, _) = match t_callee_of(x.m, x.tb, func) { Some(x) => x, None => return None };
    let cb = match t_inst_body(x.m, x.tb, i) { Some(b) => b, None => return None };
    if args.len() >= cb.locals.len() || args.len() > sg.rk.slots { return None; }
    let mut sl: Vec<SV> = Vec::new();
    let mut j: usize = 0;
    proof { lemma_ext_refl(a0); }
    while j < sg.rk.slots
        invariant
            j <= sg.rk.slots, sl@.len() == j, a.wf(), ext(a0, *a), a0 == *old(a), svs_in(a.ns@, sl@), args@.len() < cb.locals@.len(), args@.len() <= sg.rk.slots, tabs_ok(*x.m, *x.tb),
            ps@.len() == sg.gs@.len(), vbase(sg.gs@, ps@, v as int, sg.gs@.len() as int) <= usize::MAX,
            read_or_unit(*sg, ps@, v as int, a.ns@, sl@),
            forall|n: int| 0 <= n < j && n < args@.len() && is_mut_ref(*x.m, #[trigger] cb.locals@[n + 1].ty) ==> backed(*sg, ps@, v as int, a.ns@, n, sl@[n]),
        decreases sg.rk.slots - j,
    {
        let ghost (a1, s1) = (*a, sl@);
        let w = if j < args.len() && t_is_mut_ref(x.m, x.tb, cb.locals[j + 1].ty) {
            match slot_x(a, sg, ps, v, j) { Some(w) => w, None => return None }
        } else { SV::C(CVal::Unit) };
        sl.push(w);
        proof {
            lemma_ext_trans(a0, a1, *a);
            assert forall|n: int| 0 <= n < sl@.len() implies sv_in(a.ns@, #[trigger] sl@[n]) by { if n < j { assert(sl@[n] == s1[n] && sv_in(a1.ns@, s1[n])); lemma_sval_ext(a1, *a, rho0(), s1[n]); } }
            assert forall|n: int| 0 <= n < sl@.len() implies #[trigger] sl@[n] is C || backed(*sg, ps@, v as int, a.ns@, n, sl@[n]) by {
                if n < j { assert(sl@[n] == s1[n] && sv_in(a1.ns@, s1[n])); if !(s1[n] is C) { lemma_backed_ext(*sg, ps@, v as int, a1, *a, n, s1[n]); } }
            }
            assert forall|n: int| 0 <= n < j + 1 && n < args@.len() && is_mut_ref(*x.m, #[trigger] cb.locals@[n + 1].ty) implies backed(*sg, ps@, v as int, a.ns@, n, sl@[n]) by {
                if n < j { assert(sl@[n] == s1[n] && sv_in(a1.ns@, s1[n])); lemma_backed_ext(*sg, ps@, v as int, a1, *a, n, s1[n]); }
            }
        }
        j += 1;
    }
    proof {
        assert forall|n: int| #[trigger] mut_arg(*x.m, *t, n) implies n < sl@.len() && backed(*sg, ps@, v as int, a.ns@, n, sl@[n]) by { let _ = cb.locals@[n + 1].ty; }
    }
    Some(sl)
}

// ---- bounds ----

/// `t` is a bound of an int in the callee's result or in what it left behind: its shape says so, whatever the bytes are.
pub open spec fn told(sg: Sig, ps: Seq<Pl>, v: int, ns: Seq<Node>, cg: SF, t: usize) -> bool {
    ||| !(sg.rk.at is Ignore) && bound_ok(ns, sg.rk.sh, cg.locals@[0], t)
    ||| exists|i: int| 0 <= i < sg.ends.muts@.len() && told_mut(#[trigger] sg.ends.muts@[i], sg, ps, v, ns, cg, t)
}

pub open spec fn told_mut(u: Mu, sg: Sig, ps: Seq<Pl>, v: int, ns: Seq<Node>, cg: SF, t: usize) -> bool {
    u.arg < cg.slots@.len() && backed(sg, ps, v, ns, u.arg as int, cg.slots@[u.arg as int]) && bound_ok(ns, u.sh, cg.slots@[u.arg as int], t)
}

pub open spec fn all_told(sg: Sig, ps: Seq<Pl>, v: int, ns: Seq<Node>, cg: SF, fs: Seq<Fact>) -> bool {
    forall|k: int| 0 <= k < fs.len() ==> (#[trigger] fs[k]).v == 1 && fs[k].t < ns.len() && told(sg, ps, v, ns, cg, fs[k].t)
}

proof fn lemma_told_ext(sg: Sig, ps: Seq<Pl>, v: int, a: Arena, b: Arena, cg: SF, t: usize)
    requires told(sg, ps, v, a.ns@, cg, t), ext(a, b), sf_in(a.ns@, cg), cg.locals@.len() > 0,
    ensures told(sg, ps, v, b.ns@, cg, t),
{
    if !(sg.rk.at is Ignore) && bound_ok(a.ns@, sg.rk.sh, cg.locals@[0], t) {
        assert(sv_in(a.ns@, cg.locals@[0]));
        lemma_bound_ext(a, b, sg.rk.sh, cg.locals@[0], t);
    } else {
        let i = choose|i: int| 0 <= i < sg.ends.muts@.len() && told_mut(#[trigger] sg.ends.muts@[i], sg, ps, v, a.ns@, cg, t);
        let u = sg.ends.muts@[i];
        let x = cg.slots@[u.arg as int];
        assert(sv_in(a.ns@, x));
        lemma_backed_ext(sg, ps, v, a, b, u.arg as int, x);
        lemma_bound_ext(a, b, u.sh, x, t);
        assert(told_mut(sg.ends.muts@[i], sg, ps, v, b.ns@, cg, t));
    }
}

/// The bounds the shapes of the result and of the `&mut` pointees give.
pub fn told_x(a: &mut Arena, sg: &Sig, Ghost(ps): Ghost<Seq<Pl>>, Ghost(v): Ghost<int>, cg: &SF) -> (r: Vec<Fact>)
    requires old(a).wf(), sf_in(old(a).ns@, *cg), cg.locals@.len() > 0, read_or_unit(*sg, ps, v, old(a).ns@, cg.slots@),
    ensures final(a).wf(), ext(*old(a), *final(a)), all_told(*sg, ps, v, final(a).ns@, *cg, r@),
{
    let ghost a0 = *a;
    proof { assert(sv_in(a0.ns@, cg.locals@[0])); lemma_ext_refl(a0); }
    let mut r = if let RM::Ignore = sg.rk.at { Vec::new() } else { x_bounds(a, &sg.rk.sh, &cg.locals[0]) };
    let mut i: usize = 0;
    while i < sg.ends.muts.len()
        invariant
            a0 == *old(a), a.wf(), ext(a0, *a), sf_in(a0.ns@, *cg), cg.locals@.len() > 0, read_or_unit(*sg, ps, v, a0.ns@, cg.slots@), all_told(*sg, ps, v, a.ns@, *cg, r@),
        decreases sg.ends.muts@.len() - i,
    {
        let u = &sg.ends.muts[i];
        if u.arg < cg.slots.len() && !matches!(cg.slots[u.arg], SV::C(_)) {
            let ghost (a1, r1) = (*a, r@);
            proof { lemma_sframe_ext(a0, a1, *cg); assert(sv_in(a1.ns@, cg.slots@[u.arg as int])); }
            let mut more = x_bounds(a, &u.sh, &cg.slots[u.arg]);
            let ghost gm = more@;
            r.append(&mut more);
            proof {
                lemma_ext_trans(a0, a1, *a);
                assert(sv_in(a0.ns@, cg.slots@[u.arg as int]));
                lemma_backed_ext(*sg, ps, v, a0, *a, u.arg as int, cg.slots@[u.arg as int]);
                assert forall|k: int| 0 <= k < r@.len() implies (#[trigger] r@[k]).v == 1 && r@[k].t < a.ns@.len() && told(*sg, ps, v, a.ns@, *cg, r@[k].t) by {
                    if k < r1.len() { assert(r@[k] == r1[k]); lemma_told_ext(*sg, ps, v, a1, *a, *cg, r1[k].t); }
                    else { assert(r@[k] == gm[k - r1.len()]); assert(told_mut(sg.ends.muts@[i as int], *sg, ps, v, a.ns@, *cg, r@[k].t)); }
                }
            }
        }
        i += 1;
    }
    r
}

// ---- what the callee's claim says of them ----

/// The slot's value at the return.
#[verifier::spinoff_prover]
pub proof fn lemma_slot(sg: Sig, x: Site, v: int, ns: Seq<Node>, q: Rho, j: int, w: SV, fr: Frame, lay: Layout, s: MState, s2: MState)
    requires
        backed(sg, x.ps@, v, ns, j, w), args_ok(sg.gs@), at_ret(sg.rk, sg.ends, sg.gs@, fr, lay_of(sg, lay, s, x.off, x.ra), s, s2), 0 <= j < fr.slots.len(),
        all_words(sg.gs@, x.ps@, v, q, s, s2.mem, sg.gs@.len() as int),
    ensures sval(ns, q, w) == fr.slots[j],
{
    let i = choose|i: int| 0 <= i < sg.ends.muts@.len() && (#[trigger] sg.ends.muts@[i]).arg == j && slot_res(sg.ends.muts@[i], sg.gs@, x.ps@, v, ns, w);
    let (u, gs, ps) = (sg.ends.muts@[i], sg.gs@, x.ps@);
    let (k, ar) = choose|k: int, ar: Wd| 0 <= k < gs.len() && (#[trigger] gs[k]).x && gs[k].arg == u.arg && #[trigger] rg_wd(gs, ps, v, k, ar)
        && forall|q: Rho, y: Val, rd: spec_fn(int) -> u8| #[trigger] holds(u.sh, y, rd, 0) && #[trigger] agree(rd, wd_rd(ns, q, ar), pz(ps[k])) ==> y == sval(ns, q, w);
    let n = choose|n: int| 0 <= n < gs.len() && (#[trigger] gs[n]).arg == j;
    assert(gs[k].arg == j && gs[n].arg == j && gs[n].p == gs[k].p);
    let y = lay_of(sg, lay, s, x.off, x.ra);
    assert(y.ptrs[j] == words_of(gs, s, j));
    let p = s.gpr[gs[k].p as int];
    assert(y.ptrs[j][0] == p);
    assert(words_are(q, vbase(gs, ps, v, k), p as int, pz(ps[k]), s2.mem));
    let rd = mem_rd(s2.mem, p as int);
    assert(agree(rd, wd_rd(ns, q, ar), pz(ps[k])));
    assert(crate::tv_shape::mu_ok(sg.ends.muts@[i], y, fr, s2));
    assert(holds(u.sh, fr.slots[j], rd, 0));
}

/// The bounds hold.
#[verifier::spinoff_prover]
pub proof fn lemma_told(sg: Sig, x: Site, v: int, ns: Seq<Node>, q: Rho, cg: SF, t: usize, fr: Frame, lay: Layout, s: MState, s2: MState)
    requires
        told(sg, x.ps@, v, ns, cg, t), args_ok(sg.gs@), at_ret(sg.rk, sg.ends, sg.gs@, fr, lay_of(sg, lay, s, x.off, x.ra), s, s2),
        all_words(sg.gs@, x.ps@, v, q, s, s2.mem, sg.gs@.len() as int), sval(ns, q, cg.locals@[0]) == fr.locals[0], cg.slots@.len() == sg.rk.slots,
    ensures val(ns, q, t) == 1,
{
    hide(all_words);
    let y = lay_of(sg, lay, s, x.off, x.ra);
    if !(sg.rk.at is Ignore) && bound_ok(ns, sg.rk.sh, cg.locals@[0], t) {
        assert(crate::tv_ret::ret_val(sg.rk, fr.locals[0], y, s2));
    } else {
        let i = choose|i: int| 0 <= i < sg.ends.muts@.len() && told_mut(#[trigger] sg.ends.muts@[i], sg, x.ps@, v, ns, cg, t);
        let u = sg.ends.muts@[i];
        lemma_slot(sg, x, v, ns, q, u.arg as int, cg.slots@[u.arg as int], fr, lay, s, s2);
        assert(crate::tv_shape::mu_ok(sg.ends.muts@[i], y, fr, s2));
        assert(holds(u.sh, sval(ns, q, cg.slots@[u.arg as int]), mem_rd(s2.mem, y.ptrs[u.arg as int][0] as int), 0));
    }
}

// ---- what callers read of a callee's frame ----

/// The frames `g` and `h` are the same to the call `t` they return to.
pub open spec fn reads_same(m: MirCrate, t: TerminatorKind, g: Frame, h: Frame) -> bool {
    &&& g.locals.len() > 0 && h.locals.len() > 0 && g.locals[0] == h.locals[0]
    &&& forall|j: int| #[trigger] mut_arg(m, t, j) ==> j < g.slots.len() && j < h.slots.len() && g.slots[j] == h.slots[j]
}

proof fn lemma_ops_len(m: MirCrate, fr: Frame, ops: Seq<Operand>, n: nat)
    requires eval_ops(m, fr, ops, n) is Some,
    ensures eval_ops(m, fr, ops, n)->Some_0.0.len() == n, n <= ops.len(),
    decreases n,
{
    hide(eval_op);
    if n > 0 { lemma_ops_len(m, fr, ops, (n - 1) as nat); }
}

proof fn lemma_wb_same(m: MirCrate, t: TerminatorKind, i: nat, cb: Body, fr: Frame, vs: Seq<Val>, g: Frame, h: Frame, n: nat)
    requires
        reads_same(m, t, g, h), t matches TerminatorKind::Call { func, args, .. } && args@.len() == vs.len() && (callee_of(m, func) matches Some((j, _)) && j == i),
        inst_body(m, i) == Some(cb), n <= vs.len(),
    ensures write_back(m, cb, fr, vs, g.slots, n) == write_back(m, cb, fr, vs, h.slots, n),
    decreases n,
{
    if n > 0 {
        lemma_wb_same(m, t, i, cb, fr, vs, g, h, (n - 1) as nat);
        if is_mut_ref(m, cb.locals@[n as int].ty) { assert(mut_arg(m, t, n - 1)); }
    }
}

proof fn lemma_after_reads(m: MirCrate, t: TerminatorKind, fr: Frame, g: Frame, h: Frame)
    requires reads_same(m, t, g, h),
    ensures after_call(m, t, fr, g) == after_call(m, t, fr, h),
{
    hide(callee_of);
    hide(inst_body);
    hide(eval_ops);
    hide(ctmir::sem::eval_place);
    hide(write_back);
    if let TerminatorKind::Call { func, args, .. } = t {
        if let (Some((j, _)), Some((vs, _, _))) = (callee_of(m, func), eval_ops(m, fr, args@, args@.len())) {
            lemma_ops_len(m, fr, args@, args@.len());
            if let Some(cb) = inst_body(m, j) { lemma_wb_same(m, t, j, cb, fr, vs, g, h, vs.len()); }
        }
    }
}

/// The callers read only the returned value of a callee's frame and the slots of its `&mut` parameters.
pub proof fn lemma_back_res(m: MirCrate, cp: CallPolicy, ks: Seq<KV>, g: Frame, h: Frame, w: nat, fr: Frame, tr: Seq<Event>)
    requires ks.len() > 0, reads_same(m, ks.last().tk, g, h), back(m, cp, ks, g, w, fr, tr),
    ensures back(m, cp, ks, h, w, fr, tr),
{
    let (n, w2, g2, t, t2) = choose|n: nat, w2: nat, g2: Frame, t: Seq<Event>, t2: Seq<Event>| pw(n) + w2 <= w && tr == t + t2
        && #[trigger] popped(m, cp, ks.last(), g, n, g2, t) && #[trigger] mark(w2, t2) && back(m, cp, ks.drop_last(), g2, w2, fr, t2);
    lemma_after_reads(m, ks.last().tk, ks.last().f, g, h);
    assert(popped(m, cp, ks.last(), h, n, g2, t));
}

} // verus!

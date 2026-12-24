//! **A call unfolded in place, on terms** (docs/x86/calls.md §2.3, stage E4): `Call` of a function with a body has the claim of a terminator (`ef_way::term_goes`), given that of its
//! operands and its destination (`site_goes`). The new locals lie in the first stretches that are free (`put_many`), so the call has one end under every environment to come.
#[cfg(verus_keep_ghost)]
use crate::ef_begin::MOST;
use crate::ef_callee::*;
use crate::ef_end::*;
#[cfg(verus_keep_ghost)]
use crate::ef_frame::*;
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
#[cfg(verus_keep_ghost)]
use crate::ef_life::*;
#[cfg(verus_keep_ghost)]
use crate::ef_older::*;
#[cfg(verus_keep_ghost)]
use crate::ef_past::*;
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_state::*;
use crate::ef_term::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::*;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
use crate::tv_term::*;
use ctmir::mir::{Operand, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::mir::{Body, GenericArgs, MirCrate, Place, TerminatorKind};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::{oper, opers, place};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_idem::{fit, lemma_opers, tidy};
use ctmir::sem_eff_idem::x_tidy;
use ctmir::sem_eff_okx::x_rust_call;
use ctmir::sem_eff_xr::x_panics;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_jump::{lemma_call_same, lemma_call_term, lemma_locals_new};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::leaf_of;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{call, new_locals, panics, stop, target_of, term, Tgt};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::Cx as Dump;
#[cfg(verus_keep_ghost)]
use ctmir::sem_heap::BShape;
#[cfg(verus_keep_ghost)]
use crate::tv_sym::V_RSP;
use vstd::prelude::*;

verus! {

// ---- how many locals ----

pub open spec fn count(fs: Seq<SFr>) -> nat
    decreases fs.len(),
{
    if fs.len() == 0 { 0 } else { count(fs.drop_last()) + fs.last().locs@.len() }
}

/// The locals of all activations: those of the ones below, and those that the symbolic state has.
pub proof fn lemma_count(lo: Seq<EFr>, fs: Seq<SFr>, stk: Seq<EFr>)
    requires stk.len() == lo.len() + fs.len(), stk.take(lo.len() as int) == lo, forall|i: int| 0 <= i < fs.len() ==> (#[trigger] fs[i]).locs@.len() == stk[lo.len() + i].locs.len(),
    ensures locs_of(stk).len() == locs_of(lo).len() + count(fs),
    decreases fs.len(),
{
    if fs.len() == 0 { assert(stk.take(lo.len() as int) =~= stk); } else {
        let (g, t) = (fs.drop_last(), stk.drop_last());
        assert(t.take(lo.len() as int) =~= stk.take(lo.len() as int));
        assert forall|i: int| 0 <= i < g.len() implies (#[trigger] g[i]).locs@.len() == t[lo.len() + i].locs.len() by { assert(fs[i].locs@.len() == stk[lo.len() + i].locs.len()); }
        lemma_count(lo, g, t);
        assert(fs[fs.len() - 1].locs@.len() == stk[lo.len() + (fs.len() - 1)].locs.len());
    }
}

/// The locals of the piece's activations are no more than `PER`.
pub fn few(st: &SSt) -> (r: bool)
    ensures r ==> count(st.frs@) <= PER,
{
    let mut n: usize = 0;
    let mut i: usize = 0;
    proof { assert(st.frs@.take(0) =~= seq![]); }
    while i < st.frs.len()
        invariant i <= st.frs@.len(), n == count(st.frs@.take(i as int)), n <= PER,
        decreases st.frs@.len() - i,
    {
        let k = st.frs[i].locs.len();
        if k > 0x1_0000 - n { return false; }
        n += k;
        proof { assert(st.frs@.take(i as int + 1).drop_last() =~= st.frs@.take(i as int)); }
        i += 1;
    }
    proof { assert(st.frs@.take(i as int) =~= st.frs@); }
    true
}

// ---- the call ----

/// The next `n` objects lie in the first stretches past the locals that there are.
pub open spec fn put_many(b: Bk, p: Pt, n: nat, rr: spec_fn(nat) -> nat) -> Ch { Ch { ob: p.ch.ob + Seq::new(n, |i: int| Some(addr_in((b.f + locs_of(p.c.stk).len() + i) as nat, rr(i as nat)))), ..p.ch } }

/// `insts[j]` has the body `bd`, which a call runs.
pub open spec fn plain(m: MirCrate, j: nat, bd: Body) -> bool { j < m.insts@.len() && ({ let i = m.insts@[j as int]; (i.kind is Item || i.kind is Shim) && i.body == Some(bd) && leaf_of(i) is None && !panics(i) }) }

/// The body `bd` of `insts[t.j]`, which a call runs on the arguments that `cs` describes, and the state `r` after.
pub open spec fn runs_body(m: MirCrate, bd: Body, t: Tgt, dest: Option<Pl>, next: Option<nat>, ns: Seq<Node>, st: SSt, r: SSt, q: Rho, v: Vw, j: usize, cs: Seq<Vec<Ck>>, zs: Seq<(usize, u64)>, sd: Option<SPl>, nx: Option<usize>) -> bool {
    &&& plain(m, t.j, bd)
    &&& locals_fit(m, bd) && sizes_of(m, bd, zs) && call_bytes(m, bd, t.vs) is Some && args_ok(v, ns, q, cs, call_bytes(m, bd, t.vs)->Some_0)
    &&& j == t.j && opt_nat(nx, next) && dest_ok(v, ns, q, sd, dest) && called(st, j, cs, zs, sd, nx, r) && count(r.frs@) <= PER
}

/// The call from `p` under the choices `ch1`: undefined, or `r` describes the configuration after.
pub open spec fn call_at(w: Side, t: Tgt, dest: Option<Pl>, next: Option<nat>, ns: Seq<Node>, r: SSt, b: Bk, p: Pt, ch1: Ch, o: St) -> bool {
    &&& ch_le(p.ch, ch1) && forall|e: EEnv| #[trigger] under(w, e, ch1) ==> call(w.m, e, p.c, p.c.mem, p.c.stk.last(), t, dest, next) == o
    &&& match o { St::Go(c1) => exists|v1: Vw| mir_ok(ns, r, b, v1, #[trigger] at_v(p, ch1, c1, v1)), St::Halt(z) => z == EOut::Stop(Er::Ub(Uk::Abi), p.c.io) }
}

pub open spec fn at_v(p: Pt, ch1: Ch, c1: Cfg, v1: Vw) -> Pt { Pt { ch: ch1, c: c1, ..p } }

/// Each at the place in a page that `r` has for it.
pub open spec fn put_as(b: Bk, st: SSt, r: SSt) -> spec_fn(nat) -> nat { |y: nat| page_at(sp0(b.q), r.obs@[(st.obs@.len() + y) as int].al as nat, r.obs@[(st.obs@.len() + y) as int].pos) }

/// Every environment to come places the new locals alike.
pub proof fn lemma_puts(w: Side, b: Bk, p: Pt, n: nat, e: EEnv, rr: spec_fn(nat) -> nat)
    requires under(w, e, put_many(b, p, n, rr)), p.ch.ob.len() == p.c.mem.objs.len(),
    ensures
        puts(e, p.c.mem.objs.len(), b.f + locs_of(p.c.stk).len(), rr, n), !e.strict,
        forall|sh: Seq<BShape>, z: nat, al: nat| p.c.mem.objs.len() <= sh.len() < p.c.mem.objs.len() + n ==> #[trigger] (e.stack)(sh, z, al) == put_many(b, p, n, rr).ob[sh.len() as int],
{
    let (ch, len, q) = (put_many(b, p, n, rr), p.c.mem.objs.len(), b.f + locs_of(p.c.stk).len());
    assert forall|sh: Seq<BShape>, z: nat, al: nat| len <= sh.len() < len + n implies #[trigger] (e.stack)(sh, z, al) == Some(addr_in((q + (sh.len() - len)) as nat, rr((sh.len() - len) as nat))) by {
        lemma_put_at(w, e, ch, sh.len() as int);
    }
}

/// So the call ends alike.
pub proof fn lemma_one_end(w: Side, b: Bk, p: Pt, bd: Body, t: Tgt, dest: Option<Pl>, next: Option<nat>, e: EEnv, e0: EEnv, rr: spec_fn(nat) -> nat)
    requires
        ({ let ch = put_many(b, p, bd.locals@.len(), rr); under(w, e, ch) && under(w, e0, ch) }), p.ch.ob.len() == p.c.mem.objs.len(), plain(w.m, t.j, bd), call_bytes(w.m, bd, t.vs) is Some,
    ensures ({
        let (c, args) = (p.c, call_bytes(w.m, bd, t.vs)->Some_0);
        &&& call(w.m, e, c, c.mem, c.stk.last(), t, dest, next) == call(w.m, e0, c, c.mem, c.stk.last(), t, dest, next)
        &&& call(w.m, e0, c, c.mem, c.stk.last(), t, dest, next) matches St::Go(c2) ==> (new_locals(w.m, e0, c.mem, bd, args, bd.locals@.len()) matches Ok((m1, _)) && c2.mem == m1) && c2.stk.len() == c.stk.len() + 1 && c2.stk.drop_last() == c.stk.update(c.stk.len() - 1, c.stk.last())
    }),
{
    hide(call);
    hide(new_locals);
    hide(leaf_of);
    hide(panics);
    hide(under);
    hide(puts);
    hide(put_many);
    hide(ctmir::sem_eff_run::params);
    hide(ctmir::sem_eff_run::param_bytes);
    let n = bd.locals@.len();
    lemma_puts(w, b, p, n, e, rr);
    lemma_puts(w, b, p, n, e0, rr);
    lemma_call_same(w.m, e0, e, p.c, p.c.stk.last(), t, dest, next, bd, call_bytes(w.m, bd, t.vs)->Some_0);
}

/// The memory with the new locals is a later one, in which all is where it was.
pub proof fn lemma_grown_more(m: MirCrate, e: EEnv, bd: Body, args: Seq<Seq<AB>>, b: Bk, x: Cx, mem2: Mem, n: nat)
    requires new_locals(m, e, x.v.mem, bd, args, n) matches Ok((m1, _)) && m1 == mem2, crate::ef_term::kept(x.v, more(x, mem2, n).v),
    ensures grown(b, x.v, more(x, mem2, n).v), mem2.objs.len() == x.v.mem.objs.len() + n, mem2.maps == x.v.mem.maps,
{
    lemma_locals_new(m, e, x.v.mem, bd, args, n);
    let (v, v2) = (x.v, more(x, mem2, n).v);
    assert(older(v.mem, mem2)) by {
        reveal(older);
        assert(v.mem.log =~= mem2.log.take(v.mem.log.len() as int));
        assert(v.mem.maps =~= mem2.maps.take(v.mem.maps.len() as int));
        assert forall|k: int| 0 <= k < v.mem.objs.len() implies aged(#[trigger] v.mem.objs[k], mem2.objs[k], v.mem.log.len() == mem2.log.len()) by { assert(mem2.objs[k] == v.mem.objs[k]); }
    }
    lemma_older_new(v.mem, mem2);
    assert forall|i: int| 0 <= i < v2.ob.len() implies v.ob.contains(#[trigger] v2.ob[i]) || v.mem.objs.len() <= v2.ob[i] < mem2.objs.len() by { if i < v.ob.len() { assert(v2.ob[i] == v.ob[i]); } }
    assert forall|k: int| 0 <= k < v.mem.objs.len() implies same_shape(v.mem.objs[k], #[trigger] v2.mem.objs[k]) && (b.rest.contains(k as nat) ==> v2.mem.objs[k] == v.mem.objs[k]) by { assert(mem2.objs[k] == v.mem.objs[k]); }
}

/// There is room for the new locals.
pub proof fn lemma_room_for(ns: Seq<Node>, st: SSt, r: SSt, b: Bk, v: Vw, p: Pt, n: nat)
    requires mir_ok(ns, st, b, v, p), roomy(b), r.frs@.len() > 0, r.frs@.drop_last() == st.frs@, r.frs@.last().locs@.len() == n, count(r.frs@) <= PER,
    ensures b.f + locs_of(p.c.stk).len() + n <= MOST,
{
    hide(obs_ok);
    hide(mark_ok);
    hide(laid);
    assert forall|i: int| 0 <= i < st.frs@.len() implies (#[trigger] st.frs@[i]).locs@.len() == p.c.stk[b.low.len() + i].locs.len() by { assert(fr_ok(v, ns, b.q, st.frs@[i], p.c.stk[b.low.len() + i])); }
    lemma_count(b.low, st.frs@, p.c.stk);
}

/// `ef_term::thm_called` in the environment that has the choices `put_many` alone.
pub proof fn lemma_called_there(w: Side, bd: Body, t: Tgt, dest: Option<Pl>, next: Option<nat>, ns: Seq<Node>, st: SSt, r: SSt, b: Bk, v: Vw, p: Pt, j: usize, cs: Seq<Vec<Ck>>, zs: Seq<(usize, u64)>, sd: Option<SPl>, nx: Option<usize>, e: EEnv)
    requires mir_ok(ns, st, b, v, p), roomy(b), runs_body(w.m, bd, t, dest, next, ns, st, r, b.q, v, j, cs, zs, sd, nx), under(w, e, put_many(b, p, bd.locals@.len(), put_as(b, st, r))),
    ensures
        match call(w.m, e, p.c, p.c.mem, p.c.stk.last(), t, dest, next) {
            St::Go(c2) => ({ let x2 = more(cx_of(b, v), c2.mem, bd.locals@.len()); st_ok(x2, ns, b.q, r, c2) && laid(c2.mem, v.l, b.f, locs_of(c2.stk)) && crate::ef_term::kept(v, x2.v) }),
            St::Halt(o) => o == EOut::Stop(Er::Ub(Uk::Abi), p.c.io),
        },
{
    hide(mir_ok);
    hide(st_ok);
    hide(laid);
    hide(under);
    hide(put_many);
    hide(crate::ef_place::sized);
    hide(crate::ef_term::kept);
    hide(call);
    hide(call_bytes);
    hide(args_ok);
    hide(leaf_of);
    hide(panics);
    hide(puts);
    hide(dest_ok);
    let (n, fr, x) = (bd.locals@.len(), p.c.stk.last(), cx_of(b, v));
    lemma_have(ns, st, b, v, p);
    let rr = put_as(b, st, r);
    lemma_puts(w, b, p, n, e, rr);
    lemma_room_for(ns, st, r, b, v, p, n);
    assert(p.c.stk.update(p.c.stk.len() - 1, fr) =~= p.c.stk);
    assert(mid(p.c, p.c.mem, fr) == p.c);
    assert(locs_at(p.c.stk, fr) == locs_of(p.c.stk));
    lemma_put_as(w.m, bd, b, st, r, j, cs, zs, sd, nx);
    thm_called(x, ns, b.q, st, r, b.f, w.m, e, p.c, fr, t, dest, next, bd, rr, j, cs, zs, sd, nx);
}

/// **A call of a function with a body, from one pair.**
pub proof fn thm_call_at(w: Side, bd: Body, t: Tgt, dest: Option<Pl>, next: Option<nat>, ns: Seq<Node>, st: SSt, r: SSt, b: Bk, v: Vw, p: Pt, j: usize, cs: Seq<Vec<Ck>>, zs: Seq<(usize, u64)>, sd: Option<SPl>, nx: Option<usize>)
    requires mir_ok(ns, st, b, v, p), roomy(b), runs_body(w.m, bd, t, dest, next, ns, st, r, b.q, v, j, cs, zs, sd, nx),
    ensures exists|ch1: Ch, o: St| #[trigger] call_at(w, t, dest, next, ns, r, b, p, ch1, o),
{
    hide(mir_ok);
    hide(st_ok);
    hide(laid);
    hide(crate::ef_term::kept);
    hide(call);
    hide(call_bytes);
    hide(new_locals);
    hide(grown);
    hide(args_ok);
    hide(dest_ok);
    hide(plain);
    hide(called);
    hide(sizes_of);
    hide(locals_fit);
    hide(put_many);
    hide(under);
    let (n, fr) = (bd.locals@.len(), p.c.stk.last());
    let rr = put_as(b, st, r);
    let ch1 = put_many(b, p, n, rr);
    let e0 = spot(w.fx, ch1, nums_of(ch1));
    lemma_have(ns, st, b, v, p);
    assert(under(w, e0, ch1)) by { reveal(under); lemma_ch_refl(ch1); assert(agrees(nums_of(ch1), ch1)); }
    assert(ch_le(p.ch, ch1)) by { reveal(put_many); assert(p.ch.ob =~= ch1.ob.take(p.ch.ob.len() as int)); lemma_ch_refl(p.ch); }
    lemma_called_there(w, bd, t, dest, next, ns, st, r, b, v, p, j, cs, zs, sd, nx, e0);
    lemma_one_end(w, b, p, bd, t, dest, next, e0, e0, rr);
    let o = call(w.m, e0, p.c, p.c.mem, fr, t, dest, next);
    assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies call(w.m, e, p.c, p.c.mem, fr, t, dest, next) == o by { lemma_one_end(w, b, p, bd, t, dest, next, e, e0, rr); }
    assert(r.log@ == st.log@) by { reveal(called); }
    if let St::Go(c2) = o { lemma_go_on(w.m, bd, t, ns, st, r, b, v, p, ch1, e0, c2); }
    assert(call_at(w, t, dest, next, ns, r, b, p, ch1, o));
}

/// The configuration after the call is again the piece's.
pub proof fn lemma_go_on(m: MirCrate, bd: Body, t: Tgt, ns: Seq<Node>, st: SSt, r: SSt, b: Bk, v: Vw, p: Pt, ch1: Ch, e0: EEnv, c2: Cfg)
    requires
        mir_ok(ns, st, b, v, p), r.log@ == st.log@, ch1 == put_many(b, p, bd.locals@.len(), put_as(b, st, r)), call_bytes(m, bd, t.vs) is Some,
        new_locals(m, e0, p.c.mem, bd, call_bytes(m, bd, t.vs)->Some_0, bd.locals@.len()) matches Ok((m1, _)) && c2.mem == m1, c2.stk.len() == p.c.stk.len() + 1, c2.stk.drop_last() == p.c.stk.update(p.c.stk.len() - 1, p.c.stk.last()),
        ({ let x2 = more(cx_of(b, v), c2.mem, bd.locals@.len()); st_ok(x2, ns, b.q, r, c2) && laid(c2.mem, v.l, b.f, locs_of(c2.stk)) && crate::ef_term::kept(v, x2.v) }),
    ensures exists|v1: Vw| mir_ok(ns, r, b, v1, #[trigger] at_v(p, ch1, c2, v1)),
{
    hide(mir_ok);
    hide(st_ok);
    hide(laid);
    hide(crate::ef_term::kept);
    hide(new_locals);
    hide(grown);
    hide(call_bytes);
    hide(ends_so);
    let (n, x) = (bd.locals@.len(), cx_of(b, v));
    let v2 = more(x, c2.mem, n).v;
    lemma_have(ns, st, b, v, p);
    lemma_grown_more(m, e0, bd, call_bytes(m, bd, t.vs)->Some_0, b, x, c2.mem, n);
    assert(cx_of(b, v2) == more(x, c2.mem, n));
    assert(ends_so(b, mid(p.c, p.c.mem, p.c.stk.last())));
    lemma_end_stays(b, p.c, c2);
    assert(ch1.ob.len() == p.ch.ob.len() + n);
    assert(ends_so(b, c2) ==> b.low.len() < c2.stk.len() && (c2.stk[b.low.len() as int].dest, c2.stk[b.low.len() as int].next) == b.back) by { reveal(ends_so); }
    assert(n > 0) by { reveal(call_bytes); }
    lemma_grown(ns, st, r, b, v, v2, p, ch1, c2);
    assert(at_v(p, ch1, c2, v2) == (Pt { ch: ch1, c: c2, ..p }));
}

/// An activation more leaves the end of the piece's first one.
pub proof fn lemma_end_stays(b: Bk, c: Cfg, c2: Cfg)
    requires c.stk.len() > 0, ends_so(b, mid(c, c.mem, c.stk.last())), c2.stk.len() == c.stk.len() + 1, c2.stk.drop_last() == c.stk.update(c.stk.len() - 1, c.stk.last()),
    ensures ends_so(b, c2),
{
    assert(c2.stk.drop_last()[b.low.len() as int] == c2.stk[b.low.len() as int]);
}

/// These places are aligned.
pub proof fn lemma_put_as(m: MirCrate, bd: Body, b: Bk, st: SSt, r: SSt, j: usize, cs: Seq<Vec<Ck>>, zs: Seq<(usize, u64)>, sd: Option<SPl>, nx: Option<usize>)
    requires locals_fit(m, bd), sizes_of(m, bd, zs), called(st, j, cs, zs, sd, nx, r),
    ensures places_fit(m, bd, put_as(b, st, r)), crate::ef_term::pages(sp0(b.q), st, r, bd.locals@.len(), put_as(b, st, r)),
{
    let rr = put_as(b, st, r);
    assert forall|y: nat| y < bd.locals@.len() implies #[trigger] rr(y) < 4096 && rr(y) % ctmir::sem_eff_ty::szal(m, bd.locals@[y as int].ty)->Some_0.1 == 0 by {
        assert(ctmir::sem_eff_ty::szal(m, bd.locals@[y as int].ty) == Some((zs[y as int].0 as nat, zs[y as int].1 as nat)));
        assert(r.obs@[(st.obs@.len() + y) as int].al == zs[y as int].1);
        crate::ef_term::lemma_page(sp0(b.q), zs[y as int].1 as nat, r.obs@[(st.obs@.len() + y) as int].pos);
    }
}

} // verus!

//! **Room for MIR's locals** (docs/x86/calls.md §2.4): a callee may take at least 16 bytes less of the stack than the one that waits for it, also after a tail jump, and a site has
//! `PER` of MIR's locals at most, so on a stack that is no larger than `DEEP` all of them, with those of the piece that runs, find a place (`ef_seg::roomy`).
use crate::ef_act::*;
use crate::ef_cut::*;
#[cfg(verus_keep_ghost)]
use crate::ef_frame::locs_of;
#[cfg(verus_keep_ghost)]
use crate::ef_inline::count;
use crate::ef_seg::*;
use crate::ef_sim::*;
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::tv_mem::*;
use crate::tv_sym::*;
use ctmir::sem_eff::EFr;
use vstd::prelude::*;

verus! {

/// The most bytes of stack of a run.
pub spec const DEEP: nat = 0x800_0000;

/// No site has more of MIR's locals than a piece may have.
pub open spec fn sites_few(t: Tab) -> bool { forall|k: int| 0 <= k < t.sites.len() ==> count((#[trigger] t.sites[k]).st.frs@) <= PER }

pub open spec fn ample(we: We) -> bool { 0 < we.floor && we.top - we.floor <= DEEP && we.f <= 0x1000_0000 }

/// Activations of MIR that the symbolic ones describe have their locals.
proof fn lemma_count(stk: Seq<EFr>, lo: nat, fs: Seq<SFr>)
    requires lo + fs.len() <= stk.len(), forall|i: int| 0 <= i < fs.len() ==> (#[trigger] fs[i]).locs@.len() == stk[lo + i].locs.len(),
    ensures locs_of(stk.take((lo + fs.len()) as int)).len() == locs_of(stk.take(lo as int)).len() + count(fs),
    decreases fs.len(),
{
    if fs.len() > 0 {
        let gs = fs.drop_last();
        assert forall|i: int| 0 <= i < gs.len() implies (#[trigger] gs[i]).locs@.len() == stk[lo + i].locs.len() by { assert(gs[i] == fs[i]); }
        lemma_count(stk, lo, gs);
        let u = stk.take((lo + fs.len()) as int);
        assert(u.drop_last() =~= stk.take((lo + gs.len()) as int));
        assert(u.last() == stk[lo + fs.len() - 1] && fs.last() == fs[fs.len() - 1]);
    } else { assert(stk.take((lo + fs.len()) as int) =~= stk.take(lo as int)); }
}

/// What the function of `z` may still take of the stack.
pub open spec fn needs(t: Tab, z: Up, stk: Seq<EFr>) -> int { down(t.funs[z.f as int], times(stk.take(z.lo as int), t.funs[z.f as int].inst as nat)) }

/// Fewer than `LEVELS` activations of its instance are below it.
pub open spec fn afloat(t: Tab, z: Up, stk: Seq<EFr>) -> bool { times(stk.take(z.lo as int), t.funs[z.f as int].inst as nat) < LEVELS }

/// From an activation that waits to the one above it.
proof fn lemma_level(t: Tab, b: Bk, a: Act, z: Up, stk: Seq<EFr>)
    requires act_ok(t, a), link(t, a, z), act_mir(t, a, b.kn, b.mem0, b.l0, stk), afloat(t, up_of(t, a), stk), afloat(t, z, stk),
    ensures needs(t, z, stk) + 16 <= needs(t, up_of(t, a), stk), locs_of(stk.take(z.lo as int)).len() == locs_of(stk.take(a.lo as int)).len() + count(site(t, a).st.frs@),
{
    let (fs, u) = (site(t, a).st.frs@, fun(t, a));
    assert(has_left(u, t.funs[z.f as int], z.f == site(t, a).f, 0) && z.lo == a.lo + fs.len() && fs.len() > 0 && fs[0].inst == u.inst) by { reveal(act_ok); reveal(link); }
    assert(a.lo + fs.len() < stk.len()) by { reveal(act_mir); }
    assert forall|j: int| 0 <= j < fs.len() implies (#[trigger] fs[j]).locs@.len() == stk[a.lo + j].locs.len() by { reveal(act_mir); }
    assert(stk[a.lo as int].inst == u.inst) by { reveal(act_mir); assert(fr_ok(vw(b.kn, b.mem0, b.l0, a), site(t, a).a.ns@, q_of(a.vs), site(t, a).st.frs@[0], stk[(a.lo + 0) as int])); }
    lemma_times(stk, a.lo as int, z.lo as int, u.inst as nat);
    lemma_down(u, t.funs[z.f as int], z.f == site(t, a).f, 0, times(stk.take(a.lo as int), u.inst as nat), times(stk.take(z.lo as int), t.funs[z.f as int].inst as nat));
    lemma_count(stk, a.lo, fs);
}

/// None of them is `LEVELS` deep in activations of its own instance.
proof fn lemma_afloat(t: Tab, we: We, b: Bk, acts: Seq<Act>, u: Up, stk: Seq<EFr>, i: int)
    requires waits(t, acts, u, b.kn, b.mem0, b.l0, stk, b.s0.mem), all_stood(t, we, acts), 0 <= i < acts.len(),
    ensures afloat(t, up_of(t, acts[i]), stk), needs(t, up_of(t, acts[i]), stk) <= we.top - we.floor,
{
    assert(act_mir(t, acts[i], b.kn, b.mem0, b.l0, stk)) by { reveal(waits); }
    assert(stood(t, we, acts, i));
    reveal(act_mir);
    reveal(stands);
}

proof fn lemma_link_of(t: Tab, acts: Seq<Act>, u: Up, i: int)
    requires chain(t, acts, u), 0 <= i < acts.len(),
    ensures act_ok(t, acts[i]), link(t, acts[i], above(t, acts, u, i)),
{
    reveal(chain);
    assert(act_ok(t, acts[i]));
}

proof fn lemma_sum(n: nat, c: nat, d: int, e: int)
    requires 16 * n <= PER * d, c <= PER, e >= d + 16,
    ensures 16 * (n + c) <= PER * e,
{
    assert(PER * e >= PER * (d + 16)) by (nonlinear_arith) requires e >= d + 16, PER >= 0;
    assert(PER * (d + 16) == PER * d + PER * 16) by (nonlinear_arith);
}

/// The activation above `acts[i]`: the locals below it are few for the stack that its callers do without.
proof fn lemma_above(t: Tab, we: We, b: Bk, acts: Seq<Act>, u: Up, stk: Seq<EFr>, i: int)
    requires
        chain(t, acts, u), waits(t, acts, u, b.kn, b.mem0, b.l0, stk, b.s0.mem), sites_few(t), all_stood(t, we, acts), -1 <= i < acts.len(), afloat(t, u, stk), needs(t, u, stk) <= we.top - we.floor,
    ensures ({
        let z = above(t, acts, u, i);
        needs(t, z, stk) <= we.top - we.floor && 16 * locs_of(stk.take(z.lo as int)).len() <= PER * (we.top - we.floor - needs(t, z, stk))
    }),
    decreases i + 1,
{
    let (z, all) = (above(t, acts, u, i), we.top - we.floor);
    if i + 1 < acts.len() { lemma_afloat(t, we, b, acts, u, stk, i + 1); }
    if i < 0 {
        assert(rooted(t, acts, u)) by { reveal(chain); }
        reveal(rooted);
        assert(stk.take(0) =~= Seq::<EFr>::empty());
        assert(0 <= PER * (all - needs(t, z, stk))) by (nonlinear_arith) requires all - needs(t, z, stk) >= 0;
    } else {
        lemma_above(t, we, b, acts, u, stk, i - 1);
        let a = acts[i];
        assert(above(t, acts, u, i - 1) == up_of(t, a));
        lemma_afloat(t, we, b, acts, u, stk, i);
        lemma_link_of(t, acts, u, i);
        assert(a.t < t.sites.len()) by { reveal(act_ok); }
        assert(act_mir(t, a, b.kn, b.mem0, b.l0, stk)) by { reveal(waits); }
        lemma_level(t, b, a, z, stk);
        assert(count(site(t, a).st.frs@) <= PER);
        lemma_sum(locs_of(stk.take(a.lo as int)).len(), count(site(t, a).st.frs@), all - needs(t, up_of(t, a), stk), all - needs(t, z, stk));
    }
}

/// **Every piece has room for its locals.**
pub proof fn thm_roomy(t: Tab, we: We, f: nat, b: Bk)
    requires begun(t, we, f, b), sites_few(t), ample(we),
    ensures roomy(b),
{
    reveal(begun);
    let (acts, stk) = choose|acts: Seq<Act>, stk: Seq<EFr>| #[trigger] starts(t, acts, me(f, b), t.funs[f as int].hs@, b, stk) && all_stood(t, we, acts);
    let (z, all) = (me(f, b), we.top - we.floor);
    assert(b.low == stk.take(z.lo as int));
    assert(afloat(t, z, stk) && needs(t, z, stk) <= all) by { reveal(stands); }
    lemma_above(t, we, b, acts, z, stk, acts.len() - 1);
    lemma_down_need(t.funs[f as int], times(b.low, t.funs[f as int].inst as nat));
    let n = locs_of(b.low).len();
    assert(16 * n <= PER * DEEP) by (nonlinear_arith) requires 16 * n <= PER * (all - needs(t, z, stk)), all <= DEEP, needs(t, z, stk) >= 0, PER >= 0;
}

} // verus!

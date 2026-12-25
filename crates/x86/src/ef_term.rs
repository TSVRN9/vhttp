//! **Activations on terms** (docs/x86/calls.md §2.1, stage E4): what a call, a return, `StorageLive`, `StorageDead` and a jump do to the symbolic state
//! `ef_state::SSt`. `ef_frame` says what they do to MIR's memory and where the new objects lie; here the state after is that of the configuration after.
//!
//! Every new local is private. The values of the arguments and of the result are the caller's (`bytes.md`): they come as chunks, and `kept` says that chunks,
//! pointers and places mean the same after the step.
#[cfg(verus_keep_ghost)]
use crate::abi_pass::byte_of;
#[cfg(verus_keep_ghost)]
use crate::ef_begin::{small, MOST};
#[cfg(verus_keep_ghost)]
use crate::ef_frame::*;
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::whole_objs;
#[cfg(verus_keep_ghost)]
use crate::ef_mem::{private, thm_local};
#[cfg(verus_keep_ghost)]
use crate::ef_place::{grown, lemma_seats_grown, seats, sized};
use crate::ef_state::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::*;
use crate::state::MState;
use crate::tv_term::*;
use ctmir::mir::{Body, InstanceKind, MirCrate};
use ctmir::sem_eff::{Cfg, EEnv, EFr, EOut, Mem, Obj, Pl, St, AB};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{blank, kill, kill_all, mshape, new_obj, Er, OKind, Uk};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::leaf_of;
use ctmir::sem_eff_run::Tgt;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{call, init_bytes, live, panics};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::szal;
#[cfg(verus_keep_ghost)]
use ctmir::sem_heap::BShape;
#[cfg(verus_keep_ghost)]
use crate::tv_sym::V_RSP;
use vstd::prelude::*;

verus! {

// ---- what a step keeps ----

/// From `v` to `v2` objects may die and new ones come, and the machine has the old ones where it had them.
pub open spec fn kept(v: Vw, v2: Vw) -> bool {
    &&& v2.kn == v.kn && v2.l == v.l && words_kept(v.kn, v.mem, v.l, v2.mem, v.l)
    &&& v.ob.len() <= v2.ob.len() && forall|i: int| 0 <= i < v.ob.len() ==> #[trigger] v2.ob[i] == v.ob[i]
    &&& v.mem.objs.len() <= v2.mem.objs.len()
    &&& forall|k: int| 0 <= k < v.mem.objs.len() ==> (#[trigger] v2.mem.objs[k]).addr == v.mem.objs[k].addr && v2.mem.objs[k].size == v.mem.objs[k].size && v2.mem.objs[k].kind == v.mem.objs[k].kind && (v2.mem.objs[k].live ==> v.mem.objs[k].live)
}

/// Chunks keep their meaning.
pub proof fn lemma_cks_kept(v: Vw, v2: Vw, ns: Seq<Node>, q: Rho, cs: Seq<Ck>, bs: Seq<AB>)
    requires kept(v, v2), cks_ok(v, ns, q, cs, bs),
    ensures cks_ok(v2, ns, q, cs, bs),
    decreases cs.len(),
{
    hide(ptr_rep);
    if cs.len() > 0 {
        let u = bs.take(cs[0].n as int);
        assert(ck_ok(v2, ns, q, cs[0], u)) by {
            if let CK::Word(t) = cs[0].k {
                let rd = |i: int| byte_of(val(ns, q, t), i);
                assert forall|i: int| 0 <= i < u.len() implies #[trigger] byte_rep(v2.kn, v2.mem, v2.l, u, 0, i, rd) by { assert(byte_rep(v.kn, v.mem, v.l, u, 0, i, rd)); }
            }
        }
        lemma_cks_kept(v, v2, ns, q, cs.drop_first(), bs.skip(cs[0].n as int));
    }
}

/// So do places.
pub proof fn lemma_pl_kept(v: Vw, v2: Vw, ns: Seq<Node>, q: Rho, a: SPl, p: Pl)
    requires kept(v, v2), pl_ok(v, ns, q, a, p),
    ensures pl_ok(v2, ns, q, a, p),
{
    hide(ptr_rep);
}

/// The locals that are known to live still do.
#[verifier::opaque]
pub open spec fn lasts(a: SFr, f: EFr, m2: Mem) -> bool { forall|i: int| 0 <= i < f.locs.len() && (#[trigger] a.locs@[i] matches LK::Pub(_, _, h) && h) ==> m2.objs[f.locs[i] as int].live }

pub proof fn lemma_lasts(v: Vw, ns: Seq<Node>, q: Rho, a: SFr, f: EFr, m2: Mem)
    requires fr_ok(v, ns, q, a, f), forall|i: int| 0 <= i < f.locs.len() && v.mem.objs[#[trigger] f.locs[i] as int].live ==> m2.objs[f.locs[i] as int].live,
    ensures lasts(a, f, m2),
{
    hide(pl_ok);
    reveal(lasts);
    assert forall|i: int| 0 <= i < f.locs.len() && (#[trigger] a.locs@[i] matches LK::Pub(_, _, h) && h) implies m2.objs[f.locs[i] as int].live by { assert(loc_ok(v, ns, q, a.locs@[i], f.locs[i])); }
}

/// The frames of a stack where only locals of the last activation die: those before it.
proof fn lemma_lasts_low(v: Vw, ns: Seq<Node>, q: Rho, a: SFr, stk: Seq<EFr>, i: int, m2: Mem)
    requires
        crate::ef_frame::once(locs_of(stk)), 0 <= i < stk.len() - 1, fr_ok(v, ns, q, a, stk[i]),
        forall|k: nat| k < v.mem.objs.len() && v.mem.objs[k as int].live && !stk.last().locs.contains(k) ==> (#[trigger] m2.objs[k as int]).live,
    ensures lasts(a, stk[i], m2),
{
    hide(pl_ok);
    let f = stk[i];
    assert forall|n: int| 0 <= n < f.locs.len() && v.mem.objs[#[trigger] f.locs[n] as int].live implies m2.objs[f.locs[n] as int].live by {
        assert(loc_ok(v, ns, q, a.locs@[n], f.locs[n]));
        if stk.last().locs.contains(f.locs[n]) {
            let k = choose|k: int| 0 <= k < stk.last().locs.len() && stk.last().locs[k] == f.locs[n];
            crate::ef_frame::lemma_locals_two(stk, i, n, stk.len() - 1, k);
        }
    }
    lemma_lasts(v, ns, q, a, f, m2);
}

/// Of the last one, all but the one that dies.
proof fn lemma_lasts_top(v: Vw, ns: Seq<Node>, q: Rho, a: SFr, stk: Seq<EFr>, n: int, m2: Mem)
    requires
        crate::ef_frame::once(locs_of(stk)), stk.len() > 0, fr_ok(v, ns, q, a, stk.last()), 0 <= n < stk.last().locs.len(), a.locs@[n] matches LK::Pub(_, _, h) ==> !h,
        forall|k: nat| k < v.mem.objs.len() && v.mem.objs[k as int].live && k != stk.last().locs[n] ==> (#[trigger] m2.objs[k as int]).live,
    ensures lasts(a, stk.last(), m2),
{
    hide(pl_ok);
    reveal(lasts);
    let f = stk.last();
    assert forall|i: int| 0 <= i < f.locs.len() && (#[trigger] a.locs@[i] matches LK::Pub(_, _, h) && h) implies m2.objs[f.locs[i] as int].live by {
        assert(loc_ok(v, ns, q, a.locs@[i], f.locs[i]));
        let z = stk.len() - 1;
        if i < n { crate::ef_frame::lemma_locals_two(stk, z, i, z, n); } else { assert(i != n); crate::ef_frame::lemma_locals_two(stk, z, n, z, i); }
    }
}

/// And activations.
pub proof fn lemma_fr_kept(v: Vw, v2: Vw, ns: Seq<Node>, q: Rho, a: SFr, f: EFr)
    requires kept(v, v2), fr_ok(v, ns, q, a, f), lasts(a, f, v2.mem),
    ensures fr_ok(v2, ns, q, a, f),
{
    hide(ptr_rep);
    hide(pl_ok);
    if !a.out { if let (Some(d), Some(p)) = (a.dest, f.dest) { lemma_pl_kept(v, v2, ns, q, d, p); } }
    assert forall|i: int| 0 <= i < f.locs.len() implies loc_ok(v2, ns, q, #[trigger] a.locs@[i], f.locs[i]) by {
        assert(loc_ok(v, ns, q, a.locs@[i], f.locs[i]));
        assert(v2.mem.objs[f.locs[i] as int].live ==> v.mem.objs[f.locs[i] as int].live);
        reveal(lasts);
    }
}

pub proof fn lemma_live_all(v: Vw, v2: Vw, ns: Seq<Node>, q: Rho, a: SFr, f: EFr)
    requires fr_ok(v, ns, q, a, f), forall|k: nat| k < v.mem.objs.len() && v.mem.objs[k as int].live ==> (#[trigger] v2.mem.objs[k as int]).live,
    ensures lasts(a, f, v2.mem),
{
    hide(pl_ok);
    assert forall|i: int| 0 <= i < f.locs.len() && v.mem.objs[#[trigger] f.locs[i] as int].live implies v2.mem.objs[f.locs[i] as int].live by { assert(loc_ok(v, ns, q, a.locs@[i], f.locs[i])); }
    lemma_lasts(v, ns, q, a, f, v2.mem);
}

/// And all of them.
pub proof fn lemma_frs_kept(v: Vw, v2: Vw, ns: Seq<Node>, q: Rho, a: Seq<SFr>, f: Seq<EFr>, w: int)
    requires kept(v, v2), forall|k: nat| k < v.mem.objs.len() && v.mem.objs[k as int].live ==> (#[trigger] v2.mem.objs[k as int]).live, w >= 0, f.len() == w + a.len(), forall|i: int| 0 <= i < a.len() ==> fr_ok(v, ns, q, #[trigger] a[i], f[w + i]),
    ensures forall|i: int| 0 <= i < a.len() ==> fr_ok(v2, ns, q, #[trigger] a[i], f[w + i]),
{
    hide(kept);
    hide(fr_ok);
    assert forall|i: int| 0 <= i < a.len() implies fr_ok(v2, ns, q, #[trigger] a[i], f[w + i]) by { lemma_live_all(v, v2, ns, q, a[i], f[w + i]); lemma_fr_kept(v, v2, ns, q, a[i], f[w + i]); }
}

/// `mem2` is `mem` with the objects of `gone` dead.
pub open spec fn less(mem: Mem, mem2: Mem, gone: spec_fn(nat) -> bool) -> bool {
    mem2.objs.len() == mem.objs.len() && forall|k: int| 0 <= k < mem.objs.len() ==> #[trigger] mem2.objs[k] == (Obj { live: mem.objs[k].live && !gone(k as nat), ..mem.objs[k] })
}

/// The private objects with those of `gone` dead.
pub open spec fn less_obs(v: Vw, obs: Seq<Ob>, obs2: Seq<Ob>, gone: spec_fn(nat) -> bool) -> bool {
    obs2.len() == obs.len() && forall|i: int| 0 <= i < obs.len() ==> ((#[trigger] obs2[i]).live ==> obs2[i].cs@ == obs[i].cs@) && obs2[i].al == obs[i].al && obs2[i].pos == obs[i].pos && obs2[i].live == (obs[i].live && !gone(v.ob[i]))
}

proof fn lemma_obs_less(v: Vw, mem2: Mem, ns: Seq<Node>, q: Rho, obs: Seq<Ob>, obs2: Seq<Ob>, gone: spec_fn(nat) -> bool)
    requires obs_ok(v, ns, q, obs), less(v.mem, mem2, gone), less_obs(v, obs, obs2, gone), kept(v, Vw { mem: mem2, ..v }),
    ensures obs_ok(Vw { mem: mem2, ..v }, ns, q, obs2),
{
    hide(cks_ok);
    let v2 = Vw { mem: mem2, ..v };
    assert forall|i: int| 0 <= i < obs2.len() implies private(mem2, v.l, #[trigger] v2.ob[i]) && (obs2[i].live ==> mem2.objs[v2.ob[i] as int].live) && mem2.objs[v2.ob[i] as int].align == obs2[i].al
        && (obs2[i].live ==> cks_ok(v2, ns, q, obs2[i].cs@, mem2.objs[v2.ob[i] as int].bytes)) by {
        assert(private(v.mem, v.l, v.ob[i]));
        assert(mem2.objs[v.ob[i] as int].kind == v.mem.objs[v.ob[i] as int].kind);
        if obs2[i].live { lemma_cks_kept(v, v2, ns, q, obs[i].cs@, v.mem.objs[v.ob[i] as int].bytes); }
    }
}

/// Who dies in `kill_all`.
pub proof fn lemma_who_dies(mem: Mem, ids: Seq<nat>, n: nat)
    requires n <= ids.len(),
    ensures less(mem, kill_all(mem, ids, n), |k: nat| ids.take(n as int).contains(k)),
    decreases n,
{
    let g = |k: nat| ids.take(n as int).contains(k);
    if n == 0 {
        assert forall|k: int| 0 <= k < mem.objs.len() implies #[trigger] kill_all(mem, ids, n).objs[k] == (Obj { live: mem.objs[k].live && !g(k as nat), ..mem.objs[k] }) by {}
    } else {
        let h = (n - 1) as nat;
        lemma_who_dies(mem, ids, h);
        let (a, b) = (ids.take(h as int), ids.take(n as int));
        assert(b =~= a.push(ids[h as int]));
        assert forall|k: int| 0 <= k < mem.objs.len() implies #[trigger] kill_all(mem, ids, n).objs[k] == (Obj { live: mem.objs[k].live && !g(k as nat), ..mem.objs[k] }) by {
            assert(b.contains(k as nat) <==> a.contains(k as nat) || k == ids[h as int]) by {
                if a.contains(k as nat) { let i = choose|i: int| 0 <= i < a.len() && a[i] == k; assert(b[i] == k); }
                if k == ids[h as int] { assert(b[h as int] == k); }
                if b.contains(k as nat) { let i = choose|i: int| 0 <= i < b.len() && b[i] == k; if i < h { assert(a[i] == k); } }
            }
            assert(kill_all(mem, ids, h).objs[k].live == (mem.objs[k].live && !a.contains(k as nat)));
        }
    }
}

// ---- the mark ----

/// The mark stays true while no private object and no local comes.
pub proof fn lemma_mark_same(v: Vw, v2: Vw, st: SSt, r: SSt, stk: Seq<EFr>, stk2: Seq<EFr>, lo: nat)
    requires mark_ok(v, st, stk, lo), v2.ob == v.ob, r.mark == st.mark, stk2.len() <= stk.len(), forall|i: int| 0 <= i < stk2.len() ==> #[trigger] stk2[i].locs == stk[i].locs,
    ensures mark_ok(v2, r, stk2, lo),
{
    let (n, o) = (r.mark.0 as int, r.mark.1 as int);
    if o < v.ob.len() {
        assert forall|i: int, x: int| 0 <= i < n && lo + i < stk2.len() && 0 <= x < stk2[lo + i].locs.len() implies #[trigger] stk2[lo + i].locs[x] < v.ob[o] by {
            assert(stk2[lo + i].locs == stk[lo + i].locs);
            assert(stk[lo + i].locs[x] < v.ob[o]);
        }
    }
}

/// A new private object takes the mark away until the next call.
proof fn lemma_mark_none(v: Vw, st: SSt, stk: Seq<EFr>, lo: nat)
    requires st.mark.1 >= v.ob.len(),
    ensures mark_ok(v, st, stk, lo),
{
}

/// A call sets it: all that was there is older than the callee's locals.
proof fn lemma_mark_called(x: Cx, ns: Seq<Node>, q: Rho, st: SSt, r: SSt, stk: Seq<EFr>, stk2: Seq<EFr>, mem2: Mem, n: nat)
    requires
        obs_ok(x.v, ns, q, st.obs@), stk.len() == x.low.len() + st.frs@.len(), stk2.len() == stk.len() + 1, stk2.drop_last() == stk, r.mark == (st.frs.len(), st.obs.len()),
        forall|i: int| 0 <= i < st.frs@.len() ==> fr_ok(x.v, ns, q, #[trigger] st.frs@[i], stk[x.low.len() + i]),
    ensures mark_ok(more(x, mem2, n).v, r, stk2, x.low.len()),
{
    hide(cks_ok);
    hide(back_ok);
    let (v, v2, lo, o, len) = (x.v, more(x, mem2, n).v, x.low.len(), st.obs@.len() as int, x.v.mem.objs.len());
    if o < v2.ob.len() {
        assert(v2.ob[o] == len);
        assert forall|i: int| 0 <= i < o implies #[trigger] v2.ob[i] < len by { assert(private(v.mem, v.l, v.ob[i])); }
        assert forall|i: int, y: int| 0 <= i < st.frs@.len() && lo + i < stk2.len() && 0 <= y < stk2[lo + i].locs.len() implies #[trigger] stk2[lo + i].locs[y] < len by {
            assert(stk2.drop_last()[lo + i] == stk2[lo + i]);
            assert(fr_ok(v, ns, q, st.frs@[i], stk[lo + i]));
            assert(loc_ok(v, ns, q, st.frs@[i].locs@[y], stk[lo + i].locs[y]));
        }
    }
}

// ---- a call ----

/// The configuration while the last activation runs as `fr`.
pub open spec fn mid(c: Cfg, mem: Mem, fr: EFr) -> Cfg { Cfg { mem, stk: c.stk.update(c.stk.len() - 1, fr), io: c.io } }

/// `n` more private objects, the last of memory `mem2`.
pub open spec fn more(x: Cx, mem2: Mem, n: nat) -> Cx { Cx { v: Vw { mem: mem2, ob: x.v.ob + next(x.v.mem.objs.len(), n), ..x.v }, ..x } }

/// What local `x` of the callee begins with.
pub open spec fn first_cs(args: Seq<Vec<Ck>>, zs: Seq<(usize, u64)>, x: int) -> Seq<Ck> { if 1 <= x <= args.len() { args[x - 1]@ } else { seq![Ck { n: zs[x].0, k: CK::Un }] } }

/// `r` is `st` after a call of `insts[j]`, whose locals have the sizes `zs`.
pub open spec fn called(st: SSt, j: usize, args: Seq<Vec<Ck>>, zs: Seq<(usize, u64)>, dest: Option<SPl>, nx: Option<usize>, r: SSt) -> bool {
    let (h, n) = (st.obs@.len(), zs.len());
    &&& r.log == st.log && r.mark == (st.frs.len(), st.obs.len()) && r.frs@.len() == st.frs@.len() + 1 && r.frs@.drop_last() == st.frs@
    &&& ({ let f = r.frs@.last(); f.inst == j && f.bb == 0 && !f.out && f.dest == dest && f.next == nx && f.locs@.len() == n && forall|x: int| 0 <= x < n ==> #[trigger] f.locs@[x] == LK::Priv((h + x) as usize) })
    &&& r.obs@.len() == h + n && h + n <= usize::MAX && r.obs@.take(h as int) == st.obs@
    &&& forall|x: int| 0 <= x < n ==> (#[trigger] r.obs@[h + x]).live && r.obs@[h + x].al == zs[x].1 && r.obs@[h + x].cs@ == first_cs(args, zs, x)
}

/// The symbolic state after a call.
pub fn push_call(st: SSt, j: usize, args: Vec<Vec<Ck>>, zs: &Vec<(usize, u64)>, ps: &Vec<u64>, dest: Option<SPl>, nx: Option<usize>) -> (r: Option<SSt>)
    ensures r matches Some(r) ==> called(st, j, args@, zs@, dest, nx, r),
{
    let SSt { mut frs, mut obs, log, hint, .. } = st;
    let mark = (frs.len(), obs.len());
    let (h, n) = (obs.len(), zs.len());
    if n > usize::MAX - h { return None; }
    let mut locs: Vec<LK> = Vec::new();
    let mut x: usize = 0;
    while x < n
        invariant
            0 <= x <= n, n == zs@.len(), h + n <= usize::MAX, h == st.obs@.len(), obs@.len() == h + x, locs@.len() == x, obs@.take(h as int) == st.obs@,
            forall|y: int| 0 <= y < x ==> #[trigger] locs@[y] == LK::Priv((h + y) as usize),
            forall|y: int| 0 <= y < x ==> (#[trigger] obs@[h + y]).live && obs@[h + y].al == zs@[y].1 && obs@[h + y].cs@ == first_cs(args@, zs@, y),
        decreases n - x,
    {
        let cs = if 1 <= x && x <= args.len() { args[x - 1].clone() } else { let mut u: Vec<Ck> = Vec::new(); u.push(Ck { n: zs[x].0, k: CK::Un }); u };
        assert(cs@ =~= first_cs(args@, zs@, x as int));
        let ghost o0 = obs@;
        obs.push(Ob { cs, live: true, al: zs[x].1, pos: if x < ps.len() { ps[x] } else { 0 } });
        locs.push(LK::Priv(h + x));
        proof {
            assert(obs@.take(h as int) =~= o0.take(h as int));
            assert forall|y: int| 0 <= y < x + 1 implies (#[trigger] obs@[h + y]).live && obs@[h + y].al == zs@[y].1 && obs@[h + y].cs@ == first_cs(args@, zs@, y) by { if y < x { assert(obs@[h + y] == o0[h + y]); } }
        }
        x += 1;
    }
    frs.push(SFr { inst: j, bb: 0, locs, out: false, dest, next: nx });
    proof { assert(frs@.drop_last() =~= st.frs@); assert(obs@.take(h as int) =~= obs@.take(h as int)); }
    Some(SSt { frs, obs, log, mark, hint })
}

/// The arguments as chunks.
pub open spec fn args_ok(v: Vw, ns: Seq<Node>, q: Rho, cs: Seq<Vec<Ck>>, args: Seq<Seq<AB>>) -> bool {
    cs.len() == args.len() && forall|i: int| 0 <= i < cs.len() ==> cks_ok(v, ns, q, (#[trigger] cs[i])@, args[i])
}

pub open spec fn sizes_of(m: MirCrate, b: Body, zs: Seq<(usize, u64)>) -> bool {
    zs.len() == b.locals@.len() && forall|x: int| 0 <= x < zs.len() ==> szal(m, (#[trigger] b.locals@[x]).ty) == Some((zs[x].0 as nat, zs[x].1 as nat))
}

pub open spec fn dest_ok(v: Vw, ns: Seq<Node>, q: Rho, a: Option<SPl>, p: Option<Pl>) -> bool {
    match (a, p) { (Some(d), Some(p)) => pl_ok(v, ns, q, d, p), (None, None) => true, _ => false }
}

/// The memory with the locals of a call keeps what was there.
proof fn lemma_entered_kept(x: Cx, m: MirCrate, b: Body, args: Seq<Seq<AB>>, p: nat, r: spec_fn(nat) -> nat, mem2: Mem)
    requires entered(m, b, x.v.mem, x.v.l, args, p, r, mem2), words_kept(x.v.kn, x.v.mem, x.v.l, mem2, x.v.l),
    ensures kept(x.v, more(x, mem2, b.locals@.len()).v),
{
}

/// The private objects after a call.
proof fn lemma_obs_called(x: Cx, ns: Seq<Node>, q: Rho, st: SSt, r: SSt, m: MirCrate, b: Body, args: Seq<Seq<AB>>, p: nat, rr: spec_fn(nat) -> nat, mem2: Mem, j: usize, cs: Seq<Vec<Ck>>, zs: Seq<(usize, u64)>, dest: Option<SPl>, nx: Option<usize>)
    requires
        obs_ok(x.v, ns, q, st.obs@), entered(m, b, x.v.mem, x.v.l, args, p, rr, mem2), kept(x.v, more(x, mem2, b.locals@.len()).v),
        called(st, j, cs, zs, dest, nx, r), sizes_of(m, b, zs), args_ok(x.v, ns, q, cs, args), pages(sp0(q), st, r, b.locals@.len(), rr), locals_fit(m, b), places_fit(m, b, rr),
    ensures obs_ok(more(x, mem2, b.locals@.len()).v, ns, q, r.obs@),
{
    hide(cks_ok);
    hide(kept);
    let (v, v2, h, n, len) = (x.v, more(x, mem2, b.locals@.len()).v, st.obs@.len() as int, b.locals@.len() as int, x.v.mem.objs.len());
    assert forall|i: int| 0 <= i < h implies #[trigger] v2.ob[i] == v.ob[i] && v.ob[i] < len by { assert(private(v.mem, v.l, v.ob[i])); }
    assert forall|i: int| h <= i < h + n implies #[trigger] v2.ob[i] == len + (i - h) by {}
    assert forall|i: int| 0 <= i < h + n implies private(mem2, v.l, #[trigger] v2.ob[i]) && (r.obs@[i].live ==> mem2.objs[v2.ob[i] as int].live) && mem2.objs[v2.ob[i] as int].align == r.obs@[i].al
        && (r.obs@[i].live ==> cks_ok(v2, ns, q, r.obs@[i].cs@, mem2.objs[v2.ob[i] as int].bytes)) by {
        if i < h {
            assert(private(v.mem, v.l, v.ob[i]));
            assert(r.obs@.take(h)[i] == r.obs@[i]);
            assert(mem2.objs[v.ob[i] as int] == v.mem.objs[v.ob[i] as int]);
            if st.obs@[i].live { lemma_cks_kept(v, v2, ns, q, st.obs@[i].cs@, v.mem.objs[v.ob[i] as int].bytes); }
        } else {
            let y = (i - h) as nat;
            assert(private(mem2, v.l, len + y));
            assert(mem2.objs[(len + y) as int] == local_at(m, b, args, p, rr, y));
            assert(r.obs@[h + y].live);
            assert(szal(m, b.locals@[y as int].ty) == Some((zs[y as int].0 as nat, zs[y as int].1 as nat)));
            if 1 <= y <= args.len() { assert(cks_ok(v, ns, q, cs[y - 1]@, args[y - 1])); lemma_cks_kept(v, v2, ns, q, cs[y - 1]@, args[y - 1]); } else { lemma_un(v2, ns, q, zs[y as int].0); }
        }
    }
    let rsp = sp0(q);
    assert forall|i: int| 0 <= i < h + n implies lies(rsp, mem2.objs[#[trigger] v2.ob[i] as int], r.obs@[i].pos) by {
        if i < h { assert(r.obs@.take(h)[i] == r.obs@[i] && mem2.objs[v.ob[i] as int] == v.mem.objs[v.ob[i] as int]); } else {
            let y = (i - h) as nat;
            assert(mem2.objs[(len + y) as int] == local_at(m, b, args, p, rr, y));
            assert(szal(m, b.locals@[y as int].ty) == Some((zs[y as int].0 as nat, zs[y as int].1 as nat)));
            assert(r.obs@[h + y].al == zs[y as int].1 && rr(y) == page_at(rsp, r.obs@[h + y].al as nat, r.obs@[h + y].pos));
            crate::ef_frame::lemma_addr(p + y, rr(y), zs[y as int].0 as nat, zs[y as int].1 as nat);
        }
    }
}

/// The places in a page of the locals of a call are those that `r` has for them.
pub open spec fn pages(rsp: u64, st: SSt, r: SSt, n: nat, rr: spec_fn(nat) -> nat) -> bool {
    forall|y: nat| y < n ==> #[trigger] rr(y) == page_at(rsp, r.obs@[(st.obs@.len() + y) as int].al as nat, r.obs@[(st.obs@.len() + y) as int].pos)
}

/// It is a multiple of the alignment.
pub proof fn lemma_page(rsp: u64, al: nat, pos: u64)
    requires al > 0, 4096nat % al == 0,
    ensures page_at(rsp, al, pos) < 4096, page_at(rsp, al, pos) % al == 0,
{
    let w = down_by(rsp, pos) as int;
    vstd::arithmetic::div_mod::lemma_small_mod(0, al);
    if w % (al as int) == 0 {
        let (a, k) = (al as int, 4096int / al as int);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(4096, a);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(w, 4096);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(w, a);
        assert(w % 4096 == a * (w / a - k * (w / 4096))) by (nonlinear_arith) requires 4096 == a * k, w == 4096 * (w / 4096) + w % 4096, w == a * (w / a);
        vstd::arithmetic::div_mod::lemma_mod_multiples_basic(w / a - k * (w / 4096), a);
        assert((w / a - k * (w / 4096)) * a == a * (w / a - k * (w / 4096))) by (nonlinear_arith);
    }
}

/// One chunk without a value is that many uninitialised bytes.
pub proof fn lemma_un(v: Vw, ns: Seq<Node>, q: Rho, z: usize)
    ensures cks_ok(v, ns, q, seq![Ck { n: z, k: CK::Un }], blank(z as nat)),
{
    let (cs, bs) = (seq![Ck { n: z, k: CK::Un }], blank(z as nat));
    assert(bs.take(z as int) =~= bs);
    assert(cs.drop_first().len() == 0);
    assert(cks_ok(v, ns, q, cs.drop_first(), bs.skip(z as int)));
}

/// One activation more, and the rest as it was.
proof fn lemma_called_st(x: Cx, ns: Seq<Node>, q: Rho, st: SSt, r: SSt, c1: Cfg, c2: Cfg, n: nat)
    requires
        st_ok(x, ns, q, st, c1), kept(x.v, more(x, c2.mem, n).v), c2.io == c1.io, c2.stk == c1.stk.push(c2.stk.last()), whole_objs(c2.mem),
        mem_rep(x.v.kn, c2.mem, x.v.l, virt(x, ns, q, st.log@)), obs_ok(more(x, c2.mem, n).v, ns, q, r.obs@),
        r.mark == (st.frs.len(), st.obs.len()), r.log == st.log, r.frs@.len() == st.frs@.len() + 1, r.frs@.drop_last() == st.frs@, fr_ok(more(x, c2.mem, n).v, ns, q, r.frs@.last(), c2.stk.last()),
        forall|k: nat| k < x.v.mem.objs.len() && x.v.mem.objs[k as int].live ==> (#[trigger] c2.mem.objs[k as int]).live,
    ensures st_ok(more(x, c2.mem, n), ns, q, r, c2),
{
    hide(mark_ok);
    hide(mem_rep);
    hide(whole_objs);
    hide(obs_ok);
    hide(kept);
    hide(fr_ok);
    let (v2, w) = (more(x, c2.mem, n).v, x.low.len() as int);
    assert(c2.stk.take(w) =~= c1.stk.take(w));
    assert(c2.stk.drop_last() =~= c1.stk);
    lemma_mark_called(x, ns, q, st, r, c1.stk, c2.stk, c2.mem, n);
    lemma_frs_kept(x.v, v2, ns, q, st.frs@, c1.stk, w);
    assert forall|i: int| 0 <= i < r.frs@.len() implies fr_ok(v2, ns, q, #[trigger] r.frs@[i], c2.stk[w + i]) by {
        if i < st.frs@.len() { assert(r.frs@.drop_last()[i] == r.frs@[i]); assert(fr_ok(v2, ns, q, st.frs@[i], c1.stk[w + i])); }
    }
}

/// **A call on terms**: where `ef_frame::thm_call` applies, the state with the callee's activation is that of the configuration after, and the layout stays.
pub proof fn thm_called(
    x: Cx, ns: Seq<Node>, q: Rho, st: SSt, r: SSt, f: nat, m: MirCrate, e: EEnv, c: Cfg, fr: EFr, t: Tgt, dest: Option<Pl>, next_bb: Option<nat>, b: Body, rr: spec_fn(nat) -> nat, j: usize,
    cs: Seq<Vec<Ck>>, zs: Seq<(usize, u64)>, sd: Option<SPl>, nx: Option<usize>,
)
    requires
        c.stk.len() > 0, st_ok(x, ns, q, st, mid(c, x.v.mem, fr)), laid(x.v.mem, x.v.l, f, locs_at(c.stk, fr)), !e.strict,
        t.j < m.insts@.len(), ({
            let i = m.insts@[t.j as int];
            &&& (i.kind is Item || i.kind is Shim) && i.body == Some(b) && leaf_of(i) is None && !(panics(i) && next_bb is None)
        }),
        locals_fit(m, b), places_fit(m, b, rr), f + locs_at(c.stk, fr).len() + b.locals@.len() <= MOST,
        puts(e, x.v.mem.objs.len(), f + locs_at(c.stk, fr).len(), rr, b.locals@.len()),
        call_bytes(m, b, t.vs) matches Some(args) && args_ok(x.v, ns, q, cs, args),
        j == t.j, opt_nat(nx, next_bb), dest_ok(x.v, ns, q, sd, dest), sizes_of(m, b, zs), called(st, j, cs, zs, sd, nx, r), pages(sp0(q), st, r, b.locals@.len(), rr),
    ensures
        match call(m, e, c, x.v.mem, fr, t, dest, next_bb) {
            St::Go(c2) => {
                let x2 = more(x, c2.mem, b.locals@.len());
                &&& st_ok(x2, ns, q, r, c2) && laid(c2.mem, x.v.l, f, locs_of(c2.stk)) && kept(x.v, x2.v) && (sized(x.v) ==> sized(x2.v))
            },
            St::Halt(o) => o == EOut::Stop(Er::Ub(Uk::Abi), c.io),
        },
{
    let (v, s) = (x.v, virt(x, ns, q, st.log@));
    assert(mem_rep(v.kn, v.mem, v.l, s) && whole_objs(v.mem) && obs_ok(v, ns, q, st.obs@)) by { reveal(st_ok); }
    thm_call(v.kn, v.mem, v.l, s, f, m, e, c, fr, t, dest, next_bb, b, rr);
    if let St::Go(c2) = call(m, e, c, v.mem, fr, t, dest, next_bb) {
        let (args, p, n) = (call_bytes(m, b, t.vs)->Some_0, f + locs_at(c.stk, fr).len(), b.locals@.len());
        let x2 = more(x, c2.mem, n);
        lemma_entered_kept(x, m, b, args, p, rr, c2.mem);
        lemma_obs_called(x, ns, q, st, r, m, b, args, p, rr, c2.mem, j, cs, zs, sd, nx);
        let c1 = mid(c, v.mem, fr);
        assert(c2.stk == c1.stk.push(c2.stk.last()));
        assert(c2.mem.objs.len() == v.mem.objs.len() + n) by { reveal(entered); }
        assert(zs.len() == n) by { reveal(sizes_of); }
        lemma_new_fr(x, ns, q, st, r, c2, n, dest, sd);
        lemma_called_st(x, ns, q, st, r, c1, c2, n);
        if sized(v) { lemma_sized_called(x, m, b, args, p, rr, c2.mem); }
    }
}

/// The callee's activation.
proof fn lemma_new_fr(x: Cx, ns: Seq<Node>, q: Rho, st: SSt, r: SSt, c2: Cfg, n: nat, dest: Option<Pl>, sd: Option<SPl>)
    requires
        kept(x.v, more(x, c2.mem, n).v), c2.stk.len() > 0, r.frs@.len() > 0, obs_ok(x.v, ns, q, st.obs@), dest_ok(x.v, ns, q, sd, dest), st.obs@.len() + n <= usize::MAX,
        c2.mem.objs.len() == x.v.mem.objs.len() + n,
        ({
            let (a, f) = (r.frs@.last(), c2.stk.last());
            &&& a.inst == f.inst && a.bb == f.bb && opt_nat(a.next, f.next) && a.dest == sd && f.dest == dest && f.locs == next(x.v.mem.objs.len(), n) && a.locs@.len() == n
            &&& forall|y: int| 0 <= y < n ==> #[trigger] a.locs@[y] == LK::Priv((st.obs@.len() + y) as usize)
        }),
    ensures fr_ok(more(x, c2.mem, n).v, ns, q, r.frs@.last(), c2.stk.last()),
{
    hide(pl_ok);
    hide(kept);
    hide(cks_ok);
    let v2 = more(x, c2.mem, n).v;
    if let (Some(d), Some(p)) = (sd, dest) { lemma_pl_kept(x.v, v2, ns, q, d, p); }
    let (a, f) = (r.frs@.last(), c2.stk.last());
    assert forall|y: int| 0 <= y < n implies loc_ok(v2, ns, q, #[trigger] a.locs@[y], f.locs[y]) by { assert(v2.ob[(st.obs@.len() + y) as int] == x.v.mem.objs.len() + y); }
}

/// Objects have died.
proof fn lemma_sized_less(v: Vw, mem2: Mem)
    requires sized(v), grown(v.mem, mem2, v.l), v.mem.objs.len() == mem2.objs.len(),
    ensures sized(Vw { mem: mem2, ..v }),
{
    lemma_seats_grown(v.kn, v.mem, mem2, v.l);
}

/// One has, and a new one is there that is not seen.
proof fn lemma_sized_born(v: Vw, m0: Mem, mem2: Mem, id: nat, o: Obj)
    requires sized(v), m0 == kill(v.mem, id), born(m0, mem2, o), o.addr > 0, o.size <= u64::MAX, (v.l.at)(v.mem.objs.len()) is None,
    ensures sized(Vw { mem: mem2, ob: v.ob.push(v.mem.objs.len()), ..v }),
{
    let v2 = Vw { mem: mem2, ob: v.ob.push(v.mem.objs.len()), ..v };
    lemma_seats_grown(v.kn, v.mem, mem2, v.l);
    assert forall|i: int| 0 <= i < v2.ob.len() && (#[trigger] v2.ob[i]) < mem2.objs.len() implies mem2.objs[v2.ob[i] as int].size <= u64::MAX by { if i < v.ob.len() { assert(v2.ob[i] == v.ob[i]); } }
}

proof fn lemma_sized_called(x: Cx, m: MirCrate, b: Body, args: Seq<Seq<AB>>, p: nat, r: spec_fn(nat) -> nat, mem2: Mem)
    requires sized(x.v), locals_fit(m, b), entered(m, b, x.v.mem, x.v.l, args, p, r, mem2),
    ensures sized(more(x, mem2, b.locals@.len()).v),
{
    let (v2, len) = (more(x, mem2, b.locals@.len()).v, x.v.mem.objs.len());
    assert forall|i: int| 0 <= i < v2.ob.len() && (#[trigger] v2.ob[i]) < mem2.objs.len() implies mem2.objs[v2.ob[i] as int].size <= u64::MAX by {
        if i < x.v.ob.len() { assert(v2.ob[i] == x.v.ob[i]); if x.v.ob[i] >= len { lemma_local_size(m, b, args, p, r, (x.v.ob[i] - len) as nat); assert(mem2.objs[(len + (x.v.ob[i] - len) as nat) as int] == local_at(m, b, args, p, r, (x.v.ob[i] - len) as nat)); } } else {
            let y = (i - x.v.ob.len()) as nat;
            assert(v2.ob[i] == len + y);
            assert(mem2.objs[(len + y) as int] == local_at(m, b, args, p, r, y));
            lemma_local_size(m, b, args, p, r, y);
        }
    }
    assert(grown(x.v.mem, mem2, x.v.l)) by {
        assert forall|k: int| len <= k < mem2.objs.len() implies (#[trigger] mem2.objs[k]).addr > 0 && (x.v.l.at)(k as nat) is None by {
            let y = (k - len) as nat;
            assert(mem2.objs[(len + y) as int] == local_at(m, b, args, p, r, y));
            assert(private(mem2, x.v.l, len + y));
        }
    }
    lemma_seats_grown(x.v.kn, x.v.mem, mem2, x.v.l);
}

proof fn lemma_local_size(m: MirCrate, b: Body, args: Seq<Seq<AB>>, p: nat, r: spec_fn(nat) -> nat, y: nat)
    requires locals_fit(m, b), y < b.locals@.len(),
    ensures local_at(m, b, args, p, r, y).size <= u64::MAX,
{
    assert(szal(m, b.locals@[y as int].ty) is Some);
}

// ---- a return ----

/// The locals of `f` that are private are dead.
pub open spec fn without(f: SFr, obs: Seq<Ob>, obs2: Seq<Ob>) -> bool {
    obs2.len() == obs.len() && forall|i: int| 0 <= i < obs.len() ==> ((#[trigger] obs2[i]).live ==> obs2[i].cs@ == obs[i].cs@) && obs2[i].al == obs[i].al && obs2[i].pos == obs[i].pos && obs2[i].live == (obs[i].live && !f.locs@.contains(LK::Priv(i as usize)))
        && (obs2[i].cs@ == obs[i].cs@ || obs2[i].cs@.len() == 0)
}

/// `obs[i]` dies; its bytes are gone.
fn bury(obs: &mut Vec<Ob>, i: usize)
    requires i < old(obs)@.len(),
    ensures
        final(obs)@.len() == old(obs)@.len(), !final(obs)@[i as int].live, final(obs)@[i as int].al == old(obs)@[i as int].al, final(obs)@[i as int].pos == old(obs)@[i as int].pos, final(obs)@[i as int].cs@.len() == 0,
        forall|k: int| 0 <= k < old(obs)@.len() && k != i ==> #[trigger] final(obs)@[k] == old(obs)@[k],
{
    let (al, pos) = (obs[i].al, obs[i].pos);
    obs.set(i, Ob { cs: Vec::new(), live: false, al, pos });
}

/// The state after the last activation's locals are dead and it is gone; and that activation.
pub fn pop_fr(st: SSt) -> (r: Option<(SSt, SFr)>)
    requires st.obs@.len() <= usize::MAX,
    ensures r matches Some((r, f)) ==> st.frs@.len() > 0 && f == st.frs@.last() && r.frs@ == st.frs@.drop_last() && r.log == st.log && r.mark == st.mark && without(f, st.obs@, r.obs@),
{
    let SSt { mut frs, mut obs, log, mark, hint } = st;
    let f = match frs.pop() { Some(f) => f, None => return None };
    let mut k: usize = 0;
    let n = f.locs.len();
    proof { assert(f.locs@.take(0) =~= seq![]); }
    while k < n
        invariant
            0 <= k <= n, n == f.locs@.len(), obs@.len() == st.obs@.len(),
            forall|i: int| 0 <= i < obs@.len() ==> ((#[trigger] obs@[i]).live ==> obs@[i].cs@ == st.obs@[i].cs@) && obs@[i].al == st.obs@[i].al && obs@[i].pos == st.obs@[i].pos && obs@[i].live == (st.obs@[i].live && !f.locs@.take(k as int).contains(LK::Priv(i as usize)))
                && (obs@[i].cs@ == st.obs@[i].cs@ || obs@[i].cs@.len() == 0),
        decreases n - k,
    {
        let ghost (o0, t0) = (obs@, f.locs@.take(k as int));
        let l = f.locs[k];
        if let LK::Priv(ob) = l { if ob < obs.len() { bury(&mut obs, ob); } }
        k += 1;
        proof {
            let t = f.locs@.take(k as int);
            assert(t =~= t0.push(l));
            assert forall|i: int| 0 <= i < obs@.len() implies ((#[trigger] obs@[i]).live ==> obs@[i].cs@ == st.obs@[i].cs@) && obs@[i].al == st.obs@[i].al && obs@[i].pos == st.obs@[i].pos && obs@[i].live == (st.obs@[i].live && !t.contains(LK::Priv(i as usize)))
                && (obs@[i].cs@ == st.obs@[i].cs@ || obs@[i].cs@.len() == 0) by {
                lemma_push_has(t0, l, LK::Priv(i as usize));
                assert(o0[i].live ==> o0[i].cs@ == st.obs@[i].cs@);
            }
        }
    }
    proof { assert(f.locs@.take(n as int) =~= f.locs@); }
    Some((SSt { frs, obs, log, mark, hint }, f))
}

proof fn lemma_push_has<T>(s: Seq<T>, y: T, z: T)
    ensures s.push(y).contains(z) == (s.contains(z) || y == z),
{
    if s.contains(z) { let i = choose|i: int| 0 <= i < s.len() && s[i] == z; assert(s.push(y)[i] == z); }
    if y == z { assert(s.push(y)[s.len() as int] == z); }
    if s.push(y).contains(z) { let i = choose|i: int| 0 <= i < s.len() + 1 && s.push(y)[i] == z; if i < s.len() { assert(s[i] == z); } }
}

/// The private object `i` is among the activation's locals exactly if MIR's object is, as long as it lives.
proof fn lemma_which(v: Vw, ns: Seq<Node>, q: Rho, obs: Seq<Ob>, a: SFr, f: EFr, i: int)
    requires obs_ok(v, ns, q, obs), fr_ok(v, ns, q, a, f), 0 <= i < obs.len() <= usize::MAX, obs[i].live,
    ensures a.locs@.contains(LK::Priv(i as usize)) == f.locs.contains(v.ob[i]),
{
    hide(cks_ok);
    hide(pl_ok);
    if a.locs@.contains(LK::Priv(i as usize)) {
        let y = choose|y: int| 0 <= y < a.locs@.len() && a.locs@[y] == LK::Priv(i as usize);
        assert(loc_ok(v, ns, q, a.locs@[y], f.locs[y]));
        assert(f.locs[y] == v.ob[i]);
    }
    if f.locs.contains(v.ob[i]) {
        let y = choose|y: int| 0 <= y < f.locs.len() && f.locs[y] == v.ob[i];
        assert(loc_ok(v, ns, q, a.locs@[y], f.locs[y]));
        assert(private(v.mem, v.l, v.ob[i]));
        match a.locs@[y] { LK::Priv(o) => { if o < i { assert(v.ob[o as int] != v.ob[i]); } if i < o { assert(v.ob[i] != v.ob[o as int]); } }, LK::Pub(..) => {} }
    }
}

proof fn lemma_back_kept(v: Vw, v2: Vw, ns: Seq<Node>, q: Rho, a: SFr, f: EFr)
    requires kept(v, v2), fr_ok(v, ns, q, a, f),
    ensures a.out || back_ok(v2, ns, q, a, f),
{
    hide(ptr_rep);
    hide(pl_ok);
    if !a.out { if let (Some(d), Some(p)) = (a.dest, f.dest) { lemma_pl_kept(v, v2, ns, q, d, p); } }
}

/// An activation below the one that is gone.
proof fn lemma_popped_fr(v: Vw, v2: Vw, ns: Seq<Node>, q: Rho, a: SFr, stk: Seq<EFr>, i: int)
    requires kept(v, v2), v2.mem == left(v.mem, stk.last()), 0 <= i < stk.len() - 1, crate::ef_frame::once(locs_of(stk)), fr_ok(v, ns, q, a, stk[i]),
    ensures fr_ok(v2, ns, q, a, stk[i]),
{
    hide(kept);
    hide(fr_ok);
    let locs = stk.last().locs;
    lemma_who_dies(v.mem, locs, locs.len());
    assert(locs.take(locs.len() as int) =~= locs);
    lemma_lasts_low(v, ns, q, a, stk, i, v2.mem);
    lemma_fr_kept(v, v2, ns, q, a, stk[i]);
}

/// **A return on terms**, but for the write of the result: the last activation is gone, its locals are dead. The result, read before, and the place it goes to
/// mean the same after (`kept`).
pub proof fn thm_popped(x: Cx, ns: Seq<Node>, q: Rho, st: SSt, r: SSt, f: nat, c: Cfg, fr: EFr)
    requires
        c.stk.len() > 0, st_ok(x, ns, q, st, mid(c, x.v.mem, fr)), laid(x.v.mem, x.v.l, f, locs_at(c.stk, fr)), st.frs@.len() > 0, st.obs@.len() <= usize::MAX,
        r.frs@ == st.frs@.drop_last(), r.log == st.log, r.mark == st.mark, without(st.frs@.last(), st.obs@, r.obs@),
    ensures ({
        let (mem2, below) = (left(x.v.mem, fr), c.stk.drop_last());
        let x2 = Cx { v: Vw { mem: mem2, ..x.v }, ..x };
        &&& st_ok(x2, ns, q, r, Cfg { mem: mem2, stk: below, io: c.io }) && laid(mem2, x.v.l, f, locs_of(below)) && kept(x.v, x2.v) && (sized(x.v) ==> sized(x2.v))
        &&& st.frs@.last().out || back_ok(x2.v, ns, q, st.frs@.last(), fr)
    }),
{
    hide(sized);
    hide(mark_ok);
    hide(mem_rep);
    hide(laid);
    hide(obs_ok);
    hide(words_kept);
    hide(fr_ok);
    hide(whole_objs);
    let (v, mem2, below, w) = (x.v, left(x.v.mem, fr), c.stk.drop_last(), x.low.len() as int);
    let x2 = Cx { v: Vw { mem: mem2, ..v }, ..x };
    let c1 = mid(c, v.mem, fr);
    assert(crate::ef_frame::once(locs_of(c1.stk))) by { reveal(laid); assert(c1.stk.drop_last() =~= c.stk.drop_last() && c1.stk.last() == fr); }
    let g = |k: nat| fr.locs.contains(k);
    thm_gone(v.kn, v.mem, v.l, virt(x, ns, q, st.log@), f, locs_of(below), fr.locs);
    lemma_who_dies(v.mem, fr.locs, fr.locs.len());
    assert(fr.locs.take(fr.locs.len() as int) =~= fr.locs);
    assert(less(v.mem, mem2, g));
    assert(kept(v, x2.v));
    assert(c1.stk[w + st.frs@.len() - 1] == fr);
    assert(fr_ok(v, ns, q, st.frs@.last(), fr));
    lemma_back_kept(v, x2.v, ns, q, st.frs@.last(), fr);
    if sized(v) { lemma_sized_less(v, mem2); }
    assert(less_obs(v, st.obs@, r.obs@, g)) by {
        assert(v.ob.len() == st.obs@.len()) by { reveal(obs_ok); }
        assert forall|i: int| 0 <= i < st.obs@.len() implies ((#[trigger] r.obs@[i]).live ==> r.obs@[i].cs@ == st.obs@[i].cs@) && r.obs@[i].al == st.obs@[i].al && r.obs@[i].pos == st.obs@[i].pos && r.obs@[i].live == (st.obs@[i].live && !g(v.ob[i])) by {
            if st.obs@[i].live { lemma_which(v, ns, q, st.obs@, st.frs@.last(), fr, i); }
        }
    }
    lemma_obs_less(v, mem2, ns, q, st.obs@, r.obs@, g);
    assert(below.take(w) =~= c1.stk.take(w));
    lemma_mark_same(v, x2.v, st, r, c1.stk, below, x.low.len());
    assert forall|i: int| 0 <= i < r.frs@.len() implies fr_ok(x2.v, ns, q, #[trigger] r.frs@[i], below[w + i]) by {
        assert(fr_ok(v, ns, q, st.frs@[i], c1.stk[w + i]));
        assert(below[w + i] == c1.stk[w + i]);
        lemma_popped_fr(v, x2.v, ns, q, st.frs@[i], c1.stk, w + i);
    }
}

// ---- jumps and storage ----

/// The last activation goes on at block `k`: `Goto`, the branch taken, and the caller after a return.
pub fn jump(st: SSt, k: usize) -> (r: Option<SSt>)
    ensures r matches Some(r) ==> jumped(st, k, r),
{
    let SSt { mut frs, obs, log, mark, hint } = st;
    let f = match frs.pop() { Some(f) => f, None => return None };
    frs.push(SFr { bb: k, ..f });
    proof { assert(frs@ =~= st.frs@.update(st.frs@.len() - 1, SFr { bb: k, ..st.frs@.last() })); }
    Some(SSt { frs, obs, log, mark, hint })
}

pub open spec fn jumped(st: SSt, k: usize, r: SSt) -> bool { st.frs@.len() > 0 && r.obs == st.obs && r.log == st.log && r.mark == st.mark && r.frs@ == st.frs@.update(st.frs@.len() - 1, SFr { bb: k, ..st.frs@.last() }) }

/// **A jump on terms.**
pub proof fn thm_jumped(x: Cx, ns: Seq<Node>, q: Rho, st: SSt, r: SSt, k: usize, c: Cfg)
    requires st_ok(x, ns, q, st, c), jumped(st, k, r),
    ensures st_ok(x, ns, q, r, Cfg { stk: c.stk.update(c.stk.len() - 1, EFr { bb: k as nat, ..c.stk.last() }), ..c }), locs_of(c.stk.update(c.stk.len() - 1, EFr { bb: k as nat, ..c.stk.last() })) == locs_of(c.stk),
{
    hide(mark_ok);
    hide(mem_rep);
    hide(obs_ok);
    hide(whole_objs);
    hide(pl_ok);
    let (w, c2) = (x.low.len() as int, c.stk.update(c.stk.len() - 1, EFr { bb: k as nat, ..c.stk.last() }));
    assert(c2.take(w) =~= c.stk.take(w));
    assert(c2.drop_last() =~= c.stk.drop_last());
    lemma_mark_same(x.v, x.v, st, r, c.stk, c2, x.low.len());
    assert forall|i: int| 0 <= i < r.frs@.len() implies fr_ok(x.v, ns, q, #[trigger] r.frs@[i], c2[w + i]) by { assert(fr_ok(x.v, ns, q, st.frs@[i], c.stk[w + i])); }
}

/// The private object `i`, if the local is one, is dead.
pub open spec fn unloc(l: LK, obs: Seq<Ob>, obs2: Seq<Ob>) -> bool {
    obs2.len() == obs.len() && forall|i: int| 0 <= i < obs.len() ==> ((#[trigger] obs2[i]).live ==> obs2[i].cs@ == obs[i].cs@) && obs2[i].al == obs[i].al && obs2[i].pos == obs[i].pos && obs2[i].live == (obs[i].live && l != LK::Priv(i as usize))
        && (obs2[i].cs@ == obs[i].cs@ || obs2[i].cs@.len() == 0)
}

/// `k`, not known to live.
pub open spec fn hush(k: LK) -> LK { match k { LK::Pub(t, n, _) => LK::Pub(t, n, false), k => k } }

/// Of local `n` of the last activation it is not known.
pub open spec fn hushed(a: Seq<SFr>, n: int, z: Seq<SFr>) -> bool {
    a.len() > 0 && z.len() == a.len() && z.drop_last() == a.drop_last() && hushed1(a.last(), n, z.last())
}

pub open spec fn hushed1(f: SFr, n: int, g: SFr) -> bool { 0 <= n < f.locs@.len() && g.inst == f.inst && g.bb == f.bb && g.out == f.out && g.dest == f.dest && g.next == f.next && g.locs@ == f.locs@.update(n, hush(f.locs@[n])) }

/// `StorageDead` of local `n`.
pub fn dead(st: SSt, n: usize) -> (r: Option<SSt>)
    requires st.obs@.len() <= usize::MAX,
    ensures r matches Some(r) ==> st.frs@.len() > 0 && n < st.frs@.last().locs@.len() && hushed(st.frs@, n as int, r.frs@) && r.log == st.log && r.mark == st.mark && unloc(st.frs@.last().locs@[n as int], st.obs@, r.obs@),
{
    let SSt { mut frs, mut obs, log, mark, hint } = st;
    let SFr { inst, bb, mut locs, out, dest, next } = match frs.pop() { Some(f) => f, None => return None };
    if n >= locs.len() { return None; }
    let k = locs[n];
    if let LK::Priv(ob) = k { if ob < obs.len() { bury(&mut obs, ob); } }
    locs.set(n, match k { LK::Pub(t, z, _) => LK::Pub(t, z, false), k => k });
    frs.push(SFr { inst, bb, locs, out, dest, next });
    proof { assert(frs@.drop_last() =~= st.frs@.drop_last()); }
    Some(SSt { frs, obs, log, mark, hint })
}

proof fn lemma_kill_less(mem: Mem, id: nat)
    ensures less(mem, kill(mem, id), |k: nat| k == id),
{
}

/// The private object of a local is MIR's object of it.
proof fn lemma_unloc_less(v: Vw, ns: Seq<Node>, q: Rho, obs: Seq<Ob>, obs2: Seq<Ob>, l: LK, id: nat)
    requires obs_ok(v, ns, q, obs), loc_ok(v, ns, q, l, id), unloc(l, obs, obs2), obs.len() <= usize::MAX,
    ensures less_obs(v, obs, obs2, |k: nat| k == id),
{
    hide(cks_ok);
    let g = |k: nat| k == id;
    assert forall|i: int| 0 <= i < obs.len() implies ((#[trigger] obs2[i]).live ==> obs2[i].cs@ == obs[i].cs@) && obs2[i].al == obs[i].al && obs2[i].pos == obs[i].pos && obs2[i].live == (obs[i].live && !g(v.ob[i])) by {
        assert(private(v.mem, v.l, v.ob[i]));
        if obs[i].live { match l { LK::Priv(o) => { if o < i { assert(v.ob[o as int] != v.ob[i]); } if i < o { assert(v.ob[i] != v.ob[o as int]); } }, LK::Pub(..) => {} } }
    }
}

proof fn lemma_hushed(v: Vw, ns: Seq<Node>, q: Rho, a: SFr, n: int, g: SFr, f: EFr)
    requires fr_ok(v, ns, q, a, f), hushed1(a, n, g),
    ensures fr_ok(v, ns, q, g, f),
{
    hide(pl_ok);
    assert forall|i: int| 0 <= i < f.locs.len() implies loc_ok(v, ns, q, #[trigger] g.locs@[i], f.locs[i]) by { assert(loc_ok(v, ns, q, a.locs@[i], f.locs[i])); }
}

/// **`StorageDead` on terms.**
pub proof fn thm_dead_st(x: Cx, ns: Seq<Node>, q: Rho, st: SSt, r: SSt, f: nat, c: Cfg, n: nat)
    requires
        st_ok(x, ns, q, st, c), laid(c.mem, x.v.l, f, locs_of(c.stk)), st.frs@.len() > 0, st.obs@.len() <= usize::MAX, n < st.frs@.last().locs@.len(),
        hushed(st.frs@, n as int, r.frs@), r.log == st.log, r.mark == st.mark, unloc(st.frs@.last().locs@[n as int], st.obs@, r.obs@),
    ensures ({
        let mem2 = kill(c.mem, c.stk.last().locs[n as int]);
        let x2 = Cx { v: Vw { mem: mem2, ..x.v }, ..x };
        n < c.stk.last().locs.len() && st_ok(x2, ns, q, r, Cfg { mem: mem2, ..c }) && laid(mem2, x.v.l, f, locs_of(c.stk)) && kept(x.v, x2.v) && (sized(x.v) ==> sized(x2.v))
    }),
{
    hide(sized);
    hide(mark_ok);
    hide(mem_rep);
    hide(laid);
    hide(obs_ok);
    hide(words_kept);
    hide(whole_objs);
    hide(pl_ok);
    let (v, w, a, fr) = (x.v, x.low.len() as int, st.frs@.last(), c.stk.last());
    assert(fr_ok(v, ns, q, st.frs@[st.frs@.len() - 1], c.stk[w + st.frs@.len() - 1]));
    let id = fr.locs[n as int];
    let mem2 = kill(c.mem, id);
    let x2 = Cx { v: Vw { mem: mem2, ..v }, ..x };
    let (h, g) = (locs_of(c.stk.drop_last()).len() as int, |k: nat| k == id);
    assert(locs_of(c.stk)[h + n] == id);
    thm_dead(v.kn, v.mem, v.l, virt(x, ns, q, st.log@), f, locs_of(c.stk), h + n);
    lemma_kill_less(v.mem, id);
    if sized(v) { lemma_sized_less(v, mem2); }
    assert(kept(v, x2.v));
    assert(loc_ok(v, ns, q, a.locs@[n as int], id));
    lemma_unloc_less(v, ns, q, st.obs@, r.obs@, a.locs@[n as int], id);
    lemma_obs_less(v, mem2, ns, q, st.obs@, r.obs@, g);
    lemma_mark_same(v, x2.v, st, r, c.stk, c.stk, x.low.len());
    assert(crate::ef_frame::once(locs_of(c.stk))) by { reveal(laid); }
    assert forall|i: int| 0 <= i < r.frs@.len() implies fr_ok(x2.v, ns, q, #[trigger] r.frs@[i], c.stk[w + i]) by {
        assert(fr_ok(v, ns, q, st.frs@[i], c.stk[w + i]));
        if i < r.frs@.len() - 1 {
            assert(r.frs@.drop_last()[i] == st.frs@.drop_last()[i]);
            lemma_lasts_low(v, ns, q, st.frs@[i], c.stk, w + i, mem2);
        } else {
            lemma_hushed(v, ns, q, a, n as int, r.frs@[i], fr);
            lemma_lasts_top(v, ns, q, r.frs@[i], c.stk, n as int, mem2);
        }
        lemma_fr_kept(v, x2.v, ns, q, r.frs@[i], c.stk[w + i]);
    }
}

/// `r` is `st` after `StorageLive` of local `n`, of `z` bytes: the old object is dead, and a new private one is there.
pub open spec fn anew(st: SSt, n: usize, z: usize, al: u64, r: SSt) -> bool {
    let (w, h) = (st.frs@.len() - 1, st.obs@.len());
    &&& w >= 0 && n < st.frs@.last().locs@.len() && r.log == st.log && r.mark.1 == r.obs@.len() && r.frs@.len() == w + 1 && r.frs@.drop_last() == st.frs@.drop_last()
    &&& ({ let (a, f) = (st.frs@.last(), r.frs@.last()); f.inst == a.inst && f.bb == a.bb && f.out == a.out && f.dest == a.dest && f.next == a.next && f.locs@ == a.locs@.update(n as int, LK::Priv(h as usize)) })
    &&& r.obs@.len() == h + 1 && h < usize::MAX && unloc(st.frs@.last().locs@[n as int], st.obs@, r.obs@.take(h as int))
    &&& r.obs@[h as int].live && r.obs@[h as int].al == al && r.obs@[h as int].cs@ == seq![Ck { n: z, k: CK::Un }]
}

/// `StorageLive`.
pub fn alive(st: SSt, n: usize, z: usize, al: u64, pos: u64) -> (r: Option<SSt>)
    requires st.obs@.len() <= usize::MAX,
    ensures r matches Some(r) ==> anew(st, n, z, al, r),
{
    let SSt { mut frs, mut obs, log, hint, .. } = st;
    let h = obs.len();
    if h == usize::MAX { return None; }
    let SFr { inst, bb, mut locs, out, dest, next } = match frs.pop() { Some(f) => f, None => return None };
    if n >= locs.len() { return None; }
    if let LK::Priv(ob) = locs[n] { if ob < h { bury(&mut obs, ob); } }
    let ghost o1 = obs@;
    let mut u: Vec<Ck> = Vec::new();
    u.push(Ck { n: z, k: CK::Un });
    obs.push(Ob { cs: u, live: true, al, pos });
    locs.set(n, LK::Priv(h));
    frs.push(SFr { inst, bb, locs, out, dest, next });
    proof { assert(frs@.drop_last() =~= st.frs@.drop_last()); assert(obs@.take(h as int) =~= o1); assert(u@ =~= seq![Ck { n: z, k: CK::Un }]); }
    let mark = (0, obs.len());
    Some(SSt { frs, obs, log, mark, hint })
}

/// A new private object and nothing else.
pub open spec fn born(mem: Mem, mem2: Mem, o: Obj) -> bool { mem2.objs == mem.objs.push(o) && mem2.log == mem.log && mem2.maps == mem.maps }

/// The private objects with one more, uninitialised.
proof fn lemma_obs_born(v: Vw, mem2: Mem, ns: Seq<Node>, q: Rho, obs: Seq<Ob>, obs2: Seq<Ob>, o: Obj, z: usize)
    requires
        obs_ok(v, ns, q, obs), born(v.mem, mem2, o), o.live, o.align == obs2.last().al, o.bytes == blank(z as nat), private(mem2, v.l, v.mem.objs.len()), obs2.len() == obs.len() + 1, obs2.take(obs.len() as int) == obs,
        obs2.last().live, obs2.last().cs@ == seq![Ck { n: z, k: CK::Un }], kept(v, Vw { mem: mem2, ob: v.ob.push(v.mem.objs.len()), ..v }), lies(sp0(q), o, obs2.last().pos),
    ensures obs_ok(Vw { mem: mem2, ob: v.ob.push(v.mem.objs.len()), ..v }, ns, q, obs2),
{
    hide(cks_ok);
    hide(kept);
    let (h, v2) = (obs.len() as int, Vw { mem: mem2, ob: v.ob.push(v.mem.objs.len()), ..v });
    assert forall|i: int| 0 <= i < h implies #[trigger] v2.ob[i] == v.ob[i] && v.ob[i] < v.mem.objs.len() by { assert(private(v.mem, v.l, v.ob[i])); }
    assert forall|i: int| 0 <= i < h + 1 implies private(mem2, v.l, #[trigger] v2.ob[i]) && (obs2[i].live ==> mem2.objs[v2.ob[i] as int].live) && mem2.objs[v2.ob[i] as int].align == obs2[i].al
        && (obs2[i].live ==> cks_ok(v2, ns, q, obs2[i].cs@, mem2.objs[v2.ob[i] as int].bytes)) by {
        if i < h {
            assert(private(v.mem, v.l, v.ob[i]));
            assert(obs2.take(h)[i] == obs2[i]);
            if obs[i].live { lemma_cks_kept(v, v2, ns, q, obs[i].cs@, v.mem.objs[v.ob[i] as int].bytes); }
        } else { lemma_un(v2, ns, q, z); }
    }
    assert forall|i: int| 0 <= i < h + 1 implies lies(sp0(q), mem2.objs[#[trigger] v2.ob[i] as int], obs2[i].pos) by { if i < h { assert(obs2.take(h)[i] == obs2[i]); } }
}

/// Nothing changes for what was there.
proof fn lemma_born_kept(v: Vw, v2: Vw, s: MState, a: nat, al: nat, o: Obj)
    requires
        mem_rep(v.kn, v.mem, v.l, s), whole_objs(v.mem), new_obj(v.mem, Some(a), o.size, al, OKind::Stack, o.bytes) == Ok::<(nat, Mem), Er>((v.mem.objs.len(), v2.mem)),
        v2 == (Vw { mem: v2.mem, ob: v.ob.push(v.mem.objs.len()), ..v }),
    ensures kept(v, v2),
{
    hide(mem_rep);
    hide(ptr_rep);
    thm_local(v.kn, v.mem, v.l, s, a, o.size, al, o.bytes);
}

/// `StorageLive` in MIR, where `e` places the next object in local `n`'s own stretch.
pub proof fn lemma_live(m: MirCrate, e: EEnv, b: Body, mem: Mem, fr: EFr, n: nat, a: nat, z: nat, al: nat)
    requires
        n < fr.locs.len(), n < b.locals@.len(), szal(m, b.locals@[n as int].ty) == Some((z, al)),
        forall|sh: Seq<BShape>| sh.len() == mem.objs.len() ==> #[trigger] (e.stack)(sh, z, al) == Some(a),
    ensures
        live(m, e, b, mem, fr, n) == match new_obj(kill(mem, fr.locs[n as int]), Some(a), z, al, OKind::Stack, blank(z)) {
            Ok((id, m1)) => Ok::<(Mem, EFr), Er>((m1, EFr { locs: fr.locs.update(n as int, id), ..fr })), Err(r) => Err(r) },
{
    assert(mshape(kill(mem, fr.locs[n as int])).len() == mem.objs.len());
}

/// **`StorageLive` on terms**, at `rr` modulo a page.
pub proof fn thm_alive(x: Cx, ns: Seq<Node>, q: Rho, st: SSt, r: SSt, f: nat, m: MirCrate, e: EEnv, b: Body, c: Cfg, n: usize, rr: nat, z: usize, al: u64)
    requires
        c.stk.len() > 0, st_ok(x, ns, q, st, c), laid(c.mem, x.v.l, f, locs_of(c.stk)), st.frs@.len() > 0, st.obs@.len() <= usize::MAX, anew(st, n, z, al, r), n < b.locals@.len(),
        szal(m, b.locals@[n as int].ty) == Some((z as nat, al as nat)), small(z as nat, al as nat), rr == page_at(sp0(q), al as nat, r.obs@.last().pos),
        forall|sh: Seq<BShape>| sh.len() == c.mem.objs.len() ==> #[trigger] (e.stack)(sh, z as nat, al as nat) == Some(addr_in((f + locs_of(c.stk.drop_last()).len() + n) as nat, rr)),
    ensures
        live(m, e, b, c.mem, c.stk.last(), n as nat) matches Ok((mem2, f2)) && ({
            let x2 = Cx { v: Vw { mem: mem2, ob: x.v.ob.push(c.mem.objs.len()), ..x.v }, ..x };
            let c2 = mid(c, mem2, f2);
            st_ok(x2, ns, q, r, c2) && laid(mem2, x.v.l, f, locs_of(c2.stk)) && kept(x.v, x2.v) && (sized(x.v) ==> sized(x2.v))
        }),
{
    hide(sized);
    hide(mark_ok);
    hide(mem_rep);
    hide(laid);
    hide(obs_ok);
    hide(words_kept);
    hide(whole_objs);
    hide(pl_ok);
    let (v, w, k, fr) = (x.v, x.low.len() as int, st.frs@.len() - 1, c.stk.last());
    lemma_page(sp0(q), al as nat, r.obs@.last().pos);
    let (id, h, s) = (fr.locs[n as int], locs_of(c.stk.drop_last()).len() as int, virt(x, ns, q, st.log@));
    assert(fr_ok(v, ns, q, st.frs@[k], c.stk[w + k]));
    // the old object dies
    let (m0, a, ob1) = (kill(c.mem, id), addr_in((f + h + n) as nat, rr), r.obs@.take(st.obs@.len() as int));
    let v0 = Vw { mem: m0, ..v };
    let g = |k: nat| k == id;
    assert(locs_of(c.stk)[h + n] == id);
    thm_dead(v.kn, v.mem, v.l, s, f, locs_of(c.stk), h + n);
    lemma_kill_less(v.mem, id);
    assert(kept(v, v0));
    assert(loc_ok(v, ns, q, st.frs@.last().locs@[n as int], id));
    lemma_unloc_less(v, ns, q, st.obs@, ob1, st.frs@.last().locs@[n as int], id);
    lemma_obs_less(v, m0, ns, q, st.obs@, ob1, g);
    // the new one
    thm_live(v.kn, v.mem, v.l, s, f, locs_of(c.stk), h + n, rr, z as nat, al as nat);
    lemma_live(m, e, b, c.mem, fr, n as nat, a, z as nat, al as nat);
    let (mem2, f2) = live(m, e, b, c.mem, fr, n as nat)->Ok_0;
    let o = Obj { addr: a, size: z as nat, align: al as nat, live: true, kind: OKind::Stack, wr: true, bytes: blank(z as nat) };
    let x2 = Cx { v: Vw { mem: mem2, ob: v.ob.push(c.mem.objs.len()), ..v }, ..x };
    let c2 = mid(c, mem2, f2);
    assert(born(m0, mem2, o));
    if sized(v) { lemma_sized_born(v, m0, mem2, id, o); }
    assert(kept(v, x2.v));
    lemma_born_kept(v0, x2.v, s, a, al as nat, o);
    crate::ef_frame::lemma_addr((f + h + n) as nat, rr, z as nat, al as nat);
    lemma_obs_born(v0, mem2, ns, q, ob1, r.obs@, o, z);
    assert(c2.stk.drop_last() =~= c.stk.drop_last());
    assert(locs_of(c2.stk) =~= locs_of(c.stk).update(h + n, c.mem.objs.len()));
    assert(c2.stk.take(w) =~= c.stk.take(w));
    assert(v.ob.len() == st.obs@.len()) by { reveal(obs_ok); }
    lemma_mark_none(x2.v, r, c2.stk, x.low.len());
    assert(crate::ef_frame::once(locs_of(c.stk))) by { reveal(laid); }
    assert forall|i: int| 0 <= i < r.frs@.len() implies fr_ok(x2.v, ns, q, #[trigger] r.frs@[i], c2.stk[w + i]) by {
        assert(fr_ok(v, ns, q, st.frs@[i], c.stk[w + i]));
        if i < k {
            assert(r.frs@.drop_last()[i] == st.frs@.drop_last()[i]);
            lemma_lasts_low(v, ns, q, st.frs@[i], c.stk, w + i, mem2);
            lemma_fr_kept(v, x2.v, ns, q, st.frs@[i], c.stk[w + i]);
        } else {
            // the last one, of whose local `n` nothing is asked
            let a = st.frs@[k];
            assert forall|y: int| 0 <= y < f2.locs.len() && y != n implies loc_ok(x2.v, ns, q, #[trigger] a.locs@[y], fr.locs[y]) by {
                assert(loc_ok(v, ns, q, a.locs@[y], fr.locs[y]));
                if y < n { crate::ef_frame::lemma_locals_two(c.stk, w + k, y, w + k, n as int); } else { crate::ef_frame::lemma_locals_two(c.stk, w + k, n as int, w + k, y); }
            }
            if !a.out { if let (Some(d), Some(p)) = (a.dest, fr.dest) { lemma_pl_kept(v, x2.v, ns, q, d, p); } }
            assert forall|y: int| 0 <= y < f2.locs.len() implies loc_ok(x2.v, ns, q, #[trigger] r.frs@[k].locs@[y], f2.locs[y]) by {
                if y != n { assert(loc_ok(x2.v, ns, q, st.frs@[k].locs@[y], fr.locs[y])); } else { assert(x2.v.ob[v.ob.len() as int] == c.mem.objs.len()); }
            }
        }
    }
}

// ---- the terms stay in the arena ----

/// After a call.
pub proof fn lemma_in_called(ns: Seq<Node>, st: SSt, r: SSt, j: usize, args: Seq<Vec<Ck>>, zs: Seq<(usize, u64)>, dest: Option<SPl>, nx: Option<usize>)
    requires
        st_in(ns, st), called(st, j, args, zs, dest, nx, r), forall|i: int| 0 <= i < args.len() ==> cks_in(ns, (#[trigger] args[i])@), dest matches Some(d) ==> pl_in(ns, d),
    ensures st_in(ns, r),
{
    let (h, n) = (st.obs@.len() as int, zs.len() as int);
    assert forall|i: int| 0 <= i < r.frs@.len() implies fr_in(ns, #[trigger] r.frs@[i]) by { if i < st.frs@.len() { assert(r.frs@.drop_last()[i] == r.frs@[i]); assert(fr_in(ns, st.frs@[i])); } }
    assert forall|i: int| 0 <= i < r.obs@.len() implies cks_in(ns, (#[trigger] r.obs@[i]).cs@) by {
        if i < h { assert(r.obs@.take(h)[i] == r.obs@[i]); assert(cks_in(ns, st.obs@[i].cs@)); } else { assert(r.obs@[h + (i - h)].cs@ == first_cs(args, zs, i - h)); if 1 <= i - h <= args.len() { assert(cks_in(ns, args[i - h - 1]@)); } }
    }
}

/// Bytes that are gone or as they were.
proof fn lemma_in_obs(ns: Seq<Node>, obs: Seq<Ob>, obs2: Seq<Ob>)
    requires
        obs2.len() == obs.len(), forall|i: int| 0 <= i < obs.len() ==> cks_in(ns, (#[trigger] obs[i]).cs@), forall|i: int| 0 <= i < obs.len() ==> (#[trigger] obs2[i]).cs@ == obs[i].cs@ || obs2[i].cs@.len() == 0,
    ensures forall|i: int| 0 <= i < obs2.len() ==> cks_in(ns, (#[trigger] obs2[i]).cs@),
{
    assert forall|i: int| 0 <= i < obs2.len() implies cks_in(ns, (#[trigger] obs2[i]).cs@) by { assert(cks_in(ns, obs[i].cs@)); }
}

/// After a return.
pub proof fn lemma_in_popped(ns: Seq<Node>, st: SSt, r: SSt)
    requires st_in(ns, st), st.frs@.len() > 0, r.frs@ == st.frs@.drop_last(), r.log == st.log, r.mark == st.mark, without(st.frs@.last(), st.obs@, r.obs@),
    ensures st_in(ns, r), fr_in(ns, st.frs@.last()),
{
    lemma_in_obs(ns, st.obs@, r.obs@);
    assert forall|i: int| 0 <= i < r.frs@.len() implies fr_in(ns, #[trigger] r.frs@[i]) by { assert(fr_in(ns, st.frs@[i])); }
}

/// After a jump.
pub proof fn lemma_in_jumped(ns: Seq<Node>, st: SSt, k: usize, r: SSt)
    requires st_in(ns, st), jumped(st, k, r),
    ensures st_in(ns, r),
{
    assert forall|i: int| 0 <= i < r.frs@.len() implies fr_in(ns, #[trigger] r.frs@[i]) by { assert(fr_in(ns, st.frs@[i])); }
}

/// After `StorageDead`.
pub proof fn lemma_in_dead(ns: Seq<Node>, st: SSt, l: LK, r: SSt)
    requires st_in(ns, st), r.frs == st.frs, r.log == st.log, r.mark == st.mark, unloc(l, st.obs@, r.obs@),
    ensures st_in(ns, r),
{
    lemma_in_obs(ns, st.obs@, r.obs@);
}

/// After `StorageLive`.
pub proof fn lemma_in_anew(ns: Seq<Node>, st: SSt, n: usize, z: usize, al: u64, r: SSt)
    requires st_in(ns, st), anew(st, n, z, al, r),
    ensures st_in(ns, r),
{
    let h = st.obs@.len() as int;
    lemma_in_obs(ns, st.obs@, r.obs@.take(h));
    assert forall|i: int| 0 <= i < r.obs@.len() implies cks_in(ns, (#[trigger] r.obs@[i]).cs@) by { if i < h { assert(cks_in(ns, r.obs@.take(h)[i].cs@)); } }
    assert forall|i: int| 0 <= i < r.frs@.len() implies fr_in(ns, #[trigger] r.frs@[i]) by {
        assert(fr_in(ns, st.frs@[i]));
        if i < r.frs@.len() - 1 { assert(r.frs@.drop_last()[i] == st.frs@.drop_last()[i]); }
    }
}

} // verus!

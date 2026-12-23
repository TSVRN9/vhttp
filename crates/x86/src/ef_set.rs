//! Typed writes to a private object (docs/x86/bytes.md §2): `ctmir::sem_eff_ev::set` on the symbolic state. The machine does nothing, and nothing seen changes.
#[cfg(verus_keep_ghost)]
use crate::ef_frame::{thm_laid, words_kept};
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::whole_objs;
#[cfg(verus_keep_ghost)]
use crate::ef_mem::{private, thm_private};
#[cfg(verus_keep_ghost)]
use crate::ef_past::{all_past, lemma_new, lemma_new_put};
#[cfg(verus_keep_ghost)]
use crate::ef_seg::{calm, cx_of, lemma_st_ext, mir_ok, reach, settled, told, Bk};
#[cfg(verus_keep_ghost)]
use crate::ef_sim::Pt;
use crate::ef_state::{Ob, SSt};
#[cfg(verus_keep_ghost)]
use crate::ef_state::{fr_ok, mark_ok, obs_ok, st_in, st_ok, virt};
#[cfg(verus_keep_ghost)]
use crate::ef_term::{kept, lemma_cks_kept, lemma_frs_kept, lemma_mark_same, mid};
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::amid;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{mem_rep, ptr_rep, seen};
#[cfg(verus_keep_ghost)]
use crate::tv_mem::lmem;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::mir::MirCrate;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{over, put_bytes, Cfg, EEnv, Mem, Pl, Prov, AB};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::set;
use vstd::prelude::*;

verus! {

/// `r` is `st` with the chunks `z` in private object `ob`.
pub open spec fn put_obs(st: SSt, ob: int, z: Seq<Ck>, r: SSt) -> bool {
    &&& r.frs == st.frs && r.log == st.log && r.mark == st.mark && 0 <= ob < st.obs@.len() && r.obs@.len() == st.obs@.len()
    &&& r.obs@[ob].live == st.obs@[ob].live && r.obs@[ob].cs@ == z
    &&& forall|i: int| 0 <= i < st.obs@.len() && i != ob ==> #[trigger] r.obs@[i] == st.obs@[i]
}

/// What a write to a private object leaves as it was.
proof fn lemma_put_kept(v: Vw, i: int, d: nat, bs: Seq<AB>, x: crate::state::MState)
    requires 0 <= i < v.ob.len(), private(v.mem, v.l, v.ob[i]), mem_rep(v.kn, v.mem, v.l, x), whole_objs(v.mem),
    ensures ({
        let m2 = put_bytes(v.mem, v.ob[i], d, bs);
        kept(v, Vw { mem: m2, ..v }) && mem_rep(v.kn, m2, v.l, x) && whole_objs(m2)
    }),
{
    hide(ptr_rep);
    hide(mem_rep);
    thm_private(v.kn, v.mem, v.l, x, v.ob[i], d, bs);
}

/// The private objects after it.
proof fn lemma_put_obs(v: Vw, ns: Seq<Node>, q: Rho, st: SSt, r: SSt, i: int, d: nat, bs: Seq<AB>, z: Seq<Ck>)
    requires
        obs_ok(v, ns, q, st.obs@), put_obs(st, i, z, r), st.obs@[i].live, kept(v, Vw { mem: put_bytes(v.mem, v.ob[i], d, bs), ..v }),
        cks_ok(v, ns, q, z, over(v.mem.objs[v.ob[i] as int].bytes, d, bs)),
    ensures obs_ok(Vw { mem: put_bytes(v.mem, v.ob[i], d, bs), ..v }, ns, q, r.obs@),
{
    hide(cks_ok);
    hide(kept);
    let m2 = put_bytes(v.mem, v.ob[i], d, bs);
    let v2 = Vw { mem: m2, ..v };
    assert(private(v.mem, v.l, v.ob[i]));
    assert forall|j: int| 0 <= j < r.obs@.len() implies private(m2, v2.l, #[trigger] v2.ob[j]) && r.obs@[j].live == m2.objs[v2.ob[j] as int].live
        && (r.obs@[j].live ==> cks_ok(v2, ns, q, r.obs@[j].cs@, m2.objs[v2.ob[j] as int].bytes)) by {
        assert(private(v.mem, v.l, v.ob[j]));
        if j == i { lemma_cks_kept(v, v2, ns, q, z, over(v.mem.objs[v.ob[i] as int].bytes, d, bs)); } else {
            assert(v.ob[j] != v.ob[i]) by { if j < i { assert(v.ob[j] != v.ob[i]); } else { assert(v.ob[i] != v.ob[j]); } }
            assert(r.obs@[j] == st.obs@[j]);
            if st.obs@[j].live { lemma_cks_kept(v, v2, ns, q, st.obs@[j].cs@, v.mem.objs[v.ob[j] as int].bytes); }
        }
    }
}

/// **The state after a write to private object `i`.**
proof fn lemma_put_st(x: crate::ef_state::Cx, ns: Seq<Node>, q: Rho, st: SSt, r: SSt, c: Cfg, i: int, d: nat, bs: Seq<AB>, z: Seq<Ck>)
    requires
        st_ok(x, ns, q, st, c), put_obs(st, i, z, r), st.obs@[i].live, cks_ok(x.v, ns, q, z, over(c.mem.objs[x.v.ob[i] as int].bytes, d, bs)),
    ensures ({
        let m2 = put_bytes(c.mem, x.v.ob[i], d, bs);
        st_ok(crate::ef_state::Cx { v: Vw { mem: m2, ..x.v }, ..x }, ns, q, r, Cfg { mem: m2, ..c })
    }),
{
    hide(cks_ok);
    hide(kept);
    hide(fr_ok);
    hide(mem_rep);
    hide(lmem);
    let v = x.v;
    let m2 = put_bytes(c.mem, v.ob[i], d, bs);
    let v2 = Vw { mem: m2, ..v };
    assert(private(v.mem, v.l, v.ob[i]));
    lemma_put_kept(v, i, d, bs, virt(x, ns, q, st.log@));
    lemma_put_obs(v, ns, q, st, r, i, d, bs, z);
    lemma_frs_kept(v, v2, ns, q, st.frs@, c.stk, x.low.len() as int);
    lemma_mark_same(v, v2, st, r, c.stk, c.stk, x.low.len());
}

/// **`bs` written at `off` (a term that must be a constant) in private object `ob`**: `sem_eff_ev::set`. Refused: a write that cuts a pointer in two.
pub fn write_own(a: &mut Arena, st: SSt, ob: usize, off: usize, src: &Vec<Ck>, n: usize) -> (r: Option<SSt>)
    requires old(a).wf(), old(a).has(off), st_in(old(a).ns@, st), cks_in(old(a).ns@, src@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(st2) ==> st_in(final(a).ns@, st2) && forall|b: Bk, v: Vw, p: Pt, m: MirCrate, e: EEnv, pl: Pl, bs: Seq<AB>|
            #![trigger mir_ok(old(a).ns@, st, b, v, p), set(m, e, v.mem, pl, bs)]
            mir_ok(old(a).ns@, st, b, v, p) && pk_ok(v, old(a).ns@, b.q, PK::Own { ob, off }, pl.p) && cks_ok(v, old(a).ns@, b.q, src@, bs) && bs.len() == n
                ==> (set(m, e, v.mem, pl, bs) matches Ok(m2) ==> mir_ok(final(a).ns@, st2, b, Vw { mem: m2, ..v }, amid(p, p.ch, m2, p.c.stk.last()))),
{
    if ob >= st.obs.len() || !st.obs[ob].live { return None; }
    let c = as_const(a, off)?;
    if c > usize::MAX as u64 { return None; }
    let ghost a0 = *a;
    if n == 0 {
        proof {
            assert forall|b: Bk, v: Vw, p: Pt, m: MirCrate, e: EEnv, pl: Pl, bs: Seq<AB>| #![trigger mir_ok(a0.ns@, st, b, v, p), set(m, e, v.mem, pl, bs)]
                mir_ok(a0.ns@, st, b, v, p) && bs.len() == 0 && set(m, e, v.mem, pl, bs) is Ok implies
                mir_ok(a0.ns@, st, b, Vw { mem: set(m, e, v.mem, pl, bs)->Ok_0, ..v }, amid(p, p.ch, set(m, e, v.mem, pl, bs)->Ok_0, p.c.stk.last())) by {
                assert(p.c.stk.update(p.c.stk.len() - 1, p.c.stk.last()) =~= p.c.stk);
            }
        }
        return Some(st);
    }
    let z = overlay(a, &st.obs[ob].cs, c as usize, src, n)?;
    let ghost zs = z@;
    let SSt { frs, mut obs, log, mark } = st;
    let live = obs[ob].live;
    obs.set(ob, Ob { cs: z, live });
    let r = SSt { frs, obs, log, mark };
    proof {
        assert forall|q: Rho| #[trigger] val(a0.ns@, q, off) == c by { reveal_with_fuel(val, 1); }
        assert(put_obs(st, ob as int, zs, r));
        lemma_st_ext(a0, *a, arbitrary(), arbitrary(), st, arbitrary());
        assert forall|i: int| 0 <= i < r.obs@.len() implies cks_in(a.ns@, (#[trigger] r.obs@[i]).cs@) by { if i != ob { assert(r.obs@[i] == st.obs@[i]); } }
        assert forall|b: Bk, v: Vw, p: Pt, m: MirCrate, e: EEnv, pl: Pl, bs: Seq<AB>| #![trigger mir_ok(a0.ns@, st, b, v, p), set(m, e, v.mem, pl, bs)]
            mir_ok(a0.ns@, st, b, v, p) && pk_ok(v, a0.ns@, b.q, PK::Own { ob, off }, pl.p) && cks_ok(v, a0.ns@, b.q, src@, bs) && bs.len() == n && set(m, e, v.mem, pl, bs) is Ok implies
            mir_ok(a.ns@, r, b, Vw { mem: set(m, e, v.mem, pl, bs)->Ok_0, ..v }, amid(p, p.ch, set(m, e, v.mem, pl, bs)->Ok_0, p.c.stk.last())) by {
            lemma_write_own(a0, *a, st, r, b, v, p, m, e, pl, bs, ob, off, c, zs, src@);
        }
    }
    Some(r)
}

/// `write_own` for one pair.
proof fn lemma_write_own(a0: Arena, a: Arena, st: SSt, r: SSt, b: Bk, v: Vw, p: Pt, m: MirCrate, e: EEnv, pl: Pl, bs: Seq<AB>, ob: usize, off: usize, d: u64, z: Seq<Ck>, src: Seq<Ck>)
    requires
        ext(a0, a), st_in(a0.ns@, st), mir_ok(a0.ns@, st, b, v, p), pk_ok(v, a0.ns@, b.q, PK::Own { ob, off }, pl.p), cks_ok(v, a0.ns@, b.q, src, bs), bs.len() > 0,
        set(m, e, v.mem, pl, bs) is Ok, val(a0.ns@, b.q, off) == d, put_obs(st, ob as int, z, r), st.obs@[ob as int].live,
        forall|dst: Seq<AB>| #[trigger] cks_ok(v, a0.ns@, b.q, st.obs@[ob as int].cs@, dst) ==> cks_ok(v, a.ns@, b.q, z, over(dst, d as nat, bs)),
    ensures mir_ok(a.ns@, r, b, Vw { mem: set(m, e, v.mem, pl, bs)->Ok_0, ..v }, amid(p, p.ch, set(m, e, v.mem, pl, bs)->Ok_0, p.c.stk.last())),
{
    let (x, i) = (cx_of(b, v), ob as int);
    let id = v.ob[i];
    let m2 = put_bytes(v.mem, id, d as nat, bs);
    assert(set(m, e, v.mem, pl, bs) == Ok::<Mem, ctmir::sem_eff::Er>(m2));
    lemma_st_ext(a0, a, x, b.q, st, p.c);
    assert(private(v.mem, v.l, id));
    lemma_put_st(x, a.ns@, b.q, st, r, p.c, i, d as nat, bs, z);
    lemma_put_rest(a.ns@, st, r, b, v, p, i, d as nat, bs);
    assert(p.c.stk.update(p.c.stk.len() - 1, p.c.stk.last()) =~= p.c.stk);
}

/// What `mir_ok` says beside `st_ok`.
proof fn lemma_put_rest(ns: Seq<Node>, st: SSt, r: SSt, b: Bk, v: Vw, p: Pt, i: int, d: nat, bs: Seq<AB>)
    requires
        crate::ef_seg::kept(ns, st, b), told(v, p.ch.nu, lmem(ns, b.q, st.log@)), calm(b, v), reach(b, v), settled(b.f, v, p.ch, p.c), p.c.mem == v.mem, r.log == st.log,
        0 <= i < v.ob.len(), private(v.mem, v.l, v.ob[i]),
    ensures ({
        let m2 = put_bytes(v.mem, v.ob[i], d, bs);
        let v2 = Vw { mem: m2, ..v };
        crate::ef_seg::kept(ns, r, b) && told(v2, p.ch.nu, lmem(ns, b.q, r.log@)) && calm(b, v2) && reach(b, v2) && settled(b.f, v2, p.ch, Cfg { mem: m2, ..p.c })
    }),
{
    hide(lmem);
    hide(all_past);
    let m2 = put_bytes(v.mem, v.ob[i], d, bs);
    let v2 = Vw { mem: m2, ..v };
    lemma_new_put(v.mem, v.ob[i], d, bs);
    lemma_new(p.ch.nu, v.mem, m2);
    assert forall|k: nat| #[trigger] crate::eff_abi::is_block(m2, v.l, k) == crate::eff_abi::is_block(v.mem, v.l, k) by {}
    thm_laid(v.mem, v.l, b.f, crate::ef_frame::locs_of(p.c.stk), m2, v.l);
    assert(v.ob.contains(v.ob[i]));
    assert forall|k: nat| #[trigger] seen(m2, v.l, k) == seen(v.mem, v.l, k) by {}
    assert(reach(b, v2)) by {
        assert forall|k: nat, y: u64| #[trigger] crate::ef_seg::on_obj(m2, v.l, k, y) implies b.q.may.contains((y, false)) && (m2.objs[k as int].wr ==> b.q.may.contains((y, true))) && (b.lent.contains(y) ==> k >= b.since && b.sees) by {
            assert(crate::ef_seg::on_obj(v.mem, v.l, k, y));
        }
        assert forall|k: nat, a: nat, y: u64| #[trigger] crate::ef_seg::on_copy(v.kn, m2, k, a, y) implies b.q.may.contains((y, false)) by { assert(crate::ef_seg::on_copy(v.kn, v.mem, k, a, y)); }
    }
}

} // verus!

//! **A write to a private place on terms** (docs/x86/calls.md §2.3): `sem_eff_ev::set` of chunks at a constant offset of a private object. The machine has no such object, so it does
//! nothing; the chunks of the object change, and MIR's memory. `fits` says of the place, before the write, that a write of its type is defined.
#[cfg(verus_keep_ghost)]
use crate::ef_frame::{locs_of, thm_laid};
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::whole_objs;
#[cfg(verus_keep_ghost)]
use crate::ef_life::*;
#[cfg(verus_keep_ghost)]
use crate::ef_mem::{private, thm_private};
use crate::ef_rv::bytes_of;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::{cx_of, lemma_mir_ext, mir_ok, Bk};
#[cfg(verus_keep_ghost)]
use crate::ef_sim::Pt;
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::ef_term::{kept, lemma_cks_kept, lemma_fr_kept, lemma_mark_same, mid};
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::amid;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{is_block, mem_rep, ptr_rep};
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::mir::MirCrate;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::set;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::szal;
use vstd::prelude::*;

verus! {

// ---- MIR ----

/// A write of a value of its type to `d` is defined.
pub open spec fn fits(m: MirCrate, mem: Mem, d: Pl) -> bool {
    d.meta is None && match szal(m, d.ty) {
        Some((n, al)) => al > 0 && d.p.addr % al == 0 && (n > 0 ==> (target(mem, d.p, n) matches Some((id, _)) && mem.objs[id as int].wr)),
        None => false,
    }
}

/// The memory after it.
pub open spec fn set_to(mem: Mem, d: Pl, bs: Seq<AB>) -> Mem {
    if bs.len() == 0 { mem } else { let (id, off) = target(mem, d.p, bs.len())->Some_0; put_bytes(mem, id, off, bs) }
}

pub proof fn lemma_set(m: MirCrate, e: EEnv, mem: Mem, d: Pl, bs: Seq<AB>)
    requires fits(m, mem, d), !e.strict, szal(m, d.ty) matches Some((n, _)) && bs.len() == n,
    ensures set(m, e, mem, d, bs) == Ok::<Mem, Er>(set_to(mem, d, bs)),
{
    hide(szal);
}

// ---- the check ----

/// The state with the chunks `cs` in private object `ob`.
pub open spec fn with_cs(st: SSt, ob: usize, cs: Seq<Ck>, r: SSt) -> bool {
    &&& ob < st.obs@.len() && st.obs@[ob as int].live && r.frs == st.frs && r.log == st.log && r.mark == st.mark && r.obs@.len() == st.obs@.len()
    &&& r.obs@[ob as int].live && r.obs@[ob as int].al == st.obs@[ob as int].al && r.obs@[ob as int].pos == st.obs@[ob as int].pos && r.obs@[ob as int].cs@ == cs && forall|i: int| 0 <= i < st.obs@.len() && i != ob ==> #[trigger] r.obs@[i] == st.obs@[i]
}

/// `new` is `old`, of `z` bytes, with the `n` bytes `cs` from `o`, which the term `off` is.
pub open spec fn over_at(a: Arena, off: usize, old: Seq<Ck>, cs: Seq<Ck>, n: usize, a2: Arena, new: Seq<Ck>, o: u64, z: usize) -> bool {
    &&& (forall|q: Rho| #[trigger] val(a.ns@, q, off) == o) && o + n <= z
    &&& forall|v: Vw, q: Rho, bs: Seq<AB>, ss: Seq<AB>| #[trigger] cks_ok(v, a.ns@, q, old, bs) && #[trigger] cks_ok(v, a.ns@, q, cs, ss) && ss.len() == n ==>
        bs.len() == z && cks_ok(v, a2.ns@, q, new, over(bs, o as nat, ss))
}

/// **What the check of a write shows**: `r` is `st` with the `n` bytes `cs` at `d`.
#[verifier::opaque]
pub open spec fn puts(a: Arena, st: SSt, d: SPl, cs: Seq<Ck>, n: usize, a2: Arena, r: SSt) -> bool {
    &&& ext(a, a2) && st_in(a.ns@, st) && d.meta is None && st_in(a2.ns@, r)
    &&& if n == 0 { r == st } else {
        d.p matches PK::Own { ob, off } && with_cs(st, ob, r.obs@[ob as int].cs@, r) && exists|o: u64, z: usize| #[trigger] over_at(a, off, st.obs@[ob as int].cs@, cs, n, a2, r.obs@[ob as int].cs@, o, z)
    }
}

/// `n` bytes `cs` written to `d`. `None`: the place is not private, or not at a constant offset in it.
pub fn put(a: &mut Arena, st: SSt, d: &SPl, cs: &Vec<Ck>, n: usize) -> (r: Option<SSt>)
    requires old(a).wf(), st_in(old(a).ns@, st), pl_in(old(a).ns@, *d), cks_in(old(a).ns@, cs@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(r) ==> puts(*old(a), st, *d, cs@, n, *final(a), r) && st_in(final(a).ns@, r),
{
    hide(cks_ok);
    let ghost a0 = *a;
    let ghost s0 = st;
    if d.meta.is_some() { return None; }
    if n == 0 {
        proof { reveal(puts); }
        return Some(st);
    }
    let (ob, off) = match d.p { PK::Own { ob, off } => (ob, off), _ => return None };
    let mut st = st;
    if ob >= st.obs.len() || !st.obs[ob].live { return None; }
    let c = as_const(a, off)?;
    let o = c as usize;
    if o as u64 != c { return None; }
    assert forall|q: Rho| #[trigger] val(a.ns@, q, off) == c by { reveal_with_fuel(val, 1); }
    let z = bytes_of(&st.obs[ob].cs)?;
    if o > z || n > z - o { return None; }
    assert(cks_in(a.ns@, st.obs@[ob as int].cs@));
    let x = overlay(a, &st.obs[ob].cs, o, cs, n)?;
    let ghost y = x@;
    let (al, pos) = (st.obs[ob].al, st.obs[ob].pos);
    st.obs.set(ob, Ob { cs: x, live: true, al, pos });
    proof {
        crate::ef_seg::lemma_st_ext(a0, *a, arbitrary(), arbitrary(), s0, arbitrary());
        assert(st_in(a.ns@, st)) by {
            assert forall|i: int| 0 <= i < st.obs@.len() implies cks_in(a.ns@, (#[trigger] st.obs@[i]).cs@) by { if i != ob { assert(st.obs@[i] == s0.obs@[i]); } }
        }
        assert(with_cs(s0, ob, y, st));
        reveal(puts);
        assert(over_at(a0, off, s0.obs@[ob as int].cs@, cs@, n, *a, st.obs@[ob as int].cs@, c, z));
    }
    Some(st)
}

// ---- the theorem ----

/// The object that `d` is in, and the memory after the write.
proof fn lemma_where(v: Vw, a: Arena, q: Rho, st: SSt, d: SPl, cs: Seq<Ck>, n: usize, a2: Arena, r: SSt, pl: Pl, bs: Seq<AB>) -> (o: (usize, u64))
    requires puts(a, st, d, cs, n, a2, r), n > 0, pl_ok(v, a.ns@, q, d, pl), obs_ok(v, a.ns@, q, st.obs@), cks_ok(v, a.ns@, q, cs, bs), bs.len() == n, whole_objs(v.mem),
    ensures ({
        let id = v.ob[o.0 as int];
        &&& o.0 < v.ob.len() && with_cs(st, o.0, r.obs@[o.0 as int].cs@, r) && private(v.mem, v.l, id) && target(v.mem, pl.p, n as nat) == Some((id, o.1 as nat))
        &&& cks_ok(v, a2.ns@, q, r.obs@[o.0 as int].cs@, over(v.mem.objs[id as int].bytes, o.1 as nat, bs)) && o.1 + n <= v.mem.objs[id as int].size
    }),
{
    hide(cks_ok);
    reveal(puts);
    let (ob, off) = (d.p->ob, d.p->Own_off);
    let (o, z) = choose|o: u64, z: usize| #[trigger] over_at(a, off, st.obs@[ob as int].cs@, cs, n, a2, r.obs@[ob as int].cs@, o, z);
    assert(val(a.ns@, q, off) == o);
    let id = v.ob[ob as int];
    assert(private(v.mem, v.l, id) && cks_ok(v, a.ns@, q, st.obs@[ob as int].cs@, v.mem.objs[id as int].bytes));
    (ob, o)
}

/// All else keeps its meaning.
proof fn lemma_put_kept(kn: Vw, s: crate::state::MState, id: nat, off: nat, bs: Seq<AB>)
    requires mem_rep(kn.kn, kn.mem, kn.l, s), whole_objs(kn.mem), private(kn.mem, kn.l, id),
    ensures ({ let v2 = Vw { mem: put_bytes(kn.mem, id, off, bs), ..kn }; kept(kn, v2) && mem_rep(kn.kn, v2.mem, kn.l, s) && whole_objs(v2.mem) }),
{
    hide(ptr_rep);
    hide(mem_rep);
    thm_private(kn.kn, kn.mem, kn.l, s, id, off, bs);
}

/// The private objects after it.
proof fn lemma_obs_put(v: Vw, a: Arena, a2: Arena, q: Rho, st: SSt, r: SSt, ob: usize, off: nat, bs: Seq<AB>)
    requires
        obs_ok(v, a.ns@, q, st.obs@), ext(a, a2), st_in(a.ns@, st), with_cs(st, ob, r.obs@[ob as int].cs@, r), private(v.mem, v.l, v.ob[ob as int]),
        cks_ok(v, a2.ns@, q, r.obs@[ob as int].cs@, over(v.mem.objs[v.ob[ob as int] as int].bytes, off, bs)), kept(v, Vw { mem: put_bytes(v.mem, v.ob[ob as int], off, bs), ..v }),
    ensures obs_ok(Vw { mem: put_bytes(v.mem, v.ob[ob as int], off, bs), ..v }, a2.ns@, q, r.obs@),
{
    hide(cks_ok);
    hide(kept);
    let id = v.ob[ob as int];
    let v2 = Vw { mem: put_bytes(v.mem, id, off, bs), ..v };
    assert forall|i: int| 0 <= i < r.obs@.len() implies private(v2.mem, v2.l, #[trigger] v2.ob[i]) && (r.obs@[i].live ==> v2.mem.objs[v2.ob[i] as int].live) && v2.mem.objs[v2.ob[i] as int].align == r.obs@[i].al
        && (r.obs@[i].live ==> cks_ok(v2, a2.ns@, q, r.obs@[i].cs@, v2.mem.objs[v2.ob[i] as int].bytes)) by {
        assert(private(v.mem, v.l, v.ob[i]));
        if i == ob {
            assert(st.obs@[i].live);
            lemma_cks_kept(v, v2, a2.ns@, q, r.obs@[i].cs@, over(v.mem.objs[id as int].bytes, off, bs));
        } else {
            assert(r.obs@[i] == st.obs@[i] && v.ob[i] != id) by { if i < ob { assert(v.ob[i] != v.ob[ob as int]); } else { assert(v.ob[ob as int] != v.ob[i]); } }
            if r.obs@[i].live {
                let c = v.mem.objs[v.ob[i] as int].bytes;
                assert(cks_in(a.ns@, st.obs@[i].cs@));
                lemma_cks_ext(a, a2, v, q, st.obs@[i].cs@, c);
                lemma_cks_kept(v, v2, a2.ns@, q, r.obs@[i].cs@, c);
            }
        }
    }
}

/// The step in the terms of `ef_life`.
proof fn lemma_grown_put(b: Bk, v: Vw, id: nat, off: nat, bs: Seq<AB>)
    requires id < v.mem.objs.len(), !b.rest.contains(id),
    ensures grown(b, v, Vw { mem: put_bytes(v.mem, id, off, bs), ..v }),
{
    let v2 = Vw { mem: put_bytes(v.mem, id, off, bs), ..v };
    crate::ef_older::lemma_older_put(v.mem, id, off, bs);
    crate::ef_seg::lemma_lows_same(b.low, v.mem, v2.mem);
    assert forall|i: int| 0 <= i < v2.ob.len() implies v.ob.contains(#[trigger] v2.ob[i]) || v2.ob[i] >= v.mem.objs.len() by { assert(v.ob[i] == v2.ob[i]); }
}

/// The state after the write is that of MIR's configuration.
proof fn lemma_put_st(x: Cx, a: Arena, q: Rho, st: SSt, a2: Arena, r: SSt, ob: usize, off: nat, bs: Seq<AB>, c: Cfg)
    requires
        st_ok(x, a.ns@, q, st, c), st_ok(x, a2.ns@, q, st, c), ext(a, a2), st_in(a.ns@, st), with_cs(st, ob, r.obs@[ob as int].cs@, r), private(x.v.mem, x.v.l, x.v.ob[ob as int]),
        cks_ok(x.v, a2.ns@, q, r.obs@[ob as int].cs@, over(x.v.mem.objs[x.v.ob[ob as int] as int].bytes, off, bs)),
    ensures ({ let m2 = put_bytes(x.v.mem, x.v.ob[ob as int], off, bs); st_ok(Cx { v: Vw { mem: m2, ..x.v }, ..x }, a2.ns@, q, r, Cfg { mem: m2, ..c }) }),
{
    hide(cks_ok);
    hide(mem_rep);
    hide(fr_ok);
    hide(mark_ok);
    let m2 = put_bytes(x.v.mem, x.v.ob[ob as int], off, bs);
    let v2 = Vw { mem: m2, ..x.v };
    lemma_put_kept(x.v, virt(x, a2.ns@, q, st.log@), x.v.ob[ob as int], off, bs);
    lemma_obs_put(x.v, a, a2, q, st, r, ob, off, bs);
    lemma_mark_same(x.v, v2, st, r, c.stk, c.stk, x.low.len());
    assert forall|i: int| 0 <= i < r.frs@.len() implies fr_ok(v2, a2.ns@, q, #[trigger] r.frs@[i], c.stk[x.low.len() + i]) by {
        assert(fr_ok(x.v, a2.ns@, q, st.frs@[i], c.stk[x.low.len() + i]));
        crate::ef_term::lemma_live_all(x.v, v2, a2.ns@, q, st.frs@[i], c.stk[x.low.len() + i]);
        lemma_fr_kept(x.v, v2, a2.ns@, q, st.frs@[i], c.stk[x.low.len() + i]);
    }
}

/// `v` with the memory after the write.
pub open spec fn v_put(v: Vw, d: Pl, bs: Seq<AB>) -> Vw { Vw { mem: set_to(v.mem, d, bs), ..v } }

pub open spec fn p_put(p: Pt, d: Pl, bs: Seq<AB>) -> Pt { Pt { c: Cfg { mem: set_to(p.c.mem, d, bs), ..p.c }, ..p } }

/// **A write to a private place**: where the check holds, `r` describes the pair after it.
pub proof fn thm_put(a: Arena, st: SSt, d: SPl, cs: Seq<Ck>, n: usize, a2: Arena, r: SSt, b: Bk, v: Vw, p: Pt, pl: Pl, bs: Seq<AB>)
    requires puts(a, st, d, cs, n, a2, r), mir_ok(a.ns@, st, b, v, p), pl_ok(v, a.ns@, b.q, d, pl), cks_ok(v, a.ns@, b.q, cs, bs), bs.len() == n,
    ensures mir_ok(a2.ns@, r, b, v_put(v, pl, bs), p_put(p, pl, bs)),
{
    hide(cks_ok);
    hide(mem_rep);
    hide(fr_ok);
    hide(mark_ok);
    hide(pl_ok);
    hide(with_cs);
    assert(ext(a, a2) && st_in(a.ns@, st) && st_in(a2.ns@, r)) by { reveal(puts); }
    lemma_mir_ext(a, a2, st, b, v, p);
    if n == 0 {
        assert(r == st) by { reveal(puts); }
    } else {
        let (ob, off) = lemma_where(v, a, b.q, st, d, cs, n, a2, r, pl, bs);
        let id = v.ob[ob as int];
        lemma_have(a2.ns@, st, b, v, p);
        assert(!b.rest.contains(id)) by { if b.rest.contains(id) { assert(!v.ob.contains(id)); } }
        lemma_grown_put(b, v, id, off as nat, bs);
        lemma_put_st(cx_of(b, v), a, b.q, st, a2, r, ob, off as nat, bs, p.c);
        let (v2, c2) = (v_put(v, pl, bs), p_put(p, pl, bs).c);
        assert(v2.mem == put_bytes(v.mem, id, off as nat, bs));
        assert(cx_of(b, v2) == (Cx { v: v2, ..cx_of(b, v) }));
        assert forall|k: nat| #[trigger] is_block(v2.mem, v.l, k) implies v.l.heap by { assert(v2.mem.objs[k as int].kind == v.mem.objs[k as int].kind); assert(is_block(v.mem, v.l, k)); }
        thm_laid(v.mem, v.l, b.f, locs_of(p.c.stk), v2.mem, v.l);
        assert(r.log == st.log) by { reveal(with_cs); }
        assert(v2.mem != v.mem) by { assert(v2.mem.log.len() == v.mem.log.len() + 1); }
        lemma_grown(a2.ns@, st, r, b, v, v2, p, p.ch, c2);
    }
}

} // verus!

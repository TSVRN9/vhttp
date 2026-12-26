//! The numbers settled for typed reads (`ef_seg::told`, `told_own`) from one relation to the next (docs/x86/bytes.md §2).
#[cfg(verus_keep_ghost)]
use crate::ef_cut::{unsaid, ck_same, cks_each, cks_same, ob_same, picks, v_next, vals_same};
#[cfg(verus_keep_ghost)]
use crate::ef_mem::{aside, private};
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
use crate::ef_state::*;
use crate::ef_val::*;
use crate::eff_abi::{Known, Lie};
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{extent, frozen, mem_rep, seen, within};
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::lemma_extent;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::state::MState;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::target;
use ctmir::sem_eff::{Mem, AB, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::has_prov;
use vstd::prelude::*;

verus! {

/// No number is settled for a new memory (`ef_past::lemma_new`).
pub proof fn lemma_own_new(v: Vw, nu: Map<(Mem, PV), Seq<u8>>, ns: Seq<Node>, q: Rho, obs: Seq<Ob>)
    requires forall|p: PV| !#[trigger] nu.contains_key((v.mem, p)),
    ensures told_own(v, nu, ns, q, obs),
{
    reveal(told_own);
}

/// In the same memory, with the same chunks or fewer.
pub proof fn lemma_own_less(v: Vw, v2: Vw, nu: Map<(Mem, PV), Seq<u8>>, ns: Seq<Node>, q: Rho, obs: Seq<Ob>, obs2: Seq<Ob>)
    requires
        told_own(v, nu, ns, q, obs), v2.mem == v.mem, v2.ob == v.ob, obs2.len() == obs.len(),
        forall|i: int| 0 <= i < obs2.len() ==> ((#[trigger] obs2[i]).live ==> obs[i].live && obs2[i].cs@ == obs[i].cs@), forall|i: int| 0 <= i < obs2.len() ==> (#[trigger] obs2[i]).pos == obs[i].pos,
    ensures told_own(v2, nu, ns, q, obs2),
{
    hide(tells);
    reveal(told_own);
    assert forall|p: PV, i: int| #![trigger nu.contains_key((v2.mem, p)), v2.ob[i]] nu.contains_key((v2.mem, p)) && 0 <= i < obs2.len() && obs2[i].live
        implies (target(v2.mem, p, 0) matches Some((id, d)) ==> (id == v2.ob[i] ==> tells(ns, q, obs2[i].cs@, mask(v2.mem.objs[id as int].bytes, nu[(v2.mem, p)], d, spots_of(q, obs2)), 0))) by {
        assert(nu.contains_key((v.mem, p)) && obs[i].live && v.ob[i] == v2.ob[i]);
        assert(spots_of(q, obs2) =~= spots_of(q, obs));
    }
}

pub proof fn lemma_own_ext(a: Arena, b: Arena, v: Vw, nu: Map<(Mem, PV), Seq<u8>>, q: Rho, obs: Seq<Ob>)
    requires ext(a, b), forall|i: int| 0 <= i < obs.len() ==> cks_in(a.ns@, (#[trigger] obs[i]).cs@),
    ensures told_own(v, nu, b.ns@, q, obs) == told_own(v, nu, a.ns@, q, obs),
{
    hide(tells);
    reveal(told_own);
    assert forall|i: int, g: Told| 0 <= i < obs.len() implies #[trigger] tells(b.ns@, q, obs[i].cs@, g, 0) == tells(a.ns@, q, obs[i].cs@, g, 0) by { lemma_told_ext1(a, b, q, obs[i].cs@, g, 0); }
    if told_own(v, nu, a.ns@, q, obs) { lemma_own_to(a.ns@, b.ns@, v, nu, q, obs); }
    if told_own(v, nu, b.ns@, q, obs) { lemma_own_to(b.ns@, a.ns@, v, nu, q, obs); }
}

proof fn lemma_own_to(n0: Seq<Node>, n1: Seq<Node>, v: Vw, nu: Map<(Mem, PV), Seq<u8>>, q: Rho, obs: Seq<Ob>)
    requires told_own(v, nu, n0, q, obs), forall|i: int, g: Told| 0 <= i < obs.len() ==> tells(n1, q, #[trigger] obs[i].cs@, g, 0) == #[trigger] tells(n0, q, obs[i].cs@, g, 0),
    ensures told_own(v, nu, n1, q, obs),
{
    hide(tells);
    reveal(told_own);
    assert forall|p: PV, i: int| #![trigger nu.contains_key((v.mem, p)), v.ob[i]] nu.contains_key((v.mem, p)) && 0 <= i < obs.len() && obs[i].live
        implies (target(v.mem, p, 0) matches Some((id, d)) ==> (id == v.ob[i] ==> tells(n1, q, obs[i].cs@, mask(v.mem.objs[id as int].bytes, nu[(v.mem, p)], d, spots_of(q, obs)), 0))) by {
        if let Some((id, d)) = target(v.mem, p, 0) { if id == v.ob[i] { assert(tells(n0, q, obs[i].cs@, mask(v.mem.objs[id as int].bytes, nu[(v.mem, p)], d, spots_of(q, obs)), 0)); } }
    }
}

/// `c` says at the cut what `k` says of the numbers at the pointers in `bs`.
proof fn lemma_tells_next(v: Vw, ps: Seq<usize>, cs: Seq<Node>, q2: Rho, q3: Rho, c: Seq<Ck>, ns: Seq<Node>, q: Rho, k: Seq<Ck>, bs: Seq<AB>, g: Told, g2: Told, o: int)
    requires
        cks_ok(v, ns, q, k, bs), cks_same(cs, q3, c, ns, q, k, ps), vals_same(cs, q2, q3), tells(ns, q, k, g, o), g2.f == g.f,
        forall|i: int| 0 <= i < g2.pl.len() && #[trigger] g2.pl[i] != 0 ==> ps[i] < g.pl.len() && g.pl[ps[i] as int] == g2.pl[i],
        forall|i: int| 0 <= i < bs.len() ==> ((#[trigger] (g.f)(o + i)) is Some ==> has_prov(bs[i])),
    ensures tells(cs, q2, c, g2, o),
{
    if unsaid(c, k) { assert(c.drop_first().len() == 0); reveal_with_fuel(tells, 2); } else { lemma_tells_each(v, ps, cs, q2, q3, c, ns, q, k, bs, g, g2, o); }
}

proof fn lemma_tells_each(v: Vw, ps: Seq<usize>, cs: Seq<Node>, q2: Rho, q3: Rho, c: Seq<Ck>, ns: Seq<Node>, q: Rho, k: Seq<Ck>, bs: Seq<AB>, g: Told, g2: Told, o: int)
    requires
        cks_ok(v, ns, q, k, bs), cks_each(cs, q3, c, ns, q, k, ps), vals_same(cs, q2, q3), tells(ns, q, k, g, o), g2.f == g.f,
        forall|i: int| 0 <= i < g2.pl.len() && #[trigger] g2.pl[i] != 0 ==> ps[i] < g.pl.len() && g.pl[ps[i] as int] == g2.pl[i],
        forall|i: int| 0 <= i < bs.len() ==> ((#[trigger] (g.f)(o + i)) is Some ==> has_prov(bs[i])),
    ensures tells(cs, q2, c, g2, o),
    decreases c.len(),
{
    hide(crate::eff_abi::byte_rep);
    if c.len() > 0 {
        let n = c[0].n as int;
        assert(ck_same(cs, q3, c[0], ns, q, k[0], ps));
        assert forall|i: int| 0 <= i < c.drop_first().len() implies ck_same(cs, q3, #[trigger] c.drop_first()[i], ns, q, k.drop_first()[i], ps) by { assert(ck_same(cs, q3, c[i + 1], ns, q, k[i + 1], ps)); }
        let e = bs.skip(n);
        assert forall|i: int| 0 <= i < e.len() implies ((#[trigger] (g.f)(o + n + i)) is Some ==> has_prov(e[i])) by { assert((g.f)(o + (n + i)) is Some ==> has_prov(bs[n + i])); }
        lemma_tells_each(v, ps, cs, q2, q3, c.drop_first(), ns, q, k.drop_first(), e, g, g2, o + n);
        if let Some(w) = word_of_ck(cs, q2, g2.pl, c[0]) {
            assert forall|i: int| 0 <= i < 8 implies ((#[trigger] (g2.f)(o + i)) matches Some(x) ==> x == crate::abi_pass::byte_of(w, i)) by {
                assert((g.f)(o + i) == (g2.f)(o + i));
                assert(bs.take(n)[i] == bs[i]);
                if !(k[0].k is Word || k[0].k is Own) { assert(!has_prov(bs.take(n)[i])); }
            }
        }
    }
}

pub proof fn lemma_own_next(v: Vw, ps: Seq<usize>, cs: Seq<Node>, q2: Rho, q3: Rho, c: SSt, ns: Seq<Node>, q: Rho, st: SSt, nu: Map<(Mem, PV), Seq<u8>>)
    requires
        obs_ok(v, ns, q, st.obs@), vals_same(cs, q2, q3), sp0(q2) == sp0(q3), ps.len() == c.obs@.len(), picks(ps, st.obs@.len()),
        forall|i: int| 0 <= i < c.obs@.len() ==> ob_same(cs, q3, #[trigger] c.obs@[i], ns, q, st.obs@[ps[i] as int], ps), told_own(v, nu, ns, q, st.obs@),
    ensures told_own(v_next(v, ps), nu, cs, q2, c.obs@),
{
    hide(tells);
    hide(cks_ok);
    hide(cks_same);
    reveal(told_own);
    let v2 = v_next(v, ps);
    assert forall|p: PV, i: int| #![trigger nu.contains_key((v2.mem, p)), v2.ob[i]] nu.contains_key((v2.mem, p)) && 0 <= i < c.obs@.len() && c.obs@[i].live
        implies (target(v2.mem, p, 0) matches Some((id, d)) ==> (id == v2.ob[i] ==> tells(cs, q2, c.obs@[i].cs@, mask(v2.mem.objs[id as int].bytes, nu[(v2.mem, p)], d, spots_of(q2, c.obs@)), 0))) by {
        let j = ps[i] as int;
        assert(ob_same(cs, q3, c.obs@[i], ns, q, st.obs@[j], ps));
        if let Some((id, d)) = target(v2.mem, p, 0) {
            if id == v2.ob[i] {
                assert(v.ob[j] == id);
                let (b, h) = (v.mem.objs[id as int].bytes, nu[(v.mem, p)]);
                assert(tells(ns, q, st.obs@[j].cs@, mask(b, h, d, spots_of(q, st.obs@)), 0));
                assert(private(v.mem, v.l, v.ob[j]));
                assert forall|i: int| 0 <= i < b.len() implies ((#[trigger] (mask(b, h, d, spots_of(q, st.obs@)).f)(0 + i)) is Some ==> has_prov(b[i])) by {}
                let (pl, pl2) = (spots_of(q, st.obs@), spots_of(q2, c.obs@));
                assert forall|i: int| 0 <= i < pl2.len() && #[trigger] pl2[i] != 0 implies ps[i] < pl.len() && pl[ps[i] as int] == pl2[i] by { assert(ob_same(cs, q3, c.obs@[i], ns, q, st.obs@[ps[i] as int], ps)); }
                lemma_tells_next(v, ps, cs, q2, q3, c.obs@[i].cs@, ns, q, st.obs@[j].cs@, b, mask(b, h, d, spots_of(q, st.obs@)), mask(b, h, d, spots_of(q2, c.obs@)), 0);
            }
        }
    }
}

// ---- what the machine has ----

/// Nothing writes to a copy.
pub proof fn lemma_copy_still(kn: Known, mem: Mem, l: Lie, s: MState, t: MState, k: nat, a: nat, i: int)
    requires mem_rep(kn, mem, l, s), kn.copy.contains((k, a)), 0 <= i < mem.objs[k as int].size, forall|y: u64| s.mem.dom().contains(y) && #[trigger] t.mem[y] != s.mem[y] ==> s.wr.contains(y),
    ensures t.mem[wrap(a + i)] == s.mem[wrap(a + i)], k < mem.objs.len(), frozen(mem, k),
{
    let y = wrap(a + i);
    assert(!s.wr.contains(y));
    assert(crate::eff_abi::obj_rep(kn, mem, l, mem.objs[k as int], a, s));
    assert(s.mem.dom().contains(wrap(a as u64 + i)));
}

/// The copies in the memories `mem2` and `t`.
pub proof fn lemma_twins(kn: Known, mem: Mem, l: Lie, s: MState, mem2: Mem, t: MState)
    requires
        twins(kn, mem, s.mem), mem_rep(kn, mem, l, s), forall|y: u64| s.mem.dom().contains(y) && #[trigger] t.mem[y] != s.mem[y] ==> s.wr.contains(y),
        forall|k: int| 0 <= k < mem.objs.len() && k < mem2.objs.len() ==> (#[trigger] mem2.objs[k]).size == mem.objs[k].size,
    ensures twins(kn, mem2, t.mem),
{
    hide(mem_rep);
    assert forall|k: nat, a: nat, b: nat, i: int| #![trigger kn.copy.contains((k, a)), kn.copy.contains((k, b)), wrap(a + i)]
        kn.copy.contains((k, a)) && kn.copy.contains((k, b)) && k < mem2.objs.len() && 0 <= i < mem2.objs[k as int].size implies t.mem[wrap(a + i)] == t.mem[wrap(b + i)] by {
        assert(k < mem.objs.len()) by { reveal(mem_rep); }
        assert(mem2.objs[k as int].size == mem.objs[k as int].size);
        lemma_copy_still(kn, mem, l, s, t, k, a, i);
        lemma_copy_still(kn, mem, l, s, t, k, b, i);
    }
}

/// The numbers settled are those that the machine still has.
pub proof fn lemma_told_aside(kn: Known, v: Vw, s: MState, t: MState, nu: Map<(Mem, PV), Seq<u8>>)
    requires told(v, nu, s.mem), v.kn == kn, mem_rep(kn, v.mem, v.l, s), aside(kn, v.mem, v.l, s, t),
    ensures told(v, nu, t.mem),
{
    hide(mem_rep);
    lemma_twins(kn, v.mem, v.l, s, v.mem, t);
    assert forall|p: PV| #[trigger] nu.contains_key((v.mem, p)) implies (target(v.mem, p, 0) matches Some((id, d)) && shows_at(v, id, d, nu[(v.mem, p)], t.mem)) by {
        let (id, d) = target(v.mem, p, 0)->Some_0;
        let n = v.mem.objs[id as int].size;
        if seen(v.mem, v.l, id) {
            let a = (v.l.at)(id)->Some_0;
            lemma_extent(kn, v.mem, v.l, s, id);
            assert forall|i: int| 0 <= i < n - d implies t.mem[#[trigger] wrap(a + d + i)] == s.mem[wrap(a + d + i)] by { lemma_seen_still(kn, v.mem, v.l, s, t, id, d + i); }
            assert(shown(v.mem.objs[id as int], d, nu[(v.mem, p)], t.mem, (a + d) as int));
        }
        assert forall|a: nat| #[trigger] v.kn.copy.contains((id, a)) implies shown(v.mem.objs[id as int], d, nu[(v.mem, p)], t.mem, (a + d) as int) by {
            assert forall|i: int| 0 <= i < n - d implies t.mem[#[trigger] wrap(a + d + i)] == s.mem[wrap(a + d + i)] by { lemma_copy_still(kn, v.mem, v.l, s, t, id, a, d + i); assert(a + d + i == a + (d + i)); }
            assert(shown(v.mem.objs[id as int], d, nu[(v.mem, p)], s.mem, (a + d) as int));
        }
    }
}

proof fn lemma_seen_still(kn: Known, mem: Mem, l: Lie, s: MState, t: MState, id: nat, i: int)
    requires mem_rep(kn, mem, l, s), aside(kn, mem, l, s, t), seen(mem, l, id), 0 <= i < mem.objs[id as int].size, extent(mem, l, id).0 == (l.at)(id)->Some_0, mem.objs[id as int].size <= extent(mem, l, id).1,
    ensures t.mem[wrap((l.at)(id)->Some_0 + i)] == s.mem[wrap((l.at)(id)->Some_0 + i)],
{
    let a = (l.at)(id)->Some_0;
    let y = wrap(a + i);
    assert(crate::eff_abi::obj_rep(kn, mem, l, mem.objs[id as int], a, s));
    assert(s.mem.dom().contains(wrap(a as u64 + i)));
    assert(within(extent(mem, l, id), y as int));
}

} // verus!

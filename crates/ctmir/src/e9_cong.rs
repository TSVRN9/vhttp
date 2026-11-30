//! E9's spec is congruent on views (Task 16, FD-6; review I5): two runs whose dumps have equal views (`vds`,
//! `e9_view`) get the same verdict from every predicate of `e9`; this module has the record layer, `e9_cong_mir` the
//! MIR layer, `e9_cong_run` the run layer and `lemma_e9_congruent` (`e9_run::e9_pipeline` uses it for every decoding).
#[allow(unused_imports)]
use crate::e9::*;
#[allow(unused_imports)]
use crate::e9_rec::*;
#[allow(unused_imports)]
use crate::e9_view::*;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::rel::trim_spec;
#[cfg(verus_keep_ghost)]
use crate::sem::{callee_of, find, find_from, inst_idx, place_ty, proj_ty, rigid, tys_along, ty_kind};
use vstd::prelude::*;

verus! {

/// A run's dumps, as E9 reads them.
pub open spec fn dump_v(d: Dump9) -> DumpV { DumpV { m: crate_v(d.m), e: e9_v(d.e) } }

pub open spec fn vds(ds: Seq<Dump9>) -> Seq<DumpV> { ds.map_values(|d: Dump9| dump_v(d)) }

// ------------------------------------------------------------------ lookups

/// Equal maps: equal lengths and equal images, index by index.
pub proof fn lemma_map2<A, V>(s1: Seq<A>, s2: Seq<A>, f: spec_fn(A) -> V)
    requires s1.map_values(f) == s2.map_values(f),
    ensures s1.len() == s2.len(), forall|i: int| 0 <= i < s1.len() ==> f(#[trigger] s1[i]) == f(s2[i]),
{
    assert(s1.map_values(f).len() == s1.len());
    assert(s2.map_values(f).len() == s2.len());
    assert forall|i: int| 0 <= i < s1.len() implies f(#[trigger] s1[i]) == f(s2[i]) by {
        assert(s1.map_values(f)[i] == f(s1[i]));
        assert(s2.map_values(f)[i] == f(s2[i]));
    }
}

proof fn lemma_find_from_cong<A, V>(s1: Seq<A>, s2: Seq<A>, p: spec_fn(A) -> bool, f: spec_fn(A) -> V, k: nat)
    requires s1.len() == s2.len(), forall|i: int| 0 <= i < s1.len() ==> f(#[trigger] s1[i]) == f(s2[i]),
        forall|a: A, b: A| #[trigger] f(a) == #[trigger] f(b) ==> p(a) == p(b),
    ensures find_from(s1, p, k) == find_from(s2, p, k),
    decreases s1.len() - k,
{
    if k < s1.len() {
        assert(f(s1[k as int]) == f(s2[k as int]));
        lemma_find_from_cong(s1, s2, p, f, k + 1);
    }
}

/// A first-match lookup whose predicate reads only `f`'s view gives the same index on sequences of equal views.
pub proof fn lemma_find_cong<A, V>(s1: Seq<A>, s2: Seq<A>, p: spec_fn(A) -> bool, f: spec_fn(A) -> V)
    requires s1.map_values(f) == s2.map_values(f), forall|a: A, b: A| #[trigger] f(a) == #[trigger] f(b) ==> p(a) == p(b),
    ensures find(s1, p) == find(s2, p),
{
    lemma_map2(s1, s2, f);
    lemma_find_from_cong(s1, s2, p, f, 0);
}

/// Equal views of two runs give equal views per dump.
pub proof fn lemma_vds(ds1: Seq<Dump9>, ds2: Seq<Dump9>)
    requires vds(ds1) == vds(ds2),
    ensures ds1.len() == ds2.len(),
        forall|x: int| 0 <= x < ds1.len() ==> crate_v((#[trigger] ds1[x]).m) == crate_v(ds2[x].m) && e9_v(ds1[x].e) == e9_v(ds2[x].e),
{
    lemma_map2(ds1, ds2, |d: Dump9| dump_v(d));
}

pub open spec fn omark_v(o: Option<Mark>) -> Option<MarkV> { match o { Some(r) => Some(mark_v(r)), None => None } }

pub proof fn lemma_mark_at(e1: E9Rec, e2: E9Rec, d: DefId)
    requires e9_v(e1) == e9_v(e2),
    ensures omark_v(mark_at(e1, d)) == omark_v(mark_at(e2, d)),
{
    lemma_find_cong(e1.marks@, e2.marks@, |r: Mark| r.def == d, |r: Mark| mark_v(r));
    lemma_map2(e1.marks@, e2.marks@, |r: Mark| mark_v(r));
    crate::look::lemma_find_spec(e1.marks@, |r: Mark| r.def == d);
}

pub open spec fn orow_v(o: Option<(nat, Mark)>) -> Option<(nat, MarkV)> { match o { Some((y, r)) => Some((y, mark_v(r))), None => None } }

proof fn lemma_local_in(ds1: Seq<Dump9>, ds2: Seq<Dump9>, k: Seq<u8>, h: Seq<u8>, y: nat)
    requires vds(ds1) == vds(ds2),
    ensures orow_v(local_in(ds1, k, h, y)) == orow_v(local_in(ds2, k, h, y)),
    decreases ds1.len() - y,
{
    lemma_vds(ds1, ds2);
    if y < ds1.len() {
        let (e1, e2) = (ds1[y as int].e, ds2[y as int].e);
        assert(crate_v(ds1[y as int].m) == crate_v(ds2[y as int].m) && e9_v(e1) == e9_v(e2));
        lemma_find_cong(e1.marks@, e2.marks@, local_p(h), |r: Mark| mark_v(r));
        lemma_map2(e1.marks@, e2.marks@, |r: Mark| mark_v(r));
        crate::look::lemma_find_spec(e1.marks@, local_p(h));
        lemma_local_in(ds1, ds2, k, h, y + 1);
        lemma_inst_v(ds1[y as int].m, ds2[y as int].m);
        assert(find(e1.marks@, local_p(h)) == find(e2.marks@, local_p(h)));
        if ds1[y as int].m.crate_name@ == k {
            if let Some(q) = find(e1.marks@, local_p(h)) {
                assert(mark_v(e1.marks@[q as int]) == mark_v(e2.marks@[q as int]));
                assert(ds1[y as int].e.marks@ == e1.marks@);
                assert(find(ds1[y as int].e.marks@, local_p(h)) == Some(q));
                assert(local_in(ds1, k, h, y) == Some((y, e1.marks@[q as int])));
                assert(local_in(ds2, k, h, y) == Some((y, e2.marks@[q as int])));
            } else {
                assert(local_in(ds1, k, h, y) == local_in(ds1, k, h, y + 1));
                assert(local_in(ds2, k, h, y) == local_in(ds2, k, h, y + 1));
            }
        } else {
            assert(local_in(ds1, k, h, y) == local_in(ds1, k, h, y + 1));
            assert(local_in(ds2, k, h, y) == local_in(ds2, k, h, y + 1));
        }
    }
}

pub proof fn lemma_inst_v(m1: MirCrate, m2: MirCrate)
    requires crate_v(m1) == crate_v(m2),
    ensures m1.insts@.len() == m2.insts@.len(), m1.crate_name@ == m2.crate_name@,
        forall|k: int| 0 <= k < m1.insts@.len() ==> inst_v(#[trigger] m1.insts@[k]) == inst_v(m2.insts@[k]),
{
    lemma_map2(m1.insts@, m2.insts@, |i: Inst| inst_v(i));
}

proof fn lemma_local_in_range(ds: Seq<Dump9>, k: Seq<u8>, h: Seq<u8>, y: nat)
    ensures local_in(ds, k, h, y) matches Some((z, _)) ==> z < ds.len(),
    decreases ds.len() - y,
{
    if y < ds.len() { lemma_local_in_range(ds, k, h, y + 1); }
}

pub proof fn lemma_def_row_range(ds: Seq<Dump9>, x: nat, j: nat)
    ensures def_row(ds, x, j) matches Some((y, _)) ==> y < ds.len(),
{
    let i = ds[x as int].m.insts@[j as int];
    if let Some(r) = mark_at(ds[x as int].e, i.def) { lemma_local_in_range(ds, i.krate@, r.hash@, 0); }
}

pub proof fn lemma_def_row(ds1: Seq<Dump9>, ds2: Seq<Dump9>, x: nat, j: nat)
    requires vds(ds1) == vds(ds2), x < ds1.len(), j < ds1[x as int].m.insts@.len(),
    ensures orow_v(def_row(ds1, x, j)) == orow_v(def_row(ds2, x, j)),
{
    lemma_vds(ds1, ds2);
    let (m1, m2) = (ds1[x as int].m, ds2[x as int].m);
    lemma_inst_v(m1, m2);
    assert(inst_v(m1.insts@[j as int]) == inst_v(m2.insts@[j as int]));
    let (i1, i2) = (m1.insts@[j as int], m2.insts@[j as int]);
    lemma_mark_at(ds1[x as int].e, ds2[x as int].e, i1.def);
    if let Some(r) = mark_at(ds1[x as int].e, i1.def) {
        lemma_local_in(ds1, ds2, i1.krate@, r.hash@, 0);
    }
}

pub proof fn lemma_in_ws(ds1: Seq<Dump9>, ds2: Seq<Dump9>, k: Seq<u8>)
    requires vds(ds1) == vds(ds2),
    ensures in_ws(ds1, k) == in_ws(ds2, k),
{
    lemma_vds(ds1, ds2);
    assert forall|y: int| 0 <= y < ds1.len() implies (#[trigger] ds1[y]).m.crate_name@ == ds2[y].m.crate_name@ by {
        lemma_inst_v(ds1[y].m, ds2[y].m);
    }
    if in_ws(ds1, k) { let y = choose|y: int| 0 <= y < ds1.len() && (#[trigger] ds1[y]).m.crate_name@ == k; assert(ds2[y].m.crate_name@ == k); }
    if in_ws(ds2, k) { let y = choose|y: int| 0 <= y < ds2.len() && (#[trigger] ds2[y]).m.crate_name@ == k; assert(ds1[y].m.crate_name@ == k); }
}

// ------------------------------------------------------------------ marks: inside verus!, attributes, cfgs

proof fn lemma_mac_at(es1: Seq<Expn>, es2: Seq<Expn>, q: nat)
    requires es1.map_values(|e: Expn| expn_v(e)) == es2.map_values(|e: Expn| expn_v(e)),
    ensures mac_at(es1, q) == mac_at(es2, q),
    decreases es1.len() - q,
{
    lemma_map2(es1, es2, |e: Expn| expn_v(e));
    if q < es1.len() {
        assert(expn_v(es1[q as int]) == expn_v(es2[q as int]));
        lemma_mac_at(es1, es2, q + 1);
    }
}

proof fn lemma_expns_at(es1: Seq<Expn>, es2: Seq<Expn>)
    requires es1.map_values(|e: Expn| expn_v(e)) == es2.map_values(|e: Expn| expn_v(e)),
    ensures es1.len() == es2.len(), forall|i: int| 0 <= i < es1.len() ==> expn_v(#[trigger] es1[i]) == expn_v(es2[i]),
{
    lemma_map2(es1, es2, |e: Expn| expn_v(e));
}

pub proof fn lemma_in_verus(r1: Mark, r2: Mark)
    requires mark_v(r1) == mark_v(r2),
    ensures in_verus(r1) == in_verus(r2), has_mode(r1) == has_mode(r2), cfgs_ok(r1) == cfgs_ok(r2),
        r1.kind@ == r2.kind@, r1.path@ == r2.path@, r1.def == r2.def, r1.parent == r2.parent, r1.hash@ == r2.hash@,
        r1.attrs is Some == r2.attrs is Some, r1.expn is Some == r2.expn is Some,
        (r1.attrs is Some ==> r1.attrs->Some_0@.map_values(|a: Vec<u8>| a@) == r2.attrs->Some_0@.map_values(|a: Vec<u8>| a@)),
{
    if r1.expn is Some {
        let (u, v) = (r1.expn->Some_0@, r2.expn->Some_0@);
        lemma_expns_at(u, v);
        lemma_mac_at(u, v, 0);
        if let Some(a) = mac_at(u, 0) {
            crate::e9_check::lemma_mac_at(u, 0);
            assert(expn_v(u[a as int]) == expn_v(v[a as int]));
            lemma_mac_at(u, v, a + 1);
            if let Some(b) = mac_at(u, a + 1) {
                crate::e9_check::lemma_mac_at(u, a + 1);
                assert(expn_v(u[b as int]) == expn_v(v[b as int]));
                lemma_mac_at(u, v, b + 1);
                if let Some(c) = mac_at(u, b + 1) {
                    crate::e9_check::lemma_mac_at(u, b + 1);
                    assert(expn_v(u[c as int]) == expn_v(v[c as int]));
                    assert(verus_after(u, b + 1) == verus_after(v, b + 1)) by {
                        assert forall|y: int| #![trigger u[y]] #![trigger v[y]] b + 1 <= y < c implies link_ok(u[y]) == link_ok(v[y]) by { assert(expn_v(u[y]) == expn_v(v[y])); }
                    }
                }
            }
        }
    }
    if r1.attrs is Some {
        let (u, v) = (r1.attrs->Some_0@, r2.attrs->Some_0@);
        lemma_map2(u, v, |a: Vec<u8>| a@);
        if has_mode(r1) { let q = choose|q: int| 0 <= q < u.len() && ghost_mode(trim_spec((#[trigger] u[q])@)); assert(ghost_mode(trim_spec(v[q]@))); }
        if has_mode(r2) { let q = choose|q: int| 0 <= q < v.len() && ghost_mode(trim_spec((#[trigger] v[q])@)); assert(ghost_mode(trim_spec(u[q]@))); }
    }
    if r1.cfgs is Some {
        let (u, v) = (r1.cfgs->Some_0@, r2.cfgs->Some_0@);
        lemma_map2(u, v, |c: CfgRec| cfg_v(c));
        assert forall|q: int| #![trigger u[q]] #![trigger v[q]] 0 <= q < u.len() implies cfg_ok(u[q]) == cfg_ok(v[q]) by {
            assert(cfg_v(u[q]) == cfg_v(v[q]));
        }
    }
}

proof fn lemma_attrs_ok(a1: Seq<Vec<u8>>, a2: Seq<Vec<u8>>, path: Seq<u8>)
    requires a1.map_values(|a: Vec<u8>| a@) == a2.map_values(|a: Vec<u8>| a@),
    ensures attrs_ok(a1, path) == attrs_ok(a2, path),
{
    lemma_map2(a1, a2, |a: Vec<u8>| a@);
    assert forall|q: int| #![trigger a1[q]] #![trigger a2[q]] 0 <= q < a1.len() implies a1[q]@ == a2[q]@ by {}
}

pub proof fn lemma_chain_ok(e1: E9Rec, e2: E9Rec, d: DefId, fuel: nat)
    requires e9_v(e1) == e9_v(e2),
    ensures chain_ok(e1, d, fuel) == chain_ok(e2, d, fuel),
    decreases fuel,
{
    if fuel > 0 {
        lemma_mark_at(e1, e2, d);
        if let Some(r1) = mark_at(e1, d) {
            let r2 = mark_at(e2, d)->Some_0;
            lemma_in_verus(r1, r2);
            if r1.attrs is Some { lemma_attrs_ok(r1.attrs->Some_0@, r2.attrs->Some_0@, r1.path@); }
            if let Some(p) = r1.parent { lemma_chain_ok(e1, e2, p, (fuel - 1) as nat); }
        }
    }
}

pub proof fn lemma_marked(ds1: Seq<Dump9>, ds2: Seq<Dump9>, x: nat, j: nat)
    requires vds(ds1) == vds(ds2), x < ds1.len(), j < ds1[x as int].m.insts@.len(),
    ensures marked(ds1, x, j) == marked(ds2, x, j),
{
    lemma_vds(ds1, ds2);
    lemma_inst_v(ds1[x as int].m, ds2[x as int].m);
    assert(inst_v(ds1[x as int].m.insts@[j as int]) == inst_v(ds2[x as int].m.insts@[j as int]));
    lemma_in_ws(ds1, ds2, ds1[x as int].m.insts@[j as int].krate@);
    lemma_def_row(ds1, ds2, x, j);
    if let Some((y, r1)) = def_row(ds1, x, j) {
        let r2 = def_row(ds2, x, j)->Some_0.1;
        lemma_in_verus(r1, r2);
        assert(def_row(ds2, x, j)->Some_0.0 == y);
        lemma_def_row_range(ds1, x, j);
        assert(e9_v(ds1[y as int].e) == e9_v(ds2[y as int].e));
        lemma_chain_ok(ds1[y as int].e, ds2[y as int].e, r1.def, ds1[y as int].e.marks@.len() + 1);
        assert(ds1[y as int].e.marks@.len() == e9_v(ds2[y as int].e).marks.len());
    }
}

} // verus!



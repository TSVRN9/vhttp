//! E9's spec is congruent on views, run layer (Task 16, FD-6; review I5): stubs, edges, the allowed mention, walks,
//! roots, completeness, the manifest check and the report lines agree on runs with equal views (`vds`).
#[allow(unused_imports)]
use crate::e9::*;
#[cfg(verus_keep_ghost)]
use crate::e9_cong::*;
#[cfg(verus_keep_ghost)]
use crate::e9_cong_mir::*;
#[allow(unused_imports)]
use crate::e9_rec::*;
#[allow(unused_imports)]
use crate::e9_view::*;
#[cfg(verus_keep_ghost)]
use crate::look::lemma_find_spec;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::rel::trim_spec;
#[cfg(verus_keep_ghost)]
use crate::json::print;
#[allow(unused_imports)]
use crate::json::Json;
#[cfg(verus_keep_ghost)]
use crate::json_inj::theorem_print_injective;
#[cfg(verus_keep_ghost)]
use crate::policy::{split, starts};
#[cfg(verus_keep_ghost)]
use crate::sem::{find, inst_idx, rigid};
use vstd::prelude::*;

verus! {

/// Dump `x`'s views agree.
pub proof fn lemma_dx(ds1: Seq<Dump9>, ds2: Seq<Dump9>, x: nat)
    requires vds(ds1) == vds(ds2), x < ds1.len(),
    ensures x < ds2.len(), crate_v(ds1[x as int].m) == crate_v(ds2[x as int].m), e9_v(ds1[x as int].e) == e9_v(ds2[x as int].e),
        ds1[x as int].m.insts@.len() == ds2[x as int].m.insts@.len(),
        ds1[x as int].e.mono@.len() == ds2[x as int].e.mono@.len(), ds1[x as int].e.statics@.len() == ds2[x as int].e.statics@.len(),
        ds1[x as int].e.asm@.len() == ds2[x as int].e.asm@.len(), ds1[x as int].e.reifies@ == ds2[x as int].e.reifies@,
        ds1[x as int].e.share_generics == ds2[x as int].e.share_generics,
{
    lemma_vds(ds1, ds2);
    assert(crate_v(ds1[x as int].m) == crate_v(ds2[x as int].m) && e9_v(ds1[x as int].e) == e9_v(ds2[x as int].e));
    lemma_inst_v(ds1[x as int].m, ds2[x as int].m);
    let (e1, e2) = (ds1[x as int].e, ds2[x as int].e);
    lemma_map2(e1.mono@, e2.mono@, |r: MonoRow| mono_v(r));
    lemma_map2(e1.statics@, e2.statics@, |r: StaticRow| static_v(r));
    lemma_map2(e1.asm@, e2.asm@, |r: AsmRow| asm_v(r));
}

// ------------------------------------------------------------------ stubs

proof fn lemma_stub_abc(ds1: Seq<Dump9>, ds2: Seq<Dump9>, x: nat, k: nat)
    requires vds(ds1) == vds(ds2), x < ds1.len(), k < ds1[x as int].m.insts@.len(),
    ensures stub_a(ds1, x, k) == stub_a(ds2, x, k), stub_b(ds1, x, k) == stub_b(ds2, x, k), stub_c(ds1, x, k) == stub_c(ds2, x, k),
{
    lemma_dx(ds1, ds2, x);
    lemma_inst_preds(ds1[x as int].m, ds2[x as int].m, k);
    lemma_def_row(ds1, ds2, x, k);
    if let Some((_, r1)) = def_row(ds1, x, k) {
        let r2 = def_row(ds2, x, k)->Some_0.1;
        lemma_in_verus(r1, r2);
        if let (Some(v1), Some(v2)) = (r1.attrs, r2.attrs) {
            lemma_map2(v1@, v2@, |a: Vec<u8>| a@);
            if v1@.len() == 1 { assert(v1@[0]@ == v2@[0]@); }
        }
    }
}

proof fn lemma_gct1(ds1: Seq<Dump9>, ds2: Seq<Dump9>, x: nat, t: Ty)
    requires vds(ds1) == vds(ds2), x < ds1.len(), ghost_closure_ty(ds1, x, t),
    ensures ghost_closure_ty(ds2, x, t),
{
    lemma_dx(ds1, ds2, x);
    let (m1, m2) = (ds1[x as int].m, ds2[x as int].m);
    lemma_rigid(m1, m2, t);
    if let Some(RigidTy::Closure(cd, _)) = rigid(m1, t) {
        let c = choose|c: int| 0 <= c < m1.insts@.len() && (#[trigger] m1.insts@[c]).def == cd && stub_c(ds1, x, c as nat);
        lemma_at(m1, m2, c as nat);
        lemma_stub_abc(ds1, ds2, x, c as nat);
        assert(m2.insts@[c].def == cd && stub_c(ds2, x, c as nat));
    }
}

pub proof fn lemma_gct(ds1: Seq<Dump9>, ds2: Seq<Dump9>, x: nat)
    requires vds(ds1) == vds(ds2), x < ds1.len(),
    ensures forall|t: Ty| #![trigger ghost_closure_ty(ds1, x, t)] #![trigger ghost_closure_ty(ds2, x, t)]
        ghost_closure_ty(ds1, x, t) == ghost_closure_ty(ds2, x, t),
{
    assert forall|t: Ty| #![trigger ghost_closure_ty(ds1, x, t)] #![trigger ghost_closure_ty(ds2, x, t)]
        ghost_closure_ty(ds1, x, t) == ghost_closure_ty(ds2, x, t) by {
        lemma_dx(ds1, ds2, x);
        if ghost_closure_ty(ds1, x, t) { lemma_gct1(ds1, ds2, x, t); }
        if ghost_closure_ty(ds2, x, t) { lemma_gct1(ds2, ds1, x, t); }
    }
}

pub proof fn lemma_stub(ds1: Seq<Dump9>, ds2: Seq<Dump9>, x: nat, k: nat)
    requires vds(ds1) == vds(ds2), x < ds1.len(), k < ds1[x as int].m.insts@.len(),
    ensures stub(ds1, x, k) == stub(ds2, x, k),
{
    lemma_dx(ds1, ds2, x);
    lemma_stub_abc(ds1, ds2, x, k);
    lemma_gct(ds1, ds2, x);
    lemma_at(ds1[x as int].m, ds2[x as int].m, k);
}

pub proof fn lemma_stub_all(ds1: Seq<Dump9>, ds2: Seq<Dump9>, x: nat)
    requires vds(ds1) == vds(ds2), x < ds1.len(),
    ensures forall|k: nat| #![trigger stub(ds1, x, k)] #![trigger stub(ds2, x, k)] k < ds1[x as int].m.insts@.len() ==> stub(ds1, x, k) == stub(ds2, x, k),
{
    assert forall|k: nat| #![trigger stub(ds1, x, k)] #![trigger stub(ds2, x, k)] k < ds1[x as int].m.insts@.len() implies
        stub(ds1, x, k) == stub(ds2, x, k) by { lemma_stub(ds1, ds2, x, k); }
}

// ------------------------------------------------------------------ edges

pub open spec fn omono_v(o: Option<MonoRow>) -> Option<MonoV> { match o { Some(r) => Some(mono_v(r)), None => None } }
pub open spec fn ostatic_v(o: Option<StaticRow>) -> Option<StaticV> { match o { Some(r) => Some(static_v(r)), None => None } }

pub proof fn lemma_mono_row(e1: E9Rec, e2: E9Rec, id: InstanceDef)
    requires e9_v(e1) == e9_v(e2),
    ensures omono_v(mono_row(e1, id)) == omono_v(mono_row(e2, id)),
{
    lemma_find_cong(e1.mono@, e2.mono@, |r: MonoRow| r.inst == id, |r: MonoRow| mono_v(r));
    lemma_map2(e1.mono@, e2.mono@, |r: MonoRow| mono_v(r));
    lemma_find_spec(e1.mono@, |r: MonoRow| r.inst == id);
}

pub proof fn lemma_static_row_all(e1: E9Rec, e2: E9Rec)
    requires e9_v(e1) == e9_v(e2),
    ensures forall|d: DefId| #![trigger static_row(e1, d)] #![trigger static_row(e2, d)] ostatic_v(static_row(e1, d)) == ostatic_v(static_row(e2, d)),
{
    assert forall|d: DefId| #![trigger static_row(e1, d)] #![trigger static_row(e2, d)] ostatic_v(static_row(e1, d)) == ostatic_v(static_row(e2, d)) by {
        lemma_find_cong(e1.statics@, e2.statics@, |r: StaticRow| r.def == d, |r: StaticRow| static_v(r));
        lemma_map2(e1.statics@, e2.statics@, |r: StaticRow| static_v(r));
        lemma_find_spec(e1.statics@, |r: StaticRow| r.def == d);
    }
}

pub proof fn lemma_in_ids_all(m1: MirCrate, m2: MirCrate)
    requires crate_v(m1) == crate_v(m2),
    ensures forall|us: Seq<usize>, k: nat| #![trigger in_ids(m1, us, k)] #![trigger in_ids(m2, us, k)] in_ids(m1, us, k) == in_ids(m2, us, k),
{
    lemma_inst_idx_all(m1, m2);
}

proof fn lemma_via_statics(m1: MirCrate, m2: MirCrate, e1: E9Rec, e2: E9Rec, ss: Seq<DefId>, k: nat)
    requires crate_v(m1) == crate_v(m2), e9_v(e1) == e9_v(e2),
    ensures via_statics(m1, e1, ss, k) == via_statics(m2, e2, ss, k),
{
    lemma_static_row_all(e1, e2);
    lemma_in_ids_all(m1, m2);
    assert forall|d: DefId| #![trigger static_reach(m1, e1, d, k)] #![trigger static_reach(m2, e2, d, k)]
        static_reach(m1, e1, d, k) == static_reach(m2, e2, d, k) by {
        assert(ostatic_v(static_row(e1, d)) == ostatic_v(static_row(e2, d)));
    }
}

proof fn lemma_edge(ds1: Seq<Dump9>, ds2: Seq<Dump9>, x: nat, j: nat, k: nat)
    requires vds(ds1) == vds(ds2), x < ds1.len(), j < ds1[x as int].m.insts@.len(),
    ensures edge(ds1, x, j, k) == edge(ds2, x, j, k),
{
    lemma_dx(ds1, ds2, x);
    let (m1, m2, e1, e2) = (ds1[x as int].m, ds2[x as int].m, ds1[x as int].e, ds2[x as int].e);
    lemma_at(m1, m2, j);
    lemma_mono_row(e1, e2, m1.insts@[j as int].id);
    lemma_in_ids_all(m1, m2);
    if let Some(r) = mono_row(e1, m1.insts@[j as int].id) { lemma_via_statics(m1, m2, e1, e2, r.statics@, k); }
    if let (Some(b1), Some(b2)) = (m1.insts@[j as int].body, m2.insts@[j as int].body) {
        assert(body_v(b1) == body_v(b2));
        lemma_body(b1, b2);
        assert forall|bi: int| #![trigger b1.blocks@[bi]] #![trigger b2.blocks@[bi]] 0 <= bi < b1.blocks@.len() implies
            (b1.blocks@[bi].terminator.kind is Call) == (b2.blocks@[bi].terminator.kind is Call)
            && b1.blocks@[bi].statements@.len() == b2.blocks@[bi].statements@.len()
            && (b1.blocks@[bi].terminator.kind is Call ==> call_target(m1, b1, b1.blocks@[bi].terminator.kind->Call_func)
                == call_target(m2, b2, b2.blocks@[bi].terminator.kind->Call_func)) by {
            lemma_block(b1.blocks@[bi], b2.blocks@[bi]);
            if let (TerminatorKind::Call { func: f1, .. }, TerminatorKind::Call { func: f2, .. }) = (b1.blocks@[bi].terminator.kind, b2.blocks@[bi].terminator.kind) {
                lemma_call_target(m1, m2, b1, b2, f1, f2);
            }
        }
        assert forall|bi: int, si: int| #![trigger b1.blocks@[bi].statements@[si]] #![trigger b2.blocks@[bi].statements@[si]]
            0 <= bi < b1.blocks@.len() && 0 <= si < b1.blocks@[bi].statements@.len() implies
            reify_at(m1, e1, b1.blocks@[bi].statements@[si]) == reify_at(m2, e2, b2.blocks@[bi].statements@[si]) by {
            lemma_block(b1.blocks@[bi], b2.blocks@[bi]);
            lemma_reify_at(m1, m2, e1, e2, b1.blocks@[bi].statements@[si], b2.blocks@[bi].statements@[si]);
        }
        if edge_r(ds1, x, j, k) {
            let (bi, si) = choose|bi: int, si: int| 0 <= bi < b1.blocks@.len() && 0 <= si < b1.blocks@[bi].statements@.len()
                && #[trigger] reify_at(m1, e1, b1.blocks@[bi].statements@[si]) == Some(k);
            assert(reify_at(m2, e2, b2.blocks@[bi].statements@[si]) == Some(k));
        }
        if edge_r(ds2, x, j, k) {
            let (bi, si) = choose|bi: int, si: int| 0 <= bi < b2.blocks@.len() && 0 <= si < b2.blocks@[bi].statements@.len()
                && #[trigger] reify_at(m2, e2, b2.blocks@[bi].statements@[si]) == Some(k);
            assert(reify_at(m1, e1, b1.blocks@[bi].statements@[si]) == Some(k));
        }
        if edge_c(m1, j, k) {
            let bi = choose|bi: int| 0 <= bi < b1.blocks@.len() && (#[trigger] b1.blocks@[bi]).terminator.kind is Call
                && call_target(m1, b1, b1.blocks@[bi].terminator.kind->Call_func) == Some(k);
            assert(b2.blocks@[bi].terminator.kind is Call);
        }
        if edge_c(m2, j, k) {
            let bi = choose|bi: int| 0 <= bi < b2.blocks@.len() && (#[trigger] b2.blocks@[bi]).terminator.kind is Call
                && call_target(m2, b2, b2.blocks@[bi].terminator.kind->Call_func) == Some(k);
            assert(b1.blocks@[bi].terminator.kind is Call);
        }
    }
}

pub proof fn lemma_edge_all(ds1: Seq<Dump9>, ds2: Seq<Dump9>, x: nat)
    requires vds(ds1) == vds(ds2), x < ds1.len(),
    ensures forall|j: nat, k: nat| #![trigger edge(ds1, x, j, k)] #![trigger edge(ds2, x, j, k)]
        j < ds1[x as int].m.insts@.len() ==> edge(ds1, x, j, k) == edge(ds2, x, j, k),
{
    assert forall|j: nat, k: nat| #![trigger edge(ds1, x, j, k)] #![trigger edge(ds2, x, j, k)]
        j < ds1[x as int].m.insts@.len() implies edge(ds1, x, j, k) == edge(ds2, x, j, k) by { lemma_edge(ds1, ds2, x, j, k); }
}

// ------------------------------------------------------------------ the allowed mention, one instance

proof fn lemma_allowed(ds1: Seq<Dump9>, ds2: Seq<Dump9>, x: nat, j: nat, k: nat)
    requires vds(ds1) == vds(ds2), x < ds1.len(), j < ds1[x as int].m.insts@.len(), k < ds1[x as int].m.insts@.len(),
    ensures allowed(ds1, x, j, k) == allowed(ds2, x, j, k),
{
    lemma_dx(ds1, ds2, x);
    let (m1, m2, e1, e2) = (ds1[x as int].m, ds2[x as int].m, ds1[x as int].e, ds2[x as int].e);
    lemma_at(m1, m2, j);
    lemma_at(m1, m2, k);
    lemma_gct(ds1, ds2, x);
    if let (Some(b1), Some(b2)) = (m1.insts@[j as int].body, m2.insts@[j as int].body) {
        assert(body_v(b1) == body_v(b2));
        assert forall|y: int| #![trigger allowed_row(ds1, x, b1, k, y)] #![trigger allowed_row(ds2, x, b2, k, y)] 0 <= y < e1.reifies@.len()
            implies allowed_row(ds1, x, b1, k, y) == allowed_row(ds2, x, b2, k, y) by {
            let t = e1.reifies@[y].fn_ty;
            lemma_rigid(m1, m2, t);
            if let Some(RigidTy::Closure(cd, _)) = rigid(m1, t) { lemma_only_anf(m1, m2, b1, b2, t, cd); }
        }
    }
}

proof fn lemma_mono_ok(e1: E9Rec, e2: E9Rec, id: InstanceDef)
    requires e9_v(e1) == e9_v(e2),
    ensures mono_ok(e1, id) == mono_ok(e2, id), mono_row(e1, id) is Some == mono_row(e2, id) is Some,
        mono_row(e1, id) matches Some(r) ==> r.entry == mono_row(e2, id)->Some_0.entry,
{
    lemma_mono_row(e1, e2, id);
    lemma_static_row_all(e1, e2);
}

pub proof fn lemma_local_ok(ds1: Seq<Dump9>, ds2: Seq<Dump9>, x: nat, j: nat)
    requires vds(ds1) == vds(ds2), x < ds1.len(), j < ds1[x as int].m.insts@.len(),
    ensures local_ok(ds1, x, j) == local_ok(ds2, x, j),
{
    lemma_dx(ds1, ds2, x);
    let (m1, m2, e1, e2) = (ds1[x as int].m, ds2[x as int].m, ds1[x as int].e, ds2[x as int].e);
    lemma_at(m1, m2, j);
    lemma_marked(ds1, ds2, x, j);
    lemma_mono_ok(e1, e2, m1.insts@[j as int].id);
    lemma_resolved(m1, m2, e1, e2, j);
    lemma_stub_all(ds1, ds2, x);
    lemma_edge_all(ds1, ds2, x);
    assert forall|k: nat| #![trigger edge(ds1, x, j, k)] #![trigger edge(ds2, x, j, k)] k < m1.insts@.len() implies
        allowed(ds1, x, j, k) == allowed(ds2, x, j, k) by { lemma_allowed(ds1, ds2, x, j, k); }
}

// ------------------------------------------------------------------ walks, roots, completeness

proof fn lemma_walk(ds1: Seq<Dump9>, ds2: Seq<Dump9>, x: nat, p: Seq<nat>)
    requires vds(ds1) == vds(ds2), x < ds1.len(),
    ensures walk(ds1, x, p) == walk(ds2, x, p),
{
    lemma_dx(ds1, ds2, x);
    lemma_stub_all(ds1, ds2, x);
    lemma_edge_all(ds1, ds2, x);
}

pub proof fn lemma_walk_ok(ds1: Seq<Dump9>, ds2: Seq<Dump9>, x: nat, k: nat)
    requires vds(ds1) == vds(ds2), x < ds1.len(),
    ensures walk_ok(ds1, x, k) == walk_ok(ds2, x, k),
{
    lemma_dx(ds1, ds2, x);
    assert forall|p: Seq<nat>| #![trigger walk(ds1, x, p)] #![trigger walk(ds2, x, p)]
        walk(ds1, x, p) == walk(ds2, x, p) && (walk(ds1, x, p) ==> local_ok(ds1, x, p.last()) == local_ok(ds2, x, p.last())) by {
        lemma_walk(ds1, ds2, x, p);
        if walk(ds1, x, p) { lemma_local_ok(ds1, ds2, x, p.last()); }
    }
}

pub proof fn lemma_roots(ds1: Seq<Dump9>, ds2: Seq<Dump9>, x: nat, i: nat)
    requires vds(ds1) == vds(ds2),
    ensures e9_root(ds1, x, i) == e9_root(ds2, x, i), e9_entry(ds1, x, i) == e9_entry(ds2, x, i),
        e9_root(ds1, x, i) ==> ds1[x as int].m.insts@[i as int].name@ == ds2[x as int].m.insts@[i as int].name@,
        e9_entry(ds1, x, i) ==> ds1[x as int].m.insts@[i as int].name@ == ds2[x as int].m.insts@[i as int].name@,
{
    lemma_vds(ds1, ds2);
    if x < ds1.len() {
        lemma_dx(ds1, ds2, x);
        if i < ds1[x as int].m.insts@.len() {
            lemma_at(ds1[x as int].m, ds2[x as int].m, i);
            lemma_mono_ok(ds1[x as int].e, ds2[x as int].e, ds1[x as int].m.insts@[i as int].id);
            lemma_stub(ds1, ds2, x, i);
            lemma_walk_ok(ds1, ds2, x, i);
        }
    }
}

proof fn lemma_dump_ok(ds1: Seq<Dump9>, ds2: Seq<Dump9>, x: nat)
    requires vds(ds1) == vds(ds2), x < ds1.len(),
    ensures (forall|q: int| 0 <= q < ds1[x as int].e.mono@.len() ==> #[trigger] row_ok(ds1, x, q))
            == (forall|q: int| 0 <= q < ds2[x as int].e.mono@.len() ==> #[trigger] row_ok(ds2, x, q)),
        (forall|s: int| 0 <= s < ds1[x as int].e.statics@.len() ==> #[trigger] e9_static(ds1, x, s as nat))
            == (forall|s: int| 0 <= s < ds2[x as int].e.statics@.len() ==> #[trigger] e9_static(ds2, x, s as nat)),
{
    lemma_dx(ds1, ds2, x);
    let (m1, m2, e1, e2) = (ds1[x as int].m, ds2[x as int].m, ds1[x as int].e, ds2[x as int].e);
    lemma_map2(e1.mono@, e2.mono@, |r: MonoRow| mono_v(r));
    lemma_map2(e1.statics@, e2.statics@, |r: StaticRow| static_v(r));
    lemma_inst_idx_all(m1, m2);
    lemma_stub_all(ds1, ds2, x);
    lemma_in_ids_all(m1, m2);
    assert forall|q: int| #![trigger row_ok(ds1, x, q)] #![trigger row_ok(ds2, x, q)] 0 <= q < e1.mono@.len() implies
        row_ok(ds1, x, q) == row_ok(ds2, x, q) by {
        assert(mono_v(e1.mono@[q]) == mono_v(e2.mono@[q]));
        if let Some(i) = inst_idx(m1, e1.mono@[q].inst) { lemma_roots(ds1, ds2, x, i); }
    }
    assert forall|s: int| #![trigger e9_static(ds1, x, s as nat)] #![trigger e9_static(ds2, x, s as nat)] 0 <= s < e1.statics@.len() implies
        e9_static(ds1, x, s as nat) == e9_static(ds2, x, s as nat) by {
        assert(static_v(e1.statics@[s]) == static_v(e2.statics@[s]));
        assert forall|k: nat| #![trigger walk_ok(ds1, x, k)] #![trigger walk_ok(ds2, x, k)] walk_ok(ds1, x, k) == walk_ok(ds2, x, k) by {
            lemma_walk_ok(ds1, ds2, x, k);
        }
        assert forall|k: nat| #![trigger in_ids(m1, e1.statics@[s].raw@, k)] in_ids(m1, e1.statics@[s].raw@, k) implies k < m1.insts@.len() by {
            let y = choose|y: int| 0 <= y < e1.statics@[s].raw@.len() && inst_idx(m1, #[trigger] e1.statics@[s].raw@[y]) == Some(k);
        }
    }
}

proof fn lemma_complete1(ds1: Seq<Dump9>, ds2: Seq<Dump9>)
    requires vds(ds1) == vds(ds2), e9_complete(ds1),
    ensures e9_complete(ds2),
{
    lemma_vds(ds1, ds2);
    assert forall|x: int| 0 <= x < ds2.len() implies {
        &&& forall|q: int| 0 <= q < ds2[x].e.mono@.len() ==> #[trigger] row_ok(ds2, x as nat, q)
        &&& forall|s: int| 0 <= s < ds2[x].e.statics@.len() ==> #[trigger] e9_static(ds2, x as nat, s as nat)
        &&& ds2[x].e.asm@.len() == 0
    } by {
        lemma_dx(ds1, ds2, x as nat);
        lemma_dump_ok(ds1, ds2, x as nat);
    }
}

pub proof fn lemma_complete(ds1: Seq<Dump9>, ds2: Seq<Dump9>)
    requires vds(ds1) == vds(ds2),
    ensures e9_complete(ds1) == e9_complete(ds2),
{
    if e9_complete(ds1) { lemma_complete1(ds1, ds2); }
    if e9_complete(ds2) { lemma_complete1(ds2, ds1); }
}

// ------------------------------------------------------------------ the manifest, the report lines, the statement

proof fn lemma_ws_ok1(ds1: Seq<Dump9>, ds2: Seq<Dump9>, man: Seq<u8>)
    requires vds(ds1) == vds(ds2), ws_ok(ds1, man),
    ensures ws_ok(ds2, man),
{
    lemma_vds(ds1, ds2);
    let ls = split(man, 10u8);
    assert forall|x: int| 0 <= x < ds2.len() implies is_member(ls, (#[trigger] ds2[x]).m.crate_name@) by {
        lemma_inst_v(ds1[x].m, ds2[x].m);
        assert(is_member(ls, ds1[x].m.crate_name@));
    }
    assert forall|q: int| 0 <= q < ls.len() && starts(#[trigger] ls[q], b"member "@) implies
        exists|x: int| 0 <= x < ds2.len() && b"member "@ + (#[trigger] ds2[x]).m.crate_name@ == ls[q] by {
        let x = choose|x: int| 0 <= x < ds1.len() && b"member "@ + (#[trigger] ds1[x]).m.crate_name@ == ls[q];
        lemma_inst_v(ds1[x].m, ds2[x].m);
        assert(b"member "@ + ds2[x].m.crate_name@ == ls[q]);
    }
    assert forall|x: int, i: int| 0 <= x < ds2.len() && 0 <= i < ds2[x].m.insts@.len() implies
        is_member(ls, (#[trigger] ds2[x].m.insts@[i]).krate@) || is_external(ls, ds2[x].m.insts@[i].krate@) by {
        lemma_dx(ds1, ds2, x as nat);
        lemma_at(ds1[x].m, ds2[x].m, i as nat);
        assert(is_member(ls, ds1[x].m.insts@[i].krate@) || is_external(ls, ds1[x].m.insts@[i].krate@));
    }
    assert forall|x: int, i: int| 0 <= x < ds2.len() && 0 <= i < ds2[x].e.crates@.len() implies src_ok(ls, #[trigger] ds2[x].e.crates@[i]) by {
        lemma_dx(ds1, ds2, x as nat);
        lemma_map2(ds1[x].e.crates@, ds2[x].e.crates@, |c: CrateRow| crate_row_v(c));
        assert(crate_row_v(ds1[x].e.crates@[i]) == crate_row_v(ds2[x].e.crates@[i]));
        assert(src_ok(ls, ds1[x].e.crates@[i]));
    }
    assert forall|x: int| 0 <= x < ds2.len() implies crate::e9_feat::feats_x((#[trigger] ds2[x]).m.crate_name@, crate::rel::views(ds2[x].e.args@), ls) by {
        lemma_dx(ds1, ds2, x as nat);
        lemma_inst_v(ds1[x].m, ds2[x].m);
        assert(crate::rel::views(ds1[x].e.args@) =~= e9_v(ds1[x].e).args);
        assert(crate::rel::views(ds2[x].e.args@) =~= e9_v(ds2[x].e).args);
        assert(crate::e9_feat::feats_x(ds1[x].m.crate_name@, crate::rel::views(ds1[x].e.args@), ls));
    }
}

proof fn lemma_line9_1(ds1: Seq<Dump9>, ds2: Seq<Dump9>, l: Seq<u8>)
    requires vds(ds1) == vds(ds2), line9_ok(ds1, l),
    ensures line9_ok(ds2, l),
{
    reveal(line9_ok);
    if starts(l, p_e9()) && ends_ok(l) {
        let (x, i) = choose|x: nat, i: nat| #![trigger e9_root(ds1, x, i)] e9_root(ds1, x, i) && l == root_line(ds1[x as int].m.insts@[i as int].name@);
        lemma_roots(ds1, ds2, x, i);
        assert(e9_root(ds2, x, i) && l == root_line(ds2[x as int].m.insts@[i as int].name@));
    }
    if starts(l, p_entry()) && ends_ok(l) {
        let (x, i) = choose|x: nat, i: nat| #![trigger e9_entry(ds1, x, i)] e9_entry(ds1, x, i) && l == entry_line(ds1[x as int].m.insts@[i as int].name@);
        lemma_roots(ds1, ds2, x, i);
        assert(e9_entry(ds2, x, i) && l == entry_line(ds2[x as int].m.insts@[i as int].name@));
    }
}

proof fn lemma_holds1(ds1: Seq<Dump9>, ds2: Seq<Dump9>, man: Seq<u8>, out: Seq<u8>, all: bool)
    requires vds(ds1) == vds(ds2), e9_holds(ds1, man, out, all),
    ensures e9_holds(ds2, man, out, all),
{
    lemma_ws_ok1(ds1, ds2, man);
    lemma_complete(ds1, ds2);
    let lines = choose|lines: Seq<Seq<u8>>| out == lines.flatten() && forall|k: int| 0 <= k < lines.len() ==> line9_ok(ds1, #[trigger] lines[k]);
    assert forall|k: int| 0 <= k < lines.len() implies line9_ok(ds2, #[trigger] lines[k]) by { lemma_line9_1(ds1, ds2, lines[k]); }
}

/// **E9's spec is congruent on views**: two runs whose dumps have equal views (`vds`) get the same verdict from the
/// report's claims (the manifest check, completeness, every report line).
pub proof fn lemma_e9_congruent(ds1: Seq<Dump9>, ds2: Seq<Dump9>, man: Seq<u8>, out: Seq<u8>, all: bool)
    requires vds(ds1) == vds(ds2),
    ensures e9_holds(ds1, man, out, all) == e9_holds(ds2, man, out, all), ws_ok(ds1, man) == ws_ok(ds2, man),
        e9_complete(ds1) == e9_complete(ds2), forall|l: Seq<u8>| #![trigger line9_ok(ds1, l)] #![trigger line9_ok(ds2, l)] line9_ok(ds1, l) == line9_ok(ds2, l),
{
    if e9_holds(ds1, man, out, all) { lemma_holds1(ds1, ds2, man, out, all); }
    if e9_holds(ds2, man, out, all) { lemma_holds1(ds2, ds1, man, out, all); }
    if ws_ok(ds1, man) { lemma_ws_ok1(ds1, ds2, man); }
    if ws_ok(ds2, man) { lemma_ws_ok1(ds2, ds1, man); }
    lemma_complete(ds1, ds2);
    assert forall|l: Seq<u8>| #![trigger line9_ok(ds1, l)] #![trigger line9_ok(ds2, l)] line9_ok(ds1, l) == line9_ok(ds2, l) by {
        if line9_ok(ds1, l) { lemma_line9_1(ds1, ds2, l); }
        if line9_ok(ds2, l) { lemma_line9_1(ds2, ds1, l); }
    }
}

/// Any two decodings of the same dumps have equal views (`print` is injective up to `jeq`; `decode_crate` and
/// `decode_e9` are functional up to views).
pub proof fn lemma_decodes_vds(dumps: Seq<Seq<u8>>, js1: Seq<Json>, ds1: Seq<Dump9>, js2: Seq<Json>, ds2: Seq<Dump9>)
    requires decodes(dumps, js1, ds1), decodes(dumps, js2, ds2),
    ensures vds(ds1) == vds(ds2),
{
    assert forall|x: int| 0 <= x < ds1.len() implies vds(ds1)[x] == vds(ds2)[x] by {
        assert(print(js1[x]) == dumps[x] && print(js2[x]) == dumps[x]);
        theorem_print_injective(js1[x], js2[x]);
        lemma_crate_func(js1[x], js2[x], ds1[x].m, ds2[x].m);
        lemma_e9_func(js1[x], js2[x], ds1[x].e, ds2[x].e);
    }
    assert(vds(ds1) =~= vds(ds2));
}

/// The report's claims, shown for one decoding, hold for every decoding.
pub proof fn lemma_every_decoding(dumps: Seq<Seq<u8>>, js: Seq<Json>, ds: Seq<Dump9>, man: Seq<u8>, out: Seq<u8>, all: bool)
    requires decodes(dumps, js, ds), e9_holds(ds, man, out, all),
    ensures forall|js2: Seq<Json>, ds2: Seq<Dump9>| #[trigger] decodes(dumps, js2, ds2) ==> e9_holds(ds2, man, out, all),
{
    assert forall|js2: Seq<Json>, ds2: Seq<Dump9>| #[trigger] decodes(dumps, js2, ds2) implies e9_holds(ds2, man, out, all) by {
        lemma_decodes_vds(dumps, js, ds, js2, ds2);
        lemma_e9_congruent(ds, ds2, man, out, all);
    }
}

} // verus!

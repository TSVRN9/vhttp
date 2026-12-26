//! **`rt_start`'s row, checked**: from the parts of the two tables (`ef_turn`), which nothing here trusts, to `whole::main_refines`.
use crate::ef_act::*;
use crate::ef_arrive::{joins_x, plain_x};
#[cfg(verus_keep_ghost)]
use crate::ef_begin::{begin_ok, first, glob_sz, rigid_raw, small, takes_two};
use crate::ef_callee::sizes;
use crate::ef_cut::*;
use crate::ef_dest_x::ids_in_x;
use crate::ef_first::*;
use crate::ef_haul_x::Hc;
use crate::ef_known::*;
use crate::ef_led::*;
use crate::ef_reads::Tables;
use crate::ef_routine_x::Rou;
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::ef_tame::{main_shuns, main_tame};
use crate::ef_table::{entry, table, walk_all};
use crate::ef_turn::*;
use crate::ef_val::*;
use crate::ef_block::Reads;
use crate::ef_walk::Lg;
use crate::ef_warm::*;
use crate::elf::Image;
use crate::rt_boot::Boot;
use crate::rt_re::ReTab;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::whole::main_refines;
#[cfg(verus_keep_ghost)]
use ctcore::syntax::IntTy as CTy;
use ctmir::mir::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem::rigid;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_idem::fit;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::{x_prim, x_rigid, x_szal, Cx as Dump};
#[cfg(verus_keep_ghost)]
use crate::ef_dest_x::ids_in_x;
use vstd::prelude::*;

verus! {

// ---- the body of `rt_start` ----

fn small_x(n: usize, al: u64) -> (r: bool)
    ensures r == small(n as nat, al as nat),
{
    n <= 0x8_0000 && al > 0 && 4096 % al == 0
}

/// The objects of the start fit where `ef_begin::seats` puts them.
fn begin_x(c: &Dump, t: &Boot, i: usize) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> begin_ok(*c.m, *t, i as nat),
{
    if i >= c.m.insts.len() || t.recs == 0 || t.recs >= 0x4000_0000_0000 { return false; }
    let b = match &c.m.insts[i].body { Some(b) => b, None => return false };
    let shape = match c.m.insts[i].kind { InstanceKind::Item | InstanceKind::Shim => true, _ => false };
    if !shape || b.arg_count != 2 || b.locals.len() < 3 || b.spread_arg.is_some() || c.m.allocs.len() > 0x800_0000 || b.locals.len() > 0x1000 { return false; }
    match x_rigid(c, b.locals[1].ty) { Some(RigidTy::RawPtr(_, _)) => {}, _ => return false }
    match x_prim(c, b.locals[2].ty) { Some(ctcore::syntax::IntTy::U64) => {}, _ => return false }
    match (x_szal(c, b.locals[1].ty), x_szal(c, b.locals[2].ty)) { (Some((8, 8)), Some((8, 8))) => {}, _ => return false }
    let mut k: usize = 0;
    while k < c.m.allocs.len()
        invariant k <= c.m.allocs@.len(), forall|q: nat| q < k ==> (#[trigger] glob_sz(*c.m, q) matches Some((n, al)) ==> small(n, al)),
        decreases c.m.allocs@.len() - k,
    {
        if let GlobalAlloc::Memory(a) = &c.m.allocs[k].alloc { if !small_x(a.bytes.len(), a.align as u64) { return false; } }
        k += 1;
    }
    let mut j: usize = 0;
    while j < b.locals.len()
        invariant cx_ok(*c), j <= b.locals@.len(), forall|q: int| 0 <= q < j ==> (szal(*c.m, (#[trigger] b.locals@[q]).ty) matches Some((n, al)) && small(n, al)),
        decreases b.locals@.len() - j,
    {
        match x_szal(c, b.locals[j].ty) { Some((n, al)) => { if !small_x(n, al) { return false; } }, None => return false }
        j += 1;
    }
    true
}

// ---- a state that names no object of the machine ----

fn bare_pl_x(p: &SPl) -> (r: bool)
    ensures r ==> bare_pl(*p),
{
    (match &p.p { PK::Own { .. } => true, _ => false }) && (match &p.meta { Some(PK::Word(_)) => false, _ => true })
}

fn bare_fr_x(f: &SFr) -> (r: bool)
    ensures r ==> bare_fr(*f),
{
    if let Some(p) = &f.dest { if !bare_pl_x(p) { return false; } }
    let mut k: usize = 0;
    while k < f.locs.len()
        invariant k <= f.locs@.len(), forall|i: int| 0 <= i < k ==> (#[trigger] f.locs@[i]) is Priv,
        decreases f.locs@.len() - k,
    {
        match &f.locs[k] { LK::Priv(_) => {}, _ => return false }
        k += 1;
    }
    true
}

fn bare_ob_x(o: &Ob) -> (r: bool)
    ensures r ==> bare_ob(*o),
{
    let mut k: usize = 0;
    while k < o.cs.len()
        invariant k <= o.cs@.len(), forall|i: int| 0 <= i < k ==> !((#[trigger] o.cs@[i]).k is Word),
        decreases o.cs@.len() - k,
    {
        match &o.cs[k].k { CK::Word(..) => return false, _ => {} }
        k += 1;
    }
    true
}

fn bare_st_x(st: &SSt) -> (r: bool)
    ensures r ==> bare_st(*st),
{
    if st.log.len() != 0 { return false; }
    let mut k: usize = 0;
    while k < st.frs.len()
        invariant k <= st.frs@.len(), forall|i: int| 0 <= i < k ==> bare_fr(#[trigger] st.frs@[i]),
        decreases st.frs@.len() - k,
    {
        if !bare_fr_x(&st.frs[k]) { return false; }
        k += 1;
    }
    let mut k: usize = 0;
    while k < st.obs.len()
        invariant k <= st.obs@.len(), forall|i: int| 0 <= i < k ==> bare_ob(#[trigger] st.obs@[i]),
        decreases st.obs@.len() - k,
    {
        if !bare_ob_x(&st.obs[k]) { return false; }
        k += 1;
    }
    true
}

fn bare_site_x(c: &Site) -> (r: bool)
    ensures r ==> bare_site(*c),
{
    bare_st_x(&c.st) && c.cans.len() == 0 && (match &c.dest { Some(p) => bare_pl_x(p), None => true })
}

fn lone_call_x(ss: &Vec<Site>, f: usize, g: usize) -> (r: bool)
    ensures r ==> forall|t: Tab| t.sites == ss@ ==> #[trigger] lone_call(t, f as nat, g as nat),
{
    let mut k: usize = 0;
    while k < ss.len()
        invariant k <= ss@.len(), forall|i: int| 0 <= i < k ==> (#[trigger] ss@[i]).to != g && (ss@[i].to == f ==> ss@[i].f == g && bare_site(ss@[i])),
        decreases ss@.len() - k,
    {
        let c = &ss[k];
        if c.to == g || (c.to == f && !(c.f == g && bare_site_x(c))) { return false; }
        k += 1;
    }
    true
}

// ---- the change over ----

/// What the producer says of the change over: the idle place `k` of the first table is its cut `h` in the second, with the variables `ids` and the private objects `ps`; `g` is `rt_start`.
pub struct Over { pub k: usize, pub h: usize, pub g: usize, pub ids: Vec<usize>, pub ps: Vec<usize> }

pub fn turns_x(funs: &Vec<Fun>, sites: &Vec<Site>, c0: &Stop, c1: &Stop, g: usize, ids: &Vec<usize>, ps: &Vec<usize>) -> (r: bool)
    requires forall|z: Tb| #[trigger] z.funs@ == funs@ ==> stop_ok(z, *c0), c0.f < funs@.len(),
    ensures r ==> turns(Tab { funs: funs@, sites: sites@ }, *c0, *c1, g as nat),
{
    let ghost t = Tab { funs: funs@, sites: sites@ };
    if c0.f != c1.f || c1.f == g || c1.cans.len() != 0 || c1.m.log.len() != 0 || c1.m.x.len() != 0 { return false; }
    if !plain_x(&c1.a) || !bare_st_x(&c1.st) || !lone_call_x(sites, c1.f, g) { return false; }
    proof {
        let z = Tb { funs, sites, cuts: arbitrary(), rets: arbitrary(), leafs: arbitrary(), hauls: arbitrary(), dies: arbitrary() };
        assert(z.funs@ == funs@);
        assert(stop_ok(z, *c0));
        assert(lone_call(t, c1.f as nat, g as nat));
    }
    let u = &funs[c0.f];
    let mut a = crate::tv_seg::arena_clone(&c0.a);
    let ghost a0 = a;
    let bs = entry(&mut a);
    let ghost a1 = a;
    proof {
        crate::tv_cut::lemma_ms_ext(a0, a1, u.g.stk, c0.m);
        crate::tv_cut::lemma_facts_ext(a0, a1, c0.facts@);
        crate::ef_block::lemma_st_in(a0, a1, c0.st);
        assert(ext(c0.a, a1)) by { assert(a0.ns@ == c0.a.ns@); }
    }
    if !ids_in_x(&a, ids) { return false; }
    joins_x(Ghost(t), u, c1, &bs, &mut a, &c0.facts, Ghost(u.g.stk), &c0.m, &c0.st, ids, ps)
}

fn placed_x(c: &Stop) -> (r: Option<(usize, usize)>)
    ensures r matches Some((i, k)) ==> placed(*c, i as nat, k as nat),
{
    if c.st.frs.len() == 0 { None } else { let f = &c.st.frs[c.st.frs.len() - 1]; Some((f.inst, f.bb)) }
}

// ---- the whole ----

/// The parts of a table that are its own.
pub struct Part { pub cuts: Vec<Stop>, pub leafs: Vec<crate::ef_led::Lc>, pub hauls: Vec<Hc>, pub rts: Vec<(Rou, u64)> }

/// Where the runs begin: `insts[r]` is `rt_start`, and its entry the first table's cut `e`, whose private objects are the locals `os`, at the places `ps`.
pub struct Origin { pub r: usize, pub e: usize, pub ps: Vec<u64>, pub os: Vec<usize> }

/// **The row of `rt_start`**: if it answers with the block `(i, k)`, where the allocator has been set up, the machine makes the exchanges of MIR, provided that MIR's runs are tame and have a heap there.
#[verifier::spinoff_prover]
pub fn check_rows<'a>(c: Dump<'a>, rd: &Tables, img: &Image, funs: &Vec<Fun>, sites: &Vec<Site>, bt: &Boot, re: ReTab, dies0: Vec<u64>, dies1: Vec<u64>, skip: &Vec<usize>, cold: Part, hot: Part, o: &Origin, v: &Over, stk: u64, fuel: u64, each: u64,
    lg: &mut Lg) -> (r: Option<(usize, usize)>)
    requires cx_ok(c), fit(*c.m), rd.ok(c),
    ensures r matches Some((i, k)) ==> (main_tame(*c.m, o.r as nat) && main_shuns(*c.m, o.r as nat, raw(*c.m, i as nat, k as nat)) ==> main_refines(*img, *c.m, *bt, o.r as nat, stk as nat)),
{
    if stk < 8 || stk > 0x800_0000 || c.m.allocs.len() > 0x800_0000 || re.recs != bt.recs || o.e == v.k || !img.fixed { return None; }
    if !crate::rt_boot_x::check_boot(img, bt) || !begin_x(&c, bt, o.r) || !check_known(img, &c, bt, &rd.k) { return None; }
    if o.e >= cold.cuts.len() || v.h >= hot.cuts.len() { return None; }
    let f = cold.cuts[o.e].f;
    if !root_x(img, funs, Ghost(sites@), bt, f, o.r, stk - 8) || !first_x(&c, Ghost(Tab { funs: funs@, sites: sites@ }), &funs[f], &cold.cuts[o.e], o.r, &o.ps, &Vec::new(), &o.os) { return None; }
    let z0 = match table(c, rd, img, funs, sites, cold.cuts, cold.leafs, cold.hauls, re, cold.rts, dies0, false, Some(v.k), skip, fuel) { Ok(z) => z, Err(_) => return None };
    if !walk_all(&z0, fuel, each, lg) { return None; }
    let n = z0.t.cuts.len();
    let c0 = if v.k < n { &z0.t.cuts[v.k] } else if v.k - n < z0.t.rets.len() { match &z0.t.rets[v.k - n] { Some(y) => &y.r, None => return None } } else { return None };
    if !crate::ef_table::stop_x(funs, c0) || !turns_x(funs, sites, c0, &hot.cuts[v.h], v.g, &v.ids, &v.ps) { return None; }
    let (i, k) = match placed_x(c0) { Some(x) => x, None => return None };
    let ghost g0 = z0;
    let ghost c1 = hot.cuts@[v.h as int];
    let none: Vec<usize> = Vec::new();
    let z1 = match table(z0.c, rd, img, funs, sites, hot.cuts, hot.leafs, hot.hauls, re, hot.rts, dies1, true, None, &none, fuel) { Ok(z) => z, Err(_) => return None };
    if !walk_all(&z1, fuel, each, lg) { return None; }
    proof {
        assert(tab(g0.t) == tab(z1.t));
        assert(rows_ok(g0, z1, *bt, o.r as nat, stk as nat, o.ps@, o.e as int, v.k, v.h as int, v.g as nat, i as nat, k as nat)) by { reveal(ready); reveal(crate::ef_walk::z_ok); }
        if main_tame(*c.m, o.r as nat) && main_shuns(*c.m, o.r as nat, raw(*c.m, i as nat, k as nat)) {
            thm_rows(g0, z1, *bt, o.r as nat, stk as nat, o.ps@, o.e as int, v.k, v.h as int, v.g as nat, i as nat, k as nat);
        }
    }
    Some((i, k))
}

} // verus!

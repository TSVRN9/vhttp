//! **The walk over the MIR and the machine together** (docs/x86/calls.md §2.4a): from a cut, along every way, to the next cuts, the calls, the return, or an end.
//!
//! The machine goes first. MIR takes a block when the machine has come to a place where the walk stops (a cut, the entry of a callee or of the panic code, RET), and the pair is
//! not yet one that a check accepts; and when the machine cannot go on, for what it lacks may be a fact of the next block: that a word may be read, or that the way is not one.
//! What the walk accepts is `ef_led::led`. It may refuse anything; `Lg` says where it did.
use crate::ef_act::*;
#[cfg(verus_keep_ghost)]
use crate::ef_arrive::entry_ids;
use crate::ef_arrive::joins_x;
use crate::ef_block::{ret_block_x, Reads};
use crate::ef_led_short::*;
use crate::ef_cut::*;
use crate::ef_end::st_copy;
#[cfg(verus_keep_ghost)]
use crate::ef_end::{fr_like, mws_in, ob_like, st_like};
use crate::ef_enter::calls_x;
use crate::ef_exit::gives_x;
use crate::ef_go::Went;
use crate::ef_led::*;
use crate::ef_leafs::leaf_block_x;
#[cfg(verus_keep_ghost)]
use crate::ef_leafs::{leaf_block, lemma_leaf_ext};
use crate::ef_match::{at_call, at_cut, called_from};
use crate::ef_routine_x::{one_leaf, Rou};
#[cfg(verus_keep_ghost)]
use crate::ef_routine_x::leaf_is;
use crate::ef_seg_leaf::{exits_x, leaf_x, silent_x};
use crate::ef_toleaf::LCall;
use ctmir::sem_eff_leaf::Leaf;
use crate::ef_seg::{Mw, OUT};
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::Side;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::ef_val::cks_in;
use crate::tv_case::decide;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::{ids_in, lemma_facts_ext};
#[cfg(verus_keep_ghost)]
use crate::tv_glue::{lemma_view, ms_view};
use crate::tv_glue::one;
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use crate::tv_mx::{add_fact, ms_clone};
use crate::tv_seg::{arena_clone, facts_clone};
use crate::tv_ret::x_off;
use crate::tv_step::Go;
use crate::tv_mem::Wr;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_idem::fit;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use crate::ef_bare::argc_x;
#[cfg(verus_keep_ghost)]
use crate::ef_bare::all_fixed;
#[cfg(verus_keep_ghost)]
use crate::tv_case::left;
#[cfg(verus_keep_ghost)]
use crate::tv_glue::Gl;
#[cfg(verus_keep_ghost)]
use crate::mem_run::Fix;
#[cfg(verus_keep_ghost)]
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::mem_run::goes;
use vstd::prelude::*;

verus! {

/// Why the walk stopped, for whoever writes the table: the machine's place, MIR's, and which rule refused.
#[derive(Clone, Copy)]
pub enum Sort { Fuel, Block, Panic, Lost, Back, End, Gives, Call }

/// More frames of MIR than LLVM inlines into one function.
pub const DEEP: usize = 48;

/// How often a function is among them: from there on MIR goes round where the machine calls. What is refused here is only not looked at.
pub const AGAIN: usize = 3;

/// How many writes of MIR's may wait for the machine's: more are those of a loop that MIR goes round alone.
pub const LONG: usize = 1024;

/// How many private objects, the dead ones with them, since a cut: as `LONG`.
pub const MANY: usize = 4000;

/// How many nodes at stops wait: those after them are of the same loop.
pub const PINS: usize = 400;

fn deep(st: &SSt) -> bool {
    let n = st.frs.len();
    if n > DEEP || st.log.len() > LONG || st.obs.len() > MANY { return true; }
    if n < AGAIN { return false; }
    let i = st.frs[n - 1].inst;
    let (mut k, mut c): (usize, usize) = (0, 0);
    while k < n
        invariant n == st.frs@.len(), k <= n, c <= k,
        decreases n - k,
    {
        if st.frs[k].inst == i { c += 1; }
        k += 1;
    }
    c >= AGAIN
}

#[derive(Clone, Copy)]
pub struct Why { pub pc: u64, pub inst: usize, pub bb: usize, pub sort: Sort }

/// How many nodes may still be looked at, and where the walk refused. `at`, if `keep`: what was known at the last refused block.
/// `ask`: keep the nodes at calls that no site takes in `hits`, for the producer of sites, and look at the other ways too before the walk is refused; `soft`: it was last refused for
/// such a call only.
/// `gave`, if `keep`: between which bounds the parts of the result were at each return.
/// `pins`: the nodes with the machine at a stop in the function's own code at which no cut took them, on the way to where the walk refused.
pub struct Lg { pub left: u64, pub why: Vec<Why>, pub keep: bool, pub at: Option<(Arena, Vec<Fact>, SSt, MS)>, pub ask: bool, pub soft: bool, pub hits: Vec<Hit>, pub pins: Vec<Hit>, pub gave: Vec<Vec<(u64, u64)>> }

/// A node at the entry of a function: the function whose code runs, the one called, and what is known. `leaf`: it is a routine of the runtime (`to` says nothing), and MIR is at the
/// call. `haul`: it is `memcpy`, with a length that nothing decides, and MIR is before its copy.
pub struct Hit { pub f: usize, pub to: usize, pub leaf: Option<(Leaf, LCall)>, pub haul: bool, pub a: Arena, pub facts: Vec<Fact>, pub m: MS, pub st: SSt }

/// The function whose entry is a cut at which the machine is and whose first block MIR is to run, just called.
fn called(z: &Wk, m: &MS, st: &SSt) -> (r: Option<usize>) {
    let n = st.frs.len();
    if n < 2 || st.mark.0 != n - 1 || st.frs[n - 1].bb != 0 { return None; }
    let mut i: usize = 0;
    while i < z.t.cuts.len()
        invariant n == st.frs@.len(), n >= 2,
        decreases z.t.cuts.len() - i,
    {
        let c = &z.t.cuts[i];
        if c.m.pc == m.pc && c.st.frs.len() == 1 && c.st.frs[0].inst == st.frs[n - 1].inst && c.st.frs[0].bb == 0 { return Some(c.f); }
        i += 1;
    }
    None
}

/// Where the walk is, for the one who looks at a refusal.
fn keep_node(lg: &mut Lg, a: &Arena, facts: &Vec<Fact>, m: &MS, st: &SSt) {
    if lg.keep { lg.at = Some((Arena { ns: a.ns.clone() }, facts.clone(), st_copy(st), ms_clone(m, m.pc))); }
}

pub fn say(lg: &mut Lg, m: &MS, st: &SSt, sort: Sort) {
    let n = st.frs.len();
    let (inst, bb) = if n > 0 { (st.frs[n - 1].inst, st.frs[n - 1].bb) } else { (0, 0) };
    // the first ones, and the last
    if lg.why.len() >= 64 { lg.why.pop(); }
    lg.why.push(Why { pc: m.pc, inst, bb, sort });
    lg.soft = false;
}

/// What the checks of the table and the dump give once.
#[verifier::opaque]
pub open spec fn z_ok(z: Wk) -> bool {
    &&& tb_ok(z) && cx_ok(z.c) && fit(*z.c.m) && z.rd.ok(z.c) && z.t.rets@.len() == z.t.sites@.len()
    &&& crate::tv_rom::segs_apart(*z.img)
    &&& forall|i: int| 0 <= i < z.t.cuts@.len() ==> stop_ok(z.t, #[trigger] z.t.cuts@[i])
    &&& forall|k: int| 0 <= k < z.t.sites@.len() ==> site_in(z.t, #[trigger] z.t.sites@[k])
    &&& forall|k: int| 0 <= k < z.t.leafs@.len() ==> lc_ok(z, #[trigger] z.t.leafs@[k])
    &&& forall|k: int| 0 <= k < z.t.hauls@.len() ==> crate::ef_led_haul::hc_ok(z, #[trigger] z.t.hauls@[k])
    &&& forall|k: int| 0 <= k < z.t.funs@.len() ==> fun_ok(#[trigger] z.t.funs@[k])
    &&& forall|k: int| 0 <= k < z.t.funs@.len() ==> all_fixed(*z.img, (#[trigger] z.t.funs@[k]).g.gs@)
}

pub open spec fn site_in(t: Tb, s: Site) -> bool { s.f < t.funs@.len() && s.to < t.funs@.len() && plain(s.a.ns@) }

/// A node of the walk in the code of `funs[f]`; `bs`: the entry's variables.
pub open spec fn node(z: Wk, f: usize, bs: Seq<usize>, a: Arena, facts: Seq<Fact>, m: MS, st: SSt) -> bool {
    &&& f < z.t.funs@.len() && a.wf() && entry_ids(a.ns@, bs)
    &&& facts_in(a.ns@, facts) && ms_in(a.ns@, z.t.funs@[f as int].g.stk, m) && st_in(a.ns@, st)
}

pub open spec fn grown(a0: Arena, a1: Arena) -> bool { a1.wf() && ext(a0, a1) }

/// The rest of the node in a larger arena.
pub proof fn lemma_node_ext(z: Wk, f: usize, bs: Seq<usize>, a0: Arena, a1: Arena, facts: Seq<Fact>, m: MS, st: SSt)
    requires node(z, f, bs, a0, facts, m, st), grown(a0, a1),
    ensures node(z, f, bs, a1, facts, m, st),
{
    lemma_facts_ext(a0, a1, facts);
    crate::tv_cut::lemma_ms_ext(a0, a1, z.t.funs@[f as int].g.stk, m);
    lemma_st_ext(a0, a1, arbitrary(), arbitrary(), st, arbitrary());
}

pub proof fn lemma_like_in(ns: Seq<Node>, st: SSt, st2: SSt)
    requires st_like(st, st2), st_in(ns, st),
    ensures st_in(ns, st2),
{
    assert forall|i: int| 0 <= i < st2.frs@.len() implies fr_in(ns, #[trigger] st2.frs@[i]) by { assert(fr_like(st.frs@[i], st2.frs@[i])); assert(fr_in(ns, st.frs@[i])); }
    assert forall|i: int| 0 <= i < st2.obs@.len() implies cks_in(ns, (#[trigger] st2.obs@[i]).cs@) by { assert(ob_like(st.obs@[i], st2.obs@[i])); assert(cks_in(ns, st.obs@[i].cs@)); }
}

/// The node is at one of the function's cuts.
fn arrive_x(z: &Wk, f: usize, bs: &Vec<usize>, a: &mut Arena, facts: &Vec<Fact>, m: &MS, st: &SSt) -> (r: bool)
    requires m.pc != OUT, z_ok(*z), node(*z, f, bs@, *old(a), facts@, *m, *st),
    ensures grown(*old(a), *final(a)), r ==> led(*z, f as nat, old(a).ns@, facts@, *m, *st, Went { mir: true, mach: true }),
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(*a); }
    let mut i: usize = 0;
    while i < z.t.cuts.len()
        invariant a0 == *old(a), m.pc != OUT, z_ok(*z), node(*z, f, bs@, a0, facts@, *m, *st), grown(a0, *a),
        decreases z.t.cuts.len() - i,
    {
        let c = &z.t.cuts[i];
        if c.f == f && c.m.pc == m.pc {
            let ghost a1 = *a;
            let (ids, ps) = at_cut(c, a, facts, m, st);
            let ghost a2 = *a;
            proof {
                lemma_ext_trans(a0, a1, a2);
                lemma_node_ext(*z, f, bs@, a0, a2, facts@, *m, *st);
                assert(stop_ok(z.t, z.t.cuts@[i as int])) by { reveal(z_ok); }
            }
            let ok = joins_x(Ghost(tab(z.t)), &z.t.funs[f], c, bs, a, facts, Ghost(z.t.funs@[f as int].g.stk), m, st, &ids, &ps);
            proof { lemma_ext_trans(a0, a2, *a); }
            if ok {
                proof {
                    thm_led_arrive(*z, i as int, a2.ns@, facts@, *m, *st, ids@, ps@);
                    lemma_led_back(*z, f as nat, a0, a2, facts@, *m, *st, Went { mir: true, mach: true });
                }
                return true;
            }
        }
        i += 1;
    }
    false
}

/// The node is one of the calls, at the entry of its callee, with the file at 0.
fn enter_x(z: &Wk, f: usize, bs: &Vec<usize>, a: &mut Arena, facts: &Vec<Fact>, m: &MS, st: &SSt) -> (r: bool)
    requires m.pc != OUT, z_ok(*z), node(*z, f, bs@, *old(a), facts@, *m, *st),
    ensures grown(*old(a), *final(a)), r ==> led(*z, f as nat, old(a).ns@, facts@, *m, *st, Went { mir: true, mach: true }),
{
    let fs = based_x(a, bs, facts);
    let r = enter_known(z, f, bs, a, &fs, m, st);
    proof { if r { lemma_led_based(*z, f as nat, bs@, old(a).ns@, facts@, *m, *st, Went { mir: true, mach: true }); } }
    r
}

/// The node is one of the calls, at the entry of its callee.
fn enter_known(z: &Wk, f: usize, bs: &Vec<usize>, a: &mut Arena, facts: &Vec<Fact>, m: &MS, st: &SSt) -> (r: bool)
    requires m.pc != OUT, z_ok(*z), node(*z, f, bs@, *old(a), facts@, *m, *st),
    ensures grown(*old(a), *final(a)), r ==> led(*z, f as nat, old(a).ns@, facts@, *m, *st, Went { mir: true, mach: true }),
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(*a); }
    let (d, pc) = match called_from(a, m) { Some(x) => x, None => return false };
    let mut k: usize = 0;
    while k < z.t.sites.len()
        invariant a0 == *old(a), m.pc != OUT, z_ok(*z), node(*z, f, bs@, a0, facts@, *m, *st), grown(a0, *a),
        decreases z.t.sites.len() - k,
    {
        if z.t.sites[k].f == f && z.t.sites[k].m.pc == pc {
            proof { assert(site_in(z.t, z.t.sites@[k as int])) by { reveal(z_ok); } }
            if call_x(z, f, bs, a, facts, m, st, k, d, Ghost(a0)) { return true; }
        }
        k += 1;
    }
    false
}

/// It is the call at site `k`.
fn call_x(z: &Wk, f: usize, bs: &Vec<usize>, a: &mut Arena, facts: &Vec<Fact>, m: &MS, st: &SSt, k: usize, d: u64, Ghost(a0): Ghost<Arena>) -> (r: bool)
    requires m.pc != OUT, z_ok(*z), node(*z, f, bs@, a0, facts@, *m, *st), grown(a0, *old(a)), k < z.t.sites@.len(), z.t.sites@[k as int].f == f,
    ensures grown(a0, *final(a)), r ==> led(*z, f as nat, a0.ns@, facts@, *m, *st, Went { mir: true, mach: true }),
{
    let s = &z.t.sites[k];
    proof { reveal(z_ok); assert(site_in(z.t, z.t.sites@[k as int])); }
    let (u, u2) = (&z.t.funs[f], &z.t.funs[s.to]);
    let lent = u2.area.is_some();
    let mut i: usize = 0;
    while i < z.t.cuts.len()
        invariant
            m.pc != OUT, z_ok(*z), node(*z, f, bs@, a0, facts@, *m, *st), grown(a0, *a), k < z.t.sites@.len(), *s == z.t.sites@[k as int], s.f == f, s.to < z.t.funs@.len(), plain(s.a.ns@),
            *u == z.t.funs@[f as int], *u2 == z.t.funs@[s.to as int], fun_ok(*u), fun_ok(*u2),
        decreases z.t.cuts.len() - i,
    {
        let c = &z.t.cuts[i];
        if c.f == s.to && c.m.pc == m.pc {
            let ghost a1 = *a;
            let more = crate::ef_beneath::beneath_x(Ghost(tab(z.t)), Ghost(f as nat), u, a, facts, m, st, c, d, u2.g.stk);
            let ghost a3 = *a;
            proof {
                lemma_ext_trans(a0, a1, a3);
                lemma_node_ext(*z, f, bs@, a0, a3, facts@, *m, *st);
            }
            let e = at_call(s, k, c, d, lent, argc_x(&u2.g.gs), a, &more, m, st);
            let ghost a2 = *a;
            proof {
                lemma_ext_trans(a0, a3, a2);
                lemma_node_ext(*z, f, bs@, a3, a2, more@, *m, *st);
                assert(stop_ok(z.t, z.t.cuts@[i as int])) by { reveal(z_ok); }
            }
            if let Some(x) = e {
                let ok = calls_x(Ghost(tab(z.t)), u, u2, s, c, &x, bs, a, &more, Ghost(u.g.stk), m, st);
                proof { lemma_ext_trans(a0, a2, *a); }
                if ok {
                    proof {
                        thm_led_enter(*z, i as int, x, a2.ns@, more@, *m, *st);
                        lemma_led_back(*z, f as nat, a3, a2, more@, *m, *st, Went { mir: true, mach: true });
                        crate::ef_led::lemma_led_deep(*z, f as nat, a3.ns@, facts@, more@, *m, *st);
                        lemma_led_back(*z, f as nat, a0, a3, facts@, *m, *st, Went { mir: true, mach: true });
                    }
                    return true;
                }
            }
        }
        i += 1;
    }
    false
}

/// `leaf_known` with what the area lent tells (`ef_lent`): what the cut says is in memory may lie past a write to it.
fn leaf_off(z: &Wk, f: usize, bs: &Vec<usize>, a: &mut Arena, facts: &Vec<Fact>, m: &MS, st: &SSt, h: Went, lg: &mut Lg) -> (r: bool)
    requires m.pc != OUT, z_ok(*z), node(*z, f, bs@, *old(a), facts@, *m, *st),
    ensures grown(*old(a), *final(a)), r ==> led(*z, f as nat, old(a).ns@, facts@, *m, *st, h),
{
    let ghost a0 = *a;
    let f3 = crate::ef_lent::off_lent(Ghost(crate::ef_led::tab(z.t)), Ghost(f as nat), &z.t.funs[f], a, crate::ef_path::facts_copy(facts), &m.log);
    if f3.len() == facts.len() { return false; }
    let ghost a3 = *a;
    proof { lemma_node_ext(*z, f, bs@, a0, a3, facts@, *m, *st); }
    let ok = leaf_known(z, f, bs, a, &f3, m, st, h, lg);
    proof {
        lemma_ext_trans(a0, a3, *a);
        if ok {
            assert(led(*z, f as nat, a3.ns@, facts@, *m, *st, h)) by { reveal(crate::ef_wide::wider); crate::ef_led::lemma_led_begun(*z, f as nat, a3.ns@, facts@, f3@, *m, *st, h); }
            lemma_led_back(*z, f as nat, a0, a3, facts@, *m, *st, h);
        }
    }
    ok
}

/// `leaf_known`; if not so, with the file at 0, and `leaf_off`.
fn leaf_on(z: &Wk, f: usize, bs: &Vec<usize>, a: &mut Arena, facts: &Vec<Fact>, m: &MS, st: &SSt, h: Went, lg: &mut Lg) -> (r: bool)
    requires m.pc != OUT, z_ok(*z), node(*z, f, bs@, *old(a), facts@, *m, *st),
    ensures grown(*old(a), *final(a)), r ==> led(*z, f as nat, old(a).ns@, facts@, *m, *st, h),
{
    let ghost a0 = *a;
    let n = a.ns.len();
    if leaf_known(z, f, bs, a, facts, m, st, h, lg) { return true; }
    crate::tv_case::back_to(a, n, Ghost(a0));
    let fs = based_x(a, bs, facts);
    let ask = lg.ask;
    lg.ask = false;
    proof { lemma_ext_refl(a0); lemma_node_ext(*z, f, bs@, a0, *a, facts@, *m, *st); }
    let ghost a1 = *a;
    let n1 = a.ns.len();
    let mut r = leaf_known(z, f, bs, a, &fs, m, st, h, lg);
    if !r {
        crate::tv_case::back_to(a, n1, Ghost(a1));
        r = leaf_off(z, f, bs, a, &fs, m, st, h, lg);
    }
    lg.ask = ask;
    proof { if r { lemma_led_based(*z, f as nat, bs@, a0.ns@, facts@, *m, *st, h); } }
    // what the first of the two asked for
    if r && ask { let _ = lg.hits.pop(); }
    r
}

/// The machine is at a routine of the runtime, and MIR's block calls it.
fn leaf_known(z: &Wk, f: usize, bs: &Vec<usize>, a: &mut Arena, facts: &Vec<Fact>, m: &MS, st: &SSt, h: Went, lg: &mut Lg) -> (r: bool)
    requires m.pc != OUT, z_ok(*z), node(*z, f, bs@, *old(a), facts@, *m, *st),
    ensures grown(*old(a), *final(a)), r ==> led(*z, f as nat, old(a).ns@, facts@, *m, *st, h),
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(*a); }
    let st1 = st_copy(st);
    let ghost gs = st1;
    proof { reveal(z_ok); lemma_like_in(a0.ns@, *st, st1); }
    let (l, c, f2, s2) = match leaf_block_x(z.rd, a, &z.c, facts, st1) { Some(x) => x, None => return false };
    let ghost a1 = *a;
    proof { lemma_node_ext(*z, f, bs@, a0, a1, facts@, *m, *st); }
    let (_, pc) = match called_from(a, m) { Some(x) => x, None => return false };
    proof { reveal(z_ok); }
    let mut i: usize = 0;
    while i < z.t.leafs.len()
        invariant
            a0 == *old(a), m.pc != OUT, z_ok(*z), a1.wf(), ext(a0, a1), a1.ns@ == a.ns@, grown(a0, *a), node(*z, f, bs@, a1, facts@, *m, *st), node(*z, f, bs@, a0, facts@, *m, *st), st_like(*st, gs), st_in(a0.ns@, gs),
            facts_in(a1.ns@, f2@), st_in(a1.ns@, s2), crate::ef_callee::svs_in(a1.ns@, c.args@), pl_in(a1.ns@, c.d),
            forall|w: Side| w.m == *z.c.m && z.rd.sees(z.c, w) ==> #[trigger] leaf_block(w, a0.ns@, facts@, gs, l, c, a1.ns@, f2@, s2),
        decreases z.t.leafs.len() - i,
    {
        let y = &z.t.leafs[i];
        if y.c0.f == f && y.y.c1.m.pc == pc && one_leaf(&l, &y.r) {
            let mut b = arena_clone(a);
            let (ids, ps) = at_cut(&y.c0, &mut b, facts, m, &s2);
            proof {
                lemma_ext_trans(a0, a1, b);
                lemma_node_ext(*z, f, bs@, a1, b, facts@, *m, *st);
                lemma_facts_ext(a1, b, f2@);
                lemma_st_ext(a1, b, arbitrary(), arbitrary(), s2, arbitrary());
                crate::ef_callee::lemma_svs_ext(a1, b, c.args@);
                crate::ef_proj::lemma_pl_in(a1, b, c.d);
                reveal(z_ok);
                assert(lc_ok(*z, z.t.leafs@[i as int]));
                assert(stop_ok(z.t, y.c0) && stop_ok(z.t, y.y.c1));
            }
            let x = leaf_x(Ghost(tab(z.t)), &z.t.funs[f], &z.c, &b, &f2, m, &s2, bs, &c, y.r, y.k, &y.c0, &ids, &ps, &y.y, &z.t.cuts[y.to]);
            if let Some(x) = x {
                let ghost x = x@;
                if (h.mir && h.mach || silent_x(y.r)) && match y.r { Rou::Exit => exits_x(z.c.m), _ => true } {
                    proof {
                        assert forall|w: Side| w.m == *z.c.m && z.rd.sees(z.c, w) implies #[trigger] leaf_block(w, a0.ns@, facts@, gs, l, c, b.ns@, f2@, s2) by {
                            lemma_leaf_ext(w, a0.ns@, facts@, gs, l, c, a1, b, f2@, s2);
                        }
                        thm_led_leaf(*z, i as int, a0, b, facts@, *m, gs, c, f2@, s2, x, h);
                        lemma_led_like(*z, f as nat, a0.ns@, facts@, *m, *st, *m, gs, h);
                    }
                    return true;
                }
            }
        }
        i += 1;
    }
    // of another leaf (`ef_prim`), MIR has steps to go before it is at the call
    let known = matches!(l, Leaf::Alloc | Leaf::AllocZ | Leaf::Realloc | Leaf::Dealloc | Leaf::Exit | Leaf::Syscall);
    if lg.ask && known { lg.hits.push(Hit { f, to: 0, leaf: Some((l, c)), haul: false, a: Arena { ns: a.ns.clone() }, facts: f2, m: ms_clone(m, m.pc), st: s2 }); }
    false
}

/// Every call of `funs[f]` has a state after the return.
fn all_back_x(t: &Tb, f: usize) -> (r: bool)
    requires t.rets@.len() == t.sites@.len(),
    ensures r ==> all_back(*t, f as nat),
{
    let mut k: usize = 0;
    while k < t.sites.len()
        invariant t.rets@.len() == t.sites@.len(), forall|j: int| 0 <= j < k ==> ((#[trigger] t.sites@[j]).to == f ==> t.rets@[j] is Some),
        decreases t.sites.len() - k,
    {
        if t.sites[k].to == f && t.rets[k].is_none() { return false; }
        k += 1;
    }
    true
}

/// The facts, with what a static file gives: it is loaded at 0. MIR has the address of a constant as a number, the machine from the file's own address. Only a result is compared so: the walk
/// knows the places it calls by their distance from that address.
fn based_x(a: &Arena, bs: &Vec<usize>, facts: &Vec<Fact>) -> (r: Vec<Fact>)
    requires entry_ids(a.ns@, bs@), facts_in(a.ns@, facts@),
    ensures r@ == facts@.push(Fact { t: bs@[V_BASE as int], v: 0 }), facts_in(a.ns@, r@),
{
    let mut r = crate::tv_seg::facts_clone(facts);
    r.push(Fact { t: bs[V_BASE], v: 0 });
    proof { assert forall|j: int| 0 <= j < r@.len() implies (#[trigger] r@[j]).t < a.ns@.len() by { if j < facts@.len() { assert(r@[j] == facts@[j]); } } }
    r
}

proof fn lemma_less(ns: Seq<Node>, q: Rho, fs: Seq<Fact>, x: Fact)
    requires facts_ok(ns, q, fs.push(x)),
    ensures facts_ok(ns, q, fs),
{
    assert forall|j: int| 0 <= j < fs.len() implies val(ns, q, (#[trigger] fs[j]).t) == fs[j].v by { assert(fs.push(x)[j] == fs[j]); }
}

proof fn lemma_led_based(z: Wk, f: nat, bs: Seq<usize>, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, h: Went)
    requires entry_ids(ns, bs), led(z, f, ns, fs.push(Fact { t: bs[V_BASE as int], v: 0 }), m, st, h),
    ensures led(z, f, ns, fs, m, st, h),
{
    let x = Fact { t: bs[V_BASE as int], v: 0 };
    assert forall|we: We, b: Bk| #[trigger] begun(tab(z.t), we, f, b) && we.base == 0 && b.lay.rsp % 16 == 8 && crate::ef_seg::pinned(b) && b.q.vars.len() >= V_CUT && facts_ok(ns, b.q, fs) implies facts_ok(ns, b.q, fs.push(x)) by {
        assert(b.lay.base == 0) by { reveal(begun); }
        assert(ns[bs[V_BASE as int] as int] == Node::Var(V_BASE));
        assert(b.q.vars[V_BASE as int] == 0) by { reveal(crate::ef_seg::pinned); }
        assert(val(ns, b.q, x.t) == 0);
        assert forall|j: int| 0 <= j < fs.len() + 1 implies val(ns, b.q, (#[trigger] fs.push(x)[j]).t) == fs.push(x)[j].v by { if j < fs.len() { assert(fs.push(x)[j] == fs[j]); } }
    }
    crate::ef_led::lemma_led_begun(z, f, ns, fs, fs.push(x), m, st, h);
}

/// `ret_known`; if not so, with the file at 0. Not at once: the bytes of the image are told by their distance from its base.
fn ret_x(z: &Wk, f: usize, bs: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, facts: &Vec<Fact>, Ghost(m0): Ghost<MS>, st: &SSt, m1: &MS, Ghost(ls): Ghost<Seq<SL>>, h: Went, lg: &mut Lg) -> (r: bool)
    requires
        m0.pc != OUT, z_ok(*z), node(*z, f, bs@, a0, facts@, m0, *st), node(*z, f, bs@, *old(a), facts@, *m1, *st), ext(a0, *old(a)),
        crate::tv_glue::steps(z.t.funs@[f as int].g, facts@, a0.ns@, m0, old(a).ns@, *m1, Go::Ret, ls),
    ensures grown(*old(a), *final(a)), r ==> led(*z, f as nat, a0.ns@, facts@, m0, *st, h),
{
    let ghost a1 = *a;
    let n = a.ns.len();
    let said = lg.why.len();
    if ret_known(z, f, bs, Ghost(a0), a, facts, Ghost(m0), st, m1, Ghost(ls), h, lg) { return true; }
    lg.why.truncate(said);
    crate::tv_case::back_to(a, n, Ghost(a1));
    proof { lemma_ext_refl(a1); lemma_node_ext(*z, f, bs@, a1, *a, facts@, *m1, *st); lemma_ext_trans(a0, a1, *a); }
    let fs = based_x(a, bs, facts);
    proof {
        let x = Fact { t: bs@[V_BASE as int], v: 0 };
        crate::tv_glue::lemma_steps_more(z.t.funs@[f as int].g, facts@, x, a0.ns@, m0, a.ns@, *m1, Go::Ret, ls);
        assert forall|j: int| 0 <= j < fs@.len() implies (#[trigger] fs@[j]).t < a0.ns@.len() by { if j < facts@.len() { assert(fs@[j] == facts@[j]); } }
    }
    let r = ret_known(z, f, bs, Ghost(a0), a, &fs, Ghost(m0), st, m1, Ghost(ls), h, lg);
    proof { if r { lemma_led_based(*z, f as nat, bs@, a0.ns@, facts@, m0, *st, h); } }
    r
}

/// `out_known`; if not so, with the file at 0.
fn out_x(z: &Wk, f: usize, bs: &Vec<usize>, a: &mut Arena, facts: &Vec<Fact>, m: &MS, st: &SSt, h: Went, lg: &mut Lg) -> (r: bool)
    requires m.pc == OUT, h.mach, z_ok(*z), node(*z, f, bs@, *old(a), facts@, *m, *st),
    ensures grown(*old(a), *final(a)), r ==> led(*z, f as nat, old(a).ns@, facts@, *m, *st, h),
{
    let ghost a0 = *a;
    let n = a.ns.len();
    let said = lg.why.len();
    if out_known(z, f, bs, a, facts, m, st, h, lg) { return true; }
    lg.why.truncate(said);
    crate::tv_case::back_to(a, n, Ghost(a0));
    proof { lemma_ext_refl(a0); lemma_node_ext(*z, f, bs@, a0, *a, facts@, *m, *st); }
    let fs = based_x(a, bs, facts);
    let r = out_known(z, f, bs, a, &fs, m, st, h, lg);
    proof { if r { lemma_led_based(*z, f as nat, bs@, a0.ns@, facts@, *m, *st, h); } }
    r
}

/// The machine is at RET, which leads from `m0` in `a0` to `m1`; MIR returns with this block.
fn ret_known(z: &Wk, f: usize, bs: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, facts: &Vec<Fact>, Ghost(m0): Ghost<MS>, st: &SSt, m1: &MS, Ghost(ls): Ghost<Seq<SL>>, h: Went, lg: &mut Lg) -> (r: bool)
    requires
        m0.pc != OUT, z_ok(*z), node(*z, f, bs@, a0, facts@, m0, *st), node(*z, f, bs@, *old(a), facts@, *m1, *st), ext(a0, *old(a)),
        crate::tv_glue::steps(z.t.funs@[f as int].g, facts@, a0.ns@, m0, old(a).ns@, *m1, Go::Ret, ls),
    ensures grown(*old(a), *final(a)), r ==> led(*z, f as nat, a0.ns@, facts@, m0, *st, h),
{
    let ghost a1 = *a;
    proof { lemma_ext_refl(a1); }
    let st2 = st_copy(st);
    proof { reveal(z_ok); lemma_like_in(a1.ns@, *st, st2); lemma_like_in(a0.ns@, *st, st2); }
    if !all_back_x(&z.t, f) { say(lg, m1, st, Sort::Back); return false; }
    let ghost gs = st2;
    let (y, cs, ty) = match ret_block_x(z.rd, a, &z.c, facts, st2, &z.t.funs[f].res) { Some(x) => x, None => { say(lg, m1, st, Sort::End); keep_node(lg, a, facts, m1, st); return false; } };
    let ghost (ac, gc) = (*a, cs@);
    let cs = match crate::ef_recut::recut(a, &cs, &z.t.funs[f].res) { Some(x) => x, None => { say(lg, m1, st, Sort::Gives); keep_node(lg, a, facts, m1, st); proof { lemma_ext_trans(a1, ac, *a); } return false; } };
    let ghost a2 = *a;
    proof {
        lemma_ext_trans(a1, ac, a2);
        crate::ef_seg::lemma_st_ext(ac, a2, arbitrary(), arbitrary(), y.st, arbitrary());
        crate::tv_cut::lemma_facts_ext(ac, a2, y.facts@);
        assert forall|w: Side| w.m == *z.c.m && z.rd.sees(z.c, w) implies #[trigger] crate::ef_back::mir_rets(w, a1.ns@, facts@, gs, a2.ns@, y, cs@, ty) by { crate::ef_recut::lemma_rets_cut(w, a1.ns@, facts@, gs, ac, a2, y, gc, cs@, ty); }
    }
    proof { lemma_node_ext(*z, f, bs@, a1, a2, facts@, *m1, *st); }
    let ok = gives_x(Ghost(tab(z.t)), Ghost(f as nat), &z.t.funs[f], bs, a, &y.facts, Ghost(z.t.funs@[f as int].g.stk), m1, &y.st, &cs);
    proof { lemma_ext_trans(a1, a2, *a); }
    if ok {
        if lg.keep { lg.gave.push(crate::ef_exit::between(a, bs, &z.t.funs[f].res, &y.facts, m1)); }
        proof {
            thm_led_ret(*z, f as nat, a0, a1, a2, facts@, m0, gs, *m1, ls, y, cs@, ty, h);
            lemma_led_like(*z, f as nat, a0.ns@, facts@, m0, *st, m0, gs, h);
        }
    } else { say(lg, m1, st, Sort::Gives); keep_node(lg, a, facts, m1, st); }
    ok
}

/// The machine has returned already, and MIR returns with this block.
fn out_known(z: &Wk, f: usize, bs: &Vec<usize>, a: &mut Arena, facts: &Vec<Fact>, m: &MS, st: &SSt, h: Went, lg: &mut Lg) -> (r: bool)
    requires m.pc == OUT, h.mach, z_ok(*z), node(*z, f, bs@, *old(a), facts@, *m, *st),
    ensures grown(*old(a), *final(a)), r ==> led(*z, f as nat, old(a).ns@, facts@, *m, *st, h),
{
    let ghost a1 = *a;
    proof { lemma_ext_refl(a1); }
    match x_off(a, m.g[4], bs[V_RSP]) { Some(c) => if c != 8 { return false; }, None => return false }
    proof {
        assert(sp_up(a1.ns@, *m)) by {
            assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(a1.ns@, q, m.g@[4]) == wrap(q.vars[V_RSP as int] + 8) by { assert(a1.ns@[bs@[V_RSP as int] as int] == Node::Var(V_RSP)); }
        }
    }
    let st2 = st_copy(st);
    proof { reveal(z_ok); lemma_like_in(a1.ns@, *st, st2); }
    if !all_back_x(&z.t, f) { say(lg, m, st, Sort::Back); return false; }
    let ghost gs = st2;
    let (y, cs, ty) = match ret_block_x(z.rd, a, &z.c, facts, st2, &z.t.funs[f].res) { Some(x) => x, None => return false };
    let ghost (ac, gc) = (*a, cs@);
    let cs = match crate::ef_recut::recut(a, &cs, &z.t.funs[f].res) { Some(x) => x, None => { say(lg, m, st, Sort::Gives); keep_node(lg, a, facts, m, st); proof { lemma_ext_trans(a1, ac, *a); } return false; } };
    let ghost a2 = *a;
    proof {
        lemma_ext_trans(a1, ac, a2);
        crate::ef_seg::lemma_st_ext(ac, a2, arbitrary(), arbitrary(), y.st, arbitrary());
        crate::tv_cut::lemma_facts_ext(ac, a2, y.facts@);
        assert forall|w: Side| w.m == *z.c.m && z.rd.sees(z.c, w) implies #[trigger] crate::ef_back::mir_rets(w, a1.ns@, facts@, gs, a2.ns@, y, cs@, ty) by { crate::ef_recut::lemma_rets_cut(w, a1.ns@, facts@, gs, ac, a2, y, gc, cs@, ty); }
    }
    proof { lemma_node_ext(*z, f, bs@, a1, a2, facts@, *m, *st); }
    let ok = gives_x(Ghost(tab(z.t)), Ghost(f as nat), &z.t.funs[f], bs, a, &y.facts, Ghost(z.t.funs@[f as int].g.stk), m, &y.st, &cs);
    proof { lemma_ext_trans(a1, a2, *a); }
    if ok {
        if lg.keep { lg.gave.push(crate::ef_exit::between(a, bs, &z.t.funs[f].res, &y.facts, m)); }
        proof {
            thm_led_out(*z, f as nat, a1, a2, facts@, *m, gs, y, cs@, ty, h);
            lemma_led_like(*z, f as nat, a1.ns@, facts@, *m, *st, *m, gs, h);
        }
    } else { say(lg, m, st, Sort::Gives); keep_node(lg, a, facts, m, st); }
    ok
}

/// No valuation satisfies the facts: one of them, from the `k`th on, is not what those before it decide, or their intervals leave nothing.
fn none_x(a: &mut Arena, facts: &Vec<Fact>, k: usize) -> (r: bool)
    requires old(a).wf(), facts_in(old(a).ns@, facts@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> forall|q: Rho| !#[trigger] facts_ok(old(a).ns@, q, facts@),
{
    let mut pre: Vec<Fact> = Vec::new();
    let mut i: usize = 0;
    while i < facts.len()
        invariant a.wf(), a.ns@ == old(a).ns@, i <= facts@.len(), pre@ =~= facts@.take(i as int), facts_in(old(a).ns@, facts@),
        decreases facts.len() - i,
    {
        let x = facts[i];
        if i >= k {
            proof { assert(facts_in(a.ns@, pre@)); assert(a.has(x.t)); }
            if let Some(v) = decide(a, &pre, x.t) {
                if v != x.v {
                    proof {
                        assert forall|q: Rho| !#[trigger] facts_ok(old(a).ns@, q, facts@) by {
                            if facts_ok(old(a).ns@, q, facts@) {
                                assert(facts_ok(a.ns@, q, pre@)) by { assert forall|j: int| 0 <= j < pre@.len() implies val(a.ns@, q, (#[trigger] pre@[j]).t) == pre@[j].v by { assert(pre@[j] == facts@[j]); } }
                                assert(val(a.ns@, q, facts@[i as int].t) == facts@[i as int].v);
                            }
                        }
                    }
                    return true;
                }
            }
            // or the new fact decides an older one
            if crate::tv_case::never(a, &pre, x.t, x.v) {
                proof {
                    assert forall|q: Rho| !#[trigger] facts_ok(old(a).ns@, q, facts@) by {
                        if facts_ok(old(a).ns@, q, facts@) {
                            assert(facts_ok(a.ns@, q, pre@)) by { assert forall|j: int| 0 <= j < pre@.len() implies val(a.ns@, q, (#[trigger] pre@[j]).t) == pre@[j].v by { assert(pre@[j] == facts@[j]); } }
                            assert(val(a.ns@, q, facts@[i as int].t) == facts@[i as int].v);
                        }
                    }
                }
                return true;
            }
        }
        pre.push(x);
        i += 1;
    }
    k < facts.len() && crate::ef_iv::refute(a, facts, 40)
}

fn at_stop(ps: &Vec<u64>, p: u64) -> (r: bool)
    ensures r ==> ps@.contains(p),
{
    let mut k: usize = 0;
    while k < ps.len()
        decreases ps@.len() - k,
    {
        if ps[k] == p { proof { assert(ps@[k as int] == p); } return true; }
        k += 1;
    }
    false
}

fn at_routine(z: &Wk, p: u64) -> (r: bool) {
    let mut k: usize = 0;
    while k < z.rts.len()
        decreases z.rts.len() - k,
    {
        if z.rts[k].1 == p { return true; }
        k += 1;
    }
    false
}

/// `facts` without those that are there twice or speak of a constant: every search goes through them all.
fn slim(a: &Arena, facts: Vec<Fact>) -> (r: Vec<Fact>)
    requires a.wf(), facts_in(a.ns@, facts@),
    ensures facts_in(a.ns@, r@), forall|q: Rho| #[trigger] facts_ok(a.ns@, q, facts@) ==> facts_ok(a.ns@, q, r@),
{
    let mut r: Vec<Fact> = Vec::new();
    let mut i: usize = 0;
    while i < facts.len()
        invariant a.wf(), i <= facts@.len(), facts_in(a.ns@, facts@), facts_in(a.ns@, r@), forall|j: int| 0 <= j < r@.len() ==> facts@.contains(#[trigger] r@[j]),
        decreases facts.len() - i,
    {
        let x = facts[i];
        proof { assert(facts_in(a.ns@, facts@)); assert(a.has(facts@[i as int].t)); }
        // a constant that is not what the fact says shows that no run is here
        let mut dup = match a.ns[x.t] { Node::Const(c) => c == x.v, _ => false };
        let mut k: usize = 0;
        while !dup && k < r.len()
            invariant k <= r@.len(),
            decreases r.len() - k + if dup { 0int } else { 1int },
        {
            dup = r[k].t == x.t && r[k].v == x.v;
            k += 1;
        }
        if !dup { r.push(x); proof { assert(facts@.contains(x)); } }
        i += 1;
    }
    proof {
        assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, facts@) implies facts_ok(a.ns@, q, r@) by {
            assert forall|j: int| 0 <= j < r@.len() implies val(a.ns@, q, (#[trigger] r@[j]).t) == r@[j].v by {
                let n = choose|n: int| 0 <= n < facts@.len() && facts@[n] == r@[j];
                assert(val(a.ns@, q, facts@[n].t) == facts@[n].v);
            }
        }
    }
    r
}

/// What a fact about a comparison with a constant says of the term compared: its value, or of a comparison that is not 0 that it is 1.
fn within_x(a: &Arena, x: &Fact) -> (r: Option<Fact>)
    requires a.wf(), a.has(x.t),
    ensures r matches Some(y) ==> a.has(y.t) && forall|q: Rho| #[trigger] val(a.ns@, q, x.t) == x.v ==> val(a.ns@, q, y.t) == y.v,
{
    let (y, k) = match a.ns[x.t] { Node::Bin(Op::Eq, y, k) => (y, k), _ => return None };
    proof { crate::tv_term::lemma_node_bin(*a, x.t, Op::Eq, y, k); assert(node_ok(a.ns@[x.t as int], x.t as int)); }
    let c = match crate::tv_simp::cst(a, k) { Some(c) => c, None => return None };
    if crate::tv_simp::cst(a, y).is_some() { return None; }
    if x.v == 1 { return Some(Fact { t: y, v: c }); }
    if x.v == 0 && c == 0 && cmp_node(a, y) { return Some(Fact { t: y, v: 1 }); }
    None
}

/// `facts` with what they say of the terms within them.
fn deeper(a: &Arena, facts: Vec<Fact>) -> (r: Vec<Fact>)
    requires a.wf(), facts_in(a.ns@, facts@),
    ensures facts_in(a.ns@, r@), forall|q: Rho| #[trigger] facts_ok(a.ns@, q, facts@) ==> facts_ok(a.ns@, q, r@),
{
    let ghost f0 = facts@;
    let mut r = facts;
    let mut i: usize = 0;
    let mut room: usize = 256;
    while i < r.len() && room > 0
        invariant a.wf(), facts_in(a.ns@, r@), forall|q: Rho| #[trigger] facts_ok(a.ns@, q, f0) ==> facts_ok(a.ns@, q, r@),
        decreases room, r@.len() - i,
    {
        let x = r[i];
        proof { assert(a.has(r@[i as int].t)); }
        i += 1;
        if let Some(y) = match within_x(a, &x) { Some(y) => Some(y), None => crate::tv_stride::factor_x(a, &r, &x) } {
            let mut dup = false;
            let mut k: usize = 0;
            while !dup && k < r.len()
                invariant k <= r@.len(),
                decreases r.len() - k + if dup { 0int } else { 1int },
            {
                dup = r[k].t == y.t && r[k].v == y.v;
                k += 1;
            }
            if !dup {
                let ghost r0 = r@;
                r.push(y);
                room -= 1;
                proof {
                    assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, f0) implies facts_ok(a.ns@, q, r@) by {
                        assert(facts_ok(a.ns@, q, r0));
                        assert(val(a.ns@, q, r0[i - 1].t) == r0[i - 1].v);
                        assert forall|j: int| 0 <= j < r@.len() implies val(a.ns@, q, (#[trigger] r@[j]).t) == r@[j].v by { if j < r0.len() { assert(r@[j] == r0[j]); } }
                    }
                }
            }
        }
    }
    r
}

/// `lent_x`, or no bytes at all: an object of which nothing is known is not to be seen without need (`ef_see::blank`).
fn lent_or(z: &Wk, f: usize, a: &Arena, m: &MS) -> (r: Option<(u64, u64)>) { match lent_x(z, f, a, m) { Some(x) => Some(x), None => Some((0, 0)) } }

/// What the function that is about to run gets for its result, if that is in the frame: how far below the return address, and how many bytes.
fn lent_x(z: &Wk, f: usize, a: &Arena, m: &MS) -> (r: Option<(u64, u64)>) {
    if m.pc == OUT || m.g.len() != 16 { return None; }
    let p = crate::ef_see::down_x(a, m.g[7])?;
    let mut i: usize = 0;
    while i < z.t.cuts.len()
        decreases z.t.cuts.len() - i,
    {
        let c = &z.t.cuts[i];
        if c.m.pc == m.pc && c.f != f && c.f < z.t.funs.len() { return match z.t.funs[c.f].area { Some(n) => Some((p, n)), None => None }; }
        i += 1;
    }
    None
}

/// Both sides may be compared here, so what others may reach has to be in its place. Before that an object stays MIR's own, so that no pointer from elsewhere can be one to it, until a block
/// cannot go on without its address (`seen_x`).
fn meets(z: &Wk, f: usize, m: &MS, h: Went) -> (r: bool)
    requires f < z.t.funs@.len(),
{
    m.pc == OUT || h.mach && at_stop(&z.t.funs[f].g.stops, m.pc) && (h.mir || at_routine(z, m.pc)) && !at_stop(&z.t.dies, m.pc)
}

/// The machine is about to return.
fn at_ret(u: &Fun, pc: u64) -> (r: bool) { pc >= u.g.sym && pc - u.g.sym < u.g.code.len() as u64 && u.g.code[(pc - u.g.sym) as usize] == 0xc3 }

/// The walk with one more object of MIR's in its place, if there is one.
fn seen_x(z: &Wk, f: usize, bs: &Vec<usize>, a: &mut Arena, facts: &Vec<Fact>, m: &MS, st: &SSt, h: Went, fuel: u64, lg: &mut Lg, hint: &Vec<Wr>) -> (r: Option<bool>)
    requires z_ok(*z), node(*z, f, bs@, *old(a), facts@, *m, *st), fuel > 0,
    ensures grown(*old(a), *final(a)), r is None ==> *final(a) == *old(a), r == Some(true) ==> led(*z, f as nat, old(a).ns@, facts@, *m, *st, h),
    decreases fuel, 0nat, 0nat,
{
    let ghost (a0, s0) = (*a, *st);
    // what is about to be lent comes last: nothing may be seen in it
    let but = lent_or(z, f, a, m);
    let st0 = if but.is_some() { crate::ef_see::see_any(Ghost(crate::ef_led::tab(z.t)), Ghost(f as nat), &z.t.funs[f], a, facts, st, but, hint) } else { None };
    let st1 = match st0 {
        Some(x) => x,
        None => crate::ef_see::see_any(Ghost(crate::ef_led::tab(z.t)), Ghost(f as nat), &z.t.funs[f], a, facts, st, None, hint)?,
    };
    let ghost (a1, gs) = (*a, st1);
    let m2 = ms_clone(m, m.pc);
    let ghost gm = m2;
    proof { lemma_node_ext(*z, f, bs@, a0, a1, facts@, *m, s0); lemma_view(a1.ns@, z.t.funs@[f as int].g.stk, *m, m2); }
    let ok = walk(z, f, bs, a, crate::ef_path::facts_copy(facts), m2, st1, h, fuel - 1, lg);
    proof {
        lemma_ext_trans(a0, a1, *a);
        if ok {
            lemma_led_like(*z, f as nat, a1.ns@, facts@, *m, gs, gm, gs, h);
            crate::ef_led::lemma_led_see(*z, f as nat, a0, a1, facts@, *m, s0, gs, h);
        }
    }
    Some(ok)
}

/// **The walk** from a node.
pub fn walk(z: &Wk, f: usize, bs: &Vec<usize>, a: &mut Arena, facts: Vec<Fact>, m: MS, st: SSt, h: Went, fuel: u64, lg: &mut Lg) -> (r: bool)
    requires z_ok(*z), node(*z, f, bs@, *old(a), facts@, m, st),
    ensures grown(*old(a), *final(a)), r ==> led(*z, f as nat, old(a).ns@, facts@, m, st, h),
    decreases fuel, 3nat, st.obs@.len(),
{
    let ghost (a0, f0) = (*a, facts@);
    // (what is `blank` waits, whether something is lent or not)
    let met = if meets(z, f, &m, h) { crate::ef_see::see_any(Ghost(crate::ef_led::tab(z.t)), Ghost(f as nat), &z.t.funs[f], a, &facts, &st, match lent_x(z, f, a, &m) { Some(l) => Some(l), None => Some((0, 0)) }, &m.log) } else { proof { lemma_ext_refl(a0); } None };
    if let Some(st1) = met {
        let ghost (a1, gs) = (*a, st1);
        proof { lemma_node_ext(*z, f, bs@, a0, a1, f0, m, st); }
        let ok = walk(z, f, bs, a, facts, m, st1, h, fuel, lg);
        proof { lemma_ext_trans(a0, a1, *a); if ok { crate::ef_led::lemma_led_see(*z, f as nat, a0, a1, f0, m, st, gs, h); } }
        return ok;
    }
    if fuel > 0 && meets(z, f, &m, h) {
        // what the machine wrote where a local is yet to lie
        if let Some(st1) = crate::ef_early::early_x(Ghost(crate::ef_led::tab(z.t)), Ghost(f as nat), &z.t.funs[f], a, &facts, &m.log, &st) {
            let ghost gs = st1;
            let ok = walk(z, f, bs, a, facts, m, st1, h, fuel - 1, lg);
            proof { if ok { lemma_ext_refl(a0); crate::ef_led::lemma_led_see(*z, f as nat, a0, a0, f0, m, st, gs, h); } }
            return ok;
        }
    }
    let f1 = slim(a, facts);
    let f1 = deeper(a, f1);
    let ghost g1 = f1@;
    let near = meets(z, f, &m, h);
    let f2 = crate::ef_outright::frame_x(Ghost(crate::ef_led::tab(z.t)), Ghost(f as nat), &z.t.funs[f], a, f1, if near { Some(&m.log) } else { None });
    let ghost (a1, g2) = (*a, f2@);
    proof { lemma_node_ext(*z, f, bs@, a0, a1, g1, m, st); reveal(z_ok); }
    let f3 = crate::ef_told_rom::rom_told(z.img, a, f2, &st.log);
    let ghost g0 = f3@;
    // what the function returns may come out of a table
    let f3 = if at_ret(&z.t.funs[f], m.pc) { crate::ef_told_row::row_told(z.img, a, f3, m.g[0]) } else { proof { crate::ef_told_rom::lemma_rom_refl(*z.img, a.ns@, f3@); } f3 };
    proof { crate::ef_told_rom::lemma_rom_trans(*z.img, a.ns@, g2, g0, f3@); }
    let ghost gt = f3@;
    let f3 = match crate::ef_tabled::index_of(&z.c, &st, Ghost(a.ns@)) { Some(t) => crate::ef_told_rom::at_index(z.img, a, f3, t), None => { proof { crate::ef_told_rom::lemma_rom_refl(*z.img, a.ns@, gt); } f3 } };
    proof { crate::ef_told_rom::lemma_rom_trans(*z.img, a.ns@, g2, gt, f3@); }
    let ghost a1 = *a;
    proof { lemma_node_ext(*z, f, bs@, a0, a1, g1, m, st); }
    let ghost (g3, s1) = (f3@, st);
    let st = crate::ef_tabled::tabled(z.img, &z.t.funs[f].g.gs, a, &z.c, &f3, st);
    let ghost (a2, s2) = (*a, st);
    proof { lemma_node_ext(*z, f, bs@, a1, a2, g3, m, s1); }
    let ok = walk_at(z, f, bs, a, f3, m, st, h, fuel, lg);
    let ghost st = s1;
    proof {
        lemma_ext_trans(a1, a2, *a);
        lemma_ext_trans(a0, a1, *a);
        if ok {
            crate::ef_tabled::thm_led_tabled(*z, f as nat, a2, g3, m, s1, s2, h);
            lemma_led_back(*z, f as nat, a1, a2, g3, m, s1, h);
            crate::ef_told_rom::lemma_led_rom(*z, f as nat, a1.ns@, g2, g3, m, st, h);
            assert(led(*z, f as nat, a1.ns@, g1, m, st, h)) by { reveal(crate::ef_wide::wider); crate::ef_led::lemma_led_begun(*z, f as nat, a1.ns@, g1, g2, m, st, h); }
            lemma_led_back(*z, f as nat, a0, a1, g1, m, st, h);
            crate::ef_led::lemma_led_weaker(*z, f as nat, a0.ns@, f0, g1, m, st, h);
        }
    }
    ok
}

/// From a node whose facts are in order.
fn walk_at(z: &Wk, f: usize, bs: &Vec<usize>, a: &mut Arena, f1: Vec<Fact>, m: MS, st: SSt, h: Went, fuel: u64, lg: &mut Lg) -> (r: bool)
    requires z_ok(*z), node(*z, f, bs@, *old(a), f1@, m, st),
    ensures grown(*old(a), *final(a)), r ==> led(*z, f as nat, old(a).ns@, f1@, m, st, h),
    decreases fuel, 2nat, 0nat,
{
    let ghost (a0, g1) = (*a, f1@);
    if m.pc != OUT && fuel > 0 && lg.left > 0 && (m.pc < z.t.funs[f].g.sym || m.pc - z.t.funs[f].g.sym >= z.t.funs[f].g.code.len() as u64) {
        let n0 = a.ns.len();
        if let Some((m1, j)) = crate::ef_noop::noop(z.img, &z.t.funs[f].g, a, &m) {
            let ghost (a1, gm) = (*a, m1);
            if m1.pc == OUT { return false; }
            proof { lemma_node_ext(*z, f, bs@, a0, a1, g1, m, st); reveal(z_ok); assert(fun_ok(z.t.funs@[f as int])); }
            let ok = walk(z, f, bs, a, f1, m1, st, Went { mir: h.mir, mach: true }, fuel - 1, lg);
            proof {
                lemma_ext_trans(a0, a1, *a);
                if ok {
                    crate::ef_noop::thm_led_noop(*z, f as nat, a0, a1, g1, m, gm, j@, st, h);
                }
            }
            return ok;
        }
        crate::tv_case::back_to(a, n0, Ghost(a0));
        if let Some((m1, c)) = crate::ef_copy::copy(z.img, &z.t.funs[f].g, a, &f1, &m) {
            // MIR may tell first what the bytes are, or that they are not those just written
            if vague(a, &m, &m1) {
                crate::tv_case::back_to(a, n0, Ghost(a0));
                let more = goes_x(z, a, &f1, &m, &st);
                let ghost a2 = *a;
                proof { lemma_node_ext(*z, f, bs@, a0, a2, g1, m, st); }
                if more {
                    let ok = mir_on(z, f, bs, a, &f1, &m, st, h, fuel, lg, &m.log);
                    proof { lemma_ext_trans(a0, a2, *a); if ok { lemma_led_back(*z, f as nat, a0, a2, g1, m, st, h); } }
                    return ok;
                }
                return copy_on(z, f, bs, Ghost(a0), a, f1, m, st, h, fuel, lg);
            }
            let ghost (a1, gm) = (*a, m1);
            if m1.pc == OUT { return false; }
            proof { lemma_node_ext(*z, f, bs@, a0, a1, g1, m, st); reveal(z_ok); assert(fun_ok(z.t.funs@[f as int])); }
            let ok = walk(z, f, bs, a, f1, m1, st, Went { mir: h.mir, mach: true }, fuel - 1, lg);
            proof {
                lemma_ext_trans(a0, a1, *a);
                if ok {
                    crate::ef_copy::thm_led_copy(*z, f as nat, g1, m, c@, st, h);
                }
            }
            return ok;
        }
        crate::tv_case::back_to(a, n0, Ghost(a0));
    }
    walk_on(z, f, bs, a, f1, m, st, h, fuel, lg)
}

/// Among what the routine has written are bytes that nothing is known of (a variable each), and they are not from the frame. It decides on an order only.
fn vague(a: &Arena, m: &MS, m1: &MS) -> bool {
    if m.g.len() != 16 || crate::ef_see::down_x(a, m.g[6]).is_some() { return false; }
    let mut i: usize = m.log.len();
    while i < m1.log.len()
        decreases m1.log.len() - i,
    {
        let t = m1.log[i].t;
        if m1.log[i].n == 1 && t < a.ns.len() && matches!(a.ns[t], Node::Var(_)) { return true; }
        i += 1;
    }
    false
}

/// MIR can take the block that it is at.
fn goes_x(z: &Wk, a: &mut Arena, facts: &Vec<Fact>, m: &MS, st: &SSt) -> (r: bool)
    requires old(a).wf(), z_ok(*z), facts_in(old(a).ns@, facts@), st_in(old(a).ns@, *st), log_in(old(a).ns@, m.log@),
    ensures grown(*old(a), *final(a)),
{
    let mut st2 = st_copy(st);
    st2.hint = m.log.clone();
    proof { reveal(z_ok); lemma_like_in(old(a).ns@, *st, st2); }
    match way_x(z, a, facts, st2, m.pc == OUT) { Some(_) => true, None => false }
}

/// The machine behind the call of a routine that copies, whatever is known of the bytes.
fn copy_on(z: &Wk, f: usize, bs: &Vec<usize>, Ghost(a00): Ghost<Arena>, a: &mut Arena, f1: Vec<Fact>, m: MS, st: SSt, h: Went, fuel: u64, lg: &mut Lg) -> (r: bool)
    requires z_ok(*z), node(*z, f, bs@, a00, f1@, m, st), grown(a00, *old(a)), fuel > 0, m.pc != OUT,
    ensures grown(a00, *final(a)), r ==> led(*z, f as nat, a00.ns@, f1@, m, st, h),
    decreases fuel, 0nat, 0nat,
{
    let ghost (a0, g1) = (*a, f1@);
    proof { lemma_node_ext(*z, f, bs@, a00, a0, g1, m, st); reveal(z_ok); assert(fun_ok(z.t.funs@[f as int])); }
    if let Some((m1, c)) = crate::ef_copy::copy(z.img, &z.t.funs[f].g, a, &f1, &m) {
        let ghost (a1, gm) = (*a, m1);
        if m1.pc == OUT { proof { lemma_ext_trans(a00, a0, a1); } return false; }
        proof { lemma_node_ext(*z, f, bs@, a0, a1, g1, m, st); }
        let ok = walk(z, f, bs, a, f1, m1, st, Went { mir: h.mir, mach: true }, fuel - 1, lg);
        proof {
            lemma_ext_trans(a0, a1, *a);
            lemma_ext_trans(a00, a0, *a);
            if ok { crate::ef_copy::thm_led_copy(*z, f as nat, g1, m, c@, st, h); lemma_led_back(*z, f as nat, a00, a0, g1, m, st, h); }
        }
        return ok;
    }
    proof { lemma_ext_trans(a00, a0, *a); }
    false
}

fn walk_on(z: &Wk, f: usize, bs: &Vec<usize>, a: &mut Arena, facts: Vec<Fact>, m: MS, st: SSt, h: Went, fuel: u64, lg: &mut Lg) -> (r: bool)
    requires z_ok(*z), node(*z, f, bs@, *old(a), facts@, m, st),
    ensures grown(*old(a), *final(a)), r ==> led(*z, f as nat, old(a).ns@, facts@, m, st, h),
    decreases fuel, 1nat, 0nat,
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(*a); }
    if fuel == 0 || lg.left == 0 || deep(&st) { keep_node(lg, a, &facts, &m, &st); say(lg, &m, &st, Sort::Fuel); return false; }
    lg.left = lg.left - 1;
    if m.pc == OUT {
        let r = if h.mach { out_x(z, f, bs, a, &facts, &m, &st, h, lg) } else { false };
        if r { return true; }
        let ghost a1 = *a;
        proof { lemma_node_ext(*z, f, bs@, a0, a1, facts@, m, st); }
        let ok = mir_on(z, f, bs, a, &facts, &m, st, h, fuel, lg, &m.log);
        proof { lemma_ext_trans(a0, a1, *a); if ok { lemma_led_back(*z, f as nat, a0, a1, facts@, m, st, h); } }
        return ok;
    }
    let g = &z.t.funs[f].g;
    if h.mach && at_stop(&g.stops, m.pc) {
        if h.mir {
            if arrive_x(z, f, bs, a, &facts, &m, &st) { return true; }
            let ghost b1 = *a;
            proof { lemma_node_ext(*z, f, bs@, a0, b1, facts@, m, st); }
            if off_x(z, f, bs, a, &facts, &m, &st) { proof { lemma_ext_trans(a0, b1, *a); lemma_led_back(*z, f as nat, a0, b1, facts@, m, st, h); } return true; }
            proof { lemma_ext_trans(a0, b1, *a); }
            let ghost a1 = *a;
            proof { lemma_node_ext(*z, f, bs@, a0, a1, facts@, m, st); }
            let ok = enter_x(z, f, bs, a, &facts, &m, &st);
            proof { lemma_ext_trans(a0, a1, *a); lemma_node_ext(*z, f, bs@, a0, *a, facts@, m, st); }
            if ok { proof { lemma_led_back(*z, f as nat, a0, a1, facts@, m, st, h); } return true; }
            if lg.ask {
                if let Some(to) = called(z, &m, &st) {
                    say(lg, &m, &st, Sort::Call);
                    lg.soft = true;
                    lg.hits.push(Hit { f, to, leaf: None, haul: false, a: Arena { ns: a.ns.clone() }, facts, m, st });
                    return false;
                }
            }
        }
        if at_routine(z, m.pc) {
            let ghost a1 = *a;
            let hits = lg.hits.len();
            let ok = leaf_on(z, f, bs, a, &facts, &m, &st, h, lg);
            proof { lemma_ext_trans(a0, a1, *a); lemma_node_ext(*z, f, bs@, a0, *a, facts@, m, st); }
            if ok { proof { lemma_led_back(*z, f as nat, a0, a1, facts@, m, st, h); } return true; }
            if lg.hits.len() > hits { say(lg, &m, &st, Sort::Call); lg.soft = true; return false; }
        }
        let ghost a1 = *a;
        let pins = lg.pins.len();
        if lg.ask && h.mir && pins < PINS { lg.pins.push(Hit { f, to: 0, leaf: None, haul: false, a: Arena { ns: a.ns.clone() }, facts: facts.clone(), m: ms_clone(&m, m.pc), st: st_copy(&st) }); }
        let ok = mir_on(z, f, bs, a, &facts, &m, st, h, fuel, lg, &m.log);
        if ok || lg.soft { lg.pins.truncate(pins); }
        proof { lemma_ext_trans(a0, a1, *a); if ok { lemma_led_back(*z, f as nat, a0, a1, facts@, m, st, h); } }
        return ok;
    }
    if !crate::ef_tabled::has_rows(&z.c, &st) {
        if let Some((t, ks)) = crate::tv_case::cases_of(&g.code, g.sym, Ghost(g.stk), a, &facts, &m) {
            let ghost g1 = *a;
            proof { lemma_node_ext(*z, f, bs@, a0, g1, facts@, m, st); }
            let ok = split_x(z, f, bs, a, &facts, &m, &st, t, &ks, h, fuel, lg);
            proof { lemma_ext_trans(a0, g1, *a); if ok { lemma_led_back(*z, f as nat, a0, g1, facts@, m, st, h); } }
            return ok;
        }
    }
    let mut a1 = arena_clone(a);
    let mut m1 = ms_clone(&m, m.pc);
    proof { lemma_view(a0.ns@, g.stk, m, m1); assert(a1.ns@ == a0.ns@); }
    let ghost mc = m1;
    match one(g, &mut a1, &facts, &mut m1) {
        None => {
            // the walk goes on without the copy
            a1 = Arena { ns: Vec::new() };
            if h.mir && h.mach {
                let hits = lg.hits.len();
                let ok = crate::ef_led_haul::haul_on(z, f, bs, a, &facts, &m, &st, lg);
                if ok { return true; }
                if lg.hits.len() > hits { say(lg, &m, &st, Sort::Call); lg.soft = true; return false; }
            }
            let ghost b0 = *a;
            proof { lemma_node_ext(*z, f, bs@, a0, b0, facts@, m, st); }
            let c = crate::tv_case::cases_of(&g.code, g.sym, Ghost(g.stk), a, &facts, &m);
            let ghost g1 = *a;
            proof { lemma_node_ext(*z, f, bs@, a0, g1, facts@, m, st); }
            let ok = match c {
                Some((t, ks)) => split_x(z, f, bs, a, &facts, &m, &st, t, &ks, h, fuel, lg),
                None => anew_x(z, f, bs, a, &facts, &m, st, h, fuel, lg),
            };
            proof { lemma_ext_trans(a0, g1, *a); if ok { lemma_led_back(*z, f as nat, a0, g1, facts@, m, st, h); } }
            ok
        },
        Some((go, ls)) => {
            *a = a1;
            let ghost g1 = *a;
            proof { lemma_node_ext(*z, f, bs@, a0, g1, facts@, m, st); }
            if let Go::Ret = go {
                if let Some(ok) = seen_x(z, f, bs, a, &facts, &m, &st, h, fuel, lg, &m1.log) {
                    proof { lemma_ext_trans(a0, g1, *a); if ok { lemma_led_back(*z, f as nat, a0, g1, facts@, m, st, h); } }
                    return ok;
                }
                // the logs are compared here, and the machine may have used a place of MIR's dead locals for its own
                if let Some(st1) = crate::ef_early::early_x(Ghost(crate::ef_led::tab(z.t)), Ghost(f as nat), &z.t.funs[f], a, &facts, &m.log, &st) {
                    let ghost gs = st1;
                    let ok = walk(z, f, bs, a, facts, m, st1, h, fuel - 1, lg);
                    proof { lemma_ext_trans(a0, g1, *a); if ok { lemma_ext_refl(g1); crate::ef_led::lemma_led_see(*z, f as nat, g1, g1, facts@, m, st, gs, h); lemma_led_back(*z, f as nat, a0, g1, facts@, m, st, h); } }
                    return ok;
                }
                // MIR may have blocks to go before the one that returns
                let r = ret_x(z, f, bs, Ghost(a0), a, &facts, Ghost(mc), &st, &m1, Ghost(ls@), h, lg);
                let ghost g2 = *a;
                proof { lemma_ext_trans(a0, g1, g2); lemma_node_ext(*z, f, bs@, a0, g2, facts@, m, st); }
                if r { proof { lemma_led_like(*z, f as nat, a0.ns@, facts@, m, st, mc, st, h); } return true; }
                // the result may be read past what was written elsewhere since
                if st.frs.len() == 1 {
                    let f3 = crate::ef_lent::off_lent(Ghost(crate::ef_led::tab(z.t)), Ghost(f as nat), &z.t.funs[f], a, crate::ef_path::facts_copy(&facts), &m.log);
                    if f3.len() > facts.len() {
                        proof { lemma_ext_trans(a0, g2, *a); }
                        return told_x(z, f, bs, Ghost(a0), a, Ghost(facts@), f3, m, st, h, fuel, lg);
                    }
                }
                let ghost g3 = *a;
                proof { lemma_ext_trans(a0, g2, g3); lemma_node_ext(*z, f, bs@, a0, g3, facts@, m, st); }
                let ok = mir_on(z, f, bs, a, &facts, &m, st, h, fuel, lg, &m1.log);
                proof { lemma_ext_trans(a0, g3, *a); if ok { lemma_led_back(*z, f as nat, a0, g3, facts@, m, st, h); } }
                return ok;
            }
            let ok = went_x(z, f, bs, Ghost(a0), a, facts, Ghost(mc), st, m1, go, Ghost(ls@), h, fuel, lg);
            proof { lemma_ext_trans(a0, g1, *a); if ok { lemma_led_like(*z, f as nat, a0.ns@, facts@, m, st, mc, st, h); } }
            ok
        },
    }
}

/// `arrive_x` with what the area lent tells (`ef_lent`): what the cut says is in memory may lie past a write to it.
fn off_x(z: &Wk, f: usize, bs: &Vec<usize>, a: &mut Arena, facts: &Vec<Fact>, m: &MS, st: &SSt) -> (r: bool)
    requires z_ok(*z), node(*z, f, bs@, *old(a), facts@, *m, *st), m.pc != OUT,
    ensures grown(*old(a), *final(a)), r ==> led(*z, f as nat, old(a).ns@, facts@, *m, *st, Went { mir: true, mach: true }),
{
    let ghost a0 = *a;
    let f3 = crate::ef_lent::off_lent(Ghost(crate::ef_led::tab(z.t)), Ghost(f as nat), &z.t.funs[f], a, crate::ef_path::facts_copy(facts), &m.log);
    if f3.len() == facts.len() { return false; }
    let ghost a3 = *a;
    proof { lemma_node_ext(*z, f, bs@, a0, a3, facts@, *m, *st); }
    let ok = arrive_x(z, f, bs, a, &f3, m, st);
    proof {
        lemma_ext_trans(a0, a3, *a);
        if ok {
            let h = Went { mir: true, mach: true };
            assert(led(*z, f as nat, a3.ns@, facts@, *m, *st, h)) by { reveal(crate::ef_wide::wider); crate::ef_led::lemma_led_begun(*z, f as nat, a3.ns@, facts@, f3@, *m, *st, h); }
            lemma_led_back(*z, f as nat, a0, a3, facts@, *m, *st, h);
        }
    }
    ok
}

/// The node again with the facts `f3`, which hold wherever `f0` do at a beginning of a piece.
fn told_x(z: &Wk, f: usize, bs: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, Ghost(f0): Ghost<Seq<Fact>>, f3: Vec<Fact>, m: MS, st: SSt, h: Went, fuel: u64, lg: &mut Lg) -> (r: bool)
    requires z_ok(*z), node(*z, f, bs@, a0, f0, m, st), ext(a0, *old(a)), old(a).wf(), facts_in(old(a).ns@, f3@), crate::ef_wide::wider(crate::ef_led::tab(z.t), f as nat, old(a).ns@, f0, f3@), fuel > 0,
    ensures grown(a0, *final(a)), r ==> led(*z, f as nat, a0.ns@, f0, m, st, h),
    decreases fuel, 0nat, 0nat,
{
    let ghost a3 = *a;
    proof { lemma_node_ext(*z, f, bs@, a0, a3, f0, m, st); }
    let ghost (g3, gm, gs) = (f3@, m, st);
    let ok = walk(z, f, bs, a, f3, m, st, h, fuel - 1, lg);
    proof {
        lemma_ext_trans(a0, a3, *a);
        if ok {
            assert(led(*z, f as nat, a3.ns@, f0, gm, gs, h)) by { reveal(crate::ef_wide::wider); crate::ef_led::lemma_led_begun(*z, f as nat, a3.ns@, f0, g3, gm, gs, h); }
            lemma_led_back(*z, f as nat, a0, a3, f0, gm, gs, h);
        }
    }
    ok
}

/// Where the machine's step is refused: with its registers stated anew (`ef_tidy`) if it can go then, or with what may be read told of in one piece (`ef_joined`), else MIR goes on.
fn anew_x(z: &Wk, f: usize, bs: &Vec<usize>, a: &mut Arena, facts: &Vec<Fact>, m: &MS, st: SSt, h: Went, fuel: u64, lg: &mut Lg) -> (r: bool)
    requires z_ok(*z), node(*z, f, bs@, *old(a), facts@, *m, st), fuel > 0,
    ensures grown(*old(a), *final(a)), r ==> led(*z, f as nat, old(a).ns@, facts@, *m, st, h),
    decreases fuel, 0nat, 2nat,
{
    let ghost a0 = *a;
    let g = &z.t.funs[f].g;
    let t = crate::ef_tidy::tidy(g.stk, a, facts, m);
    let ghost a1 = *a;
    proof { lemma_node_ext(*z, f, bs@, a0, a1, facts@, *m, st); }
    let t = if let Some(m2) = t {
        // no copy is kept while the walk goes on
        let goes = {
            let mut b = arena_clone(a);
            let mut m3 = ms_clone(&m2, m2.pc);
            proof { lemma_view(a1.ns@, g.stk, m2, m3); assert(b.ns@ == a1.ns@); }
            one(g, &mut b, facts, &mut m3).is_some()
        };
        if goes {
            let ghost gm = m2;
            let ok = walk(z, f, bs, a, crate::ef_path::facts_copy(facts), m2, st, h, fuel - 1, lg);
            proof {
                lemma_ext_trans(a0, a1, *a);
                if ok {
                    crate::ef_tidy::thm_led_tidy(*z, f as nat, a1.ns@, facts@, *m, gm, st, h);
                    lemma_led_back(*z, f as nat, a0, a1, facts@, *m, st, h);
                }
            }
            return ok;
        }
        Some(m2)
    } else { None };
    let ghost a2 = *a;
    let f3 = crate::ef_joined::joined(Ghost(crate::ef_led::tab(z.t)), Ghost(f as nat), a, crate::ef_path::facts_copy(facts));
    let ghost (aj, gj) = (*a, f3@);
    proof { lemma_ext_trans(a0, a2, aj); lemma_node_ext(*z, f, bs@, a0, aj, facts@, *m, st); }
    let f3 = crate::ef_lent::off_lent(Ghost(crate::ef_led::tab(z.t)), Ghost(f as nat), &z.t.funs[f], a, f3, &m.log);
    let ghost (a3, g3) = (*a, f3@);
    proof {
        lemma_ext_trans(a0, aj, a3);
        lemma_node_ext(*z, f, bs@, a0, a3, facts@, *m, st);
        crate::tv_cut::lemma_facts_ext(aj, a3, facts@);
        crate::ef_wide::lemma_wider_on(crate::ef_led::tab(z.t), f as nat, aj, a3, facts@, gj, g3);
    }
    if f3.len() > facts.len() {
        let goes = {
            let mut b = arena_clone(a);
            let mut m3 = match &t { Some(m2) => ms_clone(m2, m2.pc), None => ms_clone(m, m.pc) };
            proof { match &t { Some(m2) => { lemma_view(a3.ns@, g.stk, *m2, m3); } None => { lemma_view(a3.ns@, g.stk, *m, m3); } } assert(b.ns@ == a3.ns@); }
            one(g, &mut b, &f3, &mut m3).is_some()
        };
        if goes {
            let m3 = ms_clone(m, m.pc);
            proof { lemma_view(a3.ns@, g.stk, *m, m3); }
            let ok = walk(z, f, bs, a, f3, m3, st, h, fuel - 1, lg);
            proof {
                lemma_ext_trans(a0, a3, *a);
                if ok {
                    crate::ef_led::lemma_led_like(*z, f as nat, a3.ns@, g3, *m, st, m3, st, h);
                    assert(led(*z, f as nat, a3.ns@, facts@, *m, st, h)) by { reveal(crate::ef_wide::wider); crate::ef_led::lemma_led_begun(*z, f as nat, a3.ns@, facts@, g3, *m, st, h); }
                    lemma_led_back(*z, f as nat, a0, a3, facts@, *m, st, h);
                }
            }
            return ok;
        }
    }
    let ghost at = a3;
    let hint = crate::ef_peek::peek(z.img, g, a, facts, m);
    let ghost a1 = *a;
    proof { lemma_ext_trans(a0, at, a1); lemma_node_ext(*z, f, bs@, a0, a1, facts@, *m, st); }
    let ok = mir_on(z, f, bs, a, facts, m, st, h, fuel, lg, &hint);
    proof { lemma_ext_trans(a0, a1, *a); if ok { lemma_led_back(*z, f as nat, a0, a1, facts@, *m, st, h); } }
    ok
}

/// The node for each value of `ks`, which are those that the facts leave `t`: before a load through a table of the image, which the index must fix.
fn split_x(z: &Wk, f: usize, bs: &Vec<usize>, a: &mut Arena, facts: &Vec<Fact>, m: &MS, st: &SSt, t: usize, ks: &Vec<u64>, h: Went, fuel: u64, lg: &mut Lg) -> (r: bool)
    requires z_ok(*z), node(*z, f, bs@, *old(a), facts@, *m, *st), old(a).has(t), left(old(a).ns@, facts@, t, ks@, 0), fuel > 0,
    ensures grown(*old(a), *final(a)), r ==> led(*z, f as nat, old(a).ns@, facts@, *m, *st, h),
    decreases fuel, 0nat, 0nat,
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(a0); }
    let mut j: usize = 0;
    let mut bad = false;
    while j < ks.len()
        invariant
            a0 == *old(a), z_ok(*z), fuel > 0, node(*z, f, bs@, a0, facts@, *m, *st), a0.has(t), grown(a0, *a), j <= ks@.len(),
            !bad ==> forall|i: int| 0 <= i < j ==> led(*z, f as nat, a0.ns@, one_of(facts@, t, #[trigger] ks@[i]), *m, *st, h),
        decreases ks.len() - j,
    {
        let ghost a1 = *a;
        let k = konst(a, ks[j]);
        let ghost a2 = *a;
        proof { lemma_ext_trans(a0, a1, a2); }
        let c = bin(a, Op::Eq, t, k, crate::tv_step_opnd::FUEL);
        let ghost a3 = *a;
        proof { lemma_ext_trans(a0, a2, a3); lemma_node_ext(*z, f, bs@, a0, a3, facts@, *m, *st); }
        let mut fs = facts_clone(facts);
        crate::tv_case::with_eq(a, &mut fs, c, t, ks[j]);
        let ghost (a4, f4) = (*a, fs@);
        crate::tv_case::retold(a, &mut fs, t, ks[j]);
        proof { lemma_ext_trans(a0, a4, *a); lemma_node_ext(*z, f, bs@, a0, *a, facts@, *m, *st); lemma_ext_trans(a2, a4, *a); }
        let ghost a3 = *a;
        let (m2, st2) = (ms_clone(m, m.pc), st_copy(st));
        let ghost (g2, gs, gf, f1) = (m2, st2, fs@, one_of(facts@, t, ks@[j as int]));
        proof { lemma_view(a3.ns@, z.t.funs@[f as int].g.stk, *m, m2); lemma_like_in(a3.ns@, *st, st2); }
        let (n0, all) = (a.ns.len(), lg.ask);
        let ghost b0 = *a;
        if !side_x(z, f, bs, a, fs, facts.len(), m2, st2, h, fuel - 1, lg) {
            proof { lemma_ext_trans(a0, a3, *a); }
            if !lg.soft { return false; }
            if !all { return false; }
            crate::tv_case::back_to(a, n0, Ghost(b0));
            bad = true;
            j += 1;
            continue;
        }
        if bad { lg.soft = true; }
        proof {
            lemma_ext_trans(a0, a3, *a);
            lemma_led_like(*z, f as nat, a3.ns@, gf, *m, *st, g2, gs, h);
            assert forall|q: Rho| #[trigger] facts_ok(a3.ns@, q, f1) implies facts_ok(a3.ns@, q, gf) by {
                assert(f1[facts@.len() as int] == Fact { t, v: ks@[j as int] });
                assert(facts_ok(a3.ns@, q, facts@)) by { assert forall|i: int| 0 <= i < facts@.len() implies val(a3.ns@, q, (#[trigger] facts@[i]).t) == facts@[i].v by { assert(f1[i] == facts@[i]); } }
                crate::tv_term::lemma_ext_val(a2, a3, q, t);
                crate::tv_term::lemma_ext_val(a0, a4, q, t);
                crate::tv_term::lemma_ext_val(a0, a3, q, t);
                assert(facts_ok(a4.ns@, q, facts@)) by {
                    assert forall|i: int| 0 <= i < facts@.len() implies val(a4.ns@, q, (#[trigger] facts@[i]).t) == facts@[i].v by { crate::tv_term::lemma_ext_val(a0, a4, q, facts@[i].t); crate::tv_term::lemma_ext_val(a0, a3, q, facts@[i].t); }
                }
                lemma_facts_ext(a4, a3, f4);
                assert(facts_ok(a4.ns@, q, f4));
                assert(facts_ok(a3.ns@, q, f4));
            }
            lemma_led_weaker(*z, f as nat, a3.ns@, f1, gf, *m, *st, h);
            assert(facts_in(a0.ns@, f1)) by { assert forall|i: int| 0 <= i < f1.len() implies (#[trigger] f1[i]).t < a0.ns@.len() by { if i < facts@.len() { assert(f1[i] == facts@[i]); } } }
            lemma_led_back(*z, f as nat, a0, a3, f1, *m, *st, h);
        }
        j += 1;
    }
    if bad { return false; }
    proof { thm_led_cases(*z, f as nat, a0.ns@, facts@, *m, *st, t, ks@, h); }
    true
}

/// The walk where the facts from the `k`th on have just come.
fn side_x(z: &Wk, f: usize, bs: &Vec<usize>, a: &mut Arena, facts: Vec<Fact>, k: usize, m: MS, st: SSt, h: Went, fuel: u64, lg: &mut Lg) -> (r: bool)
    requires z_ok(*z), node(*z, f, bs@, *old(a), facts@, m, st),
    ensures grown(*old(a), *final(a)), r ==> led(*z, f as nat, old(a).ns@, facts@, m, st, h),
    decreases fuel, 4nat, 0nat,
{
    let ghost (a0, f0) = (*a, facts@);
    // in the form that `simp` gives them, which is how the terms to come are written
    let none: Vec<Fact> = Vec::new();
    let fs = crate::ef_same::settled(a, facts, k);
    let ghost (b0, g0) = (*a, fs@);
    let fs = crate::ef_sided::sided(a, fs, k);
    let ghost (b1, g1) = (*a, fs@);
    proof {
        lemma_ext_trans(a0, b0, b1);
        assert forall|q: Rho| #[trigger] facts_ok(b1.ns@, q, f0) implies facts_ok(b1.ns@, q, g1) by {
            lemma_facts_ext(a0, b0, f0);
            lemma_facts_ext(b0, b1, f0);
            lemma_facts_ext(b0, b1, g0);
            assert(facts_ok(b0.ns@, q, f0));
            assert(facts_ok(b0.ns@, q, g0));
            assert(facts_ok(b1.ns@, q, g0));
        }
    }
    let fs = crate::ef_same::restated(a, fs, k, &none);
    let ghost (b2, g2) = (*a, fs@);
    let fs = crate::ef_same::told_more(a, fs, k);
    proof {
        lemma_ext_trans(b1, b2, *a);
        lemma_facts_ext(b1, b2, g1);
        assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, g1) implies facts_ok(a.ns@, q, fs@) by {
            lemma_facts_ext(b1, *a, g1);
            lemma_facts_ext(b2, *a, g2);
            assert(facts_ok(b1.ns@, q, g1));
            assert(facts_ok(b2.ns@, q, g1));
            assert(facts_ok(b2.ns@, q, g2));
            assert(facts_ok(a.ns@, q, g2));
        }
        lemma_ext_trans(a0, b1, *a);
        assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, f0) implies facts_ok(a.ns@, q, fs@) by {
            lemma_facts_ext(a0, b1, f0);
            lemma_facts_ext(b1, *a, f0);
            lemma_facts_ext(b1, *a, g1);
            assert(facts_ok(b1.ns@, q, f0));
            assert(facts_ok(b1.ns@, q, g1));
            assert(facts_ok(a.ns@, q, g1));
        }
    }
    let ghost (a1, f1) = (*a, fs@);
    proof { lemma_node_ext(*z, f, bs@, a0, a1, f0, m, st); }
    if crate::ef_same::clash(a, &fs) {
        proof {
            assert forall|q: Rho| !#[trigger] facts_ok(a1.ns@, q, f0) by { if facts_ok(a1.ns@, q, f0) { assert(facts_ok(a1.ns@, q, f1)); } }
            lemma_led_none(*z, f as nat, a1.ns@, f0, m, st, h);
            lemma_led_back(*z, f as nat, a0, a1, f0, m, st, h);
        }
        return true;
    }
    let ok = walk(z, f, bs, a, fs, m, st, h, fuel, lg);
    proof {
        lemma_ext_trans(a0, a1, *a);
        if ok {
            lemma_led_weaker(*z, f as nat, a1.ns@, f0, f1, m, st, h);
            lemma_led_back(*z, f as nat, a0, a1, f0, m, st, h);
        }
    }
    ok
}

/// After the machine's step from `m0` in `a0` to `m1`.
fn went_x(z: &Wk, f: usize, bs: &Vec<usize>, Ghost(a0): Ghost<Arena>, a: &mut Arena, facts: Vec<Fact>, Ghost(m0): Ghost<MS>, st: SSt, m1: MS, go: Go, Ghost(ls): Ghost<Seq<SL>>, h: Went, fuel: u64, lg: &mut Lg) -> (r: bool)
    requires
        m0.pc != OUT, z_ok(*z), node(*z, f, bs@, a0, facts@, m0, st), node(*z, f, bs@, *old(a), facts@, m1, st), ext(a0, *old(a)), go matches Go::Br { c, .. } ==> old(a).has(c),
        crate::tv_glue::steps(z.t.funs@[f as int].g, facts@, a0.ns@, m0, old(a).ns@, m1, go, ls), fuel > 0,
    ensures grown(*old(a), *final(a)), r ==> led(*z, f as nat, a0.ns@, facts@, m0, st, h),
    decreases fuel, 0nat, 0nat,
{
    let ghost (a1, f0, s0) = (*a, facts@, st);
    let h1 = Went { mir: h.mir, mach: true };
    proof { lemma_ext_refl(a1); }
    match go {
        Go::On => {
            if m1.pc == OUT { return false; }
            let ghost gm = m1;
            let ok = walk(z, f, bs, a, facts, m1, st, h1, fuel - 1, lg);
            proof { if ok { thm_led_mach(*z, f as nat, a0, a1, f0, m0, s0, gm, go, ls, gm, f0, gm, f0, h); } }
            ok
        },
        Go::Ret => false,
        Go::Br { c, t, f: e } => {
            if t == OUT || e == OUT { return false; }
            let ghost gm = m1;
            // what the facts give the condition, or leave of it
            let v = match decide(a, &facts, c) { Some(v) => Some(v), None => if crate::tv_case::never(a, &facts, c, 1) { Some(0) } else if crate::tv_case::never(a, &facts, c, 0) { Some(1) } else { None } };
            if let Some(v) = v {
                if v > 1 { return false; }
                let ghost a2 = *a;
                proof { assert(a2.ns@ == a1.ns@); assert(ext(a1, a2)); lemma_node_ext(*z, f, bs@, a1, a2, f0, gm, s0); }
                let m2 = ms_clone(&m1, if v == 1 { t } else { e });
                proof { lemma_view(a1.ns@, z.t.funs@[f as int].g.stk, m1, m2); }
                let ghost g2 = m2;
                let ok = walk(z, f, bs, a, facts, m2, st, h1, fuel - 1, lg);
                proof { lemma_ext_trans(a1, a2, *a); if ok { thm_led_mach(*z, f as nat, a0, a1, f0, m0, s0, gm, go, ls, g2, f0, g2, f0, h); } }
                return ok;
            }
            let ghost a2 = *a;
            proof { assert(a2.ns@ == a1.ns@); assert(ext(a1, a2)); lemma_node_ext(*z, f, bs@, a1, a2, f0, gm, s0); }
            let had = facts.len();
            let mut fa = facts_clone(&facts);
            let mut fb = facts;
            add_fact(a, &mut fa, c, 1);
            add_fact(a, &mut fb, c, 0);
            let (ma, mb) = (ms_clone(&m1, t), ms_clone(&m1, e));
            let sb = st_copy(&st);
            let ghost (gfa, gfb, ga, gb, gs) = (fa@, fb@, ma, mb, sb);
            proof {
                lemma_view(a1.ns@, z.t.funs@[f as int].g.stk, m1, ma);
                lemma_view(a1.ns@, z.t.funs@[f as int].g.stk, m1, mb);
                lemma_like_in(a1.ns@, st, sb);
            }
            let (n0, all) = (a.ns.len(), lg.ask);
        let ghost b0 = *a;
            if !side_x(z, f, bs, a, fa, had, ma, st, h1, fuel - 1, lg) {
                if !lg.soft { return false; }
                if !all { return false; }
            crate::tv_case::back_to(a, n0, Ghost(b0));
                if side_x(z, f, bs, a, fb, had, mb, sb, h1, fuel - 1, lg) { lg.soft = true; }
                return false;
            }
            let ghost a3 = *a;
            proof { lemma_ext_trans(a1, a2, a3); lemma_node_ext(*z, f, bs@, a1, a3, gfb, mb, sb); }
            if !side_x(z, f, bs, a, fb, had, mb, sb, h1, fuel - 1, lg) { return false; }
            proof {
                lemma_ext_trans(a1, a3, *a);
                lemma_led_back(*z, f as nat, a1, a3, gfb, gb, gs, h1);
                lemma_led_like(*z, f as nat, a1.ns@, gfb, gb, s0, gb, gs, h1);
                thm_led_mach(*z, f as nat, a0, a1, f0, m0, s0, gm, go, ls, ga, gfa, gb, gfb, h);
            }
            true
        },
    }
}

/// MIR takes its block, and the walk goes on along each way.
fn mir_on(z: &Wk, f: usize, bs: &Vec<usize>, a: &mut Arena, facts: &Vec<Fact>, m: &MS, st: SSt, h: Went, fuel: u64, lg: &mut Lg, hint: &Vec<Wr>) -> (r: bool)
    requires z_ok(*z), node(*z, f, bs@, *old(a), facts@, *m, st), fuel > 0,
    ensures grown(*old(a), *final(a)), r ==> led(*z, f as nat, old(a).ns@, facts@, *m, st, h),
    decreases fuel, 0nat, 1nat,
{
    let ghost (a0, s0) = (*a, st);
    // what the block reads is off what the machine has put where no local lies, or is about to: later on MIR is past the block that shows it
    proof { reveal(z_ok); }
    if let Some(f1) = crate::ef_hole::hole_x(Ghost(crate::ef_led::tab(z.t)), Ghost(f as nat), z.rd, &z.t.funs[f], a, &z.c, facts, if hint.len() > m.log.len() { hint } else { &m.log }, &st) {
        let ghost (a2, g1) = (*a, f1@);
        proof { lemma_node_ext(*z, f, bs@, a0, a2, facts@, *m, s0); }
        let m2 = ms_clone(m, m.pc);
        proof { lemma_view(a2.ns@, z.t.funs@[f as int].g.stk, *m, m2); }
        let ghost gm = m2;
        let ok = walk(z, f, bs, a, f1, m2, st, h, fuel - 1, lg);
        proof {
            lemma_ext_trans(a0, a2, *a);
            if ok {
                lemma_led_like(*z, f as nat, a2.ns@, g1, *m, s0, gm, s0, h);
                crate::ef_hole::thm_led_hole(*z, f as nat, a0, a2, facts@, g1, *m, s0, h);
            }
        }
        return ok;
    }
    let ghost ah = *a;
    proof { lemma_node_ext(*z, f, bs@, a0, ah, facts@, *m, s0); }
    let mut st2 = st_copy(&st);
    st2.hint = hint.clone();
    let ghost gs = st2;
    proof { reveal(z_ok); lemma_like_in(a0.ns@, st, st2); }
    let out = m.pc == OUT || !h.mir || !h.mach;
    let (ws, die) = match way_x(z, a, facts, st2, out) { Some(x) => x, None => {
        // neither side goes on: the block may need the address of an object, or what it shows may let the machine
        let ghost a4 = *a;
        proof { lemma_node_ext(*z, f, bs@, a0, a4, facts@, *m, s0); }
        if let Some(ok) = seen_x(z, f, bs, a, facts, m, &st, h, fuel, lg, hint) {
            proof { lemma_ext_trans(a0, a4, *a); if ok { lemma_led_back(*z, f as nat, a0, a4, facts@, *m, s0, h); } }
            return ok;
        }
        let ghost a1 = *a;
        if let Some(f1) = crate::ef_ahead::ahead_x(z.rd, a, &z.c, facts, &st) {
            let ghost (a2, g1) = (*a, f1@);
            proof { lemma_node_ext(*z, f, bs@, a1, a2, facts@, *m, s0); lemma_ext_trans(a0, a1, a2); }
            if crate::ef_ahead::has_new(facts, &f1) {
                let m2 = ms_clone(m, m.pc);
                proof { lemma_view(a2.ns@, z.t.funs@[f as int].g.stk, *m, m2); }
                let ghost gm = m2;
                let ok = walk(z, f, bs, a, f1, m2, st, h, fuel - 1, lg);
                proof {
                    lemma_ext_trans(a0, a2, *a);
                    if ok {
                        lemma_led_like(*z, f as nat, a2.ns@, g1, *m, s0, gm, s0, h);
                        crate::ef_ahead::thm_led_ahead(*z, f as nat, a1, a2, facts@, g1, *m, s0, h);
                        lemma_led_back(*z, f as nat, a0, a1, facts@, *m, s0, h);
                    }
                }
                return ok;
            }
        }
        let ghost a3 = *a;
        proof { lemma_node_ext(*z, f, bs@, a1, a3, facts@, *m, s0); lemma_ext_trans(a0, a1, a3); }
        if crate::ef_void::void_x(a, facts) || crate::ef_void_by::void_by(a, facts) {
            proof { assert(a.ns@ == a3.ns@); lemma_ext_trans(a0, a3, *a); lemma_led_none(*z, f as nat, a3.ns@, facts@, *m, s0, h); lemma_led_back(*z, f as nat, a0, a3, facts@, *m, s0, h); }
            return true;
        }
        say(lg, m, &st, Sort::Block);
        keep_node(lg, a, facts, m, &st);
        proof { assert(a.ns@ == a3.ns@); assert(ext(a3, *a)); lemma_ext_trans(a0, a3, *a); }
        return false;
    } };
    let ghost a1 = *a;
    if die && (m.pc == OUT || !at_stop(&z.t.dies, m.pc)) {
        proof { lemma_node_ext(*z, f, bs@, a0, a1, facts@, *m, s0); }
        let r = crate::ef_void::void_x(a, facts) || crate::ef_void_by::void_by(a, facts);
        proof {
            assert(a.ns@ == a1.ns@);
            assert(ext(a1, *a));
            lemma_ext_trans(a0, a1, *a);
            if r { lemma_led_none(*z, f as nat, a1.ns@, facts@, *m, s0, h); lemma_led_back(*z, f as nat, a0, a1, facts@, *m, s0, h); }
        }
        if !r { say(lg, m, &st, Sort::Panic); keep_node(lg, a, facts, m, &st); }
        return r;
    }
    proof { if die { assert(crate::ef_die::panics(*z.img, m.pc)) by { reveal(tb_ok); } } }
    let h1 = Went { mir: true, mach: h.mach };
    let ghost gw = ws@;
    let mut ws = ws;
    proof { lemma_ext_refl(a1); lemma_node_ext(*z, f, bs@, a0, a1, facts@, *m, s0); }
    // from the last way to the first
    let mut bad = false;
    while ws.len() > 0
        invariant
            a0 == *old(a), ext(a0, a1), z_ok(*z), fuel > 0, h1 == (Went { mir: true, mach: h.mach }), grown(a1, *a), ws@ =~= gw.take(ws@.len() as int), ws@.len() <= gw.len(), node(*z, f, bs@, a1, facts@, *m, s0), mws_in(a1.ns@, gw),
            !bad ==> forall|j: int| ws@.len() <= j < gw.len() ==> led_way(*z, f as nat, a1.ns@, #[trigger] gw[j], *m, h),
        decreases ws.len(),
    {
        let ghost a2 = *a;
        let ghost n = ws@.len() - 1;
        let y = match ws.pop() { Some(y) => y, None => return false };
        let Mw { facts: fy, st: sy } = y;
        proof {
            assert(gw[n] == y);
            assert(facts_in(a1.ns@, gw[n].facts@) && st_in(a1.ns@, gw[n].st));
            assert(node(*z, f, bs@, a1, fy@, *m, sy));
            lemma_node_ext(*z, f, bs@, a1, a2, fy@, *m, sy);
        }
        let k = if facts.len() <= fy.len() { facts.len() } else { 0 };
        if none_x(a, &fy, k) {
            proof { assert(a.ns@ == a2.ns@); lemma_ext_trans(a1, a2, *a); lemma_led_none(*z, f as nat, a2.ns@, fy@, *m, sy, h1); }
            proof { lemma_led_back(*z, f as nat, a1, a2, y.facts@, *m, y.st, h1); assert(led_way(*z, f as nat, a1.ns@, gw[n], *m, h)); }
        } else {
            let ghost a5 = *a;
            proof { assert(a5.ns@ == a2.ns@); assert(ext(a2, a5)); lemma_node_ext(*z, f, bs@, a2, a5, fy@, *m, sy); }
            let m2 = ms_clone(m, m.pc);
            proof { lemma_view(a2.ns@, z.t.funs@[f as int].g.stk, *m, m2); }
            let ghost (g2, gf) = (m2, fy@);
            let (n0, all) = (a.ns.len(), lg.ask);
        let ghost b0 = *a;
            if !side_x(z, f, bs, a, fy, facts.len(), m2, sy, h1, fuel - 1, lg) {
                proof { lemma_ext_trans(a2, a5, *a); lemma_ext_trans(a1, a2, *a); lemma_ext_trans(a0, a1, *a); }
                if !lg.soft { return false; }
                if !all { return false; }
            crate::tv_case::back_to(a, n0, Ghost(b0));
                bad = true;
                proof { lemma_ext_trans(a2, a5, *a); lemma_ext_trans(a1, a2, *a); }
                continue;
            }
            if bad { lg.soft = true; }
            proof {
                lemma_ext_trans(a2, a5, *a);
                lemma_ext_trans(a1, a2, *a);
                lemma_led_like(*z, f as nat, a2.ns@, gf, *m, sy, g2, sy, h1);
                lemma_led_back(*z, f as nat, a1, a2, y.facts@, *m, y.st, h1);
                assert(led_way(*z, f as nat, a1.ns@, gw[n], *m, h));
            }
        }
    }
    if bad { return false; }
    proof {
        lemma_ext_trans(a0, a1, *a);
        thm_led_way(*z, f as nat, out, a0, a1, facts@, *m, gs, gw, die, h);
        lemma_led_like(*z, f as nat, a0.ns@, facts@, *m, s0, *m, gs, h);
    }
    true
}

} // verus!

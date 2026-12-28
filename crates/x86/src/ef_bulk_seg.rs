//! **A block of MIR that ends in a copy, and the machine at `memcpy`** (docs/x86/calls.md §3). Both sides make the copy, the machine returns to the cut `c1`, where MIR is still in its block, after the copy;
//! from there the terminator, on terms, leads to the cut `c2`.
use crate::ef_act::Tab;
#[cfg(verus_keep_ghost)]
use crate::ef_act::{has_held, has_old};
#[cfg(verus_keep_ghost)]
use crate::ef_args::*;
#[cfg(verus_keep_ghost)]
use crate::ef_bulk::*;
#[cfg(verus_keep_ghost)]
use crate::ef_bulk_run::{makes, past, thm_moved, told as holds_told};
#[cfg(verus_keep_ghost)]
use crate::ef_callee::*;
#[cfg(verus_keep_ghost)]
use crate::ef_cans::rds_told;
#[cfg(verus_keep_ghost)]
use crate::ef_cut::*;
#[cfg(verus_keep_ghost)]
use crate::ef_cut::ends as ends_as;
use crate::ef_cut::{Stop, We};
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
use crate::ef_haul::*;
#[cfg(verus_keep_ghost)]
use crate::ef_leafcall::{b_at, ends_at, holds_at, lemma_inv};
#[cfg(verus_keep_ghost)]
use crate::ef_leaves::{num_in, ptr_in};
#[cfg(verus_keep_ghost)]
use crate::ef_left::*;
#[cfg(verus_keep_ghost)]
use crate::ef_mem::lemma_target;
#[cfg(verus_keep_ghost)]
use crate::ef_routine::{one, passes};
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
use crate::ef_seg::Mw;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_sim::{Ch, Pt, Side};
#[cfg(verus_keep_ghost)]
use crate::ef_site::opers_goes;
#[cfg(verus_keep_ghost)]
use crate::ef_stand::*;
#[cfg(verus_keep_ghost)]
use crate::ef_state::*;
use crate::ef_state::SSt;
#[cfg(verus_keep_ghost)]
use crate::ef_toleaf::whole_args;
#[cfg(verus_keep_ghost)]
use crate::ef_val::*;
use crate::ef_callee::SV;
use crate::ef_val::Vw;
#[cfg(verus_keep_ghost)]
use crate::ef_way::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::*;
use crate::mem::MemFn;
#[cfg(verus_keep_ghost)]
use crate::mem::mem_code;
#[cfg(verus_keep_ghost)]
use crate::mem_img::holds;
#[cfg(verus_keep_ghost)]
use crate::rt_more::leads;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
use crate::tv_mem::*;
#[cfg(verus_keep_ghost)]
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{load, store, target};
use ctmir::sem_eff::{Cfg, EEnv, EFr, EOut, Er, Mem, St, EV, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{stmts, term};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::{num_arg, ptr_arg};
#[cfg(verus_keep_ghost)]
use crate::ef_run::adv;
use vstd::prelude::*;

verus! {

/// The three cuts of a copy, and what the checks show of the way between them. `ids`, `ps`: how the state at the copy became that at `c0`; `a3`, `fs`: the terms of `c1` with the facts of its places;
/// `y`, over `a4`: where MIR's terminator leads; `ids2`, `ps2`: how that became `c2`.
pub ghost struct Trip { pub f: MemFn, pub c0: Stop, pub c1: Stop, pub c2: Stop, pub k: u64, pub ids: Seq<usize>, pub ps: Seq<usize>, pub a3: Arena, pub fs: Seq<Fact>, pub a4: Arena, pub y: Mw, pub ids2: Seq<usize>, pub ps2: Seq<usize> }

/// The count's term times the size is what rdx has.
pub open spec fn sized(ns: Seq<Node>, fs: Seq<Fact>, a: SV, z: nat, y: usize) -> bool {
    exists|t: usize| is_int(a, 8, t) && #[trigger] scaled(ns, fs, t, z, y)
}

pub open spec fn scaled(ns: Seq<Node>, fs: Seq<Fact>, t: usize, z: nat, y: usize) -> bool { forall|q: Rho| #[trigger] facts_ok(ns, q, fs) ==> val(ns, q, y) == wrap(val(ns, q, t) * z) }

/// The registers at the routine's entry are those that the copy asks for.
pub open spec fn asks(ns: Seq<Node>, fs: Seq<Fact>, m: MS, vs: Seq<SV>, z: nat) -> bool {
    vs.len() == 3 && passes(ns, fs, vs[0], true, m.g@[6]) && passes(ns, fs, vs[1], true, m.g@[7]) && sized(ns, fs, vs[2], z, m.g@[2])
}

/// The way from `c1` to `c2`: MIR's terminator.
pub open spec fn homes(w: Side, t: Tab, h: Haul, x: Trip) -> bool {
    &&& x.c2.f == x.c1.f && ext(x.c1.a, x.a3) && ext(x.a3, x.a4) && facts_in(x.c1.a.ns@, x.c1.facts@) && st_in(x.c1.a.ns@, x.c1.st) && ms_in(x.c1.a.ns@, t.funs[x.c1.f as int].g.stk, x.c1.m)
    &&& rds_told(x.c1.a.ns@, x.c1.cans@, x.a3.ns@, x.c1.facts@, x.fs) && term_goes(w, h.bd, h.rest, x.a3.ns@, x.fs, x.c1.st, x.a4.ns@, seq![x.y], false)
    &&& joins(t, x.c2, x.a4.ns@, x.y.facts@, x.c1.m, x.y.st, x.ids2, x.ps2)
}

/// MIR's frame has the local for the result.
pub open spec fn has_dest(h: Haul, st: SSt) -> bool { h.call matches Some(c) ==> st.frs@.len() > 0 && c.d.local < st.frs@.last().locs@.len() }

/// **What the checks show.** `ns`, `fs`, `m`, `st`: the node where MIR is at the copy, of the operands `vs`, and the machine at the routine.
pub open spec fn hauled(w: Side, t: Tab, h: Haul, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, vs: Seq<SV>, x: Trip) -> bool {
    &&& joins(t, x.c0, ns, fs, m, st, x.ids, x.ps) && comes_back(t, x.c0, x.c1, x.k, 0) && x.k % 16 == 0 && !has_old(x.c1.cans@) && !has_held(x.c1.cans@)
    &&& !t.funs[x.c0.f as int].still && !t.funs[x.c0.f as int].keeps && x.c1.f == x.c0.f && (x.f is Memcpy || x.f is Memmove)
    &&& has_dest(h, st) && asks(ns, fs, m, vs, h.z) && pointed(w.m, h, vs[0].ty) && homes(w, t, h, x)
}

/// What the image and the relation have to be.
pub open spec fn hosted(w: Side, t: Tab, we: We, inv: spec_fn(Pt) -> bool, x: Trip) -> bool {
    &&& we.heap && we.base == 0 && holds(we.img, x.c0.m.pc, mem_code(x.f)) && one_run(we, w) && crate::ef_few::sites_few(t) && crate::ef_few::ample(we)
    &&& holds_at(t, we, w, x.c2, inv) && forall|p: Pt| #[trigger] torn_at(w, p) ==> inv(p)
}

// ---- the operands' values ----

/// Of three values that the registers stand for: undefined, torn, or a copy that the routine may make.
pub open spec fn may_haul(we: We, v: Vw, s: MState, h: Haul, xs: Seq<EV>, r: (PV, PV, nat)) -> bool {
    match hauls(h, v.mem, xs) {
        Ok(m2) => {
            &&& ptr_arg(xs[0]) == Ok::<PV, Er>(r.0) && ptr_arg(xs[1]) == Ok::<PV, Er>(r.1) && num_arg(xs[2]) == Ok::<nat, Er>(r.2)
            &&& (load(false, v.mem, r.0, r.2 * h.z, h.al) matches Ok(bs) && torn(bs, r.0, r.1)) || (makes(v.mem, r.0, r.1, r.2 * h.z, h.al, m2) && holds_told(we, v, s, r.0, r.1, r.2 * h.z))
        },
        Err(e) => e is Ub,
    }
}

#[verifier::spinoff_prover]
proof fn lemma_may_haul(we: We, v: Vw, s: MState, h: Haul, xs: Seq<EV>, x: u64) -> (r: (PV, PV, nat))
    requires
        xs.len() == 3, ptr_in(we, v, xs, 0, s.gpr[6]), ptr_in(we, v, xs, 1, s.gpr[7]), num_in(xs, 2, x), s.gpr[2] == wrap(x * h.z), mem_rep(we.kn, v.mem, v.l, s),
    ensures may_haul(we, v, s, h, xs, r),
{
    hide(mem_rep);
    hide(ptr_rep);
    hide(ptr_arg);
    hide(num_arg);
    hide(torn);
    match (ptr_arg(xs[0]), ptr_arg(xs[1]), num_arg(xs[2])) {
        (Ok(p), Ok(q), Ok(k)) => {
            let n = k * h.z;
            assert(k == x);
            assert(n >= 0) by (nonlinear_arith) requires n == k * h.z;
            if n > 0 {
                if let Ok(m2) = haul(h.call is Some, v.mem, p, q, n, h.al) { lemma_target(we.kn, v.mem, v.l, s, p, n, s.gpr[6] as nat); }
            }
            (p, q, k)
        },
        _ => arbitrary(),
    }
}

// ---- from the cut after the return ----

/// What MIR's terminator comes to from `p1`: undefined, or a state from which the relation is `inv`.
pub open spec fn homed(w: Side, inv: spec_fn(Pt) -> bool, h: Haul, p1: Pt, ch: Ch, o: St) -> bool {
    &&& ch_le(p1.ch, ch) && forall|e: EEnv| #[trigger] under(w, e, ch) ==> term(w.m, e, p1.c, h.bd, p1.c.mem, p1.c.stk.last(), h.rest) == o
    &&& match o { St::Go(c) => c.io == p1.c.io && inv(Pt { ch, c, ..p1 }), St::Halt(EOut::Stop(r, x)) => x == p1.c.io && r is Ub, _ => false }
}

/// The way that the terminator takes leads to `c2`.
#[verifier::spinoff_prover]
proof fn lemma_way(t: Tab, we: We, w: Side, inv: spec_fn(Pt) -> bool, h: Haul, x: Trip, b1: Bk, p1: Pt, v1: Vw, ch: Ch, c: Cfg, v2: Vw)
    requires homes(w, t, h, x), at(t, we, w, x.c1, b1, v1, p1), holds_at(t, we, w, x.c2, inv), took(w, x.a4.ns@, x.y, b1, p1, ch, c, v2),
    ensures inv(Pt { ch, c, ..p1 }), c.io == p1.c.io,
{
    let (p2, g) = (Pt { ch, c, ..p1 }, t.funs[x.c1.f as int].g);
    lemma_ext_trans(x.c1.a, x.a3, x.a4);
    lemma_mac_ext(w, g, x.c1.a, x.a4, x.c1.m, b1, p1);
    assert(mac_ok(w, g, x.a4.ns@, x.c1.m, b1, p2));
    assert(ends_as(t, we, w, x.c2, x.a4.ns@, x.y.facts@, x.c1.m, x.y.st, x.ids2, x.ps2, b1, v2, p2));
    thm_arrive(t, we, w, x.c2, x.a4.ns@, x.y.facts@, x.c1.m, x.y.st, x.ids2, x.ps2, b1, v2, p2);
    assert(ends_at(t, we, w, x.c2, p2));
    lemma_inv(t, we, w, x.c2, inv, p2);
    reveal(mir_ok);
}

#[verifier::spinoff_prover]
proof fn lemma_homed(t: Tab, we: We, w: Side, inv: spec_fn(Pt) -> bool, h: Haul, x: Trip, b1: Bk, v1: Vw, p1: Pt) -> (r: (Ch, St))
    requires homes(w, t, h, x), at(t, we, w, x.c1, b1, v1, p1), holds_at(t, we, w, x.c2, inv), one_run(we, w), crate::ef_few::sites_few(t), crate::ef_few::ample(we),
    ensures homed(w, inv, h, p1, r.0, r.1),
{
    lemma_facts_ext(x.c1.a, x.a3, x.c1.facts@);
    lemma_mir_ext(x.c1.a, x.a3, x.c1.st, b1, v1, p1);
    lemma_knows(t, we, w, x.c1.f as nat, b1);
    crate::ef_few::thm_roomy(t, we, x.c1.f as nat, b1);
    assert(facts_ok(x.c1.a.ns@, b1.q, x.c1.facts@) && crate::ef_cans::rds_ok(x.c1.a.ns@, b1.q, x.c1.cans@, b1.q));
    assert(facts_ok(x.a3.ns@, b1.q, x.c1.facts@));
    assert(facts_ok(x.a3.ns@, b1.q, x.fs));
    reveal(term_goes);
    let (ch, o) = choose|ch: Ch, o: St| #[trigger] leaves(w, h.bd, h.rest, x.a4.ns@, seq![x.y], false, b1, p1, ch, o);
    if let St::Go(c) = o {
        let (j, v2) = choose|j: int, v2: Vw| #[trigger] took_at(w, x.a4.ns@, seq![x.y], j, b1, p1, ch, c, v2);
        lemma_way(t, we, w, inv, h, x, b1, p1, v1, ch, c, v2);
    }
    (ch, o)
}

// ---- the copy ----

/// The machine ran the routine from `pm`, and MIR made its copy: `p1`.
pub open spec fn crossed(w: Side, pm: Pt, m2: Mem, p1: Pt, n: nat, tr: Seq<crate::state::Leak>) -> bool { leads(w.z, pm.s, pm.k, p1.s, tr, seq![], n) && n >= 1 && p1 == past(pm, m2, p1.s) }

#[verifier::spinoff_prover]
proof fn lemma_cross(t: Tab, we: We, w: Side, h: Haul, x: Trip, b: Bk, v: Vw, pm: Pt, p: PV, q: PV, n: nat, m2: Mem) -> (r: (Pt, nat, Seq<crate::state::Leak>, Bk, Vw))
    requires
        at(t, we, w, x.c0, b, v, pm), fresh(b, v, pm), comes_back(t, x.c0, x.c1, x.k, 0), x.k % 16 == 0, !has_old(x.c1.cans@), !has_held(x.c1.cans@), !t.funs[x.c0.f as int].still, !t.funs[x.c0.f as int].keeps,
        we.heap, we.base == 0, holds(we.img, x.c0.m.pc, mem_code(x.f)), x.f is Memcpy || x.f is Memmove, makes(v.mem, p, q, n, h.al, m2), holds_told(we, v, pm.s, p, q, n),
    ensures crossed(w, pm, m2, r.0, r.1, r.2), at(t, we, w, x.c1, r.3, r.4, r.0),
{
    thm_stand(t, we, w, x.c0, x.c1, x.k, 0, b, v, pm);
    assert(pm.s.rip == x.c0.m.pc);
    let (s1, k, tr) = thm_moved(w, we, x.f, b, v, pm, p, q, n, h.al, m2);
    let p1 = past(pm, m2, s1);
    assert(kindly(t, we, x.c0, x.c1, 0, pm, p1));
    thm_left(t, we, w, x.c0, x.c1, x.k, 0, b, v, pm, v.l, p1);
    (p1, k, tr, b_left(t, x.c0, b, v, v.l, p1), v_left(v, v.l, p1))
}
// ---- put together ----

/// MIR's operands have values, and the machine is where it was.
pub open spec fn ready(t: Tab, we: We, w: Side, h: Haul, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, vs: Seq<SV>, x: Trip, b: Bk, v: Vw, pm: Pt, xs: Seq<EV>) -> bool {
    ends_as(t, we, w, x.c0, ns, fs, m, st, x.ids, x.ps, b, v, pm) && svs_ok(v, ns, b.q, vs, xs) && hauled(w, t, h, ns, fs, m, st, vs, x)
}

/// The registers have the operands' values.
#[verifier::spinoff_prover]
proof fn lemma_asked(t: Tab, we: We, w: Side, h: Haul, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, vs: Seq<SV>, x: Trip, b: Bk, v: Vw, pm: Pt, xs: Seq<EV>) -> (r: (PV, PV, nat))
    requires ready(t, we, w, h, ns, fs, m, st, vs, x, b, v, pm, xs), v.kn == we.kn, mem_rep(we.kn, v.mem, v.l, pm.s), whole_args(xs),
    ensures may_haul(we, v, pm.s, h, xs, r),
{
    hide(mem_rep);
    let g = m.g@;
    assert(pm.s.gpr[6] == val(ns, b.q, g[6]) && pm.s.gpr[7] == val(ns, b.q, g[7]) && pm.s.gpr[2] == val(ns, b.q, g[2]));
    let t0 = choose|t: usize| (is_int(vs[0], 8, t) || is_word(vs[0], t)) && #[trigger] one(ns, fs, t, g[6]);
    let t1 = choose|t: usize| (is_int(vs[1], 8, t) || is_word(vs[1], t)) && #[trigger] one(ns, fs, t, g[7]);
    let t2 = choose|t: usize| is_int(vs[2], 8, t) && #[trigger] scaled(ns, fs, t, h.z, g[2]);
    assert(facts_ok(ns, b.q, fs));
    assert(sv_ok(v, ns, b.q, vs[0], xs[0]) && sv_ok(v, ns, b.q, vs[1], xs[1]) && sv_ok(v, ns, b.q, vs[2], xs[2]));
    lemma_ptr_is(we, v, ns, b.q, vs[0], xs, 0, t0);
    lemma_ptr_is(we, v, ns, b.q, vs[1], xs, 1, t1);
    lemma_num_in(v, ns, b.q, vs[2], xs, 2, t2);
    lemma_may_haul(we, v, pm.s, h, xs, val(ns, b.q, t2))
}

/// What the operands of the copy come to from the pair after the statements before it.
pub open spec fn picked(w: Side, h: Haul, p: Pt, ch1: Ch, mem: Mem, fr: EFr, ch: Ch, xs: Seq<EV>) -> bool {
    let ss = h.k.statements@;
    &&& at_haul(w.m, p.c, h) && ch_le(p.ch, ch1) && ch_le(ch1, ch)
    &&& forall|e: EEnv| #[trigger] under(w, e, ch1) ==> stmts(w.m, e, h.bd, p.c.mem, p.c.stk.last(), ss, h.n) == Ok::<(Mem, EFr), Er>((mem, fr))
    &&& forall|e: EEnv| #[trigger] under(w, e, ch) ==> ctmir::sem_eff_ev::opers(w.m, e, h.bd, mem, fr, three(h.cp), 3) == Ok::<Seq<EV>, Er>(xs)
    &&& xs.len() == 3 && taken(h, mem, fr) && pointed(w.m, h, xs[0].ty)
}

/// The operands have what every operand of their types has.
pub open spec fn neat(m: ctmir::mir::MirCrate, h: Haul, vs: Seq<SV>) -> bool { crate::ef_leafs::scalars(m, vs) && forall|i: int| 0 <= i < 3 ==> ctmir::sem_eff_idem::tidy(m, #[trigger] three(h.cp)[i]) }

pub proof fn lemma_whole(w: Side, h: Haul, ns: Seq<Node>, vs: Seq<SV>, b: Bk, v: Vw, mem: Mem, fr: EFr, e: EEnv, xs: Seq<EV>)
    requires neat(w.m, h, vs), svs_ok(v, ns, b.q, vs, xs), ctmir::sem_eff_ev::opers(w.m, e, h.bd, mem, fr, three(h.cp), 3) == Ok::<Seq<EV>, Er>(xs),
    ensures whole_args(xs), xs.len() == 3,
{
    let ds = three(h.cp);
    ctmir::sem_eff_idem::lemma_opers(w.m, e, h.bd, mem, fr, ds, 3);
    assert forall|i: int| 0 <= i < xs.len() implies ctmir::sem_eff_idem::normal(w.m, (#[trigger] xs[i]).ty, xs[i].bs) by {
        assert(ctmir::sem_eff_idem::tidy(w.m, ds[i]));
        assert(ctmir::sem_eff_ev::oper(w.m, e, h.bd, mem, fr, ds[i]) == Ok::<EV, Er>(xs[i]));
    }
    crate::ef_leafs::lemma_whole_args(w.m, v, ns, b.q, vs, xs);
}

/// The step cut up, in one environment.
proof fn lemma_cut1(w: Side, h: Haul, p: Pt, e: EEnv, mem: Mem, fr: EFr, xs: Seq<EV>, m2: Mem, o3: St)
    requires
        stmts(w.m, e, h.bd, p.c.mem, p.c.stk.last(), h.k.statements@, h.n) == Ok::<(Mem, EFr), Er>((mem, fr)), xs.len() == 3, taken(h, mem, fr), pointed(w.m, h, xs[0].ty),
        ctmir::sem_eff_ev::opers(w.m, e, h.bd, mem, fr, three(h.cp), 3) == Ok::<Seq<EV>, Er>(xs), hauls(h, mem, xs) == Ok::<Mem, Er>(m2), term(w.m, e, p.c, h.bd, m2, fr, h.rest) == o3,
    ensures cut_up(w, h, p, e, Ok((mem, fr)), Ok(xs), o3),
{
}

/// The step as a whole, cut up at the choices `ch2`: `o3` is what the terminator comes to from the state after the copy.
proof fn lemma_cut(w: Side, h: Haul, p: Pt, ch1: Ch, mem: Mem, fr: EFr, ch: Ch, xs: Seq<EV>, m2: Mem, ch2: Ch, o3: St)
    requires
        picked(w, h, p, ch1, mem, fr, ch, xs), ch_le(ch, ch2), hauls(h, mem, xs) == Ok::<Mem, Er>(m2),
        forall|e: EEnv| #[trigger] under(w, e, ch2) ==> term(w.m, e, crate::ef_term::mid(p.c, m2, fr), h.bd, m2, fr, h.rest) == o3,
    ensures ch_le(p.ch, ch2), forall|e: EEnv| #[trigger] under(w, e, ch2) ==> cut_up(w, h, p, e, Ok((mem, fr)), Ok(xs), o3),
{
    lemma_ch_trans(p.ch, ch1, ch);
    lemma_ch_trans(p.ch, ch, ch2);
    assert forall|e: EEnv| #[trigger] under(w, e, ch2) implies cut_up(w, h, p, e, Ok((mem, fr)), Ok(xs), o3) by {
        lemma_under(w, e, ch, ch2);
        lemma_under(w, e, ch1, ch);
        lemma_term_mid(w.m, e, p.c, h.bd, m2, fr, h.rest);
        lemma_cut1(w, h, p, e, mem, fr, xs, m2, o3);
    }
}

/// **The copy is made on both sides**, and the runs come to `c2` or are undefined.
#[verifier::spinoff_prover]
proof fn lemma_made(t: Tab, we: We, w: Side, inv: spec_fn(Pt) -> bool, h: Haul, x: Trip, b0: Bk, v0: Vw, p: Pt, ch1: Ch, mem: Mem, fr: EFr, ch: Ch, xs: Seq<EV>, r: (PV, PV, nat), m2: Mem, g: Went)
    requires
        picked(w, h, p, ch1, mem, fr, ch, xs), hauls(h, mem, xs) == Ok::<Mem, Er>(m2), ({ let pm = amid(p, ch, mem, fr); at(t, we, w, x.c0, b0, v0, pm) && fresh(b0, v0, pm) && holds_told(we, v0, pm.s, r.0, r.1, r.2 * h.z) }),
        v0.mem == mem, makes(mem, r.0, r.1, r.2 * h.z, h.al, m2), comes_back(t, x.c0, x.c1, x.k, 0), x.k % 16 == 0, !has_old(x.c1.cans@), !has_held(x.c1.cans@),
        !t.funs[x.c0.f as int].still, !t.funs[x.c0.f as int].keeps, x.f is Memcpy || x.f is Memmove, homes(w, t, h, x), hosted(w, t, we, inv, x),
    ensures goal(w, inv, p, g),
{
    let pm = amid(p, ch, mem, fr);
    assert(r.2 * h.z >= 0) by (nonlinear_arith);
    let (p1, n, tr, b1, v1) = lemma_cross(t, we, w, h, x, b0, v0, pm, r.0, r.1, (r.2 * h.z) as nat, m2);
    let (ch2, o3) = lemma_homed(t, we, w, inv, h, x, b1, v1, p1);
    assert(p1.c =~= crate::ef_term::mid(p.c, m2, fr));
    lemma_cut(w, h, p, ch1, mem, fr, ch, xs, m2, ch2, o3);
    match o3 {
        St::Go(c) => {
            let (q0, q1) = (Pt { ch: ch2, c, ..p }, Pt { ch: ch2, c, ..p1 });
            lemma_arrive(w, inv, q1);
            lemma_ch_refl(ch2);
            let g1 = Went { mir: true, ..g };
            assert(on(w, q0, q1, 0, n, tr)) by { reveal(adv); }
            lemma_back(w, inv, q0, q1, 0, n, tr, g1);
            lemma_haul_go(w, inv, h, p, ch2, Ok((mem, fr)), Ok(xs), c, g);
        },
        _ => { lemma_haul_ub(w, inv, h, p, ch2, Ok((mem, fr)), Ok(xs), o3, g); },
    }
}

/// **From the state in which the operands have values**, the goal is met: the copy is undefined, or it may cut a pointer in two, or both sides make it.
#[verifier::spinoff_prover]
proof fn lemma_over(t: Tab, we: We, w: Side, inv: spec_fn(Pt) -> bool, h: Haul, ns: Seq<Node>, fs: Seq<Fact>, m: MS, st: SSt, vs: Seq<SV>, x: Trip, b: Bk, v: Vw, p: Pt, ch1: Ch, mem: Mem, fr: EFr, ch: Ch, xs: Seq<EV>)
    requires picked(w, h, p, ch1, mem, fr, ch, xs), ready(t, we, w, h, ns, fs, m, st, vs, x, b, v, amid(p, ch, mem, fr), xs), whole_args(xs), hosted(w, t, we, inv, x),
    ensures goal(w, inv, p, Went { mir: true, mach: true }),
{
    let (pm, g) = (amid(p, ch, mem, fr), Went { mir: true, mach: true });
    let (b0, v0) = (next(t, x.c0, ns, x.ids, b, v, pm), v_next(v, x.ps));
    thm_arrive(t, we, w, x.c0, ns, fs, m, st, x.ids, x.ps, b, v, pm);
    assert(fresh(b0, v0, pm) && v.mem == mem) by { reveal(mir_ok); }
    thm_stand(t, we, w, x.c0, x.c1, x.k, 0, b0, v0, pm);
    let r = lemma_asked(t, we, w, h, ns, fs, m, st, vs, x, b, v, pm, xs);
    lemma_ch_trans(p.ch, ch1, ch);
    match hauls(h, mem, xs) {
        Err(e) => {
            let o3 = St::Halt(EOut::Stop(e, p.c.io));
            lemma_cut_err(w, h, p, ch1, mem, fr, ch, xs, o3);
            lemma_haul_ub(w, inv, h, p, ch, Ok((mem, fr)), Ok(xs), o3, g);
        },
        Ok(m2) => {
            if load(false, mem, r.0, r.2 * h.z, h.al) matches Ok(bs) && torn(bs, r.0, r.1) {
                if h.call is Some { lemma_never_torn(w.m, h, mem, r.0, r.1, r.2); }
                assert forall|e: EEnv| #[trigger] under(w, e, ch) implies torn_by(w.m, h, p.c, e, mem, fr, xs) by { lemma_under(w, e, ch1, ch); }
                assert(torn_all(w, h, p, ch, mem, fr, xs));
                assert(torn_at(w, p)) by { reveal(torn_at); }
                lemma_arrive(w, inv, p);
            } else {
                lemma_made(t, we, w, inv, h, x, b0, v0, p, ch1, mem, fr, ch, xs, r, m2, g);
            }
        },
    }
}

proof fn lemma_cut_err(w: Side, h: Haul, p: Pt, ch1: Ch, mem: Mem, fr: EFr, ch: Ch, xs: Seq<EV>, o3: St)
    requires picked(w, h, p, ch1, mem, fr, ch, xs), hauls(h, mem, xs) is Err,
    ensures forall|e: EEnv| #[trigger] under(w, e, ch) ==> cut_up(w, h, p, e, Ok((mem, fr)), Ok(xs), o3),
{
    assert forall|e: EEnv| #[trigger] under(w, e, ch) implies cut_up(w, h, p, e, Ok((mem, fr)), Ok(xs), o3) by { lemma_under(w, e, ch1, ch); }
}

/// The local for the result is there.
proof fn lemma_taken(h: Haul, ns: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt)
    requires has_dest(h, st), mir_ok(ns, st, b, v, p),
    ensures taken(h, p.c.mem, p.c.stk.last()),
{
    reveal(mir_ok);
    if let Some(c) = h.call {
        let i = st.frs@.len() - 1;
        let (f, k) = (p.c.stk[b.low.len() + i], c.d.local as int);
        assert(crate::ef_state::fr_ok(v, ns, b.q, st.frs@[i], f));
        assert(crate::ef_state::loc_ok(v, ns, b.q, st.frs@[i].locs@[k], f.locs[k]));
    }
}

/// The operands of the copy have values.
#[verifier::spinoff_prover]
proof fn lemma_with(t: Tab, we: We, w: Side, inv: spec_fn(Pt) -> bool, h: Haul, a2: Arena, f2: Seq<Fact>, m: MS, st1: SSt, vs: Seq<SV>, x: Trip, b: Bk, v1: Vw, p: Pt, ch1: Ch, mem: Mem, fr: EFr, ch: Ch, xs: Seq<EV>)
    requires
        hauled(w, t, h, a2.ns@, f2, m, st1, vs, x), neat(w.m, h, vs), hosted(w, t, we, inv, x), at_haul(w.m, p.c, h), mac_ok(w, t.funs[x.c0.f as int].g, a2.ns@, m, b, p), begun(t, we, x.c0.f as nat, b), knows(w, b), ch_le(p.ch, ch1),
        forall|e: EEnv| #[trigger] under(w, e, ch1) ==> stmts(w.m, e, h.bd, p.c.mem, p.c.stk.last(), h.k.statements@, h.n) == Ok::<(Mem, EFr), Er>((mem, fr)),
        crate::ef_site::opers_at(w, h.bd, three(h.cp), 3, a2.ns@, f2, st1, vs, b, v1, amid(p, ch1, mem, fr), ch, Ok(xs)),
    ensures goal(w, inv, p, Went { mir: true, mach: true }),
{
    let p1 = amid(p, ch1, mem, fr);
    assert(p1.c.stk.last() == fr && p1.c.mem == mem);
    crate::ef_site::lemma_spot_under(w, ch);
    lemma_whole(w, h, a2.ns@, vs, b, v1, mem, fr, spot(w.fx, ch, nums_of(ch)), xs);
    assert(sv_ok(v1, a2.ns@, b.q, vs[0], xs[0]));
    assert(Pt { ch, ..p1 } == amid(p, ch, mem, fr));
    assert(mac_ok(w, t.funs[x.c0.f as int].g, a2.ns@, m, b, amid(p, ch, mem, fr)));
    lemma_taken(h, a2.ns@, st1, b, v1, amid(p, ch, mem, fr));
    lemma_over(t, we, w, inv, h, a2.ns@, f2, m, st1, vs, x, b, v1, p, ch1, mem, fr, ch, xs);
}

/// From one pair at the start of the block.
#[verifier::spinoff_prover]
proof fn lemma_from(t: Tab, we: We, w: Side, inv: spec_fn(Pt) -> bool, h: Haul, a0: Arena, f0: Seq<Fact>, st: SSt, a1: Arena, f1: Seq<Fact>, st1: SSt, a2: Arena, f2: Seq<Fact>, m: MS, vs: Seq<SV>, x: Trip, b: Bk, v: Vw, p: Pt)
    requires
        stmts_go(w, h.bd, h.k.statements@, h.n, a0.ns@, f0, st, a1.ns@, f1, st1), opers_goes(w, h.bd, three(h.cp), 3, a1.ns@, f1, st1, a2.ns@, f2, vs),
        hauled(w, t, h, a2.ns@, f2, m, st1, vs, x), neat(w.m, h, vs), hosted(w, t, we, inv, x), at_haul(w.m, p.c, h), mac_ok(w, t.funs[x.c0.f as int].g, a2.ns@, m, b, p), mir_ok(a0.ns@, st, b, v, p),
        facts_ok(a0.ns@, b.q, f0), begun(t, we, x.c0.f as nat, b),
    ensures goal(w, inv, p, Went { mir: true, mach: true }),
{
    let (ss, g, k) = (h.k.statements@, Went { mir: true, mach: true }, h.n);
    let (ue, us) = (Err::<Seq<EV>, Er>(Er::Unsup), St::Halt(EOut::Stop(Er::Unsup, p.c.io)));
    lemma_knows(t, we, w, x.c0.f as nat, b);
    assert(exists|ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>| #[trigger] comes(w, ran(w, h.bd, p, ss, k), a1.ns@, f1, st1, b, p, ch1, v1, o)) by { reveal(stmts_go); }
    let (ch1, v1, o) = choose|ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>| #[trigger] comes(w, ran(w, h.bd, p, ss, k), a1.ns@, f1, st1, b, p, ch1, v1, o);
    assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies stmts(w.m, e, h.bd, p.c.mem, p.c.stk.last(), ss, k) == o by { assert(ran(w, h.bd, p, ss, k)(e) == o); }
    match o {
        Err(r) => { lemma_haul_ub(w, inv, h, p, ch1, o, ue, us, g); },
        Ok((mem, fr)) => {
            let p1 = amid(p, ch1, mem, fr);
            assert(p1.c.stk.last() == fr && p1.c.mem == mem);
            assert(exists|ch: Ch, o2: Result<Seq<EV>, Er>| #[trigger] crate::ef_site::opers_at(w, h.bd, three(h.cp), 3, a2.ns@, f2, st1, vs, b, v1, p1, ch, o2)) by { reveal(opers_goes); }
            let (ch, o2) = choose|ch: Ch, o2: Result<Seq<EV>, Er>| #[trigger] crate::ef_site::opers_at(w, h.bd, three(h.cp), 3, a2.ns@, f2, st1, vs, b, v1, p1, ch, o2);
            lemma_ch_trans(p.ch, ch1, ch);
            match o2 {
                Err(r) => {
                    assert forall|e: EEnv| #[trigger] under(w, e, ch) implies cut_up(w, h, p, e, o, o2, us) by { lemma_under(w, e, ch1, ch); }
                    lemma_haul_ub(w, inv, h, p, ch, o, o2, us, g);
                },
                Ok(xs) => {
                    lemma_with(t, we, w, inv, h, a2, f2, m, st1, vs, x, b, v1, p, ch1, mem, fr, ch, xs);
                },
            }
        },
    }
}

/// **From every pair at the start of a block that ends in a copy, the machine at `memcpy`, the runs come to the cut `c2` or to a common end**, if MIR and the machine have both moved since the cut before.
pub proof fn thm_seg_haul(t: Tab, we: We, w: Side, inv: spec_fn(Pt) -> bool, h: Haul, a0: Arena, f0: Seq<Fact>, st: SSt, a1: Arena, f1: Seq<Fact>, st1: SSt, a2: Arena, f2: Seq<Fact>, m: MS, vs: Seq<SV>, x: Trip)
    requires
        ext(a0, a2), ms_in(a0.ns@, t.funs[x.c0.f as int].g.stk, m), at_block(w, st, h.bd, h.k), copies(w.m, h),
        stmts_go(w, h.bd, h.k.statements@, h.n, a0.ns@, f0, st, a1.ns@, f1, st1), opers_goes(w, h.bd, three(h.cp), 3, a1.ns@, f1, st1, a2.ns@, f2, vs),
        hauled(w, t, h, a2.ns@, f2, m, st1, vs, x), neat(w.m, h, vs), hosted(w, t, we, inv, x),
    ensures seg(w, inv, |b: Bk| begun(t, we, x.c0.f as nat, b), t.funs[x.c0.f as int].g, a0.ns@, f0, m, st, Went { mir: true, mach: true }),
{
    let gl = t.funs[x.c0.f as int].g;
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mac_ok(w, gl, a0.ns@, m, b, p) && #[trigger] mir_ok(a0.ns@, st, b, v, p) && facts_ok(a0.ns@, b.q, f0) && begun(t, we, x.c0.f as nat, b) implies goal(w, inv, p, Went { mir: true, mach: true }) by {
        assert(at_haul(w.m, p.c, h)) by { reveal(mir_ok); assert(crate::ef_state::fr_ok(v, a0.ns@, b.q, st.frs@[st.frs@.len() - 1], p.c.stk[b.low.len() + (st.frs@.len() - 1)])); }
        lemma_mac_ext(w, gl, a0, a2, m, b, p);
        lemma_from(t, we, w, inv, h, a0, f0, st, a1, f1, st1, a2, f2, m, vs, x, b, v, p);
    }
    reveal(seg);
}

} // verus!

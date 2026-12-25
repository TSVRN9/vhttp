//! **The ends of a block that make no call, on terms** (docs/x86/calls.md §2.1 and §2.3, stage E4): `Goto`, `SwitchInt`, `Assert`, `Unreachable` and `Abort` have the
//! claim of a terminator (`ef_way::term_goes`), given that of the operand (`oper_goes`, stage E3).
use crate::ef_branch::*;
use crate::ef_callee::*;
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
use crate::ef_rv::{bytes_of, int_of};
#[cfg(verus_keep_ghost)]
use crate::ef_rv::num_ok;
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_state::*;
use crate::ef_term::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::*;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
use crate::tv_mem::Wr;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::mir::{Body, NonDivergingIntrinsic, Operand, StatementKind, TerminatorKind};
use ctmir::mir::SwitchTargets;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::oper;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{at, stmt, term};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::int_val;
use vstd::prelude::*;

verus! {

// ---- an operand ----

/// What operand `d` comes to from `p` under the choices `ch1`, which may settle more numbers: undefined behaviour, or the value that `sv` describes.
pub open spec fn oper_at(w: Side, bd: Body, d: Operand, n1: Seq<Node>, f1: Seq<Fact>, st: SSt, sv: SV, b: Bk, v: Vw, p: Pt, ch1: Ch, o: Result<EV, Er>) -> bool {
    &&& ch_le(p.ch, ch1) && forall|e: EEnv| #[trigger] under(w, e, ch1) ==> oper(w.m, e, bd, p.c.mem, p.c.stk.last(), d) == o
    &&& match o { Ok(x) => facts_ok(n1, b.q, f1) && mir_ok(n1, st, b, v, Pt { ch: ch1, ..p }) && sv_ok(v, n1, b.q, sv, x), Err(r) => r is Ub }
}

/// **An operand on terms.** It changes no memory; a valid value may give new facts.
#[verifier::opaque]
pub open spec fn oper_goes(w: Side, bd: Body, d: Operand, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, sv: SV) -> bool {
    forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) ==> exists|ch1: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, d, n1, f1, st, sv, b, v, p, ch1, o)
}

// ---- a copy of a state ----

pub open spec fn fr_like(a: SFr, b: SFr) -> bool { b.inst == a.inst && b.bb == a.bb && b.locs@ == a.locs@ && b.out == a.out && b.dest == a.dest && b.next == a.next }

pub open spec fn ob_like(a: Ob, b: Ob) -> bool { b.cs@ == a.cs@ && b.live == a.live && b.al == a.al && b.pos == a.pos }

/// `b` says what `a` says.
pub open spec fn st_like(a: SSt, b: SSt) -> bool {
    &&& b.log@ == a.log@ && b.mark == a.mark && b.frs@.len() == a.frs@.len() && b.obs@.len() == a.obs@.len()
    &&& forall|i: int| 0 <= i < a.frs@.len() ==> fr_like(a.frs@[i], #[trigger] b.frs@[i])
    &&& forall|i: int| 0 <= i < a.obs@.len() ==> ob_like(a.obs@[i], #[trigger] b.obs@[i])
}

fn fr_copy(f: &SFr) -> (r: SFr)
    ensures fr_like(*f, r),
{
    let locs = f.locs.clone();
    assert(locs@ =~= f.locs@);
    SFr { inst: f.inst, bb: f.bb, locs, out: f.out, dest: f.dest, next: f.next }
}

pub fn st_copy(st: &SSt) -> (r: SSt)
    ensures st_like(*st, r),
{
    let mut frs: Vec<SFr> = Vec::new();
    let mut i: usize = 0;
    while i < st.frs.len()
        invariant i <= st.frs@.len(), frs@.len() == i, forall|j: int| 0 <= j < i ==> fr_like(st.frs@[j], #[trigger] frs@[j]),
        decreases st.frs.len() - i,
    {
        frs.push(fr_copy(&st.frs[i]));
        i += 1;
    }
    let mut obs: Vec<Ob> = Vec::new();
    let mut i: usize = 0;
    while i < st.obs.len()
        invariant i <= st.obs@.len(), obs@.len() == i, forall|j: int| 0 <= j < i ==> ob_like(st.obs@[j], #[trigger] obs@[j]),
        decreases st.obs.len() - i,
    {
        let cs = st.obs[i].cs.clone();
        assert(cs@ =~= st.obs@[i as int].cs@);
        obs.push(Ob { cs, live: st.obs[i].live, al: st.obs[i].al, pos: st.obs[i].pos });
        i += 1;
    }
    let log = st.log.clone();
    assert(log@ =~= st.log@);
    SSt { frs, obs, log, mark: st.mark, hint: st.hint.clone() }
}

pub proof fn lemma_like(x: Cx, ns: Seq<Node>, q: Rho, a: SSt, b: SSt, c: Cfg)
    requires st_like(a, b), st_ok(x, ns, q, a, c),
    ensures st_ok(x, ns, q, b, c),
{
    assert forall|i: int| 0 <= i < b.frs@.len() implies fr_ok(x.v, ns, q, #[trigger] b.frs@[i], c.stk[x.low.len() + i]) by { assert(fr_ok(x.v, ns, q, a.frs@[i], c.stk[x.low.len() + i])); }
}

/// The relation says of a copy of the state what it says of the state.
pub proof fn lemma_mir_like(ns: Seq<Node>, st: SSt, z: SSt, b: Bk, v: Vw, p: Pt)
    requires st_like(st, z), mir_ok(ns, st, b, v, p),
    ensures mir_ok(ns, z, b, v, p),
{
    hide(st_ok);
    lemma_like(cx_of(b, v), ns, b.q, st, z, p.c);
    assert(told_own(v, p.ch.nu, ns, b.q, z.obs@)) by {
        assert forall|i: int| 0 <= i < z.obs@.len() implies ((#[trigger] z.obs@[i]).live ==> st.obs@[i].live && z.obs@[i].cs@ == st.obs@[i].cs@) by { assert(ob_like(st.obs@[i], z.obs@[i])); }
        crate::ef_told::lemma_own_less(v, v, p.ch.nu, ns, b.q, st.obs@, z.obs@);
    }
}

pub proof fn lemma_like_in(ns: Seq<Node>, a: SSt, b: SSt)
    requires st_like(a, b), st_in(ns, a),
    ensures st_in(ns, b),
{
    assert forall|i: int| 0 <= i < b.frs@.len() implies fr_in(ns, #[trigger] b.frs@[i]) by { assert(fr_in(ns, a.frs@[i])); }
    assert forall|i: int| 0 <= i < b.obs@.len() implies cks_in(ns, (#[trigger] b.obs@[i]).cs@) by { assert(cks_in(ns, a.obs@[i].cs@)); }
}

proof fn lemma_told_like(v: Vw, nu: Map<(Mem, PV), Seq<u8>>, ns: Seq<Node>, q: Rho, st: SSt, z: SSt)
    requires st_like(st, z), told_own(v, nu, ns, q, st.obs@),
    ensures told_own(v, nu, ns, q, z.obs@),
{
    assert forall|i: int| 0 <= i < z.obs@.len() implies ((#[trigger] z.obs@[i]).live ==> st.obs@[i].live && z.obs@[i].cs@ == st.obs@[i].cs@) by { assert(ob_like(st.obs@[i], z.obs@[i])); }
    crate::ef_told::lemma_own_less(v, v, nu, ns, q, st.obs@, z.obs@);
}

// ---- the ways ----

pub open spec fn mws_in(ns: Seq<Node>, ws: Seq<Mw>) -> bool { forall|j: int| 0 <= j < ws.len() ==> facts_in(ns, (#[trigger] ws[j]).facts@) && st_in(ns, ws[j].st) }

/// `y` is the state `st` at the block of `r`, with its facts beside `fs`.
pub open spec fn way_is(fs: Seq<Fact>, st: SSt, r: Br, y: Mw) -> bool { y.facts@ == fs + r.facts@ && exists|z: SSt| #[trigger] st_like(st, z) && jumped(z, r.to, y.st) }

pub open spec fn ways_are(fs: Seq<Fact>, st: SSt, rs: Seq<Br>, ws: Seq<Mw>) -> bool { ws.len() == rs.len() && forall|j: int| 0 <= j < rs.len() ==> way_is(fs, st, #[trigger] rs[j], ws[j]) }

pub fn ways(a: &Arena, fs: &Vec<Fact>, st: &SSt, rs: &Vec<Br>) -> (o: Option<Vec<Mw>>)
    requires facts_in(a.ns@, fs@), st_in(a.ns@, *st), brs_in(a.ns@, rs@),
    ensures o matches Some(ws) ==> ways_are(fs@, *st, rs@, ws@) && mws_in(a.ns@, ws@),
{
    let mut ws: Vec<Mw> = Vec::new();
    let mut i: usize = 0;
    while i < rs.len()
        invariant
            i <= rs@.len(), ws@.len() == i, facts_in(a.ns@, fs@), st_in(a.ns@, *st), brs_in(a.ns@, rs@), mws_in(a.ns@, ws@),
            forall|j: int| 0 <= j < i ==> way_is(fs@, *st, #[trigger] rs@[j], ws@[j]),
        decreases rs.len() - i,
    {
        let z = st_copy(st);
        let ghost z0 = z;
        proof { lemma_like_in(a.ns@, *st, z); }
        let s1 = match jump(z, rs[i].to) { Some(s1) => s1, None => return None };
        let mut facts = crate::tv_seg::facts_clone(fs);
        let mut g = crate::tv_seg::facts_clone(&rs[i].facts);
        facts.append(&mut g);
        proof {
            assert(facts_in(a.ns@, facts@)) by {
                assert(facts_in(a.ns@, rs@[i as int].facts@));
                assert forall|k: int| 0 <= k < facts@.len() implies (#[trigger] facts@[k]).t < a.ns@.len() by { if k < fs@.len() { assert(facts@[k] == fs@[k]); } else { assert(facts@[k] == rs@[i as int].facts@[k - fs@.len()]); } }
            }
            assert(st_in(a.ns@, s1)) by {
                assert forall|k: int| 0 <= k < s1.frs@.len() implies fr_in(a.ns@, #[trigger] s1.frs@[k]) by { assert(fr_in(a.ns@, z0.frs@[k])); }
            }
        }
        ws.push(Mw { facts, st: s1 });
        proof { assert(way_is(fs@, *st, rs@[i as int], ws@[i as int])) by { assert(st_like(*st, z0)); } }
        i += 1;
    }
    Some(ws)
}

/// **The run goes on at block `k`** by a way that is open and leads there.
pub proof fn lemma_way(w: Side, n: Seq<Node>, f1: Seq<Fact>, st: SSt, rs: Seq<Br>, ws: Seq<Mw>, b: Bk, v: Vw, p: Pt, ch1: Ch, k: nat)
    requires ways_are(f1, st, rs, ws), facts_ok(n, b.q, f1), mir_ok(n, st, b, v, Pt { ch: ch1, ..p }), open_to(n, b.q, rs, k),
    ensures at(p.c, p.c.mem, p.c.stk.last(), k) matches St::Go(c1) && exists|j: int, v1: Vw| #[trigger] took_at(w, n, ws, j, b, p, ch1, c1, v1),
{
    hide(st_ok);
    let c1 = at(p.c, p.c.mem, p.c.stk.last(), k)->Go_0;
    let j = choose|j: int| 0 <= j < rs.len() && facts_ok(n, b.q, (#[trigger] rs[j]).facts@) && rs[j].to == k;
    assert(way_is(f1, st, rs[j], ws[j]));
    let z = choose|z: SSt| #[trigger] st_like(st, z) && jumped(z, rs[j].to, ws[j].st);
    lemma_like(cx_of(b, v), n, b.q, st, z, p.c);
    lemma_told_like(v, ch1.nu, n, b.q, st, z);
    thm_jumped(cx_of(b, v), n, b.q, z, ws[j].st, rs[j].to, p.c);
    assert(facts_ok(n, b.q, ws[j].facts@)) by {
        let (fs, g) = (ws[j].facts@, rs[j].facts@);
        assert forall|i: int| 0 <= i < fs.len() implies val(n, b.q, (#[trigger] fs[i]).t) == fs[i].v by { if i < f1.len() { assert(fs[i] == f1[i]); } else { assert(fs[i] == g[i - f1.len()]); } }
    }
    lemma_low(n, st, b, v, Pt { ch: ch1, ..p }, c1, k);
    lemma_mir_like(n, st, z, b, v, Pt { ch: ch1, ..p });
    assert(ws[j].st.obs@ == z.obs@);
    assert(took(w, n, ws[j], b, p, ch1, c1, v));
    assert(took_at(w, n, ws, j, b, p, ch1, c1, v));
}

/// A jump leaves the lowest activation's end as it is.
proof fn lemma_low(n: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt, c1: Cfg, k: nat)
    requires mir_ok(n, st, b, v, p), p.c.stk.len() > 0, c1.stk == p.c.stk.update(p.c.stk.len() - 1, EFr { bb: k, ..p.c.stk.last() }),
    ensures b.low.len() < c1.stk.len(), (c1.stk[b.low.len() as int].dest, c1.stk[b.low.len() as int].next) == b.back,
{
}

// ---- the terminators ----

/// The ways of a `SwitchInt` whose operand is `sv`.
pub fn end_switch(a: &mut Arena, fs: &Vec<Fact>, st: &SSt, sv: &SV, tg: &SwitchTargets) -> (o: Option<Vec<Mw>>)
    requires old(a).wf(), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st), cks_in(old(a).ns@, sv.cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        o matches Some(ws) ==> mws_in(final(a).ns@, ws@) && forall|w: Side, bd: Body, d: Operand, n0: Seq<Node>, f0: Seq<Fact>|
            #[trigger] oper_goes(w, bd, d, n0, f0, *st, old(a).ns@, fs@, *sv) ==> term_goes(w, bd, TerminatorKind::SwitchInt { discr: d, targets: *tg }, n0, f0, *st, final(a).ns@, ws@, false),
{
    let ghost a0 = *a;
    let n = match bytes_of(&sv.cs) { Some(n) => n, None => return None };
    let t = match number(a, &sv.cs, n) { Some(t) => t, None => return None };
    let ghost a1 = *a;
    let rs = switch(a, t, tg);
    proof {
        lemma_ext_trans(a0, a1, *a);
        lemma_facts_ext(a0, *a, fs@);
        lemma_st_ext(a0, *a, arbitrary(), arbitrary(), *st, arbitrary());
    }
    let ws = match ways(a, fs, st, &rs) { Some(ws) => ws, None => return None };
    proof {
        assert forall|w: Side, bd: Body, d: Operand, n0: Seq<Node>, f0: Seq<Fact>| #[trigger] oper_goes(w, bd, d, n0, f0, *st, a0.ns@, fs@, *sv) implies
            term_goes(w, bd, TerminatorKind::SwitchInt { discr: d, targets: *tg }, n0, f0, *st, a.ns@, ws@, false) by {
            assert(num_of(a0.ns@, a.ns@, *sv, t)) by {
                assert forall|v: Vw, q: Rho, x: EV| #[trigger] sv_ok(v, a0.ns@, q, *sv, x) implies numbered(a.ns@, q, t, x) by { lemma_ext_val(a1, *a, q, t); }
            }
            thm_end_switch(w, bd, d, *tg, n0, f0, *st, a0, fs@, *sv, *a, t, rs@, ws@);
        }
    }
    Some(ws)
}

/// `t` is the number in `sv`'s bytes.
pub open spec fn num_of(n1: Seq<Node>, n2: Seq<Node>, sv: SV, t: usize) -> bool { forall|v: Vw, q: Rho, x: EV| #[trigger] sv_ok(v, n1, q, sv, x) ==> numbered(n2, q, t, x) }

/// **`SwitchInt`.**
pub proof fn thm_end_switch(w: Side, bd: Body, d: Operand, tg: SwitchTargets, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, a1: Arena, f1: Seq<Fact>, sv: SV, a2: Arena, t: usize, rs: Seq<Br>, ws: Seq<Mw>)
    requires
        ext(a1, a2), facts_in(a1.ns@, f1), st_in(a1.ns@, st), oper_goes(w, bd, d, n0, f0, st, a1.ns@, f1, sv), num_of(a1.ns@, a2.ns@, sv, t),
        switched(a2.ns@, t, tg, rs), ways_are(f1, st, rs, ws),
    ensures term_goes(w, bd, TerminatorKind::SwitchInt { discr: d, targets: tg }, n0, f0, st, a2.ns@, ws, false),
{
    hide(mir_ok);
    hide(term);
    let k = TerminatorKind::SwitchInt { discr: d, targets: tg };
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|ch1: Ch, o: St| #[trigger] leaves(w, bd, k, a2.ns@, ws, false, b, p, ch1, o) by {
        reveal(oper_goes);
        let (ch1, o) = choose|ch1: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, d, a1.ns@, f1, st, sv, b, v, p, ch1, o);
        lemma_switch_at(w, bd, d, tg, st, a1, f1, sv, a2, t, rs, ws, b, v, p, ch1, o);
    }
    reveal(term_goes);
}

proof fn lemma_switch_at(w: Side, bd: Body, d: Operand, tg: SwitchTargets, st: SSt, a1: Arena, f1: Seq<Fact>, sv: SV, a2: Arena, t: usize, rs: Seq<Br>, ws: Seq<Mw>, b: Bk, v: Vw, p: Pt, ch1: Ch, o: Result<EV, Er>)
    requires
        ext(a1, a2), facts_in(a1.ns@, f1), st_in(a1.ns@, st), oper_at(w, bd, d, a1.ns@, f1, st, sv, b, v, p, ch1, o), num_of(a1.ns@, a2.ns@, sv, t),
        switched(a2.ns@, t, tg, rs), ways_are(f1, st, rs, ws),
    ensures exists|c: Ch, r: St| #[trigger] leaves(w, bd, TerminatorKind::SwitchInt { discr: d, targets: tg }, a2.ns@, ws, false, b, p, c, r),
{
    hide(mir_ok);
    hide(term);
    let k = TerminatorKind::SwitchInt { discr: d, targets: tg };
    let fr = p.c.stk.last();
    let r = match o {
        Ok(x) => match dec(x.bs) { Some(y) => at(p.c, p.c.mem, fr, ctmir::sem_eff_run::pick(tg, y as u128)), None => ctmir::sem_eff_run::stop(p.c, Er::Ub(Uk::Invalid)) },
        Err(e) => ctmir::sem_eff_run::stop(p.c, e),
    };
    assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies term(w.m, e, p.c, bd, p.c.mem, fr, k) == r by {
        match o {
            Ok(x) => { assert(numbered(a2.ns@, b.q, t, x)); ctmir::sem_eff_jump::lemma_switch(w.m, e, p.c, bd, p.c.mem, fr, d, tg, x); },
            Err(z) => { ctmir::sem_eff_jump::lemma_switch_err(w.m, e, p.c, bd, p.c.mem, fr, k, d, z); },
        }
    }
    if let Ok(x) = o {
        assert(numbered(a2.ns@, b.q, t, x));
        if let Some(y) = dec(x.bs) {
            let to = ctmir::sem_eff_run::pick(tg, val(a2.ns@, b.q, t) as u128);
            lemma_facts_ext(a1, a2, f1);
            lemma_mir_ext(a1, a2, st, b, v, Pt { ch: ch1, ..p });
            assert(open_to(a2.ns@, b.q, rs, to));
            lemma_way(w, a2.ns@, f1, st, rs, ws, b, v, p, ch1, to);
        }
    }
    assert(leaves(w, bd, k, a2.ns@, ws, false, b, p, ch1, r));
}

/// The ways are open wherever the operand is as the assertion expects it, and if it need not be, the end may be a panic.
pub open spec fn assert_ways(n: Seq<Node>, f1: Seq<Fact>, t: usize, expected: bool, to: usize, rs: Seq<Br>, die: bool) -> bool {
    forall|q: Rho| #[trigger] facts_ok(n, q, f1) ==> if held(n, q, t, expected) { open_to(n, q, rs, to as nat) } else { die }
}

/// That the assertion does not hold is refuted by the facts: `ef_iv` carries intervals through them, `ef_void` puts each to the others.
fn holds_so(a: &mut Arena, fs: &Vec<Fact>, t: usize, expected: bool) -> (r: bool)
    requires old(a).wf(), old(a).has(t), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, fs@) ==> held(old(a).ns@, q, t, expected),
{
    let ghost a0 = *a;
    let f = asserted(a, t, !expected);
    let mut g = crate::tv_seg::facts_clone(fs);
    proof { lemma_facts_ext(a0, *a, fs@); }
    let ghost g0 = g@;
    g.push(f);
    let r = crate::ef_iv::refute(a, &g, 40) || crate::ef_void::void_x(a, &g);
    proof {
        if r {
            assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies held(a0.ns@, q, t, expected) by {
                assert(facts_ok(a.ns@, q, g0));
                lemma_ext_val(a0, *a, q, t);
                if !held(a0.ns@, q, t, expected) {
                    assert(held(a.ns@, q, t, !expected));
                    assert forall|i: int| 0 <= i < g@.len() implies val(a.ns@, q, (#[trigger] g@[i]).t) == g@[i].v by { if i < g0.len() { assert(g@[i] == g0[i]); } }
                    assert(facts_ok(a.ns@, q, g@));
                }
            }
        }
    }
    r
}

/// The way of an `Assert` whose operand is `sv`, and whether it may panic. Where the facts decide the operand there is no way, or no panic.
pub fn end_assert(a: &mut Arena, fs: &Vec<Fact>, st: &SSt, sv: &SV, expected: bool, to: usize) -> (o: Option<(Vec<Mw>, bool)>)
    requires old(a).wf(), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st), cks_in(old(a).ns@, sv.cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        o matches Some((ws, die)) ==> mws_in(final(a).ns@, ws@) && forall|w: Side, bd: Body, k: TerminatorKind, d: Operand, n0: Seq<Node>, f0: Seq<Fact>|
            #[trigger] oper_goes(w, bd, d, n0, f0, *st, old(a).ns@, fs@, *sv) && is_assert(k, d, expected, to) ==> #[trigger] term_goes(w, bd, k, n0, f0, *st, final(a).ns@, ws@, die),
{
    let ghost a0 = *a;
    let n = match bytes_of(&sv.cs) { Some(n) => n, None => return None };
    let t = match number(a, &sv.cs, n) { Some(t) => t, None => return None };
    let ghost a1 = *a;
    let f = asserted(a, t, expected);
    let ghost a2 = *a;
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_facts_ext(a0, a2, fs@);
    }
    let g = crate::tv_case::decide(a, fs, f.t);
    proof {
        lemma_ext_trans(a0, a2, *a);
        lemma_ext_trans(a1, a2, *a);
        lemma_facts_ext(a0, *a, fs@);
        lemma_st_ext(a0, *a, arbitrary(), arbitrary(), *st, arbitrary());
    }
    let mut rs: Vec<Br> = Vec::new();
    let mut die = true;
    if let Some(x) = g { if x == f.v { die = false; } }
    let ghost a3 = *a;
    if die && holds_so(a, fs, t, expected) { die = false; }
    proof {
        lemma_ext_trans(a0, a3, *a);
        lemma_ext_trans(a1, a3, *a);
        lemma_ext_trans(a2, a3, *a);
        lemma_facts_ext(a0, *a, fs@);
        lemma_facts_ext(a3, *a, fs@);
        lemma_st_ext(a0, *a, arbitrary(), arbitrary(), *st, arbitrary());
    }
    let never = match g { Some(x) => x != f.v, None => false };
    if !never {
        let mut facts: Vec<Fact> = Vec::new();
        facts.push(f);
        rs.push(Br { facts, to });
    }
    let ws = match ways(a, fs, st, &rs) { Some(ws) => ws, None => return None };
    proof {
        assert(assert_ways(a.ns@, fs@, t, expected, to, rs@, die)) by {
            assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies if held(a.ns@, q, t, expected) { open_to(a.ns@, q, rs@, to as nat) } else { die } by {
                lemma_ext_val(a2, *a, q, f.t);
                lemma_ext_val(a2, *a, q, t);
                lemma_ext_val(a3, *a, q, f.t);
                lemma_ext_val(a3, *a, q, t);
                assert(facts_ok(a3.ns@, q, fs@));
                assert((val(a2.ns@, q, f.t) == f.v) == held(a2.ns@, q, t, expected));
                assert(facts_ok(a2.ns@, q, fs@));
                if held(a.ns@, q, t, expected) {
                    assert(!never);
                    assert(facts_ok(a.ns@, q, rs@[0].facts@));
                }
            }
        }
        assert(num_of(a0.ns@, a.ns@, *sv, t)) by {
            assert forall|v: Vw, q: Rho, x: EV| #[trigger] sv_ok(v, a0.ns@, q, *sv, x) implies numbered(a.ns@, q, t, x) by { lemma_ext_val(a1, *a, q, t); }
        }
        assert forall|w: Side, bd: Body, k: TerminatorKind, d: Operand, n0: Seq<Node>, f0: Seq<Fact>|
            #[trigger] oper_goes(w, bd, d, n0, f0, *st, a0.ns@, fs@, *sv) && is_assert(k, d, expected, to) implies #[trigger] term_goes(w, bd, k, n0, f0, *st, a.ns@, ws@, die) by {
            thm_end_assert(w, bd, k, d, expected, to, n0, f0, *st, a0, fs@, *sv, *a, t, rs@, ws@, die);
        }
    }
    Some((ws, die))
}

pub open spec fn is_assert(k: TerminatorKind, d: Operand, expected: bool, to: usize) -> bool { k matches TerminatorKind::Assert { cond, expected: y, target: z, .. } && cond == d && y == expected && z == to }

/// **`Assert`.**
pub proof fn thm_end_assert(w: Side, bd: Body, k: TerminatorKind, d: Operand, expected: bool, to: usize, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, a1: Arena, f1: Seq<Fact>, sv: SV, a2: Arena, t: usize, rs: Seq<Br>, ws: Seq<Mw>, die: bool)
    requires
        ext(a1, a2), facts_in(a1.ns@, f1), st_in(a1.ns@, st), oper_goes(w, bd, d, n0, f0, st, a1.ns@, f1, sv), num_of(a1.ns@, a2.ns@, sv, t),
        is_assert(k, d, expected, to), assert_ways(a2.ns@, f1, t, expected, to, rs, die), ways_are(f1, st, rs, ws),
    ensures term_goes(w, bd, k, n0, f0, st, a2.ns@, ws, die),
{
    hide(mir_ok);
    hide(term);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|ch1: Ch, o: St| #[trigger] leaves(w, bd, k, a2.ns@, ws, die, b, p, ch1, o) by {
        reveal(oper_goes);
        let (ch1, o) = choose|ch1: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, d, a1.ns@, f1, st, sv, b, v, p, ch1, o);
        lemma_assert_at(w, bd, k, d, expected, to, st, a1, f1, sv, a2, t, rs, ws, die, b, v, p, ch1, o);
    }
    reveal(term_goes);
}

proof fn lemma_assert_at(w: Side, bd: Body, k: TerminatorKind, d: Operand, expected: bool, to: usize, st: SSt, a1: Arena, f1: Seq<Fact>, sv: SV, a2: Arena, t: usize, rs: Seq<Br>, ws: Seq<Mw>, die: bool, b: Bk, v: Vw, p: Pt, ch1: Ch, o: Result<EV, Er>)
    requires
        ext(a1, a2), facts_in(a1.ns@, f1), st_in(a1.ns@, st), oper_at(w, bd, d, a1.ns@, f1, st, sv, b, v, p, ch1, o), num_of(a1.ns@, a2.ns@, sv, t),
        is_assert(k, d, expected, to), assert_ways(a2.ns@, f1, t, expected, to, rs, die), ways_are(f1, st, rs, ws),
    ensures exists|c: Ch, r: St| #[trigger] leaves(w, bd, k, a2.ns@, ws, die, b, p, c, r),
{
    hide(mir_ok);
    hide(term);
    let fr = p.c.stk.last();
    let r = match o {
        Ok(x) => match dec(x.bs) { Some(y) => if (y as u128 != 0) == expected { at(p.c, p.c.mem, fr, to as nat) } else { ctmir::sem_eff_run::stop(p.c, Er::Panic) }, None => ctmir::sem_eff_run::stop(p.c, Er::Ub(Uk::Invalid)) },
        Err(e) => ctmir::sem_eff_run::stop(p.c, e),
    };
    assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies term(w.m, e, p.c, bd, p.c.mem, fr, k) == r by {
        match o {
            Ok(x) => { assert(numbered(a2.ns@, b.q, t, x)); ctmir::sem_eff_jump::lemma_assert(w.m, e, p.c, bd, p.c.mem, fr, k, d, x, expected, to); },
            Err(z) => { ctmir::sem_eff_jump::lemma_switch_err(w.m, e, p.c, bd, p.c.mem, fr, k, d, z); },
        }
    }
    if let Ok(x) = o {
        assert(numbered(a2.ns@, b.q, t, x));
        lemma_facts_ext(a1, a2, f1);
        assert(facts_ok(a1.ns@, b.q, f1));
        assert(facts_ok(a2.ns@, b.q, f1));
        assert(if held(a2.ns@, b.q, t, expected) { open_to(a2.ns@, b.q, rs, to as nat) } else { die });
        if let Some(y) = dec(x.bs) {
            assert(held(a2.ns@, b.q, t, expected) == ((y as u128 != 0) == expected));
            if held(a2.ns@, b.q, t, expected) {
                lemma_mir_ext(a1, a2, st, b, v, Pt { ch: ch1, ..p });
                lemma_way(w, a2.ns@, f1, st, rs, ws, b, v, p, ch1, to as nat);
            }
        }
    }
    assert(leaves(w, bd, k, a2.ns@, ws, die, b, p, ch1, r));
}

/// The way of a `Goto`.
pub fn end_goto(a: &Arena, fs: &Vec<Fact>, st: &SSt, to: usize) -> (o: Option<Vec<Mw>>)
    requires facts_in(a.ns@, fs@), st_in(a.ns@, *st),
    ensures o matches Some(ws) ==> mws_in(a.ns@, ws@) && forall|w: Side, bd: Body| #[trigger] term_goes(w, bd, TerminatorKind::Goto { target: to }, a.ns@, fs@, *st, a.ns@, ws@, false),
{
    let rs = straight(to);
    let ws = match ways(a, fs, st, &rs) { Some(ws) => ws, None => return None };
    proof { assert forall|w: Side, bd: Body| #[trigger] term_goes(w, bd, TerminatorKind::Goto { target: to }, a.ns@, fs@, *st, a.ns@, ws@, false) by { thm_end_goto(w, bd, to, a.ns@, fs@, *st, rs@, ws@); } }
    Some(ws)
}

/// **`Goto`.**
pub proof fn thm_end_goto(w: Side, bd: Body, to: usize, n: Seq<Node>, fs: Seq<Fact>, st: SSt, rs: Seq<Br>, ws: Seq<Mw>)
    requires forall|q: Rho| #[trigger] open_to(n, q, rs, to as nat), ways_are(fs, st, rs, ws),
    ensures term_goes(w, bd, TerminatorKind::Goto { target: to }, n, fs, st, n, ws, false),
{
    let k = TerminatorKind::Goto { target: to };
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n, st, b, v, p) && facts_ok(n, b.q, fs) && knows(w, b) implies exists|ch1: Ch, o: St| #[trigger] leaves(w, bd, k, n, ws, false, b, p, ch1, o) by {
        lemma_ch_refl(p.ch);
        assert(open_to(n, b.q, rs, to as nat));
        lemma_way(w, n, fs, st, rs, ws, b, v, p, p.ch, to as nat);
        assert(leaves(w, bd, k, n, ws, false, b, p, p.ch, at(p.c, p.c.mem, p.c.stk.last(), to as nat)));
    }
    reveal(term_goes);
}

/// **`Unreachable`** is undefined, **`Abort`** a panic.
pub proof fn thm_end_none(w: Side, bd: Body, k: TerminatorKind, n: Seq<Node>, fs: Seq<Fact>, st: SSt)
    requires k is Unreachable || k is Abort,
    ensures term_goes(w, bd, k, n, fs, st, n, seq![], k is Abort),
{
    hide(mir_ok);
    hide(term);
    let r = if k is Abort { Er::Panic } else { Er::Ub(Uk::Unreachable) };
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n, st, b, v, p) && facts_ok(n, b.q, fs) && knows(w, b) implies exists|ch1: Ch, o: St| #[trigger] leaves(w, bd, k, n, seq![], k is Abort, b, p, ch1, o) by {
        lemma_ch_refl(p.ch);
        assert forall|e: EEnv| #[trigger] under(w, e, p.ch) implies term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k) == ctmir::sem_eff_run::stop(p.c, r) by { ctmir::sem_eff_jump::lemma_none(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k); }
        assert(leaves(w, bd, k, n, seq![], k is Abort, b, p, p.ch, ctmir::sem_eff_run::stop(p.c, r)));
    }
    reveal(term_goes);
}

// ---- statements that write nothing ----

/// A statement that does nothing leaves the state as it is.
pub proof fn thm_st_idle(w: Side, bd: Body, k: StatementKind, n: Seq<Node>, fs: Seq<Fact>, st: SSt)
    requires ctmir::sem_eff_jump::idle(k),
    ensures stmt_goes(w, bd, k, n, fs, st, n, fs, st),
{
    hide(mir_ok);
    hide(stmt);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n, st, b, v, p) && facts_ok(n, b.q, fs) && knows(w, b) implies exists|ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>|
        #[trigger] comes(w, did(w, bd, p, k), n, fs, st, b, p, ch1, v1, o) by {
        lemma_ch_refl(p.ch);
        lemma_same_at(n, st, b, v, p);
        assert forall|e: EEnv| #[trigger] under(w, e, p.ch) implies did(w, bd, p, k)(e) == Ok::<(Mem, EFr), Er>((p.c.mem, p.c.stk.last())) by { ctmir::sem_eff_jump::lemma_idle(w.m, e, bd, p.c.mem, p.c.stk.last(), k); }
        assert(comes(w, did(w, bd, p, k), n, fs, st, b, p, p.ch, v, Ok((p.c.mem, p.c.stk.last()))));
    }
    reveal(stmt_goes);
}

/// The point as it is, with other choices maybe.
proof fn lemma_same_at(n: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt)
    requires mir_ok(n, st, b, v, p),
    ensures forall|ch: Ch| #[trigger] amid(p, ch, p.c.mem, p.c.stk.last()) == (Pt { ch, ..p }),
{
    hide(st_ok);
    assert(p.c.stk.update(p.c.stk.len() - 1, p.c.stk.last()) =~= p.c.stk);
}

/// `Assume` of an operand `sv`: the fact that its number is 1.
pub fn st_hint(a: &mut Arena, fs: &Vec<Fact>, st: &SSt, sv: &SV) -> (o: Option<Vec<Fact>>)
    requires old(a).wf(), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st), cks_in(old(a).ns@, sv.cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        o matches Some(gs) ==> facts_in(final(a).ns@, gs@) && forall|w: Side, bd: Body, d: Operand, n0: Seq<Node>, f0: Seq<Fact>| #[trigger] oper_goes(w, bd, d, n0, f0, *st, old(a).ns@, fs@, *sv) ==>
            stmt_goes(w, bd, StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(d)), n0, f0, *st, final(a).ns@, gs@, *st),
{
    let ghost a0 = *a;
    let t = match int_of(a, &sv.cs) { Some(t) => t, None => return None };
    let mut gs = crate::tv_seg::facts_clone(fs);
    gs.push(Fact { t, v: 1 });
    proof {
        lemma_facts_ext(a0, *a, fs@);
        assert(gs@ =~= fs@.push(Fact { t, v: 1 }));
        assert(int_is(a0.ns@, a.ns@, *sv, t));
        assert forall|w: Side, bd: Body, d: Operand, n0: Seq<Node>, f0: Seq<Fact>| #[trigger] oper_goes(w, bd, d, n0, f0, *st, a0.ns@, fs@, *sv) implies
            stmt_goes(w, bd, StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(d)), n0, f0, *st, a.ns@, gs@, *st) by { thm_st_hint(w, bd, d, n0, f0, *st, a0, fs@, *sv, *a, t); }
    }
    Some(gs)
}

/// `t` is the integer that the bytes of `sv` hold.
pub open spec fn int_is(n1: Seq<Node>, n2: Seq<Node>, sv: SV, t: usize) -> bool { forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, n1, q, sv.cs@, bs) ==> num_ok(int_val(bs), val(n2, q, t)) }

/// **`Assume`.**
pub proof fn thm_st_hint(w: Side, bd: Body, d: Operand, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, a1: Arena, f1: Seq<Fact>, sv: SV, a2: Arena, t: usize)
    requires ext(a1, a2), facts_in(a1.ns@, f1), st_in(a1.ns@, st), oper_goes(w, bd, d, n0, f0, st, a1.ns@, f1, sv), int_is(a1.ns@, a2.ns@, sv, t),
    ensures stmt_goes(w, bd, StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(d)), n0, f0, st, a2.ns@, f1.push(Fact { t, v: 1 }), st),
{
    hide(mir_ok);
    hide(stmt);
    hide(cks_ok);
    let (k, f2) = (StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(d)), f1.push(Fact { t, v: 1 }));
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|ch1: Ch, v1: Vw, o: Result<(Mem, EFr), Er>|
        #[trigger] comes(w, did(w, bd, p, k), a2.ns@, f2, st, b, p, ch1, v1, o) by {
        reveal(oper_goes);
        let (ch1, r) = choose|ch1: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, d, a1.ns@, f1, st, sv, b, v, p, ch1, o);
        lemma_same_at(n0, st, b, v, p);
        lemma_hint_at(w, bd, d, st, a1, f1, sv, a2, t, b, v, p, ch1, r);
    }
    reveal(stmt_goes);
}

proof fn lemma_fact_more(n: Seq<Node>, q: Rho, fs: Seq<Fact>, f: Fact)
    requires facts_ok(n, q, fs), val(n, q, f.t) == f.v,
    ensures facts_ok(n, q, fs.push(f)),
{
    let g = fs.push(f);
    assert forall|i: int| 0 <= i < g.len() implies val(n, q, (#[trigger] g[i]).t) == g[i].v by { if i < fs.len() { assert(g[i] == fs[i]); } }
}

proof fn lemma_hint_at(w: Side, bd: Body, d: Operand, st: SSt, a1: Arena, f1: Seq<Fact>, sv: SV, a2: Arena, t: usize, b: Bk, v: Vw, p: Pt, ch1: Ch, r: Result<EV, Er>)
    requires
        ext(a1, a2), facts_in(a1.ns@, f1), st_in(a1.ns@, st), oper_at(w, bd, d, a1.ns@, f1, st, sv, b, v, p, ch1, r), int_is(a1.ns@, a2.ns@, sv, t),
        forall|ch: Ch| #[trigger] amid(p, ch, p.c.mem, p.c.stk.last()) == (Pt { ch, ..p }),
    ensures exists|c: Ch, v1: Vw, o: Result<(Mem, EFr), Er>|
        #[trigger] comes(w, did(w, bd, p, StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(d))), a2.ns@, f1.push(Fact { t, v: 1 }), st, b, p, c, v1, o),
{
    hide(mir_ok);
    hide(stmt);
    hide(cks_ok);
    hide(int_val);
    let (k, f2) = (StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(d)), f1.push(Fact { t, v: 1 }));
    let fr = p.c.stk.last();
    let o = match r { Ok(x) => if int_val(x.bs) == Ok::<u128, Er>(1) { Ok::<(Mem, EFr), Er>((p.c.mem, fr)) } else { Err(Er::Ub(Uk::Unreachable)) }, Err(x) => Err(x) };
    assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies did(w, bd, p, k)(e) == o by { ctmir::sem_eff_jump::lemma_hint(w.m, e, bd, p.c.mem, fr, d); }
    if o is Ok {
        let x = r->Ok_0;
        assert(cks_ok(v, a1.ns@, b.q, sv.cs@, x.bs));
        assert(num_ok(int_val(x.bs), val(a2.ns@, b.q, t)));
        lemma_mir_ext(a1, a2, st, b, v, Pt { ch: ch1, ..p });
        lemma_facts_ext(a1, a2, f1);
        assert(facts_ok(a2.ns@, b.q, f1));
        lemma_fact_more(a2.ns@, b.q, f1, Fact { t, v: 1 });
        assert(amid(p, ch1, p.c.mem, fr) == (Pt { ch: ch1, ..p }));
    }
    assert(comes(w, did(w, bd, p, k), a2.ns@, f2, st, b, p, ch1, v, o));
}

} // verus!

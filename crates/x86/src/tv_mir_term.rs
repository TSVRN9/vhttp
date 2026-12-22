//! Terminators, calls and entry frames of `tv_mir`.
use crate::tv_mir::*;
use crate::tv_mir_loc::{read_loc, write_loc, x_loc};
use crate::tv_mir_int::*;
use crate::tv_mir_rv::*;
use crate::tv_mir_val::*;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{binop, lemma_mark_ev, mark_ev, Event, Frame, Val};
use ctcore::syntax::{BinOp, IntTy};
use ctmir::eval_const::e_ul_val;
use ctmir::eval_run::e_leaf_call;
use ctmir::look::{x_is_leaf, x_std_model};
use ctmir::lower_fn::x_key_mark;
use ctmir::eval_tab::{t_callee_of, t_drop_row, t_inst_body, t_is_mut_ref, t_place_ty, Tabs};
#[cfg(verus_keep_ghost)]
use ctmir::eval_tab::tabs_ok;
use ctmir::interp_val::{CFrame, CVal};
#[cfg(verus_keep_ghost)]
use ctmir::interp_val::{cv, cvs, fv, lemma_cv};
use ctmir::mir::*;
use ctmir::policy::{has_exec, Policy};
#[cfg(verus_keep_ghost)]
use ctmir::policy::{cpol, lemma_set_of};
#[cfg(verus_keep_ghost)]
use ctmir::sem::*;
use ctmir::sem::StdFn;
use vstd::prelude::*;

verus! {

/// `term_sim` at one frame and fuel.
pub open spec fn term_at(m: MirCrate, pol: Policy, b: Body, t: TerminatorKind, st: ST, n0: Seq<Node>, f0: SF, es0: Seq<SE>,
    n1: Seq<Node>, f1: SF, es1: Seq<SE>, q: Rho, fuel: nat) -> bool {
    match step_term(m, cpol(pol), b, t, sframe(n0, q, f0), fuel) {
        Step::Jump(k, f2, e, _) => match st {
            ST::To { to, facts } => k == to && f2 == sframe(n1, q, f1) && grew_by(n0, es0, n1, es1, q, e)
                && facts_ok(n1, q, facts@),
            ST::Sw { d, br, other } => k == sw_to(br@, other, val(n1, q, d)) && f2 == sframe(n1, q, f1) && grew_by(n0, es0, n1, es1, q, e),
            ST::Call { j, cf, to } => k == to && fuel > 0
                && (mir_run(m, cpol(pol), j as nat, sframe(n1, q, cf), (fuel - 1) as nat) matches Out::Done(g, e1, _)
                    && (after_call(m, t, sframe(n1, q, f1), g) matches Some((f3, e2))
                        && f3 == f2 && sevs(n1, q, es1) + e1 + e2 == sevs(n0, q, es0) + e)),
            ST::Ret | ST::Dead => false,
        },
        Step::Stop(Out::Done(f2, e, _)) => st is Ret && f2 == sframe(n1, q, f1) && grew_by(n0, es0, n1, es1, q, e),
        Step::Stop(_) => true,
    }
}

pub open spec fn term_done(m: MirCrate, pol: Policy, b: Body, t: TerminatorKind, a0: Arena, f0: SF, es0: Seq<SE>,
    a1: Arena, f1: SF, es1: Seq<SE>, r: Option<ST>) -> bool {
    r matches Some(st) ==> {
        &&& a1.wf() && ext(a0, a1)
        &&& sf_in(a1.ns@, f1) && evs_in(a1.ns@, es1) && st_in(a1.ns@, st)
        &&& forall|q: Rho, fuel: nat| #![trigger step_term(m, cpol(pol), b, t, sframe(a0.ns@, q, f0), fuel)]
            term_at(m, pol, b, t, st, a0.ns@, f0, es0, a1.ns@, f1, es1, q, fuel)
    }
}

pub proof fn lemma_sevs_ext(a: Arena, b: Arena, q: Rho, es: Seq<SE>)
    requires ext(a, b), evs_in(a.ns@, es),
    ensures sevs(b.ns@, q, es) == sevs(a.ns@, q, es),
{
    assert forall|i: int| 0 <= i < es.len() implies sev(b.ns@, q, #[trigger] es[i]) == sev(a.ns@, q, es[i]) by {
        lemma_ext_val(a, b, q, es[i].a);
        lemma_ext_val(a, b, q, es[i].b);
    }
    assert(sevs(b.ns@, q, es) =~= sevs(a.ns@, q, es));
}

/// Events pushed on an extended arena.
pub proof fn lemma_push(a: Arena, b: Arena, es: Seq<SE>, x: SE)
    requires ext(a, b), evs_in(a.ns@, es), x.a < b.ns@.len(), x.b < b.ns@.len(),
    ensures
        evs_in(b.ns@, es.push(x)),
        forall|q: Rho| #[trigger] sevs(b.ns@, q, es.push(x)) == sevs(a.ns@, q, es) + seq![sev(b.ns@, q, x)],
{
    let s = es.push(x);
    assert forall|k: int| 0 <= k < s.len() implies (#[trigger] s[k]).a < b.ns@.len() && s[k].b < b.ns@.len() by {
        if k < es.len() { assert(s[k] == es[k]); }
    }
    assert forall|q: Rho| #[trigger] sevs(b.ns@, q, s) == sevs(a.ns@, q, es) + seq![sev(b.ns@, q, x)] by {
        assert forall|i: int| 0 <= i < es.len() implies sev(b.ns@, q, #[trigger] es[i]) == sev(a.ns@, q, es[i]) by {
            lemma_ext_val(a, b, q, es[i].a);
            lemma_ext_val(a, b, q, es[i].b);
        }
        assert(sevs(b.ns@, q, s) =~= sevs(a.ns@, q, es) + seq![sev(b.ns@, q, x)]);
    }
}

fn e_goto(m: &MirCrate, pol: &Policy, b: &Body, a: &Arena, f: &SF, t: &TerminatorKind, es: &Vec<SE>) -> (r: Option<ST>)
    requires a.wf(), sf_in(a.ns@, *f), evs_in(a.ns@, es@),
    ensures term_done(*m, *pol, *b, *t, *a, *f, es@, *a, *f, es@, r),
{
    let r = match t {
        TerminatorKind::Goto { target } => ST::To { to: *target, facts: Vec::new() },
        TerminatorKind::Return => ST::Ret,
        TerminatorKind::Unreachable | TerminatorKind::Abort => ST::Dead,
        _ => return None,
    };
    proof {
        assert forall|q: Rho, fuel: nat| #![trigger step_term(*m, cpol(*pol), *b, *t, sframe(a.ns@, q, *f), fuel)]
            term_at(*m, *pol, *b, *t, r, a.ns@, *f, es@, a.ns@, *f, es@, q, fuel) by {
            assert(sevs(a.ns@, q, es@) + Seq::<Event>::empty() =~= sevs(a.ns@, q, es@));
        }
    }
    Some(r)
}

/// The first branch of value `d`.
pub open spec fn first(bs: Seq<(u128, usize)>, other: usize, d: u128) -> usize
    decreases bs.len(),
{
    if bs.len() == 0 { other } else if bs[0].0 == d { bs[0].1 } else { first(bs.drop_first(), other, d) }
}

proof fn lemma_find(bs: Seq<(u128, usize)>, p: spec_fn((u128, usize)) -> bool, other: usize, d: u128, k: nat)
    requires k <= bs.len(), forall|x: (u128, usize)| #[trigger] p(x) == (x.0 == d),
    ensures
        first(bs.subrange(k as int, bs.len() as int), other, d)
            == (match find_from(bs, p, k) { Some(j) => bs[j as int].1, None => other }),
    decreases bs.len() - k,
{
    let s = bs.subrange(k as int, bs.len() as int);
    if k < bs.len() {
        assert(s[0] == bs[k as int]);
        assert(s.drop_first() =~= bs.subrange(k as int + 1, bs.len() as int));
        lemma_find(bs, p, other, d, k + 1);
    }
}

proof fn lemma_switch(m: MirCrate, fr: Frame, x: Operand, tg: SwitchTargets, d: u128)
    requires eval_op(m, fr, x) matches Some((w, e, k)) ==> w == Val::Int(d) && e == Seq::<Event>::empty(),
    ensures
        switch_step(m, fr, x, tg) matches Step::Jump(k, f2, e, _) ==>
            k == first(tg.branches@, tg.otherwise, d) && f2 == fr && e == seq![Event::Cond(d)],
        !(switch_step(m, fr, x, tg) matches Step::Stop(Out::Done(_, _, _))),
{
    let p = |br: (u128, BasicBlockIdx)| br.0 == d;
    lemma_find(tg.branches@, p, tg.otherwise, d, 0);
    assert(tg.branches@.subrange(0, tg.branches@.len() as int) =~= tg.branches@);
    assert(Seq::<Event>::empty() + seq![Event::Cond(d)] =~= seq![Event::Cond(d)]);
}

/// The branches whose value a 64-bit term can have, in order.
fn x_branches(bs: &Vec<(u128, usize)>, other: usize) -> (r: Vec<(u64, usize)>)
    ensures forall|d: u64| #[trigger] sw_to(r@, other, d) == first(bs@, other, d as u128),
{
    let mut r: Vec<(u64, usize)> = Vec::new();
    let mut i: usize = bs.len();
    proof { assert(bs@.subrange(i as int, bs@.len() as int) =~= Seq::<(u128, usize)>::empty()); }
    while i > 0
        invariant
            i <= bs@.len(),
            forall|d: u64| #[trigger] sw_to(r@, other, d) == first(bs@.subrange(i as int, bs@.len() as int), other, d as u128),
        decreases i,
    {
        let ghost r0 = r@;
        let ghost s0 = bs@.subrange(i as int, bs@.len() as int);
        i -= 1;
        let (v, to) = bs[i];
        if v <= u64::MAX as u128 { r.insert(0, (v as u64, to)); }
        proof {
            let s = bs@.subrange(i as int, bs@.len() as int);
            assert(s[0] == bs@[i as int]);
            assert(s.drop_first() =~= s0);
            if v <= u64::MAX as u128 { assert(r@.drop_first() =~= r0); }
            assert forall|d: u64| #[trigger] sw_to(r@, other, d) == first(s, other, d as u128) by {
                assert(sw_to(r0, other, d) == first(s0, other, d as u128));
            }
        }
    }
    proof { assert(bs@.subrange(0, bs@.len() as int) =~= bs@); }
    r
}

fn e_switch(m: &MirCrate, tb: &Tabs, pol: &Policy, b: &Body, a: &mut Arena, f: &SF, t: &TerminatorKind, es: &mut Vec<SE>, discr: &Operand, tg: &SwitchTargets)
    -> (r: Option<ST>)
    requires
        tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *f), evs_in(old(a).ns@, old(es)@),
        *t == (TerminatorKind::SwitchInt { discr: *discr, targets: *tg }),
    ensures term_done(*m, *pol, *b, *t, *old(a), *f, old(es)@, *final(a), *f, final(es)@, r),
{
    let ghost a0 = *a;
    let ghost es0 = es@;
    let v = match e_op(m, tb, a, f, discr) { Some(v) => v, None => return None };
    let d = match v { SV::Int(d) => d, _ => return None };
    let br = x_branches(&tg.branches, tg.otherwise);
    let x = SE { k: EK::Cond, a: d, b: d };
    es.push(x);
    let st = ST::Sw { d, br, other: tg.otherwise };
    proof {
        lemma_sframe_ext(a0, *a, *f);
        lemma_push(a0, *a, es0, x);
        assert forall|q: Rho, fuel: nat| #![trigger step_term(*m, cpol(*pol), *b, *t, sframe(a0.ns@, q, *f), fuel)]
            term_at(*m, *pol, *b, *t, st, a0.ns@, *f, es0, a.ns@, *f, es@, q, fuel) by {
            let fr = sframe(a0.ns@, q, *f);
            lemma_switch(*m, fr, *discr, *tg, val(a.ns@, q, d) as u128);
            assert(sframe(a.ns@, q, *f) == fr);
        }
    }
    Some(st)
}

fn e_assert(m: &MirCrate, tb: &Tabs, pol: &Policy, b: &Body, a: &mut Arena, f: &SF, t: &TerminatorKind, es: &mut Vec<SE>, cond: &Operand,
    expected: bool, target: usize) -> (r: Option<ST>)
    requires
        tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *f), evs_in(old(a).ns@, old(es)@),
        t matches TerminatorKind::Assert { cond: c, expected: x, target: to, .. } && c == *cond && x == expected && to == target,
    ensures term_done(*m, *pol, *b, *t, *old(a), *f, old(es)@, *final(a), *f, final(es)@, r),
{
    let ghost a0 = *a;
    let ghost es0 = es@;
    let v = match e_op(m, tb, a, f, cond) { Some(v) => v, None => return None };
    let c = match v { SV::Int(c) => c, _ => return None };
    let x = SE { k: EK::Cond, a: c, b: c };
    es.push(x);
    let fc = Fact { t: c, v: if expected { 1 } else { 0 } };
    let mut facts: Vec<Fact> = Vec::new();
    facts.push(fc);
    let st = ST::To { to: target, facts };
    proof { assert(facts@ =~= seq![fc]); }
    proof {
        lemma_sframe_ext(a0, *a, *f);
        lemma_push(a0, *a, es0, x);
        assert forall|q: Rho, fuel: nat| #![trigger step_term(*m, cpol(*pol), *b, *t, sframe(a0.ns@, q, *f), fuel)]
            term_at(*m, *pol, *b, *t, st, a0.ns@, *f, es0, a.ns@, *f, es@, q, fuel) by {
            let fr = sframe(a0.ns@, q, *f);
            assert(sframe(a.ns@, q, *f) == fr);
            assert(Seq::<Event>::empty() + seq![Event::Cond(val(a.ns@, q, c) as u128)] =~= seq![Event::Cond(val(a.ns@, q, c) as u128)]);
        }
    }
    Some(st)
}

/// A drop that runs no glue.
fn e_drop(m: &MirCrate, tb: &Tabs, pol: &Policy, b: &Body, a: &Arena, f: &SF, t: &TerminatorKind, es: &Vec<SE>, place: &Place, target: usize)
    -> (r: Option<ST>)
    requires
        tabs_ok(*m, *tb), a.wf(), sf_in(a.ns@, *f), evs_in(a.ns@, es@),
        t matches TerminatorKind::Drop { place: p, target: to, .. } && p == *place && to == target,
    ensures term_done(*m, *pol, *b, *t, *a, *f, es@, *a, *f, es@, r),
{
    let ty = match t_place_ty(m, tb, b, place) { Some(t) => t, None => return None };
    let row = match t_drop_row(m, tb, ty) { Some(r) => r, None => return None };
    if !row.empty { return None; }
    match e_read(Ghost(a.ns@), f, place) { Some(_) => {}, None => return None }
    let st = ST::To { to: target, facts: Vec::new() };
    proof {
        assert forall|q: Rho, fuel: nat| #![trigger step_term(*m, cpol(*pol), *b, *t, sframe(a.ns@, q, *f), fuel)]
            term_at(*m, *pol, *b, *t, st, a.ns@, *f, es@, a.ns@, *f, es@, q, fuel) by {
            assert(sevs(a.ns@, q, es@) + Seq::<Event>::empty() =~= sevs(a.ns@, q, es@));
        }
    }
    Some(st)
}

// ---- entry ----

/// The entry frame of `i` on `args`, the slots of its `&mut` parameters holding `sls`.
pub open spec fn entry_of(m: MirCrate, i: nat, a: Arena, args: Seq<SV>, sls: Seq<SV>, f: SF) -> bool {
    forall|q: Rho| #[trigger] sframe(a.ns@, q, f) == mir_entry(m, i, svals(a.ns@, q, args), svals(a.ns@, q, sls))
}

/// The entry frame: a `&mut` parameter is the location of its slot.
pub fn e_entry(m: &MirCrate, tb: &Tabs, i: usize, a: &Arena, args: &Vec<SV>, sls: Vec<SV>) -> (r: Option<SF>)
    requires tabs_ok(*m, *tb), a.wf(), svs_in(a.ns@, args@), svs_in(a.ns@, sls@),
    ensures r matches Some(f) ==> sf_in(a.ns@, f) && f.slots@ == sls@ && entry_of(*m, i as nat, *a, args@, sls@, f)
        && inst_body(*m, i as nat) is Some && args@.len() == inst_body(*m, i as nat)->Some_0.arg_count,
{
    let b = match t_inst_body(m, tb, i) { Some(b) => b, None => return None };
    let n = b.locals.len();
    if args.len() != b.arg_count || b.arg_count >= n { return None; }
    let mut locals: Vec<SV> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant
            tabs_ok(*m, *tb), n == b.locals@.len(), args@.len() == b.arg_count, b.arg_count < n, k <= n, locals@.len() == k,
            svs_in(a.ns@, args@), svs_in(a.ns@, locals@),
            forall|q: Rho, j: int| 0 <= j < k ==> #[trigger] sval(a.ns@, q, locals@[j]) == entry_local(*m, *b, svals(a.ns@, q, args@), j),
        decreases n - k,
    {
        let ghost l0 = locals@;
        let v = if 1 <= k && k <= b.arg_count {
            if t_is_mut_ref(m, tb, b.locals[k].ty) { slot_loc(k - 1) } else {
                proof { assert(sv_in(a.ns@, args@[k - 1])); }
                sv_clone(&args[k - 1])
            }
        } else {
            match e_ul_val(m, tb, b.locals[k].ty) { Ok(c) => SV::C(c), Err(_) => return None }
        };
        proof {
            if 1 <= k <= b.arg_count && !is_mut_ref(*m, b.locals@[k as int].ty) {
                assert(sv_same(args@[k - 1], v));
                assert(sv_in(a.ns@, args@[k - 1]));
            }
        }
        locals.push(v);
        proof {
            assert forall|j: int| 0 <= j < locals@.len() implies sv_in(a.ns@, #[trigger] locals@[j]) by {
                if j < k { assert(locals@[j] == l0[j]); assert(sv_in(a.ns@, l0[j])); }
            }
            assert forall|q: Rho, j: int| 0 <= j < k + 1 implies
                #[trigger] sval(a.ns@, q, locals@[j]) == entry_local(*m, *b, svals(a.ns@, q, args@), j) by {
                if j < k {
                    assert(locals@[j] == l0[j]);
                    assert(sval(a.ns@, q, l0[j]) == entry_local(*m, *b, svals(a.ns@, q, args@), j));
                } else if 1 <= k <= b.arg_count && !is_mut_ref(*m, b.locals@[k as int].ty) {
                    assert(sv_same(args@[k - 1], v));
                }
            }
        }
        k += 1;
    }
    let f = SF { locals, slots: sls };
    proof {
        assert forall|q: Rho| #[trigger] sframe(a.ns@, q, f) == mir_entry(*m, i as nat, svals(a.ns@, q, args@), svals(a.ns@, q, sls@)) by {
            assert(sframe(a.ns@, q, f).locals =~= mir_entry(*m, i as nat, svals(a.ns@, q, args@), svals(a.ns@, q, sls@)).locals);
        }
    }
    Some(f)
}

/// The location of slot `j`.
fn slot_loc(j: usize) -> (r: SV)
    ensures
        forall|ns: Seq<Node>, q: Rho| #[trigger] sval(ns, q, r) == Val::Mut(ctcore::sem::Loc { root: ctcore::sem::Root::Slot(j as nat), path: seq![] }),
        forall|ns: Seq<Node>| #[trigger] sv_in(ns, r),
{
    let l = ctmir::interp_val::CLoc { root: ctmir::interp_val::CRoot::Slot(j), path: Vec::new() };
    proof { lemma_cv(CVal::Mut(l)); assert(ctmir::interp_val::pes(l.path@) =~= Seq::empty()); }
    SV::C(CVal::Mut(l))
}

/// The slots of a call without `&mut` parameters.
pub fn units(n: usize) -> (r: Vec<SV>)
    ensures r@.len() == n, forall|ns: Seq<Node>| #[trigger] svs_in(ns, r@), forall|ns: Seq<Node>, q: Rho| #[trigger] svals(ns, q, r@) == Seq::new(n as nat, |k: int| Val::Unit),
{
    let mut r: Vec<SV> = Vec::new();
    let mut j: usize = 0;
    while j < n
        invariant j <= n, r@.len() == j, forall|x: int| 0 <= x < j ==> #[trigger] r@[x] == SV::C(CVal::Unit),
        decreases n - j,
    {
        r.push(SV::C(CVal::Unit));
        j += 1;
    }
    proof {
        lemma_cv(CVal::Unit);
        assert forall|ns: Seq<Node>, q: Rho| #[trigger] svals(ns, q, r@) == Seq::new(n as nat, |k: int| Val::Unit) by { assert(svals(ns, q, r@) =~= Seq::new(n as nat, |k: int| Val::Unit)); }
    }
    r
}

// ---- calls ----

/// The slots a call of `cb` enters with: what its `&mut` arguments point to.
fn e_slots(m: &MirCrate, tb: &Tabs, cb: &Body, Ghost(ns): Ghost<Seq<Node>>, f: &SF, vs: &Vec<SV>) -> (r: Option<Vec<SV>>)
    requires tabs_ok(*m, *tb), sf_in(ns, *f), svs_in(ns, vs@), vs@.len() < cb.locals@.len(),
    ensures r matches Some(us) ==> svs_in(ns, us@) && forall|q: Rho| #[trigger] svals(ns, q, us@) == call_slots(*m, *cb, sframe(ns, q, *f), svals(ns, q, vs@)),
{
    let mut us: Vec<SV> = Vec::new();
    let mut k: usize = 0;
    while k < vs.len()
        invariant
            k <= vs@.len() < cb.locals@.len(), us@.len() == k, tabs_ok(*m, *tb), sf_in(ns, *f), svs_in(ns, us@),
            forall|q: Rho, j: int| 0 <= j < k ==> #[trigger] sval(ns, q, us@[j]) == call_slots(*m, *cb, sframe(ns, q, *f), svals(ns, q, vs@))[j],
        decreases vs@.len() - k,
    {
        let ghost u0 = us@;
        proof { lemma_cv(CVal::Unit); }
        let v = if t_is_mut_ref(m, tb, cb.locals[k + 1].ty) {
            let l = match &vs[k] { SV::C(CVal::Mut(l)) => l, _ => return None };
            proof { lemma_cv(CVal::Mut(*l)); }
            match read_loc(Ghost(ns), f, l) { Some(v) => v, None => return None }
        } else { SV::C(CVal::Unit) };
        us.push(v);
        proof {
            assert forall|j: int| 0 <= j < us@.len() implies sv_in(ns, #[trigger] us@[j]) by { if j < k { assert(us@[j] == u0[j]); assert(sv_in(ns, u0[j])); } }
            assert forall|q: Rho, j: int| 0 <= j < k + 1 implies #[trigger] sval(ns, q, us@[j]) == call_slots(*m, *cb, sframe(ns, q, *f), svals(ns, q, vs@))[j] by {
                if j < k { assert(us@[j] == u0[j]); assert(sval(ns, q, u0[j]) == call_slots(*m, *cb, sframe(ns, q, *f), svals(ns, q, vs@))[j]); }
                else { assert(svals(ns, q, vs@)[j] == sval(ns, q, vs@[j])); }
            }
        }
        k += 1;
    }
    proof {
        assert forall|q: Rho| #[trigger] svals(ns, q, us@) == call_slots(*m, *cb, sframe(ns, q, *f), svals(ns, q, vs@)) by {
            assert(svals(ns, q, us@) =~= call_slots(*m, *cb, sframe(ns, q, *f), svals(ns, q, vs@)));
        }
    }
    Some(us)
}

/// The callee's final slots `cs`, written back to the locations among its arguments `vs`.
fn e_back(m: &MirCrate, tb: &Tabs, cb: &Body, Ghost(ns): Ghost<Seq<Node>>, f: &mut SF, vs: &Vec<SV>, cs: &Vec<SV>) -> (r: bool)
    requires tabs_ok(*m, *tb), sf_in(ns, *old(f)), svs_in(ns, vs@), svs_in(ns, cs@), vs@.len() < cb.locals@.len(),
    ensures
        r ==> sf_in(ns, *final(f)) && forall|q: Rho| (#[trigger] write_back(*m, *cb, sframe(ns, q, *old(f)), svals(ns, q, vs@), svals(ns, q, cs@), vs@.len())) matches Some(f2)
            ==> f2 == sframe(ns, q, *final(f)),
{
    let ghost f0 = *f;
    let mut k: usize = 0;
    while k < vs.len()
        invariant
            k <= vs@.len() < cb.locals@.len(), tabs_ok(*m, *tb), sf_in(ns, *f), svs_in(ns, vs@), svs_in(ns, cs@), f0 == *old(f),
            forall|q: Rho| (#[trigger] write_back(*m, *cb, sframe(ns, q, f0), svals(ns, q, vs@), svals(ns, q, cs@), k as nat)) matches Some(f2) ==> f2 == sframe(ns, q, *f),
        decreases vs@.len() - k,
    {
        let ghost f1 = *f;
        if t_is_mut_ref(m, tb, cb.locals[k + 1].ty) {
            if k >= cs.len() { return false; }
            let l = match &vs[k] { SV::C(CVal::Mut(l)) => l, _ => return false };
            proof { assert(sv_in(ns, cs@[k as int])); }
            let w = sv_clone(&cs[k]);
            if !write_loc(Ghost(ns), f, l, w) { return false; }
            proof {
                lemma_cv(CVal::Mut(*l));
                assert forall|q: Rho| true implies ((#[trigger] write_back(*m, *cb, sframe(ns, q, f0), svals(ns, q, vs@), svals(ns, q, cs@), (k + 1) as nat)) matches Some(f2)
                    ==> f2 == sframe(ns, q, *f)) by {
                    assert(svals(ns, q, vs@)[k as int] == sval(ns, q, vs@[k as int]) && svals(ns, q, cs@)[k as int] == sval(ns, q, cs@[k as int]));
                    assert(sv_same(cs@[k as int], w) && sval(ns, q, w) == sval(ns, q, cs@[k as int]));
                    let _ = write_back(*m, *cb, sframe(ns, q, f0), svals(ns, q, vs@), svals(ns, q, cs@), k as nat);
                    assert(store(sframe(ns, q, f1), ctmir::interp_val::loc_v(*l), sval(ns, q, w)) == Some(sframe(ns, q, *f)));
                }
            }
        } else {
            proof {
                assert forall|q: Rho| true implies ((#[trigger] write_back(*m, *cb, sframe(ns, q, f0), svals(ns, q, vs@), svals(ns, q, cs@), (k + 1) as nat)) matches Some(f2)
                    ==> f2 == sframe(ns, q, *f)) by {
                    let _ = write_back(*m, *cb, sframe(ns, q, f0), svals(ns, q, vs@), svals(ns, q, cs@), k as nat);
                }
            }
        }
        k += 1;
    }
    true
}

/// A body call of `j` without a mark, the callee's entry frame being `cf`.
proof fn lemma_body_call(m: MirCrate, pol: CallPolicy, b: Body, t: TerminatorKind, func: Operand, args: Seq<Operand>, dest: Place, to: usize, fr: Frame,
    fuel: nat, j: nat, gargs: GenericArgs, vs: Seq<Val>, cf: Frame)
    requires
        t matches TerminatorKind::Call { func: g, args: x, destination: d, target: Some(k), .. } && g == func && x@ == args && d == dest && k == to,
        callee_of(m, func) == Some((j, gargs)), j < m.insts@.len(), !is_leaf(m, pol, m.insts@[j as int].key@, gargs),
        inst_body(m, j) is Some, key_mark(m.insts@[j as int]) == ctcore::syntax::Mark::Plain,
        eval_ops(m, fr, args, args.len()) matches Some((w, e, k)) ==> w == vs && e == Seq::<Event>::empty(),
        cf == mir_entry(m, j, vs, call_slots(m, inst_body(m, j)->Some_0, fr, vs)),
    ensures
        match call_step(m, pol, b, func, args, dest, to as nat, fr, fuel) {
            Step::Jump(k, f2, e, _) => k == to && fuel > 0
                && (mir_run(m, pol, j, cf, (fuel - 1) as nat) matches Out::Done(g, e1, _)
                    && (after_call(m, t, fr, g) matches Some((f3, e2)) && f3 == f2 && e == e1 + e2)),
            Step::Stop(Out::Done(_, _, _)) => false,
            Step::Stop(_) => true,
        },
{
    hide(eval_ops);
    hide(eval_place);
    hide(mir_entry);
    hide(call_slots);
    hide(args_ok);
    hide(write_back);
    let cb = inst_body(m, j)->Some_0;
    match (eval_ops(m, fr, args, args.len()), eval_place(fr, dest)) {
        (Some((w, e1, k1)), Some((PRes::At(l), e2))) => {
            assert(e1 == Seq::<Event>::empty() && w == vs);
            if args_ok(m, cb, fr, vs) && fuel > 0 {
                match mir_run(m, pol, j, cf, (fuel - 1) as nat) {
                    Out::Done(g, e, s) => {
                        lemma_mark_ev(ctcore::syntax::Mark::Plain, vs);
                        assert(mark_ev(ctcore::syntax::Mark::Plain, vs) + e =~= e);
                        assert(Seq::<Event>::empty() + e + e2 =~= e + e2);
                    },
                    _ => {},
                }
            }
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_body_term(m: MirCrate, pol: Policy, b: Body, t: TerminatorKind, func: Operand, args: Seq<Operand>, dest: Place, to: usize,
    j: usize, gargs: GenericArgs, vs: Seq<Val>, cf: SF, n0: Seq<Node>, n1: Seq<Node>, f: SF, es: Seq<SE>, q: Rho, fuel: nat)
    requires
        t matches TerminatorKind::Call { func: g, args: x, destination: d, target: Some(k), .. }
            && g == func && x@ == args && d == dest && k == to,
        callee_of(m, func) == Some((j as nat, gargs)), j < m.insts@.len(), !is_leaf(m, cpol(pol), m.insts@[j as int].key@, gargs),
        inst_body(m, j as nat) is Some, key_mark(m.insts@[j as int]) == ctcore::syntax::Mark::Plain,
        eval_ops(m, sframe(n0, q, f), args, args.len()) matches Some((w, e, k)) ==> w == vs && e == Seq::<Event>::empty(),
        sframe(n1, q, cf) == mir_entry(m, j as nat, vs, call_slots(m, inst_body(m, j as nat)->Some_0, sframe(n0, q, f), vs)),
        sframe(n1, q, f) == sframe(n0, q, f), sevs(n1, q, es) == sevs(n0, q, es),
    ensures term_at(m, pol, b, t, ST::Call { j, cf, to }, n0, f, es, n1, f, es, q, fuel),
{
    hide(op_val);
    hide(val);
    hide(sframe);
    hide(sevs);
    hide(mir_entry);
    hide(eval_ops);
    hide(inst_body);
    hide(call_step);
    hide(call_slots);
    hide(mir_run);
    hide(is_leaf);
    hide(after_call);
    let (fr, cp, c) = (sframe(n0, q, f), cpol(pol), sframe(n1, q, cf));
    lemma_body_call(m, cp, b, t, func, args, dest, to, fr, fuel, j as nat, gargs, vs, c);
    lemma_step_call(m, cp, b, t, func, args, dest, to, fr, fuel);
    if let Step::Jump(k, f2, e, _) = call_step(m, cp, b, func, args, dest, to as nat, fr, fuel) {
        let (g, e1) = (mir_run(m, cp, j as nat, c, (fuel - 1) as nat)->Done_0, mir_run(m, cp, j as nat, c, (fuel - 1) as nat)->Done_1);
        let e2 = after_call(m, t, fr, g)->Some_0.1;
        assert(sevs(n1, q, es) + e1 + e2 =~= sevs(n0, q, es) + (e1 + e2));
    }
}

pub proof fn lemma_step_call(m: MirCrate, cp: CallPolicy, b: Body, t: TerminatorKind, func: Operand, args: Seq<Operand>, dest: Place, to: usize, fr: Frame, fuel: nat)
    requires t matches TerminatorKind::Call { func: g, args: x, destination: d, target: Some(k), .. } && g == func && x@ == args && d == dest && k == to,
    ensures step_term(m, cp, b, t, fr, fuel) == call_step(m, cp, b, func, args, dest, to as nat, fr, fuel),
{
    hide(switch_step);
    hide(assert_step);
    hide(eval_ops);
    hide(inst_body);
    hide(is_leaf);
}

fn e_body(m: &MirCrate, tb: &Tabs, pol: &Policy, b: &Body, a: &Arena, f: &SF, t: &TerminatorKind, es: &Vec<SE>, func: &Operand,
    args: &Vec<Operand>, dest: &Place, to: usize, j: usize, gargs: &GenericArgs, vs: Vec<SV>, Ghost(a0): Ghost<Arena>) -> (r: Option<ST>)
    requires
        tabs_ok(*m, *tb), a.wf(), a0.wf(), ext(a0, *a), sf_in(a0.ns@, *f), sf_in(a.ns@, *f), evs_in(a0.ns@, es@), svs_in(a.ns@, vs@),
        t matches TerminatorKind::Call { func: g, args: x, destination: d, target: Some(k), .. }
            && g == *func && x@ == args@ && d == *dest && k == to,
        callee_of(*m, *func) == Some((j as nat, *gargs)), j < m.insts@.len(), !is_leaf(*m, cpol(*pol), m.insts@[j as int].key@, *gargs),
        forall|q: Rho| (#[trigger] eval_ops(*m, sframe(a0.ns@, q, *f), args@, args@.len())) matches Some((w, e, k))
            ==> e == Seq::<Event>::empty() && w == svals(a.ns@, q, vs@),
    ensures term_done(*m, *pol, *b, *t, a0, *f, es@, *a, *f, es@, r),
{
    hide(val);
    hide(eval_ops);
    hide(mir_entry);
    hide(call_slots);
    hide(sevs);
    let marked = !matches!(x_key_mark(&m.insts[j]), ctcore::syntax::Mark::Plain);
    if marked { return None; }
    let cb = match t_inst_body(m, tb, j) { Some(b) => b, None => return None };
    if vs.len() >= cb.locals.len() { return None; }
    let us = match e_slots(m, tb, cb, Ghost(a.ns@), f, &vs) { Some(us) => us, None => return None };
    let ghost u = us@;
    let cf = match e_entry(m, tb, j, a, &vs, us) { Some(x) => x, None => return None };
    let st = ST::Call { j, cf, to };
    proof {
        lemma_sframe_ext(a0, *a, *f);
        assert(evs_in(a.ns@, es@));
        assert forall|q: Rho, fuel: nat| #![trigger step_term(*m, cpol(*pol), *b, *t, sframe(a0.ns@, q, *f), fuel)]
            term_at(*m, *pol, *b, *t, st, a0.ns@, *f, es@, a.ns@, *f, es@, q, fuel) by {
            assert(sframe(a.ns@, q, *f) == sframe(a0.ns@, q, *f));
            assert(eval_ops(*m, sframe(a0.ns@, q, *f), args@, args@.len()) matches Some((w, e, k))
                ==> e == Seq::<Event>::empty() && w == svals(a.ns@, q, vs@));
            assert(svals(a.ns@, q, u) == call_slots(*m, *cb, sframe(a.ns@, q, *f), svals(a.ns@, q, vs@)));
            assert(sframe(a.ns@, q, cf) == mir_entry(*m, j as nat, svals(a.ns@, q, vs@), svals(a.ns@, q, u)));
            lemma_sevs_ext(a0, *a, q, es@);
            lemma_body_term(*m, *pol, *b, *t, *func, args@, *dest, to, j, *gargs, svals(a.ns@, q, vs@), cf, a0.ns@, a.ns@, *f, es@, q, fuel);
        }
    }
    Some(st)
}

/// A leaf's value `w`, stored at the destination.
fn e_leaf_write(m: &MirCrate, pol: &Policy, b: &Body, a: &Arena, f: &mut SF, t: &TerminatorKind, es: &Vec<SE>, to: usize, w: SV,
    Ghost(a0): Ghost<Arena>, Ghost(dest): Ghost<Place>) -> (r: Option<ST>)
    requires
        a.wf(), a0.wf(), ext(a0, *a), sf_in(a0.ns@, *old(f)), evs_in(a0.ns@, es@), sv_in(a.ns@, w),
        t matches TerminatorKind::Call { destination: d, target: Some(k), .. } && d == dest && k == to,
        forall|q: Rho, fuel: nat| (#[trigger] step_term(*m, cpol(*pol), *b, *t, sframe(a0.ns@, q, *old(f)), fuel)) matches Step::Jump(k, f2, e, _)
            ==> k == to && (eval_place(sframe(a0.ns@, q, *old(f)), dest) matches Some((PRes::At(l), e2))
                && store(sframe(a0.ns@, q, *old(f)), l, sval(a.ns@, q, w)) == Some(f2) && e == e2),
        forall|q: Rho, fuel: nat| !((#[trigger] step_term(*m, cpol(*pol), *b, *t, sframe(a0.ns@, q, *old(f)), fuel)) matches Step::Stop(Out::Done(_, _, _))),
    ensures term_done(*m, *pol, *b, *t, a0, *old(f), es@, *a, *final(f), es@, r),
{
    let ghost f0 = *f;
    let TerminatorKind::Call { destination: d, .. } = t else { return None };
    proof { lemma_sframe_ext(a0, *a, f0); }
    if !e_write(Ghost(a.ns@), f, d, w) { return None; }
    let st = ST::To { to, facts: Vec::new() };
    proof {
        assert(evs_in(a.ns@, es@));
        assert forall|q: Rho, fuel: nat| #![trigger step_term(*m, cpol(*pol), *b, *t, sframe(a0.ns@, q, f0), fuel)]
            term_at(*m, *pol, *b, *t, st, a0.ns@, f0, es@, a.ns@, *f, es@, q, fuel) by {
            assert(sframe(a.ns@, q, f0) == sframe(a0.ns@, q, f0));
            lemma_sevs_ext(a0, *a, q, es@);
            assert(sevs(a.ns@, q, es@) + Seq::<Event>::empty() =~= sevs(a.ns@, q, es@));
        }
    }
    Some(st)
}

/// What `call_step` gives for a leaf whose result is `v` in every frame.
proof fn lemma_leaf_step(m: MirCrate, pol: CallPolicy, b: Body, func: Operand, args: Seq<Operand>, dest: Place, tb: nat, fr: Frame,
    fuel: nat, j: nat, gargs: GenericArgs, vs: Seq<Val>, v: Val)
    requires
        callee_of(m, func) == Some((j, gargs)), j < m.insts@.len(), is_leaf(m, pol, m.insts@[j as int].key@, gargs),
        eval_ops(m, fr, args, args.len()) matches Some((w, e, k)) ==> w == vs && e == Seq::<Event>::empty(),
        leaf_is(m, pol, m.insts@[j as int].key@, gargs, place_ty(m, b, dest), vs, v),
    ensures
        match call_step(m, pol, b, func, args, dest, tb, fr, fuel) {
            Step::Jump(k, f2, e, _) => k == tb && (eval_place(fr, dest) matches Some((PRes::At(l), e2))
                && store(fr, l, v) == Some(f2) && e == e2),
            Step::Stop(Out::Done(_, _, _)) => false,
            Step::Stop(_) => true,
        },
{
    hide(eval_ops);
    hide(eval_place);
    hide(leaf_call);
    hide(is_leaf);
    assert forall|x: Seq<Event>| #[trigger] (Seq::<Event>::empty() + Seq::<Event>::empty() + x) == x by {
        assert(Seq::<Event>::empty() + Seq::<Event>::empty() + x =~= x);
    }
}

/// A `ghost_unit` call: its result, a ZST, whatever the arguments.
fn e_ghost(m: &MirCrate, tb: &Tabs, pol: &Policy, b: &Body, key: &[u8], g: &GenericArgs, dest: &Place) -> (r: Option<CVal>)
    requires tabs_ok(*m, *tb), has_key(pol.ghost_unit@, key@), !has_key(pol.declassify@, key@),
    ensures r matches Some(c) ==> forall|vs: Seq<Val>, fr: Frame|
        (#[trigger] leaf_call(*m, cpol(*pol), key@, *g, place_ty(*m, *b, *dest), vs, fr)) matches Some((w, f2, e, x))
            ==> w == cv(c) && f2 == fr && e == Seq::<Event>::empty(),
{
    let dty = t_place_ty(m, tb, b, dest);
    let mut fr = CFrame { locals: Vec::new(), slots: Vec::new() };
    let ghost fr0 = fv(fr);
    let r = e_leaf_call(m, tb, pol, key, g, dty, Vec::new(), &mut fr);
    proof {
        lemma_set_of(pol.declassify@, key@);
        lemma_set_of(pol.ghost_unit@, key@);
    }
    match r { Ok((c, _)) => Some(c), Err(_) => None }
}

pub open spec fn has_key(v: Seq<Vec<u8>>, k: Seq<u8>) -> bool { ctmir::policy::has(v, k) }

/// `binop` on two int arguments, for a `Wrapping` row.
fn e_wrapping(a: &mut Arena, op: &BinOp, it: &IntTy, x: usize, y: usize) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(x), old(a).has(y),
    ensures
        final(a).wf() && ext(*old(a), *final(a)),
        r matches Some(t) ==> final(a).has(t) && forall|q: Rho|
            #[trigger] val(final(a).ns@, q, t) == binop(*op, *it, val(old(a).ns@, q, x) as u128, val(old(a).ns@, q, y) as u128),
{
    let ghost a0 = *a;
    let w = match width(it) { Some(w) => w, None => return None };
    if !matches!(op, BinOp::Add | BinOp::Sub) { return None; }
    let x1 = tr(a, w, x);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let y1 = tr(a, w, y);
    let ghost a2 = *a;
    proof { lemma_ext(a1, a2); }
    let t = match t_binop(a, op, it, w, x1, y1) { Some(t) => t, None => return None };
    proof {
        lemma_ext(a2, *a);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == binop(*op, *it, val(a0.ns@, q, x) as u128, val(a0.ns@, q, y) as u128) by {
            let (u, v) = (val(a0.ns@, q, x), val(a0.ns@, q, y));
            assert(val(a1.ns@, q, y) == v);
            assert(val(a2.ns@, q, x1) == u as nat % md(w) && val(a2.ns@, q, y1) == v as nat % md(w));
        }
    }
    Some(t)
}

/// What `leaf_call` gives on `vs`, in any frame, is `w`, with the frame kept and no events.
pub open spec fn leaf_is(m: MirCrate, pol: CallPolicy, key: Seq<u8>, g: GenericArgs, dty: Option<Ty>, vs: Seq<Val>, w: Val) -> bool {
    forall|fr: Frame| (#[trigger] leaf_call(m, pol, key, g, dty, vs, fr)) matches Some((z, f2, e, x))
        ==> z == w && f2 == fr && e == Seq::<Event>::empty()
}

/// A leaf's result: `ghost_unit` or a `Wrapping` row; `declassify` and the other std rows are refused.
fn e_leaf_value(m: &MirCrate, tb: &Tabs, pol: &Policy, b: &Body, a: &mut Arena, key: &[u8], g: &GenericArgs, dest: &Place, vs: &Vec<SV>)
    -> (r: Option<SV>)
    requires tabs_ok(*m, *tb), old(a).wf(), svs_in(old(a).ns@, vs@),
    ensures
        final(a).wf() && ext(*old(a), *final(a)),
        r matches Some(w) ==> sv_in(final(a).ns@, w) && forall|q: Rho|
            leaf_is(*m, cpol(*pol), key@, *g, place_ty(*m, *b, *dest), svals(old(a).ns@, q, vs@), #[trigger] sval(final(a).ns@, q, w)),
{
    let ghost a1 = *a;
    if has_exec(&pol.declassify, key) { return None; }
    if has_exec(&pol.ghost_unit, key) {
        let c = match e_ghost(m, tb, pol, b, key, g, dest) { Some(c) => c, None => return None };
        let w = SV::C(c);
        proof {
            assert forall|q: Rho| leaf_is(*m, cpol(*pol), key@, *g, place_ty(*m, *b, *dest), svals(a1.ns@, q, vs@), #[trigger] sval(a.ns@, q, w)) by {}
        }
        return Some(w);
    }
    let (op, it) = match x_std_model(m, key, g) { Some(StdFn::Wrapping(op, it)) => (op, it), _ => return None };
    if vs.len() != 2 { return None; }
    let x = match &vs[0] { SV::Int(x) => *x, _ => return None };
    let y = match &vs[1] { SV::Int(y) => *y, _ => return None };
    proof { assert(sv_in(a.ns@, vs@[0]) && sv_in(a.ns@, vs@[1])); }
    let t = match e_wrapping(a, &op, &it, x, y) { Some(t) => t, None => return None };
    proof {
        lemma_set_of(pol.declassify@, key@);
        lemma_set_of(pol.ghost_unit@, key@);
        assert forall|q: Rho| leaf_is(*m, cpol(*pol), key@, *g, place_ty(*m, *b, *dest), svals(a1.ns@, q, vs@), #[trigger] sval(a.ns@, q, SV::Int(t))) by {
            let u = svals(a1.ns@, q, vs@);
            assert(u.len() == 2);
            assert(u[0] == sval(a1.ns@, q, vs@[0]) && u[1] == sval(a1.ns@, q, vs@[1]));
        }
    }
    Some(SV::Int(t))
}

fn e_leaf(m: &MirCrate, tb: &Tabs, pol: &Policy, b: &Body, a: &mut Arena, f: &mut SF, t: &TerminatorKind, es: &Vec<SE>, func: &Operand,
    args: &Vec<Operand>, dest: &Place, to: usize, j: usize, gargs: &GenericArgs, vs: Vec<SV>, Ghost(a0): Ghost<Arena>) -> (r: Option<ST>)
    requires
        tabs_ok(*m, *tb), old(a).wf(), a0.wf(), ext(a0, *old(a)), sf_in(a0.ns@, *old(f)), evs_in(a0.ns@, es@), svs_in(old(a).ns@, vs@),
        t matches TerminatorKind::Call { func: g, args: x, destination: d, target: Some(k), .. }
            && g == *func && x@ == args@ && d == *dest && k == to,
        callee_of(*m, *func) == Some((j as nat, *gargs)), j < m.insts@.len(), is_leaf(*m, cpol(*pol), m.insts@[j as int].key@, *gargs),
        forall|q: Rho| (#[trigger] eval_ops(*m, sframe(a0.ns@, q, *old(f)), args@, args@.len())) matches Some((w, e, k))
            ==> e == Seq::<Event>::empty() && w == svals(old(a).ns@, q, vs@),
    ensures
        r is Some ==> ext(*old(a), *final(a)),
        term_done(*m, *pol, *b, *t, a0, *old(f), es@, *final(a), *final(f), es@, r),
{
    hide(val);
    hide(eval_ops);
    hide(leaf_call);
    hide(is_leaf);
    let ghost a1 = *a;
    let ghost f0 = *f;
    let key = m.insts[j].key.as_slice();
    let w = match e_leaf_value(m, tb, pol, b, a, key, gargs, dest, &vs) { Some(w) => w, None => return None };
    proof {
        lemma_ext(a1, *a);
        assert forall|q: Rho, fuel: nat| #![trigger step_term(*m, cpol(*pol), *b, *t, sframe(a0.ns@, q, f0), fuel)]
            ({
                let fr = sframe(a0.ns@, q, f0);
                match step_term(*m, cpol(*pol), *b, *t, fr, fuel) {
                    Step::Jump(k, f2, e, _) => k == to && (eval_place(fr, *dest) matches Some((PRes::At(l), e2))
                        && store(fr, l, sval(a.ns@, q, w)) == Some(f2) && e == e2),
                    Step::Stop(Out::Done(_, _, _)) => false,
                    Step::Stop(_) => true,
                }
            }) by {
            let fr = sframe(a0.ns@, q, f0);
            let u = svals(a1.ns@, q, vs@);
            let v = sval(a.ns@, q, w);
            assert(leaf_is(*m, cpol(*pol), key@, *gargs, place_ty(*m, *b, *dest), u, v));
            lemma_leaf_step(*m, cpol(*pol), *b, *func, args@, *dest, to as nat, fr, fuel, j as nat, *gargs, u, v);
        }
    }
    e_leaf_write(m, pol, b, a, f, t, es, to, w, Ghost(a0), Ghost(*dest))
}

fn e_call(m: &MirCrate, tb: &Tabs, pol: &Policy, b: &Body, a: &mut Arena, f: &mut SF, t: &TerminatorKind, es: &mut Vec<SE>, func: &Operand,
    args: &Vec<Operand>, dest: &Place, to: usize) -> (r: Option<ST>)
    requires
        tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *old(f)), evs_in(old(a).ns@, old(es)@),
        t matches TerminatorKind::Call { func: g, args: x, destination: d, target: Some(k), .. }
            && g == *func && x@ == args@ && d == *dest && k == to,
    ensures
        r is Some ==> ext(*old(a), *final(a)),
        term_done(*m, *pol, *b, *t, *old(a), *old(f), old(es)@, *final(a), *final(f), final(es)@, r),
{
    let ghost a0 = *a;
    let (j, gargs) = match t_callee_of(m, tb, func) { Some(x) => x, None => return None };
    let vs = match e_ops(m, tb, a, f, args) { Some(v) => v, None => return None };
    proof { lemma_sframe_ext(a0, *a, *f); }
    if x_is_leaf(m, pol, m.insts[j].key.as_slice(), gargs) {
        if crate::tv_mir_leaf::has_ev(m, pol, m.insts[j].key.as_slice(), gargs) {
            return crate::tv_mir_leaf::e_leaf_ev(m, pol, b, a, f, t, es, func, args, dest, to, j, gargs, &vs, Ghost(a0));
        }
        e_leaf(m, tb, pol, b, a, f, t, es, func, args, dest, to, j, gargs, vs, Ghost(a0))
    } else {
        e_body(m, tb, pol, b, a, f, t, es, func, args, dest, to, j, gargs, vs, Ghost(a0))
    }
}

pub fn e_term(m: &MirCrate, tb: &Tabs, pol: &Policy, b: &Body, a: &mut Arena, f: &mut SF, t: &TerminatorKind, es: &mut Vec<SE>) -> (r: Option<ST>)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *old(f)), evs_in(old(a).ns@, old(es)@),
    ensures term_done(*m, *pol, *b, *t, *old(a), *old(f), old(es)@, *final(a), *final(f), final(es)@, r),
{
    match t {
        TerminatorKind::Goto { .. } | TerminatorKind::Return | TerminatorKind::Unreachable | TerminatorKind::Abort =>
            e_goto(m, pol, b, a, f, t, es),
        TerminatorKind::SwitchInt { discr, targets } => e_switch(m, tb, pol, b, a, f, t, es, discr, targets),
        TerminatorKind::Assert { cond, expected, target, .. } => e_assert(m, tb, pol, b, a, f, t, es, cond, *expected, *target),
        TerminatorKind::Drop { place, target, .. } => e_drop(m, tb, pol, b, a, f, t, es, place, *target),
        TerminatorKind::Call { func, args, destination, target: Some(to), .. } =>
            e_call(m, tb, pol, b, a, f, t, es, func, args, destination, *to),
        _ => None,
    }
}

/// The arena grows by the arguments' terms only: the waiting frame `f` still gives them.
#[verifier::spinoff_prover]
pub fn e_ret(m: &MirCrate, tb: &Tabs, a: &mut Arena, f: &mut SF, t: &TerminatorKind, cf: &SF, es: &Vec<SE>) -> (r: bool)
    requires tabs_ok(*m, *tb), old(a).wf(), sf_in(old(a).ns@, *old(f)), sf_in(old(a).ns@, *cf), evs_in(old(a).ns@, es@),
    ensures
        r ==> final(a).wf() && ext(*old(a), *final(a)) && sf_in(final(a).ns@, *final(f)) && evs_in(final(a).ns@, es@) && forall|q: Rho|
            (#[trigger] after_call(*m, *t, sframe(old(a).ns@, q, *old(f)), sframe(old(a).ns@, q, *cf))) matches Some((f2, e))
            ==> f2 == sframe(final(a).ns@, q, *final(f)) && grew_by(old(a).ns@, es@, final(a).ns@, es@, q, e),
{
    hide(eval_ops);
    hide(eval_place);
    hide(write_back);
    hide(inst_body);
    hide(store);
    hide(callee_of);
    let ghost (a0, f0) = (*a, *f);
    let (func, args, dest) = match t { TerminatorKind::Call { func, args, destination, .. } => (func, args, destination), _ => return false };
    if cf.locals.len() == 0 { return false; }
    let (j, _) = match t_callee_of(m, tb, func) { Some(x) => x, None => return false };
    let cb = match t_inst_body(m, tb, j) { Some(b) => b, None => return false };
    let vs = match e_ops(m, tb, a, f, args) { Some(v) => v, None => return false };
    if vs.len() >= cb.locals.len() { return false; }
    let ghost ns = a.ns@;
    proof { lemma_sframe_ext(a0, *a, f0); lemma_sframe_ext(a0, *a, *cf); }
    let l = match x_loc(Ghost(a.ns@), f, dest, dest.projection.len()) { Some(l) => l, None => return false };
    if !e_back(m, tb, cb, Ghost(a.ns@), f, &vs, &cf.slots) { return false; }
    let ghost f1 = *f;
    let v = sv_clone(&cf.locals[0]);
    proof { assert(sv_in(ns, cf.locals@[0])); }
    if !write_loc(Ghost(a.ns@), f, &l, v) { return false; }
    proof {
        assert(evs_in(a.ns@, es@));
        assert forall|q: Rho| true implies ((#[trigger] after_call(*m, *t, sframe(a0.ns@, q, f0), sframe(a0.ns@, q, *cf))) matches Some((f2, e))
            ==> f2 == sframe(a.ns@, q, *f) && grew_by(a0.ns@, es@, a.ns@, es@, q, e)) by {
            let (fr, c) = (sframe(ns, q, f0), sframe(ns, q, *cf));
            assert(fr == sframe(a0.ns@, q, f0) && c == sframe(a0.ns@, q, *cf));
            assert(c.locals[0] == sval(ns, q, cf.locals@[0]) && c.slots == svals(ns, q, cf.slots@));
            assert(sv_same(cf.locals@[0], v) && sval(ns, q, v) == c.locals[0]);
            lemma_sevs_ext(a0, *a, q, es@);
            assert(sevs(ns, q, es@) + Seq::<Event>::empty() =~= sevs(ns, q, es@));
            if after_call(*m, *t, fr, c) is Some {
                let ws = eval_ops(*m, fr, args@, args@.len())->Some_0.0;
                assert(eval_ops(*m, sframe(a0.ns@, q, f0), args@, args@.len()) is Some);
                assert(ws == svals(ns, q, vs@));
                assert(eval_place(fr, *dest) is Some && eval_place(fr, *dest)->Some_0 == (PRes::At(ctmir::interp_val::loc_v(l)), Seq::<Event>::empty())) by { reveal(eval_place); }
                assert(write_back(*m, *cb, fr, svals(ns, q, vs@), svals(ns, q, cf.slots@), vs@.len()) == Some(sframe(ns, q, f1)));
                assert(store(sframe(ns, q, f1), ctmir::interp_val::loc_v(l), sval(ns, q, v)) == Some(sframe(ns, q, *f)));
            }
        }
    }
    true
}

} // verus!

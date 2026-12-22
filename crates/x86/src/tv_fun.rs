//! A function (docs/x86/design.md §8): the checker makes the entry cut itself, checks every cut's segment and derives the row's claim by
//! induction on MIR fuel along the cuts (`lemma_follow`). `check_fn` also says whether the segments' leaks are a function of the MIR trace.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::abi::{ctx_of, World};
use crate::elf::Image;
use crate::mem_img::holds_x;
#[cfg(verus_keep_ghost)]
use crate::mem_img::{holds, lemma_holds, lemma_returned};
#[cfg(verus_keep_ghost)]
use crate::mem_run::{goes, lemma_goes_trans, Fix};
#[cfg(verus_keep_ghost)]
use crate::refine::*;
use crate::refine::Row;
use crate::state::{Leak, MState};
use crate::tv_cut::*;
use crate::tv_entry::*;
use crate::tv_leak::*;
use crate::tv_mir::sym_entry;
use crate::tv_mt::Mx;
use crate::tv_mx::*;
use crate::tv_seg::*;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{Event, Frame, Val};
use ctmir::eval_tab::{t_inst_body, Tabs};
#[cfg(verus_keep_ghost)]
use ctmir::eval_tab::tabs_ok;
use ctmir::mir::*;
use ctmir::policy::Policy;
#[cfg(verus_keep_ghost)]
use ctmir::policy::cpol;
#[cfg(verus_keep_ghost)]
use ctmir::sem::{in_subset, mir_entry, mir_run, run_block, Out};
#[cfg(verus_keep_ghost)]
use ctmir::sem_subset::theorem_in_subset_no_unsup;
#[cfg(verus_keep_ghost)]
use crate::step::{Env, Ctx};
use vstd::prelude::*;

verus! {

// ---- along the cuts ----

/// Every cut's segment is checked: `p` has its tree, over an arena that extends the cut's.
pub open spec fn segs_ok(m: MirCrate, pol: Policy, b: Body, cx: Cx, cuts: Seq<Cut>, p: Prog) -> bool {
    p.cuts.len() == cuts.len() && forall|c: int| 0 <= c < cuts.len() ==> seg_at(m, pol, b, cx, cuts, p, #[trigger] p.cuts[c], c)
}

pub open spec fn seg_at(m: MirCrate, pol: Policy, b: Body, cx: Cx, cuts: Seq<Cut>, p: Prog, pc: PCut, c: int) -> bool {
    ext(cuts[c].a, pc.a) && seg_ok(m, pol, b, cx, cuts, cuts[c], pc.a.ns@, pc.t)
}

pub open spec fn fls_of(cuts: Seq<Cut>) -> Seq<Seq<bool>> { Seq::new(cuts.len(), |c: int| cuts[c].fl@) }

/// The leaks of every segment are ones the interpreter can evaluate.
pub open spec fn all_pub(cuts: Seq<Cut>, p: Prog) -> bool {
    forall|c: int| 0 <= c < cuts.len() ==> cut_pub(cuts, #[trigger] p.cuts[c], c)
}

pub open spec fn cut_pub(cuts: Seq<Cut>, pc: PCut, c: int) -> bool {
    cuts[c].fl@.len() == V_CUT + cuts[c].src@.len() && cuts[c].fl@[0] && pt_pub(pc.a.ns@, fls_of(cuts), cuts[c].fl@, seq![], false, pc.t)
}

/// The machine returns from `s` with the result of `fr`, and leaks what the interpreter says if `pb`.
pub open spec fn fin(z: Fix, cx: Cx, p: Prog, pb: bool, c: nat, vars: Seq<u64>, lay: Layout, s0: MState, s: MState, fr: Frame, tr: Seq<Event>, r: (MState, nat, Seq<Leak>)) -> bool {
    goes(z, s, r.0, r.2, r.1) && at_ret(cx.rk, fr, lay, s0, r.0) && (pb ==> r.2 == li(p, c, vars, tr))
}

proof fn lemma_li(p: Prog, c: nat, vars: Seq<u64>, t: Seq<Event>)
    requires c < p.cuts.len(),
    ensures li(p, c, vars, t) == walk(p, t.len(), p.cuts[c as int].t, p.cuts[c as int].a.ns@, vars, seq![], t),
{
}

#[verifier::spinoff_prover]
proof fn lemma_follow(m: MirCrate, pol: Policy, b: Body, cx: Cx, cuts: Seq<Cut>, p: Prog, pb: bool, c: nat, q: Rho, vars: Seq<u64>, z: Fix, lay: Layout, s0: MState, s: MState,
    f0: Frame, fuel: nat, fr: Frame, tr: Seq<Event>, k: nat) -> (r: (MState, nat, Seq<Leak>))
    requires
        segs_ok(m, pol, b, cx, cuts, p), pb ==> all_pub(cuts, p), c < cuts.len(), fixed(cx, z, lay, s0),
        at_cut(cuts[c as int], q, lay, s0, f0, s), run_block(m, cpol(pol), b, cuts[c as int].bb as nat, f0, fuel) == Out::Done(fr, tr, k),
        pb ==> agree(q, vars, cuts[c as int].fl@),
    ensures fin(z, cx, p, pb, c, vars, lay, s0, s, fr, tr, r),
    decreases fuel,
{
    hide(run_block);
    hide(fixed);
    hide(at_ret);
    hide(li);
    hide(walk);
    hide(pt_pub);
    hide(pend);
    let cu = cuts[c as int];
    let (ns, w) = (p.cuts[c as int].a.ns@, p.cuts[c as int].t);
    assert(seg_at(m, pol, b, cx, cuts, p, p.cuts[c as int], c as int));
    assert(f0 == sframe(cu.a.ns@, q, cu.f));
    let (ev, ls, en) = pend(ns, q, w);
    assert(seg_end(z, cx, m, pol, b, cuts, q, ns, lay, s0, s, fuel, fr, tr, ev, ls, en));
    let (s2, n) = choose|s2: MState, n: nat| #[trigger] goes(z, s, s2, ls, n) && match en {
        XE::End => tr == ev && at_ret(cx.rk, fr, lay, s0, s2),
        XE::Goto(c, ids) => c < cuts.len() && goes_next(m, pol, b, cuts[c as int], q, ns, lay, s0, s2, fuel, fr, tr, ev, ids),
        XE::Dead => false,
    };
    let fls = fls_of(cuts);
    match en {
        XE::End => {
            if pb {
                assert(cut_pub(cuts, p.cuts[c as int], c as int));
                let nv = lemma_walk(p, fls, tr.len(), w, ns, q, vars, cu.fl@, seq![], seq![], false, seq![]);
                assert(ev + Seq::<Event>::empty() =~= tr);
                assert(ls + Seq::<Leak>::empty() =~= ls);
                lemma_li(p, c, vars, tr);
                assert(ls == li(p, c, vars, tr));
            }
            (s2, n, ls)
        },
        XE::Goto(c2, ids) => {
            let c2k = cuts[c2 as int];
            let (q2, f2, g2) = choose|q2: Rho, f2: nat, g2: Frame| q2.vars == next_vars(ns, q, ids) && #[trigger] next_seg(m, pol, b, c2k, q2, lay, s0, s2, fuel, fr, tr, ev, f2, g2);
            let o2 = run_block(m, cpol(pol), b, c2k.bb as nat, g2, f2);
            let t2 = o2->Done_1;
            let nv = if pb {
                assert(cut_pub(cuts, p.cuts[c as int], c as int));
                let nv = lemma_walk(p, fls, tr.len(), w, ns, q, vars, cu.fl@, seq![], seq![], false, t2);
                assert(fls[c2 as int] == c2k.fl@);
                nv
            } else { seq![] };
            let r = lemma_follow(m, pol, b, cx, cuts, p, pb, c2 as nat, q2, nv, z, lay, s0, s2, g2, f2, fr, t2, o2->Done_2);
            lemma_goes_trans(z, s, s2, r.0, ls, n, r.2, r.1);
            if pb { lemma_li(p, c, vars, tr); assert(ls + r.2 == li(p, c, vars, tr)); }
            (r.0, n + r.1, ls + r.2)
        },
        XE::Dead => arbitrary(),
    }
}

// ---- the claim ----

/// The variables the interpreter has at the entry.
pub open spec fn vars0(lay: Layout) -> Seq<u64> {
    Seq::new(V_CUT as nat, |k: int| if k == 0 { lay.base } else if k == 1 { lay.fs } else if k == 2 { lay.ret } else if k == 3 { lay.rsp } else { 0 })
}

/// The leakage function of the trees `p`.
pub open spec fn leak_p(p: Prog) -> LeakFn { |e: Env, lay: Layout, t: Seq<Event>| li(p, 0, vars0(lay), t) }

pub open spec fn leak_o(p: Prog, pb: bool) -> Option<LeakFn> { if pb { Some(leak_p(p)) } else { None } }

proof fn lemma_leak_mono(p: Prog)
    ensures leak_mono(leak_p(p)),
{
    let g = leak_p(p);
    assert forall|e: Env, lay: Layout, t: Seq<Event>, j: int| 0 <= j <= t.len() implies prefix(#[trigger] g(e, lay, t.take(j)), g(e, lay, t)) by {
        lemma_mono(p, 0, vars0(lay), t, j);
    }
}

/// The entry cut: block 0, the entry's registers, the frame of the arguments.
pub open spec fn cut0_ok(m: MirCrate, r: Row, c: Cut) -> bool {
    c.bb == 0 && c.src@.len() == 0 && forall|w: World, e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState, q: Rho|
        w.m == m && #[trigger] entry(w, r, e, lay, a, sl, s) && #[trigger] pin(q, lay, s) && q.vars.len() == V_CUT
            ==> at_cut(c, q, lay, s, mir_entry(m, r.inst as nat, a, sl), s)
}

pub open spec fn fl0(fl: Seq<bool>) -> bool { fl.len() == V_CUT && forall|k: int| 0 <= k < V_CUT && #[trigger] fl[k] ==> k < 4 }

pub open spec fn q0(lay: Layout, s: MState) -> Rho {
    Rho { vars: Seq::new(V_CUT as nat, |k: int| if k < 4 { vars0(lay)[k] } else { s.gpr[k - 4] }), mem: s.mem, vals: seq![] }
}

pub open spec fn fix_of(w: World, r: Row, cx: Cx, e: Env, lay: Layout) -> Fix {
    Fix { ctx: ctx_of(w.img, lay), e, ret: lay.ret, rsp0: lay.rsp, at: crate::state::wrap(lay.base + r.sym), bs: cx.code@ }
}

/// What the checker knows of the row.
pub open spec fn row_facts(w: World, r: Row, pol: Policy, b: Body, cx: Cx, cuts: Seq<Cut>, p: Prog, pb: bool, en: En) -> bool {
    &&& w.cp == cpol(pol) && ctmir::sem::inst_body(w.m, r.inst as nat) == Some(b) && in_subset(w.m, w.cp, r.inst as nat)
    &&& segs_ok(w.m, pol, b, cx, cuts, p) && cuts.len() > 0 && cut0_ok(w.m, r, cuts[0])
    &&& pb ==> all_pub(cuts, p) && fl0(cuts[0].fl@)
    &&& en_ok(w.m, r.inst as nat, en) && ex_ok(w.m, r.inst as nat, cx.rk)
    &&& cx.sym == r.sym && cx.stk <= r.stk && holds(w.img, r.sym, cx.code@)
}

#[verifier::spinoff_prover]
proof fn lemma_enter(w: World, r: Row, cx: Cx, en: En, c0: Cut, e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState)
    requires
        en_ok(w.m, r.inst as nat, en), cut0_ok(w.m, r, c0), cx.sym == r.sym, cx.stk <= r.stk, holds(w.img, r.sym, cx.code@), entry(w, r, e, lay, a, sl, s),
    ensures
        fixed(cx, fix_of(w, r, cx, e, lay), lay, s), at_cut(c0, q0(lay, s), lay, s, mir_entry(w.m, r.inst as nat, a, sl), s),
{
    hide(entry);
    hide(at_cut);
    hide(holds);
    hide(crate::elf::loaded);
    let q = q0(lay, s);
    assert(lay.rsp == s.gpr[4] && lay.ret == crate::state::le_bytes(s.mem, s.gpr[4], 8) && r.stk <= lay.stk) by { lemma_entry_parts(w, r, e, lay, a, sl, s); }
    lemma_pin0(lay, s);
    assert(svals(en.a.ns@, q, en.args@) == a);
    lemma_holds(w.img, r.sym, fix_of(w, r, cx, e, lay), lay.base, s);
}

proof fn lemma_pin0(lay: Layout, s: MState)
    ensures pin(q0(lay, s), lay, s),
{
}

proof fn lemma_entry_parts(w: World, r: Row, e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState)
    requires entry(w, r, e, lay, a, sl, s),
    ensures lay.rsp == s.gpr[4], lay.ret == crate::state::le_bytes(s.mem, s.gpr[4], 8), r.stk <= lay.stk,
{
}

proof fn lemma_agree0(lay: Layout, s: MState, fl: Seq<bool>)
    requires fl0(fl),
    ensures agree(q0(lay, s), vars0(lay), fl),
{
}

/// A completed run of the machine code as `refine` states it.
#[verifier::spinoff_prover]
proof fn lemma_fin(w: World, r: Row, cx: Cx, p: Prog, pb: bool, e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState, fr: Frame, t: Seq<Event>, x: (MState, nat, Seq<Leak>))
    requires
        ex_ok(w.m, r.inst as nat, cx.rk), entry(w, r, e, lay, a, sl, s), fin(fix_of(w, r, cx, e, lay), cx, p, pb, 0, vars0(lay), lay, s, s, fr, t, x),
    ensures returns_as(w, r.inst as nat, leak_o(p, pb), e, lay, s, fr, t, x.1),
{
    hide(entry);
    hide(crate::abi::exit_rel);
    hide(li);
    hide(crate::step::run);
    lemma_returned(fix_of(w, r, cx, e, lay), s, x.0, x.2, x.1);
}

/// The claim for one call.
pub open spec fn call_ok(w: World, r: Row, f: Option<LeakFn>, e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState, fuel: nat) -> bool {
    match mir_out(w, r, a, sl, fuel) {
        Out::Done(fr, t, _) => exists|n: nat| #[trigger] returns_as(w, r.inst as nat, f, e, lay, s, fr, t, n),
        Out::Unsup => false,
        Out::Panic | Out::Fuel => true,
    }
}

/// The run of a call MIR completes.
#[verifier::spinoff_prover]
proof fn lemma_run_fin(w: World, r: Row, pol: Policy, b: Body, cx: Cx, cuts: Seq<Cut>, p: Prog, pb: bool, e: Env, lay: Layout, s: MState, f0: Frame, fuel: nat, fr: Frame, t: Seq<Event>, k: nat) -> (x: (MState, nat, Seq<Leak>))
    requires
        segs_ok(w.m, pol, b, cx, cuts, p), cuts.len() > 0, cuts[0].bb == 0, pb ==> all_pub(cuts, p) && fl0(cuts[0].fl@),
        fixed(cx, fix_of(w, r, cx, e, lay), lay, s), at_cut(cuts[0], q0(lay, s), lay, s, f0, s),
        run_block(w.m, cpol(pol), b, 0, f0, fuel) == Out::Done(fr, t, k),
    ensures fin(fix_of(w, r, cx, e, lay), cx, p, pb, 0, vars0(lay), lay, s, s, fr, t, x),
{
    hide(run_block);
    hide(segs_ok);
    hide(all_pub);
    hide(at_cut);
    hide(fixed);
    hide(fin);
    hide(agree);
    hide(q0);
    hide(vars0);
    if pb { lemma_agree0(lay, s, cuts[0].fl@); }
    lemma_follow(w.m, pol, b, cx, cuts, p, pb, 0, q0(lay, s), vars0(lay), fix_of(w, r, cx, e, lay), lay, s, s, f0, fuel, fr, t, k)
}

proof fn lemma_out(w: World, r: Row, b: Body, a: Seq<Val>, sl: Seq<Val>, fuel: nat)
    requires ctmir::sem::inst_body(w.m, r.inst as nat) == Some(b), in_subset(w.m, w.cp, r.inst as nat),
    ensures mir_out(w, r, a, sl, fuel) == run_block(w.m, w.cp, b, 0, mir_entry(w.m, r.inst as nat, a, sl), fuel), !(mir_out(w, r, a, sl, fuel) is Unsup),
{
    theorem_in_subset_no_unsup(w.m, w.cp, r.inst as nat, mir_entry(w.m, r.inst as nat, a, sl), fuel);
}

#[verifier::spinoff_prover]
proof fn lemma_call(w: World, r: Row, pol: Policy, b: Body, cx: Cx, cuts: Seq<Cut>, p: Prog, pb: bool, en: En, e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState, fuel: nat)
    requires row_facts(w, r, pol, b, cx, cuts, p, pb, en), entry(w, r, e, lay, a, sl, s),
    ensures call_ok(w, r, leak_o(p, pb), e, lay, a, sl, s, fuel),
{
    lemma_out(w, r, b, a, sl, fuel);
    if let Out::Done(fr, t, k) = mir_out(w, r, a, sl, fuel) {
        lemma_enter(w, r, cx, en, cuts[0], e, lay, a, sl, s);
        let x = lemma_run_fin(w, r, pol, b, cx, cuts, p, pb, e, lay, s, mir_entry(w.m, r.inst as nat, a, sl), fuel, fr, t, k);
        lemma_fin(w, r, cx, p, pb, e, lay, a, sl, s, fr, t, x);
    }
}

pub proof fn lemma_claim(w: World, r: Row, pol: Policy, b: Body, cx: Cx, cuts: Seq<Cut>, p: Prog, pb: bool, en: En)
    requires row_facts(w, r, pol, b, cx, cuts, p, pb, en),
    ensures fn_refines(w, r, leak_o(p, pb)),
{
    let f = leak_o(p, pb);
    lemma_leak_mono(p);
    assert(in_subset(w.m, w.cp, r.inst as nat));
    lemma_calls(w, r, pol, b, cx, cuts, p, pb, en);
    lemma_refines(w, r, f);
}

#[verifier::spinoff_prover]
proof fn lemma_calls(w: World, r: Row, pol: Policy, b: Body, cx: Cx, cuts: Seq<Cut>, p: Prog, pb: bool, en: En)
    requires row_facts(w, r, pol, b, cx, cuts, p, pb, en),
    ensures all_calls(w, r, leak_o(p, pb)),
{
    let f = leak_o(p, pb);
    assert forall|e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState, fuel: nat| entry(w, r, e, lay, a, sl, s) implies #[trigger] call_ok(w, r, f, e, lay, a, sl, s, fuel) by {
        lemma_call(w, r, pol, b, cx, cuts, p, pb, en, e, lay, a, sl, s, fuel);
    }
}

pub open spec fn all_calls(w: World, r: Row, f: Option<LeakFn>) -> bool {
    forall|e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState, fuel: nat| entry(w, r, e, lay, a, sl, s) ==> #[trigger] call_ok(w, r, f, e, lay, a, sl, s, fuel)
}

#[verifier::spinoff_prover]
proof fn lemma_refines(w: World, r: Row, f: Option<LeakFn>)
    requires in_subset(w.m, w.cp, r.inst as nat), f matches Some(g) ==> leak_mono(g), all_calls(w, r, f),
    ensures fn_refines(w, r, f),
{
    assert forall|e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState, fuel: nat|
        #![trigger entry(w, r, e, lay, a, sl, s), mir_out(w, r, a, sl, fuel)]
        entry(w, r, e, lay, a, sl, s) implies match mir_out(w, r, a, sl, fuel) {
            Out::Done(fr, t, _) => exists|n: nat| #[trigger] returns_as(w, r.inst as nat, f, e, lay, s, fr, t, n),
            Out::Unsup => false,
            Out::Panic | Out::Fuel => true,
        } by { assert(call_ok(w, r, f, e, lay, a, sl, s, fuel)); }
}

} // verus!

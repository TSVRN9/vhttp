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
use crate::tv_rom::*;
use crate::tv_seg::*;
use crate::tv_shape::Ends;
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
    p.cuts.len() == cuts.len() && forall|c: int| 0 <= c < cuts.len() ==> seg_at(m, pol, b, cx, cuts, #[trigger] p.cuts[c], c)
}

pub open spec fn seg_at(m: MirCrate, pol: Policy, b: Body, cx: Cx, cuts: Seq<Cut>, pc: PCut, c: int) -> bool {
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
    goes(z, s, r.0, r.2, r.1) && at_ret(cx.rk, cx.en, cx.gs@, fr, lay, s0, r.0) && (pb ==> r.2 == li(p, c, vars, tr))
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
        segs_ok(m, pol, b, cx, cuts, p), pb ==> all_pub(cuts, p), c < cuts.len(), fixed(cx, q, z, lay, s0),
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
    assert(seg_at(m, pol, b, cx, cuts, p.cuts[c as int], c as int));
    assert(f0 == sframe(cu.a.ns@, q, cu.f));
    let (ev, ls, en) = pend(ns, q, w);
    assert(seg_end(z, cx, m, pol, b, cuts, q, ns, lay, s0, s, fuel, fr, tr, ev, ls, en));
    let (s2, n) = choose|s2: MState, n: nat| #[trigger] goes(z, s, s2, ls, n) && match en {
        XE::End => tr == ev && at_ret(cx.rk, cx.en, cx.gs@, fr, lay, s0, s2),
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
            let (q2, f2, g2) = choose|q2: Rho, f2: nat, g2: Frame| q2.vars == next_vars(ns, q, ids) && q2.gs == q.gs && #[trigger] next_seg(m, pol, b, c2k, q2, lay, s0, s2, fuel, fr, tr, ev, f2, g2);
            let o2 = run_block(m, cpol(pol), b, c2k.bb as nat, g2, f2);
            let t2 = o2->Done_1;
            let nv = if pb {
                assert(cut_pub(cuts, p.cuts[c as int], c as int));
                let nv = lemma_walk(p, fls, tr.len(), w, ns, q, vars, cu.fl@, seq![], seq![], false, t2);
                assert(fls[c2 as int] == c2k.fl@);
                nv
            } else { seq![] };
            assert(fixed(cx, q2, z, lay, s0)) by { reveal(fixed); }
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
pub open spec fn vars0(gs: Seq<Rg>, lay: Layout) -> Seq<u64> {
    Seq::new(V_CUT as nat, |k: int| if k == 0 { lay.base } else if k == 1 { lay.fs } else if k == 2 { lay.ret } else if k == 3 { lay.rsp }
        else { match gs_word(gs, lay, k - 4) { Some(x) => x, None => 0 } })
}

/// Register `r` at entry, if it is an address or length word of a region: public, for `lay.ptrs` has it.
pub open spec fn gs_word(gs: Seq<Rg>, lay: Layout, r: int) -> Option<u64>
    decreases gs.len(),
{
    if gs.len() == 0 { None }
    else if gs.last().p == r { Some(lay.ptrs[gs.last().arg as int][0]) }
    else if gs.last().len == RLen::Reg(r as usize) && 0 <= r < 16 { Some(lay.ptrs[gs.last().arg as int][1]) }
    else { gs_word(gs.drop_last(), lay, r) }
}

/// Whether some region names register `r`.
pub open spec fn gs_has(gs: Seq<Rg>, r: int) -> bool { exists|k: int| 0 <= k < gs.len() && ((#[trigger] gs[k]).p == r || (gs[k].len matches RLen::Reg(x) && x == r)) }

/// What one region says of the words of its registers.
proof fn lemma_rg_word(g: Rg, lay: Layout, s: MState)
    requires rg_ok(g, lay, s),
    ensures
        g.p < 16 ==> g.arg < lay.ptrs.len() && lay.ptrs[g.arg as int].len() >= 1 && lay.ptrs[g.arg as int][0] == s.gpr[g.p as int],
        g.len matches RLen::Reg(r) ==> g.arg < lay.ptrs.len() && lay.ptrs[g.arg as int].len() >= 2 && lay.ptrs[g.arg as int][1] == s.gpr[r as int],
{
    hide(rom_ok);
}

#[verifier::spinoff_prover]
proof fn lemma_gs_word(gs: Seq<Rg>, lay: Layout, s: MState, r: int)
    requires rgs_ok(gs, lay, s), gs_has(gs, r), 0 <= r < 16,
    ensures gs_word(gs, lay, r) == Some(s.gpr[r]),
    decreases gs.len(),
{
    hide(rg_ok);
    hide(apart);
    let l = gs.last();
    assert(rg_ok(gs[gs.len() - 1], lay, s));
    lemma_rg_word(l, lay, s);
    if l.p != r && !(l.len matches RLen::Reg(x) && x == r) {
        let k = choose|k: int| 0 <= k < gs.len() && ((#[trigger] gs[k]).p == r || (gs[k].len matches RLen::Reg(x) && x == r));
        assert(gs.drop_last()[k] == gs[k]);
        assert forall|j: int| 0 <= j < gs.drop_last().len() implies rg_ok(#[trigger] gs.drop_last()[j], lay, s) by { assert(gs.drop_last()[j] == gs[j]); }
        assert(apart(gs.drop_last(), s)) by { reveal(apart); assert(forall|j: int| 0 <= j < gs.drop_last().len() ==> gs.drop_last()[j] == gs[j]); }
        lemma_gs_word(gs.drop_last(), lay, s, r);
    }
}

/// The leakage function of the trees `p`.
pub open spec fn leak_p(p: Prog) -> LeakFn { |e: Env, lay: Layout, t: Seq<Event>| li(p, 0, vars0(p.gs, lay), t) }

pub open spec fn leak_o(p: Prog, pb: bool) -> Option<LeakFn> { if pb { Some(leak_p(p)) } else { None } }

proof fn lemma_leak_mono(p: Prog)
    ensures leak_mono(leak_p(p)),
{
    let g = leak_p(p);
    assert forall|e: Env, lay: Layout, t: Seq<Event>, j: int| 0 <= j <= t.len() implies prefix(#[trigger] g(e, lay, t.take(j)), g(e, lay, t)) by {
        lemma_mono(p, 0, vars0(p.gs, lay), t, j);
    }
}

/// The entry cut: block 0, the entry's registers, the frame of the arguments.
pub open spec fn cut0_ok(m: MirCrate, r: Row, c: Cut) -> bool {
    c.bb == 0 && c.src@.len() == 0 && forall|w: World, e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState, q: Rho|
        w.m == m && #[trigger] entry(w, r, e, lay, a, sl, s) && #[trigger] pin(q, lay, s) && q.mem == s.mem && q.vals == a && q.vars.len() == V_CUT
            ==> at_cut(c, q, lay, s, mir_entry(m, r.inst as nat, a, sl), s)
}

pub open spec fn fl0(gs: Seq<Rg>, fl: Seq<bool>) -> bool { fl.len() == V_CUT && forall|k: int| 0 <= k < V_CUT && #[trigger] fl[k] ==> k < 4 || gs_has(gs, k - 4) }

pub open spec fn q0(gs: Seq<Rg>, lay: Layout, s: MState, a: Seq<Val>) -> Rho {
    Rho { vars: Seq::new(V_CUT as nat, |k: int| if k < 4 { vars0(seq![], lay)[k] } else { s.gpr[k - 4] }), mem: s.mem, vals: a, gs }
}

pub open spec fn fix_of(w: World, r: Row, cx: Cx, e: Env, lay: Layout) -> Fix {
    Fix { ctx: ctx_of(w.img, lay), e, ret: lay.ret, rsp0: lay.rsp, sp: lay.rsp, at: crate::state::wrap(lay.base + r.sym), bs: cx.code@ }
}

/// What the checker knows of the row.
pub open spec fn row_facts(w: World, r: Row, pol: Policy, b: Body, cx: Cx, cuts: Seq<Cut>, p: Prog, pb: bool, en: En) -> bool {
    &&& w.cp == cpol(pol) && ctmir::sem::inst_body(w.m, r.inst as nat) == Some(b) && in_subset(w.m, w.cp, r.inst as nat)
    &&& segs_ok(w.m, pol, b, cx, cuts, p) && cuts.len() > 0 && cut0_ok(w.m, r, cuts[0])
    &&& pb ==> all_pub(cuts, p) && fl0(cx.gs@, cuts[0].fl@)
    &&& en_ok(w.m, r.inst as nat, en) && ex_ok(w.m, r.inst as nat, cx.rk, cx.en, cx.gs@)
    &&& p.gs == cx.gs@ && grown(w.img, en.gs@, cx.gs@) && cx.sym == r.sym && cx.stk <= r.stk && holds(w.img, r.sym, cx.code@)
}

#[verifier::spinoff_prover]
proof fn lemma_enter(w: World, r: Row, cx: Cx, en: En, c0: Cut, e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState)
    requires
        en_ok(w.m, r.inst as nat, en), cut0_ok(w.m, r, c0), grown(w.img, en.gs@, cx.gs@), cx.sym == r.sym, cx.stk <= r.stk, holds(w.img, r.sym, cx.code@), entry(w, r, e, lay, a, sl, s),
    ensures
        fixed(cx, q0(cx.gs@, lay, s, a), fix_of(w, r, cx, e, lay), lay, s), at_cut(c0, q0(cx.gs@, lay, s, a), lay, s, mir_entry(w.m, r.inst as nat, a, sl), s),
{
    hide(entry);
    hide(at_cut);
    hide(holds);
    hide(crate::elf::loaded);
    let q = q0(cx.gs@, lay, s, a);
    assert(lay.rsp == s.gpr[4] && lay.ret == crate::state::le_bytes(s.mem, s.gpr[4], 8) && r.stk <= lay.stk) by { lemma_entry_parts(w, r, e, lay, a, sl, s); }
    assert(pinv(q, lay, s));
    assert(rgs_ok(en.gs@, lay, s) && mem_rel(lay, s, s));
    assert(rgs_ok(cx.gs@, lay, s)) by { reveal(grown); assert(crate::elf::loaded(w.img, lay.base, s)) by { lemma_entry_loaded(w, r, e, lay, a, sl, s); } lemma_roms(w.img, en.gs@, cx.gs@, lay, s); }
    lemma_pin0(cx.gs@, lay, s, a);
    assert(svals(en.a.ns@, q, en.args@) == a);
    lemma_holds(w.img, r.sym, fix_of(w, r, cx, e, lay), lay.base, s);
}

proof fn lemma_pin0(gs: Seq<Rg>, lay: Layout, s: MState, a: Seq<Val>)
    requires rgs_ok(gs, lay, s),
    ensures pin(q0(gs, lay, s, a), lay, s),
{
}

proof fn lemma_entry_parts(w: World, r: Row, e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState)
    requires entry(w, r, e, lay, a, sl, s),
    ensures lay.rsp == s.gpr[4], lay.ret == crate::state::le_bytes(s.mem, s.gpr[4], 8), r.stk <= lay.stk,
{
}

proof fn lemma_entry_loaded(w: World, r: Row, e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState)
    requires entry(w, r, e, lay, a, sl, s),
    ensures crate::elf::loaded(w.img, lay.base, s),
{
}

/// Words of the image added to the regions change neither the return nor the public variables of the entry.
#[verifier::spinoff_prover]
proof fn lemma_grown(img: Image, m: MirCrate, i: nat, rk: RK, en: Ends, gs: Seq<Rg>, all: Seq<Rg>, fl: Seq<bool>)
    requires grown(img, gs, all), ex_ok(m, i, rk, en, gs), fl0(gs, fl),
    ensures ex_ok(m, i, rk, en, all), fl0(all, fl),
{
    hide(entry);
    hide(crate::abi::exit_rel);
    reveal(grown);
    assert forall|k: int| 0 <= k < V_CUT && #[trigger] fl[k] implies k < 4 || gs_has(all, k - 4) by {
        if k >= 4 {
            let j = choose|j: int| 0 <= j < gs.len() && ((#[trigger] gs[j]).p == k - 4 || (gs[j].len matches RLen::Reg(x) && x == k - 4));
            assert(all.take(gs.len() as int)[j] == all[j]);
        }
    }
    assert forall|w: World, r: Row, e: Env, lay: Layout, args: Seq<Val>, sl: Seq<Val>, s: MState, fr: Frame, s2: MState|
        w.m == m && r.inst == i && #[trigger] entry(w, r, e, lay, args, sl, s) && #[trigger] at_ret(rk, en, all, fr, lay, s, s2) implies crate::abi::exit_rel(w, i, lay, fr, s, s2) by {
        lemma_roms_x(img, gs, all, s);
        assert(at_ret(rk, en, gs, fr, lay, s, s2));
    }
}

proof fn lemma_agree0(gs: Seq<Rg>, lay: Layout, s: MState, a: Seq<Val>, fl: Seq<bool>)
    requires fl0(gs, fl), rgs_ok(gs, lay, s),
    ensures agree(q0(gs, lay, s, a), vars0(gs, lay), fl),
{
    assert forall|k: int| 4 <= k < V_CUT && fl[k] implies gs_word(gs, lay, k - 4) == Some(s.gpr[k - 4]) by { lemma_gs_word(gs, lay, s, k - 4); }
}

/// A completed run of the machine code as `refine` states it.
#[verifier::spinoff_prover]
proof fn lemma_fin(w: World, r: Row, cx: Cx, p: Prog, pb: bool, e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState, fr: Frame, t: Seq<Event>, x: (MState, nat, Seq<Leak>))
    requires
        ex_ok(w.m, r.inst as nat, cx.rk, cx.en, cx.gs@), entry(w, r, e, lay, a, sl, s), fin(fix_of(w, r, cx, e, lay), cx, p, pb, 0, vars0(p.gs, lay), lay, s, s, fr, t, x),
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
proof fn lemma_run_fin(w: World, r: Row, pol: Policy, b: Body, cx: Cx, cuts: Seq<Cut>, p: Prog, pb: bool, e: Env, lay: Layout, a: Seq<Val>, s: MState, f0: Frame, fuel: nat, fr: Frame, t: Seq<Event>, k: nat) -> (x: (MState, nat, Seq<Leak>))
    requires
        segs_ok(w.m, pol, b, cx, cuts, p), cuts.len() > 0, cuts[0].bb == 0, pb ==> all_pub(cuts, p) && fl0(cx.gs@, cuts[0].fl@), p.gs == cx.gs@,
        fixed(cx, q0(cx.gs@, lay, s, a), fix_of(w, r, cx, e, lay), lay, s), at_cut(cuts[0], q0(cx.gs@, lay, s, a), lay, s, f0, s),
        run_block(w.m, cpol(pol), b, 0, f0, fuel) == Out::Done(fr, t, k),
    ensures fin(fix_of(w, r, cx, e, lay), cx, p, pb, 0, vars0(p.gs, lay), lay, s, s, fr, t, x),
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
    if pb { assert(rgs_ok(cx.gs@, lay, s)) by { reveal(at_cut); reveal(q0); } lemma_agree0(cx.gs@, lay, s, a, cuts[0].fl@); }
    lemma_follow(w.m, pol, b, cx, cuts, p, pb, 0, q0(cx.gs@, lay, s, a), vars0(p.gs, lay), fix_of(w, r, cx, e, lay), lay, s, s, f0, fuel, fr, t, k)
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
        let x = lemma_run_fin(w, r, pol, b, cx, cuts, p, pb, e, lay, a, s, mir_entry(w.m, r.inst as nat, a, sl), fuel, fr, t, k);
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

// ---- the check ----

fn arena_ok(a: &Arena) -> (r: bool)
    ensures r ==> a.wf(),
{
    let mut k: usize = 0;
    while k < a.ns.len()
        invariant k <= a.ns@.len(), forall|i: int| 0 <= i < k ==> node_ok(#[trigger] a.ns@[i], i),
        decreases a.ns@.len() - k,
    {
        let ok = match a.ns[k] { Node::Bin(_, x, y) => x < k && y < k, Node::Low(_, x) | Node::Load(_, x) => x < k, _ => true };
        if !ok { return false; }
        k += 1;
    }
    true
}

fn ms_ok(n: usize, stk: u64, m: &MS, Ghost(ns): Ghost<Seq<Node>>) -> (r: bool)
    requires n == ns.len(),
    ensures r ==> ms_in(ns, stk, *m),
{
    if m.g.len() != 16 { return false; }
    let mut k: usize = 0;
    while k < 16
        invariant k <= 16, m.g@.len() == 16, n == ns.len(), forall|i: int| 0 <= i < k ==> #[trigger] m.g@[i] < ns.len(),
        decreases 16 - k,
    {
        if m.g[k] >= n { return false; }
        k += 1;
    }
    let mut k: usize = 0;
    if m.log.len() > 0 || m.x.len() > 0 { return false; }
    while k < m.stk.len()
        invariant k <= m.stk@.len(), n == ns.len(), forall|i: int| 0 <= i < k ==> slot_in(ns, stk, #[trigger] m.stk@[i]),
        decreases m.stk@.len() - k,
    {
        let x = &m.stk[k];
        if !((x.n == 1 || x.n == 2 || x.n == 4 || x.n == 8) && x.n as u64 <= x.off && x.off <= stk && x.t < n) { return false; }
        k += 1;
    }
    true
}

fn sv_ok(n: usize, v: &SV, Ghost(ns): Ghost<Seq<Node>>) -> (r: bool)
    requires n == ns.len(),
    ensures r ==> sv_in(ns, *v),
    decreases v,
{
    match v {
        SV::Int(i) => *i < n,
        SV::Tup(vs) | SV::Adt(_, vs) => svs_ok(n, vs, Ghost(ns)),
        SV::Wide(l, h) => *l < n && *h < n,
        SV::Shr(b) => sv_ok(n, b, Ghost(ns)),
        SV::Arr { p, n: k, .. } => *p < n && *k < n,
        SV::Upd(b, i, x) => sv_ok(n, b, Ghost(ns)) && *i < n && *x < n,
        SV::Sel(c, x, y) => *c < n && sv_ok(n, x, Ghost(ns)) && sv_ok(n, y, Ghost(ns)),
        SV::C(_) | SV::Free(_) => true,
    }
}

fn svs_ok(n: usize, vs: &Vec<SV>, Ghost(ns): Ghost<Seq<Node>>) -> (r: bool)
    requires n == ns.len(),
    ensures r ==> svs_in(ns, vs@),
    decreases vs,
{
    let mut k: usize = 0;
    while k < vs.len()
        invariant k <= vs@.len(), n == ns.len(), forall|i: int| 0 <= i < k ==> sv_in(ns, #[trigger] vs@[i]),
        decreases vs@.len() - k,
    {
        if !sv_ok(n, &vs[k], Ghost(ns)) { return false; }
        k += 1;
    }
    true
}

fn facts_ok_x(n: usize, fs: &Vec<Fact>, Ghost(ns): Ghost<Seq<Node>>) -> (r: bool)
    requires n == ns.len(),
    ensures r ==> facts_in(ns, fs@),
{
    let mut k: usize = 0;
    while k < fs.len()
        invariant k <= fs@.len(), n == ns.len(), forall|i: int| 0 <= i < k ==> (#[trigger] fs@[i]).t < ns.len(),
        decreases fs@.len() - k,
    {
        if fs[k].t >= n { return false; }
        k += 1;
    }
    true
}

/// The producer's cut is well-formed.
fn cut_in_x(c: &Cut, stk: u64) -> (r: bool)
    ensures r ==> cut_in(*c, stk),
{
    let n = c.a.ns.len();
    let ghost ns = c.a.ns@;
    arena_ok(&c.a) && ms_ok(n, stk, &c.m, Ghost(ns)) && svs_ok(n, &c.f.locals, Ghost(ns)) && svs_ok(n, &c.f.slots, Ghost(ns)) && facts_ok_x(n, &c.facts, Ghost(ns))
        && c.fl.len() >= V_CUT && c.fl.len() - V_CUT == c.src.len()
}

/// The entry cut and what is known of the ABI.
fn names(gs: &Vec<Rg>, r: usize) -> (b: bool)
    ensures b ==> gs_has(gs@, r as int),
{
    let mut k: usize = 0;
    while k < gs.len()
        invariant k <= gs@.len(),
        decreases gs@.len() - k,
    {
        let hit = gs[k].p == r || (match gs[k].len { RLen::Reg(x) => x == r, RLen::Fix(_) | RLen::One | RLen::Rom { .. } => false });
        if hit { assert(gs@[k as int].p == r || (gs@[k as int].len matches RLen::Reg(x) && x == r)); return true; }
        k += 1;
    }
    false
}

fn cut0(m: &MirCrate, tb: &Tabs, r: &Row) -> (o: Option<(Cut, RK, Ends, Vec<Rg>, Ghost<En>)>)
    requires tabs_ok(*m, *tb),
    ensures
        o matches Some((c, rk, ends, gs, en)) ==> cut_in(c, r.stk) && cut0_ok(*m, *r, c) && gs == en@.gs && fl0(gs@, c.fl@) && c.fl@[0]
            && en_ok(*m, r.inst as nat, en@) && ex_ok(*m, r.inst as nat, rk, ends, gs@),
{
    let en = match entry_of(m, tb, r.inst) { Some(en) => en, None => return None };
    let ghost en0 = en;
    let (a, args, facts, rk, ends, gs) = (en.a, en.args, en.facts, en.rk, en.ends, en.gs);
    let mut a = a;
    let ghost a0 = a;
    let f = match sym_entry(m, tb, r.inst, &mut a, args) { Some(f) => f, None => return None };
    let ghost a1 = a;
    let mut g: Vec<usize> = Vec::new();
    let mut fl: Vec<bool> = Vec::new();
    let mut k: usize = 0;
    while k < 16
        invariant
            k <= 16, g@.len() == k, a.wf(), ext(a1, a),
            forall|i: int| 0 <= i < k ==> #[trigger] g@[i] < a.ns@.len(),
            forall|i: int, q: Rho| 0 <= i < k ==> #[trigger] val(a.ns@, q, g@[i]) == val1(q, reg_var(i)),
        decreases 16 - k,
    {
        let ghost a2 = a;
        let v = if k == 4 { V_RSP } else { V_GPR + k };
        let t = intern(&mut a, Node::Var(v));
        proof {
            assert forall|i: int, q: Rho| 0 <= i < k implies #[trigger] val(a.ns@, q, g@[i]) == val1(q, reg_var(i)) by { lemma_ext_val(a2, a, q, g@[i]); assert(val(a2.ns@, q, g@[i]) == val1(q, reg_var(i))); }
            lemma_ext_trans(a1, a2, a);
        }
        g.push(t);
        k += 1;
    }
    let mut k: usize = 0;
    while k < V_CUT
        invariant k <= V_CUT, fl@.len() == k, forall|i: int| 0 <= i < k ==> #[trigger] fl@[i] ==> i < 4 || gs_has(gs@, i - 4), k > 0 ==> fl@[0],
        decreases V_CUT - k,
    {
        let b = k < 4 || names(&gs, k - 4);
        fl.push(b);
        k += 1;
    }
    let m0 = MS { g, fl: SFl { cf: None, zf: None, sf: None, of: None, lt: None }, stk: Vec::new(), pc: r.sym, log: Vec::new(), x: Vec::new() };
    let c = Cut { a, m: m0, f, bb: 0, facts, src: Vec::new(), fl };
    proof {
        lemma_ext_trans(a0, a1, a);
        lemma_facts_ext(a0, a, facts@);
        lemma_sframe_ext(a1, a, f);
        lemma_cut0(*m, *r, en0, c, a1);
    }
    Some((c, rk, ends, gs, Ghost(en0)))
}

pub open spec fn reg_var(i: int) -> int { if i == 4 { V_RSP as int } else { V_GPR + i } }

pub open spec fn val1(q: Rho, v: int) -> u64 { if v < q.vars.len() { q.vars[v] } else { 0 } }

proof fn lemma_cut0(m: MirCrate, r: Row, en: En, c: Cut, a1: Arena)
    requires
        en_ok(m, r.inst as nat, en), ext(en.a, c.a), ext(a1, c.a), facts_in(en.a.ns@, en.facts@), c.facts@ == en.facts@,
        c.bb == 0, c.src@.len() == 0, c.m.pc == r.sym, c.m.stk@.len() == 0, c.m.log@.len() == 0, c.m.x@.len() == 0, c.m.g@.len() == 16, sf_in(a1.ns@, c.f),
        c.m.fl == (SFl { cf: None, zf: None, sf: None, of: None, lt: None }),
        forall|i: int, q: Rho| 0 <= i < 16 ==> #[trigger] val(c.a.ns@, q, c.m.g@[i]) == val1(q, reg_var(i)),
        forall|q: Rho, sl: Seq<Val>| sl.len() == en.args@.len() && (forall|k: int| 0 <= k < sl.len() ==> sl[k] is Unit) ==>
            sframe(a1.ns@, q, c.f) == #[trigger] mir_entry(m, r.inst as nat, svals(en.a.ns@, q, en.args@), sl),
    ensures cut0_ok(m, r, c),
{
    lemma_facts_ext(en.a, c.a, en.facts@);
    lemma_sframe_ext(a1, c.a, c.f);
    assert forall|w: World, e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState, q: Rho|
        w.m == m && #[trigger] entry(w, r, e, lay, a, sl, s) && #[trigger] pin(q, lay, s) && q.mem == s.mem && q.vals == a && q.vars.len() == V_CUT
            implies at_cut(c, q, lay, s, mir_entry(m, r.inst as nat, a, sl), s) by {
        assert(a == svals(en.a.ns@, q, en.args@));
        assert(facts_ok(c.a.ns@, q, en.facts@));
        assert(sframe(a1.ns@, q, c.f) == mir_entry(m, r.inst as nat, a, sl));
        assert(sframe(c.a.ns@, q, c.f) == sframe(a1.ns@, q, c.f));
        assert forall|i: int| 0 <= i < 16 implies s.gpr[i] == val(c.a.ns@, q, #[trigger] c.m.g@[i]) by {
            assert(q.vars[V_GPR + i] == s.gpr[i]);
        }
        assert(pinv(q, lay, s) && mem_rel(lay, s, s));
        assert(lmem(c.a.ns@, q, c.m.log@) == s.mem);
        assert(mrel(c.a.ns@, q, lay, s, c.m, s));
    }
}

/// The `n` bytes of an executable segment at `sym`.
fn code_at(img: &Image, sym: u64, n: u64) -> (r: Option<Vec<u8>>) {
    let mut k: usize = 0;
    while k < img.segs.len()
        decreases img.segs@.len() - k,
    {
        let g = &img.segs[k];
        if g.x && g.vaddr <= sym && sym - g.vaddr <= g.data.len() as u64 && n <= g.data.len() as u64 - (sym - g.vaddr) {
            let o = (sym - g.vaddr) as usize;
            let mut v: Vec<u8> = Vec::new();
            let mut i: usize = 0;
            while i < n as usize
                invariant i <= n, o + n <= g.data@.len(), g.data@.len() <= usize::MAX,
                decreases n - i,
            {
                v.push(g.data[o + i]);
                i += 1;
            }
            return Some(v);
        }
        k += 1;
    }
    None
}

/// The cuts past the entry's, and the length of the code (15 bytes past the last instruction's start at least).
pub struct Cert { pub cuts: Vec<Cut>, pub len: u64 }

fn vclone(v: &Vec<bool>) -> (r: Vec<bool>)
    ensures r@ == v@,
{
    let mut r: Vec<bool> = Vec::new();
    let mut k: usize = 0;
    while k < v.len()
        invariant k <= v@.len(), r@ =~= v@.take(k as int),
        decreases v@.len() - k,
    {
        r.push(v[k]);
        k += 1;
    }
    r
}

pub open spec fn cuts_ok(cuts: Seq<Cut>, stk: u64) -> bool { cuts.len() > 0 && cuts_in(cuts, stk) }

fn all_cuts(c0: Cut, cert: Vec<Cut>, stk: u64) -> (r: Option<Vec<Cut>>)
    requires cut_in(c0, stk),
    ensures r matches Some(cuts) ==> cuts_ok(cuts@, stk) && cuts@[0] == c0,
{
    let mut cuts: Vec<Cut> = Vec::new();
    cuts.push(c0);
    let mut rest = cert;
    while rest.len() > 0
        invariant cuts@.len() >= 1, cuts@[0] == c0, cut_in(c0, stk), forall|j: int| 0 <= j < cuts@.len() ==> cut_in(#[trigger] cuts@[j], stk),
        decreases rest@.len(),
    {
        let c = match rest.pop() { Some(c) => c, None => return None };
        if !cut_in_x(&c, stk) { return None; }
        cuts.push(c);
    }
    Some(cuts)
}

fn all_fls(cuts: &Vec<Cut>) -> (fls: Vec<Vec<bool>>)
    ensures views(fls@) == fls_of(cuts@),
{
    let mut fls: Vec<Vec<bool>> = Vec::new();
    let mut k: usize = 0;
    while k < cuts.len()
        invariant k <= cuts@.len(), fls@.len() == k, forall|j: int| 0 <= j < k ==> (#[trigger] fls@[j])@ == cuts@[j].fl@,
        decreases cuts@.len() - k,
    {
        fls.push(vclone(&cuts[k].fl));
        k += 1;
    }
    proof { assert(views(fls@) =~= fls_of(cuts@)); }
    fls
}

/// Whether cut `k`'s tree `t` leaks only what the interpreter can evaluate.
fn cut_pub_x(cuts: &Vec<Cut>, fls: &Vec<Vec<bool>>, k: usize, a: &Arena, t: &PT, Ghost(stk): Ghost<u64>) -> (r: bool)
    requires views(fls@) == fls_of(cuts@), k < cuts@.len(), cut_in(cuts@[k as int], stk),
    ensures r ==> cut_pub(cuts@, PCut { a: *a, t: *t }, k as int),
{
    let mut bd: Vec<usize> = Vec::new();
    proof { assert(bd@ =~= seq![]); }
    cuts[k].fl[0] && pt_pub_x(a, fls, &cuts[k].fl, &mut bd, false, t)
}

/// The trees of all cuts.
fn trees(x: &Mx, b: &Body, cx: &Cx, cuts: &Vec<Cut>) -> (o: Option<(bool, Ghost<Prog>)>)
    requires tabs_ok(*x.m, *x.tb), cuts_ok(cuts@, cx.stk),
    ensures o matches Some((pb, p)) ==> segs_ok(*x.m, *x.pol, *b, *cx, cuts@, p@) && p@.gs == cx.gs@ && (pb ==> all_pub(cuts@, p@)),
{
    let fls = all_fls(cuts);
    let mut pb = true;
    let ghost mut pcs: Seq<PCut> = seq![];
    let mut k: usize = 0;
    while k < cuts.len()
        invariant
            k <= cuts@.len(), pcs.len() == k, tabs_ok(*x.m, *x.tb), views(fls@) == fls_of(cuts@), cuts_ok(cuts@, cx.stk),
            forall|j: int| 0 <= j < k ==> seg_at(*x.m, *x.pol, *b, *cx, cuts@, #[trigger] pcs[j], j),
            pb ==> forall|j: int| 0 <= j < k ==> cut_pub(cuts@, #[trigger] pcs[j], j),
        decreases cuts@.len() - k,
    {
        let (a, t) = match segment(x, b, cx, cuts, k) { Some(y) => y, None => return None };
        proof { assert(cut_in(cuts@[k as int], cx.stk)); }
        if pb { pb = cut_pub_x(cuts, &fls, k, &a, &t, Ghost(cx.stk)); }
        proof {
            let pc = PCut { a, t };
            assert(seg_at(*x.m, *x.pol, *b, *cx, cuts@, pc, k as int));
            pcs = pcs.push(pc);
        }
        k += 1;
    }
    Some((pb, Ghost(Prog { cuts: pcs, gs: cx.gs@ })))
}

/// **The check of one row**: `Some(pb)` if it refines its body; its leakage is `leak_p` of the trees if `pb`.
pub fn check_fn(img: &Image, m: &MirCrate, tb: &Tabs, pol: &Policy, r: &Row, cert: Cert) -> (o: Option<(bool, Ghost<Prog>)>)
    requires tabs_ok(*m, *tb),
    ensures
        o matches Some((pb, p)) ==> forall|w: World| w.img == *img && w.m == *m && w.cp == cpol(*pol) ==> #[trigger] fn_refines(w, *r, leak_o(p@, pb)) && entry_sat(w, *r),
{
    let b = match t_inst_body(m, tb, r.inst) { Some(b) => b, None => return None };
    if !sat_row(img, m, tb, pol, r) { return None; }
    let (c0, rk, ends, gs, en) = match cut0(m, tb, r) { Some(x) => x, None => return None };
    let code = match code_at(img, r.sym, cert.len) { Some(v) => v, None => return None };
    if !holds_x(img, r.sym, code.as_slice()) { return None; }
    if !crate::mem_img::img_ok_x(img) { return None; }
    let ghost gs0 = gs@;
    let mut gs = gs;
    roms(img, &code, r.sym, &mut gs);
    proof { lemma_grown(*img, *m, r.inst as nat, rk, ends, gs0, gs@, c0.fl@); }
    let cx = Cx { code, sym: r.sym, stk: r.stk, rk, en: ends, gs };
    let cuts = match all_cuts(c0, cert.cuts, r.stk) { Some(c) => c, None => return None };
    let x = Mx { m, tb, pol };
    let (pb, p) = match trees(&x, b, &cx, &cuts) { Some(y) => y, None => return None };
    proof {
        assert forall|w: World| w.img == *img && w.m == *m && w.cp == cpol(*pol) implies #[trigger] fn_refines(w, *r, leak_o(p@, pb)) && entry_sat(w, *r) by {
            assert(row_facts(w, *r, *pol, *b, cx, cuts@, p@, pb, en@));
            lemma_claim(w, *r, *pol, *b, cx, cuts@, p@, pb, en@);
        }
    }
    Some((pb, p))
}

} // verus!

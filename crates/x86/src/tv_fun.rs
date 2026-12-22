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
use crate::mem_run::Fix;
#[cfg(verus_keep_ghost)]
use crate::refine::*;
use crate::refine::Row;
use crate::state::{Leak, MState};
#[cfg(verus_keep_ghost)]
use crate::step::Env;
use crate::tv_cut::*;
use crate::tv_entry::*;
use crate::tv_entry_sat::sat_row;
#[cfg(verus_keep_ghost)]
use crate::tv_kont::{lemma_pw, mrun, pw, ran};
use crate::tv_leak::*;
#[cfg(verus_keep_ghost)]
use crate::tv_mem::xset;
use crate::tv_mir::sym_entry;
use crate::tv_mt::Mx;
use crate::tv_mx::*;
use crate::tv_rom::*;
use crate::tv_run::*;
#[cfg(verus_keep_ghost)]
use crate::tv_same::{lemma_same_facts, lemma_same_mrel, rv, same};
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
use vstd::prelude::*;

verus! {

// ---- along the cuts ----

/// Every cut's segment is checked: `p` has its tree, over an arena that extends the cut's.
pub open spec fn segs_ok(cx: Cx, cuts: Seq<Cut>, p: Prog) -> bool {
    p.cuts.len() == cuts.len() && forall|c: int| 0 <= c < cuts.len() ==> seg_at(cx, cuts, #[trigger] p.cuts[c], c)
}

pub open spec fn seg_at(cx: Cx, cuts: Seq<Cut>, pc: PCut, c: int) -> bool { ext(cuts[c].a, pc.a) && seg_ok(cx, cuts, cuts[c], pc.a.ns@, pc.t) }

pub open spec fn fls_of(cuts: Seq<Cut>) -> Seq<Seq<bool>> { Seq::new(cuts.len(), |c: int| cuts[c].fl@) }

/// The leaks of every segment are ones the interpreter can evaluate; `k` is the row.
pub open spec fn all_pub(k: nat, cuts: Seq<Cut>, p: Prog) -> bool { forall|c: int| 0 <= c < cuts.len() ==> cut_pub(k, cuts, #[trigger] p.cuts[c], c) }

pub open spec fn cut_pub(k: nat, cuts: Seq<Cut>, pc: PCut, c: int) -> bool {
    cuts[c].fl@.len() == V_CUT + cuts[c].src@.len() && cuts[c].fl@[0] && pt_pub(k, pc.a.ns@, fls_of(cuts), cuts[c].fl@, seq![], false, pc.t)
}

/// The row under check is number `cx.pbs.len()` of `ps`, with the trees `p`, after the ones it was checked with.
pub open spec fn row_of(cx: Cx, ps: Seq<Prog>, p: Prog) -> bool {
    cx.pbs@.len() == cx.gh@.ps.len() < ps.len() && ps[cx.pbs@.len() as int] == p && forall|i: int| 0 <= i < cx.pbs@.len() ==> #[trigger] cx.gh@.ps[i] == ps[i]
}

/// The machine returns from `s`, at cut `c` under `q`, with the result `fr`, and leaks what the interpreter says if `pb`.
pub open spec fn fin(z: Fix, cx: Cx, ps: Seq<Prog>, pb: bool, c: nat, q: Rho, fl: Seq<bool>, lay: Layout, s0: MState, s: MState, fr: Frame, tr: Seq<Event>, r: (MState, nat, Seq<Leak>)) -> bool {
    gos(z, s, r.0, r.2, r.1) && at_ret(*cx.rk, *cx.en, cx.gs@, fr, lay, s0, r.0) && unit0(*cx.rk, fr) && (pb ==> leaks_at(ps, cx.pbs@.len(), c, q.vars, fl, tr, r.2))
}

/// The interpreter over a segment `w`, taken by `q2`, and what is left.
#[verifier::spinoff_prover]
proof fn lemma_seg_leaks(cx: Cx, cuts: Seq<Cut>, ps: Seq<Prog>, p: Prog, c: nat, q: Rho, q2: Rho, nx: Seq<u64>, tr: Seq<Event>, ls2: Seq<Leak>)
    requires
        row_of(cx, ps, p), all_pub(cx.pbs@.len(), cuts, p), c < cuts.len(), p.cuts.len() == cuts.len(), same(ns_of(cuts[c as int]), q, q2),
        q.vars.len() == V_CUT + cuts[c as int].src@.len(), cs_ok(cx.gh@.ps, p.cuts[c as int].a.ns@, q2, p.cuts[c as int].t),
        ({
            let (ev, ls, en) = pend(p.cuts[c as int].a.ns@, q2, p.cuts[c as int].t);
            ev.len() <= tr.len() && tr.take(ev.len() as int) == ev && match en {
                XE::End => ev.len() == tr.len() && ls2.len() == 0,
                XE::Goto(c2, ids) => c2 < cuts.len() && leaks_at(ps, cx.pbs@.len(), c2 as nat, next_vars(p.cuts[c as int].a.ns@, q2, ids), cuts[c2 as int].fl@, tr.skip(ev.len() as int), ls2),
                XE::Dead => false,
            }
        }),
    ensures leaks_at(ps, cx.pbs@.len(), c, q.vars, cuts[c as int].fl@, tr, pend(p.cuts[c as int].a.ns@, q2, p.cuts[c as int].t).1 + ls2),
{
    hide(li);
    hide(walk);
    hide(pt_pub);
    hide(pend);
    hide(cs_ok);
    let k = cx.pbs@.len();
    let (cu, ns, w) = (cuts[c as int], p.cuts[c as int].a.ns@, p.cuts[c as int].t);
    let (ev, ls, en) = pend(ns, q2, w);
    let fls = fls_of(cuts);
    assert(cut_pub(k, cuts, p.cuts[c as int], c as int));
    lemma_cs_take(cx.gh@.ps, ps, k, ns, fls, q2, cu.fl@, seq![], false, w);
    assert forall|vars: Seq<u64>, t2: Seq<Event>| #![trigger li(ps, k, c, vars, tr + t2)] agrees(q.vars, vars, cu.fl@) implies li(ps, k, c, vars, tr + t2) == (ls + ls2, Some(t2)) by {
        let r = tr.skip(ev.len() as int) + t2;
        assert(ev + r =~= tr + t2);
        assert(agree(q2, vars, cu.fl@)) by { lemma_agree_same(cu, q, q2, vars); }
        let nv = lemma_walk(ps, k, fls, (tr + t2).len(), w, ns, q2, vars, cu.fl@, seq![], seq![], false, r);
        lemma_li(ps, k, c, vars, tr + t2);
        match en {
            XE::End => { assert(r =~= t2); assert(ls + ls2 =~= ls); assert(ls + Seq::<Leak>::empty() =~= ls); },
            XE::Goto(c2, ids) => { assert(fls[c2 as int] == cuts[c2 as int].fl@); assert(li(ps, k, c2 as nat, nv, tr.skip(ev.len() as int) + t2) == (ls2, Some(t2))); },
            XE::Dead => {},
        }
    }
}

proof fn lemma_agree_same(c: Cut, q: Rho, q2: Rho, vars: Seq<u64>)
    requires same(ns_of(c), q, q2), agrees(q.vars, vars, c.fl@), q.vars.len() == V_CUT + c.src@.len(),
    ensures agree(q2, vars, c.fl@),
{
    assert(c.fl@.len() == c.fl.len());
    assert forall|k: int| 0 <= k < c.fl@.len() && #[trigger] c.fl@[k] implies vars[k] == q2.vars[k] by {
        assert(ns_of(c)[k] == Node::Var(k as usize));
        assert(rv(q2, k as usize) == rv(q, k as usize));
    }
}

proof fn lemma_li(ps: Seq<Prog>, k: nat, c: nat, vars: Seq<u64>, t: Seq<Event>)
    requires k < ps.len(), c < ps[k as int].cuts.len(),
    ensures li(ps, k, c, vars, t) == walk(ps, k, t.len(), ps[k as int].cuts[c as int].t, ps[k as int].cuts[c as int].a.ns@, vars, seq![], t),
{
}

/// The run from cut `c` whose MIR side has `n` fuel, the other rows' claims given for calls of less.
#[verifier::spinoff_prover]
proof fn lemma_follow(cx: Cx, cuts: Seq<Cut>, ps: Seq<Prog>, p: Prog, pb: bool, c: nat, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, n: nat, fr: Frame, tr: Seq<Event>) -> (r: (MState, nat, Seq<Leak>))
    requires
        segs_ok(cx, cuts, p), row_of(cx, ps, p), pb ==> all_pub(cx.pbs@.len(), cuts, p), c < cuts.len(), fixed(cx, q, z, lay, s0),
        at_cut(cuts[c as int], q, lay, s0, sframe(cuts[c as int].a.ns@, q, cuts[c as int].f), s), from_cut(cx, cuts[c as int], q, n, fr, tr), rows_ok(cx, (pw(n) - 1) as nat),
    ensures fin(z, cx, ps, pb, c, q, cuts[c as int].fl@, lay, s0, s, fr, tr, r),
    decreases n,
{
    hide(ran);
    hide(fixed);
    hide(at_ret);
    hide(pend);
    hide(cs_ok);
    hide(all_pub);
    hide(claim_x);
    hide(leaks_at);
    hide(gos);
    let cu = cuts[c as int];
    let (ns, w) = (p.cuts[c as int].a.ns@, p.cuts[c as int].t);
    let r0 = Rem { wt: (pw(n) - 1) as nat, fr, tr };
    assert(seg_at(cx, cuts, p.cuts[c as int], c as int));
    assert(good(cx, cuts, ns_of(cu), q, ns, z, lay, s0, s, r0, w));
    let q2 = choose|q2: Rho| #[trigger] same(ns_of(cu), q, q2) && ends(cx, cuts, ns, q2, z, lay, s0, s, r0, w);
    let e = pend(ns, q2, w);
    let (s2, m) = choose|s2: MState, m: nat| #[trigger] ends_at(cx, cuts, ns, q2, z, lay, s0, s, r0, e, s2, m);
    let r1 = past(r0, e.0.len());
    match e.2 {
        XE::End => {
            assert(e.1 + Seq::<Leak>::empty() =~= e.1);
            if pb { lemma_seg_leaks(cx, cuts, ps, p, c, q, q2, seq![], tr, seq![]); }
            (s2, m, e.1)
        },
        XE::Goto(c2, ids) => {
            let c2k = cuts[c2 as int];
            let nv = next_vars(ns, q2, ids);
            let (q3, n3) = choose|q3: Rho, n3: nat| #[trigger] onward(cx, c2k, nv, q3, lay, s0, s2, n3, r1);
            lemma_pw(n, n3);
            lemma_pw(n3, n);
            assert(fixed(cx, q3, z, lay, s0)) by { reveal(fixed); }
            assert(from_cut(cx, c2k, q3, n3, fr, r1.tr));
            let r = lemma_follow(cx, cuts, ps, p, pb, c2 as nat, q3, z, lay, s0, s2, n3, fr, r1.tr);
            lemma_gos_trans(z, s, s2, r.0, e.1, m, r.2, r.1);
            if pb { lemma_seg_leaks(cx, cuts, ps, p, c, q, q2, nv, tr, r.2); }
            (r.0, m + r.1, e.1 + r.2)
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

/// The leakage function of row `k` of `ps`.
pub open spec fn leak_p(ps: Seq<Prog>, k: nat) -> LeakFn { |e: Env, lay: Layout, t: Seq<Event>| li(ps, k, 0, vars0(ps[k as int].gs, lay), t).0 }

pub open spec fn leak_o(ps: Seq<Prog>, k: nat, pb: bool) -> Option<LeakFn> { if pb { Some(leak_p(ps, k)) } else { None } }

proof fn lemma_leak_mono(ps: Seq<Prog>, k: nat)
    ensures leak_mono(leak_p(ps, k)),
{
    let g = leak_p(ps, k);
    assert forall|e: Env, lay: Layout, t: Seq<Event>, j: int| 0 <= j <= t.len() implies prefix(#[trigger] g(e, lay, t.take(j)), g(e, lay, t)) by {
        lemma_mono(ps, k, 0, vars0(ps[k as int].gs, lay), t, j);
    }
}

/// The entry cut: block 0, the entry's registers, the frame of the arguments.
pub open spec fn cut0_ok(m: MirCrate, r: Row, c: Cut) -> bool {
    c.bb == 0 && c.src@.len() == 0 && forall|w: World, e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState, q: Rho|
        w.m == m && #[trigger] entry(w, r, e, lay, a, sl, s) && #[trigger] pin(q, lay, s) && q.mem == s.mem && q.vals == a && q.vars.len() == V_CUT
            ==> at_cut(c, q, lay, s, mir_entry(m, r.inst as nat, a, sl), s)
}

pub open spec fn fl0(gs: Seq<Rg>, fl: Seq<bool>) -> bool { fl.len() == V_CUT && fl[0] && forall|k: int| 0 <= k < V_CUT && #[trigger] fl[k] ==> k < 4 || gs_has(gs, k - 4) }

/// **What a `Sig` says is so of row `r`**: a call as `refine` states it enters it as `tv_run::ent` has it, a return as `at_ret` has it is one of the ABI.
pub open spec fn sig_ok(img: Image, m: MirCrate, pol: Policy, r: Row, g: Sig) -> bool {
    &&& sig_in(g) && g.inst == r.inst && g.sym == r.sym && g.stk == r.stk && !r.eff && fl0(g.gs@, g.cuts@[0].fl@) && ex_ok(m, r.inst as nat, g.rk, g.ends, g.gs@)
    &&& in_subset(m, cpol(pol), r.inst as nat) && forall|w: World| w.img == img && w.m == m && w.cp == cpol(pol) ==> #[trigger] entry_sat(w, r)
    &&& forall|w: World, e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState| w.img == img && w.m == m && #[trigger] entry(w, r, e, lay, a, sl, s)
        ==> ent(img, g, lay, s, a, mir_entry(m, r.inst as nat, a, sl)) && lay.rsp + 8 <= u64::MAX
}

/// A state at a row's entry with some of the image's words among the regions.
#[verifier::spinoff_prover]
proof fn lemma_enter(cx: Cx, g: Sig, code: Seq<u8>, e: Env, lay: Layout, a: Seq<Val>, f: Frame, s: MState) -> (z: Fix)
    requires
        ent(cx.gh@.img, g, lay, s, a, f), grown(cx.gh@.img, g.gs@, cx.gs@), cx.sym == g.sym, cx.stk == g.stk, holds(cx.gh@.img, g.sym, cx.code@), sig_in(g),
    ensures
        fixed(cx, q0(cx.gs@, lay, s, a), z, lay, s), z.ctx == ctx_of(cx.gh@.img, lay), z.e == e, z.rsp0 == lay.rsp,
        at_cut(g.cuts@[0], q0(cx.gs@, lay, s, a), lay, s, f, s),
{
    hide(holds);
    hide(crate::elf::loaded);
    let z = Fix { ctx: ctx_of(cx.gh@.img, lay), e, ret: lay.ret, rsp0: lay.rsp, sp: lay.rsp, at: crate::state::wrap(lay.base + g.sym), bs: cx.code@ };
    let (q, q2, c) = (q0(g.gs@, lay, s, a), q0(cx.gs@, lay, s, a), g.cuts@[0]);
    reveal(grown);
    lemma_roms(cx.gh@.img, g.gs@, cx.gs@, lay, s);
    lemma_roms_x(cx.gh@.img, g.gs@, cx.gs@, s);
    lemma_holds(cx.gh@.img, g.sym, z, lay.base, s);
    assert(same(c.a.ns@, q, q2));
    assert(at_cut(c, q2, lay, s, f, s)) by { lemma_cut_same(c, q, q2, lay, s, f); }
    z
}

proof fn lemma_cut_same(c: Cut, q: Rho, q2: Rho, lay: Layout, s: MState, f: Frame)
    requires at_cut(c, q, lay, s, f, s), same(c.a.ns@, q, q2), q2.vars.len() == q.vars.len(), rgs_ok(q2.gs, lay, s), forall|b: u64| #[trigger] xset(q2.gs, s, b) == xset(q.gs, s, b),
    ensures at_cut(c, q2, lay, s, f, s),
{
    hide(mrel);
    lemma_same_facts(c.a.ns@, q, q2, c.facts@);
    crate::tv_same::lemma_same_frame(c.a.ns@, q, q2, c.f);
    lemma_same_mrel(c.a.ns@, q, q2, lay, s, c.m, s);
}

/// Words of the image added to the regions do not change what a return says.
proof fn lemma_grown(img: Image, rk: RK, en: Ends, gs: Seq<Rg>, all: Seq<Rg>, fr: Frame, lay: Layout, s: MState, s2: MState)
    requires grown(img, gs, all), at_ret(rk, en, all, fr, lay, s, s2),
    ensures at_ret(rk, en, gs, fr, lay, s, s2),
{
    reveal(grown);
    lemma_roms_x(img, gs, all, s);
}

/// What the check of row `cx.pbs.len()` establishes, with the trees `p`.
pub open spec fn row_facts(cx: Cx, g: Sig, p: Prog, pb: bool) -> bool {
    &&& cx_ok(cx) && sig_in(g) && cx.bi == g.inst && cx.sym == g.sym && cx.stk == g.stk && *cx.rk == g.rk && *cx.en == g.ends
    &&& segs_ok(cx, g.cuts@, p) && (pb ==> all_pub(cx.pbs@.len(), g.cuts@, p)) && p.gs == g.gs@
    &&& grown(cx.gh@.img, g.gs@, cx.gs@) && holds(cx.gh@.img, g.sym, cx.code@)
}

/// **The row's claim at fuel `n`**, from every row's at less, whatever rows the table goes on with.
pub proof fn lemma_claim(cx: Cx, g: Sig, ps: Seq<Prog>, p: Prog, pb: bool, n: nat)
    requires row_facts(cx, g, p, pb), row_of(cx, ps, p), rows_ok(cx, (pw(n) - 1) as nat),
    ensures claim(cx.gh@.img, *cx.x.m, *cx.x.pol, ps, g, cx.pbs@.len(), pb, n),
{
    hide(rows_ok);
    hide(row_facts);
    hide(row_of);
    hide(segs_ok);
    hide(ent);
    hide(did);
    hide(mrun);
    let (img, m, cp, k) = (cx.gh@.img, *cx.x.m, cpol(*cx.x.pol), cx.pbs@.len());
    assert forall|e: Env, lay: Layout, s: MState, a: Seq<Val>, f: Frame, fr: Frame, tr: Seq<Event>|
        #[trigger] ent(img, g, lay, s, a, f) && #[trigger] mrun(m, cp, g.inst as nat, f, n, fr, tr) implies #[trigger] did(img, ps, g, k, pb, e, lay, s, a, fr, tr) by {
        lemma_did(cx, g, ps, p, pb, e, lay, s, a, f, n, fr, tr);
    }
}

/// A call's MIR run is one from cut 0.
proof fn lemma_from0(m: MirCrate, cp: ctmir::sem::CallPolicy, b: Body, i: nat, f: Frame, n: nat, fr: Frame, tr: Seq<Event>)
    requires ctmir::sem::inst_body(m, i) == Some(b), mrun(m, cp, i, f, n, fr, tr),
    ensures ran(m, cp, b, 0, f, n, fr, tr),
{
    crate::tv_mt::lemma_mir_run(m, cp, i, b, f, n);
}

#[verifier::spinoff_prover]
proof fn lemma_did(cx: Cx, g: Sig, ps: Seq<Prog>, p: Prog, pb: bool, e: Env, lay: Layout, s: MState, a: Seq<Val>, f: Frame, n: nat, fr: Frame, tr: Seq<Event>)
    requires
        row_facts(cx, g, p, pb), row_of(cx, ps, p), rows_ok(cx, (pw(n) - 1) as nat), ent(cx.gh@.img, g, lay, s, a, f),
        mrun(*cx.x.m, cpol(*cx.x.pol), g.inst as nat, f, n, fr, tr),
    ensures did(cx.gh@.img, ps, g, cx.pbs@.len(), pb, e, lay, s, a, fr, tr),
{
    hide(rows_ok);
    hide(segs_ok);
    hide(all_pub);
    hide(cx_ok);
    hide(mrun);
    hide(ran);
    hide(sframe);
    hide(cut_in);
    hide(row_of);
    hide(fixed);
    hide(at_ret);
    hide(leaks_at);
    hide(gos);
    hide(holds);
    hide(msim);
    hide(facts_ok);
    let img = cx.gh@.img;
    let q = q0(cx.gs@, lay, s, a);
    let z = lemma_enter(cx, g, cx.code@, e, lay, a, f, s);
    assert(ctmir::sem::inst_body(*cx.x.m, g.inst as nat) == Some(*cx.b)) by { reveal(cx_ok); }
    lemma_from0(*cx.x.m, cpol(*cx.x.pol), *cx.b, g.inst as nat, f, n, fr, tr);
    assert(from_cut(cx, g.cuts@[0], q, n, fr, tr));
    let r = lemma_follow(cx, g.cuts@, ps, p, pb, 0, q, z, lay, s, s, n, fr, tr);
    lemma_grown(img, g.rk, g.ends, g.gs@, cx.gs@, fr, lay, s, r.0);
    lemma_gos_up(z, zf(img, e, lay), s, r.0, r.2, r.1);
    assert(q.vars == q0(g.gs@, lay, s, a).vars);
    assert(did_at(ps, g, cx.pbs@.len(), pb, lay, s, a, fr, tr, zf(img, e, lay), r.0, r.2, r.1));
}

proof fn lemma_agree0(gs: Seq<Rg>, lay: Layout, s: MState, a: Seq<Val>, fl: Seq<bool>)
    requires fl0(gs, fl), rgs_ok(gs, lay, s),
    ensures agrees(q0(gs, lay, s, a).vars, vars0(gs, lay), fl),
{
    assert forall|k: int| 4 <= k < V_CUT && fl[k] implies gs_word(gs, lay, k - 4) == Some(s.gpr[k - 4]) by { lemma_gs_word(gs, lay, s, k - 4); }
}

/// **`fn_refines` from the claims of row `k` at every fuel.**
pub proof fn lemma_refines(w: World, pol: Policy, r: Row, g: Sig, ps: Seq<Prog>, k: nat, pb: bool)
    requires
        sig_ok(w.img, w.m, pol, r, g), w.cp == cpol(pol), k < ps.len(), ps[k as int].gs == g.gs@, forall|n: nat| #[trigger] claim(w.img, w.m, pol, ps, g, k, pb, n),
    ensures fn_refines(w, r, leak_o(ps, k, pb)),
{
    hide(sig_ok);
    hide(claim);
    let f = leak_o(ps, k, pb);
    assert(in_subset(w.m, w.cp, r.inst as nat)) by { reveal(sig_ok); }
    lemma_leak_mono(ps, k);
    assert forall|e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState, fuel: nat|
        #![trigger entry(w, r, e, lay, a, sl, s), mir_out(w, r, a, sl, fuel)]
        entry(w, r, e, lay, a, sl, s) implies match mir_out(w, r, a, sl, fuel) {
            Out::Done(fr, t, _) => exists|n: nat| #[trigger] returns_as(w, r.inst as nat, f, e, lay, s, fr, t, n),
            Out::Unsup => false,
            Out::Panic | Out::Fuel => true,
        } by { assert(claim(w.img, w.m, pol, ps, g, k, pb, fuel)); lemma_call(w, pol, r, g, ps, k, pb, e, lay, a, sl, s, fuel); }
}

/// One call.
#[verifier::spinoff_prover]
proof fn lemma_call(w: World, pol: Policy, r: Row, g: Sig, ps: Seq<Prog>, k: nat, pb: bool, e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState, fuel: nat)
    requires
        sig_ok(w.img, w.m, pol, r, g), w.cp == cpol(pol), ps[k as int].gs == g.gs@, claim(w.img, w.m, pol, ps, g, k, pb, fuel), entry(w, r, e, lay, a, sl, s),
    ensures
        match mir_out(w, r, a, sl, fuel) {
            Out::Done(fr, t, _) => exists|n: nat| #[trigger] returns_as(w, r.inst as nat, leak_o(ps, k, pb), e, lay, s, fr, t, n),
            Out::Unsup => false,
            Out::Panic | Out::Fuel => true,
        },
{
    hide(entry);
    hide(mir_run);
    hide(li);
    hide(at_cut);
    hide(crate::elf::loaded);
    hide(crate::abi::exit_rel);
    hide(crate::step::run);
    hide(gos);
    let f = mir_entry(w.m, r.inst as nat, a, sl);
    theorem_in_subset_no_unsup(w.m, w.cp, r.inst as nat, f, fuel);
    if let Out::Done(fr, t, _) = mir_out(w, r, a, sl, fuel) {
        assert(ent(w.img, g, lay, s, a, f) && lay.rsp + 8 <= u64::MAX);
        assert(mrun(w.m, w.cp, g.inst as nat, f, fuel, fr, t));
        assert(did(w.img, ps, g, k, pb, e, lay, s, a, fr, t));
        let z = zf(w.img, e, lay);
        let (s2, ls, n) = choose|s2: MState, ls: Seq<Leak>, n: nat| #[trigger] did_at(ps, g, k, pb, lay, s, a, fr, t, z, s2, ls, n);
        lemma_gos_goes(z, s, s2, ls, n);
        lemma_returned(z, s, s2, ls, n);
        if pb {
            assert(rgs_ok(g.gs@, lay, s)) by { reveal(at_cut); }
            lemma_agree0(g.gs@, lay, s, a, g.cuts@[0].fl@);
            assert(t + Seq::<Event>::empty() =~= t);
            assert(li(ps, k, 0, vars0(g.gs@, lay), t + Seq::<Event>::empty()).0 == ls);
        }
        assert(returns_as(w, r.inst as nat, leak_o(ps, k, pb), e, lay, s, fr, t, n));
    }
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
        o matches Some((c, rk, ends, gs, en)) ==> cut_in(c, r.stk) && cut0_ok(*m, *r, c) && gs == en@.gs && fl0(gs@, c.fl@)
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

pub fn vclone(v: &Vec<bool>) -> (r: Vec<bool>)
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

fn all_cuts(c0: Cut, cert: Vec<Cut>, stk: u64) -> (r: Option<Vec<Cut>>)
    requires cut_in(c0, stk),
    ensures r matches Some(cuts) ==> cuts@.len() > 0 && cuts_in(cuts@, stk) && cuts@[0] == c0,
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
fn cut_pub_x(row: usize, cuts: &Vec<Cut>, fls: &Vec<Vec<bool>>, k: usize, a: &Arena, t: &PT, Ghost(stk): Ghost<u64>) -> (r: bool)
    requires views(fls@) == fls_of(cuts@), k < cuts@.len(), cut_in(cuts@[k as int], stk),
    ensures r ==> cut_pub(row as nat, cuts@, PCut { a: *a, t: *t }, k as int),
{
    let mut bd: Vec<usize> = Vec::new();
    proof { assert(bd@ =~= seq![]); }
    cuts[k].fl[0] && pt_pub_x(row, a, fls, &cuts[k].fl, &mut bd, false, t)
}

/// The trees of all cuts.
fn trees(cx: &Cx, cuts: &Vec<Cut>, Ghost(g0): Ghost<Seq<Rg>>) -> (o: Option<(bool, Ghost<Prog>)>)
    requires cx_ok(*cx), cuts_in(cuts@, cx.stk),
    ensures o matches Some((pb, p)) ==> segs_ok(*cx, cuts@, p@) && p@.gs == g0 && (pb ==> all_pub(cx.pbs@.len(), cuts@, p@)),
{
    hide(seg_ok);
    hide(cx_ok);
    let fls = all_fls(cuts);
    let mut pb = true;
    let ghost mut pcs: Seq<PCut> = seq![];
    let mut k: usize = 0;
    while k < cuts.len()
        invariant
            k <= cuts@.len(), pcs.len() == k, cx_ok(*cx), views(fls@) == fls_of(cuts@), cuts_in(cuts@, cx.stk),
            forall|j: int| 0 <= j < k ==> seg_at(*cx, cuts@, #[trigger] pcs[j], j),
            pb ==> forall|j: int| 0 <= j < k ==> cut_pub(cx.pbs@.len(), cuts@, #[trigger] pcs[j], j),
        decreases cuts@.len() - k,
    {
        let (a, t) = match segment(cx, cuts, k) { Some(y) => y, None => return None };
        proof { assert(cut_in(cuts@[k as int], cx.stk)); }
        if pb { pb = cut_pub_x(cx.pbs.len(), cuts, &fls, k, &a, &t, Ghost(cx.stk)); }
        proof {
            let pc = PCut { a, t };
            assert(seg_at(*cx, cuts@, pc, k as int));
            pcs = pcs.push(pc);
        }
        k += 1;
    }
    Some((pb, Ghost(Prog { cuts: pcs, gs: g0 })))
}

/// The head of row `r`, from the cuts its certificate proposes.
fn head1(m: &MirCrate, tb: &Tabs, r: &Row, cert: Vec<Cut>) -> (o: Option<(Sig, Ghost<En>)>)
    requires tabs_ok(*m, *tb),
    ensures
        o matches Some((g, en)) ==> en_ok(*m, r.inst as nat, en@) && cut0_ok(*m, *r, g.cuts@[0]) && g.gs@ == en@.gs@ && g.stk == r.stk && g.inst == r.inst && g.sym == r.sym
            && g.cuts@.len() > 0 && cuts_in(g.cuts@, g.stk) && fl0(g.gs@, g.cuts@[0].fl@) && ex_ok(*m, r.inst as nat, g.rk, g.ends, g.gs@),
{
    hide(cut0_ok);
    hide(ex_ok);
    hide(en_ok);
    hide(cut_in);
    hide(fl0);
    hide(tabs_ok);
    let (c0, rk, ends, gs, en) = match cut0(m, tb, r) { Some(x) => x, None => return None };
    let cuts = match all_cuts(c0, cert, r.stk) { Some(c) => c, None => return None };
    Some((Sig { inst: r.inst, sym: r.sym, stk: r.stk, cuts, rk, ends, gs }, en))
}

/// The head, and the length of the row's code.
pub fn head(img: &Image, m: &MirCrate, tb: &Tabs, pol: &Policy, r: &Row, cert: Cert) -> (o: Option<(Sig, u64)>)
    requires tabs_ok(*m, *tb),
    ensures o matches Some((g, _)) ==> sig_ok(*img, *m, *pol, *r, g),
{
    hide(cut0_ok);
    hide(ex_ok);
    hide(en_ok);
    hide(in_subset);
    hide(entry_sat);
    hide(cuts_in);
    hide(sig_ok);
    hide(fl0);
    hide(tabs_ok);
    if r.eff || !sat_row(img, m, tb, pol, r) { return None; }
    let (g, en) = match head1(m, tb, r, cert.cuts) { Some(x) => x, None => return None };
    proof { lemma_sig(*img, *m, *pol, *r, g, en@); }
    Some((g, cert.len))
}

#[verifier::spinoff_prover]
proof fn lemma_sig(img: Image, m: MirCrate, pol: Policy, r: Row, g: Sig, en: En)
    requires
        en_ok(m, r.inst as nat, en), cut0_ok(m, r, g.cuts@[0]), g.gs@ == en.gs@, g.stk == r.stk, g.inst == r.inst, g.sym == r.sym, !r.eff, g.cuts@.len() > 0, cuts_in(g.cuts@, g.stk),
        fl0(g.gs@, g.cuts@[0].fl@), ex_ok(m, r.inst as nat, g.rk, g.ends, g.gs@), in_subset(m, cpol(pol), r.inst as nat),
        forall|w: World| w.img == img && w.m == m && w.cp == cpol(pol) ==> #[trigger] entry_sat(w, r),
    ensures sig_ok(img, m, pol, r, g),
{
    hide(cuts_in);
    hide(ex_ok);
    hide(entry_sat);
    hide(in_subset);
    hide(fl0);
    hide(at_cut);
    hide(crate::elf::loaded);
    hide(entry);
    assert forall|w: World, e: Env, lay: Layout, a: Seq<Val>, sl: Seq<Val>, s: MState| w.img == img && w.m == m && #[trigger] entry(w, r, e, lay, a, sl, s)
        implies ent(img, g, lay, s, a, mir_entry(m, r.inst as nat, a, sl)) && lay.rsp + 8 <= u64::MAX by {
        let q = q0(g.gs@, lay, s, a);
        assert(lay.rsp == s.gpr[4] && lay.ret == crate::state::le_bytes(s.mem, s.gpr[4], 8) && r.stk <= lay.stk) by { reveal(entry); }
        assert(pinv(q, lay, s));
        assert(rgs_ok(en.gs@, lay, s) && mem_rel(lay, s, s) && crate::elf::loaded(img, lay.base, s));
        assert(pin(q, lay, s));
    }
}

/// **The check of row `k`**: its trees, by the heads `sigs` of all rows, and whether the rows before have a leakage function (`pbs`).
pub fn check_fn(img: &Image, m: &MirCrate, tb: &Tabs, pol: &Policy, sigs: &Vec<Sig>, k: usize, len: u64, pbs: &Vec<bool>, Ghost(ps0): Ghost<Seq<Prog>>) -> (o: Option<(bool, Ghost<Prog>)>)
    requires tabs_ok(*m, *tb), k == pbs@.len() == ps0.len(), k < sigs@.len(), forall|j: int| 0 <= j < sigs@.len() ==> sig_in(#[trigger] sigs@[j]),
    ensures o matches Some((pb, p)) ==> row_step(*img, *m, *pol, sigs@, ps0, pbs@, k as nat, p@, pb) && p@.gs == sigs@[k as int].gs@,
{
    hide(segs_ok);
    hide(all_pub);
    hide(holds);
    hide(row_step);
    hide(tabs_ok);
    hide(ctmir::sem::inst_body);
    hide(cut_in);
    hide(seg_ok);
    let g = &sigs[k];
    let b = match t_inst_body(m, tb, g.inst) { Some(b) => b, None => return None };
    let code = match code_at(img, g.sym, len) { Some(v) => v, None => return None };
    if !holds_x(img, g.sym, code.as_slice()) || !crate::mem_img::img_ok_x(img) { return None; }
    let mut gs = rgs_clone(&g.gs);
    proof { assert(gs@.take(gs@.len() as int) =~= gs@); assert(grown(*img, g.gs@, gs@)) by { reveal(grown); } }
    roms(img, &code, g.sym, &mut gs);
    let rows = insts(sigs);
    let stops = stops_of(&g.cuts);
    let x = Mx { m, tb, pol, rows: &rows };
    let cx = Cx { code, sym: g.sym, stk: g.stk, rk: &g.rk, en: &g.ends, gs, x: &x, bi: g.inst, b, stops: &stops, sigs, pbs, gh: Ghost(CG { img: *img, ps: ps0 }) };
    let (pb, p) = match trees(&cx, &g.cuts, Ghost(g.gs@)) { Some(y) => y, None => return None };
    proof {
        assert(row_facts(cx, *g, p@, pb));
        lemma_row_step(cx, *g, p@, pb);
    }
    Some((pb, p))
}

/// The claims of all rows of `ps` for the calls MIR completes with less than `n` fuel.
pub open spec fn below(img: Image, m: MirCrate, pol: Policy, sigs: Seq<Sig>, ps: Seq<Prog>, pbs: Seq<bool>, n: nat) -> bool {
    forall|j: int, i: nat| 0 <= j < sigs.len() && i < n ==> #[trigger] claim(img, m, pol, ps, sigs[j], j as nat, pbs[j], i)
}

/// The table `ps`, `pbs` begins with the rows `ps0`, `pbs0`, then row `k`.
pub open spec fn begun(ps0: Seq<Prog>, pbs0: Seq<bool>, p: Prog, pb: bool, k: nat, ps: Seq<Prog>, pbs: Seq<bool>) -> bool {
    k < ps.len() && k < pbs.len() && ps[k as int] == p && pbs[k as int] == pb && ps0.len() == pbs0.len() == k
        && (forall|i: int| 0 <= i < k ==> #[trigger] ps0[i] == ps[i]) && forall|i: int| 0 <= i < k ==> #[trigger] pbs0[i] == pbs[i]
}

/// **What the check of row `k` gives**: in every table that begins with the rows so far, its claim at fuel `n` follows from all rows' at less.
pub open spec fn row_step(img: Image, m: MirCrate, pol: Policy, sigs: Seq<Sig>, ps0: Seq<Prog>, pbs0: Seq<bool>, k: nat, p: Prog, pb: bool) -> bool {
    forall|ps: Seq<Prog>, pbs: Seq<bool>, n: nat| #[trigger] begun(ps0, pbs0, p, pb, k, ps, pbs) && #[trigger] below(img, m, pol, sigs, ps, pbs, n)
        ==> claim(img, m, pol, ps, sigs[k as int], k, pb, n)
}

/// A claim by a longer table, and without its leaks.
proof fn lemma_claim_take(img: Image, m: MirCrate, pol: Policy, ps: Seq<Prog>, qs: Seq<Prog>, g: Sig, k: nat, pb: bool, pb2: bool, n: nat)
    requires claim(img, m, pol, ps, g, k, pb, n), pb2 ==> pb && k < ps.len() && k < qs.len() && forall|i: int| 0 <= i <= k ==> #[trigger] ps[i] == qs[i],
    ensures claim(img, m, pol, qs, g, k, pb2, n),
{
    hide(ent);
    hide(mrun);
    hide(leaks_as);
    hide(at_ret);
    hide(gos);
    assert forall|e: Env, lay: Layout, s: MState, a: Seq<Val>, f: Frame, fr: Frame, tr: Seq<Event>|
        #[trigger] ent(img, g, lay, s, a, f) && #[trigger] mrun(m, cpol(pol), g.inst as nat, f, n, fr, tr) implies #[trigger] did(img, qs, g, k, pb2, e, lay, s, a, fr, tr) by {
        assert(did(img, ps, g, k, pb, e, lay, s, a, fr, tr));
        let z = zf(img, e, lay);
        let (s2, ls, i) = choose|s2: MState, ls: Seq<Leak>, i: nat| #[trigger] did_at(ps, g, k, pb, lay, s, a, fr, tr, z, s2, ls, i);
        if pb2 { lemma_leaks_take(ps, qs, k, q0(g.gs@, lay, s, a).vars, g.cuts@[0].fl@, tr, ls); }
        assert(did_at(qs, g, k, pb2, lay, s, a, fr, tr, z, s2, ls, i));
    }
}

proof fn lemma_row_step(cx: Cx, g: Sig, p: Prog, pb: bool)
    requires row_facts(cx, g, p, pb), cx.pbs@.len() < cx.sigs@.len(), g == cx.sigs@[cx.pbs@.len() as int], cx.pbs@.len() == cx.gh@.ps.len(),
    ensures row_step(cx.gh@.img, *cx.x.m, *cx.x.pol, cx.sigs@, cx.gh@.ps, cx.pbs@, cx.pbs@.len(), p, pb),
{
    hide(claim);
    hide(row_facts);
    let (img, m, pol, k) = (cx.gh@.img, *cx.x.m, *cx.x.pol, cx.pbs@.len());
    assert forall|ps: Seq<Prog>, pbs: Seq<bool>, n: nat| #[trigger] begun(cx.gh@.ps, cx.pbs@, p, pb, k, ps, pbs) && #[trigger] below(img, m, pol, cx.sigs@, ps, pbs, n)
        implies claim(img, m, pol, ps, g, k, pb, n) by {
        assert forall|j: int, i: nat| 0 <= j < cx.sigs@.len() && pw(i) <= (pw(n) - 1) as nat implies #[trigger] claim_x(cx, j, i) by {
            lemma_pw(i, n);
            lemma_pw(n, i);
            assert(claim(img, m, pol, ps, cx.sigs@[j], j as nat, pbs[j], i));
            lemma_claim_take(img, m, pol, ps, cx.gh@.ps, cx.sigs@[j], j as nat, pbs[j], pb_at(cx, j), i);
        }
        lemma_claim(cx, g, ps, p, pb, n);
    }
}

fn rgs_clone(v: &Vec<Rg>) -> (r: Vec<Rg>)
    ensures r@ == v@,
{
    let mut r: Vec<Rg> = Vec::new();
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

/// The instances that have rows: a call to one of them ends a MIR path (`tv_mt`).
fn insts(sigs: &Vec<Sig>) -> Vec<usize> {
    let mut r: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    while k < sigs.len()
        decreases sigs@.len() - k,
    {
        r.push(sigs[k].inst);
        k += 1;
    }
    r
}

fn stops_of(cuts: &Vec<Cut>) -> Vec<usize> {
    let mut r: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    while k < cuts.len()
        decreases cuts@.len() - k,
    {
        r.push(cuts[k].bb);
        k += 1;
    }
    r
}

} // verus!

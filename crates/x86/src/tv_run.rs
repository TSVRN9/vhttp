//! What a path of a segment claims (docs/x86/design.md §8): the machine runs along the tree and is at its end where the MIR run is; what
//! the check of a row uses of the other rows, the claims of their calls at less MIR fuel; and the steps by which a claim is put together.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::abi::ctx_of;
#[cfg(verus_keep_ghost)]
use crate::elf::loaded;
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::mem_run::*;
use crate::mem::MemTab;
#[cfg(verus_keep_ghost)]
use crate::mem::mem_in;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::state::{Leak, MState};
#[cfg(verus_keep_ghost)]
use crate::step::{run, Env, RunOut};
use crate::tv_cut::*;
#[cfg(verus_keep_ghost)]
use crate::tv_kont::*;
use crate::tv_leak::*;
use crate::tv_mt::*;
#[cfg(verus_keep_ghost)]
use crate::tv_mx::{at_ret, cuts_in};
use crate::tv_mx::RK;
#[cfg(verus_keep_ghost)]
use crate::tv_same::*;
use crate::tv_shape::Ends;
use crate::tv_sym::*;
use crate::tv_term::*;
use ctcore::sem::{Event, Frame, Val};
#[cfg(verus_keep_ghost)]
use ctmir::eval_tab::tabs_ok;
use ctmir::mir::*;
#[cfg(verus_keep_ghost)]
use ctmir::policy::cpol;
#[cfg(verus_keep_ghost)]
use ctmir::sem::inst_body;
use vstd::prelude::*;

verus! {

// ---- a row as its callers see it ----

/// Its instance, address and stack bound; its cuts, the first of them the entry, whose variables are the entry's words; its result; its
/// regions without the image's words.
pub struct Sig { pub inst: usize, pub sym: u64, pub stk: u64, pub cuts: Vec<Cut>, pub rk: RK, pub ends: Ends, pub gs: Vec<Rg> }

pub open spec fn sig_in(g: Sig) -> bool { g.cuts@.len() > 0 && cuts_in(g.cuts@, g.stk) && g.cuts@[0].src@.len() == 0 && g.cuts@[0].bb == 0 }

/// The valuation at an entry with the MIR arguments `a`.
pub open spec fn q0(gs: Seq<Rg>, lay: Layout, s: MState, a: Seq<Val>) -> Rho {
    Rho { vars: Seq::new(V_CUT as nat, |k: int| if k == 0 { lay.base } else if k == 1 { lay.fs } else if k == 2 { lay.ret } else if k == 3 { lay.rsp } else if k < V_ARG { s.gpr[k - 4] } else { crate::abi::arg_word(lay, k - V_ARG) }),
        mem: s.mem, vals: a, gs, cs: Map::empty(), may: ISet::empty(), lv: ISet::empty() }
}

/// `s` enters the row at `lay`, its MIR frame `f`.
pub open spec fn ent(img: Image, g: Sig, lay: Layout, s: MState, a: Seq<Val>, f: Frame) -> bool {
    at_cut(g.cuts@[0], q0(g.gs@, lay, s, a), lay, s, f, s) && loaded(img, lay.base, s) && g.stk <= lay.stk
}

/// A run in `lay`; its code is wherever the image has it.
pub open spec fn zf(img: Image, e: Env, lay: Layout) -> Fix { Fix { ctx: ctx_of(img, lay), e, ret: lay.ret, rsp0: lay.rsp, sp: lay.rsp, at: 0, bs: seq![] } }

/// `goes` that passes no return of a caller either: the run stays at or below `z.rsp0`.
pub open spec fn gos(z: Fix, s: MState, s2: MState, ls: Seq<Leak>, n: nat) -> bool {
    forall|ret: u64, sp: u64| z.rsp0 <= sp && sp + 8 <= u64::MAX ==> #[trigger] goes(Fix { ret, rsp0: sp, ..z }, s, s2, ls, n)
}

/// A unit result is `()` in MIR.
pub open spec fn unit0(rk: RK, fr: Frame) -> bool { rk.unit ==> fr.locals[0] == Val::Unit }

pub open spec fn did_at(ps: Seq<Prog>, g: Sig, k: nat, pb: bool, lay: Layout, s: MState, a: Seq<Val>, fr: Frame, tr: Seq<Event>, z: Fix, s2: MState, ls: Seq<Leak>, n: nat) -> bool {
    &&& gos(z, s, s2, ls, n) && at_ret(g.rk, g.ends, g.gs@, fr, lay, s, s2) && unit0(g.rk, fr)
    &&& pb ==> leaks_as(ps, k, q0(g.gs@, lay, s, a).vars, g.cuts@[0].fl@, tr, ls)
}

/// The machine returns from the call with the MIR run's result `fr`, and leaks what row `k`'s leakage function says if `pb`.
pub open spec fn did(img: Image, ps: Seq<Prog>, g: Sig, k: nat, pb: bool, e: Env, lay: Layout, s: MState, a: Seq<Val>, fr: Frame, tr: Seq<Event>) -> bool {
    exists|s2: MState, ls: Seq<Leak>, n: nat| #[trigger] did_at(ps, g, k, pb, lay, s, a, fr, tr, zf(img, e, lay), s2, ls, n)
}

/// **The claim of row `k` for the calls MIR completes with `n` fuel.**
pub open spec fn claim(img: Image, m: MirCrate, pol: ctmir::policy::Policy, ps: Seq<Prog>, g: Sig, k: nat, pb: bool, n: nat) -> bool {
    forall|e: Env, lay: Layout, s: MState, a: Seq<Val>, f: Frame, fr: Frame, tr: Seq<Event>|
        #[trigger] ent(img, g, lay, s, a, f) && #[trigger] mrun(m, cpol(pol), g.inst as nat, f, n, fr, tr) ==> #[trigger] did(img, ps, g, k, pb, e, lay, s, a, fr, tr)
}

// ---- the function under check ----

/// The image, and the trees of the rows before.
pub ghost struct CG { pub img: Image, pub ps: Seq<Prog> }

/// For tests, which check a segment and claim nothing.
pub fn no_gh() -> Ghost<CG> { Ghost(arbitrary()) }

/// The function: its code bytes, from image offset `sym` on, its stack bound and its result, the regions and image words it may read; its MIR
/// body `b`, instance `bi`, and the blocks that have cuts; every row's `Sig`, and for the rows before, whether it has a leakage function; the byte
/// routines' addresses.
pub struct Cx<'a> {
    pub code: Vec<u8>, pub sym: u64, pub stk: u64, pub rk: &'a RK, pub en: &'a Ends, pub gs: Vec<Rg>,
    pub x: &'a Mx<'a>, pub bi: usize, pub b: &'a Body, pub stops: &'a Vec<usize>, pub sigs: &'a Vec<Sig>, pub pbs: &'a Vec<bool>, pub mt: &'a MemTab, pub gh: Ghost<CG>,
}

pub open spec fn cx_ok(cx: Cx) -> bool {
    tabs_ok(*cx.x.m, *cx.x.tb) && inst_body(*cx.x.m, cx.bi as nat) == Some(*cx.b) && mem_in(cx.gh@.img, *cx.mt) && forall|k: int| 0 <= k < cx.sigs@.len() ==> sig_in(#[trigger] cx.sigs@[k])
}

/// Row `k` has a leakage function, and is one of those before.
pub open spec fn pb_at(cx: Cx, k: int) -> bool { 0 <= k < cx.pbs@.len() && cx.pbs@[k] }

pub open spec fn claim_x(cx: Cx, k: int, n: nat) -> bool { claim(cx.gh@.img, *cx.x.m, *cx.x.pol, cx.gh@.ps, cx.sigs@[k], k as nat, pb_at(cx, k), n) }

/// The rows' claims for every call that weighs no more than `wt`.
pub open spec fn rows_ok(cx: Cx, wt: nat) -> bool { forall|k: int, n: nat| 0 <= k < cx.sigs@.len() && pw(n) <= wt ==> #[trigger] claim_x(cx, k, n) }

/// `z` is the function entered in `s0` at `lay`, its bytes in place.
pub open spec fn fixed(cx: Cx, q: Rho, z: Fix, lay: Layout, s0: MState) -> bool {
    &&& z.at == lay.base + cx.sym && z.bs == cx.code@ && z.ret == lay.ret && z.rsp0 == lay.rsp && z.ctx == ctx_of(cx.gh@.img, lay)
    &&& code_in(z, s0.mem, s0.wr) && loaded(cx.gh@.img, lay.base, s0)
    &&& cx.stk <= lay.stk && q.gs == cx.gs@ && no_may(q)
}

/// The machine is in `s`, which `m` describes under `q`, on a path with `facts`.
pub open spec fn at(cx: Cx, ns: Seq<Node>, facts: Seq<Fact>, m: MS, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState) -> bool {
    fixed(cx, q, z, lay, s0) && facts_ok(ns, q, facts) && msim(ns, q, lay, s0, m, s)
}

/// What the MIR run still does: it returns in `fr` with the events `tr`; its weight.
pub ghost struct Rem { pub wt: nat, pub fr: Frame, pub tr: Seq<Event> }

pub open spec fn left_l(cx: Cx, ns: Seq<Node>, q: Rho, l: ML, r: Rem) -> bool { rows_ok(cx, r.wt) && todo(*cx.x.m, cpol(*cx.x.pol), *cx.b, ns, q, l, r.wt, r.fr, r.tr) }

pub open spec fn left_t(cx: Cx, ns: Seq<Node>, q: Rho, t: MT, r: Rem) -> bool { rows_ok(cx, r.wt) && tdone(*cx.x.m, cpol(*cx.x.pol), *cx.b, ns, q, t, r.wt, r.fr, r.tr) }

/// The MIR run and the machine, in `s2`, are at cut `c` under `q3`, with `n` fuel left.
pub open spec fn onward(cx: Cx, c: Cut, nv: Seq<u64>, q3: Rho, lay: Layout, s0: MState, s2: MState, n: nat, r: Rem) -> bool {
    let g = sframe(c.a.ns@, q3, c.f);
    q3.vars == nv && q3.gs == cx.gs@ && no_may(q3) && pw(n) <= r.wt && at_cut(c, q3, lay, s0, g, s2) && ran(*cx.x.m, cpol(*cx.x.pol), *cx.b, c.bb as nat, g, n, r.fr, r.tr)
}

/// The end `en` of a path, reached in `s2`: a return with the MIR run's result, or a cut where both go on.
pub open spec fn fin_at(cx: Cx, cuts: Seq<Cut>, ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, s2: MState, en: XE, r: Rem) -> bool {
    match en {
        XE::End => r.tr.len() == 0 && at_ret(*cx.rk, *cx.en, cx.gs@, r.fr, lay, s0, s2) && unit0(*cx.rk, r.fr),
        XE::Goto(c, ids) => c < cuts.len() && exists|q3: Rho, n: nat| #[trigger] onward(cx, cuts[c as int], next_vars(ns, q, ids), q3, lay, s0, s2, n, r),
        XE::Dead => false,
    }
}

pub open spec fn past(r: Rem, n: nat) -> Rem { Rem { tr: r.tr.skip(n as int), ..r } }

pub open spec fn ends_at(cx: Cx, cuts: Seq<Cut>, ns: Seq<Node>, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem, p: (Seq<Event>, Seq<Leak>, XE), s2: MState, n: nat) -> bool {
    gos(z, s, s2, p.1, n) && fin_at(cx, cuts, ns, q, lay, s0, s2, p.2, past(r, p.0.len()))
}

/// `q`'s path in `w` is what the machine does from `s`, and what `r` says of the MIR run.
pub open spec fn ends(cx: Cx, cuts: Seq<Cut>, ns: Seq<Node>, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem, w: PT) -> bool {
    let p = pend(ns, q, w);
    &&& cs_ok(cx.gh@.ps, ns, q, w) && p.0.len() <= r.tr.len() && r.tr.take(p.0.len() as int) == p.0
    &&& exists|s2: MState, n: nat| #[trigger] ends_at(cx, cuts, ns, q, z, lay, s0, s, r, p, s2, n)
}

/// The run from `s` under `q` is a path of `w`, under a valuation that knows the calls on the way too.
pub open spec fn good(cx: Cx, cuts: Seq<Cut>, n0: Seq<Node>, q: Rho, n1: Seq<Node>, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem, w: PT) -> bool {
    exists|q2: Rho| #[trigger] same(n0, q, q2) && ends(cx, cuts, n1, q2, z, lay, s0, s, r, w)
}

/// **What the machine explorer claims** of `w`, from the state `m` under `facts`, where the MIR path has come to `l`.
pub open spec fn mx_right(cx: Cx, cuts: Seq<Cut>, n0: Seq<Node>, facts: Seq<Fact>, m: MS, l: ML, n1: Seq<Node>, w: PT) -> bool {
    forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem| #[trigger] at(cx, n0, facts, m, q, z, lay, s0, s) && #[trigger] left_l(cx, n0, q, l, r)
        ==> good(cx, cuts, n0, q, n1, z, lay, s0, s, r, w)
}

/// `w` is `t` with the machine's part, run from `m`, at each end.
pub open spec fn att_right(cx: Cx, cuts: Seq<Cut>, n0: Seq<Node>, facts: Seq<Fact>, m: MS, t: MT, n1: Seq<Node>, w: PT) -> bool {
    forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem| #[trigger] at(cx, n0, facts, m, q, z, lay, s0, s) && #[trigger] left_t(cx, n0, q, t, r)
        ==> good(cx, cuts, n0, q, n1, z, lay, s0, s, r, w)
}

// ---- machine runs ----

pub proof fn lemma_gos_refl(z: Fix, s: MState)
    ensures gos(z, s, s, seq![], 0),
{
    assert forall|ret: u64, sp: u64| z.rsp0 <= sp && sp + 8 <= u64::MAX implies #[trigger] goes(Fix { ret, rsp0: sp, ..z }, s, s, seq![], 0) by { lemma_goes_refl(Fix { ret, rsp0: sp, ..z }, s); }
}

pub proof fn lemma_gos_trans(z: Fix, a: MState, b: MState, c: MState, t1: Seq<Leak>, n1: nat, t2: Seq<Leak>, n2: nat)
    requires gos(z, a, b, t1, n1), gos(z, b, c, t2, n2),
    ensures gos(z, a, c, t1 + t2, n1 + n2),
{
    assert forall|ret: u64, sp: u64| z.rsp0 <= sp && sp + 8 <= u64::MAX implies #[trigger] goes(Fix { ret, rsp0: sp, ..z }, a, c, t1 + t2, n1 + n2) by {
        lemma_goes_trans(Fix { ret, rsp0: sp, ..z }, a, b, c, t1, n1, t2, n2);
    }
}

/// A run of a callee is one of its caller, whose `rsp` at entry is no lower.
pub proof fn lemma_gos_up(z: Fix, y: Fix, a: MState, b: MState, t: Seq<Leak>, n: nat)
    requires gos(z, a, b, t, n), y.ctx == z.ctx, y.e == z.e, z.rsp0 <= y.rsp0,
    ensures gos(y, a, b, t, n),
{
    assert forall|ret: u64, sp: u64| y.rsp0 <= sp && sp + 8 <= u64::MAX implies #[trigger] goes(Fix { ret, rsp0: sp, ..y }, a, b, t, n) by {
        assert(goes(Fix { ret, rsp0: sp, ..z }, a, b, t, n));
        lemma_goes_at(Fix { ret, rsp0: sp, ..z }, Fix { ret, rsp0: sp, ..y }, a, b, t, n);
    }
}

pub proof fn lemma_goes_at(z: Fix, y: Fix, a: MState, b: MState, t: Seq<Leak>, n: nat)
    requires goes(z, a, b, t, n), y.ctx == z.ctx, y.e == z.e, z.rsp0 == y.rsp0, z.ret == y.ret,
    ensures goes(y, a, b, t, n),
{
    hide(run);
    reveal(goes);
    assert forall|k: nat, m: nat| #[trigger] run(y.ctx, y.e, a, y.ret, y.rsp0, k, m + n) == {
        let r = run(y.ctx, y.e, b, y.ret, y.rsp0, k, m);
        RunOut { trace: t + r.trace, calls: r.calls, end: r.end }
    } by { let _ = run(z.ctx, z.e, a, z.ret, z.rsp0, k, m + n); }
}

pub proof fn lemma_gos_goes(z: Fix, a: MState, b: MState, t: Seq<Leak>, n: nat)
    requires gos(z, a, b, t, n), z.rsp0 + 8 <= u64::MAX,
    ensures goes(z, a, b, t, n),
{
    assert(goes(Fix { ret: z.ret, rsp0: z.rsp0, ..z }, a, b, t, n));
}

// ---- a path put together ----

/// Leaks of the machine in front.
pub proof fn lemma_ends_lk(cx: Cx, cuts: Seq<Cut>, ns: Seq<Node>, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, s1: MState, n1: nat, r: Rem, ls: Vec<SL>, w: Box<PT>)
    requires ends(cx, cuts, ns, q, z, lay, s0, s1, r, *w), gos(z, s, s1, sl_vals(ns, q, ls@), n1),
    ensures ends(cx, cuts, ns, q, z, lay, s0, s, r, PT::Lk(ls, w)),
{
    let p = pend(ns, q, *w);
    let (s2, n) = choose|s2: MState, n: nat| #[trigger] ends_at(cx, cuts, ns, q, z, lay, s0, s1, r, p, s2, n);
    lemma_gos_trans(z, s, s1, s2, sl_vals(ns, q, ls@), n1, p.1, n);
    assert(ends_at(cx, cuts, ns, q, z, lay, s0, s, r, pend(ns, q, PT::Lk(ls, w)), s2, n1 + n));
}

pub proof fn lemma_ends_if(cx: Cx, cuts: Seq<Cut>, ns: Seq<Node>, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem, c: usize, x: Box<PT>, y: Box<PT>)
    requires ends(cx, cuts, ns, q, z, lay, s0, s, r, if val(ns, q, c) != 0 { *x } else { *y }),
    ensures ends(cx, cuts, ns, q, z, lay, s0, s, r, PT::If(c, x, y)),
{
}

/// The path of what is left after the events `t` and the leaks `ls`.
proof fn lemma_ends_past(cx: Cx, cuts: Seq<Cut>, ns: Seq<Node>, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, s1: MState, n1: nat, r: Rem, r1: Rem, t: Seq<Event>, ls: Seq<Leak>, x: PT, w: PT)
    requires
        ends(cx, cuts, ns, q, z, lay, s0, s1, r1, x), gos(z, s, s1, ls, n1), cs_ok(cx.gh@.ps, ns, q, w), r.tr == t + r1.tr, r1.wt <= r.wt, r1.fr == r.fr,
        pend(ns, q, w) == (t + pend(ns, q, x).0, ls + pend(ns, q, x).1, pend(ns, q, x).2),
    ensures ends(cx, cuts, ns, q, z, lay, s0, s, r, w),
{
    hide(gos);
    let (p, p1) = (pend(ns, q, w), pend(ns, q, x));
    let (s2, n) = choose|s2: MState, n: nat| #[trigger] ends_at(cx, cuts, ns, q, z, lay, s0, s1, r1, p1, s2, n);
    lemma_gos_trans(z, s, s1, s2, ls, n1, p1.1, n);
    assert(r.tr.take(p.0.len() as int) =~= t + r1.tr.take(p1.0.len() as int));
    assert(r.tr.skip(p.0.len() as int) =~= r1.tr.skip(p1.0.len() as int));
    let (a, b) = (past(r1, p1.0.len()), past(r, p.0.len()));
    assert(fin_at(cx, cuts, ns, q, lay, s0, s2, p.2, b)) by {
        if let XE::Goto(c, ids) = p.2 {
            let nv = next_vars(ns, q, ids);
            let (q3, k) = choose|q3: Rho, k: nat| #[trigger] onward(cx, cuts[c as int], nv, q3, lay, s0, s2, k, a);
            assert(onward(cx, cuts[c as int], nv, q3, lay, s0, s2, k, b));
        }
    }
    assert(ends_at(cx, cuts, ns, q, z, lay, s0, s, r, p, s2, n1 + n));
}

pub proof fn lemma_ends_ev(cx: Cx, cuts: Seq<Cut>, ns: Seq<Node>, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem, e: SE, w: Box<PT>)
    requires ends(cx, cuts, ns, q, z, lay, s0, s, past(r, 1), *w), r.tr.len() > 0, r.tr == seq![sev(ns, q, e)] + r.tr.skip(1),
    ensures ends(cx, cuts, ns, q, z, lay, s0, s, r, PT::Ev(e, w)),
{
    lemma_gos_refl(z, s);
    let l = pend(ns, q, *w).1;
    assert(Seq::<Leak>::empty() + l =~= l);
    lemma_ends_past(cx, cuts, ns, q, z, lay, s0, s, s, 0, r, past(r, 1), seq![sev(ns, q, e)], seq![], *w, PT::Ev(e, w));
}

/// A call to another row in front.
pub proof fn lemma_ends_call(cx: Cx, cuts: Seq<Cut>, ns: Seq<Node>, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, s1: MState, n1: nat, r: Rem, r1: Rem, c: CT, w: Box<PT>)
    requires
        ends(cx, cuts, ns, q, z, lay, s0, s1, r1, *w), gos(z, s, s1, q.cs[c.v].1, n1), r.tr == q.cs[c.v].0 + r1.tr, r1.wt <= r.wt, r1.fr == r.fr,
        c.fl matches Some(fl) ==> leaks_as(cx.gh@.ps, c.j as nat, valn(ns, q, c.ids@), fl@, q.cs[c.v].0, q.cs[c.v].1),
    ensures ends(cx, cuts, ns, q, z, lay, s0, s, r, PT::Call(c, w)),
{
    hide(leaks_as);
    lemma_ends_past(cx, cuts, ns, q, z, lay, s0, s, s1, n1, r, r1, q.cs[c.v].0, q.cs[c.v].1, *w, PT::Call(c, w));
}

/// A byte routine in front.
pub proof fn lemma_ends_mem(cx: Cx, cuts: Seq<Cut>, ns: Seq<Node>, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, s1: MState, n1: nat, r: Rem, c: MC, w: Box<PT>)
    requires ends(cx, cuts, ns, q, z, lay, s0, s1, r, *w), gos(z, s, s1, mem_ls(c.f, wrap(q.vars[0] + c.at), valn(ns, q, c.ids@)), n1),
    ensures ends(cx, cuts, ns, q, z, lay, s0, s, r, PT::Mem(c, w)),
{
    let ls = mem_ls(c.f, wrap(q.vars[0] + c.at), valn(ns, q, c.ids@));
    assert(Seq::<Event>::empty() + pend(ns, q, *w).0 =~= pend(ns, q, *w).0);
    assert(Seq::<Event>::empty() + r.tr =~= r.tr);
    lemma_ends_past(cx, cuts, ns, q, z, lay, s0, s, s1, n1, r, r, seq![], ls, *w, PT::Mem(c, w));
}

pub proof fn lemma_ends_ret(cx: Cx, cuts: Seq<Cut>, ns: Seq<Node>, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem)
    requires r.tr.len() == 0, at_ret(*cx.rk, *cx.en, cx.gs@, r.fr, lay, s0, s), unit0(*cx.rk, r.fr),
    ensures ends(cx, cuts, ns, q, z, lay, s0, s, r, PT::End),
{
    hide(at_ret);
    lemma_gos_refl(z, s);
    assert(r.tr.take(0) =~= seq![]);
    assert(ends_at(cx, cuts, ns, q, z, lay, s0, s, r, pend(ns, q, PT::End), s, 0));
}

proof fn lemma_fin_goto(cx: Cx, cuts: Seq<Cut>, ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, s: MState, r: Rem, c: usize, xs: Seq<usize>, q3: Rho, n: nat)
    requires c < cuts.len(), onward(cx, cuts[c as int], next_vars(ns, q, xs), q3, lay, s0, s, n, r),
    ensures fin_at(cx, cuts, ns, q, lay, s0, s, XE::Goto(c, xs), r),
{
    let en = XE::Goto(c, xs);
    assert(en matches XE::Goto(c2, ids) && c2 == c && ids == xs);
    assert(en matches XE::Goto(c2, ids) && onward(cx, cuts[c2 as int], next_vars(ns, q, ids), q3, lay, s0, s, n, r));
    assert(en matches XE::Goto(c2, ids) && exists|q3: Rho, n: nat| #[trigger] onward(cx, cuts[c2 as int], next_vars(ns, q, ids), q3, lay, s0, s, n, r));
    assert(match en { XE::Goto(c2, ids) => c2 < cuts.len() && exists|q3: Rho, n: nat| #[trigger] onward(cx, cuts[c2 as int], next_vars(ns, q, ids), q3, lay, s0, s, n, r), _ => false });
}

pub proof fn lemma_ends_goto(cx: Cx, cuts: Seq<Cut>, ns: Seq<Node>, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem, c: usize, ids: Vec<usize>, q3: Rho, n: nat)
    requires c < cuts.len(), onward(cx, cuts[c as int], next_vars(ns, q, ids@), q3, lay, s0, s, n, r),
    ensures ends(cx, cuts, ns, q, z, lay, s0, s, r, PT::Goto(c, ids)),
{
    lemma_gos_refl(z, s);
    assert(r.tr.take(0) =~= seq![]);
    assert(r.tr.skip(0) =~= r.tr);
    assert(past(r, 0) == r);
    lemma_fin_goto(cx, cuts, ns, q, lay, s0, s, r, c, ids@, q3, n);
    assert(ends_at(cx, cuts, ns, q, z, lay, s0, s, r, pend(ns, q, PT::Goto(c, ids)), s, 0));
}

/// The path in a grown arena.
pub proof fn lemma_ends_ext(a: Arena, b: Arena, cx: Cx, cuts: Seq<Cut>, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem, w: PT)
    requires ext(a, b), pt_in(a.ns@, w), ends(cx, cuts, a.ns@, q, z, lay, s0, s, r, w),
    ensures ends(cx, cuts, b.ns@, q, z, lay, s0, s, r, w),
{
    hide(gos);
    lemma_pt_ext(a, b, cx.gh@.ps, w);
    let p = pend(a.ns@, q, w);
    assert(pend(b.ns@, q, w) == p && cs_ok(cx.gh@.ps, b.ns@, q, w) == cs_ok(cx.gh@.ps, a.ns@, q, w));
    let (s2, n) = choose|s2: MState, n: nat| #[trigger] ends_at(cx, cuts, a.ns@, q, z, lay, s0, s, r, p, s2, n);
    if let XE::Goto(c, ids) = p.2 { lemma_goto_in(a.ns@, q, w); lemma_valn_ext(a, b, ids); assert(valn(b.ns@, q, ids) == valn(a.ns@, q, ids)); assert(next_vars(b.ns@, q, ids) == next_vars(a.ns@, q, ids)); }
    assert(fin_at(cx, cuts, b.ns@, q, lay, s0, s2, p.2, past(r, p.0.len())));
    assert(ends_at(cx, cuts, b.ns@, q, z, lay, s0, s, r, p, s2, n));
}

proof fn lemma_goto_in(ns: Seq<Node>, q: Rho, w: PT)
    requires pt_in(ns, w),
    ensures pend(ns, q, w).2 matches XE::Goto(_, ids) ==> in_ids(ns, ids),
    decreases w,
{
    match w {
        PT::Lk(_, x) | PT::Ev(_, x) | PT::Call(_, x) | PT::Mem(_, x) => lemma_goto_in(ns, q, *x),
        PT::If(_, x, y) => { lemma_goto_in(ns, q, *x); lemma_goto_in(ns, q, *y); },
        _ => {},
    }
}

/// What holds in a state holds of it in a grown arena and under a grown valuation.
pub proof fn lemma_at_ext(cx: Cx, a: Arena, b: Arena, facts: Seq<Fact>, m: MS, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState)
    requires ext(a, b), facts_in(a.ns@, facts), ms_in(a.ns@, cx.stk, m), at(cx, a.ns@, facts, m, q, z, lay, s0, s),
    ensures at(cx, b.ns@, facts, m, q, z, lay, s0, s),
{
    lemma_facts_ext(a, b, facts);
    lemma_mrel_ext(a, b, cx.stk, m, q, lay, s0, s);
}

pub proof fn lemma_left_l_ext(cx: Cx, a: Arena, b: Arena, q: Rho, l: ML, r: Rem)
    requires ext(a, b), ml_in(a.ns@, l),
    ensures ml_in(b.ns@, l), left_l(cx, b.ns@, q, l, r) == left_l(cx, a.ns@, q, l, r),
{
    hide(todo);
    lemma_todo_ext(*cx.x.m, cpol(*cx.x.pol), *cx.b, a, b, q, l, r.wt, r.fr, r.tr);
}

pub proof fn lemma_left_t_ext(cx: Cx, a: Arena, b: Arena, q: Rho, t: MT, r: Rem)
    requires ext(a, b), mt_in(a.ns@, t),
    ensures left_t(cx, b.ns@, q, t, r) == left_t(cx, a.ns@, q, t, r),
{
    hide(tdone);
    lemma_tdone_ext(*cx.x.m, cpol(*cx.x.pol), *cx.b, a, b, q, t, r.wt, r.fr, r.tr);
}

/// `good` from a later arena is `good` from an earlier one.
pub proof fn lemma_good_back(cx: Cx, cuts: Seq<Cut>, a: Arena, b: Arena, q: Rho, n1: Seq<Node>, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem, w: PT)
    requires ext(a, b), good(cx, cuts, b.ns@, q, n1, z, lay, s0, s, r, w),
    ensures good(cx, cuts, a.ns@, q, n1, z, lay, s0, s, r, w),
{
    hide(ends);
    let q2 = choose|q2: Rho| #[trigger] same(b.ns@, q, q2) && ends(cx, cuts, n1, q2, z, lay, s0, s, r, w);
    lemma_same_refl(a.ns@, q);
    lemma_same_trans(a, b, q, q, q2);
}

pub proof fn lemma_good_ext(cx: Cx, cuts: Seq<Cut>, n0: Seq<Node>, q: Rho, a: Arena, b: Arena, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem, w: PT)
    requires ext(a, b), pt_in(a.ns@, w), good(cx, cuts, n0, q, a.ns@, z, lay, s0, s, r, w),
    ensures good(cx, cuts, n0, q, b.ns@, z, lay, s0, s, r, w),
{
    hide(ends);
    let q2 = choose|q2: Rho| #[trigger] same(n0, q, q2) && ends(cx, cuts, a.ns@, q2, z, lay, s0, s, r, w);
    lemma_ends_ext(a, b, cx, cuts, q2, z, lay, s0, s, r, w);
}

/// One of the sides of `c`, a term of the arena the run is in.
pub proof fn lemma_good_if(cx: Cx, cuts: Seq<Cut>, a: Arena, q: Rho, b: Arena, z: Fix, lay: Layout, s0: MState, s: MState, r: Rem, c: usize, x: Box<PT>, y: Box<PT>)
    requires ext(a, b), a.has(c), good(cx, cuts, a.ns@, q, b.ns@, z, lay, s0, s, r, if val(a.ns@, q, c) != 0 { *x } else { *y }),
    ensures good(cx, cuts, a.ns@, q, b.ns@, z, lay, s0, s, r, PT::If(c, x, y)),
{
    hide(ends);
    let w = if val(a.ns@, q, c) != 0 { *x } else { *y };
    let q2 = choose|q2: Rho| #[trigger] same(a.ns@, q, q2) && ends(cx, cuts, b.ns@, q2, z, lay, s0, s, r, w);
    lemma_same_val(a.ns@, q, q2, c);
    lemma_ext_val(a, b, q2, c);
    lemma_ends_if(cx, cuts, b.ns@, q2, z, lay, s0, s, r, c, x, y);
}

/// Leaks `ls`, terms of the arena the run goes on in, in front.
pub proof fn lemma_good_lk(cx: Cx, cuts: Seq<Cut>, a: Arena, q: Rho, b: Arena, z: Fix, lay: Layout, s0: MState, s: MState, s1: MState, n1: nat, r: Rem, ls: Vec<SL>, w: Box<PT>)
    requires ext(a, b), sls_in(a.ns@, ls@), q.vars.len() > 0, good(cx, cuts, a.ns@, q, b.ns@, z, lay, s0, s1, r, *w), gos(z, s, s1, sl_vals(a.ns@, q, ls@), n1),
    ensures good(cx, cuts, a.ns@, q, b.ns@, z, lay, s0, s, r, PT::Lk(ls, w)),
{
    let q2 = choose|q2: Rho| #[trigger] same(a.ns@, q, q2) && ends(cx, cuts, b.ns@, q2, z, lay, s0, s1, r, *w);
    lemma_same_sls(a.ns@, q, q2, ls@);
    lemma_sls_ext(a, b, ls@);
    assert(sl_vals(b.ns@, q2, ls@) == sl_vals(a.ns@, q2, ls@));
    lemma_ends_lk(cx, cuts, b.ns@, q2, z, lay, s0, s, s1, n1, r, ls, w);
}

} // verus!

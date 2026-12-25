//! Entering another row (docs/x86/design.md §8): a state at a CALL's target is one the callee's row starts from (`tv_run::ent`), at a layout
//! of its own: the return address the CALL pushed, its `rsp`, its stack below, and its regions inside the caller's.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::elf::{loaded, seg_hit};
use crate::mem_run::Fix;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, state_ok, wrap, writable};
use crate::tv_area::*;
use crate::tv_args::*;
use crate::tv_cut::*;
use crate::tv_leak::*;
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use crate::tv_mx::rsp_down;
use crate::tv_run::*;
use crate::tv_step_ro::off_base;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::Val;
use vstd::prelude::*;

verus! {

// ---- its regions ----

/// One parameter has one address, and one length word.
pub open spec fn args_ok(gs: Seq<Rg>) -> bool {
    forall|j: int, k: int| 0 <= j < gs.len() && 0 <= k < gs.len() && (#[trigger] gs[j]).arg == (#[trigger] gs[k]).arg
        ==> gs[j].p == gs[k].p && (gs[j].len matches RLen::Reg(r) ==> gs[k].len matches RLen::Reg(x) ==> r == x)
}

fn var_is(a: &Arena, i: usize, v: usize) -> (r: bool)
    ensures r ==> i < a.ns@.len() && a.ns@[i as int] == Node::Var(v),
{
    i < a.ns.len() && match a.ns[i] { Node::Var(k) => k == v, _ => false }
}

/// An exclusive region that a caller follows byte by byte is at most this long.
pub const AREA: u64 = 4096;

/// The region `g` is at `x`; if the callee may write it, its size is known.
pub open spec fn at_place(hs: Seq<Rg>, stk: u64, off: u64, ns: Seq<Node>, m: MS, g: Rg, x: Pl) -> bool {
    g_ok(g) && pl_ok(hs, stk, off, ns, m, g, x) && (g.x ==> (x.z matches Some(z) && z <= AREA))
}

/// Every region has its place, and one the callee may write meets no other.
pub open spec fn all_placed(hs: Seq<Rg>, stk: u64, off: u64, ns: Seq<Node>, m: MS, gs: Seq<Rg>, ps: Seq<Pl>) -> bool {
    &&& ps.len() == gs.len() && forall|k: int| 0 <= k < gs.len() ==> at_place(hs, stk, off, ns, m, #[trigger] gs[k], ps[k])
    &&& forall|j: int, k: int| 0 <= j < gs.len() && 0 <= k < gs.len() && j != k && (#[trigger] gs[k]).x ==> far(ps[k], #[trigger] ps[j])
}

fn regions(hs: &Vec<Rg>, stk: u64, off: u64, a: &Arena, m: &MS, gs: &Vec<Rg>) -> (r: Option<Vec<Pl>>)
    requires a.wf(), m.g@.len() == 16, forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a.ns@.len(), off <= stk,
    ensures r matches Some(ps) ==> args_ok(gs@) && all_placed(hs@, stk, off, a.ns@, *m, gs@, ps@),
{
    let mut ps: Vec<Pl> = Vec::new();
    let mut k: usize = 0;
    while k < gs.len()
        invariant
            k <= gs@.len(), a.wf(), m.g@.len() == 16, forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a.ns@.len(), off <= stk, ps@.len() == k,
            forall|i: int| 0 <= i < k ==> at_place(hs@, stk, off, a.ns@, *m, #[trigger] gs@[i], ps@[i]),
        decreases gs@.len() - k,
    {
        let x = match place(hs, stk, off, a, m, &gs[k]) { Some(x) => x, None => return None };
        if gs[k].x && !matches!(x.z, Some(z) if z <= AREA) { return None; }
        ps.push(x);
        k += 1;
    }
    let mut k: usize = 0;
    while k < gs.len()
        invariant
            k <= gs@.len(), ps@.len() == gs@.len(),
            forall|i: int, j: int| 0 <= i < k && 0 <= j < gs@.len() && (#[trigger] gs@[i]).arg == (#[trigger] gs@[j]).arg
                ==> gs@[i].p == gs@[j].p && (gs@[i].len matches RLen::Reg(r) ==> gs@[j].len matches RLen::Reg(x) ==> r == x),
            forall|i: int, j: int| 0 <= i < k && 0 <= j < gs@.len() && i != j && (#[trigger] gs@[i]).x ==> far(ps@[i], #[trigger] ps@[j]),
        decreases gs@.len() - k,
    {
        let g = gs[k];
        let mut j: usize = 0;
        while j < gs.len()
            invariant
                j <= gs@.len(), g == gs@[k as int], k < gs@.len(), ps@.len() == gs@.len(),
                forall|i: int| 0 <= i < j && g.arg == (#[trigger] gs@[i]).arg ==> g.p == gs@[i].p && (g.len matches RLen::Reg(r) ==> gs@[i].len matches RLen::Reg(x) ==> r == x),
                forall|i: int| 0 <= i < j && i != k && g.x ==> far(ps@[k as int], #[trigger] ps@[i]),
            decreases gs@.len() - j,
        {
            let h = gs[j];
            if h.arg == g.arg {
                if h.p != g.p { return None; }
                if let (RLen::Reg(r), RLen::Reg(x)) = (g.len, h.len) { if r != x { return None; } }
            }
            if g.x && j != k && !far_x(ps[k], ps[j]) { return None; }
            j += 1;
        }
        k += 1;
    }
    Some(ps)
}

/// The same over an earlier arena, of which `m` is a state.
proof fn lemma_placed_back(hs: Seq<Rg>, stk: u64, off: u64, a: Arena, b: Arena, m: MS, gs: Seq<Rg>, ps: Seq<Pl>)
    requires all_placed(hs, stk, off, b.ns@, m, gs, ps), ext(a, b), ms_in(a.ns@, stk, m),
    ensures all_placed(hs, stk, off, a.ns@, m, gs, ps),
{
    hide(mrel);
    hide(lies);
    assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] mrel(a.ns@, q, lay, s0, m, s) implies mrel(b.ns@, q, lay, s0, m, s) by { lemma_mrel_ext(a, b, stk, m, q, lay, s0, s); }
    assert forall|k: int| 0 <= k < gs.len() implies at_place(hs, stk, off, a.ns@, m, #[trigger] gs[k], ps[k]) by { assert(at_place(hs, stk, off, b.ns@, m, gs[k], ps[k])); }
}

pub open spec fn reg_of(g: Rg) -> int { if let RLen::Reg(r) = g.len { r as int } else { 0 } }

/// The words of parameter `i`, whose regions are among `gs`.
pub open spec fn words_of(gs: Seq<Rg>, s: MState, i: int) -> Seq<u64> {
    let j = choose|j: int| 0 <= j < gs.len() && (#[trigger] gs[j]).arg == i;
    let k = choose|k: int| 0 <= k < gs.len() && (#[trigger] gs[k]).arg == i && gs[k].len is Reg;
    seq![s.gpr[gs[j].p as int], s.gpr[reg_of(gs[k])]]
}

/// **The callee's layout**, entered in `s` by a CALL whose return address `ra` is `off` bytes below the caller's `rsp` at entry.
pub open spec fn lay_of(g: Sig, lay: Layout, s: MState, off: u64, ra: u64) -> Layout {
    Layout { base: lay.base, fs: lay.fs, ret: wrap(lay.base + ra), rsp: (lay.rsp - off) as u64, stk: g.stk, ptrs: Seq::new(0x1_0000_0000_0000_0000, |i: int| words_of(g.gs@, s, i)), args: seq![] }
}

#[verifier::spinoff_prover]
proof fn lemma_sub_ok(hs: Seq<Rg>, stk: u64, off: u64, ns: Seq<Node>, m: MS, q: Rho, lay: Layout, s0: MState, s: MState, sg: Sig, ps: Seq<Pl>, ra: u64, k: int)
    requires
        mrel(ns, q, lay, s0, m, s), q.gs == hs, stk <= lay.stk, args_ok(sg.gs@), 0 <= k < sg.gs@.len(), all_placed(hs, stk, off, ns, m, sg.gs@, ps), 8 <= off <= stk, off + sg.stk <= stk,
    ensures par_ok(sg.gs@[k], lay_of(sg, lay, s, off, ra), s),
{
    let gs = sg.gs@;
    let g = gs[k];
    let y = lay_of(sg, lay, s, off, ra);
    let x = ps[k].x;
    assert(at_place(hs, stk, off, ns, m, gs[k], ps[k]));
    assert(lies(hs, stk, off, g, x, lay, s0, s));
    let i = g.arg as int;
    let j1 = choose|j: int| 0 <= j < gs.len() && (#[trigger] gs[j]).arg == i;
    assert(gs[k].arg == i && gs[j1].arg == i && gs[j1].p == g.p);
    assert(y.ptrs[i] == words_of(gs, s, i));
    if g.len is Reg {
        let k1 = choose|k: int| 0 <= k < gs.len() && (#[trigger] gs[k]).arg == i && gs[k].len is Reg;
        assert(gs[k].len is Reg);
        assert(gs[k1].arg == gs[k].arg && reg_of(gs[k1]) == reg_of(g));
    }
    assert forall|a: u64| #[trigger] rg_has(g, s, a) implies s.mem.dom().contains(a) && !own(y, a) && (g.x ==> s.wr.contains(a) && !(y.rsp <= a < y.rsp + 8)) by {
        assert(within(g, s, a));
        if own(lay, a) {
            let o = a - (lay.rsp - lay.stk);
            assert(wrap((lay.rsp - lay.stk) as u64 + o) == a);
            assert(s0.wr.contains(wrap((lay.rsp - lay.stk) as u64 + o)));
        }
        match x {
            Place::In { h, .. } => { assert(rg_ok(q.gs[h as int], lay, s0)); assert(rg_has(hs[h as int], s0, a)); },
            Place::Own { .. } => { assert(own(lay, a)); },
            Place::Ro => { assert(ro_at(s0, a)); },
        }
    }
}

/// No region the callee may write meets another.
proof fn lemma_apart(hs: Seq<Rg>, stk: u64, off: u64, ns: Seq<Node>, m: MS, q: Rho, lay: Layout, s0: MState, s: MState, gs: Seq<Rg>, ps: Seq<Pl>)
    requires mrel(ns, q, lay, s0, m, s), q.gs == hs, stk <= lay.stk, all_placed(hs, stk, off, ns, m, gs, ps),
    ensures apart(gs, s),
{
    hide(rgs_ok);
    hide(lies);
    hide(far);
    assert forall|j: int, k: int, a: u64| 0 <= j < gs.len() && 0 <= k < gs.len() && j != k && (#[trigger] gs[k]).x && #[trigger] rg_has(gs[k], s, a) implies !rg_has(#[trigger] gs[j], s, a) by {
        assert(at_place(hs, stk, off, ns, m, gs[k], ps[k]) && at_place(hs, stk, off, ns, m, gs[j], ps[j]));
        assert(far(ps[k], ps[j]));
        assert(within(gs[k], s, a));
        lemma_far(hs, stk, off, gs[k], ps[k], gs[j], ps[j], lay, s0, s, a);
        assert(within(gs[j], s, a) == rg_has(gs[j], s, a));
    }
}

pub proof fn lemma_loaded_same(img: crate::elf::Image, base: u64, s: MState, s2: MState)
    requires loaded(img, base, s), s2.mem == s.mem, s2.wr == s.wr,
    ensures loaded(img, base, s2),
{
    hide(crate::elf::rel_byte);
    hide(crate::elf::file_byte);
    hide(crate::elf::seg_loadable);
    assert forall|k: int, a: u64| 0 <= k < img.segs@.len() && #[trigger] seg_hit(img.segs@[k], base, a as int) implies {
        s2.mem.dom().contains(a) && s2.mem[a] == s.mem[a] && s2.wr.contains(a) == s.wr.contains(a) } by {}
}

/// The image is in place in every state the function reaches.
#[verifier::spinoff_prover]
pub proof fn lemma_loaded(img: crate::elf::Image, gs: Seq<Rg>, may: ISet<(u64, bool)>, lay: Layout, s0: MState, s: MState)
    requires loaded(img, lay.base, s0), mem_rel(lay, s0, s), rgs_ok(gs, lay, s0), same_off(gs, may, lay, s0, s.mem), may_ok(may, lay, s0),
    ensures loaded(img, lay.base, s),
{
    hide(rgs_ok);
    hide(crate::elf::rel_byte);
    hide(crate::elf::file_byte);
    hide(crate::elf::seg_loadable);
    assert forall|k: int, a: u64| 0 <= k < img.segs@.len() && #[trigger] seg_hit(img.segs@[k], lay.base, a as int) implies {
        let g = img.segs@[k];
        &&& s.mem.dom().contains(a)
        &&& s.wr.contains(a) <==> crate::elf::stays_w(img, lay.base, g, a as int)
        &&& !crate::elf::stays_w(img, lay.base, g, a as int) ==>
            s.mem[a] == crate::elf::rel_byte(img.rels@, lay.base, a as int, crate::elf::file_byte(g, lay.base, a as int), img.rels@.len())
    } by {
        if !s0.wr.contains(a) {
            if own(lay, a) {
                let o = a - (lay.rsp - lay.stk);
                assert(wrap((lay.rsp - lay.stk) as u64 + o) == a);
                assert(s0.wr.contains(wrap((lay.rsp - lay.stk) as u64 + o)));
            }
            if xset(gs, s0, a) { lemma_xset(gs, lay, s0, a); }
            if may.contains((a, true)) { assert(s0.wr.contains(a)); }
            assert(s.mem[a] == s0.mem[a]);
        }
    }
}

// ---- the check ----

/// The callee's head is one the rule takes: its entry cut has the entry's registers and nothing else, its result is a scalar or a unit.
pub open spec fn plain(g: Sig) -> bool {
    let c = g.cuts@[0];
    &&& c.m.stk@.len() == 0 && c.m.log@.len() == 0 && c.m.x@.len() == 0 && c.m.pc == g.sym
    &&& c.m.fl.cf is None && c.m.fl.zf is None && c.m.fl.sf is None && c.m.fl.of is None && c.m.fl.lt is None
    &&& c.m.g@.len() == 16 && forall|i: int| 0 <= i < 16 ==> c.a.ns@[#[trigger] c.m.g@[i] as int] == Node::Var((if i == 4 { V_RSP as int } else { V_GPR + i }) as usize) && c.m.g@[i] < c.a.ns@.len()
}

fn plain_x(g: &Sig) -> (r: bool)
    requires g.cuts@.len() > 0,
    ensures r ==> plain(*g),
{
    let c = &g.cuts[0];
    let fl = &c.m.fl;
    if c.m.stk.len() > 0 || c.m.log.len() > 0 || c.m.x.len() > 0 || c.m.pc != g.sym || c.m.g.len() != 16 { return false; }
    if fl.cf.is_some() || fl.zf.is_some() || fl.sf.is_some() || fl.of.is_some() || fl.lt.is_some() { return false; }
    let mut k: usize = 0;
    while k < 16
        invariant
            k <= 16, c.m.g@.len() == 16,
            forall|i: int| 0 <= i < k ==> c.a.ns@[#[trigger] c.m.g@[i] as int] == Node::Var((if i == 4 { V_RSP as int } else { V_GPR + i }) as usize) && c.m.g@[i] < c.a.ns@.len(),
        decreases 16 - k,
    {
        if !var_is(&c.a, c.m.g[k], if k == 4 { V_RSP } else { V_GPR + k }) { return false; }
        k += 1;
    }
    true
}

/// Where the call is: `off` bytes below the caller's `rsp` at entry, with the return address `ra`; `ids`, the callee's variables.
/// `ps`, where its regions are.
pub struct Site { pub off: u64, pub ra: u64, pub ids: Vec<usize>, pub ps: Vec<Pl> }

pub open spec fn site_ok(ns: Seq<Node>, m: MS, x: Site) -> bool {
    &&& ids_in(ns, x.ids@) && x.ids@.len() == V_CUT && ns[x.ids@[0] as int] == Node::Var(V_BASE) && ns[x.ids@[1] as int] == Node::Var(V_FS)
    &&& forall|i: int| 0 <= i < 16 ==> #[trigger] x.ids@[V_GPR + i] == m.g@[i]
    &&& x.ids@[3] == m.g@[4] && forall|i: int| V_ARG <= i < V_CUT ==> ns[#[trigger] x.ids@[i] as int] == Node::Const(0)
    &&& forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(ns, q, x.ids@[2]) == wrap(q.vars[0] + x.ra)
    &&& exists|j: int| 0 <= j < m.stk@.len() && (#[trigger] m.stk@[j]).off == x.off && m.stk@[j].n == 8 && m.stk@[j].t == x.ids@[2]
}

pub open spec fn down(ns: Seq<Node>, t: usize, off: u64, stk: u64) -> bool { forall|q: Rho| q.vars.len() >= V_CUT && q.vars[3] >= stk ==> #[trigger] val(ns, q, t) == q.vars[3] - off }

/// **What `enter_row` promises**: every state here enters row `sg`, in the frame of the MIR call, at the callee's layout.
pub open spec fn enters_row(cx: Cx, n0: Seq<Node>, facts: Seq<Fact>, m: MS, sg: Sig, cf: SF, n1: Seq<Node>, x: Site) -> bool {
    &&& 8 <= x.off <= cx.stk && x.off % 16 == 0 && x.off + sg.stk <= cx.stk && args_ok(sg.gs@) && all_placed(cx.gs@, cx.stk, x.off, n0, m, sg.gs@, x.ps@)
    &&& forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState| #[trigger] at(cx, n0, facts, m, q, z, lay, s0, s) ==> enters_at(cx, n0, m, sg, cf, n1, x, q, lay, s)
}

pub open spec fn enters_at(cx: Cx, n0: Seq<Node>, m: MS, sg: Sig, cf: SF, n1: Seq<Node>, x: Site, q: Rho, lay: Layout, s: MState) -> bool {
    let y = lay_of(sg, lay, s, x.off, x.ra);
    &&& ent(cx.gh@.img, sg, y, s, sframe(n0, q, cf).locals, sframe(n0, q, cf)) && q0(sg.gs@, y, s, seq![]).vars == valn(n1, q, x.ids@)
    &&& s.gpr[4] == lay.rsp - x.off && cx.stk <= lay.stk <= lay.rsp
}

fn site(a: &mut Arena, stk: u64, m: &MS) -> (r: Option<Site>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *m),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(x) ==> site_ok(final(a).ns@, *m, x) && down(final(a).ns@, m.g@[4], x.off, stk) && 8 <= x.off <= stk && x.off % 16 == 0,
{
    let ghost a0 = *a;
    proof { assert(m.g@[4] < a.ns@.len()); }
    let off = match rsp_down(a, m.g[4], stk) { Some(d) => d, None => return None };
    // the callee may count on the alignment of its caller's stack (psABI §3.2.2)
    if off < 8 || off % 16 != 0 { return None; }
    let j = match slot_at(m, off, 8) { Some(j) => j, None => return None };
    proof { assert(slot_in(a.ns@, stk, m.stk@[j as int])); }
    let t = m.stk[j].t;
    let ra = match off_base(a, t) { Some(c) => c, None => return None };
    let b = intern(a, Node::Var(V_BASE));
    let ghost a1 = *a;
    let f = intern(a, Node::Var(V_FS));
    let ghost a2 = *a;
    let z = intern(a, Node::Const(0));
    proof { lemma_ext_trans(a1, a2, *a); lemma_ext_trans(a0, a1, *a); lemma_ext(a0, *a); lemma_ms_ext(a0, *a, stk, *m); }
    let mut ids: Vec<usize> = Vec::new();
    ids.push(b);
    ids.push(f);
    ids.push(t);
    ids.push(m.g[4]);
    let mut k: usize = 0;
    while k < 16
        invariant
            k <= 16, ids@.len() == V_GPR + k, m.g@.len() == 16, ids_in(a.ns@, ids@), ids@[0] == b, ids@[1] == f, ids@[2] == t, ids@[3] == m.g@[4], ms_in(a.ns@, stk, *m),
            forall|i: int| 0 <= i < k ==> #[trigger] ids@[V_GPR + i] == m.g@[i],
        decreases 16 - k,
    {
        proof { assert(m.g@[k as int] < a.ns@.len()); }
        ids.push(m.g[k]);
        k += 1;
    }
    while k < 16 + (V_CUT - V_ARG)
        invariant
            16 <= k <= 16 + (V_CUT - V_ARG), ids@.len() == V_GPR + k, m.g@.len() == 16, ids_in(a.ns@, ids@), ids@[0] == b, ids@[1] == f, ids@[2] == t, ids@[3] == m.g@[4],
            forall|i: int| 0 <= i < 16 ==> #[trigger] ids@[V_GPR + i] == m.g@[i], z < a.ns@.len(), forall|i: int| V_ARG <= i < ids@.len() ==> #[trigger] ids@[i] == z,
        decreases 16 + (V_CUT - V_ARG) - k,
    {
        ids.push(z);
        k += 1;
    }
    proof { assert(a.ns@[b as int] == a1.ns@[b as int] && a.ns@[f as int] == a2.ns@[f as int]); }
    Some(Site { off, ra, ids, ps: Vec::new() })
}

/// The callee's locals are those the MIR call gives it; one that nothing is known of is any value at all.
pub open spec fn locs_at(e: Ec, us: Seq<SV>, ns: Seq<Node>, vs: Seq<SV>) -> bool {
    us.len() == vs.len() && forall|k: int| 0 <= k < us.len() ==> (#[trigger] us[k] matches SV::Free(j) && j == k) || is_sv(e, us[k], ns, vs[k])
}

fn locs_x(e: &Ec, a: &mut Arena, us: &Vec<SV>, vs: &Vec<SV>) -> (o: bool)
    requires ready(*e, *old(a)), e.b.wf(), svs_in(old(a).ns@, vs@),
    ensures ready(*e, *final(a)), ext(*old(a), *final(a)), o ==> locs_at(*e, us@, old(a).ns@, vs@),
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(a0); }
    if us.len() != vs.len() { return false; }
    let mut k: usize = 0;
    while k < us.len()
        invariant
            k <= us@.len() == vs@.len(), ready(*e, *a), ext(a0, *a), a0 == *old(a), a0.wf(), e.b.wf(), svs_in(a0.ns@, vs@),
            forall|i: int| 0 <= i < k ==> (#[trigger] us@[i] matches SV::Free(j) && j == i) || is_sv(*e, us@[i], a0.ns@, vs@[i]),
        decreases us@.len() - k,
    {
        if !(match us[k] { SV::Free(j) => j == k, _ => false }) {
            let ghost a1 = *a;
            proof { assert(sv_in(a0.ns@, vs@[k as int])); lemma_sval_ext(a0, a1, rho0(), vs@[k as int]); }
            let o = is_sv_x(e, a, &us[k], &vs[k]);
            proof {
                lemma_ext_trans(a0, a1, *a);
                if o { assert forall|w: Nw| #[trigger] now(*e, w) implies sval(e.b.ns@, w.p, us@[k as int]) == sval(a0.ns@, w.q, vs@[k as int]) by { lemma_sval_ext(a0, a1, w.q, vs@[k as int]); } }
            }
            if !o { return false; }
        }
        k += 1;
    }
    true
}

/// What the check found of the callee's entry `c` at `x`, over the arena `n1`, the callee's frame being `cf`.
pub open spec fn entered(cx: Cx, n1: Seq<Node>, m: MS, sg: Sig, cf: SF, x: Site, e: Ec) -> bool {
    let c = sg.cuts@[0];
    &&& site_ok(n1, m, x) && down(n1, m.g@[4], x.off, cx.stk) && 8 <= x.off <= cx.stk && x.off % 16 == 0 && x.off + sg.stk <= cx.stk
    &&& args_ok(sg.gs@) && all_placed(cx.gs@, cx.stk, x.off, n1, m, sg.gs@, x.ps@)
    &&& *e.cx == cx && *e.b == c.a && e.ids@ == x.ids@ && *e.m == m && e.a0@.ns@ == n1
    &&& locs_at(e, c.f.locals@, n1, cf.locals@) && (forall|w: Nw| #[trigger] now(e, w) ==> facts_ok(e.b.ns@, w.p, c.facts@))
    &&& are_svs(e, c.f.slots@, n1, cf.slots@)
}

/// The state enters row `sg`, called in the frame `cf`.
#[verifier::spinoff_prover]
pub fn enter_row(cx: &Cx, sg: &Sig, a: &mut Arena, facts: &Vec<Fact>, m: &MS, cf: &SF) -> (r: Option<Site>)
    requires old(a).wf(), ms_in(old(a).ns@, cx.stk, *m), facts_in(old(a).ns@, facts@), sf_in(old(a).ns@, *cf), sig_in(*sg),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(x) ==> site_ok(final(a).ns@, *m, x) && enters_row(*cx, old(a).ns@, facts@, *m, *sg, *cf, final(a).ns@, x),
{
    let ghost a0 = *a;
    let c = &sg.cuts[0];
    proof { assert(cut_in(*c, sg.stk)); lemma_ext_refl(a0); }
    if m.pc != sg.sym || !plain_x(sg) { return None; }
    let x = match site(a, cx.stk, m) { Some(x) => x, None => return None };
    let ghost a1 = *a;
    proof { lemma_ms_ext(a0, a1, cx.stk, *m); lemma_facts_ext(a0, a1, facts@); lemma_sframe_ext(a0, a1, *cf); lemma_ext_refl(a1); }
    if x.off > cx.stk || sg.stk > cx.stk - x.off || x.off % 16 != 0 { return None; }
    let ps = match regions(&cx.gs, cx.stk, x.off, a, m, &sg.gs) { Some(ps) => ps, None => return None };
    let x = Site { ps, ..x };
    let e = Ec { cx, b: &c.a, ids: &x.ids, facts, m, a0: Ghost(a1) };
    if !locs_x(&e, a, &c.f.locals, &cf.locals) { return None; }
    let ghost ab = *a;
    proof { lemma_sframe_ext(a1, ab, *cf); }
    let o = are_svs_x(&e, a, &c.f.slots, &cf.slots);
    let ghost a2 = *a;
    proof {
        lemma_ext_trans(a1, ab, a2);
        if o { assert forall|k: int| 0 <= k < c.f.slots@.len() implies is_sv(e, #[trigger] c.f.slots@[k], a1.ns@, cf.slots@[k]) by {
            assert(is_sv(e, c.f.slots@[k], ab.ns@, cf.slots@[k]) && sv_in(a1.ns@, cf.slots@[k]));
            assert forall|w: Nw| #[trigger] now(e, w) implies sval(e.b.ns@, w.p, c.f.slots@[k]) == sval(a1.ns@, w.q, cf.slots@[k]) by { lemma_sval_ext(a1, ab, w.q, cf.slots@[k]); }
        } }
    }
    if !o { return None; }
    let o = facts_x(&e, a, &c.facts);
    let ghost a3 = *a;
    proof { lemma_ext_trans(a1, a2, a3); lemma_ext_trans(a0, a1, a3); }
    if !o { return None; }
    proof {
        assert(entered(*cx, a1.ns@, *m, *sg, *cf, x, e));
        lemma_enters(*cx, a0, a1, a3, facts@, *m, *sg, *cf, x, e);
        lemma_site_ext(a1, a3, *m, x);
    }
    Some(x)
}

proof fn lemma_site_ext(a: Arena, b: Arena, m: MS, x: Site)
    requires site_ok(a.ns@, m, x), ext(a, b),
    ensures site_ok(b.ns@, m, x),
{
    assert(b.ns@[x.ids@[0] as int] == a.ns@[x.ids@[0] as int] && b.ns@[x.ids@[1] as int] == a.ns@[x.ids@[1] as int]);
    lemma_ext(a, b);
    assert(x.ids@[2] < a.ns@.len());
}

#[verifier::spinoff_prover]
proof fn lemma_enters(cx: Cx, a0: Arena, a1: Arena, a3: Arena, facts: Seq<Fact>, m: MS, sg: Sig, cf: SF, x: Site, e: Ec)
    requires
        ext(a0, a1), ext(a1, a3), facts_in(a0.ns@, facts), ms_in(a0.ns@, cx.stk, m), ms_in(a1.ns@, cx.stk, m), sf_in(a0.ns@, cf), sig_in(sg), plain(sg), m.pc == sg.sym,
        e.facts@ == facts, entered(cx, a1.ns@, m, sg, cf, x, e),
    ensures enters_row(cx, a0.ns@, facts, m, sg, cf, a3.ns@, x),
{
    lemma_valn_ext(a1, a3, x.ids@);
    lemma_placed_back(cx.gs@, cx.stk, x.off, a0, a1, m, sg.gs@, x.ps@);
    lemma_sframe_ext(a0, a1, cf);
    assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState| #[trigger] at(cx, a0.ns@, facts, m, q, z, lay, s0, s) implies enters_at(cx, a0.ns@, m, sg, cf, a3.ns@, x, q, lay, s) by {
        lemma_at_ext(cx, a0, a1, facts, m, q, z, lay, s0, s);
        lemma_ent(cx, a1.ns@, facts, m, sg, cf, x, e, q, z, lay, s0, s);
        assert(sframe(a1.ns@, q, cf) == sframe(a0.ns@, q, cf));
    }
}

/// The callee's variables at its entry are the terms `ids`.
#[verifier::spinoff_prover]
proof fn lemma_vars(cx: Cx, ns: Seq<Node>, facts: Seq<Fact>, m: MS, sg: Sig, x: Site, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState)
    requires at(cx, ns, facts, m, q, z, lay, s0, s), ms_in(ns, cx.stk, m), site_ok(ns, m, x), down(ns, m.g@[4], x.off, cx.stk), 8 <= x.off <= cx.stk,
    ensures
        ({
            let y = lay_of(sg, lay, s, x.off, x.ra);
            &&& q0(sg.gs@, y, s, seq![]).vars == valn(ns, q, x.ids@) && s.gpr[4] == lay.rsp - x.off && cx.stk <= lay.stk <= lay.rsp
            &&& le_bytes(s.mem, y.rsp, 8) == y.ret
        }),
{
    hide(loaded);
    hide(crate::mem_run::code_in);
    hide(mem_now);
    hide(xms_ok);
    hide(fl_ok);
    hide(rgs_ok);
    hide(le_bytes);
    let y = lay_of(sg, lay, s, x.off, x.ra);
    let xs = q0(sg.gs@, y, s, seq![]).vars;
    assert(s.gpr[4] == val(ns, q, m.g@[4]));
    assert(q.vars[3] == lay.rsp);
    assert(val(ns, q, x.ids@[0]) == q.vars[0] && val(ns, q, x.ids@[1]) == q.vars[1]);
    let j = choose|j: int| 0 <= j < m.stk@.len() && (#[trigger] m.stk@[j]).off == x.off && m.stk@[j].n == 8 && m.stk@[j].t == x.ids@[2];
    assert(le_bytes(s.mem, (lay.rsp - m.stk@[j].off) as u64, m.stk@[j].n as nat) == val(ns, q, m.stk@[j].t));
    assert forall|k: int| 0 <= k < V_CUT implies xs[k] == valn(ns, q, x.ids@)[k] by {
        if k >= V_ARG { assert(val(ns, q, x.ids@[k]) == 0); }
        else if k >= 4 {
            assert(x.ids@[V_GPR + (k - 4)] == m.g@[k - 4]);
            assert(s.gpr[k - 4] == val(ns, q, m.g@[k - 4]));
        }
    }
    assert(xs =~= valn(ns, q, x.ids@));
}

/// The callee's frame and facts at its entry.
#[verifier::spinoff_prover]
proof fn lemma_args(sg: Sig, cx: Cx, ns: Seq<Node>, m: MS, cf: SF, x: Site, e: Ec, w: Nw)
    requires entered(cx, ns, m, sg, cf, x, e), now(e, w), w.p.vals == sframe(ns, w.q, cf).locals,
    ensures sframe(ns, w.q, cf) == sframe(sg.cuts@[0].a.ns@, w.p, sg.cuts@[0].f), facts_ok(sg.cuts@[0].a.ns@, w.p, sg.cuts@[0].facts@),
{
    let c = sg.cuts@[0];
    let (us, vs) = (c.f.locals@, cf.locals@);
    assert(sframe(ns, w.q, cf).locals == svals(ns, w.q, vs));
    assert forall|i: int| 0 <= i < us.len() implies sval(ns, w.q, vs[i]) == sval(c.a.ns@, w.p, #[trigger] us[i]) by {
        if !(us[i] matches SV::Free(j) && j == i) { assert(is_sv(e, us[i], ns, vs[i])); }
    }
    assert(svals(ns, w.q, vs) =~= svals(c.a.ns@, w.p, us));
    assert(svals(ns, w.q, cf.slots@) =~= svals(c.a.ns@, w.p, c.f.slots@)) by {
        assert forall|i: int| 0 <= i < c.f.slots@.len() implies sval(ns, w.q, cf.slots@[i]) == sval(c.a.ns@, w.p, #[trigger] c.f.slots@[i]) by { assert(is_sv(e, c.f.slots@[i], ns, cf.slots@[i])); }
    }
}

/// The machine's part of the callee's entry cut.
#[verifier::spinoff_prover]
proof fn lemma_ent_mrel(sg: Sig, y: Layout, lay: Layout, s0: MState, s: MState, a: Seq<Val>)
    requires
        plain(sg), rgs_ok(sg.gs@, y, s), state_ok(s), !s.df, mem_rel(lay, s0, s), y.rsp == s.gpr[4], y.rsp + 8 <= lay.rsp, (lay.rsp - y.rsp) % 16 == 0, y.stk == sg.stk, y.stk + (lay.rsp - y.rsp) <= lay.stk,
        le_bytes(s.mem, y.rsp, 8) == y.ret,
    ensures mrel(sg.cuts@[0].a.ns@, q0(sg.gs@, y, s, a), y, s, sg.cuts@[0].m, s),
{
    hide(rgs_ok);
    hide(le_bytes);
    let (c, p) = (sg.cuts@[0], q0(sg.gs@, y, s, a));
    assert(mem_rel(y, s, s)) by {
        assert forall|k: int| 0 <= k < y.stk implies s.wr.contains(#[trigger] wrap((y.rsp - y.stk) as u64 + k)) by {
            let o = (y.rsp - y.stk) + k - (lay.rsp - lay.stk);
            assert(s0.wr.contains(wrap((lay.rsp - lay.stk) as u64 + o)));
        }
    }
    assert(pin(p, y, s)) by { assert forall|i: int| 0 <= i < 16 implies #[trigger] p.vars[V_GPR + i] == s.gpr[i] by {} }
    assert(lmem(c.a.ns@, p, c.m.log@) == s.mem);
    assert forall|i: int| 0 <= i < 16 implies s.gpr[i] == val(c.a.ns@, p, #[trigger] c.m.g@[i]) by {
        let n = (if i == 4 { V_RSP as int } else { V_GPR + i }) as usize;
        assert(c.a.ns@[c.m.g@[i] as int] == Node::Var(n));
        assert(val(c.a.ns@, p, c.m.g@[i]) == p.vars[n as int]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_ent(cx: Cx, ns: Seq<Node>, facts: Seq<Fact>, m: MS, sg: Sig, cf: SF, x: Site, e: Ec, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState)
    requires at(cx, ns, facts, m, q, z, lay, s0, s), ms_in(ns, cx.stk, m), sig_in(sg), plain(sg), m.pc == sg.sym, e.facts@ == facts, entered(cx, ns, m, sg, cf, x, e),
    ensures enters_at(cx, ns, m, sg, cf, ns, x, q, lay, s),
{
    let y = lay_of(sg, lay, s, x.off, x.ra);
    let a = sframe(ns, q, cf).locals;
    let p = q0(sg.gs@, y, s, a);
    lemma_vars(cx, ns, facts, m, sg, x, q, z, lay, s0, s);
    assert(p.vars == q0(sg.gs@, y, s, seq![]).vars);
    assert forall|k: int| 0 <= k < sg.gs@.len() implies par_ok(#[trigger] sg.gs@[k], y, s) && crate::tv_mem::para(sg.gs@[k]) by {
        assert(at_place(cx.gs@, cx.stk, x.off, ns, m, sg.gs@[k], x.ps@[k]));
        lemma_sub_ok(cx.gs@, cx.stk, x.off, ns, m, q, lay, s0, s, sg, x.ps@, x.ra, k);
    }
    lemma_apart(cx.gs@, cx.stk, x.off, ns, m, q, lay, s0, s, sg.gs@, x.ps@);
    assert(rgs_ok(sg.gs@, y, s));
    lemma_args(sg, cx, ns, m, cf, x, e, Nw { q, z, lay, s0, s, p });
    lemma_ent_mrel(sg, y, lay, s0, s, a);
    lemma_loaded(cx.gh@.img, q.gs, q.may, lay, s0, s);
}

} // verus!

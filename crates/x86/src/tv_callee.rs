//! Entering another row (docs/x86/design.md §8): a state at a CALL's target is one the callee's row starts from (`tv_run::ent`), at a layout
//! of its own: the return address the CALL pushed, its `rsp`, its stack below, and its regions inside the caller's.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::elf::{loaded, seg_hit};
#[cfg(verus_keep_ghost)]
use crate::mem_run::{lemma_le_same, Fix};
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, state_ok, wrap, writable};
use crate::tv_cut::*;
use crate::tv_kont::CL;
use crate::tv_leak::*;
use crate::tv_mx::rsp_down;
use crate::tv_run::*;
use crate::tv_step_ro::off_base;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::Val;
use ctmir::interp_val::CVal;
use vstd::prelude::*;

verus! {

// ---- the callee's terms over the caller's ----

pub open spec fn sh_node(n: Node, m: Node) -> bool {
    match n { Node::Var(k) => k < V_CUT && m == Node::Var((k + V_CUT) as usize), Node::Load(..) => false, _ => m == n }
}

/// `cs` is `bs` with every variable `k` renamed `V_CUT + k`, as `tv_cut::inst` has them.
pub open spec fn shifted(bs: Seq<Node>, cs: Seq<Node>) -> bool { cs.len() == bs.len() && forall|i: int| 0 <= i < bs.len() ==> sh_node(bs[i], #[trigger] cs[i]) }

pub open spec fn into(p: Rho, q: Rho) -> bool { p.vars.len() == V_CUT && q.vars.len() >= 2 * V_CUT && forall|k: int| 0 <= k < V_CUT ==> #[trigger] p.vars[k] == q.vars[k + V_CUT] }

fn shift(b: &Arena) -> (r: Option<Arena>)
    requires b.wf(),
    ensures r matches Some(c) ==> shifted(b.ns@, c.ns@),
{
    let mut ns: Vec<Node> = Vec::new();
    let mut k: usize = 0;
    while k < b.ns.len()
        invariant k <= b.ns@.len(), ns@.len() == k, forall|i: int| 0 <= i < k ==> sh_node(b.ns@[i], #[trigger] ns@[i]),
        decreases b.ns@.len() - k,
    {
        let n = match b.ns[k] {
            Node::Var(j) => if j < V_CUT { Node::Var(j + V_CUT) } else { return None },
            Node::Load(..) => return None,
            n => n,
        };
        ns.push(n);
        k += 1;
    }
    Some(Arena { ns })
}

proof fn lemma_shift_val(bs: Seq<Node>, cs: Seq<Node>, p: Rho, q: Rho, i: usize)
    requires shifted(bs, cs), into(p, q),
    ensures val(cs, q, i) == val(bs, p, i),
    decreases i,
{
    if i < bs.len() {
        assert(sh_node(bs[i as int], cs[i as int]));
        match bs[i as int] {
            Node::Var(k) => { assert(p.vars[k as int] == q.vars[k + V_CUT]); },
            Node::Bin(_, x, y) => if x < i && y < i { lemma_shift_val(bs, cs, p, q, x); lemma_shift_val(bs, cs, p, q, y); },
            Node::Low(_, x) | Node::Load(_, x) => if x < i { lemma_shift_val(bs, cs, p, q, x); },
            _ => {},
        }
    }
}

/// The array at `p` is one of the regions `gs`.
pub open spec fn arr_at(bs: Seq<Node>, g: Rg, p: usize, n: usize, w: u8) -> bool {
    g.w == w && g.p < 16 && p < bs.len() && n < bs.len() && bs[p as int] == Node::Var((V_GPR + g.p) as usize) && match g.len {
        RLen::Reg(r) => r < 16 && bs[n as int] == Node::Var((V_GPR + r) as usize),
        RLen::Fix(c) => bs[n as int] == Node::Const(c),
        _ => false,
    }
}

pub open spec fn arr_in(bs: Seq<Node>, gs: Seq<Rg>, p: usize, n: usize, w: u8) -> bool { exists|k: int| 0 <= k < gs.len() && arr_at(bs, #[trigger] gs[k], p, n, w) }

/// `v` reads the memory in the regions `gs` alone, and no value nothing is known of.
pub open spec fn sv_backed(bs: Seq<Node>, gs: Seq<Rg>, v: SV) -> bool
    decreases v,
{
    match v {
        SV::Int(_) | SV::C(_) => true,
        SV::Tup(vs) => forall|i: int| 0 <= i < vs@.len() ==> sv_backed(bs, gs, #[trigger] vs@[i]),
        SV::Adt(_, vs) => forall|i: int| 0 <= i < vs@.len() ==> sv_backed(bs, gs, #[trigger] vs@[i]),
        SV::Shr(b) => sv_backed(bs, gs, *b),
        SV::Arr { p, n, w } => arr_in(bs, gs, p, n, w),
        _ => false,
    }
}

fn arr_x(b: &Arena, gs: &Vec<Rg>, p: usize, n: usize, w: u8) -> (r: bool)
    ensures r ==> arr_in(b.ns@, gs@, p, n, w),
{
    if p >= b.ns.len() || n >= b.ns.len() { return false; }
    let mut k: usize = 0;
    while k < gs.len()
        invariant k <= gs@.len(), p < b.ns@.len(), n < b.ns@.len(),
        decreases gs@.len() - k,
    {
        let g = gs[k];
        if g.w == w && g.p < 16 && (match b.ns[p] { Node::Var(v) => v == V_GPR + g.p, _ => false }) {
            let ok = match (g.len, b.ns[n]) { (RLen::Reg(r), Node::Var(v)) => r < 16 && v == V_GPR + r, (RLen::Fix(c), Node::Const(d)) => c == d, _ => false };
            if ok { proof { assert(arr_at(b.ns@, gs@[k as int], p, n, w)); } return true; }
        }
        k += 1;
    }
    false
}

fn backed(b: &Arena, gs: &Vec<Rg>, v: &SV) -> (r: bool)
    ensures r ==> sv_backed(b.ns@, gs@, *v),
    decreases v,
{
    match v {
        SV::Int(_) | SV::C(_) => true,
        SV::Tup(vs) => all_backed(b, gs, vs),
        SV::Adt(_, vs) => all_backed(b, gs, vs),
        SV::Shr(x) => backed(b, gs, x),
        SV::Arr { p, n, w } => arr_x(b, gs, *p, *n, *w),
        _ => false,
    }
}

fn all_backed(b: &Arena, gs: &Vec<Rg>, vs: &Vec<SV>) -> (r: bool)
    ensures r ==> forall|i: int| 0 <= i < vs@.len() ==> sv_backed(b.ns@, gs@, #[trigger] vs@[i]),
    decreases vs,
{
    let mut k: usize = 0;
    while k < vs.len()
        invariant k <= vs@.len(), forall|i: int| 0 <= i < k ==> sv_backed(b.ns@, gs@, #[trigger] vs@[i]),
        decreases vs@.len() - k,
    {
        if !backed(b, gs, &vs[k]) { return false; }
        k += 1;
    }
    true
}

/// `a` is a byte of a region.
pub open spec fn in_rgs(gs: Seq<Rg>, s: MState, a: u64) -> bool { exists|k: int| 0 <= k < gs.len() && rg_has(#[trigger] gs[k], s, a) }

/// The memories `m1` and `m2` hold the same in the regions.
pub open spec fn mem_eq(gs: Seq<Rg>, s: MState, m1: Map<u64, u8>, m2: Map<u64, u8>) -> bool { forall|a: u64| in_rgs(gs, s, a) ==> #[trigger] m1[a] == m2[a] }

#[verifier::spinoff_prover]
proof fn lemma_arr_shift(gs: Seq<Rg>, g: Rg, y: Layout, s: MState, p: Rho, q: Rho, i: int)
    requires g.w > 0, 0 <= i < rg_len(g, s), exists|k: int| 0 <= k < gs.len() && #[trigger] gs[k] == g, par_ok(g, y, s), mem_eq(gs, s, p.mem, q.mem),
    ensures elem(p, s.gpr[g.p as int], g.w, i) == elem(q, s.gpr[g.p as int], g.w, i),
{
    let (at, w, n) = (s.gpr[g.p as int], g.w as int, rg_len(g, s) as int);
    let ad = wrap(at + i * w);
    assert(0 <= i * w && i * w + w <= n * w) by (nonlinear_arith) requires 0 <= i < n, w > 0;
    assert forall|j: int| 0 <= j < w implies p.mem[#[trigger] wrap(ad + j)] == q.mem[wrap(ad + j)] by {
        let b = wrap(ad + j);
        assert(b == at + i * w + j);
        let k = choose|k: int| 0 <= k < gs.len() && #[trigger] gs[k] == g;
        assert(rg_has(gs[k], s, b));
        assert(in_rgs(gs, s, b));
        assert(p.mem[b] == q.mem[b]);
    }
    lemma_le_same(p.mem, q.mem, ad, w as nat);
}

/// A value of the callee's entry, in its own valuation `p` and in one that has its variables shifted.
proof fn lemma_shift_sval(bs: Seq<Node>, cs: Seq<Node>, gs: Seq<Rg>, y: Layout, s: MState, p: Rho, q: Rho, v: SV)
    requires
        shifted(bs, cs), into(p, q), sv_backed(bs, gs, v), mem_eq(gs, s, p.mem, q.mem), forall|k: int| 0 <= k < 16 ==> #[trigger] p.vars[V_GPR + k] == s.gpr[k],
        forall|k: int| 0 <= k < gs.len() ==> par_ok(#[trigger] gs[k], y, s),
    ensures sval(cs, q, v) == sval(bs, p, v),
    decreases v,
{
    lemma_sval_agg(bs, p, v);
    lemma_sval_agg(cs, q, v);
    match v {
        SV::Int(i) => lemma_shift_val(bs, cs, p, q, i),
        SV::Tup(vs) => {
            assert forall|i: int| 0 <= i < vs@.len() implies sval(cs, q, vs@[i]) == sval(bs, p, #[trigger] vs@[i]) by { assert(sv_backed(bs, gs, vs@[i])); lemma_shift_sval(bs, cs, gs, y, s, p, q, vs@[i]); }
            assert(svals(cs, q, vs@) =~= svals(bs, p, vs@));
        },
        SV::Adt(_, vs) => {
            assert forall|i: int| 0 <= i < vs@.len() implies sval(cs, q, vs@[i]) == sval(bs, p, #[trigger] vs@[i]) by { assert(sv_backed(bs, gs, vs@[i])); lemma_shift_sval(bs, cs, gs, y, s, p, q, vs@[i]); }
            assert(svals(cs, q, vs@) =~= svals(bs, p, vs@));
        },
        SV::Shr(x) => lemma_shift_sval(bs, cs, gs, y, s, p, q, *x),
        SV::Arr { p: a, n, w } => {
            lemma_shift_val(bs, cs, p, q, a);
            lemma_shift_val(bs, cs, p, q, n);
            let k = choose|k: int| 0 <= k < gs.len() && arr_at(bs, #[trigger] gs[k], a, n, w);
            let g = gs[k];
            assert(par_ok(g, y, s));
            assert(p.vars[V_GPR + g.p] == s.gpr[g.p as int]);
            if let RLen::Reg(r) = g.len { assert(p.vars[V_GPR + r] == s.gpr[r as int]); }
            assert(val(bs, p, a) == s.gpr[g.p as int] && val(bs, p, n) == rg_len(g, s));
            assert forall|i: int| 0 <= i < rg_len(g, s) implies elem(q, val(cs, q, a), w, i) == #[trigger] elem(p, val(bs, p, a), w, i) by { lemma_arr_shift(gs, g, y, s, p, q, i); }
            assert(sval(cs, q, v)->Arr_0 =~= sval(bs, p, v)->Arr_0);
        },
        _ => {},
    }
}

// ---- its regions ----

/// The callee's region `g` lies in the caller's `h`.
pub open spec fn rg_sub(ns: Seq<Node>, m: MS, h: Rg, g: Rg) -> bool {
    &&& !g.x && g.p < 16 && n_ok(g.w) && h.w == g.w && m.g@[g.p as int] < ns.len() && ns[m.g@[g.p as int] as int] == Node::Var((V_GPR + h.p) as usize)
    &&& match (g.len, h.len) {
        (RLen::Reg(r), RLen::Reg(x)) => r < 16 && m.g@[r as int] < ns.len() && ns[m.g@[r as int] as int] == Node::Var((V_GPR + x) as usize),
        (RLen::Fix(c), RLen::Fix(d)) => c <= d,
        (RLen::One, RLen::One) => true,
        _ => false,
    }
}

pub open spec fn has_sup(ns: Seq<Node>, m: MS, hs: Seq<Rg>, g: Rg) -> bool { exists|j: int| 0 <= j < hs.len() && rg_sub(ns, m, #[trigger] hs[j], g) }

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

fn sup(a: &Arena, m: &MS, hs: &Vec<Rg>, g: &Rg) -> (r: bool)
    requires m.g@.len() == 16,
    ensures r ==> has_sup(a.ns@, *m, hs@, *g),
{
    if g.x || g.p >= 16 || !(g.w == 1 || g.w == 2 || g.w == 4 || g.w == 8) { return false; }
    let mut j: usize = 0;
    while j < hs.len()
        invariant j <= hs@.len(), m.g@.len() == 16, !g.x, g.p < 16, n_ok(g.w),
        decreases hs@.len() - j,
    {
        let h = hs[j];
        if h.w == g.w && h.p < 16 && var_is(a, m.g[g.p], V_GPR + h.p) {
            let ok = match (g.len, h.len) {
                (RLen::Reg(r), RLen::Reg(x)) => r < 16 && x < 16 && var_is(a, m.g[r], V_GPR + x),
                (RLen::Fix(c), RLen::Fix(d)) => c <= d,
                (RLen::One, RLen::One) => true,
                _ => false,
            };
            if ok { proof { assert(rg_sub(a.ns@, *m, hs@[j as int], *g)); } return true; }
        }
        j += 1;
    }
    false
}

fn regions(a: &Arena, m: &MS, hs: &Vec<Rg>, gs: &Vec<Rg>) -> (r: bool)
    requires m.g@.len() == 16,
    ensures r ==> args_ok(gs@) && forall|k: int| 0 <= k < gs@.len() ==> has_sup(a.ns@, *m, hs@, #[trigger] gs@[k]),
{
    let mut k: usize = 0;
    while k < gs.len()
        invariant
            k <= gs@.len(), m.g@.len() == 16, forall|i: int| 0 <= i < k ==> has_sup(a.ns@, *m, hs@, #[trigger] gs@[i]),
            forall|i: int, j: int| 0 <= i < k && 0 <= j < gs@.len() && (#[trigger] gs@[i]).arg == (#[trigger] gs@[j]).arg
                ==> gs@[i].p == gs@[j].p && (gs@[i].len matches RLen::Reg(r) ==> gs@[j].len matches RLen::Reg(x) ==> r == x),
        decreases gs@.len() - k,
    {
        let g = gs[k];
        if !sup(a, m, hs, &g) { return false; }
        let mut j: usize = 0;
        while j < gs.len()
            invariant
                j <= gs@.len(), g == gs@[k as int], k < gs@.len(),
                forall|i: int| 0 <= i < j && g.arg == (#[trigger] gs@[i]).arg ==> g.p == gs@[i].p && (g.len matches RLen::Reg(r) ==> gs@[i].len matches RLen::Reg(x) ==> r == x),
            decreases gs@.len() - j,
        {
            let h = gs[j];
            if h.arg == g.arg {
                if h.p != g.p { return false; }
                if let (RLen::Reg(r), RLen::Reg(x)) = (g.len, h.len) { if r != x { return false; } }
            }
            j += 1;
        }
        k += 1;
    }
    true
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
    Layout { base: lay.base, fs: lay.fs, ret: wrap(lay.base + ra), rsp: (lay.rsp - off) as u64, stk: g.stk, ptrs: Seq::new(0x1_0000_0000_0000_0000, |i: int| words_of(g.gs@, s, i)) }
}

#[verifier::spinoff_prover]
proof fn lemma_sub_ok(cx: Cx, ns: Seq<Node>, facts: Seq<Fact>, m: MS, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState, sg: Sig, off: u64, ra: u64, k: int)
    requires
        at(cx, ns, facts, m, q, z, lay, s0, s), m.g@.len() == 16, args_ok(sg.gs@), 0 <= k < sg.gs@.len(), has_sup(ns, m, cx.gs@, sg.gs@[k]), 0 < off <= cx.stk, off + sg.stk <= cx.stk,
    ensures par_ok(sg.gs@[k], lay_of(sg, lay, s, off, ra), s), forall|a: u64| #[trigger] rg_has(sg.gs@[k], s, a) ==> !own(lay, a),
{
    hide(fixed);
    hide(loaded);
    hide(crate::mem_run::code_in);
    hide(mem_now);
    hide(xms_ok);
    hide(fl_ok);
    hide(lmem);
    let gs = sg.gs@;
    let g = gs[k];
    let y = lay_of(sg, lay, s, off, ra);
    let j = choose|j: int| 0 <= j < cx.gs@.len() && rg_sub(ns, m, #[trigger] cx.gs@[j], g);
    let h = cx.gs@[j];
    assert(q.gs == cx.gs@ && cx.stk <= lay.stk) by { reveal(fixed); }
    assert(rg_ok(q.gs[j], lay, s0));
    assert(!(h.len is Rom));
    assert(par_ok(h, lay, s0));
    assert(s.gpr[g.p as int] == val(ns, q, m.g@[g.p as int]) && q.vars[V_GPR + h.p] == s0.gpr[h.p as int]);
    assert(s.gpr[g.p as int] == s0.gpr[h.p as int]);
    if let RLen::Reg(r) = g.len {
        let x = h.len->Reg_0;
        assert(s.gpr[r as int] == val(ns, q, m.g@[r as int]) && q.vars[V_GPR + x] == s0.gpr[x as int]);
    }
    let (n, d, w) = (rg_len(g, s) as int, rg_len(h, s0) as int, g.w as int);
    assert(n <= d);
    assert(n * w <= d * w) by (nonlinear_arith) requires n <= d, w >= 0;
    let i = g.arg as int;
    let j1 = choose|j: int| 0 <= j < gs.len() && (#[trigger] gs[j]).arg == i;
    assert(gs[k].arg == i && gs[j1].arg == i && gs[j1].p == g.p);
    assert(y.ptrs[i] == words_of(gs, s, i));
    if g.len is Reg {
        let k1 = choose|k: int| 0 <= k < gs.len() && (#[trigger] gs[k]).arg == i && gs[k].len is Reg;
        assert(gs[k].len is Reg);
        assert(gs[k1].arg == gs[k].arg && reg_of(gs[k1]) == reg_of(g));
    }
    assert forall|a: u64| #[trigger] rg_has(g, s, a) implies s.mem.dom().contains(a) && !own(y, a) && !own(lay, a) by { assert(rg_has(h, s0, a)); }
}

/// The image is in place in every state the function reaches.
#[verifier::spinoff_prover]
proof fn lemma_loaded(img: crate::elf::Image, gs: Seq<Rg>, lay: Layout, s0: MState, s: MState)
    requires loaded(img, lay.base, s0), mem_rel(lay, s0, s), rgs_ok(gs, lay, s0), same_off(gs, lay, s0, s.mem),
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
            assert(s.mem[a] == s0.mem[a]);
        }
    }
}

// ---- the check ----

/// The callee's head is one the rule takes: its entry cut has the entry's registers and nothing else, its result is a scalar or a unit.
pub open spec fn plain(g: Sig) -> bool {
    let c = g.cuts@[0];
    &&& c.m.stk@.len() == 0 && c.m.log@.len() == 0 && c.m.x@.len() == 0 && c.m.pc == g.sym && g.ends.res is None && g.ends.muts@.len() == 0
    &&& c.m.fl.cf is None && c.m.fl.zf is None && c.m.fl.sf is None && c.m.fl.of is None && c.m.fl.lt is None
    &&& c.m.g@.len() == 16 && forall|i: int| 0 <= i < 16 ==> c.a.ns@[#[trigger] c.m.g@[i] as int] == Node::Var((if i == 4 { V_RSP as int } else { V_GPR + i }) as usize) && c.m.g@[i] < c.a.ns@.len()
}

fn plain_x(g: &Sig) -> (r: bool)
    requires g.cuts@.len() > 0,
    ensures r ==> plain(*g),
{
    let c = &g.cuts[0];
    let fl = &c.m.fl;
    if c.m.stk.len() > 0 || c.m.log.len() > 0 || c.m.x.len() > 0 || c.m.pc != g.sym || g.ends.res.is_some() || g.ends.muts.len() > 0 || c.m.g.len() != 16 { return false; }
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

/// The callee's facts, over the terms `ids` for its variables, hold under the caller's.
pub open spec fn facts_at(cs: Seq<Node>, fs: Seq<Fact>, ids: Seq<usize>, ns: Seq<Node>, facts: Seq<Fact>) -> bool {
    forall|q: Rho, q2: Rho| q.vars.len() >= V_CUT && #[trigger] facts_ok(ns, q, facts) && q2.vars == next_vars(ns, q, ids) && q2.mem == q.mem ==> #[trigger] facts_ok(cs, q2, fs)
}

/// The callee's locals are those the MIR call gives it.
pub open spec fn locs_at(cs: Seq<Node>, us: Seq<SV>, ids: Seq<usize>, ns: Seq<Node>, vs: Seq<SV>) -> bool {
    us.len() == vs.len() && forall|k: int| 0 <= k < us.len() ==> sv_is(cs, #[trigger] us[k], ids, ns, vs[k])
}

/// Where the call is: `off` bytes below the caller's `rsp` at entry, with the return address `ra`; `ids`, the callee's variables.
pub struct Site { pub off: u64, pub ra: u64, pub ids: Vec<usize> }

pub open spec fn site_ok(ns: Seq<Node>, m: MS, x: Site) -> bool {
    &&& ids_in(ns, x.ids@) && x.ids@.len() == V_CUT && ns[x.ids@[0] as int] == Node::Var(V_BASE) && ns[x.ids@[1] as int] == Node::Var(V_FS)
    &&& forall|i: int| 0 <= i < 16 ==> #[trigger] x.ids@[V_GPR + i] == m.g@[i]
    &&& x.ids@[3] == m.g@[4]
    &&& forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(ns, q, x.ids@[2]) == wrap(q.vars[0] + x.ra)
    &&& exists|j: int| 0 <= j < m.stk@.len() && (#[trigger] m.stk@[j]).off == x.off && m.stk@[j].n == 8 && m.stk@[j].t == x.ids@[2]
}

pub open spec fn down(ns: Seq<Node>, t: usize, off: u64, stk: u64) -> bool { forall|q: Rho| q.vars.len() >= V_CUT && q.vars[3] >= stk ==> #[trigger] val(ns, q, t) == q.vars[3] - off }

/// **What `enter_row` promises**: every state here enters row `sg`, in the frame of the MIR call, at the callee's layout.
pub open spec fn enters_row(cx: Cx, n0: Seq<Node>, facts: Seq<Fact>, m: MS, sg: Sig, cf: SF, n1: Seq<Node>, x: Site) -> bool {
    &&& 8 <= x.off <= cx.stk && x.off + sg.stk <= cx.stk && (sg.gs@.len() == 0 || m.log@.len() == 0) && forall|k: int| 0 <= k < sg.gs@.len() ==> !(#[trigger] sg.gs@[k]).x
    &&& forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState| #[trigger] at(cx, n0, facts, m, q, z, lay, s0, s) ==> enters_at(cx, n0, m, sg, cf, n1, x, q, lay, s)
}

pub open spec fn enters_at(cx: Cx, n0: Seq<Node>, m: MS, sg: Sig, cf: SF, n1: Seq<Node>, x: Site, q: Rho, lay: Layout, s: MState) -> bool {
    let y = lay_of(sg, lay, s, x.off, x.ra);
    &&& ent(cx.gh@.img, sg, y, s, seq![], sframe(n0, q, cf)) && q0(sg.gs@, y, s, seq![]).vars == valn(n1, q, x.ids@)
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
    // The psABI's alignment at the callee's entry, which its row is about.
    if off < 8 || off % 16 != 0 { return None; }
    let j = match slot_at(m, off, 8) { Some(j) => j, None => return None };
    proof { assert(slot_in(a.ns@, stk, m.stk@[j as int])); }
    let t = m.stk[j].t;
    let ra = match off_base(a, t) { Some(c) => c, None => return None };
    let b = intern(a, Node::Var(V_BASE));
    let ghost a1 = *a;
    let f = intern(a, Node::Var(V_FS));
    proof { lemma_ext_trans(a0, a1, *a); lemma_ext(a0, *a); lemma_ms_ext(a0, *a, stk, *m); }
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
    proof { assert(a.ns@[b as int] == a1.ns@[b as int]); }
    Some(Site { off, ra, ids })
}

fn facts_at_x(c: &Arena, fs: &Vec<Fact>, ids: &Vec<usize>, a: &mut Arena, facts: &Vec<Fact>) -> (r: bool)
    requires old(a).wf(), ids_in(old(a).ns@, ids@), facts_in(old(a).ns@, facts@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> facts_at(c.ns@, fs@, ids@, old(a).ns@, facts@),
{
    let ghost a0 = *a;
    let mut k: usize = 0;
    while k < fs.len()
        invariant
            k <= fs@.len(), a0 == *old(a), a.wf(), ext(a0, *a), ids_in(a0.ns@, ids@), facts_in(a0.ns@, facts@), facts_at(c.ns@, fs@.take(k as int), ids@, a0.ns@, facts@),
        decreases fs@.len() - k,
    {
        let ghost a1 = *a;
        proof { lemma_inst_ext(a0, a1, ids@); }
        let t = fs[k];
        let r = inst(c, t.t, ids, a, IDEPTH);
        proof { lemma_ext_trans(a0, a1, *a); lemma_facts_ext(a0, *a, facts@); }
        let x = match r { Some(x) => x, None => return false };
        let v = match crate::tv_case::decide(a, facts, x) { Some(v) => v, None => return false };
        if v != t.v { return false; }
        proof {
            assert forall|q: Rho, q2: Rho| q.vars.len() >= V_CUT && #[trigger] facts_ok(a0.ns@, q, facts@) && q2.vars == next_vars(a0.ns@, q, ids@) && q2.mem == q.mem
                implies #[trigger] facts_ok(c.ns@, q2, fs@.take(k + 1)) by {
                assert(facts_ok(c.ns@, q2, fs@.take(k as int)));
                assert(next_vars(a1.ns@, q, ids@) == next_vars(a0.ns@, q, ids@));
                assert(val(a.ns@, q, x) == val(c.ns@, q2, t.t));
                assert forall|j: int| 0 <= j < k + 1 implies val(c.ns@, q2, (#[trigger] fs@.take(k + 1)[j]).t) == fs@.take(k + 1)[j].v by {
                    if j < k { assert(fs@.take(k + 1)[j] == fs@.take(k as int)[j]); }
                }
            }
        }
        k += 1;
    }
    proof { assert(fs@.take(k as int) =~= fs@); }
    true
}

/// The state enters row `sg`, called in the frame `cf`.
#[verifier::spinoff_prover]
pub fn enter_row(cx: &Cx, sg: &Sig, a: &mut Arena, facts: &Vec<Fact>, m: &MS, cf: &SF) -> (r: Option<Site>)
    requires old(a).wf(), ms_in(old(a).ns@, cx.stk, *m), facts_in(old(a).ns@, facts@), sf_in(old(a).ns@, *cf), sig_in(*sg),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(x) ==> site_ok(final(a).ns@, *m, x) && enters_row(*cx, old(a).ns@, facts@, *m, *sg, *cf, final(a).ns@, x),
{
    hide(at);
    hide(enters_at);
    hide(facts_at);
    hide(site_ok);
    hide(shifted);
    hide(plain);
    let ghost a0 = *a;
    let c = &sg.cuts[0];
    proof { assert(cut_in(*c, sg.stk)); }
    if m.pc != sg.sym || !plain_x(sg) || (sg.gs.len() > 0 && m.log.len() > 0) { return None; }
    let x = match site(a, cx.stk, m) { Some(x) => x, None => return None };
    let ghost a1 = *a;
    proof { lemma_ms_ext(a0, a1, cx.stk, *m); lemma_facts_ext(a0, a1, facts@); lemma_sframe_ext(a0, a1, *cf); assert(ids_in(a1.ns@, x.ids@)) by { reveal(site_ok); } }
    if x.off > cx.stk || sg.stk > cx.stk - x.off { return None; }
    if !regions(a, m, &cx.gs, &sg.gs) { return None; }
    if cf.slots.len() != c.f.slots.len() || !all_unit(&cf.slots) || !all_unit(&c.f.slots) || !all_backed(&c.a, &sg.gs, &c.f.locals) { return None; }
    let b = match shift(&c.a) { Some(b) => b, None => return None };
    if !svs_same(&b, &c.f.locals, &x.ids, a, &cf.locals) { return None; }
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_inst_ext(a1, a2, x.ids@); lemma_facts_ext(a1, a2, facts@); }
    if !facts_at_x(&b, &c.facts, &x.ids, a, facts) { return None; }
    proof {
        let a3 = *a;
        lemma_ext_trans(a1, a2, a3);
        lemma_ext_trans(a0, a2, a3);
        lemma_facts_at_back(b.ns@, c.facts@, x.ids@, a1, a2, facts@);
        lemma_valn_ext(a1, a3, x.ids@);
        assert forall|q: Rho, z: Fix, lay: Layout, s0: MState, s: MState| #[trigger] at(*cx, a0.ns@, facts@, *m, q, z, lay, s0, s) implies enters_at(*cx, a0.ns@, *m, *sg, *cf, a3.ns@, x, q, lay, s) by {
            lemma_at_ext(*cx, a0, a1, facts@, *m, q, z, lay, s0, s);
            lemma_ent(*cx, a1.ns@, facts@, *m, *sg, *cf, x, b.ns@, q, z, lay, s0, s);
            assert(sframe(a1.ns@, q, *cf) == sframe(a0.ns@, q, *cf));
            reveal(enters_at);
        }
        assert forall|k: int| 0 <= k < sg.gs@.len() implies !(#[trigger] sg.gs@[k]).x by { assert(has_sup(a1.ns@, *m, cx.gs@, sg.gs@[k])); }
        assert(site_ok(a3.ns@, *m, x)) by {
            reveal(site_ok);
            assert(a3.ns@[x.ids@[0] as int] == a1.ns@[x.ids@[0] as int] && a3.ns@[x.ids@[1] as int] == a1.ns@[x.ids@[1] as int]);
            lemma_ext(a1, a3);
            assert(x.ids@[2] < a1.ns@.len());
        }
    }
    Some(x)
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
        if k >= 4 {
            assert(x.ids@[V_GPR + (k - 4)] == m.g@[k - 4]);
            assert(s.gpr[k - 4] == val(ns, q, m.g@[k - 4]));
        }
    }
    assert(xs =~= valn(ns, q, x.ids@));
}

/// The callee's frame and facts at its entry.
#[verifier::spinoff_prover]
proof fn lemma_args(sg: Sig, y: Layout, s: MState, ns: Seq<Node>, facts: Seq<Fact>, cf: SF, ids: Seq<usize>, cs: Seq<Node>, q: Rho)
    requires
        sig_in(sg), q.vars.len() >= V_CUT, facts_ok(ns, q, facts), ids.len() == V_CUT, q0(sg.gs@, y, s, seq![]).vars == valn(ns, q, ids),
        shifted(sg.cuts@[0].a.ns@, cs), forall|k: int| 0 <= k < sg.gs@.len() ==> par_ok(#[trigger] sg.gs@[k], y, s), mem_eq(sg.gs@, s, s.mem, q.mem),
        locs_at(cs, sg.cuts@[0].f.locals@, ids, ns, cf.locals@), facts_at(cs, sg.cuts@[0].facts@, ids, ns, facts), cf.slots@.len() == sg.cuts@[0].f.slots@.len(),
        forall|ns: Seq<Node>, q: Rho| #[trigger] svals(ns, q, cf.slots@) == Seq::new(cf.slots@.len(), |i: int| Val::Unit),
        forall|ns: Seq<Node>, q: Rho| #[trigger] svals(ns, q, sg.cuts@[0].f.slots@) == Seq::new(sg.cuts@[0].f.slots@.len(), |i: int| Val::Unit),
        forall|i: int| 0 <= i < sg.cuts@[0].f.locals@.len() ==> sv_backed(sg.cuts@[0].a.ns@, sg.gs@, #[trigger] sg.cuts@[0].f.locals@[i]),
    ensures
        sframe(ns, q, cf) == sframe(sg.cuts@[0].a.ns@, q0(sg.gs@, y, s, seq![]), sg.cuts@[0].f), facts_ok(sg.cuts@[0].a.ns@, q0(sg.gs@, y, s, seq![]), sg.cuts@[0].facts@),
{
    hide(shifted);
    hide(sval);
    hide(sv_backed);
    hide(mem_eq);
    hide(par_ok);
    let (c, p) = (sg.cuts@[0], q0(sg.gs@, y, s, seq![]));
    let q2 = Rho { vars: next_vars(ns, q, ids), ..q };
    assert(into(p, q2)) by { assert forall|k: int| 0 <= k < V_CUT implies #[trigger] p.vars[k] == q2.vars[k + V_CUT] by { assert(p.vars[k] == valn(ns, q, ids)[k]); } }
    assert forall|k: int| 0 <= k < 16 implies #[trigger] p.vars[V_GPR + k] == s.gpr[k] by {}
    let (us, vs) = (c.f.locals@, cf.locals@);
    assert forall|i: int| 0 <= i < us.len() implies sval(ns, q, vs[i]) == sval(c.a.ns@, p, us[i]) by {
        assert(sv_is(cs, us[i], ids, ns, vs[i]));
        assert(sval(ns, q, vs[i]) == sval(cs, q2, us[i]));
        lemma_shift_sval(c.a.ns@, cs, sg.gs@, y, s, p, q2, us[i]);
    }
    assert(svals(ns, q, vs) =~= svals(c.a.ns@, p, us));
    assert(svals(ns, q, cf.slots@) == svals(c.a.ns@, p, c.f.slots@));
    assert(facts_ok(cs, q2, c.facts@));
    assert forall|k: int| 0 <= k < c.facts@.len() implies val(c.a.ns@, p, (#[trigger] c.facts@[k]).t) == c.facts@[k].v by { lemma_shift_val(c.a.ns@, cs, p, q2, c.facts@[k].t); }
}

/// The machine's part of the callee's entry cut.
#[verifier::spinoff_prover]
proof fn lemma_ent_mrel(sg: Sig, y: Layout, lay: Layout, s0: MState, s: MState)
    requires
        plain(sg), rgs_ok(sg.gs@, y, s), state_ok(s), !s.df, mem_rel(lay, s0, s), y.rsp == s.gpr[4], y.rsp + 8 <= lay.rsp, y.stk == sg.stk, y.stk + (lay.rsp - y.rsp) <= lay.stk, y.rsp % 16 == 8,
        le_bytes(s.mem, y.rsp, 8) == y.ret,
    ensures mrel(sg.cuts@[0].a.ns@, q0(sg.gs@, y, s, seq![]), y, s, sg.cuts@[0].m, s),
{
    hide(rgs_ok);
    hide(le_bytes);
    let (c, p) = (sg.cuts@[0], q0(sg.gs@, y, s, seq![]));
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
proof fn lemma_ent(cx: Cx, ns: Seq<Node>, facts: Seq<Fact>, m: MS, sg: Sig, cf: SF, x: Site, cs: Seq<Node>, q: Rho, z: Fix, lay: Layout, s0: MState, s: MState)
    requires
        at(cx, ns, facts, m, q, z, lay, s0, s), ms_in(ns, cx.stk, m), site_ok(ns, m, x), down(ns, m.g@[4], x.off, cx.stk), 8 <= x.off <= cx.stk, x.off % 16 == 0, x.off + sg.stk <= cx.stk,
        sig_in(sg), plain(sg), m.pc == sg.sym, sg.gs@.len() == 0 || m.log@.len() == 0,
        args_ok(sg.gs@), forall|k: int| 0 <= k < sg.gs@.len() ==> has_sup(ns, m, cx.gs@, #[trigger] sg.gs@[k]),
        shifted(sg.cuts@[0].a.ns@, cs), locs_at(cs, sg.cuts@[0].f.locals@, x.ids@, ns, cf.locals@), facts_at(cs, sg.cuts@[0].facts@, x.ids@, ns, facts),
        cf.slots@.len() == sg.cuts@[0].f.slots@.len(),
        forall|ns: Seq<Node>, q: Rho| #[trigger] svals(ns, q, cf.slots@) == Seq::new(cf.slots@.len(), |i: int| Val::Unit),
        forall|ns: Seq<Node>, q: Rho| #[trigger] svals(ns, q, sg.cuts@[0].f.slots@) == Seq::new(sg.cuts@[0].f.slots@.len(), |i: int| Val::Unit),
        forall|i: int| 0 <= i < sg.cuts@[0].f.locals@.len() ==> sv_backed(sg.cuts@[0].a.ns@, sg.gs@, #[trigger] sg.cuts@[0].f.locals@[i]),
    ensures enters_at(cx, ns, m, sg, cf, ns, x, q, lay, s),
{
    hide(shifted);
    hide(plain);
    hide(site_ok);
    hide(down);
    hide(loaded);
    hide(par_ok);
    hide(sv_backed);
    hide(locs_at);
    hide(facts_at);
    hide(facts_ok);
    hide(has_sup);
    hide(args_ok);
    hide(le_bytes);
    hide(crate::mem_run::code_in);
    let y = lay_of(sg, lay, s, x.off, x.ra);
    let p = q0(sg.gs@, y, s, seq![]);
    lemma_vars(cx, ns, facts, m, sg, x, q, z, lay, s0, s);
    assert forall|k: int| 0 <= k < sg.gs@.len() implies par_ok(#[trigger] sg.gs@[k], y, s) && !sg.gs@[k].x && !(sg.gs@[k].len is Rom) && forall|a: u64| #[trigger] rg_has(sg.gs@[k], s, a) ==> !own(lay, a) by {
        lemma_sub_ok(cx, ns, facts, m, q, z, lay, s0, s, sg, x.off, x.ra, k);
        reveal(has_sup);
    }
    assert(rgs_ok(sg.gs@, y, s));
    assert(mem_eq(sg.gs@, s, s.mem, q.mem)) by {
        assert forall|a: u64| in_rgs(sg.gs@, s, a) implies #[trigger] s.mem[a] == q.mem[a] by {
            let k = choose|k: int| 0 <= k < sg.gs@.len() && rg_has(#[trigger] sg.gs@[k], s, a);
            assert(par_ok(sg.gs@[k], y, s));
            assert(!own(lay, a));
            assert(lmem(ns, q, m.log@) == q.mem);
        }
    }
    assert(x.ids@.len() == V_CUT) by { reveal(site_ok); }
    lemma_args(sg, y, s, ns, facts, cf, x.ids@, cs, q);
    assert(y.rsp % 16 == 8) by { assert(lay.rsp % 16 == 8); assert(y.rsp == lay.rsp - x.off); }
    lemma_ent_mrel(sg, y, lay, s0, s);
    lemma_loaded(cx.gh@.img, q.gs, lay, s0, s);
    assert(sg.cuts@[0].m.pc == sg.sym) by { reveal(plain); }
}

proof fn lemma_facts_at_back(cs: Seq<Node>, fs: Seq<Fact>, ids: Seq<usize>, a: Arena, b: Arena, facts: Seq<Fact>)
    requires facts_at(cs, fs, ids, b.ns@, facts), ext(a, b), ids_in(a.ns@, ids), facts_in(a.ns@, facts),
    ensures facts_at(cs, fs, ids, a.ns@, facts),
{
    lemma_inst_ext(a, b, ids);
    lemma_facts_ext(a, b, facts);
    assert forall|q: Rho, q2: Rho| q.vars.len() >= V_CUT && #[trigger] facts_ok(a.ns@, q, facts) && q2.vars == next_vars(a.ns@, q, ids) && q2.mem == q.mem implies #[trigger] facts_ok(cs, q2, fs) by {
        assert(facts_ok(b.ns@, q, facts));
        assert(next_vars(b.ns@, q, ids) == next_vars(a.ns@, q, ids));
    }
}

} // verus!

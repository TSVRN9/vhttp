//! A callee's values over its caller's terms (docs/x86/design.md §8): the entry cut of a row says what its parameters are in terms of its
//! own registers and of the memory at its entry. Here such a term becomes one of the caller at the CALL: a register is the caller's term
//! for it, and a load is what the caller's state holds there, on its stack, in a region or in read-only data (`tv_step_src::sym_src`).
use crate::abi::Layout;
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::mem_run::lemma_le_same;
use crate::mem_run::Fix;
#[cfg(verus_keep_ghost)]
use crate::prim::gpr_of;
use crate::prim::gpr_of_x;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::{ea, le_bytes, mapped, read_opnd, wrap};
use crate::tv_case::decide;
use crate::tv_cut::*;
#[cfg(verus_keep_ghost)]
use crate::tv_leak::*;
use crate::tv_mir_agg::{arr_get, arr_len};
#[cfg(verus_keep_ghost)]
use crate::tv_mir_agg::{el, elem_is, len_is};
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use crate::tv_mx::eq_under;
use crate::tv_ret::lift;
#[cfg(verus_keep_ghost)]
use crate::tv_ret::lifted;
use crate::tv_run::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step_base::rel;
use crate::tv_step_rg::lin;
#[cfg(verus_keep_ghost)]
use crate::tv_step_rg::{lemma_wrap_id, oval};
use crate::tv_step_src::sym_src;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::Val;
use ctmir::interp_val::{ceq, CVal};
use vstd::prelude::*;

verus! {

/// The caller at the CALL (its state `m` over the arena `a0`, its facts), the callee's entry terms `b`, and the caller's terms `ids` for
/// their variables.
pub struct Ec<'a> { pub cx: &'a Cx<'a>, pub b: &'a Arena, pub ids: &'a Vec<usize>, pub facts: &'a Vec<Fact>, pub m: &'a MS, pub a0: Ghost<Arena> }

/// One state at the CALL, and the callee's valuation `p` there.
pub ghost struct Nw { pub q: Rho, pub z: Fix, pub lay: Layout, pub s0: MState, pub s: MState, pub p: Rho }

pub open spec fn now(e: Ec, w: Nw) -> bool {
    &&& at(*e.cx, e.a0@.ns@, e.facts@, *e.m, w.q, w.z, w.lay, w.s0, w.s)
    &&& w.p.vars == valn(e.a0@.ns@, w.q, e.ids@) && w.p.mem == w.s.mem
}

pub open spec fn ready(e: Ec, a: Arena) -> bool {
    &&& a.wf() && ext(e.a0@, a) && ms_in(e.a0@.ns@, e.cx.stk, *e.m) && facts_in(e.a0@.ns@, e.facts@) && ids_in(e.a0@.ns@, e.ids@)
    &&& e.ids@.len() == V_CUT && forall|i: int| 0 <= i < 16 ==> #[trigger] e.ids@[V_GPR + i] == e.m.g@[i]
}

/// The callee's term `i` is `t`.
pub open spec fn is_val(e: Ec, i: usize, ns: Seq<Node>, t: usize) -> bool { forall|w: Nw| #[trigger] now(e, w) ==> val(e.b.ns@, w.p, i) == val(ns, w.q, t) }

/// The callee's value `u` is `v`.
pub open spec fn is_sv(e: Ec, u: SV, ns: Seq<Node>, v: SV) -> bool { forall|w: Nw| #[trigger] now(e, w) ==> sval(e.b.ns@, w.p, u) == sval(ns, w.q, v) }

pub open spec fn are_svs(e: Ec, us: Seq<SV>, ns: Seq<Node>, vs: Seq<SV>) -> bool { us.len() == vs.len() && forall|k: int| 0 <= k < us.len() ==> is_sv(e, #[trigger] us[k], ns, vs[k]) }

proof fn lemma_is_ext(e: Ec, a: Arena, b: Arena, i: usize, t: usize)
    requires is_val(e, i, a.ns@, t), ext(a, b), a.has(t),
    ensures is_val(e, i, b.ns@, t),
{
    assert forall|w: Nw| #[trigger] now(e, w) implies val(e.b.ns@, w.p, i) == val(b.ns@, w.q, t) by { lemma_ext_val(a, b, w.q, t); }
}

/// The state's facts, over any later arena.
proof fn lemma_now(e: Ec, a: Arena, w: Nw)
    requires ready(e, a), now(e, w),
    ensures
        at(*e.cx, a.ns@, e.facts@, *e.m, w.q, w.z, w.lay, w.s0, w.s), facts_ok(a.ns@, w.q, e.facts@), w.q.gs == e.cx.gs@, w.p.vars.len() == V_CUT, w.q.vars.len() >= V_CUT,
        rel(a.ns@, w.q, w.lay, w.s0, *e.m, e.cx.stk, w.s), forall|i: int| 0 <= i < 16 ==> #[trigger] w.p.vars[V_GPR + i] == w.s.gpr[i],
{
    lemma_at_ext(*e.cx, e.a0@, a, e.facts@, *e.m, w.q, w.z, w.lay, w.s0, w.s);
    assert forall|i: int| 0 <= i < 16 implies #[trigger] w.p.vars[V_GPR + i] == w.s.gpr[i] by {
        assert(e.ids@[V_GPR + i] == e.m.g@[i]);
        assert(w.s.gpr[i] == val(e.a0@.ns@, w.q, e.m.g@[i]));
    }
}

/// `x` is the register `r` at entry plus `c`.
pub open spec fn off_reg(bs: Seq<Node>, x: usize, r: usize, c: u64) -> bool {
    r < 16 && forall|p: Rho| p.vars.len() == V_CUT ==> #[trigger] val(bs, p, x) == wrap(p.vars[V_GPR + r] + c)
}

fn reg_off(b: &Arena, x: usize) -> (r: Option<(usize, u64)>)
    requires b.wf(),
    ensures r matches Some((r, c)) ==> off_reg(b.ns@, x, r, c),
{
    if x >= b.ns.len() { return None; }
    let l = lin(b, x, 4);
    let i = match (l.x, l.y) { (Some(i), None) => i, (None, Some(i)) => i, _ => return None };
    match b.ns[i] {
        Node::Var(k) => if V_GPR <= k && k < V_GPR + 16 {
            proof {
                assert forall|p: Rho| p.vars.len() == V_CUT implies #[trigger] val(b.ns@, p, x) == wrap(p.vars[V_GPR + (k - V_GPR)] + l.c) by { assert(val(b.ns@, p, i) == p.vars[k as int]); }
            }
            Some((k - V_GPR, l.c))
        } else { None },
        _ => None,
    }
}

/// The `n` bytes at register `r` plus `c` are the term `t`.
pub open spec fn holds_at(e: Ec, r: usize, c: u64, n: u8, ns: Seq<Node>, t: usize) -> bool {
    forall|w: Nw| #[trigger] now(e, w) ==> mapped(w.s, wrap(w.s.gpr[r as int] + c), n as nat) && le_bytes(w.s.mem, wrap(w.s.gpr[r as int] + c), n as nat) == val(ns, w.q, t)
}

/// What the state holds there. Two bytes at a time are not read.
#[verifier::spinoff_prover]
pub fn rd(e: &Ec, a: &mut Arena, r: usize, c: u64, n: u8) -> (o: Option<usize>)
    requires ready(*e, *old(a)), r < 16,
    ensures ready(*e, *final(a)), ext(*old(a), *final(a)), o matches Some(t) ==> final(a).has(t) && holds_at(*e, r, c, n, final(a).ns@, t),
{
    let ghost a0 = *a;
    if c > 0x7fff_ffff { return None; }
    let w = match n { 1 => Width::W1, 4 => Width::W4, 8 => Width::W8, _ => return None };
    let mm = Mem { base: Some(gpr_of_x(r as u8)), index: None, scale: 1, disp: c as i64, rip: false };
    proof { lemma_ms_ext(e.a0@, a0, e.cx.stk, *e.m); lemma_facts_ext(e.a0@, a0, e.facts@); }
    let o = sym_src(a, e.cx.stk, &e.cx.gs, e.facts, e.m, Opnd::Mem(mm), w);
    proof { lemma_ext_trans(e.a0@, a0, *a); }
    let t = match o { Some((t, _)) => t, None => return None };
    proof {
        assert forall|v: Nw| #[trigger] now(*e, v) implies
            mapped(v.s, wrap(v.s.gpr[r as int] + c), n as nat) && le_bytes(v.s.mem, wrap(v.s.gpr[r as int] + c), n as nat) == val(a.ns@, v.q, t) by {
            lemma_now(*e, a0, v);
            let rr = read_opnd(v.s, Opnd::Mem(mm), w, 0);
            assert(rr is Some);
            assert(crate::isa::gpr_index(gpr_of(r as u8)) == r);
            assert(ea(v.s, mm, 0) == wrap(v.s.gpr[r as int] + c));
            crate::tv_step_rg::lemma_le_word(v.s.mem, wrap(v.s.gpr[r as int] + c), n);
        }
    }
    Some(t)
}

pub const TFUEL: u8 = 32;

/// The callee's term `i`, over the caller's.
#[verifier::spinoff_prover]
pub fn tr(e: &Ec, a: &mut Arena, i: usize, fuel: u8) -> (o: Option<usize>)
    requires ready(*e, *old(a)), e.b.wf(),
    ensures ready(*e, *final(a)), ext(*old(a), *final(a)), o matches Some(t) ==> final(a).has(t) && is_val(*e, i, final(a).ns@, t),
    decreases fuel,
{
    if fuel == 0 || i >= e.b.ns.len() { return None; }
    let ghost a0 = *a;
    proof { assert(node_ok(e.b.ns@[i as int], i as int)); }
    match e.b.ns[i] {
        Node::Var(k) => {
            if k >= e.ids.len() { return None; }
            let t = e.ids[k];
            proof {
                assert(t < e.a0@.ns@.len());
                assert forall|w: Nw| #[trigger] now(*e, w) implies val(e.b.ns@, w.p, i) == val(a.ns@, w.q, t) by { lemma_ext_val(e.a0@, a0, w.q, t); }
            }
            Some(t)
        },
        Node::Const(c) => { let t = konst(a, c); proof { lemma_ext_trans(e.a0@, a0, *a); } Some(t) },
        Node::Bin(op, x, y) => {
            let u = match tr(e, a, x, fuel - 1) { Some(u) => u, None => return None };
            let ghost a1 = *a;
            let v = match tr(e, a, y, fuel - 1) { Some(v) => v, None => { proof { lemma_ext_trans(a0, a1, *a); } return None } };
            let ghost a2 = *a;
            let t = bin(a, op, u, v, 8);
            proof {
                lemma_ext_trans(a0, a1, a2);
                lemma_ext_trans(a0, a2, *a);
                lemma_ext_trans(e.a0@, a2, *a);
                lemma_is_ext(*e, a1, a2, x, u);
                assert forall|w: Nw| #[trigger] now(*e, w) implies val(e.b.ns@, w.p, i) == val(a.ns@, w.q, t) by {
                    assert(val(e.b.ns@, w.p, x) == val(a2.ns@, w.q, u) && val(e.b.ns@, w.p, y) == val(a2.ns@, w.q, v));
                }
            }
            Some(t)
        },
        Node::Low(n, x) => {
            let u = match tr(e, a, x, fuel - 1) { Some(u) => u, None => return None };
            let ghost a1 = *a;
            let t = low(a, n, u);
            proof {
                lemma_ext_trans(a0, a1, *a);
                lemma_ext_trans(e.a0@, a1, *a);
                assert forall|w: Nw| #[trigger] now(*e, w) implies val(e.b.ns@, w.p, i) == val(a.ns@, w.q, t) by { assert(val(e.b.ns@, w.p, x) == val(a1.ns@, w.q, u)); }
            }
            Some(t)
        },
        Node::Can(_, _, _) | Node::Live(_, _) => None,
        Node::Load(n, x) => {
            let (r, c) = match reg_off(e.b, x) { Some(p) => p, None => return None };
            let t = match rd(e, a, r, c, n) { Some(t) => t, None => return None };
            proof {
                assert forall|w: Nw| #[trigger] now(*e, w) implies val(e.b.ns@, w.p, i) == val(a.ns@, w.q, t) by {
                    lemma_now(*e, a0, w);
                    assert(val(e.b.ns@, w.p, x) == wrap(w.p.vars[V_GPR + r] + c));
                    assert(w.p.vars[V_GPR + r] == w.s.gpr[r as int]);
                    assert(le_bytes(w.s.mem, wrap(w.s.gpr[r as int] + c), n as nat) == val(a.ns@, w.q, t));
                }
            }
            Some(t)
        },
    }
}

/// The callee's term `i` is the caller's `x`, by the facts.
fn is_x(e: &Ec, a: &mut Arena, i: usize, x: usize) -> (r: bool)
    requires ready(*e, *old(a)), e.b.wf(), old(a).has(x),
    ensures ready(*e, *final(a)), ext(*old(a), *final(a)), r ==> is_val(*e, i, old(a).ns@, x),
{
    let ghost a0 = *a;
    let t = match tr(e, a, i, TFUEL) { Some(t) => t, None => return false };
    let ghost a1 = *a;
    proof { lemma_facts_ext(e.a0@, a1, e.facts@); lemma_ext(a0, a1); }
    let r = eq_under(a, e.facts, t, x);
    proof {
        lemma_ext_trans(a0, a1, *a);
        lemma_ext_trans(e.a0@, a1, *a);
        if r {
            assert forall|w: Nw| #[trigger] now(*e, w) implies val(e.b.ns@, w.p, i) == val(a0.ns@, w.q, x) by {
                lemma_now(*e, a1, w);
                lemma_ext_val(a0, a1, w.q, x);
            }
        }
    }
    r
}

// ---- arrays ----

/// The `n` elements of `w` bytes at `p` are in the state's memory what they were at the last cut.
pub open spec fn steady(e: Ec, ns: Seq<Node>, p: usize, n: usize, w: u8) -> bool {
    forall|v: Nw, i: int| #[trigger] now(e, v) && 0 <= i < val(ns, v.q, n) ==>
        #[trigger] le_bytes(v.s.mem, wrap(val(ns, v.q, p) + i * w), w as nat) == le_bytes(v.q.mem, wrap(val(ns, v.q, p) + i * w), w as nat)
}

/// `p` is `c` bytes into the region `h` of the caller, and `n` elements of `w` bytes end inside it.
pub open spec fn in_h(ns: Seq<Node>, h: Rg, p: usize, n: usize, w: u8, c: u64) -> bool {
    &&& h.p < 16 && n_ok(w) && forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(ns, q, p) == wrap(q.vars[V_GPR + h.p] + c)
    &&& match h.len {
        RLen::Reg(x) => x < 16 && c == 0 && h.w == w && forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(ns, q, n) == q.vars[V_GPR + x],
        RLen::Fix(d) => n < ns.len() && (ns[n as int] matches Node::Const(k) && c + k * w <= d * h.w),
        _ => false,
    }
}

/// A byte of a region the call may not write, or that no write since the last cut touches, is what it was then.
proof fn lemma_quiet(e: Ec, a: Arena, v: Nw, h: int, x: u64)
    requires now(e, v), ready(e, a), 0 <= h < e.cx.gs@.len(), !e.cx.gs@[h].x || e.m.log@.len() == 0, rg_has(e.cx.gs@[h], v.s0, x), crate::tv_mem::para(e.cx.gs@[h]),
    ensures v.s.mem[x] == v.q.mem[x],
{
    let (gs, g) = (e.cx.gs@, e.cx.gs@[h]);
    lemma_now(e, a, v);
    assert(rg_ok(gs[h], v.lay, v.s0));
    assert(!own(v.lay, x));
    if !g.x {
        if xset(gs, v.s0, x) {
            let k = choose|k: int| 0 <= k < gs.len() && (#[trigger] gs[k]).x && rg_has(gs[k], v.s0, x);
            assert(apart(gs, v.s0));
            assert(!rg_has(gs[h], v.s0, x));
        }
        assert(v.s.mem[x] == v.s0.mem[x] && v.q.mem[x] == v.s0.mem[x]);
    } else {
        assert(lmem(e.a0@.ns@, v.q, e.m.log@) == v.q.mem);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_steady(e: Ec, a: Arena, h: int, p: usize, n: usize, w: u8, c: u64)
    requires ready(e, a), 0 <= h < e.cx.gs@.len(), !e.cx.gs@[h].x || e.m.log@.len() == 0, in_h(a.ns@, e.cx.gs@[h], p, n, w, c),
    ensures steady(e, a.ns@, p, n, w),
{
    let g = e.cx.gs@[h];
    assert forall|v: Nw, i: int| #[trigger] now(e, v) && 0 <= i < val(a.ns@, v.q, n) implies
        #[trigger] le_bytes(v.s.mem, wrap(val(a.ns@, v.q, p) + i * w), w as nat) == le_bytes(v.q.mem, wrap(val(a.ns@, v.q, p) + i * w), w as nat) by {
        lemma_now(e, a, v);
        let k = val(a.ns@, v.q, n) as int;
        assert(rg_ok(g, v.lay, v.s0));
        assert(v.q.vars[V_GPR + g.p] == v.s0.gpr[g.p as int]);
        if let RLen::Reg(x) = g.len { assert(v.q.vars[V_GPR + x] == v.s0.gpr[x as int]); }
        let b = v.s0.gpr[g.p as int] as int;
        let end = b + rg_len(g, v.s0) * g.w;
        assert(b + c + k * w <= end);
        assert(0 <= i * w && i * w + w <= k * w) by (nonlinear_arith) requires 0 <= i < k, w > 0;
        assert(val(a.ns@, v.q, p) == b + c);
        let ad = wrap(val(a.ns@, v.q, p) + i * w);
        assert(ad == b + c + i * w);
        assert forall|j: int| 0 <= j < w implies v.s.mem[#[trigger] wrap(ad + j)] == v.q.mem[wrap(ad + j)] by {
            lemma_wrap_id((ad + j) as u64);
            lemma_quiet(e, a, v, h, (ad + j) as u64);
        }
        lemma_le_same(v.s.mem, v.q.mem, ad, w as nat);
    }
}

fn steady_x(e: &Ec, a: &Arena, p: usize, n: usize, w: u8) -> (r: bool)
    requires ready(*e, *a), a.has(p), a.has(n),
    ensures r ==> steady(*e, a.ns@, p, n, w),
{
    if !(w == 1 || w == 2 || w == 4 || w == 8) { return false; }
    let l = lin(a, p, 4);
    let i = match (l.x, l.y) { (Some(i), None) => i, (None, Some(i)) => i, _ => return false };
    let v = match a.ns[i] { Node::Var(v) => v, _ => return false };
    let mut k: usize = 0;
    while k < e.cx.gs.len()
        invariant
            k <= e.cx.gs@.len(), ready(*e, *a), a.has(n), a.has(p), a.has(i), n_ok(w), a.ns@[i as int] == Node::Var(v),
            forall|q: Rho| #[trigger] val(a.ns@, q, p) == wrap(val(a.ns@, q, i) + l.c),
        decreases e.cx.gs@.len() - k,
    {
        let g = e.cx.gs[k];
        if g.p < 16 && v == V_GPR + g.p && (!g.x || e.m.log.len() == 0) {
            let ok = match (g.len, a.ns[n]) {
                (RLen::Reg(x), Node::Var(y)) => x < 16 && y == V_GPR + x && l.c == 0 && g.w == w,
                (RLen::Fix(d), Node::Const(m)) => d <= 0xffff_ffff && m <= 0xffff_ffff && l.c <= 0xffff_ffff && {
                    proof {
                        assert(m * w <= 0xffff_ffff * 8) by (nonlinear_arith) requires m <= 0xffff_ffff, w <= 8;
                        assert(d * g.w <= 0xffff_ffff * 0xff) by (nonlinear_arith) requires d <= 0xffff_ffff, g.w <= 0xff;
                    }
                    l.c + m * w as u64 <= d * g.w as u64
                },
                _ => false,
            };
            if ok {
                proof {
                    assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(a.ns@, q, p) == wrap(q.vars[V_GPR + g.p] + l.c) by { assert(val(a.ns@, q, i) == q.vars[v as int]); }
                    assert(in_h(a.ns@, e.cx.gs@[k as int], p, n, w, l.c));
                    lemma_steady(*e, *a, k as int, p, n, w, l.c);
                }
                return true;
            }
        }
        k += 1;
    }
    false
}

/// The longest array compared element by element.
pub const MAX_ELEMS: u64 = 256;

/// The first `i` elements of `w` bytes at register `r` plus `c` are those of `v`.
pub open spec fn elems_are(e: Ec, r: usize, c: u64, w: u8, ns: Seq<Node>, v: SV, i: int) -> bool {
    forall|x: Nw, j: int| #[trigger] now(e, x) && 0 <= j < i ==> (sval(ns, x.q, v) is Arr && j < sval(ns, x.q, v)->Arr_0.len()
        && #[trigger] sval(ns, x.q, v)->Arr_0[j] == Val::Int(le_bytes(x.s.mem, wrap(x.s.gpr[r as int] + c + j * w), w as nat) as u128))
}

/// Element `i` there is that of `v`.
#[verifier::spinoff_prover]
fn elem_x(e: &Ec, a: &mut Arena, r: usize, c: u64, w: u8, v: &SV, i: u64, Ghost(n): Ghost<u64>) -> (o: bool)
    requires ready(*e, *old(a)), r < 16, c <= 0x7fff_ffff, i < MAX_ELEMS, w <= 8, sv_in(old(a).ns@, *v), len_is(old(a).ns@, *v, n), i < n, elems_are(*e, r, c, w, old(a).ns@, *v, i as int),
    ensures ready(*e, *final(a)), ext(*old(a), *final(a)), o ==> elems_are(*e, r, c, w, old(a).ns@, *v, i + 1),
{
    let ghost a0 = *a;
    proof { assert(0 <= i * w <= 256 * 8) by (nonlinear_arith) requires i < 256, w <= 8; }
    let d = c + i * w as u64;
    let t = match rd(e, a, r, d, w) { Some(t) => t, None => return false };
    let ghost a1 = *a;
    let k = konst(a, i);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_ext_trans(e.a0@, a1, a2); lemma_sval_ext(a0, a2, rho0(), *v); }
    let x = arr_get(a, v, k);
    let ghost a3 = *a;
    proof { lemma_ext_trans(a0, a2, a3); lemma_ext_trans(e.a0@, a2, a3); }
    let y = match x {
        Some(SV::Int(y)) => y,
        Some(SV::C(CVal::Int(y))) => if y <= 0xffff_ffff_ffff_ffff { konst(a, y as u64) } else { return false },
        _ => return false,
    };
    let ghost a4 = *a;
    proof { lemma_ext_trans(a0, a3, a4); lemma_ext_trans(e.a0@, a3, a4); lemma_facts_ext(e.a0@, a4, e.facts@); lemma_ext(a1, a2); lemma_ext(a2, a3); lemma_ext(a3, a4); }
    let o = eq_under(a, e.facts, t, y);
    proof {
        lemma_ext_trans(a0, a4, *a);
        lemma_ext_trans(e.a0@, a4, *a);
        if o {
            assert forall|z: Nw, j: int| #[trigger] now(*e, z) && 0 <= j < i + 1 implies (sval(a0.ns@, z.q, *v) is Arr && j < sval(a0.ns@, z.q, *v)->Arr_0.len()
                && #[trigger] sval(a0.ns@, z.q, *v)->Arr_0[j] == Val::Int(le_bytes(z.s.mem, wrap(z.s.gpr[r as int] + c + j * w), w as nat) as u128)) by {
                let _ = sval(a0.ns@, z.q, *v);
                if j == i {
                    lemma_now(*e, a4, z);
                    lemma_sval_ext(a0, a3, z.q, *v);
                    lemma_ext_val(a2, a3, z.q, k);
                    lemma_ext_val(a1, a4, z.q, t);
                    assert(el(sval(a3.ns@, z.q, *v), val(a3.ns@, z.q, k) as int, sval(a3.ns@, z.q, x->Some_0)));
                    if let SV::Int(y0) = x->Some_0 { lemma_ext_val(a3, a4, z.q, y0); }
                    if let SV::C(c0) = x->Some_0 { ctmir::interp_val::lemma_cv(c0); }
                    assert(val(a4.ns@, z.q, t) == val(a4.ns@, z.q, y));
                    assert(d == c + i * w);
                }
            }
        }
    }
    o
}

/// The array at register `r` plus `c` in the state is `v`, element by element.
fn elems_x(e: &Ec, a: &mut Arena, r: usize, c: u64, w: u8, v: &SV, n: u64) -> (o: bool)
    requires ready(*e, *old(a)), r < 16, sv_in(old(a).ns@, *v), len_is(old(a).ns@, *v, n),
    ensures ready(*e, *final(a)), ext(*old(a), *final(a)), o ==> elems_are(*e, r, c, w, old(a).ns@, *v, n as int),
{
    if n > MAX_ELEMS || c > 0x7fff_ffff || w > 8 { return false; }
    let ghost a0 = *a;
    let mut i: u64 = 0;
    while i < n
        invariant
            i <= n <= MAX_ELEMS, c <= 0x7fff_ffff, w <= 8, r < 16, ready(*e, *a), ext(a0, *a), a0 == *old(a), a0.wf(), sv_in(a0.ns@, *v), len_is(a0.ns@, *v, n), elems_are(*e, r, c, w, a0.ns@, *v, i as int),
        decreases n - i,
    {
        let ghost a1 = *a;
        proof {
            lemma_sval_ext(a0, a1, rho0(), *v);
            assert forall|q: Rho| (#[trigger] sval(a1.ns@, q, *v)) matches Val::Arr(vs) && vs.len() == n by { lemma_sval_ext(a0, a1, q, *v); let _ = sval(a0.ns@, q, *v); }
            assert(elems_are(*e, r, c, w, a1.ns@, *v, i as int)) by { assert forall|x: Nw| #[trigger] now(*e, x) implies sval(a1.ns@, x.q, *v) == sval(a0.ns@, x.q, *v) by { lemma_sval_ext(a0, a1, x.q, *v); } }
        }
        if !elem_x(e, a, r, c, w, v, i, Ghost(n)) { proof { lemma_ext_trans(a0, a1, *a); } return false; }
        proof {
            lemma_ext_trans(a0, a1, *a);
            assert(elems_are(*e, r, c, w, a0.ns@, *v, i + 1)) by { assert forall|x: Nw| #[trigger] now(*e, x) implies sval(a1.ns@, x.q, *v) == sval(a0.ns@, x.q, *v) by { lemma_sval_ext(a0, a1, x.q, *v); } }
        }
        i += 1;
    }
    true
}

/// The callee's array `(p, n, w)` is the caller's `(p1, n1, w)`: the same place, not written since the last cut.
#[verifier::spinoff_prover]
fn arr_there(e: &Ec, a: &mut Arena, p: usize, n: usize, w: u8, p1: usize, n1: usize) -> (o: bool)
    requires ready(*e, *old(a)), e.b.wf(), old(a).has(p1), old(a).has(n1),
    ensures ready(*e, *final(a)), ext(*old(a), *final(a)), o ==> is_sv(*e, SV::Arr { p, n, w }, old(a).ns@, SV::Arr { p: p1, n: n1, w }),
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(a0); }
    if !steady_x(e, a, p1, n1, w) { return false; }
    if !is_x(e, a, p, p1) { return false; }
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let r = is_x(e, a, n, n1);
    proof {
        lemma_ext_trans(a0, a1, *a);
        if r {
            assert forall|x: Nw| #[trigger] now(*e, x) implies sval(e.b.ns@, x.p, SV::Arr { p, n, w }) == sval(a0.ns@, x.q, SV::Arr { p: p1, n: n1, w }) by {
                lemma_ext_val(a0, a1, x.q, n1);
                let (at, m) = (val(a0.ns@, x.q, p1), val(a0.ns@, x.q, n1));
                assert(val(e.b.ns@, x.p, p) == at && val(e.b.ns@, x.p, n) == m);
                assert forall|i: int| 0 <= i < m implies elem(x.p, at, w, i) == #[trigger] elem(x.q, at, w, i) by {
                    assert(le_bytes(x.s.mem, wrap(at + i * w), w as nat) == le_bytes(x.q.mem, wrap(at + i * w), w as nat));
                }
                assert(Seq::new(m as nat, |i: int| elem(x.p, at, w, i)) =~= Seq::new(m as nat, |i: int| elem(x.q, at, w, i)));
            }
        }
    }
    r
}

#[verifier::spinoff_prover]
proof fn lemma_elems_seq(p: Rho, b: u64, c: u64, w: u8, k: u64, ys: Seq<Val>)
    requires ys.len() == k, forall|j: int| 0 <= j < k ==> #[trigger] ys[j] == Val::Int(le_bytes(p.mem, wrap(b + c + j * w), w as nat) as u128),
    ensures ys == Seq::new(k as nat, |i: int| elem(p, wrap(b + c), w, i)),
{
    hide(wrap);
    hide(le_bytes);
    assert forall|j: int| 0 <= j < k implies #[trigger] ys[j] == elem(p, wrap(b + c), w, j) by {
        crate::tv_bits::lemma_wrap_in(b + c, j * w);
    }
    assert(ys =~= Seq::new(k as nat, |i: int| elem(p, wrap(b + c), w, i)));
}

#[verifier::spinoff_prover]
proof fn lemma_elems(e: Ec, a: Arena, p: usize, n: usize, w: u8, v: SV, r: usize, c: u64, k: u64, x: Nw)
    requires ready(e, a), now(e, x), off_reg(e.b.ns@, p, r, c), n < e.b.ns@.len(), e.b.ns@[n as int] == Node::Const(k), len_is(a.ns@, v, k), elems_are(e, r, c, w, a.ns@, v, k as int),
    ensures sval(e.b.ns@, x.p, SV::Arr { p, n, w }) == sval(a.ns@, x.q, v),
{
    lemma_now(e, a, x);
    let y = sval(a.ns@, x.q, v);
    let at = val(e.b.ns@, x.p, p);
    assert(at == wrap(x.p.vars[V_GPR + r] + c) && x.p.vars[V_GPR + r] == x.s.gpr[r as int]);
    assert(val(e.b.ns@, x.p, n) == k);
    lemma_elems_seq(x.p, x.s.gpr[r as int], c, w, k, y->Arr_0);
}

/// The callee's array `(p, n, w)` has the elements of the caller's `v`.
#[verifier::spinoff_prover]
fn arr_elems(e: &Ec, a: &mut Arena, p: usize, n: usize, w: u8, v: &SV) -> (o: bool)
    requires ready(*e, *old(a)), e.b.wf(), sv_in(old(a).ns@, *v),
    ensures ready(*e, *final(a)), ext(*old(a), *final(a)), o ==> is_sv(*e, SV::Arr { p, n, w }, old(a).ns@, *v),
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(a0); }
    if n >= e.b.ns.len() { return false; }
    let k = match e.b.ns[n] { Node::Const(k) => k, _ => return false };
    match arr_len(a, v) { Some(l) => if l != k { return false; }, None => return false }
    let (r, c) = match reg_off(e.b, p) { Some(x) => x, None => return false };
    let o = elems_x(e, a, r, c, w, v, k);
    proof { if o { assert forall|x: Nw| #[trigger] now(*e, x) implies sval(e.b.ns@, x.p, SV::Arr { p, n, w }) == sval(a0.ns@, x.q, *v) by { lemma_elems(*e, a0, p, n, w, *v, r, c, k, x); } } }
    o
}

/// The callee's array `(p, n, w)` is the caller's `v`.
fn arr_x(e: &Ec, a: &mut Arena, p: usize, n: usize, w: u8, v: &SV) -> (o: bool)
    requires ready(*e, *old(a)), e.b.wf(), sv_in(old(a).ns@, *v),
    ensures ready(*e, *final(a)), ext(*old(a), *final(a)), o ==> is_sv(*e, SV::Arr { p, n, w }, old(a).ns@, *v),
{
    let ghost a0 = *a;
    if let SV::Arr { p: p1, n: n1, w: w1 } = v { if *w1 == w && arr_there(e, a, p, n, w, *p1, *n1) { return true; } } else { proof { lemma_ext_refl(a0); } }
    let ghost a1 = *a;
    proof { if a1 == a0 { lemma_ext_refl(a0); } lemma_sval_ext(a0, a1, rho0(), *v); }
    let o = arr_elems(e, a, p, n, w, v);
    proof {
        lemma_ext_trans(a0, a1, *a);
        if o { assert forall|x: Nw| #[trigger] now(*e, x) implies sval(e.b.ns@, x.p, SV::Arr { p, n, w }) == sval(a0.ns@, x.q, *v) by { lemma_sval_ext(a0, a1, x.q, *v); } }
    }
    o
}

// ---- values ----

proof fn lemma_agg(e: Ec, u: SV, us: Seq<SV>, ns: Seq<Node>, v: SV, vs: Seq<SV>)
    requires
        are_svs(e, us, ns, vs),
        (u matches SV::Tup(x) && x@ == us && (v matches SV::Tup(y) && y@ == vs)) || (u matches SV::Adt(i, x) && x@ == us && (v matches SV::Adt(j, y) && y@ == vs && i == j)),
    ensures is_sv(e, u, ns, v),
{
    assert forall|w: Nw| #[trigger] now(e, w) implies sval(e.b.ns@, w.p, u) == sval(ns, w.q, v) by {
        lemma_sval_agg(e.b.ns@, w.p, u);
        lemma_sval_agg(ns, w.q, v);
        assert forall|k: int| 0 <= k < us.len() implies sval(e.b.ns@, w.p, #[trigger] us[k]) == sval(ns, w.q, vs[k]) by { assert(is_sv(e, us[k], ns, vs[k])); }
        assert(svals(e.b.ns@, w.p, us) =~= svals(ns, w.q, vs));
    }
}

/// The callee's value `u` is the caller's `v`. No update and no choice among `u`'s, and nothing unknown.
#[verifier::spinoff_prover]
pub fn is_sv_x(e: &Ec, a: &mut Arena, u: &SV, v: &SV) -> (o: bool)
    requires ready(*e, *old(a)), e.b.wf(), sv_in(old(a).ns@, *v),
    ensures ready(*e, *final(a)), ext(*old(a), *final(a)), o ==> is_sv(*e, *u, old(a).ns@, *v),
    decreases u, 2nat,
{
    let ghost a0 = *a;
    if let (SV::C(c), false) = (v, matches!(u, SV::Arr { .. } | SV::C(_))) {
        let l = match lift(a, c) { Some(l) => l, None => { proof { lemma_ext_trans(e.a0@, a0, *a); } return false } };
        let ghost a1 = *a;
        proof { lemma_ext_trans(e.a0@, a0, a1); }
        let o = is_sv1(e, a, u, &l);
        proof {
            lemma_ext_trans(a0, a1, *a);
            if o { assert forall|w: Nw| #[trigger] now(*e, w) implies sval(e.b.ns@, w.p, *u) == sval(a0.ns@, w.q, *v) by { assert(sval(a1.ns@, w.q, l) == ctmir::interp_val::cv(*c)); } }
        }
        return o;
    }
    is_sv1(e, a, u, v)
}

fn is_sv1(e: &Ec, a: &mut Arena, u: &SV, v: &SV) -> (o: bool)
    requires ready(*e, *old(a)), e.b.wf(), sv_in(old(a).ns@, *v),
    ensures ready(*e, *final(a)), ext(*old(a), *final(a)), o ==> is_sv(*e, *u, old(a).ns@, *v),
    decreases u, 1nat,
{
    let ghost a0 = *a;
    match (u, v) {
        (SV::Int(i), SV::Int(j)) => is_x(e, a, *i, *j),
        (SV::C(c), SV::C(d)) => ceq(c, d),
        (SV::Shr(x), SV::Shr(y)) => {
            let o = is_sv_x(e, a, x, y);
            proof { if o { assert forall|w: Nw| #[trigger] now(*e, w) implies sval(e.b.ns@, w.p, *u) == sval(a0.ns@, w.q, *v) by { assert(sval(e.b.ns@, w.p, **x) == sval(a0.ns@, w.q, **y)); } } }
            o
        },
        (SV::Wide(l, h), SV::Wide(l1, h1)) => {
            if !is_x(e, a, *l, *l1) { return false; }
            let ghost a1 = *a;
            proof { lemma_ext(a0, a1); }
            let o = is_x(e, a, *h, *h1);
            proof {
                lemma_ext_trans(a0, a1, *a);
                if o { assert forall|w: Nw| #[trigger] now(*e, w) implies sval(e.b.ns@, w.p, *u) == sval(a0.ns@, w.q, *v) by { lemma_ext_val(a0, a1, w.q, *h1); } }
            }
            o
        },
        (SV::Arr { p, n, w }, _) => arr_x(e, a, *p, *n, *w, v),
        (SV::Tup(us), SV::Tup(vs)) => {
            let o = are_svs_x(e, a, us, vs);
            proof { if o { lemma_agg(*e, *u, us@, a0.ns@, *v, vs@); } }
            o
        },
        (SV::Adt(j, us), SV::Adt(k, vs)) => {
            if *j != *k { return false; }
            let o = are_svs_x(e, a, us, vs);
            proof { if o { lemma_agg(*e, *u, us@, a0.ns@, *v, vs@); } }
            o
        },
        _ => false,
    }
}

pub fn are_svs_x(e: &Ec, a: &mut Arena, us: &Vec<SV>, vs: &Vec<SV>) -> (o: bool)
    requires ready(*e, *old(a)), e.b.wf(), svs_in(old(a).ns@, vs@),
    ensures ready(*e, *final(a)), ext(*old(a), *final(a)), o ==> are_svs(*e, us@, old(a).ns@, vs@),
    decreases us, 0nat,
{
    if us.len() != vs.len() { return false; }
    let ghost a0 = *a;
    let mut k: usize = 0;
    while k < us.len()
        invariant
            k <= us@.len() == vs@.len(), ready(*e, *a), ext(a0, *a), a0 == *old(a), a0.wf(), e.b.wf(), svs_in(a0.ns@, vs@), forall|j: int| 0 <= j < k ==> is_sv(*e, #[trigger] us@[j], a0.ns@, vs@[j]),
        decreases us@.len() - k,
    {
        let ghost a1 = *a;
        proof { assert(sv_in(a0.ns@, vs@[k as int])); lemma_sval_ext(a0, a1, rho0(), vs@[k as int]); }
        let o = is_sv_x(e, a, &us[k], &vs[k]);
        proof {
            lemma_ext_trans(a0, a1, *a);
            if o { assert forall|w: Nw| #[trigger] now(*e, w) implies sval(e.b.ns@, w.p, us@[k as int]) == sval(a0.ns@, w.q, vs@[k as int]) by { lemma_sval_ext(a0, a1, w.q, vs@[k as int]); } }
        }
        if !o { return false; }
        k += 1;
    }
    true
}

/// The callee's facts hold.
pub fn facts_x(e: &Ec, a: &mut Arena, fs: &Vec<Fact>) -> (o: bool)
    requires ready(*e, *old(a)), e.b.wf(),
    ensures ready(*e, *final(a)), ext(*old(a), *final(a)), o ==> forall|w: Nw| #[trigger] now(*e, w) ==> facts_ok(e.b.ns@, w.p, fs@),
{
    let ghost a0 = *a;
    let mut k: usize = 0;
    while k < fs.len()
        invariant k <= fs@.len(), ready(*e, *a), ext(a0, *a), a0 == *old(a), a0.wf(), e.b.wf(), forall|w: Nw, j: int| #[trigger] now(*e, w) && 0 <= j < k ==> val(e.b.ns@, w.p, (#[trigger] fs@[j]).t) == fs@[j].v,
        decreases fs@.len() - k,
    {
        let ghost a1 = *a;
        let f = fs[k];
        let r = tr(e, a, f.t, TFUEL);
        let ghost a2 = *a;
        proof { lemma_ext_trans(a0, a1, a2); lemma_facts_ext(e.a0@, a2, e.facts@); }
        let t = match r { Some(t) => t, None => return false };
        let v = match decide(a, e.facts, t) { Some(v) => v, None => return false };
        if v != f.v { return false; }
        proof { assert forall|w: Nw| #[trigger] now(*e, w) implies val(e.b.ns@, w.p, f.t) == f.v by { lemma_now(*e, a2, w); assert(val(e.b.ns@, w.p, f.t) == val(a2.ns@, w.q, t)); } }
        k += 1;
    }
    true
}

} // verus!

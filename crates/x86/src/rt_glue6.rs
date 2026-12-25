//! `Asm::sys6` (docs/x86/runtime.md §6): the runtime's one way into the kernel but `exit`. The function gets the call's number in rdi and six
//! references to its arguments, five in registers and one on the stack; it reads their second words, calls `rt_sys6`, and returns.
//!
//! The walk up to the call is done in a frame moved up by 16 bytes, in which the return address and the seventh argument are two cells of
//! the stack. The wrapper's own proved contract takes over at its entry, and a second walk goes from its return to the function's.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::abi::{ctx_of, sysv_ret};
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::elf::loaded;
#[cfg(verus_keep_ghost)]
use crate::mem_img::{holds, img_ok, lemma_holds};
use crate::mem_img::{holds_x, img_ok_x};
#[cfg(verus_keep_ghost)]
use crate::mem_run::*;
#[cfg(verus_keep_ghost)]
use crate::rt_call::{c_arg, clear_of, entered, held, kern_step, returned, room, sys6_did, sys6_may, KernV};
use crate::rt_call::Val;
#[cfg(verus_keep_ghost)]
use crate::rt_code::sys6_code;
use crate::rt_code::sys6_code_x;
#[cfg(verus_keep_ghost)]
use crate::rt_glue::{at_v, holds_g};
use crate::rt_glue_at::*;
#[cfg(verus_keep_ghost)]
use crate::rt_glue_end::lemma_still_loaded;
#[cfg(verus_keep_ghost)]
use crate::rt_more::*;
#[cfg(verus_keep_ghost)]
use crate::rt_sys::*;
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::env_ok;
use crate::step::Env;
#[cfg(verus_keep_ghost)]
use crate::sys::*;
use crate::tv_glue::*;
use crate::tv_mem::*;
#[cfg(verus_keep_ghost)]
use crate::tv_rom::{grown, lemma_roms};
use crate::tv_step_opnd::{resolve, FUEL};
use crate::tv_step_ro::off_base;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

// ---- what the caller passes ----

/// The word at `p`.
pub open spec fn word_at(s: MState, p: int) -> u64 { le_bytes(s.mem, wrap(p), 8) as u64 }

/// The `k`-th argument of the system call, the number first: the word behind the tag of the `k`-th value referred to.
pub open spec fn pay(s: MState, k: int) -> u64 { if k == 0 { c_arg(s, 0) } else { word_at(s, c_arg(s, k) + 8) } }

/// A byte of the function's frame: its own 16 below `rsp`, the return address and the seventh argument.
pub open spec fn framed(s: MState, a: u64) -> bool { s.gpr[4] - 16 <= a < s.gpr[4] + 16 }

/// The ABI's entry with that frame, which is the caller's to give; above it is more of the caller's.
pub open spec fn frame_ok(s: MState) -> bool {
    &&& abi_in(s) && 16 <= s.gpr[4] && s.gpr[4] + 24 <= u64::MAX
    &&& forall|a: u64| framed(s, a) ==> #[trigger] s.mem.dom().contains(a) && s.wr.contains(a)
    &&& forall|a: u64| s.gpr[4] + 16 <= a < s.gpr[4] + 24 ==> #[trigger] s.mem.dom().contains(a)
}

/// The function is entered in `s` with the arguments `a`: `nr`, and references to values of two words, a tag and the number or address. What
/// Rust gives: the values and the slices are not in the callee's frame, and an `&mut` slice meets no other.
pub open spec fn passed(s: MState, a: Seq<Val>) -> bool {
    &&& a.len() == 7
    &&& forall|k: int| 1 <= k < 7 ==> #[trigger] c_arg(s, k) + 16 <= 0x1_0000_0000_0000_0000
    &&& forall|k: int, x: u64| 1 <= k < 7 && #[trigger] c_arg(s, k) <= x < c_arg(s, k) + 16 ==> #[trigger] s.mem.dom().contains(x) && !framed(s, x)
    &&& forall|k: int| 0 <= k < 7 ==> held(s, pay(s, k), #[trigger] a[k]) && clear_of(pay(s, k) as int, room(a[k]) as int, s.gpr[4] - 16, 32)
    &&& forall|j: int, k: int| 0 <= j < 7 && 0 <= k < 7 && j != k && #[trigger] a[j] is Out ==>
        clear_of(pay(s, j) as int, room(a[j]) as int, pay(s, k) as int, room(#[trigger] a[k]) as int)
}

// ---- what may leak ----

/// What is public of a call: the load base, `rsp`, and the references with the tags behind them. The kernel's arguments leak in `sys6_leak`.
pub ghost struct Pub6 { pub base: u64, pub rsp: u64, pub at: Seq<u64>, pub tag: Seq<u64> }

pub open spec fn pub6(base: u64, s: MState) -> Pub6 {
    Pub6 { base, rsp: s.gpr[4], at: Seq::new(6, |j: int| c_arg(s, j + 1)), tag: Seq::new(6, |j: int| word_at(s, c_arg(s, j + 1) as int)) }
}

/// The registers the references are in; the seventh is put in r11 (`q6`).
pub open spec fn ref_reg(j: int) -> int { if j == 0 { 6 } else if j == 1 { 2 } else if j == 2 { 1 } else if j == 3 { 8 } else if j == 4 { 9 } else { 11 } }

/// `q` gives the public part these values.
pub open spec fn fits6(q: Rho, v: Pub6) -> bool {
    &&& q.vars.len() >= V_CUT && q.vars[0] == v.base && q.vars[3] == wrap(v.rsp + 16)
    &&& forall|j: int| 0 <= j < 6 ==> q.vars[V_GPR + ref_reg(j)] == #[trigger] v.at[j]
    &&& forall|j: int| 0 <= j < 6 ==> le_bytes(q.mem, v.at[j], 8) as u64 == #[trigger] v.tag[j]
}

/// The term is a function of the public part.
pub open spec fn pub_t(ns: Seq<Node>, t: usize) -> bool {
    forall|q: Rho, q2: Rho, v: Pub6| #[trigger] fits6(q, v) && #[trigger] fits6(q2, v) ==> val(ns, q, t) == val(ns, q2, t)
}

fn ref_var(k: usize) -> (r: bool)
    ensures r ==> exists|j: int| 0 <= j < 6 && k == V_GPR + #[trigger] ref_reg(j),
{
    let r = k == V_GPR + 6 || k == V_GPR + 2 || k == V_GPR + 1 || k == V_GPR + 8 || k == V_GPR + 9 || k == V_GPR + 11;
    proof {
        let w = if k == V_GPR + 6 { 0int } else if k == V_GPR + 2 { 1 } else if k == V_GPR + 1 { 2 } else if k == V_GPR + 8 { 3 } else if k == V_GPR + 9 { 4 } else { 5 };
        assert(r ==> 0 <= w < 6 && k == V_GPR + ref_reg(w));
    }
    r
}

pub fn pub_x(a: &Arena, t: usize, fuel: u8) -> (r: bool)
    requires a.wf(),
    ensures r ==> t < a.ns@.len() && pub_t(a.ns@, t),
    decreases fuel,
{
    if fuel == 0 || t >= a.ns.len() { return false; }
    let ghost ns = a.ns@;
    proof { assert(node_ok(ns[t as int], t as int)); }
    match a.ns[t] {
        Node::Var(k) => {
            let r = k == V_BASE || k == V_RSP || ref_var(k);
            proof {
                if r {
                    assert forall|q: Rho, q2: Rho, v: Pub6| #[trigger] fits6(q, v) && #[trigger] fits6(q2, v) implies val(ns, q, t) == val(ns, q2, t) by {
                        if k != V_BASE && k != V_RSP { let j = choose|j: int| 0 <= j < 6 && k == V_GPR + #[trigger] ref_reg(j); assert(q.vars[V_GPR + ref_reg(j)] == v.at[j]); }
                    }
                }
            }
            r
        },
        Node::Const(_) => true,
        Node::Bin(_, x, y) => pub_x(a, x, fuel - 1) && pub_x(a, y, fuel - 1),
        Node::Low(_, x) => pub_x(a, x, fuel - 1),
        Node::Can(_, _, _) | Node::Live(_, _) => false,
        Node::Load(n, x) => {
            if n != 8 { return false; }
            match a.ns[x] {
                Node::Var(k) => {
                    let r = ref_var(k);
                    proof {
                        if r {
                            assert forall|q: Rho, q2: Rho, v: Pub6| #[trigger] fits6(q, v) && #[trigger] fits6(q2, v) implies val(ns, q, t) == val(ns, q2, t) by {
                                let j = choose|j: int| 0 <= j < 6 && k == V_GPR + #[trigger] ref_reg(j);
                                assert(val(ns, q, x) == v.at[j] && val(ns, q2, x) == v.at[j]);
                                assert(le_bytes(q.mem, v.at[j], 8) as u64 == v.tag[j] && le_bytes(q2.mem, v.at[j], 8) as u64 == v.tag[j]);
                            }
                        }
                    }
                    r
                },
                _ => false,
            }
        },
    }
}

pub open spec fn pub_l(ns: Seq<Node>, l: SL) -> bool {
    match l { SL::Pc(_) => true, SL::Rd(a, _) | SL::Wr(a, _) => pub_t(ns, a), SL::Vt(v) => forall|i: int| 0 <= i < v@.len() ==> pub_t(ns, #[trigger] v@[i]) }
}

pub open spec fn pub_w(ns: Seq<Node>, w: Way) -> bool {
    (forall|i: int| 0 <= i < w.ls@.len() ==> pub_l(ns, #[trigger] w.ls@[i])) && forall|i: int| 0 <= i < w.facts@.len() ==> pub_t(ns, (#[trigger] w.facts@[i]).t)
}

fn pub_ids(a: &Arena, v: &Vec<usize>) -> (r: bool)
    requires a.wf(),
    ensures r ==> forall|i: int| 0 <= i < v@.len() ==> pub_t(a.ns@, #[trigger] v@[i]),
{
    let mut k: usize = 0;
    while k < v.len()
        invariant k <= v@.len(), a.wf(), forall|i: int| 0 <= i < k ==> pub_t(a.ns@, #[trigger] v@[i]),
        decreases v@.len() - k,
    {
        if !pub_x(a, v[k], 32) { return false; }
        k += 1;
    }
    true
}

fn pub_w_x(a: &Arena, w: &Way) -> (r: bool)
    requires a.wf(),
    ensures r ==> pub_w(a.ns@, *w),
{
    hide(pub_t);
    let mut k: usize = 0;
    while k < w.ls.len()
        invariant k <= w.ls@.len(), a.wf(), forall|i: int| 0 <= i < k ==> pub_l(a.ns@, #[trigger] w.ls@[i]),
        decreases w.ls@.len() - k,
    {
        let ok = match &w.ls[k] { SL::Pc(_) => true, SL::Rd(t, _) | SL::Wr(t, _) => pub_x(a, *t, 32), SL::Vt(v) => pub_ids(a, v) };
        if !ok { return false; }
        k += 1;
    }
    let mut k: usize = 0;
    while k < w.facts.len()
        invariant k <= w.facts@.len(), a.wf(), forall|i: int| 0 <= i < k ==> pub_t(a.ns@, (#[trigger] w.facts@[i]).t),
        decreases w.facts@.len() - k,
    {
        if !pub_x(a, w.facts[k].t, 32) { return false; }
        k += 1;
    }
    true
}

/// The two ways are not both open: a fact of one contradicts one of the other.
pub open spec fn exclude(x: Way, y: Way) -> bool {
    exists|i: int, j: int| 0 <= i < x.facts@.len() && 0 <= j < y.facts@.len() && (#[trigger] x.facts@[i]).t == (#[trigger] y.facts@[j]).t && x.facts@[i].v != y.facts@[j].v
}

fn exclude_x(x: &Way, y: &Way) -> (r: bool)
    ensures r ==> exclude(*x, *y),
{
    let mut i: usize = 0;
    while i < x.facts.len()
        decreases x.facts@.len() - i,
    {
        let mut j: usize = 0;
        while j < y.facts.len()
            invariant i < x.facts@.len(),
            decreases y.facts@.len() - j,
        {
            if x.facts[i].t == y.facts[j].t && x.facts[i].v != y.facts[j].v {
                proof { assert(x.facts@[i as int].t == y.facts@[j as int].t); }
                return true;
            }
            j += 1;
        }
        i += 1;
    }
    false
}

/// With these public values the function takes this way, and leaks `tr` on it.
pub open spec fn sees(ns: Seq<Node>, ws: Seq<Way>, v: Pub6, tr: Seq<Leak>) -> bool { exists|q: Rho, k: int| #[trigger] sees_by(ns, ws, v, tr, q, k) }

pub open spec fn sees_by(ns: Seq<Node>, ws: Seq<Way>, v: Pub6, tr: Seq<Leak>, q: Rho, k: int) -> bool {
    fits6(q, v) && 0 <= k < ws.len() && facts_ok(ns, q, ws[k].facts@) && tr == sl_vals(ns, q, ws[k].ls@)
}

/// The leaks up to the call, as a function of what is public.
pub open spec fn seen(ns: Seq<Node>, ws: Seq<Way>, v: Pub6) -> Seq<Leak> { choose|tr: Seq<Leak>| sees(ns, ws, v, tr) }

pub open spec fn told_apart(ns: Seq<Node>, ws: Seq<Way>) -> bool {
    (forall|k: int| 0 <= k < ws.len() ==> pub_w(ns, #[trigger] ws[k])) && forall|i: int, j: int| 0 <= i < j < ws.len() ==> exclude(#[trigger] ws[i], #[trigger] ws[j])
}

#[verifier::spinoff_prover]
proof fn lemma_one_way(ns: Seq<Node>, ws: Seq<Way>, v: Pub6, t1: Seq<Leak>, q1: Rho, k1: int, t2: Seq<Leak>, q2: Rho, k2: int)
    requires told_apart(ns, ws), sees_by(ns, ws, v, t1, q1, k1), sees_by(ns, ws, v, t2, q2, k2),
    ensures t1 == t2,
{
    hide(fits6);
    assert(pub_w(ns, ws[k1]) && pub_w(ns, ws[k2]));
    if k1 != k2 {
        let (i, j) = if k1 < k2 { (k1, k2) } else { (k2, k1) };
        assert(exclude(ws[i], ws[j]));
        let (x, y) = choose|x: int, y: int| 0 <= x < ws[i].facts@.len() && 0 <= y < ws[j].facts@.len() && (#[trigger] ws[i].facts@[x]).t == (#[trigger] ws[j].facts@[y]).t
            && ws[i].facts@[x].v != ws[j].facts@[y].v;
        assert(pub_t(ns, ws[i].facts@[x].t));
        assert(val(ns, q1, ws[i].facts@[x].t) == val(ns, q2, ws[i].facts@[x].t));
        assert(false);
    }
    let ls = ws[k1].ls@;
    assert forall|i: int| 0 <= i < ls.len() implies sl_val(ns, q1, ls[i]) == sl_val(ns, q2, ls[i]) by {
        assert(pub_l(ns, ls[i]));
        assert(q1.vars[0] == q2.vars[0]) by { reveal(fits6); }
        if let SL::Vt(x) = ls[i] {
            assert forall|j: int| 0 <= j < x@.len() implies val(ns, q1, x@[j]) == val(ns, q2, x@[j]) by { assert(pub_t(ns, x@[j])); }
            assert(sl_val(ns, q1, ls[i])->Vt_0 =~= sl_val(ns, q2, ls[i])->Vt_0);
        }
    }
    assert(t1 =~= t2);
}

#[verifier::spinoff_prover]
proof fn lemma_seen(ns: Seq<Node>, ws: Seq<Way>, v: Pub6, tr: Seq<Leak>, q: Rho, k: int)
    requires told_apart(ns, ws), sees_by(ns, ws, v, tr, q, k),
    ensures seen(ns, ws, v) == tr,
{
    hide(told_apart);
    assert(sees(ns, ws, v, tr));
    let t2 = seen(ns, ws, v);
    assert(sees(ns, ws, v, t2));
    let (q2, k2) = choose|q2: Rho, k2: int| #[trigger] sees_by(ns, ws, v, t2, q2, k2);
    lemma_one_way(ns, ws, v, tr, q, k, t2, q2, k2);
}

// ---- the way to the call ----

/// `t` is the word 8 behind variable `v`.
pub open spec fn pay_t(ns: Seq<Node>, t: usize, v: usize) -> bool {
    t < ns.len() && forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(ns, q, t) == le_bytes(q.mem, wrap(q.vars[v as int] + 8), 8) as u64
}

fn pay_x(a: &Arena, t: usize, v: usize) -> (r: bool)
    requires a.wf(), v < V_CUT,
    ensures r ==> pay_t(a.ns@, t, v),
{
    if t >= a.ns.len() { return false; }
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    match a.ns[t] {
        Node::Load(8, x) => {
            proof { assert(node_ok(a.ns@[x as int], x as int)); }
            match a.ns[x] {
                Node::Bin(Op::Add, y, c) => {
                    let r = is_var(a, y, v) && as_const(a, c) == Some(8);
                    proof {
                        if r {
                            lemma_node_bin(*a, x, Op::Add, y, c);
                            lemma_node_const(*a, c, 8);
                            assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(a.ns@, q, t) == le_bytes(q.mem, wrap(q.vars[v as int] + 8), 8) as u64 by {
                                assert(val(a.ns@, q, y) == q.vars[v as int]);
                                assert(val(a.ns@, q, x) == wrap(q.vars[v as int] + 8));
                            }
                        }
                    }
                    r
                },
                _ => false,
            }
        },
        _ => false,
    }
}

/// The stack cell of 8 bytes at `off`.
pub open spec fn cell(m: MS, off: u64, i: int) -> bool { 0 <= i < m.stk@.len() && m.stk@[i].off == off && m.stk@[i].n == 8 }

fn cell_x(m: &MS, off: u64) -> (r: Option<usize>)
    ensures r matches Some(i) ==> cell(*m, off, i as int),
{
    let mut k: usize = 0;
    while k < m.stk.len()
        decreases m.stk@.len() - k,
    {
        if m.stk[k].off == off && m.stk[k].n == 8 { return Some(k); }
        k += 1;
    }
    None
}

/// The variable that is the function's return address.
pub const V_BACK: usize = V_CUT + 1;

/// The offsets are below `rsp + 16`: the return address at 16, the seventh argument of the call at 24, the call's own return address, `back`, at 32.
pub open spec fn to_way(ns: Seq<Node>, w: Way, to: u64, back: u64) -> bool {
    let g = w.m.g@;
    &&& !w.ret && w.m.pc == to && w.m.log@.len() == 0 && g.len() == 16 && kept(ns, g)
    &&& at_v(ns, g, 7, (V_GPR + 7) as usize)
    &&& pay_t(ns, g[6], (V_GPR + 6) as usize) && pay_t(ns, g[2], (V_GPR + 2) as usize) && pay_t(ns, g[1], (V_GPR + 1) as usize)
    &&& pay_t(ns, g[8], (V_GPR + 8) as usize) && pay_t(ns, g[9], (V_GPR + 9) as usize)
    &&& g[4] < ns.len() && forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(ns, q, g[4]) == wrap(q.vars[3] - 32)
    &&& exists|i: int| #[trigger] cell(w.m, 16, i) && w.m.stk@[i].t < ns.len() && ns[w.m.stk@[i].t as int] == Node::Var(V_BACK)
    &&& exists|i: int| #[trigger] cell(w.m, 24, i) && pay_t(ns, w.m.stk@[i].t, (V_GPR + 11) as usize)
    &&& exists|i: int| #[trigger] cell(w.m, 32, i) && forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(ns, q, w.m.stk@[i].t) == wrap(q.vars[0] + back)
}

/// Where the call returns to, if the way is one.
fn to_way_x(a: &Arena, w: &Way, to: u64) -> (r: Option<u64>)
    requires a.wf(), w.m.g@.len() == 16,
    ensures r matches Some(back) ==> to_way(a.ns@, *w, to, back),
{
    hide(kept);
    hide(pay_t);
    let m = &w.m;
    if w.ret || m.pc != to || m.log.len() != 0 || !kept_x(a, m) || !is_var(a, m.g[7], V_GPR + 7) { return None; }
    if !pay_x(a, m.g[6], V_GPR + 6) || !pay_x(a, m.g[2], V_GPR + 2) || !pay_x(a, m.g[1], V_GPR + 1) || !pay_x(a, m.g[8], V_GPR + 8) || !pay_x(a, m.g[9], V_GPR + 9) { return None; }
    if m.g[4] >= a.ns.len() { return None; }
    match resolve(a, m.g[4]) { Some(c) => if c != 0u64.wrapping_sub(32) { return None; }, None => return None }
    let i = match cell_x(m, 16) { Some(i) => i, None => return None };
    if !is_var(a, m.stk[i].t, V_BACK) { return None; }
    let j = match cell_x(m, 24) { Some(j) => j, None => return None };
    if !pay_x(a, m.stk[j].t, V_GPR + 11) { return None; }
    let k = match cell_x(m, 32) { Some(k) => k, None => return None };
    if m.stk[k].t >= a.ns.len() { return None; }
    let back = match off_base(a, m.stk[k].t) { Some(b) => b, None => return None };
    proof {
        assert(cell(*m, 16, i as int) && cell(*m, 24, j as int) && cell(*m, 32, k as int));
        assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(a.ns@, q, m.g@[4]) == wrap(q.vars[3] - 32) by {}
    }
    Some(back)
}

/// The moved frame: `rsp` 16 higher, 32 bytes of stack, the references as the layout's pointers.
pub open spec fn lay6(lay: Layout, s: MState) -> Layout {
    Layout { rsp: (s.gpr[4] + 16) as u64, stk: 32, ret: word_at(s, s.gpr[4] + 16), ptrs: Seq::new(6, |j: int| seq![c_arg(s, j + 1)]), args: seq![], ..lay }
}

/// The entry state with the seventh argument in r11. Memory is the machine's.
pub open spec fn s6(s: MState) -> MState { MState { gpr: s.gpr.update(11, c_arg(s, 6)), ..s } }

pub open spec fn q6(gs: Seq<Rg>, lay: Layout, s: MState) -> Rho { vq(gs, lay6(lay, s), s6(s), seq![s.gpr[11], lay.ret]) }

pub open spec fn rgs6() -> Seq<Rg> { Seq::new(6, |j: int| Rg { arg: j as usize, p: ref_reg(j) as usize, len: RLen::Fix(2), w: 8, x: false }) }

fn rgs6_x() -> (r: Vec<Rg>)
    ensures r@ == rgs6(),
{
    let mut v: Vec<Rg> = Vec::new();
    v.push(Rg { arg: 0, p: 6, len: RLen::Fix(2), w: 8, x: false });
    v.push(Rg { arg: 1, p: 2, len: RLen::Fix(2), w: 8, x: false });
    v.push(Rg { arg: 2, p: 1, len: RLen::Fix(2), w: 8, x: false });
    v.push(Rg { arg: 3, p: 8, len: RLen::Fix(2), w: 8, x: false });
    v.push(Rg { arg: 4, p: 9, len: RLen::Fix(2), w: 8, x: false });
    v.push(Rg { arg: 5, p: 11, len: RLen::Fix(2), w: 8, x: false });
    proof { assert(v@ =~= rgs6()); }
    v
}

/// The values referred to are mapped and off the frame.
#[verifier::spinoff_prover]
proof fn lemma_ref(s: MState, a: Seq<Val>, k: int, x: u64)
    requires passed(s, a), 1 <= k < 7, c_arg(s, k) <= x < c_arg(s, k) + 16,
    ensures s.mem.dom().contains(x), !framed(s, x),
{
    hide(c_arg);
    hide(held);
    hide(pay);
    assert(s.mem.dom().contains(x));
}

proof fn lemma_rgs6(lay: Layout, s: MState, a: Seq<Val>)
    requires frame_ok(s), passed(s, a),
    ensures rgs_ok(rgs6(), lay6(lay, s), s6(s)),
{
    hide(le_bytes);
    let (l, t, gs) = (lay6(lay, s), s6(s), rgs6());
    assert forall|j: int| 0 <= j < 6 implies t.gpr[ref_reg(j)] == #[trigger] c_arg(s, j + 1) by {}
    assert forall|j: int| 0 <= j < gs.len() implies rg_ok(#[trigger] gs[j], l, t) by {
        assert(l.ptrs[j][0] == c_arg(s, j + 1));
        assert forall|x: u64| #[trigger] rg_has(gs[j], t, x) implies t.mem.dom().contains(x) && !own(l, x) by {
            assert(t.gpr[ref_reg(j)] == c_arg(s, j + 1));
            assert(c_arg(s, j + 1) <= x < c_arg(s, j + 1) + 16);
            lemma_ref(s, a, j + 1, x);
        }
        assert(c_arg(s, j + 1) + 16 <= 0x1_0000_0000_0000_0000)
    }
}

/// The first state of the walk.
pub open spec fn m6(ns: Seq<Node>, m: MS, pc: u64) -> bool {
    let g = m.g@;
    &&& g.len() == 16 && forall|i: int| 0 <= i < 16 ==> (#[trigger] g[i]) < ns.len()
    &&& forall|i: int| 0 <= i < 16 && i != 4 && i != 11 ==> ns[#[trigger] g[i] as int] == Node::Var(reg_v(i))
    &&& ns[g[11] as int] == Node::Var(V_CUT)
    &&& forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(ns, q, g[4]) == wrap(q.vars[3] - 16)
    &&& m.fl == (SFl { cf: None, zf: None, sf: None, of: None, lt: None }) && m.log@.len() == 0 && m.x@.len() == 0 && m.pc == pc
    &&& m.stk@.len() == 2 && m.stk@[0].off == 16 && m.stk@[0].n == 8 && m.stk@[1].off == 8 && m.stk@[1].n == 8
    &&& m.stk@[0].t < ns.len() && ns[m.stk@[0].t as int] == Node::Var(V_BACK)
    &&& m.stk@[1].t < ns.len() && ns[m.stk@[1].t as int] == Node::Var((V_GPR + 11) as usize)
}

fn enter6_x(sym: u64) -> (r: (Arena, MS))
    ensures r.0.wf(), m6(r.0.ns@, r.1, sym), ms_in(r.0.ns@, 32, r.1),
{
    hide(op_val);
    let mut a = Arena { ns: Vec::new() };
    let mut g = regs_x(&mut a);
    let ghost (g0, a0) = (g@, a);
    let b = intern(&mut a, Node::Var(V_RSP));
    let ghost a1 = a;
    let sp = bin_c(&mut a, Op::Add, b, 0u64.wrapping_sub(16), FUEL);
    let ghost a2 = a;
    let r11 = intern(&mut a, Node::Var(V_CUT));
    let ghost a3 = a;
    let ra = intern(&mut a, Node::Var(V_BACK));
    let ghost a4 = a;
    let p7 = intern(&mut a, Node::Var(V_GPR + 11));
    g.set(4, sp);
    g.set(11, r11);
    let mut stk: Vec<Slot> = Vec::new();
    stk.push(Slot { off: 16, n: 8, t: ra });
    stk.push(Slot { off: 8, n: 8, t: p7 });
    let m = MS { g, fl: SFl { cf: None, zf: None, sf: None, of: None, lt: None }, stk, pc: sym, log: Vec::new(), x: Vec::new(), hs: Vec::new() };
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, a3);
        lemma_ext_trans(a0, a3, a4);
        lemma_ext_trans(a0, a4, a);
        lemma_ext_trans(a3, a4, a);
        lemma_ext_trans(a2, a3, a);
        lemma_ext(a2, a);
        assert forall|i: int| 0 <= i < 16 implies (#[trigger] m.g@[i]) < a.ns@.len() by { assert(g0[i] < a0.ns@.len()); }
        assert forall|i: int| 0 <= i < 16 && i != 4 && i != 11 implies a.ns@[#[trigger] m.g@[i] as int] == Node::Var(reg_v(i)) by { assert(m.g@[i] == g0[i]); assert(a0.ns@[g0[i] as int] == a.ns@[g0[i] as int]); }
        assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(a.ns@, q, m.g@[4]) == wrap(q.vars[3] - 16) by {
            reveal(op_val);
            assert(val(a2.ns@, q, sp) == val(a.ns@, q, sp));
            assert(val(a1.ns@, q, b) == q.vars[3]);
        }
    }
    (a, m)
}

/// **At the entry** the walk's first state describes the machine, in the moved frame.
#[verifier::spinoff_prover]
proof fn lemma_here6(img: Image, g: Gl, e: Env, lay: Layout, s: MState, a: Seq<Val>, ns: Seq<Node>, m: MS)
    requires
        enters(img, g.sym, lay, s), frame_ok(s), passed(s, a), holds(img, g.sym, g.code@), grown(img, rgs6(), g.gs@), g.up == 16, g.stk == 32, m6(ns, m, g.sym),
    ensures here(g, fix_of(img, g, e, lay, s), ns, q6(g.gs@, lay, s), lay6(lay, s), s6(s), seq![], m, seq![], s, s, 0), s.rip == lay.base + g.sym,
{
    hide(loaded);
    hide(holds);
    hide(le_bytes);
    hide(passed);
    let z = fix_of(img, g, e, lay, s);
    let (l, t) = (lay6(lay, s), s6(s));
    let q = q6(g.gs@, lay, s);
    assert(loaded(img, lay.base, t)) by { reveal(loaded); }
    lemma_holds(img, g.sym, z, lay.base, s);
    lemma_rgs6(lay, s, a);
    reveal(grown);
    lemma_roms(img, rgs6(), g.gs@, l, t);
    assert forall|i: int| 0 <= i < 16 implies #[trigger] q.vars[V_GPR + i] == t.gpr[i] by {}
    assert(q.vars[V_CUT as int] == s.gpr[11] && q.vars[V_BACK as int] == lay.ret);
    assert(pinv(q, l, t));
    assert(writable(t, (l.rsp - l.stk) as u64, l.stk as nat)) by {
        assert forall|k: int| 0 <= k < l.stk implies t.wr.contains(#[trigger] wrap((l.rsp - l.stk) as u64 + k)) by {
            let x = (s.gpr[4] - 16 + k) as u64;
            assert(wrap((l.rsp - l.stk) as u64 + k) == x);
            assert(framed(s, x));
            assert(s.mem.dom().contains(x));
        }
    }
    assert forall|x: u64| l.rsp - l.stk <= x < l.rsp + 8 implies #[trigger] t.mem.dom().contains(x) by { assert(framed(s, x) || s.gpr[4] + 16 <= x < s.gpr[4] + 24); }
    assert(l.ret == le_bytes(t.mem, l.rsp, 8)) by { lemma_le_max(s.mem, l.rsp); }
    assert(mem_rel(l, t, s));
    assert(lmem(ns, q, m.log@) == s.mem);
    assert forall|i: int| 0 <= i < 16 implies s.gpr[i] == val(ns, q, #[trigger] m.g@[i]) by {
        if i != 4 && i != 11 { assert(ns[m.g@[i] as int] == Node::Var(reg_v(i))); assert(q.vars[V_GPR + i] == t.gpr[i]); }
    }
    assert(q.vars[V_GPR + 11] == t.gpr[11]);
    assert(wrap(s.gpr[4] + 8) == s.gpr[4] + 8);
    lemma_le_max(s.mem, wrap(s.gpr[4] + 8));
    assert forall|i: int| 0 <= i < m.stk@.len() implies le_bytes(s.mem, (l.rsp - (#[trigger] m.stk@[i]).off) as u64, m.stk@[i].n as nat) == val(ns, q, m.stk@[i].t) by { assert(i == 0 || i == 1); }
    assert(mrel(ns, q, l, t, m, s));
    lemma_goes_refl(z, s);
    assert(sl_vals(ns, q, seq![]) =~= seq![]);
}

pub open spec fn walk6(img: Image, to: u64, back: u64, g: Gl, n0: Seq<Node>, m: MS, n1: Seq<Node>, ws: Seq<Way>) -> bool {
    &&& holds(img, g.sym, g.code@) && grown(img, rgs6(), g.gs@) && g.up == 16 && g.stk == 32 && m6(n0, m, g.sym) && walked(g, n0, seq![], m, seq![], n1, ws)
    &&& told_apart(n1, ws) && forall|k: int| 0 <= k < ws.len() ==> to_way(n1, #[trigger] ws[k], to, back)
}

/// `u` is `s` but for registers, flags and the frame.
pub open spec fn off_frame(s: MState, u: MState, v: MState) -> bool {
    u.mem.dom() == v.mem.dom() && u.wr == v.wr && forall|x: u64| !framed(s, x) ==> #[trigger] u.mem[x] == v.mem[x]
}

/// The state in which `rt_sys6` is entered from `s`.
pub open spec fn at6(img: Image, to: u64, back: u64, lay: Layout, s: MState, u: MState) -> bool {
    &&& loaded(img, lay.base, u) && state_ok(u) && !u.df && off_frame(s, u, s)
    &&& u.rip == wrap(lay.base + to) && u.gpr[4] == s.gpr[4] - 16
    &&& u.gpr[3] == s.gpr[3] && u.gpr[5] == s.gpr[5] && forall|i: int| 12 <= i < 16 ==> #[trigger] u.gpr[i] == s.gpr[i]
    &&& forall|k: int| 0 <= k < 7 ==> #[trigger] c_arg(u, k) == pay(s, k)
    &&& word_at(u, u.gpr[4] as int) == wrap(lay.base + back) && word_at(u, s.gpr[4] as int) == lay.ret
}

/// Off the frame nothing changes.
#[verifier::spinoff_prover]
proof fn lemma_unframed(gs: Seq<Rg>, lay: Layout, s: MState, ns: Seq<Node>, m: MS, u: MState)
    requires frame_ok(s), lay.rsp == s.gpr[4], mrel(ns, q6(gs, lay, s), lay6(lay, s), s6(s), m, u), m.log@.len() == 0,
    ensures forall|x: u64| !framed(s, x) ==> #[trigger] u.mem[x] == s.mem[x],
{
    hide(le_bytes);
    let l = lay6(lay, s);
    assert forall|x: u64| !framed(s, x) implies #[trigger] u.mem[x] == s.mem[x] by { assert(!own(l, x)); }
}

#[verifier::spinoff_prover]
proof fn lemma_way6(img: Image, to: u64, back: u64, lay: Layout, s: MState, a: Seq<Val>, gs: Seq<Rg>, ns: Seq<Node>, w: Way, u: MState)
    requires
        frame_ok(s), passed(s, a), loaded(img, lay.base, s), to_way(ns, w, to, back), lay.rsp == s.gpr[4],
        mrel(ns, q6(gs, lay, s), lay6(lay, s), s6(s), w.m, u), at_pc(lay6(lay, s), w.m.pc, u),
    ensures at6(img, to, back, lay, s, u),
{
    hide(loaded);
    hide(le_bytes);
    hide(passed);
    hide(frame_ok);
    let (l, t) = (lay6(lay, s), s6(s));
    let q = q6(gs, lay, s);
    let g = w.m.g@;
    let r = s.gpr[4];
    assert(16 <= r && r + 24 <= u64::MAX && s.gpr.len() == 16) by { reveal(frame_ok); }
    assert forall|i: int| 0 <= i < 16 implies #[trigger] q.vars[V_GPR + i] == t.gpr[i] by {}
    assert(q.vars[V_BACK as int] == lay.ret && q.vars[0] == lay.base && q.vars[3] == r + 16);
    assert forall|i: int| 0 <= i < 16 implies u.gpr[i] == val(ns, q, #[trigger] g[i]) by {}
    assert(u.gpr[4] == r - 16) by { let _ = g[4]; }
    assert forall|i: int| i == 3 || i == 5 || 12 <= i < 16 implies u.gpr[i] == s.gpr[i] by { let _ = g[i]; assert(q.vars[V_GPR + i] == t.gpr[i]); }
    let (i, j, k) = (choose|i: int| #[trigger] cell(w.m, 16, i) && w.m.stk@[i].t < ns.len() && ns[w.m.stk@[i].t as int] == Node::Var(V_BACK),
        choose|i: int| #[trigger] cell(w.m, 24, i) && pay_t(ns, w.m.stk@[i].t, (V_GPR + 11) as usize),
        choose|i: int| #[trigger] cell(w.m, 32, i) && forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(ns, q, w.m.stk@[i].t) == wrap(q.vars[0] + back));
    assert(le_bytes(u.mem, r, 8) == lay.ret) by { assert((l.rsp - w.m.stk@[i].off) as u64 == r); }
    assert(le_bytes(u.mem, (r - 8) as u64, 8) == val(ns, q, w.m.stk@[j].t)) by { assert((l.rsp - w.m.stk@[j].off) as u64 == r - 8); }
    assert(le_bytes(u.mem, (r - 16) as u64, 8) == wrap(lay.base + back)) by { assert((l.rsp - w.m.stk@[k].off) as u64 == r - 16); }
    assert(wrap(u.gpr[4] + 8) == r - 8 && wrap(r as int) == r && wrap(r - 16) == r - 16);
    assert forall|k: int| 0 <= k < 7 implies #[trigger] c_arg(u, k) == pay(s, k) by {
        let _ = (g[7], g[6], g[2], g[1], g[8], g[9]);
        assert(q.vars[V_GPR + 7] == t.gpr[7] && q.vars[V_GPR + 6] == t.gpr[6] && q.vars[V_GPR + 2] == t.gpr[2] && q.vars[V_GPR + 1] == t.gpr[1]
            && q.vars[V_GPR + 8] == t.gpr[8] && q.vars[V_GPR + 9] == t.gpr[9] && q.vars[V_GPR + 11] == t.gpr[11]);
        assert(t.gpr[11] == c_arg(s, 6));
    }
    lemma_unframed(gs, lay, s, ns, w.m, u);
    assert forall|x: u64| !s.wr.contains(x) implies #[trigger] u.mem[x] == s.mem[x] by { reveal(frame_ok); if framed(s, x) { assert(s.mem.dom().contains(x)); } }
    lemma_still_loaded(img, lay.base, s, u);
}

/// The run up to `rt_sys6`, and its leaks.
#[verifier::spinoff_prover]
proof fn lemma_to6(img: Image, to: u64, back: u64, g: Gl, n0: Seq<Node>, m: MS, n1: Seq<Node>, ws: Seq<Way>, e: Env, lay: Layout, s: MState, a: Seq<Val>) -> (r: (MState, nat))
    requires walk6(img, to, back, g, n0, m, n1, ws), enters(img, g.sym, lay, s), frame_ok(s), passed(s, a),
    ensures goes(fix_of(img, g, e, lay, s), s, r.0, seen(n1, ws, pub6(lay.base, s)), r.1), at6(img, to, back, lay, s, r.0),
{
    hide(loaded);
    hide(holds);
    hide(passed);
    hide(told_apart);
    hide(le_bytes);
    hide(mrel);
    let z = fix_of(img, g, e, lay, s);
    let q = q6(g.gs@, lay, s);
    let (l, t) = (lay6(lay, s), s6(s));
    lemma_here6(img, g, e, lay, s, a, n0, m);
    reveal(walked);
    let (k, u, n) = choose|k: int, u: MState, n: nat| 0 <= k < ws.len() && #[trigger] ends(g, z, n1, q, l, t, ws[k], s, u, n);
    assert(to_way(n1, ws[k], to, back));
    lemma_way6(img, to, back, lay, s, a, g.gs@, n1, ws[k], u);
    let v = pub6(lay.base, s);
    let tr = sl_vals(n1, q, ws[k].ls@);
    assert(fits6(q, v)) by {
        assert forall|i: int| 0 <= i < 16 implies #[trigger] q.vars[V_GPR + i] == t.gpr[i] by {}
        assert forall|j: int| 0 <= j < 6 implies q.vars[V_GPR + ref_reg(j)] == #[trigger] v.at[j] by { assert(q.vars[V_GPR + ref_reg(j)] == t.gpr[ref_reg(j)]); }
        assert forall|j: int| 0 <= j < 6 implies le_bytes(q.mem, v.at[j], 8) as u64 == #[trigger] v.tag[j] by { assert(wrap(v.at[j] as int) == v.at[j]); }
    }
    assert(sees_by(n1, ws, v, tr, q, k));
    lemma_seen(n1, ws, v, tr, q, k);
    (u, n)
}

// ---- the call ----

#[verifier::spinoff_prover]
proof fn lemma_held_off(s: MState, u: MState, p: u64, v: Val)
    requires held(s, p, v), off_frame(s, u, s), clear_of(p as int, room(v) as int, s.gpr[4] - 16, 32), 16 <= s.gpr[4],
    ensures held(u, p, v),
{
    if !(v is Num) {
        assert forall|k: int| 0 <= k < room(v) implies u.mem[#[trigger] wrap(p + k)] == s.mem[wrap(p + k)] by { assert(wrap(p + k) == p + k); assert(!framed(s, wrap(p + k))); }
        assert(bytes(u, p, room(v)) =~= bytes(s, p, room(v)));
    }
}

/// The arguments are `rt_sys6`'s.
#[verifier::spinoff_prover]
proof fn lemma_entered6(img: Image, to: u64, back: u64, lay: Layout, s: MState, a: Seq<Val>, u: MState)
    requires frame_ok(s), passed(s, a), at6(img, to, back, lay, s, u),
    ensures entered(u, a),
{
    hide(loaded);
    hide(le_bytes);
    hide(held);
    hide(c_arg);
    hide(pay);
    assert(mapped(u, u.gpr[4], 16)) by {
        assert forall|k: int| 0 <= k < 16 implies u.mem.dom().contains(#[trigger] wrap(u.gpr[4] + k)) by { let x = wrap(u.gpr[4] + k); assert(x == u.gpr[4] + k); assert(framed(s, x)); assert(s.mem.dom().contains(x)); }
    }
    assert forall|k: int| 0 <= k < 7 implies held(u, c_arg(u, k), #[trigger] a[k]) by { assert(c_arg(u, k) == pay(s, k)); lemma_held_off(s, u, pay(s, k), a[k]); }
    assert forall|j: int, k: int| 0 <= j < 7 && 0 <= k < 7 && j != k && #[trigger] a[j] is Out implies
        clear_of(c_arg(u, j) as int, room(a[j]) as int, c_arg(u, k) as int, room(#[trigger] a[k]) as int) by { assert(c_arg(u, k) == pay(s, k) && c_arg(u, j) == pay(s, j)); }
    assert forall|j: int| 0 <= j < 7 && #[trigger] a[j] is Out implies clear_of(c_arg(u, j) as int, room(a[j]) as int, u.gpr[4] as int, 16) by { assert(c_arg(u, j) == pay(s, j)); }
}

/// `x` is in an `Out` slice.
pub open spec fn in_out(u: MState, a: Seq<Val>, x: u64) -> bool { exists|j: int| 0 <= j < 7 && #[trigger] a[j] is Out && c_arg(u, j) <= x < c_arg(u, j) + room(a[j]) }

/// **The kernel writes in the `Out` slices and nowhere else.** `sys6_may` is of every state the wrapper is entered in: also of the one
/// in which nothing but those slices may be written, and there the kernel's writes must be allowed too.
#[verifier::spinoff_prover]
pub proof fn lemma_outs(u: MState, a: Seq<Val>, x: u64)
    requires entered(u, a), sys6_may(a), in_outputs(sys6_call(u), x),
    ensures in_out(u, a, x),
{
    hide(sys_pre);
    hide(le_bytes);
    let v = MState { wr: u.wr.filter(|x: u64| in_out(u, a, x)), ..u };
    assert forall|k: int| 0 <= k < 7 implies held(v, c_arg(v, k), #[trigger] a[k]) by {
        let p = c_arg(u, k);
        assert(held(u, p, a[k]));
        if !(a[k] is Num) { assert(bytes(v, p, room(a[k])) =~= bytes(u, p, room(a[k]))); }
        if a[k] is Out {
            assert forall|i: int| 0 <= i < room(a[k]) implies v.wr.contains(#[trigger] wrap(p + i)) by { let y = wrap(p + i); assert(y == p + i); assert(u.wr.contains(y)); assert(in_out(u, a, y)); }
        }
    }
    assert(entered(v, a));
    assert((sys6_contract().pre)(v));
    let (c, d) = (sys6_call(u), sys6_call(v));
    assert(sys_pre(d));
    assert(outputs(c) == outputs(d)) by { assert forall|k: int| 0 <= k < 6 implies arg(c, k) == arg(d, k) by {} assert(addr_cap(c) == addr_cap(d)); }
    assert(in_outputs(d, x));
    lemma_outputs_wr(d, x);
}

/// What came back in `t`: the call's record, and the frame untouched since `u`.
pub open spec fn back6(back: u64, lay: Layout, s: MState, a: Seq<Val>, u: MState, t: MState, cs: Seq<(MState, MState)>) -> bool {
    &&& entered(u, a) && sys6_post(u, t, cs)
    &&& state_ok(t) && !t.df && t.rip == wrap(lay.base + back) && t.gpr[4] == s.gpr[4] - 8
    &&& t.gpr[3] == s.gpr[3] && t.gpr[5] == s.gpr[5] && forall|i: int| 12 <= i < 16 ==> #[trigger] t.gpr[i] == s.gpr[i]
    &&& word_at(t, s.gpr[4] as int) == lay.ret
    &&& forall|x: u64| framed(s, x) ==> #[trigger] t.mem.dom().contains(x) && t.wr.contains(x)
}

#[verifier::spinoff_prover]
proof fn lemma_back6(img: Image, to: u64, back: u64, lay: Layout, s: MState, a: Seq<Val>, u: MState, t: MState, cs: Seq<(MState, MState)>)
    requires frame_ok(s), passed(s, a), sys6_may(a), at6(img, to, back, lay, s, u), entered(u, a), sys6_post(u, t, cs), sys_pre(sys6_call(u)),
    ensures back6(back, lay, s, a, u, t, cs),
{
    hide(loaded);
    hide(sys_pre);
    hide(sys_post);
    hide(entered);
    hide(held);
    hide(le_bytes);
    hide(in_outputs);
    let (c, d) = cs[0];
    let r = s.gpr[4];
    assert(wrap(u.gpr[4] + 8) == r - 8 && wrap(r as int) == r && wrap(u.gpr[4] as int) == u.gpr[4]);
    assert forall|x: u64| framed(s, x) implies #[trigger] t.mem.dom().contains(x) && t.wr.contains(x) && t.mem[x] == u.mem[x] by {
        assert(s.mem.dom().contains(x));
        if in_outputs(c, x) {
            lemma_outs(u, a, x);
            let j = choose|j: int| 0 <= j < 7 && #[trigger] a[j] is Out && c_arg(u, j) <= x < c_arg(u, j) + room(a[j]);
            assert(c_arg(u, j) == pay(s, j));
            assert(held(s, pay(s, j), a[j]) && clear_of(pay(s, j) as int, room(a[j]) as int, s.gpr[4] - 16, 32));
        }
        lemma_answer(c, d, x);
        lemma_wr_stay(c, d, x);
    }
    assert(le_bytes(t.mem, r, 8) == le_bytes(u.mem, r, 8)) by {
        assert forall|k: int| 0 <= k < 8 implies t.mem[#[trigger] wrap(r + k)] == u.mem[wrap(r + k)] by { let x = wrap(r + k); assert(x == r + k); assert(framed(s, x)); assert(t.mem.dom().contains(x)); }
        lemma_le_same(t.mem, u.mem, r, 8);
    }
    lemma_le_max(u.mem, u.gpr[4]);
    assert forall|i: int| 12 <= i < 16 implies #[trigger] t.gpr[i] == s.gpr[i] by { assert(t.gpr[i] == u.gpr[i]); assert(u.gpr[i] == s.gpr[i]); }
}

/// What was writable stays so.
#[verifier::spinoff_prover]
proof fn lemma_wr_stay(s: MState, s2: MState, a: u64)
    requires sys_post(s, s2), s.wr.contains(a),
    ensures s2.wr.contains(a),
{
}

// ---- the way back ----

/// The first state on the way back; whatever is in the cell above the call's return address is a variable.
pub open spec fn m_back(ns: Seq<Node>, m: MS, pc: u64) -> bool {
    let g = m.g@;
    &&& g.len() == 16 && forall|i: int| 0 <= i < 16 ==> (#[trigger] g[i]) < ns.len()
    &&& forall|i: int| 0 <= i < 16 && i != 4 ==> ns[#[trigger] g[i] as int] == Node::Var(reg_v(i))
    &&& forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(ns, q, g[4]) == wrap(q.vars[3] - 8)
    &&& m.fl == (SFl { cf: None, zf: None, sf: None, of: None, lt: None }) && m.log@.len() == 0 && m.x@.len() == 0 && m.pc == pc
    &&& m.stk@.len() == 1 && m.stk@[0].off == 8 && m.stk@[0].n == 8 && m.stk@[0].t < ns.len() && ns[m.stk@[0].t as int] == Node::Var(V_CUT)
}

fn back_x(pc: u64) -> (r: (Arena, MS))
    ensures r.0.wf(), m_back(r.0.ns@, r.1, pc), ms_in(r.0.ns@, 8, r.1),
{
    hide(op_val);
    let mut a = Arena { ns: Vec::new() };
    let mut g = regs_x(&mut a);
    let ghost (g0, a0) = (g@, a);
    let b = intern(&mut a, Node::Var(V_RSP));
    let ghost a1 = a;
    let sp = bin_c(&mut a, Op::Add, b, 0u64.wrapping_sub(8), FUEL);
    let ghost a2 = a;
    let c = intern(&mut a, Node::Var(V_CUT));
    g.set(4, sp);
    let mut stk: Vec<Slot> = Vec::new();
    stk.push(Slot { off: 8, n: 8, t: c });
    let m = MS { g, fl: SFl { cf: None, zf: None, sf: None, of: None, lt: None }, stk, pc, log: Vec::new(), x: Vec::new(), hs: Vec::new() };
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, a);
        lemma_ext(a2, a);
        assert forall|i: int| 0 <= i < 16 implies (#[trigger] m.g@[i]) < a.ns@.len() by { assert(g0[i] < a0.ns@.len()); }
        assert forall|i: int| 0 <= i < 16 && i != 4 implies a.ns@[#[trigger] m.g@[i] as int] == Node::Var(reg_v(i)) by { assert(m.g@[i] == g0[i]); assert(a0.ns@[g0[i] as int] == a.ns@[g0[i] as int]); }
        assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(a.ns@, q, m.g@[4]) == wrap(q.vars[3] - 8) by { reveal(op_val); assert(val(a2.ns@, q, sp) == val(a.ns@, q, sp)); assert(val(a1.ns@, q, b) == q.vars[3]); }
    }
    (a, m)
}

/// It returns, with rax as the call left it and nothing written.
pub open spec fn ret_way(ns: Seq<Node>, w: Way) -> bool {
    w.ret && w.m.log@.len() == 0 && w.m.g@.len() == 16 && kept(ns, w.m.g@) && at_v(ns, w.m.g@, 0, V_GPR) && plain_ls(ns, w.ls@)
}

pub open spec fn walk_back(img: Image, back: u64, g: Gl, n0: Seq<Node>, m: MS, n1: Seq<Node>, w: Way) -> bool {
    &&& holds(img, g.sym, g.code@) && g.gs@.len() == 0 && g.up == 0 && g.stk == 8 && m_back(n0, m, back)
    &&& walked(g, n0, seq![], m, seq![], n1, seq![w]) && ret_way(n1, w)
}

/// The run from `rt_sys6`'s return to the function's.
#[verifier::spinoff_prover]
proof fn lemma_from6(img: Image, back: u64, g: Gl, n0: Seq<Node>, m: MS, n1: Seq<Node>, w: Way, z: Fix, lay: Layout, s: MState, a: Seq<Val>, u: MState, t: MState,
    cs: Seq<(MState, MState)>) -> (r: (MState, nat))
    requires
        walk_back(img, back, g, n0, m, n1, w), frame_ok(s), back6(back, lay, s, a, u, t, cs), lay.rsp == s.gpr[4], lay.ret == le_bytes(s.mem, s.gpr[4], 8),
        z.ctx.fs == lay.fs, z.at == lay.base + g.sym, z.bs == g.code@, z.rsp0 == lay.rsp, code_in(z, t.mem, t.wr),
    ensures ({
        let f = r.0;
        goes(z, t, f, sl_vals(n1, lq(lay.base, lay.rsp), w.ls@), r.1) && sysv_ret(s, f) && state_ok(f) && f.gpr[0] == t.gpr[0] && off_frame(s, f, t)
    }),
{
    hide(holds);
    hide(code_in);
    hide(le_bytes);
    hide(entered);
    hide(sys6_post);
    hide(sys6_call);
    let l = lay_of(lay, 8);
    let q = vq(g.gs@, l, t, seq![word_at(t, s.gpr[4] - 8)]);
    let rr = s.gpr[4];
    assert forall|i: int| 0 <= i < 16 implies #[trigger] q.vars[V_GPR + i] == t.gpr[i] by {}
    assert(q.vars[0] == lay.base && q.vars[3] == rr);
    assert(pinv(q, l, t));
    assert(writable(t, (l.rsp - l.stk) as u64, l.stk as nat)) by {
        assert forall|k: int| 0 <= k < l.stk implies t.wr.contains(#[trigger] wrap((l.rsp - l.stk) as u64 + k)) by { let x = (rr - 8 + k) as u64; assert(wrap((l.rsp - l.stk) as u64 + k) == x); assert(framed(s, x)); assert(t.mem.dom().contains(x)); }
    }
    assert forall|x: u64| l.rsp - l.stk <= x < l.rsp + 8 implies #[trigger] t.mem.dom().contains(x) by { assert(framed(s, x)); }
    assert(wrap(rr as int) == rr);
    lemma_le_max(t.mem, rr);
    assert(mem_rel(l, t, t));
    assert(lmem(n0, q, m.log@) == t.mem);
    assert forall|i: int| 0 <= i < 16 implies t.gpr[i] == val(n0, q, #[trigger] m.g@[i]) by {
        if i != 4 { assert(n0[m.g@[i] as int] == Node::Var(reg_v(i))); assert(q.vars[V_GPR + i] == t.gpr[i]); }
    }
    lemma_le_max(t.mem, (rr - 8) as u64);
    assert(le_bytes(t.mem, (l.rsp - m.stk@[0].off) as u64, 8) == val(n0, q, m.stk@[0].t)) by { assert(q.vars[V_CUT as int] == word_at(t, rr - 8)); assert(wrap(rr - 8) == rr - 8); }
    assert(mrel(n0, q, l, t, m, t));
    lemma_goes_refl(z, t);
    assert(sl_vals(n0, q, seq![]) =~= seq![]);
    assert(here(g, z, n0, q, l, t, seq![], m, seq![], t, t, 0));
    reveal(walked);
    let ws = seq![w];
    let (k, f, n) = choose|k: int, f: MState, n: nat| 0 <= k < ws.len() && #[trigger] ends(g, z, n1, q, l, t, ws[k], t, f, n);
    assert(ws[k] == w);
    let gg = w.m.g@;
    assert forall|i: int| 0 <= i < 16 implies f.gpr[i] == val(n1, q, #[trigger] gg[i]) by {}
    assert(f.gpr[0] == t.gpr[0]) by { let _ = gg[0]; assert(q.vars[V_GPR + 0] == t.gpr[0]); }
    assert forall|i: int| i == 3 || i == 5 || 12 <= i < 16 implies f.gpr[i] == s.gpr[i] by { let _ = gg[i]; assert(q.vars[V_GPR + i] == t.gpr[i]); }
    assert forall|x: u64| !framed(s, x) implies #[trigger] f.mem[x] == t.mem[x] by { assert(!own(l, x)); }
    (f, n)
}

// ---- the row ----

/// The fixed part of the function's leaks: the way to the call and the way back.
pub ghost struct Row6 { pub to: u64, pub n1: Seq<Node>, pub ws: Seq<Way>, pub n2: Seq<Node>, pub ls: Seq<SL> }

/// The leaks: a function of what is public (`Pub6`) and of what the kernel is told.
pub open spec fn leak6(w: Row6, v: Pub6, args: Seq<u64>) -> Seq<Leak> {
    seen(w.n1, w.ws, v) + sys6_leak(wrap(v.base + w.to), wrap(v.rsp - 16), args) + sl_vals(w.n2, lq(v.base, v.rsp), w.ls)
}

/// The run any caller of the function is in: nothing of `goes` or `leads` but these four.
pub open spec fn run_of(img: Image, e: Env, lay: Layout) -> Fix { Fix { ctx: ctx_of(img, lay), e, ret: lay.ret, rsp0: lay.rsp, sp: 0, at: 0, bs: seq![] } }

/// What the `Out` slices hold in `f`.
pub open spec fn outs6(s: MState, f: MState, a: Seq<Val>) -> Seq<Seq<u8>> { Seq::new(7, |j: int| bytes(f, pay(s, j), room(a[j]))) }

/// The run returns in `f` as the ABI has it, after the one system call `cs`, and for a holder of the kernel's token it did what `Wrap::sys6` says.
pub open spec fn came6(img: Image, w: Row6, e: Env, lay: Layout, s: MState, a: Seq<Val>, k: nat, f: MState, cs: Seq<(MState, MState)>, n: nat) -> bool {
    &&& cs.len() == 1 && leads(run_of(img, e, lay), s, k, f, leak6(w, pub6(lay.base, s), sys_args(cs[0].0)), cs, n)
    &&& sysv_ret(s, f) && state_ok(f)
    &&& off_frame(s, cs[0].0, s) && off_frame(s, f, cs[0].1) && sys_post(cs[0].0, cs[0].1)
    &&& forall|k0: KernV, k1: KernV| #[trigger] kern_step(k0, k1, s, cs[0].0, cs[0].1) ==> sys6_did(a, outs6(s, f, a), f.gpr[0], k0, k1)
}

pub open spec fn did6(img: Image, w: Row6, e: Env, lay: Layout, s: MState, a: Seq<Val>, k: nat) -> bool {
    exists|f: MState, cs: Seq<(MState, MState)>, n: nat| #[trigger] came6(img, w, e, lay, s, a, k, f, cs, n)
}

/// **The row of `Asm::sys6`** at `sym`: from every entry with arguments that may be passed (`Wrap::sys6`'s precondition).
pub open spec fn calls6(img: Image, sym: u64, w: Row6) -> bool {
    forall|e: Env, lay: Layout, s: MState, a: Seq<Val>, k: nat| env_ok(e) && enters(img, sym, lay, s) && frame_ok(s) && passed(s, a) && sys6_may(a)
        ==> #[trigger] did6(img, w, e, lay, s, a, k)
}

/// `rt_sys6`'s own contract, from the function's call.
#[verifier::spinoff_prover]
proof fn lemma_mid6(img: Image, to: u64, back: u64, e: Env, lay: Layout, s: MState, a: Seq<Val>, u: MState, k: nat) -> (r: (MState, Seq<(MState, MState)>))
    requires
        holds(img, to, sys6_code()), env_ok(e), frame_ok(s), passed(s, a), sys6_may(a), at6(img, to, back, lay, s, u), lay.rsp == s.gpr[4],
    ensures
        r.1.len() == 1 && r.1[0].0 == sys6_call(u) && back6(back, lay, s, a, u, r.0, r.1) && sys_pre(sys6_call(u)),
        leads(run_of(img, e, lay), u, k, r.0, sys6_leak(wrap(lay.base + to), wrap(s.gpr[4] - 16), sys_args(sys6_call(u))), r.1, 9),
{
    hide(holds);
    hide(loaded);
    hide(passed);
    hide(le_bytes);
    hide(sys6_code);
    hide(sys_pre);
    hide(in_outputs);
    hide(sys6_call);
    hide(sys_args);
    hide(sys6_leak);
    let y = Fix { sp: u.gpr[4], at: u.rip, bs: sys6_code(), ..run_of(img, e, lay) };
    lemma_holds(img, to, y, lay.base, u);
    assert(away(y));
    lemma_entered6(img, to, back, lay, s, a, u);
    assert((sys6_contract().pre)(u));
    let t = lemma_sys6(y, u, k);
    let c = sys6_call(u);
    let cs = seq![(c, (e.ans)(k, c))];
    lemma_back6(img, to, back, lay, s, a, u, t, cs);
    lemma_leads_as(y, run_of(img, e, lay), u, k, t, sys6_leak(y.at, u.gpr[4], sys_args(c)), cs, 9);
    assert(wrap(s.gpr[4] - 16) == u.gpr[4]);
    (t, cs)
}

#[verifier::spinoff_prover]
proof fn lemma_leads_as(z: Fix, y: Fix, s: MState, k: nat, u: MState, tr: Seq<Leak>, cs: Seq<(MState, MState)>, n: nat)
    requires leads(z, s, k, u, tr, cs, n), same_run(y, z),
    ensures leads(y, s, k, u, tr, cs, n),
{
    hide(crate::step::run);
    reveal(leads);
    assert forall|m: nat| #[trigger] crate::step::run(y.ctx, y.e, s, y.ret, y.rsp0, k, m + n) == {
        let r = crate::step::run(y.ctx, y.e, u, y.ret, y.rsp0, k + cs.len(), m);
        crate::step::RunOut { trace: tr + r.trace, calls: cs + r.calls, end: r.end }
    } by { let _ = crate::step::run(z.ctx, z.e, s, z.ret, z.rsp0, k, m + n); }
}

/// What was told to the token's holder.
#[verifier::spinoff_prover]
proof fn lemma_did6(img: Image, to: u64, back: u64, lay: Layout, s: MState, a: Seq<Val>, u: MState, t: MState, cs: Seq<(MState, MState)>, f: MState, k0: KernV, k1: KernV)
    requires
        frame_ok(s), passed(s, a), at6(img, to, back, lay, s, u), back6(back, lay, s, a, u, t, cs), off_frame(s, f, t), f.gpr[0] == t.gpr[0],
        kern_step(k0, k1, s, cs[0].0, cs[0].1),
    ensures sys6_did(a, outs6(s, f, a), f.gpr[0], k0, k1),
{
    hide(loaded);
    hide(le_bytes);
    hide(entered);
    hide(sys6_post);
    hide(held);
    hide(c_arg);
    hide(pay);
    hide(io_abs);
    let o = outs6(s, f, a);
    assert forall|k: int| 0 <= k < 7 && #[trigger] a[k] is Out implies o[k] == bytes(t, c_arg(u, k), room(a[k])) by {
        let p = pay(s, k);
        assert(c_arg(u, k) == p);
        assert(held(s, p, a[k]) && clear_of(p as int, room(a[k]) as int, s.gpr[4] - 16, 32));
        assert(p + room(a[k]) <= 0x1_0000_0000_0000_0000) by { reveal(held); }
        assert forall|i: int| 0 <= i < room(a[k]) implies f.mem[#[trigger] wrap(p + i)] == t.mem[wrap(p + i)] by { assert(wrap(p + i) == p + i); assert(!framed(s, wrap(p + i))); }
        assert(bytes(f, p, room(a[k])) =~= bytes(t, p, room(a[k])));
    }
    assert(kern_step(k0, k1, u, cs[0].0, cs[0].1));
    assert(returned(a, o, f.gpr[0], k0, k1, u, t, cs));
}

#[verifier::spinoff_prover]
proof fn lemma_row6(img: Image, to: u64, back: u64, g: Gl, n0: Seq<Node>, m: MS, w: Row6, g2: Gl, b0: Seq<Node>, m2: MS, w2: Way, e: Env, lay: Layout, s: MState, a: Seq<Val>, k: nat)
    requires
        w.to == to, w.ls == w2.ls@, walk6(img, to, back, g, n0, m, w.n1, w.ws), walk_back(img, back, g2, b0, m2, w.n2, w2), holds(img, to, sys6_code()),
        env_ok(e), enters(img, g.sym, lay, s), frame_ok(s), passed(s, a), sys6_may(a),
    ensures did6(img, w, e, lay, s, a, k),
{
    hide(loaded);
    hide(holds);
    hide(walk6);
    hide(walk_back);
    hide(passed);
    hide(sys6_may);
    hide(env_ok);
    hide(sys_pre);
    hide(sys_post);
    hide(entered);
    hide(sys6_code);
    hide(sys_args);
    hide(sys6_leak);
    hide(le_bytes);
    hide(code_in);
    hide(kern_step);
    hide(sys6_did);
    let (u, n1) = lemma_to6(img, to, back, g, n0, m, w.n1, w.ws, e, lay, s, a);
    let (t, cs) = lemma_mid6(img, to, back, e, lay, s, a, u, k);
    let z = run_of(img, e, lay);
    let y = Fix { at: wrap(lay.base + g2.sym), bs: g2.code@, ..z };
    assert(holds(img, g2.sym, g2.code@)) by { reveal(walk_back); }
    lemma_holds(img, g2.sym, y, lay.base, u);
    let (c, d) = cs[0];
    assert(c.mem == u.mem && c.wr == u.wr);
    lemma_code_answer(y, c, d);
    assert(t.mem == d.mem && t.wr == d.wr);
    let (f, n2) = lemma_from6(img, back, g2, b0, m2, w.n2, w2, y, lay, s, a, u, t, cs);
    let (e0, v) = (Seq::<(MState, MState)>::empty(), pub6(lay.base, s));
    let (l1, l2, l3) = (seen(w.n1, w.ws, v), sys6_leak(wrap(lay.base + to), wrap(s.gpr[4] - 16), sys_args(c)), sl_vals(w.n2, lq(lay.base, lay.rsp), w.ls));
    lemma_leads_goes(z, fix_of(img, g, e, lay, s), s, k, u, l1, n1);
    assert(k + e0.len() == k);
    lemma_leads_trans(z, s, k, u, l1, e0, n1, t, l2, cs, 9);
    assert(e0 + cs =~= cs);
    lemma_leads_goes(z, y, t, k + cs.len(), f, l3, n2);
    lemma_leads_trans(z, s, k, t, l1 + l2, cs, n1 + 9, f, l3, e0, n2);
    assert(cs + e0 =~= cs);
    assert forall|k0: KernV, k1: KernV| #[trigger] kern_step(k0, k1, s, cs[0].0, cs[0].1) implies sys6_did(a, outs6(s, f, a), f.gpr[0], k0, k1) by {
        lemma_did6(img, to, back, lay, s, a, u, t, cs, f, k0, k1);
    }
    assert(came6(img, w, e, lay, s, a, k, f, cs, n1 + 9 + n2));
}

// ---- the check ----

/// The way `k` is one to the call, public, and none of the earlier ones.
pub open spec fn way_ok(ns: Seq<Node>, ws: Seq<Way>, k: int, to: u64, back: u64) -> bool {
    to_way(ns, ws[k], to, back) && pub_w(ns, ws[k]) && forall|i: int| 0 <= i < k ==> exclude(#[trigger] ws[i], ws[k])
}

#[verifier::spinoff_prover]
fn way_x(a: &Arena, ws: &Vec<Way>, k: usize, to: u64) -> (r: Option<u64>)
    requires a.wf(), k < ws@.len(), ws@[k as int].m.g@.len() == 16,
    ensures r matches Some(back) ==> way_ok(a.ns@, ws@, k as int, to, back),
{
    hide(to_way);
    hide(pub_w);
    hide(exclude);
    let back = match to_way_x(a, &ws[k], to) { Some(b) => b, None => return None };
    if !pub_w_x(a, &ws[k]) { return None; }
    let mut i: usize = 0;
    while i < k
        invariant i <= k < ws@.len(), forall|j: int| 0 <= j < i ==> exclude(#[trigger] ws@[j], ws@[k as int]),
        decreases k - i,
    {
        if !exclude_x(&ws[i], &ws[k]) { return None; }
        i += 1;
    }
    Some(back)
}

pub open spec fn ways_ok(ns: Seq<Node>, ws: Seq<Way>, to: u64, back: u64) -> bool { told_apart(ns, ws) && forall|k: int| 0 <= k < ws.len() ==> to_way(ns, #[trigger] ws[k], to, back) }

#[verifier::spinoff_prover]
proof fn lemma_ways_ok(ns: Seq<Node>, ws: Seq<Way>, to: u64, back: u64)
    requires forall|k: int| 0 <= k < ws.len() ==> #[trigger] way_ok(ns, ws, k, to, back),
    ensures ways_ok(ns, ws, to, back),
{
    hide(way_ok);
    hide(to_way);
    hide(pub_w);
    hide(exclude);
    assert forall|k: int| 0 <= k < ws.len() implies to_way(ns, #[trigger] ws[k], to, back) by { lemma_way_ok(ns, ws, k, to, back); }
    assert forall|k: int| 0 <= k < ws.len() implies pub_w(ns, #[trigger] ws[k]) by { lemma_way_ok(ns, ws, k, to, back); }
    assert forall|i: int, j: int| 0 <= i < j < ws.len() implies exclude(#[trigger] ws[i], #[trigger] ws[j]) by { lemma_way_ok(ns, ws, j, to, back); }
}

#[verifier::spinoff_prover]
proof fn lemma_way_ok(ns: Seq<Node>, ws: Seq<Way>, k: int, to: u64, back: u64)
    requires way_ok(ns, ws, k, to, back),
    ensures to_way(ns, ws[k], to, back), pub_w(ns, ws[k]), forall|i: int| 0 <= i < k ==> exclude(#[trigger] ws[i], ws[k]),
{
    hide(to_way);
    hide(pub_w);
    hide(exclude);
}

#[verifier::spinoff_prover]
fn ways_x(a: &Arena, ws: &Vec<Way>, to: u64) -> (r: Option<u64>)
    requires a.wf(), forall|k: int| 0 <= k < ws@.len() ==> (#[trigger] ws@[k]).m.g@.len() == 16,
    ensures r matches Some(back) ==> ways_ok(a.ns@, ws@, to, back),
{
    hide(way_ok);
    hide(ways_ok);
    if ws.len() == 0 { return None; }
    let back = match way_x(a, ws, 0, to) { Some(b) => b, None => return None };
    let mut k: usize = 0;
    while k < ws.len()
        invariant
            k <= ws@.len(), a.wf(), forall|k: int| 0 <= k < ws@.len() ==> (#[trigger] ws@[k]).m.g@.len() == 16,
            forall|i: int| 0 <= i < k ==> #[trigger] way_ok(a.ns@, ws@, i, to, back),
        decreases ws@.len() - k,
    {
        match way_x(a, ws, k, to) { Some(b) => if b != back { return None; }, None => return None }
        k += 1;
    }
    proof { lemma_ways_ok(a.ns@, ws@, to, back); }
    Some(back)
}

fn check_back(img: &Image, back: u64, sym: u64) -> (r: Option<Ghost<(Gl, Seq<Node>, MS, Seq<Node>, Way)>>)
    requires img_ok(*img),
    ensures r matches Some(x) ==> walk_back(*img, back, x@.0, x@.1, x@.2, x@.3, x@.4),
{
    hide(holds);
    proof { assert(crate::tv_rom::segs_apart(*img)); }
    let c = match code_of_x(img, sym, 8, 0, Vec::new(), Vec::new()) { Some(g) => g, None => return None };
    let g = Gl { code: c.code, sym, stk: 8, up: 0, gs: Vec::new(), stops: Vec::new() };
    let (mut a, m) = back_x(back);
    let ghost (n0, m0) = (a.ns@, m);
    let mut ws: Vec<Way> = Vec::new();
    let (fs, ls): (Vec<Fact>, Vec<SL>) = (Vec::new(), Vec::new());
    proof { assert(fs@ =~= seq![] && ls@ =~= seq![]); }
    if !walk(&g, &mut a, fs, m, ls, &mut ws, 64) || ws.len() != 1 { return None; }
    proof { assert(way_in(a.ns@, g.stk, ws@[0])); assert(ws@ =~= seq![ws@[0]]); }
    let w = &ws[0];
    if !w.ret || w.m.log.len() != 0 || !kept_x(&a, &w.m) || !is_var(&a, w.m.g[0], V_GPR) || !plain_ls_x(&a, &w.ls) { return None; }
    Some(Ghost((g, n0, m0, a.ns@, ws@[0])))
}

/// The walk to the call.
#[verifier::spinoff_prover]
fn check_to(img: &Image, to: u64, sym: u64) -> (r: Option<(u64, Ghost<(Gl, Seq<Node>, MS, Seq<Node>, Seq<Way>)>)>)
    requires img_ok(*img),
    ensures r matches Some((back, x)) ==> walk6(*img, to, back, x@.0, x@.1, x@.2, x@.3, x@.4) && x@.0.sym == sym,
{
    hide(holds);
    hide(told_apart);
    hide(to_way);
    hide(m6);
    hide(img_ok);
    proof { reveal(img_ok); assert(crate::tv_rom::segs_apart(*img)); }
    let mut stops: Vec<u64> = Vec::new();
    stops.push(to);
    let g = match code_of_x(img, sym, 32, 16, rgs6_x(), stops) { Some(g) => g, None => return None };
    let (mut a, m) = enter6_x(sym);
    let ghost (n0, m0) = (a.ns@, m);
    let mut ws: Vec<Way> = Vec::new();
    let (fs, ls): (Vec<Fact>, Vec<SL>) = (Vec::new(), Vec::new());
    proof { assert(fs@ =~= seq![] && ls@ =~= seq![]); }
    if !walk(&g, &mut a, fs, m, ls, &mut ws, 200) { return None; }
    proof { assert forall|k: int| 0 <= k < ws@.len() implies (#[trigger] ws@[k]).m.g@.len() == 16 by { assert(way_in(a.ns@, g.stk, ws@[k])); } }
    let back = match ways_x(&a, &ws, to) { Some(b) => b, None => return None };
    Some((back, Ghost((g, n0, m0, a.ns@, ws@))))
}

#[verifier::spinoff_prover]
proof fn lemma_calls6(img: Image, to: u64, back: u64, sym: u64, x: (Gl, Seq<Node>, MS, Seq<Node>, Seq<Way>), y: (Gl, Seq<Node>, MS, Seq<Node>, Way))
    requires walk6(img, to, back, x.0, x.1, x.2, x.3, x.4), x.0.sym == sym, walk_back(img, back, y.0, y.1, y.2, y.3, y.4), holds(img, to, sys6_code()),
    ensures exists|w: Row6| #[trigger] calls6(img, sym, w),
{
    hide(holds);
    hide(walk6);
    hide(walk_back);
    hide(enters);
    hide(frame_ok);
    hide(passed);
    hide(sys6_may);
    hide(did6);
    let w = Row6 { to, n1: x.3, ws: x.4, n2: y.3, ls: y.4.ls@ };
    assert forall|e: Env, lay: Layout, s: MState, v: Seq<Val>, k: nat| env_ok(e) && enters(img, sym, lay, s) && frame_ok(s) && passed(s, v) && sys6_may(v)
        implies #[trigger] did6(img, w, e, lay, s, v, k) by { lemma_row6(img, to, back, x.0, x.1, x.2, w, y.0, y.1, y.2, y.4, e, lay, s, v, k); }
    assert(calls6(img, sym, w));
}

/// `Asm::sys6` is at `sym`, `rt_sys6` at `to`.
pub fn check_sys6(img: &Image, to: u64, sym: u64) -> (r: bool)
    ensures r ==> exists|w: Row6| #[trigger] calls6(*img, sym, w),
{
    hide(holds);
    hide(walk6);
    hide(walk_back);
    hide(enters);
    hide(frame_ok);
    hide(passed);
    hide(sys6_may);
    hide(did6);
    let b = sys6_code_x();
    if !img_ok_x(img) || !holds_x(img, to, &b) { return false; }
    let (back, x) = match check_to(img, to, sym) { Some(x) => x, None => return false };
    match check_back(img, back, sym) {
        Some(y) => {
            proof { lemma_calls6(*img, to, back, sym, x@, y@); }
            true
        },
        None => false,
    }
}

} // verus!

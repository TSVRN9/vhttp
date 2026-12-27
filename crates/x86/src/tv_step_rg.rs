//! `tv_step`'s loads through a shared reference: MOV, MOVZX, MOVSX and the ALU ops to a register from a region of `gs`. The value
//! is the node `Load`, the memory at entry, which `mem_rel` keeps off the call's own stack. An access is accepted when
//! its address is `p + i * w + c` and a fact of the path bounds `i` by the region's length (or both are constants).
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::grp_mov::{exec_mov, mov_src};
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::leak::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::step::{at_rip, exec_instr, step_instr};
#[cfg(verus_keep_ghost)]
use crate::tv_step::{rebased, stepped, transfers};
use crate::tv_step::Go;
use crate::tv_step_alu::*;
use crate::tv_step_flags::*;
#[cfg(verus_keep_ghost)]
use crate::grp_alu::*;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
use crate::tv_step_base::*;
use crate::tv_step_cc::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step_ctl::eff_at;
use crate::tv_step_mov::sym_sext;
use crate::tv_step_opnd::*;
use crate::tv_log::log_read;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

// ---- addresses as sums ----

pub open spec fn oval(ns: Seq<Node>, q: Rho, x: Option<usize>) -> int {
    match x { Some(i) => val(ns, q, i) as int, None => 0 }
}

/// At most two terms and a constant.
#[derive(Clone, Copy)]
pub struct Lin { pub x: Option<usize>, pub y: Option<usize>, pub c: u64 }

pub open spec fn lin_ok(a: Arena, t: usize, r: Lin) -> bool {
    &&& r.x matches Some(i) ==> a.has(i)
    &&& r.y matches Some(i) ==> a.has(i)
    &&& forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(oval(a.ns@, q, r.x) + oval(a.ns@, q, r.y) + r.c)
}

proof fn lemma_wrap_sum(x: int, y: int)
    ensures wrap(wrap(x) + wrap(y)) == wrap(x + y),
{
    lemma_add_wrap_l(x, wrap(y) as int);
    lemma_add_wrap_r(x, y);
}

pub proof fn lemma_wrap_id(x: u64)
    ensures wrap(x as int) == x,
{
    vstd::arithmetic::div_mod::lemma_small_mod(x as nat, 0x1_0000_0000_0000_0000);
}

/// A term that is not split.
fn atom(a: &Arena, t: usize) -> (r: Lin)
    requires a.wf(), a.has(t),
    ensures lin_ok(*a, t, r),
{
    let r = Lin { x: Some(t), y: None, c: 0 };
    proof {
        assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(oval(a.ns@, q, r.x) + oval(a.ns@, q, r.y) + r.c) by {
            lemma_wrap_id(val(a.ns@, q, t));
        }
    }
    r
}

/// Two sums, each cut to 64 bits, added.
proof fn lemma_lin_sum(x1: int, y1: int, c1: u64, x2: int, y2: int, c2: u64)
    ensures wrap(wrap(x1 + y1 + c1) + wrap(x2 + y2 + c2)) == wrap(x1 + y1 + x2 + y2 + c1.wrapping_add(c2)),
{
    let s = x1 + y1 + x2 + y2;
    lemma_wrap_sum(x1 + y1 + c1, x2 + y2 + c2);
    lemma_add_wrap_r(s, c1 + c2);
    assert(c1.wrapping_add(c2) == wrap(c1 + c2));
    assert(x1 + y1 + c1 + (x2 + y2 + c2) == s + (c1 + c2));
}

#[verifier::spinoff_prover]
fn add_lin(a: &Arena, t: usize, x: usize, y: usize, l: Lin, k: Lin) -> (r: Lin)
    requires
        a.wf(), a.has(t), a.has(x), a.has(y), x < t, y < t, a.ns@[t as int] == Node::Bin(Op::Add, x, y), lin_ok(*a, x, l),
        lin_ok(*a, y, k),
    ensures lin_ok(*a, t, r),
{
    hide(wrap);
    hide(op_val);
    let mut xs: Option<usize> = l.x;
    let mut ys: Option<usize> = l.y;
    let mut full = false;
    if let Some(i) = k.x {
        if xs.is_none() { xs = Some(i); } else if ys.is_none() { ys = Some(i); } else { full = true; }
    }
    if let Some(i) = k.y {
        if xs.is_none() { xs = Some(i); } else if ys.is_none() { ys = Some(i); } else { full = true; }
    }
    if full {
        return atom(a, t);
    }
    let r = Lin { x: xs, y: ys, c: l.c.wrapping_add(k.c) };
    proof {
        assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(oval(a.ns@, q, r.x) + oval(a.ns@, q, r.y) + r.c) by {
            assert(val(a.ns@, q, t) == wrap(val(a.ns@, q, x) + val(a.ns@, q, y))) by { reveal(op_val); }
            assert(oval(a.ns@, q, None) == 0);
            lemma_lin_sum(oval(a.ns@, q, l.x), oval(a.ns@, q, l.y), l.c, oval(a.ns@, q, k.x), oval(a.ns@, q, k.y), k.c);
            assert(oval(a.ns@, q, r.x) + oval(a.ns@, q, r.y) == oval(a.ns@, q, l.x) + oval(a.ns@, q, l.y) + oval(a.ns@, q, k.x) + oval(a.ns@, q, k.y));
        }
    }
    r
}

/// The sum `t` is, taken apart to a depth of `fuel`.
#[verifier::spinoff_prover]
pub fn lin(a: &Arena, t: usize, fuel: u8) -> (r: Lin)
    requires a.wf(), a.has(t),
    ensures lin_ok(*a, t, r),
    decreases fuel,
{
    if fuel == 0 {
        return atom(a, t);
    }
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    match a.ns[t] {
        Node::Const(k) => {
            let r = Lin { x: None, y: None, c: k };
            proof {
                assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(oval(a.ns@, q, r.x) + oval(a.ns@, q, r.y) + r.c) by {
                    lemma_wrap_id(k);
                }
            }
            r
        },
        Node::Bin(Op::Add, x, y) => {
            let l = lin(a, x, fuel - 1);
            let k = lin(a, y, fuel - 1);
            add_lin(a, t, x, y, l, k)
        },
        _ => atom(a, t),
    }
}

// ---- the region check ----

/// The `n` bytes at the value of `at` lie in region `g`.
pub open spec fn inside(q: Rho, g: Rg, s0: MState, at: u64, n: u8) -> bool {
    s0.gpr[g.p as int] <= at && at + n <= s0.gpr[g.p as int] + rg_len(g, s0) * g.w
}

/// A fact `Lt(e, len) == 1`, `len` the register `r` at entry; `e`.
pub fn bound_of(a: &Arena, f: Fact, r: usize) -> (res: Option<usize>)
    requires a.wf(), a.has(f.t), r < 16,
    ensures res matches Some(e) ==> a.has(e) && forall|q: Rho| q.vars.len() >= V_CUT && val(a.ns@, q, f.t) == f.v
        ==> #[trigger] val(a.ns@, q, e) < q.vars[V_GPR + r],
{
    proof { assert(node_ok(a.ns@[f.t as int], f.t as int)); }
    if f.v != 1 {
        return None;
    }
    match a.ns[f.t] {
        Node::Bin(Op::Lt, e, len) => match a.ns[len] {
            Node::Var(k) => if k == V_GPR + r {
                proof {
                    assert(node_ok(a.ns@[len as int], len as int));
                    assert forall|q: Rho| q.vars.len() >= V_CUT && val(a.ns@, q, f.t) == f.v
                        implies #[trigger] val(a.ns@, q, e) < q.vars[V_GPR + r] by {
                        assert(val(a.ns@, q, len) == q.vars[V_GPR + r]);
                        assert(val(a.ns@, q, f.t) == op_val(Op::Lt, val(a.ns@, q, e), val(a.ns@, q, len)));
                    }
                }
                Some(e)
            } else {
                None
            },
            _ => None,
        },
        _ => None,
    }
}

fn same(x: Option<usize>, y: Option<usize>) -> (r: bool)
    ensures r ==> x == y,
{
    match (x, y) {
        (None, None) => true,
        (Some(i), Some(j)) => i == j,
        _ => false,
    }
}

/// Byte elements: the index is `rest + c`, and a fact bounds that very sum.
#[verifier::spinoff_prover]
fn byte_fact(a: &Arena, fs: &Vec<Fact>, r: usize, rest: Option<usize>, c: u64) -> (found: bool)
    requires a.wf(), facts_in(a.ns@, fs@), r < 16, rest matches Some(i) ==> a.has(i),
    ensures found ==> forall|q: Rho| q.vars.len() >= V_CUT && facts_ok(a.ns@, q, fs@)
        ==> #[trigger] wrap(oval(a.ns@, q, rest) + c) < q.vars[V_GPR + r],
{
    hide(wrap);
    let mut k: usize = 0;
    while k < fs.len()
        invariant a.wf(), facts_in(a.ns@, fs@), r < 16, rest matches Some(i) ==> a.has(i), k <= fs@.len(),
        decreases fs.len() - k,
    {
        let f = fs[k];
        proof { assert(a.has(fs@[k as int].t)); }
        if let Some(e) = bound_of(a, f, r) {
            let le = lin(a, e, 4);
            if le.c == c && ((same(le.x, rest) && le.y.is_none()) || (same(le.y, rest) && le.x.is_none())) {
                proof {
                    assert forall|q: Rho| q.vars.len() >= V_CUT && facts_ok(a.ns@, q, fs@)
                        implies #[trigger] wrap(oval(a.ns@, q, rest) + c) < q.vars[V_GPR + r] by {
                        assert(val(a.ns@, q, fs@[k as int].t) == fs@[k as int].v);
                        assert(val(a.ns@, q, e) < q.vars[V_GPR + r]);
                        assert(oval(a.ns@, q, le.x) + oval(a.ns@, q, le.y) == oval(a.ns@, q, rest));
                    }
                }
                return true;
            }
        }
        k = k + 1;
    }
    false
}

/// Wider elements: the offset is `i * w`, and a fact bounds `i`.
#[verifier::spinoff_prover]
fn elem_fact(a: &Arena, fs: &Vec<Fact>, r: usize, s: usize, w: u8) -> (found: Option<usize>)
    requires a.wf(), facts_in(a.ns@, fs@), r < 16, a.has(s),
    ensures found matches Some(i) ==> a.has(i)
        && (forall|q: Rho| #[trigger] val(a.ns@, q, s) == wrap(val(a.ns@, q, i) * w))
        && (forall|q: Rho| q.vars.len() >= V_CUT && facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, i) < q.vars[V_GPR + r]),
{
    proof { assert(node_ok(a.ns@[s as int], s as int)); }
    let (i, kw) = match a.ns[s] { Node::Bin(Op::Mul, i, kw) => (i, kw), _ => return None };
    match a.ns[kw] {
        Node::Const(v) => if v != w as u64 { return None; },
        _ => return None,
    }
    let mut k: usize = 0;
    while k < fs.len()
        invariant
            a.wf(), facts_in(a.ns@, fs@), r < 16, a.has(s), a.has(i), a.has(kw), i < s, kw < s,
            a.ns@[s as int] == Node::Bin(Op::Mul, i, kw), a.ns@[kw as int] == Node::Const(w as u64), k <= fs@.len(),
        decreases fs.len() - k,
    {
        let f = fs[k];
        proof { assert(a.has(fs@[k as int].t)); }
        if let Some(e) = bound_of(a, f, r) {
            if e == i {
                proof {
                    assert forall|q: Rho| #[trigger] val(a.ns@, q, s) == wrap(val(a.ns@, q, i) * w) by {
                        assert(val(a.ns@, q, kw) == w);
                        assert(val(a.ns@, q, s) == op_val(Op::Mul, val(a.ns@, q, i), val(a.ns@, q, kw)));
                    }
                    assert forall|q: Rho| q.vars.len() >= V_CUT && facts_ok(a.ns@, q, fs@)
                        implies #[trigger] val(a.ns@, q, i) < q.vars[V_GPR + r] by {
                        assert(val(a.ns@, q, fs@[k as int].t) == fs@[k as int].v);
                    }
                }
                return Some(i);
            }
        }
        k = k + 1;
    }
    None
}

pub proof fn lemma_byte_inside(p: u64, len: u64, rest: int, c: u64, at: u64)
    requires p + len <= 0x1_0000_0000_0000_0000, at == wrap(p + rest + c), wrap(rest + c) < len,
    ensures p <= at && at + 1 <= p + len,
{
    let e = wrap(rest + c);
    lemma_add_wrap_r(p as int, rest + c);
    assert(wrap(p + e) == at);
    lemma_wrap_id((p + e) as u64);
}

proof fn lemma_elem_inside(p: u64, len: u64, i: u64, w: u8, c: u64, n: u8, sv: u64, at: u64)
    requires p + len * w <= 0x1_0000_0000_0000_0000, i < len, n >= 1, sv == wrap(i * w), c + n <= w, at == wrap(p + sv + c),
    ensures p <= at && at + n <= p + len * w,
{
    assert(0 <= i * w && i * w + w <= len * w) by (nonlinear_arith) requires 0 <= i < len, 0 <= w;
    let o = (i * w) as u64;
    lemma_wrap_id(o);
    lemma_wrap_id((p + o + c) as u64);
}

/// A region does not wrap.
proof fn lemma_rg_end(g: Rg, lay: Layout, s0: MState)
    requires rg_ok(g, lay, s0), crate::tv_mem::para(g),
    ensures
        s0.gpr[g.p as int] + rg_len(g, s0) * g.w <= 0x1_0000_0000_0000_0000,
        g.w == 1 ==> rg_len(g, s0) * g.w == rg_len(g, s0),
{
}

/// The access of `n` bytes at `at` lies in region `g`.
#[verifier::spinoff_prover]
pub fn in_rg(a: &Arena, fs: &Vec<Fact>, g: Rg, at: usize, n: u8) -> (r: bool)
    requires a.wf(), a.has(at), facts_in(a.ns@, fs@), n_ok(n),
    ensures r ==> forall|q: Rho, lay: Layout, s0: MState|
        #![trigger pin(q, lay, s0), val(a.ns@, q, at)]
        pin(q, lay, s0) && rg_ok(g, lay, s0) && facts_ok(a.ns@, q, fs@) ==> inside(q, g, s0, val(a.ns@, q, at), n),
{
    hide(wrap);
    hide(rg_ok);
    if g.p >= 16 || !(g.w == 1 || g.w == 2 || g.w == 4 || g.w == 8) {
        return false;
    }
    let lr = match g.len { RLen::Reg(r) => if r < 16 { Some(r) } else { return false }, RLen::Fix(_) | RLen::One => None, RLen::Rom { .. } | RLen::Arg(_) => return false };
    let l = lin(a, at, 4);
    // the atom that is the region's address
    let var = V_GPR + g.p;
    let is_p = |x: Option<usize>| -> (b: bool)
        requires x matches Some(i) ==> i < a.ns@.len(),
        ensures b ==> x is Some && a.ns@[x->Some_0 as int] == Node::Var(var),
    {
        match x {
            Some(i) => match a.ns[i] { Node::Var(k) => k == var, _ => false },
            None => false,
        }
    };
    let rest = if is_p(l.x) { l.y } else if is_p(l.y) { l.x } else { return false };
    proof {
        assert forall|q: Rho, lay: Layout, s0: MState| #[trigger] pin(q, lay, s0) && rg_ok(g, lay, s0)
            implies val(a.ns@, q, at) == wrap(s0.gpr[g.p as int] + oval(a.ns@, q, rest) + l.c) by {
            let p = s0.gpr[g.p as int];
            assert(q.vars[V_GPR + g.p as int] == p);
            assert(oval(a.ns@, q, l.x) + oval(a.ns@, q, l.y) == p + oval(a.ns@, q, rest));
        }
    }
    let c = l.c;
    let fixed: bool = match g.len {
        RLen::Fix(len) => rest.is_none() && match (c.checked_add(n as u64), len.checked_mul(g.w as u64)) {
            (Some(end), Some(size)) => end <= size,
            _ => false,
        },
        RLen::One => rest.is_none() && c <= g.w as u64 && n as u64 <= g.w as u64 - c,
        RLen::Reg(_) | RLen::Rom { .. } | RLen::Arg(_) => false,
    };
    if fixed {
        proof {
            assert forall|q: Rho, lay: Layout, s0: MState| #![trigger pin(q, lay, s0), val(a.ns@, q, at)]
                pin(q, lay, s0) && rg_ok(g, lay, s0) && facts_ok(a.ns@, q, fs@) implies inside(q, g, s0, val(a.ns@, q, at), n) by {
                let p = s0.gpr[g.p as int];
                lemma_rg_end(g, lay, s0);
                if let RLen::Fix(len) = g.len { assert(c + n <= len * g.w); assert(rg_len(g, s0) == len); }
                assert(c + n <= rg_len(g, s0) * g.w);
                assert(p + rg_len(g, s0) * g.w <= 0x1_0000_0000_0000_0000);
                lemma_wrap_id((p + c) as u64);
                assert(val(a.ns@, q, at) == p + c);
            }
        }
        return true;
    }
    let r = match lr { Some(r) => r, None => return false };
    if g.w == 1 {
        if n != 1 || !byte_fact(a, fs, r, rest, c) {
            return false;
        }
        proof {
            assert forall|q: Rho, lay: Layout, s0: MState| #![trigger pin(q, lay, s0), val(a.ns@, q, at)]
                pin(q, lay, s0) && rg_ok(g, lay, s0) && facts_ok(a.ns@, q, fs@) implies inside(q, g, s0, val(a.ns@, q, at), n) by {
                let p = s0.gpr[g.p as int];
                lemma_rg_end(g, lay, s0);
                assert(rg_len(g, s0) * g.w == s0.gpr[r as int]);
                assert(p + rg_len(g, s0) * g.w <= 0x1_0000_0000_0000_0000);
                assert(q.vars[V_GPR + r as int] == s0.gpr[r as int]);
                assert(wrap(oval(a.ns@, q, rest) + c) < s0.gpr[r as int]);
                lemma_byte_inside(p, s0.gpr[r as int], oval(a.ns@, q, rest), c, val(a.ns@, q, at));
            }
        }
        true
    } else {
        let s = match rest { Some(s) => s, None => return false };
        if c > g.w as u64 || n as u64 > g.w as u64 - c {
            return false;
        }
        let i = match elem_fact(a, fs, r, s, g.w) { Some(i) => i, None => return false };
        proof {
            assert forall|q: Rho, lay: Layout, s0: MState| #![trigger pin(q, lay, s0), val(a.ns@, q, at)]
                pin(q, lay, s0) && rg_ok(g, lay, s0) && facts_ok(a.ns@, q, fs@) implies inside(q, g, s0, val(a.ns@, q, at), n) by {
                let p = s0.gpr[g.p as int];
                lemma_rg_end(g, lay, s0);
                assert(q.vars[V_GPR + r as int] == s0.gpr[r as int]);
                assert(val(a.ns@, q, i) < s0.gpr[r as int]);
                lemma_elem_inside(p, s0.gpr[r as int], val(a.ns@, q, i), g.w, c, n, val(a.ns@, q, s), val(a.ns@, q, at));
            }
        }
        true
    }
}

/// `[at, at + n)` does not wrap, is mapped, and holds no byte private to the call.
pub open spec fn off_own(may: ISet<(u64, bool)>, lay: Layout, s: MState, at: u64, n: u8) -> bool {
    at + n <= 0x1_0000_0000_0000_0000 && mapped(s, at, n as nat) && forall|b: u64| at <= b < at + n ==> !priv_at(may, lay, b)
}

/// Such bytes are the last cut's under the writes since.
#[verifier::spinoff_prover]
pub proof fn lemma_off_read(ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, log: Seq<Wr>, s: MState, at: u64, n: u8)
    requires off_own(q.may, lay, s, at, n), mem_now(ns, q, lay, s0, log, s),
    ensures le_bytes(s.mem, at, n as nat) == le_bytes(lmem(ns, q, log), at, n as nat),
{
    let m = lmem(ns, q, log);
    assert forall|j: int| 0 <= j < n implies s.mem[#[trigger] wrap(at + j)] == m[wrap(at + j)] by {
        lemma_wrap_id((at + j) as u64);
        assert(!priv_at(q.may, lay, (at + j) as u64));
    }
    crate::mem_run::lemma_le_same(s.mem, m, at, n as nat);
}

/// A region's bytes are mapped and off the stack.
#[verifier::spinoff_prover]
pub proof fn lemma_rg_bytes(may: ISet<(u64, bool)>, lay: Layout, s0: MState, s: MState, g: Rg, at: u64, n: u8)
    requires mem_rel(lay, s0, s), rg_ok(g, lay, s0), s0.gpr[g.p as int] <= at, at + n <= s0.gpr[g.p as int] + rg_len(g, s0) * g.w,
    ensures off_own(may, lay, s, at, n),
{
    let p = s0.gpr[g.p as int];
    let end = p + rg_len(g, s0) * g.w;
    assert forall|j: int| 0 <= j < n implies s.mem.dom().contains(#[trigger] wrap(at + j)) by {
        lemma_wrap_id((at + j) as u64);
        assert(rg_has(g, s0, (at + j) as u64));
    }
    assert forall|b: u64| at <= b < at + n implies !priv_at(may, lay, b) by { assert(rg_has(g, s0, b)); }
}

/// A permission of the path that covers an access: the `z` bytes at the term `p`, and the access is `c` bytes in.
#[derive(Clone, Copy)]
pub struct Per { pub p: usize, pub z: u64, pub c: u64 }

/// The `n` bytes at `at` are among those of `d`, which `may` lets the run read, and write if `w`.
pub open spec fn can_is(ns: Seq<Node>, q: Rho, at: usize, n: u8, w: bool, d: Per) -> bool {
    &&& d.c + n <= d.z && may_at(q.may, val(ns, q, d.p), d.z, false) && (w ==> may_at(q.may, val(ns, q, d.p), d.z, true))
    &&& val(ns, q, at) == val(ns, q, d.p) + d.c && may_at(q.may, val(ns, q, at), n as u64, false) && (w ==> may_at(q.may, val(ns, q, at), n as u64, true))
}

pub proof fn lemma_can_is(ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, at: usize, n: u8, w: bool, w2: bool, d: Per)
    requires pin(q, lay, s0), may_at(q.may, val(ns, q, d.p), d.z, w2), w ==> w2, val(ns, q, at) == wrap(val(ns, q, d.p) + d.c), n_ok(n), d.c + n <= d.z,
    ensures can_is(ns, q, at, n, w, d),
{
    let p = val(ns, q, d.p);
    assert(may_ok(q.may, lay, s0));
    lemma_wrap_id((p + d.c) as u64);
    assert forall|b: u64| p <= b < p + d.z implies #[trigger] q.may.contains((b, false)) by { assert(q.may.contains((b, w2))); }
}

/// One fact of the path lets the run read the `n` bytes at `at`, and if `w` write them.
#[verifier::spinoff_prover]
fn can_one(a: &Arena, fs: &Vec<Fact>, at: usize, n: u8, w: bool) -> (r: Option<Per>)
    requires a.wf(), a.has(at), facts_in(a.ns@, fs@), n_ok(n),
    ensures r matches Some(d) ==> a.has(d.p) && forall|q: Rho, lay: Layout, s0: MState| #![trigger pin(q, lay, s0), can_is(a.ns@, q, at, n, w, d)]
        pin(q, lay, s0) && facts_ok(a.ns@, q, fs@) ==> can_is(a.ns@, q, at, n, w, d),
{
    hide(pin);
    hide(may_at);
    hide(can_is);
    let mut k: usize = 0;
    while k < fs.len()
        invariant a.wf(), a.has(at), facts_in(a.ns@, fs@), n_ok(n), k <= fs@.len(),
        decreases fs.len() - k,
    {
        let (t, v) = (fs[k].t, fs[k].v);
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        if v == 1 {
            if let Node::Can(w2, p, l) = a.ns[t] {
                proof { assert(node_ok(a.ns@[t as int], t as int)); }
                if w2 || !w {
                    if let (Some(z), Some(c)) = (as_const(a, l), crate::tv_ret::x_off(a, at, p)) {
                        if c <= z && n as u64 <= z - c {
                            let d = Per { p, z, c };
                            proof {
                                lemma_node_const(*a, l, z);
                                assert forall|q: Rho, lay: Layout, s0: MState| #![trigger pin(q, lay, s0), can_is(a.ns@, q, at, n, w, d)]
                                    pin(q, lay, s0) && facts_ok(a.ns@, q, fs@) implies can_is(a.ns@, q, at, n, w, d) by {
                                    assert(val(a.ns@, q, fs@[k as int].t) == 1);
                                    assert(val(a.ns@, q, l) == z);
                                    assert(may_at(q.may, val(a.ns@, q, p), z, w2));
                                    lemma_can_is(a.ns@, q, lay, s0, at, n, w, w2, d);
                                }
                            }
                            return Some(d);
                        }
                    }
                }
            }
        }
        k += 1;
    }
    None
}

/// `may` lets the run write the first `o` bytes from `x` on, counted round.
spec fn puts(may: ISet<(u64, bool)>, x: u64, o: int) -> bool { forall|j: int| 0 <= j < o ==> may.contains((#[trigger] wrap(x + j), true)) }

/// The bytes from `e` on of the `z` at `p` that may be written are those from `o` on at `x`.
proof fn lemma_puts(may: ISet<(u64, bool)>, x: u64, o: u64, p: u64, z: u64, c: u64, e: u64)
    requires puts(may, x, o as int), may_at(may, p, z, true), x == wrap(p + c), e == wrap(c + o), e < z,
    ensures puts(may, x, o + z - e),
{
    let m = 0x1_0000_0000_0000_0000int;
    assert forall|j: int| 0 <= j < o + z - e implies may.contains((#[trigger] wrap(x + j), true)) by {
        if j >= o {
            let b = p + e + (j - o);
            let (h, i): (int, int) = (if p + c >= m { 1 } else { 0 }, if c + o >= m { 1 } else { 0 });
            assert(x == p + c - h * m) by (nonlinear_arith) requires x == wrap(p + c), h == (if p + c >= m { 1int } else { 0int }), m == 0x1_0000_0000_0000_0000int;
            assert(e == c + o - i * m) by (nonlinear_arith) requires e == wrap(c + o), i == (if c + o >= m { 1int } else { 0int }), m == 0x1_0000_0000_0000_0000int;
            assert(x + j == b + (i - h) * m) by (nonlinear_arith) requires x == p + c - h * m, e == c + o - i * m, b == p + e + (j - o);
            vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(i - h, b, m);
            assert(m * (i - h) + b == x + j) by (nonlinear_arith) requires x + j == b + (i - h) * m;
            lemma_wrap_id(b as u64);
            assert(wrap(x + j) == b as u64);
            assert(may.contains((b as u64, true)));
        }
    }
}

/// How many bytes from `o` on at `at` one fact lets the run write.
fn part_w(a: &Arena, fs: &Vec<Fact>, at: usize, o: u64) -> (r: u64)
    requires a.wf(), a.has(at), facts_in(a.ns@, fs@),
    ensures forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) && puts(q.may, val(a.ns@, q, at), o as int) ==> puts(q.may, val(a.ns@, q, at), o + r),
{
    let mut k: usize = 0;
    while k < fs.len()
        invariant a.wf(), a.has(at), facts_in(a.ns@, fs@), k <= fs@.len(),
        decreases fs.len() - k,
    {
        let (t, v) = (fs[k].t, fs[k].v);
        proof { assert(fs@[k as int].t < a.ns@.len()); }
        if v == 1 {
            if let Node::Can(true, p, l) = a.ns[t] {
                proof { assert(node_ok(a.ns@[t as int], t as int)); }
                if let (Some(z), Some(c)) = (as_const(a, l), crate::tv_ret::x_off(a, at, p)) {
                    let e = c.wrapping_add(o);
                    if e < z {
                        proof {
                            lemma_node_const(*a, l, z);
                            assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) && puts(q.may, val(a.ns@, q, at), o as int) implies puts(q.may, val(a.ns@, q, at), o + (z - e)) by {
                                assert(val(a.ns@, q, fs@[k as int].t) == 1);
                                assert(val(a.ns@, q, l) == z);
                                assert(may_at(q.may, val(a.ns@, q, p), z, true));
                                lemma_puts(q.may, val(a.ns@, q, at), o, val(a.ns@, q, p), z, c, e);
                            }
                        }
                        return z - e;
                    }
                }
            }
        }
        k += 1;
    }
    0
}

/// Facts of the path let the run write the `n` bytes at `at`, one some of them and another the next: LLVM makes one store of two to neighbouring fields.
fn parts_w(a: &Arena, fs: &Vec<Fact>, at: usize, n: u8) -> (r: bool)
    requires a.wf(), a.has(at), facts_in(a.ns@, fs@),
    ensures r ==> forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) ==> puts(q.may, val(a.ns@, q, at), n as int),
{
    let mut o: u64 = 0;
    while o < n as u64
        invariant a.wf(), a.has(at), facts_in(a.ns@, fs@), o <= n, forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) ==> puts(q.may, val(a.ns@, q, at), o as int),
        decreases n - o,
    {
        let d = part_w(a, fs, at, o);
        if d == 0 { return false; }
        if d >= n as u64 - o {
            proof { assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies puts(q.may, val(a.ns@, q, at), n as int) by { assert(puts(q.may, val(a.ns@, q, at), o + d)); } }
            return true;
        }
        o = o + d;
    }
    true
}

proof fn lemma_can_parts(ns: Seq<Node>, q: Rho, at: usize, n: u8, d: Per)
    requires can_is(ns, q, at, n, false, d), puts(q.may, val(ns, q, at), n as int),
    ensures can_is(ns, q, at, n, true, Per { p: at, z: n as u64, c: 0 }),
{
    let x = val(ns, q, at);
    assert forall|b: u64| x <= b < x + n implies #[trigger] q.may.contains((b, true)) by { lemma_wrap_id(b); assert(wrap(x + (b - x)) == b); }
}

/// The path lets the run read the `n` bytes at `at`, and if `w` write them.
pub fn can_at(a: &Arena, fs: &Vec<Fact>, at: usize, n: u8, w: bool) -> (r: Option<Per>)
    requires a.wf(), a.has(at), facts_in(a.ns@, fs@), n_ok(n),
    ensures r matches Some(d) ==> a.has(d.p) && forall|q: Rho, lay: Layout, s0: MState| #![trigger pin(q, lay, s0), can_is(a.ns@, q, at, n, w, d)]
        pin(q, lay, s0) && facts_ok(a.ns@, q, fs@) ==> can_is(a.ns@, q, at, n, w, d),
{
    if let Some(d) = can_one(a, fs, at, n, w) { return Some(d); }
    if !w || n == 1 { return None; }
    // one fact says that the bytes do not go round
    let e = can_one(a, fs, at, n, false)?;
    if !parts_w(a, fs, at, n) { return None; }
    let d = Per { p: at, z: n as u64, c: 0 };
    proof {
        assert forall|q: Rho, lay: Layout, s0: MState| #![trigger pin(q, lay, s0), can_is(a.ns@, q, at, n, w, d)] pin(q, lay, s0) && facts_ok(a.ns@, q, fs@) implies can_is(a.ns@, q, at, n, w, d) by {
            assert(can_is(a.ns@, q, at, n, false, e));
            lemma_can_parts(a.ns@, q, at, n, e);
        }
    }
    Some(d)
}

/// Bytes that `may` allows are mapped, not private, and writable if they may be written.
pub proof fn lemma_can_bytes(q: Rho, lay: Layout, s0: MState, s: MState, at: u64, n: u8, w: bool)
    requires pin(q, lay, s0), mem_rel(lay, s0, s), may_at(q.may, at, n as u64, false), w ==> may_at(q.may, at, n as u64, true),
    ensures off_own(q.may, lay, s, at, n), w ==> writable(s, at, n as nat),
{
    assert(may_ok(q.may, lay, s0));
    assert forall|j: int| 0 <= j < n implies s.mem.dom().contains(#[trigger] wrap(at + j)) && (w ==> s.wr.contains(wrap(at + j))) by {
        lemma_wrap_id((at + j) as u64);
        assert(q.may.contains(((at + j) as u64, false)));
        if w { assert(q.may.contains(((at + j) as u64, true))); }
    }
}

/// Some region of `gs`, or a permission of the path, holds the access.
#[verifier::spinoff_prover]
pub fn in_rgs(a: &Arena, gs: &Vec<Rg>, fs: &Vec<Fact>, at: usize, n: u8) -> (r: bool)
    requires a.wf(), a.has(at), facts_in(a.ns@, fs@), n_ok(n),
    ensures r ==> forall|q: Rho, lay: Layout, s0: MState, s: MState|
        #![trigger pin(q, lay, s0), mem_rel(lay, s0, s), val(a.ns@, q, at)]
        pin(q, lay, s0) && q.gs == gs@ && facts_ok(a.ns@, q, fs@) && mem_rel(lay, s0, s) ==> off_own(q.may, lay, s, val(a.ns@, q, at), n),
{
    hide(rg_ok);
    hide(mem_rel);
    hide(off_own);
    hide(inside);
    let mut k: usize = 0;
    while k < gs.len()
        invariant a.wf(), a.has(at), facts_in(a.ns@, fs@), n_ok(n), k <= gs@.len(),
        decreases gs.len() - k,
    {
        let g = gs[k];
        if in_rg(a, fs, g, at, n) || crate::tv_rg_sum::in_sum(a, fs, g, at, n) {
            proof {
                assert forall|q: Rho, lay: Layout, s0: MState, s: MState|
                    #![trigger pin(q, lay, s0), mem_rel(lay, s0, s), val(a.ns@, q, at)]
                    pin(q, lay, s0) && q.gs == gs@ && facts_ok(a.ns@, q, fs@) && mem_rel(lay, s0, s) implies off_own(q.may, lay, s, val(a.ns@, q, at), n) by {
                    assert(rg_ok(gs@[k as int], lay, s0));
                    let v = val(a.ns@, q, at);
                    assert(inside(q, g, s0, v, n));
                    reveal(inside);
                    lemma_rg_bytes(q.may, lay, s0, s, g, v, n);
                }
            }
            return true;
        }
        k = k + 1;
    }
    if let Some(d) = can_at(a, fs, at, n, false) {
        proof {
            assert forall|q: Rho, lay: Layout, s0: MState, s: MState|
                #![trigger pin(q, lay, s0), mem_rel(lay, s0, s), val(a.ns@, q, at)]
                pin(q, lay, s0) && q.gs == gs@ && facts_ok(a.ns@, q, fs@) && mem_rel(lay, s0, s) implies off_own(q.may, lay, s, val(a.ns@, q, at), n) by {
                assert(can_is(a.ns@, q, at, n, false, d));
                lemma_can_bytes(q, lay, s0, s, val(a.ns@, q, at), n, false);
            }
        }
        return true;
    }
    false
}

/// An access of at most eight bytes is a word.
pub proof fn lemma_le_word(m: Map<u64, u8>, a: u64, n: u8)
    requires n_ok(n),
    ensures le_bytes(m, a, n as nat) <= u64::MAX,
{
    reveal_with_fuel(le_bytes, 9);
}

// ---- the read ----

/// `rsp0 + c` is above the return address, where argument words are.
fn at_arg(c: u64) -> bool { 8 <= c && c < 8 + 8 * (V_CUT - V_ARG) as u64 }

/// What a known index adds to the base; 0 without one.
fn past(a: &Arena, m: &MS, mm: Mem) -> (r: Option<u64>)
    requires a.wf(), m.g@.len() == 16, forall|j: int| 0 <= j < 16 ==> #[trigger] m.g@[j] < a.ns@.len(),
{
    match mm.index {
        None => Some(0),
        Some(g) => {
            let i = gix(g);
            proof { assert(m.g@[i as int] < a.ns@.len()); }
            match as_const(a, m.g[i]) { Some(x) => Some(x.wrapping_mul(mm.scale as u64)), None => None }
        },
    }
}

/// `rsp0 + c` for a base that is a number and an index that is an address of the frame: LLVM puts either in either place.
fn turned(a: &Arena, m: &MS, mm: Mem) -> (r: Option<u64>)
    requires a.wf(), m.g@.len() == 16, forall|j: int| 0 <= j < 16 ==> #[trigger] m.g@[j] < a.ns@.len(),
{
    let (b, x) = match (mm.base, mm.index) { (Some(b), Some(x)) => (gix(b), gix(x)), _ => return None };
    proof { assert(m.g@[b as int] < a.ns@.len() && m.g@[x as int] < a.ns@.len()); }
    if mm.scale != 1 { return None; }
    Some(resolve(a, m.g[x])?.wrapping_add(as_const(a, m.g[b])?))
}

/// Whether the operand is memory whose base is not an address in the stack frame, or which is in a hole of it or above it.
pub fn off_stack(a: &Arena, stk: u64, m: &MS, src: Opnd) -> (r: bool)
    requires a.wf(), ms_in(a.ns@, stk, *m),
    ensures r ==> src is Mem,
{
    match src {
        Opnd::Mem(mm) => mm.rip || match mm.base {
            Some(g) => {
                let i = gix(g);
                proof { assert(m.g@[i as int] < a.ns@.len()); }
                match resolve(a, m.g[i]) { Some(c) => m.hs.len() > 0 && (match past(a, m, mm) { Some(x) => at_hole(&m.hs, c.wrapping_add(x).wrapping_add(i2u(mm.disp))), None => true }) || mm.index.is_none() && at_arg(c.wrapping_add(i2u(mm.disp))), None => match turned(a, m, mm) {
                    Some(c) => m.hs.len() > 0 && at_hole(&m.hs, c.wrapping_add(i2u(mm.disp))),
                    None => true,
                } }
            },
            None => true,
        },
        _ => false,
    }
}

/// What an operand off the stack frame reads: `t`'s value at `ad`. A RIP-relative one counts from `next`, the address of image offset `to`.
pub open spec fn reads(gs: Seq<Rg>, fs: Seq<Fact>, n0: Seq<Node>, m: MS, stk: u64, mm: Mem, w: Width, to: u64, n1: Seq<Node>, t: usize, ad: usize) -> bool {
    forall|q: Rho, lay: Layout, s0: MState, s: MState, next: u64|
        #![trigger rel(n0, q, lay, s0, m, stk, s), read_opnd(s, Opnd::Mem(mm), w, next)]
        rel(n0, q, lay, s0, m, stk, s) && q.gs == gs && facts_ok(n0, q, fs) && (mm.rip ==> next == wrap(lay.base + to)) ==>
            read_opnd(s, Opnd::Mem(mm), w, next) == Some((val(n1, q, t), seq![Leak::Rd(val(n1, q, ad), width_bytes(w))]))
}

/// `base + (to + d)`, each sum cut, is `(base + to) + d`.
proof fn lemma_rip_sum(base: u64, to: u64, d: int)
    ensures wrap(base + wrap(to + d)) == wrap(wrap(base + to) + d),
{
    lemma_add_wrap_r(base as int, to + d);
    lemma_add_wrap_l(base + to, d);
}

/// The address of any operand.
#[verifier::spinoff_prover]
fn sym_addr(a: &mut Arena, stk: u64, m: &MS, mm: Mem, to: u64) -> (t: usize)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *m),
    ensures
        grew(*old(a), *final(a), t),
        forall|q: Rho, lay: Layout, s0: MState, s: MState, next: u64|
            #![trigger rel(old(a).ns@, q, lay, s0, *m, stk, s), ea(s, mm, next)]
            rel(old(a).ns@, q, lay, s0, *m, stk, s) && (mm.rip ==> next == wrap(lay.base + to)) ==> val(final(a).ns@, q, t) == ea(s, mm, next),
{
    hide(op_val);
    hide(mrel);
    hide(wrap);
    hide(ea);
    if !mm.rip { return sym_ea(a, stk, m, mm); }
    let ghost a0 = *a;
    let b = intern(a, Node::Var(V_BASE));
    let ghost a1 = *a;
    let k = to.wrapping_add(i2u(mm.disp));
    proof { assert(k == wrap(to + mm.disp)) by { reveal(wrap); lemma_add_wrap_r(to as int, mm.disp as int); } }
    let t = bin_c(a, Op::Add, b, k, FUEL);
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState, next: u64|
            #![trigger rel(a0.ns@, q, lay, s0, *m, stk, s), ea(s, mm, next)]
            rel(a0.ns@, q, lay, s0, *m, stk, s) && next == wrap(lay.base + to) implies val(a.ns@, q, t) == ea(s, mm, next) by {
            assert(q.vars[0] == lay.base && q.vars.len() >= V_CUT) by { reveal(mrel); }
            assert(a1.ns@[b as int] == Node::Var(V_BASE));
            assert(val(a1.ns@, q, b) == lay.base);
            assert(val(a.ns@, q, t) == wrap(lay.base + k)) by { reveal(op_val); }
            lemma_rip_sum(lay.base, to, mm.disp as int);
            assert(ea(s, mm, next) == wrap(next + mm.disp)) by { reveal(ea); }
        }
    }
    t
}

/// The address if the access is allowed, else what the facts make of it, if it is allowed there: the last lap of a loop has its counter as a number, by which MIR may have named the place.
fn allowed(a: &mut Arena, gs: &Vec<Rg>, fs: &Vec<Fact>, ad: usize, n: u8) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(ad), facts_in(old(a).ns@, fs@), n_ok(n),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(t) ==> {
            &&& final(a).has(t)
            &&& forall|q: Rho| facts_ok(old(a).ns@, q, fs@) ==> #[trigger] val(final(a).ns@, q, t) == val(old(a).ns@, q, ad)
            &&& forall|q: Rho, lay: Layout, s0: MState, s: MState| #![trigger pin(q, lay, s0), mem_rel(lay, s0, s), val(old(a).ns@, q, ad)]
                pin(q, lay, s0) && q.gs == gs@ && facts_ok(old(a).ns@, q, fs@) && mem_rel(lay, s0, s) ==> off_own(q.may, lay, s, val(old(a).ns@, q, ad), n)
        },
{
    hide(mem_rel);
    hide(off_own);
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    if in_rgs(a, gs, fs, ad, n) || crate::tv_step_tab::in_can(a, fs, ad, n) { return Some(ad); }
    let t = crate::tv_mx::simp(a, fs, ad, 16);
    proof { lemma_ext(a0, *a); lemma_facts_ext(a0, *a, fs@); }
    if t == ad || !in_rgs(a, gs, fs, t, n) { return None; }
    proof {
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #![trigger pin(q, lay, s0), mem_rel(lay, s0, s), val(a0.ns@, q, ad)]
            pin(q, lay, s0) && q.gs == gs@ && facts_ok(a0.ns@, q, fs@) && mem_rel(lay, s0, s) implies off_own(q.may, lay, s, val(a0.ns@, q, ad), n) by {
            assert(facts_ok(a.ns@, q, fs@));
            assert(val(a.ns@, q, t) == val(a0.ns@, q, ad));
        }
    }
    Some(t)
}

/// `allowed`, by the name that MIR has for the place (`tv_named`).
pub fn by_facts(a: &mut Arena, gs: &Vec<Rg>, fs: &Vec<Fact>, ad: usize, n: u8) -> (r: Option<usize>)
    requires old(a).wf(), old(a).has(ad), facts_in(old(a).ns@, fs@), n_ok(n),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(t) ==> {
            &&& final(a).has(t)
            &&& forall|q: Rho| facts_ok(old(a).ns@, q, fs@) ==> #[trigger] val(final(a).ns@, q, t) == val(old(a).ns@, q, ad)
            &&& forall|q: Rho, lay: Layout, s0: MState, s: MState| #![trigger pin(q, lay, s0), mem_rel(lay, s0, s), val(old(a).ns@, q, ad)]
                pin(q, lay, s0) && q.gs == gs@ && facts_ok(old(a).ns@, q, fs@) && mem_rel(lay, s0, s) ==> off_own(q.may, lay, s, val(old(a).ns@, q, ad), n)
        },
{
    hide(mem_rel);
    hide(off_own);
    let ghost a0 = *a;
    let r = allowed(a, gs, fs, ad, n)?;
    let ghost a1 = *a;
    proof { lemma_facts_ext(a0, a1, fs@); }
    let t = crate::tv_named::named(a, fs, r);
    proof { lemma_ext_trans(a0, a1, *a); }
    Some(t)
}

/// Read a word of the image or `n` bytes of a region: the value's term and the address's.
#[verifier::spinoff_prover]
pub fn sym_rg_read(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &MS, mm: Mem, w: Width, to: u64) -> (r: Option<(usize, usize)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *m), facts_in(old(a).ns@, fs@), !(w is W16),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((t, ad)) ==> final(a).has(t) && final(a).has(ad) && reads(gs@, fs@, old(a).ns@, *m, stk, mm, w, to, final(a).ns@, t, ad),
{
    hide(mem_rel);
    hide(mapped);
    hide(le_bytes);
    hide(op_val);
    hide(mem_now);
    hide(off_own);
    let ghost a0 = *a;
    let ad = sym_addr(a, stk, m, mm, to);
    let ghost a1 = *a;
    let n = wn_x(w);
    proof { lemma_facts_ext(a0, a1, fs@); }
    let rom = crate::tv_step_ro::sym_rom(a, gs, fs, ad, n);
    let ghost a2 = *a;
    if let Some(t) = rom {
        proof {
            lemma_ext_trans(a0, a1, a2);
            lemma_ext(a1, a2);
            assert forall|q: Rho, lay: Layout, s0: MState, s: MState, next: u64|
                #![trigger rel(a0.ns@, q, lay, s0, *m, stk, s), read_opnd(s, Opnd::Mem(mm), w, next)]
                rel(a0.ns@, q, lay, s0, *m, stk, s) && q.gs == gs@ && facts_ok(a0.ns@, q, fs@) && (mm.rip ==> next == wrap(lay.base + to)) implies
                    read_opnd(s, Opnd::Mem(mm), w, next) == Some((val(a.ns@, q, t), seq![Leak::Rd(val(a.ns@, q, ad), width_bytes(w))])) by {
                lemma_rel_facts(a0.ns@, q, lay, s0, *m, stk, s);
                assert(pin(q, lay, s0)) by { reveal(mrel); }
                assert(same_off(q.gs, q.may, lay, s0, s.mem)) by { reveal(mem_now); }
                assert(val(a1.ns@, q, ad) == ea(s, mm, next));
                assert(facts_ok(a1.ns@, q, fs@));
                assert(n as nat == width_bytes(w));
            }
        }
        return Some((t, ad));
    }
    let ghost ad0 = ad;
    proof { lemma_facts_ext(a1, a2, fs@); lemma_ext(a1, a2); lemma_ext_trans(a0, a1, a2); }
    let ad = by_facts(a, gs, fs, ad, n);
    let ghost ab = a2;
    let ghost a2 = *a;
    proof { lemma_ext_trans(a1, ab, a2); lemma_ext(a1, a2); lemma_facts_ext(a1, a2, fs@); lemma_ext_trans(a0, a1, a2); }
    let ad = ad?;
    proof {
        lemma_ext(a0, a1);
        lemma_lmem_ext(a0, a1, rho0(), m.log@);
        lemma_lmem_ext(a1, a2, rho0(), m.log@);
    }
    let t = log_read(a, gs, fs, &m.log, ad, n)?;
    let ghost read = t;
    // by the name it has: what is known of an address is known by that
    proof { lemma_facts_ext(a2, *a, fs@); }
    let t = crate::tv_was::told(a, fs, t);
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, *a);
        lemma_ext_trans(a1, a2, *a);
        lemma_ext(a1, *a);
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState, next: u64|
            #![trigger rel(a0.ns@, q, lay, s0, *m, stk, s), read_opnd(s, Opnd::Mem(mm), w, next)]
            rel(a0.ns@, q, lay, s0, *m, stk, s) && q.gs == gs@ && facts_ok(a0.ns@, q, fs@) && (mm.rip ==> next == wrap(lay.base + to)) implies
                read_opnd(s, Opnd::Mem(mm), w, next) == Some((val(a.ns@, q, t), seq![Leak::Rd(val(a.ns@, q, ad), width_bytes(w))])) by {
            lemma_rel_facts(a0.ns@, q, lay, s0, *m, stk, s);
            assert(pin(q, lay, s0)) by { reveal(mrel); }
            let v = val(a1.ns@, q, ad0);
            assert(v == ea(s, mm, next));
            assert(facts_ok(a1.ns@, q, fs@) && facts_ok(a2.ns@, q, fs@) && facts_ok(ab.ns@, q, fs@));
            assert(val(ab.ns@, q, ad0) == v);
            assert(val(a2.ns@, q, ad) == v);
            lemma_ext_val(a2, *a, q, ad);
            assert(off_own(q.may, lay, s, v, n));
            lemma_off_read(a0.ns@, q, lay, s0, m.log@, s, v, n);
            lemma_lmem_ext(a0, a1, q, m.log@);
            assert(lmem(a2.ns@, q, m.log@) == lmem(a1.ns@, q, m.log@)) by { lemma_lmem_ext(a1, a2, q, m.log@); }
            assert(le_bytes(lmem(a2.ns@, q, m.log@), v, n as nat) == val(a.ns@, q, read));
            assert(facts_ok(a.ns@, q, fs@));
            assert(val(a.ns@, q, t) == val(a.ns@, q, read));
            assert(val(a.ns@, q, ad) == v);
            assert(n as nat == width_bytes(w));
            assert(mapped(s, v, n as nat)) by { reveal(off_own); }
        }
    }
    Some((t, ad))
}

// ---- the moves ----

/// `tv_step::eff` for a load: under the regions and the facts of the path.
pub open spec fn eff_rg(gs: Seq<Rg>, fs: Seq<Fact>, n0: Seq<Node>, m0: MS, n1: Seq<Node>, m1: MS, stk: u64, i: Instr, l: nat,
    ev: Seq<SL>) -> bool {
    forall|q: Rho, lay: Layout, s0: MState, s: MState| q.gs == gs && facts_ok(n0, q, fs)
        && #[trigger] pre(n0, q, lay, s0, m0, stk, s) ==> eff_at(n1, m1, i, l, Go::On, None, ev, q, lay, s0, s)
}

/// The instructions this file steps: MOV (`src_w == w`, not signed), MOVZX and MOVSX from memory to a register.
pub open spec fn load_instr(i: Instr, signed: bool, w: Width, src_w: Width, dst: Gpr, mm: Mem) -> bool {
    ||| i == (Instr::Mov { w, dst: Opnd::Reg(dst), src: Opnd::Mem(mm) }) && !signed && src_w == w
    ||| i == Instr::Movx { signed, w, src_w, dst, src: Opnd::Mem(mm) }
}

proof fn lemma_exec_load(fs: u64, i: Instr, signed: bool, w: Width, src_w: Width, dst: Gpr, mm: Mem, s: MState, v: u64, y: u64,
    rl: Seq<Leak>, s2: MState, wl: Seq<Leak>)
    requires
        load_instr(i, signed, w, src_w, dst, mm), !(src_w is W16), !(w is W16), signed ==> !(src_w is W8),
        read_opnd(s, Opnd::Mem(mm), src_w, s.rip) == Some((v, rl)), y == (if signed { wrap(sx(src_w, v as nat)) } else { v }),
        write_opnd(s, Opnd::Reg(dst), w, y, s.rip) == Some((s2, wl)),
    ensures exec_instr(fs, i, s) == Some((s2, rl + wl)), doit(i),
{
    hide(write_opnd);
}

#[verifier::spinoff_prover]
fn sym_load_reg(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, signed: bool, w: Width, src_w: Width,
    dst: Gpr, mm: Mem, l: u64, Ghost(i): Ghost<Instr>) -> (r: Option<(usize, Vec<SL>)>)
    requires
        old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
        load_instr(i, signed, w, src_w, dst, mm),
    ensures
        r matches Some((t, ev)) ==> final(a).wf() && ext(*old(a), *final(a)) && ms_in(final(a).ns@, stk, *final(m))
            && sls_in(final(a).ns@, ev@)
            && eff_rg(gs@, fs@, old(a).ns@, *old(m), final(a).ns@, *final(m), stk, i, l as nat, ev@),
{
    hide(op_val);
    hide(sx);
    hide(mrel);
    hide(read_opnd);
    hide(write_opnd);
    hide(exec_instr);
    hide(sl_vals);
    hide(rd_ev);
    hide(wr_ev);
    if matches!(w, Width::W16) || matches!(src_w, Width::W16) || (signed && matches!(src_w, Width::W8)) {
        return None;
    }
    let ghost a0 = *a;
    let ghost m0 = *m;
    let (t, ad) = match sym_rg_read(a, stk, gs, fs, m, mm, src_w, m.pc + l) { Some(x) => x, None => return None };
    let ghost a1 = *a;
    proof { lemma_rel_ext(a0, a1, stk, m0); }
    let x = if signed { sym_sext(a, src_w, t) } else { t };
    let ghost a2 = *a;
    proof {
        lemma_rel_ext(a1, a2, stk, m0);
        lemma_ext_trans(a0, a1, a2);
    }
    let wr = match sym_write(a, stk, m, Opnd::Reg(dst), w, x) { Some(x) => x, None => return None };
    let ghost m1 = *m;
    m.pc = m.pc + l;
    let n = wn_x(src_w);
    proof {
        lemma_ext_trans(a0, a2, *a);
        lemma_ext_trans(a1, a2, *a);
        lemma_ext(a1, *a);
        assert(ms_in(a.ns@, stk, *m)) by {
            assert(forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a.ns@.len());
        }
    }
    let ev = evs(Some(ad), None, n, Ghost(a.ns@));
    proof {
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
            && #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s) implies eff_at(a.ns@, *m, i, l as nat, Go::On, None, ev@, q, lay, s0, s) by {
            let s1 = at_rip(s, wrap(s.rip + l));
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            lemma_next(lay.base, m0.pc, l as nat);
            lemma_rel_ext(a0, a1, stk, m0);
            lemma_rel_ext(a1, a2, stk, m0);
            assert(rel(a1.ns@, q, lay, s0, m0, stk, s1));
            assert(rel(a2.ns@, q, lay, s0, m0, stk, s1));
            let v = val(a1.ns@, q, t);
            let rl = seq![Leak::Rd(val(a1.ns@, q, ad), width_bytes(src_w))];
            assert(read_opnd(s1, Opnd::Mem(mm), src_w, s1.rip) == Some((v, rl)));
            lemma_read_bound(s1, Opnd::Mem(mm), src_w, s1.rip);
            let y: u64 = if signed { wrap(sx(src_w, v as nat)) } else { v };
            assert(y == val(a2.ns@, q, x));
            let out = write_opnd(s1, Opnd::Reg(dst), w, y, s1.rip);
            assert(out is Some && rel(a.ns@, q, lay, s0, m1, stk, out->Some_0.0) && out->Some_0.0.rip == s1.rip
                && out->Some_0.1 == wr_ev(a.ns@, q, wr, wn(w)));
            let (s2, wl) = out->Some_0;
            assert(wl =~= Seq::<Leak>::empty()) by { reveal(wr_ev); }
            lemma_exec_load(lay.fs, i, signed, w, src_w, dst, mm, s1, v, y, rl, s2, wl);
            lemma_ext_val(a1, *a, q, ad);
            assert(sl_vals(a.ns@, q, ev@) =~= rl + wl) by {
                reveal(rd_ev);
                reveal(wr_ev);
            }
            assert(rebased(lay.base, i) == i);
            lemma_on(a.ns@, m1, *m, stk, m0.pc, l, i, None, ev@, q, lay, s0, s, s2);
        }
    }
    Some((t, ev))
}

/// A load's effect, with `Pc` before its events, is the transfer contract.
pub proof fn lemma_transfers_rg(gs: Seq<Rg>, fs: Seq<Fact>, n0: Seq<Node>, m0: MS, n1: Seq<Node>, m1: MS, stk: u64, i: Instr,
    l: nat, ev: Seq<SL>, ls: Seq<SL>)
    requires eff_rg(gs, fs, n0, m0, n1, m1, stk, i, l, ev), ls == seq![SL::Pc(m0.pc)] + ev,
    ensures transfers(gs, fs, n0, m0, n1, m1, stk, i, l, Go::On, ls),
{
    assert forall|q: Rho, lay: Layout, s0: MState, s: MState| stk <= lay.stk && q.gs == gs && facts_ok(n0, q, fs)
        && #[trigger] msim(n0, q, lay, s0, m0, s) implies
        (step_instr(lay.fs, rebased(lay.base, i), l, s) matches Some((s2, tr)) && tr == sl_vals(n1, q, ls)
            && stepped(n1, q, lay, s0, m1, Go::On, s2)) by {
        assert(pre(n0, q, lay, s0, m0, stk, s));
        let i2 = rebased(lay.base, i);
        let s1 = at_rip(s, wrap(s.rip + l));
        assert(eff_at(n1, m1, i, l, Go::On, None, ev, q, lay, s0, s));
        let (s2, tr) = exec_instr(lay.fs, i2, s1)->Some_0;
        assert(q.vars[0] == lay.base) by { reveal(mrel); }
        assert(step_instr(lay.fs, i2, l, s) == Some((s2, seq![Leak::Pc(s.rip)] + tr))) by {
            assert(seq![Leak::Pc(s.rip)] + Seq::<Leak>::empty() =~= seq![Leak::Pc(s.rip)]);
        }
        assert(sl_vals(n1, q, ls) =~= seq![Leak::Pc(s.rip)] + tr);
    }
}

/// ALU and CMP of a register with a region's element (`tv_step_alu::sym_alu`, the source read through the region).
#[verifier::spinoff_prover]
fn sym_load_alu(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, op: Alu, w: Width, dst: Gpr, mm: Mem, l: u64)
    -> (r: Option<Vec<SL>>)
    requires
        old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some(ev) ==> final(a).wf() && ext(*old(a), *final(a)) && ms_in(final(a).ns@, stk, *final(m))
            && sls_in(final(a).ns@, ev@)
            && eff_rg(gs@, fs@, old(a).ns@, *old(m), final(a).ns@, *final(m), stk,
                Instr::Alu { op, w, dst: Opnd::Reg(dst), src: Opnd::Mem(mm) }, l as nat, ev@),
{
    hide(op_val);
    hide(mrel);
    hide(read_opnd);
    hide(write_opnd);
    hide(alu_val);
    hide(alu_flags);
    hide(sl_vals);
    hide(rd_ev);
    hide(wr_ev);
    hide(exec_instr);
    if matches!(w, Width::W16) || matches!(op, Alu::Adc) || matches!(op, Alu::Sbb) {
        return None;
    }
    let ghost a0 = *a;
    let ghost m0 = *m;
    let (x, rd) = sym_read(a, stk, m, Opnd::Reg(dst), w)?;
    let ghost a1 = *a;
    proof { lemma_rel_ext(a0, a1, stk, m0); }
    proof {
        assert(facts_in(a1.ns@, fs@)) by {
            assert forall|k: int| 0 <= k < fs@.len() implies (#[trigger] fs@[k]).t < a1.ns@.len() by { assert(a0.has(fs@[k].t)); }
        }
    }
    let (y, ad) = sym_rg_read(a, stk, gs, fs, m, mm, w, m.pc + l)?;
    let rd2 = Some(ad);
    let ghost a2 = *a;
    proof {
        lemma_rel_ext(a1, a2, stk, m0);
        lemma_ext_trans(a0, a1, a2);
    }
    let v = sym_val(a, op, w, x, y);
    let ghost a3 = *a;
    proof {
        lemma_ext_trans(a0, a2, a3);
        lemma_ext_trans(a1, a2, a3);
    }
    let fl = sym_flags(a, op, w, x, y, v);
    let ghost a4 = *a;
    proof {
        lemma_ext_trans(a0, a3, a4);
        lemma_ext_trans(a1, a3, a4);
        lemma_ext_trans(a2, a3, a4);
        lemma_rel_ext(a0, a4, stk, m0);
    }
    let writes = !(matches!(op, Alu::Cmp) || matches!(op, Alu::Test));
    let wr = if writes { sym_write(a, stk, m, Opnd::Reg(dst), w, v)? } else { None };
    let ghost m1 = *m;
    m.fl = fl;
    m.pc = m.pc + l;
    let ghost m2 = MS { g: m1.g, fl: m1.fl, stk: m1.stk, pc: m.pc, log: m1.log, x: m1.x, hs: m1.hs };
    let n = wn_x(w);
    proof {
        lemma_ext_trans(a0, a4, *a);
        lemma_ext_trans(a1, a4, *a);
        lemma_ext_trans(a2, a4, *a);
        lemma_ext_trans(a3, a4, *a);
        lemma_ext(a1, *a);
        lemma_ext(a2, *a);
        assert(a1.has(x) && a2.has(y) && a3.has(v));
    }
    let ev = evs2(rd, rd2, wr, n, Ghost(a.ns@));
    proof {
        let i = Instr::Alu { op, w, dst: Opnd::Reg(dst), src: Opnd::Mem(mm) };
        assert(ms_in(a.ns@, stk, *m)) by {
            lemma_rel_ext(a4, *a, stk, m0);
            if !writes { lemma_rel_ext(a0, *a, stk, m0); }
            assert(forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a.ns@.len());
        }
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
            && #[trigger] pre(a0.ns@, q, lay, s0, m0, stk, s)
            implies eff_at(a.ns@, *m, i, l as nat, Go::On, None, ev@, q, lay, s0, s) by {
            let s1 = at_rip(s, wrap(s.rip + l));
            lemma_pre_rel(a0.ns@, q, lay, s0, m0, stk, s, wrap(s.rip + l));
            lemma_next(lay.base, m0.pc, l as nat);
            assert(rel(a1.ns@, q, lay, s0, m0, stk, s1));
            let (p, rl) = (val(a1.ns@, q, x), rd_ev(a1.ns@, q, rd, n));
            assert(read_opnd(s1, Opnd::Reg(dst), w, s1.rip) == Some((p, rl)));
            assert(rel(a2.ns@, q, lay, s0, m0, stk, s1)) by { lemma_rel_ext(a1, a2, stk, m0); }
            assert(facts_ok(a1.ns@, q, fs@)) by {
                assert forall|k: int| 0 <= k < fs@.len() implies val(a1.ns@, q, (#[trigger] fs@[k]).t) == fs@[k].v by {
                    assert(a0.has(fs@[k].t));
                    lemma_ext_val(a0, a1, q, fs@[k].t);
                }
            }
            let (t, rl2) = (val(a2.ns@, q, y), rd_ev(a2.ns@, q, rd2, n));
            assert(read_opnd(s1, Opnd::Mem(mm), w, s1.rip) == Some((t, rl2))) by {
                assert(rl2 =~= seq![Leak::Rd(val(a2.ns@, q, ad), width_bytes(w))]) by { reveal(rd_ev); }
            }
            lemma_read_bound(s1, Opnd::Reg(dst), w, s1.rip);
            lemma_read_bound(s1, Opnd::Mem(mm), w, s1.rip);
            lemma_ext_val(a1, a2, q, x);
            let z = alu_val(op, w, p, t, false);
            assert(val(a3.ns@, q, v) == z);
            lemma_ext_val(a2, a3, q, x);
            lemma_ext_val(a2, a3, q, y);
            let fw = alu_flags(op, w, p, t, false, z);
            assert(fl_ok(a4.ns@, q, fl_for(fl, q), fw));
            lemma_ext_val(a3, *a, q, v);
            lemma_ext_val(a3, a4, q, v);
            assert(fl_ok(a.ns@, q, fl, fw)) by { lemma_fl_ext(a4, *a, q, fl, fw); }
            assert(rel(a4.ns@, q, lay, s0, m0, stk, s1));
            let (s2, wl) = if writes { write_opnd(s1, Opnd::Reg(dst), w, z, s1.rip)->Some_0 } else { (s1, Seq::<Leak>::empty()) };
            if writes {
                assert(write_opnd(s1, Opnd::Reg(dst), w, z, s1.rip) is Some && rel(a.ns@, q, lay, s0, m1, stk, s2) && s2.rip == s1.rip
                    && wl == wr_ev(a.ns@, q, wr, n));
                lemma_rel_pc(a.ns@, q, lay, s0, m1, stk, s2, m.pc);
            } else {
                assert(rel(a.ns@, q, lay, s0, m0, stk, s1)) by { lemma_rel_ext(a4, *a, stk, m0); }
                lemma_rel_pc(a.ns@, q, lay, s0, m0, stk, s1, m.pc);
                assert(wr_ev(a.ns@, q, wr, n) == Seq::<Leak>::empty()) by { reveal(wr_ev); }
            }
            assert(rel(a.ns@, q, lay, s0, m2, stk, s2));
            assert(rd_ev(a.ns@, q, rd, n) == rl && rd_ev(a.ns@, q, rd2, n) == rl2) by {
                reveal(rd_ev);
                if let Some(ad) = rd { assert(a1.has(ad)); }
                if let Some(ad) = rd2 { assert(a2.has(ad)); }
            }
            lemma_alu(*a, m2, *m, stk, l, op, w, Opnd::Reg(dst), Opnd::Mem(mm), ev@, q, lay, s0, s, p, t, rl, rl2, s2, wl);
        }
    }
    Some(ev)
}

/// A move or an ALU op into a register from a region; `None` for any other form and for an access not shown inside one.
#[verifier::spinoff_prover]
pub fn sym_rg(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, i: &Instr, l: u64) -> (r: Option<(Go, Vec<SL>)>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), 1 <= l <= 15, old(m).pc + l <= u64::MAX,
    ensures
        r matches Some((go, ls)) ==> {
            &&& final(a).wf() && ext(*old(a), *final(a))
            &&& ms_in(final(a).ns@, stk, *final(m)) && sls_in(final(a).ns@, ls@)
            &&& go matches Go::Br { c, .. } ==> final(a).has(c)
            &&& transfers(gs@, fs@, old(a).ns@, *old(m), final(a).ns@, *final(m), stk, *i, l as nat, go, ls@)
        },
{
    let ghost a0 = *a;
    let ghost m0 = *m;
    let pc = m.pc;
    let out = match *i {
        Instr::Mov { w, dst: Opnd::Reg(dst), src: Opnd::Mem(mm) } => {
            sym_load_reg(a, stk, gs, fs, m, false, w, w, dst, mm, l, Ghost(*i))
        },
        Instr::Movx { signed, w, src_w, dst, src: Opnd::Mem(mm) } => {
            sym_load_reg(a, stk, gs, fs, m, signed, w, src_w, dst, mm, l, Ghost(*i))
        },
        Instr::Alu { op, w, dst: Opnd::Reg(dst), src: Opnd::Mem(mm) } => {
            match sym_load_alu(a, stk, gs, fs, m, op, w, dst, mm, l) { Some(ev) => Some((0usize, ev)), None => None }
        },
        _ => None,
    };
    let (_, ev) = match out { Some(x) => x, None => return None };
    let ghost gev = ev@;
    let mut ls: Vec<SL> = Vec::new();
    ls.push(SL::Pc(pc));
    let mut rest = ev;
    ls.append(&mut rest);
    proof {
        assert(ls@ =~= seq![SL::Pc(pc)] + gev);
        assert(sls_in(a.ns@, ls@)) by {
            assert forall|k: int| 0 <= k < ls@.len() implies sl_in(a.ns@, #[trigger] ls@[k]) by {
                if k >= 1 {
                    assert(ls@[k] == gev[k - 1]);
                }
            }
        }
        lemma_transfers_rg(gs@, fs@, a0.ns@, m0, a.ns@, *m, stk, *i, l as nat, gev, ls@);
    }
    Some((Go::On, ls))
}

} // verus!

//! The symbolic values of `tv` (docs/x86/design.md §8): 64-bit terms in an append-only arena, what they mean under a
//! valuation, the facts of a path, and the smart constructors that keep them in normal form. The MIR side and the machine
//! side build terms in one arena, so two values are equal when their ids are. **Rewrite-rule interface**: a rule is a fn
//! `(&Arena, Op, x, y) -> Option<Rw>` whose `ensures` is `rw_right`; `rules` tries them. A missing rule makes two equal
//! values look different, which rejects a function; it cannot make different values look equal.
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, wrap};
use crate::tv_mem::Rg;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use crate::state::Leak;
use ctcore::sem::{Event, Val};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::lemma_pow2_pos;
use vstd::prelude::*;

verus! {

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum Op { Add, Sub, Mul, Mulh, Div, And, Or, Xor, Shl, Shr, Lt, Slt, Eq }

/// `Var` is a variable of the valuation; `Low(n, x)` the low `n` bytes of `x`; `Load(n, a)` the `n` bytes at `a` of the
/// memory at entry. `Can(w, p, n)`: 1 if the run may read the `n` bytes at `p`, and if `w` write them too (`may_at`), else 0; `Live(p, n)`: 1 if they are all alive (`lv_at`), else 0. No rule makes one of another.
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum Node { Var(usize), Const(u64), Bin(Op, usize, usize), Low(u8, usize), Load(u8, usize), Can(bool, usize, usize), Live(usize, usize) }

pub struct Arena { pub ns: Vec<Node> }

/// A valuation: the variables, the memory at the last cut, the MIR values no term describes (`tv_sym::SV::Free`), and the regions of the
/// call's reference parameters, the same at every cut. `cs[v]`: the events and the leaks of the call to another row whose first variable is `v`.
/// `may`: bytes besides its own stack and `gs` that the run may read, `(a, false)`, and write, `(a, true)`: those of the live objects of a piece of an eff row (calls.md §2.1); none in other rows.
/// `lv`: the bytes that MIR may have an object at, when the piece begins (`ef_cut::lv_next`); none in other rows.
pub struct Rho { pub vars: Seq<u64>, pub mem: Map<u64, u8>, pub vals: Seq<Val>, pub gs: Seq<Rg>, pub cs: Map<usize, (Seq<Event>, Seq<Leak>)>, pub may: ISet<(u64, bool)>, pub lv: ISet<u64> }

/// The `n` bytes at `a` are bytes that `may` lets the run read, or write.
pub open spec fn may_at(may: ISet<(u64, bool)>, a: u64, n: u64, w: bool) -> bool {
    a + n <= 0x1_0000_0000_0000_0000 && forall|b: u64| a <= b < a + n ==> #[trigger] may.contains((b, w))
}

/// The `n` bytes at `a` are of `lv`.
pub open spec fn lv_at(lv: ISet<u64>, a: u64, n: u64) -> bool { a + n <= 0x1_0000_0000_0000_0000 && forall|b: u64| a <= b < a + n ==> #[trigger] lv.contains(b) }

/// No memory but the call's own and its regions: a row that is no eff row.
pub open spec fn no_may(q: Rho) -> bool { q.may == ISet::<(u64, bool)>::empty() }

pub open spec fn rho0() -> Rho { Rho { vars: seq![], mem: Map::empty(), vals: seq![], gs: seq![], cs: Map::empty(), may: ISet::empty(), lv: ISet::empty() } }

pub open spec fn s64(x: u64) -> int { if x >= 0x8000_0000_0000_0000 { x - 0x1_0000_0000_0000_0000 } else { x as int } }

pub open spec fn b2u(b: bool) -> u64 { if b { 1 } else { 0 } }

/// `Mulh` is the high word of the product; `Div` the unsigned quotient, 0 for a divisor of 0; comparisons give 0 or 1; `Shl` and `Shr` take the count modulo 64.
pub open spec fn op_val(op: Op, a: u64, b: u64) -> u64 {
    match op {
        Op::Add => wrap(a + b),
        Op::Sub => wrap(a - b),
        Op::Mul => wrap(a * b),
        Op::Mulh => ((a * b) / 0x1_0000_0000_0000_0000) as u64,
        Op::Div => if b == 0 { 0 } else { (a as nat / b as nat) as u64 },
        Op::And => a & b,
        Op::Or => a | b,
        Op::Xor => a ^ b,
        Op::Shl => wrap(a * pow2((b % 64) as nat)),
        Op::Shr => (a as nat / pow2((b % 64) as nat)) as u64,
        Op::Lt => b2u(a < b),
        Op::Slt => b2u(s64(a) < s64(b)),
        Op::Eq => b2u(a == b),
    }
}

pub open spec fn bmod(n: u8) -> nat {
    if n == 1 { 0x100 } else if n == 2 { 0x1_0000 } else if n == 4 { 0x1_0000_0000 } else { 0x1_0000_0000_0000_0000 }
}

pub open spec fn val(ns: Seq<Node>, r: Rho, i: usize) -> u64
    decreases i,
{
    if i >= ns.len() { 0 } else {
        match ns[i as int] {
            Node::Var(k) => if k < r.vars.len() { r.vars[k as int] } else { 0 },
            Node::Const(c) => c,
            Node::Bin(op, x, y) => if x < i && y < i { op_val(op, val(ns, r, x), val(ns, r, y)) } else { 0 },
            Node::Low(n, x) => if x < i { (val(ns, r, x) as nat % bmod(n)) as u64 } else { 0 },
            Node::Load(n, x) => if x < i { le_bytes(r.mem, val(ns, r, x), n as nat) as u64 } else { 0 },
            Node::Can(w, x, n) => if x < i && n < i { b2u(may_at(r.may, val(ns, r, x), val(ns, r, n), w)) } else { 0 },
            Node::Live(x, n) => if x < i && n < i { b2u(lv_at(r.lv, val(ns, r, x), val(ns, r, n))) } else { 0 },
        }
    }
}

pub open spec fn node_ok(n: Node, i: int) -> bool {
    match n { Node::Bin(_, x, y) | Node::Can(_, x, y) | Node::Live(x, y) => x < i && y < i, Node::Low(_, x) | Node::Load(_, x) => x < i, _ => true }
}

impl Arena {
    /// Children come before their node.
    pub open spec fn wf(self) -> bool { forall|i: int| 0 <= i < self.ns@.len() ==> node_ok(#[trigger] self.ns@[i], i) }

    pub open spec fn has(self, i: usize) -> bool { i < self.ns@.len() }
}

/// `b` extends `a`: every id of `a` keeps its node.
pub open spec fn ext(a: Arena, b: Arena) -> bool {
    a.ns@.len() <= b.ns@.len() && forall|i: int| 0 <= i < a.ns@.len() ==> a.ns@[i] == #[trigger] b.ns@[i]
}

pub proof fn lemma_ext_val(a: Arena, b: Arena, r: Rho, i: usize)
    requires ext(a, b), a.has(i),
    ensures val(a.ns@, r, i) == val(b.ns@, r, i),
    decreases i,
{
    assert(a.ns@[i as int] == b.ns@[i as int]);
    match a.ns@[i as int] {
        Node::Bin(_, x, y) | Node::Can(_, x, y) | Node::Live(x, y) => if x < i && y < i { lemma_ext_val(a, b, r, x); lemma_ext_val(a, b, r, y); },
        Node::Low(_, x) | Node::Load(_, x) => if x < i { lemma_ext_val(a, b, r, x); },
        _ => {},
    }
}

pub proof fn lemma_ext_trans(a: Arena, b: Arena, c: Arena)
    requires ext(a, b), ext(b, c),
    ensures ext(a, c),
{
    assert forall|i: int| 0 <= i < a.ns@.len() implies a.ns@[i] == #[trigger] c.ns@[i] by { assert(a.ns@[i] == b.ns@[i]); }
}

/// `lemma_ext_val` for every valuation and id.
pub proof fn lemma_ext(a: Arena, b: Arena)
    requires ext(a, b),
    ensures forall|r: Rho, i: usize| a.has(i) ==> #[trigger] val(b.ns@, r, i) == val(a.ns@, r, i),
{
    assert forall|r: Rho, i: usize| a.has(i) implies #[trigger] val(b.ns@, r, i) == val(a.ns@, r, i) by { lemma_ext_val(a, b, r, i); }
}

// ---- facts ----

/// The term `t` has the value `v` on this path.
#[derive(Clone, Copy)]
pub struct Fact { pub t: usize, pub v: u64 }

pub open spec fn facts_in(ns: Seq<Node>, fs: Seq<Fact>) -> bool { forall|k: int| 0 <= k < fs.len() ==> (#[trigger] fs[k]).t < ns.len() }

pub open spec fn facts_ok(ns: Seq<Node>, r: Rho, fs: Seq<Fact>) -> bool {
    forall|k: int| 0 <= k < fs.len() ==> val(ns, r, (#[trigger] fs[k]).t) == fs[k].v
}

// ---- interning ----

pub fn op_eq(a: Op, b: Op) -> (r: bool)
    ensures r == (a == b),
{
    match (a, b) {
        (Op::Add, Op::Add) | (Op::Sub, Op::Sub) | (Op::Mul, Op::Mul) | (Op::Mulh, Op::Mulh) | (Op::Div, Op::Div) | (Op::And, Op::And) | (Op::Or, Op::Or) | (Op::Xor, Op::Xor)
        | (Op::Shl, Op::Shl) | (Op::Shr, Op::Shr) | (Op::Lt, Op::Lt) | (Op::Slt, Op::Slt) | (Op::Eq, Op::Eq) => true,
        _ => false,
    }
}

fn node_eq(a: &Node, b: &Node) -> (r: bool)
    ensures r == (*a == *b),
{
    match (a, b) {
        (Node::Var(x), Node::Var(y)) => *x == *y,
        (Node::Const(x), Node::Const(y)) => *x == *y,
        (Node::Bin(o, x, y), Node::Bin(p, u, v)) => op_eq(*o, *p) && *x == *u && *y == *v,
        (Node::Low(n, x), Node::Low(m, y)) => *n == *m && *x == *y,
        (Node::Load(n, x), Node::Load(m, y)) => *n == *m && *x == *y,
        (Node::Can(w, x, n), Node::Can(v, y, m)) => *w == *v && *x == *y && *n == *m,
        (Node::Live(x, n), Node::Live(y, m)) => *x == *y && *n == *m,
        _ => false,
    }
}

/// What a constructor promises: the arena only grows, the id is in it.
pub open spec fn grew(a: Arena, b: Arena, i: usize) -> bool { b.wf() && ext(a, b) && b.has(i) }

/// The id of node `n`, the one it already has if there is one.
pub fn intern(a: &mut Arena, n: Node) -> (r: usize)
    requires old(a).wf(), node_ok(n, old(a).ns@.len() as int),
    ensures grew(*old(a), *final(a), r), final(a).ns@[r as int] == n,
{
    let len = a.ns.len();
    // a node comes after its parts
    let mut i: usize = match n { Node::Bin(_, x, y) | Node::Can(_, x, y) | Node::Live(x, y) => (if x < y { y } else { x }) + 1, Node::Low(_, x) | Node::Load(_, x) => x + 1, _ => 0 };
    while i < len
        invariant len == a.ns@.len(), *a == *old(a), i <= len, old(a).wf(),
        decreases len - i,
    {
        if node_eq(&a.ns[i], &n) {
            return i;
        }
        i += 1;
    }
    a.ns.push(n);
    len
}

pub fn konst(a: &mut Arena, c: u64) -> (r: usize)
    requires old(a).wf(),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == c,
{
    intern(a, Node::Const(c))
}

pub fn as_const(a: &Arena, i: usize) -> (r: Option<u64>)
    requires a.has(i),
    ensures r matches Some(c) ==> a.ns@[i as int] == Node::Const(c),
{
    match a.ns[i] { Node::Const(c) => Some(c), _ => None }
}

// ---- values of closed operations ----

pub fn op_x(op: Op, a: u64, b: u64) -> (r: u64)
    ensures r == op_val(op, a, b),
{
    match op {
        Op::Add => a.wrapping_add(b),
        Op::Sub => a.wrapping_sub(b),
        Op::Mul => crate::tv_bits::mul_x(a, b),
        Op::Mulh => crate::tv_rule_mulh::mulh_x(a, b),
        Op::Div => crate::tv_rule_div::div_x(a, b),
        Op::And => a & b,
        Op::Or => a | b,
        Op::Xor => a ^ b,
        Op::Shl => crate::tv_bits::shl_x(a, b % 64),
        Op::Shr => crate::tv_bits::shr_x(a, b % 64),
        Op::Lt => if a < b { 1 } else { 0 },
        Op::Slt => {
            let (x, y) = (a ^ 0x8000_0000_0000_0000, b ^ 0x8000_0000_0000_0000);
            proof { crate::tv_bits::lemma_s64(a); crate::tv_bits::lemma_s64(b); }
            if x < y { 1 } else { 0 }
        },
        Op::Eq => if a == b { 1 } else { 0 },
    }
}

// ---- rewriting ----

/// What a rule turns `op(x, y)` into: an id, a constant, an operation on ids, one with a constant on the right, the sum
/// of an operation and a constant, `0 - x`, the negation of a comparison, a load, `op` applied twice, `x / c * k`, `x - y * c` or `x * c + k`.
pub enum Rw { Is(usize), C(u64), B(Op, usize, usize), Bc(Op, usize, u64), Sum(Op, usize, usize, u64), Not(Op, usize, usize), Nc(Op, usize, u64), Ld(u8, usize), Tri(Op, usize, usize, usize), Dm(usize, u64, u64), Ms(usize, usize, u64), Ng(usize), Ma(usize, u64, u64), Km(u64, usize, u64), Cy(usize, usize), At(usize, usize, usize, u64, u64), Rm(usize, usize) }

pub open spec fn rw_val(ns: Seq<Node>, q: Rho, w: Rw) -> u64 {
    match w {
        Rw::Is(i) => val(ns, q, i),
        Rw::C(c) => c,
        Rw::B(op, x, y) => op_val(op, val(ns, q, x), val(ns, q, y)),
        Rw::Bc(op, x, c) => op_val(op, val(ns, q, x), c),
        Rw::Sum(op, x, y, c) => op_val(op, op_val(op, val(ns, q, x), val(ns, q, y)), c),
        Rw::Not(op, x, y) => op_val(Op::Eq, op_val(op, val(ns, q, x), val(ns, q, y)), 0),
        Rw::Nc(op, x, c) => op_val(Op::Eq, op_val(op, val(ns, q, x), c), 0),
        Rw::Tri(op, x, y, z) => op_val(op, op_val(op, val(ns, q, x), val(ns, q, y)), val(ns, q, z)),
        Rw::Ld(n, x) => le_bytes(q.mem, val(ns, q, x), n as nat) as u64,
        Rw::Dm(x, c, k) => op_val(Op::Mul, op_val(Op::Div, val(ns, q, x), c), k),
        Rw::Ms(x, y, c) => op_val(Op::Sub, val(ns, q, x), op_val(Op::Mul, val(ns, q, y), c)),
        Rw::Ma(x, c, k) => op_val(Op::Add, op_val(Op::Mul, val(ns, q, x), c), k),
        Rw::Ng(x) => op_val(Op::Sub, 0, val(ns, q, x)),
        Rw::Rm(x, k) => op_val(Op::And, val(ns, q, x), op_val(Op::Add, val(ns, q, k), u64::MAX)),
        Rw::Cy(x, y) => op_val(Op::Lt, op_val(Op::Add, val(ns, q, x), val(ns, q, y)), val(ns, q, x)),
        Rw::Km(k, x, c) => op_val(Op::And, op_val(Op::Sub, k, val(ns, q, x)), c),
        Rw::At(b, x, y, c, d) => op_val(Op::Add, op_val(Op::Add, val(ns, q, b), op_val(Op::Mul, op_val(Op::Sub, val(ns, q, x), val(ns, q, y)), c)), d),
    }
}

pub open spec fn rw_in(a: Arena, w: Rw) -> bool {
    match w {
        Rw::Is(i) => a.has(i),
        Rw::C(_) => true,
        Rw::B(_, x, y) | Rw::Sum(_, x, y, _) | Rw::Not(_, x, y) | Rw::Ms(x, y, _) | Rw::Cy(x, y) | Rw::Rm(x, y) => a.has(x) && a.has(y),
        Rw::Bc(_, x, _) | Rw::Nc(_, x, _) | Rw::Ld(_, x) | Rw::Dm(x, _, _) | Rw::Ma(x, _, _) | Rw::Ng(x) | Rw::Km(_, x, _) => a.has(x),
        Rw::Tri(_, x, y, z) | Rw::At(x, y, z, _, _) => a.has(x) && a.has(y) && a.has(z),
    }
}

/// **The contract of a rule**: under every valuation the result is the value of `op(x, y)`.
pub open spec fn rw_right(a: Arena, op: Op, x: usize, y: usize, r: Option<Rw>) -> bool {
    r matches Some(w) ==> rw_in(a, w)
        && forall|q: Rho| #[trigger] rw_val(a.ns@, q, w) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y))
}

pub open spec fn opnds_in(a: Arena, x: usize, y: usize) -> bool { a.wf() && a.has(x) && a.has(y) }

pub proof fn lemma_node_bin(a: Arena, i: usize, p: Op, z: usize, w: usize)
    requires a.wf(), a.has(i), a.ns@[i as int] == Node::Bin(p, z, w),
    ensures z < i, w < i, forall|q: Rho| #[trigger] val(a.ns@, q, i) == op_val(p, val(a.ns@, q, z), val(a.ns@, q, w)),
{
    assert(node_ok(a.ns@[i as int], i as int));
}

pub proof fn lemma_node_const(a: Arena, i: usize, c: u64)
    requires a.has(i), a.ns@[i as int] == Node::Const(c),
    ensures forall|q: Rho| #[trigger] val(a.ns@, q, i) == c,
{
}

pub open spec fn assoc(op: Op) -> bool { op is Add || op is Mul || op is And || op is Or || op is Xor }

pub proof fn lemma_assoc(op: Op, u: u64, d: u64, c: u64)
    requires assoc(op),
    ensures op_val(op, op_val(op, u, d), c) == op_val(op, u, op_val(op, d, c)),
{
    match op {
        Op::Add => crate::tv_bits::lemma_add_assoc(u, d, c),
        Op::Mul => crate::tv_bits::lemma_mul_assoc(u, d, c),
        _ => assert((u & d) & c == u & (d & c) && (u | d) | c == u | (d | c) && (u ^ d) ^ c == u ^ (d ^ c)) by (bit_vector),
    }
}

/// Two constants.
pub fn r_fold(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    match (as_const(a, x), as_const(a, y)) { (Some(c), Some(d)) => Some(Rw::C(op_x(op, c, d))), _ => None }
}

/// The ops whose nestings are one chain.
pub open spec fn chains(op: Op) -> bool { op is Xor || op is Add }

/// Is `x` an `op`, and of what.
fn part_of(a: &Arena, op: Op, x: usize) -> (r: Option<(usize, usize)>)
    requires a.wf(), a.has(x), chains(op),
    ensures
        r matches Some((u, v)) ==> a.has(u) && a.has(v)
            && forall|q: Rho| #[trigger] val(a.ns@, q, x) == op_val(op, val(a.ns@, q, u), val(a.ns@, q, v)),
{
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    match a.ns[x] {
        Node::Bin(p, u, v) => {
            if !op_eq(p, op) {
                return None;
            }
            proof { lemma_node_bin(*a, x, op, u, v); }
            Some((u, v))
        },
        _ => None,
    }
}

proof fn lemma_chain(op: Op, u: u64, v: u64, w: u64)
    requires chains(op),
    ensures
        op_val(op, u, op_val(op, v, w)) == op_val(op, op_val(op, u, v), w),
        op_val(op, op_val(op, u, v), w) == op_val(op, op_val(op, u, w), v),
        op_val(op, u, v) == op_val(op, v, u),
{
    if op is Xor {
        assert(u ^ (v ^ w) == (u ^ v) ^ w && (u ^ v) ^ w == (u ^ w) ^ v && u ^ v == v ^ u) by (bit_vector);
    } else {
        crate::tv_bits::lemma_add_assoc(u, v, w);
        crate::tv_bits::lemma_add_swap(u, v, w);
    }
}

proof fn lemma_twice(u: u64, v: u64)
    ensures op_val(Op::Xor, op_val(Op::Xor, u, v), v) == u, op_val(Op::Xor, op_val(Op::Xor, u, v), u) == v,
{
    assert((u ^ v) ^ v == u && (u ^ v) ^ u == v) by (bit_vector);
}

/// XORs, and additions, as one chain to the left, its operands in the order of their ids.
pub fn r_chain(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    hide(op_val);
    if !(op_eq(op, Op::Xor) || op_eq(op, Op::Add)) || as_const(a, y).is_some() || as_const(a, x).is_some() {
        return None;
    }
    if let Some((c, d)) = part_of(a, op, y) {
        if part_of(a, op, x).is_none() {
            proof {
                assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::B(op, y, x)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by {
                    lemma_chain(op, val(a.ns@, q, x), val(a.ns@, q, y), 0);
                }
            }
            return Some(Rw::B(op, y, x));
        }
        proof {
            assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Tri(op, x, c, d)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by {
                lemma_chain(op, val(a.ns@, q, x), val(a.ns@, q, c), val(a.ns@, q, d));
            }
        }
        return Some(Rw::Tri(op, x, c, d));
    }
    if let Some((c, d)) = part_of(a, op, x) {
        // twice the same is nothing
        if op_eq(op, Op::Xor) && (y == d || y == c) {
            let z = if y == d { c } else { d };
            proof { assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Is(z)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by { lemma_twice(val(a.ns@, q, c), val(a.ns@, q, d)); } }
            return Some(Rw::Is(z));
        }
        if y < d && as_const(a, d).is_none() {
            proof {
                assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Tri(op, c, y, d)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by {
                    lemma_chain(op, val(a.ns@, q, c), val(a.ns@, q, d), val(a.ns@, q, y));
                }
            }
            return Some(Rw::Tri(op, c, y, d));
        }
    }
    None
}

/// Constants to the right, else the smaller id to the left; a chain stays on the left.
pub fn r_swap(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    let comm = match op { Op::Add | Op::Mul | Op::Mulh | Op::And | Op::Or | Op::Xor | Op::Eq => true, _ => false };
    if !comm || as_const(a, y).is_some() || (y >= x && as_const(a, x).is_none()) {
        return None;
    }
    if (op_eq(op, Op::Xor) || op_eq(op, Op::Add)) && as_const(a, x).is_none() && part_of(a, op, x).is_some() {
        return None;
    }
    proof {
        assert forall|u: u64, v: u64| comm implies op_val(op, u, v) == #[trigger] op_val(op, v, u) by {
            assert(u & v == v & u && u | v == v | u && u ^ v == v ^ u) by (bit_vector);
            assert(u * v == v * u) by (nonlinear_arith);
        }
    }
    Some(Rw::B(op, y, x))
}

/// What `r_const` rests on, for any left operand.
#[verifier::spinoff_prover]
proof fn lemma_const_right(op: Op, u: u64, c: u64)
    ensures
        (op is Add || op is Or || op is Xor || op is Shr) && c == 0 ==> op_val(op, u, c) == u,
        op is Sub ==> op_val(op, u, c) == op_val(Op::Add, u, (0u64).wrapping_sub(c)),
        op is And && c == 0 || op is Mul && c == 0 || op is Lt && c == 0 ==> op_val(op, u, c) == 0,
        op is And && c == u64::MAX || op is Mul && c == 1 ==> op_val(op, u, c) == u,
        op is Shl ==> op_val(op, u, c) == op_val(Op::Mul, u, pow2((c % 64) as nat) as u64),
        op is Lt && c == 1 ==> op_val(op, u, c) == op_val(Op::Eq, u, 0),
{
    match op {
        Op::Or | Op::Xor | Op::And => {
            assert(u & 0 == 0 && u | 0 == u && u ^ 0 == u && u & 0xffff_ffff_ffff_ffff == u) by (bit_vector);
        },
        Op::Shl => { crate::tv_bits::lemma_pow2_u64((c % 64) as nat); },
        Op::Mul => { assert(u * 1 == u && u * 0 == 0) by (nonlinear_arith); },
        Op::Shr => { vstd::arithmetic::power2::lemma2_to64(); if c == 0 { assert(u as nat / 1 == u); } },
        _ => {},
    }
}

/// A constant on the right that does nothing, decides the result, or has a normal form of its own.
#[verifier::spinoff_prover]
pub fn r_const(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    hide(op_val);
    let c = match as_const(a, y) { Some(c) => c, None => return None };
    proof {
        lemma_node_const(*a, y, c);
        assert forall|u: u64| #[trigger] op_val(op, u, c) == op_val(op, u, c) && ({
            &&& (op is Add || op is Or || op is Xor || op is Shr) && c == 0 ==> op_val(op, u, c) == u
            &&& op is Sub ==> op_val(op, u, c) == op_val(Op::Add, u, (0u64).wrapping_sub(c))
            &&& op is And && c == 0 || op is Mul && c == 0 || op is Lt && c == 0 ==> op_val(op, u, c) == 0
            &&& op is And && c == u64::MAX || op is Mul && c == 1 ==> op_val(op, u, c) == u
            &&& op is Shl ==> op_val(op, u, c) == op_val(Op::Mul, u, pow2((c % 64) as nat) as u64)
            &&& op is Lt && c == 1 ==> op_val(op, u, c) == op_val(Op::Eq, u, 0)
        }) by { lemma_const_right(op, u, c); }
    }
    match op {
        Op::Add | Op::Or | Op::Xor => if c == 0 { Some(Rw::Is(x)) } else { None },
        Op::Sub => Some(Rw::Bc(Op::Add, x, (0u64).wrapping_sub(c))),
        Op::And => if c == 0 { Some(Rw::C(0)) } else if c == u64::MAX { Some(Rw::Is(x)) } else { None },
        Op::Mul => if c == 0 { Some(Rw::C(0)) } else if c == 1 { Some(Rw::Is(x)) } else { None },
        Op::Shl => Some(Rw::Bc(Op::Mul, x, crate::tv_bits::pow2_x(c % 64))),
        Op::Shr => if c == 0 { Some(Rw::Is(x)) } else { None },
        Op::Lt => if c == 0 { Some(Rw::C(0)) } else if c == 1 { Some(Rw::Bc(Op::Eq, x, 0)) } else { None },
        _ => None,
    }
}

/// `op(x, x)`.
pub fn r_same(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    if x != y {
        return None;
    }
    proof { assert(forall|u: u64| u & u == u && u | u == u && u ^ u == 0) by (bit_vector); }
    match op {
        Op::Sub | Op::Xor | Op::Lt | Op::Slt => Some(Rw::C(0)),
        Op::And | Op::Or => Some(Rw::Is(x)),
        Op::Eq => Some(Rw::C(1)),
        _ => None,
    }
}

/// `(z op d) op c` for constants `c`, `d`.
pub fn r_assoc(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    let c = match as_const(a, y) { Some(c) => c, None => return None };
    let (p, z, w) = match a.ns[x] { Node::Bin(p, z, w) => (p, z, w), _ => return None };
    proof { lemma_node_bin(*a, x, p, z, w); }
    let d = match as_const(a, w) { Some(d) => d, None => return None };
    let ok = op_eq(p, op) && match op { Op::Add | Op::Mul | Op::And | Op::Or | Op::Xor => true, _ => false };
    if !ok {
        return None;
    }
    let e = op_x(op, d, c);
    proof {
        lemma_node_const(*a, w, d);
        lemma_node_const(*a, y, c);
        assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Bc(op, z, e)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by {
            lemma_assoc(op, val(a.ns@, q, z), d, c);
        }
    }
    Some(Rw::Bc(op, z, e))
}

proof fn lemma_float(op: Op, z: u64, d: u64, y: u64)
    requires op is Add || op is Xor,
    ensures op_val(op, op_val(op, z, d), y) == op_val(op, op_val(op, z, y), d),
{
    if op is Add {
        crate::tv_bits::lemma_add_swap(z, d, y);
    } else {
        assert((z ^ d) ^ y == (z ^ y) ^ d) by (bit_vector);
    }
}

/// `(z + d) + y` is `(z + y) + d`, and so for XOR: constants go last.
pub fn r_float(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    if !(op_eq(op, Op::Add) || op_eq(op, Op::Xor)) || as_const(a, y).is_some() {
        return None;
    }
    proof {
        assert(node_ok(a.ns@[x as int], x as int) && node_ok(a.ns@[y as int], y as int));
    }
    if let Node::Bin(p, z, w) = a.ns[x] {
        if op_eq(p, op) {
            if let Some(d) = as_const(a, w) {
                proof {
                    lemma_node_bin(*a, x, p, z, w);
                    lemma_node_const(*a, w, d);
                    assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Sum(op, z, y, d)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by {
                        lemma_float(op, val(a.ns@, q, z), d, val(a.ns@, q, y));
                    }
                }
                return Some(Rw::Sum(op, z, y, d));
            }
        }
    }
    if let Node::Bin(p, z, w) = a.ns[y] {
        if op_eq(p, op) {
            if let Some(d) = as_const(a, w) {
                proof {
                    lemma_node_bin(*a, y, p, z, w);
                    lemma_node_const(*a, w, d);
                    assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Sum(op, x, z, d)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by {
                        lemma_assoc(op, val(a.ns@, q, x), val(a.ns@, q, z), d);
                    }
                }
                return Some(Rw::Sum(op, x, z, d));
            }
        }
    }
    None
}

/// `(z + d) == c` is `z == c - d`.
pub fn r_eq_add(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    if !op_eq(op, Op::Eq) {
        return None;
    }
    let c = match as_const(a, y) { Some(c) => c, None => return None };
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    if let Node::Bin(p, z, w) = a.ns[x] {
        if op_eq(p, Op::Add) {
            if let Some(d) = as_const(a, w) {
                proof {
                    lemma_node_bin(*a, x, p, z, w);
                    lemma_node_const(*a, w, d);
                    lemma_node_const(*a, y, c);
                }
                return Some(Rw::Bc(Op::Eq, z, c.wrapping_sub(d)));
            }
        }
    }
    None
}

pub open spec fn is_cmp(n: Node) -> bool { n matches Node::Bin(p, _, _) && (p is Lt || p is Slt || p is Eq) }

pub fn cmp_node(a: &Arena, i: usize) -> (r: bool)
    requires a.wf(), a.has(i),
    ensures r == is_cmp(a.ns@[i as int]), r ==> forall|q: Rho| #[trigger] val(a.ns@, q, i) <= 1,
{
    proof { assert(node_ok(a.ns@[i as int], i as int)); }
    match a.ns[i] { Node::Bin(Op::Lt, _, _) | Node::Bin(Op::Slt, _, _) | Node::Bin(Op::Eq, _, _) => true, _ => false }
}

/// A comparison compared with 0 twice, or with 1, is itself; with another constant, false.
pub fn r_not(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    if !op_eq(op, Op::Eq) || !cmp_node(a, x) {
        return None;
    }
    let c = match as_const(a, y) { Some(c) => c, None => return None };
    if c == 1 {
        return Some(Rw::Is(x));
    }
    if c > 1 {
        return Some(Rw::C(0));
    }
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    if let Node::Bin(Op::Eq, z, w) = a.ns[x] {
        if let Some(0) = as_const(a, w) {
            if cmp_node(a, z) {
                proof {
                    lemma_node_bin(*a, x, Op::Eq, z, w);
                    lemma_node_const(*a, w, 0);
                    lemma_node_const(*a, y, c);
                }
                return Some(Rw::Is(z));
            }
        }
    }
    None
}

/// `y` is the comparison `x == 0`, where `x` is a comparison.
fn negates(a: &Arena, x: usize, y: usize) -> (r: bool)
    requires opnds_in(*a, x, y),
    ensures r ==> forall|q: Rho| #![trigger val(a.ns@, q, x)] #![trigger val(a.ns@, q, y)] val(a.ns@, q, x) <= 1 && val(a.ns@, q, y) == 1 - val(a.ns@, q, x),
{
    if !cmp_node(a, x) { return false; }
    proof { assert(node_ok(a.ns@[y as int], y as int)); }
    if let Node::Bin(Op::Eq, z, w) = a.ns[y] {
        if z == x {
            if let Some(0) = as_const(a, w) {
                proof { lemma_node_bin(*a, y, Op::Eq, z, w); lemma_node_const(*a, w, 0); }
                return true;
            }
        }
    }
    false
}

/// A comparison or its negation, and both.
pub fn r_neg(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    if !op_eq(op, Op::Or) && !op_eq(op, Op::And) { return None; }
    if !negates(a, x, y) && !negates(a, y, x) { return None; }
    proof { assert(0u64 | 1 == 1 && 1u64 | 0 == 1 && 0u64 & 1 == 0 && 1u64 & 0 == 0) by (bit_vector); }
    if op_eq(op, Op::Or) { Some(Rw::C(1)) } else { Some(Rw::C(0)) }
}

/// `c < x` is `!(x < c + 1)`, so that a bound is always written on the right.
pub fn r_bound(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    if !op_eq(op, Op::Lt) || as_const(a, y).is_some() {
        return None;
    }
    match as_const(a, x) { Some(c) => if c < u64::MAX { Some(Rw::Nc(Op::Lt, y, c + 1)) } else { Some(Rw::C(0)) }, None => None }
}

proof fn lemma_le_off(b: u64, c: u64, k: u64, v: u64)
    requires op_val(Op::Add, k, c) == v,
    ensures ({
        let (lt, eq) = (op_val(Op::Lt, op_val(Op::Add, b, c), v), op_val(Op::Eq, b, k));
        let r = op_val(Op::Eq, op_val(Op::Lt, v, op_val(Op::Add, b, c)), 0);
        op_val(Op::Or, lt, eq) == r && op_val(Op::Or, eq, lt) == r
    }),
{
    assert(1u64 | 1 == 1 && 1u64 | 0 == 1 && 0u64 | 1 == 1 && 0u64 | 0 == 0) by (bit_vector);
    assert((b == k) == (op_val(Op::Add, b, c) == v));
}

/// `u < v || u == v` is `!(v < u)` (the flags of JBE and JA after CMP).
pub fn r_le(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    if !op_eq(op, Op::Or) {
        return None;
    }
    proof {
        assert(node_ok(a.ns@[x as int], x as int) && node_ok(a.ns@[y as int], y as int));
        assert(1u64 | 1 == 1 && 1u64 | 0 == 1 && 0u64 | 1 == 1 && 0u64 | 0 == 0) by (bit_vector);
    }
    let (l, e) = match (a.ns[x], a.ns[y]) {
        (Node::Bin(Op::Lt, u, v), Node::Bin(Op::Eq, p, q)) => ((u, v), (p, q)),
        (Node::Bin(Op::Eq, p, q), Node::Bin(Op::Lt, u, v)) => ((u, v), (p, q)),
        _ => return None,
    };
    if (l.0 == e.0 && l.1 == e.1) || (l.0 == e.1 && l.1 == e.0) { return Some(Rw::Not(Op::Lt, l.1, l.0)); }
    // `r_eq_add` has moved a constant: `z + c < v || z == e` where `e + c` is `v`
    proof { assert(node_ok(a.ns@[l.0 as int], l.0 as int)); }
    if let Node::Bin(Op::Add, z, w) = a.ns[l.0] {
        if z != e.0 { return None; }
        if let (Some(c), Some(v), Some(k)) = (as_const(a, w), as_const(a, l.1), as_const(a, e.1)) {
            if k.wrapping_add(c) != v { return None; }
            proof {
                lemma_node_bin(*a, l.0, Op::Add, z, w);
                lemma_node_const(*a, w, c);
                lemma_node_const(*a, l.1, v);
                lemma_node_const(*a, e.1, k);
                let (lt, eq) = if a.ns@[x as int] == Node::Bin(Op::Lt, l.0, l.1) { (x, y) } else { (y, x) };
                lemma_node_bin(*a, lt, Op::Lt, l.0, l.1);
                lemma_node_bin(*a, eq, Op::Eq, e.0, e.1);
                assert forall|q: Rho| #[trigger] rw_val(a.ns@, q, Rw::Not(Op::Lt, l.1, l.0)) == op_val(op, val(a.ns@, q, x), val(a.ns@, q, y)) by { lemma_le_off(val(a.ns@, q, z), c, k, v); }
            }
            return Some(Rw::Not(Op::Lt, l.1, l.0));
        }
    }
    None
}

/// `n` bytes at `p`, ORed with the next `k` shifted above them, are `n + k` bytes.
#[verifier::spinoff_prover]
proof fn lemma_or_bytes(m: Map<u64, u8>, p: u64, n: u8, k: u8, s: u64)
    requires 1 <= n, 1 <= k, n + k <= 8, s == 8 * n,
    ensures
        ({
            let lo = le_bytes(m, p, n as nat) as u64;
            let b = le_bytes(m, wrap(p + n), k as nat) as u64;
            let hi = wrap(b * (1u64 << s));
            (lo | hi) == le_bytes(m, p, (n + k) as nat) as u64 && (hi | lo) == (lo | hi)
        }),
{
    let q = wrap(p + n);
    crate::tv_xmm::lemma_le_split(m, p, n as nat, k as nat);
    crate::xops::lemma_le_bound(m, p, n as nat);
    crate::xops::lemma_le_bound(m, q, k as nat);
    crate::xops::lemma_le_bound(m, p, (n + k) as nat);
    vstd::bits::lemma_u64_pow2_no_overflow(s as nat);
    vstd::bits::lemma_u64_shl_is_mul(1, s);
    let (c, z) = (1u64 << s, le_bytes(m, p, (n + k) as nat));
    let (l, h) = (le_bytes(m, p, n as nat), le_bytes(m, q, k as nat));
    assert(z <= u64::MAX) by {
        vstd::arithmetic::power2::lemma2_to64();
        if n + k < 8 { vstd::arithmetic::power2::lemma_pow2_strictly_increases(8 * (n + k) as nat, 64); }
    }
    assert(c == pow2(8 * n as nat));
    assert(z == l + c * h);
    assert(l <= z && h <= z) by (nonlinear_arith) requires z == l + c * h, c >= 1, l >= 0, h >= 0;
    assert(c * h == h * c) by (nonlinear_arith);
    let (lo, b) = (l as u64, h as u64);
    vstd::bits::lemma_u64_shl_is_mul(b, s);
    let hi = b << s;
    assert(hi == h * c);
    assert(b <= 0xffff_ffff_ffff_ffffu64 >> s) by {
        vstd::bits::lemma_u64_shr_is_div(u64::MAX, s);
        vstd::arithmetic::div_mod::lemma_div_is_ordered(h * c, u64::MAX as int, c as int);
        vstd::arithmetic::div_mod::lemma_div_multiples_vanish(h as int, c as int);
        assert(c * h == h * c);
    }
    assert((lo | hi) == add(lo, hi) && lo <= sub(0xffff_ffff_ffff_ffff, hi) && (hi | lo) == (lo | hi)) by (bit_vector)
        requires s <= 56, lo < (1u64 << s), hi == b << s;
}

/// `q` is the address `n` above `p`.
fn next_addr(a: &Arena, p: usize, q: usize, n: u8) -> (r: bool)
    requires a.wf(), a.has(p), a.has(q),
    ensures r ==> forall|r: Rho| #[trigger] val(a.ns@, r, q) == wrap(val(a.ns@, r, p) + n),
{
    proof { assert(node_ok(a.ns@[p as int], p as int) && node_ok(a.ns@[q as int], q as int)); }
    let (b, w) = match a.ns[q] { Node::Bin(Op::Add, b, w) => (b, w), _ => return false };
    let d = match as_const(a, w) { Some(d) => d, None => return false };
    proof {
        lemma_node_bin(*a, q, Op::Add, b, w);
        lemma_node_const(*a, w, d);
    }
    if b == p {
        return d == n as u64;
    }
    if let Node::Bin(Op::Add, b2, w2) = a.ns[p] {
        if let Some(k) = as_const(a, w2) {
            if b2 == b && d == k.wrapping_add(n as u64) {
                proof {
                    lemma_node_bin(*a, p, Op::Add, b2, w2);
                    lemma_node_const(*a, w2, k);
                    assert forall|r: Rho| #[trigger] val(a.ns@, r, q) == wrap(val(a.ns@, r, p) + n) by {
                        lemma_assoc(Op::Add, val(a.ns@, r, b), k, n as u64);
                        assert(d == op_val(Op::Add, k, n as u64));
                    }
                }
                return true;
            }
        }
    }
    false
}

/// `lo | (hi << 8n)`, `lo` the `n` bytes at `p` and `hi` the `m` after them: the little-endian load of `n + m` bytes.
fn join_bytes(a: &Arena, x: usize, y: usize) -> (r: Option<(u8, usize)>)
    requires opnds_in(*a, x, y),
    ensures
        r matches Some((k, p)) ==> a.has(p) && forall|q: Rho|
            #[trigger] rw_val(a.ns@, q, Rw::Ld(k, p)) == op_val(Op::Or, val(a.ns@, q, x), val(a.ns@, q, y))
            && rw_val(a.ns@, q, Rw::Ld(k, p)) == op_val(Op::Or, val(a.ns@, q, y), val(a.ns@, q, x)),
{
    proof { assert(node_ok(a.ns@[x as int], x as int) && node_ok(a.ns@[y as int], y as int)); }
    let (n, p) = match a.ns[x] { Node::Load(n, p) => (n, p), _ => return None };
    let (l, c) = match a.ns[y] { Node::Bin(Op::Mul, l, c) => (l, c), _ => return None };
    if n < 1 || n > 7 {
        return None;
    }
    proof { lemma_node_bin(*a, y, Op::Mul, l, c); }
    let d = match as_const(a, c) { Some(d) => d, None => return None };
    proof { assert(node_ok(a.ns@[l as int], l as int)); }
    let (m, q1) = match a.ns[l] { Node::Load(m, q1) => (m, q1), _ => return None };
    if m < 1 || m > 8 - n { return None; }
    let s: u64 = 8 * (n as u64);
    if d != 1u64 << s || !next_addr(a, p, q1, n) {
        return None;
    }
    proof {
        lemma_node_const(*a, c, d);
        assert forall|q: Rho|
            #[trigger] rw_val(a.ns@, q, Rw::Ld((n + m) as u8, p)) == op_val(Op::Or, val(a.ns@, q, x), val(a.ns@, q, y))
            && rw_val(a.ns@, q, Rw::Ld((n + m) as u8, p)) == op_val(Op::Or, val(a.ns@, q, y), val(a.ns@, q, x))
        by {
            let pv = val(a.ns@, q, p);
            assert(val(a.ns@, q, x) == le_bytes(q.mem, pv, n as nat) as u64);
            assert(val(a.ns@, q, l) == le_bytes(q.mem, val(a.ns@, q, q1), m as nat) as u64);
            lemma_or_bytes(q.mem, pv, n, m, s);
            assert(val(a.ns@, q, c) == d);
            assert(val(a.ns@, q, y) == wrap(val(a.ns@, q, l) * d));
            assert(val(a.ns@, q, q1) == wrap(pv + n));
        }
    }
    Some((n + m, p))
}

/// Bytes loaded one or some at a time and put together are one load.
pub fn r_bytes(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    if !op_eq(op, Op::Or) {
        return None;
    }
    if let Some((n, p)) = join_bytes(a, x, y) {
        return Some(Rw::Ld(n, p));
    }
    if let Some((n, p)) = join_bytes(a, y, x) {
        return Some(Rw::Ld(n, p));
    }
    None
}

/// **The rule table**, in the order tried.
pub fn rules(a: &Arena, op: Op, x: usize, y: usize) -> (r: Option<Rw>)
    requires opnds_in(*a, x, y),
    ensures rw_right(*a, op, x, y, r),
{
    let r = r_fold(a, op, x, y);
    if r.is_some() { return r; }
    let r = crate::ef_shls::r_rem(a, op, x, y);
    if r.is_some() { return r; }
    let r = crate::ef_shls::r_digit(a, op, x, y);
    if r.is_some() { return r; }
    let r = crate::tv_rule_lin::r_lin(a, op, x, y);
    if r.is_some() { return r; }
    let r = crate::tv_rule_lin::r_plus(a, op, x, y);
    if r.is_some() { return r; }
    let r = crate::tv_rule_lin::r_undo(a, op, x, y);
    if r.is_some() { return r; }
    let r = crate::tv_rule_lin::r_at(a, op, x, y);
    if r.is_some() { return r; }
    let r = crate::tv_rule_lin::r_compl(a, op, x, y);
    if r.is_some() { return r; }
    let r = crate::tv_rule_lin::r_less_compl(a, op, x, y);
    if r.is_some() { return r; }
    let r = crate::tv_rule_lin::r_konst(a, op, x, y);
    if r.is_some() { return r; }
    // before the chains, which would take the bytes of one load apart
    let r = r_bytes(a, op, x, y);
    if r.is_some() { return r; }
    let r = r_chain(a, op, x, y);
    if r.is_some() { return r; }
    let r = r_swap(a, op, x, y);
    if r.is_some() { return r; }
    let r = r_same(a, op, x, y);
    if r.is_some() { return r; }
    let r = r_const(a, op, x, y);
    if r.is_some() { return r; }
    let r = crate::tv_rule_ones::r_full(a, op, x, y);
    if r.is_some() { return r; }
    let r = r_not(a, op, x, y);
    if r.is_some() { return r; }
    let r = r_neg(a, op, x, y);
    if r.is_some() { return r; }
    let r = crate::tv_rule_lin::r_mask(a, op, x, y);
    if r.is_some() { return r; }
    let r = crate::tv_rule_lin::r_mask_or(a, op, x, y);
    if r.is_some() { return r; }
    let r = crate::tv_rule_lin::r_mask_sub(a, op, x, y);
    if r.is_some() { return r; }
    let r = crate::tv_rule_lin::r_lt_shr(a, op, x, y);
    if r.is_some() { return r; }
    let r = crate::tv_rule_lin::r_lt_and(a, op, x, y);
    if r.is_some() { return r; }
    let r = crate::tv_rule_lin::r_over(a, op, x, y);
    if r.is_some() { return r; }
    let r = crate::tv_rule_lin::r_from(a, op, x, y);
    if r.is_some() { return r; }
    let r = crate::tv_rule_lin::r_neg_over(a, op, x, y);
    if r.is_some() { return r; }
    let r = crate::tv_rule_lin::r_zero(a, op, x, y);
    if r.is_some() { return r; }
    let r = crate::tv_rule_lin::r_less(a, op, x, y);
    if r.is_some() { return r; }
    let r = crate::tv_rule_lin::r_dist(a, op, x, y);
    if r.is_some() { return r; }
    let r = r_assoc(a, op, x, y);
    if r.is_some() { return r; }
    let r = r_eq_add(a, op, x, y);
    if r.is_some() { return r; }
    let r = crate::tv_rule_eq::r_eq_sub(a, op, x, y);
    if r.is_some() { return r; }
    let r = crate::tv_rule_eq::r_eq_low(a, op, x, y);
    if r.is_some() { return r; }
    let r = crate::tv_rule_bool::r_bool(a, op, x, y);
    if r.is_some() { return r; }
    let r = r_bound(a, op, x, y);
    if r.is_some() { return r; }
    let r = r_le(a, op, x, y);
    if r.is_some() { return r; }
    let r = crate::tv_rule_carry::r_borrow(a, op, x, y);
    if r.is_some() { return r; }
    let r = crate::tv_rule_carry::r_carry(a, op, x, y);
    if r.is_some() { return r; }
    let r = crate::tv_rule_mulh::r_mulh(a, op, x, y);
    if r.is_some() { return r; }
    let r = crate::tv_rule_div::r_div(a, op, x, y);
    if r.is_some() { return r; }
    r_float(a, op, x, y)
}

/// The normal form of `op(x, y)`: rewrites up to `fuel` times. Fuel only bounds the work; the value is right without it.
pub fn bin(a: &mut Arena, op: Op, x: usize, y: usize, fuel: u8) -> (r: usize)
    requires opnds_in(*old(a), x, y),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == op_val(op, val(old(a).ns@, q, x), val(old(a).ns@, q, y)),
    decreases fuel, 0nat,
{
    hide(op_val);
    let w = if fuel == 0 { None } else { rules(a, op, x, y) };
    let ghost a0 = *a;
    let r = match w {
        None => {
            let r = intern(a, Node::Bin(op, x, y));
            proof { lemma_bin_val(*a, r, op, x, y, a0); }
            return r;
        },
        Some(Rw::Is(i)) => i,
        Some(Rw::Tri(o, u, v, z)) => {
            let t = bin(a, o, u, v, fuel - 1);
            let ghost a1 = *a;
            proof { lemma_ext(a0, a1); }
            bin(a, o, t, z, fuel - 1)
        },
        Some(Rw::Ld(n, p)) => {
            let r = intern(a, Node::Load(n, p));
            proof {
                assert(node_ok(a.ns@[r as int], r as int));
                assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == rw_val(a0.ns@, q, Rw::Ld(n, p)) by { lemma_ext_val(a0, *a, q, p); }
            }
            r
        },
        Some(Rw::C(c)) => konst(a, c),
        Some(Rw::B(o, u, v)) => bin(a, o, u, v, fuel - 1),
        Some(Rw::Bc(o, u, c)) => bin_c(a, o, u, c, fuel - 1),
        Some(Rw::Sum(o, u, v, c)) => {
            let t = bin(a, o, u, v, fuel - 1);
            bin_c(a, o, t, c, fuel - 1)
        },
        Some(Rw::Not(o, u, v)) => {
            let t = bin(a, o, u, v, fuel - 1);
            bin_c(a, Op::Eq, t, 0, fuel - 1)
        },
        Some(Rw::Nc(o, u, c)) => {
            let t = bin_c(a, o, u, c, fuel - 1);
            bin_c(a, Op::Eq, t, 0, fuel - 1)
        },
        Some(Rw::Dm(u, c, k)) => {
            let t = bin_c(a, Op::Div, u, c, fuel - 1);
            bin_c(a, Op::Mul, t, k, fuel - 1)
        },
        Some(Rw::Ma(u, c, k)) => {
            let t = bin_c(a, Op::Mul, u, c, fuel - 1);
            bin_c(a, Op::Add, t, k, fuel - 1)
        },
        Some(Rw::Ng(x)) => {
            let z = konst(a, 0);
            let ghost a1 = *a;
            proof { lemma_ext(a0, a1); }
            bin(a, Op::Sub, z, x, fuel - 1)
        },
        Some(Rw::Rm(u, k)) => {
            let t = bin_c(a, Op::Add, k, u64::MAX, fuel - 1);
            let ghost a1 = *a;
            proof { lemma_ext(a0, a1); }
            bin(a, Op::And, u, t, fuel - 1)
        },
        Some(Rw::Cy(u, v)) => bin_cy(a, u, v, fuel - 1),
        Some(Rw::Km(k, x, c)) => bin_km(a, k, x, c, fuel - 1),
        Some(Rw::At(b, x, y, c, d)) => bin_at(a, b, x, y, c, d, fuel - 1),
        Some(Rw::Ms(u, v, c)) => {
            let t = bin_c(a, Op::Mul, v, c, fuel - 1);
            let ghost a1 = *a;
            proof { lemma_ext(a0, a1); }
            bin(a, Op::Sub, u, t, fuel - 1)
        },
    };
    proof {
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == op_val(op, val(a0.ns@, q, x), val(a0.ns@, q, y)) by {
            assert(rw_val(a0.ns@, q, w->Some_0) == op_val(op, val(a0.ns@, q, x), val(a0.ns@, q, y)));
        }
    }
    r
}

/// The carry of `u + v`.
fn bin_cy(a: &mut Arena, u: usize, v: usize, fuel: u8) -> (r: usize)
    requires old(a).wf(), old(a).has(u), old(a).has(v),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == rw_val(old(a).ns@, q, Rw::Cy(u, v)),
    decreases fuel, 2nat,
{
    hide(op_val);
    let ghost a0 = *a;
    let t = bin(a, Op::Add, u, v, fuel);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    bin(a, Op::Lt, t, u, fuel)
}

/// `b + (x - y) * c + d`.
fn bin_at(a: &mut Arena, b: usize, x: usize, y: usize, c: u64, d: u64, fuel: u8) -> (r: usize)
    requires old(a).wf(), old(a).has(b), old(a).has(x), old(a).has(y),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == rw_val(old(a).ns@, q, Rw::At(b, x, y, c, d)),
    decreases fuel, 2nat,
{
    hide(op_val);
    let ghost a0 = *a;
    let t = bin(a, Op::Sub, x, y, fuel);
    let ghost a1 = *a;
    let t = bin_c(a, Op::Mul, t, c, fuel);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_ext(a0, a2); }
    let t = bin(a, Op::Add, b, t, fuel);
    if d == 0 {
        proof { assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == op_val(Op::Add, val(a.ns@, q, t), 0) by { crate::tv_rule_lin::lemma_plus0(val(a.ns@, q, t)); } }
        return t;
    }
    let ghost a3 = *a;
    proof { lemma_ext(a0, a3); }
    bin_c(a, Op::Add, t, d, fuel)
}

/// `(k - x) & c`.
fn bin_km(a: &mut Arena, k: u64, x: usize, c: u64, fuel: u8) -> (r: usize)
    requires old(a).wf(), old(a).has(x),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == rw_val(old(a).ns@, q, Rw::Km(k, x, c)),
    decreases fuel, 2nat,
{
    hide(op_val);
    let ghost a0 = *a;
    let z = konst(a, k);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let t = bin(a, Op::Sub, z, x, fuel);
    bin_c(a, Op::And, t, c, fuel)
}

/// `bin` with a constant on the right.
pub fn bin_c(a: &mut Arena, op: Op, x: usize, c: u64, fuel: u8) -> (r: usize)
    requires old(a).wf(), old(a).has(x),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == op_val(op, val(old(a).ns@, q, x), c),
    decreases fuel, 1nat,
{
    hide(op_val);
    let ghost a0 = *a;
    let k = konst(a, c);
    let ghost a1 = *a;
    proof { lemma_ext(a0, a1); }
    let r = bin(a, op, x, k, fuel);
    proof {
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == op_val(op, val(a0.ns@, q, x), c) by {
            assert(val(a1.ns@, q, x) == val(a0.ns@, q, x) && val(a1.ns@, q, k) == c);
        }
    }
    r
}

/// A new node reads its operands where they were.
proof fn lemma_bin_val(a: Arena, r: usize, op: Op, x: usize, y: usize, a0: Arena)
    requires a.wf(), a.has(r), a.ns@[r as int] == Node::Bin(op, x, y), ext(a0, a), a0.has(x), a0.has(y),
    ensures forall|q: Rho| #[trigger] val(a.ns@, q, r) == op_val(op, val(a0.ns@, q, x), val(a0.ns@, q, y)),
{
    lemma_node_bin(a, r, op, x, y);
    assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == op_val(op, val(a0.ns@, q, x), val(a0.ns@, q, y)) by {
        lemma_ext_val(a0, a, q, x);
        lemma_ext_val(a0, a, q, y);
    }
}

// ---- narrow values and loads ----

/// A bound on the value, by the node's shape.
pub fn ub(a: &Arena, i: usize, fuel: u8) -> (r: u64)
    requires a.wf(), a.has(i),
    ensures forall|q: Rho| #[trigger] val(a.ns@, q, i) <= r,
    decreases fuel,
{
    proof { assert(node_ok(a.ns@[i as int], i as int)); }
    if fuel == 0 {
        return u64::MAX;
    }
    match a.ns[i] {
        Node::Const(c) => c,
        Node::Var(_) => u64::MAX,
        Node::Low(n, x) => {
            let m = mask_of(n);
            let u = ub(a, x, fuel - 1);
            proof {
                assert forall|q: Rho| #[trigger] val(a.ns@, q, i) <= m && val(a.ns@, q, i) <= u by {
                    let v = val(a.ns@, q, x);
                    assert(v as nat % bmod(n) <= v) by { vstd::arithmetic::div_mod::lemma_mod_decreases(v as nat, bmod(n)); }
                }
            }
            if u < m { u } else { m }
        },
        Node::Load(n, x) => {
            proof { assert forall|q: Rho| #[trigger] val(a.ns@, q, i) <= load_top(n) by { crate::tv_bits::lemma_le_top(q.mem, val(a.ns@, q, x), n); } }
            load_top_x(n)
        },
        Node::Bin(Op::Lt, _, _) | Node::Bin(Op::Slt, _, _) | Node::Bin(Op::Eq, _, _) => 1,
        Node::Bin(Op::And, x, y) => {
            let (u, v) = (ub(a, x, fuel - 1), ub(a, y, fuel - 1));
            proof {
                lemma_node_bin(*a, i, Op::And, x, y);
                assert(forall|p: u64, q: u64| #[trigger] (p & q) <= p && p & q <= q) by (bit_vector);
            }
            if u < v { u } else { v }
        },
        Node::Bin(Op::Shr, x, _) | Node::Bin(Op::Div, x, _) => { let u = ub(a, x, fuel - 1); crate::tv_rule_div::ub_quot(a, i, x, u) },
        Node::Bin(Op::Sub, _, _) => { let (u, v) = (crate::tv_rule_div::ub_rem(a, i), crate::tv_rule_brw::ub_brw(a, i)); if u < v { u } else { v } },
        Node::Bin(Op::Mul, x, y) => {
            let (u, v) = (ub(a, x, fuel - 1), ub(a, y, fuel - 1));
            proof {
                lemma_node_bin(*a, i, Op::Mul, x, y);
                assert forall|q: Rho| u * v <= u64::MAX implies #[trigger] val(a.ns@, q, i) <= u * v by {
                    let (c, d) = (val(a.ns@, q, x), val(a.ns@, q, y));
                    assert(c <= u && d <= v);
                    vstd::arithmetic::mul::lemma_mul_upper_bound(c as int, u as int, d as int, v as int);
                    vstd::arithmetic::mul::lemma_mul_nonnegative(c as int, d as int);
                    vstd::arithmetic::div_mod::lemma_small_mod((c * d) as nat, 0x1_0000_0000_0000_0000);
                }
            }
            match u.checked_mul(v) { Some(m) => m, None => u64::MAX }
        },
        Node::Bin(Op::Add, x, y) => {
            let (u, v) = (ub(a, x, fuel - 1), ub(a, y, fuel - 1));
            proof {
                lemma_node_bin(*a, i, Op::Add, x, y);
                assert forall|q: Rho| u + v <= u64::MAX implies #[trigger] val(a.ns@, q, i) <= u + v by {
                    let (c, d) = (val(a.ns@, q, x), val(a.ns@, q, y));
                    assert(c <= u && d <= v);
                    vstd::arithmetic::div_mod::lemma_small_mod((c + d) as nat, 0x1_0000_0000_0000_0000);
                }
            }
            match u.checked_add(v) { Some(m) => m, None => u64::MAX }
        },
        Node::Bin(Op::Or, x, y) => {
            let (u, v) = (ub(a, x, fuel - 1), ub(a, y, fuel - 1));
            proof {
                lemma_node_bin(*a, i, Op::Or, x, y);
                assert forall|q: Rho| u + v <= u64::MAX implies #[trigger] val(a.ns@, q, i) <= u + v by {
                    let (c, d) = (val(a.ns@, q, x), val(a.ns@, q, y));
                    assert(c <= u && d <= v);
                    assert(c | d <= add(c, d) || add(c, d) < c) by (bit_vector);
                }
            }
            let w = crate::tv_canon::cover(u, v);
            match u.checked_add(v) { Some(m) => if m < w { m } else { w }, None => w }
        },
        Node::Bin(Op::Xor, x, y) => {
            proof { lemma_node_bin(*a, i, Op::Xor, x, y); }
            crate::tv_canon::cover(ub(a, x, fuel - 1), ub(a, y, fuel - 1))
        },
        _ => u64::MAX,
    }
}

/// The greatest value of a load of `n` bytes; a slot's part may have three, five, six or seven (`tv_slots`).
pub open spec fn load_top(n: u8) -> u64 { if n == 3 { 0xff_ffff } else if n == 5 { 0xff_ffff_ffff } else if n == 6 { 0xffff_ffff_ffff } else if n == 7 { 0xff_ffff_ffff_ffff } else { mask_of_spec(n) } }

fn load_top_x(n: u8) -> (r: u64)
    ensures r == load_top(n),
{
    if n == 3 { 0xff_ffff } else if n == 5 { 0xff_ffff_ffff } else if n == 6 { 0xffff_ffff_ffff } else if n == 7 { 0xff_ffff_ffff_ffff } else { mask_of(n) }
}

pub open spec fn mask_of_spec(n: u8) -> u64 { (bmod(n) - 1) as u64 }

pub fn mask_of(n: u8) -> (r: u64)
    ensures r == mask_of_spec(n), r == bmod(n) - 1,
{
    if n == 1 { 0xff } else if n == 2 { 0xffff } else if n == 4 { 0xffff_ffff } else { u64::MAX }
}

/// The low bytes of a load are a narrower load.
pub proof fn lemma_low_load(m: Map<u64, u8>, a: u64, n: u8, k: u8)
    requires n == 1 || n == 2 || n == 4, k == 2 || k == 4 || k == 8, n < k,
    ensures le_bytes(m, a, n as nat) == (le_bytes(m, a, k as nat) as u64) as nat % bmod(n),
{
    vstd::arithmetic::power2::lemma2_to64();
    crate::tv_bits::lemma_le_bmod(m, a, k);
    crate::tv_step_opnd::lemma_le_low(m, a, n as nat, k as nat);
    assert(pow2((8 * n) as nat) == bmod(n));
}

/// The low `n` bytes of `x`: `x` itself if it is known to fit, and a narrower load of a load.
pub fn low(a: &mut Arena, n: u8, x: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, x) as nat % bmod(n),
{
    let ghost a0 = *a;
    let x = crate::tv_simp::strip(a, n, x, 12);
    if n == 1 || n == 2 || n == 4 {
        // the bytes may be those of a part
        let y = crate::tv_dig::shifted(a, n, x);
        if y != x { let ghost a1 = *a; let r = low_of(a, n, crate::tv_simp::strip(a, n, y, 12)); proof { lemma_ext_trans(a0, a1, *a); } return r; }
        proof { lemma_ext(a0, *a); }
    }
    let ghost a1 = *a;
    let y = low_konst(a, n, x);
    let ghost a2 = *a;
    let r = low_of(a, n, y);
    proof { lemma_ext_trans(a0, a1, a2); lemma_ext_trans(a0, a2, *a); }
    r
}

proof fn lemma_low_konst(z: u64, c: u64, d: u64, n: u8)
    requires n == 1 || n == 2 || n == 4, c as nat % bmod(n) == d as nat % bmod(n),
    ensures op_val(Op::Add, z, c) as nat % bmod(n) == op_val(Op::Add, z, d) as nat % bmod(n),
{
    let m = bmod(n) as int;
    crate::tv_simp::lemma_mod64(z + c, m);
    crate::tv_simp::lemma_mod64(z + d, m);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(z as int, c as int, m);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(z as int, d as int, m);
}

/// The low `n` bytes of `c`, taken as a signed number.
fn signed(c: u64, n: u8) -> (d: u64)
    requires n == 1 || n == 2 || n == 4,
    ensures c as nat % bmod(n) == d as nat % bmod(n),
{
    let m = mask_of(n);
    let d = if c & m > m / 2 { c | !m } else { c & m };
    proof {
        assert(m == 0xff ==> (c | !m) % 0x100 == c % 0x100 && (c & m) % 0x100 == c % 0x100) by (bit_vector);
        assert(m == 0xffff ==> (c | !m) % 0x1_0000 == c % 0x1_0000 && (c & m) % 0x1_0000 == c % 0x1_0000) by (bit_vector);
        assert(m == 0xffff_ffff ==> (c | !m) % 0x1_0000_0000 == c % 0x1_0000_0000 && (c & m) % 0x1_0000_0000 == c % 0x1_0000_0000) by (bit_vector);
    }
    d
}

/// A term with the low bytes of `x`, where `x` adds a constant: it is added as the signed number that its low bytes are, which is how MIR's subtraction of a small one has it.
fn low_konst(a: &mut Arena, n: u8, x: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) as nat % bmod(n) == val(old(a).ns@, q, x) as nat % bmod(n),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[x as int], x as int)); }
    if n != 1 && n != 2 && n != 4 { return x; }
    let (z, w) = match a.ns[x] { Node::Bin(Op::Add, z, w) => (z, w), _ => return x };
    let c = match as_const(a, w) { Some(c) => c, None => return x };
    let d = signed(c, n);
    if d == c { return x; }
    let k = konst(a, d);
    let ghost a1 = *a;
    let r = intern(a, Node::Bin(Op::Add, z, k));
    proof {
        lemma_node_bin(*a, r, Op::Add, z, k);
        lemma_ext_trans(a0, a1, *a);
        lemma_node_bin(a0, x, Op::Add, z, w);
        lemma_node_const(a0, w, c);
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) as nat % bmod(n) == val(a0.ns@, q, x) as nat % bmod(n) by {
            lemma_ext_val(a0, *a, q, z);
            lemma_ext_val(a1, *a, q, k);
            lemma_low_konst(val(a0.ns@, q, z), c, d, n);
        }
    }
    r
}

/// The low `n` bytes of `x`, taken as it stands.
fn low_of(a: &mut Arena, n: u8, x: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == val(old(a).ns@, q, x) as nat % bmod(n),
{
    let m = mask_of(n);
    let ghost a0 = *a;
    if ub(a, x, 8) <= m {
        proof {
            assert forall|q: Rho| #[trigger] val(a.ns@, q, x) == val(a.ns@, q, x) as nat % bmod(n) by {
                vstd::arithmetic::div_mod::lemma_small_mod(val(a.ns@, q, x) as nat, bmod(n));
            }
        }
        return x;
    }
    if n == 1 || n == 2 || n == 4 {
        if let Node::Load(k, y) = a.ns[x] {
            if n < k && (k == 2 || k == 4 || k == 8) {
                let ghost a1 = *a;
                proof { assert(node_ok(a.ns@[x as int], x as int)); }
                let r = load(a, n, y);
                proof {
                    assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, x) as nat % bmod(n) by {
                        lemma_low_load(q.mem, val(a1.ns@, q, y), n, k);
                    }
                }
                return r;
            }
        }
    }
    let r = intern(a, Node::Low(n, x));
    proof {
        assert(node_ok(a.ns@[r as int], r as int));
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, x) as nat % bmod(n) by {
            lemma_ext_val(a0, *a, q, x);
            assert(val(a0.ns@, q, x) as nat % bmod(n) <= u64::MAX);
        }
    }
    r
}

/// The `n` bytes of entry memory at `x`.
pub fn load(a: &mut Arena, n: u8, x: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x), n == 1 || n == 2 || n == 4 || n == 8,
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == le_bytes(q.mem, val(old(a).ns@, q, x), n as nat),
{
    let ghost a0 = *a;
    let r = intern(a, Node::Load(n, x));
    proof {
        assert(node_ok(a.ns@[r as int], r as int));
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == le_bytes(q.mem, val(a0.ns@, q, x), n as nat) by {
            lemma_ext_val(a0, *a, q, x);
            crate::tv_bits::lemma_le_bmod(q.mem, val(a0.ns@, q, x), n);
        }
    }
    r
}

// ---- what the facts say ----

/// The value of `t` on every valuation the facts allow, if they decide it: a constant, a fact, or a comparison with a
/// constant that a known bound settles.
pub fn known(a: &Arena, fs: &Vec<Fact>, t: usize) -> (r: Option<u64>)
    requires a.wf(), a.has(t), facts_in(a.ns@, fs@),
    ensures r matches Some(v) ==> forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, t) == v,
{
    if let Some(c) = as_const(a, t) {
        return Some(c);
    }
    let mut k: usize = 0;
    while k < fs.len()
        decreases fs@.len() - k,
    {
        if fs[k].t == t {
            proof { assert(fs@[k as int].t == t); }
            return Some(fs[k].v);
        }
        k += 1;
    }
    match a.ns[t] {
        Node::Bin(op, x, y) => {
            proof { lemma_node_bin(*a, t, op, x, y); }
            let c = match as_const(a, y) { Some(c) => c, None => return None };
            proof { lemma_node_const(*a, y, c); }
            match op { Op::Lt | Op::Eq | Op::Shr => {}, _ => return None }
            let (lo, hi) = range(a, fs, x);
            match op {
                Op::Lt => if hi < c { Some(1) } else if lo >= c { Some(0) } else { None },
                Op::Eq => if hi < c || lo > c { Some(0) } else if lo == hi { Some(1) } else { None },
                Op::Shr if c < 64 => {
                    let (l, h) = (crate::tv_bits::shr_x(lo, c), crate::tv_bits::shr_x(hi, c));
                    proof {
                        lemma_pow2_pos(c as nat);
                        let p = pow2(c as nat) as int;
                        assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies l <= #[trigger] val(a.ns@, q, t) <= h by {
                            let v = val(a.ns@, q, x);
                            assert(lo <= v <= hi);
                            vstd::arithmetic::div_mod::lemma_div_is_ordered(lo as int, v as int, p);
                            vstd::arithmetic::div_mod::lemma_div_is_ordered(v as int, hi as int, p);
                            vstd::arithmetic::div_mod::lemma_div_is_ordered_by_denominator(hi as int, 1, p);
                        }
                    }
                    if l == h { Some(l) } else { None }
                },
                _ => None,
            }
        },
        // a range of one value
        Node::Var(_) | Node::Load(_, _) | Node::Low(_, _) => { let (lo, hi) = range0(a, fs, t); if lo == hi { Some(lo) } else { None } },
        _ => None,
    }
}

/// The interval moved by `c`, if it stays in one piece.
pub fn moved(l: u64, h: u64, c: u64) -> (r: Option<(u64, u64)>)
    ensures r matches Some((l2, h2)) ==> forall|b: u64| l <= b <= h ==> l2 <= #[trigger] op_val(Op::Add, b, c) <= h2,
{
    if l <= h && (l > u64::MAX - c) == (h > u64::MAX - c) { Some((l.wrapping_add(c), h.wrapping_add(c))) } else { None }
}

/// All ones up to the highest bit of `x`.
fn ones(x: u64) -> (r: u64)
    ensures x <= r, r & add(r, 1) == 0,
{
    let mut m: u64 = 0;
    assert(0u64 & add(0, 1) == 0) by (bit_vector);
    while m < x
        invariant m & add(m, 1) == 0,
        decreases u64::MAX - m,
    {
        let n = (m << 1) | 1;
        proof {
            assert(m & add(m, 1) == 0 ==> ((m << 1) | 1) & add((m << 1) | 1, 1) == 0) by (bit_vector);
            assert(m & add(m, 1) == 0 && m < x ==> ((m << 1) | 1) > m) by (bit_vector);
        }
        m = n;
    }
    m
}

/// A bound for `x` where it is put together by OR or XOR: that of the parts, with all the bits below set.
fn top(a: &Arena, fs: &Vec<Fact>, x: usize, fuel: u8) -> (r: u64)
    requires a.wf(), a.has(x), facts_in(a.ns@, fs@),
    ensures forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> #[trigger] val(a.ns@, q, x) <= r,
    decreases fuel,
{
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    if fuel > 0 {
        if let Node::Bin(op @ (Op::Or | Op::Xor), y, z) = a.ns[x] {
            let (u, v) = (top(a, fs, y, fuel - 1), top(a, fs, z, fuel - 1));
            let m = ones(if u < v { v } else { u });
            proof {
                lemma_node_bin(*a, x, op, y, z);
                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, x) <= m by {
                    let (c, d) = (val(a.ns@, q, y), val(a.ns@, q, z));
                    assert(c <= m && d <= m);
                    assert(c <= m && d <= m && m & add(m, 1) == 0 ==> c | d <= m && c ^ d <= m) by (bit_vector);
                }
            }
            return m;
        }
    }
    range0(a, fs, x).1
}

/// The largest number up to `hi` that `z` can be where a fact says that its last bits are 0: a counter that goes up by 2 and is below 64 is at most 62.
fn evened(a: &Arena, fs: &Vec<Fact>, z: usize, hi: u64) -> (r: u64)
    requires a.wf(), a.has(z), facts_in(a.ns@, fs@),
    ensures r <= hi, forall|q: Rho| facts_ok(a.ns@, q, fs@) && #[trigger] val(a.ns@, q, z) <= hi ==> val(a.ns@, q, z) <= r,
{
    if hi & 1 == 0 { return hi; }
    let mut i: usize = 0;
    while i < fs.len()
        invariant i <= fs@.len(), a.wf(), a.has(z), facts_in(a.ns@, fs@),
        decreases fs.len() - i,
    {
        let f = fs[i];
        if f.v == 0 { if let Node::Bin(Op::And, x, m) = a.ns[f.t] { if x == z { if let Some(m) = as_const(a, m) { if m == 1 || m == 3 || m == 7 {
            proof {
                let mi = a.ns@[f.t as int]->Bin_2;
                lemma_node_bin(*a, f.t, Op::And, x, mi);
                lemma_node_const(*a, mi, m);
                assert(hi & !m <= hi) by (bit_vector);
                assert forall|q: Rho| facts_ok(a.ns@, q, fs@) && #[trigger] val(a.ns@, q, z) <= hi implies val(a.ns@, q, z) <= hi & !m by {
                    let v = val(a.ns@, q, z);
                    assert(val(a.ns@, q, fs@[i as int].t) == 0);
                    assert(v & m == 0);
                    assert(v <= hi & !m) by (bit_vector) requires v & m == 0, v <= hi, m == 1 || m == 3 || m == 7;
                }
            }
            return hi & !m;
        } } } } }
        i += 1;
    }
    hi
}

/// An interval for `x`: `range0`, and where `x` is `z + c` and `c` moves the interval of `z` in one piece, that.
pub fn range(a: &Arena, fs: &Vec<Fact>, x: usize) -> (r: (u64, u64))
    requires a.wf(), a.has(x), facts_in(a.ns@, fs@),
    ensures forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> r.0 <= #[trigger] val(a.ns@, q, x) <= r.1,
{
    if let Some(c) = as_const(a, x) {
        proof { lemma_node_const(*a, x, c); }
        return (c, c);
    }
    let (lo, hi) = range0(a, fs, x);
    proof { assert(node_ok(a.ns@[x as int], x as int)); }
    if let Node::Bin(Op::Or | Op::Xor, _, _) = a.ns[x] {
        let h = top(a, fs, x, 12);
        return (lo, if h < hi { h } else { hi });
    }
    if let Node::Bin(Op::Add, z, w) = a.ns[x] {
        if let Some(c) = as_const(a, w) {
            let (l, h) = range0(a, fs, z);
            let h = evened(a, fs, z, h);
            if let Some((l2, h2)) = moved(l, h, c) {
                proof {
                    lemma_node_bin(*a, x, Op::Add, z, w);
                    lemma_node_const(*a, w, c);
                    assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies l2 <= #[trigger] val(a.ns@, q, x) <= h2 by { assert(l <= val(a.ns@, q, z) <= h); }
                }
                return (if l2 > lo { l2 } else { lo }, if h2 < hi { h2 } else { hi });
            }
        }
    }
    // a sum that stands for a small number whatever its parts are
    if hi > 0xffff_ffff && matches!(a.ns[x], Node::Bin(Op::Sub | Op::Add | Op::Shr, _, _)) {
        let (l, h) = crate::tv_span::least(a, fs, x);
        return (if l > lo { l } else { lo }, if h < hi { h } else { hi });
    }
    if hi > 0xffff_ffff && matches!(a.ns[x], Node::Var(_)) {
        if let Some((l, h)) = crate::tv_beside::onward(a, fs, x) { return (if l > lo { l } else { lo }, if h < hi { h } else { hi }); }
    }
    if hi <= 0xff && lo < hi {
        let (n, z) = match a.ns[x] { Node::Low(n, z) => (n, z), _ => (8, x) };
        if n == 2 || n == 4 || n == 8 {
            proof { lemma_whole(*a, x, n, z); }
            return low_range(a, fs, x, z, lo, hi);
        }
    }
    (lo, hi)
}

proof fn lemma_byte_of(v: u64, n: u8)
    requires n == 2 || n == 4 || n == 8, v as nat % bmod(n) <= 0xff,
    ensures v as nat % bmod(n) == v % 0x100,
{
    if n == 2 { assert(v % 0x1_0000 <= 0xff ==> v % 0x1_0000 == v % 0x100) by (bit_vector); } else if n == 4 { assert(v % 0x1_0000_0000 <= 0xff ==> v % 0x1_0000_0000 == v % 0x100) by (bit_vector); } else {
        assert(v as nat % 0x1_0000_0000_0000_0000 == v);
        assert(v <= 0xff ==> v == v % 0x100) by (bit_vector);
    }
}

/// `x` is the low bytes of `z`, or `z`: where it is a byte it is the low byte of `z`.
proof fn lemma_whole(a: Arena, x: usize, n: u8, z: usize)
    requires a.wf(), a.has(x), n == 2 || n == 4 || n == 8, a.ns@[x as int] == Node::Low(n, z) || (n == 8 && z == x),
    ensures z <= x, forall|q: Rho| #[trigger] val(a.ns@, q, x) <= 0xff ==> val(a.ns@, q, x) == val(a.ns@, q, z) % 0x100,
{
    assert(node_ok(a.ns@[x as int], x as int));
    assert forall|q: Rho| #[trigger] val(a.ns@, q, x) <= 0xff implies val(a.ns@, q, x) == val(a.ns@, q, z) % 0x100 by {
        let v = val(a.ns@, q, z);
        if a.ns@[x as int] == Node::Low(n, z) { assert(val(a.ns@, q, x) == v as nat % bmod(n)); lemma_byte_of(v, n); } else {
            assert(bmod(8) == 0x1_0000_0000_0000_0000);
            assert(v as nat % bmod(8) == v) by { vstd::arithmetic::div_mod::lemma_small_mod(v as nat, bmod(8)); }
            assert(v == val(a.ns@, q, x));
            lemma_byte_of(v, 8);
        }
    }
}

/// The interval `lo..=hi` of `x`, a byte, with what the facts say of the low byte of `z`, which is the same.
fn low_range(a: &Arena, fs: &Vec<Fact>, x: usize, z: usize, lo: u64, hi: u64) -> (r: (u64, u64))
    requires
        a.wf(), a.has(x), a.has(z), facts_in(a.ns@, fs@), hi <= 0xff, forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> lo <= #[trigger] val(a.ns@, q, x) <= hi,
        forall|q: Rho| #[trigger] val(a.ns@, q, x) <= 0xff ==> val(a.ns@, q, x) == val(a.ns@, q, z) % 0x100,
    ensures forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> r.0 <= #[trigger] val(a.ns@, q, x) <= r.1,
{
    let mut k: usize = 0;
    while k < fs.len()
        invariant
            a.wf(), a.has(x), a.has(z), facts_in(a.ns@, fs@), k <= fs@.len(), hi <= 0xff, forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> lo <= #[trigger] val(a.ns@, q, x) <= hi,
            forall|q: Rho| #[trigger] val(a.ns@, q, x) <= 0xff ==> val(a.ns@, q, x) == val(a.ns@, q, z) % 0x100,
        decreases fs@.len() - k,
    {
        let t = fs[k].t;
        proof { assert(fs@[k as int].t < a.ns@.len()); assert(node_ok(a.ns@[t as int], t as int)); }
        let u = match a.ns[t] { Node::Bin(Op::Eq, u, _) | Node::Bin(Op::Lt, u, _) => u, _ => t };
        if u != x {
            if let Node::Low(1, y) = a.ns[u] {
                if y == z {
                    let (l, h) = range0(a, fs, u);
                    proof {
                        assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies l <= #[trigger] val(a.ns@, q, x) <= h by {
                            assert(node_ok(a.ns@[u as int], u as int));
                            assert(val(a.ns@, q, u) == val(a.ns@, q, z) as nat % bmod(1));
                            assert(l <= val(a.ns@, q, u) <= h);
                        }
                    }
                    return (if l > lo { l } else { lo }, if h < hi { h } else { hi });
                }
            }
        }
        k += 1;
    }
    (lo, hi)
}

/// The bytes that may be read lie below the end of the addresses.
proof fn lemma_can_end(a: Arena, i: usize, q: Rho)
    requires a.wf(), a.has(i), a.ns@[i as int] is Can, val(a.ns@, q, i) == 1,
    ensures val(a.ns@, q, a.ns@[i as int]->Can_1) + val(a.ns@, q, a.ns@[i as int]->Can_2) <= 0x1_0000_0000_0000_0000,
{
    assert(node_ok(a.ns@[i as int], i as int));
}

/// An interval for `x`: from its shape, from a fact about it, and from the facts `x < c` and `!(x < c)`.
pub fn range0(a: &Arena, fs: &Vec<Fact>, x: usize) -> (r: (u64, u64))
    requires a.wf(), a.has(x), facts_in(a.ns@, fs@),
    ensures forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> r.0 <= #[trigger] val(a.ns@, q, x) <= r.1,
{
    let mut lo: u64 = 0;
    let mut hi: u64 = ub(a, x, 8);
    let mut k: usize = 0;
    while k < fs.len()
        invariant
            a.wf(), a.has(x), facts_in(a.ns@, fs@), k <= fs@.len(),
            forall|q: Rho| facts_ok(a.ns@, q, fs@) ==> lo <= #[trigger] val(a.ns@, q, x) <= hi,
        decreases fs@.len() - k,
    {
        let f = fs[k];
        proof {
            assert(fs@[k as int].t < a.ns@.len());
            assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, f.t) == f.v by { assert(fs@[k as int] == f); }
        }
        if f.t == x {
            return (f.v, f.v);
        }
        if let Node::Bin(Op::Eq, u, w) = a.ns[f.t] {
            if u == x && f.v == 0 {
                if let Some(c) = as_const(a, w) {
                    proof {
                        lemma_node_bin(*a, f.t, Op::Eq, u, w);
                        lemma_node_const(*a, w, c);
                        assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, x) != c by { assert(val(a.ns@, q, f.t) == f.v); }
                    }
                    if c == lo && c < hi { lo = c + 1; } else if c == hi && lo < c { hi = c - 1; }
                }
            }
        }
        if let Node::Bin(Op::Lt, u, w) = a.ns[f.t] {
            if u == x {
                if let Some(c) = as_const(a, w) {
                    proof {
                        lemma_node_bin(*a, f.t, Op::Lt, u, w);
                        lemma_node_const(*a, w, c);
                        assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies f.v == b2u(#[trigger] val(a.ns@, q, x) < c) by {
                            assert(val(a.ns@, q, f.t) == f.v);
                        }
                    }
                    if f.v == 1 && c > 0 {
                        if c - 1 < hi { hi = c - 1; }
                    } else if f.v == 0 && c > lo {
                        lo = c;
                    }
                }
            } else if w == x && f.v == 1 && lo == 0 && hi > 0 {
                // something is below it
                proof {
                    lemma_node_bin(*a, f.t, Op::Lt, u, w);
                    assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, x) >= 1 by { assert(val(a.ns@, q, f.t) == f.v); }
                }
                lo = 1;
            }
        }
        // what may be read ends where the addresses do
        if let Node::Can(_, u, n) = a.ns[f.t] {
            if u == x && f.v == 1 {
                proof { assert(node_ok(a.ns@[f.t as int], f.t as int)); }
                if let Some(c) = as_const(a, n) {
                    if c > 0 && u64::MAX - c < hi && lo <= u64::MAX - c {
                        proof {
                            lemma_node_const(*a, n, c);
                            assert forall|q: Rho| facts_ok(a.ns@, q, fs@) implies #[trigger] val(a.ns@, q, x) <= u64::MAX - c + 1 by { assert(val(a.ns@, q, f.t) == f.v); lemma_can_end(*a, f.t, q); }
                        }
                        hi = u64::MAX - c + 1;
                    }
                }
            }
        }
        k += 1;
    }
    (lo, hi)
}

} // verus!

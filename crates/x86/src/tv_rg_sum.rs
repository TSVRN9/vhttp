//! More accesses `tv_step_rg` shows inside a region: at a constant offset, under a lower bound the facts give the length; and of one byte at
//! the pointer plus a sum of any number of terms, the same terms as an index the facts bound by the length.
use crate::abi::Layout;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_step_rg::*;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// `ts` summed, and `c`.
struct Sum { ts: Vec<usize>, c: u64 }

spec fn add_up(ns: Seq<Node>, q: Rho, ts: Seq<usize>) -> int
    decreases ts.len(),
{
    if ts.len() == 0 { 0 } else { add_up(ns, q, ts.drop_last()) + val(ns, q, ts.last()) }
}

proof fn lemma_cat(ns: Seq<Node>, q: Rho, s: Seq<usize>, t: Seq<usize>)
    ensures add_up(ns, q, s + t) == add_up(ns, q, s) + add_up(ns, q, t),
    decreases t.len(),
{
    if t.len() == 0 { assert(s + t =~= s); } else {
        assert((s + t).drop_last() =~= s + t.drop_last());
        lemma_cat(ns, q, s, t.drop_last());
    }
}

proof fn lemma_without(ns: Seq<Node>, q: Rho, s: Seq<usize>, i: int)
    requires 0 <= i < s.len(),
    ensures add_up(ns, q, s.remove(i)) == add_up(ns, q, s) - val(ns, q, s[i]),
    decreases s.len(),
{
    if i == s.len() - 1 { assert(s.remove(i) =~= s.drop_last()); } else {
        assert(s.remove(i).drop_last() =~= s.drop_last().remove(i));
        lemma_without(ns, q, s.drop_last(), i);
    }
}

proof fn lemma_wraps(a: int, b: int, c: int)
    ensures wrap(wrap(a) + wrap(b)) == wrap(a + b), wrap(wrap(a) + b) == wrap(a + b),
{
    vstd::arithmetic::div_mod::lemma_add_mod_noop(a, b, 0x1_0000_0000_0000_0000);
    vstd::arithmetic::div_mod::lemma_add_mod_noop_right(b, a, 0x1_0000_0000_0000_0000);
}

/// Two sums, each cut to 64 bits, added.
proof fn lemma_two_sums(u: int, v: int, c: u64, d: u64)
    ensures wrap(wrap(u + c) + wrap(v + d)) == wrap(u + v + c.wrapping_add(d)),
{
    lemma_wraps(u + c, v + d, 0);
    lemma_wraps(c + d, u + v, 0);
}

/// The term as a sum.
#[verifier::spinoff_prover]
fn flat(a: &Arena, t: usize, fuel: u8) -> (r: Sum)
    requires a.wf(), a.has(t),
    ensures forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(add_up(a.ns@, q, r.ts@) + r.c),
    decreases fuel,
{
    hide(wrap);
    hide(op_val);
    proof { assert(node_ok(a.ns@[t as int], t as int)); }
    if fuel > 0 {
        match a.ns[t] {
            Node::Const(c) => { proof { reveal(wrap); } return Sum { ts: Vec::new(), c }; },
            Node::Bin(Op::Add, x, y) => {
                let l = flat(a, x, fuel - 1);
                let mut k = flat(a, y, fuel - 1);
                let mut ts = l.ts;
                let ghost (t1, t2) = (ts@, k.ts@);
                ts.append(&mut k.ts);
                let c = l.c.wrapping_add(k.c);
                proof {
                    lemma_node_bin(*a, t, Op::Add, x, y);
                    assert(ts@ =~= t1 + t2);
                    assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(add_up(a.ns@, q, ts@) + c) by {
                        lemma_cat(a.ns@, q, t1, t2);
                        let (u, v) = (add_up(a.ns@, q, t1), add_up(a.ns@, q, t2));
                        assert(val(a.ns@, q, x) == wrap(u + l.c) && val(a.ns@, q, y) == wrap(v + k.c));
                        assert(val(a.ns@, q, t) == wrap(val(a.ns@, q, x) + val(a.ns@, q, y))) by { reveal(op_val); }
                        lemma_two_sums(u, v, l.c, k.c);
                    }
                }
                return Sum { ts, c };
            },
            _ => {},
        }
    }
    let mut ts: Vec<usize> = Vec::new();
    ts.push(t);
    proof {
        assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(add_up(a.ns@, q, ts@) + 0) by {
            reveal_with_fuel(add_up, 2);
            reveal(wrap);
            assert(ts@.drop_last() =~= seq![]);
            vstd::arithmetic::div_mod::lemma_small_mod(val(a.ns@, q, t) as nat, 0x1_0000_0000_0000_0000);
        }
    }
    Sum { ts, c: 0 }
}

/// Takes the first `t` out of `ts`.
fn take_out(ts: &mut Vec<usize>, t: usize) -> (r: bool)
    ensures r ==> forall|ns: Seq<Node>, q: Rho| #[trigger] add_up(ns, q, final(ts)@) == add_up(ns, q, old(ts)@) - val(ns, q, t),
{
    let ghost s0 = ts@;
    let mut k: usize = 0;
    while k < ts.len()
        invariant ts@ == s0, s0 == old(ts)@,
        decreases ts@.len() - k,
    {
        if ts[k] == t {
            ts.remove(k);
            proof { assert forall|ns: Seq<Node>, q: Rho| #[trigger] add_up(ns, q, ts@) == add_up(ns, q, s0) - val(ns, q, t) by { lemma_without(ns, q, s0, k as int); } }
            return true;
        }
        k += 1;
    }
    false
}

fn copy(v: &Vec<usize>) -> (r: Vec<usize>)
    ensures r@ == v@,
{
    let mut r: Vec<usize> = Vec::new();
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

/// The same terms in some order.
fn same_terms(x: &Vec<usize>, y: Vec<usize>) -> (r: bool)
    ensures r ==> forall|ns: Seq<Node>, q: Rho| #[trigger] add_up(ns, q, x@) == add_up(ns, q, y@),
{
    let (mut s, mut t) = (copy(x), y);
    let ghost (s0, t0) = (s@, t@);
    while t.len() > 0
        invariant forall|ns: Seq<Node>, q: Rho| add_up(ns, q, s@) - add_up(ns, q, t@) == #[trigger] add_up(ns, q, s0) - add_up(ns, q, t0),
        decreases t@.len(),
    {
        let ghost (s1, t1) = (s@, t@);
        let e = match t.pop() { Some(e) => e, None => return false };
        if !take_out(&mut s, e) { return false; }
        proof {
            assert(t@ =~= t1.drop_last());
            assert forall|ns: Seq<Node>, q: Rho| add_up(ns, q, s@) - add_up(ns, q, t@) == #[trigger] add_up(ns, q, s0) - add_up(ns, q, t0) by {
                assert(add_up(ns, q, s@) == add_up(ns, q, s1) - val(ns, q, e));
                assert(add_up(ns, q, t1) == add_up(ns, q, t1.drop_last()) + val(ns, q, e));
            }
        }
    }
    s.len() == 0
}

/// Takes the variable `v` out of `ts`.
fn take_var(a: &Arena, ts: &mut Vec<usize>, v: usize) -> (r: bool)
    requires a.wf(),
    ensures r ==> forall|q: Rho| q.vars.len() > v ==> #[trigger] add_up(a.ns@, q, final(ts)@) == add_up(a.ns@, q, old(ts)@) - q.vars[v as int],
{
    let mut k: usize = 0;
    while k < ts.len()
        invariant a.wf(), ts@ == old(ts)@,
        decreases ts@.len() - k,
    {
        let t = ts[k];
        if t < a.ns.len() {
            if let Node::Var(w) = a.ns[t] {
                if w == v { return take_out(ts, t); }
            }
        }
        k += 1;
    }
    false
}

/// A value the facts keep the variable `v` at or over.
fn at_least(a: &Arena, fs: &Vec<Fact>, v: usize) -> (r: u64)
    requires a.wf(), facts_in(a.ns@, fs@),
    ensures forall|q: Rho| q.vars.len() > v && #[trigger] facts_ok(a.ns@, q, fs@) ==> r <= q.vars[v as int],
{
    let mut lo: u64 = 0;
    let mut i: u8 = 0;
    // twice, as `v != lo` helps once `lo` is found
    while i < 4
        invariant a.wf(), facts_in(a.ns@, fs@), forall|q: Rho| q.vars.len() > v && #[trigger] facts_ok(a.ns@, q, fs@) ==> lo <= q.vars[v as int],
        decreases 4 - i,
    {
        let mut k: usize = 0;
        while k < fs.len()
            invariant a.wf(), facts_in(a.ns@, fs@), forall|q: Rho| q.vars.len() > v && #[trigger] facts_ok(a.ns@, q, fs@) ==> lo <= q.vars[v as int],
            decreases fs@.len() - k,
        {
            let f = fs[k];
            proof { assert(a.has(fs@[k as int].t)); assert(node_ok(a.ns@[f.t as int], f.t as int)); }
            if let Node::Bin(op, x, y) = a.ns[f.t] {
                proof { lemma_node_bin(*a, f.t, op, x, y); }
                let ghost lo0 = lo;
                match (op, a.ns[x], a.ns[y]) {
                    (Op::Lt, Node::Var(w), Node::Const(c)) => if w == v && f.v == 0 && c > lo { lo = c; },
                    (Op::Lt, Node::Const(c), Node::Var(w)) => if w == v && f.v == 1 && c < u64::MAX && c + 1 > lo { lo = c + 1; },
                    (Op::Eq, Node::Var(w), Node::Const(c)) => if w == v && f.v == 0 && c == lo && c < u64::MAX { lo = c + 1; } else if w == v && f.v == 1 && c > lo { lo = c; },
                    _ => {},
                }
                proof {
                    assert forall|q: Rho| q.vars.len() > v && #[trigger] facts_ok(a.ns@, q, fs@) implies lo <= q.vars[v as int] by {
                        assert(val(a.ns@, q, fs@[k as int].t) == f.v);
                        assert(lo0 <= q.vars[v as int]);
                    }
                }
            } else if let Node::Var(w) = a.ns[f.t] {
                if w == v && f.v > lo {
                    lo = f.v;
                    proof { assert forall|q: Rho| q.vars.len() > v && #[trigger] facts_ok(a.ns@, q, fs@) implies lo <= q.vars[v as int] by { assert(val(a.ns@, q, fs@[k as int].t) == f.v); } }
                }
            }
            k += 1;
        }
        i += 1;
    }
    lo
}

/// `tv_step_rg::in_rg` for these accesses.
#[verifier::spinoff_prover]
pub fn in_sum(a: &Arena, fs: &Vec<Fact>, g: Rg, at: usize, n: u8) -> (r: bool)
    requires a.wf(), a.has(at), facts_in(a.ns@, fs@), n_ok(n),
    ensures r ==> forall|q: Rho, lay: Layout, s0: MState|
        #![trigger pin(q, lay, s0), val(a.ns@, q, at)]
        pin(q, lay, s0) && rg_ok(g, lay, s0) && facts_ok(a.ns@, q, fs@) ==> inside(q, g, s0, val(a.ns@, q, at), n),
{
    hide(rg_ok);
    let r = match g.len { RLen::Reg(r) => r, _ => return false };
    if g.p >= 16 || r >= 16 || !(g.w == 1 || g.w == 2 || g.w == 4 || g.w == 8) { return false; }
    let mut s = flat(a, at, 16);
    let ghost s0ts = s.ts@;
    if !take_var(a, &mut s.ts, V_GPR + g.p) { return false; }
    proof {
        assert forall|q: Rho, lay: Layout, s0: MState| #[trigger] pin(q, lay, s0) implies val(a.ns@, q, at) == wrap(s0.gpr[g.p as int] + add_up(a.ns@, q, s.ts@) + s.c) by {
            assert(q.vars[V_GPR + g.p as int] == s0.gpr[g.p as int]);
            assert(add_up(a.ns@, q, s.ts@) == add_up(a.ns@, q, s0ts) - q.vars[V_GPR + g.p as int]);
        }
    }
    if s.ts.len() == 0 {
        let lo = at_least(a, fs, V_GPR + r);
        if s.c > 0xffff_ffff || lo > 0xffff_ffff { return false; }
        assert(lo * g.w <= 0xffff_ffff * 8) by (nonlinear_arith) requires lo <= 0xffff_ffff, 0 <= g.w <= 8;
        if s.c + n as u64 > lo * g.w as u64 { return false; }
        proof {
            assert forall|q: Rho, lay: Layout, s0: MState| #![trigger pin(q, lay, s0), val(a.ns@, q, at)]
                pin(q, lay, s0) && rg_ok(g, lay, s0) && facts_ok(a.ns@, q, fs@) implies inside(q, g, s0, val(a.ns@, q, at), n) by {
                let (p, len) = (s0.gpr[g.p as int], s0.gpr[r as int]);
                assert(p + rg_len(g, s0) * g.w <= 0x1_0000_0000_0000_0000 && rg_len(g, s0) == len) by { reveal(rg_ok); }
                assert(q.vars[V_GPR + r as int] == len);
                assert(lo * g.w <= len * g.w) by (nonlinear_arith) requires lo <= len, 0 <= g.w;
                assert(add_up(a.ns@, q, s.ts@) == 0);
                vstd::arithmetic::div_mod::lemma_small_mod((p + s.c) as nat, 0x1_0000_0000_0000_0000);
            }
        }
        return true;
    }
    if g.w != 1 || n != 1 { return false; }
    let mut k: usize = 0;
    while k < fs.len()
        invariant
            a.wf(), a.has(at), facts_in(a.ns@, fs@), r < 16, g.p < 16, g.len == RLen::Reg(r), g.w == 1, n == 1,
            forall|q: Rho, lay: Layout, s0: MState| #[trigger] pin(q, lay, s0) ==> val(a.ns@, q, at) == wrap(s0.gpr[g.p as int] + add_up(a.ns@, q, s.ts@) + s.c),
        decreases fs@.len() - k,
    {
        let f = fs[k];
        proof { assert(a.has(fs@[k as int].t)); }
        if let Some(e) = bound_of(a, f, r) {
            let m = flat(a, e, 16);
            let (mc, mts) = (m.c, m.ts);
            if mc == s.c && same_terms(&s.ts, mts) {
                proof {
                    assert forall|q: Rho, lay: Layout, s0: MState| #![trigger pin(q, lay, s0), val(a.ns@, q, at)]
                        pin(q, lay, s0) && rg_ok(g, lay, s0) && facts_ok(a.ns@, q, fs@) implies inside(q, g, s0, val(a.ns@, q, at), n) by {
                        let (p, len) = (s0.gpr[g.p as int], s0.gpr[r as int]);
                        assert(p + rg_len(g, s0) * g.w <= 0x1_0000_0000_0000_0000 && rg_len(g, s0) == len) by { reveal(rg_ok); }
                        assert(q.vars[V_GPR + r as int] == len);
                        assert(val(a.ns@, q, fs@[k as int].t) == f.v);
                        assert(val(a.ns@, q, e) < len);
                        lemma_byte_inside(p, len, add_up(a.ns@, q, s.ts@), s.c, val(a.ns@, q, at));
                    }
                }
                return true;
            }
        }
        k += 1;
    }
    false
}

} // verus!

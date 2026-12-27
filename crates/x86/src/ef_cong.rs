//! **Two terms with the same low bytes, operand by operand** (docs/x86/calls.md §2.4). The machine keeps a byte in a wide register, or selects between two of them, and goes on
//! with the sum; MIR's sum is of the byte. The low bytes of a sum, a difference, a product and a bitwise operation are told by those of the operands, and there the facts may
//! make two terms equal that are no part of one another's rewriting: `h` and `l`, of which neither is less.
use crate::tv_case::back_to;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
#[cfg(verus_keep_ghost)]
use crate::tv_lows::{lemma_mod_arith, lemma_mod_bits};
use crate::tv_mx::eq_under;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// The low `n` bytes of the two are the same where the facts hold.
pub open spec fn like(ns: Seq<Node>, fs: Seq<Fact>, n: u8, x: usize, y: usize) -> bool {
    forall|q: Rho| #[trigger] facts_ok(ns, q, fs) ==> val(ns, q, x) as nat % bmod(n) == val(ns, q, y) as nat % bmod(n)
}

/// The operations whose low bytes the operands' low bytes tell.
pub open spec fn by_low(op: Op) -> bool { op is Add || op is Sub || op is Mul || op is And || op is Or || op is Xor }

proof fn lemma_by_low(n: u8, op: Op, x: u64, y: u64, u: u64, w: u64)
    requires n == 1 || n == 2 || n == 4, by_low(op), x as nat % bmod(n) == u as nat % bmod(n), y as nat % bmod(n) == w as nat % bmod(n),
    ensures op_val(op, x, y) as nat % bmod(n) == op_val(op, u, w) as nat % bmod(n),
{
    match op {
        Op::Add | Op::Sub | Op::Mul => { lemma_mod_arith(n, x, y, op); lemma_mod_arith(n, u, w, op); },
        _ => { lemma_mod_bits(n, x, y); lemma_mod_bits(n, u, w); },
    }
}

/// The two terms are the same operation, of operands with the same low bytes.
proof fn lemma_like_bin(ns: Seq<Node>, fs: Seq<Fact>, n: u8, op: Op, s: usize, t: usize, x: usize, y: usize, u: usize, w: usize)
    requires
        n == 1 || n == 2 || n == 4, by_low(op), x < s, y < s, u < t, w < t,
        s < ns.len(), t < ns.len(), ns[s as int] == Node::Bin(op, x, y), ns[t as int] == Node::Bin(op, u, w), like(ns, fs, n, x, u), like(ns, fs, n, y, w),
    ensures like(ns, fs, n, s, t),
{
    assert forall|q: Rho| #[trigger] facts_ok(ns, q, fs) implies val(ns, q, s) as nat % bmod(n) == val(ns, q, t) as nat % bmod(n) by {
        lemma_by_low(n, op, val(ns, q, x), val(ns, q, y), val(ns, q, u), val(ns, q, w));
    }
}

/// The low `n` bytes of the two are the same by the facts, as they stand.
fn now(a: &mut Arena, fs: &Vec<Fact>, n: u8, x: usize, y: usize) -> (r: bool)
    requires old(a).wf(), old(a).has(x), old(a).has(y), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> like(old(a).ns@, fs@, n, x, y),
{
    if x == y { return true; }
    let ghost a0 = *a;
    let k = a.ns.len();
    let u = low(a, n, x);
    let ghost a1 = *a;
    let w = low(a, n, y);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_facts_ext(a0, a2, fs@); }
    let r = eq_under(a, fs, u, w);
    proof {
        lemma_ext_trans(a0, a2, *a);
        if r {
            assert forall|q: Rho| #[trigger] facts_ok(a0.ns@, q, fs@) implies val(a0.ns@, q, x) as nat % bmod(n) == val(a0.ns@, q, y) as nat % bmod(n) by {
                assert(facts_ok(a2.ns@, q, fs@));
                assert(val(a1.ns@, q, u) == val(a0.ns@, q, x) as nat % bmod(n));
                lemma_ext_val(a1, a2, q, u);
                assert(val(a2.ns@, q, w) == val(a1.ns@, q, y) as nat % bmod(n));
                lemma_ext_val(a0, a1, q, y);
            }
        }
    }
    back_to(a, k, Ghost(a0));
    r
}

/// **The low `n` bytes of `x` and `y` are the same where the facts hold.** The arena is left as it was.
pub fn low_like(a: &mut Arena, fs: &Vec<Fact>, n: u8, x: usize, y: usize, fuel: u8) -> (r: bool)
    requires old(a).wf(), old(a).has(x), old(a).has(y), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> like(old(a).ns@, fs@, n, x, y),
    decreases fuel,
{
    if !(n == 1 || n == 2 || n == 4) { return false; }
    if now(a, fs, n, x, y) { return true; }
    if fuel == 0 { return false; }
    let (s, t) = (crate::tv_simp::strip(a, n, x, 4), crate::tv_simp::strip(a, n, y, 4));
    proof { assert(node_ok(a.ns@[s as int], s as int)); assert(node_ok(a.ns@[t as int], t as int)); }
    match (a.ns[s], a.ns[t]) {
        (Node::Bin(o, p, q), Node::Bin(e, u, w)) => {
            if !matches!(o, Op::Add | Op::Sub | Op::Mul | Op::And | Op::Or | Op::Xor) || !op_eq(o, e) { return false; }
            let r = low_like(a, fs, n, p, u, fuel - 1) && low_like(a, fs, n, q, w, fuel - 1);
            proof {
                if r {
                    lemma_like_bin(a.ns@, fs@, n, o, s, t, p, q, u, w);
                    assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) implies val(a.ns@, q, x) as nat % bmod(n) == val(a.ns@, q, y) as nat % bmod(n) by {
                        assert(val(a.ns@, q, s) as nat % bmod(n) == val(a.ns@, q, x) as nat % bmod(n));
                        assert(val(a.ns@, q, t) as nat % bmod(n) == val(a.ns@, q, y) as nat % bmod(n));
                    }
                }
            }
            r
        },
        _ => false,
    }
}

/// Two truncations to the same length, of terms with the same low bytes.
pub fn cong(a: &mut Arena, fs: &Vec<Fact>, x: usize, y: usize) -> (r: bool)
    requires old(a).wf(), old(a).has(x), old(a).has(y), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), final(a).ns@ == old(a).ns@, r ==> forall|q: Rho| #[trigger] facts_ok(old(a).ns@, q, fs@) ==> val(old(a).ns@, q, x) == val(old(a).ns@, q, y),
{
    proof { assert(node_ok(a.ns@[x as int], x as int)); assert(node_ok(a.ns@[y as int], y as int)); }
    match (a.ns[x], a.ns[y]) {
        (Node::Low(n, u), Node::Low(k, w)) => n == k && low_like(a, fs, n, u, w, 3),
        _ => false,
    }
}

proof fn lemma_steps(x: u64, y: u64, d: u64, m: u64)
    requires m == 1 || m == 3 || m == 7, x == crate::state::wrap(y + d),
    ensures x & m == add(y & m, d) & m,
{
    crate::ef_byte::lemma_plain(y, d);
    assert(op_val(Op::Add, y, d) == x);
    assert(x == add(y, d));
    assert(add(y, d) & 1 == add(y & 1, d) & 1) by (bit_vector);
    assert(add(y, d) & 3 == add(y & 3, d) & 3) by (bit_vector);
    assert(add(y, d) & 7 == add(y & 7, d) & 7) by (bit_vector);
}

/// **The low bits `m` of `x`, by those that the facts give a term from which it is some steps away**: of an odd counter, one more is even.
pub fn steps(a: &Arena, fs: &Vec<Fact>, x: usize, m: u64, y: usize, w: u64) -> (r: Option<u64>)
    requires a.wf(), a.has(x), a.has(y), facts_in(a.ns@, fs@),
    ensures r matches Some(v) ==> forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) && val(a.ns@, q, y) & m == w ==> val(a.ns@, q, x) & m == v,
{
    if !(m == 1 || m == 3 || m == 7) { return None; }
    let d = match crate::tv_lin::off(a, fs, x, y) { Some(d) => d, None => return None };
    proof {
        assert forall|q: Rho| #[trigger] facts_ok(a.ns@, q, fs@) && val(a.ns@, q, y) & m == w implies val(a.ns@, q, x) & m == add(w, d) & m by {
            lemma_steps(val(a.ns@, q, x), val(a.ns@, q, y), d, m);
            assert(add(val(a.ns@, q, y) & m, d) == add(w, d));
        }
    }
    let v = w.wrapping_add(d);
    proof { crate::ef_byte::lemma_plain(w, d); }
    Some(v & m)
}

} // verus!

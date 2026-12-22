//! One term for all orders and groupings of an `|`, a `^` or an `&` (docs/x86/design.md §8.4). Compiled code groups a chain as the registers
//! suit it. `canon` flattens each chain into its operands, sorts them by their id and folds them again; the low bytes of a chain are the
//! chain of the low bytes. A sum is collected the same way, and its carries (`tv_carry`). Two terms are compared by it once `simp` found them different (`tv_mx::eq_under`).
use crate::tv_carry::{carries, mm_new, Mm};
#[cfg(verus_keep_ghost)]
use crate::tv_carry::{lemma_mm_ext, mm_ok};
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// `x | y` and `x ^ y` fill no byte that neither of them reaches: `u` and `v` bound them, and the result bounds both.
pub fn cover(u: u64, v: u64) -> (r: u64)
    ensures forall|x: u64, y: u64| x <= u && y <= v ==> #[trigger] (x | y) <= r, forall|x: u64, y: u64| x <= u && y <= v ==> #[trigger] (x ^ y) <= r,
{
    let w = if u < v { v } else { u };
    proof {
        assert forall|x: u64, y: u64| x <= u && y <= v implies #[trigger] (x | y) <= (if w <= 1 { 1 } else if w <= 0xff { 0xff } else if w <= 0xffff { 0xffff } else if w <= 0xffff_ffff { 0xffff_ffffu64 } else { u64::MAX }) by { lemma_cover(x, y); }
        assert forall|x: u64, y: u64| x <= u && y <= v implies #[trigger] (x ^ y) <= (if w <= 1 { 1 } else if w <= 0xff { 0xff } else if w <= 0xffff { 0xffff } else if w <= 0xffff_ffff { 0xffff_ffffu64 } else { u64::MAX }) by { lemma_cover(x, y); }
    }
    if w <= 1 { 1 } else if w <= 0xff { 0xff } else if w <= 0xffff { 0xffff } else if w <= 0xffff_ffff { 0xffff_ffff } else { u64::MAX }
}

proof fn lemma_cover(x: u64, y: u64)
    ensures
        x <= 1 && y <= 1 ==> x | y <= 1 && x ^ y <= 1,
        x <= 0xff && y <= 0xff ==> x | y <= 0xff && x ^ y <= 0xff,
        x <= 0xffff && y <= 0xffff ==> x | y <= 0xffff && x ^ y <= 0xffff,
        x <= 0xffff_ffff && y <= 0xffff_ffff ==> x | y <= 0xffff_ffff && x ^ y <= 0xffff_ffff,
{
    assert(x <= 1 && y <= 1 ==> x | y <= 1 && x ^ y <= 1) by (bit_vector);
    assert(x <= 0xff && y <= 0xff ==> x | y <= 0xff && x ^ y <= 0xff) by (bit_vector);
    assert(x <= 0xffff && y <= 0xffff ==> x | y <= 0xffff && x ^ y <= 0xffff) by (bit_vector);
    assert(x <= 0xffff_ffff && y <= 0xffff_ffff ==> x | y <= 0xffff_ffff && x ^ y <= 0xffff_ffff) by (bit_vector);
}

pub open spec fn chain(op: Op) -> bool { op is Or || op is Xor || op is And }

/// The operand that changes nothing.
pub open spec fn unit(op: Op) -> u64 { if op is And { u64::MAX } else { 0 } }

pub open spec fn folded(ns: Seq<Node>, q: Rho, op: Op, s: Seq<usize>) -> u64
    decreases s.len(),
{
    if s.len() == 0 { unit(op) } else { op_val(op, folded(ns, q, op, s.drop_last()), val(ns, q, s.last())) }
}

proof fn lemma_ac(op: Op, x: u64, y: u64, z: u64)
    requires chain(op),
    ensures
        op_val(op, op_val(op, x, y), z) == op_val(op, op_val(op, x, z), y),
        op_val(op, op_val(op, x, y), z) == op_val(op, x, op_val(op, y, z)),
        op_val(op, x, y) == op_val(op, y, x),
        op_val(op, unit(op), x) == x, op_val(op, x, unit(op)) == x,
        !(op is Xor) ==> op_val(op, op_val(op, x, y), y) == op_val(op, x, y),
        op is Xor ==> op_val(op, op_val(op, x, y), y) == x,
{
    assert((x | y) | z == (x | z) | y && (x | y) | z == x | (y | z) && x | y == y | x && 0 | x == x && x | 0 == x && (x | y) | y == x | y) by (bit_vector);
    assert((x ^ y) ^ z == (x ^ z) ^ y && (x ^ y) ^ z == x ^ (y ^ z) && x ^ y == y ^ x && 0 ^ x == x && x ^ 0 == x && (x ^ y) ^ y == x) by (bit_vector);
    assert((x & y) & z == (x & z) & y && (x & y) & z == x & (y & z) && x & y == y & x && 0xffff_ffff_ffff_ffff & x == x && x & 0xffff_ffff_ffff_ffff == x && (x & y) & y == x & y) by (bit_vector);
}

proof fn lemma_insert(ns: Seq<Node>, q: Rho, op: Op, s: Seq<usize>, k: int, x: usize)
    requires chain(op), 0 <= k <= s.len(),
    ensures folded(ns, q, op, s.insert(k, x)) == op_val(op, folded(ns, q, op, s), val(ns, q, x)),
    decreases s.len(),
{
    hide(op_val);
    let t = s.insert(k, x);
    if k == s.len() { assert(t.drop_last() =~= s); } else {
        assert(t.drop_last() =~= s.drop_last().insert(k, x));
        assert(t.last() == s.last());
        lemma_insert(ns, q, op, s.drop_last(), k, x);
        lemma_ac(op, folded(ns, q, op, s.drop_last()), val(ns, q, x), val(ns, q, s.last()));
    }
}

/// What a chain so far is worth with one more operand.
pub open spec fn more(a: Seq<Node>, op: Op, s: Seq<usize>, b: Seq<Node>, t: Seq<usize>, n: u8, x: usize) -> bool {
    forall|q: Rho| #[trigger] folded(b, q, op, t) == op_val(op, folded(a, q, op, s), (val(a, q, x) as nat % bmod(n)) as u64)
}

pub open spec fn all_in(ns: Seq<Node>, s: Seq<usize>) -> bool { forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] < ns.len() }

proof fn lemma_folded_ext(a: Arena, b: Arena, q: Rho, op: Op, s: Seq<usize>)
    requires ext(a, b), all_in(a.ns@, s),
    ensures folded(b.ns@, q, op, s) == folded(a.ns@, q, op, s),
    decreases s.len(),
{
    if s.len() > 0 {
        assert(all_in(a.ns@, s.drop_last()));
        assert(s[s.len() - 1] < a.ns@.len());
        lemma_folded_ext(a, b, q, op, s.drop_last());
        lemma_ext_val(a, b, q, s.last());
    }
}

proof fn lemma_and0(x: u64)
    ensures op_val(Op::And, x, 0) == 0, op_val(Op::And, 0, x) == 0,
{
    assert(x & 0 == 0 && 0 & x == 0) by (bit_vector);
}

/// Puts `x` into the sorted chain.
fn put(a: &Arena, op: Op, s: &mut Vec<usize>, x: usize)
    requires a.wf(), a.has(x), all_in(a.ns@, old(s)@), chain(op),
    ensures all_in(a.ns@, final(s)@), forall|q: Rho| #[trigger] folded(a.ns@, q, op, final(s)@) == op_val(op, folded(a.ns@, q, op, old(s)@), val(a.ns@, q, x)),
{
    hide(op_val);
    let ghost s0 = s@;
    if let Some(v) = as_const(a, x) {
        proof { lemma_node_const(*a, x, v); }
        if v == (if let Op::And = op { u64::MAX } else { 0 }) {
            proof { assert forall|q: Rho| #[trigger] folded(a.ns@, q, op, s0) == op_val(op, folded(a.ns@, q, op, s0), val(a.ns@, q, x)) by { lemma_ac(op, folded(a.ns@, q, op, s0), 0, 0); } }
            return;
        }
        if v == 0 {
            // `& 0`
            *s = vec![x];
            proof {
                assert(s@ =~= seq![x]);
                assert forall|q: Rho| #[trigger] folded(a.ns@, q, op, s@) == op_val(op, folded(a.ns@, q, op, s0), val(a.ns@, q, x)) by {
                    assert(s@.drop_last() =~= Seq::<usize>::empty());
                    lemma_and0(folded(a.ns@, q, op, s0));
                    lemma_and0(u64::MAX);
                    assert(folded(a.ns@, q, op, Seq::<usize>::empty()) == u64::MAX);
                }
            }
            return;
        }
    }
    if s.len() == 1 && matches!(op, Op::And) && matches!(as_const(a, s[0]), Some(0)) {
        proof {
            lemma_node_const(*a, s0[0], 0);
            assert forall|q: Rho| #[trigger] folded(a.ns@, q, op, s0) == op_val(op, folded(a.ns@, q, op, s0), val(a.ns@, q, x)) by {
                let _ = val(a.ns@, q, s0[0]);
                lemma_and0(folded(a.ns@, q, op, s0.drop_last()));
                lemma_and0(val(a.ns@, q, x));
            }
        }
        return;
    }
    let mut k: usize = 0;
    while k < s.len() && s[k] < x
        invariant k <= s@.len(), s@ == s0,
        decreases s@.len() - k,
    {
        k += 1;
    }
    if k < s.len() && s[k] == x {
        let ghost u = s0.remove(k as int);
        proof {
            assert(u.insert(k as int, x) =~= s0);
            assert forall|q: Rho| true implies op_val(op, #[trigger] folded(a.ns@, q, op, s0), val(a.ns@, q, x)) == if op is Xor { folded(a.ns@, q, op, u) } else { folded(a.ns@, q, op, s0) } by {
                lemma_insert(a.ns@, q, op, u, k as int, x);
                lemma_ac(op, folded(a.ns@, q, op, u), val(a.ns@, q, x), 0);
            }
        }
        if let Op::Xor = op {
            s.remove(k);
            proof { assert(s@ == u); assert forall|j: int| 0 <= j < u.len() implies #[trigger] u[j] < a.ns@.len() by { assert(u[j] == s0[if j < k { j } else { j + 1 }]); }
                assert forall|q: Rho| #[trigger] folded(a.ns@, q, op, u) == op_val(op, folded(a.ns@, q, op, s0), val(a.ns@, q, x)) by { let _ = folded(a.ns@, q, op, s0); }
            }
        }
        return;
    }
    s.insert(k, x);
    proof {
        assert forall|j: int| 0 <= j < s@.len() implies #[trigger] s@[j] < a.ns@.len() by { if j < k { assert(s@[j] == s0[j]); } else if j > k { assert(s@[j] == s0[j - 1]); } }
        assert forall|q: Rho| #[trigger] folded(a.ns@, q, op, s@) == op_val(op, folded(a.ns@, q, op, s0), val(a.ns@, q, x)) by { lemma_insert(a.ns@, q, op, s0, k as int, x); }
    }
}

proof fn lemma_low_op(op: Op, n: u8, x: u64, y: u64)
    requires chain(op), n == 1 || n == 2 || n == 4 || n == 8,
    ensures (op_val(op, x, y) as nat % bmod(n)) as u64 == op_val(op, (x as nat % bmod(n)) as u64, (y as nat % bmod(n)) as u64),
{
    if n == 8 {
        vstd::arithmetic::div_mod::lemma_small_mod(x as nat, bmod(8));
        vstd::arithmetic::div_mod::lemma_small_mod(y as nat, bmod(8));
        vstd::arithmetic::div_mod::lemma_small_mod(op_val(op, x, y) as nat, bmod(8));
    } else { crate::tv_lows::lemma_mod_bits(n, x, y); }
}

proof fn lemma_low_low(n: u8, m: u8, x: u64)
    requires n == 1 || n == 2 || n == 4 || n == 8, m == 1 || m == 2 || m == 4 || m == 8,
    ensures ({ let k = if n < m { n } else { m }; (((x as nat % bmod(m)) as u64) as nat % bmod(n)) as u64 == (x as nat % bmod(k)) as u64 }),
{
    if n == 8 { vstd::arithmetic::div_mod::lemma_small_mod(((x as nat % bmod(m)) as u64) as nat, bmod(8)); }
    else if m == 8 { vstd::arithmetic::div_mod::lemma_small_mod(x as nat, bmod(8)); }
    else {
        assert((x % 0x100) % 0x100 == x % 0x100 && (x % 0x1_0000) % 0x100 == x % 0x100 && (x % 0x1_0000_0000) % 0x100 == x % 0x100 && (x % 0x100) % 0x1_0000 == x % 0x100
            && (x % 0x1_0000) % 0x1_0000 == x % 0x1_0000 && (x % 0x1_0000_0000) % 0x1_0000 == x % 0x1_0000 && (x % 0x100) % 0x1_0000_0000 == x % 0x100
            && (x % 0x1_0000) % 0x1_0000_0000 == x % 0x1_0000 && (x % 0x1_0000_0000) % 0x1_0000_0000 == x % 0x1_0000_0000) by (bit_vector);
    }
}

fn is_n(n: u8) -> (r: bool)
    ensures r == (n == 1 || n == 2 || n == 4 || n == 8),
{ n == 1 || n == 2 || n == 4 || n == 8 }

/// Puts the operands of the low `n` bytes of `x` into the chain `s`.
#[verifier::spinoff_prover]
fn gath(a: &mut Arena, op: Op, n: u8, x: usize, s: &mut Vec<usize>, c: &mut Vec<(usize, usize)>, fuel: u16, mm: &mut Mm)
    requires old(a).wf(), old(a).has(x), all_in(old(a).ns@, old(s)@), chain(op), n == 1 || n == 2 || n == 4 || n == 8, same_ok(old(a).ns@, old(c)@), mm_ok(old(a).ns@, *old(mm)),
    ensures final(a).wf(), ext(*old(a), *final(a)), all_in(final(a).ns@, final(s)@), more(old(a).ns@, op, old(s)@, final(a).ns@, final(s)@, n, x), same_ok(final(a).ns@, final(c)@), mm_ok(final(a).ns@, *final(mm)),
    decreases fuel, 1nat,
{
    hide(op_val);
    let ghost (a0, s0) = (*a, s@);
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[x as int], x as int)); }
    if fuel > 0 {
        match a.ns[x] {
            Node::Bin(o, u, v) => if same_op(o, op) {
                gath(a, op, n, u, s, c, fuel - 1, mm);
                let ghost (a1, s1) = (*a, s@);
                gath(a, op, n, v, s, c, fuel - 1, mm);
                proof {
                    lemma_ext_trans(a0, a1, *a);
                    lemma_node_bin(a0, x, op, u, v);
                    assert forall|q: Rho| #[trigger] folded(a.ns@, q, op, s@) == op_val(op, folded(a0.ns@, q, op, s0), (val(a0.ns@, q, x) as nat % bmod(n)) as u64) by {
                        let (vu, vv) = (val(a0.ns@, q, u), val(a0.ns@, q, v));
                        assert(folded(a1.ns@, q, op, s1) == op_val(op, folded(a0.ns@, q, op, s0), (vu as nat % bmod(n)) as u64));
                        lemma_ext_val(a0, a1, q, v);
                        lemma_low_op(op, n, vu, vv);
                        lemma_ac(op, folded(a0.ns@, q, op, s0), (vu as nat % bmod(n)) as u64, (vv as nat % bmod(n)) as u64);
                        assert(val(a0.ns@, q, x) == op_val(op, vu, vv));
                    }
                }
                return;
            },
            Node::Low(m, u) => if is_n(m) {
                let k = if n < m { n } else { m };
                gath(a, op, k, u, s, c, fuel - 1, mm);
                proof {
                    assert forall|q: Rho| #[trigger] folded(a.ns@, q, op, s@) == op_val(op, folded(a0.ns@, q, op, s0), (val(a0.ns@, q, x) as nat % bmod(n)) as u64) by { lemma_low_low(n, m, val(a0.ns@, q, u)); }
                }
                return;
            },
            _ => {},
        }
    }
    let y = if fuel == 0 { x } else if n == 8 { canon1(a, x, fuel - 1, c, mm) } else {
        // a chain of another kind: its low bytes are a chain too
        let l = low(a, n, x);
        let ghost a1 = *a;
        proof { lemma_same_ext(a0, a1, c@); lemma_mm_ext(a0, a1, *mm); }
        let y = canon1(a, l, fuel - 1, c, mm);
        proof {
            lemma_ext_trans(a0, a1, *a);
            assert forall|q: Rho| #[trigger] val(a.ns@, q, y) as nat % bmod(n) == val(a0.ns@, q, x) as nat % bmod(n) by {
                assert(val(a.ns@, q, y) == val(a1.ns@, q, l));
                lemma_low_low(n, n, val(a0.ns@, q, x));
            }
        }
        y
    };
    let ghost a1 = *a;
    let y = low(a, n, y);
    proof {
        lemma_ext_trans(a0, a1, *a);
        lemma_same_ext(a1, *a, c@); lemma_mm_ext(a1, *a, *mm);
        assert forall|j: int| 0 <= j < s@.len() implies #[trigger] s@[j] < a.ns@.len() by { assert(s@[j] < a0.ns@.len()); }
    }
    put(a, op, s, y);
    proof {
        assert forall|q: Rho| #[trigger] folded(a.ns@, q, op, s@) == op_val(op, folded(a0.ns@, q, op, s0), (val(a0.ns@, q, x) as nat % bmod(n)) as u64) by { lemma_folded_ext(a0, *a, q, op, s0); }
    }
}

fn same_op(o: Op, op: Op) -> (r: bool)
    ensures r ==> o == op,
{
    matches!((o, op), (Op::Or, Op::Or) | (Op::Xor, Op::Xor) | (Op::And, Op::And))
}

/// Results already there, as in `tv_mx::memo_ok`, but on every valuation.
pub open spec fn same_ok(ns: Seq<Node>, c: Seq<(usize, usize)>) -> bool {
    &&& c.len() == CM
    &&& forall|k: int| 0 <= k < c.len() && (#[trigger] c[k]).0 != usize::MAX ==> c[k].0 < ns.len() && c[k].1 < ns.len() && forall|q: Rho| #[trigger] val(ns, q, c[k].1) == val(ns, q, c[k].0)
}

pub const CM: usize = 4096;

pub proof fn lemma_same_ext(a: Arena, b: Arena, c: Seq<(usize, usize)>)
    requires ext(a, b), same_ok(a.ns@, c),
    ensures same_ok(b.ns@, c),
{
    assert forall|k: int| 0 <= k < c.len() && (#[trigger] c[k]).0 != usize::MAX implies c[k].0 < b.ns@.len() && c[k].1 < b.ns@.len() && forall|q: Rho| #[trigger] val(b.ns@, q, c[k].1) == val(b.ns@, q, c[k].0) by {
        assert forall|q: Rho| #[trigger] val(b.ns@, q, c[k].1) == val(b.ns@, q, c[k].0) by {
            lemma_ext_val(a, b, q, c[k].0);
            lemma_ext_val(a, b, q, c[k].1);
            assert(val(a.ns@, q, c[k].1) == val(a.ns@, q, c[k].0));
        }
    }
}

pub open spec fn eqv(a: Arena, x: usize, b: Arena, y: usize) -> bool { forall|q: Rho| #[trigger] val(b.ns@, q, y) == val(a.ns@, q, x) }

fn canon1(a: &mut Arena, x: usize, fuel: u16, c: &mut Vec<(usize, usize)>, mm: &mut Mm) -> (r: usize)
    requires old(a).wf(), old(a).has(x), same_ok(old(a).ns@, old(c)@), mm_ok(old(a).ns@, *old(mm)),
    ensures grew(*old(a), *final(a), r), eqv(*old(a), x, *final(a), r), same_ok(final(a).ns@, final(c)@), mm_ok(final(a).ns@, *final(mm)),
    decreases fuel, 3nat,
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    let e = c[x % CM];
    if e.0 == x && x != usize::MAX { return e.1; }
    let r = canon2(a, x, fuel, c, mm);
    let ghost c1 = c@;
    c.set(x % CM, (x, r));
    proof {
        assert forall|k: int| 0 <= k < c@.len() && (#[trigger] c@[k]).0 != usize::MAX implies c@[k].0 < a.ns@.len() && c@[k].1 < a.ns@.len()
            && forall|q: Rho| #[trigger] val(a.ns@, q, c@[k].1) == val(a.ns@, q, c@[k].0) by {
            if k != x as int % CM as int { assert(c@[k] == c1[k]); } else {
                assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a.ns@, q, x) by { lemma_ext_val(a0, *a, q, x); }
            }
        }
    }
    r
}

/// The chain `s` as a term.
fn chain_of(a: &mut Arena, op: Op, s: &Vec<usize>) -> (r: usize)
    requires old(a).wf(), all_in(old(a).ns@, s@), chain(op),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == folded(old(a).ns@, q, op, s@),
{
    hide(op_val);
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    if s.len() == 0 { return konst(a, if let Op::And = op { u64::MAX } else { 0 }); }
    let mut r = s[0];
    let mut k: usize = 1;
    proof {
        assert(s@.take(1).drop_last() =~= Seq::<usize>::empty());
        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == folded(a0.ns@, q, op, s@.take(1)) by { lemma_ac(op, val(a.ns@, q, r), 0, 0); assert(folded(a0.ns@, q, op, Seq::<usize>::empty()) == unit(op)); }
    }
    while k < s.len()
        invariant
            1 <= k <= s@.len(), a.wf(), a.has(r), ext(a0, *a), all_in(a0.ns@, s@), chain(op),
            forall|q: Rho| #[trigger] val(a.ns@, q, r) == folded(a0.ns@, q, op, s@.take(k as int)),
        decreases s@.len() - k,
    {
        let ghost (a1, r1) = (*a, r);
        proof { assert(s@[k as int] < a0.ns@.len()); }
        r = intern(a, Node::Bin(op, r, s[k]));
        proof {
            lemma_ext_trans(a0, a1, *a);
            lemma_node_bin(*a, r, op, r1, s@[k as int]);
            assert(s@.take(k + 1).drop_last() =~= s@.take(k as int));
            assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == folded(a0.ns@, q, op, s@.take(k + 1)) by {
                lemma_ext_val(a1, *a, q, r1);
                lemma_ext_val(a0, *a, q, s@[k as int]);
                assert(val(a1.ns@, q, r1) == folded(a0.ns@, q, op, s@.take(k as int)));
            }
        }
        k += 1;
    }
    proof { assert(s@.take(k as int) =~= s@); }
    r
}

#[verifier::spinoff_prover]
fn canon2(a: &mut Arena, x: usize, fuel: u16, c: &mut Vec<(usize, usize)>, mm: &mut Mm) -> (r: usize)
    requires old(a).wf(), old(a).has(x), same_ok(old(a).ns@, old(c)@), mm_ok(old(a).ns@, *old(mm)),
    ensures grew(*old(a), *final(a), r), eqv(*old(a), x, *final(a), r), same_ok(final(a).ns@, final(c)@), mm_ok(final(a).ns@, *final(mm)),
    decreases fuel, 2nat,
{
    hide(op_val);
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); assert(node_ok(a.ns@[x as int], x as int)); }
    if fuel == 0 { return x; }
    match a.ns[x] {
        Node::Bin(op, u, v) => {
            proof { lemma_node_bin(a0, x, op, u, v); }
            if matches!(op, Op::Or | Op::Xor | Op::And) {
                let mut s: Vec<usize> = Vec::new();
                gath(a, op, 8, x, &mut s, c, fuel, mm);
                let ghost a1 = *a;
                let r = chain_of(a, op, &s);
                proof {
                    lemma_ext_trans(a0, a1, *a);
                    lemma_same_ext(a1, *a, c@); lemma_mm_ext(a1, *a, *mm);
                    assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, x) by {
                        let w = val(a0.ns@, q, x);
                        assert(folded(a1.ns@, q, op, s@) == op_val(op, folded(a0.ns@, q, op, Seq::<usize>::empty()), (w as nat % bmod(8)) as u64));
                        vstd::arithmetic::div_mod::lemma_small_mod(w as nat, bmod(8));
                        lemma_ac(op, w, 0, 0);
                    }
                }
                return r;
            }
            let y = canon1(a, u, fuel - 1, c, mm);
            let ghost a1 = *a;
            let z = canon1(a, v, fuel - 1, c, mm);
            let ghost a2 = *a;
            let r = bin(a, op, y, z, 8);
            let ghost a3 = *a;
            proof { lemma_mm_ext(a2, a3, *mm); }
            let r = carries(a, mm, r);
            proof {
                lemma_ext_trans(a0, a1, a2);
                lemma_ext_trans(a0, a2, a3);
                lemma_ext_trans(a0, a3, *a);
                lemma_ext_trans(a2, a3, *a);
                lemma_same_ext(a2, *a, c@);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, x) by { lemma_ext_val(a1, a2, q, y); lemma_ext_val(a0, a1, q, v); }
            }
            r
        },
        Node::Low(n, u) => {
            if is_n(n) {
                let p = match a.ns[u] { Node::Bin(p, _, _) => p, _ => Op::Eq };
                if matches!(p, Op::Or | Op::Xor | Op::And) {
                    let mut s: Vec<usize> = Vec::new();
                    gath(a, p, n, u, &mut s, c, fuel - 1, mm);
                    let ghost a1 = *a;
                    let r = chain_of(a, p, &s);
                    proof {
                        lemma_ext_trans(a0, a1, *a);
                        lemma_same_ext(a1, *a, c@); lemma_mm_ext(a1, *a, *mm);
                        assert forall|q: Rho| #[trigger] val(a.ns@, q, r) == val(a0.ns@, q, x) by {
                            assert(folded(a1.ns@, q, p, s@) == op_val(p, folded(a0.ns@, q, p, Seq::<usize>::empty()), (val(a0.ns@, q, u) as nat % bmod(n)) as u64));
                            lemma_ac(p, val(a0.ns@, q, x), 0, 0);
                        }
                    }
                    return r;
                }
            }
            let y = canon1(a, u, fuel - 1, c, mm);
            let ghost a1 = *a;
            let r = low(a, n, y);
            proof { lemma_ext_trans(a0, a1, *a); lemma_same_ext(a1, *a, c@); lemma_mm_ext(a1, *a, *mm); }
            r
        },
        _ => x,
    }
}

/// `x` and `y` with every chain in them sorted and every sum by its representative, the same for both.
pub fn canon(a: &mut Arena, x: usize, y: usize) -> (r: (usize, usize))
    requires old(a).wf(), old(a).has(x), old(a).has(y),
    ensures grew(*old(a), *final(a), r.0), final(a).has(r.1), eqv(*old(a), x, *final(a), r.0), eqv(*old(a), y, *final(a), r.1),
{
    let ghost a0 = *a;
    let mut c: Vec<(usize, usize)> = Vec::with_capacity(CM);
    while c.len() < CM
        invariant c.len() <= CM, forall|k: int| 0 <= k < c.len() ==> (#[trigger] c@[k]).0 == usize::MAX,
        decreases CM - c.len(),
    {
        c.push((usize::MAX, 0));
    }
    let mut m = mm_new(a);
    let u = canon1(a, x, 2048, &mut c, &mut m);
    let ghost a1 = *a;
    let v = canon1(a, y, 2048, &mut c, &mut m);
    proof { lemma_ext_trans(a0, a1, *a); lemma_ext(a0, a1); lemma_ext(a1, *a); }
    (u, v)
}

} // verus!

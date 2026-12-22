//! What a fact says of the parts of its term: `x == c` gives `x` its value, a bit that is not 0 is 1, `x & y == 1` makes each of the two that is
//! a bit 1, and `x | y == 0` makes both 0.
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

proof fn lemma_and_or(u: u64, w: u64)
    ensures (u & w) == 1 && u <= 1 ==> u == 1, (u & w) == 1 && w <= 1 ==> w == 1, (u | w) == 0 ==> u == 0 && w == 0,
{
    assert((u & w) == 1 && u <= 1 ==> u == 1) by (bit_vector);
    assert((u & w) == 1 && w <= 1 ==> w == 1) by (bit_vector);
    assert((u | w) == 0 ==> u == 0 && w == 0) by (bit_vector);
}

/// Records that `t` has the value `v`, and what follows for its parts to a depth of `fuel`.
pub fn deep(a: &Arena, facts: &mut Vec<Fact>, t: usize, v: u64, fuel: u8)
    requires a.wf(), a.has(t), facts_in(a.ns@, old(facts)@),
    ensures
        facts_in(a.ns@, final(facts)@), final(facts)@.len() >= old(facts)@.len(), final(facts)@.take(old(facts)@.len() as int) == old(facts)@,
        forall|q: Rho| #[trigger] facts_ok(a.ns@, q, final(facts)@) <== facts_ok(a.ns@, q, old(facts)@) && val(a.ns@, q, t) == v,
    decreases fuel,
{
    hide(val);
    let ghost f0 = facts@;
    facts.push(Fact { t, v });
    let ghost f1 = facts@;
    proof { assert(f1.take(f0.len() as int) =~= f0); assert(node_ok(a.ns@[t as int], t as int)); }
    if fuel == 0 { return; }
    let (op, x, y) = match a.ns[t] { Node::Bin(op, x, y) => (op, x, y), _ => return };
    proof { lemma_node_bin(*a, t, op, x, y); }
    // the values of x and of y that follow
    let (p, s): (Option<u64>, Option<u64>) = match op {
        Op::Eq => match as_const(a, y) {
            Some(c) => {
                proof { lemma_node_const(*a, y, c); }
                if v == 1 { (Some(c), None) } else if v == 0 && c <= 1 && ub(a, x, 8) <= 1 { (Some(1 - c), None) } else { (None, None) }
            },
            None => (None, None),
        },
        Op::And if v == 1 => (if ub(a, x, 8) <= 1 { Some(1) } else { None }, if ub(a, y, 8) <= 1 { Some(1) } else { None }),
        Op::Or if v == 0 => (Some(0), Some(0)),
        _ => (None, None),
    };
    proof {
        assert forall|q: Rho| #[trigger] val(a.ns@, q, t) == v implies (p matches Some(c) ==> val(a.ns@, q, x) == c) && (s matches Some(c) ==> val(a.ns@, q, y) == c) by {
            lemma_and_or(val(a.ns@, q, x), val(a.ns@, q, y));
        }
    }
    if let Some(c) = p {
        deep(a, facts, x, c, fuel - 1);
        proof { assert(facts@.take(f0.len() as int) =~= facts@.take(f1.len() as int).take(f0.len() as int)); }
    }
    let ghost f2 = facts@;
    if let Some(c) = s {
        deep(a, facts, y, c, fuel - 1);
        proof { assert(facts@.take(f0.len() as int) =~= facts@.take(f2.len() as int).take(f0.len() as int)); }
    }
    proof {
        assert forall|q: Rho| facts_ok(a.ns@, q, f0) && val(a.ns@, q, t) == v implies #[trigger] facts_ok(a.ns@, q, facts@) by { assert(facts_ok(a.ns@, q, f1)); assert(facts_ok(a.ns@, q, f2)); }
    }
}

} // verus!

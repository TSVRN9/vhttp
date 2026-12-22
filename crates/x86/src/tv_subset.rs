//! An instance is in the subset (`ctmir::sem::in_subset`), whatever crate it is of. `ctmir::lower_fn::lower` finds its root by name among the
//! dump's own crate's items and enters the bodies of the crates its policy names, and the static executable is one dump of a crate that holds only its glue: its rows are instances of all the others.
use ctmir::lower::Reject;
use ctmir::lower_fn::{closure_order, lower_body};
#[cfg(verus_keep_ghost)]
use ctmir::lower_fn::lemma_body_in;
use ctmir::lower_term::Keys;
use ctmir::mir::MirCrate;
use ctmir::policy::{has_exec, Policy};
#[cfg(verus_keep_ghost)]
use ctmir::policy::{cpol, set_of};
#[cfg(verus_keep_ghost)]
use ctmir::rel::{lowers_body, marks, ord_set};
#[cfg(verus_keep_ghost)]
use ctmir::sem::{body_in, closed, in_subset};
use vstd::prelude::*;

verus! {

pub open spec fn body_at(m: MirCrate, pol: Policy, ord: Seq<usize>, h: int, r: Seq<bool>) -> bool {
    exists|cb: ctcore::syntax::Body| lowers_body(m, pol, ord, ord[h] as nat, cb, r)
}

/// `rs[h]` marks the blocks of `ord[h]`'s body that are reachable, all in the subset with their callees in `ord`.
pub open spec fn all_in(m: MirCrate, pol: Policy, ord: Seq<usize>, rs: Seq<Seq<bool>>) -> bool {
    forall|h: int| 0 <= h < rs.len() ==> body_at(m, pol, ord, h, #[trigger] rs[h])
}

proof fn lemma_push_in(m: MirCrate, pol: Policy, ord: Seq<usize>, rs: Seq<Seq<bool>>, cb: ctcore::syntax::Body, r: Seq<bool>)
    requires all_in(m, pol, ord, rs), lowers_body(m, pol, ord, ord[rs.len() as int] as nat, cb, r),
    ensures all_in(m, pol, ord, rs.push(r)),
{
    let rs2 = rs.push(r);
    assert forall|h: int| 0 <= h < rs2.len() implies body_at(m, pol, ord, h, #[trigger] rs2[h]) by {
        if h < rs.len() { assert(rs2[h] == rs[h]); assert(body_at(m, pol, ord, h, rs[h])); }
    }
}

pub open spec fn at_of(ord: Seq<usize>, j: nat) -> int { choose|h: int| 0 <= h < ord.len() && ord[h] as nat == j }

proof fn lemma_all_in(m: MirCrate, pol: Policy, ord: Seq<usize>, rs: Seq<Seq<bool>>, g: int)
    requires all_in(m, pol, ord, rs), rs.len() == ord.len(), 0 <= g < ord.len(),
    ensures in_subset(m, cpol(pol), ord[g] as nat),
{
    let s = ord_set(ord);
    let rf = |j: nat| marks(rs[at_of(ord, j)]);
    let w = ord.map_values(|x: usize| x as nat);
    w.to_set_ensures();
    assert forall|j: nat| #[trigger] s.contains(j) implies body_in(m, cpol(pol), s, rf, j) by {
        let k = choose|k: int| 0 <= k < w.len() && w[k] == j;
        assert(ord[k] as nat == j);
        let h = at_of(ord, j);
        assert(0 <= h < rs.len());
        let r = rs[h];
        assert(body_at(m, pol, ord, h, r));
        let cb = choose|cb: ctcore::syntax::Body| #[trigger] lowers_body(m, pol, ord, ord[h] as nat, cb, r);
        lemma_body_in(m, pol, ord, j, cb, r, rf);
    }
    assert(closed(m, cpol(pol), s, rf));
    assert(w[g] == ord[g] as nat);
}

fn copies(v: &Vec<Vec<u8>>) -> (r: Vec<Vec<u8>>)
    ensures set_of(r@) == set_of(v@),
{
    let mut r: Vec<Vec<u8>> = Vec::new();
    let mut k: usize = 0;
    while k < v.len()
        invariant k <= v@.len(), r@.len() == k, forall|i: int| 0 <= i < k ==> (#[trigger] r@[i])@ == v@[i]@,
        decreases v@.len() - k,
    {
        r.push(ctmir::lower::copy_bytes(&v[k]));
        k += 1;
    }
    proof { assert(r@.map_values(|x: Vec<u8>| x@) =~= v@.map_values(|x: Vec<u8>| x@)); }
    r
}

/// `pol` with every crate's bodies entered. Which are entered is no part of the meaning of a program: `cpol` does not say.
fn entering(m: &MirCrate, pol: &Policy) -> (r: Policy)
    ensures cpol(r) == cpol(*pol),
{
    let mut cs: Vec<Vec<u8>> = Vec::new();
    let mut k: usize = 0;
    while k < m.insts.len()
        decreases m.insts@.len() - k,
    {
        if !has_exec(&cs, m.insts[k].krate.as_slice()) { cs.push(ctmir::lower::copy_bytes(&m.insts[k].krate)); }
        k += 1;
    }
    Policy {
        roots: Vec::new(), cost_roots: Vec::new(), labels: Vec::new(), internal_crates: cs, translate_crates: Vec::new(),
        declassify: copies(&pol.declassify), ghost_unit: copies(&pol.ghost_unit),
    }
}

/// Whether `insts[i]` is in the subset: each body it reaches is checked as `lower` checks it. `errs` gets the reasons of a no.
pub fn x_in_subset(m: &MirCrate, pol: &Policy, i: usize, errs: &mut Vec<Reject>) -> (r: bool)
    ensures r ==> in_subset(*m, cpol(*pol), i as nat),
{
    if i >= m.insts.len() { return false; }
    let pol = &entering(m, pol);
    let mut keys: Keys = Vec::new();
    let ord = closure_order(m, pol, i);
    let ghost mut rs: Seq<Seq<bool>> = Seq::empty();
    let mut h: usize = 0;
    while h < ord.len()
        invariant
            h <= ord@.len(), rs.len() == h, forall|k: int| 0 <= k < ord@.len() ==> (#[trigger] ord@[k]) < m.insts@.len(), all_in(*m, *pol, ord@, rs),
            ord@.len() >= 1, ord@[0] == i,
        decreases ord@.len() - h,
    {
        match lower_body(m, pol, &ord, &mut keys, ord[h], h == 0, errs) {
            Some((_cb, _, r)) => {
                proof {
                    lemma_push_in(*m, *pol, ord@, rs, _cb, r@);
                    rs = rs.push(r@);
                }
            },
            None => return false,
        }
        h += 1;
    }
    proof { lemma_all_in(*m, *pol, ord@, rs, 0); }
    true
}

} // verus!

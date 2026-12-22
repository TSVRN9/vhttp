//! Where a value computed from a secret becomes public. The noninterference theorem over the compiled program
//! (`ctmir::leak_xd::x_secrets`) lets nothing secret reach what an attacker sees except through the fns its policy names,
//! and `release` and `value` are all of them. Each asks for a proof of what the value is: a rule states a function of the protocol,
//! the policy lists the rules by name, and a rule's text cites the RFC that makes its values public. So a release is taken
//! on a proof, and the review left is of the rules, not of the call sites.
use crate::budget::{tick, Budget};
use crate::capvec::CapVec;
use vstd::prelude::*;

verus! {

/// Bytes the protocol makes public although they are computed from secrets, stated as the function that gives them.
pub trait Rule {
    spec fn bytes(self) -> Seq<u8>;
}

/// A number or a decision the protocol makes public although it is computed from secrets.
pub trait Value {
    type T;

    spec fn value(self) -> Self::T;
}

/// Byte `i` of what rule `r` states.
#[inline(always)]
pub fn release<R: Rule>(x: u8, Ghost(r): Ghost<R>, Ghost(i): Ghost<int>) -> (y: u8)
    requires
        0 <= i < r.bytes().len(),
        x == r.bytes()[i],
    ensures
        y == x,
{
    x
}

/// The number or decision rule `r` states.
#[inline(always)]
pub fn value<R: Value>(x: R::T, Ghost(r): Ghost<R>) -> (y: R::T)
    requires
        x == r.value(),
    ensures
        y == x,
{
    x
}

/// All bytes of rule `r`, in memory that held no secret.
pub fn release_vec<R: Rule>(v: &[u8], Ghost(r): Ghost<R>) -> (w: Vec<u8>)
    requires
        v@ == r.bytes(),
    ensures
        w@ == v@,
{
    let mut w: Vec<u8> = Vec::with_capacity(v.len());
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v@.len(),
            v@ == r.bytes(),
            w@ == v@.take(i as int),
        decreases v@.len() - i,
    {
        w.push(release::<R>(v[i], Ghost(r), Ghost(i as int)));
        i += 1;
        assert(w@ =~= v@.take(i as int));
    }
    assert(w@ =~= v@);
    w
}

/// All bytes of rule `r`, appended to `out`: one tick per byte.
pub fn release_into<R: Rule>(out: &mut CapVec<u8>, v: &[u8], Ghost(r): Ghost<R>, Tracked(b): Tracked<&mut Budget>)
    requires
        v@ == r.bytes(),
        old(out).wf(),
        old(out)@.len() + v@.len() <= old(out).cap(),
        old(b).n() >= v@.len(),
    ensures
        final(out).wf(),
        final(out)@ == old(out)@ + v@,
        final(out).cap() == old(out).cap(),
        old(b).n() - final(b).n() == v@.len(),
{
    let ghost n0 = b.n();
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v@.len(),
            v@ == r.bytes(),
            out.wf(),
            out.cap() == old(out).cap(),
            old(out)@.len() + v@.len() <= out.cap(),
            out@ == old(out)@ + v@.take(i as int),
            n0 >= v@.len(),
            b.n() + i == n0,
        decreases v@.len() - i,
    {
        tick(Tracked(b), 1);
        out.push(release::<R>(v[i], Ghost(r), Ghost(i as int)));
        i += 1;
        assert(out@ =~= old(out)@ + v@.take(i as int));
    }
    assert(v@.take(v@.len() as int) =~= v@);
}

/// The same for an array.
pub fn release_arr<R: Rule, const N: usize>(v: &[u8; N], Ghost(r): Ghost<R>) -> (w: [u8; N])
    requires
        v@ == r.bytes(),
    ensures
        w@ == v@,
{
    let mut w = [0u8; N];
    let mut i: usize = 0;
    while i < N
        invariant
            i <= N,
            v@ == r.bytes(),
            forall|j: int| 0 <= j < i ==> w@[j] == v@[j],
        decreases N - i,
    {
        w[i] = release::<R>(v[i], Ghost(r), Ghost(i as int));
        i += 1;
    }
    assert(w@ =~= v@);
    w
}

} // verus!

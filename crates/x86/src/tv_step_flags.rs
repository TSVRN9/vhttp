//! `tv_step`'s flags: the terms a condition reads them as.
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use crate::tv_step_base::*;
use crate::tv_step_opnd::*;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

pub open spec fn fl_has(ns: Seq<Node>, t: Option<usize>) -> bool { t matches Some(i) ==> i < ns.len() }

/// The term of a flag, if it is known and in the arena.
fn known_fl(a: &Arena, t: Option<usize>) -> (r: Option<usize>)
    ensures r matches Some(i) ==> t == r && a.has(i),
{
    match t {
        Some(i) => if i < a.ns.len() { Some(i) } else { None },
        None => None,
    }
}

/// The negation of a 0/1 term.
fn not01(a: &mut Arena, x: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == b2u(val(old(a).ns@, q, x) == 0),
{
    bin_c(a, Op::Eq, x, 0, FUEL)
}

/// The disjunction of two 0/1 terms.
fn or01(a: &mut Arena, x: usize, y: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(x), old(a).has(y),
    ensures
        grew(*old(a), *final(a), r),
        forall|q: Rho| val(old(a).ns@, q, x) <= 1 && val(old(a).ns@, q, y) <= 1
            ==> #[trigger] val(final(a).ns@, q, r) == b2u(val(old(a).ns@, q, x) == 1 || val(old(a).ns@, q, y) == 1),
{
    let ghost a0 = *a;
    let r = bin(a, Op::Or, x, y, FUEL);
    proof {
        assert(0u64 | 0u64 == 0u64 && 0u64 | 1u64 == 1u64 && 1u64 | 0u64 == 1u64 && 1u64 | 1u64 == 1u64) by (bit_vector);
    }
    r
}

/// Condition `c` as a 0/1 term, if the flags it reads are known. P and NP are refused.
#[verifier::spinoff_prover]
pub fn cond_term(a: &mut Arena, fl: SFl, c: Cond) -> (r: Option<usize>)
    requires old(a).wf(),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(t) ==> final(a).has(t) && forall|q: Rho, f: Flags| #[trigger] fl_ok(old(a).ns@, q, fl, f)
            ==> cond(c, f) is Some && val(final(a).ns@, q, t) == b2u(cond(c, f)->Some_0),
{
    hide(op_val);
    let ghost a0 = *a;
    match c {
        Cond::O => known_fl(a, fl.of),
        Cond::B => known_fl(a, fl.cf),
        Cond::E => known_fl(a, fl.zf),
        Cond::S => known_fl(a, fl.sf),
        Cond::L => known_fl(a, fl.lt),
        Cond::No => { let x = known_fl(a, fl.of)?; Some(not01(a, x)) },
        Cond::Ae => { let x = known_fl(a, fl.cf)?; Some(not01(a, x)) },
        Cond::Ne => { let x = known_fl(a, fl.zf)?; Some(not01(a, x)) },
        Cond::Ns => { let x = known_fl(a, fl.sf)?; Some(not01(a, x)) },
        Cond::Ge => { let x = known_fl(a, fl.lt)?; Some(not01(a, x)) },
        Cond::Be | Cond::A => {
            let x = known_fl(a, fl.cf)?;
            let y = known_fl(a, fl.zf)?;
            let o = or01(a, x, y);
            if matches!(c, Cond::Be) {
                return Some(o);
            }
            let ghost a1 = *a;
            let t = not01(a, o);
            proof { lemma_ext_trans(a0, a1, *a); }
            Some(t)
        },
        Cond::Le | Cond::G => {
            let x = known_fl(a, fl.zf)?;
            let y = known_fl(a, fl.lt)?;
            let o = or01(a, x, y);
            if matches!(c, Cond::Le) {
                return Some(o);
            }
            let ghost a1 = *a;
            let t = not01(a, o);
            proof { lemma_ext_trans(a0, a1, *a); }
            Some(t)
        },
        Cond::P | Cond::Np => None,
    }
}

} // verus!

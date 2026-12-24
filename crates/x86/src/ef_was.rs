//! **A word that MIR has read is written as what the cut says it is** (`tv_was`): of an operand, and of the pointer that a place goes through.
use crate::ef_callee::*;
use crate::ef_end::*;
use crate::ef_path::*;
use crate::ef_proj::*;
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::{Ch, Pt, Side};
use crate::ef_state::*;
use crate::ef_val::*;
use crate::tv_term::*;
use crate::tv_was::told;
use ctmir::mir::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{Er, Pl, AB, EV};
use vstd::prelude::*;

verus! {

/// The chunks `d` say what `c` say, where the facts hold.
pub open spec fn as_told(ns: Seq<Node>, fs: Seq<Fact>, c: Seq<Ck>, d: Seq<Ck>) -> bool {
    d.len() == c.len() && forall|i: int| 0 <= i < c.len() ==> ck_told(ns, fs, c[i], #[trigger] d[i])
}

pub open spec fn is_told(ns: Seq<Node>, fs: Seq<Fact>, t: usize, u: usize) -> bool { forall|q: Rho| #[trigger] facts_ok(ns, q, fs) ==> val(ns, q, u) == val(ns, q, t) }

pub open spec fn ck_told(ns: Seq<Node>, fs: Seq<Fact>, c: Ck, d: Ck) -> bool {
    c.n == d.n && match (c.k, d.k) {
        (CK::Word(t), CK::Word(u)) => is_told(ns, fs, t, u),
        (CK::Int(t), CK::Int(u)) => is_told(ns, fs, t, u),
        _ => c.k == d.k,
    }
}

fn cks_told(a: &Arena, fs: &Vec<Fact>, cs: &Vec<Ck>) -> (r: Vec<Ck>)
    requires a.wf(), facts_in(a.ns@, fs@), cks_in(a.ns@, cs@),
    ensures cks_in(a.ns@, r@), as_told(a.ns@, fs@, cs@, r@),
{
    let mut r: Vec<Ck> = Vec::new();
    let mut i: usize = 0;
    while i < cs.len()
        invariant i <= cs@.len(), r@.len() == i, a.wf(), facts_in(a.ns@, fs@), cks_in(a.ns@, cs@), cks_in(a.ns@, r@), forall|j: int| 0 <= j < i ==> ck_told(a.ns@, fs@, cs@[j], #[trigger] r@[j]),
        decreases cs.len() - i,
    {
        let c = cs[i];
        proof { assert(ck_in(a.ns@, cs@[i as int])); }
        let k = match c.k { CK::Word(t) => CK::Word(told(a, fs, t)), CK::Int(t) => CK::Int(told(a, fs, t)), k => k };
        let ghost r0 = r@;
        r.push(Ck { n: c.n, k });
        proof {
            assert forall|j: int| 0 <= j < r@.len() implies ck_in(a.ns@, #[trigger] r@[j]) by { if j < i { assert(r@[j] == r0[j]); } }
            assert forall|j: int| 0 <= j <= i implies ck_told(a.ns@, fs@, cs@[j], #[trigger] r@[j]) by { if j < i { assert(r@[j] == r0[j]); } }
        }
        i += 1;
    }
    r
}

proof fn lemma_cks_told(v: Vw, ns: Seq<Node>, q: Rho, fs: Seq<Fact>, c: Seq<Ck>, d: Seq<Ck>, bs: Seq<AB>)
    requires as_told(ns, fs, c, d), facts_ok(ns, q, fs), cks_ok(v, ns, q, c, bs),
    ensures cks_ok(v, ns, q, d, bs),
    decreases c.len(),
{
    if c.len() > 0 {
        assert(ck_told(ns, fs, c[0], d[0]));
        assert forall|i: int| 0 <= i < c.len() - 1 implies ck_told(ns, fs, c.drop_first()[i], #[trigger] d.drop_first()[i]) by { assert(ck_told(ns, fs, c[i + 1], d[i + 1])); }
        assert(ck_ok(v, ns, q, d[0], bs.take(d[0].n as int))) by {
            if let (CK::Word(t), CK::Word(u)) = (c[0].k, d[0].k) {
                assert(val(ns, q, u) == val(ns, q, t));
                assert((|i: int| crate::abi_pass::byte_of(val(ns, q, u), i)) =~= (|i: int| crate::abi_pass::byte_of(val(ns, q, t), i)));
            }
        }
        lemma_cks_told(v, ns, q, fs, c.drop_first(), d.drop_first(), bs.skip(c[0].n as int));
    }
}

/// The value of an operand.
pub fn oper_told(a: &Arena, fs: &Vec<Fact>, sv: SV, Ghost(st): Ghost<SSt>, Ghost(bd): Ghost<Body>, Ghost(x): Ghost<Operand>, Ghost(n0): Ghost<Seq<Node>>, Ghost(f0): Ghost<Seq<Fact>>) -> (r: SV)
    requires a.wf(), facts_in(a.ns@, fs@), cks_in(a.ns@, sv.cs@),
    ensures cks_in(a.ns@, r.cs@), r.ty == sv.ty, forall|w: Side| oper_goes(w, bd, x, n0, f0, st, a.ns@, fs@, sv) ==> #[trigger] oper_goes(w, bd, x, n0, f0, st, a.ns@, fs@, r),
{
    let r = SV { ty: sv.ty, cs: cks_told(a, fs, &sv.cs) };
    proof {
        let (n1, f1) = (a.ns@, fs@);
        assert forall|w: Side| oper_goes(w, bd, x, n0, f0, st, n1, f1, sv) implies #[trigger] oper_goes(w, bd, x, n0, f0, st, n1, f1, r) by {
            reveal(oper_goes);
            assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|ch1: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, x, n1, f1, st, r, b, v, p, ch1, o) by {
                let (ch1, o) = choose|ch1: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, x, n1, f1, st, sv, b, v, p, ch1, o);
                if let Ok(e) = o { lemma_cks_told(v, n1, b.q, f1, sv.cs@, r.cs@, e.bs); }
                assert(oper_at(w, bd, x, n1, f1, st, r, b, v, p, ch1, o));
            }
        }
    }
    r
}

/// The place behind a pointer.
pub fn place_told(a: &Arena, fs: &Vec<Fact>, z: SPl, Ghost(st): Ghost<SSt>, Ghost(bd): Ghost<Body>, Ghost(pe): Ghost<ProjectionElem>, Ghost(n0): Ghost<Seq<Node>>, Ghost(f0): Ghost<Seq<Fact>>, Ghost(s): Ghost<SPl>, Ghost(k0): Ghost<bool>, Ghost(k): Ghost<bool>) -> (r: SPl)
    requires a.wf(), facts_in(a.ns@, fs@), pl_in(a.ns@, z),
    ensures pl_in(a.ns@, r), forall|w: Side| step_goes(w, bd, pe, n0, f0, st, s, k0, a.ns@, fs@, z, k) ==> #[trigger] step_goes(w, bd, pe, n0, f0, st, s, k0, a.ns@, fs@, r, k),
{
    let p = match z.p { PK::Word(t) => PK::Word(told(a, fs, t)), p => p };
    let meta = match z.meta { Some(PK::Word(t)) => Some(PK::Word(told(a, fs, t))), m => m };
    let r = SPl { p, meta, ty: z.ty, var: z.var };
    proof {
        let (n1, f1) = (a.ns@, fs@);
        assert forall|w: Side| step_goes(w, bd, pe, n0, f0, st, s, k0, n1, f1, z, k) implies #[trigger] step_goes(w, bd, pe, n0, f0, st, s, k0, n1, f1, r, k) by {
            reveal(step_goes);
            assert forall|b: Bk, v: Vw, p: Pt, pl: Pl| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) && #[trigger] here(v, n0, b.q, s, k0, pl)
                implies exists|ch1: Ch, o: Result<Pl, Er>| #[trigger] step_at(w, bd, pe, n1, f1, st, r, k, b, v, p, pl, ch1, o) by {
                let (ch1, o) = choose|ch1: Ch, o: Result<Pl, Er>| #[trigger] step_at(w, bd, pe, n1, f1, st, z, k, b, v, p, pl, ch1, o);
                assert(step_at(w, bd, pe, n1, f1, st, r, k, b, v, p, pl, ch1, o));
            }
        }
    }
    r
}

} // verus!

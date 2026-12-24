//! **A value's bytes in the pieces that the table names** (`ef_act::Fun::res`). MIR's chunks lie as the variant that was written last does, and the ways through a function
//! may write different ones; the caller is told of one partition. So before a return is checked the chunks are cut, or put together, to that.
#[cfg(verus_keep_ghost)]
use crate::ef_back::*;
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
#[cfg(verus_keep_ghost)]
use crate::ef_state::*;
use crate::ef_act::Rp;
use crate::ef_val::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::mir::Ty;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::AB;
use vstd::prelude::*;

verus! {

/// The bytes that `cs` describes, `ds` does.
pub open spec fn cut_as(n0: Seq<Node>, n1: Seq<Node>, cs: Seq<Ck>, ds: Seq<Ck>) -> bool {
    forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, n0, q, cs, bs) ==> cks_ok(v, n1, q, ds, bs)
}

/// `c` is all of `x`.
spec fn as_one(n0: Seq<Node>, n1: Seq<Node>, x: Seq<Ck>, c: Ck) -> bool {
    forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, n0, q, x, bs) && bs.len() == c.n ==> ck_ok(v, n1, q, c, bs)
}

proof fn lemma_all_un(v: Vw, ns: Seq<Node>, q: Rho, x: Seq<Ck>, bs: Seq<AB>)
    requires cks_ok(v, ns, q, x, bs), forall|i: int| 0 <= i < x.len() ==> (#[trigger] x[i]).k is Un,
    ensures forall|i: int| 0 <= i < bs.len() ==> #[trigger] bs[i] is Un,
    decreases x.len(),
{
    if x.len() > 0 {
        let n = x[0].n as int;
        lemma_all_un(v, ns, q, x.drop_first(), bs.skip(n));
        assert forall|i: int| 0 <= i < bs.len() implies #[trigger] bs[i] is Un by { if i < n { assert(bs.take(n)[i] == bs[i]); } else { assert(bs.skip(n)[i - n] == bs[i]); } }
    }
}

/// The chunks `x`, `n` bytes, as one.
fn one(a: &mut Arena, x: &Vec<Ck>, n: usize) -> (r: Option<Ck>)
    requires old(a).wf(), cks_in(old(a).ns@, x@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(c) ==> c.n == n && ck_in(final(a).ns@, c) && as_one(old(a).ns@, final(a).ns@, x@, c),
{
    let ghost a0 = *a;
    proof { crate::tv_mt::lemma_ext_refl(a0); }
    if x.len() == 1 && x[0].n == n {
        let c = x[0];
        proof {
            assert forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a0.ns@, q, x@, bs) && bs.len() == c.n implies ck_ok(v, a.ns@, q, c, bs) by { assert(bs.take(n as int) =~= bs); }
        }
        return Some(c);
    }
    let mut i: usize = 0;
    let mut un = true;
    while un && i < x.len()
        invariant i <= x@.len(), un ==> forall|j: int| 0 <= j < i ==> (#[trigger] x@[j]).k is Un,
        decreases x@.len() - i, if un { 1int } else { 0int },
    {
        match x[i].k { CK::Un => { i += 1; }, _ => { un = false; } }
    }
    if un {
        let c = Ck { n, k: CK::Un };
        proof { assert forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a0.ns@, q, x@, bs) && bs.len() == c.n implies ck_ok(v, a.ns@, q, c, bs) by { lemma_all_un(v, a0.ns@, q, x@, bs); } }
        return Some(c);
    }
    let t = joined(a, x, 0, n)?;
    let c = Ck { n, k: CK::Int(t) };
    if n > 8 { return None; }
    proof {
        assert(x@.skip(0) =~= x@);
        assert forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a0.ns@, q, x@, bs) && bs.len() == c.n implies ck_ok(v, a.ns@, q, c, bs) by {}
    }
    Some(c)
}

proof fn lemma_next(a0: Arena, a1: Arena, a2: Arena, a3: Arena, cs: Seq<Ck>, out: Seq<Ck>, rem: Seq<Ck>, z: int, x: Seq<Ck>, y: Seq<Ck>, c: Ck)
    requires
        ext(a1, a2), ext(a2, a3), cks_in(a1.ns@, out), cks_in(a2.ns@, y), ck_in(a3.ns@, c), 0 <= z,
        split_at(a0.ns@, a1.ns@, cs, out, rem, z), split_at(a1.ns@, a2.ns@, rem, x, y, c.n as int), as_one(a2.ns@, a3.ns@, x, c),
    ensures split_at(a0.ns@, a3.ns@, cs, out.push(c), y, z + c.n), cks_in(a3.ns@, out.push(c)), cks_in(a3.ns@, y),
{
    hide(ck_ok);
    let n = c.n as int;
    lemma_ext_trans(a1, a2, a3);
    lemma_all_ext(a1, a3, out);
    lemma_all_ext(a2, a3, y);
    assert forall|i: int| 0 <= i < out.len() + 1 implies ck_in(a3.ns@, #[trigger] out.push(c)[i]) by { if i < out.len() { assert(out.push(c)[i] == out[i]); } }
    assert forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a0.ns@, q, cs, bs) implies z + n <= bs.len() && cks_ok(v, a3.ns@, q, out.push(c), bs.take(z + n)) && cks_ok(v, a3.ns@, q, y, bs.skip(z + n)) by {
        assert(cks_ok(v, a1.ns@, q, out, bs.take(z)) && cks_ok(v, a1.ns@, q, rem, bs.skip(z)));
        let e = bs.skip(z);
        assert(cks_ok(v, a2.ns@, q, x, e.take(n)) && cks_ok(v, a2.ns@, q, y, e.skip(n)));
        assert(e.skip(n) =~= bs.skip(z + n));
        let t = bs.take(z + n);
        assert(t.take(z) =~= bs.take(z) && t.skip(z) =~= e.take(n));
        let one = seq![c];
        assert(ck_ok(v, a3.ns@, q, c, e.take(n)));
        assert(cks_ok(v, a3.ns@, q, one, t.skip(z))) by {
            reveal_with_fuel(cks_ok, 2);
            assert(one[0] == c && one.drop_first().len() == 0 && t.skip(z).take(n) =~= e.take(n) && t.skip(z).skip(n).len() == 0);
        }
        lemma_cks_cat(v, a3.ns@, q, out, one, t, z);
        assert(out + one =~= out.push(c));
    }
}

/// `cs` in the pieces of `res`.
pub fn recut(a: &mut Arena, cs: &Vec<Ck>, res: &Vec<Rp>) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cks_in(old(a).ns@, cs@),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(ds) ==> cks_in(final(a).ns@, ds@) && cut_as(old(a).ns@, final(a).ns@, cs@, ds@),
{
    hide(cks_ok);
    let ghost a0 = *a;
    let ghost mut z: int = 0;
    proof { crate::tv_mt::lemma_ext_refl(a0); }
    let mut out: Vec<Ck> = Vec::new();
    let mut i: usize = 0;
    let (mut e, mut rem) = split(a, cs, 0, 0)?;
    proof {
        lemma_ext(a0, *a);
        assert(cs@.skip(0) =~= cs@);
    }
    out.append(&mut e);
    while i < res.len()
        invariant i <= res@.len(), a0 == *old(a), a.wf(), ext(a0, *a), cks_in(a.ns@, out@), cks_in(a.ns@, rem@), 0 <= z, split_at(a0.ns@, a.ns@, cs@, out@, rem@, z),
        decreases res@.len() - i,
    {
        let ghost a1 = *a;
        let n = res[i].n;
        let w = split(a, &rem, 0, n);
        let ghost a2 = *a;
        proof { lemma_ext_trans(a0, a1, a2); assert(rem@.skip(0) =~= rem@); }
        let (x, y) = w?;
        let c = one(a, &x, n);
        proof { lemma_ext_trans(a0, a2, *a); }
        let c = c?;
        proof {
            lemma_next(a0, a1, a2, *a, cs@, out@, rem@, z, x@, y@, c);
            z = z + n;
        }
        out.push(c);
        rem = y;
        i += 1;
    }
    if rem.len() != 0 { return None; }
    proof {
        assert forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a0.ns@, q, cs@, bs) implies cks_ok(v, a.ns@, q, out@, bs) by {
            assert(bs.skip(z).len() == 0) by { assert(cks_ok(v, a.ns@, q, rem@, bs.skip(z))); reveal(cks_ok); }
            assert(bs.take(z) =~= bs);
        }
    }
    Some(out)
}

/// The claim of a block that returns, for the pieces.
pub proof fn lemma_rets_cut(w: Side, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, a1: Arena, a2: Arena, y: Mw, cs: Seq<Ck>, ds: Seq<Ck>, rt: Ty)
    requires mir_rets(w, n0, f0, st, a1.ns@, y, cs, rt), cut_as(a1.ns@, a2.ns@, cs, ds), ext(a1, a2), facts_in(a1.ns@, y.facts@), st_in(a1.ns@, y.st),
    ensures mir_rets(w, n0, f0, st, a2.ns@, y, ds, rt),
{
    hide(mir_ok);
    hide(cks_ok);
    reveal(mir_rets);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|ch1: Ch| ch_le(p.ch, ch1) && #[trigger] ret_end(w, a2.ns@, y, ds, rt, b, p, ch1) by {
        let ch1 = choose|ch1: Ch| ch_le(p.ch, ch1) && #[trigger] ret_end(w, a1.ns@, y, cs, rt, b, p, ch1);
        if exists|v1: Vw, mem: ctmir::sem_eff::Mem, fr: ctmir::sem_eff::EFr, bs: Seq<AB>| #[trigger] went_back(w, a1.ns@, y, cs, rt, b, p, ch1, v1, mem, fr, bs) {
            let (v1, mem, fr, bs) = choose|v1: Vw, mem: ctmir::sem_eff::Mem, fr: ctmir::sem_eff::EFr, bs: Seq<AB>| #[trigger] went_back(w, a1.ns@, y, cs, rt, b, p, ch1, v1, mem, fr, bs);
            crate::tv_cut::lemma_facts_ext(a1, a2, y.facts@);
            lemma_mir_ext(a1, a2, y.st, b, v1, p_end(p, ch1, mem, fr));
            assert(went_back(w, a2.ns@, y, ds, rt, b, p, ch1, v1, mem, fr, bs));
        }
        assert(ret_end(w, a2.ns@, y, ds, rt, b, p, ch1));
    }
}

} // verus!

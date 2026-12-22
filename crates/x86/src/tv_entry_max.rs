//! The bounds of ints inside a parameter (docs/x86/design.md §8.5): a `bool` field of a `&mut` pointee holds 0 or 1 at the entry, so the bytes
//! an unchanged field leaves there are still one at the return.
use crate::tv_entry_sig::{AtK, Par};
use crate::tv_layout::Sh;
#[cfg(verus_keep_ghost)]
use crate::tv_layout::holds;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::Val;
use vstd::prelude::*;

verus! {

/// `t` is 1 wherever some bytes hold `v` by `s`.
pub open spec fn bound_ok(ns: Seq<Node>, s: Sh, v: SV, t: usize) -> bool {
    t < ns.len() && forall|q: Rho, rd: spec_fn(int) -> u8, o: int| #[trigger] holds(s, sval(ns, q, v), rd, o) ==> val(ns, q, t) == 1
}

pub open spec fn bounds_ok(ns: Seq<Node>, s: Sh, v: SV, fs: Seq<Fact>) -> bool {
    forall|k: int| 0 <= k < fs.len() ==> (#[trigger] fs[k]).v == 1 && bound_ok(ns, s, v, fs[k].t)
}

pub proof fn lemma_bound_ext(a: Arena, b: Arena, s: Sh, v: SV, t: usize)
    requires ext(a, b), sv_in(a.ns@, v), bound_ok(a.ns@, s, v, t),
    ensures bound_ok(b.ns@, s, v, t),
{
    lemma_ext(a, b);
    assert forall|q: Rho, rd: spec_fn(int) -> u8, o: int| #[trigger] holds(s, sval(b.ns@, q, v), rd, o) implies val(b.ns@, q, t) == 1 by {
        lemma_sval_ext(a, b, q, v);
        lemma_ext_val(a, b, q, t);
        assert(holds(s, sval(a.ns@, q, v), rd, o));
    }
}

/// The bounds of the fields `fs`, whose terms are `vs`.
fn x_fields(a: &mut Arena, fs: &Vec<(usize, Sh)>, vs: &Vec<SV>) -> (r: Vec<Fact>)
    requires old(a).wf(), svs_in(old(a).ns@, vs@), fs@.len() == vs@.len(),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        forall|k: int| 0 <= k < r@.len() ==> (#[trigger] r@[k]).v == 1 && exists|i: int| 0 <= i < fs@.len() && bound_ok(final(a).ns@, (#[trigger] fs@[i]).1, vs@[i], r@[k].t),
    decreases fs, 0nat,
{
    let ghost a0 = *a;
    let mut r: Vec<Fact> = Vec::new();
    let mut i: usize = 0;
    while i < fs.len()
        invariant
            i <= fs@.len(), fs@.len() == vs@.len(), a0 == *old(a), a.wf(), ext(a0, *a), svs_in(a0.ns@, vs@),
            forall|k: int| 0 <= k < r@.len() ==> (#[trigger] r@[k]).v == 1 && exists|i: int| 0 <= i < fs@.len() && bound_ok(a.ns@, (#[trigger] fs@[i]).1, vs@[i], r@[k].t),
        decreases fs@.len() - i,
    {
        let ghost (a1, r1) = (*a, r@);
        proof { assert(sv_in(a0.ns@, vs@[i as int])); lemma_sval_ext(a0, a1, rho0(), vs@[i as int]); }
        let mut more = x_bounds(a, &fs[i].1, &vs[i]);
        let ghost gm = more@;
        r.append(&mut more);
        proof {
            lemma_ext_trans(a0, a1, *a);
            assert forall|k: int| 0 <= k < r@.len() implies (#[trigger] r@[k]).v == 1 && exists|j: int| 0 <= j < fs@.len() && bound_ok(a.ns@, (#[trigger] fs@[j]).1, vs@[j], r@[k].t) by {
                if k < r1.len() {
                    assert(r@[k] == r1[k]);
                    let j = choose|j: int| 0 <= j < fs@.len() && bound_ok(a1.ns@, (#[trigger] fs@[j]).1, vs@[j], r1[k].t);
                    assert(sv_in(a0.ns@, vs@[j]));
                    lemma_sval_ext(a0, a1, rho0(), vs@[j]);
                    lemma_bound_ext(a1, *a, fs@[j].1, vs@[j], r1[k].t);
                } else {
                    assert(r@[k] == gm[k - r1.len()]);
                    assert(bound_ok(a.ns@, fs@[i as int].1, vs@[i as int], r@[k].t));
                }
            }
        }
        i += 1;
    }
    r
}

/// The bounds of the ints of `v`, which has the shape `s`; none for the elements of an array, or an enum whose variant is open.
pub fn x_bounds(a: &mut Arena, s: &Sh, v: &SV) -> (r: Vec<Fact>)
    requires old(a).wf(), sv_in(old(a).ns@, *v),
    ensures final(a).wf(), ext(*old(a), *final(a)), bounds_ok(final(a).ns@, *s, *v, r@),
    decreases s, 1nat,
{
    let ghost a0 = *a;
    match (s, v) {
        (Sh::Int(n, max), SV::Int(t)) => {
            let mut r: Vec<Fact> = Vec::new();
            let full: u64 = if *n == 1 { 0xff } else if *n == 2 { 0xffff } else if *n == 4 { 0xffff_ffff } else { u64::MAX };
            if *max < full {
                let c = konst(a, *max + 1);
                let ghost a1 = *a;
                proof { lemma_ext(a0, a1); }
                let l = bin(a, Op::Lt, *t, c, 8);
                r.push(Fact { t: l, v: 1 });
                proof {
                    lemma_ext(a1, *a);
                    assert forall|q: Rho, rd: spec_fn(int) -> u8, o: int| #[trigger] holds(*s, sval(a.ns@, q, *v), rd, o) implies val(a.ns@, q, l) == 1 by {
                        assert(val(a.ns@, q, *t) == val(a1.ns@, q, *t));
                        assert(val(a1.ns@, q, c) == *max + 1);
                    }
                }
            }
            r
        },
        (Sh::Tup(fs), SV::Tup(vs)) => {
            if fs.len() != vs.len() { return Vec::new(); }
            let r = x_fields(a, fs, vs);
            proof {
                assert forall|k: int| 0 <= k < r@.len() implies (#[trigger] r@[k]).v == 1 && bound_ok(a.ns@, *s, *v, r@[k].t) by {
                    let i = choose|i: int| 0 <= i < fs@.len() && bound_ok(a.ns@, (#[trigger] fs@[i]).1, vs@[i], r@[k].t);
                    assert forall|q: Rho, rd: spec_fn(int) -> u8, o: int| #[trigger] holds(*s, sval(a.ns@, q, *v), rd, o) implies val(a.ns@, q, r@[k].t) == 1 by {
                        lemma_sval_agg(a.ns@, q, *v);
                        assert(holds(fs@[i].1, sval(a.ns@, q, vs@[i]), rd, o + fs@[i].0));
                    }
                }
            }
            r
        },
        (Sh::Adt(ks), SV::Adt(k, vs)) => {
            if *k >= ks.len() || ks[*k].fs.len() != vs.len() { return Vec::new(); }
            let fs = &ks[*k].fs;
            let r = x_fields(a, fs, vs);
            proof {
                assert forall|j: int| 0 <= j < r@.len() implies (#[trigger] r@[j]).v == 1 && bound_ok(a.ns@, *s, *v, r@[j].t) by {
                    let i = choose|i: int| 0 <= i < fs@.len() && bound_ok(a.ns@, (#[trigger] fs@[i]).1, vs@[i], r@[j].t);
                    assert forall|q: Rho, rd: spec_fn(int) -> u8, o: int| #[trigger] holds(*s, sval(a.ns@, q, *v), rd, o) implies val(a.ns@, q, r@[j].t) == 1 by {
                        lemma_sval_agg(a.ns@, q, *v);
                        assert(holds(ks@[*k as int].fs@[i].1, sval(a.ns@, q, vs@[i]), rd, o + ks@[*k as int].fs@[i].0));
                    }
                }
            }
            r
        },
        _ => Vec::new(),
    }
}

// ---- parameters ----

/// The shape of a parameter `x` and the term that has it: the argument `v`, what it refers to, or the slot `u`.
pub open spec fn shaped(x: Par, v: SV, u: SV) -> Option<(Sh, SV)> {
    match x {
        Par::Val { sh, .. } => Some((sh, v)),
        Par::At { sh, k, .. } => match k { AtK::Own => Some((sh, v)), AtK::Shr => if v is Shr { Some((sh, *v->Shr_0)) } else { None }, AtK::Mut => Some((sh, u)) },
        _ => None,
    }
}

/// `t` is a bound of parameter `j`.
pub open spec fn bound_is(ns: Seq<Node>, t: usize, args: Seq<SV>, sls: Seq<SV>, ps: Seq<Par>, j: int) -> bool {
    0 <= j < ps.len() && (shaped(ps[j], args[j], sls[j]) matches Some((s, v)) && bound_ok(ns, s, v, t))
}

pub open spec fn bounds_are(ns: Seq<Node>, fs: Seq<Fact>, args: Seq<SV>, sls: Seq<SV>, ps: Seq<Par>) -> bool {
    forall|k: int| 0 <= k < fs.len() ==> (#[trigger] fs[k]).v == 1 && fs[k].t < ns.len() && exists|j: int| #[trigger] bound_is(ns, fs[k].t, args, sls, ps, j)
}

/// The bounds of all parameters.
pub fn x_all_bounds(a: &mut Arena, ps: &Vec<Par>, args: &Vec<SV>, sls: &Vec<SV>) -> (r: Vec<Fact>)
    requires old(a).wf(), svs_in(old(a).ns@, args@), svs_in(old(a).ns@, sls@), args@.len() == ps@.len(), sls@.len() == ps@.len(),
    ensures final(a).wf(), ext(*old(a), *final(a)), bounds_are(final(a).ns@, r@, args@, sls@, ps@),
{
    let ghost a0 = *a;
    let mut r: Vec<Fact> = Vec::new();
    let mut j: usize = 0;
    while j < ps.len()
        invariant
            j <= ps@.len(), args@.len() == ps@.len(), sls@.len() == ps@.len(), a0 == *old(a), a.wf(), ext(a0, *a), svs_in(a0.ns@, args@), svs_in(a0.ns@, sls@),
            bounds_are(a.ns@, r@, args@, sls@, ps@),
        decreases ps@.len() - j,
    {
        let ghost (a1, r1) = (*a, r@);
        proof {
            assert(sv_in(a0.ns@, args@[j as int]) && sv_in(a0.ns@, sls@[j as int]));
            lemma_sval_ext(a0, a1, rho0(), args@[j as int]);
            lemma_sval_ext(a0, a1, rho0(), sls@[j as int]);
        }
        let mut more = match (&ps[j], &args[j]) {
            (Par::Val { sh, .. }, v) => x_bounds(a, sh, v),
            (Par::At { sh, k: AtK::Own, .. }, v) => x_bounds(a, sh, v),
            (Par::At { sh, k: AtK::Shr, .. }, SV::Shr(b)) => x_bounds(a, sh, &**b),
            (Par::At { sh, k: AtK::Mut, .. }, _) => x_bounds(a, sh, &sls[j]),
            _ => Vec::new(),
        };
        let ghost gm = more@;
        r.append(&mut more);
        proof {
            lemma_ext_trans(a0, a1, *a);
            lemma_ext(a1, *a);
            assert forall|k: int| 0 <= k < r@.len() implies (#[trigger] r@[k]).v == 1 && r@[k].t < a.ns@.len() && exists|j: int| #[trigger] bound_is(a.ns@, r@[k].t, args@, sls@, ps@, j) by {
                if k < r1.len() {
                    assert(r@[k] == r1[k]);
                    let i = choose|i: int| #[trigger] bound_is(a1.ns@, r1[k].t, args@, sls@, ps@, i);
                    let (s, v) = shaped(ps@[i], args@[i], sls@[i])->Some_0;
                    assert(sv_in(a0.ns@, args@[i]) && sv_in(a0.ns@, sls@[i]));
                    assert(sv_in(a0.ns@, v));
                    lemma_sval_ext(a0, a1, rho0(), v);
                    lemma_bound_ext(a1, *a, s, v, r1[k].t);
                    assert(bound_is(a.ns@, r@[k].t, args@, sls@, ps@, i));
                } else {
                    assert(r@[k] == gm[k - r1.len()]);
                    assert(bound_is(a.ns@, r@[k].t, args@, sls@, ps@, j as int));
                }
            }
        }
        j += 1;
    }
    r
}

} // verus!

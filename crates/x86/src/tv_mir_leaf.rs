//! MIR calls of a leaf that has an event of its own (`ctmir::sem::leaf_call`): `slice_subrange(s, lo, hi)`, whose event is `Range(lo, hi)` and which
//! goes on only if `lo <= hi <= s.len()`, facts of the path from then on; and a `declassify` key on an int, the identity, whose event `Declass(x)`
//! makes `x` public. A slice is an array in memory (`SV::Arr`) of single bytes, so its part is one, too, further on.
//! Refused: any other kind of slice, `declassify` of what is no int, and a destination with an index.
use crate::tv_mir::*;
#[cfg(verus_keep_ghost)]
use crate::tv_mir_term::{lemma_push, lemma_step_call, term_at, term_done};
use crate::tv_mir_val::e_write;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{Event, Frame, Val};
#[cfg(verus_keep_ghost)]
use ctmir::eval_tab::tabs_ok;
use ctmir::look::x_std_model;
use ctmir::mir::*;
use ctmir::policy::{has_exec, Policy};
#[cfg(verus_keep_ghost)]
use ctmir::policy::{cpol, lemma_set_of};
#[cfg(verus_keep_ghost)]
use ctmir::sem::*;
use ctmir::sem::StdFn;
use vstd::prelude::*;

verus! {

/// A run of the leaf `key` on `vs` gives `v` with the one event `e`, and only if `ok`.
pub open spec fn leaf_ev(m: MirCrate, pol: CallPolicy, key: Seq<u8>, g: GenericArgs, dty: Option<Ty>, vs: Seq<Val>, v: Val, e: Event, ok: bool) -> bool {
    forall|fr: Frame| (#[trigger] leaf_call(m, pol, key, g, dty, vs, fr)) matches Some((z, f2, es, x)) ==> ok && z == v && f2 == fr && es == seq![e]
}

proof fn lemma_at(p: u64, lo: u64, i: int)
    ensures wrap(wrap(p + lo) + i * 1) == wrap(p + (lo + i) * 1),
{
    vstd::arithmetic::div_mod::lemma_add_mod_noop(p + lo, i, 0x1_0000_0000_0000_0000);
    vstd::arithmetic::div_mod::lemma_add_mod_noop(wrap(p + lo) as int, i, 0x1_0000_0000_0000_0000);
    vstd::arithmetic::div_mod::lemma_mod_twice(p + lo, 0x1_0000_0000_0000_0000);
    assert(wrap(wrap(p + lo) + i) == wrap(p + lo + i));
    assert(p + lo + i == p + (lo + i) * 1);
}

proof fn lemma_part(q: Rho, p: u64, n: nat, lo: u64, hi: u64)
    requires lo <= hi, hi <= n,
    ensures Seq::new(n, |i: int| elem(q, p, 1, i)).subrange(lo as int, hi as int) =~= Seq::new(wrap(hi - lo) as nat, |i: int| elem(q, wrap(p + lo), 1, i)),
{
    let (s, t) = (Seq::new(n, |i: int| elem(q, p, 1, i)).subrange(lo as int, hi as int), Seq::new(wrap(hi - lo) as nat, |i: int| elem(q, wrap(p + lo), 1, i)));
    assert(wrap(hi - lo) == hi - lo) by { vstd::arithmetic::div_mod::lemma_small_mod((hi - lo) as nat, 0x1_0000_0000_0000_0000); }
    assert forall|i: int| 0 <= i < s.len() implies s[i] == t[i] by {
        lemma_at(p, lo, i);
        assert(s[i] == elem(q, p, 1, lo + i));
    }
}

/// The part from `lo` to `hi` of the bytes behind `s`, and what its preconditions say.
fn sub(a: &mut Arena, s: &SV, lo: usize, hi: usize) -> (r: Option<(SV, Vec<Fact>)>)
    requires old(a).wf(), sv_in(old(a).ns@, *s), old(a).has(lo), old(a).has(hi),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((v, fs)) ==> sv_in(final(a).ns@, v) && facts_in(final(a).ns@, fs@) && forall|q: Rho| ({
            let (l, h) = (val(old(a).ns@, q, lo), val(old(a).ns@, q, hi));
            &&& shr_arr(sval(old(a).ns@, q, *s)) is Some
            &&& l <= h && h <= shr_arr(sval(old(a).ns@, q, *s))->Some_0.len() ==> facts_ok(final(a).ns@, q, fs@)
                && #[trigger] sval(final(a).ns@, q, v) == Val::Shr(Box::new(Val::Arr(shr_arr(sval(old(a).ns@, q, *s))->Some_0.subrange(l as int, h as int))))
        }),
{
    let ghost a0 = *a;
    let b = match s { SV::Shr(b) => b, _ => return None };
    let (p, n) = match &**b { SV::Arr { p, n, w: 1 } => (*p, *n), _ => return None };
    proof { lemma_ext(a0, a0); assert(sv_in(a.ns@, **b)); }
    let p2 = bin(a, Op::Add, p, lo, 8);
    let ghost a1 = *a;
    let n2 = bin(a, Op::Sub, hi, lo, 8);
    let ghost a2 = *a;
    let c1 = bin(a, Op::Lt, hi, lo, 8);
    let ghost a3 = *a;
    let c2 = bin(a, Op::Lt, n, hi, 8);
    let v = SV::Shr(Box::new(SV::Arr { p: p2, n: n2, w: 1 }));
    let (x1, x2) = (Fact { t: c1, v: 0 }, Fact { t: c2, v: 0 });
    let mut fs: Vec<Fact> = Vec::new();
    fs.push(x1);
    fs.push(x2);
    proof {
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, a3);
        lemma_ext_trans(a0, a3, *a);
        lemma_ext_trans(a1, a2, a3);
        lemma_ext_trans(a1, a3, *a);
        lemma_ext_trans(a2, a3, *a);
        assert(sv_in(a.ns@, SV::Arr { p: p2, n: n2, w: 1 }));
        assert(fs@ =~= seq![x1, x2]);
        assert forall|q: Rho| ({
            let (l, h) = (val(a0.ns@, q, lo), val(a0.ns@, q, hi));
            &&& shr_arr(sval(a0.ns@, q, *s)) is Some
            &&& l <= h && h <= shr_arr(sval(a0.ns@, q, *s))->Some_0.len() ==> facts_ok(a.ns@, q, fs@)
                && #[trigger] sval(a.ns@, q, v) == Val::Shr(Box::new(Val::Arr(shr_arr(sval(a0.ns@, q, *s))->Some_0.subrange(l as int, h as int))))
        }) by {
            let (l, h) = (val(a0.ns@, q, lo), val(a0.ns@, q, hi));
            let (vp, vn) = (val(a0.ns@, q, p), val(a0.ns@, q, n));
            let xs = Seq::new(vn as nat, |i: int| elem(q, vp, 1, i));
            assert(sval(a0.ns@, q, **b) == Val::Arr(xs));
            assert(shr_arr(sval(a0.ns@, q, *s)) == Some(xs));
            lemma_ext_val(a1, *a, q, p2);
            lemma_ext_val(a2, *a, q, n2);
            lemma_ext_val(a3, *a, q, c1);
            lemma_ext_val(a0, a1, q, hi);
            lemma_ext_val(a0, a1, q, lo);
            lemma_ext_val(a0, a2, q, hi);
            lemma_ext_val(a0, a2, q, lo);
            lemma_ext_val(a0, a3, q, n);
            lemma_ext_val(a0, a3, q, hi);
            if l <= h && h <= xs.len() {
                lemma_part(q, vp, vn as nat, l, h);
                assert(sval(a.ns@, q, SV::Arr { p: p2, n: n2, w: 1 }) == Val::Arr(Seq::new(wrap(h - l) as nat, |i: int| elem(q, wrap(vp + l), 1, i))));
            }
        }
    }
    Some((v, fs))
}

/// The leaf `key` on `vs`: its value, its event and the facts of a run that goes on.
fn value(m: &MirCrate, pol: &Policy, a: &mut Arena, key: &[u8], g: &GenericArgs, vs: &Vec<SV>, Ghost(dty): Ghost<Option<Ty>>) -> (r: Option<(SV, SE, Vec<Fact>)>)
    requires old(a).wf(), svs_in(old(a).ns@, vs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((v, e, fs)) ==> sv_in(final(a).ns@, v) && e.a < final(a).ns@.len() && e.b < final(a).ns@.len() && facts_in(final(a).ns@, fs@)
            && forall|q: Rho| leaf_ev(*m, cpol(*pol), key@, *g, dty, svals(old(a).ns@, q, vs@), #[trigger] sval(final(a).ns@, q, v), sev(final(a).ns@, q, e),
                facts_ok(final(a).ns@, q, fs@)),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); lemma_set_of(pol.declassify@, key@); lemma_set_of(pol.ghost_unit@, key@); }
    if has_exec(&pol.declassify, key) {
        if vs.len() != 1 { return None; }
        let x = match &vs[0] { SV::Int(x) => *x, _ => return None };
        let e = SE { k: EK::Declass, a: x, b: x };
        let v = SV::Int(x);
        let fs: Vec<Fact> = Vec::new();
        proof {
            assert(sv_in(a.ns@, vs@[0]));
            assert forall|q: Rho| leaf_ev(*m, cpol(*pol), key@, *g, dty, svals(a0.ns@, q, vs@), #[trigger] sval(a.ns@, q, v), sev(a.ns@, q, e), facts_ok(a.ns@, q, fs@)) by {
                assert(svals(a0.ns@, q, vs@)[0] == sval(a0.ns@, q, vs@[0]));
            }
        }
        return Some((v, e, fs));
    }
    if has_exec(&pol.ghost_unit, key) || !matches!(x_std_model(m, key, g), Some(StdFn::SliceSubrange)) || vs.len() != 3 { return None; }
    let (lo, hi) = match (&vs[1], &vs[2]) { (SV::Int(l), SV::Int(h)) => (*l, *h), _ => return None };
    proof { assert(sv_in(a.ns@, vs@[0]) && sv_in(a.ns@, vs@[1]) && sv_in(a.ns@, vs@[2])); }
    let (v, fs) = match sub(a, &vs[0], lo, hi) { Some(x) => x, None => return None };
    let e = SE { k: EK::Range, a: lo, b: hi };
    proof {
        assert forall|q: Rho| leaf_ev(*m, cpol(*pol), key@, *g, dty, svals(a0.ns@, q, vs@), #[trigger] sval(a.ns@, q, v), sev(a.ns@, q, e), facts_ok(a.ns@, q, fs@)) by {
            let u = svals(a0.ns@, q, vs@);
            assert(u.len() == 3);
            assert(u[0] == sval(a0.ns@, q, vs@[0]) && u[1] == sval(a0.ns@, q, vs@[1]) && u[2] == sval(a0.ns@, q, vs@[2]));
            lemma_ext_val(a0, *a, q, lo);
            lemma_ext_val(a0, *a, q, hi);
        }
    }
    Some((v, e, fs))
}

/// What `call_step` gives for such a leaf.
proof fn lemma_leaf_step(m: MirCrate, pol: CallPolicy, b: Body, func: Operand, args: Seq<Operand>, dest: Place, tb: nat, fr: Frame,
    fuel: nat, j: nat, gargs: GenericArgs, vs: Seq<Val>, v: Val, ev: Event, ok: bool)
    requires
        callee_of(m, func) == Some((j, gargs)), j < m.insts@.len(), is_leaf(m, pol, m.insts@[j as int].key@, gargs),
        eval_ops(m, fr, args, args.len()) matches Some((w, e, k)) ==> w == vs && e == Seq::<Event>::empty(),
        leaf_ev(m, pol, m.insts@[j as int].key@, gargs, place_ty(m, b, dest), vs, v, ev, ok),
    ensures
        match call_step(m, pol, b, func, args, dest, tb, fr, fuel) {
            Step::Jump(k, f2, e, _) => ok && k == tb && (eval_place(fr, dest) matches Some((PRes::At(l), e2))
                && store(fr, l, v) == Some(f2) && e == seq![ev] + e2),
            Step::Stop(Out::Done(_, _, _)) => false,
            Step::Stop(_) => true,
        },
{
    hide(eval_ops);
    hide(eval_place);
    hide(leaf_call);
    hide(is_leaf);
    assert forall|x: Seq<Event>| #[trigger] (Seq::<Event>::empty() + seq![ev] + x) == seq![ev] + x by {
        assert(Seq::<Event>::empty() + seq![ev] =~= seq![ev]);
    }
}

/// Has the leaf an event of its own? The others are `tv_mir_term`'s.
pub fn has_ev(m: &MirCrate, pol: &Policy, key: &[u8], g: &GenericArgs) -> bool { has_exec(&pol.declassify, key) || matches!(x_std_model(m, key, g), Some(StdFn::SliceSubrange)) }

/// The call `t` of a leaf with an event.
pub fn e_leaf_ev(m: &MirCrate, pol: &Policy, b: &Body, a: &mut Arena, f: &mut SF, t: &TerminatorKind, es: &mut Vec<SE>, func: &Operand,
    args: &Vec<Operand>, dest: &Place, to: usize, j: usize, gargs: &GenericArgs, vs: &Vec<SV>, Ghost(a0): Ghost<Arena>) -> (r: Option<ST>)
    requires
        old(a).wf(), a0.wf(), ext(a0, *old(a)), sf_in(a0.ns@, *old(f)), evs_in(a0.ns@, old(es)@), svs_in(old(a).ns@, vs@),
        t matches TerminatorKind::Call { func: g, args: x, destination: d, target: Some(k), .. }
            && g == *func && x@ == args@ && d == *dest && k == to,
        callee_of(*m, *func) == Some((j as nat, *gargs)), j < m.insts@.len(), is_leaf(*m, cpol(*pol), m.insts@[j as int].key@, *gargs),
        forall|q: Rho| (#[trigger] eval_ops(*m, sframe(a0.ns@, q, *old(f)), args@, args@.len())) matches Some((w, e, k))
            ==> e == Seq::<Event>::empty() && w == svals(old(a).ns@, q, vs@),
    ensures
        r is Some ==> ext(*old(a), *final(a)),
        term_done(*m, *pol, *b, *t, a0, *old(f), old(es)@, *final(a), *final(f), final(es)@, r),
{
    hide(eval_ops);
    hide(eval_place);
    hide(leaf_call);
    hide(is_leaf);
    hide(leaf_ev);
    hide(val);
    let ghost (a1, f0, es0) = (*a, *f, es@);
    let key = m.insts[j].key.as_slice();
    let ghost dty = place_ty(*m, *b, *dest);
    let (w, e, facts) = match value(m, pol, a, key, gargs, vs, Ghost(dty)) { Some(x) => x, None => return None };
    proof { lemma_ext_trans(a0, a1, *a); lemma_sframe_ext(a0, *a, f0); }
    if !e_write(Ghost(a.ns@), f, dest, w) { return None; }
    es.push(e);
    let st = ST::To { to, facts };
    proof {
        lemma_push(a0, *a, es0, e);
        assert forall|q: Rho, fuel: nat| #![trigger step_term(*m, cpol(*pol), *b, *t, sframe(a0.ns@, q, f0), fuel)]
            term_at(*m, *pol, *b, *t, st, a0.ns@, f0, es0, a.ns@, *f, es@, q, fuel) by {
            let fr = sframe(a0.ns@, q, f0);
            assert(sframe(a.ns@, q, f0) == fr);
            let (u, v, ev) = (svals(a1.ns@, q, vs@), sval(a.ns@, q, w), sev(a.ns@, q, e));
            lemma_step_call(*m, cpol(*pol), *b, *t, *func, args@, *dest, to, fr, fuel);
            lemma_leaf_step(*m, cpol(*pol), *b, *func, args@, *dest, to as nat, fr, fuel, j as nat, *gargs, u, v, ev, facts_ok(a.ns@, q, facts@));
            assert(sevs(a.ns@, q, es@) == sevs(a0.ns@, q, es0) + seq![ev]);
            assert(seq![ev] + Seq::<Event>::empty() =~= seq![ev]);
        }
    }
    Some(st)
}

} // verus!

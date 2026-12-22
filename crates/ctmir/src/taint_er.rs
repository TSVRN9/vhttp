//! What an attacker sees of a run: its trace without the `Declass` events, which mark a release and show nothing themselves
//! (`leak`). The releases a policy adds to `taint_nr::nrun`'s trace change nothing else of the run (`lemma_er_run`), so the
//! theorem speaks of the plain runs too (`theorem_leak`), those that `taint_lk` ties to `sem::mir_run`.
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::policy::*;
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ind::theorem_ni;
#[cfg(verus_keep_ghost)]
use crate::taint_lb::Sg;
#[cfg(verus_keep_ghost)]
use crate::taint_ni::*;
#[cfg(verus_keep_ghost)]
use crate::taint_nr::*;
#[cfg(verus_keep_ghost)]
use crate::ub::{op_ub, ops_ub, place_ub};
#[cfg(verus_keep_ghost)]
use ctcore::ct::diverge;
#[cfg(verus_keep_ghost)]
use ctcore::sem::{mark_ev, Event, Frame, Loc, Val};
use vstd::prelude::*;

verus! {

pub open spec fn seen_ev() -> spec_fn(Event) -> bool { |e: Event| !(e is Declass) }

/// The trace without its releases.
pub open spec fn leak(e: Seq<Event>) -> Seq<Event> { e.filter(seen_ev()) }

proof fn lemma_leak_add(a: Seq<Event>, b: Seq<Event>)
    ensures leak(a + b) == leak(a) + leak(b),
{
    Seq::filter_distributes_over_add(a, b, seen_ev());
}

proof fn lemma_leak_rel(rel: Rel, j: nat, r: Val)
    ensures leak(rel_ev(rel, j, r)) == Seq::<Event>::empty(),
{
    reveal(Seq::filter);
    if let Some(sh) = rel(j) {
        let e = rel_ev(rel, j, r);
        assert(e.drop_last() =~= Seq::<Event>::empty());
        assert(leak(e.drop_last()) =~= Seq::<Event>::empty());
    }
}

/// Two traces that show the same.
pub open spec fn eqk(a: Seq<Event>, b: Seq<Event>) -> bool { leak(a) == leak(b) }

proof fn lemma_eqk3(a: Seq<Event>, x: Seq<Event>, y: Seq<Event>, b: Seq<Event>, c: Seq<Event>)
    requires eqk(x, y), eqk(b, c),
    ensures eqk(a + x + b, a + y + c),
{
    lemma_leak_add(a, x);
    lemma_leak_add(a, y);
    lemma_leak_add(a + x, b);
    lemma_leak_add(a + y, c);
}

/// A body call's two results: the same, and traces that show the same.
spec fn ber(r1: Option<(Val, Frame, Seq<Event>)>, r2: Option<(Val, Frame, Seq<Event>)>) -> bool {
    match (r1, r2) { (Some((v, f, e)), Some((w, h, d))) => v == w && f == h && eqk(e, d), (None, None) => true, _ => false }
}

proof fn lemma_er_body(rel: Rel, m: MirCrate, pol: Policy, j: nat, cb: Body, vs: Seq<Val>, fr: Frame, u: nat)
    ensures ber(nbody(rel, m, pol, j, cb, vs, fr, u), nbody(bare(), m, pol, j, cb, vs, fr, u)),
    decreases u, 0nat,
{
    if u > 0 {
        let en = enter(m, cb, fr, vs);
        lemma_er_run(rel, m, pol, j, en, (u - 1) as nat);
        if let (Some((v, _, _)), Some((_, e)), Some((_, d))) = (nbody(rel, m, pol, j, cb, vs, fr, u), nrun(rel, m, pol, j, en, (u - 1) as nat), nrun(bare(), m, pol, j, en, (u - 1) as nat)) {
            lemma_leak_rel(rel, j, v);
            lemma_leak_rel(bare(), j, v);
            lemma_eqk3(mark_ev(key_mark(m.insts@[j as int]), vs), e, d, rel_ev(rel, j, v), rel_ev(bare(), j, v));
        }
    }
}

/// One step's results: the same, and traces that show the same.
spec fn ser(r1: NStep, r2: NStep) -> bool {
    match (r1, r2) { (Some((t, f, e)), Some((k, h, d))) => t == k && f == h && eqk(e, d), (None, None) => true, _ => false }
}

proof fn lemma_er_end(l: Loc, tb: nat, e1: Seq<Event>, e2: Seq<Event>, r1: Option<(Val, Frame, Seq<Event>)>, r2: Option<(Val, Frame, Seq<Event>)>)
    requires ber(r1, r2),
    ensures ser(call_end(l, tb, e1, e2, r1), call_end(l, tb, e1, e2, r2)),
{
    if let (Some((_, _, e)), Some((_, _, d))) = (r1, r2) { lemma_eqk3(e1, e, d, e2, e2); }
}

proof fn lemma_er_call(rel: Rel, m: MirCrate, pol: Policy, b: Body, func: Operand, args: Seq<Operand>, dest: Place, tb: nat, fr: Frame, u: nat)
    ensures ser(ncall(rel, m, pol, b, func, args, dest, tb, fr, u), ncall(bare(), m, pol, b, func, args, dest, tb, fr, u)),
    decreases u, 1nat,
{
    hide(leaf_call); hide(is_leaf); hide(eval_ops); hide(eval_place); hide(callee_of); hide(ops_dead); hide(place_dead); hide(call_end);
    hide(ops_ub); hide(place_ub); hide(place_ty);
    if let (Some((j, g)), Some((vs, e1, _)), Some((PRes::At(l), e2))) = (callee_of(m, func), eval_ops(m, fr, args, args.len()), eval_place(fr, dest)) {
        if let Some(cb) = inst_body(m, j) {
            lemma_er_body(rel, m, pol, j, cb, vs, fr, u);
            lemma_er_end(l, tb, e1, e2, nbody(rel, m, pol, j, cb, vs, fr, u), nbody(bare(), m, pol, j, cb, vs, fr, u));
        }
    }
}

proof fn lemma_er_drop(rel: Rel, m: MirCrate, pol: Policy, b: Body, place: Place, tb: nat, fr: Frame, u: nat)
    ensures ser(ndrop(rel, m, pol, b, place, tb, fr, u), ndrop(bare(), m, pol, b, place, tb, fr, u)),
    decreases u, 1nat,
{
    hide(eval_place); hide(place_dead); hide(place_ub); hide(place_ty); hide(vec_flat);
    if let (Some(ty), Some((PRes::At(l), e))) = (place_ty(m, b, place), eval_place(fr, place)) { if let Some(d) = drop_row(m, ty) { if let Some((j, gb)) = glue_of(m, d.glue) {
        let vs = seq![Val::Mut(l)];
        lemma_er_body(rel, m, pol, j, gb, vs, fr, u);
        if let (Some((_, _, x)), Some((_, _, y))) = (nbody(rel, m, pol, j, gb, vs, fr, u), nbody(bare(), m, pol, j, gb, vs, fr, u)) {
            lemma_leak_add(e, x);
            lemma_leak_add(e, y);
        }
    } } }
}

proof fn lemma_er_term(rel: Rel, m: MirCrate, pol: Policy, b: Body, t: TerminatorKind, fr: Frame, u: nat)
    ensures ser(nterm(rel, m, pol, b, t, fr, u), nterm(bare(), m, pol, b, t, fr, u)),
    decreases u, 2nat,
{
    hide(switch_step); hide(assert_step); hide(op_ub); hide(op_dead);
    match t {
        TerminatorKind::Call { func, args, destination, target: Some(tb), .. } => lemma_er_call(rel, m, pol, b, func, args@, destination, tb as nat, fr, u),
        TerminatorKind::Drop { place, target, .. } => lemma_er_drop(rel, m, pol, b, place, target as nat, fr, u),
        _ => {},
    }
}

proof fn lemma_er_block(rel: Rel, m: MirCrate, pol: Policy, b: Body, bb: nat, fr: Frame, u: nat)
    ensures match (nblock(rel, m, pol, b, bb, fr, u), nblock(bare(), m, pol, b, bb, fr, u)) {
        (Some((f, e)), Some((h, d))) => f == h && eqk(e, d), (None, None) => true, _ => false },
    decreases u, 3nat,
{
    if u > 0 && bb < b.blocks@.len() {
        let blk = b.blocks@[bb as int];
        if let Some((f1, e1)) = nstmts(m, b, fr, blk.statements@, blk.statements@.len()) {
            let tk = blk.terminator.kind;
            lemma_er_term(rel, m, pol, b, tk, f1, u);
            if let (Some((n, f2, x)), Some((_, _, y))) = (nterm(rel, m, pol, b, tk, f1, u), nterm(bare(), m, pol, b, tk, f1, u)) {
                lemma_leak_add(e1, x);
                lemma_leak_add(e1, y);
                if let Some(t) = n {
                    lemma_er_block(rel, m, pol, b, t, f2, (u - 1) as nat);
                    if let (Some((_, p)), Some((_, q))) = (nblock(rel, m, pol, b, t, f2, (u - 1) as nat), nblock(bare(), m, pol, b, t, f2, (u - 1) as nat)) { lemma_eqk3(e1, x, y, p, q); }
                }
            }
        }
    }
}

/// A run with its releases and the plain run complete together, in one frame, and show the same.
pub proof fn lemma_er_run(rel: Rel, m: MirCrate, pol: Policy, i: nat, fr: Frame, u: nat)
    ensures match (nrun(rel, m, pol, i, fr, u), nrun(bare(), m, pol, i, fr, u)) {
        (Some((f, e)), Some((h, d))) => f == h && eqk(e, d), (None, None) => true, _ => false },
    decreases u, 4nat,
{
    if let Some(b) = inst_body(m, i) { lemma_er_block(rel, m, pol, b, 0, fr, u); }
}

/// **What an attacker sees**: two plain runs of a certified labelling from frames that agree show the same, unless the traces
/// with the releases first differ at one.
pub proof fn theorem_leak(m: MirCrate, pol: Policy, rel: Rel, ct: Cert, c: int, g: Sg, f1: Frame, f2: Frame, u: nat, v: nat)
    requires
        cert_ok(m, cpol(pol), rel, ct), 0 <= c < ct.insts@.len(), g.locals == ct.insts@[c].lab@, agree(ct.t@, g, f1, f2),
        nrun(bare(), m, pol, ct.insts@[c].f as nat, f1, u) is Some, nrun(bare(), m, pol, ct.insts@[c].f as nat, f2, v) is Some,
    ensures ({
        let i = ct.insts@[c].f as nat;
        leak(nrun(bare(), m, pol, i, f1, u)->Some_0.1) == leak(nrun(bare(), m, pol, i, f2, v)->Some_0.1)
            || (nrun(rel, m, pol, i, f1, u) matches Some((_, e1)) && nrun(rel, m, pol, i, f2, v) matches Some((_, e2)) && diverge(e1, e2))
    }),
{
    let i = ct.insts@[c].f as nat;
    theorem_ni(m, pol, rel, ct);
    assert(ni_at(m, pol, rel, ct, c, g, f1, f2, u, v));
    lemma_er_run(rel, m, pol, i, f1, u);
    lemma_er_run(rel, m, pol, i, f2, v);
}

} // verus!

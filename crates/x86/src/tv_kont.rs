//! MIR runs that wait on a call (docs/x86/design.md §8): the frames whose calls have not returned, and what is left to run after
//! each. A segment ends at a call to another row; the callee's own row says what the machine does until its return, and the run goes on
//! from there. The bodies between the row's and the call are those `tv_mt` unfolded in place, so there may be several frames.
use crate::tv_mir::*;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctcore::sem::Event;
use ctcore::sem::Frame;
use ctmir::mir::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem::{inst_body, mir_run, run_block, CallPolicy, Out};
use vstd::prelude::*;

verus! {

/// A frame that waits: instance `j`'s body made the call at the end of block `bb` in the frame `f`, and goes on at block `to`.
pub struct KF { pub j: usize, pub bb: usize, pub f: SF, pub to: usize }

/// The row's machine code calls instance `j`, entered in the frame `cf`, for the last frame of `ks`; the first is the row's own.
pub struct CL { pub ks: Vec<KF>, pub j: usize, pub cf: SF }

/// The value of a waiting frame.
pub ghost struct KV { pub b: Body, pub tk: TerminatorKind, pub to: nat, pub f: Frame }

pub open spec fn kf_ok(m: MirCrate, k: KF) -> bool { inst_body(m, k.j as nat) matches Some(b) && k.bb < b.blocks@.len() }

pub open spec fn kv(m: MirCrate, ns: Seq<Node>, q: Rho, k: KF) -> KV {
    let b = inst_body(m, k.j as nat)->Some_0;
    KV { b, tk: b.blocks@[k.bb as int].terminator.kind, to: k.to as nat, f: sframe(ns, q, k.f) }
}

pub open spec fn kvs(m: MirCrate, ns: Seq<Node>, q: Rho, ks: Seq<KF>) -> Seq<KV> { Seq::new(ks.len(), |i: int| kv(m, ns, q, ks[i])) }

pub open spec fn ks_in(ns: Seq<Node>, ks: Seq<KF>) -> bool { forall|i: int| 0 <= i < ks.len() ==> sf_in(ns, (#[trigger] ks[i]).f) }

pub open spec fn cl_in(ns: Seq<Node>, c: CL) -> bool { ks_in(ns, c.ks@) && sf_in(ns, c.cf) }

/// What a run with fuel `n` may weigh: more than two of less fuel together.
pub open spec fn pw(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 3 * pw((n - 1) as nat) }
}

pub proof fn lemma_pw(a: nat, b: nat)
    ensures pw(a) >= 1, a <= b ==> pw(a) <= pw(b), a < b ==> 3 * pw(a) <= pw(b), pw(a) < pw(b) ==> a < b,
    decreases a + b,
{
    if a > 0 { lemma_pw((a - 1) as nat, b); }
    if b > 0 { lemma_pw(a, (b - 1) as nat); }
    if a > b { lemma_pw(b, (a - 1) as nat); }
}

/// The callee returned in `g` to `k`, whose body then runs, with `n` fuel, to its own return in `g2`, the events `t`.
pub open spec fn popped(m: MirCrate, cp: CallPolicy, k: KV, g: Frame, n: nat, g2: Frame, t: Seq<Event>) -> bool {
    after_call(m, k.tk, k.f, g) matches Some((f2, e2)) && run_block(m, cp, k.b, k.to, f2, n) matches Out::Done(h, t2, _) && h == g2 && t == e2 + t2
}

/// Names a witness.
pub open spec fn mark(w: nat, t: Seq<Event>) -> bool { true }

/// The callee of the last frame of `ks` returned in `g`; every frame then runs on, and the first returns in `fr`: the events `tr`, the weight `w`.
pub open spec fn back(m: MirCrate, cp: CallPolicy, ks: Seq<KV>, g: Frame, w: nat, fr: Frame, tr: Seq<Event>) -> bool
    decreases ks.len(),
{
    if ks.len() == 0 { fr == g && tr == Seq::<Event>::empty() } else {
        exists|n: nat, w2: nat, g2: Frame, t: Seq<Event>, t2: Seq<Event>| pw(n) + w2 <= w && tr == t + t2
            && #[trigger] popped(m, cp, ks.last(), g, n, g2, t) && #[trigger] mark(w2, t2) && back(m, cp, ks.drop_last(), g2, w2, fr, t2)
    }
}

/// Body `b` returns from block `bb`, entered in `f` with `n` fuel, in `g`: the events `t`.
pub open spec fn ran(m: MirCrate, cp: CallPolicy, b: Body, bb: nat, f: Frame, n: nat, g: Frame, t: Seq<Event>) -> bool {
    run_block(m, cp, b, bb, f, n) matches Out::Done(h, t2, _) && h == g && t == t2
}

pub open spec fn mrun(m: MirCrate, cp: CallPolicy, j: nat, f: Frame, n: nat, g: Frame, t: Seq<Event>) -> bool {
    mir_run(m, cp, j, f, n) matches Out::Done(h, t2, _) && h == g && t == t2
}

/// Instance `j` runs from `cf` and returns to the last of `ks`: the events `tr`, all of it.
pub open spec fn calls(m: MirCrate, cp: CallPolicy, ks: Seq<KV>, j: nat, cf: Frame, w: nat, fr: Frame, tr: Seq<Event>) -> bool {
    exists|n: nat, w2: nat, g: Frame, t: Seq<Event>, t2: Seq<Event>| pw(n) + w2 <= w && tr == t + t2
        && #[trigger] mrun(m, cp, j, cf, n, g, t) && #[trigger] mark(w2, t2) && back(m, cp, ks, g, w2, fr, t2)
}

/// The last frame runs, and then the others.
proof fn lemma_back_on(m: MirCrate, cp: CallPolicy, all: Seq<KV>, g: Frame, n: nat, g2: Frame, t: Seq<Event>, w2: nat, fr: Frame, t2: Seq<Event>, w: nat, tr: Seq<Event>)
    requires all.len() > 0, popped(m, cp, all.last(), g, n, g2, t), back(m, cp, all.drop_last(), g2, w2, fr, t2), pw(n) + w2 <= w, tr == t + t2,
    ensures back(m, cp, all, g, w, fr, tr),
{
    assert(mark(w2, t2));
}

/// How the last of the frames ran, and what the others had left.
proof fn lemma_back_last(m: MirCrate, cp: CallPolicy, ks: Seq<KV>, g: Frame, w: nat, h: Frame, tr: Seq<Event>) -> (r: (nat, nat, Frame, Seq<Event>, Seq<Event>))
    requires back(m, cp, ks, g, w, h, tr), ks.len() > 0,
    ensures popped(m, cp, ks.last(), g, r.0, r.2, r.3), back(m, cp, ks.drop_last(), r.2, r.1, h, r.4), pw(r.0) + r.1 <= w, tr == r.3 + r.4,
{
    choose|n1: nat, w2: nat, g2: Frame, t1: Seq<Event>, t2: Seq<Event>| pw(n1) + w2 <= w && tr == t1 + t2
        && #[trigger] popped(m, cp, ks.last(), g, n1, g2, t1) && #[trigger] mark(w2, t2) && back(m, cp, ks.drop_last(), g2, w2, h, t2)
}

/// One more frame under the others.
pub proof fn lemma_back_under(m: MirCrate, cp: CallPolicy, c: KV, ks: Seq<KV>, g: Frame, w: nat, h: Frame, tr: Seq<Event>, n: nat, fr: Frame, t: Seq<Event>)
    requires back(m, cp, ks, g, w, h, tr), popped(m, cp, c, h, n, fr, t),
    ensures back(m, cp, seq![c] + ks, g, w + pw(n), fr, tr + t),
    decreases ks.len(),
{
    let all = seq![c] + ks;
    if ks.len() == 0 {
        let e = Seq::<Event>::empty();
        assert(all.last() == c && all.drop_last() =~= Seq::<KV>::empty());
        assert(back(m, cp, all.drop_last(), fr, 0, fr, e));
        assert(g == h && tr =~= e) by { reveal_with_fuel(back, 1); }
        assert(tr + t =~= t + e);
        lemma_back_on(m, cp, all, g, n, fr, t, 0, fr, e, w + pw(n), tr + t);
    } else {
        let (n1, w2, g2, t1, t2) = lemma_back_last(m, cp, ks, g, w, h, tr);
        lemma_back_under(m, cp, c, ks.drop_last(), g2, w2, h, t2, n, fr, t);
        assert(all.last() == ks.last() && all.drop_last() =~= seq![c] + ks.drop_last());
        assert(tr + t =~= t1 + (t2 + t));
        lemma_back_on(m, cp, all, g, n1, g2, t1, w2 + pw(n), fr, t2 + t, w + pw(n), tr + t);
    }
}

/// The caller `c` of a body that waits on a call waits too.
#[verifier::spinoff_prover]
pub proof fn lemma_calls_under(m: MirCrate, cp: CallPolicy, c: KV, ks: Seq<KV>, j: nat, cf: Frame, w: nat, h: Frame, tr: Seq<Event>, n: nat, fr: Frame, t: Seq<Event>)
    requires calls(m, cp, ks, j, cf, w, h, tr), popped(m, cp, c, h, n, fr, t),
    ensures calls(m, cp, seq![c] + ks, j, cf, w + pw(n), fr, tr + t),
{
    let (n1, w2, g, t1, t2) = choose|n1: nat, w2: nat, g: Frame, t1: Seq<Event>, t2: Seq<Event>| pw(n1) + w2 <= w && tr == t1 + t2
        && #[trigger] mrun(m, cp, j, cf, n1, g, t1) && #[trigger] mark(w2, t2) && back(m, cp, ks, g, w2, h, t2);
    lemma_back_under(m, cp, c, ks, g, w2, h, t2, n, fr, t);
    let (w3, t3) = ((w2 + pw(n)) as nat, t2 + t);
    assert(back(m, cp, seq![c] + ks, g, w3, fr, t3) && mark(w3, t3));
    assert(tr + t =~= t1 + t3);
    assert(pw(n1) + w3 <= w + pw(n));
}

/// The call at the end of a block that has `f` fuel.
pub proof fn lemma_calls_one(m: MirCrate, cp: CallPolicy, c: KV, j: nat, cf: Frame, f: nat, g: Frame, t: Seq<Event>, fr: Frame, t2: Seq<Event>)
    requires f > 0, mrun(m, cp, j, cf, (f - 1) as nat, g, t), popped(m, cp, c, g, (f - 1) as nat, fr, t2),
    ensures calls(m, cp, seq![c], j, cf, (pw(f) - 1) as nat, fr, t + t2), pw(f) >= 1,
{
    let n = (f - 1) as nat;
    lemma_pw(n, f);
    let e = Seq::<KV>::empty();
    assert(back(m, cp, e, g, 0, g, Seq::<Event>::empty()));
    lemma_back_under(m, cp, c, e, g, 0, g, Seq::<Event>::empty(), n, fr, t2);
    assert(seq![c] + e =~= seq![c]);
    assert(Seq::<Event>::empty() + t2 =~= t2);
    assert(back(m, cp, seq![c], g, pw(n), fr, t2) && mark(pw(n), t2));
}

/// The first of the frames `c`, `ks` runs last.
pub proof fn lemma_back_split(m: MirCrate, cp: CallPolicy, c: KV, ks: Seq<KV>, g: Frame, w: nat, fr: Frame, tr: Seq<Event>) -> (r: (nat, Frame, Seq<Event>, nat, Seq<Event>))
    requires back(m, cp, seq![c] + ks, g, w, fr, tr),
    ensures back(m, cp, ks, g, r.0, r.1, r.2), popped(m, cp, c, r.1, r.3, fr, r.4), r.0 + pw(r.3) <= w, tr == r.2 + r.4,
    decreases ks.len(),
{
    let all = seq![c] + ks;
    let (n1, w2, g2, t1, t2) = choose|n1: nat, w2: nat, g2: Frame, t1: Seq<Event>, t2: Seq<Event>| pw(n1) + w2 <= w && tr == t1 + t2
        && #[trigger] popped(m, cp, all.last(), g, n1, g2, t1) && #[trigger] mark(w2, t2) && back(m, cp, all.drop_last(), g2, w2, fr, t2);
    if ks.len() == 0 {
        assert(all.last() == c && all.drop_last() =~= Seq::<KV>::empty());
        assert(tr =~= t2 + t1 && tr =~= t1);
        (0, g, Seq::<Event>::empty(), n1, t1)
    } else {
        assert(all.last() == ks.last() && all.drop_last() =~= seq![c] + ks.drop_last());
        let (w3, h, r1, n, r2) = lemma_back_split(m, cp, c, ks.drop_last(), g2, w2, fr, t2);
        assert(mark(w3, r1) && popped(m, cp, ks.last(), g, n1, g2, t1));
        assert(back(m, cp, ks, g, pw(n1) + w3, h, t1 + r1));
        assert(tr =~= (t1 + r1) + r2);
        (pw(n1) + w3, h, t1 + r1, n, r2)
    }
}

pub proof fn lemma_calls_up(m: MirCrate, cp: CallPolicy, ks: Seq<KV>, j: nat, cf: Frame, w: nat, w2: nat, fr: Frame, tr: Seq<Event>)
    requires calls(m, cp, ks, j, cf, w, fr, tr), w <= w2,
    ensures calls(m, cp, ks, j, cf, w2, fr, tr),
{
    let (n1, w3, g, t1, t2) = choose|n1: nat, w2: nat, g: Frame, t1: Seq<Event>, t2: Seq<Event>| pw(n1) + w2 <= w && tr == t1 + t2
        && #[trigger] mrun(m, cp, j, cf, n1, g, t1) && #[trigger] mark(w2, t2) && back(m, cp, ks, g, w2, fr, t2);
    assert(mrun(m, cp, j, cf, n1, g, t1) && mark(w3, t2) && pw(n1) + w3 <= w2);
}

pub proof fn lemma_kvs_ext(m: MirCrate, a: Arena, b: Arena, ks: Seq<KF>)
    requires ext(a, b), ks_in(a.ns@, ks),
    ensures ks_in(b.ns@, ks), forall|q: Rho| #[trigger] kvs(m, b.ns@, q, ks) == kvs(m, a.ns@, q, ks),
{
    assert forall|i: int| 0 <= i < ks.len() implies sf_in(b.ns@, (#[trigger] ks[i]).f) by { lemma_sframe_ext(a, b, ks[i].f); }
    assert forall|q: Rho| #[trigger] kvs(m, b.ns@, q, ks) == kvs(m, a.ns@, q, ks) by {
        assert forall|i: int| 0 <= i < ks.len() implies kv(m, b.ns@, q, #[trigger] ks[i]) == kv(m, a.ns@, q, ks[i]) by { lemma_sframe_ext(a, b, ks[i].f); }
        assert(kvs(m, b.ns@, q, ks) =~= kvs(m, a.ns@, q, ks));
    }
}

/// A copy, with one more frame in front if `under` has one.
pub fn cl_clone(c: &CL, under: Option<KF>) -> (r: CL)
    ensures
        r.j == c.j, r.ks@.len() == c.ks@.len() + (if under is Some { 1int } else { 0 }),
        forall|m: MirCrate, ns: Seq<Node>, q: Rho| #[trigger] kvs(m, ns, q, r.ks@) == (match under { Some(u) => seq![kv(m, ns, q, u)], None => seq![] }) + kvs(m, ns, q, c.ks@),
        forall|ns: Seq<Node>, q: Rho| #[trigger] sframe(ns, q, r.cf) == sframe(ns, q, c.cf),
        forall|ns: Seq<Node>| cl_in(ns, *c) && (under matches Some(u) ==> sf_in(ns, u.f)) ==> #[trigger] cl_in(ns, r),
{
    let ghost un = under;
    let mut ks: Vec<KF> = Vec::new();
    let ghost d: int = if under is Some { 1 } else { 0 };
    if let Some(u) = under { ks.push(u); }
    let mut k: usize = 0;
    while k < c.ks.len()
        invariant
            k <= c.ks@.len(), ks@.len() == k + d, d == (if un is Some { 1int } else { 0 }), un matches Some(u) ==> ks@[0] == u,
            forall|i: int, m: MirCrate, ns: Seq<Node>, q: Rho| #![trigger kv(m, ns, q, ks@[i + d])] 0 <= i < k ==> kv(m, ns, q, ks@[i + d]) == kv(m, ns, q, c.ks@[i]),
            forall|i: int, ns: Seq<Node>| 0 <= i < k && sf_in(ns, c.ks@[i].f) ==> #[trigger] sf_in(ns, ks@[i + d].f),
        decreases c.ks@.len() - k,
    {
        let x = &c.ks[k];
        let f = crate::tv_mt::sf_clone(&x.f);
        let y = KF { j: x.j, bb: x.bb, f, to: x.to };
        let ghost k0 = ks@;
        ks.push(y);
        proof {
            assert forall|i: int, m: MirCrate, ns: Seq<Node>, q: Rho| #![trigger kv(m, ns, q, ks@[i + d])] 0 <= i < k + 1 implies kv(m, ns, q, ks@[i + d]) == kv(m, ns, q, c.ks@[i]) by {
                if i < k { assert(ks@[i + d] == k0[i + d]); } else { assert(sframe(ns, q, f) == sframe(ns, q, x.f)); }
            }
            assert forall|i: int, ns: Seq<Node>| 0 <= i < k + 1 && sf_in(ns, c.ks@[i].f) implies #[trigger] sf_in(ns, ks@[i + d].f) by {
                if i < k { assert(ks@[i + d] == k0[i + d]); }
            }
        }
        k += 1;
    }
    let cf = crate::tv_mt::sf_clone(&c.cf);
    let r = CL { ks, j: c.j, cf };
    proof {
        assert forall|m: MirCrate, ns: Seq<Node>, q: Rho| #[trigger] kvs(m, ns, q, r.ks@) == (match un { Some(u) => seq![kv(m, ns, q, u)], None => seq![] }) + kvs(m, ns, q, c.ks@) by {
            assert forall|i: int| 0 <= i < c.ks@.len() implies kv(m, ns, q, ks@[i + d]) == kv(m, ns, q, #[trigger] c.ks@[i]) by {}
            assert(kvs(m, ns, q, r.ks@) =~= (match un { Some(u) => seq![kv(m, ns, q, u)], None => seq![] }) + kvs(m, ns, q, c.ks@));
        }
        assert forall|ns: Seq<Node>| cl_in(ns, *c) && (un matches Some(u) ==> sf_in(ns, u.f)) implies #[trigger] cl_in(ns, r) by {
            assert forall|i: int| 0 <= i < r.ks@.len() implies sf_in(ns, (#[trigger] r.ks@[i]).f) by {
                if i >= d { assert(sf_in(ns, c.ks@[i - d].f)); assert(sf_in(ns, ks@[(i - d) + d].f)); }
            }
        }
    }
    r
}

} // verus!

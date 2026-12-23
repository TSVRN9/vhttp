//! **A call unfolded in place, on terms** (docs/x86/calls.md §2.3, stage E4): `Call` of a function with a body has the claim of a terminator (`ef_way::term_goes`), given that of its
//! operands and its destination (`site_goes`). The new locals lie in the first stretches that are free (`put_many`), so the call has one end under every environment to come.
#[cfg(verus_keep_ghost)]
use crate::ef_begin::MOST;
use crate::ef_callee::*;
use crate::ef_end::*;
#[cfg(verus_keep_ghost)]
use crate::ef_frame::*;
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
#[cfg(verus_keep_ghost)]
use crate::ef_life::*;
#[cfg(verus_keep_ghost)]
use crate::ef_past::*;
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_state::*;
use crate::ef_term::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::*;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
use crate::tv_term::*;
use ctmir::mir::{Operand, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::mir::{Body, GenericArgs, MirCrate, Place, TerminatorKind};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::{oper, opers, place};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_idem::{fit, lemma_opers, tidy};
use ctmir::sem_eff_idem::x_tidy;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_jump::{lemma_call_same, lemma_call_term, lemma_locals_new};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::leaf_of;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{call, new_locals, panics, stop, target_of, term, Tgt};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::Cx as Dump;
#[cfg(verus_keep_ghost)]
use ctmir::sem_heap::BShape;
use vstd::prelude::*;

verus! {

// ---- the operands ----

/// What the first `n` operands `ds` come to from `p`, as `ef_end::oper_at` says it of one.
pub open spec fn opers_at(w: Side, bd: Body, ds: Seq<Operand>, n: nat, n1: Seq<Node>, f1: Seq<Fact>, st: SSt, svs: Seq<SV>, b: Bk, v: Vw, p: Pt, ch1: Ch, o: Result<Seq<EV>, Er>) -> bool {
    &&& ch_le(p.ch, ch1) && forall|e: EEnv| #[trigger] under(w, e, ch1) ==> opers(w.m, e, bd, p.c.mem, p.c.stk.last(), ds, n) == o
    &&& match o { Ok(xs) => facts_ok(n1, b.q, f1) && mir_ok(n1, st, b, v, Pt { ch: ch1, ..p }) && svs_ok(v, n1, b.q, svs, xs), Err(r) => r is Ub }
}

/// **The first operands on terms.**
#[verifier::opaque]
pub open spec fn opers_goes(w: Side, bd: Body, ds: Seq<Operand>, n: nat, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, svs: Seq<SV>) -> bool {
    forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) ==> exists|ch1: Ch, o: Result<Seq<EV>, Er>| #[trigger] opers_at(w, bd, ds, n, n1, f1, st, svs, b, v, p, ch1, o)
}

pub proof fn lemma_opers_none(w: Side, bd: Body, ds: Seq<Operand>, n0: Seq<Node>, f0: Seq<Fact>, st: SSt)
    ensures opers_goes(w, bd, ds, 0, n0, f0, st, n0, f0, seq![]),
{
    hide(mir_ok);
    reveal(opers_goes);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) implies exists|ch1: Ch, o: Result<Seq<EV>, Er>|
        #[trigger] opers_at(w, bd, ds, 0, n0, f0, st, seq![], b, v, p, ch1, o) by {
        lemma_ch_refl(p.ch);
        assert(opers_at(w, bd, ds, 0, n0, f0, st, seq![], b, v, p, p.ch, Ok(seq![])));
    }
}

proof fn lemma_svs_push(v: Vw, ns: Seq<Node>, q: Rho, svs: Seq<SV>, xs: Seq<EV>, sv: SV, x: EV)
    requires svs_ok(v, ns, q, svs, xs), sv_ok(v, ns, q, sv, x),
    ensures svs_ok(v, ns, q, svs.push(sv), xs.push(x)),
{
    hide(sv_ok);
    assert forall|i: int| 0 <= i < svs.len() + 1 implies sv_ok(v, ns, q, #[trigger] svs.push(sv)[i], xs.push(x)[i]) by { if i < svs.len() { assert(sv_ok(v, ns, q, svs[i], xs[i])); } }
}

/// **One operand more.**
pub proof fn lemma_opers_more(w: Side, bd: Body, ds: Seq<Operand>, n: nat, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, a1: Arena, f1: Seq<Fact>, svs: Seq<SV>, a2: Arena, f2: Seq<Fact>, sv: SV)
    requires n < ds.len(), ext(a1, a2), svs_in(a1.ns@, svs), opers_goes(w, bd, ds, n, n0, f0, st, a1.ns@, f1, svs), oper_goes(w, bd, ds[n as int], a1.ns@, f1, st, a2.ns@, f2, sv),
    ensures opers_goes(w, bd, ds, n + 1, n0, f0, st, a2.ns@, f2, svs.push(sv)),
{
    hide(mir_ok);
    reveal(opers_goes);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) implies exists|ch1: Ch, o: Result<Seq<EV>, Er>|
        #[trigger] opers_at(w, bd, ds, n + 1, a2.ns@, f2, st, svs.push(sv), b, v, p, ch1, o) by {
        let (ch1, o) = choose|ch1: Ch, o: Result<Seq<EV>, Er>| #[trigger] opers_at(w, bd, ds, n, a1.ns@, f1, st, svs, b, v, p, ch1, o);
        lemma_oper_after(w, bd, ds, n, st, a1, f1, svs, a2, f2, sv, b, v, p, ch1, o);
    }
}

proof fn lemma_oper_after(w: Side, bd: Body, ds: Seq<Operand>, n: nat, st: SSt, a1: Arena, f1: Seq<Fact>, svs: Seq<SV>, a2: Arena, f2: Seq<Fact>, sv: SV, b: Bk, v: Vw, p: Pt, ch1: Ch, o: Result<Seq<EV>, Er>)
    requires
        n < ds.len(), ext(a1, a2), svs_in(a1.ns@, svs), opers_at(w, bd, ds, n, a1.ns@, f1, st, svs, b, v, p, ch1, o), oper_goes(w, bd, ds[n as int], a1.ns@, f1, st, a2.ns@, f2, sv),
    ensures exists|c: Ch, r: Result<Seq<EV>, Er>| #[trigger] opers_at(w, bd, ds, n + 1, a2.ns@, f2, st, svs.push(sv), b, v, p, c, r),
{
    hide(mir_ok);
    hide(oper);
    hide(cks_ok);
    hide(svs_ok);
    let fr = p.c.stk.last();
    match o {
        Ok(xs) => {
            let p1 = Pt { ch: ch1, ..p };
            reveal(oper_goes);
            let (ch2, r) = choose|c: Ch, r: Result<EV, Er>| #[trigger] oper_at(w, bd, ds[n as int], a2.ns@, f2, st, sv, b, v, p1, c, r);
            lemma_ch_trans(p.ch, ch1, ch2);
            let o2 = match r { Ok(x) => Ok(xs.push(x)), Err(z) => Err(z) };
            assert forall|e: EEnv| #[trigger] under(w, e, ch2) implies opers(w.m, e, bd, p.c.mem, fr, ds, n + 1) == o2 by { lemma_under(w, e, ch1, ch2); }
            if let Ok(x) = r {
                lemma_svs_ext(a1, a2, svs);
                assert(svs_ok(v, a2.ns@, b.q, svs, xs));
                lemma_svs_push(v, a2.ns@, b.q, svs, xs, sv, x);
            }
            assert(opers_at(w, bd, ds, n + 1, a2.ns@, f2, st, svs.push(sv), b, v, p, ch2, o2));
        },
        Err(z) => {
            assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies opers(w.m, e, bd, p.c.mem, fr, ds, n + 1) == o by {}
            assert(opers_at(w, bd, ds, n + 1, a2.ns@, f2, st, svs.push(sv), b, v, p, ch1, o));
        },
    }
}

/// What the place `d` comes to from `p`.
pub open spec fn place_at(w: Side, bd: Body, d: Place, n1: Seq<Node>, f1: Seq<Fact>, st: SSt, pl: SPl, b: Bk, v: Vw, p: Pt, ch1: Ch, o: Result<Pl, Er>) -> bool {
    &&& ch_le(p.ch, ch1) && forall|e: EEnv| #[trigger] under(w, e, ch1) ==> place(w.m, e, bd, p.c.mem, p.c.stk.last(), d) == o
    &&& match o { Ok(x) => facts_ok(n1, b.q, f1) && mir_ok(n1, st, b, v, Pt { ch: ch1, ..p }) && pl_ok(v, n1, b.q, pl, x), Err(r) => r is Ub }
}

/// **A place on terms** (E3 is to give it).
#[verifier::opaque]
pub open spec fn place_goes(w: Side, bd: Body, d: Place, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, pl: SPl) -> bool {
    forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) ==> exists|ch1: Ch, o: Result<Pl, Er>| #[trigger] place_at(w, bd, d, n1, f1, st, pl, b, v, p, ch1, o)
}

/// What a call reads: its arguments and its destination.
pub open spec fn site(w: Side, bd: Body, ds: Seq<Operand>, d: Place, p: Pt, e: EEnv) -> Result<(Seq<EV>, Pl), Er> {
    match (opers(w.m, e, bd, p.c.mem, p.c.stk.last(), ds, ds.len()), place(w.m, e, bd, p.c.mem, p.c.stk.last(), d)) { (Err(r), _) => Err(r), (_, Err(r)) => Err(r), (Ok(xs), Ok(x)) => Ok((xs, x)) }
}

pub open spec fn site_at(w: Side, bd: Body, ds: Seq<Operand>, d: Place, n1: Seq<Node>, f1: Seq<Fact>, st: SSt, svs: Seq<SV>, pl: SPl, b: Bk, v: Vw, p: Pt, ch1: Ch, o: Result<(Seq<EV>, Pl), Er>) -> bool {
    &&& ch_le(p.ch, ch1) && forall|e: EEnv| #[trigger] under(w, e, ch1) ==> site(w, bd, ds, d, p, e) == o
    &&& match o { Ok((xs, x)) => facts_ok(n1, b.q, f1) && mir_ok(n1, st, b, v, Pt { ch: ch1, ..p }) && svs_ok(v, n1, b.q, svs, xs) && pl_ok(v, n1, b.q, pl, x), Err(r) => r is Ub }
}

/// **All that a call reads, on terms.**
#[verifier::opaque]
pub open spec fn site_goes(w: Side, bd: Body, ds: Seq<Operand>, d: Place, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, svs: Seq<SV>, pl: SPl) -> bool {
    forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) ==> exists|ch1: Ch, o: Result<(Seq<EV>, Pl), Er>| #[trigger] site_at(w, bd, ds, d, n1, f1, st, svs, pl, b, v, p, ch1, o)
}

pub proof fn lemma_site(w: Side, bd: Body, ds: Seq<Operand>, d: Place, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, a1: Arena, f1: Seq<Fact>, svs: Seq<SV>, a2: Arena, f2: Seq<Fact>, pl: SPl)
    requires ext(a1, a2), svs_in(a1.ns@, svs), opers_goes(w, bd, ds, ds.len(), n0, f0, st, a1.ns@, f1, svs), place_goes(w, bd, d, a1.ns@, f1, st, a2.ns@, f2, pl),
    ensures site_goes(w, bd, ds, d, n0, f0, st, a2.ns@, f2, svs, pl),
{
    hide(mir_ok);
    reveal(site_goes);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) implies exists|ch1: Ch, o: Result<(Seq<EV>, Pl), Er>|
        #[trigger] site_at(w, bd, ds, d, a2.ns@, f2, st, svs, pl, b, v, p, ch1, o) by {
        reveal(opers_goes);
        let (ch1, o) = choose|ch1: Ch, o: Result<Seq<EV>, Er>| #[trigger] opers_at(w, bd, ds, ds.len(), a1.ns@, f1, st, svs, b, v, p, ch1, o);
        lemma_place_after(w, bd, ds, d, st, a1, f1, svs, a2, f2, pl, b, v, p, ch1, o);
    }
}

proof fn lemma_place_after(w: Side, bd: Body, ds: Seq<Operand>, d: Place, st: SSt, a1: Arena, f1: Seq<Fact>, svs: Seq<SV>, a2: Arena, f2: Seq<Fact>, pl: SPl, b: Bk, v: Vw, p: Pt, ch1: Ch, o: Result<Seq<EV>, Er>)
    requires ext(a1, a2), svs_in(a1.ns@, svs), opers_at(w, bd, ds, ds.len(), a1.ns@, f1, st, svs, b, v, p, ch1, o), place_goes(w, bd, d, a1.ns@, f1, st, a2.ns@, f2, pl),
    ensures exists|c: Ch, r: Result<(Seq<EV>, Pl), Er>| #[trigger] site_at(w, bd, ds, d, a2.ns@, f2, st, svs, pl, b, v, p, c, r),
{
    hide(mir_ok);
    hide(opers);
    hide(place);
    hide(svs_ok);
    match o {
        Ok(xs) => {
            let p1 = Pt { ch: ch1, ..p };
            reveal(place_goes);
            let (ch2, r) = choose|c: Ch, r: Result<Pl, Er>| #[trigger] place_at(w, bd, d, a2.ns@, f2, st, pl, b, v, p1, c, r);
            lemma_ch_trans(p.ch, ch1, ch2);
            let o2 = match r { Ok(x) => Ok((xs, x)), Err(z) => Err(z) };
            assert forall|e: EEnv| #[trigger] under(w, e, ch2) implies site(w, bd, ds, d, p, e) == o2 by { lemma_under(w, e, ch1, ch2); }
            lemma_svs_ext(a1, a2, svs);
            assert(site_at(w, bd, ds, d, a2.ns@, f2, st, svs, pl, b, v, p, ch2, o2));
        },
        Err(z) => {
            let o2 = Err::<(Seq<EV>, Pl), Er>(z);
            assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies site(w, bd, ds, d, p, e) == o2 by {}
            assert(site_at(w, bd, ds, d, a2.ns@, f2, st, svs, pl, b, v, p, ch1, o2));
        },
    }
}

// ---- how many locals ----

pub open spec fn count(fs: Seq<SFr>) -> nat
    decreases fs.len(),
{
    if fs.len() == 0 { 0 } else { count(fs.drop_last()) + fs.last().locs@.len() }
}

/// The locals of all activations: those of the ones below, and those that the symbolic state has.
proof fn lemma_count(lo: Seq<EFr>, fs: Seq<SFr>, stk: Seq<EFr>)
    requires stk.len() == lo.len() + fs.len(), stk.take(lo.len() as int) == lo, forall|i: int| 0 <= i < fs.len() ==> (#[trigger] fs[i]).locs@.len() == stk[lo.len() + i].locs.len(),
    ensures locs_of(stk).len() == locs_of(lo).len() + count(fs),
    decreases fs.len(),
{
    if fs.len() == 0 { assert(stk.take(lo.len() as int) =~= stk); } else {
        let (g, t) = (fs.drop_last(), stk.drop_last());
        assert(t.take(lo.len() as int) =~= stk.take(lo.len() as int));
        assert forall|i: int| 0 <= i < g.len() implies (#[trigger] g[i]).locs@.len() == t[lo.len() + i].locs.len() by { assert(fs[i].locs@.len() == stk[lo.len() + i].locs.len()); }
        lemma_count(lo, g, t);
        assert(fs[fs.len() - 1].locs@.len() == stk[lo.len() + (fs.len() - 1)].locs.len());
    }
}

/// The locals of the piece's activations are no more than `PER`.
fn few(st: &SSt) -> (r: bool)
    ensures r ==> count(st.frs@) <= PER,
{
    let mut n: usize = 0;
    let mut i: usize = 0;
    proof { assert(st.frs@.take(0) =~= seq![]); }
    while i < st.frs.len()
        invariant i <= st.frs@.len(), n == count(st.frs@.take(i as int)), n <= PER,
        decreases st.frs@.len() - i,
    {
        let k = st.frs[i].locs.len();
        if k > 0x1_0000 - n { return false; }
        n += k;
        proof { assert(st.frs@.take(i as int + 1).drop_last() =~= st.frs@.take(i as int)); }
        i += 1;
    }
    proof { assert(st.frs@.take(i as int) =~= st.frs@); }
    true
}

// ---- the call ----

/// The next `n` objects lie in the first stretches past the locals that there are.
pub open spec fn put_many(b: Bk, p: Pt, n: nat) -> Ch { Ch { ob: p.ch.ob + Seq::new(n, |i: int| Some(addr_in((b.f + locs_of(p.c.stk).len() + i) as nat, 0))), ..p.ch } }

/// `insts[j]` has the body `bd`, which a call runs.
pub open spec fn plain(m: MirCrate, j: nat, bd: Body) -> bool { j < m.insts@.len() && ({ let i = m.insts@[j as int]; (i.kind is Item || i.kind is Shim) && i.body == Some(bd) && leaf_of(i) is None && !panics(i) }) }

/// The body `bd` of `insts[t.j]`, which a call runs on the arguments that `cs` describes, and the state `r` after.
pub open spec fn runs_body(m: MirCrate, bd: Body, t: Tgt, dest: Option<Pl>, next: Option<nat>, ns: Seq<Node>, st: SSt, r: SSt, q: Rho, v: Vw, j: usize, cs: Seq<Vec<Ck>>, zs: Seq<usize>, sd: Option<SPl>, nx: Option<usize>) -> bool {
    &&& plain(m, t.j, bd)
    &&& locals_fit(m, bd) && sizes_of(m, bd, zs) && call_bytes(m, bd, t.vs) is Some && args_ok(v, ns, q, cs, call_bytes(m, bd, t.vs)->Some_0)
    &&& j == t.j && opt_nat(nx, next) && dest_ok(v, ns, q, sd, dest) && called(st, j, cs, zs, sd, nx, r) && count(r.frs@) <= PER
}

/// The call from `p` under the choices `ch1`: undefined, or `r` describes the configuration after.
pub open spec fn call_at(w: Side, t: Tgt, dest: Option<Pl>, next: Option<nat>, ns: Seq<Node>, r: SSt, b: Bk, p: Pt, ch1: Ch, o: St) -> bool {
    &&& ch_le(p.ch, ch1) && forall|e: EEnv| #[trigger] under(w, e, ch1) ==> call(w.m, e, p.c, p.c.mem, p.c.stk.last(), t, dest, next) == o
    &&& match o { St::Go(c1) => exists|v1: Vw| mir_ok(ns, r, b, v1, #[trigger] at_v(p, ch1, c1, v1)), St::Halt(z) => z == EOut::Stop(Er::Ub(Uk::Abi), p.c.io) }
}

pub open spec fn at_v(p: Pt, ch1: Ch, c1: Cfg, v1: Vw) -> Pt { Pt { ch: ch1, c: c1, ..p } }

/// Each at the start of a page.
pub open spec fn at0() -> spec_fn(nat) -> nat { |x: nat| 0nat }

/// Every environment to come places the new locals alike.
proof fn lemma_puts(w: Side, b: Bk, p: Pt, n: nat, e: EEnv)
    requires under(w, e, put_many(b, p, n)), p.ch.ob.len() == p.c.mem.objs.len(),
    ensures
        puts(e, p.c.mem.objs.len(), b.f + locs_of(p.c.stk).len(), at0(), n), !e.strict,
        forall|sh: Seq<BShape>, z: nat, al: nat| p.c.mem.objs.len() <= sh.len() < p.c.mem.objs.len() + n ==> #[trigger] (e.stack)(sh, z, al) == put_many(b, p, n).ob[sh.len() as int],
{
    let (ch, len, q) = (put_many(b, p, n), p.c.mem.objs.len(), b.f + locs_of(p.c.stk).len());
    let rr = at0();
    assert forall|sh: Seq<BShape>, z: nat, al: nat| len <= sh.len() < len + n implies #[trigger] (e.stack)(sh, z, al) == Some(addr_in((q + (sh.len() - len)) as nat, rr((sh.len() - len) as nat))) by {
        lemma_put_at(w, e, ch, sh.len() as int);
    }
}

/// So the call ends alike.
proof fn lemma_one_end(w: Side, b: Bk, p: Pt, bd: Body, t: Tgt, dest: Option<Pl>, next: Option<nat>, e: EEnv, e0: EEnv)
    requires
        ({ let ch = put_many(b, p, bd.locals@.len()); under(w, e, ch) && under(w, e0, ch) }), p.ch.ob.len() == p.c.mem.objs.len(), plain(w.m, t.j, bd), call_bytes(w.m, bd, t.vs) is Some,
    ensures ({
        let (c, args) = (p.c, call_bytes(w.m, bd, t.vs)->Some_0);
        &&& call(w.m, e, c, c.mem, c.stk.last(), t, dest, next) == call(w.m, e0, c, c.mem, c.stk.last(), t, dest, next)
        &&& call(w.m, e0, c, c.mem, c.stk.last(), t, dest, next) matches St::Go(c2) ==> (new_locals(w.m, e0, c.mem, bd, args, bd.locals@.len()) matches Ok((m1, _)) && c2.mem == m1) && c2.stk.len() == c.stk.len() + 1 && c2.stk.drop_last() == c.stk.update(c.stk.len() - 1, c.stk.last())
    }),
{
    hide(call);
    hide(new_locals);
    hide(leaf_of);
    hide(panics);
    hide(under);
    hide(puts);
    hide(put_many);
    hide(ctmir::sem_eff_run::params);
    hide(ctmir::sem_eff_run::param_bytes);
    let n = bd.locals@.len();
    lemma_puts(w, b, p, n, e);
    lemma_puts(w, b, p, n, e0);
    lemma_call_same(w.m, e0, e, p.c, p.c.stk.last(), t, dest, next, bd, call_bytes(w.m, bd, t.vs)->Some_0);
}

/// The memory with the new locals is a later one, in which all is where it was.
proof fn lemma_grown_more(m: MirCrate, e: EEnv, bd: Body, args: Seq<Seq<AB>>, b: Bk, x: Cx, mem2: Mem, n: nat)
    requires new_locals(m, e, x.v.mem, bd, args, n) matches Ok((m1, _)) && m1 == mem2, crate::ef_term::kept(x.v, more(x, mem2, n).v),
    ensures grown(b, x.v, more(x, mem2, n).v), mem2.objs.len() == x.v.mem.objs.len() + n, mem2.maps == x.v.mem.maps,
{
    lemma_locals_new(m, e, x.v.mem, bd, args, n);
    let (v, v2) = (x.v, more(x, mem2, n).v);
    assert(older(v.mem, mem2)) by {
        reveal(older);
        assert(v.mem.log =~= mem2.log.take(v.mem.log.len() as int));
        assert(v.mem.maps =~= mem2.maps.take(v.mem.maps.len() as int));
        assert forall|k: int| 0 <= k < v.mem.objs.len() implies aged(#[trigger] v.mem.objs[k], mem2.objs[k], v.mem.log.len() == mem2.log.len()) by { assert(mem2.objs[k] == v.mem.objs[k]); }
    }
    assert forall|i: int| 0 <= i < v2.ob.len() implies v.ob.contains(#[trigger] v2.ob[i]) || v2.ob[i] >= v.mem.objs.len() by { if i < v.ob.len() { assert(v2.ob[i] == v.ob[i]); } }
    assert forall|k: int| 0 <= k < v.mem.objs.len() implies same_shape(v.mem.objs[k], #[trigger] v2.mem.objs[k]) && (b.rest.contains(k as nat) ==> v2.mem.objs[k] == v.mem.objs[k]) by { assert(mem2.objs[k] == v.mem.objs[k]); }
}

/// There is room for the new locals.
proof fn lemma_room_for(ns: Seq<Node>, st: SSt, r: SSt, b: Bk, v: Vw, p: Pt, n: nat)
    requires mir_ok(ns, st, b, v, p), roomy(b), r.frs@.len() > 0, r.frs@.drop_last() == st.frs@, r.frs@.last().locs@.len() == n, count(r.frs@) <= PER,
    ensures b.f + locs_of(p.c.stk).len() + n <= MOST,
{
    hide(obs_ok);
    hide(mark_ok);
    hide(laid);
    assert forall|i: int| 0 <= i < st.frs@.len() implies (#[trigger] st.frs@[i]).locs@.len() == p.c.stk[b.low.len() + i].locs.len() by { assert(fr_ok(v, ns, b.q, st.frs@[i], p.c.stk[b.low.len() + i])); }
    lemma_count(b.low, st.frs@, p.c.stk);
}

/// `ef_term::thm_called` in the environment that has the choices `put_many` alone.
proof fn lemma_called_there(w: Side, bd: Body, t: Tgt, dest: Option<Pl>, next: Option<nat>, ns: Seq<Node>, st: SSt, r: SSt, b: Bk, v: Vw, p: Pt, j: usize, cs: Seq<Vec<Ck>>, zs: Seq<usize>, sd: Option<SPl>, nx: Option<usize>, e: EEnv)
    requires mir_ok(ns, st, b, v, p), roomy(b), runs_body(w.m, bd, t, dest, next, ns, st, r, b.q, v, j, cs, zs, sd, nx), under(w, e, put_many(b, p, bd.locals@.len())),
    ensures
        match call(w.m, e, p.c, p.c.mem, p.c.stk.last(), t, dest, next) {
            St::Go(c2) => ({ let x2 = more(cx_of(b, v), c2.mem, bd.locals@.len()); st_ok(x2, ns, b.q, r, c2) && laid(c2.mem, v.l, b.f, locs_of(c2.stk)) && crate::ef_term::kept(v, x2.v) }),
            St::Halt(o) => o == EOut::Stop(Er::Ub(Uk::Abi), p.c.io),
        },
{
    hide(mir_ok);
    hide(st_ok);
    hide(laid);
    hide(under);
    hide(put_many);
    hide(crate::ef_place::sized);
    hide(crate::ef_term::kept);
    hide(call);
    hide(call_bytes);
    hide(args_ok);
    hide(leaf_of);
    hide(panics);
    hide(puts);
    hide(dest_ok);
    let (n, fr, x) = (bd.locals@.len(), p.c.stk.last(), cx_of(b, v));
    lemma_have(ns, st, b, v, p);
    lemma_puts(w, b, p, n, e);
    lemma_room_for(ns, st, r, b, v, p, n);
    assert(p.c.stk.update(p.c.stk.len() - 1, fr) =~= p.c.stk);
    assert(mid(p.c, p.c.mem, fr) == p.c);
    assert(locs_at(p.c.stk, fr) == locs_of(p.c.stk));
    lemma_at0(w.m, bd);
    thm_called(x, ns, b.q, st, r, b.f, w.m, e, p.c, fr, t, dest, next, bd, at0(), j, cs, zs, sd, nx);
}

/// **A call of a function with a body, from one pair.**
pub proof fn thm_call_at(w: Side, bd: Body, t: Tgt, dest: Option<Pl>, next: Option<nat>, ns: Seq<Node>, st: SSt, r: SSt, b: Bk, v: Vw, p: Pt, j: usize, cs: Seq<Vec<Ck>>, zs: Seq<usize>, sd: Option<SPl>, nx: Option<usize>)
    requires mir_ok(ns, st, b, v, p), roomy(b), runs_body(w.m, bd, t, dest, next, ns, st, r, b.q, v, j, cs, zs, sd, nx),
    ensures exists|ch1: Ch, o: St| #[trigger] call_at(w, t, dest, next, ns, r, b, p, ch1, o),
{
    hide(mir_ok);
    hide(st_ok);
    hide(laid);
    hide(crate::ef_term::kept);
    hide(call);
    hide(call_bytes);
    hide(new_locals);
    hide(grown);
    hide(args_ok);
    hide(dest_ok);
    hide(plain);
    hide(called);
    hide(sizes_of);
    hide(locals_fit);
    hide(put_many);
    hide(under);
    let (n, fr) = (bd.locals@.len(), p.c.stk.last());
    let ch1 = put_many(b, p, n);
    let e0 = spot(w.fx, ch1, nums_of(ch1));
    lemma_have(ns, st, b, v, p);
    assert(under(w, e0, ch1)) by { reveal(under); lemma_ch_refl(ch1); assert(agrees(nums_of(ch1), ch1)); }
    assert(ch_le(p.ch, ch1)) by { reveal(put_many); assert(p.ch.ob =~= ch1.ob.take(p.ch.ob.len() as int)); lemma_ch_refl(p.ch); }
    lemma_called_there(w, bd, t, dest, next, ns, st, r, b, v, p, j, cs, zs, sd, nx, e0);
    lemma_one_end(w, b, p, bd, t, dest, next, e0, e0);
    let o = call(w.m, e0, p.c, p.c.mem, fr, t, dest, next);
    assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies call(w.m, e, p.c, p.c.mem, fr, t, dest, next) == o by { lemma_one_end(w, b, p, bd, t, dest, next, e, e0); }
    assert(r.log@ == st.log@) by { reveal(called); }
    if let St::Go(c2) = o { lemma_go_on(w.m, bd, t, ns, st, r, b, v, p, ch1, e0, c2); }
    assert(call_at(w, t, dest, next, ns, r, b, p, ch1, o));
}

/// The configuration after the call is again the piece's.
proof fn lemma_go_on(m: MirCrate, bd: Body, t: Tgt, ns: Seq<Node>, st: SSt, r: SSt, b: Bk, v: Vw, p: Pt, ch1: Ch, e0: EEnv, c2: Cfg)
    requires
        mir_ok(ns, st, b, v, p), r.log@ == st.log@, ch1 == put_many(b, p, bd.locals@.len()), call_bytes(m, bd, t.vs) is Some,
        new_locals(m, e0, p.c.mem, bd, call_bytes(m, bd, t.vs)->Some_0, bd.locals@.len()) matches Ok((m1, _)) && c2.mem == m1, c2.stk.len() == p.c.stk.len() + 1, c2.stk.drop_last() == p.c.stk.update(p.c.stk.len() - 1, p.c.stk.last()),
        ({ let x2 = more(cx_of(b, v), c2.mem, bd.locals@.len()); st_ok(x2, ns, b.q, r, c2) && laid(c2.mem, v.l, b.f, locs_of(c2.stk)) && crate::ef_term::kept(v, x2.v) }),
    ensures exists|v1: Vw| mir_ok(ns, r, b, v1, #[trigger] at_v(p, ch1, c2, v1)),
{
    hide(mir_ok);
    hide(st_ok);
    hide(laid);
    hide(crate::ef_term::kept);
    hide(new_locals);
    hide(grown);
    hide(call_bytes);
    hide(ends_so);
    let (n, x) = (bd.locals@.len(), cx_of(b, v));
    let v2 = more(x, c2.mem, n).v;
    lemma_have(ns, st, b, v, p);
    lemma_grown_more(m, e0, bd, call_bytes(m, bd, t.vs)->Some_0, b, x, c2.mem, n);
    assert(cx_of(b, v2) == more(x, c2.mem, n));
    assert(ends_so(b, mid(p.c, p.c.mem, p.c.stk.last())));
    lemma_end_stays(b, p.c, c2);
    assert(ch1.ob.len() == p.ch.ob.len() + n);
    assert(ends_so(b, c2) ==> b.low.len() < c2.stk.len() && (c2.stk[b.low.len() as int].dest, c2.stk[b.low.len() as int].next) == b.back) by { reveal(ends_so); }
    lemma_grown(ns, st, r, b, v, v2, p, ch1, c2);
    assert(at_v(p, ch1, c2, v2) == (Pt { ch: ch1, c: c2, ..p }));
}

/// An activation more leaves the end of the piece's first one.
proof fn lemma_end_stays(b: Bk, c: Cfg, c2: Cfg)
    requires c.stk.len() > 0, ends_so(b, mid(c, c.mem, c.stk.last())), c2.stk.len() == c.stk.len() + 1, c2.stk.drop_last() == c.stk.update(c.stk.len() - 1, c.stk.last()),
    ensures ends_so(b, c2),
{
    assert(c2.stk.drop_last()[b.low.len() as int] == c2.stk[b.low.len() as int]);
}

proof fn lemma_at0(m: MirCrate, bd: Body)
    requires locals_fit(m, bd),
    ensures places_fit(m, bd, at0()),
{
    assert forall|y: nat| y < bd.locals@.len() implies #[trigger] at0()(y) < 4096 && at0()(y) % ctmir::sem_eff_ty::szal(m, bd.locals@[y as int].ty)->Some_0.1 == 0 by { lemma_zero_mod(m, bd, y); }
}

proof fn lemma_zero_mod(m: MirCrate, bd: Body, y: nat)
    requires locals_fit(m, bd), y < bd.locals@.len(),
    ensures 0nat % ctmir::sem_eff_ty::szal(m, bd.locals@[y as int].ty)->Some_0.1 == 0,
{
    let al = ctmir::sem_eff_ty::szal(m, bd.locals@[y as int].ty)->Some_0.1;
    vstd::arithmetic::div_mod::lemma_small_mod(0, al);
}

// ---- the terminator ----

pub open spec fn is_call(k: TerminatorKind, f: Operand, ds: Seq<Operand>, d: Place, to: Option<usize>) -> bool {
    k matches TerminatorKind::Call { func, args, destination, target, .. } && func == f && args@ == ds && destination == d && target == to
}

pub open spec fn block_of(to: Option<usize>) -> Option<nat> { match to { Some(k) => Some(k as nat), None => None } }

/// The constant `f` names a function of the type `t`.
pub open spec fn names(m: MirCrate, f: Operand, t: Ty) -> bool { forall|e: EEnv, b: Body, mem: Mem, fr: EFr| #[trigger] oper(m, e, b, mem, fr, f) == Ok::<EV, Er>(EV { ty: t, bs: seq![] }) }

/// The call of `t` on the values `xs` is one of `insts[j]`.
pub open spec fn goes_to(m: MirCrate, t: Ty, j: nat, g: Option<GenericArgs>) -> bool {
    forall|e: EEnv, mem: Mem, f: EV, vs: Seq<EV>| f.ty == t ==> #[trigger] target_of(m, e, mem, f, vs) == match given(m, j, vs) { Ok(tv) => Ok::<Tgt, Er>(Tgt { j, vs: tv, g }), Err(r) => Err(r) }
}

/// The term of a call, once its parts have a value.
proof fn lemma_call_is(w: Side, bd: Body, k: TerminatorKind, f: Operand, ds: Seq<Operand>, d: Place, to: Option<usize>, t: Ty, j: nat, g: Option<GenericArgs>, p: Pt, e: EEnv)
    requires is_call(k, f, ds, d, to), names(w.m, f, t), goes_to(w.m, t, j, g),
    ensures
        term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k) == match site(w, bd, ds, d, p, e) {
            Err(r) => stop(p.c, r),
            Ok((xs, x)) => match given(w.m, j, xs) { Ok(tv) => call(w.m, e, p.c, p.c.mem, p.c.stk.last(), Tgt { j, vs: tv, g }, Some(x), block_of(to)), Err(r) => stop(p.c, r) },
        },
{
    hide(term);
    hide(oper);
    hide(opers);
    hide(place);
    hide(target_of);
    hide(call);
    hide(given);
    lemma_call_term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k);
}

/// The arguments are normal at their types.
proof fn lemma_site_normal(w: Side, bd: Body, ds: Seq<Operand>, d: Place, p: Pt, e: EEnv)
    requires forall|i: int| 0 <= i < ds.len() ==> tidy(w.m, #[trigger] ds[i]),
    ensures site(w, bd, ds, d, p, e) matches Ok((xs, _)) ==> normals(w.m, xs),
{
    hide(oper);
    hide(place);
    hide(ctmir::sem_eff_idem::normal);
    lemma_opers(w.m, e, bd, p.c.mem, p.c.stk.last(), ds, ds.len());
    if let Ok((xs, _)) = site(w, bd, ds, d, p, e) {
        assert forall|i: int| 0 <= i < xs.len() implies ctmir::sem_eff_idem::normal(w.m, (#[trigger] xs[i]).ty, xs[i].bs) by { assert(tidy(w.m, ds[i])); assert(oper(w.m, e, bd, p.c.mem, p.c.stk.last(), ds[i]) == Ok::<EV, Er>(xs[i])); }
    }
}

/// `y` is the one way of a call of `insts[j]`: `st` with the callee's activation.
pub open spec fn steps_in(m: MirCrate, j: usize, bd: Body, n1: Seq<Node>, fs: Seq<Fact>, st: SSt, svs: Seq<SV>, pl: SPl, to: Option<usize>, n2: Seq<Node>, cs: Seq<Vec<Ck>>, zs: Seq<usize>, z: SSt, y: Mw) -> bool {
    &&& plain(m, j as nat, bd) && locals_fit(m, bd) && sizes_of(m, bd, zs) && passes(m, j as nat, bd, n1, svs, n2, cs)
    &&& st_like(st, z) && called(z, j, cs, zs, Some(pl), to, y.st) && count(y.st.frs@) <= PER && y.facts@ == fs
}

/// **`Call`** of a function with a body.
pub proof fn thm_end_call(
    w: Side, bd: Body, k: TerminatorKind, f: Operand, ds: Seq<Operand>, d: Place, to: Option<usize>, t: Ty, j: usize, g: Option<GenericArgs>, cb: Body, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, a1: Arena, f1: Seq<Fact>, svs: Seq<SV>, pl: SPl, a2: Arena,
    cs: Seq<Vec<Ck>>, zs: Seq<usize>, z: SSt, y: Mw,
)
    requires
        ext(a1, a2), facts_in(a1.ns@, f1), st_in(a1.ns@, st), pl_in(a1.ns@, pl), is_call(k, f, ds, d, to), names(w.m, f, t), goes_to(w.m, t, j as nat, g),
        forall|i: int| 0 <= i < ds.len() ==> tidy(w.m, #[trigger] ds[i]), site_goes(w, bd, ds, d, n0, f0, st, a1.ns@, f1, svs, pl),
        steps_in(w.m, j, cb, a1.ns@, f1, st, svs, pl, to, a2.ns@, cs, zs, z, y),
    ensures term_goes(w, bd, k, n0, f0, st, a2.ns@, seq![y], false),
{
    hide(mir_ok);
    hide(steps_in);
    hide(goes_to);
    hide(names);
    hide(roomy);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && roomy(b) implies exists|ch1: Ch, o: St| #[trigger] leaves(w, bd, k, a2.ns@, seq![y], false, b, p, ch1, o) by {
        reveal(site_goes);
        let (ch1, o) = choose|ch1: Ch, o: Result<(Seq<EV>, Pl), Er>| #[trigger] site_at(w, bd, ds, d, a1.ns@, f1, st, svs, pl, b, v, p, ch1, o);
        lemma_call_from(w, bd, k, f, ds, d, to, t, j, g, cb, st, a1, f1, svs, pl, a2, cs, zs, z, y, b, v, p, ch1, o);
    }
    reveal(term_goes);
}

/// The spot environment of `ch` is one to come.
proof fn lemma_spot_under(w: Side, ch: Ch)
    ensures under(w, spot(w.fx, ch, nums_of(ch)), ch),
{
    lemma_ch_refl(ch);
    assert(agrees(nums_of(ch), ch));
}

proof fn lemma_call_from(
    w: Side, bd: Body, k: TerminatorKind, f: Operand, ds: Seq<Operand>, d: Place, to: Option<usize>, t: Ty, j: usize, g: Option<GenericArgs>, cb: Body, st: SSt, a1: Arena, f1: Seq<Fact>, svs: Seq<SV>, pl: SPl, a2: Arena,
    cs: Seq<Vec<Ck>>, zs: Seq<usize>, z: SSt, y: Mw, b: Bk, v: Vw, p: Pt, ch1: Ch, o: Result<(Seq<EV>, Pl), Er>,
)
    requires
        ext(a1, a2), facts_in(a1.ns@, f1), st_in(a1.ns@, st), pl_in(a1.ns@, pl), is_call(k, f, ds, d, to), names(w.m, f, t), goes_to(w.m, t, j as nat, g),
        forall|i: int| 0 <= i < ds.len() ==> tidy(w.m, #[trigger] ds[i]), roomy(b), site_at(w, bd, ds, d, a1.ns@, f1, st, svs, pl, b, v, p, ch1, o),
        steps_in(w.m, j, cb, a1.ns@, f1, st, svs, pl, to, a2.ns@, cs, zs, z, y),
    ensures exists|c: Ch, r: St| #[trigger] leaves(w, bd, k, a2.ns@, seq![y], false, b, p, c, r),
{
    hide(mir_ok);
    hide(term);
    hide(call);
    hide(given);
    hide(site);
    hide(under);
    hide(goes_to);
    hide(names);
    hide(tidy);
    hide(roomy);
    hide(ch_le);
    hide(steps_in);
    hide(svs_ok);
    hide(pl_ok);
    hide(is_call);
    match o {
        Err(r) => {
            assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k) == stop(p.c, r) by { lemma_call_is(w, bd, k, f, ds, d, to, t, j as nat, g, p, e); }
            assert(leaves(w, bd, k, a2.ns@, seq![y], false, b, p, ch1, stop(p.c, r)));
        },
        Ok((xs, x)) => {
            let (p1, e0) = (Pt { ch: ch1, ..p }, spot(w.fx, ch1, nums_of(ch1)));
            lemma_spot_under(w, ch1);
            lemma_site_normal(w, bd, ds, d, p, e0);
            let tg = Tgt { j: j as nat, vs: given(w.m, j as nat, xs)->Ok_0, g };
            lemma_lands(w, j, cb, a1, f1, st, svs, pl, to, a2, cs, zs, z, y, b, v, p1, xs, x, tg);
            thm_call_at(w, cb, tg, Some(x), block_of(to), a2.ns@, z, y.st, b, v, p1, j, cs, zs, Some(pl), to);
            let (ch2, r) = choose|c: Ch, r: St| #[trigger] call_at(w, tg, Some(x), block_of(to), a2.ns@, y.st, b, p1, c, r);
            lemma_ch_trans(p.ch, ch1, ch2);
            assert forall|e: EEnv| #[trigger] under(w, e, ch2) implies term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k) == r by { lemma_under(w, e, ch1, ch2); lemma_call_is(w, bd, k, f, ds, d, to, t, j as nat, g, p, e); }
            if let St::Go(c1) = r {
                let v1 = choose|v1: Vw| mir_ok(a2.ns@, y.st, b, v1, #[trigger] at_v(p1, ch2, c1, v1));
                assert(at_v(p1, ch2, c1, v1) == (Pt { ch: ch2, c: c1, ..p }));
                assert(took_at(w, a2.ns@, seq![y], 0, b, p, ch2, c1, v1));
            }
            assert(leaves(w, bd, k, a2.ns@, seq![y], false, b, p, ch2, r));
        },
    }
}

/// What `thm_call_at` asks for.
proof fn lemma_lands(
    w: Side, j: usize, cb: Body, a1: Arena, f1: Seq<Fact>, st: SSt, svs: Seq<SV>, pl: SPl, to: Option<usize>, a2: Arena, cs: Seq<Vec<Ck>>, zs: Seq<usize>, z: SSt, y: Mw, b: Bk, v: Vw, p: Pt, xs: Seq<EV>, x: Pl, tg: Tgt,
)
    requires
        ext(a1, a2), facts_in(a1.ns@, f1), st_in(a1.ns@, st), pl_in(a1.ns@, pl), steps_in(w.m, j, cb, a1.ns@, f1, st, svs, pl, to, a2.ns@, cs, zs, z, y),
        facts_ok(a1.ns@, b.q, f1), mir_ok(a1.ns@, st, b, v, p), svs_ok(v, a1.ns@, b.q, svs, xs), normals(w.m, xs), pl_ok(v, a1.ns@, b.q, pl, x), tg.j == j, given(w.m, j as nat, xs) is Ok ==> tg.vs == given(w.m, j as nat, xs)->Ok_0,
    ensures given(w.m, j as nat, xs) is Ok, mir_ok(a2.ns@, z, b, v, p), runs_body(w.m, cb, tg, Some(x), block_of(to), a2.ns@, z, y.st, b.q, v, j, cs, zs, Some(pl), to), facts_ok(a2.ns@, b.q, y.facts@),
{
    hide(plain);
    hide(locals_fit);
    hide(sizes_of);
    hide(called);
    hide(args_ok);
    hide(call_bytes);
    hide(given);
    hide(svs_ok);
    hide(normals);
    hide(st_like);
    hide(mir_ok);
    assert(lands(w.m, j as nat, cb, xs, v, a2.ns@, b.q, cs));
    lemma_facts_ext(a1, a2, f1);
    lemma_mir_ext(a1, a2, st, b, v, p);
    lemma_mir_like(a2.ns@, st, z, b, v, p);
    lemma_pl_ext(a1, a2, v, b.q, pl, x);
}

proof fn lemma_pl_ext(a: Arena, c: Arena, v: Vw, q: Rho, pl: SPl, x: Pl)
    requires ext(a, c), pl_in(a.ns@, pl), pl_ok(v, a.ns@, q, pl, x),
    ensures pl_ok(v, c.ns@, q, pl, x), pl_in(c.ns@, pl),
{
    lemma_ext(a, c);
}

/// A copy of the state is as good.
proof fn lemma_mir_like(ns: Seq<Node>, st: SSt, z: SSt, b: Bk, v: Vw, p: Pt)
    requires st_like(st, z), mir_ok(ns, st, b, v, p),
    ensures mir_ok(ns, z, b, v, p),
{
    hide(st_ok);
    lemma_like(cx_of(b, v), ns, b.q, st, z, p.c);
}

} // verus!

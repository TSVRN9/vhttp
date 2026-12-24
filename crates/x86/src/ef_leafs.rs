//! **A block of MIR that ends in the call of a leaf, on terms** (docs/x86/calls.md §2.5): what `ef_seg_leaf` takes of MIR. `leaf_block_x` takes the statements and the arguments as
//! `ef_block` does, and shows of the call what `ef_toleaf::calls_leaf` asks: that every argument of eight bytes is one scalar, and that a value of the result's type can be written to its
//! place, which is a private object (`Ob::al`), or no bytes.
#[cfg(verus_keep_ghost)]
use crate::ef_block::lemma_st_in;
use crate::ef_block::{here_x, opers_x, stmts_x, Reads};
use crate::ef_callee::*;
#[cfg(verus_keep_ghost)]
use crate::ef_end::*;
use crate::ef_end_call::x_tidies;
#[cfg(verus_keep_ghost)]
use crate::ef_end_call::lemma_read_normal;
#[cfg(verus_keep_ghost)]
use crate::ef_frame::hale;
#[cfg(verus_keep_ghost)]
use crate::ef_piece::is_leaf_of;
#[cfg(verus_keep_ghost)]
use crate::ef_put::fits;
use crate::ef_rv::bytes_of;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
#[cfg(verus_keep_ghost)]
use crate::ef_site::*;
use crate::ef_state::*;
use crate::ef_toleaf::LCall;
#[cfg(verus_keep_ghost)]
use crate::ef_toleaf::{after, calls_leaf, leaf_goes, leafs, whole_args};
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::mir::{BasicBlock, MirCrate, Place};
use ctmir::mir::{Body, GenericArgs, Operand, RigidTy, TerminatorKind, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::{oper, opers, place};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_idem::{fit, normal, tidy};
use ctmir::sem_eff_leaf::Leaf;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::leaf_of;
use ctmir::sem_eff_okx::x_rust_call;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{target_of, Tgt};
#[cfg(verus_keep_ghost)]
use ctmir::sem::rigid;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::{norm_ptr, prim, szal};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_upto::calls_to;
use ctmir::sem_eff_xl::x_leaf_of;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::{x_prim, x_rigid, x_szal, Cx as Dump};
use vstd::prelude::*;

verus! {

// ---- the arguments ----

/// A normal value of the type `t`, if it has eight bytes, has one provenance.
pub open spec fn scalar(m: MirCrate, t: Ty) -> bool { forall|bs: Seq<AB>| #[trigger] normal(m, t, bs) && bs.len() == 8 ==> one_prov(bs) }

proof fn lemma_scalar(m: MirCrate, t: Ty, bs: Seq<AB>)
    requires normal(m, t, bs), bs.len() == 8, prim(m, t) is Some || (rigid(m, t) matches Some(r) && (r is Ref || r is RawPtr)),
    ensures one_prov(bs),
{
    ctmir::sem_eff_agree_b::lemma_enc(dec(bs)->Some_0, 8, None);
    if prim(m, t) is None {
        assert(norm_ptr(m, t, bs) == Ok::<Seq<AB>, Er>(bs));
        let a = dec_pv(part(bs, 0, 8))->Some_0;
        ctmir::sem_eff_agree_b::lemma_enc(a.addr, 8, a.prov);
    }
}

fn scalar_x(c: &Dump, t: Ty) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> scalar(*c.m, t),
{
    let r = x_prim(c, t).is_some() || matches!(x_rigid(c, t), Some(RigidTy::Ref(..)) | Some(RigidTy::RawPtr(..)));
    proof { if r { assert forall|bs: Seq<AB>| #[trigger] normal(*c.m, t, bs) && bs.len() == 8 implies one_prov(bs) by { lemma_scalar(*c.m, t, bs); } } }
    r
}

pub open spec fn scalars(m: MirCrate, vs: Seq<SV>) -> bool { forall|i: int| 0 <= i < vs.len() ==> scalar(m, (#[trigger] vs[i]).ty) }

fn scalars_x(c: &Dump, vs: &Vec<SV>) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> scalars(*c.m, vs@),
{
    hide(scalar);
    let mut i: usize = 0;
    while i < vs.len()
        invariant i <= vs@.len(), cx_ok(*c), forall|k: int| 0 <= k < i ==> scalar(*c.m, (#[trigger] vs@[k]).ty),
        decreases vs@.len() - i,
    {
        if !scalar_x(c, vs[i].ty) { return false; }
        i += 1;
    }
    true
}

proof fn lemma_whole_args(m: MirCrate, v: Vw, ns: Seq<Node>, q: Rho, svs: Seq<SV>, xs: Seq<EV>)
    requires scalars(m, svs), svs_ok(v, ns, q, svs, xs), normals(m, xs),
    ensures whole_args(xs),
{
    hide(normal);
    assert forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).bs.len() == 8 implies one_prov(xs[i].bs) by { assert(sv_ok(v, ns, q, svs[i], xs[i])); assert(scalar(m, svs[i].ty)); assert(normal(m, xs[i].ty, xs[i].bs)); }
}

// ---- the place of the result ----

/// Object `ob` has room for `n` bytes aligned to `al` at `d`.
pub open spec fn has_room(ns: Seq<Node>, st: SSt, d: SPl, n: nat, al: nat) -> bool {
    d.meta is None && al > 0 && if n == 0 { al == 1 } else {
        d.p matches PK::Own { ob, off } && ob < st.obs@.len() && st.obs@[ob as int].live && st.obs@[ob as int].al as nat % al == 0 && exists|o: u64, z: usize| #[trigger] room_at(ns, st.obs@[ob as int].cs@, off, o, z) && o as nat % al == 0 && o + n <= z
    }
}

pub open spec fn room_at(ns: Seq<Node>, cs: Seq<Ck>, off: usize, o: u64, z: usize) -> bool {
    &&& forall|q: Rho| #[trigger] val(ns, q, off) == o
    &&& forall|v: Vw, ns: Seq<Node>, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, ns, q, cs, bs) ==> bs.len() == z
}

fn room_x(c: &Dump, a: &Arena, st: &SSt, d: &SPl) -> (r: bool)
    requires cx_ok(*c), a.wf(), pl_in(a.ns@, *d),
    ensures r ==> (szal(*c.m, d.ty) matches Some((n, al)) && has_room(a.ns@, *st, *d, n, al)),
{
    let (n, al) = match x_szal(c, d.ty) { Some(p) => p, None => return false };
    if d.meta.is_some() || al == 0 { return false; }
    if n == 0 { return al == 1; }
    let (ob, off) = match d.p { PK::Own { ob, off } => (ob, off), _ => return false };
    if ob >= st.obs.len() || !st.obs[ob].live || st.obs[ob].al % al != 0 { return false; }
    let o = match crate::tv_mir_agg::as_const(a, off) { Some(o) => o, None => return false };
    let z = match bytes_of(&st.obs[ob].cs) { Some(z) => z, None => return false };
    if o % al != 0 || o > z as u64 || n as u64 > z as u64 - o { return false; }
    proof { assert(room_at(a.ns@, st.obs@[ob as int].cs@, off, o, z)); }
    true
}

proof fn lemma_mod_down(x: nat, o: nat, g: nat, al: nat)
    requires al > 0, g > 0, x % g == 0, g % al == 0, o % al == 0,
    ensures (x + o) % al == 0,
{
    use vstd::arithmetic::div_mod::*;
    lemma_fundamental_div_mod(x as int, g as int);
    lemma_fundamental_div_mod(g as int, al as int);
    lemma_fundamental_div_mod(o as int, al as int);
    let (a, b, c) = (x as int / g as int, g as int / al as int, o as int / al as int);
    let k = b * a + c;
    assert(x + o == k * al) by (nonlinear_arith) requires x == g * a, g == al * b, o == al * c, k == b * a + c;
    lemma_mod_multiples_basic(k, al as int);
}

/// A write of the result is defined.
proof fn lemma_room(m: MirCrate, ns: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt, d: SPl, x: Pl, n: nat, al: nat)
    requires mir_ok(ns, st, b, v, p), pl_ok(v, ns, b.q, d, x), szal(m, d.ty) == Some((n, al)), has_room(ns, st, d, n, al),
    ensures fits(m, p.c.mem, x),
{
    hide(szal);
    hide(cks_ok);
    assert(p.c.mem == v.mem);
    if n == 0 { assert(x.p.addr % 1 == 0); } else {
        let (ob, off) = (d.p->ob, d.p->Own_off);
        let (o, z) = choose|o: u64, z: usize| #[trigger] room_at(ns, st.obs@[ob as int].cs@, off, o, z) && o as nat % al == 0 && o + n <= z;
        let id = v.ob[ob as int];
        let u = v.mem.objs[id as int];
        assert(obs_ok(v, ns, b.q, st.obs@));
        assert(crate::ef_mem::private(v.mem, v.l, v.ob[ob as int]));
        crate::ef_place::lemma_owned_in(v, ob as int);
        assert(hale(u)) by { reveal(crate::ef_frame::firm); assert(crate::ef_frame::laid(p.c.mem, v.l, b.f, crate::ef_frame::locs_of(p.c.stk))); }
        assert(u.bytes.len() == z && u.bytes.len() == u.size);
        assert(val(ns, b.q, off) == o);
        lemma_mod_down(u.addr, o as nat, u.align, al);
    }
}

// ---- the call ----

/// What is called and with what.
pub ghost struct Callee { pub t: Ty, pub j: usize, pub g: Option<GenericArgs> }

pub open spec fn callee_ok(m: MirCrate, f: Operand, ds: Seq<Operand>, l: Leaf, g: Callee, svs: Seq<SV>) -> bool {
    &&& names(m, f, g.t) && goes_to(m, g.t, g.j as nat, g.g) && g.j < m.insts@.len() && leaf_of(m.insts@[g.j as int]) == Some(l) && !ctmir::sem_eff_run::rust_call(m.insts@[g.j as int])
    &&& scalars(m, svs) && forall|i: int| 0 <= i < ds.len() ==> tidy(m, #[trigger] ds[i])
}

proof fn lemma_calls_to(w: Side, bd: Body, k: TerminatorKind, f: Operand, ds: Seq<Operand>, d: Place, to: Option<usize>, l: Leaf, g: Callee, svs: Seq<SV>, p: Pt, e: EEnv)
    requires is_call(k, f, ds, d, to), callee_ok(w.m, f, ds, l, g, svs),
    ensures
        calls_to(w.m, e, bd, p.c.mem, p.c.stk.last(), k) == match site(w, bd, ds, d, p, e) {
            Err(r) => Err(r),
            Ok((xs, x)) => Ok((Tgt { j: g.j as nat, vs: xs, g: g.g }, x, block_of(to))),
        },
{
    hide(oper);
    hide(opers);
    hide(place);
    hide(target_of);
    assert(oper(w.m, e, bd, p.c.mem, p.c.stk.last(), f) == Ok::<EV, Er>(EV { ty: g.t, bs: seq![] }));
}

proof fn lemma_leafs(w: Side, bd: Body, k: TerminatorKind, f: Operand, ds: Seq<Operand>, d: Place, l: Leaf, g: Callee, c: LCall, n1: Seq<Node>, f1: Seq<Fact>, st: SSt, b: Bk, v: Vw, p: Pt, ch1: Ch, o: Result<(Seq<EV>, Pl), Er>)
    -> (r: Result<(Tgt, Pl, Option<nat>), Er>)
    requires
        is_call(k, f, ds, d, c.k), callee_ok(w.m, f, ds, l, g, c.args@), site_at(w, bd, ds, d, n1, f1, st, c.args@, c.d, b, v, p, ch1, o),
        szal(w.m, c.d.ty) matches Some((n, al)) && has_room(n1, st, c.d, n, al),
    ensures leafs(w, bd, k, l, c, n1, f1, st, b, p, ch1, v, r),
{
    hide(mir_ok);
    hide(site);
    hide(under);
    hide(tidy);
    hide(calls_to);
    hide(normal);
    hide(has_room);
    hide(fits);
    let r = match o { Err(x) => Err(x), Ok((xs, x)) => Ok((Tgt { j: g.j as nat, vs: xs, g: g.g }, x, block_of(c.k))) };
    assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies calls_to(w.m, e, bd, p.c.mem, p.c.stk.last(), k) == r by { lemma_calls_to(w, bd, k, f, ds, d, c.k, l, g, c.args@, p, e); }
    if let Ok((xs, x)) = o {
        let (n, al) = szal(w.m, c.d.ty)->Some_0;
        let p1 = Pt { ch: ch1, ..p };
        lemma_read_normal(w, bd, ds, d, p, ch1, xs, x);
        lemma_whole_args(w.m, v, n1, b.q, c.args@, xs);
        lemma_room(w.m, n1, st, b, v, p1, c.d, x, n, al);
        assert(calls_leaf(w, l, c, n1, f1, st, b, v, p1, Tgt { j: g.j as nat, vs: xs, g: g.g }, x));
    }
    r
}

/// **`leaf_goes`** of a call whose parts have terms.
pub proof fn thm_leaf_goes(w: Side, bd: Body, k: TerminatorKind, f: Operand, ds: Seq<Operand>, d: Place, l: Leaf, g: Callee, c: LCall, n0: Seq<Node>, f0: Seq<Fact>, n1: Seq<Node>, f1: Seq<Fact>, st: SSt)
    requires
        is_call(k, f, ds, d, c.k), callee_ok(w.m, f, ds, l, g, c.args@), site_goes(w, bd, ds, d, n0, f0, st, n1, f1, c.args@, c.d),
        szal(w.m, c.d.ty) matches Some((n, al)) && has_room(n1, st, c.d, n, al),
    ensures leaf_goes(w, bd, k, l, c, n0, f0, st, n1, f1, st),
{
    hide(mir_ok);
    hide(callee_ok);
    hide(site_at);
    hide(leafs);
    reveal(leaf_goes);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|ch1: Ch, v1: Vw, o: Result<(Tgt, Pl, Option<nat>), Er>|
        #[trigger] leafs(w, bd, k, l, c, n1, f1, st, b, p, ch1, v1, o) by {
        reveal(site_goes);
        let (ch1, o) = choose|ch1: Ch, o: Result<(Seq<EV>, Pl), Er>| #[trigger] site_at(w, bd, ds, d, n1, f1, st, c.args@, c.d, b, v, p, ch1, o);
        let r = lemma_leafs(w, bd, k, f, ds, d, l, g, c, n1, f1, st, b, v, p, ch1, o);
    }
}

// ---- the block ----

/// From `st` MIR comes to the end of its block, which calls the leaf `l` as `c` says; the terms are those of `n2`, where `f2` holds and MIR is in the state `st2`.
#[verifier::opaque]
pub open spec fn leaf_block(w: Side, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, l: Leaf, c: LCall, n2: Seq<Node>, f2: Seq<Fact>, st2: SSt) -> bool {
    exists|bd: Body, k: BasicBlock, n1: Seq<Node>, f1: Seq<Fact>| #[trigger] ends_so(w, bd, k, n0, f0, st, n1, f1, l, c, n2, f2, st2)
}

pub open spec fn ends_so(w: Side, bd: Body, k: BasicBlock, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, n1: Seq<Node>, f1: Seq<Fact>, l: Leaf, c: LCall, n2: Seq<Node>, f2: Seq<Fact>, st2: SSt) -> bool {
    at_block(w, st, bd, k) && stmts_go(w, bd, k.statements@, k.statements@.len(), n0, f0, st, n1, f1, st2) && leaf_goes(w, bd, k.terminator.kind, l, c, n1, f1, st2, n2, f2, st2)
}

proof fn lemma_leaf_goes_ext(w: Side, bd: Body, t: TerminatorKind, l: Leaf, c: LCall, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, a1: Arena, a2: Arena, f1: Seq<Fact>, st1: SSt)
    requires ext(a1, a2), facts_in(a1.ns@, f1), st_in(a1.ns@, st1), svs_in(a1.ns@, c.args@), pl_in(a1.ns@, c.d), leaf_goes(w, bd, t, l, c, n0, f0, st, a1.ns@, f1, st1),
    ensures leaf_goes(w, bd, t, l, c, n0, f0, st, a2.ns@, f1, st1),
{
    reveal(leaf_goes);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|ch1: Ch, v1: Vw, o: Result<(Tgt, Pl, Option<nat>), Er>|
        #[trigger] leafs(w, bd, t, l, c, a2.ns@, f1, st1, b, p, ch1, v1, o) by {
        let (ch1, v1, o) = choose|ch1: Ch, v1: Vw, o: Result<(Tgt, Pl, Option<nat>), Er>| #[trigger] leafs(w, bd, t, l, c, a1.ns@, f1, st1, b, p, ch1, v1, o);
        lemma_leafs_ext(w, bd, t, l, c, a1, a2, f1, st1, b, p, ch1, v1, o);
    }
}

proof fn lemma_leafs_ext(w: Side, bd: Body, t: TerminatorKind, l: Leaf, c: LCall, a1: Arena, a2: Arena, f1: Seq<Fact>, st1: SSt, b: Bk, p: Pt, ch1: Ch, v1: Vw, o: Result<(Tgt, Pl, Option<nat>), Er>)
    requires ext(a1, a2), facts_in(a1.ns@, f1), st_in(a1.ns@, st1), svs_in(a1.ns@, c.args@), pl_in(a1.ns@, c.d), leafs(w, bd, t, l, c, a1.ns@, f1, st1, b, p, ch1, v1, o),
    ensures leafs(w, bd, t, l, c, a2.ns@, f1, st1, b, p, ch1, v1, o),
{
    if let Ok((g, d, k)) = o {
        let p1 = Pt { ch: ch1, ..p };
        assert(calls_leaf(w, l, c, a1.ns@, f1, st1, b, v1, p1, g, d));
        crate::tv_cut::lemma_facts_ext(a1, a2, f1);
        lemma_mir_ext(a1, a2, st1, b, v1, p1);
        lemma_svs_ext(a1, a2, c.args@);
        crate::ef_end_call::lemma_pl_ext(a1, a2, v1, b.q, c.d, d);
        assert(calls_leaf(w, l, c, a2.ns@, f1, st1, b, v1, p1, g, d));
    }
}

/// In a larger arena.
pub proof fn lemma_leaf_ext(w: Side, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, l: Leaf, c: LCall, a1: Arena, a2: Arena, f2: Seq<Fact>, st2: SSt)
    requires ext(a1, a2), facts_in(a1.ns@, f2), st_in(a1.ns@, st2), svs_in(a1.ns@, c.args@), pl_in(a1.ns@, c.d), leaf_block(w, n0, f0, st, l, c, a1.ns@, f2, st2),
    ensures leaf_block(w, n0, f0, st, l, c, a2.ns@, f2, st2),
{
    reveal(leaf_block);
    let (bd, k, n1, f1) = choose|bd: Body, k: BasicBlock, n1: Seq<Node>, f1: Seq<Fact>| #[trigger] ends_so(w, bd, k, n0, f0, st, n1, f1, l, c, a1.ns@, f2, st2);
    lemma_leaf_goes_ext(w, bd, k.terminator.kind, l, c, n1, f1, st2, a1, a2, f2, st2);
    assert(ends_so(w, bd, k, n0, f0, st, n1, f1, l, c, a2.ns@, f2, st2));
}

/// The leaf that `f` names.
fn which_x(c: &Dump, f: &Operand, ds: &Vec<Operand>, svs: &Vec<SV>) -> (r: Option<(Leaf, Ghost<Callee>)>)
    requires cx_ok(*c), fit(*c.m),
    ensures r matches Some((l, g)) ==> callee_ok(*c.m, *f, ds@, l, g@, svs@),
{
    hide(oper);
    hide(target_of);
    hide(tidy);
    hide(scalars);
    let t = named(c, f)?;
    let j = callee(c, t)?;
    let l = x_leaf_of(&c.m.insts[j])?;
    if x_rust_call(&c.m.insts[j]) || !scalars_x(c, svs) || !x_tidies(c, ds) { return None; }
    Some((l, Ghost(Callee { t, j, g: call_args(*c.m, t) })))
}

fn call_leaf_x<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, bd: &Body, fs: &Vec<Fact>, st: &SSt, k: &TerminatorKind) -> (r: Option<(Leaf, LCall, Vec<Fact>)>)
    requires old(a).wf(), cx_ok(*c), rd.ok(*c), fit(*c.m), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((l, y, f1)) ==> facts_in(final(a).ns@, f1@) && svs_in(final(a).ns@, y.args@) && pl_in(final(a).ns@, y.d)
            && forall|w: Side| w.m == *c.m && rd.sees(*c, w) ==> #[trigger] leaf_goes(w, *bd, *k, l, y, old(a).ns@, fs@, *st, final(a).ns@, f1@, *st),
{
    let ghost a0 = *a;
    proof { crate::tv_mt::lemma_ext_refl(*a); }
    let (g, ds, d, to) = match k { TerminatorKind::Call { func, args, destination, target, .. } => (func, args, destination, *target), _ => return None };
    let (f1, vs) = opers_x(rd, a, c, bd, fs, st, ds)?;
    let ghost a1 = *a;
    proof { lemma_st_in(a0, a1, *st); }
    let r = rd.place_x(a, c, bd, &f1, st, d);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); }
    let (f2, pl) = r?;
    proof { lemma_svs_ext(a1, a2, vs@); }
    let (l, Ghost(cl)) = which_x(c, g, ds, &vs)?;
    if !room_x(c, a, st, &pl) { return None; }
    let y = LCall { args: vs, d: pl, k: to };
    proof {
        assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] leaf_goes(w, *bd, *k, l, y, a0.ns@, fs@, *st, a.ns@, f2@, *st) by {
            assert(opers_goes(w, *bd, ds@, ds@.len(), a0.ns@, fs@, *st, a1.ns@, f1@, y.args@));
            assert(place_goes(w, *bd, *d, a1.ns@, f1@, *st, a2.ns@, f2@, pl));
            lemma_site(w, *bd, ds@, *d, a0.ns@, fs@, *st, a1, f1@, y.args@, a2, f2@, pl);
            thm_leaf_goes(w, *bd, *k, *g, ds@, *d, l, cl, y, a0.ns@, fs@, a2.ns@, f2@, *st);
        }
    }
    Some((l, y, f2))
}

/// **The block at `st`, if it ends in the call of a leaf.**
pub fn leaf_block_x<R: Reads>(rd: &R, a: &mut Arena, c: &Dump, fs: &Vec<Fact>, st: SSt) -> (r: Option<(Leaf, LCall, Vec<Fact>, SSt)>)
    requires old(a).wf(), cx_ok(*c), rd.ok(*c), fit(*c.m), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, st),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((l, y, f2, s2)) ==> facts_in(final(a).ns@, f2@) && st_in(final(a).ns@, s2) && svs_in(final(a).ns@, y.args@) && pl_in(final(a).ns@, y.d)
            && forall|w: Side| w.m == *c.m && rd.sees(*c, w) ==> #[trigger] leaf_block(w, old(a).ns@, fs@, st, l, y, final(a).ns@, f2@, s2),
{
    let ghost (a0, s0) = (*a, st);
    proof { crate::tv_mt::lemma_ext_refl(*a); }
    let (bd, k) = here_x(c, &st)?;
    let (f1, s1) = stmts_x(rd, a, c, bd, fs, st, &k.statements)?;
    let ghost a1 = *a;
    let r = call_leaf_x(rd, a, c, bd, &f1, &s1, &k.terminator.kind);
    proof { lemma_ext_trans(a0, a1, *a); lemma_st_in(a1, *a, s1); }
    let (l, y, f2) = r?;
    proof {
        assert forall|w: Side| w.m == *c.m && rd.sees(*c, w) implies #[trigger] leaf_block(w, a0.ns@, fs@, s0, l, y, a.ns@, f2@, s1) by {
            assert(at_block(w, s0, *bd, *k));
            assert(stmts_go(w, *bd, k.statements@, k.statements@.len(), a0.ns@, fs@, s0, a1.ns@, f1@, s1));
            assert(leaf_goes(w, *bd, k.terminator.kind, l, y, a1.ns@, f1@, s1, a.ns@, f2@, s1));
            assert(ends_so(w, *bd, *k, a0.ns@, fs@, s0, a1.ns@, f1@, l, y, a.ns@, f2@, s1));
            reveal(leaf_block);
        }
    }
    Some((l, y, f2, s1))
}

} // verus!

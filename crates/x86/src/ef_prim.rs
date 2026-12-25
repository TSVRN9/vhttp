//! **`Call` of a function without a body whose only effect is its result** (docs/x86/calls.md §2.3, stage E4): `prim_x` gives the result's chunks, and `prim_call` the one way:
//! the result written to the call's place and the jump behind it. The machine has nothing for it, or a few instructions of its own.
use crate::ef_assign::set_st;
#[cfg(verus_keep_ghost)]
use crate::ef_assign::{lemma_amid, lemma_mir_back, lemma_pl_same, write_at, writes};
use crate::ef_callee::*;
use crate::ef_end::*;
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
use crate::ef_rv::{bytes_of, int_ck};
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
#[cfg(verus_keep_ghost)]
use crate::ef_site::*;
use crate::ef_state::*;
use crate::ef_term::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::*;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
use crate::tv_term::*;
use ctmir::mir::{GenericArgs, RigidTy, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::mir::{Body, MirCrate, Operand, Place, TerminatorKind};
#[cfg(verus_keep_ghost)]
use ctmir::sem::{layout, rigid, tfuel};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::{dsz, set, split_ptr};
use ctmir::sem_eff_leaf::Leaf;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::{inhabited, leaf, leaf_of, nargs_of, ty_arg, LRes};
use ctmir::sem_eff_okx::x_rust_call;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{at, call, stop, term, Tgt};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::{stride, szal};
use ctmir::sem_eff_xv::x_call_ix;
use ctmir::sem_eff_xl::{x_inhabited, x_leaf_of, x_ty_arg};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::{x_layout, x_rigid, x_stride, x_szal, Cx as Dump};
use vstd::prelude::*;

verus! {

// ---- the result ----

/// What the leaf gives: undefined behaviour, or the bytes `rs` with memory and the exchanges as they were.
pub open spec fn gave(v: Vw, ns: Seq<Node>, q: Rho, rs: Seq<Ck>, io: Io, o: LRes) -> bool {
    match o { LRes::Val(m1, i1, bs) => m1 == v.mem && i1 == io && cks_ok(v, ns, q, rs, bs), LRes::Err(r) => r is Ub, LRes::Exit(_) => false }
}

/// One result for every environment.
#[verifier::opaque]
pub open spec fn leafs_to(m: MirCrate, l: Leaf, g: Option<GenericArgs>, v: Vw, ns: Seq<Node>, q: Rho, rs: Seq<Ck>, xs: Seq<EV>, io: Io, rt: Ty) -> bool {
    exists|o: LRes| #[trigger] gave(v, ns, q, rs, io, o) && forall|e: EEnv| #[trigger] leaf(m, e, v.mem, io, l, g, xs, rt) == o
}

/// **The chunks `rs` are the leaf's result** on the arguments `svs`, whatever the environment.
#[verifier::opaque]
pub open spec fn gives(m: MirCrate, l: Leaf, g: Option<GenericArgs>, svs: Seq<SV>, n1: Seq<Node>, n2: Seq<Node>, rs: Seq<Ck>) -> bool {
    forall|v: Vw, q: Rho, xs: Seq<EV>, io: Io, rt: Ty| svs_ok(v, n1, q, svs, xs) ==> #[trigger] leafs_to(m, l, g, v, n2, q, rs, xs, io, rt)
}

/// The chunks of a pointer to a slice or a `str` hold the length as a number.
fn slice_len(cs: &Vec<Ck>) -> (r: Option<usize>)
    ensures r matches Some(t) ==> cs@.len() == 2 && cs@[1].k == CK::Int(t) && forall|v: Vw, ns: Seq<Node>, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, ns, q, cs@, bs)
        ==> match split_ptr(bs) { Ok((_, d)) => d matches Some(d) && d.addr == val(ns, q, t), Err(r) => r is Ub },
{
    if cs.len() != 2 || cs[0].n != 8 || cs[1].n != 8 { return None; }
    let t = match cs[1].k { CK::Int(t) => t, _ => return None };
    proof {
        assert forall|v: Vw, ns: Seq<Node>, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, ns, q, cs@, bs) implies match split_ptr(bs) { Ok((_, d)) => d matches Some(d) && d.addr == val(ns, q, t), Err(r) => r is Ub } by {
            let (c1, b1) = (cs@.drop_first(), bs.skip(8));
            assert(c1[0] == cs@[1] && c1.len() == 1 && cks_ok(v, ns, q, c1, b1));
            assert(c1.drop_first().len() == 0 && cks_ok(v, ns, q, c1.drop_first(), b1.skip(8)));
            assert(b1.take(8) =~= ctmir::sem_eff::part(bs, 8, 8) && bs.len() == 16);
            crate::ef_args::lemma_int_ptr(v, ctmir::sem_eff::part(bs, 8, 8), val(ns, q, t));
        }
    }
    Some(t)
}

/// The arguments' number is one, and the first holds `cs`.
proof fn lemma_first(v: Vw, ns: Seq<Node>, q: Rho, svs: Seq<SV>, xs: Seq<EV>)
    requires svs_ok(v, ns, q, svs, xs), svs.len() > 0,
    ensures xs.len() == svs.len(), cks_ok(v, ns, q, svs[0].cs@, xs[0].bs),
{
    hide(cks_ok);
    assert(sv_ok(v, ns, q, svs[0], xs[0]));
}

/// A constant number of `n` bytes.
fn number(a: &mut Arena, x: u64, n: usize) -> (r: Vec<Ck>)
    requires old(a).wf(), n <= 8,
    ensures final(a).wf(), ext(*old(a), *final(a)), cks_in(final(a).ns@, r@), forall|v: Vw, q: Rho| #[trigger] cks_ok(v, final(a).ns@, q, r@, enc(x as nat, n as nat, None)),
{
    let t = konst(a, x);
    let r = int_ck(n, t);
    proof {
        assert forall|v: Vw, q: Rho| #[trigger] cks_ok(v, a.ns@, q, r@, enc(x as nat, n as nat, None)) by {
            assert(val(a.ns@, q, t) == x);
            assert(cks_ok(v, a.ns@, q, r@, enc(val(a.ns@, q, t) as nat, n as nat, None)));
        }
    }
    r
}

/// The bytes of a product beyond the word are cut off.
proof fn lemma_enc_cut(x: nat, n: nat)
    ensures enc(x % ctmir::sem_eff_agree_b::cap(n), n, None) == enc(x, n, None),
    decreases n,
{
    use vstd::arithmetic::div_mod::*;
    if n > 0 {
        let c = ctmir::sem_eff_agree_b::cap((n - 1) as nat);
        ctmir::sem_eff_agree_c::lemma_enc_mod(0, (n - 1) as nat, None);
        assert(ctmir::sem_eff_agree_b::cap(n) == 256 * c);
        lemma_enc_cut(x / 256, (n - 1) as nat);
        lemma_mod_breakdown(x as int, 256, c as int);
        assert((256 * c) as int == 256int * (c as int));
        let y = x as int % (256 * c as int);
        assert(y == 256 * ((x as int / 256) % c as int) + x as int % 256);
        lemma_fundamental_div_mod_converse(y, 256, (x as int / 256) % c as int, x as int % 256);
    }
}

/// The chunks `z` are the size, or the alignment, of what the pointer `bs` points to.
pub open spec fn size_is(m: MirCrate, l: Leaf, t: Ty, ns: Seq<Node>, z: Seq<Ck>, v: Vw, q: Rho, bs: Seq<AB>, mem: Mem) -> bool {
    match split_ptr(bs) { Ok((_, d)) => dsz(m, mem, t, d, tfuel(m)) matches Ok((n, al)) && cks_ok(v, ns, q, z, enc(if l is SizeOf { n } else { al }, 8, None)), Err(r) => r is Ub }
}

/// `size_of_val` and `align_of_val` of a value whose size is the type's, or of a slice or a `str`.
fn size_x(a: &mut Arena, c: &Dump, l: &Leaf, t: Ty, x: &SV) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cx_ok(*c), cks_in(old(a).ns@, x.cs@), *l is SizeOf || *l is AlignOf,
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(z) ==> cks_in(final(a).ns@, z@) && forall|v: Vw, q: Rho, bs: Seq<AB>, mem: Mem| cks_ok(v, old(a).ns@, q, x.cs@, bs) ==> #[trigger] size_is(*c.m, *l, t, final(a).ns@, z@, v, q, bs, mem),
{
    if let Some(8) = bytes_of(&x.cs) {
        let (n, al) = x_szal(c, t)?;
        return Some(number(a, if matches!(l, Leaf::SizeOf) { n as u64 } else { al }, 8));
    }
    let k = slice_len(&x.cs)?;
    let (h, y) = (x_rigid(c, t)?, x_layout(c, t)?);
    if y.abi_align == 0 || !matches!(h, RigidTy::Slice(_) | RigidTy::Str) { return None; }
    let z = x_stride(c, t)?;
    if matches!(l, Leaf::AlignOf) { return Some(number(a, y.abi_align, 8)); }
    let ghost (a0, n0) = (*a, a.ns@);
    assert(k < n0.len()) by { reveal(cks_in); assert(ck_in(n0, x.cs@[1])); }
    let i = konst(a, z as u64);
    let ghost a1 = *a;
    let o = bin(a, Op::Mul, k, i, 8);
    let r = int_ck(8, o);
    proof {
        assert forall|v: Vw, q: Rho, bs: Seq<AB>, mem: Mem| cks_ok(v, n0, q, x.cs@, bs) implies #[trigger] size_is(*c.m, *l, t, a.ns@, r@, v, q, bs, mem) by {
            let w = val(n0, q, k) as nat * z as nat;
            lemma_ext(a0, a1);
            assert(val(a1.ns@, q, k) == val(n0, q, k));
            assert(val(a.ns@, q, o) as nat == w % ctmir::sem_eff_agree_b::cap(8)) by { crate::ef_args::lemma_cap8(); }
            lemma_enc_cut(w, 8);
            assert(cks_ok(v, a.ns@, q, r@, enc(val(a.ns@, q, o) as nat, 8, None)));
        }
    }
    Some(r)
}

/// **The result of the leaf `l`** at the type argument `t`. Refused: a leaf that reads or writes memory, or has an effect.
pub fn prim_x(a: &mut Arena, c: &Dump, l: &Leaf, t: Option<Ty>, Ghost(g): Ghost<Option<GenericArgs>>, svs: &Vec<SV>) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cx_ok(*c), svs_in(old(a).ns@, svs@), t == ty_arg(g),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(z) ==> cks_in(final(a).ns@, z@) && gives(*c.m, *l, g, svs@, old(a).ns@, final(a).ns@, z@),
{
    let ghost n0 = a.ns@;
    match l {
        Leaf::Nop => {
            let r: Vec<Ck> = Vec::new();
            proof {
                reveal(gives);
                assert forall|v: Vw, q: Rho, xs: Seq<EV>, io: Io, rt: Ty| svs_ok(v, n0, q, svs@, xs) implies #[trigger] leafs_to(*c.m, *l, g, v, a.ns@, q, r@, xs, io, rt) by {
                    assert(cks_ok(v, a.ns@, q, r@, seq![])) by { reveal(cks_ok); }
                    reveal(leafs_to);
                    assert(gave(v, a.ns@, q, r@, io, LRes::Val(v.mem, io, seq![])));
                }
                assert(cks_in(a.ns@, r@)) by { reveal(cks_in); }
            }
            Some(r)
        },
        Leaf::Inhabited => {
            if svs.len() != 0 || !x_inhabited(c, t?, ctmir::look::x_tfuel(c.m)?) { return None; }
            let r: Vec<Ck> = Vec::new();
            proof {
                reveal(gives);
                assert forall|v: Vw, q: Rho, xs: Seq<EV>, io: Io, rt: Ty| svs_ok(v, n0, q, svs@, xs) implies #[trigger] leafs_to(*c.m, *l, g, v, a.ns@, q, r@, xs, io, rt) by {
                    assert(cks_ok(v, a.ns@, q, r@, seq![])) by { reveal(cks_ok); }
                    reveal(leafs_to);
                    assert(gave(v, a.ns@, q, r@, io, LRes::Val(v.mem, io, seq![])));
                }
                assert(cks_in(a.ns@, r@)) by { reveal(cks_in); }
            }
            Some(r)
        },
        Leaf::Known => {
            if svs.len() != 1 { return None; }
            let r = number(a, 0, 1);
            proof {
                reveal(gives);
                assert forall|v: Vw, q: Rho, xs: Seq<EV>, io: Io, rt: Ty| svs_ok(v, n0, q, svs@, xs) implies #[trigger] leafs_to(*c.m, *l, g, v, a.ns@, q, r@, xs, io, rt) by {
                    reveal(leafs_to);
                    assert(gave(v, a.ns@, q, r@, io, LRes::Val(v.mem, io, enc(0, 1, None))));
                }
            }
            Some(r)
        },
        Leaf::SizeOf | Leaf::AlignOf => {
            if svs.len() != 1 { return None; }
            let t = t?;
            assert(cks_in(n0, svs@[0].cs@));
            let r = size_x(a, c, l, t, &svs[0])?;
            proof {
                reveal(gives);
                assert forall|v: Vw, q: Rho, xs: Seq<EV>, io: Io, rt: Ty| svs_ok(v, n0, q, svs@, xs) implies #[trigger] leafs_to(*c.m, *l, g, v, a.ns@, q, r@, xs, io, rt) by {
                    lemma_first(v, n0, q, svs@, xs);
                    assert(size_is(*c.m, *l, t, a.ns@, r@, v, q, xs[0].bs, v.mem));
                    lemma_size_leaf(*c.m, *l, g, t, a.ns@, r@, v, q, xs, io, rt);
                }
            }
            Some(r)
        },
        Leaf::SatAdd | Leaf::SatSub => {
            let r = crate::ef_sat::sat_x(a, c, l, svs)?;
            proof {
                reveal(gives);
                assert forall|v: Vw, q: Rho, xs: Seq<EV>, io: Io, rt: Ty| svs_ok(v, n0, q, svs@, xs) implies #[trigger] leafs_to(*c.m, *l, g, v, a.ns@, q, r@, xs, io, rt) by {
                    reveal(leafs_to);
                    assert(crate::ef_sat::sat_is(*c.m, *l, a.ns@, r@, v, q, xs));
                    assert(gave(v, a.ns@, q, r@, io, ctmir::sem_eff_leaf::val_res(v.mem, ctmir::sem_eff_leaf::int_leaf(*c.m, *l, xs), io)));
                }
            }
            Some(r)
        },
        _ => None,
    }
}

proof fn lemma_size_leaf(m: MirCrate, l: Leaf, g: Option<GenericArgs>, t: Ty, ns: Seq<Node>, z: Seq<Ck>, v: Vw, q: Rho, xs: Seq<EV>, io: Io, rt: Ty)
    requires l is SizeOf || l is AlignOf, xs.len() == 1, ty_arg(g) == Some(t), size_is(m, l, t, ns, z, v, q, xs[0].bs, v.mem),
    ensures leafs_to(m, l, g, v, ns, q, z, xs, io, rt),
{
    lemma_size_env(m, l, g, t, xs, v.mem, io, rt);
    reveal(leafs_to);
    let e0 = arbitrary::<EEnv>();
    let o = leaf(m, e0, v.mem, io, l, g, xs, rt);
    assert(gave(v, ns, q, z, io, o)) by { reveal(gave); }
    assert(forall|e: EEnv| #[trigger] leaf(m, e, v.mem, io, l, g, xs, rt) == o);
}

/// What the leaf is, whatever the environment.
proof fn lemma_size_env(m: MirCrate, l: Leaf, g: Option<GenericArgs>, t: Ty, xs: Seq<EV>, mem: Mem, io: Io, rt: Ty)
    requires l is SizeOf || l is AlignOf, xs.len() == 1, ty_arg(g) == Some(t),
    ensures forall|e: EEnv| #[trigger] leaf(m, e, mem, io, l, g, xs, rt) == match split_ptr(xs[0].bs) {
        Ok((_, d)) => match dsz(m, mem, t, d, tfuel(m)) { Ok((n, al)) => LRes::Val(mem, io, enc(if l is SizeOf { n } else { al }, 8, None)), Err(r) => LRes::Err(r) },
        Err(r) => LRes::Err(r),
    },
{
}

// ---- the call ----

/// `y` is `st` with `rs` in the place `pl` of the call's result, at the block `to`.
#[verifier::opaque]
pub open spec fn steps_on(m: MirCrate, j: usize, l: Leaf, g: Option<GenericArgs>, a1: Arena, fs: Seq<Fact>, st: SSt, svs: Seq<SV>, pl: SPl, to: usize, a2: Arena, rs: Seq<Ck>, z: SSt, a3: Arena, st1: SSt, y: Mw) -> bool {
    &&& j < m.insts@.len() && leaf_of(m.insts@[j as int]) == Some(l) && !ctmir::sem_eff_run::rust_call(m.insts@[j as int])
    &&& ext(a1, a2) && ext(a2, a3) && st_like(st, z) && gives(m, l, g, svs, a1.ns@, a2.ns@, rs) && cks_in(a2.ns@, rs)
    &&& writes(m, a2.ns@, z, pl, rs, a3.ns@, st1) && jumped(st1, to, y.st) && y.facts@ == fs
}

/// What the terminator comes to, given its parts.
pub open spec fn end_as(w: Side, to: usize, p: Pt, x: Pl, u: LRes, e: EEnv) -> St {
    match u {
        LRes::Val(m1, io, bs) => match set(w.m, e, m1, x, bs) { Ok(m2) => at(Cfg { io, ..p.c }, m2, p.c.stk.last(), to as nat), Err(r) => stop(p.c, r) },
        LRes::Err(r) => stop(p.c, r),
        LRes::Exit(io) => St::Halt(EOut::Exit(io)),
    }
}

proof fn lemma_call_leaf(w: Side, to: usize, j: usize, l: Leaf, g: Option<GenericArgs>, xs: Seq<EV>, x: Pl, p: Pt, u: LRes, e: EEnv)
    requires j < w.m.insts@.len(), leaf_of(w.m.insts@[j as int]) == Some(l), leaf(w.m, e, p.c.mem, p.c.io, l, g, xs, x.ty) == u,
    ensures call(w.m, e, p.c, p.c.mem, p.c.stk.last(), Tgt { j: j as nat, vs: xs, g }, Some(x), Some(to as nat)) == end_as(w, to, p, x, u, e),
{
}

/// The terminator under every environment of `ch1`.
proof fn lemma_term_leaf(
    w: Side, bd: Body, k: TerminatorKind, f: Operand, ds: Seq<Operand>, d: Place, to: usize, t: Ty, j: usize, l: Leaf, g: Option<GenericArgs>, p: Pt, ch1: Ch, xs: Seq<EV>, x: Pl, u: LRes,
)
    requires
        is_call(k, f, ds, d, Some(to)), names(w.m, f, t), goes_to(w.m, t, j as nat, g), forall|e: EEnv| #[trigger] under(w, e, ch1) ==> site(w, bd, ds, d, p, e) == Ok::<(Seq<EV>, Pl), Er>((xs, x)),
        j < w.m.insts@.len(), leaf_of(w.m.insts@[j as int]) == Some(l), !ctmir::sem_eff_run::rust_call(w.m.insts@[j as int]), forall|e: EEnv| #[trigger] leaf(w.m, e, p.c.mem, p.c.io, l, g, xs, x.ty) == u,
    ensures forall|e: EEnv| #[trigger] under(w, e, ch1) ==> term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k) == end_as(w, to, p, x, u, spot(w.fx, ch1, nums_of(ch1))),
{
    let e1 = spot(w.fx, ch1, nums_of(ch1));
    assert forall|e: EEnv| #[trigger] under(w, e, ch1) implies term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k) == end_as(w, to, p, x, u, e1) by {
        assert(!e.strict);
        lemma_term_env(w, bd, k, f, ds, d, to, t, j, l, g, p, xs, x, u, e, e1);
    }
}

pub proof fn lemma_term_env(
    w: Side, bd: Body, k: TerminatorKind, f: Operand, ds: Seq<Operand>, d: Place, to: usize, t: Ty, j: usize, l: Leaf, g: Option<GenericArgs>, p: Pt, xs: Seq<EV>, x: Pl, u: LRes, e: EEnv, e1: EEnv,
)
    requires
        is_call(k, f, ds, d, Some(to)), names(w.m, f, t), goes_to(w.m, t, j as nat, g), site(w, bd, ds, d, p, e) == Ok::<(Seq<EV>, Pl), Er>((xs, x)), !e.strict, !e1.strict,
        j < w.m.insts@.len(), leaf_of(w.m.insts@[j as int]) == Some(l), !ctmir::sem_eff_run::rust_call(w.m.insts@[j as int]), leaf(w.m, e, p.c.mem, p.c.io, l, g, xs, x.ty) == u,
    ensures term(w.m, e, p.c, bd, p.c.mem, p.c.stk.last(), k) == end_as(w, to, p, x, u, e1),
{
    hide(term);
    hide(site);
    hide(call);
    hide(leaf);
    hide(set);
    lemma_call_is(w, bd, k, f, ds, d, Some(to), t, j as nat, g, p, e);
    lemma_call_leaf(w, to, j, l, g, xs, x, p, u, e);
    if let LRes::Val(m1, io, bs) = u { lemma_set_env(w.m, e, e1, m1, x, bs); }
}

pub proof fn lemma_set_env(m: MirCrate, e: EEnv, e1: EEnv, mem: Mem, x: Pl, bs: Seq<AB>)
    requires !e.strict, !e1.strict,
    ensures set(m, e, mem, x, bs) == set(m, e1, mem, x, bs),
{
}

/// `o` is a step to `y`, or undefined.
pub open spec fn ended(w: Side, ns: Seq<Node>, y: Mw, b: Bk, p: Pt, ch1: Ch, o: St) -> bool {
    &&& o is Go ==> exists|v1: Vw| #[trigger] took(w, ns, y, b, p, ch1, o->Go_0, v1)
    &&& o is Halt ==> (o->Halt_0 matches EOut::Stop(r, io) && io == p.c.io && r is Ub)
}

pub proof fn lemma_ended(w: Side, ns: Seq<Node>, y: Mw, b: Bk, p: Pt, ch1: Ch, c1: Cfg, v1: Vw)
    requires took(w, ns, y, b, p, ch1, c1, v1),
    ensures ended(w, ns, y, b, p, ch1, St::Go(c1)),
{
    hide(took);
    let o = St::Go(c1);
    assert(took(w, ns, y, b, p, ch1, o->Go_0, v1));
    assert(o is Go ==> exists|v1: Vw| #[trigger] took(w, ns, y, b, p, ch1, o->Go_0, v1));
    assert(!(o is Halt));
}

/// The state after the write and the jump.
proof fn lemma_prim_to(
    w: Side, to: usize, m: MirCrate, st: SSt, a1: Arena, f1: Seq<Fact>, pl: SPl, a2: Arena, rs: Seq<Ck>, z: SSt, a3: Arena, st1: SSt, y: Mw, b: Bk, v: Vw, p: Pt, ch1: Ch, x: Pl, bs: Seq<AB>,
)
    requires
        facts_in(a1.ns@, f1), st_in(a1.ns@, st), pl_in(a1.ns@, pl), facts_ok(a1.ns@, b.q, f1), mir_ok(a1.ns@, st, b, v, Pt { ch: ch1, ..p }), pl_ok(v, a1.ns@, b.q, pl, x), cks_ok(v, a2.ns@, b.q, rs, bs),
        ext(a1, a2), ext(a2, a3), st_like(st, z), writes(w.m, a2.ns@, z, pl, rs, a3.ns@, st1), jumped(st1, to, y.st), y.facts@ == f1,
    ensures ended(w, a3.ns@, y, b, p, ch1, end_as(w, to, p, x, LRes::Val(v.mem, p.c.io, bs), spot(w.fx, ch1, nums_of(ch1)))),
{
    let (p1, e1) = (Pt { ch: ch1, ..p }, spot(w.fx, ch1, nums_of(ch1)));
    lemma_mir_like(a1.ns@, st, z, b, v, p1);
    lemma_like_in(a1.ns@, st, z);
    lemma_mir_back(a1, a2, z, b, v, p1);
    lemma_pl_same(a1, a2, v, b.q, pl, x);
    lemma_amid(a1.ns@, st, b, v, p1, v.mem);
    let o = set(w.m, e1, v.mem, x, bs);
    assert(write_at(w.m, e1, a3.ns@, st1, b, v, p1, x, bs)) by { reveal(writes); }
    if let Ok(m2) = o {
        let v1 = Vw { mem: m2, ..v };
        let p2 = crate::ef_back::p_mem(p1, m2);
        crate::ef_leafcall::lemma_jump(a3.ns@, st1, to, y.st, b, v1, p2);
        lemma_ext_trans(a1, a2, a3);
        lemma_facts_ext(a1, a3, f1);
        let c1 = crate::ef_leafcall::jump(p2, to as nat).c;
        assert(end_as(w, to, p, x, LRes::Val(v.mem, p.c.io, bs), e1) == St::Go(c1));
        assert(facts_ok(a3.ns@, b.q, f1));
        assert(Pt { ch: ch1, c: c1, ..p } == crate::ef_leafcall::jump(p2, to as nat));
        assert(mir_ok(a3.ns@, st1, b, v1, p2));
        assert(took(w, a3.ns@, y, b, p, ch1, c1, v1));
        lemma_ended(w, a3.ns@, y, b, p, ch1, c1, v1);
    } else {
        let r = o->Err_0;
        assert(r is Ub);
        assert(end_as(w, to, p, x, LRes::Val(v.mem, p.c.io, bs), e1) == St::Halt(EOut::Stop(r, p.c.io)));
    }
}

/// **One step of the call** from a configuration.
proof fn lemma_prim_at(
    w: Side, bd: Body, k: TerminatorKind, f: Operand, ds: Seq<Operand>, d: Place, to: usize, t: Ty, j: usize, l: Leaf, g: Option<GenericArgs>, st: SSt, a1: Arena, f1: Seq<Fact>, svs: Seq<SV>, pl: SPl, a2: Arena,
    rs: Seq<Ck>, z: SSt, a3: Arena, st1: SSt, y: Mw, b: Bk, v: Vw, p: Pt, ch1: Ch, o: Result<(Seq<EV>, Pl), Er>,
)
    requires
        facts_in(a1.ns@, f1), st_in(a1.ns@, st), pl_in(a1.ns@, pl), is_call(k, f, ds, d, Some(to)), names(w.m, f, t), goes_to(w.m, t, j as nat, g),
        site_at(w, bd, ds, d, a1.ns@, f1, st, svs, pl, b, v, p, ch1, o), steps_on(w.m, j, l, g, a1, f1, st, svs, pl, to, a2, rs, z, a3, st1, y),
    ensures exists|c: Ch, r: St| #[trigger] leaves(w, bd, k, a3.ns@, seq![y], false, b, p, c, r),
{
    match o {
        Err(r) => {
            lemma_call_err(w, bd, k, f, ds, d, Some(to), t, j as nat, g, p, ch1, r);
            crate::ef_end_call::lemma_undef(w, bd, k, a3.ns@, y, b, p, ch1, r);
        },
        Ok((xs, x)) => {
            reveal(steps_on);
            lemma_amid(a1.ns@, st, b, v, Pt { ch: ch1, ..p }, v.mem);
            assert(leafs_to(w.m, l, g, v, a2.ns@, b.q, rs, xs, p.c.io, x.ty)) by { reveal(gives); }
            let u = lemma_leafs_to(w.m, l, g, v, a2.ns@, b.q, rs, xs, p.c.io, x.ty);
            lemma_term_leaf(w, bd, k, f, ds, d, to, t, j, l, g, p, ch1, xs, x, u);
            if let LRes::Val(m1, io, bs) = u { lemma_prim_to(w, to, w.m, st, a1, f1, pl, a2, rs, z, a3, st1, y, b, v, p, ch1, x, bs); }
            let r = end_as(w, to, p, x, u, spot(w.fx, ch1, nums_of(ch1)));
            assert(ended(w, a3.ns@, y, b, p, ch1, r));
            if let St::Go(c1) = r {
                let v1 = choose|v1: Vw| #[trigger] took(w, a3.ns@, y, b, p, ch1, c1, v1);
                assert(took_at(w, a3.ns@, seq![y], 0, b, p, ch1, c1, v1));
            }
            assert(leaves(w, bd, k, a3.ns@, seq![y], false, b, p, ch1, r));
        },
    }
}

proof fn lemma_leafs_to(m: MirCrate, l: Leaf, g: Option<GenericArgs>, v: Vw, ns: Seq<Node>, q: Rho, rs: Seq<Ck>, xs: Seq<EV>, io: Io, rt: Ty) -> (o: LRes)
    requires leafs_to(m, l, g, v, ns, q, rs, xs, io, rt),
    ensures gave(v, ns, q, rs, io, o), forall|e: EEnv| #[trigger] leaf(m, e, v.mem, io, l, g, xs, rt) == o,
{
    reveal(leafs_to);
    choose|o: LRes| #[trigger] gave(v, ns, q, rs, io, o) && forall|e: EEnv| #[trigger] leaf(m, e, v.mem, io, l, g, xs, rt) == o
}

/// **`Call`** of such a function.
pub proof fn thm_prim(
    w: Side, bd: Body, k: TerminatorKind, f: Operand, ds: Seq<Operand>, d: Place, to: usize, t: Ty, j: usize, l: Leaf, g: Option<GenericArgs>, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, a1: Arena, f1: Seq<Fact>, svs: Seq<SV>, pl: SPl, a2: Arena,
    rs: Seq<Ck>, z: SSt, a3: Arena, st1: SSt, y: Mw,
)
    requires
        facts_in(a1.ns@, f1), st_in(a1.ns@, st), pl_in(a1.ns@, pl), is_call(k, f, ds, d, Some(to)), names(w.m, f, t), goes_to(w.m, t, j as nat, g),
        site_goes(w, bd, ds, d, n0, f0, st, a1.ns@, f1, svs, pl), steps_on(w.m, j, l, g, a1, f1, st, svs, pl, to, a2, rs, z, a3, st1, y),
    ensures term_goes(w, bd, k, n0, f0, st, a3.ns@, seq![y], false),
{
    reveal(site_goes);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|ch1: Ch, o: St| #[trigger] leaves(w, bd, k, a3.ns@, seq![y], false, b, p, ch1, o) by {
        let (ch1, o) = choose|ch1: Ch, o: Result<(Seq<EV>, Pl), Er>| #[trigger] site_at(w, bd, ds, d, a1.ns@, f1, st, svs, pl, b, v, p, ch1, o);
        lemma_prim_at(w, bd, k, f, ds, d, to, t, j, l, g, st, a1, f1, svs, pl, a2, rs, z, a3, st1, y, b, v, p, ch1, o);
    }
    reveal(term_goes);
}

/// The one way in `ws` is such a step.
pub open spec fn one_on(m: MirCrate, j: usize, g: Option<GenericArgs>, a1: Arena, fs: Seq<Fact>, st: SSt, svs: Seq<SV>, pl: SPl, to: usize, a3: Arena, ws: Seq<Mw>) -> bool {
    ws.len() == 1 && exists|l: Leaf, a2: Arena, rs: Seq<Ck>, z: SSt, st1: SSt| #[trigger] steps_on(m, j, l, g, a1, fs, st, svs, pl, to, a2, rs, z, a3, st1, ws[0])
}

/// **The way of a call of `insts[j]`**, a leaf, for the function of the type `func`.
pub fn prim_call(a: &mut Arena, c: &Dump, fs: &Vec<Fact>, st: &SSt, svs: &Vec<SV>, pl: &SPl, to: usize, j: usize, func: Ty) -> (o: Option<Vec<Mw>>)
    requires old(a).wf(), cx_ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st), svs_in(old(a).ns@, svs@), pl_in(old(a).ns@, *pl), j < c.m.insts@.len(),
    ensures final(a).wf(), ext(*old(a), *final(a)), o matches Some(ws) ==> mws_in(final(a).ns@, ws@) && one_on(*c.m, j, call_args(*c.m, func), *old(a), fs@, *st, svs@, *pl, to, *final(a), ws@),
{
    let ghost a1 = *a;
    let l = x_leaf_of(&c.m.insts[j])?;
    if x_rust_call(&c.m.insts[j]) { return None; }
    let i = x_call_ix(c, func)?;
    let g = Some(&c.m.calls[i].args);
    let t = x_ty_arg(g);
    let rs = prim_x(a, c, &l, t, Ghost(call_args(*c.m, func)), svs)?;
    let ghost a2 = *a;
    let z = st_copy(st);
    let ghost z0 = z;
    proof {
        lemma_like_in(a1.ns@, *st, z);
        lemma_mir_back(a1, a2, z, arbitrary(), arbitrary(), arbitrary());
        crate::ef_block::lemma_st_in(a1, a2, z);
        lemma_pl_same(a1, a2, arbitrary(), arbitrary(), *pl, arbitrary());
    }
    let r = set_st(a, c, z, pl, &rs);
    proof { lemma_ext_trans(a1, a2, *a); lemma_facts_ext(a1, *a, fs@); }
    let s1 = r?;
    let ghost st1 = s1;
    let r = jump(s1, to)?;
    let y = Mw { facts: crate::tv_seg::facts_clone(fs), st: r };
    let ghost y0 = y;
    let mut ws: Vec<Mw> = Vec::new();
    ws.push(y);
    proof {
        assert(ws@[0] == y0);
        assert(steps_on(*c.m, j, l, call_args(*c.m, func), a1, fs@, *st, svs@, *pl, to, a2, rs@, z0, *a, st1, ws@[0])) by { reveal(steps_on); }
    }
    Some(ws)
}

} // verus!

//! **What a read says of the length read** (docs/x86/calls.md §2.4a). A reference to a slice or a `str` spans at most `isize::MAX` bytes: a longer one is undefined (Reference, "Behavior considered
//! undefined": invalid metadata; `sem_eff_ty::norm_ptr`), and LLVM is told so with the parameter, so that twice the length of a `&[u8]` does not overflow and the branch to the panic is not there. A
//! raw pointer says nothing of its length.
use crate::ef_callee::SV;
use crate::ef_end::*;
#[cfg(verus_keep_ghost)]
use crate::ef_range::{lemma_got_ty, lemma_oper_ext};
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_state::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::under;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use crate::tv_term::*;
use ctmir::mir::{Body, Operand, Place, RigidTy, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::mir::MirCrate;
#[cfg(verus_keep_ghost)]
use ctmir::sem::{rigid, tfuel};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::{x_prim, x_rigid, x_stride, x_wide, Cx as Dump};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
use vstd::prelude::*;

verus! {

/// Two words, the second a number of at most `hi`.
pub open spec fn long(hi: u64, y: Seq<AB>) -> bool { y.len() == 16 && (dec(y.skip(8)) matches Some(x) && x <= hi) }

/// Every value of the type `t` is so.
#[verifier::opaque]
pub open spec fn longs(m: MirCrate, t: Ty, hi: u64) -> bool { forall|bs: Seq<AB>, f: nat| (#[trigger] norm(m, t, bs, f)) matches Ok(y) ==> long(hi, y) }

/// `z` bytes to the element, and `hi` of them are no more than `isize::MAX`.
proof fn lemma_longs(m: MirCrate, t: Ty, p: Ty, z: nat, hi: u64)
    requires
        prim(m, t) is None, rigid(m, t) matches Some(RigidTy::Ref(_, x, _)) && x == p, wide(m, t) == Some(true), counts(m, p), stride(m, p) == Some(z), z > 0, hi == 0x7fff_ffff_ffff_ffffnat / z,
    ensures longs(m, t, hi),
{
    reveal(longs);
    assert forall|bs: Seq<AB>, f: nat| (#[trigger] norm(m, t, bs, f)) is Ok implies long(hi, norm(m, t, bs, f)->Ok_0) by {
        let y = norm(m, t, bs, f)->Ok_0;
        assert(norm_ptr(m, t, bs) == Ok::<Seq<AB>, Er>(y));
        let (a, d) = (dec_pv(part(bs, 0, 8))->Some_0, dec_pv(part(bs, 8, 8))->Some_0);
        assert(y == enc_pv(a) + enc_pv(word(d.addr)));
        ctmir::sem_eff_agree_b::lemma_enc(a.addr, 8, a.prov);
        ctmir::sem_eff_agree_b::lemma_dec(part(bs, 8, 8));
        ctmir::sem_eff_agree_b::lemma_enc(d.addr, 8, None);
        assert(y.skip(8) =~= enc_pv(word(d.addr)));
        assert(d.addr * z <= 0x7fff_ffff_ffff_ffff);
        assert(d.addr <= hi) by (nonlinear_arith) requires d.addr * z <= 0x7fff_ffff_ffff_ffff, z > 0, hi == 0x7fff_ffff_ffff_ffffnat / z;
    }
}

/// How long a value of type `t` can be.
fn long_x(c: &Dump, t: Ty) -> (r: Option<u64>)
    requires cx_ok(*c),
    ensures r matches Some(hi) ==> hi <= 0x7fff_ffff_ffff_ffff && longs(*c.m, t, hi),
{
    let p = match x_rigid(c, t) { Some(RigidTy::Ref(_, p, _)) => *p, _ => return None };
    if x_prim(c, t).is_some() || !matches!(x_wide(c, t), Some(true)) || !matches!(x_rigid(c, p), Some(RigidTy::Slice(_) | RigidTy::Str)) { return None; }
    let z = match x_stride(c, p) { Some(z) => z, None => return None };
    if z == 0 { return None; }
    let hi = 0x7fff_ffff_ffff_ffffu64 / (z as u64);
    proof {
        lemma_longs(*c.m, t, p, z as nat, hi);
        assert(hi <= 0x7fff_ffff_ffff_ffff) by (nonlinear_arith) requires hi == 0x7fff_ffff_ffff_ffffint / (z as int), z > 0;
    }
    Some(hi)
}

/// What a read gives is a value of the type of the place.
proof fn lemma_got_long(m: MirCrate, e: EEnv, mem: Mem, pl: Pl, hi: u64)
    requires longs(m, pl.ty, hi),
    ensures get(m, e, mem, pl) matches Ok(r) ==> r.ty == pl.ty && long(hi, r.bs),
{
    hide(gd_ok);
    hide(as_nums);
    hide(stripped);
    reveal(longs);
    if let Ok(r) = get(m, e, mem, pl) {
        let (n, al) = szal(m, pl.ty)->Some_0;
        let bs = ctmir::sem_eff::load(e.strict, mem, pl.p, n, al)->Ok_0;
        assert(norm(m, pl.ty, bs, tfuel(m)) is Ok);
        if let Some(f) = e.num {
            let u = as_nums(bs, tnorm(m, pl.ty, bs)->Ok_0, f(mem, pl.p));
            if stripped(bs, tnorm(m, pl.ty, bs)->Ok_0) { assert(norm(m, pl.ty, u, tfuel(m)) is Ok); }
        }
    }
}

proof fn lemma_oper_long(m: MirCrate, e: EEnv, bd: Body, mem: Mem, fr: EFr, x: Operand, y: Place, ty: Ty, hi: u64)
    requires x == Operand::Copy(y) || x == Operand::Move(y), longs(m, ty, hi),
    ensures oper(m, e, bd, mem, fr, x) matches Ok(r) ==> (r.ty == ty ==> long(hi, r.bs)),
{
    hide(get);
    hide(place);
    if let Ok(pl) = place(m, e, bd, mem, fr, y) { if pl.ty == ty { lemma_got_long(m, e, mem, pl, hi); } else { lemma_got_ty(m, e, mem, pl); } }
}

/// The second of two words is the number that the state has for it.
proof fn lemma_second(v: Vw, ns: Seq<Node>, q: Rho, cs: Seq<Ck>, bs: Seq<AB>, t: usize, hi: u64)
    requires cks_ok(v, ns, q, cs, bs), cs.len() == 2, cs[0].n == 8, cs[1] == (Ck { n: 8, k: CK::Int(t) }), long(hi, bs),
    ensures val(ns, q, t) <= hi,
{
    let (c1, b1) = (cs.drop_first(), bs.skip(8));
    assert(cks_ok(v, ns, q, c1, b1));
    assert(c1[0] == cs[1]);
    assert(b1.take(8) =~= b1);
    assert(ck_ok(v, ns, q, c1[0], b1.take(8)));
    lemma_ints_dec(b1, val(ns, q, t));
    vstd::arithmetic::power2::lemma2_to64();
    vstd::arithmetic::div_mod::lemma_small_mod(val(ns, q, t) as nat, pow2(64));
}

/// The facts `f1`, and that the length read is no more than `hi`.
proof fn lemma_long_goes(w: Side, bd: Body, x: Operand, y: Place, n0: Seq<Node>, f0: Seq<Fact>, st: SSt, a1: Arena, a3: Arena, f1: Seq<Fact>, sv: SV, hi: u64, t: usize, z: usize)
    requires
        x == Operand::Copy(y) || x == Operand::Move(y), ext(a1, a3), st_in(a1.ns@, st), facts_in(a1.ns@, f1), cks_in(a1.ns@, sv.cs@), longs(w.m, sv.ty, hi),
        sv.cs@.len() == 2, sv.cs@[0].n == 8, sv.cs@[1] == (Ck { n: 8, k: CK::Int(t) }),
        forall|q: Rho| #[trigger] val(a3.ns@, q, z) == b2u(val(a1.ns@, q, t) <= hi), oper_goes(w, bd, x, n0, f0, st, a1.ns@, f1, sv),
    ensures oper_goes(w, bd, x, n0, f0, st, a3.ns@, f1.push(Fact { t: z, v: 1 }), sv),
{
    hide(mir_ok);
    hide(oper);
    let f2 = f1.push(Fact { t: z, v: 1 });
    lemma_facts_ext(a1, a3, f1);
    assert forall|b: Bk, v: Vw, p: Pt| #[trigger] mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, f0) && knows(w, b) implies exists|ch1: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, x, a3.ns@, f2, st, sv, b, v, p, ch1, o) by {
        reveal(oper_goes);
        let (ch1, o) = choose|ch1: Ch, o: Result<EV, Er>| #[trigger] oper_at(w, bd, x, a1.ns@, f1, st, sv, b, v, p, ch1, o);
        if let Ok(r) = o {
            crate::ef_take::lemma_under_env(w, ch1);
            let e = choose|e: EEnv| #[trigger] under(w, e, ch1);
            assert(oper(w.m, e, bd, p.c.mem, p.c.stk.last(), x) == o);
            lemma_oper_long(w.m, e, bd, p.c.mem, p.c.stk.last(), x, y, sv.ty, hi);
            assert(cks_ok(v, a1.ns@, b.q, sv.cs@, r.bs));
            lemma_second(v, a1.ns@, b.q, sv.cs@, r.bs, t, hi);
            assert(val(a3.ns@, b.q, z) == 1);
            crate::ef_apart::lemma_push(a3.ns@, b.q, f1, Fact { t: z, v: 1 });
            lemma_mir_ext(a1, a3, st, b, v, Pt { ch: ch1, ..p });
            lemma_cks_ext(a1, a3, v, b.q, sv.cs@, r.bs);
        }
        assert(oper_at(w, bd, x, a3.ns@, f2, st, sv, b, v, p, ch1, o));
    }
    reveal(oper_goes);
}

/// The fact is there.
fn said(fs: &Vec<Fact>, t: usize) -> (r: bool) {
    let mut i: usize = 0;
    while i < fs.len()
        decreases fs.len() - i,
    {
        if fs[i].t == t && fs[i].v == 1 { return true; }
        i += 1;
    }
    false
}

/// What the read of `y` says of the length read.
pub fn len_x(a: &mut Arena, c: &Dump, fs: Vec<Fact>, sv: &SV, Ghost(st): Ghost<SSt>, Ghost(bd): Ghost<Body>, Ghost(x): Ghost<Operand>, Ghost(y): Ghost<Place>, Ghost(n0): Ghost<Seq<Node>>, Ghost(f0): Ghost<Seq<Fact>>) -> (r: Vec<Fact>)
    requires old(a).wf(), cx_ok(*c), facts_in(old(a).ns@, fs@), cks_in(old(a).ns@, sv.cs@), st_in(old(a).ns@, st), x == Operand::Copy(y) || x == Operand::Move(y),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@),
        forall|w: Side| w.m == *c.m && oper_goes(w, bd, x, n0, f0, st, old(a).ns@, fs@, *sv) ==> #[trigger] oper_goes(w, bd, x, n0, f0, st, final(a).ns@, r@, *sv),
{
    let ghost a1 = *a;
    proof { lemma_ext_refl(a1); }
    if sv.cs.len() != 2 || sv.cs[0].n != 8 || sv.cs[1].n != 8 { return fs; }
    let t = match sv.cs[1].k { CK::Int(t) => t, _ => return fs };
    assert(ck_in(a1.ns@, sv.cs@[1]));
    // of a constant there is nothing to say
    if let Node::Const(_) = a.ns[t] { return fs; }
    let hi = match long_x(c, sv.ty) { Some(hi) => hi, None => return fs };
    let z = bin_c(a, Op::Lt, t, hi + 1, 8);
    proof {
        lemma_facts_ext(a1, *a, fs@);
        assert forall|w: Side| w.m == *c.m && oper_goes(w, bd, x, n0, f0, st, a1.ns@, fs@, *sv) implies #[trigger] oper_goes(w, bd, x, n0, f0, st, a.ns@, fs@, *sv) by { lemma_oper_ext(w, bd, x, n0, f0, st, a1, *a, fs@, *sv); }
    }
    if as_const(a, z).is_some() || said(&fs, z) { return fs; }
    let mut r = fs;
    r.push(Fact { t: z, v: 1 });
    proof {
        assert forall|q: Rho| #[trigger] val(a.ns@, q, z) == b2u(val(a1.ns@, q, t) <= hi) by {}
        assert forall|w: Side| w.m == *c.m && oper_goes(w, bd, x, n0, f0, st, a1.ns@, fs@, *sv) implies #[trigger] oper_goes(w, bd, x, n0, f0, st, a.ns@, r@, *sv) by { lemma_long_goes(w, bd, x, y, n0, f0, st, a1, *a, fs@, *sv, hi, t, z); }
    }
    r
}

} // verus!

//! **Who is called, and with what** (docs/x86/calls.md §2.1, stage E4): `ctmir::sem_eff_run`'s `target_of` and `drop` on terms. The callee of a named function,
//! the glue of a type and the sizes of a body's locals are read from the dump, so they are known when the checker runs.
//!
//! `None` is a refusal and says nothing. Refused: a call through a vtable or a function pointer, and the drop of a trait object.
#[cfg(verus_keep_ghost)]
use crate::abi_pass::byte_of;
#[cfg(verus_keep_ghost)]
use crate::abi_val::rd_le;
#[cfg(verus_keep_ghost)]
use crate::ef_begin::small;
#[cfg(verus_keep_ghost)]
use crate::ef_frame::{call_bytes, locals_fit};
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::ef_term::{args_ok, sizes_of};
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::*;
use crate::tv_term::*;
use ctmir::eval_tab::{t_drop_row, t_inst_idx};
use ctmir::mir::{Body, ConstantKind, InstanceKind, MirCrate, Operand, RigidTy, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::mir::{Call, GenericArgs};
#[cfg(verus_keep_ghost)]
use ctmir::sem::find;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{dec_pv, enc, enc_pv, part, Cfg, Er};
use ctmir::sem_eff::{EEnv, EFr, Mem, Pl, AB, EV, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_agree_b::{cap, lemma_enc_pv};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::oper;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_idem::{fit, normal, thm_param_bytes, thm_spread, thm_untuple};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::leaf_of;
use ctmir::sem_eff_run::Tgt;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{at, call, drop, panics, params, rust_call, target_of, untuple};
use ctmir::sem_eff_okx::x_rust_call;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::{off_at, szal, tnorm};
use ctmir::sem_eff_xl::x_leaf_of;
use ctmir::sem_eff_xr::x_panics;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xv::x_call_ix;
use ctmir::sem_eff_xt::{x_layout, x_off_at, x_offs_of, x_rigid, x_szal, Cx as Dump};
use vstd::prelude::*;

verus! {

// ---- values with their types ----

/// A typed value: `sem_eff::EV`.
pub struct SV { pub ty: Ty, pub cs: Vec<Ck> }

pub open spec fn sv_ok(v: Vw, ns: Seq<Node>, q: Rho, a: SV, x: EV) -> bool { a.ty == x.ty && cks_ok(v, ns, q, a.cs@, x.bs) }

pub open spec fn svs_ok(v: Vw, ns: Seq<Node>, q: Rho, a: Seq<SV>, x: Seq<EV>) -> bool { a.len() == x.len() && forall|i: int| 0 <= i < a.len() ==> sv_ok(v, ns, q, #[trigger] a[i], x[i]) }

pub open spec fn svs_in(ns: Seq<Node>, a: Seq<SV>) -> bool { forall|i: int| 0 <= i < a.len() ==> cks_in(ns, (#[trigger] a[i]).cs@) }

pub proof fn lemma_svs_ext(a: Arena, b: Arena, vs: Seq<SV>)
    requires ext(a, b), svs_in(a.ns@, vs),
    ensures svs_in(b.ns@, vs), forall|v: Vw, q: Rho, xs: Seq<EV>| #[trigger] svs_ok(v, a.ns@, q, vs, xs) ==> svs_ok(v, b.ns@, q, vs, xs),
{
    hide(cks_ok);
    hide(cks_in);
    assert forall|i: int| 0 <= i < vs.len() implies cks_in(b.ns@, (#[trigger] vs[i]).cs@) by { lemma_cks_ext(a, b, arbitrary(), arbitrary(), vs[i].cs@, seq![]); }
    assert forall|v: Vw, q: Rho, xs: Seq<EV>| #[trigger] svs_ok(v, a.ns@, q, vs, xs) implies svs_ok(v, b.ns@, q, vs, xs) by {
        assert forall|i: int| 0 <= i < vs.len() implies sv_ok(v, b.ns@, q, #[trigger] vs[i], xs[i]) by { assert(sv_ok(v, a.ns@, q, vs[i], xs[i])); lemma_cks_ext(a, b, v, q, vs[i].cs@, xs[i].bs); }
    }
}

// ---- a pointer as bytes ----

/// The eight bytes of a pointer.
pub fn ptr_ck(k: PK) -> (r: Ck)
    ensures r == pck(k),
{
    match k { PK::Word(t) => Ck { n: 8, k: CK::Word(t) }, PK::Own { ob, off } => Ck { n: 8, k: CK::Own { ob, off } } }
}

pub open spec fn pck(k: PK) -> Ck { match k { PK::Word(t) => Ck { n: 8, k: CK::Word(t) }, PK::Own { ob, off } => Ck { n: 8, k: CK::Own { ob, off } } } }

/// The bytes of a number are those of the word.
pub proof fn lemma_enc_bytes(w: u64, n: nat)
    requires n <= 8,
    ensures enc(w as nat, n, None).len() == n, forall|i: int| 0 <= i < n ==> #[trigger] enc(w as nat, n, None)[i] == AB::By(byte_of(w, i), None),
    decreases n,
{
    if n > 0 {
        let u = w / 256;
        lemma_enc_bytes(u, (n - 1) as nat);
        assert forall|i: int| 0 <= i < n implies #[trigger] enc(w as nat, n, None)[i] == AB::By(byte_of(w, i), None) by {
            if i > 0 { assert(enc(w as nat, n, None)[i] == enc(u as nat, (n - 1) as nat, None)[i - 1]); }
        }
    }
}

/// **A pointer's chunk is its bytes.**
pub proof fn lemma_ptr_ck(v: Vw, ns: Seq<Node>, q: Rho, k: PK, p: PV)
    requires pk_ok(v, ns, q, k, p), p.addr <= u64::MAX,
    ensures cks_ok(v, ns, q, seq![pck(k)], enc_pv(p)),
{
    let (bs, cs) = (enc_pv(p), seq![pck(k)]);
    ctmir::sem_eff_agree_b::lemma_enc(p.addr, 8, p.prov);
    assert(bs.len() == 8 && bs.take(8) =~= bs);
    assert(cs.drop_first().len() == 0 && bs.skip(8).len() == 0);
    assert(cks_ok(v, ns, q, cs.drop_first(), bs.skip(8)));
    assert(bs[0]->By_1 == p.prov);
    assert(cap(8) == 0x1_0000_0000_0000_0000) by (compute_only);
    lemma_enc_pv(p);
    if let PK::Word(t) = k {
        let w = val(ns, q, t);
        let rd = |i: int| byte_of(w, i);
        lemma_word_rd(w);
        if p.prov is None { lemma_enc_bytes(w, 8); }
        assert forall|i: int| 0 <= i < 8 implies #[trigger] byte_rep(v.kn, v.mem, v.l, bs, 0, i, rd) by {
            assert(word_of(0, i) == 0);
            assert(bs.subrange(0, 8) =~= bs);
        }
    }
}

// ---- the callee ----

/// `sem_eff::part` of a value.
pub fn cut_out(a: &mut Arena, cs: &Vec<Ck>, o: usize, z: usize) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cks_in(old(a).ns@, cs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(x) ==> cks_in(final(a).ns@, x@) && forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, old(a).ns@, q, cs@, bs) ==> cks_ok(v, final(a).ns@, q, x@, part(bs, o as nat, z as nat)),
{
    hide(cks_ok);
    let ghost a0 = *a;
    let (_, y) = match split(a, cs, 0, o) { Some(z) => z, None => return None };
    let ghost a1 = *a;
    let (x, _) = match split(a, &y, 0, z) { Some(z) => z, None => { proof { lemma_ext_trans(a0, a1, *a); } return None } };
    proof {
        lemma_ext_trans(a0, a1, *a);
        assert(cs@.skip(0) =~= cs@ && y@.skip(0) =~= y@);
        assert forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a0.ns@, q, cs@, bs) implies cks_ok(v, a.ns@, q, x@, part(bs, o as nat, z as nat)) by {
            assert(cks_ok(v, a1.ns@, q, y@, bs.skip(o as int)));
            assert(part(bs, o as nat, z as nat) =~= bs.skip(o as int).take(z as int));
        }
    }
    Some(x)
}

/// The fields of the tuple `v`, after those of `out`: `sem_eff_run::untuple`.
#[verifier::loop_isolation(false)]
pub fn fields(a: &mut Arena, c: &Dump, v: &SV, out: Vec<SV>) -> (r: Option<Vec<SV>>)
    requires old(a).wf(), cx_ok(*c), cks_in(old(a).ns@, v.cs@), svs_in(old(a).ns@, out@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(o) ==> svs_in(final(a).ns@, o@) && forall|w: Vw, q: Rho, x: EV, xs: Seq<EV>|
            #[trigger] sv_ok(w, old(a).ns@, q, *v, x) && #[trigger] svs_ok(w, old(a).ns@, q, out@, xs) ==> (untuple(*c.m, x) matches Ok(s) && svs_ok(w, final(a).ns@, q, o@, xs + s)),
{
    hide(cks_ok);
    hide(cks_in);
    let ghost (a0, o0, m) = (*a, out@, *c.m);
    let mut out = out;
    let (ts, l) = match (x_rigid(c, v.ty), x_layout(c, v.ty)) { (Some(RigidTy::Tuple(ts)), Some(l)) => (ts, l), _ => return None };
    let os = match x_offs_of(&l.fields) { Some(os) => os, None => return None };
    if os.len() != ts.len() { return None; }
    let ghost f = |bs: Seq<AB>, k: int| EV { ty: ts@[k], bs: part(bs, off_at(os@, k as nat)->Some_0, szal(m, ts@[k])->Some_0.0) };
    let mut k: usize = 0;
    while k < ts.len()
        invariant
            k <= ts@.len(), out@.len() == o0.len() + k, a.wf(), ext(a0, *a), svs_in(a.ns@, out@),
            forall|j: int| 0 <= j < k ==> szal(m, #[trigger] ts@[j]) is Some && off_at(os@, j as nat) is Some,
            forall|w: Vw, q: Rho, x: EV, xs: Seq<EV>| #[trigger] sv_ok(w, a0.ns@, q, *v, x) && #[trigger] svs_ok(w, a0.ns@, q, o0, xs) ==> svs_ok(w, a.ns@, q, out@, xs + Seq::new(k as nat, |j: int| f(x.bs, j))),
        decreases ts.len() - k,
    {
        let (z, o) = match (x_szal(c, ts[k]), x_off_at(os, k)) { (Some((z, _)), Some(o)) => (z, o), _ => return None };
        let ghost (a1, u) = (*a, out@);
        proof { lemma_cks_ext(a0, a1, arbitrary(), arbitrary(), v.cs@, seq![]); }
        let cs = match cut_out(a, &v.cs, o, z) { Some(x) => x, None => { proof { lemma_ext_trans(a0, a1, *a); } return None } };
        proof { lemma_ext_trans(a0, a1, *a); lemma_svs_ext(a1, *a, u); }
        out.push(SV { ty: ts[k], cs });
        proof {
            assert forall|i: int| 0 <= i < out@.len() implies cks_in(a.ns@, (#[trigger] out@[i]).cs@) by { if i < u.len() { assert(out@[i] == u[i]); } }
            assert forall|w: Vw, q: Rho, x: EV, xs: Seq<EV>| #[trigger] sv_ok(w, a0.ns@, q, *v, x) && #[trigger] svs_ok(w, a0.ns@, q, o0, xs)
                implies svs_ok(w, a.ns@, q, out@, xs + Seq::new((k + 1) as nat, |j: int| f(x.bs, j))) by {
                let (t0, t) = (xs + Seq::new(k as nat, |j: int| f(x.bs, j)), xs + Seq::new((k + 1) as nat, |j: int| f(x.bs, j)));
                assert(svs_ok(w, a1.ns@, q, u, t0));
                assert(svs_ok(w, a.ns@, q, u, t0));
                lemma_cks_ext(a0, a1, w, q, v.cs@, x.bs);
                assert(cks_ok(w, a.ns@, q, cs@, part(x.bs, o as nat, z as nat)));
                assert forall|i: int| 0 <= i < out@.len() implies sv_ok(w, a.ns@, q, #[trigger] out@[i], t[i]) by { if i < u.len() { assert(sv_ok(w, a.ns@, q, u[i], t0[i])); assert(t[i] == t0[i]); } }
            }
        }
        k += 1;
    }
    proof {
        assert forall|w: Vw, q: Rho, x: EV, xs: Seq<EV>| #[trigger] sv_ok(w, a0.ns@, q, *v, x) && #[trigger] svs_ok(w, a0.ns@, q, o0, xs)
            implies (untuple(m, x) matches Ok(s) && svs_ok(w, a.ns@, q, out@, xs + s)) by {
            let s = Seq::new(ts@.len(), |j: int| f(x.bs, j));
            assert(untuple(m, x) is Ok);
            assert(untuple(m, x)->Ok_0 =~= s);
        }
    }
    Some(out)
}

/// The type of a function that the MIR names: a constant without bytes.
pub fn named(c: &Dump, d: &Operand) -> (r: Option<Ty>)
    requires cx_ok(*c),
    ensures r matches Some(t) ==> forall|e: EEnv, b: Body, mem: Mem, fr: EFr| #[trigger] oper(*c.m, e, b, mem, fr, *d) == Ok::<EV, Er>(EV { ty: t, bs: seq![] }),
{
    match d {
        Operand::Constant(k) => match (&k.const_.kind, x_szal(c, k.const_.ty)) { (ConstantKind::ZeroSized, Some((0, _))) => Some(k.const_.ty), _ => None },
        _ => None,
    }
}

/// The arguments as `insts[j]` takes them.
pub open spec fn given(m: MirCrate, j: nat, vs: Seq<EV>) -> Result<Seq<EV>, Er> {
    if !rust_call(m.insts@[j as int]) { Ok(vs) } else if vs.len() == 0 { Err(Er::Unsup) } else { match untuple(m, vs.last()) { Ok(r) => Ok(vs.drop_last() + r), Err(r) => Err(r) } }
}

/// The type arguments of a call of the function that the type `t` names.
pub open spec fn call_args(m: MirCrate, t: Ty) -> Option<GenericArgs> { Some(m.calls@[find(m.calls@, |r: Call| r.fn_ty == t)->Some_0 as int].args) }

/// **The callee of a named function**: `target_of`. A call through a vtable is refused.
pub fn callee(c: &Dump, func: Ty) -> (r: Option<usize>)
    requires cx_ok(*c),
    ensures r matches Some(j) ==> j < c.m.insts@.len() && forall|e: EEnv, mem: Mem, f: EV, vs: Seq<EV>| f.ty == func ==>
        #[trigger] target_of(*c.m, e, mem, f, vs) == match given(*c.m, j as nat, vs) { Ok(tv) => Ok::<Tgt, Er>(Tgt { j: j as nat, vs: tv, g: call_args(*c.m, func) }), Err(r) => Err(r) },
{
    hide(untuple);
    if !matches!(x_rigid(c, func), Some(RigidTy::FnDef(_, _))) { return None; }
    let k = match x_call_ix(c, func) { Some(k) => k, None => return None };
    let id = match c.m.calls[k].resolved { Some(id) => id, None => return None };
    let j = match t_inst_idx(c.m, &c.tb, id) { Some(j) => j, None => return None };
    if matches!(c.m.insts[j].kind, InstanceKind::Virtual { .. }) { return None; }
    Some(j)
}

// ---- the arguments ----

/// The parameters of `b` have the types of `ws`.
pub open spec fn typed(b: Body, ws: Seq<SV>) -> bool { ws.len() == b.arg_count && b.arg_count < b.locals@.len() && forall|i: int| 0 <= i < ws.len() ==> b.locals@[i + 1].ty == (#[trigger] ws[i]).ty }

fn x_typed(b: &Body, ws: &Vec<SV>) -> (r: bool)
    ensures r == typed(*b, ws@),
{
    if ws.len() != b.arg_count || b.arg_count >= b.locals.len() { return false; }
    let mut i: usize = 0;
    while i < ws.len()
        invariant i <= ws@.len() < b.locals@.len(), forall|k: int| 0 <= k < i ==> b.locals@[k + 1].ty == (#[trigger] ws@[k]).ty,
        decreases ws@.len() - i,
    {
        if b.locals[i + 1].ty != ws[i].ty { proof { assert(b.locals@[i as int + 1].ty != ws@[i as int].ty); } return false; }
        i += 1;
    }
    true
}

/// `untuple` has a meaning at the type `t`.
pub fn x_untuples(c: &Dump, t: Ty) -> (r: bool)
    requires cx_ok(*c),
    ensures r ==> forall|x: EV| x.ty == t ==> #[trigger] untuple(*c.m, x) is Ok,
{
    let (ts, l) = match (x_rigid(c, t), x_layout(c, t)) { (Some(RigidTy::Tuple(ts)), Some(l)) => (ts, l), _ => return false };
    let os = match x_offs_of(&l.fields) { Some(os) => os, None => return false };
    if os.len() != ts.len() { return false; }
    let mut k: usize = 0;
    while k < ts.len()
        invariant k <= ts@.len(), cx_ok(*c), forall|j: int| 0 <= j < k ==> szal(*c.m, #[trigger] ts@[j]) is Some && off_at(os@, j as nat) is Some,
        decreases ts@.len() - k,
    {
        if x_szal(c, ts[k]).is_none() || x_off_at(os, k).is_none() { return false; }
        k += 1;
    }
    true
}

/// Each value is normal at its type.
pub open spec fn normals(m: MirCrate, xs: Seq<EV>) -> bool { forall|i: int| 0 <= i < xs.len() ==> normal(m, (#[trigger] xs[i]).ty, xs[i].bs) }

/// The parameters of a call of `insts[j]`, whose body is `b`, on `xs` begin with what `cs` describes.
pub open spec fn lands(m: MirCrate, j: nat, b: Body, xs: Seq<EV>, v: Vw, ns: Seq<Node>, q: Rho, cs: Seq<Vec<Ck>>) -> bool {
    match given(m, j, xs) { Ok(tv) => match call_bytes(m, b, tv) { Some(ys) => args_ok(v, ns, q, cs, ys), None => false }, Err(_) => false }
}

/// So it is, if `svs` describes the arguments.
pub open spec fn passes(m: MirCrate, j: nat, b: Body, n1: Seq<Node>, svs: Seq<SV>, n2: Seq<Node>, cs: Seq<Vec<Ck>>) -> bool {
    forall|v: Vw, q: Rho, xs: Seq<EV>| #[trigger] svs_ok(v, n1, q, svs, xs) && normals(m, xs) ==> lands(m, j, b, xs, v, n2, q, cs)
}

/// Arguments of the parameters' types are the bytes that the parameters begin with.
proof fn lemma_as_given(m: MirCrate, b: Body, v: Vw, ns: Seq<Node>, q: Rho, ws: Seq<SV>, tv: Seq<EV>, ps: Seq<EV>, cs: Seq<Vec<Ck>>)
    requires typed(b, ws), svs_ok(v, ns, q, ws, ps), normals(m, ps), params(m, b, tv) == Ok::<Seq<EV>, Er>(ps), cs.len() == ws.len(), forall|i: int| 0 <= i < cs.len() ==> (#[trigger] cs[i])@ == ws[i].cs@,
    ensures call_bytes(m, b, tv) matches Some(ys) && args_ok(v, ns, q, cs, ys),
{
    hide(cks_ok);
    hide(params);
    hide(tnorm);
    assert forall|i: int| 0 <= i < ps.len() implies b.locals@[i + 1].ty == (#[trigger] ps[i]).ty && normal(m, ps[i].ty, ps[i].bs) by { assert(sv_ok(v, ns, q, ws[i], ps[i])); }
    thm_param_bytes(m, b, ps, ps.len());
    let ys = Seq::new(ps.len(), |i: int| ps[i].bs);
    assert forall|i: int| 0 <= i < cs.len() implies cks_ok(v, ns, q, (#[trigger] cs[i])@, ys[i]) by { assert(sv_ok(v, ns, q, ws[i], ps[i])); }
}

/// The chunks of the values.
fn chunks(ws: &Vec<SV>) -> (r: Vec<Vec<Ck>>)
    ensures r@.len() == ws@.len(), forall|i: int| 0 <= i < r@.len() ==> (#[trigger] r@[i])@ == ws@[i].cs@,
{
    let mut r: Vec<Vec<Ck>> = Vec::new();
    let mut k: usize = 0;
    while k < ws.len()
        invariant k <= ws@.len(), r@.len() == k, forall|i: int| 0 <= i < k ==> (#[trigger] r@[i])@ == ws@[i].cs@,
        decreases ws@.len() - k,
    {
        let x = ws[k].cs.clone();
        assert(x@ =~= ws@[k as int].cs@);
        r.push(x);
        k += 1;
    }
    r
}

/// **The arguments as the callee's parameters begin with them.** No value is copied: each is normal at its type (`sem_eff_idem`), which must be the parameter's. The tuple
/// of a `rust-call` goes as its fields, or, to a body that makes it a tuple again (`spread_arg`), as it is.
pub fn passed(a: &mut Arena, c: &Dump, j: usize, b: &Body, svs: Vec<SV>) -> (r: Option<Vec<Vec<Ck>>>)
    requires old(a).wf(), cx_ok(*c), fit(*c.m), j < c.m.insts@.len(), svs_in(old(a).ns@, svs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(cs) ==> (forall|i: int| 0 <= i < cs@.len() ==> cks_in(final(a).ns@, (#[trigger] cs@[i])@)) && passes(*c.m, j as nat, *b, old(a).ns@, svs@, final(a).ns@, cs@),
{
    hide(cks_ok);
    hide(cks_in);
    hide(untuple);
    hide(fit);
    hide(tnorm);
    hide(params);
    hide(call_bytes);
    let ghost (a0, v0, m) = (*a, svs@, *c.m);
    if !x_rust_call(&c.m.insts[j]) {
        if b.spread_arg.is_some() || !x_typed(b, &svs) { return None; }
        let cs = chunks(&svs);
        proof {
            assert forall|v: Vw, q: Rho, xs: Seq<EV>| #[trigger] svs_ok(v, a0.ns@, q, v0, xs) && normals(m, xs) implies lands(m, j as nat, *b, xs, v, a.ns@, q, cs@) by {
                assert(params(m, *b, xs) == Ok::<Seq<EV>, Er>(xs)) by { reveal(params); }
                lemma_as_given(m, *b, v, a.ns@, q, v0, xs, xs, cs@);
            }
        }
        return Some(cs);
    }
    if svs.len() == 0 { return None; }
    if let Some(l) = b.spread_arg {
        let t = svs[svs.len() - 1].ty;
        if l != b.arg_count || !x_typed(b, &svs) || !x_untuples(c, t) { return None; }
        let cs = chunks(&svs);
        proof {
            assert forall|v: Vw, q: Rho, xs: Seq<EV>| #[trigger] svs_ok(v, a0.ns@, q, v0, xs) && normals(m, xs) implies lands(m, j as nat, *b, xs, v, a.ns@, q, cs@) by {
                let k = v0.len() - 1;
                assert(sv_ok(v, a0.ns@, q, v0[k], xs[k]));
                assert(b.locals@[k + 1].ty == v0[k].ty);
                assert(normal(m, xs[k].ty, xs[k].bs));
                assert(untuple(m, xs.last()) is Ok);
                thm_spread(m, *b, xs);
                lemma_as_given(m, *b, v, a.ns@, q, v0, given(m, j as nat, xs)->Ok_0, xs, cs@);
            }
        }
        return Some(cs);
    }
    let mut svs = svs;
    let last = match svs.pop() { Some(v) => v, None => return None };
    proof {
        assert(last == v0.last() && svs@ == v0.drop_last());
        assert(cks_in(a.ns@, v0[v0.len() - 1].cs@));
        assert forall|i: int| 0 <= i < svs@.len() implies cks_in(a.ns@, (#[trigger] svs@[i]).cs@) by { assert(svs@[i] == v0[i]); }
    }
    let ghost v1 = svs@;
    let ws = match fields(a, c, &last, svs) { Some(w) => w, None => return None };
    if !x_typed(b, &ws) { return None; }
    let ghost w0 = ws@;
    let cs = chunks(&ws);
    proof {
        assert forall|i: int| 0 <= i < cs@.len() implies cks_in(a.ns@, (#[trigger] cs@[i])@) by { assert(cks_in(a.ns@, w0[i].cs@)); }
        assert forall|v: Vw, q: Rho, xs: Seq<EV>| #[trigger] svs_ok(v, a0.ns@, q, v0, xs) && normals(m, xs) implies lands(m, j as nat, *b, xs, v, a.ns@, q, cs@) by {
            let k = v0.len() - 1;
            assert(sv_ok(v, a0.ns@, q, v0[k], xs[k]));
            assert(svs_ok(v, a0.ns@, q, v1, xs.drop_last())) by { assert forall|i: int| 0 <= i < v1.len() implies sv_ok(v, a0.ns@, q, #[trigger] v1[i], xs.drop_last()[i]) by { assert(sv_ok(v, a0.ns@, q, v0[i], xs[i])); } }
            assert(untuple(m, xs.last()) is Ok);
            let (fs, tv) = (untuple(m, xs.last())->Ok_0, xs.drop_last() + untuple(m, xs.last())->Ok_0);
            assert(normal(m, xs[k].ty, xs[k].bs));
            thm_untuple(m, xs.last());
            assert(normals(m, tv)) by { assert forall|i: int| 0 <= i < tv.len() implies normal(m, (#[trigger] tv[i]).ty, tv[i].bs) by { if i < k { assert(tv[i] == xs[i]); } else { assert(tv[i] == fs[i - k]); } } }
            assert(params(m, *b, tv) == Ok::<Seq<EV>, Er>(tv)) by { reveal(params); }
            lemma_as_given(m, *b, v, a.ns@, q, w0, tv, tv, cs@);
        }
    }
    Some(cs)
}

// ---- drops ----

/// What a drop does: nothing, or a call of the glue `insts[j]`.
pub enum To { Skip, Glue(usize) }

/// The glue is called on the place's address.
pub open spec fn glue_tgt(j: nat, pl: Pl) -> Tgt { Tgt { j, vs: seq![EV { ty: pl.ty, bs: match pl.meta { Some(d) => enc_pv(pl.p) + enc_pv(d), None => enc_pv(pl.p) } }], g: None } }

/// **A drop** of a place of type `t`.
pub fn drop_to(c: &Dump, t: Ty) -> (r: Option<To>)
    requires cx_ok(*c),
    ensures
        r matches Some(To::Skip) ==> forall|e: EEnv, c0: Cfg, mem: Mem, fr: EFr, pl: Pl, k: nat| pl.ty == t ==> #[trigger] drop(*c.m, e, c0, mem, fr, pl, k) == at(c0, mem, fr, k),
        r matches Some(To::Glue(j)) ==> j < c.m.insts@.len()
            && forall|e: EEnv, c0: Cfg, mem: Mem, fr: EFr, pl: Pl, k: nat| pl.ty == t ==> #[trigger] drop(*c.m, e, c0, mem, fr, pl, k) == call(*c.m, e, c0, mem, fr, glue_tgt(j as nat, pl), None, Some(k)),
{
    hide(call);
    if matches!(x_rigid(c, t), Some(RigidTy::Dynamic(_, _))) { return None; }
    match t_drop_row(c.m, &c.tb, t) {
        Some(d) => if d.empty { Some(To::Skip) } else { match t_inst_idx(c.m, &c.tb, d.glue) { Some(j) => Some(To::Glue(j)), None => None } },
        None => None,
    }
}

/// The glue's argument.
pub fn glue_arg(p: &SPl) -> (r: SV)
    ensures
        r.ty == p.ty, forall|ns: Seq<Node>| #[trigger] pl_in(ns, *p) ==> cks_in(ns, r.cs@),
        forall|v: Vw, ns: Seq<Node>, q: Rho, pl: Pl, j: nat| #[trigger] pl_ok(v, ns, q, *p, pl) && pl.p.addr <= u64::MAX && (pl.meta matches Some(d) ==> d.addr <= u64::MAX)
            ==> sv_ok(v, ns, q, r, #[trigger] glue_tgt(j, pl).vs[0]),
{
    let mut cs: Vec<Ck> = Vec::new();
    cs.push(ptr_ck(p.p));
    if let Some(d) = p.meta { cs.push(ptr_ck(d)); }
    let r = SV { ty: p.ty, cs };
    proof {
        assert forall|v: Vw, ns: Seq<Node>, q: Rho, pl: Pl, j: nat| #[trigger] pl_ok(v, ns, q, *p, pl) && pl.p.addr <= u64::MAX && (pl.meta matches Some(d) ==> d.addr <= u64::MAX)
            implies sv_ok(v, ns, q, r, #[trigger] glue_tgt(j, pl).vs[0]) by {
            lemma_ptr_ck(v, ns, q, p.p, pl.p);
            let x = enc_pv(pl.p);
            ctmir::sem_eff_agree_b::lemma_enc(pl.p.addr, 8, pl.p.prov);
            if let (Some(d), Some(y)) = (p.meta, pl.meta) {
                lemma_ptr_ck(v, ns, q, d, y);
                let bs = x + enc_pv(y);
                assert(bs.take(8) =~= x && bs.skip(8) =~= enc_pv(y));
                lemma_cks_cat(v, ns, q, seq![pck(p.p)], seq![pck(d)], bs, 8);
                assert(cs@ =~= seq![pck(p.p)] + seq![pck(d)]);
            } else { assert(cs@ =~= seq![pck(p.p)]); }
        }
    }
    r
}

// ---- the body ----

/// The body that a call of `insts[j]` runs, where the semantics has no meaning of its own for it.
pub fn body_of<'a>(c: &Dump<'a>, j: usize) -> (r: Option<&'a Body>)
    requires j < c.m.insts@.len(),
    ensures r matches Some(b) ==> ({
        let i = c.m.insts@[j as int];
        (i.kind is Item || i.kind is Shim) && i.body == Some(*b) && leaf_of(i) is None && !panics(i)
    }),
{
    let x = &c.m.insts[j];
    if !matches!(x.kind, InstanceKind::Item | InstanceKind::Shim) || x_leaf_of(x).is_some() || x_panics(x) { return None; }
    x.body.as_ref()
}

/// The sizes of the locals, if each fits its stretch of addresses.
pub fn sizes(c: &Dump, b: &Body) -> (r: Option<Vec<(usize, u64)>>)
    requires cx_ok(*c),
    ensures r matches Some(zs) ==> sizes_of(*c.m, *b, zs@) && locals_fit(*c.m, *b),
{
    let mut zs: Vec<(usize, u64)> = Vec::new();
    let mut x: usize = 0;
    while x < b.locals.len()
        invariant
            cx_ok(*c), x <= b.locals@.len(), zs@.len() == x,
            forall|y: int| 0 <= y < x ==> (szal(*c.m, (#[trigger] b.locals@[y]).ty) matches Some((n, al)) && n == zs@[y].0 && al == zs@[y].1 && small(n, al)),
        decreases b.locals@.len() - x,
    {
        let (z, al) = match x_szal(c, b.locals[x].ty) { Some(p) => p, None => return None };
        if z > 0x8_0000 || al == 0 || 4096 % al != 0 { return None; }
        zs.push((z, al));
        x += 1;
    }
    Some(zs)
}

} // verus!

//! **Who is called, and with what** (docs/x86/calls.md §2.1, stage E4): `ctmir::sem_eff_run`'s `target_of` and `drop` on terms. The callee of a named function,
//! the glue of a type and the sizes of a body's locals are read from the dump, so they are known when the checker runs.
//!
//! `None` is a refusal and says nothing. Refused: a call through a vtable or a function pointer, the drop of a trait object, and a body that takes its last
//! arguments as one tuple (`spread_arg`).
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
use ctmir::mir::{Body, InstanceKind, MirCrate, RigidTy, Ty};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{dec_pv, enc, enc_pv, part, Cfg, Er};
use ctmir::sem_eff::{EEnv, EFr, Mem, Pl, AB, EV, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_agree_b::{cap, lemma_enc_pv};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::leaf_of;
use ctmir::sem_eff_run::Tgt;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{at, call, drop, panics, param_bytes, params, target_of, untuple};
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
fn fields(a: &mut Arena, c: &Dump, v: &SV, out: Vec<SV>) -> (r: Option<Vec<SV>>)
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

/// **The callee of a named function**, and the arguments as it takes them: `target_of`.
pub fn target(a: &mut Arena, c: &Dump, func: Ty, vs: Vec<SV>) -> (r: Option<(usize, Vec<SV>)>)
    requires old(a).wf(), cx_ok(*c), svs_in(old(a).ns@, vs@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((j, ws)) ==> j < c.m.insts@.len() && svs_in(final(a).ns@, ws@) && forall|v: Vw, q: Rho, e: EEnv, f: EV, xs: Seq<EV>| f.ty == func && #[trigger] svs_ok(v, old(a).ns@, q, vs@, xs)
            ==> (#[trigger] target_of(*c.m, e, v.mem, f, xs) matches Ok(t) && t.j == j && svs_ok(v, final(a).ns@, q, ws@, t.vs)),
{
    hide(cks_ok);
    hide(cks_in);
    hide(untuple);
    if !matches!(x_rigid(c, func), Some(RigidTy::FnDef(_, _))) { return None; }
    let k = match x_call_ix(c, func) { Some(k) => k, None => return None };
    let id = match c.m.calls[k].resolved { Some(id) => id, None => return None };
    let j = match t_inst_idx(c.m, &c.tb, id) { Some(j) => j, None => return None };
    let x = &c.m.insts[j];
    if matches!(x.kind, InstanceKind::Virtual { .. }) { return None; }
    if !x_rust_call(x) { return Some((j, vs)); }
    let ghost (a0, v0) = (*a, vs@);
    let mut vs = vs;
    let last = match vs.pop() { Some(v) => v, None => return None };
    proof {
        assert(last == v0.last() && vs@ == v0.drop_last());
        assert(cks_in(a.ns@, v0[v0.len() - 1].cs@));
        assert forall|i: int| 0 <= i < vs@.len() implies cks_in(a.ns@, (#[trigger] vs@[i]).cs@) by { assert(vs@[i] == v0[i]); }
    }
    let ghost v1 = vs@;
    let ws = match fields(a, c, &last, vs) { Some(w) => w, None => return None };
    proof {
        assert forall|v: Vw, q: Rho, e: EEnv, f: EV, xs: Seq<EV>| f.ty == func && #[trigger] svs_ok(v, a0.ns@, q, v0, xs) implies
            (#[trigger] target_of(*c.m, e, v.mem, f, xs) matches Ok(t) && t.j == j && svs_ok(v, a.ns@, q, ws@, t.vs)) by {
            assert(sv_ok(v, a0.ns@, q, v0[v0.len() - 1], xs[v0.len() - 1]));
            assert(svs_ok(v, a0.ns@, q, v1, xs.drop_last())) by { assert forall|i: int| 0 <= i < v1.len() implies sv_ok(v, a0.ns@, q, #[trigger] v1[i], xs.drop_last()[i]) by { assert(sv_ok(v, a0.ns@, q, v0[i], xs[i])); } }
            assert(untuple(*c.m, xs.last()) is Ok);
        }
    }
    Some((j, ws))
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
        (i.kind is Item || i.kind is Shim) && i.body == Some(*b) && leaf_of(i) is None && !panics(i) && b.spread_arg is None
    }),
{
    let x = &c.m.insts[j];
    if !matches!(x.kind, InstanceKind::Item | InstanceKind::Shim) || x_leaf_of(x).is_some() || x_panics(x) { return None; }
    match &x.body { Some(b) => if b.spread_arg.is_none() { Some(b) } else { None }, None => None }
}

/// The sizes of the locals, if each fits its stretch of addresses.
pub fn sizes(c: &Dump, b: &Body) -> (r: Option<Vec<usize>>)
    requires cx_ok(*c),
    ensures r matches Some(zs) ==> sizes_of(*c.m, *b, zs@) && locals_fit(*c.m, *b),
{
    let mut zs: Vec<usize> = Vec::new();
    let mut x: usize = 0;
    while x < b.locals.len()
        invariant
            cx_ok(*c), x <= b.locals@.len(), zs@.len() == x,
            forall|y: int| 0 <= y < x ==> (szal(*c.m, (#[trigger] b.locals@[y]).ty) matches Some((n, al)) && n == zs@[y] && small(n, al)),
        decreases b.locals@.len() - x,
    {
        let (z, al) = match x_szal(c, b.locals[x].ty) { Some(p) => p, None => return None };
        if z > 0x8000_0000 || al == 0 || 4096 % al != 0 { return None; }
        zs.push(z);
        x += 1;
    }
    Some(zs)
}

/// The arguments as the callee's locals begin with them, once each is what a copy at the parameter's type gives (`xs[i]`; docs/x86/bytes.md §2, `ef_norm`).
pub proof fn lemma_call_bytes(m: MirCrate, b: Body, vs: Seq<EV>, xs: Seq<Seq<AB>>)
    requires
        b.spread_arg is None, vs.len() == b.arg_count, b.arg_count < b.locals@.len(), xs.len() == vs.len(),
        forall|i: int| 0 <= i < vs.len() ==> szal(m, b.locals@[i + 1].ty) == Some(((#[trigger] vs[i]).bs.len(), szal(m, b.locals@[i + 1].ty)->Some_0.1)) && tnorm(m, b.locals@[i + 1].ty, vs[i].bs) == Ok::<Seq<AB>, Er>(xs[i]),
    ensures call_bytes(m, b, vs) == Some(xs),
{
    lemma_param_bytes(m, b, vs, xs, vs.len());
    assert(xs.take(vs.len() as int) =~= xs);
}

proof fn lemma_param_bytes(m: MirCrate, b: Body, vs: Seq<EV>, xs: Seq<Seq<AB>>, n: nat)
    requires
        n <= vs.len(), vs.len() < b.locals@.len(), xs.len() == vs.len(),
        forall|i: int| 0 <= i < vs.len() ==> szal(m, b.locals@[i + 1].ty) == Some(((#[trigger] vs[i]).bs.len(), szal(m, b.locals@[i + 1].ty)->Some_0.1)) && tnorm(m, b.locals@[i + 1].ty, vs[i].bs) == Ok::<Seq<AB>, Er>(xs[i]),
    ensures param_bytes(m, b, vs, n) == Ok::<Seq<Seq<AB>>, Er>(xs.take(n as int)),
    decreases n,
{
    hide(tnorm);
    if n > 0 {
        lemma_param_bytes(m, b, vs, xs, (n - 1) as nat);
        assert(vs[n - 1].bs.len() == vs[n - 1].bs.len());
        assert(xs.take(n as int) =~= xs.take(n - 1).push(xs[n - 1]));
    } else { assert(xs.take(0) =~= seq![]); }
}

} // verus!

//! **`Discriminant` of a place, on terms** (docs/x86/bytes.md §2, stage E3): the bytes of the tag, from a seen object or a private one, and of them the discriminant (`ef_rvp`).
//!
//! Only the tag is read, not the whole value: `ctmir::sem_eff_ev::rdiscr` reads all of it, but its other bytes do not matter. A tag of numbers in which there are bytes of a pointer
//! is undefined (`tag_good`), so a tag that is no pointer is read as numbers.
use crate::ef_callee::cut_out;
#[cfg(verus_keep_ghost)]
use crate::ef_frame::firm;
#[cfg(verus_keep_ghost)]
use crate::ef_load::{lemma_aligned, src};
use crate::ef_load::loaded;
#[cfg(verus_keep_ghost)]
use crate::ef_mem::{lemma_part, thm_load};
#[cfg(verus_keep_ghost)]
use crate::ef_place::{lemma_seats, lemma_wrap_id, lemma_wraps, owned, seats};
use crate::ef_place::load_own;
#[cfg(verus_keep_ghost)]
use crate::ef_rv::done;
use crate::ef_rvp::*;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_state::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::*;
#[cfg(verus_keep_ghost)]
use crate::abi_val::mem_rd;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::tv_mem::{lemma_lmem_ext, lmem};
use crate::tv_mem::{Rg, Wr};
#[cfg(verus_keep_ghost)]
use crate::tv_sym::pin;
use crate::tv_term::*;
use ctmir::mir::{Primitive, Scalar, Ty, VariantsShape};
#[cfg(verus_keep_ghost)]
use ctmir::mir::MirCrate;
#[cfg(verus_keep_ghost)]
use ctmir::sem::{adt_row, layout};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{load, part, EEnv, Er, Mem, Pl, AB};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::{clean, has_prov, ptr_tag, rdiscr};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::{active, szal, tag_at};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::{x_layout, x_szal, Cx as Dump};
#[cfg(verus_keep_ghost)]
use crate::ef_bare::*;
use vstd::prelude::*;

verus! {

/// **What `mir_ok` says of the memory**, for the lemmas on values: the machine has it, every object has an address, and the private objects are locals.
pub proof fn lemma_whole(ns: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt)
    requires mir_ok(ns, st, b, v, p),
    ensures
        p.c.mem == v.mem, seats(v.kn, v.mem, v.l), owned(v), pin(b.q, b.lay, b.s0), no_x(b.q.gs), obs_ok(v, ns, b.q, st.obs@),
        ({ let s = virt(cx_of(b, v), ns, b.q, st.log@); mem_rep(v.kn, v.mem, v.l, s) && s.mem == lmem(ns, b.q, st.log@) }),
{
    hide(mem_rep);
    reveal(pinned);
    reveal(firm);
    lemma_seats(v.kn, v.mem, v.l, virt(cx_of(b, v), ns, b.q, st.log@));
}

/// The tag is a pointer.
fn x_ptr_tag(c: &Dump, t: Ty) -> (r: Option<bool>)
    requires cx_ok(*c),
    ensures r matches Some(k) ==> layout(*c.m, t) matches Some(l) && k == ptr_tag(l),
{
    let l = x_layout(c, t)?;
    Some(match &l.variants { VariantsShape::Multiple { tag: Scalar::Initialized { value: Primitive::Pointer(_), .. }, .. } => true, _ => false })
}

/// A tag that is not clean is undefined.
proof fn lemma_dirty(m: MirCrate, t: Ty, bs: Seq<AB>, dt: Ty)
    requires discr_ty(m, t, dt), adt_row(m, t)->Some_0.kind is Enum, layout(m, t) matches Some(l) && l.variants is Multiple && tag_at(l) is Some, !tag_good(m, t, bs),
    ensures discr_bs(m, t, bs, dt) matches Err(r) && r is Ub,
{
    hide(clean);
}

proof fn lemma_off(m: Map<u64, u8>, a: u64, t: u64, off: nat, i: int)
    requires 0 <= i <= u64::MAX, t == wrap(a + off),
    ensures mem_rd(m, t as int)(i) == mem_rd(m, a as int)(off + i),
{
    hide(wrap);
    lemma_wrap_id(i as u64);
    lemma_wraps(a + off, i);
    assert(a + off + i == a + (off + i));
}

/// The tag of what is at the word `x`, seen from its own first byte.
proof fn lemma_tag_src(v: Vw, ns: Seq<Node>, q: Rho, log: Seq<Wr>, x: usize, t: usize, bs: Seq<AB>, ph: nat, off: nat, k: nat, plain: bool)
    requires
        bytes_rep(v.kn, v.mem, v.l, bs, ph, mem_rd(lmem(ns, q, log), val(ns, q, x) as int)), off + k <= bs.len(), k <= u64::MAX, val(ns, q, t) == wrap(val(ns, q, x) + off),
        if plain { forall|i: int| 0 <= i < k ==> !has_prov(#[trigger] part(bs, off, k)[i]) } else { (ph + off) % 8 == 0 },
    ensures src(v, ns, q, log, t, part(bs, off, k), (ph + off) as nat, plain),
{
    hide(bytes_rep);
    hide(lmem);
    hide(wrap);
    hide(val);
    hide(mem_rd);
    let (m, a) = (lmem(ns, q, log), val(ns, q, x));
    let (f, g) = (mem_rd(m, a as int), mem_rd(m, val(ns, q, t) as int));
    assert forall|i: int| 0 <= i < k implies #[trigger] g(i) == f(off + i) by { lemma_off(m, a, val(ns, q, t), off, i); }
    lemma_part(v.kn, v.mem, v.l, bs, ph, off as int, k as int, f, g);
}

/// What `tag_seen` and `tag_own` claim of the chunks `cs`: they are the tag's, unless it is not clean.
pub open spec fn tag_told(m: MirCrate, ns: Seq<Node>, n2: Seq<Node>, fs: Seq<Fact>, st: SSt, d: SPl, w: Dw, cs: Seq<Ck>) -> bool {
    let (n, al) = szal(m, d.ty)->Some_0;
    forall|b: Bk, v: Vw, p: Pt, pl: Pl, bs: Seq<AB>| #![trigger mir_ok(ns, st, b, v, p), pl_ok(v, ns, b.q, d, pl), cks_ok(v, n2, b.q, cs, tag_bs(w, bs))]
        mir_ok(ns, st, b, v, p) && facts_ok(ns, b.q, fs) && pl_ok(v, ns, b.q, d, pl) && load(false, v.mem, pl.p, n, al) == Ok::<Seq<AB>, Er>(bs) && tag_good(m, d.ty, bs) ==> cks_ok(v, n2, b.q, cs, tag_bs(w, bs))
}

proof fn lemma_seen_at(m: MirCrate, ns: Seq<Node>, a1: Arena, a2: Arena, fs: Seq<Fact>, st: SSt, d: SPl, x: usize, t: usize, off: usize, k: usize, cs: Seq<Ck>, np: bool, b: Bk, v: Vw, p: Pt, pl: Pl, bs: Seq<AB>)
    requires
        szal(m, d.ty) matches Some((n, al)) && n > 0 && off + k <= n && load(false, v.mem, pl.p, n, al) == Ok::<Seq<AB>, Er>(bs) && (!np ==> al % 8 == 0 && off % 8 == 0),
        layout(m, d.ty) matches Some(l) && np == !ptr_tag(l) && (tag_at(l) matches Some(y) && y.0 == off && y.1 == k),
        mir_ok(ns, st, b, v, p), pl_ok(v, ns, b.q, d, pl), d.p == (PK::Word(x)), tag_good(m, d.ty, bs), val(a1.ns@, b.q, t) == wrap(val(ns, b.q, x) + off),
        val(a1.ns@, b.q, x) == val(ns, b.q, x), lmem(a1.ns@, b.q, st.log@) == lmem(ns, b.q, st.log@), facts_ok(a1.ns@, b.q, fs),
        forall|u: Seq<AB>, ph: nat| #[trigger] src(v, a1.ns@, b.q, st.log@, t, u, ph, np) && u.len() == k ==> cks_ok(v, a2.ns@, b.q, cs, u.skip(0)),
    ensures cks_ok(v, a2.ns@, b.q, cs, part(bs, off as nat, k as nat)),
{
    hide(mir_ok);
    hide(mem_rep);
    hide(bytes_rep);
    hide(ptr_rep);
    hide(cks_ok);
    hide(lmem);
    hide(src);
    hide(val);
    hide(wrap);
    hide(mem_rd);
    hide(load);
    hide(tag_good);
    hide(ptr_tag);
    hide(tag_at);
    let (n, al) = szal(m, d.ty)->Some_0;
    lemma_at_word(ns, st, b, v, p, pl, x, n, al);
    if !np { lemma_aligned(pl.p.addr, al); } else { lemma_no_ptr(m, d.ty, bs, off as nat, k as nat); }
    lemma_tag_src(v, a1.ns@, b.q, st.log@, x, t, bs, pl.p.addr, off as nat, k as nat, np);
    let u = part(bs, off as nat, k as nat);
    assert(u.skip(0) =~= u);
}

/// A clean tag that is no pointer has no byte of one.
proof fn lemma_no_ptr(m: MirCrate, t: Ty, bs: Seq<AB>, off: nat, k: nat)
    requires layout(m, t) matches Some(l) && !ptr_tag(l) && (tag_at(l) matches Some(y) && y.0 == off && y.1 == k), tag_good(m, t, bs),
    ensures forall|i: int| 0 <= i < part(bs, off, k).len() ==> !has_prov(#[trigger] part(bs, off, k)[i]),
{
}

/// What is at a word that `pl` is at.
proof fn lemma_at_word(ns: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt, pl: Pl, x: usize, n: nat, al: nat)
    requires mir_ok(ns, st, b, v, p), pk_ok(v, ns, b.q, PK::Word(x), pl.p), n > 0, load(false, v.mem, pl.p, n, al) is Ok,
    ensures
        al > 0 && pl.p.addr % al == 0, load(false, v.mem, pl.p, n, al)->Ok_0.len() == n,
        bytes_rep(v.kn, v.mem, v.l, load(false, v.mem, pl.p, n, al)->Ok_0, pl.p.addr, mem_rd(lmem(ns, b.q, st.log@), val(ns, b.q, x) as int)),
{
    hide(mir_ok);
    hide(mem_rep);
    hide(bytes_rep);
    hide(ptr_rep);
    hide(lmem);
    hide(val);
    hide(mem_rd);
    lemma_whole(ns, st, b, v, p);
    thm_load(v.kn, v.mem, v.l, virt(cx_of(b, v), ns, b.q, st.log@), false, pl.p, n, al, val(ns, b.q, x) as nat);
}

/// The tag of the value at the word `x`. Refused: a pointer as a tag that is not in a word of its own.
fn tag_seen(a: &mut Arena, c: &Dump, fs: &Vec<Fact>, st: &SSt, d: &SPl, x: usize, off: usize, k: usize) -> (r: Option<Vec<Ck>>)
    requires
        old(a).wf(), cx_ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st), pl_in(old(a).ns@, *d), d.p == PK::Word(x),
        layout(*c.m, d.ty) matches Some(l) && (tag_at(l) matches Some(y) && y.0 == off && y.1 == k),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(cs) ==> szal(*c.m, d.ty) is Some && cks_in(final(a).ns@, cs@) && tag_told(*c.m, old(a).ns@, final(a).ns@, fs@, *st, *d, Dw::Tag { off, n: k }, cs@),
{
    hide(mir_ok);
    hide(cks_ok);
    hide(src);
    hide(lmem);
    hide(pin);
    let (n, al) = x_szal(c, d.ty)?;
    let ptr = x_ptr_tag(c, d.ty)?;
    let np = !ptr;
    if n == 0 || off > n || k > n - off || ptr && (al % 8 != 0 || off % 8 != 0) { return None; }
    let ghost a0 = *a;
    let t = bin_c(a, Op::Add, x, off as u64, 8);
    let ghost a1 = *a;
    proof {
        lemma_ext(a0, a1);
        crate::tv_cut::lemma_facts_ext(a0, a1, fs@);
        lemma_lmem_ext(a0, a1, rho0(), st.log@);
    }
    let r = loaded(a, fs, &st.log, t, 0, k, np, 16);
    proof {
        lemma_ext_trans(a0, a1, *a);
        if r is Some {
            let cs = r->Some_0;
            assert forall|b: Bk, v: Vw, p: Pt, pl: Pl, bs: Seq<AB>| #![trigger mir_ok(a0.ns@, *st, b, v, p), pl_ok(v, a0.ns@, b.q, *d, pl), cks_ok(v, a.ns@, b.q, cs@, tag_bs(Dw::Tag { off, n: k }, bs))]
                mir_ok(a0.ns@, *st, b, v, p) && facts_ok(a0.ns@, b.q, fs@) && pl_ok(v, a0.ns@, b.q, *d, pl) && load(false, v.mem, pl.p, n as nat, al as nat) == Ok::<Seq<AB>, Er>(bs) && tag_good(*c.m, d.ty, bs)
                    implies cks_ok(v, a.ns@, b.q, cs@, tag_bs(Dw::Tag { off, n: k }, bs)) by {
                lemma_whole(a0.ns@, *st, b, v, p);
                lemma_lmem_ext(a0, a1, b.q, st.log@);
                assert(facts_ok(a1.ns@, b.q, fs@));
                assert forall|u: Seq<AB>, ph: nat| #[trigger] src(v, a1.ns@, b.q, st.log@, t, u, ph, np) && u.len() == k implies cks_ok(v, a.ns@, b.q, cs@, u.skip(0)) by { assert(pin(b.q, b.lay, b.s0)); }
                lemma_seen_at(*c.m, a0.ns@, a1, *a, fs@, *st, *d, x, t, off, k, cs@, np, b, v, p, pl, bs);
            }
        }
    }
    r
}

/// The tag of the value `d`, `at` bytes into a private object.
fn tag_own(a: &mut Arena, c: &Dump, Ghost(fs): Ghost<Seq<Fact>>, st: &SSt, d: &SPl, ob: usize, at: usize, off: usize, k: usize) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), cx_ok(*c), st_in(old(a).ns@, *st), pl_in(old(a).ns@, *d), d.p == (PK::Own { ob, off: at }),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(cs) ==> szal(*c.m, d.ty) is Some && cks_in(final(a).ns@, cs@) && tag_told(*c.m, old(a).ns@, final(a).ns@, fs, *st, *d, Dw::Tag { off, n: k }, cs@),
{
    hide(mir_ok);
    hide(cks_ok);
    let (n, al) = x_szal(c, d.ty)?;
    let ghost a0 = *a;
    let all = load_own(a, &st.obs, ob, at, n)?;
    let ghost a1 = *a;
    let r = cut_out(a, &all, off, k);
    proof {
        lemma_ext_trans(a0, a1, *a);
        if r is Some {
            let cs = r->Some_0;
            assert forall|b: Bk, v: Vw, p: Pt, pl: Pl, bs: Seq<AB>| #![trigger mir_ok(a0.ns@, *st, b, v, p), pl_ok(v, a0.ns@, b.q, *d, pl), cks_ok(v, a.ns@, b.q, cs@, tag_bs(Dw::Tag { off, n: k }, bs))]
                mir_ok(a0.ns@, *st, b, v, p) && pl_ok(v, a0.ns@, b.q, *d, pl) && load(false, v.mem, pl.p, n as nat, al as nat) == Ok::<Seq<AB>, Er>(bs)
                    implies cks_ok(v, a.ns@, b.q, cs@, tag_bs(Dw::Tag { off, n: k }, bs)) by {
                lemma_whole(a0.ns@, *st, b, v, p);
                assert(pk_ok(v, a0.ns@, b.q, PK::Own { ob, off: at }, pl.p));
                assert(cks_ok(v, a1.ns@, b.q, all@, bs));
            }
        }
    }
    r
}

/// **`Discriminant(d)`** at the type `dt`: chunks of the value, and the facts `fs` with what the tag says if the discriminant is defined.
pub fn rdiscr_rv(a: &mut Arena, c: &Dump, fs: &Vec<Fact>, st: &SSt, d: &SPl, dt: Ty) -> (r: Option<(Vec<Ck>, Vec<Fact>)>)
    requires old(a).wf(), cx_ok(*c), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st), pl_in(old(a).ns@, *d),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((z, g)) ==> cks_in(final(a).ns@, z@) && facts_in(final(a).ns@, g@) && forall|b: Bk, v: Vw, p: Pt, pl: Pl, e: EEnv| #![trigger mir_ok(old(a).ns@, *st, b, v, p), pl_ok(v, old(a).ns@, b.q, *d, pl), rdiscr(*c.m, e, v.mem, pl, dt)]
            mir_ok(old(a).ns@, *st, b, v, p) && facts_ok(old(a).ns@, b.q, fs@) && pl_ok(v, old(a).ns@, b.q, *d, pl) && !e.strict ==> done(rdiscr(*c.m, e, v.mem, pl, dt), v, final(a).ns@, b.q, z@)
                && (rdiscr(*c.m, e, v.mem, pl, dt) is Ok ==> facts_ok(final(a).ns@, b.q, g@)),
{
    hide(mir_ok);
    hide(cks_ok);
    hide(rdiscr);
    hide(discr_bs);
    hide(discr_ty);
    hide(tag_good);
    hide(tag_told);
    let ghost a0 = *a;
    let w = discr_at(c, d.ty)?;
    let (_, _) = x_szal(c, d.ty)?;
    let cs: Vec<Ck> = match (&w, d.p) {
        (Dw::Tag { off, n }, PK::Word(x)) => tag_seen(a, c, fs, st, d, x, *off, *n)?,
        (Dw::Tag { off, n }, PK::Own { ob, off: at }) => tag_own(a, c, Ghost(fs@), st, d, ob, at, *off, *n)?,
        _ => Vec::new(),
    };
    let ghost a1 = *a;
    let r = discr_rv(a, c, d.ty, dt, &w, &cs);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); }
    let z = r?;
    proof { lemma_all_ext(a0, a2, seq![]); crate::ef_val::lemma_cks_ext(a1, a2, arbitrary(), arbitrary(), cs@, arbitrary()); }
    let x = tag_fact(a, c, d.ty, &w, &cs);
    let ghost a3 = *a;
    let mut g = crate::tv_seg::facts_clone(fs);
    proof { lemma_ext_trans(a0, a2, a3); lemma_ext_trans(a1, a2, a3); crate::tv_cut::lemma_facts_ext(a0, a3, fs@); crate::ef_val::lemma_cks_ext(a2, a3, arbitrary(), arbitrary(), z@, arbitrary()); }
    if let Some((x, u)) = x { crate::tv_mx::add_fact(a, &mut g, x, u); }
    proof {
        {
            assert forall|b: Bk, v: Vw, p: Pt, pl: Pl, e: EEnv| #![trigger mir_ok(a0.ns@, *st, b, v, p), pl_ok(v, a0.ns@, b.q, *d, pl), rdiscr(*c.m, e, v.mem, pl, dt)]
                mir_ok(a0.ns@, *st, b, v, p) && facts_ok(a0.ns@, b.q, fs@) && pl_ok(v, a0.ns@, b.q, *d, pl) && !e.strict implies done(rdiscr(*c.m, e, v.mem, pl, dt), v, a.ns@, b.q, z@)
                    && (rdiscr(*c.m, e, v.mem, pl, dt) is Ok ==> facts_ok(a.ns@, b.q, g@)) by {
                lemma_discr_at(*c.m, a0, a1, a2, *a, fs@, *st, *d, dt, w, cs@, z@, x, g@, b, v, p, pl, e);
            }
        }
    }
    Some((z, g))
}

proof fn lemma_discr_at(m: MirCrate, a0: Arena, a1: Arena, a2: Arena, a3: Arena, fs: Seq<Fact>, st: SSt, d: SPl, dt: Ty, w: Dw, cs: Seq<Ck>, z: Seq<Ck>, x: Option<(usize, u64)>, g: Seq<Fact>, b: Bk, v: Vw, p: Pt, pl: Pl, e: EEnv)
    requires
        ext(a0, a1), ext(a1, a2), ext(a2, a3), facts_in(a0.ns@, fs), cks_in(a2.ns@, z), cks_in(a1.ns@, cs),
        x matches Some((t, u)) ==> w is Tag && forall|v: Vw, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, a2.ns@, q, cs, tag_bs(w, bs)) && active(m, d.ty, bs) is Ok ==> val(a3.ns@, q, t) == u,
        forall|q: Rho| #[trigger] facts_ok(a3.ns@, q, g) <== facts_ok(a3.ns@, q, fs) && (x matches Some((t, u)) ==> val(a3.ns@, q, t) == u),
        mir_ok(a0.ns@, st, b, v, p), facts_ok(a0.ns@, b.q, fs), pl_ok(v, a0.ns@, b.q, d, pl), !e.strict, discr_ty(m, d.ty, dt), szal(m, d.ty) is Some,
        if w is Tag { tag_told(m, a0.ns@, a1.ns@, fs, st, d, w, cs) && adt_row(m, d.ty)->Some_0.kind is Enum && (layout(m, d.ty) matches Some(l) && l.variants is Multiple && tag_at(l) is Some) } else { cs.len() == 0 },
        forall|bs: Seq<AB>| #[trigger] cks_ok(v, a1.ns@, b.q, cs, tag_bs(w, bs)) && seats(v.kn, v.mem, v.l) && owned(v) ==> done(discr_bs(m, d.ty, bs, dt), v, a2.ns@, b.q, z),
    ensures done(rdiscr(m, e, v.mem, pl, dt), v, a3.ns@, b.q, z), rdiscr(m, e, v.mem, pl, dt) is Ok ==> facts_ok(a3.ns@, b.q, g),
{
    hide(mir_ok);
    hide(rdiscr);
    hide(discr_bs);
    hide(discr_ty);
    hide(tag_good);
    hide(active);
    lemma_whole(a0.ns@, st, b, v, p);
    lemma_rdiscr(m, e, v.mem, pl, dt);
    let (n, al) = szal(m, pl.ty)->Some_0;
    let r = rdiscr(m, e, v.mem, pl, dt);
    if !(r matches Err(u) && u is Ub) {
        let bs = match load(false, v.mem, pl.p, n, al) { Ok(y) => y, Err(_) => seq![] };
        if w is Tag {
            assert(load(false, v.mem, pl.p, n, al) is Ok && r == discr_bs(m, pl.ty, bs, dt)) by { reveal(discr_ty); }
            if tag_good(m, d.ty, bs) { assert(cks_ok(v, a1.ns@, b.q, cs, tag_bs(w, bs))); } else { lemma_dirty(m, d.ty, bs, dt); }
            if r is Ok { assert(adt_row(m, d.ty) is Some) by { reveal(discr_ty); } lemma_ok_tag(m, d.ty, bs, dt); lemma_cks_ext(a1, a2, v, b.q, cs, tag_bs(w, bs)); }
        } else {
            assert(tag_bs(w, bs) =~= seq![]);
            assert(cks_ok(v, a1.ns@, b.q, cs, tag_bs(w, bs)));
            assert(r == discr_bs(m, pl.ty, bs, dt));
        }
        if r is Ok { lemma_cks_ext(a2, a3, v, b.q, z, r->Ok_0); }
        lemma_ext_trans(a0, a1, a2);
        lemma_ext_trans(a0, a2, a3);
        crate::tv_cut::lemma_facts_ext(a0, a3, fs);
    }
}

/// A discriminant that is defined is that of a value.
proof fn lemma_ok_tag(m: MirCrate, t: Ty, bs: Seq<AB>, dt: Ty)
    requires discr_bs(m, t, bs, dt) is Ok, adt_row(m, t) matches Some(row) && row.kind is Enum,
    ensures active(m, t, bs) is Ok,
{
    hide(active);
}

} // verus!

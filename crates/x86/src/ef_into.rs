//! **A write of a value at a place on terms** (docs/x86/calls.md §2.3): `write_to`, for a private place (`ef_put`) or a seen one (`ef_store`). The claim, `writes`, has one end for all
//! environments: `set` asks of them only whether references are watched, and in no piece they are.
#[cfg(verus_keep_ghost)]
use crate::ef_go::*;
use crate::ef_put::put;
#[cfg(verus_keep_ghost)]
use crate::ef_put::{fits, lemma_set, p_put, puts, set_to, thm_put, v_put};
use crate::ef_rv::bytes_of;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::*;
use crate::ef_state::*;
use crate::ef_store::write_seen;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::amid;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::mir::MirCrate;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::set;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_jump::{lemma_set0, set0};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::szal;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::{x_szal, Cx as Dump};
use vstd::prelude::*;

verus! {

/// The write of `bs` to `pl` from `p` is undefined, or `r` describes the pair after it.
pub open spec fn put_end(m: MirCrate, n1: Seq<Node>, r: SSt, b: Bk, p: Pt, pl: Pl, bs: Seq<AB>) -> bool {
    match set0(m, p.c.mem, pl, bs) { Ok(m2) => exists|v2: Vw| #[trigger] mir_ok(n1, r, b, v2, amid(p, p.ch, m2, p.c.stk.last())), Err(x) => x is Ub }
}

/// **`r` is `st` with the bytes `cs` at `d`.**
#[verifier::opaque]
pub open spec fn writes(m: MirCrate, n0: Seq<Node>, st: SSt, d: SPl, cs: Seq<Ck>, n1: Seq<Node>, r: SSt) -> bool {
    forall|b: Bk, v: Vw, p: Pt, pl: Pl, bs: Seq<AB>| #[trigger] mir_ok(n0, st, b, v, p) && #[trigger] pl_ok(v, n0, b.q, d, pl) && #[trigger] cks_ok(v, n0, b.q, cs, bs) ==> put_end(m, n1, r, b, p, pl, bs)
}

/// `cs` written to `d`, whose type has as many bytes. `None`: a place with metadata, one at an offset that is no constant in a private object, and what `ef_store` refuses.
pub fn write_to(a: &mut Arena, c: &Dump, st: SSt, d: &SPl, cs: &Vec<Ck>) -> (o: Option<SSt>)
    requires old(a).wf(), cx_ok(*c), st_in(old(a).ns@, st), pl_in(old(a).ns@, *d), cks_in(old(a).ns@, cs@),
    ensures final(a).wf(), ext(*old(a), *final(a)), o matches Some(r) ==> st_in(final(a).ns@, r) && writes(*c.m, old(a).ns@, st, *d, cs@, final(a).ns@, r),
{
    hide(cks_ok);
    hide(mir_ok);
    let ghost (a0, s0) = (*a, st);
    if d.meta.is_some() { return None; }
    let (n, _) = x_szal(c, d.ty)?;
    if bytes_of(cs) != Some(n) { return None; }
    if let (PK::Word(x), true) = (d.p, n > 0) {
        let r = write_seen(a, c, st, x, cs, d.ty)?;
        proof { lemma_seen_writes(*c.m, a0, s0, *d, x, cs@, n, *a, r); }
        return Some(r);
    }
    let r = put(a, st, d, cs, n)?;
    proof { lemma_put_writes(*c.m, a0, s0, *d, cs@, n, *a, r); }
    Some(r)
}

pub open spec fn sized_as(m: MirCrate, d: SPl, cs: Seq<Ck>, n: usize) -> bool {
    d.meta is None && (szal(m, d.ty) matches Some((z, _)) && z == n) && forall|v: Vw, ns: Seq<Node>, q: Rho, bs: Seq<AB>| #[trigger] cks_ok(v, ns, q, cs, bs) ==> bs.len() == n
}

/// An environment in which no reference is watched.
spec fn plain_env() -> EEnv { choose|e: EEnv| !e.strict }

proof fn lemma_plain_env()
    ensures !plain_env().strict,
{
    let e: EEnv = arbitrary();
    assert(!(EEnv { strict: false, ..e }).strict);
}

proof fn lemma_put_writes(m: MirCrate, a: Arena, st: SSt, d: SPl, cs: Seq<Ck>, n: usize, a2: Arena, r: SSt)
    requires puts(a, st, d, cs, n, a2, r), sized_as(m, d, cs, n),
    ensures writes(m, a.ns@, st, d, cs, a2.ns@, r),
{
    hide(cks_ok);
    hide(mir_ok);
    hide(szal);
    reveal(writes);
    let e = plain_env();
    lemma_plain_env();
    assert forall|b: Bk, v: Vw, p: Pt, pl: Pl, bs: Seq<AB>| #[trigger] mir_ok(a.ns@, st, b, v, p) && #[trigger] pl_ok(v, a.ns@, b.q, d, pl) && #[trigger] cks_ok(v, a.ns@, b.q, cs, bs) implies put_end(m, a2.ns@, r, b, p, pl, bs) by {
        lemma_set0(m, e, p.c.mem, pl, bs);
        if let Ok(m2) = set0(m, p.c.mem, pl, bs) {
            assert(fits(m, p.c.mem, pl));
            lemma_set(m, e, p.c.mem, pl, bs);
            thm_put(a, st, d, cs, n, a2, r, b, v, p, pl, bs);
            assert(v.mem == p.c.mem) by { reveal(mir_ok); }
            lemma_amid_put(a.ns@, st, b, v, p, m2);
            assert(p_put(p, pl, bs) == amid(p, p.ch, m2, p.c.stk.last()));
            assert(mir_ok(a2.ns@, r, b, v_put(v, pl, bs), amid(p, p.ch, m2, p.c.stk.last())));
        }
    }
}

proof fn lemma_amid_put(ns: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt, m2: Mem)
    requires mir_ok(ns, st, b, v, p),
    ensures amid(p, p.ch, m2, p.c.stk.last()) == (Pt { c: Cfg { mem: m2, ..p.c }, ..p }),
{
    hide(st_ok);
    assert(p.c.stk.update(p.c.stk.len() - 1, p.c.stk.last()) =~= p.c.stk);
}

proof fn lemma_seen_writes(m: MirCrate, a: Arena, st: SSt, d: SPl, x: usize, cs: Seq<Ck>, n: usize, a2: Arena, r: SSt)
    requires
        sized_as(m, d, cs, n), d.p == PK::Word(x),
        forall|b: Bk, v: Vw, p: Pt, e: EEnv, pl: Pl, bs: Seq<AB>|
            #![trigger mir_ok(a.ns@, st, b, v, p), set(m, e, v.mem, pl, bs)]
            mir_ok(a.ns@, st, b, v, p) && pk_ok(v, a.ns@, b.q, PK::Word(x), pl.p) && cks_ok(v, a.ns@, b.q, cs, bs) && pl.ty == d.ty
                ==> (set(m, e, v.mem, pl, bs) matches Ok(m2) ==> mir_ok(a2.ns@, r, b, Vw { mem: m2, ..v }, amid(p, p.ch, m2, p.c.stk.last()))),
    ensures writes(m, a.ns@, st, d, cs, a2.ns@, r),
{
    hide(cks_ok);
    hide(mir_ok);
    hide(szal);
    hide(set);
    hide(set0);
    hide(pk_ok);
    reveal(writes);
    let e = plain_env();
    lemma_plain_env();
    assert forall|b: Bk, v: Vw, p: Pt, pl: Pl, bs: Seq<AB>| #[trigger] mir_ok(a.ns@, st, b, v, p) && #[trigger] pl_ok(v, a.ns@, b.q, d, pl) && #[trigger] cks_ok(v, a.ns@, b.q, cs, bs) implies put_end(m, a2.ns@, r, b, p, pl, bs) by {
        lemma_set0(m, e, p.c.mem, pl, bs);
        assert(v.mem == p.c.mem) by { reveal(mir_ok); }
        if let Ok(m2) = set0(m, p.c.mem, pl, bs) { assert(set(m, e, v.mem, pl, bs) is Ok); assert(mir_ok(a2.ns@, r, b, Vw { mem: m2, ..v }, amid(p, p.ch, m2, p.c.stk.last()))); }
    }
}

} // verus!

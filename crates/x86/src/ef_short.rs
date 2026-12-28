//! **A copy of a number of bytes that the facts fix** (docs/x86/calls.md §2.6): `copy_nonoverlapping` that LLVM has turned into moves. MIR reads `n` raw bytes and writes them, whatever their type, so the chunks are read and
//! written here without a type: words where the copy moves whole words, bytes of no pointer otherwise. What is neither may cut a pointer in two (`ef_bulk::torn`), and is no case of ours (`ef_haul::torn_at`).
#[cfg(verus_keep_ghost)]
use crate::ef_args::lemma_num_in;
use crate::ef_args::int_x;
use crate::ef_assign::*;
#[cfg(verus_keep_ghost)]
use crate::ef_bulk::{plain_ab, torn, whole};
use crate::ef_callee::*;
use crate::ef_cut::*;
use crate::ef_end::st_copy;
#[cfg(verus_keep_ghost)]
use crate::ef_end::{lemma_like_in, lemma_mir_like, st_like};
#[cfg(verus_keep_ghost)]
use crate::ef_haul::*;
#[cfg(not(verus_keep_ghost))]
use crate::ef_haul::Haul;
use crate::ef_load::loaded;
#[cfg(verus_keep_ghost)]
use crate::ef_load::src;
use crate::ef_may::permit;
#[cfg(verus_keep_ghost)]
use crate::ef_may::{granted, has};
#[cfg(verus_keep_ghost)]
use crate::ef_mem::*;
use crate::ef_place::load_own;
use crate::ef_put::put;
#[cfg(verus_keep_ghost)]
use crate::ef_put::*;
use crate::ef_seg::*;
use crate::ef_sim::*;
use crate::ef_state::*;
use crate::ef_store::{evens, log_all};
#[cfg(verus_keep_ghost)]
use crate::ef_store::{even, holds, holds1, lemma_st_facts, log_st, logged, put_log, total};
use crate::ef_swap::aim;
#[cfg(verus_keep_ghost)]
use crate::ef_swap::aims;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{byte_rep, bytes_rep, mem_rep, ptr_rep};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::has_prov;
#[cfg(verus_keep_ghost)]
use crate::abi_pass::byte_of;
use crate::tv_memcall::fixed_at;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
use crate::tv_mem::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{load, store, target};
use ctmir::mir::MirCrate;
use ctmir::sem_eff::{Er, Mem, Pl, AB, EV, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::{at_ty, num_arg, ptr_arg};
use ctmir::sem_eff_xt::Cx as Dump;
#[cfg(verus_keep_ghost)]
use crate::abi_val::mem_rd;
#[cfg(verus_keep_ghost)]
use crate::tv_sym::pin;
#[cfg(verus_keep_ghost)]
use crate::ef_back::p_mem;
#[cfg(verus_keep_ghost)]
use crate::ef_args::is_int;
use vstd::prelude::*;

verus! {

pub open spec fn all_plain(bs: Seq<AB>) -> bool { forall|i: int| 0 <= i < bs.len() ==> plain_ab(#[trigger] bs[i]) }

// ---- the read ----

/// **The `n` bytes at `d` are the chunks `cs`**, if they are words at a multiple of 8 or no byte is one of a pointer.
#[verifier::opaque]
pub open spec fn reads_raw(w: Side, n0: Seq<Node>, fs: Seq<Fact>, st: SSt, d: SPl, n: nat, n1: Seq<Node>, cs: Seq<Ck>) -> bool {
    forall|b: Bk, v: Vw, p: Pt, pl: Pl, al: nat| #![trigger mir_ok(n0, st, b, v, p), pl_ok(v, n0, b.q, d, pl), load(false, v.mem, pl.p, n, al)]
        mir_ok(n0, st, b, v, p) && facts_ok(n0, b.q, fs) && knows(w, b) && pl_ok(v, n0, b.q, d, pl) && load(false, v.mem, pl.p, n, al) is Ok
            && (pl.p.addr % 8 == 0 && n % 8 == 0 || all_plain(load(false, v.mem, pl.p, n, al)->Ok_0)) ==> cks_ok(v, n1, b.q, cs, load(false, v.mem, pl.p, n, al)->Ok_0)
}

/// What the machine has at the word `x` is what `loaded` asks for.
proof fn lemma_src(v: Vw, ns: Seq<Node>, q: Rho, log: Seq<Wr>, x: usize, s: crate::state::MState, p: PV, n: nat, al: nat) -> (ph: nat)
    requires
        mem_rep(v.kn, v.mem, v.l, s), s.mem == lmem(ns, q, log), ptr_rep(v.kn, v.mem, v.l, p, val(ns, q, x) as nat), n > 0, load(false, v.mem, p, n, al) is Ok,
        p.addr % 8 == 0 && n % 8 == 0 || all_plain(load(false, v.mem, p, n, al)->Ok_0),
    ensures src(v, ns, q, log, x, load(false, v.mem, p, n, al)->Ok_0, ph, n % 8 != 0), load(false, v.mem, p, n, al)->Ok_0.len() == n,
{
    hide(mem_rep);
    hide(ptr_rep);
    hide(lmem);
    hide(load);
    let bs = load(false, v.mem, p, n, al)->Ok_0;
    let rd = mem_rd(s.mem, val(ns, q, x) as int);
    thm_load(v.kn, v.mem, v.l, s, false, p, n, al, val(ns, q, x) as nat);
    if p.addr % 8 == 0 && n % 8 == 0 { p.addr } else {
        assert forall|i: int| 0 <= i < bs.len() implies !has_prov(#[trigger] bs[i]) by { assert(plain_ab(bs[i])); }
        assert forall|i: int| 0 <= i < bs.len() implies #[trigger] byte_rep(v.kn, v.mem, v.l, bs, 0, i, rd) by { assert(byte_rep(v.kn, v.mem, v.l, bs, p.addr, i, rd)); assert(!has_prov(bs[i])); }
        0
    }
}

/// **`n` raw bytes at `d`.** Refused: what `load_own` and `loaded` refuse.
pub fn raw_x(a: &mut Arena, c: &Dump, fs: &Vec<Fact>, st: &SSt, d: &SPl, n: usize) -> (r: Option<Vec<Ck>>)
    requires old(a).wf(), pl_in(old(a).ns@, *d), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st), n > 0,
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(cs) ==> cks_in(final(a).ns@, cs@) && forall|w: Side| #[trigger] reads_raw(w, old(a).ns@, fs@, *st, *d, n as nat, final(a).ns@, cs@),
{
    let ghost a0 = *a;
    match d.p {
        PK::Word(x) => {
            let cs = loaded(a, fs, &st.log, x, 0, n, n % 8 != 0, c.fuel)?;
            proof {
                assert forall|w: Side| #[trigger] reads_raw(w, a0.ns@, fs@, *st, *d, n as nat, a.ns@, cs@) by {
                    reveal(reads_raw);
                    assert forall|b: Bk, v: Vw, p: Pt, pl: Pl, al: nat| #![trigger mir_ok(a0.ns@, *st, b, v, p), pl_ok(v, a0.ns@, b.q, *d, pl), load(false, v.mem, pl.p, n as nat, al)]
                        mir_ok(a0.ns@, *st, b, v, p) && facts_ok(a0.ns@, b.q, fs@) && knows(w, b) && pl_ok(v, a0.ns@, b.q, *d, pl) && load(false, v.mem, pl.p, n as nat, al) is Ok
                            && (pl.p.addr % 8 == 0 && n % 8 == 0 || all_plain(load(false, v.mem, pl.p, n as nat, al)->Ok_0)) implies cks_ok(v, a.ns@, b.q, cs@, load(false, v.mem, pl.p, n as nat, al)->Ok_0) by {
                        let s = virt(cx_of(b, v), a0.ns@, b.q, st.log@);
                        assert(st_ok(cx_of(b, v), a0.ns@, b.q, *st, p.c));
                        lemma_st_facts(cx_of(b, v), a0.ns@, b.q, *st, p.c);
                        reveal(pinned);
                        let bs = load(false, v.mem, pl.p, n as nat, al)->Ok_0;
                        let ph = lemma_src(v, a0.ns@, b.q, st.log@, x, s, pl.p, n as nat, al);
                        assert(pin(b.q, b.lay, b.s0));
                        assert(src(v, a0.ns@, b.q, st.log@, x, bs, ph, n % 8 != 0));
                        assert(bs.skip(0) =~= bs);
                    }
                }
            }
            Some(cs)
        },
        PK::Own { ob, off } => {
            let cs = load_own(a, &st.obs, ob, off, n)?;
            proof {
                assert forall|w: Side| #[trigger] reads_raw(w, a0.ns@, fs@, *st, *d, n as nat, a.ns@, cs@) by {
                    reveal(reads_raw);
                    assert forall|b: Bk, v: Vw, p: Pt, pl: Pl, al: nat| #![trigger mir_ok(a0.ns@, *st, b, v, p), pl_ok(v, a0.ns@, b.q, *d, pl), load(false, v.mem, pl.p, n as nat, al)]
                        mir_ok(a0.ns@, *st, b, v, p) && pl_ok(v, a0.ns@, b.q, *d, pl) && load(false, v.mem, pl.p, n as nat, al) is Ok implies cks_ok(v, a.ns@, b.q, cs@, load(false, v.mem, pl.p, n as nat, al)->Ok_0) by {
                        assert(st_ok(cx_of(b, v), a0.ns@, b.q, *st, p.c));
                        assert(pk_ok(v, a0.ns@, b.q, PK::Own { ob, off }, pl.p));
                    }
                }
            }
            Some(cs)
        },
    }
}

// ---- the write ----

/// The same bytes as numbers.
pub open spec fn bare1(c: Ck) -> Ck { match c.k { CK::Word(t) => Ck { n: c.n, k: CK::Int(t) }, _ => c } }

pub open spec fn bare(cs: Seq<Ck>) -> Seq<Ck> { cs.map_values(|c: Ck| bare1(c)) }

proof fn lemma_bare_step(cs: Seq<Ck>)
    requires cs.len() > 0,
    ensures bare(cs)[0] == bare1(cs[0]), bare(cs).drop_first() == bare(cs.drop_first()), bare(cs).len() == cs.len(),
{
    assert(bare(cs).drop_first() =~= bare(cs.drop_first()));
}

/// Words of no pointer are numbers.
proof fn lemma_bare(v: Vw, ns: Seq<Node>, q: Rho, cs: Seq<Ck>, bs: Seq<AB>)
    requires cks_ok(v, ns, q, cs, bs), all_plain(bs),
    ensures cks_ok(v, ns, q, bare(cs), bs),
    decreases cs.len(),
{
    hide(ptr_rep);
    hide(val);
    if cs.len() > 0 {
        lemma_bare_step(cs);
        let (c, k) = (cs[0], cs[0].n as int);
        let (u, r) = (bs.take(k), bs.skip(k));
        assert forall|i: int| 0 <= i < u.len() implies plain_ab(#[trigger] u[i]) by { assert(u[i] == bs[i]); }
        assert forall|i: int| 0 <= i < r.len() implies plain_ab(#[trigger] r[i]) by { assert(r[i] == bs[k + i]); }
        lemma_bare(v, ns, q, cs.drop_first(), r);
        if let CK::Word(t) = c.k {
            let rd = |i: int| byte_of(val(ns, q, t), i);
            assert forall|i: int| 0 <= i < u.len() implies #[trigger] u[i] is Un || u[i] == AB::By(byte_of(val(ns, q, t), i), None) by { assert(byte_rep(v.kn, v.mem, v.l, u, 0, i, rd)); assert(plain_ab(u[i])); }
        }
    }
}

/// The log has them as it had the words.
proof fn lemma_bare_log(ns: Seq<Node>, q: Rho, cs: Seq<Ck>, f: spec_fn(int) -> u8, o: int, e: nat)
    ensures holds(ns, q, bare(cs), f, o) == holds(ns, q, cs, f, o), total(bare(cs)) == total(cs), even(bare(cs), e), forall|k: int| 0 <= k < cs.len() ==> !((#[trigger] bare(cs)[k]).k is Word),
    decreases cs.len(),
{
    hide(val);
    if cs.len() > 0 {
        lemma_bare_step(cs);
        lemma_bare_log(ns, q, cs.drop_first(), f, o + cs[0].n, (e + cs[0].n) as nat);
        assert(holds1(ns, q, bare1(cs[0]), f, o) == holds1(ns, q, cs[0], f, o));
    }
}

proof fn lemma_bare_logged(n0: Seq<Node>, ns: Seq<Node>, cs: Seq<Ck>, l0: Seq<Wr>, l1: Seq<Wr>, x: usize)
    requires logged(n0, ns, cs, l0, l1, x, 0),
    ensures logged(n0, ns, bare(cs), l0, l1, x, 0), even(bare(cs), 0), forall|k: int| 0 <= k < bare(cs).len() ==> !((#[trigger] bare(cs)[k]).k is Word),
{
    hide(lmem);
    hide(val);
    hide(holds);
    lemma_bare_log(ns, arbitrary(), cs, arbitrary(), 0, 0);
    assert forall|q: Rho| #![trigger lmem(n0, q, l0)] val(n0, q, x) + 0 + total(bare(cs)) <= u64::MAX && crate::ef_store::has_all(lmem(n0, q, l0), val(n0, q, x), 0, total(bare(cs)))
        implies put_log(ns, q, bare(cs), lmem(n0, q, l0), lmem(ns, q, l1), val(n0, q, x), 0) by {
        lemma_bare_log(ns, q, cs, mem_rd(lmem(ns, q, l1), val(n0, q, x) as int), 0, 0);
        assert(put_log(ns, q, cs, lmem(n0, q, l0), lmem(ns, q, l1), val(n0, q, x), 0));
    }
}

/// **`st1` is `st` after the `n` bytes `cs` are written to `d`**, a multiple of 8 if one of them is of a pointer.
#[verifier::opaque]
pub open spec fn writes_raw(n0: Seq<Node>, st: SSt, d: SPl, cs: Seq<Ck>, n: nat, n2: Seq<Node>, st1: SSt) -> bool {
    forall|b: Bk, v: Vw, p: Pt, pl: Pl, bs: Seq<AB>, al: nat| #![trigger mir_ok(n0, st, b, v, p), pl_ok(v, n0, b.q, d, pl), cks_ok(v, n0, b.q, cs, bs), store(false, v.mem, pl.p, bs, al)]
        mir_ok(n0, st, b, v, p) && pl_ok(v, n0, b.q, d, pl) && cks_ok(v, n0, b.q, cs, bs) && bs.len() == n && (pl.p.addr % 8 == 0 || all_plain(bs))
            ==> (store(false, v.mem, pl.p, bs, al) matches Ok(m2) ==> mir_ok(n2, st1, b, Vw { mem: m2, ..v }, p_mem(p, m2)))
}

/// The write to what the machine has at its word `x`, for one pair.
proof fn lemma_put_raw(a0: Arena, a: Arena, st: SSt, r: SSt, b: Bk, v: Vw, p: Pt, q: PV, bs: Seq<AB>, al: nat, x: usize, cs: Seq<Ck>)
    requires
        ext(a0, a), a0.has(x), st_in(a0.ns@, st), cks_in(a0.ns@, cs), mir_ok(a0.ns@, st, b, v, p), ptr_rep(v.kn, v.mem, v.l, q, val(a0.ns@, b.q, x) as nat), cks_ok(v, a0.ns@, b.q, cs, bs),
        bs.len() > 0, store(false, v.mem, q, bs, al) is Ok, even(cs, 0), log_st(st, r), logged(a0.ns@, a.ns@, cs, st.log@, r.log@, x, 0), q.addr % 8 == 0 || all_plain(bs),
    ensures mir_ok(a.ns@, r, b, Vw { mem: store(false, v.mem, q, bs, al)->Ok_0, ..v }, p_mem(p, store(false, v.mem, q, bs, al)->Ok_0)),
{
    hide(mir_ok);
    hide(logged);
    hide(cks_ok);
    hide(ptr_rep);
    if q.addr % 8 == 0 {
        assert(store(false, v.mem, q, bs, 8) == store(false, v.mem, q, bs, al));
        crate::ef_store::lemma_write_raw(a0, a, st, r, b, v, p, q, bs, 8, x, cs);
    } else {
        lemma_bare(v, a0.ns@, b.q, cs, bs);
        lemma_bare_logged(a0.ns@, a.ns@, cs, st.log@, r.log@, x);
        assert(cks_in(a0.ns@, bare(cs))) by { assert forall|i: int| 0 <= i < bare(cs).len() implies ck_in(a0.ns@, #[trigger] bare(cs)[i]) by { assert(ck_in(a0.ns@, cs[i])); } }
        crate::ef_store::lemma_write_raw(a0, a, st, r, b, v, p, q, bs, al, x, bare(cs));
    }
}

/// **`n` raw bytes to `d`.** Refused: what `ef_put::put` and `ef_store::log_all` refuse, and a word off a multiple of 8.
pub fn put_raw_x(a: &mut Arena, st: SSt, d: &SPl, cs: &Vec<Ck>, n: usize) -> (r: Option<SSt>)
    requires old(a).wf(), st_in(old(a).ns@, st), pl_in(old(a).ns@, *d), cks_in(old(a).ns@, cs@), n > 0,
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(st1) ==> st_in(final(a).ns@, st1) && writes_raw(old(a).ns@, st, *d, cs@, n as nat, final(a).ns@, st1),
{
    hide(mir_ok);
    hide(cks_ok);
    let ghost a0 = *a;
    let ghost s0 = st;
    match d.p {
        PK::Word(x) => {
            if !evens(cs, 0, 0) { return None; }
            let SSt { frs, obs, mut log, mark, hint } = st;
            if !log_all(a, &mut log, x, cs, 0, 0, &hint) { return None; }
            let r = SSt { frs, obs, log, mark, hint };
            proof {
                assert(cs@.skip(0) =~= cs@);
                lemma_st_ext(a0, *a, arbitrary(), arbitrary(), s0, arbitrary());
                reveal(writes_raw);
                assert forall|b: Bk, v: Vw, p: Pt, pl: Pl, bs: Seq<AB>, al: nat| #![trigger mir_ok(a0.ns@, s0, b, v, p), pl_ok(v, a0.ns@, b.q, *d, pl), cks_ok(v, a0.ns@, b.q, cs@, bs), store(false, v.mem, pl.p, bs, al)]
                    mir_ok(a0.ns@, s0, b, v, p) && pl_ok(v, a0.ns@, b.q, *d, pl) && cks_ok(v, a0.ns@, b.q, cs@, bs) && bs.len() == n && (pl.p.addr % 8 == 0 || all_plain(bs)) && store(false, v.mem, pl.p, bs, al) is Ok
                        implies mir_ok(a.ns@, r, b, Vw { mem: store(false, v.mem, pl.p, bs, al)->Ok_0, ..v }, p_mem(p, store(false, v.mem, pl.p, bs, al)->Ok_0)) by {
                    lemma_put_raw(a0, *a, s0, r, b, v, p, pl.p, bs, al, x, cs@);
                }
            }
            Some(r)
        },
        PK::Own { .. } => {
            let r = put(a, st, d, cs, n)?;
            proof {
                reveal(writes_raw);
                assert forall|b: Bk, v: Vw, p: Pt, pl: Pl, bs: Seq<AB>, al: nat| #![trigger mir_ok(a0.ns@, s0, b, v, p), pl_ok(v, a0.ns@, b.q, *d, pl), cks_ok(v, a0.ns@, b.q, cs@, bs), store(false, v.mem, pl.p, bs, al)]
                    mir_ok(a0.ns@, s0, b, v, p) && pl_ok(v, a0.ns@, b.q, *d, pl) && cks_ok(v, a0.ns@, b.q, cs@, bs) && bs.len() == n && store(false, v.mem, pl.p, bs, al) is Ok
                        implies mir_ok(a.ns@, r, b, Vw { mem: store(false, v.mem, pl.p, bs, al)->Ok_0, ..v }, p_mem(p, store(false, v.mem, pl.p, bs, al)->Ok_0)) by {
                    lemma_amid(a0.ns@, s0, b, v, p, v.mem);
                    thm_put(a0, s0, *d, cs@, n, *a, r, b, v, p, pl, bs);
                    assert(store(false, v.mem, pl.p, bs, al)->Ok_0 == set_to(v.mem, pl, bs));
                }
            }
            Some(r)
        },
    }
}

// ---- the copy ----

/// The places `dp` and `dq`, the `n` bytes `cs`, and the arenas after the read (`a3`), the write (`a4`) and the facts (`a5`); `z` is the state before the write, `g` the facts after the permission to write.
pub ghost struct Sh { pub dp: SPl, pub dq: SPl, pub n: nat, pub cs: Seq<Ck>, pub z: SSt, pub a3: Arena, pub a4: Arena, pub a5: Arena, pub g: Seq<Fact> }

/// **What the check of the copy shows**: `s2` and `f3` are the state and the facts after it, from `st` and `f2` with the operands `vs`.
pub open spec fn shifts(w: Side, h: Haul, a2: Arena, f2: Seq<Fact>, st: SSt, vs: Seq<SV>, y: Sh, s2: SSt, f3: Seq<Fact>) -> bool {
    &&& ext(a2, y.a3) && ext(y.a3, y.a4) && ext(y.a4, y.a5) && st_like(st, y.z) && y.n > 0 && vs.len() == 3
    &&& facts_in(a2.ns@, f2) && st_in(a2.ns@, st) && pl_in(a2.ns@, y.dp) && pl_in(a2.ns@, y.dq) && cks_in(y.a3.ns@, y.cs) && st_in(y.a4.ns@, s2)
    &&& aims(w.m, a2.ns@, vs[0], h.t, y.dp) && aims(w.m, a2.ns@, vs[1], h.t, y.dq) && numbers(a2.ns@, f2, vs[2], h.z, y.n) && eight(a2.ns@, vs[0]) && eight(a2.ns@, vs[1])
    &&& reads_raw(w, a2.ns@, f2, st, y.dp, y.n, y.a3.ns@, y.cs) && writes_raw(y.a3.ns@, y.z, y.dq, y.cs, y.n, y.a4.ns@, s2)
    &&& granted(y.a5.ns@, st, y.dq, y.n, true, f2, y.g) && granted(y.a5.ns@, st, y.dp, y.n, false, y.g, f3)
}

/// A value of eight bytes.
pub open spec fn eight(ns: Seq<Node>, x: SV) -> bool { forall|v: Vw, q: Rho, u: EV| #[trigger] sv_ok(v, ns, q, x, u) ==> u.bs.len() == 8 }

/// The count `x` times `z` is `n`.
pub open spec fn numbers(ns: Seq<Node>, fs: Seq<Fact>, x: SV, z: nat, n: nat) -> bool {
    exists|t: usize, k: u64| is_int(x, 8, t) && k * z == n && #[trigger] is_num(ns, fs, t, k)
}

pub open spec fn is_num(ns: Seq<Node>, fs: Seq<Fact>, t: usize, k: u64) -> bool { forall|q: Rho| #[trigger] facts_ok(ns, q, fs) ==> val(ns, q, t) == k }

/// The operands as pointers and a number.
pub open spec fn as_args(xs: Seq<EV>, r: (PV, PV)) -> bool { ptr_arg(xs[0]) == Ok::<PV, Er>(r.0) && ptr_arg(xs[1]) == Ok::<PV, Er>(r.1) }

proof fn lemma_values(w: Side, h: Haul, a2: Arena, f2: Seq<Fact>, st: SSt, vs: Seq<SV>, y: Sh, s2: SSt, f3: Seq<Fact>, v: Vw, q: Rho, xs: Seq<EV>) -> (r: (PV, PV))
    requires h.call is None, shifts(w, h, a2, f2, st, vs, y, s2, f3), facts_ok(a2.ns@, q, f2), svs_ok(v, a2.ns@, q, vs, xs), crate::ef_toleaf::whole_args(xs), hauls(h, v.mem, xs) is Ok,
    ensures as_args(xs, r), hauls(h, v.mem, xs) == haul(false, v.mem, r.0, r.1, y.n, h.al), num_arg(xs[2]) matches Ok(k) && k * h.z == y.n, pl_ok(v, a2.ns@, q, y.dp, at_ty(r.0, h.t)), pl_ok(v, a2.ns@, q, y.dq, at_ty(r.1, h.t)),
{
    hide(haul);
    hide(ptr_arg);
    hide(num_arg);
    hide(pl_ok);
    let (t, k) = choose|t: usize, k: u64| is_int(vs[2], 8, t) && k * h.z == y.n && #[trigger] is_num(a2.ns@, f2, t, k);
    assert(sv_ok(v, a2.ns@, q, vs[0], xs[0]) && sv_ok(v, a2.ns@, q, vs[1], xs[1]) && sv_ok(v, a2.ns@, q, vs[2], xs[2]));
    lemma_num_in(v, a2.ns@, q, vs[2], xs, 2, t);
    assert(num_arg(xs[2]) matches Ok(j) ==> j == k);
    assert(crate::ef_val::one_prov(xs[0].bs) && crate::ef_val::one_prov(xs[1].bs));
    (ptr_arg(xs[0])->Ok_0, ptr_arg(xs[1])->Ok_0)
}

proof fn lemma_haul_err(mem: Mem, i: PV, j: PV, n: nat, al: nat)
    ensures haul(false, mem, i, j, n, al) matches Err(r) ==> r is Ub,
{
}

/// Where the operands have values, the copy is undefined at the worst.
pub proof fn lemma_hauls_ub(w: Side, h: Haul, a2: Arena, f2: Seq<Fact>, st: SSt, vs: Seq<SV>, y: Sh, s2: SSt, f3: Seq<Fact>, v: Vw, q: Rho, xs: Seq<EV>)
    requires h.call is None, shifts(w, h, a2, f2, st, vs, y, s2, f3), facts_ok(a2.ns@, q, f2), svs_ok(v, a2.ns@, q, vs, xs), crate::ef_toleaf::whole_args(xs),
    ensures hauls(h, v.mem, xs) matches Err(r) ==> r is Ub,
{
    hide(haul);
    hide(ptr_arg);
    hide(pl_ok);
    assert(sv_ok(v, a2.ns@, q, vs[0], xs[0]) && sv_ok(v, a2.ns@, q, vs[1], xs[1]));
    assert(crate::ef_val::one_prov(xs[0].bs) && crate::ef_val::one_prov(xs[1].bs));
    if let (Ok(i), Ok(j), Ok(k)) = (ptr_arg(xs[0]), ptr_arg(xs[1]), num_arg(xs[2])) { lemma_haul_err(v.mem, i, j, k * h.z, h.al); }
}

/// What a defined copy of at least a byte shows.
proof fn lemma_haul_is(mem: Mem, i: PV, j: PV, n: nat, al: nat, m2: Mem)
    requires haul(false, mem, i, j, n, al) == Ok::<Mem, Er>(m2), n > 0,
    ensures load(false, mem, i, n, al) matches Ok(bs) && bs.len() == n && store(false, mem, j, bs, al) == Ok::<Mem, Er>(m2), has(mem, j, n, true), has(mem, i, n, false),
{
}

/// **The copy from a pair whose operands have the values `xs`**, if it is defined and cuts no pointer.
pub proof fn thm_shift(w: Side, h: Haul, a2: Arena, f2: Seq<Fact>, st: SSt, vs: Seq<SV>, y: Sh, s2: SSt, f3: Seq<Fact>, b: Bk, v: Vw, p: Pt, xs: Seq<EV>, m2: Mem)
    requires
        h.call is None, shifts(w, h, a2, f2, st, vs, y, s2, f3), mir_ok(a2.ns@, st, b, v, p), facts_ok(a2.ns@, b.q, f2), knows(w, b), svs_ok(v, a2.ns@, b.q, vs, xs), crate::ef_toleaf::whole_args(xs), hauls(h, v.mem, xs) == Ok::<Mem, Er>(m2),
        (ptr_arg(xs[0]), ptr_arg(xs[1]), num_arg(xs[2])) matches (Ok(i), Ok(j), Ok(k)) && (load(false, v.mem, i, k * h.z, h.al) matches Ok(bs) ==> !torn(bs, i, j)),
    ensures mir_ok(y.a5.ns@, s2, b, Vw { mem: m2, ..v }, p_mem(p, m2)), facts_ok(y.a5.ns@, b.q, f3),
{
    hide(mir_ok);
    hide(pl_ok);
    hide(cks_ok);
    hide(hauls);
    hide(ptr_arg);
    hide(num_arg);
    hide(load);
    hide(store);
    hide(has);
    hide(haul);
    let (i, j) = lemma_values(w, h, a2, f2, st, vs, y, s2, f3, v, b.q, xs);
    let (di, dj, n) = (at_ty(i, h.t), at_ty(j, h.t), y.n);
    lemma_haul_is(v.mem, i, j, n, h.al, m2);
    let bs = load(false, v.mem, i, n, h.al)->Ok_0;
    assert(i.addr % 8 == 0 && j.addr % 8 == 0 && n % 8 == 0 || all_plain(bs));
    assert(cks_ok(v, y.a3.ns@, b.q, y.cs, bs)) by { reveal(reads_raw); assert(load(false, v.mem, di.p, n, h.al) is Ok); }
    lemma_mir_back(a2, y.a3, st, b, v, p);
    lemma_mir_like(y.a3.ns@, st, y.z, b, v, p);
    lemma_pl_same(a2, y.a3, v, b.q, y.dq, dj);
    assert(mir_ok(y.a4.ns@, s2, b, Vw { mem: m2, ..v }, p_mem(p, m2))) by { reveal(writes_raw); assert(store(false, v.mem, dj.p, bs, h.al) == Ok::<Mem, Er>(m2)); }
    lemma_mir_back(y.a4, y.a5, s2, b, Vw { mem: m2, ..v }, p_mem(p, m2));
    lemma_shown(w, h, a2, f2, st, vs, y, s2, f3, b, v, p, i, j);
}

/// What the read and the write say of their places.
proof fn lemma_shown(w: Side, h: Haul, a2: Arena, f2: Seq<Fact>, st: SSt, vs: Seq<SV>, y: Sh, s2: SSt, f3: Seq<Fact>, b: Bk, v: Vw, p: Pt, i: PV, j: PV)
    requires
        h.call is None, shifts(w, h, a2, f2, st, vs, y, s2, f3), mir_ok(a2.ns@, st, b, v, p), facts_ok(a2.ns@, b.q, f2), pl_ok(v, a2.ns@, b.q, y.dp, at_ty(i, h.t)), pl_ok(v, a2.ns@, b.q, y.dq, at_ty(j, h.t)),
        has(v.mem, j, y.n, true), has(v.mem, i, y.n, false),
    ensures facts_ok(y.a5.ns@, b.q, f3),
{
    hide(mir_ok);
    hide(pl_ok);
    hide(has);
    lemma_ext_trans(a2, y.a3, y.a4);
    lemma_ext_trans(a2, y.a4, y.a5);
    lemma_mir_back(a2, y.a5, st, b, v, p);
    lemma_pl_same(a2, y.a5, v, b.q, y.dp, at_ty(i, h.t));
    lemma_pl_same(a2, y.a5, v, b.q, y.dq, at_ty(j, h.t));
    lemma_facts_ext(a2, y.a5, f2);
    reveal(granted);
    assert(facts_ok(y.a5.ns@, b.q, y.g));
}

/// **The check.** Refused: a count that the facts do not fix, no byte at all, more than 256, and what the read and the write refuse.
pub fn shift_x(a: &mut Arena, c: &Dump, fs: &Vec<Fact>, st: &SSt, vs: &Vec<SV>, z: usize, Ghost(h): Ghost<Haul>, t: ctmir::mir::Ty) -> (r: Option<(Vec<Fact>, SSt, Ghost<Sh>)>)
    requires old(a).wf(), facts_in(old(a).ns@, fs@), st_in(old(a).ns@, *st), svs_in(old(a).ns@, vs@), vs@.len() == 3, h.z == z, h.t == t,
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some((f3, s2, y)) ==> facts_in(final(a).ns@, f3@) && st_in(final(a).ns@, s2) && y@.a5 == *final(a) && forall|w: Side| w.m == *c.m ==> #[trigger] shifts(w, h, *old(a), fs@, *st, vs@, y@, s2, f3@),
{
    let ghost a2 = *a;
    proof { assert(cks_in(a.ns@, vs@[0].cs@) && cks_in(a.ns@, vs@[1].cs@) && cks_in(a.ns@, vs@[2].cs@)); }
    let t2 = int_x(&vs[2], 8)?;
    proof { assert(ck_in(a.ns@, vs@[2].cs@[0])); }
    // on a copy: what it finds is a number
    let mut b = crate::tv_seg::arena_clone(a);
    let k = fixed_at(&mut b, fs, t2)?;
    if k == 0 || k > 256 || z == 0 || z > 256 { return None; }
    assert(k * z <= 65536 && k * z > 0) by (nonlinear_arith) requires 0 < k <= 256, 0 < z <= 256;
    let n = k as usize * z;
    if n > 256 { return None; }
    let dp = aim(a, Ghost(*c.m), &vs[0], t)?;
    let dq = aim(a, Ghost(*c.m), &vs[1], t)?;
    let cs = raw_x(a, c, fs, st, &dp, n)?;
    let ghost a3 = *a;
    let s = st_copy(st);
    let ghost g0 = s;
    proof { crate::ef_block::lemma_st_in(a2, a3, *st); lemma_like_in(a3.ns@, *st, s); lemma_pl_same(a2, a3, arbitrary(), arbitrary(), dq, arbitrary()); lemma_pl_same(a2, a3, arbitrary(), arbitrary(), dp, arbitrary()); }
    let s2 = put_raw_x(a, s, &dq, &cs, n)?;
    let ghost a4 = *a;
    proof {
        lemma_ext_trans(a2, a3, a4);
        lemma_facts_ext(a2, a4, fs@);
        crate::ef_block::lemma_st_in(a2, a4, *st);
        lemma_pl_same(a2, a4, arbitrary(), arbitrary(), dq, arbitrary());
        lemma_pl_same(a2, a4, arbitrary(), arbitrary(), dp, arbitrary());
    }
    let f1 = permit(a, crate::ef_path::facts_copy(fs), Ghost(*st), &dq, n, true);
    let ghost (ab, g) = (*a, f1@);
    proof { crate::ef_block::lemma_st_in(a4, ab, *st); lemma_pl_same(a4, ab, arbitrary(), arbitrary(), dp, arbitrary()); }
    let f3 = permit(a, f1, Ghost(*st), &dp, n, false);
    let ghost y = Sh { dp, dq, n: n as nat, cs: cs@, z: g0, a3, a4, a5: *a, g };
    proof {
        lemma_ext_trans(a4, ab, *a);
        lemma_ext_trans(a2, a4, *a);
        crate::ef_block::lemma_st_in(a4, *a, s2);
        lemma_facts_ext(a4, ab, fs@);
        lemma_granted_ext(ab, *a, *st, dq, n as nat, true, fs@, g);
        assert(is_num(a2.ns@, fs@, t2, k));
        assert(numbers(a2.ns@, fs@, vs@[2], h.z, y.n));
        assert forall|w: Side| w.m == *c.m implies #[trigger] shifts(w, h, a2, fs@, *st, vs@, y, s2, f3@) by {}
    }
    Some((f3, s2, Ghost(y)))
}

/// The permission in a larger arena.
proof fn lemma_granted_ext(a: Arena, c: Arena, st: SSt, d: SPl, n: nat, wr: bool, f1: Seq<Fact>, f2: Seq<Fact>)
    requires ext(a, c), st_in(a.ns@, st), pl_in(a.ns@, d), facts_in(a.ns@, f1), facts_in(a.ns@, f2), granted(a.ns@, st, d, n, wr, f1, f2),
    ensures granted(c.ns@, st, d, n, wr, f1, f2),
{
    reveal(granted);
    lemma_facts_ext(a, c, f1);
    lemma_facts_ext(a, c, f2);
    assert forall|b: Bk, v: Vw, p: Pt, pl: Pl| #[trigger] mir_ok(c.ns@, st, b, v, p) && facts_ok(c.ns@, b.q, f1) && #[trigger] pl_ok(v, c.ns@, b.q, d, pl) && has(v.mem, pl.p, n, wr) implies facts_ok(c.ns@, b.q, f2) by {
        lemma_mir_back(a, c, st, b, v, p);
        lemma_pl_same(a, c, v, b.q, d, pl);
    }
}

} // verus!

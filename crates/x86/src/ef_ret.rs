//! **A return** (docs/x86/calls.md §2.4): a piece ends with RET, and with MIR in a block that ends in `Return` of the activation that the machine's began with. The pair is then in the
//! activation that waited, at its call (`Site`), with new variables: the registers as the callee left them, and the parts of the result (`Fun::res`), each from the register or the
//! place in the area where the callee has it. MIR's objects of the callee are dead, and MIR writes the result to where the caller wants it. If others may see that place, the machine
//! may yet have to write it there: so the cut after a return (`Rets::r`) may begin with writes of MIR's.
#[cfg(verus_keep_ghost)]
use crate::ef_place::{lemma_owned, owned};
#[cfg(verus_keep_ghost)]
use crate::abi::high;
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::abi_pass::byte_of;
use crate::ef_act::*;
use crate::ef_cut::*;
#[cfg(verus_keep_ghost)]
use crate::ef_frame::*;
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::{lemma_bytes_kept, lemma_extent, ptrs_kept, whole_objs};
#[cfg(verus_keep_ghost)]
use crate::ef_end::{fr_like, ob_like};
#[cfg(verus_keep_ghost)]
use crate::ef_mem::private;
#[cfg(verus_keep_ghost)]
use crate::ef_past::before;
use crate::ef_seg::*;
use crate::ef_sim::*;
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::ef_term::{lemma_who_dies, less};
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_wrote::lemma_own_same;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{byte_rep, extent, is_block, mem_rep, ptr_rep, seen, within};
use crate::eff_abi::{Known, Lie};
#[cfg(verus_keep_ghost)]
use crate::elf::loaded;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::mem_run::{code_in, Fix};
#[cfg(verus_keep_ghost)]
use crate::rt_more::same_run;
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, put_bytes, state_ok, wrap};
#[cfg(verus_keep_ghost)]
use crate::tv_mem::*;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{kill, kill_all};
use ctmir::sem_eff::{Cfg, EFr, Mem, AB, PV};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
#[cfg(verus_keep_ghost)]
use crate::ef_bare::{args_in, no_x};
use vstd::prelude::*;

verus! {

// ---- the result ----

/// The value of a part of the result: `g` the registers, `mm` the memory, `ar` the address of the area.
pub open spec fn part_at(r: Rp, g: Seq<u64>, mm: Map<u64, u8>, ar: u64) -> u64 {
    match r.at {
        Rl::Reg { d, s } => ((g[if d { 2int } else { 0int }] as nat / pow2(8 * s as nat)) % pow2(8 * r.n as nat)) as u64,
        Rl::Area(o) => le_bytes(mm, wrap(ar + o), r.n as nat) as u64,
    }
}

/// The first `n` bytes of the words are the same.
pub open spec fn low_same(x: u64, y: u64, n: nat) -> bool { forall|i: int| 0 <= i < n ==> #[trigger] byte_of(x, i) == byte_of(y, i) }

/// The value `x` of the part `r` says what the chunk `c` over `ns` says. No pointer to a private object leaves its function.
pub open spec fn part_is(r: Rp, x: u64, c: Ck, ns: Seq<Node>, q: Rho) -> bool {
    c.n == r.n && r.lo <= x <= r.hi && match (r.k, c.k) {
        (_, CK::Un) => r.k is Un || (r.k is Int && r.n <= 8) || (r.k is Word && r.n == 8),
        (Rk::Int, CK::Int(t)) => low_same(x, val(ns, q, t), r.n as nat),
        (Rk::Word, CK::Word(t)) => low_same(x, val(ns, q, t), 8),
        (Rk::Word, CK::Int(t)) => r.n == 8 && low_same(x, val(ns, q, t), 8),
        _ => false,
    }
}

/// The caller's chunk `c` is the part `r`, whose value is `x`.
pub open spec fn part_to(r: Rp, x: u64, c: Ck, ns: Seq<Node>, q: Rho) -> bool {
    c.n == r.n && match (r.k, c.k) {
        (Rk::Un, CK::Un) => true,
        (Rk::Int, CK::Int(t)) => low_same(x, val(ns, q, t), r.n as nat),
        (Rk::Word, CK::Word(t)) => low_same(x, val(ns, q, t), 8),
        _ => false,
    }
}

/// What the callee's chunks `cs` describe, the caller's, `rs`, do.
proof fn lemma_parts(v: Vw, v2: Vw, res: Seq<Rp>, xs: Seq<u64>, cs: Seq<Ck>, ns: Seq<Node>, q: Rho, rs: Seq<Ck>, ns2: Seq<Node>, q2: Rho, bs: Seq<AB>)
    requires
        cks_ok(v, ns, q, cs, bs), words_kept(v.kn, v.mem, v.l, v2.mem, v2.l), v2.kn == v.kn, res.len() == xs.len() == cs.len() == rs.len(),
        forall|i: int| 0 <= i < res.len() ==> part_is(res[i], xs[i], #[trigger] cs[i], ns, q),
        forall|i: int| 0 <= i < res.len() ==> part_to(res[i], xs[i], #[trigger] rs[i], ns2, q2),
    ensures cks_ok(v2, ns2, q2, rs, bs),
    decreases cs.len(),
{
    if cs.len() > 0 {
        let (c, d, u) = (cs[0], rs[0], bs.take(cs[0].n as int));
        assert(part_is(res[0], xs[0], c, ns, q) && part_to(res[0], xs[0], d, ns2, q2));
        assert(ck_ok(v, ns, q, c, u));
        assert(ck_ok(v2, ns2, q2, d, u)) by {
            if let CK::Word(t2) = d.k {
                let f2 = |i: int| byte_of(val(ns2, q2, t2), i);
                if let CK::Word(t) = c.k {
                    let f = |i: int| byte_of(val(ns, q, t), i);
                    assert forall|i: int| 0 <= i < 8 implies #[trigger] f(i) == f2(i) by { assert(byte_of(xs[0], i) == byte_of(val(ns, q, t), i) && byte_of(xs[0], i) == byte_of(val(ns2, q2, t2), i)); }
                    lemma_bytes_kept(v.kn, v.mem, v.l, v2.mem, v2.l, u, 0, f, f2);
                } else {
                    assert forall|i: int| 0 <= i < u.len() implies #[trigger] byte_rep(v2.kn, v2.mem, v2.l, u, 0, i, f2) by {
                        if let CK::Int(t) = c.k { assert(byte_of(xs[0], i) == byte_of(val(ns, q, t), i) && byte_of(xs[0], i) == byte_of(val(ns2, q2, t2), i)); assert(u[i] is Un || u[i] == AB::By(byte_of(val(ns, q, t), i), None)); }
                    }
                }
            }
            if let CK::Int(t2) = d.k {
                assert forall|i: int| 0 <= i < u.len() implies #[trigger] u[i] is Un || u[i] == AB::By(byte_of(val(ns2, q2, t2), i), None) by {
                    if let CK::Int(t) = c.k { assert(byte_of(xs[0], i) == byte_of(val(ns, q, t), i) && byte_of(xs[0], i) == byte_of(val(ns2, q2, t2), i)); }
                }
            }
        }
        lemma_parts(v, v2, res.drop_first(), xs.drop_first(), cs.drop_first(), ns, q, rs.drop_first(), ns2, q2, bs.skip(c.n as int));
    }
}

// ---- the end of the callee ----

/// **What the check of a return shows**: the caller finds its registers as they were, and the result, `cs`, where the table says.
#[verifier::opaque]
pub open spec fn gives(t: Tab, f: nat, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, cs: Seq<Ck>) -> bool {
    let u = t.funs[f as int];
    &&& f < t.funs.len() && !u.never && (u.still ==> m.log@.len() == 0) && m.hs@ == u.hs@ && m.g@.len() == 16 && st.frs@.len() == 1 && cs.len() == u.res@.len()
    &&& forall|i: int| 0 <= i < cs.len() ==> ((#[trigger] u.res@[i]).at matches Rl::Area(o) ==> u.area matches Some(n) && o + u.res@[i].n <= n)
    &&& forall|q: Rho| sane(u, q) && #[trigger] facts_ok(ns, q, facts) ==> {
        &&& logs(ns, q, m.log@, st.log@, but(u))
        &&& forall|r: int| 0 <= r < 16 && saved(r) ==> val(ns, q, #[trigger] m.g@[r]) == q.vars[V_GPR + r]
        &&& forall|i: int| 0 <= i < cs.len() ==> part_is(u.res@[i], part_at(u.res@[i], regs(ns, q, m), lmem(ns, q, m.log@), q.vars[V_GPR + 7]), #[trigger] cs[i], ns, q)
    }
}

pub open spec fn regs(ns: Seq<Node>, q: Rho, m: MS) -> Seq<u64> { Seq::new(16, |i: int| val(ns, q, m.g@[i])) }

/// The machine has returned from `funs[f]`, and MIR is at the end of the block that returns, before the activation's locals die (`p`); `m`, `st`: the states there.
pub open spec fn done(t: Tab, we: We, w: Side, f: nat, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, cs: Seq<Ck>, bs: Seq<AB>, b: Bk, v: Vw, p: Pt) -> bool {
    &&& ended(t, we, w, f, ns, facts, m, st, b, v, p) && gives(t, f, ns, facts, m, st, cs) && cks_ok(v, ns, b.q, cs, bs) && mem_r(p) != p.c.mem
    &&& p.s.rip == b.lay.ret && p.s.gpr[4] == wrap(b.lay.rsp + 8)
}

/// MIR's memory with the callee's locals dead.
pub open spec fn mem_r(p: Pt) -> Mem { left(p.c.mem, p.c.stk.last()) }

pub open spec fn v_r(v: Vw, p: Pt) -> Vw { Vw { mem: mem_r(p), ..v } }

/// No number is settled for `mem`.
#[verifier::opaque]
pub open spec fn none_for(nu: Map<(Mem, PV), Seq<u8>>, mem: Mem) -> bool { forall|p: PV| !#[trigger] nu.contains_key((mem, p)) }

/// What dies is the callee's: its private objects and what it made seen.
proof fn lemma_left(ns: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt)
    requires mir_ok(ns, st, b, v, p), mem_rep(b.kn, v.mem, v.l, p.s), told(v, p.ch.nu, p.s.mem), st.frs@.len() == 1,
    ensures
        rel(b.kn, mem_r(p), v.l, p.s, b.f, locs_of(b.low)), words_kept(b.kn, v.mem, v.l, mem_r(p), v.l), calm(b, v_r(v, p)), reach(b, v_r(v, p)), told(v_r(v, p), p.ch.nu, p.s.mem),
        mem_r(p) != p.c.mem ==> none_for(p.ch.nu, mem_r(p)),
        mem_r(p).objs.len() == v.mem.objs.len(), mem_r(p).maps == v.mem.maps, p.c.stk.drop_last() == b.low, p.c.stk.len() == b.low.len() + 1,
{
    let (fr, m1, v1) = (p.c.stk.last(), mem_r(p), v_r(v, p));
    assert(p.c.stk.drop_last() =~= b.low);
    thm_gone(b.kn, v.mem, v.l, p.s, b.f, locs_of(b.low), fr.locs);
    lemma_who_dies(v.mem, fr.locs, fr.locs.len());
    assert(fr.locs.take(fr.locs.len() as int) =~= fr.locs);
    lemma_kept_log(v.mem, fr.locs, fr.locs.len());
    assert(fr_ok(v, ns, b.q, st.frs@[0], fr)) by { assert(p.c.stk[b.low.len() as int] == fr); }
    assert forall|k: nat| #[trigger] b.rest.contains(k) implies m1.objs[k as int] == v.mem.objs[k as int] by {
        assert(private(v.mem, v.l, k) && !v.ob.contains(k));
        if fr.locs.contains(k) {
            let i = choose|i: int| 0 <= i < fr.locs.len() && fr.locs[i] == k;
            assert(loc_ok(v, ns, b.q, st.frs@[0].locs@[i], fr.locs[i]));
        }
    }
    assert(crate::ef_seg::lows_live(b.low, b.mem0, m1)) by {
        assert(crate::ef_frame::once(locs_of(p.c.stk))) by { reveal(laid); }
        crate::ef_seg::lemma_lows(b.low, p.c.stk, v.mem, m1);
        assert forall|k: nat| k < b.mem0.objs.len() implies (#[trigger] v.mem.objs[k as int]).kind == b.mem0.objs[k as int].kind by { assert(same_place(b.mem0.objs[k as int], (b.l0.at)(k), v.mem.objs[k as int], (v.l.at)(k))); }
        crate::ef_seg::lemma_lows_trans(b.low, b.mem0, v.mem, m1);
    }
    assert(calm(b, v1)) by {
        lemma_owned(v, v1);
        assert forall|k: nat| k < b.mem0.objs.len() implies same_place(#[trigger] b.mem0.objs[k as int], (b.l0.at)(k), m1.objs[k as int], (v.l.at)(k)) by {
            assert(same_place(b.mem0.objs[k as int], (b.l0.at)(k), v.mem.objs[k as int], (v.l.at)(k)));
        }
        assert forall|k: nat| #[trigger] seen(m1, v.l, k) implies (k >= b.since && m1.objs[k as int].wr) || seen(b.mem0, b.l0, k) by { assert(seen(v.mem, v.l, k)); }
    }
    assert(reach(b, v1)) by {
        assert forall|k: nat, x: u64| #[trigger] on_obj(m1, v.l, k, x) implies on_obj(v.mem, v.l, k, x) && m1.objs[k as int].wr == v.mem.objs[k as int].wr by {}
        assert forall|k: nat, a: nat, x: u64| #[trigger] on_copy(v.kn, m1, k, a, x) implies on_copy(v.kn, v.mem, k, a, x) by {}
    }
    lemma_told_left(v, m1, p.ch.nu, p.s.mem);
}

/// Killing is no write.
proof fn lemma_kept_log(mem: Mem, ids: Seq<nat>, n: nat)
    ensures kill_all(mem, ids, n).log == mem.log, kill_all(mem, ids, n).maps == mem.maps,
    decreases n,
{
    if n > 0 && n <= ids.len() { lemma_kept_log(mem, ids, (n - 1) as nat); }
}

/// No number was settled for a memory that is new.
proof fn lemma_told_left(v: Vw, m1: Mem, nu: Map<(Mem, PV), Seq<u8>>, mm: Map<u64, u8>)
    requires
        told(v, nu, mm), m1.log == v.mem.log, m1.maps == v.mem.maps, m1.objs.len() == v.mem.objs.len(),
        forall|k: int| 0 <= k < m1.objs.len() ==> (#[trigger] m1.objs[k]).live ==> v.mem.objs[k].live, forall|k: int| 0 <= k < m1.objs.len() ==> #[trigger] m1.objs[k] == (ctmir::sem_eff::Obj { live: m1.objs[k].live, ..v.mem.objs[k] }),
    ensures told(Vw { mem: m1, ..v }, nu, mm), m1 != v.mem ==> none_for(nu, m1),
{
    reveal(none_for);
    assert(twins(v.kn, m1, mm)) by { assert forall|k: int| 0 <= k < m1.objs.len() implies (#[trigger] m1.objs[k]).size == v.mem.objs[k].size by {} }
    assert forall|mem: Mem, p: PV| #[trigger] nu.contains_key((mem, p)) implies before(mem, m1) by { assert(before(mem, v.mem)); }
    if exists|p: PV| #[trigger] nu.contains_key((m1, p)) {
        let p = choose|p: PV| #[trigger] nu.contains_key((m1, p));
        assert(before(m1, v.mem));
        assert(m1.objs =~= v.mem.objs) by {
            assert forall|k: int| 0 <= k < m1.objs.len() implies m1.objs[k] == v.mem.objs[k] by { assert(v.mem.objs[k].live ==> m1.objs[k].live); }
        }
        assert(m1 == v.mem);
    }
}

pub proof fn lemma_loc_in(stk: Seq<EFr>, i: int) -> (r: (int, int))
    requires 0 <= i < locs_of(stk).len(),
    ensures 0 <= r.0 < stk.len(), 0 <= r.1 < stk[r.0].locs.len(), stk[r.0].locs[r.1] == locs_of(stk)[i],
    decreases stk.len(),
{
    let n = locs_of(stk.drop_last()).len();
    if i < n { let r = lemma_loc_in(stk.drop_last(), i); (r.0, r.1) } else { (stk.len() - 1, i - n) }
}

/// Of what the callee made, nothing is left on the stack.
proof fn lemma_none_left(t: Tab, we: We, f: nat, b: Bk, v1: Vw, s: MState, k: nat, x: u64)
    requires
        footing(t, we, f, b), rel(b.kn, v1.mem, v1.l, s, b.f, locs_of(b.low)), v1.l.heap == b.l0.heap, on_obj(v1.mem, v1.l, k, x), on_stack(we, x), k >= b.since,
        b.l0.heap ==> forall|x: u64| #[trigger] on_stack(we, x) ==> !areas(s, b.kn.recs, x as int),
    ensures false,
{
    reveal(stands);
    if is_block(v1.mem, v1.l, k) {
        lemma_extent(b.kn, v1.mem, v1.l, s, k);
        lemma_in_area(b.kn, v1.mem, v1.l, s, k, x as int);
    } else {
        let all = locs_of(b.low);
        let i = choose|i: int| #[trigger] is_local(v1.mem, b.f, all, k, i);
        assert(v1.mem.objs[k as int].live);
        assert(is_local(v1.mem, b.f, all, k, i));
        let r = lemma_loc_in(b.low, i);
        assert(b.low[r.0].locs[r.1] < b.since);
    }
}

// ---- the caller's cut ----

/// What the table has for the return to a site: the cut there, over the site's arena and more; its variables are the site's, then the sixteen registers, then the parts of the result.
/// `st0`: MIR's state before the result is written, `rs`: the result.
pub struct Rets { pub r: Stop, pub st0: SSt, pub rs: Vec<Ck> }

/// The values of the new variables.
pub open spec fn ex_of(res: Seq<Rp>, s: MState, ar: u64) -> Seq<u64> { Seq::new(16 + res.len(), |i: int| if i < 16 { s.gpr[i] } else { part_at(res[i - 16], s.gpr, s.mem, ar) }) }

/// What the caller may take for granted about them.
pub open spec fn ex_ok(u: Fun, s: Site, u2: Fun, vs: Seq<u64>, ex: Seq<u64>) -> bool {
    &&& vs.len() == V_CUT + s.nv && ex.len() == 16 + u2.res@.len() && facts_ok(s.a.ns@, q_of(vs), s.facts@)
    &&& forall|i: int| 0 <= i < u2.res@.len() ==> part_held(#[trigger] u2.res@[i], ex[16 + i], ex)
    &&& u.g.stk <= vs[V_RSP as int] && (u2.area matches Some(z) ==> val(s.a.ns@, q_of(vs), s.area) + z <= u64::MAX)
}

pub open spec fn part_held(r: Rp, x: u64, ex: Seq<u64>) -> bool { r.lo <= x <= r.hi && (r.n <= 8 ==> x < pow2(8 * r.n as nat)) && (r.at is Reg ==> x == part_at(r, ex, Map::empty(), 0)) }

/// The variables are below `z`.
pub open spec fn vars_under(ns: Seq<Node>, z: int) -> bool { forall|i: int| 0 <= i < ns.len() ==> ((#[trigger] ns[i]) matches Node::Var(j) ==> j < z) }

/// Term `t` is the variable of part `i`, which is `n` bytes `o` into the area, at `x`.
pub open spec fn in_area(s: Site, u2: Fun, ns: Seq<Node>, q: Rho, i: int, n: u8, t: usize, x: int) -> bool {
    &&& 0 <= i < u2.res@.len() && n_ok(n) && u2.res@[i].n == n && t < ns.len() && ns[t as int] == Node::Var((V_CUT + s.nv + 16 + i) as usize)
    &&& u2.res@[i].at matches Rl::Area(o) && u2.area matches Some(z) && o + n <= z && x == val(ns, q, s.area) + o
}

/// A slot of the site, or a part of the result.
pub open spec fn slot_back(s: Site, u2: Fun, ns: Seq<Node>, q: Rho, k: Slot) -> bool {
    (s.m.stk@.contains(k) && k.t < s.a.ns@.len()) || exists|i: int| #[trigger] in_area(s, u2, ns, q, i, k.n, k.t, q.vars[V_RSP as int] - k.off)
}

/// A write of what is there: a part of the result, or what the caller had written.
pub open spec fn wr_back(s: Site, u2: Fun, ns: Seq<Node>, q: Rho, w: Wr) -> bool {
    (exists|i: int| #[trigger] in_area(s, u2, ns, q, i, w.n, w.t, val(ns, q, w.at) as int)) || (exists|i: int| #[trigger] is_kept(s, ns, q, i, w)) || exists|i: int| #[trigger] is_bare(s, ns, q, i, w)
}

pub open spec fn is_bare(s: Site, ns: Seq<Node>, q: Rho, i: int, w: Wr) -> bool {
    0 <= i < s.bare@.len() && w.n == s.bare@[i].n && w.t == s.bare@[i].t && w.t < s.a.ns@.len() && val(ns, q, w.at) == wrap(q.vars[V_RSP as int] - s.bare@[i].off)
}

pub open spec fn is_kept(s: Site, ns: Seq<Node>, q: Rho, i: int, w: Wr) -> bool {
    0 <= i < s.kept@.len() && w.n == s.kept@[i].n && w.t == s.kept@[i].t && w.t < s.a.ns@.len() && val(ns, q, w.at) == wrap(q.vars[V_GPR + 7] + s.kept@[i].off)
}

/// The site's activation `i` after the return: the last goes on at the site's block.
pub open spec fn fr_on(s: Site, i: int) -> SFr { if i == s.st.frs@.len() - 1 { SFr { bb: s.next->Some_0, ..s.st.frs@[i] } } else { s.st.frs@[i] } }

/// What of the check depends on no valuation.
pub open spec fn takes_at(u: Fun, u2: Fun, s: Site, y: Rets) -> bool {
    let (cs, rn, z0, n) = (s.a.ns@, y.r.a.ns@, V_CUT + s.nv, s.st.frs@.len() as int);
    &&& y.r.f == s.f && ext(s.a, y.r.a) && s.a.wf() && y.r.a.wf() && y.r.cans@ == s.cans@ && crate::ef_cans::rds_in(cs, s.cans@) && plain(cs) && plain(rn) && vars_under(cs, z0) && y.r.nv == s.nv + 16 + u2.res@.len() && z0 + 16 + u2.res@.len() <= usize::MAX
    // the machine
    &&& y.r.m.pc == s.m.pc && y.r.m.fl == (SFl { cf: None, zf: None, sf: None, of: None, lt: None }) && y.r.m.x@.len() == 0 && y.r.m.hs@ == u.hs@ && y.r.m.g@.len() == 16 && s.m.g@.len() == 16
    &&& forall|r: int| 0 <= r < 16 ==> (#[trigger] y.r.m.g@[r]) < rn.len() && if saved(r) || r == 4 { y.r.m.g@[r] == s.m.g@[r] && s.m.g@[r] < cs.len() } else { rn[y.r.m.g@[r] as int] == Node::Var((z0 + r) as usize) }
    &&& u2.area is Some ==> s.area < cs.len()
    // MIR
    &&& n > 0 && st_in(cs, s.st) && to_in(cs, s.dest) && s.st.log@.len() == 0 && s.st.mark.1 == s.st.obs@.len()
    &&& y.st0.log@.len() == 0 && y.st0.mark == s.st.mark && y.st0.frs@.len() == n && y.st0.obs@.len() == s.st.obs@.len()
    &&& s.next is Some
    &&& forall|i: int| 0 <= i < n ==> fr_like(fr_on(s, i), #[trigger] y.st0.frs@[i])
    &&& forall|i: int| 0 <= i < s.st.obs@.len() ==> ob_like(s.st.obs@[i], #[trigger] y.st0.obs@[i])
    &&& y.rs@.len() == u2.res@.len()
}

pub open spec fn takes_in(s: Site, u2: Fun, y: Rets, ex: Seq<u64>, q: Rho) -> bool {
    let rn = y.r.a.ns@;
    &&& facts_ok(rn, q, y.r.facts@)
    &&& forall|i: int| 0 <= i < u2.res@.len() ==> part_to(u2.res@[i], ex[16 + i], #[trigger] y.rs@[i], rn, q)
    &&& forall|j: int| 0 <= j < y.r.m.stk@.len() ==> slot_back(s, u2, rn, q, #[trigger] y.r.m.stk@[j])
    &&& forall|j: int| 0 <= j < y.r.m.log@.len() ==> wr_back(s, u2, rn, q, #[trigger] y.r.m.log@[j])
}

/// **What the check of the cut after a return shows.**
#[verifier::opaque]
pub open spec fn takes(u: Fun, u2: Fun, s: Site, y: Rets) -> bool {
    takes_at(u, u2, s, y) && forall|vs: Seq<u64>, ex: Seq<u64>| #[trigger] ex_ok(u, s, u2, vs, ex) ==> takes_in(s, u2, y, ex, q_of(vs + ex))
}

/// Everything known of the pair once the callee's locals are dead; `stk`: MIR's activations before the return, `s`: the machine after it.
pub open spec fn gone(t: Tab, we: We, f: nat, b: Bk, v1: Vw, acts: Seq<Act>, stk: Seq<EFr>, s: MState) -> bool {
    &&& footing(t, we, f, b) && acts.len() > 0 && chain(t, acts, me(f, b)) && waits(t, acts, me(f, b), b.kn, v1.mem, v1.l, stk, s.mem) && all_stood(t, we, acts) && olds_wait(t, acts, b.kn, v1.l.heap, s.mem)
    &&& rel(b.kn, v1.mem, v1.l, s, b.f, locs_of(b.low)) && v1.kn == b.kn && b.rest == rest_of(acts) && b.lent == lent_of(t, acts) && since_ok(acts, b.since)
    &&& calm(b, v1) && reach(b, v1) && may_ok(b.q.may, b.lay, b.s0) && s.mem.dom() == b.s0.mem.dom() && s.wr == b.s0.wr && state_ok(s) && !s.df
    &&& stk.len() == b.low.len() + 1 && stk.drop_last() == b.low && le_bytes(s.mem, b.lay.rsp, 8) == b.lay.ret
    &&& loaded(we.img, b.lay.base, s) && forall|x: u64| !b.s0.wr.contains(x) ==> #[trigger] s.mem[x] == b.s0.mem[x]
    &&& b.l0.heap ==> forall|x: u64| #[trigger] on_stack(we, x) ==> !crate::alloc_rep::own(s, b.kn.recs, x as int) && !areas(s, b.kn.recs, x as int)
    &&& forall|k: nat, x: u64| #[trigger] on_obj(v1.mem, v1.l, k, x) && on_stack(we, x) ==> k < b.since && x >= b.lay.rsp + 8
    // the registers
    &&& forall|r: int| 0 <= r < 16 && (saved(r) || r == 4) ==> #[trigger] s.gpr[r] == tv(t, acts.last(), site(t, acts.last()).m.g@[r])
}

/// The caller's piece.
pub open spec fn b_to(t: Tab, b: Bk, v1: Vw, acts: Seq<Act>, stk: Seq<EFr>, s: MState) -> Bk {
    let (a, dl) = (acts.last(), acts.drop_last());
    let c = site(t, a);
    let b1 = Bk {
        z: fix_of(t, b, c.f as int), lay: a.lay, s0: MState { gpr: a.vs.subrange(V_GPR as int, V_GPR + 16), ..s }, low: stk.take(a.lo as int), mem0: v1.mem, l0: v1.l, rest: rest_of(dl),
        since: a.from, lent: a.given, sees: fun(t, a).sees, back: back_of(stk, a.lo), ..b
    };
    Bk { q: Rho { vars: a.vs + ex_of(t.funs[c.to as int].res@, s, tv(t, a, c.area)), mem: s.mem, may: may_next(b1, fun(t, a).hs@, v1), lv: crate::ef_cut::lv_next(b1, fun(t, a).hs@), gs: fun(t, a).g.gs@, ..b.q }, ..b1 }
}

proof fn lemma_last_ok(t: Tab, we: We, f: nat, b: Bk, v1: Vw, acts: Seq<Act>, stk: Seq<EFr>, s: MState)
    requires gone(t, we, f, b, v1, acts, stk, s),
    ensures ({
        let a = acts.last();
        &&& act_ok(t, a) && link(t, a, me(f, b)) && act_mem(t, a, s.mem) && act_mir(t, a, b.kn, v1.mem, v1.l, stk) && act_clear(t, a, v1.mem, v1.l) && act_dest(t, a, b.kn, v1.mem, v1.l, back_of(stk, b.low.len()))
        &&& stands(t, we, site(t, a).f as nat, a.lay, a.vs, a.given, a.from, a.c) && a.given == lent_of(t, acts.drop_last()) && since_ok(acts.drop_last(), a.from) && crate::ef_cans::rds_off(t, we, a)
    }),
{
    let n = acts.len() - 1;
    assert(acts[n] == acts.last());
    assert(above(t, acts, me(f, b), n) == me(f, b));
    assert(stood(t, we, acts, n));
    reveal(chain);
    reveal(waits);
    reveal(rooted);
    assert(act_ok(t, acts[n]));
    assert(acts.take(n) =~= acts.drop_last());
}

/// What the caller got on its stack is still there, apart from all that others may see.
proof fn lemma_args_to(t: Tab, we: We, f: nat, b: Bk, v1: Vw, acts: Seq<Act>, stk: Seq<EFr>, s: MState)
    requires gone(t, we, f, b, v1, acts, stk, s),
    ensures ({
        let lay = acts.last().lay;
        &&& args_in(lay, s) && forall|k: nat, x: u64| #[trigger] on_obj(v1.mem, v1.l, k, x) ==> !sent(lay, x as int)
        &&& forall|x: u64| sent(lay, x as int) ==> !#[trigger] acts.last().given.contains(x)
    }),
{
    lemma_last_ok(t, we, f, b, v1, acts, stk, s);
    let (a, dl) = (acts.last(), acts.drop_last());
    let u = up_of(t, a);
    lemma_links_to(t, f, b, acts, u);
    assert(we.floor <= a.lay.rsp) by { reveal(stands); }
    if dl.len() > 0 {
        let n = dl.len() - 1;
        assert(dl[n] == acts[n]);
        assert(act_mem(t, acts[n], s.mem) && act_clear(t, acts[n], v1.mem, v1.l)) by { reveal(waits); }
        assert(stood(t, we, acts, n));
    }
    assert(stack_there(we, s)) by { assert forall|x: u64| we.floor <= x < we.top implies #[trigger] s.wr.contains(x) && s.mem.dom().contains(x) by { assert(b.s0.wr.contains(x)); } }
    lemma_args_acts(t, we, dl, u, s);
    lemma_args_lone(t, dl, u, v1.mem, v1.l);
}

/// What may be reached from the caller's cut on.
proof fn lemma_may_to(t: Tab, we: We, f: nat, b: Bk, v1: Vw, acts: Seq<Act>, stk: Seq<EFr>, s: MState, y: u64, wr: bool)
    requires gone(t, we, f, b, v1, acts, stk, s), b_to(t, b, v1, acts, stk, s).q.may.contains((y, wr)),
    ensures ({
        let b2 = b_to(t, b, v1, acts, stk, s);
        &&& s.mem.dom().contains(y) && b2.q.may.contains((y, false)) && (wr ==> s.wr.contains(y) && !(b2.lay.rsp <= y < high(b2.lay)))
        &&& own(b2.lay, y) ==> in_hole(fun(t, acts.last()).hs@, b2.lay, y)
    }),
{
    lemma_last_ok(t, we, f, b, v1, acts, stk, s);
    let (b2, a, hs) = (b_to(t, b, v1, acts, stk, s), acts.last(), fun(t, acts.last()).hs@);
    let b1 = Bk { q: b.q, ..b2 };
    assert(b2.q.may == may_next(b1, hs, v1));
    assert(b.lay.rsp + 8 == sp_of(t, a)) by { reveal(link); }
    reveal(act_ok);
    assert(we.floor + a.lay.stk <= a.lay.rsp && a.lay.rsp + 8 <= we.top && a.lay.stk == fun(t, a).g.stk) by { reveal(stands); }
    lemma_args_to(t, we, f, b, v1, acts, stk, s);
    let (k, z) = crate::ef_call::lemma_why(b2, b1, hs, v1, y, wr);
    if on_obj(v1.mem, v1.l, k, y) && (wr ==> v1.mem.objs[k as int].wr) {
        assert(b.q.may.contains((y, wr)));
        if we.floor <= y < we.top { assert(on_stack(we, y)); }
        if we.floor <= y < a.lay.rsp + 8 { assert(zone(t, a, y)); reveal(act_clear); assert(on_zone(t, a, v1.mem, k, y)); }
    } else if b2.lent.contains(y) {
        assert(a.lay.rsp + 8 <= y < we.top) by { reveal(stands); }
        assert(b.s0.wr.contains(y));
    } else if in_hole(hs, b2.lay, y) {
        assert(we.floor <= y < a.lay.rsp) by { reveal(stands); }
        assert(b.s0.wr.contains(y));
    } else {
        assert(b.q.may.contains((y, false)));
        if own(b2.lay, y) { assert(b.s0.wr.contains(y)); crate::ef_call::lemma_copy_ro(b.kn, v1.mem, v1.l, s, k, z, y); }
    }
}

/// The site's terms mean the same with more variables.
pub proof fn lemma_more_vars(ns: Seq<Node>, vs: Seq<u64>, ex: Seq<u64>, q: Rho, i: usize)
    requires plain(ns), vars_under(ns, vs.len() as int), q.vars == vs + ex,
    ensures val(ns, q, i) == val(ns, q_of(vs), i),
    decreases i,
{
    if i < ns.len() {
        match ns[i as int] {
            Node::Var(j) => { assert((vs + ex)[j as int] == vs[j as int]); },
            Node::Bin(_, x, y) => { if x < i && y < i { lemma_more_vars(ns, vs, ex, q, x); lemma_more_vars(ns, vs, ex, q, y); } },
            Node::Low(_, x) => { if x < i { lemma_more_vars(ns, vs, ex, q, x); } },
            _ => {},
        }
    }
}

/// `q` belongs to the cut after the return to `a`, with the new variables `ex`.
pub open spec fn to_q(t: Tab, a: Act, ex: Seq<u64>, q: Rho) -> bool { q.vars == a.vs + ex && a.vs.len() == V_CUT + site(t, a).nv && ex.len() == 16 + t.funs[site(t, a).to as int].res@.len() }

pub open spec fn takes_t(t: Tab, a: Act, y: Rets) -> bool { takes_at(fun(t, a), t.funs[site(t, a).to as int], site(t, a), y) }

/// The site's terms, over the cut's arena.
proof fn lemma_terms(t: Tab, a: Act, y: Rets, ex: Seq<u64>, q: Rho)
    requires takes_t(t, a, y), to_q(t, a, ex, q),
    ensures vals_same(site(t, a).a.ns@, q, q_of(a.vs)), forall|i: usize| i < site(t, a).a.ns@.len() ==> #[trigger] val(y.r.a.ns@, q, i) == tv(t, a, i),
{
    let c = site(t, a);
    assert forall|i: usize| #[trigger] val(c.a.ns@, q, i) == val(c.a.ns@, q_of(a.vs), i) by { lemma_more_vars(c.a.ns@, a.vs, ex, q, i); }
    assert forall|i: usize| i < c.a.ns@.len() implies #[trigger] val(y.r.a.ns@, q, i) == tv(t, a, i) by { lemma_ext_val(c.a, y.r.a, q, i); assert(val(c.a.ns@, q, i) == val(c.a.ns@, q_of(a.vs), i)); }
}

/// What the check showed, of the variables' values.
proof fn lemma_takes(t: Tab, a: Act, y: Rets, ex: Seq<u64>, q: Rho)
    requires takes(fun(t, a), t.funs[site(t, a).to as int], site(t, a), y), to_q(t, a, ex, q), ex_ok(fun(t, a), site(t, a), t.funs[site(t, a).to as int], a.vs, ex),
    ensures takes_t(t, a, y), takes_in(site(t, a), t.funs[site(t, a).to as int], y, ex, q),
{
    reveal(takes);
    let (rn, q0, c, u2) = (y.r.a.ns@, q_of(a.vs + ex), site(t, a), t.funs[site(t, a).to as int]);
    assert(takes_in(c, u2, y, ex, q0));
    assert(vals_same(rn, q0, q)) by { assert forall|i: usize| #[trigger] val(rn, q0, i) == val(rn, q, i) by { lemma_plain(rn, q0, q, i); } }
    assert forall|i: int| 0 <= i < u2.res@.len() implies part_to(u2.res@[i], ex[16 + i], #[trigger] y.rs@[i], rn, q) by { assert(part_to(u2.res@[i], ex[16 + i], y.rs@[i], rn, q0)); }
    assert forall|j: int| 0 <= j < y.r.m.stk@.len() implies slot_back(c, u2, rn, q, #[trigger] y.r.m.stk@[j]) by {
        let k = y.r.m.stk@[j];
        assert(slot_back(c, u2, rn, q0, k));
        if !(c.m.stk@.contains(k) && k.t < c.a.ns@.len()) {
            let i = choose|i: int| #[trigger] in_area(c, u2, rn, q0, i, k.n, k.t, q0.vars[V_RSP as int] - k.off);
            assert(in_area(c, u2, rn, q, i, k.n, k.t, q.vars[V_RSP as int] - k.off));
        }
    }
    assert forall|j: int| 0 <= j < y.r.m.log@.len() implies wr_back(c, u2, rn, q, #[trigger] y.r.m.log@[j]) by {
        let w = y.r.m.log@[j];
        assert(wr_back(c, u2, rn, q0, w));
        if exists|i: int| #[trigger] is_kept(c, rn, q0, i, w) {
            let i = choose|i: int| #[trigger] is_kept(c, rn, q0, i, w);
            assert(is_kept(c, rn, q, i, w));
        } else if exists|i: int| #[trigger] is_bare(c, rn, q0, i, w) {
            let i = choose|i: int| #[trigger] is_bare(c, rn, q0, i, w);
            assert(is_bare(c, rn, q, i, w));
        } else {
            let i = choose|i: int| #[trigger] in_area(c, u2, rn, q0, i, w.n, w.t, val(rn, q0, w.at) as int);
            assert(in_area(c, u2, rn, q, i, w.n, w.t, val(rn, q, w.at) as int));
        }
    }
}

// ---- the machine's half ----

/// The bytes of a part of the result in the area are those of its variable.
proof fn lemma_area_word(t: Tab, a: Act, y: Rets, s: MState, q: Rho, i: int, n: u8, w: usize, x: int)
    requires
        takes_t(t, a, y), act_ok(t, a), to_q(t, a, ex_of(t.funs[site(t, a).to as int].res@, s, tv(t, a, site(t, a).area)), q),
        in_area(site(t, a), t.funs[site(t, a).to as int], y.r.a.ns@, q, i, n, w, x), 0 <= x <= u64::MAX,
    ensures val(y.r.a.ns@, q, w) == le_bytes(s.mem, x as u64, n as nat),
{
    let (c, u2) = (site(t, a), t.funs[site(t, a).to as int]);
    let ex = ex_of(u2.res@, s, tv(t, a, c.area));
    lemma_terms(t, a, y, ex, q);
    let z = V_CUT + c.nv + 16 + i;
    assert(val(y.r.a.ns@, q, w) == q.vars[z]);
    assert(q.vars[z] == ex[16 + i]);
    crate::xops::lemma_le_bound(s.mem, x as u64, n as nat);
    vstd::arithmetic::power2::lemma2_to64();
    assert(wrap(x) == x as u64);
}

/// Bytes written over themselves.
pub proof fn lemma_put_self(m: Map<u64, u8>, a: u64, n: nat)
    requires forall|k: int| 0 <= k < n ==> m.dom().contains(#[trigger] wrap(a + k)),
    ensures put_bytes(m, a, n, le_bytes(m, a, n)) == m,
    decreases n,
{
    if n > 0 {
        let r = le_bytes(m, wrap(a + 1), (n - 1) as nat);
        assert(m.dom().contains(wrap(a + 0)));
        assert(m.insert(a, m[a]) =~= m);
        assert((m[a] as nat + 0x100 * r) % 0x100 == m[a] && (m[a] as nat + 0x100 * r) / 0x100 == r) by (nonlinear_arith) requires m[a] < 0x100;
        assert forall|k: int| 0 <= k < n - 1 implies m.dom().contains(#[trigger] wrap(wrap(a + 1) + k)) by { assert(m.dom().contains(wrap(a + (k + 1)))); assert(wrap(wrap(a + 1) + k) == wrap(a + (k + 1))); }
        lemma_put_self(m, wrap(a + 1), (n - 1) as nat);
    }
}

/// One write of what the area holds.
#[verifier::spinoff_prover]
proof fn lemma_wr_self(t: Tab, a: Act, y: Rets, s: MState, q: Rho, w: Wr)
    requires
        takes_t(t, a, y), act_ok(t, a), to_q(t, a, ex_of(t.funs[site(t, a).to as int].res@, s, tv(t, a, site(t, a).area)), q), q.mem == s.mem,
        forall|x: u64| #[trigger] lent(t, a, x) ==> s.mem.dom().contains(x), t.funs[site(t, a).to as int].area matches Some(z) ==> tv(t, a, site(t, a).area) + z <= u64::MAX,
        wr_back(site(t, a), t.funs[site(t, a).to as int], y.r.a.ns@, q, w), act_mem(t, a, s.mem), given_in(t, a, s), zone_in(t, a, s),
    ensures put_bytes(s.mem, val(y.r.a.ns@, q, w.at), w.n as nat, val(y.r.a.ns@, q, w.t) as nat) == s.mem,
{
    let (rn, c, u2) = (y.r.a.ns@, site(t, a), t.funs[site(t, a).to as int]);
    let p = val(rn, q, w.at);
    if exists|i: int| #[trigger] is_kept(c, rn, q, i, w) {
        let i = choose|i: int| #[trigger] is_kept(c, rn, q, i, w);
        let k = c.kept@[i];
        assert(kept_apart(t, a, k)) by { reveal(act_ok); }
        assert(kept_held(t, a, s.mem, k)) by { reveal(act_mem); }
        assert(q.vars[V_GPR + 7] == a.vs[V_GPR + 7]);
        lemma_terms(t, a, y, ex_of(u2.res@, s, tv(t, a, c.area)), q);
        assert forall|d: int| 0 <= d < w.n implies s.mem.dom().contains(#[trigger] wrap(p + d)) by { assert(wrap(p + d) == a.vs[V_GPR + 7] + k.off + d); }
        lemma_put_self(s.mem, p, w.n as nat);
        return;
    }
    if exists|i: int| #[trigger] is_bare(c, rn, q, i, w) {
        let i = choose|i: int| #[trigger] is_bare(c, rn, q, i, w);
        lemma_bare_self(t, a, y, s, q, w, i);
        return;
    }
    let i = choose|i: int| #[trigger] in_area(c, u2, rn, q, i, w.n, w.t, p as int);
    lemma_area_word(t, a, y, s, q, i, w.n, w.t, p as int);
    lemma_terms(t, a, y, ex_of(u2.res@, s, tv(t, a, c.area)), q);
    assert forall|k: int| 0 <= k < w.n implies s.mem.dom().contains(#[trigger] wrap(p + k)) by { assert(wrap(p + k) == p + k); assert(lent(t, a, wrap(p + k))); }
    lemma_put_self(s.mem, p, w.n as nat);
}

proof fn lemma_bare_self(t: Tab, a: Act, y: Rets, s: MState, q: Rho, w: Wr, i: int)
    requires
        takes_t(t, a, y), act_ok(t, a), to_q(t, a, ex_of(t.funs[site(t, a).to as int].res@, s, tv(t, a, site(t, a).area)), q), is_bare(site(t, a), y.r.a.ns@, q, i, w), act_mem(t, a, s.mem), zone_in(t, a, s),
    ensures put_bytes(s.mem, val(y.r.a.ns@, q, w.at), w.n as nat, val(y.r.a.ns@, q, w.t) as nat) == s.mem,
{
    let (rn, c, u2) = (y.r.a.ns@, site(t, a), t.funs[site(t, a).to as int]);
    let (p, k) = (val(rn, q, w.at), c.bare@[i]);
    assert(bare_apart(t, a, k) && a.lay.rsp + 8 <= u64::MAX && a.vs[V_RSP as int] == a.lay.rsp) by { reveal(act_ok); }
    assert(bare_held(t, a, s.mem, k)) by { reveal(act_mem); }
    assert(q.vars[V_RSP as int] == a.vs[V_RSP as int]);
    lemma_terms(t, a, y, ex_of(u2.res@, s, tv(t, a, c.area)), q);
    assert(p == a.lay.rsp - k.off);
    assert forall|d: int| 0 <= d < w.n implies s.mem.dom().contains(#[trigger] wrap(p + d)) by { assert(zone(t, a, wrap(p + d))); }
    lemma_put_self(s.mem, p, w.n as nat);
}

/// Its frame is mapped.
pub open spec fn zone_in(t: Tab, a: Act, s: MState) -> bool { forall|x: u64| #[trigger] zone(t, a, x) ==> s.mem.dom().contains(x) }

/// The area that `a` was given is mapped.
pub open spec fn given_in(t: Tab, a: Act, s: MState) -> bool {
    fun(t, a).area matches Some(z) ==> forall|x: u64| a.vs[V_GPR + 7] <= x < a.vs[V_GPR + 7] + z ==> #[trigger] s.mem.dom().contains(x)
}

/// The writes that the cut begins with change nothing.
#[verifier::spinoff_prover]
proof fn lemma_log_self(t: Tab, a: Act, y: Rets, s: MState, q: Rho, log: Seq<Wr>)
    requires
        takes_t(t, a, y), act_ok(t, a), to_q(t, a, ex_of(t.funs[site(t, a).to as int].res@, s, tv(t, a, site(t, a).area)), q), q.mem == s.mem,
        forall|x: u64| #[trigger] lent(t, a, x) ==> s.mem.dom().contains(x), t.funs[site(t, a).to as int].area matches Some(z) ==> tv(t, a, site(t, a).area) + z <= u64::MAX,
        forall|j: int| 0 <= j < log.len() ==> wr_back(site(t, a), t.funs[site(t, a).to as int], y.r.a.ns@, q, #[trigger] log[j]), act_mem(t, a, s.mem), given_in(t, a, s), zone_in(t, a, s),
    ensures lmem(y.r.a.ns@, q, log) == s.mem,
    decreases log.len(),
{
    if log.len() > 0 {
        lemma_log_self(t, a, y, s, q, log.drop_last());
        assert(wr_back(site(t, a), t.funs[site(t, a).to as int], y.r.a.ns@, q, log[log.len() - 1]));
        lemma_wr_self(t, a, y, s, q, log.last());
    }
}

proof fn lemma_gone_mach(t: Tab, we: We, f: nat, b: Bk, v1: Vw, acts: Seq<Act>, stk: Seq<EFr>, s: MState)
    requires gone(t, we, f, b, v1, acts, stk, s),
    ensures
        state_ok(s) && !s.df && s.mem.dom() == b.s0.mem.dom() && s.wr == b.s0.wr,
        forall|r: int| 0 <= r < 16 && (saved(r) || r == 4) ==> #[trigger] s.gpr[r] == tv(t, acts.last(), site(t, acts.last()).m.g@[r]),
{
}

/// The machine is at the cut.
proof fn lemma_mac_to(t: Tab, we: We, w: Side, f: nat, b: Bk, v1: Vw, acts: Seq<Act>, y: Rets, p: Pt, stk: Seq<EFr>)
    requires
        gone(t, we, f, b, v1, acts, stk, p.s), takes(fun(t, acts.last()), t.funs[site(t, acts.last()).to as int], site(t, acts.last()), y),
        ex_ok(fun(t, acts.last()), site(t, acts.last()), t.funs[site(t, acts.last()).to as int], acts.last().vs, ex_of(t.funs[site(t, acts.last()).to as int].res@, p.s, tv(t, acts.last(), site(t, acts.last()).area))),
        p.s.rip == b.lay.ret, same_run(w.z, b.z), p.k == b.k, b.z.ctx.fs == b.lay.fs, b.z.rsp0 + 8 <= u64::MAX,
    ensures mac_ok(w, fun(t, acts.last()).g, y.r.a.ns@, y.r.m, b_to(t, b, v1, acts, stk, p.s), p),
{
    lemma_gone_mach(t, we, f, b, v1, acts, stk, p.s);
    let (a, b2) = (acts.last(), b_to(t, b, v1, acts, stk, p.s));
    let (c, u2, g, rn, q, lay) = (site(t, a), t.funs[site(t, a).to as int], fun(t, a).g, y.r.a.ns@, b2.q, a.lay);
    let ex = ex_of(u2.res@, p.s, tv(t, a, c.area));
    lemma_last_ok(t, we, f, b, v1, acts, stk, p.s);
    lemma_takes(t, a, y, ex, q);
    lemma_terms(t, a, y, ex, q);
    assert(may_ok(q.may, lay, b2.s0) && holes_ok(y.r.m.hs@, q.may, lay)) by {
        assert forall|z: u64, wr: bool| #[trigger] q.may.contains((z, wr)) implies p.s.mem.dom().contains(z) && q.may.contains((z, false)) && (wr ==> p.s.wr.contains(z) && !(lay.rsp <= z < high(lay))) by {
            lemma_may_to(t, we, f, b, v1, acts, stk, p.s, z, wr);
        }
        assert forall|z: u64| own(lay, z) && #[trigger] q.may.contains((z, false)) implies in_hole(y.r.m.hs@, lay, z) by { lemma_may_to(t, we, f, b, v1, acts, stk, p.s, z, false); }
    }
    assert(a.lay.base == b.lay.base && a.lay.fs == b.lay.fs && b.lay.ret == ret_to(a.lay, c.m.pc)) by { reveal(link); }
    lemma_put_to(t, we, f, b, v1, acts, stk, p.s, ex);
    lemma_stk_to(t, we, f, b, v1, acts, y, stk, p.s);
    let u = p.s;
    assert(c.f < t.funs.len()) by { reveal(act_ok); }
    lemma_args_to(t, we, f, b, v1, acts, stk, p.s);
    crate::ef_bare::lemma_args_mem(lay, p.s, b2.s0);
    assert(lay.args.len() == crate::ef_bare::argc(g.gs@)) by { reveal(stands); }
    crate::ef_cut::lemma_at_hand(t, we, c.f as int, lay, b2.s0);
    assert(lmem(rn, q, y.r.m.log@) == u.mem) by {
        lemma_lent_to(t, we, f, b, v1, acts, stk, u);
        lemma_given_to(t, we, f, b, v1, acts, stk, u);
        lemma_log_self(t, a, y, u, q, y.r.m.log@);
    }
    assert(mem_now(rn, q, lay, b2.s0, y.r.m.log@, u));
    assert forall|i: int| 0 <= i < 16 implies u.gpr[i] == val(rn, q, #[trigger] y.r.m.g@[i]) by {
        if saved(i) || i == 4 { assert(u.gpr[i] == tv(t, a, c.m.g@[i])); } else {
            assert(rn[y.r.m.g@[i] as int] == Node::Var((V_CUT + c.nv + i) as usize));
            assert(q.vars[V_CUT + c.nv + i] == ex[i]);
        }
    }
    assert(mrel(rn, q, lay, b2.s0, y.r.m, u));
}

/// The caller's own area is of the stack.
proof fn lemma_given_to(t: Tab, we: We, f: nat, b: Bk, v1: Vw, acts: Seq<Act>, stk: Seq<EFr>, s: MState)
    requires gone(t, we, f, b, v1, acts, stk, s),
    ensures given_in(t, acts.last(), s), zone_in(t, acts.last(), s),
{
    lemma_last_ok(t, we, f, b, v1, acts, stk, s);
    let a = acts.last();
    reveal(stands);
    assert forall|x: u64| (fun(t, a).area matches Some(z) && a.vs[V_GPR + 7] <= x < a.vs[V_GPR + 7] + z) implies #[trigger] s.mem.dom().contains(x) by {
        assert(a.given.contains(x));
        assert(on_stack(we, x));
        assert(b.s0.wr.contains(x));
    }
    assert(b.lay.rsp + 8 == sp_of(t, a)) by { reveal(link); }
    assert forall|x: u64| #[trigger] zone(t, a, x) implies s.mem.dom().contains(x) by { assert(on_stack(we, x)); assert(b.s0.wr.contains(x)); }
}

/// The bytes lent are of the stack.
proof fn lemma_lent_to(t: Tab, we: We, f: nat, b: Bk, v1: Vw, acts: Seq<Act>, stk: Seq<EFr>, s: MState)
    requires gone(t, we, f, b, v1, acts, stk, s),
    ensures ({
        let (a, c) = (acts.last(), site(t, acts.last()));
        &&& forall|x: u64| #[trigger] lent(t, a, x) ==> s.mem.dom().contains(x) && !own(b.lay, x)
        &&& t.funs[c.to as int].area matches Some(z) ==> tv(t, a, c.area) + z <= u64::MAX && tv(t, a, c.area) == b.q.vars[V_GPR + 7]
    }),
{
    lemma_last_ok(t, we, f, b, v1, acts, stk, s);
    reveal(link);
    reveal(stands);
    let a = acts.last();
    assert forall|x: u64| #[trigger] lent(t, a, x) implies s.mem.dom().contains(x) && !own(b.lay, x) by { assert(b.lent.contains(x)); assert(b.s0.wr.contains(x)); }
}

/// The caller's code, its stack and its variables.
proof fn lemma_put_to(t: Tab, we: We, f: nat, b: Bk, v1: Vw, acts: Seq<Act>, stk: Seq<EFr>, s: MState, ex: Seq<u64>)
    requires gone(t, we, f, b, v1, acts, stk, s), b.z.rsp0 + 8 <= u64::MAX, b.z.ctx.fs == b.lay.fs, ex == ex_of(t.funs[site(t, acts.last()).to as int].res@, s, tv(t, acts.last(), site(t, acts.last()).area)),
    ensures ({
        let (a, b2) = (acts.last(), b_to(t, b, v1, acts, stk, s));
        crate::tv_glue::put(fun(t, a).g, b2.q, b2.z, b2.lay, b2.s0) && pinv(b2.q, b2.lay, b2.s0) && mem_rel(b2.lay, b2.s0, s) && b2.q.gs == fun(t, a).g.gs@ && texts(t, b2)
    }),
{
    lemma_last_ok(t, we, f, b, v1, acts, stk, s);
    let (a, b2) = (acts.last(), b_to(t, b, v1, acts, stk, s));
    let lay = a.lay;
    assert(lay.base == b.lay.base && lay.fs == b.lay.fs) by { reveal(link); }
    reveal(act_ok);
    assert(we.floor + lay.stk <= lay.rsp && lay.rsp + 8 <= we.top && lay.stk == fun(t, a).g.stk && fun_ok(fun(t, a)) && site(t, a).f < t.funs.len()) by { reveal(stands); }
    assert(texts(t, b2)) by {
        assert forall|j: int| 0 <= j < t.funs.len() implies #[trigger] text(t, b2, j) by {
            assert(text(t, b, j));
            assert(fix_of(t, b2, j) == fix_of(t, b, j));
            lemma_text_kept(t, we, f, b, v1, acts, stk, s, fix_of(t, b, j));
        }
    }
    assert(text(t, b2, site(t, a).f as int));
    assert(b2.q.gs =~= fun(t, a).g.gs@);
    assert forall|i: int| 0 <= i < 16 implies #[trigger] b2.q.vars[V_GPR + i] == b2.s0.gpr[i] by {}
    assert(le_bytes(s.mem, lay.rsp, 8) == lay.ret) by { reveal(act_mem); reveal(link); }
    let lo = (lay.rsp - lay.stk) as u64;
    assert forall|k: int| 0 <= k < lay.stk implies s.wr.contains(#[trigger] wrap(lo + k)) by { assert(wrap(lo + k) == lo + k); assert(b.s0.wr.contains((lo + k) as u64)); }
    assert forall|x: u64| lay.rsp - lay.stk <= x < lay.rsp + 8 implies #[trigger] s.mem.dom().contains(x) by { assert(b.s0.wr.contains(x)); }
}

/// The slots of the cut.
proof fn lemma_stk_to(t: Tab, we: We, f: nat, b: Bk, v1: Vw, acts: Seq<Act>, y: Rets, stk: Seq<EFr>, s: MState)
    requires
        gone(t, we, f, b, v1, acts, stk, s), takes(fun(t, acts.last()), t.funs[site(t, acts.last()).to as int], site(t, acts.last()), y),
        ex_ok(fun(t, acts.last()), site(t, acts.last()), t.funs[site(t, acts.last()).to as int], acts.last().vs, ex_of(t.funs[site(t, acts.last()).to as int].res@, s, tv(t, acts.last(), site(t, acts.last()).area))),
    ensures ({
        let (a, b2) = (acts.last(), b_to(t, b, v1, acts, stk, s));
        forall|i: int| 0 <= i < y.r.m.stk@.len() ==> le_bytes(s.mem, (a.lay.rsp - (#[trigger] y.r.m.stk@[i]).off) as u64, y.r.m.stk@[i].n as nat) == val(y.r.a.ns@, b2.q, y.r.m.stk@[i].t)
    }),
{
    let (a, b2) = (acts.last(), b_to(t, b, v1, acts, stk, s));
    let (c, u2, rn, q) = (site(t, a), t.funs[site(t, a).to as int], y.r.a.ns@, b2.q);
    let ex = ex_of(u2.res@, s, tv(t, a, c.area));
    lemma_last_ok(t, we, f, b, v1, acts, stk, s);
    lemma_takes(t, a, y, ex, q);
    lemma_terms(t, a, y, ex, q);
    assert forall|i: int| 0 <= i < y.r.m.stk@.len() implies le_bytes(s.mem, (a.lay.rsp - (#[trigger] y.r.m.stk@[i]).off) as u64, y.r.m.stk@[i].n as nat) == val(rn, q, y.r.m.stk@[i].t) by {
        let k = y.r.m.stk@[i];
        assert(slot_back(c, u2, rn, q, k));
        if c.m.stk@.contains(k) && k.t < c.a.ns@.len() {
            let j = choose|j: int| 0 <= j < c.m.stk@.len() && c.m.stk@[j] == k;
            reveal(act_mem);
            assert(le_bytes(s.mem, (a.lay.rsp - c.m.stk@[j].off) as u64, c.m.stk@[j].n as nat) == tv(t, a, c.m.stk@[j].t));
        } else {
            let x = q.vars[V_RSP as int] - k.off;
            let j = choose|j: int| #[trigger] in_area(c, u2, rn, q, j, k.n, k.t, x);
            assert(q.vars[V_RSP as int] == a.lay.rsp) by { reveal(act_ok); assert(q.vars[V_RSP as int] == a.vs[V_RSP as int]); }
            lemma_area_word(t, a, y, s, q, j, k.n, k.t, x);
        }
    }
}

/// The code is where it was.
proof fn lemma_text_kept(t: Tab, we: We, f: nat, b: Bk, v1: Vw, acts: Seq<Act>, stk: Seq<EFr>, s: MState, z: Fix)
    requires gone(t, we, f, b, v1, acts, stk, s), code_in(z, b.s0.mem, b.s0.wr),
    ensures code_in(z, s.mem, s.wr),
{
}

// ---- MIR's half ----

/// Chunks under another valuation of the same terms.
proof fn lemma_cks_vals(v: Vw, ns: Seq<Node>, q: Rho, q2: Rho, cs: Seq<Ck>, bs: Seq<AB>)
    requires cks_ok(v, ns, q, cs, bs), vals_same(ns, q2, q),
    ensures cks_ok(v, ns, q2, cs, bs),
    decreases cs.len(),
{
    if cs.len() > 0 {
        assert(ck_ok(v, ns, q, cs[0], bs.take(cs[0].n as int)));
        match cs[0].k { CK::Int(t) | CK::Word(t) | CK::Nil(t) => { assert(val(ns, q2, t) == val(ns, q, t)); }, CK::Own { ob, off } => { assert(val(ns, q2, off) == val(ns, q, off)); }, CK::Un | CK::Any => {} }
        lemma_cks_vals(v, ns, q, q2, cs.drop_first(), bs.skip(cs[0].n as int));
    }
}

proof fn lemma_pl_vals(v: Vw, ns: Seq<Node>, q: Rho, q2: Rho, a: SPl, p: ctmir::sem_eff::Pl)
    requires pl_ok(v, ns, q, a, p), vals_same(ns, q2, q),
    ensures pl_ok(v, ns, q2, a, p),
{
    if let PK::Word(t) = a.p { assert(val(ns, q2, t) == val(ns, q, t)); }
    if let PK::Own { off, .. } = a.p { assert(val(ns, q2, off) == val(ns, q, off)); }
    if let Some(PK::Word(t)) = a.meta { assert(val(ns, q2, t) == val(ns, q, t)); }
    if let Some(PK::Own { off, .. }) = a.meta { assert(val(ns, q2, off) == val(ns, q, off)); }
}

proof fn lemma_fr_vals(v: Vw, ns: Seq<Node>, q: Rho, q2: Rho, a: SFr, f: EFr)
    requires fr_ok(v, ns, q, a, f), vals_same(ns, q2, q),
    ensures fr_ok(v, ns, q2, a, f),
{
    assert forall|i: int| 0 <= i < f.locs.len() implies loc_ok(v, ns, q2, #[trigger] a.locs@[i], f.locs[i]) by {
        assert(loc_ok(v, ns, q, a.locs@[i], f.locs[i]));
        if let LK::Pub(t, _, _) = a.locs@[i] { assert(val(ns, q2, t) == val(ns, q, t)); }
    }
    if !a.out { if let (Some(d), Some(p)) = (a.dest, f.dest) { lemma_pl_vals(v, ns, q, q2, d, p); } }
}

proof fn lemma_obs_vals(v: Vw, ns: Seq<Node>, q: Rho, q2: Rho, obs: Seq<Ob>)
    requires obs_ok(v, ns, q, obs), vals_same(ns, q2, q), sp0(q2) == sp0(q),
    ensures obs_ok(v, ns, q2, obs),
{
    assert forall|i: int| 0 <= i < obs.len() implies private(v.mem, v.l, #[trigger] v.ob[i]) && (obs[i].live ==> v.mem.objs[v.ob[i] as int].live) && v.mem.objs[v.ob[i] as int].align == obs[i].al
        && (obs[i].live ==> cks_ok(v, ns, q2, obs[i].cs@, v.mem.objs[v.ob[i] as int].bytes)) by {
        if obs[i].live { lemma_cks_vals(v, ns, q, q2, obs[i].cs@, v.mem.objs[v.ob[i] as int].bytes); }
    }
}

/// MIR's configuration in the caller, before the result is written.
pub open spec fn c_to(t: Tab, acts: Seq<Act>, b: Bk, mem: Mem) -> Cfg {
    let n = b.low.len() as int;
    Cfg { mem, stk: b.low.update(n - 1, EFr { bb: site(t, acts.last()).next->Some_0 as nat, ..b.low[n - 1] }), io: b.io }
}

pub open spec fn v_to(v1: Vw, a: Act) -> Vw { Vw { ob: a.ob, ..v1 } }

proof fn lemma_locs_same(stk: Seq<EFr>, f: EFr)
    requires stk.len() > 0, f.locs == stk.last().locs,
    ensures locs_of(stk.update(stk.len() - 1, f)) == locs_of(stk),
{
    let s2 = stk.update(stk.len() - 1, f);
    assert(s2.drop_last() =~= stk.drop_last());
}

/// Its activations of MIR.
proof fn lemma_frs_to(t: Tab, we: We, f: nat, b: Bk, v1: Vw, acts: Seq<Act>, y: Rets, stk: Seq<EFr>, s: MState, i: int)
    requires gone(t, we, f, b, v1, acts, stk, s), takes_t(t, acts.last(), y), 0 <= i < y.st0.frs@.len(),
    ensures ({
        let (a, b2, c0) = (acts.last(), b_to(t, b, v1, acts, stk, s), c_to(t, acts, b, v1.mem));
        &&& c0.stk.len() == b2.low.len() + y.st0.frs@.len() && b2.low.len() == a.lo && c0.stk.take(a.lo as int) == b2.low
        &&& fr_ok(v_to(v1, a), site(t, a).a.ns@, b2.q, y.st0.frs@[i], c0.stk[a.lo + i])
    }),
{
    let (a, b2, c0) = (acts.last(), b_to(t, b, v1, acts, stk, s), c_to(t, acts, b, v1.mem));
    let (c, u2) = (site(t, a), t.funs[site(t, a).to as int]);
    lemma_last_ok(t, we, f, b, v1, acts, stk, s);
    assert(a.vs.len() == V_CUT + c.nv) by { reveal(act_ok); }
    lemma_terms(t, a, y, ex_of(u2.res@, s, tv(t, a, c.area)), b2.q);
    assert(b.low.len() == a.lo + c.st.frs@.len()) by { reveal(link); }
    reveal(act_mir);
    assert(c0.stk.take(a.lo as int) =~= stk.take(a.lo as int)) by { assert forall|j: int| 0 <= j < a.lo implies #[trigger] b.low[j] == stk[j] by { assert(stk.drop_last()[j] == stk[j]); } }
    let (sf, fr) = (c.st.frs@[i], stk[a.lo + i]);
    assert(fr_ok(vw(b.kn, v1.mem, v1.l, a), c.a.ns@, q_of(a.vs), sf, fr));
    assert(vw(b.kn, v1.mem, v1.l, a) == v_to(v1, a));
    assert(b.low[a.lo + i] == fr) by { assert(stk.drop_last()[a.lo + i] == stk[a.lo + i]); }
    lemma_fr_vals(v_to(v1, a), c.a.ns@, q_of(a.vs), b2.q, sf, fr);
    assert(fr_like(fr_on(c, i), y.st0.frs@[i]));
}

/// No copy of a constant is in the caller's area, which may be written.
proof fn lemma_copies_to(t: Tab, we: We, f: nat, b: Bk, v1: Vw, acts: Seq<Act>, stk: Seq<EFr>, s: MState)
    requires gone(t, we, f, b, v1, acts, stk, s),
    ensures forall|k: nat, a: nat, y: u64| #[trigger] on_copy(v1.kn, v1.mem, k, a, y) ==> !b_to(t, b, v1, acts, stk, s).lent.contains(y),
{
    let b2 = b_to(t, b, v1, acts, stk, s);
    lemma_last_ok(t, we, f, b, v1, acts, stk, s);
    assert forall|k: nat, a: nat, y: u64| #[trigger] on_copy(v1.kn, v1.mem, k, a, y) implies !b2.lent.contains(y) by {
        crate::ef_call::lemma_copy_ro(v1.kn, v1.mem, v1.l, s, k, a, y);
        if b2.lent.contains(y) { assert(on_stack(we, y)) by { reveal(stands); } assert(b.s0.wr.contains(y)); }
    }
}

/// What the callee left to the caller, and the caller to those below it.
proof fn lemma_calm_to(t: Tab, we: We, f: nat, b: Bk, v1: Vw, acts: Seq<Act>, stk: Seq<EFr>, s: MState)
    requires gone(t, we, f, b, v1, acts, stk, s),
    ensures calm(b_to(t, b, v1, acts, stk, s), v_to(v1, acts.last())), reach(b_to(t, b, v1, acts, stk, s), v_to(v1, acts.last())),
{
    let (a, b2, v2, dl) = (acts.last(), b_to(t, b, v1, acts, stk, s), v_to(v1, acts.last()), acts.drop_last());
    lemma_last_ok(t, we, f, b, v1, acts, stk, s);
    reveal(act_ok);
    assert forall|k: nat| #[trigger] b2.rest.contains(k) implies b.rest.contains(k) && !v2.ob.contains(k) by {
        let i = choose|i: int| 0 <= i < dl.len() && (#[trigger] dl[i]).ob.contains(k);
        assert(acts[i] == dl[i]);
        assert(acts[i].ob.contains(k));
        reveal(chain);
        assert(act_ok(t, acts[i]));
        let j = choose|j: int| 0 <= j < acts[i].ob.len() && acts[i].ob[j] == k;
        assert(acts[i].ob[j] < acts[i].len);
        assert(acts[i].len <= dl.last().len) by { assert(dl.last() == acts[acts.len() - 2]); }
        if v2.ob.contains(k) { let z = choose|z: int| 0 <= z < a.ob.len() && a.ob[z] == k; assert(a.ob[z] >= a.from); }
    }
    assert(owned(v2)) by { reveal(act_mir); assert(vw(b.kn, v1.mem, v1.l, a) == v2); }
    crate::ef_seg::lemma_lows_same(b2.low, v1.mem, v1.mem);
    assert(calm(b2, v2));
    lemma_copies_to(t, we, f, b, v1, acts, stk, s);
    crate::ef_ours::lemma_ours_objs(b.kn, v1.mem, v1.l, s);
    assert forall|k: nat, x: u64| #[trigger] on_obj(v2.mem, v2.l, k, x) && b2.lent.contains(x) implies k >= b2.since && b2.sees by {
        assert(on_obj(v1.mem, v1.l, k, x));
        reveal(act_clear);
        assert(on_stack(we, x)) by { reveal(stands); }
    }
}

/// MIR is in the caller, but for the write of the result.
proof fn lemma_mir_to(t: Tab, we: We, f: nat, b: Bk, v1: Vw, acts: Seq<Act>, y: Rets, stk: Seq<EFr>, p: Pt)
    requires
        gone(t, we, f, b, v1, acts, stk, p.s), takes_t(t, acts.last(), y), told(v1, p.ch.nu, p.s.mem), none_for(p.ch.nu, v1.mem), p.ch.ob.len() == v1.mem.objs.len(), p.ch.mp.len() == v1.mem.maps.len(), pinned(b_to(t, b, v1, acts, stk, p.s)),
    ensures mir_ok(y.r.a.ns@, y.st0, b_to(t, b, v1, acts, stk, p.s), v_to(v1, acts.last()), Pt { c: c_to(t, acts, b, v1.mem), ..p }),
{
    let (a, b2, c0) = (acts.last(), b_to(t, b, v1, acts, stk, p.s), c_to(t, acts, b, v1.mem));
    let (c, u2, v2, q) = (site(t, a), t.funs[site(t, a).to as int], v_to(v1, a), b2.q);
    let x = cx_of(b2, v2);
    lemma_last_ok(t, we, f, b, v1, acts, stk, p.s);
    lemma_calm_to(t, we, f, b, v1, acts, stk, p.s);
    lemma_frs_to(t, we, f, b, v1, acts, y, stk, p.s, 0);
    assert forall|i: int| 0 <= i < y.st0.frs@.len() implies fr_ok(v2, c.a.ns@, q, #[trigger] y.st0.frs@[i], c0.stk[b2.low.len() + i]) by { lemma_frs_to(t, we, f, b, v1, acts, y, stk, p.s, i); }
    assert(obs_ok(v2, c.a.ns@, q, y.st0.obs@)) by {
        reveal(act_mir);
        assert(a.vs.len() == V_CUT + c.nv) by { reveal(act_ok); }
        lemma_terms(t, a, y, ex_of(u2.res@, p.s, tv(t, a, c.area)), q);
        assert(vw(b.kn, v1.mem, v1.l, a) == v2);
        lemma_obs_vals(v2, c.a.ns@, q_of(a.vs), q, c.st.obs@);
        assert(obs_ok(v2, c.a.ns@, q, c.st.obs@));
    }
    lemma_virt_to(b.kn, v1.mem, v1.l, p.s, b2.s0);
    assert(virt(x, c.a.ns@, q, y.st0.log@) == b2.s0);
    assert(st_ok(x, c.a.ns@, q, y.st0, c0));
    assert(st_in(c.a.ns@, y.st0)) by {
        assert forall|i: int| 0 <= i < y.st0.frs@.len() implies fr_in(c.a.ns@, #[trigger] y.st0.frs@[i]) by { assert(fr_in(c.a.ns@, c.st.frs@[i])); assert(fr_like(fr_on(c, i), y.st0.frs@[i])); }
        assert forall|i: int| 0 <= i < y.st0.obs@.len() implies cks_in(c.a.ns@, (#[trigger] y.st0.obs@[i]).cs@) by { assert(ob_like(c.st.obs@[i], y.st0.obs@[i])); assert(cks_in(c.a.ns@, c.st.obs@[i].cs@)); }
    }
    lemma_st_ext(c.a, y.r.a, x, q, y.st0, c0);
    lemma_locs_same(b.low, c0.stk.last());
    assert(told_own(v2, p.ch.nu, y.r.a.ns@, q, y.st0.obs@)) by { reveal(none_for); crate::ef_told::lemma_own_new(v2, p.ch.nu, y.r.a.ns@, q, y.st0.obs@); }
}

proof fn lemma_virt_to(kn: Known, mem: Mem, l: Lie, s: MState, s2: MState)
    requires mem_rep(kn, mem, l, s), whole_objs(mem), s2.mem == s.mem, s2.wr == s.wr,
    ensures mem_rep(kn, mem, l, s2),
{
    crate::ef_mem::thm_frame(kn, mem, l, s, s2);
}

// ---- how the caller's piece begins ----

/// The chain below the caller.
proof fn lemma_links_to(t: Tab, f: nat, b: Bk, acts: Seq<Act>, u: Up)
    requires
        chain(t, acts, me(f, b)), acts.len() > 0, act_ok(t, acts.last()), u == (Up { vs: u.vs, ..up_of(t, acts.last()) }),
        forall|i: int| 0 <= i < V_CUT ==> #[trigger] u.vs[i] == acts.last().vs[i],
    ensures chain(t, acts.drop_last(), u),
{
    let (a, dl, n) = (acts.last(), acts.drop_last(), acts.len() - 1);
    reveal(chain);
    assert(rooted(t, dl, u)) by {
        reveal(rooted);
        assert(above(t, dl, u, -1).lay == above(t, acts, me(f, b), -1).lay);
        assert forall|i: int| 0 <= i < dl.len() implies since_ok(dl.take(i), (#[trigger] dl[i]).from) && dl[i].given == lent_of(t, dl.take(i)) by { assert(dl[i] == acts[i]); assert(dl.take(i) =~= acts.take(i)); }
    }
    assert forall|i: int| 0 <= i < dl.len() implies #[trigger] act_ok(t, dl[i]) && link(t, dl[i], above(t, dl, u, i)) by {
        assert(dl[i] == acts[i]);
        assert(act_ok(t, acts[i]));
        assert(link(t, acts[i], above(t, acts, me(f, b), i)));
        if i == n - 1 { lemma_link_up(t, acts[i], up_of(t, a), u); }
    }
    assert forall|i: int, j: int| 0 <= i < j < dl.len() implies (#[trigger] dl[i]).len <= (#[trigger] dl[j]).len && dl[j].lay.rsp + 8 <= sp_of(t, dl[i]) by { assert(dl[i] == acts[i] && dl[j] == acts[j]); }
    assert forall|i: int, j: int, x: u64| 0 <= i < j < dl.len() && #[trigger] lent(t, dl[j], x) && #[trigger] zone(t, dl[i], x) implies lent(t, dl[i], x) by { assert(dl[i] == acts[i] && dl[j] == acts[j]); }
    assert forall|i: int, j: int, x: u64| 0 <= i < j < dl.len() && #[trigger] lent(t, dl[j], x) && #[trigger] dl[i].given.contains(x) implies lent(t, dl[i], x) by { assert(dl[i] == acts[i] && dl[j] == acts[j]); }
}

/// Those that wait below the caller.
proof fn lemma_chain_to(t: Tab, we: We, f: nat, b: Bk, v1: Vw, acts: Seq<Act>, stk: Seq<EFr>, s: MState)
    requires gone(t, we, f, b, v1, acts, stk, s), 
    ensures ({
        let (a, b2, dl, c0) = (acts.last(), b_to(t, b, v1, acts, stk, s), acts.drop_last(), c_to(t, acts, b, v1.mem));
        let u = me(site(t, a).f as nat, b2);
        chain(t, dl, u) && waits(t, dl, u, b.kn, v1.mem, v1.l, c0.stk, s.mem) && all_stood(t, we, dl) && olds_wait(t, dl, b.kn, v1.l.heap, s.mem)
    }),
{
    let (a, b2, dl, c0) = (acts.last(), b_to(t, b, v1, acts, stk, s), acts.drop_last(), c_to(t, acts, b, v1.mem));
    let u = me(site(t, a).f as nat, b2);
    lemma_last_ok(t, we, f, b, v1, acts, stk, s);
    assert(a.vs.len() >= V_CUT && site(t, a).st.frs@.len() > 0) by { reveal(act_ok); }
    assert(b.low.len() == a.lo + site(t, a).st.frs@.len()) by { reveal(link); }
    assert(u == (Up { vs: b2.q.vars, ..up_of(t, a) }));
    assert forall|i: int| 0 <= i < V_CUT implies #[trigger] b2.q.vars[i] == a.vs[i] by {}
    lemma_links_to(t, f, b, acts, u);
    assert(waits(t, dl, u, b.kn, v1.mem, v1.l, c0.stk, s.mem)) by {
        assert forall|i: int| 0 <= i < dl.len() implies {
            let x = #[trigger] dl[i];
            act_mem(t, x, s.mem) && act_mir(t, x, b.kn, v1.mem, v1.l, c0.stk) && act_clear(t, x, v1.mem, v1.l) && act_dest(t, x, b.kn, v1.mem, v1.l, back_of(c0.stk, above(t, dl, u, i).lo))
        } by { lemma_wait_to(t, we, f, b, v1, acts, stk, s, i, u); }
        reveal(waits);
    }
    assert forall|i: int| 0 <= i < dl.len() implies #[trigger] stood(t, we, dl, i) by { assert(stood(t, we, acts, i)); }
    assert(olds_wait(t, dl, b.kn, v1.l.heap, s.mem)) by { reveal(olds_wait); assert forall|i: int, j: int| 0 <= i < dl.len() && 0 <= j < site(t, dl[i]).cans@.len() implies old_waits(t, dl[i], #[trigger] site(t, #[trigger] dl[i]).cans@[j], lv_of(t, dl[i], b.kn, v1.l.heap, s.mem), s.mem) by { assert(dl[i] == acts[i]); } }
}

/// The activations of MIR of one that waits depend only on their part of the stack.
proof fn lemma_mir_low(t: Tab, x: Act, kn: Known, mem: Mem, l: Lie, stk: Seq<EFr>, stk2: Seq<EFr>, n: int)
    requires act_mir(t, x, kn, mem, l, stk), 0 <= n < stk2.len(), n <= stk.len(), x.lo + site(t, x).st.frs@.len() <= n, forall|j: int| 0 <= j < n ==> #[trigger] stk2[j] == stk[j],
    ensures act_mir(t, x, kn, mem, l, stk2),
{
    reveal(act_mir);
    assert(stk2.take(x.lo as int) =~= stk.take(x.lo as int));
    assert forall|j: int| 0 <= j < site(t, x).st.frs@.len() implies x.lo + j < stk2.len() && fr_ok(vw(kn, mem, l, x), site(t, x).a.ns@, q_of(x.vs), #[trigger] site(t, x).st.frs@[j], stk2[x.lo + j]) by {
        assert(stk2[x.lo + j] == stk[x.lo + j]);
    }
    assert forall|j: int, z: int| 0 <= j < x.lo && 0 <= z < stk2[j].locs.len() implies #[trigger] stk2[j].locs[z] < x.from by { assert(stk2[j] == stk[j]); assert(stk[j].locs[z] < x.from); }
}

/// MIR's activations below the caller's are the same.
proof fn lemma_low_to(t: Tab, we: We, f: nat, b: Bk, v1: Vw, acts: Seq<Act>, stk: Seq<EFr>, s: MState)
    requires gone(t, we, f, b, v1, acts, stk, s),
    ensures ({
        let (a, c0) = (acts.last(), c_to(t, acts, b, v1.mem));
        &&& c0.stk.take(a.lo as int) == stk.take(a.lo as int) && back_of(c0.stk, a.lo) == back_of(stk, a.lo) && a.lo < c0.stk.len() && c0.stk.len() == b.low.len()
        &&& forall|j: int| 0 <= j < a.lo ==> #[trigger] c0.stk[j] == stk[j]
    }),
{
    lemma_last_ok(t, we, f, b, v1, acts, stk, s);
    let (a, c0) = (acts.last(), c_to(t, acts, b, v1.mem));
    assert(site(t, a).st.frs@.len() > 0) by { reveal(act_ok); }
    assert(b.low.len() == a.lo + site(t, a).st.frs@.len()) by { reveal(link); }
    assert forall|j: int| 0 <= j < a.lo implies #[trigger] c0.stk[j] == stk[j] by { assert(stk.drop_last()[j] == stk[j]); }
    assert(c0.stk.take(a.lo as int) =~= stk.take(a.lo as int));
    assert(stk.drop_last()[a.lo as int] == stk[a.lo as int]);
}

/// What `waits` says of one.
proof fn lemma_wait_one(t: Tab, acts: Seq<Act>, u: Up, kn: Known, mem: Mem, l: Lie, stk: Seq<EFr>, mm: Map<u64, u8>, i: int)
    requires waits(t, acts, u, kn, mem, l, stk, mm), 0 <= i < acts.len(),
    ensures ({ let a = acts[i]; act_mem(t, a, mm) && act_mir(t, a, kn, mem, l, stk) && act_clear(t, a, mem, l) && act_dest(t, a, kn, mem, l, back_of(stk, above(t, acts, u, i).lo)) }),
{
    reveal(waits);
}

/// One of them.
proof fn lemma_wait_to(t: Tab, we: We, f: nat, b: Bk, v1: Vw, acts: Seq<Act>, stk: Seq<EFr>, s: MState, i: int, u: Up)
    requires gone(t, we, f, b, v1, acts, stk, s), 0 <= i < acts.len() - 1, u.lo == acts.last().lo, chain(t, acts.drop_last(), u),
    ensures ({
        let (x, c0) = (acts[i], c_to(t, acts, b, v1.mem));
        act_mem(t, x, s.mem) && act_mir(t, x, b.kn, v1.mem, v1.l, c0.stk) && act_clear(t, x, v1.mem, v1.l) && act_dest(t, x, b.kn, v1.mem, v1.l, back_of(c0.stk, above(t, acts.drop_last(), u, i).lo))
    }),
{
    let (x, a, c0, dl) = (acts[i], acts.last(), c_to(t, acts, b, v1.mem), acts.drop_last());
    lemma_wait_one(t, acts, me(f, b), b.kn, v1.mem, v1.l, stk, s.mem, i);
    lemma_last_ok(t, we, f, b, v1, acts, stk, s);
    lemma_los(t, dl, u, i);
    lemma_low_to(t, we, f, b, v1, acts, stk, s);
    assert(dl[i] == x);
    assert(above(t, dl, u, i).lo == above(t, acts, me(f, b), i).lo) by { if i + 1 < dl.len() { assert(dl[i + 1] == acts[i + 1]); } }
    assert(act_mir(t, x, b.kn, v1.mem, v1.l, stk));
    lemma_mir_low(t, x, b.kn, v1.mem, v1.l, stk, c0.stk, a.lo as int);
}

/// The seen objects on the caller's stack are its own.
proof fn lemma_deep_to(t: Tab, we: We, f: nat, b: Bk, v1: Vw, acts: Seq<Act>, stk: Seq<EFr>, s: MState)
    requires gone(t, we, f, b, v1, acts, stk, s),
    ensures deep(we, b_to(t, b, v1, acts, stk, s)),
{
    let (a, b2) = (acts.last(), b_to(t, b, v1, acts, stk, s));
    lemma_last_ok(t, we, f, b, v1, acts, stk, s);
    assert(a.lay.rsp + 8 <= we.top && a.lay.stk == fun(t, a).g.stk) by { reveal(stands); }
    assert(b.lay.rsp + 8 == sp_of(t, a)) by { reveal(link); }
    reveal(act_ok);
    assert forall|k: nat, x: u64| #[trigger] on_obj(b2.mem0, b2.l0, k, x) && we.floor <= x < b2.lay.rsp + 8 implies k >= b2.since && b2.lay.rsp - b2.lay.stk <= x < b2.lay.rsp by {
        assert(on_stack(we, x));
        assert(zone(t, a, x));
        reveal(act_clear);
        assert(on_zone(t, a, v1.mem, k, x));
        assert(lent(t, a, x) || in_hole(fun(t, a).hs@, a.lay, x));
    }
}

proof fn lemma_gone_foot(t: Tab, we: We, f: nat, b: Bk, v1: Vw, acts: Seq<Act>, stk: Seq<EFr>, s: MState)
    requires gone(t, we, f, b, v1, acts, stk, s),
    ensures footing(t, we, f, b), rel(b.kn, v1.mem, v1.l, s, b.f, locs_of(b.low)), v1.kn == b.kn, v1.l.heap == b.l0.heap, s.mem.dom() == b.s0.mem.dom(), s.wr == b.s0.wr, stk.len() > acts.last().lo,
        b.l0.heap ==> forall|x: u64| #[trigger] on_stack(we, x) ==> !crate::alloc_rep::own(s, b.kn.recs, x as int) && !areas(s, b.kn.recs, x as int),
{
    lemma_low_to(t, we, f, b, v1, acts, stk, s);
}

/// The allocator's bytes are not on the stack.
proof fn lemma_heap_to(we: We, kn: Known, mem: Mem, l: Lie, s: MState, s2: MState)
    requires mem_rep(kn, mem, l, s), l.heap, s2.mem == s.mem, s2.wr == s.wr, forall|x: u64| #[trigger] on_stack(we, x) ==> !crate::alloc_rep::own(s, kn.recs, x as int) && !areas(s, kn.recs, x as int),
    ensures forall|x: u64| #[trigger] on_stack(we, x) ==> !crate::alloc_rep::own(s2, kn.recs, x as int) && !areas(s2, kn.recs, x as int),
{
    lemma_own_same(s, s2, kn.recs);
}

/// The caller's own stack and area.
proof fn lemma_may_ok_to(t: Tab, we: We, f: nat, b: Bk, v1: Vw, acts: Seq<Act>, stk: Seq<EFr>, s: MState)
    requires gone(t, we, f, b, v1, acts, stk, s), b.z.rsp0 + 8 <= u64::MAX, b.z.ctx.fs == b.lay.fs,
    ensures ({ let (b2, hs) = (b_to(t, b, v1, acts, stk, s), fun(t, acts.last()).hs@); may_ok(b2.q.may, b2.lay, s) && holes_ok(hs, b2.q.may, b2.lay)
        && forall|x: u64| in_hole(hs, b2.lay, x) || #[trigger] b2.lent.contains(x) ==> b2.q.may.contains((x, true)) && (crate::ef_seg::hid(b2, x) || b2.q.lv.contains(x)) }),
{
    let (hs, b2) = (fun(t, acts.last()).hs@, b_to(t, b, v1, acts, stk, s));
    assert forall|z: u64, wr: bool| #[trigger] b2.q.may.contains((z, wr)) implies s.mem.dom().contains(z) && b2.q.may.contains((z, false)) && (wr ==> s.wr.contains(z) && !(b2.lay.rsp <= z < high(b2.lay))) by {
        lemma_may_to(t, we, f, b, v1, acts, stk, s, z, wr);
    }
    assert forall|z: u64| own(b2.lay, z) && #[trigger] b2.q.may.contains((z, false)) implies in_hole(hs, b2.lay, z) by { lemma_may_to(t, we, f, b, v1, acts, stk, s, z, false); }
}

proof fn lemma_has_to(t: Tab, we: We, f: nat, b: Bk, v1: Vw, acts: Seq<Act>, stk: Seq<EFr>, s: MState)
    requires gone(t, we, f, b, v1, acts, stk, s), b.z.rsp0 + 8 <= u64::MAX, b.z.ctx.fs == b.lay.fs, deep(we, b_to(t, b, v1, acts, stk, s)),
    ensures crate::ef_cut::may_has(b_to(t, b, v1, acts, stk, s), fun(t, acts.last()).hs@),
{
    let (a, b2) = (acts.last(), b_to(t, b, v1, acts, stk, s));
    let (c, hs) = (site(t, a), fun(t, a).hs@);
    lemma_last_ok(t, we, f, b, v1, acts, stk, s);
    lemma_gone_foot(t, we, f, b, v1, acts, stk, s);
    lemma_may_ok_to(t, we, f, b, v1, acts, stk, s);
    assert(b2.q.may =~= may_next(b2, hs, v1));
    assert(b2.lay.rsp <= we.top && (forall|x: u64| #[trigger] b2.lent.contains(x) ==> b2.lay.rsp + 8 <= x < we.top) && we.floor <= b2.lay.rsp && we.floor % 8 == 0 && we.top % 8 == 0) by { reveal(stands); }
    lemma_virt_to(b.kn, v1.mem, v1.l, s, b2.s0);
    crate::ef_cut::lemma_may_free(we, b2, fun(t, a).hs@, v1);
}

proof fn lemma_foot_to(t: Tab, we: We, f: nat, b: Bk, v1: Vw, acts: Seq<Act>, stk: Seq<EFr>, s: MState)
    requires gone(t, we, f, b, v1, acts, stk, s), b.z.rsp0 + 8 <= u64::MAX, b.z.ctx.fs == b.lay.fs,
    ensures footing(t, we, site(t, acts.last()).f as nat, b_to(t, b, v1, acts, stk, s)),
{
    let (a, b2, recs) = (acts.last(), b_to(t, b, v1, acts, stk, s), b.kn.recs);
    let (c, hs) = (site(t, a), fun(t, a).hs@);
    lemma_last_ok(t, we, f, b, v1, acts, stk, s);
    lemma_gone_foot(t, we, f, b, v1, acts, stk, s);
    lemma_deep_to(t, we, f, b, v1, acts, stk, s);
    crate::ef_one::lemma_lone_calm(b, v1, b.f);
    crate::ef_cut::lemma_anchored(b, v1, we.glob);
    lemma_has_to(t, we, f, b, v1, acts, stk, s);
    lemma_put_to(t, we, f, b, v1, acts, stk, s, ex_of(t.funs[c.to as int].res@, s, tv(t, a, c.area)));
    lemma_virt_to(b.kn, v1.mem, v1.l, s, b2.s0);
    assert(b2.q.vars[V_GPR + 7] == a.vs[V_GPR + 7]) by { reveal(act_ok); }
    assert(stands(t, we, c.f as nat, b2.lay, b2.q.vars, b2.lent, b2.since, times(b2.low, fun(t, a).inst as nat)) && c.f < t.funs.len()) by { reveal(stands); reveal(act_mir); }
    assert forall|i: int, x: int| 0 <= i < b2.low.len() && 0 <= x < b2.low[i].locs.len() implies #[trigger] b2.low[i].locs[x] < b2.since by {
        reveal(act_mir);
        assert(b2.low[i] == stk[i]);
        assert(stk[i].locs[x] < a.from);
    }
    if b.l0.heap { lemma_heap_to(we, b.kn, v1.mem, v1.l, s, b2.s0); } else { assert(b.since >= we.f) by { reveal(stands); } crate::ef_cut::lemma_cold(we, b, v1); }
    assert(a.lay.base == b.lay.base && a.lay.fs == b.lay.fs) by { reveal(link); }
    crate::tv_callee::lemma_loaded_same(we.img, b.lay.base, s, b2.s0);
}

proof fn lemma_gone_base(t: Tab, we: We, f: nat, b: Bk, v1: Vw, acts: Seq<Act>, stk: Seq<EFr>, s: MState)
    requires gone(t, we, f, b, v1, acts, stk, s),
    ensures v1.kn == b.kn, acts.last().lo <= stk.len(), acts.len() > 0,
{
    lemma_low_to(t, we, f, b, v1, acts, stk, s);
}

/// All of the stack is below its top.
proof fn lemma_under_top(t: Tab, we: We, f: nat, b: Bk, v1: Vw, acts: Seq<Act>, stk: Seq<EFr>, s: MState)
    requires gone(t, we, f, b, v1, acts, stk, s),
    ensures ({ let b2 = b_to(t, b, v1, acts, stk, s); b2.lay.rsp <= b2.z.rsp0 && below(acts.drop_last(), b2.z.rsp0 + 8) }),
{
    lemma_below(t, we, acts);
    let dl = acts.drop_last();
    assert(acts.last() == acts[acts.len() - 1]);
    assert forall|i: int| 0 <= i < dl.len() implies (#[trigger] dl[i]) == acts[i] by {}
}

/// **The caller's piece begins as any does.**
proof fn lemma_begun_to(t: Tab, we: We, f: nat, b: Bk, v1: Vw, acts: Seq<Act>, stk: Seq<EFr>, s: MState)
    requires gone(t, we, f, b, v1, acts, stk, s), b.z.rsp0 + 8 <= u64::MAX, b.z.ctx.fs == b.lay.fs,
    ensures begun(t, we, site(t, acts.last()).f as nat, b_to(t, b, v1, acts, stk, s)),
{
    let (a, b2, dl, c0) = (acts.last(), b_to(t, b, v1, acts, stk, s), acts.drop_last(), c_to(t, acts, b, v1.mem));
    let (fa, hs) = (site(t, a).f as nat, fun(t, a).hs@);
    lemma_foot_to(t, we, f, b, v1, acts, stk, s);
    lemma_chain_to(t, we, f, b, v1, acts, stk, s);
    lemma_last_ok(t, we, f, b, v1, acts, stk, s);
    crate::ef_call::lemma_may_made(b2, hs, v1);
    assert(b2.q.may == may_next(b2, hs, v1)) by { reveal(may_next); assert(b2.q.may =~= may_next(b2, hs, v1)); }
    lemma_low_to(t, we, f, b, v1, acts, stk, s);
    lemma_gone_base(t, we, f, b, v1, acts, stk, s);
    assert(forall|j: int| 0 <= j < hs.len() ==> (#[trigger] hs[j]).n <= hs[j].off) by { reveal(act_ok); }
    lemma_under_top(t, we, f, b, v1, acts, stk, s);
    assert(starts(t, dl, me(fa, b2), hs, b2, c0.stk));
    reveal(begun);
}

// ---- from the callee's end to the caller's cut ----

/// The registers that the caller counts on.
proof fn lemma_regs_kept(t: Tab, we: We, w: Side, f: nat, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, cs: Seq<Ck>, bs: Seq<AB>, b: Bk, v: Vw, p: Pt, a: Act)
    requires done(t, we, w, f, ns, facts, m, st, cs, bs, b, v, p), act_ok(t, a), link(t, a, me(f, b)),
    ensures
        forall|r: int| 0 <= r < 16 && (saved(r) || r == 4) ==> #[trigger] p.s.gpr[r] == tv(t, a, site(t, a).m.g@[r]), state_ok(p.s) && !p.s.df,
        p.s.mem.dom() == b.s0.mem.dom() && p.s.wr == b.s0.wr && may_ok(b.q.may, b.lay, b.s0),
{
    reveal(gives);
    lemma_sane(t, we, w, f, ns, m, b, p);
    assert(facts_ok(ns, b.q, facts) && b.q.vars.len() >= V_CUT);
    assert forall|r: int| 0 <= r < 16 && (saved(r) || r == 4) implies #[trigger] p.s.gpr[r] == tv(t, a, site(t, a).m.g@[r]) by {
        reveal(link);
        if saved(r) {
            assert(p.s.gpr[r] == val(ns, b.q, m.g@[r]));
            assert(b.q.vars[V_GPR + r] == tv(t, a, site(t, a).m.g@[r]));
        } else { reveal(act_ok); assert(p.s.gpr[4] == wrap(b.lay.rsp + 8)); }
    }
}

/// The machine wrote only what it may.
proof fn lemma_unwritten(t: Tab, we: We, f: nat, b: Bk, mm: Map<u64, u8>)
    requires footing(t, we, f, b), same_off(b.q.gs, b.q.may, b.lay, b.s0, mm), may_ok(b.q.may, b.lay, b.s0), args_in(b.lay, b.s0),
    ensures forall|x: u64| !b.s0.wr.contains(x) ==> #[trigger] mm[x] == b.s0.mem[x],
{
    reveal(stands);
    crate::ef_cut::lemma_at_hand(t, we, f as int, b.lay, b.s0);
    crate::ef_bare::lemma_no_x(b.q.gs, b.s0);
    assert forall|x: u64| !b.s0.wr.contains(x) implies #[trigger] mm[x] == b.s0.mem[x] by { if own(b.lay, x) { assert(we.floor <= x < we.top); } }
}

proof fn lemma_some_wait(t: Tab, we: We, f: nat, b: Bk, acts: Seq<Act>, stk: Seq<EFr>)
    requires starts(t, acts, me(f, b), t.funs[f as int].hs@, b, stk), !t.funs[f as int].never,
    ensures acts.len() > 0, act_ok(t, acts.last()), link(t, acts.last(), me(f, b)),
{
    reveal(chain);
    reveal(rooted);
    if acts.len() > 0 { assert(act_ok(t, acts[acts.len() - 1])); assert(above(t, acts, me(f, b), acts.len() - 1) == me(f, b)); } else { assert(above(t, acts, me(f, b), -1) == me(f, b)); }
}

proof fn lemma_gone(t: Tab, we: We, w: Side, f: nat, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, cs: Seq<Ck>, bs: Seq<AB>, b: Bk, v: Vw, p: Pt) -> (acts: Seq<Act>)
    requires done(t, we, w, f, ns, facts, m, st, cs, bs, b, v, p),
    ensures gone(t, we, f, b, v_r(v, p), acts, p.c.stk, p.s), told(v_r(v, p), p.ch.nu, p.s.mem), none_for(p.ch.nu, mem_r(p)), words_kept(b.kn, v.mem, v.l, mem_r(p), v.l), mem_r(p).objs.len() == v.mem.objs.len(), mem_r(p).maps == v.mem.maps,
{
    let (hs, v1) = (t.funs[f as int].hs@, v_r(v, p));
    assert(footing(t, we, f, b)) by { reveal(begun); }
    let (acts, stk) = choose|acts: Seq<Act>, stk: Seq<EFr>| #[trigger] starts(t, acts, me(f, b), hs, b, stk) && all_stood(t, we, acts);
    assert(starts(t, acts, me(f, b), hs, b, stk) && all_stood(t, we, acts)) by { reveal(begun); }
    assert(!t.funs[f as int].never && st.frs@.len() == 1) by { reveal(gives); }
    lemma_some_wait(t, we, f, b, acts, stk);
    lemma_regs_kept(t, we, w, f, ns, facts, m, st, cs, bs, b, v, p, acts.last());
    lemma_mem_next(t, we, w, f, ns, facts, m, st, b, v, p, p.s);
    lemma_left(ns, st, b, v, p);
    lemma_wrote(t, we, w, f, ns, facts, m, st, b, v, p);
    lemma_args_begun(t, we, f, b);
    lemma_unwritten(t, we, f, b, p.s.mem);
    lemma_reach_up(b, v1);
    crate::tv_callee::lemma_loaded(we.img, b.q.gs, b.q.may, b.lay, b.s0, p.s);
    thm_chain(t, acts, me(f, b), hs, b, stk, v1, p.c.stk, p.s.mem);
    if t.funs[f as int].still { crate::ef_olds::lemma_idle(t, we, w, f, ns, facts, m, st, b, v, p); }
    crate::ef_olds::thm_olds(t, we, acts, me(f, b), hs, b, stk, p.s.mem);
    lemma_deep_next(t, we, f, b, v1);
    assert(v1.l.heap == b.l0.heap) by { reveal(calm); }
    assert forall|k: nat, x: u64| #[trigger] on_obj(v1.mem, v1.l, k, x) && on_stack(we, x) implies k < b.since && x >= b.lay.rsp + 8 by {
        if k >= b.since { lemma_none_left(t, we, f, b, v1, p.s, k, x); }
    }
    acts
}

/// The new variables have the values that the check of the caller's cut takes for granted, and those of the parts are what the callee's result is.
proof fn lemma_ex(t: Tab, we: We, w: Side, f: nat, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, cs: Seq<Ck>, bs: Seq<AB>, b: Bk, v: Vw, p: Pt, a: Act)
    requires done(t, we, w, f, ns, facts, m, st, cs, bs, b, v, p), act_ok(t, a), link(t, a, me(f, b)),
    ensures ({
        let (c, u2) = (site(t, a), t.funs[f as int]);
        let ex = ex_of(u2.res@, p.s, tv(t, a, c.area));
        &&& c.to == f && ex_ok(fun(t, a), c, u2, a.vs, ex) && cs.len() == u2.res@.len()
        &&& forall|i: int| 0 <= i < cs.len() ==> part_is(u2.res@[i], ex[16 + i], #[trigger] cs[i], ns, b.q)
    }),
{
    let (c, u2) = (site(t, a), t.funs[f as int]);
    let ar = tv(t, a, c.area);
    let ex = ex_of(u2.res@, p.s, ar);
    reveal(gives);
    lemma_sane(t, we, w, f, ns, m, b, p);
    assert(facts_ok(ns, b.q, facts) && b.q.vars.len() >= V_CUT);
    assert(c.to == f && (u2.area is Some ==> b.q.vars[V_GPR + 7] == ar)) by { reveal(link); }
    assert(regs(ns, b.q, m) =~= p.s.gpr) by { assert forall|i: int| 0 <= i < 16 implies p.s.gpr[i] == val(ns, b.q, m.g@[i]) by {} }
    assert forall|i: int| 0 <= i < cs.len() implies part_is(u2.res@[i], ex[16 + i], #[trigger] cs[i], ns, b.q) by {
        let r = u2.res@[i];
        assert(part_at(r, p.s.gpr, lmem(ns, b.q, m.log@), b.q.vars[V_GPR + 7]) == part_at(r, p.s.gpr, p.s.mem, ar)) by {
            if let Rl::Area(o) = r.at { crate::ef_call::lemma_area_bytes(t, we, f, ns, b, m, p.s, o as int, r.n as nat); }
        }
    }
    assert forall|i: int| 0 <= i < u2.res@.len() implies part_held(#[trigger] u2.res@[i], ex[16 + i], ex) by { assert(part_is(u2.res@[i], ex[16 + i], cs[i], ns, b.q)); lemma_part_held(u2.res@, p.s, ar, i); }
    assert(facts_ok(c.a.ns@, q_of(a.vs), c.facts@) && a.vs.len() == V_CUT + c.nv && fun(t, a).g.stk <= a.vs[V_RSP as int]) by { reveal(act_ok); }
}

proof fn lemma_part_held(res: Seq<Rp>, s: MState, ar: u64, i: int)
    requires 0 <= i < res.len(), res[i].lo <= ex_of(res, s, ar)[16 + i] <= res[i].hi,
    ensures part_held(res[i], ex_of(res, s, ar)[16 + i], ex_of(res, s, ar)),
{
    let (r, ex) = (res[i], ex_of(res, s, ar));
    vstd::arithmetic::power2::lemma2_to64();
    if r.n <= 8 {
        vstd::arithmetic::power2::lemma_pow2_pos(8 * r.n as nat);
        if r.n < 8 { vstd::arithmetic::power2::lemma_pow2_strictly_increases(8 * r.n as nat, 64); }
        match r.at {
            Rl::Reg { d, s: k } => { vstd::arithmetic::div_mod::lemma_mod_bound((s.gpr[if d { 2int } else { 0int }] as nat / pow2(8 * k as nat)) as int, pow2(8 * r.n as nat) as int); },
            Rl::Area(o) => { crate::xops::lemma_le_bound(s.mem, wrap(ar + o), r.n as nat); },
        }
    }
}

/// The place of the result, over the cut's arena.
proof fn lemma_dest_to(t: Tab, we: We, f: nat, b: Bk, v1: Vw, acts: Seq<Act>, y: Rets, stk: Seq<EFr>, s: MState)
    requires gone(t, we, f, b, v1, acts, stk, s), takes_t(t, acts.last(), y),
    ensures ({
        let (a, d, k) = (acts.last(), stk.last().dest, stk.last().next);
        to_ok(v_to(v1, a), y.r.a.ns@, b_to(t, b, v1, acts, stk, s).q, site(t, a).dest, d) && crate::ef_state::opt_nat(site(t, a).next, k)
    }),
{
    let (a, b2) = (acts.last(), b_to(t, b, v1, acts, stk, s));
    let c = site(t, a);
    lemma_last_ok(t, we, f, b, v1, acts, stk, s);
    assert(stk[b.low.len() as int] == stk.last());
    assert(a.vs.len() == V_CUT + c.nv) by { reveal(act_ok); }
    lemma_terms(t, a, y, ex_of(t.funs[c.to as int].res@, s, tv(t, a, c.area)), b2.q);
    assert(vw(b.kn, v1.mem, v1.l, a) == v_to(v1, a));
}

/// The checks of the cuts after the returns of `funs[f]`: `rt[k]` is that of site `k`.
pub open spec fn rets_ok(t: Tab, f: nat, rt: Seq<Rets>) -> bool {
    rt.len() == t.sites.len() && forall|k: int| 0 <= k < rt.len() && t.sites[k].to == f ==> takes(t.funs[t.sites[k].f as int], t.funs[f as int], t.sites[k], #[trigger] rt[k])
}

/// MIR's configuration in the caller after RET of the configuration `c`, but for the write of the result.
pub open spec fn back_cfg(c: Cfg) -> Cfg {
    let low = c.stk.drop_last();
    Cfg { mem: left(c.mem, c.stk.last()), stk: low.update(low.len() - 1, EFr { bb: c.stk.last().next->Some_0, ..low.last() }), io: c.io }
}

pub open spec fn can_back(c: Cfg) -> bool { c.stk.len() > 1 && c.stk.last().next is Some }

/// The machine and the cut's check at site `k`.
#[verifier::opaque]
pub open spec fn back_mach(t: Tab, we: We, w: Side, y: Rets, p: Pt, c: Site, b2: Bk) -> bool {
    &&& y.r.f == c.f && c.f < t.funs.len() && b2.q.vars.len() == V_CUT + y.r.nv && begun(t, we, c.f as nat, b2) && facts_ok(y.r.a.ns@, b2.q, y.r.facts@)
    &&& mac_ok(w, t.funs[c.f as int].g, y.r.a.ns@, y.r.m, b2, p) && crate::ef_cans::rds_ok(y.r.a.ns@, b2.q, y.r.cans@, b2.q) && b2.s0.mem == p.s.mem
}

/// MIR at site `k`, its configuration `c0`, the result `bs` still to be written.
#[verifier::opaque]
pub open spec fn back_mir(y: Rets, dest: Option<SPl>, bs: Seq<AB>, p: Pt, b2: Bk, v2: Vw, c0: Cfg) -> bool {
    let rn = y.r.a.ns@;
    &&& mir_ok(rn, y.st0, b2, v2, Pt { c: c0, ..p }) && facts_ok(rn, b2.q, y.r.facts@) && cks_ok(v2, rn, b2.q, y.rs@, bs)
    &&& to_ok(v2, rn, b2.q, dest, p.c.stk.last().dest)
}

/// The pair is in the caller at site `k`, but for MIR's write of the result `bs`.
pub open spec fn back_at(t: Tab, we: We, w: Side, f: nat, rt: Seq<Rets>, bs: Seq<AB>, p: Pt, k: int, b2: Bk, v2: Vw) -> bool {
    &&& 0 <= k < rt.len() && t.sites[k].to == f && can_back(p.c)
    &&& back_mach(t, we, w, rt[k], p, t.sites[k], b2) && back_mir(rt[k], t.sites[k].dest, bs, p, b2, v2, back_cfg(p.c))
}

/// The caller's constants have no address in the code.
proof fn lemma_pin_to(t: Tab, we: We, w: Side, f: nat, y: Rets, b2: Bk, p: Pt)
    requires begun(t, we, f, b2), mac_ok(w, t.funs[f as int].g, y.r.a.ns@, y.r.m, b2, p),
    ensures no_x(b2.q.gs), pinned(b2),
{
    lemma_args_begun(t, we, f, b2);
    assert(no_x(b2.q.gs)) by { reveal(begun); crate::ef_cut::lemma_at_hand(t, we, f as int, b2.lay, b2.s0); }
    lemma_pinned(w, t.funs[f as int].g, y.r.a.ns@, y.r.m, b2, p);
}

/// The places of the site may be read from the cut on.
proof fn lemma_cans_to(t: Tab, we: We, f: nat, b: Bk, v1: Vw, acts: Seq<Act>, y: Rets, stk: Seq<EFr>, s: MState)
    requires
        gone(t, we, f, b, v1, acts, stk, s), takes_t(t, acts.last(), y), begun(t, we, site(t, acts.last()).f as nat, b_to(t, b, v1, acts, stk, s)),
        to_q(t, acts.last(), ex_of(t.funs[site(t, acts.last()).to as int].res@, s, tv(t, acts.last(), site(t, acts.last()).area)), b_to(t, b, v1, acts, stk, s).q),
    ensures crate::ef_cans::rds_ok(y.r.a.ns@, b_to(t, b, v1, acts, stk, s).q, y.r.cans@, b_to(t, b, v1, acts, stk, s).q),
{
    let (a, b2) = (acts.last(), b_to(t, b, v1, acts, stk, s));
    let c = site(t, a);
    lemma_last_ok(t, we, f, b, v1, acts, stk, s);
    lemma_terms(t, a, y, ex_of(t.funs[c.to as int].res@, s, tv(t, a, c.area)), b2.q);
    assert(footing(t, we, c.f as nat, b2)) by { reveal(begun); }
    reveal(act_mem);
    reveal(crate::ef_cans::rds_off);
    assert forall|i: int| 0 <= i < y.r.cans@.len() implies crate::ef_cans::rd_ok(y.r.a.ns@, b2.q, #[trigger] y.r.cans@[i], b2.q) by {
        let e = c.cans@[i];
        let z = tv(t, a, e.t);
        assert(mapped(s.mem, z, e.n));
        assert forall|x: u64| z <= x < z + e.n implies #[trigger] b2.q.may.contains((x, false)) by {
            assert(s.mem.dom().contains(x));
            assert(crate::ef_cans::rd_has(t, a, i, x));
            assert(crate::ef_cans::rd_off(t, we, a, i, x));
            assert(crate::ef_seg::free(b2, x) || in_hole(fun(t, a).hs@, b2.lay, x));
        }
        assert(old_waits(t, a, e, lv_of(t, a, b.kn, v1.l.heap, s.mem), s.mem)) by { reveal(olds_wait); assert(acts[acts.len() - 1] == a); let _ = site(t, acts[acts.len() - 1]).cans@[i]; }
        assert(b2.q.lv =~= lv_of(t, a, b.kn, v1.l.heap, s.mem));
    }
}

/// **Where the check of a return holds, the pair is in the caller**, at one of the sites that call the function.
pub proof fn thm_back(t: Tab, we: We, w: Side, f: nat, rt: Seq<Rets>, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, cs: Seq<Ck>, bs: Seq<AB>, b: Bk, v: Vw, p: Pt) -> (r: (int, Bk, Vw))
    requires done(t, we, w, f, ns, facts, m, st, cs, bs, b, v, p), rets_ok(t, f, rt),
    ensures back_at(t, we, w, f, rt, bs, p, r.0, r.1, r.2),
{
    hide(gone);
    let acts = lemma_gone(t, we, w, f, ns, facts, m, st, cs, bs, b, v, p);
    let (a, v1, stk) = (acts.last(), v_r(v, p), p.c.stk);
    let (k, c, c0, v2, b2) = (a.t as int, site(t, a), c_to(t, acts, b, v1.mem), v_to(v1, a), b_to(t, b, v1, acts, stk, p.s));
    let y = rt[k];
    lemma_last_ok(t, we, f, b, v1, acts, stk, p.s);
    lemma_ex(t, we, w, f, ns, facts, m, st, cs, bs, b, v, p, a);
    let ex = ex_of(t.funs[f as int].res@, p.s, tv(t, a, c.area));
    assert(0 <= k < rt.len() && c.f < t.funs.len() && a.vs.len() == V_CUT + c.nv) by { reveal(act_ok); }
    lemma_sizes_to(t, we, f, b, v1, acts, stk, p.s);
    lemma_takes(t, a, y, ex, b2.q);
    lemma_mac_to(t, we, w, f, b, v1, acts, y, p, stk);
    lemma_begun_to(t, we, f, b, v1, acts, stk, p.s);
    lemma_pin_to(t, we, w, c.f as nat, y, b2, p);
    lemma_cans_to(t, we, f, b, v1, acts, y, stk, p.s);
    lemma_mir_to(t, we, f, b, v1, acts, y, stk, p);
    lemma_dest_to(t, we, f, b, v1, acts, y, stk, p.s);
    lemma_parts(v, v2, t.funs[f as int].res@, ex.skip(16), cs, ns, b.q, y.rs@, y.r.a.ns@, b2.q, bs);
    assert(back_cfg(p.c) == c0);
    assert(back_mach(t, we, w, y, p, c, b2)) by { reveal(back_mach); }
    assert(back_mir(y, c.dest, bs, p, b2, v2, c0)) by { reveal(back_mir); }
    (k, b2, v2)
}

proof fn lemma_sizes_to(t: Tab, we: We, f: nat, b: Bk, v1: Vw, acts: Seq<Act>, stk: Seq<EFr>, s: MState)
    requires gone(t, we, f, b, v1, acts, stk, s),
    ensures ({
        let (a, q2) = (acts.last(), b_to(t, b, v1, acts, stk, s).q);
        q2.vars == a.vs + ex_of(t.funs[site(t, a).to as int].res@, s, tv(t, a, site(t, a).area)) && b.low.len() > 0 && stk.len() == b.low.len() + 1 && stk.drop_last() == b.low
    }),
{
    lemma_low_to(t, we, f, b, v1, acts, stk, s);
}

} // verus!

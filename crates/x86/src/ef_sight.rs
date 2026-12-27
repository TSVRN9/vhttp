//! **A private object gets its place in the frame** (docs/x86/calls.md §2.4): from then on the machine's word for its address is known, others may reach it, and MIR's writes
//! to it are in the log. Nothing runs: the pair is the same, and is described otherwise. This file has the relation of the two descriptions and the proof for one pair;
//! `ef_see` has the code.
#[cfg(verus_keep_ghost)]
use crate::abi_pass::byte_of;
#[cfg(verus_keep_ghost)]
use crate::abi_val::mem_rd;
#[cfg(verus_keep_ghost)]
use crate::ef_act::{Fun, Tab};
#[cfg(verus_keep_ghost)]
use crate::ef_cut::{areas, begun, footing, lemma_in_area, may_has, on_stack, stands, We};
#[cfg(verus_keep_ghost)]
use crate::ef_few::ample;
#[cfg(verus_keep_ghost)]
use crate::ef_frame::{hale, is_local, laid, locs_of};
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::{lemma_extent, placed, ptrs_kept, whole_objs};
#[cfg(verus_keep_ghost)]
use crate::ef_mem::{aside, private, see, thm_frame, thm_see};
#[cfg(verus_keep_ghost)]
use crate::ef_ret::lemma_loc_in;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::Pt;
use crate::ef_state::*;
#[cfg(verus_keep_ghost)]
use crate::ef_store::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{full, byte_rep, bytes_rep, extent, frozen, is_block, loose, mem_rep, off, ptr_rep, seen, tight, within, Known, Lie};
#[cfg(verus_keep_ghost)]
use crate::state::{mapped, wrap, writable, MState};
#[cfg(verus_keep_ghost)]
use crate::tv_mem::{lmem, Wr};
#[cfg(verus_keep_ghost)]
use crate::tv_sym::{in_hole, own, V_RSP};
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{dec_pv, target, EFr, Mem, Pl, Prov, AB, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::has_prov;
#[cfg(verus_keep_ghost)]
use crate::ef_place::owned;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::Obj;
use vstd::prelude::*;

verus! {

/// Private object `o`, of `n` bytes, gets the place `pos` bytes below the return address, which is the term `x`. `fs`: what is known there.
#[derive(Clone, Copy)]
pub struct Sp { pub o: usize, pub n: usize, pub pos: u64, pub x: usize, pub fs: Ghost<Seq<Fact>> }

// ---- the two descriptions ----

/// The number of private object `j` once `o` is none, and back.
pub open spec fn less(j: usize, o: usize) -> usize { if j > o { (j - 1) as usize } else { j } }

pub open spec fn up(j: int, o: int) -> int { if j < o { j } else { j + 1 } }

/// `u` is the word `off` bytes into the object.
pub open spec fn off_to(ns: Seq<Node>, y: Sp, off: usize, u: usize) -> bool {
    off < ns.len() && (ns[off as int] matches Node::Const(c) && c <= y.n && forall|q: Rho| #[trigger] val(ns, q, u) == wrap(val(ns, q, y.x) + c))
}

pub open spec fn pk_to(ns: Seq<Node>, y: Sp, k: PK, k2: PK) -> bool {
    match (k, k2) {
        (PK::Word(t), PK::Word(u)) => u == t,
        (PK::Own { ob, off }, PK::Word(u)) => ob == y.o && off_to(ns, y, off, u),
        (PK::Own { ob, off }, PK::Own { ob: j, off: u }) => ob != y.o && j == less(ob, y.o) && u == off,
        _ => false,
    }
}

pub open spec fn ck_to(ns: Seq<Node>, y: Sp, c: Ck, c2: Ck) -> bool {
    c2.n == c.n && match (c.k, c2.k) {
        (CK::Own { ob, off }, CK::Word(u)) => ob == y.o && off_to(ns, y, off, u),
        (CK::Own { ob, off }, CK::Own { ob: j, off: u }) => ob != y.o && j == less(ob, y.o) && u == off,
        (CK::Own { .. }, _) => false,
        (k, k2) => k2 == k,
    }
}

pub open spec fn cks_to(ns: Seq<Node>, y: Sp, cs: Seq<Ck>, cs2: Seq<Ck>) -> bool { cs2.len() == cs.len() && forall|i: int| 0 <= i < cs.len() ==> ck_to(ns, y, cs[i], #[trigger] cs2[i]) }

pub open spec fn lk_to(y: Sp, k: LK, k2: LK) -> bool { match k { LK::Priv(j) => if j == y.o { k2 == LK::Pub(y.x, y.n, true) } else { k2 == LK::Priv(less(j, y.o)) }, LK::Pub(..) => k2 == k } }

pub open spec fn dest_to(ns: Seq<Node>, y: Sp, d: Option<SPl>, d2: Option<SPl>) -> bool {
    match (d, d2) {
        (Some(a), Some(c)) => pk_to(ns, y, a.p, c.p) && a.ty == c.ty && a.var == c.var && match (a.meta, c.meta) { (Some(e), Some(g)) => pk_to(ns, y, e, g), (None, None) => true, _ => false },
        (None, None) => true,
        _ => false,
    }
}

pub open spec fn fr_to(ns: Seq<Node>, y: Sp, f: SFr, g: SFr) -> bool {
    &&& g.inst == f.inst && g.bb == f.bb && g.out == f.out && g.next == f.next && g.locs@.len() == f.locs@.len() && dest_to(ns, y, f.dest, g.dest)
    &&& forall|i: int| 0 <= i < f.locs@.len() ==> lk_to(y, f.locs@[i], #[trigger] g.locs@[i])
}

pub open spec fn ob_to(ns: Seq<Node>, y: Sp, o: Ob, o2: Ob) -> bool { o2.live == o.live && o2.al == o.al && o2.pos == o.pos && cks_to(ns, y, o.cs@, o2.cs@) }

/// `st2` is `st` once object `y.o` has its place.
#[verifier::opaque]
pub open spec fn st_to(ns: Seq<Node>, y: Sp, st: SSt, st2: SSt) -> bool {
    &&& y.o < st.obs@.len() && st2.frs@.len() == st.frs@.len() && st2.obs@.len() == st.obs@.len() - 1
    &&& forall|i: int| 0 <= i < st.frs@.len() ==> fr_to(ns, y, st.frs@[i], #[trigger] st2.frs@[i])
    &&& forall|j: int| 0 <= j < st2.obs@.len() ==> ob_to(ns, y, st.obs@[up(j, y.o as int)], #[trigger] st2.obs@[j])
    &&& st2.mark == (st.mark.0, less(st.mark.1, y.o)) && (y.o != st.mark.1 || st.obs@.len() == y.o + 1)
}

/// `t` is `rsp` at the entry less so many bytes.
pub open spec fn down_of(ns: Seq<Node>, t: usize) -> Option<u64> {
    if t < ns.len() { match ns[t as int] { Node::Bin(Op::Add, r, k) => if r < t && k < t && ns[r as int] == Node::Var(V_RSP) { match ns[k as int] { Node::Const(w) => Some(wrap(0 - w)), _ => None } } else { None }, _ => None } } else { None }
}

/// The facts put the `m` bytes at `t` off the frame: an argument that comes by its address (`ef_beneath`).
pub open spec fn clear(ns: Seq<Node>, fs: Seq<Fact>, stk: u64, t: usize, m: usize) -> bool {
    forall|q: Rho| #[trigger] facts_ok(ns, q, fs) && q.vars.len() > V_RSP ==> gap(wrap(q.vars[V_RSP as int] - stk), stk, val(ns, q, t), m as int)
}

/// Neither place reaches the other.
pub open spec fn gap(low: u64, g: u64, x: u64, m: int) -> bool { wrap(low - x) >= m && wrap(x - low) >= g }

/// The `m` bytes at `t` are bytes of the frame, and none of the object's; or none of the frame's.
pub open spec fn beside(ns: Seq<Node>, y: Sp, stk: u64, t: usize, m: usize) -> bool {
    m == 0 || (down_of(ns, t) matches Some(c) && m <= c <= stk && (c - m >= y.pos || c <= y.pos - y.n)) || clear(ns, y.fs@, stk, t, m)
}

/// Every local that others may reach lies beside the object's place.
pub open spec fn pubs_off(ns: Seq<Node>, y: Sp, stk: u64, st: SSt) -> bool {
    forall|i: int, k: int| 0 <= i < st.frs@.len() && 0 <= k < st.frs@[i].locs@.len() ==> ((#[trigger] st.frs@[i].locs@[k]) matches LK::Pub(t, m, _) ==> beside(ns, y, stk, t, m))
}

/// The place is in a hole of the frame, right for the object's alignment, and no other local has a byte there.
#[verifier::opaque]
pub open spec fn place_ok(ns: Seq<Node>, u: Fun, y: Sp, st: SSt) -> bool {
    let o = st.obs@[y.o as int];
    &&& y.o < st.obs@.len() && o.live && o.pos == y.pos && (o.al == 1 || o.al == 2 || o.al == 4 || o.al == 8 || o.al == 16) && (y.pos + 8) % o.al as int == 0
    &&& bare_ok(ns, u, y, st)
}

/// The bytes are in a hole of the frame, and no local that others may reach has one of them. `y.o` is not looked at.
pub open spec fn bare_ok(ns: Seq<Node>, u: Fun, y: Sp, st: SSt) -> bool {
    &&& 0 < y.n <= y.pos <= u.g.stk
    &&& exists|j: int| 0 <= j < u.hs@.len() && y.pos <= (#[trigger] u.hs@[j]).off && u.hs@[j].off - u.hs@[j].n <= y.pos - y.n
    &&& pubs_off(ns, y, u.g.stk, st)
    &&& y.x < ns.len() && forall|q: Rho| q.vars.len() > V_RSP ==> #[trigger] val(ns, q, y.x) == wrap(q.vars[V_RSP as int] - y.pos)
}

/// What is known of the pair and of the two descriptions. `cs`: the object's chunks in the second.
pub open spec fn sight(t: Tab, we: We, f: nat, ns: Seq<Node>, y: Sp, cs: Seq<Ck>, st: SSt, st2: SSt, b: Bk, v: Vw, p: Pt) -> bool {
    let (m0, m1, a) = (lmem(ns, b.q, st.log@), lmem(ns, b.q, st2.log@), val(ns, b.q, y.x));
    &&& mir_ok(ns, st, b, v, p) && begun(t, we, f, b) && b.lay.rsp % 16 == 8 && ample(we) && facts_ok(ns, b.q, y.fs@)
    &&& st_to(ns, y, st, st2) && place_ok(ns, t.funs[f as int], y, st) && cks_to(ns, y, st.obs@[y.o as int].cs@, cs)
    &&& total(cs) == y.n && even(cs, 0) && (st.obs@[y.o as int].al % 8 == 0 || forall|k: int| 0 <= k < cs.len() ==> !((#[trigger] cs[k]).k is Word))
    &&& a + total(cs) <= u64::MAX && has_all(m0, a, 0, total(cs)) ==> put_log(ns, b.q, cs, m0, m1, a, 0)
}

pub open spec fn vw_see(ns: Seq<Node>, y: Sp, b: Bk, v: Vw) -> Vw { Vw { l: see(v.l, v.ob[y.o as int], val(ns, b.q, y.x) as nat), ob: v.ob.remove(y.o as int), ..v } }

// ---- the place ----

/// Byte `z` is one of the frame's, in a hole of it, and none of the allocator's.
pub open spec fn free_at(u: Fun, b: Bk, z: u64) -> bool {
    b.s0.mem.dom().contains(z) && b.s0.wr.contains(z) && in_hole(u.hs@, b.lay, z) && b.q.may.contains((z, false)) && b.q.lv.contains(z) && b.q.may.contains((z, true)) && !b.lent.contains(z)
        && (b.l0.heap ==> !crate::alloc_rep::own(b.s0, b.kn.recs, z as int) && !areas(b.s0, b.kn.recs, z as int))
}

/// Where the object goes.
pub open spec fn site(we: We, u: Fun, b: Bk, a: u64, n: nat) -> bool {
    &&& 0 < a && we.floor <= a && a + n <= b.lay.rsp && b.lay.rsp + 8 <= u64::MAX
    &&& forall|z: u64| #![trigger free_at(u, b, z)] #![trigger b.s0.mem.dom().contains(z)] #![trigger b.s0.wr.contains(z)] a <= z < a + n ==> free_at(u, b, z)
}

pub proof fn lemma_site(t: Tab, we: We, f: nat, ns: Seq<Node>, y: Sp, st: SSt, b: Bk)
    requires pinned(b), begun(t, we, f, b), ample(we), bare_ok(ns, t.funs[f as int], y, st),
    ensures val(ns, b.q, y.x) == b.lay.rsp - y.pos, sp0(b.q) == b.lay.rsp, down_by(sp0(b.q), y.pos) == val(ns, b.q, y.x), site(we, t.funs[f as int], b, val(ns, b.q, y.x), y.n as nat),
{
    let u = t.funs[f as int];
    assert(b.q.vars.len() > V_RSP && b.q.vars[V_RSP as int] == b.lay.rsp) by { reveal(pinned); }
    assert(footing(t, we, f, b)) by { reveal(begun); }
    assert(f < t.funs.len() && b.lay.stk == u.g.stk) by { reveal(stands); }
    assert(we.floor + u.need <= b.lay.rsp && u.g.stk <= u.need && b.lay.rsp + 8 <= we.top && forall|x: u64| #[trigger] b.lent.contains(x) ==> b.lay.rsp + 8 <= x) by { reveal(stands); }
    crate::ef_place::lemma_wrap_id((b.lay.rsp - y.pos) as u64);
    let a = val(ns, b.q, y.x);
    let j = choose|j: int| 0 <= j < u.hs@.len() && y.pos <= (#[trigger] u.hs@[j]).off && u.hs@[j].off - u.hs@[j].n <= y.pos - y.n;
    assert forall|z: u64| a <= z < a + y.n implies #[trigger] free_at(u, b, z) by {
        assert(on_stack(we, z));
        assert(b.s0.wr.contains(z));
        assert(b.lay.rsp - u.hs@[j].off <= z < b.lay.rsp - u.hs@[j].off + u.hs@[j].n);
        assert(in_hole(u.hs@, b.lay, z));
        assert(may_has(b, u.hs@));
        assert(!b.lent.contains(z));
    }
    assert(0 < we.floor <= a);
    assert(a + y.n as nat <= b.lay.rsp);
    assert(b.lay.rsp + 8 <= u64::MAX);
}

/// No byte is in both.
proof fn lemma_gap_off(low: u64, g: u64, x: u64, m: int, z: u64)
    requires gap(low, g, x, m), low <= z < low + g, x <= z < x + m,
    ensures false,
{
}

/// A seen object of the frame is one of its locals, and lies elsewhere.
pub proof fn lemma_local_off(t: Tab, we: We, f: nat, ns: Seq<Node>, y: Sp, st: SSt, b: Bk, v: Vw, p: Pt, j: nat, z: u64)
    requires
        mir_ok(ns, st, b, v, p), footing(t, we, f, b), pubs_off(ns, y, t.funs[f as int].g.stk, st), y.n <= y.pos, on_obj(v.mem, v.l, j, z), !is_block(v.mem, v.l, j), sp0(b.q) == b.lay.rsp, b.q.vars.len() > V_RSP,
        b.lay.rsp - y.pos <= z < b.lay.rsp - y.pos + y.n, y.pos <= b.lay.rsp, we.floor <= z, t.funs[f as int].g.stk <= b.lay.rsp, y.pos <= t.funs[f as int].g.stk, facts_ok(ns, b.q, y.fs@),
    ensures false,
{
    hide(fr_ok);
    hide(obs_ok);
    hide(mem_rep);
    assert(b.since >= we.f) by { reveal(stands); }
    assert(z < b.lay.rsp);
    if j < b.since {
        assert(seen(b.mem0, b.l0, j));
        assert(same_place(b.mem0.objs[j as int], (b.l0.at)(j), v.mem.objs[j as int], (v.l.at)(j)));
        assert(on_obj(b.mem0, b.l0, j, z));
        assert(false);
    }
    let (all, stk) = (locs_of(p.c.stk), p.c.stk);
    assert(laid(v.mem, v.l, b.f, all));
    assert(v.mem.objs[j as int].live);
    let i = choose|i: int| #[trigger] is_local(v.mem, b.f, all, j, i);
    let (r, k) = lemma_loc_in(stk, i);
    let lo = b.low.len() as int;
    if r < lo { assert(stk.take(lo)[r] == b.low[r]); assert(b.low[r].locs[k] < b.since); }
    let (sf, ef) = (st.frs@[r - lo], stk[lo + (r - lo)]);
    assert(fr_ok(v, ns, b.q, sf, ef));
    assert(sf.locs@.len() == ef.locs.len() && loc_ok(v, ns, b.q, sf.locs@[k], ef.locs[k])) by { reveal(fr_ok); }
    match sf.locs@[k] {
        LK::Priv(o) => { assert(private(v.mem, v.l, v.ob[o as int])) by { reveal(obs_ok); } },
        LK::Pub(u, m, _) => {
            assert(beside(ns, y, t.funs[f as int].g.stk, u, m));
            assert(m > 0) by { assert(v.mem.objs[j as int].size <= m); }
            let g = t.funs[f as int].g.stk;
            if clear(ns, y.fs@, g, u, m) {
                crate::ef_place::lemma_wrap_id((b.lay.rsp - g) as u64);
                lemma_gap_off((b.lay.rsp - g) as u64, g, val(ns, b.q, u), m as int, z);
            } else {
                lemma_down(ns, b.q, u);
                let c = down_of(ns, u)->Some_0;
                crate::ef_place::lemma_wrap_id((b.lay.rsp - c) as u64);
            }
        },
    }
}

pub proof fn lemma_down(ns: Seq<Node>, q: Rho, t: usize)
    requires down_of(ns, t) is Some, q.vars.len() > V_RSP,
    ensures val(ns, q, t) == wrap(q.vars[V_RSP as int] - down_of(ns, t)->Some_0),
{
    if let Node::Bin(Op::Add, r, k) = ns[t as int] {
        assert(val(ns, q, r) == q.vars[V_RSP as int]);
        if let Node::Const(w) = ns[k as int] {
            assert(val(ns, q, k) == w);
            assert(val(ns, q, t) == op_val(Op::Add, val(ns, q, r), val(ns, q, k)));
            lemma_neg(q.vars[V_RSP as int], w);
        }
    }
}

proof fn lemma_neg(r: u64, w: u64)
    ensures op_val(Op::Add, r, w) == wrap(r - wrap(0 - w)),
{
}

/// No object that the machine has, has a byte there.
pub proof fn lemma_off_all(t: Tab, we: We, f: nat, ns: Seq<Node>, y: Sp, st: SSt, b: Bk, v: Vw, p: Pt, s: MState)
    requires
        facts_ok(ns, b.q, y.fs@), mir_ok(ns, st, b, v, p), begun(t, we, f, b), ample(we), bare_ok(ns, t.funs[f as int], y, st), mem_rep(v.kn, v.mem, v.l, s), v.l.heap ==> forall|x: u64| #[trigger] on_stack(we, x) ==> !areas(s, v.kn.recs, x as int),
    ensures forall|j: nat| #[trigger] seen(v.mem, v.l, j) ==> off(extent(v.mem, v.l, j), (val(ns, b.q, y.x) as int, y.n as int)),
{
    hide(mem_rep);
    lemma_site(t, we, f, ns, y, st, b);
    let a = val(ns, b.q, y.x);
    assert forall|j: nat| #[trigger] seen(v.mem, v.l, j) implies off(extent(v.mem, v.l, j), (a as int, y.n as int)) by {
        let e = extent(v.mem, v.l, j);
        lemma_extent(v.kn, v.mem, v.l, s, j);
        if !off(e, (a as int, y.n as int)) {
            // a byte of both
            let z = (if e.0 <= a { a as int } else { e.0 }) as u64;
            assert(within(e, z as int) && a <= z < a + y.n);
            assert(on_stack(we, z)) by { reveal(begun); reveal(stands); }
            if v.mem.objs[j as int].kind is Heap { lemma_in_area(v.kn, v.mem, v.l, s, j, z as int); } else {
                assert(b.q.vars.len() > V_RSP) by { reveal(pinned); }
                assert(t.funs[f as int].g.stk <= b.lay.rsp && y.pos <= b.lay.rsp) by { reveal(begun); reveal(stands); }
                assert(on_obj(v.mem, v.l, j, z));
                assert(footing(t, we, f, b)) by { reveal(begun); }
                assert(pubs_off(ns, y, t.funs[f as int].g.stk, st) && y.n <= y.pos) by { }
                lemma_local_off(t, we, f, ns, y, st, b, v, p, j, z);
            }
        }
    }
}

// ---- pointers and chunks ----

/// Every pointer keeps its word.
pub proof fn lemma_ptrs_see(kn: Known, mem: Mem, l: Lie, k: nat, a: nat)
    requires private(mem, l, k),
    ensures ptrs_kept(kn, mem, l, mem, see(l, k, a)),
{
}

/// What is known of the object's place where chunks are looked at.
pub open spec fn put_at(ns: Seq<Node>, y: Sp, q: Rho, v: Vw, v2: Vw) -> bool {
    let (k, a) = (v.ob[y.o as int], val(ns, q, y.x));
    &&& y.o < v.ob.len() && private(v.mem, v.l, k) && v2 == (Vw { l: see(v.l, k, a as nat), ob: v.ob.remove(y.o as int), ..v })
    &&& 0 < a && a + y.n <= u64::MAX && 0 < v.mem.objs[k as int].addr
    &&& forall|i: int, j: int| 0 <= i < j < v.ob.len() ==> #[trigger] v.ob[i] != #[trigger] v.ob[j]
}

/// A pointer into the object has a word now.
proof fn lemma_own_word(ns: Seq<Node>, y: Sp, q: Rho, v: Vw, v2: Vw, off: usize, u: usize, p: PV)
    requires put_at(ns, y, q, v, v2), off_to(ns, y, off, u), p.prov matches Some(Prov::Obj { id, .. }) && id == v.ob[y.o as int], p.addr == v.mem.objs[v.ob[y.o as int] as int].addr + val(ns, q, off),
    ensures ptr_rep(v2.kn, v2.mem, v2.l, p, val(ns, q, u) as nat),
{
    assert(val(ns, q, off) <= y.n);
    crate::ef_place::lemma_wrap_id((val(ns, q, y.x) + val(ns, q, off)) as u64);
}

proof fn lemma_pk_see(ns: Seq<Node>, y: Sp, q: Rho, v: Vw, v2: Vw, k: PK, k2: PK, p: PV)
    requires put_at(ns, y, q, v, v2), pk_ok(v, ns, q, k, p), pk_to(ns, y, k, k2),
    ensures pk_ok(v2, ns, q, k2, p),
{
    lemma_ptrs_see(v.kn, v.mem, v.l, v.ob[y.o as int], val(ns, q, y.x) as nat);
    match (k, k2) {
        (PK::Own { ob, off }, PK::Word(u)) => { lemma_own_word(ns, y, q, v, v2, off, u, p); },
        (PK::Own { ob, .. }, _) => { assert(v2.ob[less(ob, y.o) as int] == v.ob[ob as int]); },
        _ => {},
    }
}

proof fn lemma_ck_see(ns: Seq<Node>, y: Sp, q: Rho, v: Vw, v2: Vw, c: Ck, c2: Ck, bs: Seq<AB>)
    requires put_at(ns, y, q, v, v2), ck_ok(v, ns, q, c, bs), ck_to(ns, y, c, c2),
    ensures ck_ok(v2, ns, q, c2, bs),
{
    hide(ptr_rep);
    lemma_ptrs_see(v.kn, v.mem, v.l, v.ob[y.o as int], val(ns, q, y.x) as nat);
    match (c.k, c2.k) {
        (CK::Own { ob, off }, CK::Word(u)) => {
            let rd = |i: int| byte_of(val(ns, q, u), i);
            assert forall|i: int| 0 <= i < bs.len() implies #[trigger] byte_rep(v2.kn, v2.mem, v2.l, bs, 0, i, rd) by {
                assert(bs[i] is Un || has_prov(bs[i]));
                assert(bs.subrange(0, 8) =~= bs);
                if let Some(p) = dec_pv(bs) { lemma_own_word(ns, y, q, v, v2, off, u, p); }
                lemma_word_rd(val(ns, q, u));
            }
        },
        (CK::Own { ob, .. }, _) => { if dec_pv(bs) is Some { assert(v2.ob[less(ob, y.o) as int] == v.ob[ob as int]); } },
        (CK::Word(t), _) => {
            let rd = |i: int| byte_of(val(ns, q, t), i);
            assert forall|i: int| 0 <= i < bs.len() implies #[trigger] byte_rep(v2.kn, v2.mem, v2.l, bs, 0, i, rd) by { assert(byte_rep(v.kn, v.mem, v.l, bs, 0, i, rd)); }
        },
        _ => {},
    }
}

proof fn lemma_cks_see(ns: Seq<Node>, y: Sp, q: Rho, v: Vw, v2: Vw, cs: Seq<Ck>, cs2: Seq<Ck>, bs: Seq<AB>)
    requires put_at(ns, y, q, v, v2), cks_ok(v, ns, q, cs, bs), cks_to(ns, y, cs, cs2),
    ensures cks_ok(v2, ns, q, cs2, bs),
    decreases cs.len(),
{
    hide(ck_ok);
    hide(ck_to);
    hide(put_at);
    if cs.len() > 0 {
        assert(ck_to(ns, y, cs[0], cs2[0]));
        assert(cs2[0].n == cs[0].n) by { reveal(ck_to); }
        lemma_ck_see(ns, y, q, v, v2, cs[0], cs2[0], bs.take(cs[0].n as int));
        assert forall|i: int| 0 <= i < cs.len() - 1 implies ck_to(ns, y, cs.drop_first()[i], #[trigger] cs2.drop_first()[i]) by { assert(ck_to(ns, y, cs[i + 1], cs2[i + 1])); }
        lemma_cks_see(ns, y, q, v, v2, cs.drop_first(), cs2.drop_first(), bs.skip(cs[0].n as int));
    }
}

// ---- the numbers ----

/// What is known of the places that the private objects are to get.
pub open spec fn pls(ns: Seq<Node>, y: Sp, q: Rho, pl: Seq<u64>, pl2: Seq<u64>) -> bool { y.o < pl.len() && pl[y.o as int] == val(ns, q, y.x) && pl[y.o as int] != 0 && pl2 == pl.remove(y.o as int) }

proof fn lemma_tells_see(ns: Seq<Node>, y: Sp, q: Rho, cs: Seq<Ck>, cs2: Seq<Ck>, g: Told, g2: Told, o: int)
    requires cks_to(ns, y, cs, cs2), pls(ns, y, q, g.pl, g2.pl), g2.f == g.f, tells(ns, q, cs, g, o),
    ensures tells(ns, q, cs2, g2, o),
    decreases cs.len(),
{
    if cs.len() > 0 {
        let (c, c2) = (cs[0], cs2[0]);
        assert(ck_to(ns, y, c, c2));
        assert forall|i: int| 0 <= i < cs.len() - 1 implies ck_to(ns, y, cs.drop_first()[i], #[trigger] cs2.drop_first()[i]) by { assert(ck_to(ns, y, cs[i + 1], cs2[i + 1])); }
        lemma_tells_see(ns, y, q, cs.drop_first(), cs2.drop_first(), g, g2, o + c.n);
        assert(word_of_ck(ns, q, g2.pl, c2) is Some ==> word_of_ck(ns, q, g2.pl, c2) == word_of_ck(ns, q, g.pl, c));
    }
}

/// The numbers told are what the machine has, from byte `o` on.
proof fn lemma_told_holds(ns: Seq<Node>, y: Sp, q: Rho, v: Vw, cs: Seq<Ck>, cs2: Seq<Ck>, g: Told, pl2: Seq<u64>, bs: Seq<AB>, f: spec_fn(int) -> u8, o: int, i: int)
    requires
        cks_to(ns, y, cs, cs2), pls(ns, y, q, g.pl, pl2), tells(ns, q, cs, g, o), cks_ok(v, ns, q, cs, bs), holds(ns, q, cs2, f, o), 0 <= i < bs.len(), has_prov(bs[i]),
    ensures (g.f)(o + i) matches Some(x) ==> x == f(o + i),
    decreases cs.len(),
{
    hide(bytes_rep);
    let (c, c2) = (cs[0], cs2[0]);
    assert(ck_to(ns, y, c, c2));
    let n = c.n as int;
    if i < n {
        assert(bs.take(n)[i] == bs[i]);
        assert(word_of_ck(ns, q, g.pl, c) matches Some(w) && term_of(c2) is Some && w == val(ns, q, term_of(c2)->Some_0));
        let t = term_of(c2)->Some_0;
        assert(f(o + i) == nth(val(ns, q, t), i));
    } else {
        assert forall|j: int| 0 <= j < cs.len() - 1 implies ck_to(ns, y, cs.drop_first()[j], #[trigger] cs2.drop_first()[j]) by { assert(ck_to(ns, y, cs[j + 1], cs2[j + 1])); }
        assert(bs.skip(n)[i - n] == bs[i]);
        lemma_told_holds(ns, y, q, v, cs.drop_first(), cs2.drop_first(), g, pl2, bs.skip(n), f, o + n, i - n);
        assert(o + n + (i - n) == o + i);
    }
}

// ---- memory ----

/// The two states of the machine's memory as MIR has it.
pub open spec fn vs(ns: Seq<Node>, b: Bk, v: Vw, st: SSt) -> MState { virt(cx_of(b, v), ns, b.q, st.log@) }

/// What the allocator has is as it was at the cut.
pub proof fn lemma_heap_now(t: Tab, we: We, f: nat, ns: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt)
    requires mir_ok(ns, st, b, v, p), begun(t, we, f, b), v.l.heap,
    ensures forall|x: u64| #[trigger] on_stack(we, x) ==> !crate::alloc_rep::own(vs(ns, b, v, st), v.kn.recs, x as int) && !areas(vs(ns, b, v, st), v.kn.recs, x as int),
{
    let (s1, recs) = (vs(ns, b, v, st), b.kn.recs);
    assert(footing(t, we, f, b)) by { reveal(begun); }
    assert(crate::alloc_rep::heap_ok(b.s0, recs)) by { assert(b.l0.heap); }
    crate::ef_wrote::lemma_own_same(b.s0, s1, recs);
}

/// The log's writes to the object's place are beside all that the machine has.
proof fn lemma_aside(t: Tab, we: We, f: nat, ns: Seq<Node>, y: Sp, cs: Seq<Ck>, st: SSt, st2: SSt, b: Bk, v: Vw, p: Pt)
    requires sight(t, we, f, ns, y, cs, st, st2, b, v, p),
    ensures
        aside(v.kn, v.mem, v.l, vs(ns, b, v, st), vs(ns, b, v, st2)), put_log(ns, b.q, cs, lmem(ns, b.q, st.log@), lmem(ns, b.q, st2.log@), val(ns, b.q, y.x), 0),
        site(we, t.funs[f as int], b, val(ns, b.q, y.x), y.n as nat), lmem(ns, b.q, st.log@).dom() == b.s0.mem.dom(),
        forall|j: nat| #[trigger] seen(v.mem, v.l, j) ==> off(extent(v.mem, v.l, j), (val(ns, b.q, y.x) as int, y.n as int)),
{
    hide(mem_rep);
    hide(holds);
    hide(lmem);
    let (s, t2, a) = (vs(ns, b, v, st), vs(ns, b, v, st2), val(ns, b.q, y.x));
    assert(bare_ok(ns, t.funs[f as int], y, st)) by { reveal(place_ok); }
    lemma_site(t, we, f, ns, y, st, b);
    assert(has_all(s.mem, a, 0, y.n as nat));
    if v.l.heap { lemma_heap_now(t, we, f, ns, st, b, v, p); }
    lemma_off_all(t, we, f, ns, y, st, b, v, p, s);
    assert forall|z: u64| s.mem.dom().contains(z) && #[trigger] t2.mem[z] != s.mem[z] implies
        s.wr.contains(z) && (v.l.heap ==> !crate::alloc_rep::own(s, v.kn.recs, z as int)) && forall|j: nat| #[trigger] seen(v.mem, v.l, j) ==> !within(extent(v.mem, v.l, j), z as int) by {
        assert(a <= z < a + y.n);
        assert(b.s0.wr.contains(z));
        assert(on_stack(we, z)) by { reveal(begun); reveal(stands); }
    }
}

/// Bytes at one place in a machine and in the object.
proof fn lemma_bytes_at(kn: Known, mem: Mem, l: Lie, ns: Seq<Node>, q: Rho, cs: Seq<Ck>, bs: Seq<AB>, ph: nat, al: nat, f: spec_fn(int) -> u8, ob: Seq<nat>)
    requires
        cks_ok(Vw { kn, mem, l, ob }, ns, q, cs, bs), holds(ns, q, cs, f, 0), even(cs, 0), al > 0 && ph % al == 0,
        al % 8 == 0 || forall|k: int| 0 <= k < cs.len() ==> !((#[trigger] cs[k]).k is Word),
    ensures bytes_rep(kn, mem, l, bs, ph, f),
{
    hide(byte_rep);
    hide(cks_ok);
    hide(holds);
    hide(even);
    let v = Vw { kn, mem, l, ob };
    if al % 8 == 0 { crate::ef_load::lemma_aligned(ph, al); }
    assert(bs.skip(0) =~= bs);
    assert forall|i: int| 0 <= i < bs.len() implies #[trigger] byte_rep(kn, mem, l, bs, ph, i, f) by { lemma_bytes(v, ns, q, cs, bs, 0, bs, ph, 0, f, f, i); }
}

/// `lies` where the alignment is right: the place in a page.
proof fn lemma_page_same(a: u64, pos: u64, al: nat, rsp: u64)
    requires a == rsp - pos, rsp % 16 == 8, al == 1 || al == 2 || al == 4 || al == 8 || al == 16, (pos + 8) % al as int == 0,
    ensures a as nat % al == 0,
{
    let (x, z) = (a as int, pos as int);
    assert((x + z + 8) % 16 == 0);
    if al == 2 { lemma_mod_even(x, z + 8, 2, 8); } else if al == 4 { lemma_mod_even(x, z + 8, 4, 4); } else if al == 8 { lemma_mod_even(x, z + 8, 8, 2); } else if al == 16 { lemma_mod_even(x, z + 8, 16, 1); }
}

proof fn lemma_mod_even(x: int, z: int, n: int, m: int)
    requires (x + z) % 16 == 0, z % n == 0, n * m == 16, n > 0,
    ensures x % n == 0,
{
    let (i, j) = ((x + z) / 16, z / n);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(x + z, 16);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(z, n);
    assert(x == (m * i - j) * n) by (nonlinear_arith) requires x + z == 16 * i, z == n * j, n * m == 16;
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(m * i - j, n);
}

/// A hole is in the stack.
proof fn lemma_hole_full(t: Tab, we: We, f: nat, b: Bk, z: u64)
    requires begun(t, we, f, b), free_at(t.funs[f as int], b, z),
    ensures full(b.s0.mem.dom(), z),
{
    assert(crate::ef_cut::footing(t, we, f, b)) by { reveal(begun); }
    crate::ef_cut::lemma_reads(t, we, f, b, z);
}

/// **The memories are related with the object in its place.**
proof fn lemma_mem_see(t: Tab, we: We, f: nat, ns: Seq<Node>, y: Sp, cs: Seq<Ck>, st: SSt, st2: SSt, b: Bk, v: Vw, p: Pt)
    requires
        sight(t, we, f, ns, y, cs, st, st2, b, v, p), put_at(ns, y, b.q, v, vw_see(ns, y, b, v)), y.o < v.ob.len(), hale(v.mem.objs[v.ob[y.o as int] as int]), v.mem.objs[v.ob[y.o as int] as int].kind is Stack,
        v.mem.objs[v.ob[y.o as int] as int].size == y.n,
    ensures mem_rep(v.kn, v.mem, vw_see(ns, y, b, v).l, vs(ns, b, v, st2)),
{
    hide(mem_rep);
    hide(holds);
    hide(lmem);
    hide(fr_ok);
    let (s, t2, a, k) = (vs(ns, b, v, st), vs(ns, b, v, st2), val(ns, b.q, y.x), v.ob[y.o as int]);
    let (o, v2) = (v.mem.objs[k as int], vw_see(ns, y, b, v));
    lemma_aside(t, we, f, ns, y, cs, st, st2, b, v, p);
    thm_frame(v.kn, v.mem, v.l, s, t2);
    assert(bare_ok(ns, t.funs[f as int], y, st)) by { reveal(place_ok); }
    lemma_site(t, we, f, ns, y, st, b);
    assert(obs_ok(v, ns, b.q, st.obs@));
    let ob = st.obs@[y.o as int];
    assert(ob.live && ob.pos == y.pos && ob.al == o.align) by { reveal(place_ok); }
    assert(cks_ok(v, ns, b.q, ob.cs@, o.bytes));
    lemma_cks_see(ns, y, b.q, v, v2, ob.cs@, cs, o.bytes);
    lemma_bytes_at(v.kn, v.mem, v2.l, ns, b.q, cs, o.bytes, o.addr, o.align, mem_rd(t2.mem, a as int), v2.ob);
    assert(a as nat % 4096 == o.addr % 4096) by {
        reveal(place_ok);
        lemma_page_same(a, y.pos, o.align, b.lay.rsp);
        assert(lies(sp0(b.q), o, y.pos));
    }
    assert(placed(v.kn, v.mem, v2.l, t2, k)) by {
        assert forall|i: int| 0 <= i < y.n implies t2.mem.dom().contains(#[trigger] wrap(a + i)) && t2.wr.contains(wrap(a + i)) by { assert(wrap(a + i) == a + i); }
        assert forall|z: u64| a <= z < a + y.n implies #[trigger] full(t2.mem.dom(), z) by { assert(free_at(t.funs[f as int], b, z)); lemma_hole_full(t, we, f, b, z); assert(t2.mem.dom() == b.s0.mem.dom()); }
        if v.l.heap {
            let recs = v.kn.recs;
            lemma_heap_now(t, we, f, ns, st, b, v, p);
            assert(crate::alloc_rep::heap_ok(s, recs)) by { reveal(mem_rep); }
            crate::ef_wrote::lemma_own_same(s, t2, recs);
            assert forall|x: int| #[trigger] within((a as int, y.n as int), x) implies !loose(t2, recs, x) by {
                assert(on_stack(we, x as u64)) by { reveal(begun); reveal(stands); }
            }
        }
    }
    thm_see(v.kn, v.mem, v.l, t2, k, a as nat);
}

/// The places that the private objects are to get.
proof fn lemma_pls(t: Tab, we: We, f: nat, ns: Seq<Node>, y: Sp, st: SSt, st2: SSt, b: Bk)
    requires pinned(b), begun(t, we, f, b), ample(we), place_ok(ns, t.funs[f as int], y, st), st_to(ns, y, st, st2),
    ensures pls(ns, y, b.q, spots_of(b.q, st.obs@), spots_of(b.q, st2.obs@)),
{
    let (pl, pl2) = (spots_of(b.q, st.obs@), spots_of(b.q, st2.obs@));
    assert(bare_ok(ns, t.funs[f as int], y, st)) by { reveal(place_ok); }
    lemma_site(t, we, f, ns, y, st, b);
    reveal(place_ok);
    reveal(st_to);
    assert forall|j: int| 0 <= j < pl2.len() implies #[trigger] pl2[j] == pl.remove(y.o as int)[j] by { assert(ob_to(ns, y, st.obs@[up(j, y.o as int)], st2.obs@[j])); }
    assert(pl2 =~= pl.remove(y.o as int));
}

/// The object's bytes that were told are those in its place.
proof fn lemma_shown_see(ns: Seq<Node>, y: Sp, q: Rho, v: Vw, cs: Seq<Ck>, cs2: Seq<Ck>, o: Obj, d: nat, h: Seq<u8>, pl: Seq<u64>, pl2: Seq<u64>, mm: Map<u64, u8>)
    requires
        cks_to(ns, y, cs, cs2), pls(ns, y, q, pl, pl2), tells(ns, q, cs, mask(o.bytes, h, d, pl), 0), cks_ok(v, ns, q, cs, o.bytes), holds(ns, q, cs2, mem_rd(mm, val(ns, q, y.x) as int), 0),
    ensures shown(o, d, h, mm, val(ns, q, y.x) + d),
{
    hide(tells);
    hide(holds);
    hide(cks_ok);
    let (a, bs, g) = (val(ns, q, y.x), o.bytes, mask(o.bytes, h, d, pl));
    assert forall|i: int| 0 <= i < o.size - d && d + i < bs.len() && has_prov(bs[d + i]) implies #[trigger] h[i] == mm[wrap(a + d + i)] by {
        lemma_told_holds(ns, y, q, v, cs, cs2, g, pl2, bs, mem_rd(mm, a as int), 0, d + i);
        assert((g.f)(0 + (d + i)) == Some(h[i]));
        assert(a + (0 + (d + i)) == a + d + i);
    }
}

/// One number told.
proof fn lemma_told_one(ns: Seq<Node>, y: Sp, q: Rho, v: Vw, st: SSt, cs2: Seq<Ck>, pl2: Seq<u64>, nu: Map<(Mem, PV), Seq<u8>>, mm: Map<u64, u8>, x: PV)
    requires
        told(v, nu, mm), told_own(v, nu, ns, q, st.obs@), y.o < st.obs@.len() && st.obs@.len() == v.ob.len() && st.obs@[y.o as int].live, cks_to(ns, y, st.obs@[y.o as int].cs@, cs2),
        cks_ok(v, ns, q, st.obs@[y.o as int].cs@, v.mem.objs[v.ob[y.o as int] as int].bytes), pls(ns, y, q, spots_of(q, st.obs@), pl2), holds(ns, q, cs2, mem_rd(mm, val(ns, q, y.x) as int), 0),
        nu.contains_key((v.mem, x)),
    ensures ({
        let v2 = Vw { l: see(v.l, v.ob[y.o as int], val(ns, q, y.x) as nat), ob: v.ob.remove(y.o as int), ..v };
        target(v.mem, x, 0) matches Some((id, d)) && shows_at(v2, id, d, nu[(v.mem, x)], mm)
    }),
{
    hide(holds);
    hide(cks_ok);
    hide(tells);
    hide(cks_to);
    hide(shown);
    hide(pls);
    let (k, pl, o) = (v.ob[y.o as int], spots_of(q, st.obs@), st.obs@[y.o as int]);
    let (id, d) = target(v.mem, x, 0)->Some_0;
    let h = nu[(v.mem, x)];
    assert(shows_at(v, id, d, h, mm));
    if id == k {
        assert(tells(ns, q, o.cs@, mask(v.mem.objs[id as int].bytes, h, d, pl), 0)) by { reveal(told_own); assert(v.ob[y.o as int] == id); }
        lemma_shown_see(ns, y, q, v, o.cs@, cs2, v.mem.objs[id as int], d, h, pl, pl2, mm);
    }
}

/// The numbers told are the machine's.
proof fn lemma_told_see(ns: Seq<Node>, y: Sp, q: Rho, v: Vw, st: SSt, cs2: Seq<Ck>, pl2: Seq<u64>, nu: Map<(Mem, PV), Seq<u8>>, mm: Map<u64, u8>)
    requires
        told(v, nu, mm), told_own(v, nu, ns, q, st.obs@), y.o < st.obs@.len() && st.obs@.len() == v.ob.len() && st.obs@[y.o as int].live, cks_to(ns, y, st.obs@[y.o as int].cs@, cs2),
        cks_ok(v, ns, q, st.obs@[y.o as int].cs@, v.mem.objs[v.ob[y.o as int] as int].bytes), pls(ns, y, q, spots_of(q, st.obs@), pl2), holds(ns, q, cs2, mem_rd(mm, val(ns, q, y.x) as int), 0),
    ensures told(Vw { l: see(v.l, v.ob[y.o as int], val(ns, q, y.x) as nat), ob: v.ob.remove(y.o as int), ..v }, nu, mm),
{
    hide(holds);
    hide(cks_ok);
    hide(tells);
    hide(cks_to);
    hide(shown);
    hide(pls);
    let (k, pl, o) = (v.ob[y.o as int], spots_of(q, st.obs@), st.obs@[y.o as int]);
    let v2 = Vw { l: see(v.l, k, val(ns, q, y.x) as nat), ob: v.ob.remove(y.o as int), ..v };
    assert forall|x: PV| #[trigger] nu.contains_key((v2.mem, x)) implies (target(v2.mem, x, 0) matches Some((id, d)) && shows_at(v2, id, d, nu[(v2.mem, x)], mm)) by {
        lemma_told_one(ns, y, q, v, st, cs2, pl2, nu, mm, x);
    }
}

/// What the other private objects tell stays.
proof fn lemma_own_see(ns: Seq<Node>, y: Sp, q: Rho, v: Vw, v2: Vw, st: SSt, st2: SSt, nu: Map<(Mem, PV), Seq<u8>>)
    requires told_own(v, nu, ns, q, st.obs@), st_to(ns, y, st, st2), st.obs@.len() == v.ob.len(), v2.mem == v.mem, v2.ob == v.ob.remove(y.o as int), pls(ns, y, q, spots_of(q, st.obs@), spots_of(q, st2.obs@)),
    ensures told_own(v2, nu, ns, q, st2.obs@),
{
    hide(tells);
    hide(cks_to);
    hide(pls);
    let (pl, pl2) = (spots_of(q, st.obs@), spots_of(q, st2.obs@));
    reveal(st_to);
    reveal(told_own);
    assert forall|x: PV, i: int| #![trigger nu.contains_key((v2.mem, x)), v2.ob[i]] nu.contains_key((v2.mem, x)) && 0 <= i < st2.obs@.len() && st2.obs@[i].live
        implies (target(v2.mem, x, 0) matches Some((id, d)) ==> (id == v2.ob[i] ==> tells(ns, q, st2.obs@[i].cs@, mask(v2.mem.objs[id as int].bytes, nu[(v2.mem, x)], d, pl2), 0))) by {
        let j = up(i, y.o as int);
        assert(ob_to(ns, y, st.obs@[j], st2.obs@[i]));
        assert(v2.ob[i] == v.ob[j] && nu.contains_key((v.mem, x)));
        if let Some((id, d)) = target(v.mem, x, 0) {
            if id == v.ob[j] {
                let (h, bs) = (nu[(v.mem, x)], v.mem.objs[id as int].bytes);
                assert(tells(ns, q, st.obs@[j].cs@, mask(bs, h, d, pl), 0));
                lemma_tells_see(ns, y, q, st.obs@[j].cs@, st2.obs@[i].cs@, mask(bs, h, d, pl), mask(bs, h, d, pl2), 0);
            }
        }
    }
}

// ---- the rest ----

proof fn lemma_fr_see(ns: Seq<Node>, y: Sp, q: Rho, v: Vw, v2: Vw, a: SFr, a2: SFr, f: EFr)
    requires put_at(ns, y, q, v, v2), fr_ok(v, ns, q, a, f), fr_to(ns, y, a, a2), v.mem.objs[v.ob[y.o as int] as int].live, v.mem.objs[v.ob[y.o as int] as int].kind is Stack, v.mem.objs[v.ob[y.o as int] as int].size == y.n,
    ensures fr_ok(v2, ns, q, a2, f),
{
    hide(ptr_rep);
    hide(pk_ok);
    hide(pk_to);
    assert forall|i: int| 0 <= i < f.locs.len() implies loc_ok(v2, ns, q, #[trigger] a2.locs@[i], f.locs[i]) by {
        assert(loc_ok(v, ns, q, a.locs@[i], f.locs[i]));
        assert(lk_to(y, a.locs@[i], a2.locs@[i]));
        if let LK::Priv(j) = a.locs@[i] { if j != y.o { assert(v2.ob[less(j, y.o) as int] == v.ob[j as int]); } }
    }
    if !a.out {
        if let (Some(d), Some(e), Some(d2)) = (a.dest, f.dest, a2.dest) {
            lemma_pk_see(ns, y, q, v, v2, d.p, d2.p, e.p);
            if let (Some(m), Some(w), Some(m2)) = (d.meta, e.meta, d2.meta) { lemma_pk_see(ns, y, q, v, v2, m, m2, w); }
        }
    }
}

proof fn lemma_obs_see(ns: Seq<Node>, y: Sp, q: Rho, v: Vw, v2: Vw, st: SSt, st2: SSt)
    requires put_at(ns, y, q, v, v2), obs_ok(v, ns, q, st.obs@), st_to(ns, y, st, st2),
    ensures obs_ok(v2, ns, q, st2.obs@),
{
    hide(cks_ok);
    hide(cks_to);
    reveal(st_to);
    assert forall|i: int| 0 <= i < v2.ob.len() implies #[trigger] v2.ob[i] == v.ob[up(i, y.o as int)] by {}
    assert forall|i: int| 0 <= i < st2.obs@.len() implies private(v2.mem, v2.l, #[trigger] v2.ob[i]) && (st2.obs@[i].live ==> v2.mem.objs[v2.ob[i] as int].live) && v2.mem.objs[v2.ob[i] as int].align == st2.obs@[i].al
        && (st2.obs@[i].live ==> cks_ok(v2, ns, q, st2.obs@[i].cs@, v2.mem.objs[v2.ob[i] as int].bytes)) && lies(sp0(q), v2.mem.objs[v2.ob[i] as int], st2.obs@[i].pos) by {
        let j = up(i, y.o as int);
        assert(ob_to(ns, y, st.obs@[j], st2.obs@[i]));
        assert(private(v.mem, v.l, v.ob[j]));
        assert(v.ob[j] != v.ob[y.o as int]);
        assert(lies(sp0(q), v.mem.objs[v.ob[j] as int], st.obs@[j].pos));
        if st2.obs@[i].live { lemma_cks_see(ns, y, q, v, v2, st.obs@[j].cs@, st2.obs@[i].cs@, v.mem.objs[v.ob[j] as int].bytes); }
    }
}

proof fn lemma_mark_see(ns: Seq<Node>, y: Sp, v: Vw, v2: Vw, st: SSt, st2: SSt, stk: Seq<EFr>, lo: nat)
    requires mark_ok(v, st, stk, lo), st_to(ns, y, st, st2), v.ob.len() == st.obs@.len(), y.o < v.ob.len(), v2.ob == v.ob.remove(y.o as int),
    ensures mark_ok(v2, st2, stk, lo),
{
    reveal(st_to);
    let (o, o2) = (st.mark.1 as int, st2.mark.1 as int);
    if o2 < v2.ob.len() {
        assert(o < v.ob.len() && v2.ob[o2] == v.ob[o]);
        assert forall|i: int| 0 <= i < v2.ob.len() implies #[trigger] v2.ob[i] == v.ob[up(i, y.o as int)] by {}
    }
}

/// The new object seen is one that the piece may show.
proof fn lemma_calm_aside(ns: Seq<Node>, y: Sp, b: Bk, v: Vw)
    requires calm(b, v), y.o < v.ob.len(), put_at(ns, y, b.q, v, vw_see(ns, y, b, v)), v.mem.objs[v.ob[y.o as int] as int].wr,
    ensures calm(b, vw_see(ns, y, b, v)),
{
    let (v2, k) = (vw_see(ns, y, b, v), v.ob[y.o as int]);
    assert forall|j: nat| j < b.mem0.objs.len() implies same_place(#[trigger] b.mem0.objs[j as int], (b.l0.at)(j), v2.mem.objs[j as int], (v2.l.at)(j)) by {
        assert(same_place(b.mem0.objs[j as int], (b.l0.at)(j), v.mem.objs[j as int], (v.l.at)(j)));
    }
    assert forall|j: nat| #[trigger] b.rest.contains(j) implies j < b.mem0.objs.len() && v2.mem.objs[j as int] == b.mem0.objs[j as int] && private(v2.mem, v2.l, j) && !v2.ob.contains(j) by {
        assert(!v.ob.contains(j) && v.ob.contains(k));
        if v2.ob.contains(j) { let i = choose|i: int| 0 <= i < v2.ob.len() && v2.ob[i] == j; assert(v.ob[up(i, y.o as int)] == j); }
    }
    assert forall|i: int| 0 <= i < v2.ob.len() implies #[trigger] v2.ob[i] >= b.since by { assert(v2.ob[i] == v.ob[up(i, y.o as int)]); }
    assert(owned(v2)) by {
        assert forall|i: int| 0 <= i < v2.ob.len() implies (#[trigger] v2.ob[i]) < v2.mem.objs.len() && v2.mem.objs[v2.ob[i] as int].kind is Stack by { crate::ef_place::lemma_owned_in(v, up(i, y.o as int)); }
        crate::ef_place::lemma_owned(v, v2);
    }
    assert forall|j: nat| #[trigger] seen(v2.mem, v2.l, j) implies (j >= b.since && v2.mem.objs[j as int].wr) || seen(b.mem0, b.l0, j) by { if j != k { assert(seen(v.mem, v.l, j)); } }
}

/// What stays of the rest.
proof fn lemma_calm_see(t: Tab, we: We, f: nat, ns: Seq<Node>, y: Sp, cs: Seq<Ck>, st: SSt, st2: SSt, b: Bk, v: Vw, p: Pt)
    requires
        sight(t, we, f, ns, y, cs, st, st2, b, v, p), put_at(ns, y, b.q, v, vw_see(ns, y, b, v)), y.o < v.ob.len(), hale(v.mem.objs[v.ob[y.o as int] as int]), v.mem.objs[v.ob[y.o as int] as int].kind is Stack,
        v.mem.objs[v.ob[y.o as int] as int].size == y.n,
    ensures calm(b, vw_see(ns, y, b, v)), reach(b, vw_see(ns, y, b, v)), settled(b.f, vw_see(ns, y, b, v), p.ch, p.c), kept(ns, st2, b),
{
    hide(st_ok);
    hide(lmem);
    hide(holds);
    hide(told);
    let (v2, k, a) = (vw_see(ns, y, b, v), v.ob[y.o as int], val(ns, b.q, y.x));
    lemma_aside(t, we, f, ns, y, cs, st, st2, b, v, p);
    assert(p.c.mem == v.mem) by { reveal(st_ok); }
    lemma_calm_aside(ns, y, b, v);
    assert(reach(b, v2)) by {
        assert forall|j: nat, x: u64| #[trigger] on_obj(v2.mem, v2.l, j, x) implies b.q.may.contains((x, false)) && b.q.lv.contains(x) && (v2.mem.objs[j as int].wr ==> b.q.may.contains((x, true))) && (b.lent.contains(x) ==> j >= b.since && b.sees) by {
            if j != k { assert(on_obj(v.mem, v.l, j, x)); } else { assert(b.s0.mem.dom().contains(x)); }
        }
        assert forall|j: nat, c: nat, x: u64| #[trigger] on_copy(v2.kn, v2.mem, j, c, x) implies b.q.may.contains((x, false)) && b.q.lv.contains(x) && !b.lent.contains(x) by { assert(on_copy(v.kn, v.mem, j, c, x)); }
    }
    assert forall|j: nat| #[trigger] is_block(v2.mem, v2.l, j) == is_block(v.mem, v.l, j) by {}
    crate::ef_frame::thm_laid(v.mem, v.l, b.f, locs_of(p.c.stk), v2.mem, v2.l);
    if b.l0.heap {
        assert forall|x: u64| #[trigger] crate::alloc_rep::own(b.s0, b.kn.recs, x as int) implies lmem(ns, b.q, st2.log@)[x] == b.s0.mem[x] by { if a <= x < a + y.n { assert(b.s0.mem.dom().contains(x)); } }
    }
}

/// The object is a live local of the size that its chunks have.
proof fn lemma_put_at(t: Tab, we: We, f: nat, ns: Seq<Node>, y: Sp, cs: Seq<Ck>, st: SSt, st2: SSt, b: Bk, v: Vw, p: Pt)
    requires sight(t, we, f, ns, y, cs, st, st2, b, v, p),
    ensures
        y.o < v.ob.len() && v.ob.len() == st.obs@.len() && st.obs@[y.o as int].live && put_at(ns, y, b.q, v, vw_see(ns, y, b, v)), v.mem.objs[v.ob[y.o as int] as int].kind is Stack, hale(v.mem.objs[v.ob[y.o as int] as int]),
        v.mem.objs[v.ob[y.o as int] as int].size == y.n, v.mem.objs[v.ob[y.o as int] as int].live,
{
    hide(mem_rep);
    hide(fr_ok);
    hide(mark_ok);
    let (q, k) = (b.q, v.ob[y.o as int]);
    assert(y.o < st.obs@.len() && st.obs@[y.o as int].live) by { reveal(place_ok); }
    assert(obs_ok(v, ns, q, st.obs@));
    assert(private(v.mem, v.l, k));
    let o = v.mem.objs[k as int];
    crate::ef_place::lemma_owned_in(v, y.o as int);
    assert(hale(o)) by { reveal(crate::ef_frame::firm); }
    lemma_len_same(ns, y, st.obs@[y.o as int].cs@, cs);
    lemma_total(v, ns, q, st.obs@[y.o as int].cs@, o.bytes);
    assert(bare_ok(ns, t.funs[f as int], y, st)) by { reveal(place_ok); }
    lemma_site(t, we, f, ns, y, st, b);
}

/// MIR is in the second state.
proof fn lemma_st_see(t: Tab, we: We, f: nat, ns: Seq<Node>, y: Sp, cs: Seq<Ck>, st: SSt, st2: SSt, b: Bk, v: Vw, p: Pt)
    requires
        sight(t, we, f, ns, y, cs, st, st2, b, v, p), v.ob.len() == st.obs@.len(), y.o < v.ob.len(), put_at(ns, y, b.q, v, vw_see(ns, y, b, v)), v.mem.objs[v.ob[y.o as int] as int].kind is Stack,
        v.mem.objs[v.ob[y.o as int] as int].size == y.n, v.mem.objs[v.ob[y.o as int] as int].live, mem_rep(v.kn, v.mem, vw_see(ns, y, b, v).l, vs(ns, b, v, st2)),
    ensures st_ok(cx_of(b, vw_see(ns, y, b, v)), ns, b.q, st2, p.c),
{
    hide(mem_rep);
    hide(fr_ok);
    hide(put_at);
    hide(lmem);
    hide(mark_ok);
    let (q, v2) = (b.q, vw_see(ns, y, b, v));
    assert(st_ok(cx_of(b, v), ns, q, st, p.c));
    assert(st2.frs@.len() == st.frs@.len()) by { reveal(st_to); }
    lemma_obs_see(ns, y, q, v, v2, st, st2);
    lemma_mark_see(ns, y, v, v2, st, st2, p.c.stk, b.low.len());
    assert forall|i: int| 0 <= i < st2.frs@.len() implies fr_ok(v2, ns, q, #[trigger] st2.frs@[i], p.c.stk[b.low.len() + i]) by {
        assert(fr_to(ns, y, st.frs@[i], st2.frs@[i])) by { reveal(st_to); }
        assert(fr_ok(v, ns, q, st.frs@[i], p.c.stk[b.low.len() + i]));
        lemma_fr_see(ns, y, q, v, v2, st.frs@[i], st2.frs@[i], p.c.stk[b.low.len() + i]);
    }
}

/// What was told.
proof fn lemma_nu_see(t: Tab, we: We, f: nat, ns: Seq<Node>, y: Sp, cs: Seq<Ck>, st: SSt, st2: SSt, b: Bk, v: Vw, p: Pt)
    requires sight(t, we, f, ns, y, cs, st, st2, b, v, p), v.ob.len() == st.obs@.len(), y.o < v.ob.len(), st.obs@[y.o as int].live,
    ensures told(vw_see(ns, y, b, v), p.ch.nu, lmem(ns, b.q, st2.log@)), told_own(vw_see(ns, y, b, v), p.ch.nu, ns, b.q, st2.obs@),
{
    hide(mem_rep);
    hide(told);
    hide(lmem);
    hide(cks_ok);
    let (q, v2, nu) = (b.q, vw_see(ns, y, b, v), p.ch.nu);
    lemma_aside(t, we, f, ns, y, cs, st, st2, b, v, p);
    crate::ef_told::lemma_told_aside(v.kn, v, vs(ns, b, v, st), vs(ns, b, v, st2), nu);
    lemma_pls(t, we, f, ns, y, st, st2, b);
    assert(obs_ok(v, ns, q, st.obs@));
    lemma_told_see(ns, y, q, v, st, cs, spots_of(q, st2.obs@), nu, lmem(ns, q, st2.log@));
    lemma_own_see(ns, y, q, v, v2, st, st2, nu);
}

/// **The pair is the second description's too.**
pub proof fn thm_sight(t: Tab, we: We, f: nat, ns: Seq<Node>, y: Sp, cs: Seq<Ck>, st: SSt, st2: SSt, b: Bk, v: Vw, p: Pt)
    requires sight(t, we, f, ns, y, cs, st, st2, b, v, p),
    ensures mir_ok(ns, st2, b, vw_see(ns, y, b, v), p),
{
    lemma_put_at(t, we, f, ns, y, cs, st, st2, b, v, p);
    lemma_mem_see(t, we, f, ns, y, cs, st, st2, b, v, p);
    lemma_st_see(t, we, f, ns, y, cs, st, st2, b, v, p);
    lemma_nu_see(t, we, f, ns, y, cs, st, st2, b, v, p);
    lemma_calm_see(t, we, f, ns, y, cs, st, st2, b, v, p);
}

/// The chunks have as many bytes as before.
pub proof fn lemma_len_same(ns: Seq<Node>, y: Sp, cs: Seq<Ck>, cs2: Seq<Ck>)
    requires cks_to(ns, y, cs, cs2),
    ensures total(cs2) == total(cs),
    decreases cs.len(),
{
    if cs.len() > 0 {
        assert(ck_to(ns, y, cs[0], cs2[0]));
        assert forall|i: int| 0 <= i < cs.len() - 1 implies ck_to(ns, y, cs.drop_first()[i], #[trigger] cs2.drop_first()[i]) by { assert(ck_to(ns, y, cs[i + 1], cs2[i + 1])); }
        lemma_len_same(ns, y, cs.drop_first(), cs2.drop_first());
    }
}

} // verus!

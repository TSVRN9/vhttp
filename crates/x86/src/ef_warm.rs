//! **Where the allocator gets set up** (docs/x86/calls.md §2.1, E0). The run begins without a heap: the records are an object of MIR that both sides see, and `rt::alloc::init` fills them. From
//! the return of `init` on the machine's heap is the allocator's, and MIR's blocks are its (`Lie::heap`); the records are the allocator's own and MIR has no way to them. So the simulation
//! has two relations, one on each side of a cut, and this file leads from the first to the second.
//!
//! That the records make a heap there is what `init` ensures (`rt_call::makes_heap`), a claim about MIR: `raw` names the configurations at the cut where it fails, and that no run of MIR comes to
//! one is a hypothesis of the simulation beside `ef_tame::main_tame`.
#[cfg(verus_keep_ghost)]
use crate::abi_val::{mem_rd, rd_le};
#[cfg(verus_keep_ghost)]
use crate::alloc_rep::{cls_rep, heap_ok, in_stk, own, rec_w, rw_range, stk_len, view, word};
use crate::ef_act::*;
use crate::ef_cut::*;
#[cfg(verus_keep_ghost)]
use crate::ef_frame::{is_local, laid, locs_of};
use crate::ef_go::*;
use crate::ef_sim::*;
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::whole_objs;
#[cfg(verus_keep_ghost)]
use crate::ef_mem::private;
#[cfg(verus_keep_ghost)]
use crate::ef_ours::{lemma_loose_wr, lemma_ours_is, ours};
#[cfg(verus_keep_ghost)]
use crate::ef_place::{lemma_wrap_id, owned};
use crate::ef_seg::*;
use crate::ef_state::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{byte_rep, bytes_rep, frozen, is_block, loose, mem_rep, obj_rep, ptr_at, ptr_rep, seen, word_at};
use crate::eff_abi::{Known, Lie};
#[cfg(verus_keep_ghost)]
use crate::rt_call::makes_heap;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, wrap};
#[cfg(verus_keep_ghost)]
use crate::abi_pass::byte_of;
#[cfg(verus_keep_ghost)]
use crate::tv_glue::put;
#[cfg(verus_keep_ghost)]
use crate::tv_mem::*;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::Prov;
use ctmir::sem_eff::{Cfg, EFr, Mem, OKind, Obj, AB, PV};
#[cfg(verus_keep_ghost)]
use heap::setup::{fresh_v, rw};
#[cfg(verus_keep_ghost)]
use crate::ef_sim::Side;
#[cfg(verus_keep_ghost)]
use crate::abi::high;
use vstd::prelude::*;

verus! {

// ---- what is asked of MIR ----

pub open spec fn recs_at(recs: u64) -> Set<u64> { Set::range(recs, (recs + 4096) as u64) }

/// What the run may use then: the records, and what the program mapped.
pub open spec fn room_at(recs: u64, mem: Mem) -> Set<u64> { Set::range(0u64, u64::MAX).filter(|x: u64| recs <= x < recs + 4096 || in_maps(mem.maps, x as int)) }

/// The bytes `bs` are the words `w`, and no pointers.
pub open spec fn holds_words(bs: Seq<AB>, w: Seq<u64>) -> bool { w.len() == 512 && bs.len() == 4096 && forall|i: int| 0 <= i < 4096 ==> #[trigger] bs[i] == AB::By(byte_of(w[i / 8], i % 8), None) }

/// **The records, the object `k` that lies at `recs`, make a heap**, whose areas have at most `2^40` bytes each.
pub open spec fn set_up(mem: Mem, k: int, recs: u64) -> bool {
    0 <= k < mem.objs.len() && mem.objs[k].live && exists|w: Seq<u64>| #[trigger] holds_words(mem.objs[k].bytes, w) && makes_heap(w, recs_at(recs), room_at(recs, mem)) && forall|b: int| 0 <= b < 64 ==> (#[trigger] fresh_v(w)[b]).end - fresh_v(w)[b].lo <= 0x100_0000_0000
}

/// No global that is only read has the address of object `k`.
pub open spec fn unnamed(mem: Mem, k: int) -> bool {
    forall|j: nat, i: int| #![trigger mem.objs[j as int].bytes[i]] frozen(mem, j) && 0 <= i < mem.objs[j as int].bytes.len() ==> !(word_at(mem.objs[j as int].bytes, mem.objs[j as int].addr, i) matches Some(p) && p.prov matches Some(Prov::Obj { id, .. }) && id == k)
}

// ---- what is asked of the table ----

pub open spec fn bare_pl(p: SPl) -> bool { p.p is Own && (p.meta matches Some(d) ==> d is Own) }

pub open spec fn bare_fr(f: SFr) -> bool { (forall|i: int| 0 <= i < f.locs@.len() ==> (#[trigger] f.locs@[i]) is Priv) && (f.dest matches Some(p) ==> bare_pl(p)) }

pub open spec fn bare_ob(o: Ob) -> bool { forall|i: int| 0 <= i < o.cs@.len() ==> !((#[trigger] o.cs@[i]).k is Word) }

/// The state names no object that the machine has: every local is private, and no word is said to be an address.
pub open spec fn bare_st(st: SSt) -> bool { (forall|i: int| 0 <= i < st.frs@.len() ==> bare_fr(#[trigger] st.frs@[i])) && (forall|i: int| 0 <= i < st.obs@.len() ==> bare_ob(#[trigger] st.obs@[i])) && st.log@.len() == 0 }

pub open spec fn bare_site(c: Site) -> bool { bare_st(c.st) && c.cans@.len() == 0 && (c.dest matches Some(p) ==> bare_pl(p)) }

/// `funs[f]` is called by none but `funs[g]`, which none calls, and those that wait then name no object that the machine has.
pub open spec fn lone_call(t: Tab, f: nat, g: nat) -> bool { forall|k: int| 0 <= k < t.sites.len() ==> (#[trigger] t.sites[k]).to != g && (t.sites[k].to == f ==> t.sites[k].f == g && bare_site(t.sites[k])) }

/// The cut `c`, where the change is.
pub open spec fn bare_stop(t: Tab, c: Stop, g: nat) -> bool {
    &&& bare_st(c.st) && c.cans@.len() == 0 && c.m.log@.len() == 0 && c.m.x@.len() == 0 && plain(c.a.ns@) && lone_call(t, c.f as nat, g) && c.f != g
}

// ---- the second relation's view of the pair ----

/// The allocator is set up, and MIR has no block yet.
pub open spec fn hot() -> Lie { Lie { at: |k: nat| None, block: |k: nat| None, heap: true } }

pub open spec fn we_up(we: We) -> We { We { heap: true, ..we } }

pub open spec fn v_up(v: Vw) -> Vw { Vw { l: hot(), ..v } }

pub open spec fn b_up(b: Bk, hs: Seq<Hole>, v: Vw) -> Bk {
    let b1 = Bk { l0: hot(), ..b };
    Bk { q: Rho { may: may_next(b1, hs, v_up(v)), lv: lv_next(b1, hs), ..b.q }, ..b1 }
}

// ---- the records in the machine's memory ----

proof fn lemma_word_is(x: u64, y: u64)
    requires forall|j: int| 0 <= j < 8 ==> #[trigger] byte_of(x, j) == byte_of(y, j),
    ensures x == y,
{
    let (f, g) = (|j: int| byte_of(x, j), |j: int| byte_of(y, j));
    lemma_word_rd(x);
    lemma_word_rd(y);
    assert(byte_of(x, 0) == byte_of(y, 0) && byte_of(x, 1) == byte_of(y, 1) && byte_of(x, 2) == byte_of(y, 2) && byte_of(x, 3) == byte_of(y, 3) && byte_of(x, 4) == byte_of(y, 4) && byte_of(x, 5) == byte_of(y, 5)
        && byte_of(x, 6) == byte_of(y, 6) && byte_of(x, 7) == byte_of(y, 7));
    assert(rd_le(f, 0, 8) == rd_le(g, 0, 8)) by { reveal_with_fuel(rd_le, 9); }
}

/// The machine has the words that MIR has.
proof fn lemma_recs_words(kn: Known, mem: Mem, l: Lie, o: Obj, s: MState, w: Seq<u64>)
    requires obj_rep(kn, mem, l, o, kn.recs as nat, s), holds_words(o.bytes, w), kn.recs + 4096 <= u64::MAX,
    ensures forall|b: int, j: int| 0 <= b < 64 && 0 <= j < 8 ==> #[trigger] rec_w(s, kn.recs, b, j) == rw(w, b, j),
{
    let (hp, rd) = (kn.recs, mem_rd(s.mem, kn.recs as int));
    assert forall|b: int, j: int| 0 <= b < 64 && 0 <= j < 8 implies #[trigger] rec_w(s, hp, b, j) == rw(w, b, j) by {
        let a = (hp + 64 * b + 8 * j) as u64;
        let x = le_bytes(s.mem, a, 8) as u64;
        assert forall|i: int| 0 <= i < 8 implies #[trigger] byte_of(x, i) == byte_of(w[8 * b + j], i) by {
            crate::tv_wrote::lemma_le_byte(s.mem, a, 8, i);
            let n = 64 * b + 8 * j + i;
            assert(n / 8 == 8 * b + j && n % 8 == i) by (nonlinear_arith) requires n == 64 * b + 8 * j + i, 0 <= i < 8;
            assert(byte_rep(kn, mem, l, o.bytes, o.addr, n, rd));
            assert(o.bytes[n] == AB::By(byte_of(w[n / 8], n % 8), None));
        }
        lemma_word_is(x, w[8 * b + j]);
    }
}

/// What the allocator may write, and its areas, are bytes of the records or mapped by the program.
proof fn lemma_heap_in(s: MState, hp: u64, w: Seq<u64>, k1: Set<u64>, x: u64)
    requires
        makes_heap(w, recs_at(hp), k1), hp + 4096 <= u64::MAX, forall|y: u64| #[trigger] recs_at(hp).contains(y) ==> k1.contains(y),
        forall|b: int, j: int| 0 <= b < 64 && 0 <= j < 8 ==> #[trigger] rec_w(s, hp, b, j) == rw(w, b, j), forall|y: u64| #[trigger] k1.contains(y) ==> s.mem.dom().contains(y) && s.wr.contains(y),
        own(s, hp, x as int) || areas(s, hp, x as int),
    ensures k1.contains(x),
{
    let s1 = MState { mem: s.mem.restrict(k1), wr: k1, ..s };
    assert forall|b: int, j: int| 0 <= b < 64 && 0 <= j < 8 implies #[trigger] rec_w(s1, hp, b, j) == rw(w, b, j) by {
        let a = (hp + 64 * b + 8 * j) as u64;
        assert(rec_w(s, hp, b, j) == rw(w, b, j));
        assert forall|i: int| 0 <= i < 8 implies s1.mem[#[trigger] wrap(a + i)] == s.mem[wrap(a + i)] by { lemma_wrap_id((a + i) as u64); assert(recs_at(hp).contains(wrap(a + i))); }
        crate::mem_run::lemma_le_same(s.mem, s1.mem, a, 8);
    }
    assert(heap_ok(s1, hp));
    assert(forall|b: int| 0 <= b < 64 ==> #[trigger] cls_rep(s1, hp, b)) by { reveal(heap_ok); }
    if own(s, hp, x as int) {
        if hp <= x < hp + 4096 { assert(recs_at(hp).contains(x)); } else {
            let b = choose|b: int| 0 <= b < 64 && #[trigger] in_stk(s, hp, b, x as int);
            assert(rec_w(s1, hp, b, 1) == rec_w(s, hp, b, 1) && rec_w(s1, hp, b, 3) == rec_w(s, hp, b, 3) && rec_w(s1, hp, b, 5) == rec_w(s, hp, b, 5));
            assert(cls_rep(s1, hp, b) && stk_len(s1, hp, b) == stk_len(s, hp, b));
            assert(rw_range(s1, rec_w(s, hp, b, 1) as int, stk_len(s, hp, b)));
            assert(s1.mem.dom().contains(x));
        }
    } else {
        let b = choose|b: int| 0 <= b < 64 && (#[trigger] view(s, hp)[b]).lo <= x < view(s, hp)[b].end;
        assert(rec_w(s1, hp, b, 3) == rec_w(s, hp, b, 3) && rec_w(s1, hp, b, 5) == rec_w(s, hp, b, 5));
        assert(cls_rep(s1, hp, b));
        assert(rw_range(s1, rec_w(s, hp, b, 5) as int, rec_w(s, hp, b, 3) - rec_w(s, hp, b, 5)));
        assert(s1.mem.dom().contains(x));
    }
}

/// **The machine has the heap that MIR's records make.**
#[verifier::spinoff_prover]
proof fn lemma_heap(kn: Known, mem: Mem, l: Lie, s: MState, k: nat)
    requires mem_rep(kn, mem, l, s), set_up(mem, k as int, kn.recs), seen(mem, l, k), (l.at)(k) == Some(kn.recs as nat), whole_objs(mem), mem.objs[k as int].wr,
    ensures
        heap_ok(s, kn.recs), forall|b: int| 0 <= b < 64 ==> (#[trigger] view(s, kn.recs)[b]).end - view(s, kn.recs)[b].lo <= 0x100_0000_0000,
        forall|x: u64| #[trigger] own(s, kn.recs, x as int) ==> room_at(kn.recs, mem).contains(x), forall|x: u64| #[trigger] areas(s, kn.recs, x as int) ==> room_at(kn.recs, mem).contains(x),
{
    let (hp, o, k1) = (kn.recs, mem.objs[k as int], room_at(kn.recs, mem));
    let w = choose|w: Seq<u64>| #[trigger] holds_words(o.bytes, w) && makes_heap(w, recs_at(hp), k1) && forall|b: int| 0 <= b < 64 ==> (#[trigger] fresh_v(w)[b]).end - fresh_v(w)[b].lo <= 0x100_0000_0000;
    assert(obj_rep(kn, mem, l, o, hp as nat, s) && o.size == 4096);
    lemma_recs_words(kn, mem, l, o, s, w);
    assert forall|x: u64| #[trigger] k1.contains(x) implies s.mem.dom().contains(x) && s.wr.contains(x) by {
        if hp <= x < hp + 4096 {
            lemma_wrap_id(x);
            assert(wrap(hp as u64 + (x - hp)) == x);
            assert(crate::state::mapped(s, hp, 4096) && crate::state::writable(s, hp, 4096));
        } else {
            let j = choose|j: int| 0 <= j < mem.maps.len() && !ctmir::sem_eff_sys::is_err((#[trigger] mem.maps[j]).1) && mem.maps[j].1 <= x < mem.maps[j].1 + ctmir::sem_eff_sys::page_up(mem.maps[j].0);
            let a = mem.maps[j].1 as u64;
            lemma_wrap_id(x);
            assert(wrap(a + (x - a)) == x);
        }
    }
    assert(heap_ok(s, hp) && view(s, hp) == fresh_v(w));
    assert forall|x: u64| #[trigger] own(s, hp, x as int) implies k1.contains(x) by { lemma_heap_in(s, hp, w, k1, x); }
    assert forall|x: u64| #[trigger] areas(s, hp, x as int) implies k1.contains(x) by { lemma_heap_in(s, hp, w, k1, x); }
}

/// The read-only globals stand as they did.
#[verifier::spinoff_prover]
proof fn lemma_mem_up(kn: Known, mem: Mem, l: Lie, s: MState, k: nat)
    requires mem_rep(kn, mem, l, s), heap_ok(s, kn.recs), forall|b: int| 0 <= b < 64 ==> (#[trigger] view(s, kn.recs)[b]).end - view(s, kn.recs)[b].lo <= 0x100_0000_0000, forall|j: nat| #[trigger] seen(mem, l, j) ==> j == k, unnamed(mem, k as int),
    ensures mem_rep(kn, mem, hot(), s),
{
    hide(heap_ok);
    let l2 = hot();
    assert forall|j: nat, a: nat| #[trigger] kn.copy.contains((j, a)) implies obj_rep(kn, mem, l2, mem.objs[j as int], a, s) by {
        let (o, rd) = (mem.objs[j as int], mem_rd(s.mem, a as int));
        assert(frozen(mem, j) && obj_rep(kn, mem, l, o, a, s));
        assert forall|i: int| 0 <= i < o.bytes.len() implies #[trigger] byte_rep(kn, mem, l2, o.bytes, o.addr, i, rd) by {
            assert(byte_rep(kn, mem, l, o.bytes, o.addr, i, rd));
            let _ = mem.objs[j as int].bytes[i];
            if let Some(p) = word_at(o.bytes, o.addr, i) { if let Some(Prov::Obj { id, .. }) = p.prov { if !frozen(mem, id) && id < mem.objs.len() && mem.objs[id as int].live && (l.at)(id) is Some { assert(seen(mem, l, id)); } } }
        }
    }
}

// ---- terms say the same ----

/// Every term of `ns` is the same number under both.
pub open spec fn alike(ns: Seq<Node>, q: Rho, q2: Rho) -> bool { q.vars == q2.vars && forall|i: usize| #[trigger] val(ns, q2, i) == val(ns, q, i) }

proof fn lemma_cks_up(v: Vw, ns: Seq<Node>, q: Rho, q2: Rho, cs: Seq<Ck>, bs: Seq<AB>)
    requires alike(ns, q, q2), cks_ok(v, ns, q, cs, bs), forall|i: int| 0 <= i < cs.len() ==> !((#[trigger] cs[i]).k is Word),
    ensures cks_ok(v_up(v), ns, q2, cs, bs),
    decreases cs.len(),
{
    if cs.len() > 0 {
        assert(!(cs[0].k is Word));
        assert(ck_ok(v_up(v), ns, q2, cs[0], bs.take(cs[0].n as int)));
        assert forall|i: int| 0 <= i < cs.len() - 1 implies !((#[trigger] cs.drop_first()[i]).k is Word) by { assert(cs[i + 1] == cs.drop_first()[i]); }
        lemma_cks_up(v, ns, q, q2, cs.drop_first(), bs.skip(cs[0].n as int));
    }
}

proof fn lemma_tells_up(ns: Seq<Node>, q: Rho, q2: Rho, cs: Seq<Ck>, g: Told, o: int)
    requires alike(ns, q, q2), tells(ns, q, cs, g, o),
    ensures tells(ns, q2, cs, g, o),
    decreases cs.len(),
{
    if cs.len() > 0 { lemma_tells_up(ns, q, q2, cs.drop_first(), g, o + cs[0].n); }
}

proof fn lemma_fr_up(v: Vw, ns: Seq<Node>, q: Rho, q2: Rho, a: SFr, f: EFr)
    requires alike(ns, q, q2), fr_ok(v, ns, q, a, f), bare_fr(a),
    ensures fr_ok(v_up(v), ns, q2, a, f),
{
    assert forall|i: int| 0 <= i < f.locs.len() implies loc_ok(v_up(v), ns, q2, #[trigger] a.locs@[i], f.locs[i]) by { assert(loc_ok(v, ns, q, a.locs@[i], f.locs[i])); }
}

proof fn lemma_obs_up(v: Vw, ns: Seq<Node>, q: Rho, q2: Rho, obs: Seq<Ob>)
    requires alike(ns, q, q2), obs_ok(v, ns, q, obs), forall|i: int| 0 <= i < obs.len() ==> bare_ob(#[trigger] obs[i]),
    ensures obs_ok(v_up(v), ns, q2, obs),
{
    hide(cks_ok);
    hide(frozen);
    hide(lies);
    assert forall|i: int| 0 <= i < obs.len() implies private(v.mem, hot(), #[trigger] v.ob[i]) && (obs[i].live ==> cks_ok(v_up(v), ns, q2, obs[i].cs@, v.mem.objs[v.ob[i] as int].bytes)) by {
        assert(private(v.mem, v.l, v.ob[i]));
        assert(bare_ob(obs[i]));
        if obs[i].live { lemma_cks_up(v, ns, q, q2, obs[i].cs@, v.mem.objs[v.ob[i] as int].bytes); }
    }
}

// ---- those that wait ----

proof fn lemma_act_is(t: Tab, a: Act, u: Up)
    requires act_ok(t, a), link(t, a, u),
    ensures a.t < t.sites.len(), site(t, a).to == u.f, u.lo == a.lo + site(t, a).st.frs@.len(),
{
    assert(a.t < t.sites.len()) by { reveal(act_ok); }
    reveal(link);
}

/// There is at most one, and it names no object that the machine has.
proof fn lemma_acts_bare(t: Tab, acts: Seq<Act>, u: Up, g: nat)
    requires chain(t, acts, u), lone_call(t, u.f, g), u.f != g,
    ensures acts.len() <= 1, acts.len() == 1 ==> bare_site(site(t, acts[0])) && acts[0].lo == 0 && u.lo == site(t, acts[0]).st.frs@.len(), acts.len() == 0 ==> u.lo == 0,
{
    reveal(chain);
    reveal(rooted);
    let n = acts.len() as int;
    if n == 0 { assert(above(t, acts, u, -1) == u); } else {
        let a = acts[n - 1];
        assert(act_ok(t, acts[n - 1]));
        assert(link(t, acts[n - 1], above(t, acts, u, n - 1)));
        assert(above(t, acts, u, n - 1) == u);
        lemma_act_is(t, a, u);
        let _ = t.sites[a.t as int];
        if n > 1 {
            let c = acts[n - 2];
            assert(act_ok(t, acts[n - 2]));
            assert(link(t, acts[n - 2], above(t, acts, u, n - 2)));
            assert(above(t, acts, u, n - 2) == up_of(t, a));
            lemma_act_is(t, c, up_of(t, a));
            let _ = t.sites[c.t as int];
            assert(false);
        }
        assert(above(t, acts, u, -1) == up_of(t, acts[0]));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_waits_up(t: Tab, acts: Seq<Act>, u: Up, kn: Known, mem: Mem, l: Lie, stk: Seq<EFr>, mm: Map<u64, u8>)
    requires waits(t, acts, u, kn, mem, l, stk, mm), acts.len() <= 1, acts.len() == 1 ==> bare_site(site(t, acts[0])),
    ensures waits(t, acts, u, kn, mem, hot(), stk, mm),
{
    reveal(waits);
    assert forall|i: int| 0 <= i < acts.len() implies ({
        let a = #[trigger] acts[i];
        act_mem(t, a, mm) && act_mir(t, a, kn, mem, hot(), stk) && act_clear(t, a, mem, hot()) && act_dest(t, a, kn, mem, hot(), back_of(stk, above(t, acts, u, i).lo))
    }) by {
        let a = acts[i];
        let (c, v, q) = (site(t, a), vw(kn, mem, l, a), q_of(a.vs));
        assert(act_mem(t, a, mm) && act_mir(t, a, kn, mem, l, stk) && act_dest(t, a, kn, mem, l, back_of(stk, above(t, acts, u, i).lo)));
        assert(act_clear(t, a, mem, hot())) by { reveal(act_clear); }
        assert(act_mir(t, a, kn, mem, hot(), stk)) by {
            reveal(act_mir);
            assert(v_up(v) == vw(kn, mem, hot(), a));
            lemma_obs_up(v, c.a.ns@, q, q, c.st.obs@);
            assert forall|i: int| 0 <= i < c.st.frs@.len() implies fr_ok(v_up(v), c.a.ns@, q, #[trigger] c.st.frs@[i], stk[a.lo + i]) by { assert(bare_fr(c.st.frs@[i])); lemma_fr_up(v, c.a.ns@, q, q, c.st.frs@[i], stk[a.lo + i]); }
            assert(owned(v_up(v))) by { reveal(owned); }
        }
    }
}

// ---- what is seen before ----

/// `k` is a local of the activation `stk[j]`.
proof fn lemma_in_locs(stk: Seq<EFr>, i: int) -> (r: (int, int))
    requires 0 <= i < locs_of(stk).len(),
    ensures 0 <= r.0 < stk.len(), 0 <= r.1 < stk[r.0].locs.len(), stk[r.0].locs[r.1] == locs_of(stk)[i],
    decreases stk.len(),
{
    let n = locs_of(stk.drop_last()).len();
    if i < n { let r = lemma_in_locs(stk.drop_last(), i); assert(stk.drop_last()[r.0] == stk[r.0]); r } else { (stk.len() - 1, i - n) }
}

/// **Before the change the records alone are seen.**
#[verifier::spinoff_prover]
proof fn lemma_just_recs(t: Tab, we: We, c: Stop, acts: Seq<Act>, stk: Seq<EFr>, g: nat, b: Bk, v: Vw, p: Pt, k: nat)
    requires
        mir_ok(c.a.ns@, c.st, b, v, p), bare_st(c.st), starts(t, acts, me(c.f as nat, b), t.funs[c.f as int].hs@, b, stk), lone_call(t, c.f as nat, g), c.f != g, cold(we, v.mem, v.l), !v.l.heap, b.f == we.f, b.mem0 == v.mem, b.l0 == v.l, seen(v.mem, v.l, k),
    ensures k + 1 == we.f,
{
    hide(mem_rep);
    hide(told);
    hide(reach);
    hide(calm);
    reveal(cold);
    let u = me(c.f as nat, b);
    lemma_acts_bare(t, acts, u, g);
    if k >= we.f {
        assert(laid(v.mem, v.l, b.f, locs_of(p.c.stk)));
        assert(!is_block(v.mem, v.l, k));
        assert(v.mem.objs[k as int].live);
        let i = choose|i: int| #[trigger] is_local(v.mem, b.f, locs_of(p.c.stk), k, i);
        let (j, x) = lemma_in_locs(p.c.stk, i);
        let lo = b.low.len() as int;
        if j >= lo {
            let f = c.st.frs@[j - lo];
            assert(fr_ok(v, c.a.ns@, b.q, f, p.c.stk[lo + (j - lo)]));
            assert(bare_fr(f));
            assert(loc_ok(v, c.a.ns@, b.q, f.locs@[x], p.c.stk[j].locs[x]));
            assert(bare_fr(f) && f.locs@[x] is Priv);
            let ob = f.locs@[x]->Priv_0;
            assert(private(v.mem, v.l, v.ob[ob as int]));
        } else {
            let a = acts[0];
            let (s, w) = (site(t, a), vw(b.kn, v.mem, v.l, a));
            assert(act_mir(t, a, b.kn, v.mem, v.l, stk)) by { reveal(waits); }
            reveal(act_mir);
            let f = s.st.frs@[j];
            assert(p.c.stk.take(lo)[j] == p.c.stk[j] && stk.take(lo)[j] == stk[j]);
            assert(fr_ok(w, s.a.ns@, q_of(a.vs), f, stk[a.lo + j]));
            assert(bare_fr(f));
            assert(loc_ok(w, s.a.ns@, q_of(a.vs), f.locs@[x], stk[j].locs[x]));
            assert(bare_fr(f) && f.locs@[x] is Priv);
            let ob = f.locs@[x]->Priv_0;
            assert(private(w.mem, w.l, w.ob[ob as int]));
        }
    }
}

// ---- the change ----

/// What the proofs below share.
spec fn changes(t: Tab, we: We, w: Side, c: Stop, g: nat, b: Bk, v: Vw, p: Pt) -> bool {
    &&& at(t, we, w, c, b, v, p) && b.mem0 == v.mem && b.l0 == v.l && !we.heap && bare_stop(t, c, g)
    &&& mem_rep(v.kn, v.mem, hot(), b.s0) && heap_ok(b.s0, we.kn.recs) && forall|x: u64| #[trigger] on_stack(we, x) ==> !own(b.s0, we.kn.recs, x as int) && !areas(b.s0, we.kn.recs, x as int)
}

/// What may be reached might be reached.
#[verifier::spinoff_prover]
proof fn lemma_may_up(t: Tab, we: We, w: Side, c: Stop, g: nat, b: Bk, v: Vw, p: Pt)
    requires changes(t, we, w, c, g, b, v, p),
    ensures ({
        let (hs, b2) = (t.funs[c.f as int].hs@, b_up(b, t.funs[c.f as int].hs@, v));
        &&& forall|x: u64, w: bool| #[trigger] b2.q.may.contains((x, w)) ==> b.q.may.contains((x, w))
        &&& may_has(b2, hs) && may_is(b2.q.may, hs, b2.lay, b2.kn, b2.mem0, b2.l0, b2.lent) && lv_in(b2, hs) && lv_has(b2) && reach(b2, v_up(v))
        &&& pin(b2.q, b2.lay, b2.s0)
    }),
{
    let (hs, b2) = (t.funs[c.f as int].hs@, b_up(b, t.funs[c.f as int].hs@, v));
    assert(footing(t, we, c.f as nat, b)) by { reveal(begun); }
    assert(reach(b, v) && pin(b.q, b.lay, b.s0) && v.kn == b.kn) by { reveal(pinned); }
    assert forall|x: u64, w: bool| #[trigger] b2.q.may.contains((x, w)) implies b.q.may.contains((x, w)) by {
        if b.lent.contains(x) || in_hole(hs, b.lay, x) {} else if !w && free(b, x) {} else {
            assert(forall|k: nat| !#[trigger] on_obj(v.mem, hot(), k, x));
            let (k, a) = choose|k: nat, a: nat| #[trigger] on_copy(v.kn, v.mem, k, a, x);
            assert(on_copy(v.kn, v.mem, k, a, x));
        }
    }
    assert forall|k: nat, a: nat, x: u64| #[trigger] on_copy(v.kn, v.mem, k, a, x) implies b2.q.may.contains((x, false)) && b2.q.lv.contains(x) && !b.lent.contains(x) by {
        assert(v.kn.copy.contains((k, a)));
        lemma_wrap_id(x);
        assert(wrap(a + (x - a)) == x);
        assert(!b.s0.wr.contains(x));
        lemma_ours_is(b.kn, true, b.s0, x);
        if loose(b.s0, b.kn.recs, x as int) { lemma_loose_wr(b.s0, b.kn.recs, x); }
        assert(ours(b2.kn, b2.l0.heap, b2.s0.mem, x));
    }
    assert(may_ok(b2.q.may, b2.lay, b2.s0)) by {
        assert forall|x: u64, w: bool| #[trigger] b2.q.may.contains((x, w)) implies b2.s0.mem.dom().contains(x) && b2.q.may.contains((x, false)) && (w ==> b2.s0.wr.contains(x) && !(b2.lay.rsp <= x < high(b2.lay))) by { assert(b.q.may.contains((x, w))); }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_foot_up(t: Tab, we: We, w: Side, c: Stop, g: nat, b: Bk, v: Vw, p: Pt)
    requires changes(t, we, w, c, g, b, v, p),
    ensures footing(t, we_up(we), c.f as nat, b_up(b, t.funs[c.f as int].hs@, v)),
{
    hide(mem_rep);
    hide(heap_ok);
    hide(crate::elf::loaded);
    let f = c.f as nat;
    let b2 = b_up(b, t.funs[c.f as int].hs@, v);
    assert(footing(t, we, f, b)) by { reveal(begun); }
    lemma_may_up(t, we, w, c, g, b, v, p);
    assert(stands(t, we_up(we), f, b2.lay, b2.q.vars, b2.lent, b2.since, times(b2.low, t.funs[f as int].inst as nat))) by { reveal(stands); }
    assert(texts(t, b2)) by { assert forall|j: int| 0 <= j < t.funs.len() implies #[trigger] text(t, b2, j) by { assert(text(t, b, j)); } }
    assert(all_words(t, we_up(we))) by { reveal(all_words); }
    assert(deep(we_up(we), b2));
    assert forall|x: u64| #[trigger] on_stack(we_up(we), x) implies !own(b2.s0, b2.kn.recs, x as int) && !areas(b2.s0, b2.kn.recs, x as int) by { assert(on_stack(we, x)); }
    assert forall|x: u64| we.floor <= x < we.top implies #[trigger] b2.s0.wr.contains(x) && b2.s0.mem.dom().contains(x) by { assert(b.s0.wr.contains(x)); }
    assert forall|i: int, x: int| 0 <= i < b2.low.len() && 0 <= x < b2.low[i].locs.len() implies #[trigger] b2.low[i].locs[x] < b2.since by { assert(b.low[i].locs[x] < b.since); }
}

#[verifier::spinoff_prover]
proof fn lemma_begun_up(t: Tab, we: We, w: Side, c: Stop, g: nat, b: Bk, v: Vw, p: Pt)
    requires changes(t, we, w, c, g, b, v, p),
    ensures begun(t, we_up(we), c.f as nat, b_up(b, t.funs[c.f as int].hs@, v)),
{
    hide(footing);
    let (f, hs) = (c.f as nat, t.funs[c.f as int].hs@);
    let b2 = b_up(b, hs, v);
    lemma_foot_up(t, we, w, c, g, b, v, p);
    lemma_may_up(t, we, w, c, g, b, v, p);
    let (acts, stk) = choose|acts: Seq<Act>, stk: Seq<EFr>| #[trigger] starts(t, acts, me(f, b), hs, b, stk) && all_stood(t, we, acts);
    assert(starts(t, acts, me(f, b), hs, b, stk) && all_stood(t, we, acts)) by { reveal(begun); }
    let u = me(f, b);
    assert(me(f, b2) == u);
    lemma_acts_bare(t, acts, u, g);
    lemma_waits_up(t, acts, u, b.kn, b.mem0, b.l0, stk, b.s0.mem);
    assert(olds_wait(t, acts, b2.kn, b2.l0.heap, b2.s0.mem)) by { reveal(olds_wait); }
    assert(starts(t, acts, me(f, b2), hs, b2, stk));
    assert(all_stood(t, we_up(we), acts)) by {
        reveal(stands);
        assert forall|i: int| 0 <= i < acts.len() implies #[trigger] stood(t, we_up(we), acts, i) by {
            let a = acts[i];
            assert(stood(t, we, acts, i));
            assert(bare_site(site(t, a)));
            assert(crate::ef_cans::rds_off(t, we_up(we), a)) by { reveal(crate::ef_cans::rds_off); }
            assert(stands(t, we_up(we), site(t, a).f as nat, a.lay, a.vs, a.given, a.from, a.c));
        }
    }
    reveal(begun);
}

#[verifier::spinoff_prover]
proof fn lemma_mac_up(t: Tab, we: We, w: Side, c: Stop, g: nat, b: Bk, v: Vw, p: Pt)
    requires changes(t, we, w, c, g, b, v, p), alike(c.a.ns@, b.q, b_up(b, t.funs[c.f as int].hs@, v).q),
    ensures mac_ok(w, t.funs[c.f as int].g, c.a.ns@, c.m, b_up(b, t.funs[c.f as int].hs@, v), p),
{
    let b2 = b_up(b, t.funs[c.f as int].hs@, v);
    lemma_may_up(t, we, w, c, g, b, v, p);
    assert(b.s0.mem == b.q.mem) by { reveal(begun); }
    assert(holes_ok(c.m.hs@, b2.q.may, b2.lay)) by { assert forall|x: u64| crate::tv_sym::own(b2.lay, x) && #[trigger] b2.q.may.contains((x, false)) implies in_hole(c.m.hs@, b2.lay, x) by { assert(b.q.may.contains((x, false))); } }
    assert(mem_now(c.a.ns@, b2.q, b2.lay, b2.s0, c.m.log@, p.s));
    assert(mrel(c.a.ns@, b2.q, b2.lay, b2.s0, c.m, p.s));
}

#[verifier::spinoff_prover]
proof fn lemma_mir_up(t: Tab, we: We, w: Side, c: Stop, g: nat, b: Bk, v: Vw, p: Pt)
    requires changes(t, we, w, c, g, b, v, p), alike(c.a.ns@, b.q, b_up(b, t.funs[c.f as int].hs@, v).q),
    ensures mir_ok(c.a.ns@, c.st, b_up(b, t.funs[c.f as int].hs@, v), v_up(v), p),
{
    hide(mem_rep);
    hide(heap_ok);
    let (b2, v2, ns, st) = (b_up(b, t.funs[c.f as int].hs@, v), v_up(v), c.a.ns@, c.st);
    lemma_may_up(t, we, w, c, g, b, v, p);
    assert(b.s0.mem == b.q.mem && !v.l.heap) by { reveal(begun); }
    assert(pinned(b2)) by { reveal(pinned); }
    assert(told_own(v2, p.ch.nu, ns, b2.q, st.obs@)) by {
        reveal(told_own);
        assert forall|e: PV, i: int| #![trigger p.ch.nu.contains_key((v2.mem, e)), v2.ob[i]] p.ch.nu.contains_key((v2.mem, e)) && 0 <= i < st.obs@.len() && st.obs@[i].live
            implies (ctmir::sem_eff::target(v2.mem, e, 0) matches Some((id, d)) ==> (id == v2.ob[i] ==> tells(ns, b2.q, st.obs@[i].cs@, mask(v2.mem.objs[id as int].bytes, p.ch.nu[(v2.mem, e)], d, spots_of(b2.q, st.obs@)), 0))) by {
            let _ = v.ob[i];
            if let Some((id, d)) = ctmir::sem_eff::target(v.mem, e, 0) { if id == v.ob[i] { lemma_tells_up(ns, b.q, b2.q, st.obs@[i].cs@, mask(v.mem.objs[id as int].bytes, p.ch.nu[(v.mem, e)], d, spots_of(b.q, st.obs@)), 0); } }
        }
    }
    assert(told(v2, p.ch.nu, b2.q.mem)) by {
        assert forall|e: PV| #[trigger] p.ch.nu.contains_key((v2.mem, e)) implies (ctmir::sem_eff::target(v2.mem, e, 0) matches Some((id, d)) && shows_at(v2, id, d, p.ch.nu[(v2.mem, e)], b2.q.mem)) by { assert(p.ch.nu.contains_key((v.mem, e))); }
    }
    assert(st_ok(cx_of(b2, v2), ns, b2.q, st, p.c)) by {
        assert(st_ok(cx_of(b, v), ns, b.q, st, p.c));
        lemma_obs_up(v, ns, b.q, b2.q, st.obs@);
        assert forall|i: int| 0 <= i < st.frs@.len() implies fr_ok(v2, ns, b2.q, #[trigger] st.frs@[i], p.c.stk[b.low.len() + i]) by { assert(bare_fr(st.frs@[i])); lemma_fr_up(v, ns, b.q, b2.q, st.frs@[i], p.c.stk[b.low.len() + i]); }
        assert(virt(cx_of(b2, v2), ns, b2.q, st.log@) == b.s0);
    }
    assert(calm(b2, v2)) by {
        reveal(lows_live);
        reveal(owned);
        assert forall|k: nat| #[trigger] b2.rest.contains(k) implies k < b2.mem0.objs.len() && v2.mem.objs[k as int] == b2.mem0.objs[k as int] && private(v2.mem, v2.l, k) && !v2.ob.contains(k) by { assert(b.rest.contains(k)); }
        assert forall|i: int| 0 <= i < v2.ob.len() implies #[trigger] v2.ob[i] >= b2.since by { assert(v.ob[i] >= b.since); }
    }
    assert(settled(b2.f, v2, p.ch, p.c)) by { assert forall|k: nat| k < v.mem.objs.len() && (#[trigger] v.mem.objs[k as int]).live implies !is_block(v.mem, v.l, k) by { if is_block(v.mem, v.l, k) { assert(v.l.heap); } } }
}

/// **At the cut `c` the second relation takes the pair up**, where MIR's records make a heap.
pub proof fn thm_warm(t: Tab, we: We, w: Side, c: Stop, g: nat, b: Bk, v: Vw, p: Pt)
    requires at(t, we, w, c, b, v, p), b.mem0 == v.mem, b.l0 == v.l, !we.heap, bare_stop(t, c, g), we.f > 0, set_up(p.c.mem, we.f - 1, we.kn.recs), unnamed(p.c.mem, we.f - 1),
    ensures at(t, we_up(we), w, c, b_up(b, t.funs[c.f as int].hs@, v), v_up(v), p),
{
    let (f, ns, k) = (c.f as nat, c.a.ns@, (we.f - 1) as nat);
    let b2 = b_up(b, t.funs[c.f as int].hs@, v);
    assert(footing(t, we, f, b)) by { reveal(begun); }
    assert(p.c.mem == v.mem && v.kn == we.kn && cold(we, v.mem, v.l) && whole_objs(v.mem));
    assert forall|j: nat| #[trigger] seen(v.mem, v.l, j) implies j == k by {
        let (acts, stk) = choose|acts: Seq<Act>, stk: Seq<EFr>| #[trigger] starts(t, acts, me(f, b), t.funs[f as int].hs@, b, stk) && all_stood(t, we, acts);
        assert(starts(t, acts, me(f, b), t.funs[f as int].hs@, b, stk)) by { reveal(begun); }
        lemma_just_recs(t, we, c, acts, stk, g, b, v, p, j);
    }
    assert(seen(v.mem, v.l, k) && (v.l.at)(k) == Some(we.kn.recs as nat) && v.mem.objs[k as int].wr) by { reveal(cold); }
    lemma_heap(we.kn, v.mem, v.l, b.s0, k);
    lemma_mem_up(we.kn, v.mem, v.l, b.s0, k);
    assert forall|x: u64| #[trigger] on_stack(we, x) implies !own(b.s0, we.kn.recs, x as int) && !areas(b.s0, we.kn.recs, x as int) by {
        reveal(cold);
        if room_at(we.kn.recs, v.mem).contains(x) { assert(in_maps(v.mem.maps, x as int)); }
    }
    assert(alike(ns, b.q, b2.q)) by { assert forall|i: usize| #[trigger] val(ns, b2.q, i) == val(ns, b.q, i) by { lemma_plain(ns, b.q, b2.q, i); } }
    lemma_mac_up(t, we, w, c, g, b, v, p);
    lemma_mir_up(t, we, w, c, g, b, v, p);
    lemma_begun_up(t, we, w, c, g, b, v, p);
}

} // verus!

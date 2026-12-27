//! **Arriving at a cut** (docs/x86/calls.md §2.4): a piece ends where the state that it came to is that of a cut, over the cut's variables. What the piece has done to memory is
//! then the memory of the next one: the machine's writes are in it, and MIR's writes to seen objects must be the same ones (`logs`).
#[cfg(verus_keep_ghost)]
use crate::abi::high;
#[cfg(verus_keep_ghost)]
use crate::ef_place::lemma_owned;
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::abi::ctx_of;
use crate::ef_act::*;
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::{lemma_extent, lemma_seen_tight};
#[cfg(verus_keep_ghost)]
use crate::ef_one::lone_below;
#[cfg(verus_keep_ghost)]
use crate::ef_mem::{aside, private, thm_frame};
use crate::ef_seg::*;
use crate::ef_sim::*;
use crate::ef_state::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_wrote::{lemma_own_same, own_kept};
#[cfg(verus_keep_ghost)]
use crate::ef_ours::{lemma_ours_kept, lemma_ours_objs, ours, ours_same};
#[cfg(verus_keep_ghost)]
use crate::eff_abi::full;
use crate::eff_abi::{Known, Lie};
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::elf::loaded;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{cls, extent, is_block, mem_rep, seen, within};
#[cfg(verus_keep_ghost)]
use crate::mem_run::{code_in, lemma_le_same};
use crate::mem_run::Fix;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::{le_bytes, wrap};
#[cfg(verus_keep_ghost)]
use crate::tv_glue::put;
#[cfg(verus_keep_ghost)]
use crate::tv_leak::next_vars;
#[cfg(verus_keep_ghost)]
use crate::tv_mem::*;
#[cfg(verus_keep_ghost)]
use crate::tv_mx::lemma_code;
use crate::tv_sym::*;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::target;
use ctmir::sem_eff::{EFr, Mem, Pl, AB, PV};
#[cfg(verus_keep_ghost)]
use heap::model::theorem_disjoint;
#[cfg(verus_keep_ghost)]
use crate::ef_bare::*;
#[cfg(verus_keep_ghost)]
use crate::ef_bare::all_fixed;
#[cfg(verus_keep_ghost)]
use crate::ef_cans::{now, rds_ok};
#[cfg(verus_keep_ghost)]
use crate::ef_place::owned;
use vstd::prelude::*;

verus! {

/// What is the same for the whole run: the addresses fixed before it, the number of objects MIR begins with, the stack, from `floor` up to `top`, which is past the return address
/// of the first function of the run; the image, where it is loaded (`base`), whether the allocator is set up (`heap`), and where MIR has the globals (`glob`).
pub struct We { pub kn: Known, pub glob: spec_fn(nat) -> nat, pub f: nat, pub floor: u64, pub top: u64, pub img: Image, pub base: u64, pub heap: bool }

/// A place in the code of `funs[f]` where a piece begins, over an arena of its own whose variables past the entry's are `nv` in number. No term of it reads memory. `cans`: places that may be read.
pub struct Stop { pub f: usize, pub a: Arena, pub facts: Vec<Fact>, pub m: MS, pub st: SSt, pub nv: usize, pub cans: Vec<crate::ef_act::Rd> }

// ---- how a piece begins ----

/// Byte `x` is in an area of the allocator.
pub open spec fn areas(s: MState, hp: u64, x: int) -> bool { exists|c: int| 0 <= c < 64 && (#[trigger] crate::alloc_rep::view(s, hp)[c]).lo <= x < crate::alloc_rep::view(s, hp)[c].end }

/// `may` has the holes of the function's frame and the area lent, to write too; what may be read is just what is free and the holes. `lv` has them if an object may be there.
pub open spec fn may_has(b: Bk, hs: Seq<Hole>) -> bool {
    &&& forall|x: u64| in_hole(hs, b.lay, x) || #[trigger] b.lent.contains(x) ==> b.q.may.contains((x, false)) && b.q.may.contains((x, true)) && (hid(b, x) || b.q.lv.contains(x))
    &&& forall|x: u64| #[trigger] b.q.may.contains((x, false)) <==> free(b, x) || in_hole(hs, b.lay, x)
}

/// What `lv` has, and nothing else: the bytes that are none of the allocator's when the piece begins, and where it may make objects; none of an area that the function does not see.
pub open spec fn lv_in(b: Bk, hs: Seq<Hole>) -> bool { forall|x: u64| #[trigger] b.q.lv.contains(x) ==> !hid(b, x) && (ours(b.kn, b.l0.heap, b.s0.mem, x) || b.lent.contains(x) || in_hole(hs, b.lay, x)) }

pub open spec fn lv_has(b: Bk) -> bool { forall|x: u64| #[trigger] ours(b.kn, b.l0.heap, b.s0.mem, x) && !hid(b, x) ==> b.q.lv.contains(x) }

pub open spec fn on_stack(we: We, x: u64) -> bool { we.floor <= x < we.top }

/// The code of every function is in place, and nothing may write it.
pub open spec fn texts(t: Tab, b: Bk) -> bool { forall|f: int| 0 <= f < t.funs.len() ==> #[trigger] text(t, b, f) }

pub open spec fn text(t: Tab, b: Bk, f: int) -> bool { b.lay.base + t.funs[f].g.sym <= u64::MAX && code_in(fix_of(t, b, f), b.s0.mem, b.s0.wr) }

/// The run, seen from the code of `funs[f]`.
pub open spec fn fix_of(t: Tab, b: Bk, f: int) -> Fix { Fix { at: (b.lay.base + t.funs[f].g.sym) as u64, bs: t.funs[f].g.code@, ..b.z } }

/// Below the end of the frame no object is seen but this activation's own, and those are in the frame, none at the return address.
pub open spec fn deep(we: We, b: Bk) -> bool {
    forall|k: nat, x: u64| #[trigger] on_obj(b.mem0, b.l0, k, x) && we.floor <= x < b.lay.rsp + 8 ==> k >= b.since && b.lay.rsp - b.lay.stk <= x < b.lay.rsp
}

/// The function's entry in the table is right in itself.
pub open spec fn fun_ok(u: Fun) -> bool {
    &&& no_x(u.g.gs@) && u.g.up == 0 && u.g.stk <= u.need && (u.area is None ==> !u.sees) && (u.still ==> u.area is None)
    &&& forall|j: int| 0 <= j < u.hs@.len() ==> (#[trigger] u.hs@[j]).n <= u.hs@[j].off <= u.g.stk
}

/// An activation of `funs[f]`, whatever the memories are: its stack, and the area that it was given, `lent`; `since`: how many objects there were when it was called; `c`: the activations of
/// its instance below it.
#[verifier::opaque]
pub open spec fn stands(t: Tab, we: We, f: nat, lay: Layout, vs: Seq<u64>, lent: ISet<u64>, since: nat, c: nat) -> bool {
    let u = t.funs[f as int];
    &&& f < t.funs.len() && fun_ok(u) && lay.stk == u.g.stk && lay.args.len() == argc(u.g.gs@) && high(lay) <= we.top && we.floor + u.need <= lay.rsp && c < LEVELS && we.floor + down(u, c) <= lay.rsp && lay.rsp + 8 <= we.top && since >= we.f
    &&& we.floor % 8 == 0 && we.top % 8 == 0 && forall|x: u64| #[trigger] lent.contains(x) ==> lay.rsp + 8 <= x < we.top
    &&& u.area matches Some(n) ==> vs[V_GPR + 7] + n <= u64::MAX
    &&& forall|x: u64| #[trigger] lent.contains(x) <==> (u.area matches Some(n) && vs[V_GPR + 7] <= x < vs[V_GPR + 7] + n)
}

/// Those that wait stand so.
pub open spec fn stood(t: Tab, we: We, acts: Seq<Act>, i: int) -> bool { crate::ef_cans::rds_off(t, we, acts[i]) && stands(t, we, site(t, acts[i]).f as nat, acts[i].lay, acts[i].vs, acts[i].given, acts[i].from, acts[i].c) }

pub open spec fn all_stood(t: Tab, we: We, acts: Seq<Act>) -> bool { forall|i: int| 0 <= i < acts.len() ==> #[trigger] stood(t, we, acts, i) }

pub proof fn lemma_below(t: Tab, we: We, acts: Seq<Act>)
    requires all_stood(t, we, acts),
    ensures below(acts, we.top as int),
{
    reveal(stands);
    assert forall|i: int| 0 <= i < acts.len() implies (#[trigger] acts[i]).lay.rsp + 8 <= we.top && forall|x: u64| #[trigger] acts[i].given.contains(x) ==> acts[i].lay.rsp + 8 <= x < we.top by { assert(stood(t, we, acts, i)); }
}

/// The regions of each function are words of the image.
#[verifier::opaque]
pub open spec fn all_words(t: Tab, we: We) -> bool { forall|f: int| 0 <= f < t.funs.len() ==> all_fixed(we.img, (#[trigger] t.funs[f]).g.gs@) }

/// So they are in place wherever the image is.
pub proof fn lemma_at_hand(t: Tab, we: We, f: int, lay: Layout, s: MState)
    requires all_words(t, we), 0 <= f < t.funs.len(), loaded(we.img, lay.base, s), args_in(lay, s), lay.args.len() == argc(t.funs[f].g.gs@),
    ensures rgs_ok(t.funs[f].g.gs@, lay, s), no_x(t.funs[f].g.gs@),
{
    reveal(all_words);
    lemma_words(we.img, t.funs[f].g.gs@, lay, s);
}

/// What of the beginning concerns no activation below.
pub open spec fn footing(t: Tab, we: We, f: nat, b: Bk) -> bool {
    let u = t.funs[f as int];
    &&& f < t.funs.len() && b.kn == we.kn && b.f == we.f && b.floor == we.floor && b.sees == u.sees
    &&& b.s0.mem == b.q.mem && stands(t, we, f, b.lay, b.q.vars, b.lent, b.since, times(b.low, u.inst as nat))
    &&& texts(t, b) && deep(we, b) && we.top == b.z.rsp0 + 8 && loaded(we.img, b.lay.base, b.s0) && b.z.ctx == ctx_of(we.img, b.lay) && b.lay.base == we.base && b.l0.heap == we.heap && lone_below(b.mem0, b.f)
    &&& forall|x: u64| we.floor <= x < we.top ==> #[trigger] b.s0.wr.contains(x) && b.s0.mem.dom().contains(x)
    &&& forall|i: int, x: int| 0 <= i < b.low.len() && 0 <= x < b.low[i].locs.len() ==> #[trigger] b.low[i].locs[x] < b.since
    &&& may_has(b, u.hs@) && lv_in(b, u.hs@) && lv_has(b) && b.q.gs == u.g.gs@ && all_words(t, we)
    &&& mem_rep(b.kn, b.mem0, b.l0, b.s0) && anchored(we.kn, b.mem0, we.glob)
    &&& b.l0.heap ==> forall|x: u64| #[trigger] on_stack(we, x) ==> !crate::alloc_rep::own(b.s0, b.kn.recs, x as int) && !areas(b.s0, b.kn.recs, x as int)
    &&& !we.heap ==> cold(we, b.mem0, b.l0)
}

/// **While the allocator is not set up**: of the objects from before the run only the last, the allocator's records, is seen, and it is where the machine has them; neither they nor what was
/// mapped are on the stack.
#[verifier::opaque]
pub open spec fn cold(we: We, mem: Mem, l: Lie) -> bool {
    &&& forall|k: nat| #[trigger] seen(mem, l, k) && k < we.f ==> k + 1 == we.f
    &&& forall|x: u64| #[trigger] in_maps(mem.maps, x as int) ==> !on_stack(we, x)
    &&& 0 < we.f <= mem.objs.len() && ({ let o = mem.objs[we.f - 1]; o.wr && o.size == 4096 && o.addr == we.kn.recs && (o.live ==> (l.at)((we.f - 1) as nat) == Some(we.kn.recs as nat)) })
    &&& we.kn.recs + 4096 <= u64::MAX && forall|x: u64| we.kn.recs <= x < we.kn.recs + 4096 ==> !#[trigger] on_stack(we, x)
}

/// So it stays.
pub proof fn lemma_cold(we: We, b: Bk, v: Vw)
    requires !b.l0.heap, cold(we, b.mem0, b.l0), calm(b, v), b.since >= we.f, forall|x: u64| we.floor <= x < we.top ==> #[trigger] b.s0.wr.contains(x) && b.s0.mem.dom().contains(x),
    ensures cold(we, v.mem, v.l),
{
    reveal(cold);
    assert forall|x: u64| #[trigger] in_maps(v.mem.maps, x as int) implies !on_stack(we, x) by { if on_stack(we, x) { assert(b.s0.wr.contains(x)); } }
}

pub open spec fn me(f: nat, b: Bk) -> Up { Up { f, lay: b.lay, vs: b.q.vars, lo: b.low.len() } }

/// **How a piece in the code of `funs[f]` began**: the hypothesis `hy` of `ef_seg::seg`.
#[verifier::opaque]
pub open spec fn begun(t: Tab, we: We, f: nat, b: Bk) -> bool {
    footing(t, we, f, b) && exists|acts: Seq<Act>, stk: Seq<EFr>| #[trigger] starts(t, acts, me(f, b), t.funs[f as int].hs@, b, stk) && all_stood(t, we, acts)
}

/// What the running one got on the stack is there.
pub proof fn lemma_args_acts(t: Tab, we: We, acts: Seq<Act>, u: Up, s: MState)
    requires chain(t, acts, u), acts.len() > 0 ==> act_mem(t, acts.last(), s.mem) && stood(t, we, acts, acts.len() - 1), stack_there(we, s), we.floor <= u.lay.rsp,
    ensures args_in(u.lay, s),
{
    reveal(chain);
    if acts.len() == 0 { reveal(rooted); assert(above(t, acts, u, -1) == u); } else {
        let n = acts.len() - 1;
        let a = acts[n];
        assert(act_ok(t, acts[n]));
        assert(link(t, acts[n], above(t, acts, u, n)));
        assert(above(t, acts, u, n) == u);
        assert(a.lay.rsp + 8 <= we.top) by { reveal(stands); }
        assert(u.lay.rsp + 8 == sp_of(t, a)) by { reveal(link); }
        assert forall|x: u64| #[trigger] zone(t, a, x) implies s.mem.dom().contains(x) by { assert(we.floor <= x < we.top); assert(s.wr.contains(x)); }
        lemma_sent(t, a, u, s);
    }
}

/// It is apart from every object that others may see, and is not lent.
pub proof fn lemma_args_lone(t: Tab, acts: Seq<Act>, u: Up, mem: Mem, l: Lie)
    requires chain(t, acts, u), acts.len() > 0 ==> act_clear(t, acts.last(), mem, l),
    ensures forall|k: nat, x: u64| #[trigger] on_obj(mem, l, k, x) ==> !sent(u.lay, x as int), forall|x: u64| sent(u.lay, x as int) ==> !#[trigger] lent_of(t, acts).contains(x),
{
    reveal(chain);
    if acts.len() == 0 { reveal(rooted); assert(above(t, acts, u, -1) == u); } else {
        let n = acts.len() - 1;
        assert(act_ok(t, acts[n]));
        assert(link(t, acts[n], above(t, acts, u, n)));
        lemma_sent_lone(t, acts[n], u, mem, l);
    }
}

pub proof fn lemma_args_begun(t: Tab, we: We, f: nat, b: Bk)
    requires begun(t, we, f, b),
    ensures args_in(b.lay, b.s0), b.lay.args.len() == argc(t.funs[f as int].g.gs@), high(b.lay) <= we.top,
{
    assert(footing(t, we, f, b)) by { reveal(begun); }
    assert(we.floor <= b.lay.rsp && b.lay.args.len() == argc(t.funs[f as int].g.gs@) && high(b.lay) <= we.top) by { reveal(stands); }
    let u = me(f, b);
    let (acts, stk) = choose|acts: Seq<Act>, stk: Seq<EFr>| #[trigger] starts(t, acts, u, t.funs[f as int].hs@, b, stk) && all_stood(t, we, acts);
    assert(starts(t, acts, u, t.funs[f as int].hs@, b, stk) && all_stood(t, we, acts)) by { reveal(begun); }
    if acts.len() > 0 { assert(act_mem(t, acts.last(), b.s0.mem)) by { reveal(waits); } assert(stood(t, we, acts, acts.len() - 1)); }
    lemma_args_acts(t, we, acts, u, b.s0);
}

/// Both speak of the same run.
pub open spec fn one_run(we: We, w: Side) -> bool { we.kn == w.kn && we.glob == w.fx.glob }

pub proof fn lemma_knows(t: Tab, we: We, w: Side, f: nat, b: Bk)
    requires begun(t, we, f, b), one_run(we, w),
    ensures knows(w, b),
{
    reveal(begun);
}

/// What MIR had where `at` says stays there.
pub proof fn lemma_anchored(b: Bk, v: Vw, at: spec_fn(nat) -> nat)
    requires anchored(b.kn, b.mem0, at), calm(b, v),
    ensures anchored(b.kn, v.mem, at),
{
    assert forall|k: nat, a: nat| #[trigger] b.kn.copy.contains((k, a)) implies k < v.mem.objs.len() && v.mem.objs[k as int].addr == at(k) by { let _ = b.mem0.objs[k as int]; }
}

pub proof fn lemma_anchored_older(kn: Known, m1: Mem, m2: Mem, at: spec_fn(nat) -> nat)
    requires anchored(kn, m1, at), crate::ef_older::older(m1, m2),
    ensures anchored(kn, m2, at),
{
    reveal(crate::ef_older::older);
    reveal(crate::ef_older::aged);
    assert forall|k: nat, a: nat| #[trigger] kn.copy.contains((k, a)) implies k < m2.objs.len() && m2.objs[k as int].addr == at(k) by { assert(k < m1.objs.len()); let _ = m1.objs[k as int]; }
}

/// **The pair `p` is at the cut `c`.** After a return MIR may already have made the write of the result that the machine has yet to make (`ef_ret`).
pub open spec fn at(t: Tab, we: We, w: Side, c: Stop, b: Bk, v: Vw, p: Pt) -> bool {
    &&& c.f < t.funs.len() && b.q.vars.len() == V_CUT + c.nv
    &&& mac_ok(w, t.funs[c.f as int].g, c.a.ns@, c.m, b, p) && mir_ok(c.a.ns@, c.st, b, v, p) && facts_ok(c.a.ns@, b.q, c.facts@)
    &&& begun(t, we, c.f as nat, b) && rds_ok(c.a.ns@, b.q, c.cans@, b.q) && b.s0.mem == p.s.mem
}

// ---- terms that read no memory ----

pub open spec fn plain(ns: Seq<Node>) -> bool { forall|i: int| 0 <= i < ns.len() ==> !((#[trigger] ns[i]) is Load) && !(ns[i] is Can) && !(ns[i] is Live) }

pub proof fn lemma_plain(ns: Seq<Node>, q: Rho, q2: Rho, i: usize)
    requires plain(ns), q.vars == q2.vars,
    ensures val(ns, q, i) == val(ns, q2, i),
    decreases i,
{
    if i < ns.len() {
        match ns[i as int] {
            Node::Bin(_, x, y) => { if x < i && y < i { lemma_plain(ns, q, q2, x); lemma_plain(ns, q, q2, y); } },
            Node::Low(_, x) => { if x < i { lemma_plain(ns, q, q2, x); } },
            _ => {},
        }
    }
}

// ---- the state of a cut ----

/// The machine's state `m` under `q` is the cut's under `q2`.
pub open spec fn m_same(cs: Seq<Node>, q2: Rho, c: MS, ns: Seq<Node>, q: Rho, m: MS) -> bool {
    &&& c.pc == m.pc && c.fl == (SFl { cf: None, zf: None, sf: None, of: None, lt: None }) && c.x@.len() == 0 && c.hs@ == m.hs@
    &&& c.g@.len() == 16 && m.g@.len() == 16 && forall|r: int| 0 <= r < 16 ==> val(cs, q2, #[trigger] c.g@[r]) == val(ns, q, m.g@[r])
    &&& forall|k: int| 0 <= k < c.stk@.len() ==> #[trigger] slot_same(cs, q2, c.stk@[k], ns, q, m.stk@)
}

pub open spec fn slot_same(cs: Seq<Node>, q2: Rho, k: Slot, ns: Seq<Node>, q: Rho, stk: Seq<Slot>) -> bool {
    exists|j: int| 0 <= j < stk.len() && (#[trigger] stk[j]).off == k.off && stk[j].n == k.n && val(ns, q, stk[j].t) == val(cs, q2, k.t)
}

/// Private object `i` of the cut is object `ps[i]` of the node.
pub open spec fn ob_to(ps: Seq<usize>, i: usize, j: usize) -> bool { i < ps.len() && ps[i as int] == j }

pub open spec fn pk_same(cs: Seq<Node>, q2: Rho, c: PK, ns: Seq<Node>, q: Rho, k: PK, ps: Seq<usize>) -> bool {
    match (c, k) {
        (PK::Word(x), PK::Word(y)) => val(cs, q2, x) == val(ns, q, y),
        (PK::Own { ob: i, off: x }, PK::Own { ob: j, off: y }) => ob_to(ps, i, j) && val(cs, q2, x) == val(ns, q, y),
        _ => false,
    }
}

pub open spec fn pl_same(cs: Seq<Node>, q2: Rho, c: SPl, ns: Seq<Node>, q: Rho, k: SPl, ps: Seq<usize>) -> bool {
    &&& pk_same(cs, q2, c.p, ns, q, k.p, ps) && c.ty == k.ty && c.var == k.var
    &&& match (c.meta, k.meta) { (Some(x), Some(y)) => pk_same(cs, q2, x, ns, q, y, ps), (None, None) => true, _ => false }
}

pub open spec fn to_same(cs: Seq<Node>, q2: Rho, c: Option<SPl>, ns: Seq<Node>, q: Rho, k: Option<SPl>, ps: Seq<usize>) -> bool {
    match (c, k) { (Some(x), Some(y)) => pl_same(cs, q2, x, ns, q, y, ps), (None, None) => true, _ => false }
}

pub open spec fn lk_same(cs: Seq<Node>, q2: Rho, c: LK, ns: Seq<Node>, q: Rho, k: LK, ps: Seq<usize>) -> bool {
    match (c, k) { (LK::Pub(x, n, h), LK::Pub(y, m, j)) => (if h { n == m && j } else { m <= n }) && val(cs, q2, x) == val(ns, q, y), (LK::Priv(i), LK::Priv(j)) => ob_to(ps, i, j), _ => false }
}

pub open spec fn fr_same(cs: Seq<Node>, q2: Rho, c: SFr, ns: Seq<Node>, q: Rho, k: SFr, ps: Seq<usize>) -> bool {
    &&& c.inst == k.inst && c.bb == k.bb && c.locs@.len() == k.locs@.len() && (k.out ==> c.out)
    &&& c.out || (c.next == k.next && match (c.dest, k.dest) { (Some(x), Some(y)) => pl_same(cs, q2, x, ns, q, y, ps), (None, None) => true, _ => false })
    &&& forall|i: int| 0 <= i < c.locs@.len() ==> lk_same(cs, q2, #[trigger] c.locs@[i], ns, q, k.locs@[i], ps)
}

/// The two are one number in `n` bytes.
#[verifier::opaque]
pub open spec fn low_as(n: usize, x: u64, y: u64) -> bool { x == y || ((n == 1 || n == 2 || n == 4) && x as nat % bmod(n as u8) == y as nat % bmod(n as u8)) }

spec fn mod_of(n: int) -> int { if n <= 0 { 1 } else if n == 1 { 0x100 } else if n == 2 { 0x1_0000 } else if n == 3 { 0x100_0000 } else { 0x1_0000_0000 } }

proof fn lemma_low_byte(n: int, x: u64, y: u64, i: int)
    requires 0 <= i < n <= 4, x as int % mod_of(n) == y as int % mod_of(n),
    ensures crate::abi_pass::byte_of(x, i) == crate::abi_pass::byte_of(y, i),
    decreases i,
{
    reveal_with_fuel(crate::abi_pass::byte_of, 2);
    if n == 2 { assert(x % 0x1_0000 == y % 0x1_0000 ==> x % 256 == y % 256 && (x / 256) % 0x100 == (y / 256) % 0x100) by (bit_vector); }
    if n == 3 { assert(x % 0x100_0000 == y % 0x100_0000 ==> x % 256 == y % 256 && (x / 256) % 0x1_0000 == (y / 256) % 0x1_0000) by (bit_vector); }
    if n == 4 { assert(x % 0x1_0000_0000 == y % 0x1_0000_0000 ==> x % 256 == y % 256 && (x / 256) % 0x100_0000 == (y / 256) % 0x100_0000) by (bit_vector); }
    if i > 0 { lemma_low_byte(n - 1, x / 256, y / 256, i - 1); }
}

/// So they are the same bytes.
pub proof fn lemma_low_ints(n: usize, x: u64, y: u64, bs: Seq<AB>)
    requires low_as(n, x, y), bs.len() <= n, ints(bs, y),
    ensures ints(bs, x),
{
    reveal(low_as);
    if x != y {
        assert forall|i: int| 0 <= i < bs.len() implies #[trigger] bs[i] is Un || bs[i] == AB::By(crate::abi_pass::byte_of(x, i), None) by { lemma_low_byte(n as int, x, y, i); }
    }
}

/// What the chunk `k` says implies what `c` says. A word that is no pointer is a word.
pub open spec fn ck_same(cs: Seq<Node>, q2: Rho, c: Ck, ns: Seq<Node>, q: Rho, k: Ck, ps: Seq<usize>) -> bool {
    c.n == k.n && match (c.k, k.k) {
        (CK::Any, _) => true,
        (_, CK::Un) => c.k is Un || (c.k is Int && c.n <= 8) || (c.k is Word && c.n == 8),
        (CK::Int(x), CK::Int(y)) => low_as(c.n, val(cs, q2, x), val(ns, q, y)),
        (CK::Word(x), CK::Word(y)) => val(cs, q2, x) == val(ns, q, y),
        (CK::Nil(x), CK::Nil(y)) => c.n == 8 && val(cs, q2, x) == val(ns, q, y),
        (CK::Word(x), CK::Int(y)) => c.n == 8 && val(cs, q2, x) == val(ns, q, y),
        (CK::Own { ob: i, off: x }, CK::Own { ob: j, off: y }) => ob_to(ps, i, j) && val(cs, q2, x) == val(ns, q, y),
        _ => false,
    }
}

pub open spec fn cks_each(cs: Seq<Node>, q2: Rho, c: Seq<Ck>, ns: Seq<Node>, q: Rho, k: Seq<Ck>, ps: Seq<usize>) -> bool {
    c.len() == k.len() && forall|i: int| 0 <= i < c.len() ==> ck_same(cs, q2, #[trigger] c[i], ns, q, k[i], ps)
}

/// `c` says of the bytes only how many there are: whatever pieces they lie in, as what is left of a value that the next round writes anew.
pub open spec fn unsaid(c: Seq<Ck>, k: Seq<Ck>) -> bool { c.len() == 1 && c[0].k is Any && c[0].n == crate::ef_store::total(k) }

pub open spec fn cks_same(cs: Seq<Node>, q2: Rho, c: Seq<Ck>, ns: Seq<Node>, q: Rho, k: Seq<Ck>, ps: Seq<usize>) -> bool { unsaid(c, k) || cks_each(cs, q2, c, ns, q, k, ps) }

pub open spec fn ob_same(cs: Seq<Node>, q2: Rho, c: Ob, ns: Seq<Node>, q: Rho, k: Ob, ps: Seq<usize>) -> bool { (c.live ==> k.live) && c.al == k.al && pos_same(sp0(q2), c.pos, sp0(q), k.pos) && (c.live ==> cks_same(cs, q2, c.cs@, ns, q, k.cs@, ps)) }

/// The private objects `ps` are different ones, of `n`.
pub open spec fn picks(ps: Seq<usize>, n: nat) -> bool { (forall|i: int| 0 <= i < ps.len() ==> #[trigger] ps[i] < n) && forall|i: int, j: int| 0 <= i < j < ps.len() ==> #[trigger] ps[i] != #[trigger] ps[j] }

/// MIR's state `st` under `q` is the cut's under `q2`.
pub open spec fn st_same(cs: Seq<Node>, q2: Rho, c: SSt, ns: Seq<Node>, q: Rho, st: SSt, ps: Seq<usize>) -> bool {
    &&& c.log@.len() == 0 && c.mark.1 == c.obs@.len() && c.frs@.len() == st.frs@.len() && ps.len() == c.obs@.len() && picks(ps, st.obs@.len())
    &&& forall|i: int| 0 <= i < c.frs@.len() ==> fr_same(cs, q2, #[trigger] c.frs@[i], ns, q, st.frs@[i], ps)
    &&& forall|i: int| 0 <= i < c.obs@.len() ==> ob_same(cs, q2, #[trigger] c.obs@[i], ns, q, st.obs@[ps[i] as int], ps)
}

/// The machine's writes `m` leave the memory that MIR's, `st`, leave: everywhere, or, if `but` is some `n`, but in the `n` bytes at the address that `rdi` had at the entry.
pub open spec fn logs(ns: Seq<Node>, q: Rho, m: Seq<Wr>, st: Seq<Wr>, but: Option<u64>) -> bool {
    forall|x: u64| (but matches Some(n) ==> !(q.vars[V_GPR + 7] <= x < q.vars[V_GPR + 7] + n)) ==> #[trigger] lmem(ns, q, m)[x] == lmem(ns, q, st)[x]
}

/// The valuation of the variables at the cut.
pub open spec fn vars_at(ns: Seq<Node>, q: Rho, ids: Seq<usize>) -> Rho { q_of(next_vars(ns, q, ids)) }

/// A valuation that a piece in the code of `u` may have: that of a machine state (`pin`), whose regions are those of the function, and an area lent that does not wrap.
pub open spec fn sane(u: Fun, q: Rho) -> bool {
    q.vars.len() >= V_CUT && q.gs == u.g.gs@ && no_x(q.gs) && (exists|lay: Layout, s0: MState| #[trigger] pin(q, lay, s0)) && (u.area matches Some(n) ==> q.vars[V_GPR + 7] + n <= u64::MAX)
}

pub proof fn lemma_sane(t: Tab, we: We, w: Side, f: nat, ns: Seq<Node>, m: MS, b: Bk, p: Pt)
    requires begun(t, we, f, b), mac_ok(w, t.funs[f as int].g, ns, m, b, p),
    ensures sane(t.funs[f as int], b.q),
{
    reveal(begun);
    reveal(stands);
    assert(pin(b.q, b.lay, b.s0));
}

/// **What the check of an arrival shows**: the node is the cut, its variables the terms `ids`, its private objects the node's `ps`.
#[verifier::opaque]
pub open spec fn joins(t: Tab, c: Stop, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, ids: Seq<usize>, ps: Seq<usize>) -> bool {
    let u = t.funs[c.f as int];
    &&& c.f < t.funs.len() && plain(c.a.ns@) && ids.len() == c.nv && c.m.hs@ == u.hs@ && (u.still ==> m.log@.len() == 0)
    &&& forall|q: Rho| sane(u, q) && #[trigger] facts_ok(ns, q, facts) ==> {
        let q2 = vars_at(ns, q, ids);
        &&& m_same(c.a.ns@, q2, c.m, ns, q, m) && st_same(c.a.ns@, q2, c.st, ns, q, st, ps) && facts_ok(c.a.ns@, q2, c.facts@)
        &&& logs(ns, q, m.log@, st.log@, but(u)) && crate::ef_area::log_there(u, c.a.ns@, q2, c.m.log@, q.vars[V_GPR + 7], lmem(ns, q, m.log@)) && rds_ok(c.a.ns@, q2, c.cans@, now(ns, q, m.log@))
    }
}

// ---- the theorem ----

/// What others may reach from the new cut on.
pub open spec fn may_next(b: Bk, hs: Seq<Hole>, v: Vw) -> ISet<(u64, bool)> {
    ISet::new(|e: (u64, bool)| {
        ||| exists|k: nat| #[trigger] on_obj(v.mem, v.l, k, e.0) && (e.1 ==> v.mem.objs[k as int].wr)
        ||| !e.1 && exists|k: nat, a: nat| #[trigger] on_copy(v.kn, v.mem, k, a, e.0)
        ||| b.lent.contains(e.0) || in_hole(hs, b.lay, e.0)
        ||| !e.1 && free(b, e.0)
    })
}

/// `Rho::lv` of the piece: where MIR may have an object from the new cut on.
pub open spec fn lv_next(b: Bk, hs: Seq<Hole>) -> ISet<u64> { ISet::new(|x: u64| !hid(b, x) && (ours(b.kn, b.l0.heap, b.s0.mem, x) || b.lent.contains(x) || in_hole(hs, b.lay, x))) }

/// It is in a word that is mapped whole.
proof fn lemma_may_full(we: We, b: Bk, hs: Seq<Hole>, v: Vw, x: u64)
    requires
        we.floor % 8 == 0, we.top % 8 == 0, may_next(b, hs, v).contains((x, false)), !in_hole(hs, b.lay, x), mem_rep(v.kn, v.mem, v.l, b.s0),
        forall|x: u64| we.floor <= x < we.top ==> #[trigger] b.s0.wr.contains(x) && b.s0.mem.dom().contains(x), b.lent.contains(x) ==> we.floor <= x < we.top,
    ensures full(b.s0.mem.dom(), x), b.s0.mem.dom().contains(x),
{
    hide(mem_rep);
    let d = b.s0.mem.dom();
    if exists|k: nat| #[trigger] on_obj(v.mem, v.l, k, x) {
        let k = choose|k: nat| #[trigger] on_obj(v.mem, v.l, k, x);
        crate::eff_abi::lemma_obj_full(v.kn, v.mem, v.l, b.s0, k, x);
    } else if exists|k: nat, a: nat| #[trigger] on_copy(v.kn, v.mem, k, a, x) {
        let (k, a) = choose|k: nat, a: nat| #[trigger] on_copy(v.kn, v.mem, k, a, x);
        crate::eff_abi::lemma_copy_full(v.kn, v.mem, v.l, b.s0, k, a, x);
    } else if b.lent.contains(x) {
        assert forall|y: u64| we.floor <= y < we.top implies #[trigger] d.contains(y) by { assert(b.s0.wr.contains(y)); }
        crate::eff_abi::lemma_full_in(d, we.floor, we.top, x);
    }
}

/// The run's stack is there in `s`, and may be written.
pub open spec fn stack_there(we: We, s: MState) -> bool { forall|x: u64| we.floor <= x < we.top ==> #[trigger] s.wr.contains(x) && s.mem.dom().contains(x) }

/// What may be read there is free or in a hole.
pub proof fn lemma_may_free(we: We, b: Bk, hs: Seq<Hole>, v: Vw)
    requires
        we.floor % 8 == 0, we.top % 8 == 0, we.floor <= b.lay.rsp, b.q.may == may_next(b, hs, v), b.floor == we.floor, deep(we, b), b.mem0 == v.mem, b.l0 == v.l, mem_rep(v.kn, v.mem, v.l, b.s0), may_ok(b.q.may, b.lay, b.s0), holes_ok(hs, b.q.may, b.lay),
        stack_there(we, b.s0), forall|x: u64| #[trigger] b.lent.contains(x) ==> b.lay.rsp + 8 <= x < we.top, b.lay.rsp <= we.top,
        forall|x: u64| in_hole(hs, b.lay, x) || #[trigger] b.lent.contains(x) ==> b.q.may.contains((x, true)) && (hid(b, x) || b.q.lv.contains(x)),
    ensures may_has(b, hs),
{
    hide(mem_rep);
    assert forall|x: u64| in_hole(hs, b.lay, x) || #[trigger] b.lent.contains(x) implies b.q.may.contains((x, false)) && b.q.may.contains((x, true)) && (hid(b, x) || b.q.lv.contains(x)) by {
        if b.lent.contains(x) {} else {}
        assert(b.q.may.contains((x, true)));
        assert(b.q.may.contains((x, false)));
        assert(hid(b, x) || b.q.lv.contains(x));
    }
    assert forall|x: u64| #[trigger] b.q.may.contains((x, false)) implies free(b, x) || in_hole(hs, b.lay, x) by {
        if !in_hole(hs, b.lay, x) && !free(b, x) { lemma_may_full(we, b, hs, v, x); }
        if we.floor <= x < b.lay.rsp && !in_hole(hs, b.lay, x) {
            assert(!own(b.lay, x));
            if exists|k: nat| #[trigger] on_obj(v.mem, v.l, k, x) {} else {
                let (k, a) = choose|k: nat, a: nat| #[trigger] on_copy(v.kn, v.mem, k, a, x);
                crate::ef_call::lemma_copy_ro(v.kn, v.mem, v.l, b.s0, k, a, x);
                assert(b.s0.wr.contains(x));
            }
        }
    }
    assert forall|x: u64| free(b, x) || in_hole(hs, b.lay, x) implies #[trigger] b.q.may.contains((x, false)) by { if in_hole(hs, b.lay, x) { assert(b.q.may.contains((x, true))); } }
    assert forall|x: u64| #[trigger] b.q.may.contains((x, false)) <==> free(b, x) || in_hole(hs, b.lay, x) by {
        if b.q.may.contains((x, false)) { assert(free(b, x) || in_hole(hs, b.lay, x)); }
    }
    assert forall|x: u64| #[trigger] in_hole(hs, b.lay, x) implies b.q.may.contains((x, false)) && b.q.may.contains((x, true)) && (hid(b, x) || b.q.lv.contains(x)) by { let _ = b.lent.contains(x); }
    assert(may_has(b, hs));
}

/// The stack of the run is whole words.
pub proof fn lemma_stack_full(t: Tab, we: We, f: nat, b: Bk, x: u64)
    requires footing(t, we, f, b), we.floor <= x < we.top,
    ensures full(b.s0.mem.dom(), x), b.s0.mem.dom().contains(x),
{
    reveal(stands);
    let d = b.s0.mem.dom();
    assert forall|y: u64| we.floor <= y < we.top implies #[trigger] d.contains(y) by { assert(b.s0.wr.contains(y)); }
    crate::eff_abi::lemma_full_in(d, we.floor, we.top, x);
}

/// Whatever a piece may read is in words that are mapped whole.
pub proof fn lemma_reads(t: Tab, we: We, f: nat, b: Bk, x: u64)
    requires footing(t, we, f, b), b.q.may.contains((x, false)),
    ensures b.s0.mem.dom().contains(x), full(b.s0.mem.dom(), x),
{
    if !free(b, x) {
        assert(we.floor <= x < we.top) by { reveal(stands); }
        lemma_stack_full(t, we, f, b, x);
    }
}

/// The piece that begins at `p`.
pub open spec fn b_next(b: Bk, hs: Seq<Hole>, vars: Seq<u64>, v: Vw, p: Pt) -> Bk {
    let b1 = Bk { s0: MState { gpr: b.s0.gpr, ..p.s }, mem0: v.mem, l0: v.l, ..b };
    Bk { q: Rho { vars, mem: p.s.mem, may: may_next(b1, hs, v), lv: lv_next(b1, hs), ..b.q }, ..b1 }
}

pub open spec fn v_next(v: Vw, ps: Seq<usize>) -> Vw { Vw { ob: Seq::new(ps.len(), |i: int| v.ob[ps[i] as int]), ..v } }

/// Everything that `at` says of the pair at the end of the piece, and what the check showed.
pub open spec fn ends(t: Tab, we: We, w: Side, c: Stop, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, ids: Seq<usize>, ps: Seq<usize>, b: Bk, v: Vw, p: Pt) -> bool {
    &&& joins(t, c, ns, facts, m, st, ids, ps) && begun(t, we, c.f as nat, b)
    &&& mac_ok(w, t.funs[c.f as int].g, ns, m, b, p) && mir_ok(ns, st, b, v, p) && facts_ok(ns, b.q, facts)
}

/// **The end of a piece in the code of `funs[f]`**, whatever comes next: the machine's memory is what MIR's writes leave.
pub open spec fn ended(t: Tab, we: We, w: Side, f: nat, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt) -> bool {
    &&& begun(t, we, f, b) && mac_ok(w, t.funs[f as int].g, ns, m, b, p) && mir_ok(ns, st, b, v, p) && facts_ok(ns, b.q, facts)
    &&& (t.funs[f as int].still ==> m.log@.len() == 0) && m.hs@ == t.funs[f as int].hs@ && logs(ns, b.q, m.log@, st.log@, but(t.funs[f as int]))
}

/// The bytes in which the memories may differ at the end of a piece.
pub open spec fn but(u: Fun) -> Option<u64> { if u.sees { None } else { u.area } }

pub open spec fn next(t: Tab, c: Stop, ns: Seq<Node>, ids: Seq<usize>, b: Bk, v: Vw, p: Pt) -> Bk {
    b_next(b, t.funs[c.f as int].hs@, next_vars(ns, b.q, ids), v, p)
}

/// What may be reached next might be reached before.
proof fn lemma_may_less(b: Bk, b1: Bk, hs: Seq<Hole>, v: Vw)
    requires reach(b, v), may_has(b, hs), b1.lay == b.lay, b1.lent == b.lent, b1.floor == b.floor, b1.s0.mem.dom() == b.s0.mem.dom(),
    ensures forall|x: u64, w: bool| #[trigger] may_next(b1, hs, v).contains((x, w)) ==> b.q.may.contains((x, w)),
{
}

/// The area that was lent, in the machine's memory.
pub proof fn lemma_lent_same(t: Tab, we: We, f: nat, ns: Seq<Node>, b: Bk, log: Seq<Wr>, s: MState)
    requires begun(t, we, f, b), mem_now(ns, b.q, b.lay, b.s0, log, s), s.mem.dom() == b.s0.mem.dom(),
    ensures crate::ef_area::area_same(t.funs[f as int], b.q.vars[V_GPR + 7], lmem(ns, b.q, log), s.mem), crate::ef_area::area_there(t.funs[f as int], b.q.vars[V_GPR + 7], s.mem),
{
    assert(footing(t, we, f, b)) by { reveal(begun); }
    reveal(stands);
    let (u, r) = (t.funs[f as int], b.q.vars[V_GPR + 7]);
    if u.area is Some {
        assert forall|x: u64| r <= x < r + u.area->Some_0 implies #[trigger] s.mem.dom().contains(x) && lmem(ns, b.q, log)[x] == s.mem[x] by { assert(b.lent.contains(x)); assert(on_stack(we, x)); assert(b.s0.wr.contains(x)); }
        assert forall|x: u64| r <= x < r + u.area->Some_0 implies #[trigger] lmem(ns, b.q, log)[x] == s.mem[x] by { assert(s.mem.dom().contains(x)); }
    }
}

/// The machine's memory at the next pair: what the cut's log says of the one it began with.
proof fn lemma_mac_mem(t: Tab, we: We, w: Side, c: Stop, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, ids: Seq<usize>, ps: Seq<usize>, b: Bk, v: Vw, p: Pt)
    requires ends(t, we, w, c, ns, facts, m, st, ids, ps, b, v, p),
    ensures mem_now(c.a.ns@, next(t, c, ns, ids, b, v, p).q, b.lay, next(t, c, ns, ids, b, v, p).s0, c.m.log@, p.s),
{
    lemma_sane(t, we, w, c.f as nat, ns, m, b, p);
    reveal(joins);
    reveal(begun);
    let (b2, cs) = (next(t, c, ns, ids, b, v, p), c.a.ns@);
    let q3 = vars_at(ns, b.q, ids);
    assert forall|i: usize| #[trigger] val(cs, b2.q, i) == val(cs, q3, i) by { lemma_plain(cs, b2.q, q3, i); }
    let (u, r) = (t.funs[c.f as int], b.q.vars[V_GPR + 7]);
    lemma_lent_same(t, we, c.f as nat, ns, b, m.log@, p.s);
    crate::ef_area::lemma_there_too(u, cs, q3, b2.q, c.m.log@, r, lmem(ns, b.q, m.log@), p.s.mem);
    crate::ef_area::lemma_log_there(u, cs, b2.q, c.m.log@, r);
}

/// The machine's half.
proof fn lemma_mac_next(t: Tab, we: We, w: Side, c: Stop, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, ids: Seq<usize>, ps: Seq<usize>, b: Bk, v: Vw, p: Pt)
    requires ends(t, we, w, c, ns, facts, m, st, ids, ps, b, v, p),
    ensures mac_ok(w, t.funs[c.f as int].g, c.a.ns@, c.m, next(t, c, ns, ids, b, v, p), p), wrote(b, p.s.mem), args_in(b.lay, p.s), b.lay.args.len() == argc(t.funs[c.f as int].g.gs@),
{
    lemma_mac_mem(t, we, w, c, ns, facts, m, st, ids, ps, b, v, p);
    lemma_sane(t, we, w, c.f as nat, ns, m, b, p);
    reveal(joins);
    lemma_args_begun(t, we, c.f as nat, b);
    reveal(begun);
    let (b2, hs, cs) = (next(t, c, ns, ids, b, v, p), t.funs[c.f as int].hs@, c.a.ns@);
    let q3 = vars_at(ns, b.q, ids);
    lemma_may_less(b, b2, hs, v);
    assert(b2.q.may =~= may_next(b2, hs, v));
    lemma_code(b.q.gs, b.q.may, b.z, b.lay, b.s0, p.s);
    crate::tv_callee::lemma_loaded(we.img, b.q.gs, b.q.may, b.lay, b.s0, p.s);
    lemma_at_hand(t, we, c.f as int, b.lay, b.s0);
    lemma_no_x(b.q.gs, b.s0);
    lemma_args_kept(b.q, b.lay, b.s0, p.s);
    lemma_args_mem(b.lay, p.s, b2.s0);
    lemma_at_hand(t, we, c.f as int, b.lay, b2.s0);
    assert forall|i: usize| #[trigger] val(cs, b2.q, i) == val(cs, q3, i) by { lemma_plain(cs, b2.q, q3, i); }
    assert(le_bytes(p.s.mem, b.lay.rsp, 8) == b.lay.ret) by {
        assert forall|k: int| 0 <= k < 8 implies p.s.mem[#[trigger] wrap(b.lay.rsp + k)] == b.s0.mem[wrap(b.lay.rsp + k)] by { let x = wrap(b.lay.rsp + k); assert(x == b.lay.rsp + k); }
        lemma_le_same(p.s.mem, b.s0.mem, b.lay.rsp, 8);
    }
    assert(facts_ok(ns, b.q, facts) && m_same(cs, q3, c.m, ns, b.q, m));
    let (z, lay, s1, g) = (b.z, b.lay, b2.s0, t.funs[c.f as int].g);
    assert(put(g, b2.q, z, lay, s1));
    assert(b2.q.vars.take(V_CUT as int) =~= b.q.vars.take(V_CUT as int));
    assert(pinv(b2.q, lay, s1)) by {
        assert forall|i: int| 0 <= i < V_CUT implies b2.q.vars[i] == b.q.vars[i] by { assert(b2.q.vars.take(V_CUT as int)[i] == b.q.vars.take(V_CUT as int)[i]); }
    }
    assert(may_ok(b2.q.may, lay, s1));
    assert(pin(b2.q, lay, s1));
    assert(mem_rel(lay, s1, p.s));
    assert(mem_now(cs, b2.q, lay, s1, c.m.log@, p.s));
    assert(holes_ok(c.m.hs@, b2.q.may, lay));
    assert forall|i: int| 0 <= i < 16 implies p.s.gpr[i] == val(cs, b2.q, #[trigger] c.m.g@[i]) by { assert(p.s.gpr[i] == val(ns, b.q, m.g@[i])); }
    assert forall|i: int| 0 <= i < c.m.stk@.len() implies le_bytes(p.s.mem, (lay.rsp - (#[trigger] c.m.stk@[i]).off) as u64, c.m.stk@[i].n as nat) == val(cs, b2.q, c.m.stk@[i].t) by {
        assert(slot_same(cs, q3, c.m.stk@[i], ns, b.q, m.stk@));
    }
    assert(mrel(cs, b2.q, lay, s1, c.m, p.s));
}

proof fn lemma_ended(t: Tab, we: We, w: Side, c: Stop, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, ids: Seq<usize>, ps: Seq<usize>, b: Bk, v: Vw, p: Pt)
    requires ends(t, we, w, c, ns, facts, m, st, ids, ps, b, v, p),
    ensures ended(t, we, w, c.f as nat, ns, facts, m, st, b, v, p),
{
    lemma_sane(t, we, w, c.f as nat, ns, m, b, p);
    reveal(joins);
    reveal(begun);
    assert(b.q.vars.len() >= V_CUT && facts_ok(ns, b.q, facts));
}

/// A byte where the machine has not what MIR's writes leave is one of the stack that is its own.
proof fn lemma_differs(t: Tab, we: We, w: Side, f: nat, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt, y: u64)
    requires ended(t, we, w, f, ns, facts, m, st, b, v, p), p.s.mem[y] != lmem(ns, b.q, st.log@)[y],
    ensures priv_at(b.q.may, b.lay, y) || (b.lent.contains(y) && !b.sees), on_stack(we, y), b.s0.wr.contains(y),
{
    hide(mir_ok);
    reveal(begun);
    reveal(stands);
    assert(mem_now(ns, b.q, b.lay, b.s0, m.log@, p.s));
    assert(lmem(ns, b.q, m.log@)[y] == lmem(ns, b.q, st.log@)[y] || (b.lent.contains(y) && !b.sees));
    if own(b.lay, y) { let lo = (b.lay.rsp - b.lay.stk) as u64; assert(wrap(lo + (y - lo)) == y); }
}

/// Such a byte is no seen object's and not the allocator's.
proof fn lemma_free(we: We, ns: Seq<Node>, st: SSt, b: Bk, v: Vw, s1: MState, y: u64)
    requires
        reach(b, v), v.kn == b.kn, v.l.heap == b.l0.heap, mem_rep(b.kn, v.mem, v.l, s1), priv_at(b.q.may, b.lay, y) || (b.lent.contains(y) && !b.sees),
        b.l0.heap ==> !crate::alloc_rep::own(s1, b.kn.recs, y as int) && !areas(s1, b.kn.recs, y as int),
    ensures forall|j: nat| #[trigger] seen(v.mem, v.l, j) ==> !within(extent(v.mem, v.l, j), y as int),
{
    assert forall|j: nat| #[trigger] seen(v.mem, v.l, j) implies !within(extent(v.mem, v.l, j), y as int) by {
        if within(extent(v.mem, v.l, j), y as int) {
            if v.mem.objs[j as int].kind is Heap {
                lemma_extent(b.kn, v.mem, v.l, s1, j);
                lemma_in_area(b.kn, v.mem, v.l, s1, j, y as int);
            } else { assert(on_obj(v.mem, v.l, j, y)); }
        }
    }
}

/// A block lies in an area of the allocator.
pub proof fn lemma_in_area(kn: Known, mem: Mem, l: Lie, s: MState, k: nat, x: int)
    requires mem_rep(kn, mem, l, s), seen(mem, l, k), mem.objs[k as int].kind is Heap, within(extent(mem, l, k), x),
    ensures l.heap, areas(s, kn.recs, x),
{
    assert(is_block(mem, l, k));
    let h = crate::alloc_rep::view(s, kn.recs);
    let (b, a) = (cls(mem.objs[k as int]), (l.block)(k)->Some_0);
    theorem_disjoint(h, b, a, b, a);
    assert(h[b].lo <= x < h[b].end);
}

/// The memories agree at the end of a piece, and the allocator's bytes are where they were. `s2`: a state with the machine's memory then.
pub proof fn lemma_mem_next(t: Tab, we: We, w: Side, f: nat, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt, s2: MState)
    requires ended(t, we, w, f, ns, facts, m, st, b, v, p), s2.mem == p.s.mem, s2.wr == p.s.wr,
    ensures
        mem_rep(b.kn, v.mem, v.l, s2), told(v, p.ch.nu, s2.mem),
        b.l0.heap ==> forall|x: u64| #[trigger] on_stack(we, x) ==> !crate::alloc_rep::own(s2, b.kn.recs, x as int) && !areas(s2, b.kn.recs, x as int),
        ours_same(b.kn, b.l0.heap, b.s0.mem, p.s.mem),
{
    let (s1, recs) = (virt(cx_of(b, v), ns, b.q, st.log@), b.kn.recs);
    assert(footing(t, we, f, b)) by { reveal(begun); }
    assert(v.l.heap ==> crate::alloc_rep::heap_ok(b.s0, recs));
    if b.l0.heap { lemma_own_same(b.s0, s1, recs); }
    assert forall|y: u64| s1.mem.dom().contains(y) && #[trigger] s2.mem[y] != s1.mem[y] implies
        s1.wr.contains(y) && (v.l.heap ==> !crate::alloc_rep::own(s1, recs, y as int)) && forall|j: nat| #[trigger] seen(v.mem, v.l, j) ==> !within(extent(v.mem, v.l, j), y as int) by {
        lemma_differs(t, we, w, f, ns, facts, m, st, b, v, p, y);
        lemma_free(we, ns, st, b, v, s1, y);
    }
    thm_frame(b.kn, v.mem, v.l, s1, s2);
    if b.l0.heap { lemma_own_same(s1, s2, recs); }
    lemma_ours_kept(b.kn, b.l0.heap, b.s0, s1);
    lemma_ours_kept(b.kn, b.l0.heap, s1, s2);
    crate::ef_told::lemma_told_aside(b.kn, v, s1, s2, p.ch.nu);
}

/// The return address is in place, and the machine wrote where it may.
pub proof fn lemma_wrote(t: Tab, we: We, w: Side, f: nat, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, b: Bk, v: Vw, p: Pt)
    requires ended(t, we, w, f, ns, facts, m, st, b, v, p),
    ensures wrote(b, p.s.mem), le_bytes(p.s.mem, b.lay.rsp, 8) == b.lay.ret,
{
    lemma_args_begun(t, we, f, b);
    reveal(begun);
    lemma_at_hand(t, we, f as int, b.lay, b.s0);
    lemma_no_x(b.q.gs, b.s0);
    assert forall|k: int| 0 <= k < 8 implies p.s.mem[#[trigger] wrap(b.lay.rsp + k)] == b.s0.mem[wrap(b.lay.rsp + k)] by { let x = wrap(b.lay.rsp + k); assert(x == b.lay.rsp + k); }
    lemma_le_same(p.s.mem, b.s0.mem, b.lay.rsp, 8);
}

/// The cut's terms have the same values whatever the memory: `q3` has only the variables.
pub open spec fn vals_same(cs: Seq<Node>, q2: Rho, q3: Rho) -> bool { forall|i: usize| #[trigger] val(cs, q2, i) == val(cs, q3, i) }

/// The bytes that the chunks `k` describe, `c` describes at the cut.
pub proof fn lemma_cks_next(v: Vw, ps: Seq<usize>, cs: Seq<Node>, q2: Rho, q3: Rho, c: Seq<Ck>, ns: Seq<Node>, q: Rho, k: Seq<Ck>, bs: Seq<AB>)
    requires cks_ok(v, ns, q, k, bs), cks_same(cs, q3, c, ns, q, k, ps), vals_same(cs, q2, q3), forall|i: int| 0 <= i < ps.len() ==> #[trigger] ps[i] < v.ob.len(),
    ensures cks_ok(v_next(v, ps), cs, q2, c, bs),
{
    if unsaid(c, k) {
        crate::ef_store::lemma_total(v, ns, q, k, bs);
        assert(c.drop_first().len() == 0);
        assert(bs.take(c[0].n as int) =~= bs);
        assert(ck_ok(v_next(v, ps), cs, q2, c[0], bs));
        reveal_with_fuel(cks_ok, 2);
    } else { lemma_each_next(v, ps, cs, q2, q3, c, ns, q, k, bs); }
}

proof fn lemma_each_next(v: Vw, ps: Seq<usize>, cs: Seq<Node>, q2: Rho, q3: Rho, c: Seq<Ck>, ns: Seq<Node>, q: Rho, k: Seq<Ck>, bs: Seq<AB>)
    requires cks_ok(v, ns, q, k, bs), cks_each(cs, q3, c, ns, q, k, ps), vals_same(cs, q2, q3), forall|i: int| 0 <= i < ps.len() ==> #[trigger] ps[i] < v.ob.len(),
    ensures cks_ok(v_next(v, ps), cs, q2, c, bs),
    decreases c.len(),
{
    if c.len() > 0 {
        assert(ck_same(cs, q3, c[0], ns, q, k[0], ps));
        assert forall|i: int| 0 <= i < c.drop_first().len() implies ck_same(cs, q3, #[trigger] c.drop_first()[i], ns, q, k.drop_first()[i], ps) by { assert(ck_same(cs, q3, c[i + 1], ns, q, k[i + 1], ps)); }
        if let (CK::Int(x), CK::Int(y)) = (c[0].k, k[0].k) { lemma_low_ints(c[0].n, val(cs, q2, x), val(ns, q, y), bs.take(c[0].n as int)); }
        lemma_each_next(v, ps, cs, q2, q3, c.drop_first(), ns, q, k.drop_first(), bs.skip(c[0].n as int));
    }
}

/// An activation of MIR.
pub proof fn lemma_fr_next(v: Vw, ps: Seq<usize>, cs: Seq<Node>, q2: Rho, q3: Rho, c: SFr, ns: Seq<Node>, q: Rho, k: SFr, f: EFr)
    requires fr_ok(v, ns, q, k, f), fr_same(cs, q3, c, ns, q, k, ps), vals_same(cs, q2, q3), forall|i: int| 0 <= i < ps.len() ==> #[trigger] ps[i] < v.ob.len(),
    ensures fr_ok(v_next(v, ps), cs, q2, c, f),
{
    assert forall|i: int| 0 <= i < f.locs.len() implies loc_ok(v_next(v, ps), cs, q2, #[trigger] c.locs@[i], f.locs[i]) by {
        assert(loc_ok(v, ns, q, k.locs@[i], f.locs[i]) && lk_same(cs, q3, c.locs@[i], ns, q, k.locs@[i], ps));
    }
}

/// The private objects.
pub proof fn lemma_obs_next(v: Vw, ps: Seq<usize>, cs: Seq<Node>, q2: Rho, q3: Rho, c: SSt, ns: Seq<Node>, q: Rho, st: SSt)
    requires
        obs_ok(v, ns, q, st.obs@), vals_same(cs, q2, q3), sp0(q2) == sp0(q3), ps.len() == c.obs@.len(), picks(ps, st.obs@.len()),
        forall|i: int| 0 <= i < c.obs@.len() ==> ob_same(cs, q3, #[trigger] c.obs@[i], ns, q, st.obs@[ps[i] as int], ps),
    ensures obs_ok(v_next(v, ps), cs, q2, c.obs@),
{
    let v2 = v_next(v, ps);
    assert forall|i: int, j: int| 0 <= i < j < v2.ob.len() implies #[trigger] v2.ob[i] != #[trigger] v2.ob[j] by { assert(ps[i] != ps[j]); assert(v.ob[ps[i] as int] != v.ob[ps[j] as int]); }
    assert forall|i: int| 0 <= i < c.obs@.len() implies private(v2.mem, v2.l, #[trigger] v2.ob[i]) && (c.obs@[i].live ==> v2.mem.objs[v2.ob[i] as int].live) && v2.mem.objs[v2.ob[i] as int].align == c.obs@[i].al
        && (c.obs@[i].live ==> cks_ok(v2, cs, q2, c.obs@[i].cs@, v2.mem.objs[v2.ob[i] as int].bytes)) by {
        let j = ps[i] as int;
        assert(ob_same(cs, q3, c.obs@[i], ns, q, st.obs@[j], ps) && private(v.mem, v.l, v.ob[j]));
        if c.obs@[i].live { lemma_cks_next(v, ps, cs, q2, q3, c.obs@[i].cs@, ns, q, st.obs@[j].cs@, v.mem.objs[v.ob[j] as int].bytes); }
    }
    assert forall|i: int| 0 <= i < c.obs@.len() implies lies(sp0(q2), v2.mem.objs[#[trigger] v2.ob[i] as int], c.obs@[i].pos) by {
        let j = ps[i] as int;
        assert(ob_same(cs, q3, c.obs@[i], ns, q, st.obs@[j], ps) && v2.ob[i] == v.ob[j]);
    }
}

/// Nothing has happened yet since the cut.
proof fn lemma_calm_next(t: Tab, c: Stop, ns: Seq<Node>, ids: Seq<usize>, ps: Seq<usize>, b: Bk, v: Vw, p: Pt)
    requires calm(b, v), owned(v_next(v, ps)), forall|i: int| 0 <= i < v_next(v, ps).ob.len() ==> #[trigger] v.ob.contains(v_next(v, ps).ob[i]),
    ensures calm(next(t, c, ns, ids, b, v, p), v_next(v, ps)),
{
    let (b2, v2) = (next(t, c, ns, ids, b, v, p), v_next(v, ps));
    crate::ef_seg::lemma_lows_same(b.low, v.mem, v.mem);
    assert forall|i: int| 0 <= i < v2.ob.len() implies #[trigger] v2.ob[i] >= b2.since by {
        assert(v.ob.contains(v2.ob[i]));
        let j = choose|j: int| 0 <= j < v.ob.len() && v.ob[j] == v2.ob[i];
        assert(v.ob[j] >= b.since);
    }
    assert forall|k: nat| #[trigger] b2.rest.contains(k) implies !v2.ob.contains(k) by {
        assert(b.rest.contains(k));
        if v2.ob.contains(k) { let i = choose|i: int| 0 <= i < v2.ob.len() && v2.ob[i] == k; assert(v.ob.contains(v2.ob[i])); }
    }
}

/// MIR's half.
proof fn lemma_mir_next(t: Tab, we: We, w: Side, c: Stop, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, ids: Seq<usize>, ps: Seq<usize>, b: Bk, v: Vw, p: Pt)
    requires ends(t, we, w, c, ns, facts, m, st, ids, ps, b, v, p), pinned(next(t, c, ns, ids, b, v, p)),
    ensures mir_ok(c.a.ns@, c.st, next(t, c, ns, ids, b, v, p), v_next(v, ps), p), facts_ok(c.a.ns@, next(t, c, ns, ids, b, v, p).q, c.facts@),
{
    let (b2, v2, cs, q3) = (next(t, c, ns, ids, b, v, p), v_next(v, ps), c.a.ns@, vars_at(ns, b.q, ids));
    assert(plain(cs) && st_same(cs, q3, c.st, ns, b.q, st, ps) && facts_ok(cs, q3, c.facts@)) by { reveal(joins); assert(facts_ok(ns, b.q, facts)); lemma_sane(t, we, w, c.f as nat, ns, m, b, p); }
    assert(vals_same(cs, b2.q, q3)) by { assert forall|i: usize| #[trigger] val(cs, b2.q, i) == val(cs, q3, i) by { lemma_plain(cs, b2.q, q3, i); } }
    lemma_ended(t, we, w, c, ns, facts, m, st, ids, ps, b, v, p);
    lemma_mem_next(t, we, w, c.f as nat, ns, facts, m, st, b, v, p, b2.s0);
    assert(virt(cx_of(b2, v2), cs, b2.q, c.st.log@) == b2.s0);
    lemma_obs_next(v, ps, cs, b2.q, q3, c.st, ns, b.q, st);
    crate::ef_told::lemma_own_next(v, ps, cs, b2.q, q3, c.st, ns, b.q, st, p.ch.nu);
    assert forall|i: int| 0 <= i < c.st.frs@.len() implies fr_ok(v2, cs, b2.q, #[trigger] c.st.frs@[i], p.c.stk[b.low.len() + i]) by {
        assert(fr_ok(v, ns, b.q, st.frs@[i], p.c.stk[b.low.len() + i]) && fr_same(cs, q3, c.st.frs@[i], ns, b.q, st.frs@[i], ps));
        lemma_fr_next(v, ps, cs, b2.q, q3, c.st.frs@[i], ns, b.q, st.frs@[i], p.c.stk[b.low.len() + i]);
    }
    assert(st_ok(cx_of(b2, v2), cs, b2.q, c.st, p.c));
    assert(owned(v2) && forall|i: int| 0 <= i < v2.ob.len() ==> #[trigger] v.ob.contains(v2.ob[i])) by { lemma_owned(v, v2); assert forall|i: int| 0 <= i < v2.ob.len() implies #[trigger] v.ob.contains(v2.ob[i]) by { assert(v2.ob[i] == v.ob[ps[i] as int]); } }
    lemma_calm_next(t, c, ns, ids, ps, b, v, p);
    lemma_ours_objs(b.kn, v.mem, v.l, b2.s0);
    assert(reach(b2, v2));
}

pub proof fn lemma_link_up(t: Tab, a: Act, u: Up, u2: Up)
    requires u2 == (Up { vs: u2.vs, ..u }), forall|i: int| 0 <= i < V_CUT ==> #[trigger] u2.vs[i] == u.vs[i],
    ensures link(t, a, u) == link(t, a, u2),
{
    reveal(link);
    assert forall|r: int| 0 <= r < 16 implies #[trigger] u2.vs[V_GPR + r] == u.vs[V_GPR + r] by {}
}

/// What waits below `u` waits below `u2`, the same activation with other values of the variables past the entry's.
pub proof fn lemma_same_up(t: Tab, acts: Seq<Act>, u: Up, u2: Up, kn: Known, mem: Mem, l: Lie, stk: Seq<EFr>, mm: Map<u64, u8>)
    requires chain(t, acts, u), waits(t, acts, u, kn, mem, l, stk, mm), u2 == (Up { vs: u2.vs, ..u }), forall|i: int| 0 <= i < V_CUT ==> #[trigger] u2.vs[i] == u.vs[i],
    ensures chain(t, acts, u2), waits(t, acts, u2, kn, mem, l, stk, mm),
{
    assert(chain(t, acts, u2)) by {
        reveal(chain);
        assert(rooted(t, acts, u2)) by { reveal(rooted); }
        assert forall|i: int| 0 <= i < acts.len() implies #[trigger] act_ok(t, acts[i]) && link(t, acts[i], above(t, acts, u2, i)) by {
            assert(act_ok(t, acts[i]));
            assert(link(t, acts[i], above(t, acts, u, i)));
            lemma_link_up(t, acts[i], u, u2);
            assert(act_ok(t, acts[i]));
            assert(link(t, acts[i], above(t, acts, u2, i)));
        }
    }
    reveal(waits);
}

/// Its stack and its area are where they were.
proof fn lemma_foot_next(t: Tab, we: We, w: Side, c: Stop, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, ids: Seq<usize>, ps: Seq<usize>, b: Bk, v: Vw, p: Pt)
    requires ends(t, we, w, c, ns, facts, m, st, ids, ps, b, v, p),
    ensures footing(t, we, c.f as nat, next(t, c, ns, ids, b, v, p)), forall|i: int| 0 <= i < V_CUT ==> #[trigger] next(t, c, ns, ids, b, v, p).q.vars[i] == b.q.vars[i],
{
    let (b2, f) = (next(t, c, ns, ids, b, v, p), c.f as nat);
    lemma_ended(t, we, w, c, ns, facts, m, st, ids, ps, b, v, p);
    lemma_mem_next(t, we, w, c.f as nat, ns, facts, m, st, b, v, p, b2.s0);
    assert(footing(t, we, f, b)) by { reveal(begun); }
    assert forall|i: int| 0 <= i < V_CUT implies #[trigger] b2.q.vars[i] == b.q.vars[i] by { assert(b.q.vars.take(V_CUT as int)[i] == b.q.vars[i]); }
    assert(b2.q.vars[V_GPR + 7] == b.q.vars[V_GPR + 7]);
    assert(may_has(b2, t.funs[f as int].hs@));
    crate::ef_one::lemma_lone_calm(b, v, b.f);
    lemma_anchored(b, v, we.glob);
    assert(stands(t, we, f, b2.lay, b2.q.vars, b2.lent, b2.since, times(b2.low, t.funs[f as int].inst as nat))) by { reveal(stands); }
    assert(texts(t, b2)) by {
        assert forall|j: int| 0 <= j < t.funs.len() implies #[trigger] text(t, b2, j) by {
            assert(text(t, b, j));
            lemma_code(b.q.gs, b.q.may, fix_of(t, b, j), b.lay, b.s0, p.s);
        }
    }
    lemma_deep_next(t, we, f, b, v);
    assert(deep(we, b2));
    assert(loaded(we.img, b2.lay.base, b2.s0)) by { crate::tv_callee::lemma_loaded(we.img, b.q.gs, b.q.may, b.lay, b.s0, p.s); }
    if !we.heap { assert(b.since >= we.f) by { reveal(stands); } lemma_cold(we, b, v); }
}

/// What a piece makes seen is no lower than its frame.
pub proof fn lemma_deep_next(t: Tab, we: We, f: nat, b: Bk, v: Vw)
    requires begun(t, we, f, b), calm(b, v), reach(b, v),
    ensures forall|k: nat, x: u64| #[trigger] on_obj(v.mem, v.l, k, x) && we.floor <= x < b.lay.rsp + 8 ==> k >= b.since && b.lay.rsp - b.lay.stk <= x < b.lay.rsp,
{
    reveal(begun);
    reveal(stands);
    let hs = t.funs[f as int].hs@;
    assert forall|k: nat, x: u64| #[trigger] on_obj(v.mem, v.l, k, x) && we.floor <= x < b.lay.rsp + 8 implies k >= b.since && b.lay.rsp - b.lay.stk <= x < b.lay.rsp by {
        if seen(b.mem0, b.l0, k) {
            assert(same_place(b.mem0.objs[k as int], (b.l0.at)(k), v.mem.objs[k as int], (v.l.at)(k)));
            assert(on_obj(b.mem0, b.l0, k, x));
        } else {
            assert(b.q.may.contains((x, true)));
            if exists|j: nat| #[trigger] on_obj(b.mem0, b.l0, j, x) && b.mem0.objs[j as int].wr {} else { assert(!b.lent.contains(x)); assert(in_hole(hs, b.lay, x)); }
        }
    }
}

/// The places that the cut says may be read.
proof fn lemma_cans_next(t: Tab, we: We, w: Side, c: Stop, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, ids: Seq<usize>, ps: Seq<usize>, b: Bk, v: Vw, p: Pt)
    requires ends(t, we, w, c, ns, facts, m, st, ids, ps, b, v, p), footing(t, we, c.f as nat, next(t, c, ns, ids, b, v, p)),
    ensures rds_ok(c.a.ns@, next(t, c, ns, ids, b, v, p).q, c.cans@, next(t, c, ns, ids, b, v, p).q),
{
    lemma_sane(t, we, w, c.f as nat, ns, m, b, p);
    let q2 = vars_at(ns, b.q, ids);
    assert(plain(c.a.ns@) && rds_ok(c.a.ns@, q2, c.cans@, now(ns, b.q, m.log@))) by { reveal(joins); }
    assert(footing(t, we, c.f as nat, b)) by { reveal(begun); }
    let b2 = next(t, c, ns, ids, b, v, p);
    assert(v.kn == b.kn && mem_now(ns, b.q, b.lay, b.s0, m.log@, p.s) && b2.q.mem == p.s.mem);
    lemma_ended(t, we, w, c, ns, facts, m, st, ids, ps, b, v, p);
    lemma_mem_next(t, we, w, c.f as nat, ns, facts, m, st, b, v, p, b2.s0);
    assert forall|x: u64| #[trigger] b2.q.lv.contains(x) implies !hid(b, x) && (b.q.lv.contains(x) || ours(b.kn, b.l0.heap, p.s.mem, x)) by { assert(!hid(b2, x)); if !ours(b.kn, b.l0.heap, p.s.mem, x) { let _ = b.lent.contains(x); } }
    crate::ef_olds::lemma_flows(t, we, c.f as nat, ns, b, m.log@, p.s, b2.q);
    assert forall|x: u64| #[trigger] ours(b.kn, b.l0.heap, b.s0.mem, x) && !hid(b, x) implies b2.q.lv.contains(x) by { assert(ours(b.kn, b.l0.heap, p.s.mem, x)); assert(!hid(b2, x)); }
    crate::ef_olds::lemma_lasts(t, we, c.f as nat, ns, b, m.log@, b2.q);
    crate::ef_cans::lemma_rds_next(t, we, c.f as nat, b, b2, c.a.ns@, q2, c.cans@, now(ns, b.q, m.log@));
}

/// **Where the check of an arrival holds, the pair at the end of the piece is at the cut.**
pub proof fn thm_arrive(t: Tab, we: We, w: Side, c: Stop, ns: Seq<Node>, facts: Seq<Fact>, m: MS, st: SSt, ids: Seq<usize>, ps: Seq<usize>, b: Bk, v: Vw, p: Pt)
    requires ends(t, we, w, c, ns, facts, m, st, ids, ps, b, v, p),
    ensures at(t, we, w, c, next(t, c, ns, ids, b, v, p), v_next(v, ps), p),
{
    let (b2, f) = (next(t, c, ns, ids, b, v, p), c.f as nat);
    let hs = t.funs[f as int].hs@;
    lemma_mac_next(t, we, w, c, ns, facts, m, st, ids, ps, b, v, p);
    lemma_foot_next(t, we, w, c, ns, facts, m, st, ids, ps, b, v, p);
    lemma_args_mem(b.lay, p.s, b2.s0);
    lemma_at_hand(t, we, f as int, b2.lay, b2.s0);
    lemma_pinned(w, t.funs[c.f as int].g, c.a.ns@, c.m, b2, p);
    lemma_mir_next(t, we, w, c, ns, facts, m, st, ids, ps, b, v, p);
    assert(c.f < t.funs.len() && ids.len() == c.nv) by { reveal(joins); }
    let (acts, stk) = choose|acts: Seq<Act>, stk: Seq<EFr>| #[trigger] starts(t, acts, me(f, b), hs, b, stk) && all_stood(t, we, acts);
    assert(starts(t, acts, me(f, b), hs, b, stk) && all_stood(t, we, acts)) by { reveal(begun); }
    let s1 = p.c.stk;
    thm_chain(t, acts, me(f, b), hs, b, stk, v, s1, p.s.mem);
    lemma_ended(t, we, w, c, ns, facts, m, st, ids, ps, b, v, p);
    if t.funs[f as int].still { crate::ef_olds::lemma_idle(t, we, w, f, ns, facts, m, st, b, v, p); }
    assert(b.floor == we.floor) by { reveal(begun); }
    lemma_mem_next(t, we, w, f, ns, facts, m, st, b, v, p, p.s);
    crate::ef_olds::thm_olds(t, we, acts, me(f, b), hs, b, stk, p.s.mem);
    lemma_same_up(t, acts, me(f, b), me(f, b2), b.kn, v.mem, v.l, s1, p.s.mem);
    assert(starts(t, acts, me(f, b2), hs, b2, s1));
    assert(begun(t, we, f, b2)) by { reveal(begun); }
    lemma_cans_next(t, we, w, c, ns, facts, m, st, ids, ps, b, v, p);
}

} // verus!

//! **What a leaf changes of the machine's memory** (docs/x86/calls.md §2.5): bytes of its own frame, or of the objects that a system call writes to (`d`), and the allocator's own
//! bytes and areas. The activations that wait, the code and the image's constants are none of these.
use crate::alloc_rep::*;
#[cfg(verus_keep_ghost)]
use crate::ef_cut::areas;
#[cfg(verus_keep_ghost)]
use crate::ef_frame::hale;
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::{heap_call, lie_with, with_obj};
#[cfg(verus_keep_ghost)]
use crate::ef_older::*;
#[cfg(verus_keep_ghost)]
use crate::ef_realloc::{aside, got_block, moved_block};
#[cfg(verus_keep_ghost)]
use crate::ef_wrote::*;
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::lemma_seen_tight;
#[cfg(verus_keep_ghost)]
use crate::ef_one::lone;
#[cfg(verus_keep_ghost)]
use crate::ef_out::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{is_block, mem_rep, seen};
use crate::eff_abi::{Known, Lie};
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::kill;
use ctmir::sem_eff::{Mem, AB};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::refused;
#[cfg(verus_keep_ghost)]
use heap::model::*;
#[cfg(verus_keep_ghost)]
use crate::ef_seg::later;
use vstd::prelude::*;

verus! {

/// The allocator's own bytes and its areas, with the blocks in them.
pub open spec fn heaps(s: MState, hp: u64, x: int) -> bool { own(s, hp, x) || areas(s, hp, x) }

/// From `s` to `g` only bytes of `d` changed and, if there is a `heap`, the allocator's, which are where they were. What is mapped stays so, and may be written if it might before.
#[verifier::opaque]
pub open spec fn stirs(hp: u64, heap: bool, d: spec_fn(int) -> bool, s: MState, g: MState) -> bool {
    &&& s.mem.dom().subset_of(g.mem.dom()) && s.wr.subset_of(g.wr) && forall|x: u64| s.mem.dom().contains(x) && #[trigger] g.wr.contains(x) ==> s.wr.contains(x)
    &&& forall|x: u64| s.mem.dom().contains(x) && #[trigger] g.mem[x] != s.mem[x] ==> s.wr.contains(x) && (d(x as int) || (heap && heaps(s, hp, x as int)))
    &&& heap ==> heap_ok(g, hp) && forall|x: int| #[trigger] own(g, hp, x) == own(s, hp, x)
    &&& heap ==> forall|x: int| #[trigger] areas(g, hp, x) == areas(s, hp, x)
}

pub proof fn lemma_stir_trans(hp: u64, heap: bool, d: spec_fn(int) -> bool, s: MState, u: MState, g: MState)
    requires stirs(hp, heap, d, s, u), stirs(hp, heap, d, u, g),
    ensures stirs(hp, heap, d, s, g),
{
    hide(heap_ok);
    hide(own);
    hide(areas);
    reveal(stirs);
    assert forall|x: u64| s.mem.dom().contains(x) && #[trigger] g.wr.contains(x) implies s.wr.contains(x) by { assert(u.mem.dom().contains(x)); assert(u.wr.contains(x)); }
    assert forall|x: u64| s.mem.dom().contains(x) && #[trigger] g.mem[x] != s.mem[x] implies s.wr.contains(x) && (d(x as int) || (heap && heaps(s, hp, x as int))) by {
        assert(u.mem.dom().contains(x));
        if g.mem[x] != u.mem[x] { assert(u.wr.contains(x)); } else { assert(u.mem[x] != s.mem[x]); }
    }
}

/// The areas are what the view says.
proof fn lemma_areas_same(s: MState, t: MState, hp: u64)
    requires same_areas(view(s, hp), view(t, hp)),
    ensures forall|x: int| #[trigger] areas(t, hp, x) == areas(s, hp, x),
{
    let (h, h2) = (view(s, hp), view(t, hp));
    assert forall|x: int| #[trigger] areas(t, hp, x) == areas(s, hp, x) by {
        if areas(s, hp, x) { let c = choose|c: int| 0 <= c < 64 && (#[trigger] h[c]).lo <= x < h[c].end; assert(h2[c].lo <= x < h2[c].end); }
        if areas(t, hp, x) { let c = choose|c: int| 0 <= c < 64 && (#[trigger] h2[c]).lo <= x < h2[c].end; assert(h[c].lo <= x < h[c].end); }
    }
}

/// **Writes that meet none of the allocator's own bytes**, to `d` or into the areas.
pub proof fn lemma_stir_wrote(hp: u64, d: spec_fn(int) -> bool, s: MState, u: MState)
    requires
        heap_ok(s, hp), u.wr == s.wr, u.mem.dom() == s.mem.dom(),
        forall|x: u64| s.mem.dom().contains(x) && #[trigger] u.mem[x] != s.mem[x] ==> s.wr.contains(x) && !own(s, hp, x as int) && (d(x as int) || areas(s, hp, x as int)),
    ensures stirs(hp, true, d, s, u),
{
    hide(heap_ok);
    hide(own);
    hide(areas);
    reveal(stirs);
    assert(own_kept(s, u, hp)) by {
        assert forall|a: u64| #[trigger] own(s, hp, a as int) implies u.mem[a] == s.mem[a] by { lemma_own_there(s, hp, a); }
    }
    lemma_own_same(s, u, hp);
    lemma_areas_same(s, u, hp);
}

/// The frame of the code between the calls.
proof fn lemma_stir_aside(hp: u64, d: spec_fn(int) -> bool, s: MState, u: MState)
    requires heap_ok(s, hp), aside(s, u, d), forall|x: int| #[trigger] d(x) ==> !own(s, hp, x),
    ensures stirs(hp, true, d, s, u),
{
    hide(heap_ok);
    hide(own);
    hide(areas);
    lemma_stir_wrote(hp, d, s, u);
}

/// A request.
proof fn lemma_stir_heap(hp: u64, d: spec_fn(int) -> bool, s: MState, t: MState, r: Req)
    requires heap_ok(s, hp), heap_call(s, t, hp, r),
    ensures stirs(hp, true, d, s, t),
{
    hide(heap_ok);
    hide(own);
    hide(areas);
    reveal(stirs);
    assert(same_areas(view(s, hp), view(t, hp)));
    lemma_areas_same(s, t, hp);
    assert forall|x: u64| s.mem.dom().contains(x) && #[trigger] t.mem[x] != s.mem[x] implies s.wr.contains(x) && heaps(s, hp, x as int) by { lemma_own_there(s, hp, x); }
}

/// `d` is none of the allocator's own.
pub open spec fn no_own(s: MState, hp: u64, d: spec_fn(int) -> bool) -> bool { forall|x: int| #[trigger] d(x) ==> !own(s, hp, x) }

proof fn lemma_no_own(hp: u64, d: spec_fn(int) -> bool, s: MState, t: MState)
    requires no_own(s, hp, d), stirs(hp, true, d, s, t),
    ensures no_own(t, hp, d), heap_ok(t, hp),
{
    reveal(stirs);
}

/// **A request served and nothing more.**
pub proof fn thm_stir_one(hp: u64, d: spec_fn(int) -> bool, s: MState, t: MState, r: Req)
    requires heap_ok(s, hp), heap_call(s, t, hp, r),
    ensures stirs(hp, true, d, s, t),
{
    lemma_stir_heap(hp, d, s, t, r);
}

/// The frame is none of the allocator's own after a request either.
pub proof fn lemma_still_none(hp: u64, d: spec_fn(int) -> bool, s: MState, u: MState, t: MState, r: Req)
    requires heap_ok(s, hp), no_own(s, hp, d), aside(s, u, d), heap_call(u, t, hp, r),
    ensures no_own(t, hp, d), heap_ok(t, hp),
{
    hide(heap_ok);
    hide(own);
    hide(aside);
    hide(heap_call);
    lemma_stir_aside(hp, d, s, u);
    lemma_no_own(hp, d, s, u);
    lemma_stir_heap(hp, d, u, t, r);
    lemma_no_own(hp, d, u, t);
}

/// **A request served or refused**, with the frame's bytes before and after it.
pub proof fn thm_stir_down(hp: u64, d: spec_fn(int) -> bool, s: MState, u: MState, t: MState, g: MState, r: Req)
    requires heap_ok(s, hp), no_own(s, hp, d), aside(s, u, d), heap_call(u, t, hp, r), aside(t, g, d),
    ensures stirs(hp, true, d, s, g),
{
    hide(heap_ok);
    hide(own);
    hide(aside);
    hide(heap_call);
    lemma_stir_aside(hp, d, s, u);
    lemma_no_own(hp, d, s, u);
    lemma_stir_heap(hp, d, u, t, r);
    lemma_no_own(hp, d, u, t);
    lemma_stir_aside(hp, d, t, g);
    lemma_stir_trans(hp, true, d, s, u, t);
    lemma_stir_trans(hp, true, d, s, t, g);
}

/// The new block's bytes: in an area, and none of the allocator's own.
proof fn lemma_stir_fill(hp: u64, d: spec_fn(int) -> bool, s: MState, t: MState, v: MState, w: MState, n: u64, al: u64, a: u64)
    requires
        heap_ok(s, hp), heap_call(s, t, hp, Req::Alloc { size: n, align: al }), n >= 1, al >= 1, a == step(view(s, hp), Req::Alloc { size: n, align: al }).1, a != 0,
        stirs(hp, true, d, t, v), w.wr == v.wr, w.mem.dom() == v.mem.dom(), forall|x: u64| v.mem.dom().contains(x) && #[trigger] w.mem[x] != v.mem[x] ==> a <= x < a + n,
    ensures stirs(hp, true, d, v, w),
{
    hide(own);
    hide(cls_apart);
    let (h, b) = (view(s, hp), cls_of(n, al));
    theorem_alloc(h, n, al);
    lemma_cls(n, al);
    lemma_stir_heap(hp, d, s, t, Req::Alloc { size: n, align: al });
    lemma_stir_trans(hp, true, d, s, t, v);
    assert(heap_ok(v, hp)) by { reveal(stirs); }
    assert forall|x: u64| v.mem.dom().contains(x) && #[trigger] w.mem[x] != v.mem[x] implies v.wr.contains(x) && !own(v, hp, x as int) && (d(x as int) || areas(v, hp, x as int)) by {
        assert(h[b].lo <= x < h[b].end);
        assert(areas(s, hp, x as int));
        assert(areas(v, hp, x as int)) by { reveal(stirs); }
        lemma_area_wr(v, hp, x);
    }
    lemma_stir_wrote(hp, d, v, w);
}

/// The areas are mapped, may be written, and are off the allocator's own bytes.
pub proof fn lemma_area_wr(s: MState, hp: u64, x: u64)
    requires heap_ok(s, hp), areas(s, hp, x as int),
    ensures s.wr.contains(x), !own(s, hp, x as int),
{
    let h = view(s, hp);
    let c = choose|c: int| 0 <= c < 64 && (#[trigger] h[c]).lo <= x < h[c].end;
    assert(cls_rep(s, hp, c));
    assert(s.mem.dom().contains(x));
    if own(s, hp, x as int) {
        if hp <= x < hp + 4096 { assert(cls_apart(s, hp, c, c)); } else {
            let b = choose|b: int| 0 <= b < 64 && #[trigger] in_stk(s, hp, b, x as int);
            assert(cls_apart(s, hp, b, c));
        }
    }
}

/// **A new block**, filled.
pub proof fn thm_stir_got(hp: u64, d: spec_fn(int) -> bool, s: MState, u: MState, t: MState, v: MState, w: MState, n: u64, al: u64, a: u64)
    requires heap_ok(s, hp), no_own(s, hp, d), got_block(hp, s, u, t, v, w, n, al, a, d), n >= 1, al >= 1,
    ensures stirs(hp, true, d, s, w),
{
    hide(heap_ok);
    hide(own);
    hide(aside);
    hide(heap_call);
    let r = Req::Alloc { size: n, align: al };
    lemma_stir_aside(hp, d, s, u);
    lemma_no_own(hp, d, s, u);
    assert(own_kept(s, u, hp)) by {
        reveal(stirs);
        assert forall|x: u64| #[trigger] own(s, hp, x as int) implies u.mem[x] == s.mem[x] by { reveal(aside); lemma_own_there(s, hp, x); }
    }
    lemma_own_same(s, u, hp);
    lemma_stir_heap(hp, d, u, t, r);
    lemma_no_own(hp, d, u, t);
    lemma_stir_aside(hp, d, t, v);
    lemma_stir_fill(hp, d, u, t, v, w, n, al, a);
    lemma_stir_trans(hp, true, d, s, u, t);
    lemma_stir_trans(hp, true, d, s, t, v);
    lemma_stir_trans(hp, true, d, s, v, w);
}

/// **A block moved.**
pub proof fn thm_stir_moved(hp: u64, d: spec_fn(int) -> bool, s: MState, u: MState, t: MState, v: MState, w: MState, y: MState, f: MState, g: MState, p: u64, n: u64, al: u64, n2: u64, a: u64)
    requires heap_ok(s, hp), no_own(s, hp, d), moved_block(hp, s, u, t, v, w, y, f, p, n, al, n2, a, d), aside(f, g, d), n2 >= 1, al >= 1,
    ensures stirs(hp, true, d, s, g),
{
    hide(heap_ok);
    hide(own);
    hide(aside);
    hide(heap_call);
    hide(got_block);
    thm_stir_got(hp, d, s, u, t, v, w, n2, al, a);
    lemma_no_own(hp, d, s, w);
    lemma_stir_aside(hp, d, w, y);
    lemma_no_own(hp, d, w, y);
    lemma_stir_heap(hp, d, y, f, Req::Free { ptr: p, size: n, align: al });
    lemma_no_own(hp, d, y, f);
    lemma_stir_aside(hp, d, f, g);
    lemma_stir_trans(hp, true, d, s, w, y);
    lemma_stir_trans(hp, true, d, s, y, f);
    lemma_stir_trans(hp, true, d, s, f, g);
}

// ---- MIR's memory ----

/// Every object is where it was, those that MIR has alone are as they were, and what came is a block and has an address.
pub open spec fn stays(mem: Mem, l: Lie, mem2: Mem, l2: Lie) -> bool {
    &&& older(mem, mem2) && l2.heap == l.heap && mem.objs.len() <= mem2.objs.len()
    &&& forall|k: nat| k < mem.objs.len() ==> #[trigger] (l2.at)(k) == (l.at)(k) && (l2.block)(k) == (l.block)(k) && ((l.at)(k) is None ==> mem2.objs[k as int] == mem.objs[k as int])
    &&& forall|k: nat| mem.objs.len() <= k < mem2.objs.len() && (#[trigger] mem2.objs[k as int]).live ==> is_block(mem2, l2, k) && mem2.objs[k as int].wr
    &&& forall|k: int| mem.objs.len() <= k < mem2.objs.len() ==> hale(#[trigger] mem2.objs[k])
    &&& locals_live(mem, mem2)
}

/// What lives on a stack of MIR lives on.
pub open spec fn locals_live(mem: Mem, mem2: Mem) -> bool { forall|k: int| 0 <= k < mem.objs.len() && mem.objs[k].kind is Stack && mem.objs[k].live ==> (#[trigger] mem2.objs[k]).live }

pub proof fn lemma_stays_made(mem: Mem, l: Lie, x: nat, n: nat, al: nat, bs: Seq<AB>, a: u64)
    requires 0 < x, x + n <= u64::MAX,
    ensures ({ let mem2 = with_obj(mem, x, n, al, bs); stays(mem, l, mem2, lie_with(l, mem.objs.len(), a)) && mem2 != mem }),
{
    let mem2 = with_obj(mem, x, n, al, bs);
    lemma_older_more(mem, mem2, mem2.objs.last());
}

pub proof fn lemma_stays_refused(mem: Mem, l: Lie)
    ensures stays(mem, l, refused(mem), l), refused(mem) != mem,
{
    lemma_older_more(mem, refused(mem), refused(mem).objs.last());
}

pub proof fn lemma_stays_killed(mem: Mem, l: Lie, id: nat)
    requires is_block(mem, l, id), (l.at)(id) is Some,
    ensures stays(mem, l, kill(mem, id), l), kill(mem, id) != mem,
{
    lemma_older_kill(mem, id);
}

/// A block moved: the new object is there before the old one dies.
pub proof fn lemma_stays_moved(mem: Mem, l: Lie, x: nat, n: nat, al: nat, bs: Seq<AB>, a: u64, id: nat)
    requires 0 < x, x + n <= u64::MAX, is_block(mem, l, id), (l.at)(id) is Some,
    ensures ({ let mem2 = kill(with_obj(mem, x, n, al, bs), id); stays(mem, l, mem2, lie_with(l, mem.objs.len(), a)) && mem2 != mem }),
{
    let mem1 = with_obj(mem, x, n, al, bs);
    lemma_older_more(mem, mem1, mem1.objs.last());
    lemma_older_kill(mem1, id);
    lemma_older_trans(mem, mem1, kill(mem1, id));
    assert(kill(mem1, id).objs.len() == mem.objs.len() + 1);
}

// ---- a system call ----

/// Byte `x` is one of a seen object that may be written.
pub open spec fn writables(mem: Mem, l: Lie) -> spec_fn(int) -> bool {
    |x: int| exists|k: nat| #[trigger] seen(mem, l, k) && mem.objs[k as int].wr && (l.at)(k)->Some_0 <= x < (l.at)(k)->Some_0 + mem.objs[k as int].size
}

/// **The kernel's writes**, to seen objects.
#[verifier::spinoff_prover]
pub proof fn thm_stir_outs(kn: Known, mem: Mem, l: Lie, c: MState, d: MState, outs: Seq<(nat, nat)>, ms: Seq<u64>)
    requires mem_rep(kn, mem, l, c), lone(mem), outs_ok(kn, mem, l, outs, ms), only_outs(c, d, outs, ms),
    ensures stirs(kn.recs, l.heap, writables(mem, l), c, d), !some_out(outs, outs.len()) ==> d.mem == c.mem,
{
    hide(outs_ok);
    hide(mem_rep);
    hide(lone);
    let (hp, w) = (kn.recs, writables(mem, l));
    assert forall|x: u64| c.mem.dom().contains(x) && #[trigger] d.mem[x] != c.mem[x] implies c.wr.contains(x) && w(x as int) && (l.heap ==> !own(c, hp, x as int)) by {
        let k = choose|k: int| 0 <= k < outs.len() && ms[k] <= x < ms[k] + (#[trigger] outs[k]).1;
        assert(ms.len() == outs.len()) by { reveal(outs_ok); }
        let j = lemma_out_seen(kn, mem, l, c, outs, ms, k, x);
        if l.heap { lemma_seen_tight(kn, mem, l, c, j, x as int); }
    }
    if l.heap {
        assert(heap_ok(c, hp)) by { reveal(mem_rep); }
        lemma_stir_wrote(hp, w, c, d);
    } else { reveal(stirs); }
    if !some_out(outs, outs.len()) { assert(d.mem =~= c.mem); }
}

/// `stays` for writes alone.
pub proof fn lemma_stays_outs(mem: Mem, l: Lie, m2: Mem, outs: Seq<(nat, nat)>, k: nat)
    requires outs_left(mem, l, m2, outs, k),
    ensures stays(mem, l, m2, l),
{
}

/// One more mapping.
pub proof fn lemma_stays_map(mem: Mem, l: Lie, m2: Mem, x: (nat, nat))
    requires m2 == (Mem { maps: mem.maps.push(x), ..mem }),
    ensures stays(mem, l, m2, l), m2 != mem,
{
    lemma_older_map(mem, m2, x);
}

/// What a system call leaves.
pub open spec fn stirred(kn: Known, l: Lie, mem: Mem, mem2: Mem, s: MState, g: MState) -> bool {
    stirs(kn.recs, l.heap, writables(mem, l), s, g) && stays(mem, l, mem2, l) && (mem2 == mem ==> g.mem == s.mem) && later(mem.maps, mem2.maps, s.mem.dom()) && mem2.objs.len() == mem.objs.len()
}

/// Only registers differ.
pub proof fn lemma_stir_regs(hp: u64, heap: bool, d: spec_fn(int) -> bool, s: MState, t: MState)
    requires heap ==> heap_ok(s, hp), t.mem == s.mem, t.wr == s.wr,
    ensures stirs(hp, heap, d, s, t),
{
    hide(heap_ok);
    hide(own);
    hide(areas);
    if heap { lemma_stir_wrote(hp, d, s, t); } else { reveal(stirs); }
}

/// `stirred` between states with other registers.
pub proof fn lemma_stirred_regs(kn: Known, l: Lie, mem: Mem, mem2: Mem, s: MState, c: MState, d: MState, g: MState)
    requires stirred(kn, l, mem, mem2, c, d), mem_rep(kn, mem, l, s), c.mem == s.mem, c.wr == s.wr, g.mem == d.mem, g.wr == d.wr,
    ensures stirred(kn, l, mem, mem2, s, g),
{
    hide(stays);
    hide(heap_ok);
    let (hp, w) = (kn.recs, writables(mem, l));
    assert(l.heap ==> heap_ok(s, hp)) by { reveal(mem_rep); }
    assert(l.heap ==> heap_ok(d, hp)) by { reveal(stirs); }
    lemma_stir_regs(hp, l.heap, w, s, c);
    lemma_stir_regs(hp, l.heap, w, d, g);
    lemma_stir_trans(hp, l.heap, w, s, c, d);
    lemma_stir_trans(hp, l.heap, w, s, d, g);
}

/// More is mapped, and nothing changes.
pub proof fn thm_stir_more(kn: Known, mem: Mem, l: Lie, w: spec_fn(int) -> bool, c: MState, d: MState)
    requires
        mem_rep(kn, mem, l, c), c.mem.dom().subset_of(d.mem.dom()), c.wr.subset_of(d.wr), forall|x: u64| c.mem.dom().contains(x) ==> #[trigger] d.mem[x] == c.mem[x],
        forall|x: u64| c.mem.dom().contains(x) && #[trigger] d.wr.contains(x) ==> c.wr.contains(x),
    ensures stirs(kn.recs, l.heap, w, c, d),
{
    hide(heap_ok);
    hide(own);
    hide(areas);
    let hp = kn.recs;
    reveal(stirs);
    if l.heap {
        assert forall|x: u64| #[trigger] own(c, hp, x as int) implies d.mem[x] == c.mem[x] by { lemma_own_there(c, hp, x); }
        lemma_own_same(c, d, hp);
        lemma_areas_same(c, d, hp);
    }
}

} // verus!

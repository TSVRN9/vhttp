//! **`__rust_realloc` and `__rust_alloc_zeroed` in the image** (docs/x86/runtime.md §6, calls.md E7): code of Rust's `alloc` crate, compiled, that calls
//! `rt_alloc`, `memcpy`, `rt_free` and `memset`. Walks of the code between the calls (`rt_mid`) and the routines' own theorems (`alloc_run`, `mem_cpy`,
//! `mem_set`) make one run, and what it did to memory is what `ef_realloc` starts from.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::abi::{ctx_of, sysv_ret};
use crate::alloc::AllocFn;
#[cfg(verus_keep_ghost)]
use crate::alloc::*;
#[cfg(verus_keep_ghost)]
use crate::alloc_rep::{heap_ok, own, view};
#[cfg(verus_keep_ghost)]
use crate::alloc_run::*;
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::{heap_call, lemma_block_not_own, lemma_heap_call, lemma_loose_less, lemma_new_block, lemma_new_loose};
#[cfg(verus_keep_ghost)]
use crate::ef_realloc::{aside, got_block, moved_block};
#[cfg(verus_keep_ghost)]
use crate::ef_wrote::{lemma_own_same, lemma_own_there, own_kept};
#[cfg(verus_keep_ghost)]
use crate::eff_abi::loose;
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::elf::loaded;
use crate::mem::MemFn;
#[cfg(verus_keep_ghost)]
use crate::mem::*;
#[cfg(verus_keep_ghost)]
use crate::mem_code::*;
#[cfg(verus_keep_ghost)]
use crate::mem_cpy::{cpy_leak, lemma_cpy};
#[cfg(verus_keep_ghost)]
use crate::mem_img::{holds, img_ok, lemma_holds};
use crate::mem_img::{cpy_code_x, holds_x, img_ok_x, set_code_x};
use crate::mem_run::Fix;
#[cfg(verus_keep_ghost)]
use crate::mem_run::*;
#[cfg(verus_keep_ghost)]
use crate::mem_set::{lemma_set, set_leak};
#[cfg(verus_keep_ghost)]
use crate::rt_code::*;
use crate::rt_code::{alloc_code_x, free_code_x};
#[cfg(verus_keep_ghost)]
use crate::rt_glue_end::lemma_still_loaded;
use crate::rt_mid::*;
#[cfg(verus_keep_ghost)]
use crate::rt_more::*;
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::tv_rom::segs_apart;
#[cfg(verus_keep_ghost)]
use heap::model::*;
#[cfg(verus_keep_ghost)]
use crate::tv_sym::V_CUT;
use vstd::prelude::*;

verus! {

/// Where the image has the runtime's routines and the allocator's records.
#[derive(Clone, Copy)]
pub struct ReTab { pub alloc: u64, pub free: u64, pub cpy: u64, pub set: u64, pub recs: u64 }

pub open spec fn tab_ok(img: Image, t: ReTab) -> bool {
    holds(img, t.alloc, alloc_code()) && holds(img, t.free, free_code()) && holds(img, t.cpy, cpy_code()) && holds(img, t.set, set_code())
}

pub open spec fn frame(r: u64, stk: u64) -> spec_fn(int) -> bool { |x: int| r - stk <= x < r }

/// The heap is whole and the frame, with the return address, is none of the allocator's nor of what it may give out.
pub open spec fn calm(s: MState, hp: u64, r: u64, stk: u64) -> bool { heap_ok(s, hp) && forall|x: int| r - stk <= x < r + 8 ==> !#[trigger] loose(s, hp, x) }

/// The machine is whole, the image in place, and the frame and return address of `lay` there.
pub open spec fn sits(img: Image, z: Fix, lay: Layout, stk: u64, u: MState) -> bool {
    let r = lay.rsp;
    &&& loaded(img, lay.base, u) && state_ok(u) && !u.df && r % 16 == 8 && r + 8 <= u64::MAX && stk <= r && z.ctx == ctx_of(img, lay) && r <= z.rsp0 && z.rsp0 + 8 <= u64::MAX
    &&& forall|x: u64| r - stk <= x < r + 8 ==> #[trigger] u.mem.dom().contains(x) && (x < r ==> u.wr.contains(x))
    &&& le_bytes(u.mem, r, 8) == lay.ret
}

/// `t` maps what `u` does; bytes changed only where `u` may write, and none of the frame or the return address.
pub open spec fn off_frame(u: MState, t: MState, r: u64, stk: u64) -> bool {
    &&& t.wr == u.wr && t.mem.dom() == u.mem.dom()
    &&& forall|x: u64| u.mem.dom().contains(x) && (r - stk <= x < r + 8 || !u.wr.contains(x)) ==> #[trigger] t.mem[x] == u.mem[x]
}

proof fn lemma_word_kept(u: MState, t: MState, r: u64, stk: u64, a: u64)
    requires off_frame(u, t, r, stk), r + 8 <= u64::MAX, r - stk <= a <= r, forall|x: u64| r - stk <= x < r + 8 ==> #[trigger] u.mem.dom().contains(x),
    ensures le_bytes(t.mem, a, 8) == le_bytes(u.mem, a, 8),
{
    assert forall|k: int| 0 <= k < 8 implies t.mem[#[trigger] wrap(a + k)] == u.mem[wrap(a + k)] by { assert(wrap(a + k) == a + k); assert(u.mem.dom().contains(wrap(a + k))); }
    lemma_le_same(t.mem, u.mem, a, 8);
}

proof fn lemma_sits(img: Image, z: Fix, lay: Layout, stk: u64, u: MState, t: MState)
    requires sits(img, z, lay, stk, u), off_frame(u, t, lay.rsp, stk), state_ok(t), !t.df,
    ensures sits(img, z, lay, stk, t),
{
    lemma_still_loaded(img, lay.base, u, t);
    lemma_word_kept(u, t, lay.rsp, stk, lay.rsp);
}

/// Back from a call at `pc`, with `rsp` `stk - 8` below the entry's: a walk can go on.
pub proof fn lemma_starts(img: Image, z: Fix, lay: Layout, stk: u64, u: MState, t: MState, pc: u64, offs: Seq<u64>, vals: Seq<u64>)
    requires
        sits(img, z, lay, stk, u), off_frame(u, t, lay.rsp, stk), sysv_ret(u, t), state_ok(t), u.gpr[4] == lay.rsp - stk, stk >= 8, le_bytes(u.mem, u.gpr[4], 8) == wrap(lay.base + pc),
        vals.len() == offs.len(), forall|j: int| 0 <= j < offs.len() ==> 8 <= #[trigger] offs[j] <= stk && le_bytes(u.mem, (lay.rsp - offs[j]) as u64, 8) == vals[j],
    ensures starts(img, z, lay, stk, t, pc, (stk - 8) as u64, offs, vals),
{
    lemma_sits(img, z, lay, stk, u, t);
    assert forall|j: int| 0 <= j < offs.len() implies 8 <= #[trigger] offs[j] <= stk && le_bytes(t.mem, (lay.rsp - offs[j]) as u64, 8) == vals[j] by {
        lemma_word_kept(u, t, lay.rsp, stk, (lay.rsp - offs[j]) as u64);
    }
}

/// A stretch leaves the frame's bytes changed and nothing else.
proof fn lemma_came(img: Image, z: Fix, lay: Layout, stk: u64, t: MState, vals: Seq<u64>, u: MState, w: WantV)
    requires sits(img, z, lay, stk, t), came_to(img, lay, stk, t, vals, u, w),
    ensures sits(img, z, lay, stk, u), aside(t, u, frame(lay.rsp, stk)),
{
    let r = lay.rsp;
    assert forall|k: int| 0 <= k < 8 implies u.mem[#[trigger] wrap(r + k)] == t.mem[wrap(r + k)] by { assert(wrap(r + k) == r + k); }
    lemma_le_same(u.mem, t.mem, r, 8);
}

/// The heap stands, whatever is written to the frame or to a live block.
pub proof fn lemma_calm(s: MState, t: MState, hp: u64, r: u64, stk: u64, b: int, a: u64)
    requires
        calm(s, hp, r, stk), t.wr == s.wr, t.mem.dom() == s.mem.dom(), a != 0 ==> live(view(s, hp), b, a),
        forall|x: u64| s.mem.dom().contains(x) && #[trigger] t.mem[x] != s.mem[x] ==> r - stk <= x < r || (a != 0 && a <= x < a + blk(b)),
    ensures calm(t, hp, r, stk), view(t, hp) == view(s, hp),
{
    hide(heap_ok);
    hide(own);
    hide(view);
    hide(live);
    assert forall|x: u64| #[trigger] own(s, hp, x as int) implies t.mem[x] == s.mem[x] by {
        lemma_own_there(s, hp, x);
        if t.mem[x] != s.mem[x] { if r - stk <= x < r { assert(!loose(s, hp, x as int)); } else { lemma_block_not_own(s, hp, b, a, x as int); } }
    }
    lemma_own_same(s, t, hp);
}

// ---- the routines, called ----

pub open spec fn fix_to(z: Fix, img: Image, base: u64, sym: u64, bs: Seq<u8>, u: MState) -> Fix { Fix { at: wrap(base + sym), bs, sp: u.gpr[4], ..z } }

/// `u` is at the first instruction of a routine that the image holds.
proof fn lemma_in(img: Image, z: Fix, lay: Layout, stk: u64, u: MState, sym: u64, bs: Seq<u8>)
    requires sits(img, z, lay, stk, u), holds(img, sym, bs), u.gpr[4] <= lay.rsp,
    ensures inside(fix_to(z, img, lay.base, sym, bs, u), u), same_run(z, fix_to(z, img, lay.base, sym, bs, u)),
{
    lemma_holds(img, sym, fix_to(z, img, lay.base, sym, bs, u), lay.base, u);
}

proof fn lemma_went(z: Fix, y: Fix, u: MState, t: MState, tr: Seq<Leak>, n: nat)
    requires goes(y, u, t, tr, n), same_run(z, y),
    ensures reaches(z, u, t),
{
    assert forall|k: nat| #[trigger] leads(z, u, k, t, tr, seq![], n) by { lemma_leads_goes(z, y, u, k, t, tr, n); }
    assert(steps_to(z, u, t, tr, n));
}

/// `rt_alloc` or `rt_free`, called from the frame.
#[verifier::spinoff_prover]
pub proof fn lemma_heap(img: Image, tab: ReTab, z: Fix, lay: Layout, stk: u64, u: MState, hp: u64, f: AllocFn) -> (t: MState)
    requires
        tab_ok(img, tab), sits(img, z, lay, stk, u), calm(u, hp, lay.rsp, stk), u.gpr[4] == lay.rsp - stk, u.gpr[7] == hp,
        u.rip == wrap(lay.base + if f is Alloc { tab.alloc } else { tab.free }), req_ok(view(u, hp), req_of(f, u)),
    ensures
        alloc_post(f, u, t), state_ok(t), off_frame(u, t, lay.rsp, stk), reaches(z, u, t),
{
    hide(heap_ok);
    hide(own);
    hide(view);
    hide(req_ok);
    hide(inside);
    hide(holds);
    hide(loaded);
    hide(alloc_code);
    hide(free_code);
    let r = lay.rsp;
    let (sym, bs) = if f is Alloc { (tab.alloc, alloc_code()) } else { (tab.free, free_code()) };
    lemma_in(img, z, lay, stk, u, sym, bs);
    let y = fix_to(z, img, lay.base, sym, bs, u);
    assert forall|k: int| 0 <= k < 8 implies !own(u, hp, #[trigger] wrap(u.gpr[4] + k) as int) && u.mem.dom().contains(wrap(u.gpr[4] + k)) by {
        assert(wrap(u.gpr[4] + k) == u.gpr[4] + k);
        assert(!loose(u, hp, u.gpr[4] + k));
    }
    assert(entered(y, u, f));
    let (m, t) = if f is Alloc { lemma_alloc(y, u) } else { lemma_free(y, u) };
    assert forall|x: u64| u.mem.dom().contains(x) && (r - stk <= x < r + 8 || !u.wr.contains(x)) implies #[trigger] t.mem[x] == u.mem[x] by {
        if own(u, hp, x as int) { lemma_own_there(u, hp, x); assert(!loose(u, hp, x as int)); }
    }
    lemma_went(z, y, u, t, alloc_leak(f, y.at, u.gpr[4], alloc_pubs(f, u)), m);
    t
}

/// The bytes of the block are none of the frame's, nor the return address's.
pub open spec fn off_block(r: u64, stk: u64, a: u64, n: int) -> bool { a >= r + 8 || a + n <= r - stk }

/// `memcpy` or `memset`, called from the frame or in its place, on the heap's blocks.
#[verifier::spinoff_prover]
proof fn lemma_bytes(img: Image, tab: ReTab, z: Fix, lay: Layout, stk: u64, v: MState, hp: u64, f: MemFn, b: int, b2: int) -> (w: MState)
    requires
        tab_ok(img, tab), sits(img, z, lay, stk, v), calm(v, hp, lay.rsp, stk), lay.rsp - stk <= v.gpr[4] <= lay.rsp, f is Memcpy || f is Memset,
        v.rip == wrap(lay.base + if f is Memcpy { tab.cpy } else { tab.set }),
        live(view(v, hp), b, v.gpr[7]), 1 <= v.gpr[2] <= blk(b), off_block(lay.rsp, stk, v.gpr[7], v.gpr[2] as int),
        f is Memcpy ==> live(view(v, hp), b2, v.gpr[6]) && v.gpr[2] <= blk(b2),
    ensures mem_post(f, v, w), state_ok(w), off_frame(v, w, lay.rsp, stk), reaches(z, v, w), calm(w, hp, lay.rsp, stk), view(w, hp) == view(v, hp),
{
    hide(heap_ok);
    hide(own);
    hide(view);
    hide(live);
    hide(inside);
    hide(holds);
    hide(loaded);
    hide(loose);
    hide(cpy_code);
    hide(set_code);
    let (r, a, q, n) = (lay.rsp, v.gpr[7], v.gpr[6], v.gpr[2]);
    let (sym, bs) = if f is Memcpy { (tab.cpy, cpy_code()) } else { (tab.set, set_code()) };
    lemma_in(img, z, lay, stk, v, sym, bs);
    let y = fix_to(z, img, lay.base, sym, bs, v);
    lemma_block_not_own(v, hp, b, a, a + n - 1);
    assert forall|k: int| 0 <= k < n implies v.mem.dom().contains(#[trigger] wrap(a + k)) && v.wr.contains(wrap(a + k)) by { lemma_block_not_own(v, hp, b, a, a + k); assert(wrap(a + k) == a + k); }
    assert(mapped(v, a, n as nat) && writable(v, a, n as nat));
    if f is Memcpy {
        lemma_block_not_own(v, hp, b2, q, q + n - 1);
        assert forall|k: int| 0 <= k < n implies v.mem.dom().contains(#[trigger] wrap(q + k)) by { lemma_block_not_own(v, hp, b2, q, q + k); assert(wrap(q + k) == q + k); }
    }
    assert forall|k: int| 0 <= k < 8 implies !within(#[trigger] wrap(v.gpr[4] + k) as int, a, n) && v.mem.dom().contains(wrap(v.gpr[4] + k)) by { assert(wrap(v.gpr[4] + k) == v.gpr[4] + k); }
    assert(mem_pre(f, v));
    let (m, w) = if f is Memcpy { lemma_cpy(y, v, f) } else { lemma_set(y, v) };
    let tr = if f is Memcpy { cpy_leak(y.at, v.gpr[4], a, q, n) } else { set_leak(y.at, v.gpr[4], a, n) };
    assert(away(y)) by { reveal(inside); }
    lemma_goesa_goes(y, v, w, tr, m);
    lemma_went(z, y, v, w, tr, m);
    assert forall|x: u64| v.mem.dom().contains(x) && (r - stk <= x < r + 8 || !v.wr.contains(x)) implies #[trigger] w.mem[x] == v.mem[x] by {
        if within(x as int, a, n) { lemma_block_not_own(v, hp, b, a, x as int); }
    }
    lemma_block_pos(v, hp, b, a);
    assert forall|x: u64| v.mem.dom().contains(x) && #[trigger] w.mem[x] != v.mem[x] implies r - stk <= x < r || (a != 0 && a <= x < a + blk(b)) by { assert(within(x as int, a, n)); }
    lemma_calm(v, w, hp, r, stk, b, a);
    w
}

proof fn lemma_block_pos(s: MState, hp: u64, b: int, a: u64)
    requires heap_ok(s, hp), live(view(s, hp), b, a),
    ensures a != 0,
{
    assert(class_ok(b, view(s, hp)[b]));
}

/// The request both functions begin with: `s`, the frame written, `u`, the allocator, `t`.
#[verifier::spinoff_prover]
pub proof fn lemma_asked(img: Image, tab: ReTab, z: Fix, lay: Layout, stk: u64, s: MState, u: MState, hp: u64, n: u64, al: u64) -> (t: MState)
    requires
        tab_ok(img, tab), calm(s, hp, lay.rsp, stk), sits(img, z, lay, stk, u), aside(s, u, frame(lay.rsp, stk)), n >= 1, al >= 1,
        u.gpr[4] == lay.rsp - stk, u.gpr[7] == hp, u.gpr[6] == n, u.gpr[2] == al, u.rip == wrap(lay.base + tab.alloc),
    ensures ({
        let (r, a, b) = (lay.rsp, t.gpr[0], cls_of(n, al));
        &&& heap_call(u, t, hp, Req::Alloc { size: n, align: al }) && a == step(view(s, hp), Req::Alloc { size: n, align: al }).1
        &&& sysv_ret(u, t) && state_ok(t) && off_frame(u, t, r, stk) && reaches(z, u, t) && calm(t, hp, r, stk)
        &&& forall|d: int, x: u64| #[trigger] live(view(s, hp), d, x) ==> live(view(t, hp), d, x) && (a != 0 ==> a + blk(b) <= x || x + blk(d) <= a)
        &&& a != 0 ==> live(view(t, hp), b, a) && n <= blk(b) && off_block(r, stk, a, blk(b) as int)
    }),
{
    hide(heap_ok);
    hide(own);
    hide(view);
    hide(live);
    hide(loose);
    hide(h_alloc);
    hide(blk);
    hide(cls_of);
    let r = lay.rsp;
    lemma_calm(s, u, hp, r, stk, 0, 0);
    let t = lemma_heap(img, tab, z, lay, stk, u, hp, AllocFn::Alloc);
    lemma_heap_call(AllocFn::Alloc, u, t);
    let (a, b) = (t.gpr[0], cls_of(n, al));
    let q = Req::Alloc { size: n, align: al };
    assert(heap_inv(view(u, hp))) by { reveal(heap_ok); }
    theorem_served(view(u, hp), q);
    assert(granted(view(u, hp), n, al, view(t, hp), a));
    assert forall|x: int| r - stk <= x < r + 8 implies !#[trigger] loose(t, hp, x) by { if loose(t, hp, x) { lemma_loose_less(u, t, hp, n, al, x); assert(!loose(u, hp, x)); } }
    if a != 0 {
        lemma_new_block(u, t, hp, n, al, a);
        lemma_cls(n, al);
        lemma_blk_pos(b);
        if !off_block(r, stk, a, blk(b) as int) {
            let x = if a as int >= r - stk { a as int } else { r - stk };
            lemma_new_loose(u, hp, n, al, view(t, hp), a, x);
            assert(!loose(u, hp, x));
        }
    }
    t
}

// ---- what the stretches come to ----

/// The caller's saved registers that the code pushes: r15, r14, r12, rbx.
pub open spec fn saved(s: MState) -> Seq<u64> { seq![s.gpr[15], s.gpr[14], s.gpr[12], s.gpr[3]] }

pub open spec fn re_offs() -> Seq<u64> { seq![8, 16, 24, 32] }

pub open spec fn re_ask(t: ReTab, back: u64) -> WantV {
    WantV {
        ret: false,
        pc: t.alloc,
        regs: seq![(7usize, Ex::A(t.recs)), (6, Ex::V(5)), (2, Ex::V(6)), (3, Ex::V(6)), (4, Ex::S(48)), (5, Ex::V(9)), (12, Ex::V(5)), (13, Ex::V(17)), (14, Ex::V(10)), (15, Ex::V(11))],
        words: seq![(8u64, Ex::V(19)), (16, Ex::V(18)), (24, Ex::V(16)), (32, Ex::V(7)), (48, Ex::A(back))],
    }
}

/// The return, with rax from register `k`.
pub open spec fn re_ret(k: usize) -> WantV {
    WantV {
        ret: true,
        pc: 0,
        regs: seq![(0usize, Ex::V(k)), (3, Ex::V(31)), (5, Ex::V(9)), (12, Ex::V(30)), (13, Ex::V(17)), (14, Ex::V(29)), (15, Ex::V(28))],
        words: seq![],
    }
}

pub open spec fn re_words(back: u64) -> Seq<(u64, Ex)> { seq![(8u64, Ex::V(28)), (16, Ex::V(29)), (24, Ex::V(30)), (32, Ex::V(31)), (48, Ex::A(back))] }

pub open spec fn re_copy(t: ReTab, back: u64) -> WantV {
    WantV {
        ret: false,
        pc: t.cpy,
        regs: seq![(7usize, Ex::V(4)), (6, Ex::V(19)), (2, Ex::Min(18, 16)), (3, Ex::V(7)), (4, Ex::S(48)), (5, Ex::V(9)), (12, Ex::V(4)), (13, Ex::V(17)), (14, Ex::V(18)), (15, Ex::V(19))],
        words: re_words(back),
    }
}

pub open spec fn re_give(t: ReTab, back: u64) -> WantV {
    WantV {
        ret: false,
        pc: t.free,
        regs: seq![(7usize, Ex::A(t.recs)), (6, Ex::V(19)), (2, Ex::V(18)), (1, Ex::V(7)), (4, Ex::S(48)), (5, Ex::V(9)), (12, Ex::V(16)), (13, Ex::V(17))],
        words: re_words(back),
    }
}

/// **`__rust_realloc`'s code at `sym`** is these four stretches, `b` where its calls return.
pub open spec fn re_row(img: Image, t: ReTab, sym: u64, b: (u64, u64, u64)) -> bool {
    &&& tab_ok(img, t)
    &&& leap(img, 48, sym, 0, seq![], seq![(Rax::Any, re_ask(t, b.0))])
    &&& leap(img, 48, b.0, 40, re_offs(), seq![(Rax::Zero, re_ret(4)), (Rax::Not, re_copy(t, b.1))])
    &&& leap(img, 48, b.1, 40, re_offs(), seq![(Rax::Any, re_give(t, b.2))])
    &&& leap(img, 48, b.2, 40, re_offs(), seq![(Rax::Any, re_ret(16))])
}

pub open spec fn ze_ask(t: ReTab, back: u64) -> WantV {
    WantV {
        ret: false,
        pc: t.alloc,
        regs: seq![(7usize, Ex::A(t.recs)), (6, Ex::V(11)), (2, Ex::V(10)), (3, Ex::V(11)), (4, Ex::S(16)), (5, Ex::V(9)), (12, Ex::V(16)), (13, Ex::V(17)), (14, Ex::V(18)), (15, Ex::V(19))],
        words: seq![(8u64, Ex::V(7)), (16, Ex::A(back))],
    }
}

/// The return, with rax from register `k`.
pub open spec fn ze_ret(k: usize) -> WantV {
    WantV {
        ret: true,
        pc: 0,
        regs: seq![(0usize, Ex::V(k)), (3, Ex::V(28)), (5, Ex::V(9)), (12, Ex::V(16)), (13, Ex::V(17)), (14, Ex::V(18)), (15, Ex::V(19))],
        words: seq![],
    }
}

pub open spec fn ze_fill(t: ReTab, back: u64) -> WantV {
    WantV {
        ret: false,
        pc: t.set,
        regs: seq![(7usize, Ex::V(4)), (6, Ex::K(0)), (2, Ex::V(7)), (3, Ex::V(4)), (4, Ex::S(16)), (5, Ex::V(9)), (12, Ex::V(16)), (13, Ex::V(17)), (14, Ex::V(18)), (15, Ex::V(19))],
        words: seq![(8u64, Ex::V(28)), (16, Ex::A(back))],
    }
}

/// From where the allocator returns: back with null, or on to `memset`, which returns to `c`; and from there back with the block.
pub open spec fn ze_fills(img: Image, t: ReTab, b: u64, c: u64) -> bool {
    &&& leap(img, 16, b, 8, seq![8], seq![(Rax::Zero, ze_ret(4)), (Rax::Not, ze_fill(t, c))])
    &&& leap(img, 16, c, 8, seq![8], seq![(Rax::Any, ze_ret(7))])
}

/// **`__rust_alloc_zeroed`'s code at `sym`**, `b` where its first call returns.
pub open spec fn ze_row(img: Image, t: ReTab, sym: u64, b: u64) -> bool {
    &&& tab_ok(img, t)
    &&& leap(img, 16, sym, 0, seq![], seq![(Rax::Any, ze_ask(t, b))])
    &&& exists|c: u64| #[trigger] ze_fills(img, t, b, c)
}

pub proof fn lemma_vars(lay: Layout, t: MState, vals: Seq<u64>)
    requires state_ok(t),
    ensures ({
        let q = q_mid(seq![], lay, t, vals);
        &&& q.vars[0] == lay.base && q.vars[3] == lay.rsp && (forall|i: int| 4 <= i < 20 ==> #[trigger] q.vars[i] == t.gpr[i - 4])
        &&& forall|i: int| V_CUT <= i < V_CUT + vals.len() ==> #[trigger] q.vars[i] == vals[i - V_CUT]
    }),
{
}

/// One of the ways of the stretch is taken.
pub proof fn lemma_take(img: Image, z: Fix, lay: Layout, stk: u64, t: MState, pc: u64, depth: u64, offs: Seq<u64>, vals: Seq<u64>, ws: Seq<(Rax, WantV)>) -> (r: (int, MState))
    requires leap(img, stk, pc, depth, offs, ws), starts(img, z, lay, stk, t, pc, depth, offs, vals),
    ensures
        0 <= r.0 < ws.len(), rax_is(ws[r.0].0, t.gpr[0]), came_to(img, lay, stk, t, vals, r.1, ws[r.0].1), reaches(z, t, r.1),
        sits(img, z, lay, stk, r.1), aside(t, r.1, frame(lay.rsp, stk)),
{
    reveal(leap);
    let (j, u) = choose|j: int, u: MState| 0 <= j < ws.len() && #[trigger] leaps(img, z, lay, stk, t, vals, ws[j], u);
    assert(sits(img, z, lay, stk, t));
    lemma_came(img, z, lay, stk, t, vals, u, ws[j].1);
    (j, u)
}

/// The four words the code saved are in place.
pub open spec fn has_words(lay: Layout, u: MState, vals: Seq<u64>) -> bool {
    vals.len() == 4 && forall|j: int| 0 <= j < 4 ==> 8 <= #[trigger] re_offs()[j] <= 48 && le_bytes(u.mem, (lay.rsp - re_offs()[j]) as u64, 8) == vals[j]
}

/// What a function must give back to its caller, but for rax.
pub open spec fn restored(lay: Layout, s: MState, g: MState) -> bool {
    &&& g.rip == lay.ret && g.gpr[4] == wrap(lay.rsp + 8) && !g.df && g.gpr[3] == s.gpr[3] && g.gpr[5] == s.gpr[5]
    &&& forall|j: int| 12 <= j < 16 ==> #[trigger] g.gpr[j] == s.gpr[j]
}

proof fn v_ask(img: Image, lay: Layout, t: MState, vals: Seq<u64>, u: MState, tab: ReTab, back: u64)
    requires came_to(img, lay, 48, t, vals, u, re_ask(tab, back)), state_ok(t), vals.len() == 0, lay.rsp >= 48,
    ensures
        u.gpr[7] == wrap(lay.base + tab.recs), u.gpr[6] == t.gpr[1], u.gpr[2] == t.gpr[2], u.gpr[3] == t.gpr[2], u.gpr[4] == lay.rsp - 48, u.gpr[12] == t.gpr[1],
        u.gpr[14] == t.gpr[6], u.gpr[15] == t.gpr[7], u.gpr[5] == t.gpr[5], u.gpr[13] == t.gpr[13],
        has_words(lay, u, saved(t)), le_bytes(u.mem, u.gpr[4], 8) == wrap(lay.base + back), u.rip == wrap(lay.base + tab.alloc),
{
    hide(le_bytes);
    hide(loaded);
    lemma_vars(lay, t, vals);
    let w = re_ask(tab, back);
    assert(w.regs[0].0 == 7);
    assert(w.regs[1].0 == 6);
    assert(w.regs[2].0 == 2);
    assert(w.regs[3].0 == 3);
    assert(w.regs[4].0 == 4);
    assert(w.regs[5].0 == 5);
    assert(w.regs[6].0 == 12);
    assert(w.regs[7].0 == 13);
    assert(w.regs[8].0 == 14);
    assert(w.regs[9].0 == 15);
    assert(w.words[0].0 == 8);
    assert(w.words[1].0 == 16);
    assert(w.words[2].0 == 24);
    assert(w.words[3].0 == 32);
    assert(w.words[4].0 == 48);
}

proof fn v_copy(img: Image, lay: Layout, t: MState, vals: Seq<u64>, u: MState, tab: ReTab, back: u64)
    requires came_to(img, lay, 48, t, vals, u, re_copy(tab, back)), state_ok(t), vals.len() == 4, lay.rsp >= 48,
    ensures
        u.gpr[7] == t.gpr[0], u.gpr[6] == t.gpr[15], u.gpr[2] == (if t.gpr[12] < t.gpr[14] { t.gpr[12] } else { t.gpr[14] }), u.gpr[3] == t.gpr[3], u.gpr[4] == lay.rsp - 48,
        u.gpr[12] == t.gpr[0], u.gpr[14] == t.gpr[14], u.gpr[15] == t.gpr[15], u.gpr[5] == t.gpr[5], u.gpr[13] == t.gpr[13],
        has_words(lay, u, vals), le_bytes(u.mem, u.gpr[4], 8) == wrap(lay.base + back), u.rip == wrap(lay.base + tab.cpy),
{
    hide(le_bytes);
    hide(loaded);
    lemma_vars(lay, t, vals);
    let w = re_copy(tab, back);
    assert(w.regs[0].0 == 7);
    assert(w.regs[1].0 == 6);
    assert(w.regs[2].0 == 2);
    assert(w.regs[3].0 == 3);
    assert(w.regs[4].0 == 4);
    assert(w.regs[5].0 == 5);
    assert(w.regs[6].0 == 12);
    assert(w.regs[7].0 == 13);
    assert(w.regs[8].0 == 14);
    assert(w.regs[9].0 == 15);
    assert(w.words[0].0 == 8);
    assert(w.words[1].0 == 16);
    assert(w.words[2].0 == 24);
    assert(w.words[3].0 == 32);
    assert(w.words[4].0 == 48);
}

proof fn v_give(img: Image, lay: Layout, t: MState, vals: Seq<u64>, u: MState, tab: ReTab, back: u64)
    requires came_to(img, lay, 48, t, vals, u, re_give(tab, back)), state_ok(t), vals.len() == 4, lay.rsp >= 48,
    ensures
        u.gpr[7] == wrap(lay.base + tab.recs), u.gpr[6] == t.gpr[15], u.gpr[2] == t.gpr[14], u.gpr[1] == t.gpr[3], u.gpr[4] == lay.rsp - 48, u.gpr[12] == t.gpr[12], u.gpr[5] == t.gpr[5], u.gpr[13] == t.gpr[13],
        has_words(lay, u, vals), le_bytes(u.mem, u.gpr[4], 8) == wrap(lay.base + back), u.rip == wrap(lay.base + tab.free),
{
    hide(le_bytes);
    hide(loaded);
    lemma_vars(lay, t, vals);
    let w = re_give(tab, back);
    assert(w.regs[0].0 == 7);
    assert(w.regs[1].0 == 6);
    assert(w.regs[2].0 == 2);
    assert(w.regs[3].0 == 1);
    assert(w.regs[4].0 == 4);
    assert(w.regs[5].0 == 5);
    assert(w.regs[6].0 == 12);
    assert(w.regs[7].0 == 13);
    assert(w.words[0].0 == 8);
    assert(w.words[1].0 == 16);
    assert(w.words[2].0 == 24);
    assert(w.words[3].0 == 32);
    assert(w.words[4].0 == 48);
}

proof fn v_ret(img: Image, lay: Layout, t: MState, vals: Seq<u64>, u: MState, s: MState, k: usize)
    requires came_to(img, lay, 48, t, vals, u, re_ret(k)), state_ok(t), vals == saved(s), k < 20, k >= 4, s.gpr[5] == t.gpr[5], s.gpr[13] == t.gpr[13], lay.rsp >= 48,
    ensures
        restored(lay, s, u), u.gpr[0] == t.gpr[k - 4],
{
    hide(le_bytes);
    hide(loaded);
    lemma_vars(lay, t, vals);
    let w = re_ret(k);
    assert(w.regs[0].0 == 0);
    assert(w.regs[1].0 == 3);
    assert(w.regs[2].0 == 5);
    assert(w.regs[3].0 == 12);
    assert(w.regs[4].0 == 13);
    assert(w.regs[5].0 == 14);
    assert(w.regs[6].0 == 15);
}

proof fn v_zask(img: Image, lay: Layout, t: MState, vals: Seq<u64>, u: MState, tab: ReTab, back: u64)
    requires came_to(img, lay, 16, t, vals, u, ze_ask(tab, back)), state_ok(t), vals.len() == 0, lay.rsp >= 16,
    ensures
        u.gpr[7] == wrap(lay.base + tab.recs), u.gpr[6] == t.gpr[7], u.gpr[2] == t.gpr[6], u.gpr[3] == t.gpr[7], u.gpr[4] == lay.rsp - 16, u.gpr[12] == t.gpr[12], u.gpr[14] == t.gpr[14],
        u.gpr[15] == t.gpr[15], u.gpr[5] == t.gpr[5], u.gpr[13] == t.gpr[13], le_bytes(u.mem, (lay.rsp - 8) as u64, 8) == t.gpr[3], le_bytes(u.mem, u.gpr[4], 8) == wrap(lay.base + back),
        u.rip == wrap(lay.base + tab.alloc),
{
    hide(le_bytes);
    hide(loaded);
    lemma_vars(lay, t, vals);
    let w = ze_ask(tab, back);
    assert(w.regs[0].0 == 7);
    assert(w.regs[1].0 == 6);
    assert(w.regs[2].0 == 2);
    assert(w.regs[3].0 == 3);
    assert(w.regs[4].0 == 4);
    assert(w.regs[5].0 == 5);
    assert(w.regs[6].0 == 12);
    assert(w.regs[7].0 == 13);
    assert(w.regs[8].0 == 14);
    assert(w.regs[9].0 == 15);
    assert(w.words[0].0 == 8);
    assert(w.words[1].0 == 16);
}

proof fn v_zret(img: Image, lay: Layout, t: MState, vals: Seq<u64>, u: MState, s: MState, k: usize)
    requires came_to(img, lay, 16, t, vals, u, ze_ret(k)), 4 <= k < 20, state_ok(t), vals.len() == 1, vals[0] == s.gpr[3], s.gpr[5] == t.gpr[5], forall|j: int| 12 <= j < 16 ==> #[trigger] t.gpr[j] == s.gpr[j], lay.rsp >= 16,
    ensures
        restored(lay, s, u), u.gpr[0] == t.gpr[k - 4],
{
    hide(le_bytes);
    hide(loaded);
    lemma_vars(lay, t, vals);
    let w = ze_ret(k);
    assert(w.regs[0].0 == 0);
    assert(w.regs[1].0 == 3);
    assert(w.regs[2].0 == 5);
    assert(w.regs[3].0 == 12);
    assert(w.regs[4].0 == 13);
    assert(w.regs[5].0 == 14);
    assert(w.regs[6].0 == 15);
}

proof fn v_fill(img: Image, lay: Layout, t: MState, vals: Seq<u64>, u: MState, tab: ReTab, back: u64)
    requires came_to(img, lay, 16, t, vals, u, ze_fill(tab, back)), state_ok(t), vals.len() == 1, lay.rsp >= 16,
    ensures
        u.gpr[7] == t.gpr[0], u.gpr[6] == 0, u.gpr[2] == t.gpr[3], u.gpr[3] == t.gpr[0], u.gpr[4] == lay.rsp - 16, u.gpr[5] == t.gpr[5],
        le_bytes(u.mem, (lay.rsp - 8) as u64, 8) == vals[0], le_bytes(u.mem, u.gpr[4], 8) == wrap(lay.base + back),
        forall|j: int| 12 <= j < 16 ==> #[trigger] u.gpr[j] == t.gpr[j], u.rip == wrap(lay.base + tab.set),
{
    hide(le_bytes);
    hide(loaded);
    lemma_vars(lay, t, vals);
    let w = ze_fill(tab, back);
    assert(w.regs[0].0 == 7);
    assert(w.regs[1].0 == 6);
    assert(w.regs[2].0 == 2);
    assert(w.regs[3].0 == 3);
    assert(w.regs[4].0 == 4);
    assert(w.regs[5].0 == 5);
    assert(w.regs[6].0 == 12);
    assert(w.regs[7].0 == 13);
    assert(w.regs[8].0 == 14);
    assert(w.regs[9].0 == 15);
    assert(w.words[0].0 == 8);
    assert(w.words[1].0 == 16);
}

// ---- the two functions ----

/// `s` is the entry of a function that uses `stk` bytes of stack, at its first instruction.
pub open spec fn enters_at(img: Image, z: Fix, lay: Layout, stk: u64, s: MState, sym: u64) -> bool { starts(img, z, lay, stk, s, sym, 0, seq![], seq![]) }

/// The states a call goes through, and the block it asked for, 0 if there was none.
pub ghost struct Went { pub u: MState, pub t: MState, pub v: MState, pub w: MState, pub y: MState, pub f: MState, pub g: MState, pub a: u64 }

/// The request was refused: nothing but the frame and the allocator's bytes changed.
pub open spec fn turned_down(hp: u64, s: MState, u: MState, t: MState, g: MState, n: u64, al: u64, d: spec_fn(int) -> bool) -> bool {
    aside(s, u, d) && heap_call(u, t, hp, Req::Alloc { size: n, align: al }) && step(view(s, hp), Req::Alloc { size: n, align: al }).1 == 0 && aside(t, g, d)
}

/// From the entry to the first return.
#[verifier::spinoff_prover]
proof fn lemma_re_ask(img: Image, tab: ReTab, z: Fix, lay: Layout, s: MState, sym: u64, b: (u64, u64, u64), hp: u64) -> (r: (MState, MState))
    requires
        re_row(img, tab, sym, b), enters_at(img, z, lay, 48, s, sym), hp == wrap(lay.base + tab.recs), calm(s, hp, lay.rsp, 48), s.gpr[1] >= 1, s.gpr[2] >= 1,
    ensures ({
        let (u, t) = r;
        let (n2, al, a) = (s.gpr[1], s.gpr[2], t.gpr[0]);
        &&& aside(s, u, frame(lay.rsp, 48)) && heap_call(u, t, hp, Req::Alloc { size: n2, align: al }) && a == step(view(s, hp), Req::Alloc { size: n2, align: al }).1
        &&& starts(img, z, lay, 48, t, b.0, 40, re_offs(), saved(s)) && reaches(z, s, t) && calm(t, hp, lay.rsp, 48)
        &&& t.gpr[3] == al && t.gpr[12] == n2 && t.gpr[14] == s.gpr[6] && t.gpr[15] == s.gpr[7] && t.gpr[5] == s.gpr[5] && t.gpr[13] == s.gpr[13]
        &&& forall|d: int, x: u64| #[trigger] live(view(s, hp), d, x) ==> live(view(t, hp), d, x) && (a != 0 ==> a + blk(cls_of(n2, al)) <= x || x + blk(d) <= a)
        &&& a != 0 ==> live(view(t, hp), cls_of(n2, al), a) && n2 <= blk(cls_of(n2, al)) && off_block(lay.rsp, 48, a, blk(cls_of(n2, al)) as int)
    }),
{
    hide(heap_ok);
    hide(view);
    hide(live);
    hide(loose);
    hide(step);
    hide(blk);
    hide(cls_of);
    hide(loaded);
    hide(came_to);
    hide(re_ask);
    hide(heap_call);
    hide(aside);
    hide(tab_ok);
    let ws = seq![(Rax::Any, re_ask(tab, b.0))];
    let (j, u) = lemma_take(img, z, lay, 48, s, sym, 0, seq![], seq![], ws);
    assert(ws[j].1 == re_ask(tab, b.0));
    v_ask(img, lay, s, seq![], u, tab, b.0);
    let t = lemma_asked(img, tab, z, lay, 48, s, u, hp, s.gpr[1], s.gpr[2]);
    lemma_starts(img, z, lay, 48, u, t, b.0, re_offs(), saved(s));
    lemma_reaches(z, s, u, t);
    (u, t)
}

/// From the copy's arguments to the old block given back.
#[verifier::spinoff_prover]
proof fn lemma_re_move(img: Image, tab: ReTab, z: Fix, lay: Layout, s: MState, t: MState, v: MState, sym: u64, b: (u64, u64, u64), hp: u64, a: u64) -> (r: (MState, MState, MState, MState))
    requires
        re_row(img, tab, sym, b), came_to(img, lay, 48, t, saved(s), v, re_copy(tab, b.1)), sits(img, z, lay, 48, v), aside(t, v, frame(lay.rsp, 48)),
        hp == wrap(lay.base + tab.recs), calm(t, hp, lay.rsp, 48), state_ok(t), state_ok(s), s.gpr[6] >= 1, s.gpr[2] >= 1, s.gpr[1] >= 1, a == t.gpr[0],
        t.gpr[3] == s.gpr[2] && t.gpr[12] == s.gpr[1] && t.gpr[14] == s.gpr[6] && t.gpr[15] == s.gpr[7] && t.gpr[5] == s.gpr[5] && t.gpr[13] == s.gpr[13],
        live(view(t, hp), cls_of(s.gpr[6], s.gpr[2]), s.gpr[7]), live(view(t, hp), cls_of(s.gpr[1], s.gpr[2]), a), s.gpr[1] <= blk(cls_of(s.gpr[1], s.gpr[2])),
        off_block(lay.rsp, 48, a, blk(cls_of(s.gpr[1], s.gpr[2])) as int),
    ensures ({
        let (w, y, f, g) = r;
        let (n2, al, n, p) = (s.gpr[1], s.gpr[2], s.gpr[6], s.gpr[7]);
        &&& mem_post(MemFn::Memcpy, v, w) && v.gpr[7] == a && v.gpr[6] == p && v.gpr[2] == (if n2 < n { n2 } else { n })
        &&& aside(w, y, frame(lay.rsp, 48)) && heap_call(y, f, hp, Req::Free { ptr: p, size: n, align: al }) && aside(f, g, frame(lay.rsp, 48))
        &&& restored(lay, s, g) && g.gpr[0] == a && state_ok(g) && reaches(z, v, g)
    }),
{
    hide(heap_ok);
    hide(view);
    hide(live);
    hide(loose);
    hide(h_free);
    hide(blk);
    hide(cls_of);
    hide(loaded);
    hide(came_to);
    hide(re_ret);
    hide(re_copy);
    hide(re_give);
    hide(heap_call);
    hide(tab_ok);
    let (n2, al, n, p, r, vals) = (s.gpr[1], s.gpr[2], s.gpr[6], s.gpr[7], lay.rsp, saved(s));
    let (c, c2) = (cls_of(n, al), cls_of(n2, al));
    lemma_cls(n, al);
    v_copy(img, lay, t, vals, v, tab, b.1);
    lemma_calm(t, v, hp, r, 48, 0, 0);
    let w = lemma_bytes(img, tab, z, lay, 48, v, hp, MemFn::Memcpy, c2, c);
    lemma_starts(img, z, lay, 48, v, w, b.1, re_offs(), vals);
    let ws = seq![(Rax::Any, re_give(tab, b.2))];
    let (j, y) = lemma_take(img, z, lay, 48, w, b.1, 40, re_offs(), vals, ws);
    assert(ws[j].1 == re_give(tab, b.2));
    v_give(img, lay, w, vals, y, tab, b.2);
    assert(w.gpr[12] == v.gpr[12] && w.gpr[13] == v.gpr[13] && w.gpr[14] == v.gpr[14] && w.gpr[15] == v.gpr[15]);
    lemma_calm(w, y, hp, r, 48, 0, 0);
    let f = lemma_heap(img, tab, z, lay, 48, y, hp, AllocFn::Free);
    lemma_heap_call(AllocFn::Free, y, f);
    lemma_starts(img, z, lay, 48, y, f, b.2, re_offs(), vals);
    let wl = seq![(Rax::Any, re_ret(16))];
    let (i, g) = lemma_take(img, z, lay, 48, f, b.2, 40, re_offs(), vals, wl);
    assert(wl[i].1 == re_ret(16));
    assert(f.gpr[12] == y.gpr[12] && f.gpr[13] == y.gpr[13]);
    v_ret(img, lay, f, vals, g, s, 16);
    lemma_reaches(z, v, w, y);
    lemma_reaches(z, v, y, f);
    lemma_reaches(z, v, f, g);
    (w, y, f, g)
}

/// **`__rust_realloc`**: from its entry with a live block and a size that is not 0, the code returns, with what `ef_realloc` asks for done to memory.
#[verifier::spinoff_prover]
pub proof fn thm_re(img: Image, tab: ReTab, z: Fix, lay: Layout, s: MState, sym: u64, b: (u64, u64, u64), hp: u64) -> (r: Went)
    requires
        re_row(img, tab, sym, b), enters_at(img, z, lay, 48, s, sym), hp == wrap(lay.base + tab.recs), calm(s, hp, lay.rsp, 48), s.gpr[1] >= 1, s.gpr[2] >= 1, s.gpr[6] >= 1,
        live(view(s, hp), cls_of(s.gpr[6], s.gpr[2]), s.gpr[7]),
    ensures ({
        let (n2, al, n, p, d) = (s.gpr[1], s.gpr[2], s.gpr[6], s.gpr[7], frame(lay.rsp, 48));
        &&& restored(lay, s, r.g) && state_ok(r.g) && reaches(z, s, r.g) && r.g.gpr[0] == r.a && r.a == step(view(s, hp), Req::Alloc { size: n2, align: al }).1
        &&& r.a == 0 ==> turned_down(hp, s, r.u, r.t, r.g, n2, al, d)
        &&& r.a != 0 ==> moved_block(hp, s, r.u, r.t, r.v, r.w, r.y, r.f, p, n, al, n2, r.a, d) && aside(r.f, r.g, d)
    }),
{
    hide(heap_ok);
    hide(view);
    hide(live);
    hide(loose);
    hide(step);
    hide(blk);
    hide(cls_of);
    hide(loaded);
    hide(came_to);
    hide(re_ret);
    hide(re_copy);
    hide(re_give);
    hide(re_ask);
    hide(heap_call);
    hide(tab_ok);
    let (n2, al, n, p, r, vals) = (s.gpr[1], s.gpr[2], s.gpr[6], s.gpr[7], lay.rsp, saved(s));
    let (u, t) = lemma_re_ask(img, tab, z, lay, s, sym, b, hp);
    let a = t.gpr[0];
    let ws = seq![(Rax::Zero, re_ret(4)), (Rax::Not, re_copy(tab, b.1))];
    let (j, v) = lemma_take(img, z, lay, 48, t, b.0, 40, re_offs(), vals, ws);
    if a == 0 {
        assert(ws[j].1 == re_ret(4));
        v_ret(img, lay, t, vals, v, s, 4);
        lemma_reaches(z, s, t, v);
        Went { u, t, v, w: v, y: v, f: v, g: v, a }
    } else {
        assert(ws[j].1 == re_copy(tab, b.1));
        let (w, y, f, g) = lemma_re_move(img, tab, z, lay, s, t, v, sym, b, hp, a);
        lemma_reaches(z, s, t, v);
        lemma_reaches(z, s, v, g);
        lemma_there(t, hp, cls_of(n2, al), a, n2);
        lemma_cls(n, al);
        lemma_there(t, hp, cls_of(n, al), p, n);
        lemma_copied(v, w, p, a, n, n2, t, r);
        Went { u, t, v, w, y, f, g, a }
    }
}

/// `memcpy`'s bytes, as `moved_block` has them.
#[verifier::spinoff_prover]
proof fn lemma_copied(v: MState, w: MState, p: u64, a: u64, n: u64, n2: u64, t: MState, r: u64)
    requires
        mem_post(MemFn::Memcpy, v, w), v.gpr[7] == a, v.gpr[6] == p, v.gpr[2] == (if n2 < n { n2 } else { n }), aside(t, v, frame(r, 48)), n >= 1, n2 >= 1,
        is_there(t, a, n2), is_there(t, p, n),
    ensures
        w.wr == v.wr, w.mem.dom() == v.mem.dom(), forall|x: u64| v.mem.dom().contains(x) && #[trigger] w.mem[x] != v.mem[x] ==> a <= x < a + n2,
        forall|i: int| 0 <= i < n && i < n2 ==> #[trigger] w.mem[wrap(a + i)] == v.mem[wrap(p + i)],
{
    assert forall|i: int| 0 <= i < n && i < n2 implies #[trigger] w.mem[wrap(a + i)] == v.mem[wrap(p + i)] by {
        assert(t.mem.dom().contains((a + i) as u64) && t.mem.dom().contains((p + i) as u64));
        assert(wrap(a + i) == a + i && wrap(p + i) == p + i);
    }
}

/// The writes after `memset` are to the frame, so they could have come before it: the state `v2` that has them, and in which the block is as it was.
#[verifier::spinoff_prover]
proof fn lemma_filled(t: MState, v: MState, w: MState, g: MState, a: u64, n: u64, r: u64, m: int) -> (v2: MState)
    requires
        mem_post(MemFn::Memset, v, w), v.gpr[7] == a, v.gpr[6] == 0, v.gpr[2] == n, off_frame(v, w, r, 16), aside(t, v, frame(r, 16)), aside(w, g, frame(r, 16)), n >= 1,
        is_there(t, a, n), off_block(r, 16, a, m), n <= m,
    ensures
        aside(t, v2, frame(r, 16)), g.wr == v2.wr, g.mem.dom() == v2.mem.dom(), forall|x: u64| v2.mem.dom().contains(x) && #[trigger] g.mem[x] != v2.mem[x] ==> a <= x < a + n,
        forall|x: u64| a <= x < a + n ==> #[trigger] g.mem[x] == 0,
{
    let d = frame(r, 16);
    let v2 = MState { mem: Map::new(v.mem.dom(), |x: u64| if d(x as int) { g.mem[x] } else { v.mem[x] }), ..v };
    assert(v2.mem.dom() =~= v.mem.dom());
    assert forall|x: u64| a <= x < a + n implies #[trigger] g.mem[x] == 0 by {
        assert(t.mem.dom().contains(x as int as u64));
        assert(w.mem[x] == mem_byte(MemFn::Memset, v, x));
        assert(!d(x as int));
    }
    assert forall|x: u64| v2.mem.dom().contains(x) && #[trigger] g.mem[x] != v2.mem[x] implies a <= x < a + n by {
        assert(!d(x as int));
        assert(g.mem[x] == w.mem[x]);
        assert(w.mem[x] == mem_byte(MemFn::Memset, v, x));
    }
    assert forall|x: u64| t.mem.dom().contains(x) && #[trigger] v2.mem[x] != t.mem[x] implies d(x as int) && t.wr.contains(x) by {
        if d(x as int) { assert(w.mem[x] == v.mem[x]); if g.mem[x] == w.mem[x] { assert(v.mem[x] != t.mem[x]); } }
        else { assert(v.mem[x] != t.mem[x]); }
    }
    v2
}

/// `[a, a + n)` does not wrap and is mapped.
pub open spec fn is_there(t: MState, a: u64, n: u64) -> bool { a + n <= u64::MAX && forall|x: int| a <= x < a + n ==> #[trigger] t.mem.dom().contains(x as u64) }

proof fn lemma_there(t: MState, hp: u64, b: int, a: u64, n: u64)
    requires heap_ok(t, hp), live(view(t, hp), b, a), 1 <= n <= blk(b),
    ensures is_there(t, a, n),
{
    lemma_block_not_own(t, hp, b, a, a + n - 1);
    assert forall|x: int| a <= x < a + n implies #[trigger] t.mem.dom().contains(x as u64) by { lemma_block_not_own(t, hp, b, a, x); }
}

/// **`__rust_alloc_zeroed`**: from its entry with a size that is not 0, the code returns, with a block of zeros or a refusal.
#[verifier::spinoff_prover]
pub proof fn thm_ze(img: Image, tab: ReTab, z: Fix, lay: Layout, s: MState, sym: u64, b: u64, hp: u64) -> (r: Went)
    requires
        ze_row(img, tab, sym, b), enters_at(img, z, lay, 16, s, sym), hp == wrap(lay.base + tab.recs), calm(s, hp, lay.rsp, 16), s.gpr[7] >= 1, s.gpr[6] >= 1,
    ensures ({
        let (n, al, d) = (s.gpr[7], s.gpr[6], frame(lay.rsp, 16));
        &&& restored(lay, s, r.g) && state_ok(r.g) && reaches(z, s, r.g) && r.g.gpr[0] == r.a && r.a == step(view(s, hp), Req::Alloc { size: n, align: al }).1
        &&& r.a == 0 ==> turned_down(hp, s, r.u, r.t, r.g, n, al, d)
        &&& r.a != 0 ==> got_block(hp, s, r.u, r.t, r.v, r.g, n, al, r.a, d) && forall|x: u64| r.a <= x < r.a + n ==> #[trigger] r.g.mem[x] == 0
    }),
{
    hide(heap_ok);
    hide(view);
    hide(live);
    hide(loose);
    hide(step);
    hide(blk);
    hide(cls_of);
    hide(loaded);
    hide(came_to);
    hide(ze_ret);
    hide(ze_ask);
    hide(ze_fill);
    hide(heap_call);
    hide(tab_ok);
    let (n, al, r, vals) = (s.gpr[7], s.gpr[6], lay.rsp, seq![s.gpr[3]]);
    let wa = seq![(Rax::Any, ze_ask(tab, b))];
    let (i, u) = lemma_take(img, z, lay, 16, s, sym, 0, seq![], seq![], wa);
    assert(wa[i].1 == ze_ask(tab, b));
    v_zask(img, lay, s, seq![], u, tab, b);
    let t = lemma_asked(img, tab, z, lay, 16, s, u, hp, n, al);
    let a = t.gpr[0];
    lemma_starts(img, z, lay, 16, u, t, b, seq![8], vals);
    lemma_reaches(z, s, u, t);
    let c = choose|c: u64| #[trigger] ze_fills(img, tab, b, c);
    let ws = seq![(Rax::Zero, ze_ret(4)), (Rax::Not, ze_fill(tab, c))];
    let (j, v) = lemma_take(img, z, lay, 16, t, b, 8, seq![8], vals, ws);
    lemma_reaches(z, s, t, v);
    assert(t.gpr[5] == s.gpr[5] && t.gpr[12] == s.gpr[12] && t.gpr[13] == s.gpr[13] && t.gpr[14] == s.gpr[14] && t.gpr[15] == s.gpr[15]);
    if a == 0 {
        assert(ws[j].1 == ze_ret(4));
        v_zret(img, lay, t, vals, v, s, 4);
        Went { u, t, v, w: v, y: v, f: v, g: v, a }
    } else {
        assert(ws[j].1 == ze_fill(tab, c));
        v_fill(img, lay, t, vals, v, tab, c);
        lemma_calm(t, v, hp, r, 16, 0, 0);
        let w = lemma_bytes(img, tab, z, lay, 16, v, hp, MemFn::Memset, cls_of(n, al), 0);
        lemma_starts(img, z, lay, 16, v, w, c, seq![8], vals);
        let wr = seq![(Rax::Any, ze_ret(7))];
        let (i, g) = lemma_take(img, z, lay, 16, w, c, 8, seq![8], vals, wr);
        assert(wr[i].1 == ze_ret(7));
        assert(w.gpr[3] == v.gpr[3] && w.gpr[5] == v.gpr[5] && w.gpr[12] == v.gpr[12] && w.gpr[13] == v.gpr[13] && w.gpr[14] == v.gpr[14] && w.gpr[15] == v.gpr[15]);
        v_zret(img, lay, w, vals, g, s, 7);
        lemma_reaches(z, s, v, w);
        lemma_reaches(z, s, w, g);
        lemma_there(t, hp, cls_of(n, al), a, n);
        lemma_cls(n, al);
        let v2 = lemma_filled(t, v, w, g, a, n, r, blk(cls_of(n, al)) as int);
        Went { u, t, v: v2, w: g, y: g, f: g, g, a }
    }
}

// ---- the check ----

fn re_ask_x(t: &ReTab, back: u64) -> (w: Want)
    ensures w@ == re_ask(*t, back),
{
    let w = Want { ret: false, pc: t.alloc, regs: vec![(7usize, Ex::A(t.recs)), (6, Ex::V(5)), (2, Ex::V(6)), (3, Ex::V(6)), (4, Ex::S(48)), (5, Ex::V(9)), (12, Ex::V(5)), (13, Ex::V(17)), (14, Ex::V(10)), (15, Ex::V(11))], words: vec![(8u64, Ex::V(19)), (16, Ex::V(18)), (24, Ex::V(16)), (32, Ex::V(7)), (48, Ex::A(back))] };
    proof { assert(w@ =~= re_ask(*t, back)); }
    w
}

fn re_ret_x(k: usize) -> (w: Want)
    ensures w@ == re_ret(k),
{
    let w = Want { ret: true, pc: 0, regs: vec![(0usize, Ex::V(k)), (3, Ex::V(31)), (5, Ex::V(9)), (12, Ex::V(30)), (13, Ex::V(17)), (14, Ex::V(29)), (15, Ex::V(28))], words: Vec::new() };
    proof { assert(w@ =~= re_ret(k)); }
    w
}

fn re_copy_x(t: &ReTab, back: u64) -> (w: Want)
    ensures w@ == re_copy(*t, back),
{
    let w = Want { ret: false, pc: t.cpy, regs: vec![(7usize, Ex::V(4)), (6, Ex::V(19)), (2, Ex::Min(18, 16)), (3, Ex::V(7)), (4, Ex::S(48)), (5, Ex::V(9)), (12, Ex::V(4)), (13, Ex::V(17)), (14, Ex::V(18)), (15, Ex::V(19))], words: vec![(8u64, Ex::V(28)), (16, Ex::V(29)), (24, Ex::V(30)), (32, Ex::V(31)), (48, Ex::A(back))] };
    proof { assert(w@ =~= re_copy(*t, back)); }
    w
}

fn re_give_x(t: &ReTab, back: u64) -> (w: Want)
    ensures w@ == re_give(*t, back),
{
    let w = Want { ret: false, pc: t.free, regs: vec![(7usize, Ex::A(t.recs)), (6, Ex::V(19)), (2, Ex::V(18)), (1, Ex::V(7)), (4, Ex::S(48)), (5, Ex::V(9)), (12, Ex::V(16)), (13, Ex::V(17))], words: vec![(8u64, Ex::V(28)), (16, Ex::V(29)), (24, Ex::V(30)), (32, Ex::V(31)), (48, Ex::A(back))] };
    proof { assert(w@ =~= re_give(*t, back)); }
    w
}

fn ze_ask_x(t: &ReTab, back: u64) -> (w: Want)
    ensures w@ == ze_ask(*t, back),
{
    let w = Want { ret: false, pc: t.alloc, regs: vec![(7usize, Ex::A(t.recs)), (6, Ex::V(11)), (2, Ex::V(10)), (3, Ex::V(11)), (4, Ex::S(16)), (5, Ex::V(9)), (12, Ex::V(16)), (13, Ex::V(17)), (14, Ex::V(18)), (15, Ex::V(19))], words: vec![(8u64, Ex::V(7)), (16, Ex::A(back))] };
    proof { assert(w@ =~= ze_ask(*t, back)); }
    w
}

fn ze_ret_x(k: usize) -> (w: Want)
    ensures w@ == ze_ret(k),
{
    let w = Want { ret: true, pc: 0, regs: vec![(0usize, Ex::V(k)), (3, Ex::V(28)), (5, Ex::V(9)), (12, Ex::V(16)), (13, Ex::V(17)), (14, Ex::V(18)), (15, Ex::V(19))], words: Vec::new() };
    proof { assert(w@ =~= ze_ret(k)); }
    w
}

fn ze_fill_x(t: &ReTab, back: u64) -> (w: Want)
    ensures w@ == ze_fill(*t, back),
{
    let w = Want { ret: false, pc: t.set, regs: vec![(7usize, Ex::V(4)), (6, Ex::K(0)), (2, Ex::V(7)), (3, Ex::V(4)), (4, Ex::S(16)), (5, Ex::V(9)), (12, Ex::V(16)), (13, Ex::V(17)), (14, Ex::V(18)), (15, Ex::V(19))], words: vec![(8u64, Ex::V(28)), (16, Ex::A(back))] };
    proof { assert(w@ =~= ze_fill(*t, back)); }
    w
}

pub fn tab_ok_x(img: &Image, t: &ReTab) -> (r: bool)
    ensures r ==> tab_ok(*img, *t),
{
    let (a, f, c, m) = (alloc_code_x(), free_code_x(), cpy_code_x(), set_code_x());
    holds_x(img, t.alloc, &a) && holds_x(img, t.free, &f) && holds_x(img, t.cpy, &c) && holds_x(img, t.set, &m)
}

fn re_1(img: &Image, t: &ReTab, stops: &Vec<u64>, sym: u64, b: u64) -> (r: bool)
    requires segs_apart(*img),
    ensures r ==> leap(*img, 48, sym, 0, seq![], seq![(Rax::Any, re_ask(*t, b))]),
{
    let w = vec![(Rax::Any, re_ask_x(t, b))];
    let offs: Vec<u64> = Vec::new();
    proof { assert(wants_v(w@) =~= seq![(Rax::Any, re_ask(*t, b))]); assert(offs@ =~= seq![]); }
    check_leap(img, 48, sym, 0, &offs, stops, &w)
}

fn re_2(img: &Image, t: &ReTab, stops: &Vec<u64>, at: u64, b: u64) -> (r: bool)
    requires segs_apart(*img),
    ensures r ==> leap(*img, 48, at, 40, re_offs(), seq![(Rax::Zero, re_ret(4)), (Rax::Not, re_copy(*t, b))]),
{
    let w = vec![(Rax::Zero, re_ret_x(4)), (Rax::Not, re_copy_x(t, b))];
    let offs: Vec<u64> = vec![8, 16, 24, 32];
    proof { assert(wants_v(w@) =~= seq![(Rax::Zero, re_ret(4)), (Rax::Not, re_copy(*t, b))]); assert(offs@ =~= re_offs()); }
    check_leap(img, 48, at, 40, &offs, stops, &w)
}

fn re_3(img: &Image, t: &ReTab, stops: &Vec<u64>, at: u64, b: u64) -> (r: bool)
    requires segs_apart(*img),
    ensures r ==> leap(*img, 48, at, 40, re_offs(), seq![(Rax::Any, re_give(*t, b))]),
{
    let w = vec![(Rax::Any, re_give_x(t, b))];
    let offs: Vec<u64> = vec![8, 16, 24, 32];
    proof { assert(wants_v(w@) =~= seq![(Rax::Any, re_give(*t, b))]); assert(offs@ =~= re_offs()); }
    check_leap(img, 48, at, 40, &offs, stops, &w)
}

fn re_4(img: &Image, stops: &Vec<u64>, at: u64) -> (r: bool)
    requires segs_apart(*img),
    ensures r ==> leap(*img, 48, at, 40, re_offs(), seq![(Rax::Any, re_ret(16))]),
{
    let w = vec![(Rax::Any, re_ret_x(16))];
    let offs: Vec<u64> = vec![8, 16, 24, 32];
    proof { assert(wants_v(w@) =~= seq![(Rax::Any, re_ret(16))]); assert(offs@ =~= re_offs()); }
    check_leap(img, 48, at, 40, &offs, stops, &w)
}

/// `__rust_realloc` is at `sym`. The places its calls return to, which are the result, are read from the code and then checked.
pub fn check_realloc(img: &Image, t: &ReTab, sym: u64) -> (r: Option<(u64, u64, u64)>)
    ensures r matches Some(b) ==> re_row(*img, *t, sym, b),
{
    hide(img_ok);
    hide(tab_ok);
    if !img_ok_x(img) || !tab_ok_x(img, t) { return None; }
    proof { assert(segs_apart(*img)) by { reveal(img_ok); } }
    let stops: Vec<u64> = vec![t.alloc, t.free, t.cpy, t.set];
    let (none, offs): (Vec<u64>, Vec<u64>) = (Vec::new(), vec![8, 16, 24, 32]);
    let b0 = match back_of(img, 48, sym, 0, &none, &stops) { Some(b) => b, None => return None };
    let b1 = match back_of(img, 48, b0, 40, &offs, &stops) { Some(b) => b, None => return None };
    let b2 = match back_of(img, 48, b1, 40, &offs, &stops) { Some(b) => b, None => return None };
    let ok = re_1(img, t, &stops, sym, b0) && re_2(img, t, &stops, b0, b1) && re_3(img, t, &stops, b1, b2) && re_4(img, &stops, b2);
    if ok { Some((b0, b1, b2)) } else { None }
}

fn ze_1(img: &Image, t: &ReTab, stops: &Vec<u64>, sym: u64, b: u64) -> (r: bool)
    requires segs_apart(*img),
    ensures r ==> leap(*img, 16, sym, 0, seq![], seq![(Rax::Any, ze_ask(*t, b))]),
{
    let w = vec![(Rax::Any, ze_ask_x(t, b))];
    let offs: Vec<u64> = Vec::new();
    proof { assert(wants_v(w@) =~= seq![(Rax::Any, ze_ask(*t, b))]); assert(offs@ =~= seq![]); }
    check_leap(img, 16, sym, 0, &offs, stops, &w)
}

fn ze_2(img: &Image, t: &ReTab, stops: &Vec<u64>, at: u64, back: u64) -> (r: bool)
    requires segs_apart(*img),
    ensures r ==> leap(*img, 16, at, 8, seq![8], seq![(Rax::Zero, ze_ret(4)), (Rax::Not, ze_fill(*t, back))]),
{
    let w = vec![(Rax::Zero, ze_ret_x(4)), (Rax::Not, ze_fill_x(t, back))];
    let offs: Vec<u64> = vec![8];
    proof { assert(wants_v(w@) =~= seq![(Rax::Zero, ze_ret(4)), (Rax::Not, ze_fill(*t, back))]); assert(offs@ =~= seq![8]); }
    check_leap(img, 16, at, 8, &offs, stops, &w)
}

fn ze_3(img: &Image, stops: &Vec<u64>, at: u64) -> (r: bool)
    requires segs_apart(*img),
    ensures r ==> leap(*img, 16, at, 8, seq![8], seq![(Rax::Any, ze_ret(7))]),
{
    let w = vec![(Rax::Any, ze_ret_x(7))];
    let offs: Vec<u64> = vec![8];
    proof { assert(wants_v(w@) =~= seq![(Rax::Any, ze_ret(7))]); assert(offs@ =~= seq![8]); }
    check_leap(img, 16, at, 8, &offs, stops, &w)
}

/// `__rust_alloc_zeroed` is at `sym`.
pub fn check_zeroed(img: &Image, t: &ReTab, sym: u64) -> (r: Option<u64>)
    ensures r matches Some(b) ==> ze_row(*img, *t, sym, b),
{
    hide(img_ok);
    hide(tab_ok);
    if !img_ok_x(img) || !tab_ok_x(img, t) { return None; }
    proof { assert(segs_apart(*img)) by { reveal(img_ok); } }
    let stops: Vec<u64> = vec![t.alloc, t.free, t.cpy, t.set];
    let (none, offs): (Vec<u64>, Vec<u64>) = (Vec::new(), vec![8]);
    let b = match back_of(img, 16, sym, 0, &none, &stops) { Some(b) => b, None => return None };
    let c = match back_of(img, 16, b, 8, &offs, &stops) { Some(c) => c, None => return None };
    let ok = ze_1(img, t, &stops, sym, b) && ze_2(img, t, &stops, b, c) && ze_3(img, &stops, c);
    proof { if ok { assert(ze_fills(*img, *t, b, c)); } }
    if ok { Some(b) } else { None }
}

} // verus!

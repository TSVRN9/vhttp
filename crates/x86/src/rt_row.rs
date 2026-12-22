//! **The four allocator functions of the compiled code** (docs/x86/runtime.md §6), `__rust_alloc`, `__rust_dealloc`, `__rust_alloc_zeroed` and
//! `__rust_realloc`, as calls inside a longer run: what the machine has done when one of them returns. `rt_seg` walks their own
//! instructions between the calls; the contracts of the allocator and of the byte routines go between. The image may have any code there that
//! does this: the addresses and the shape below are hints that `check_seg` confirms.
#[cfg(verus_keep_ghost)]
use crate::abi::sysv_ret;
use crate::alloc::{AllocFn, AllocTab};
#[cfg(verus_keep_ghost)]
use crate::alloc::{alloc_code_of, alloc_leak, alloc_post, alloc_pre, alloc_pubs, alloc_sym, req_of, req_ok};
#[cfg(verus_keep_ghost)]
use crate::alloc_rep::*;
#[cfg(verus_keep_ghost)]
use crate::alloc_run::{lemma_alloc, lemma_free};
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::ef_wrote::{lemma_own_same, lemma_own_there, own_kept};
#[cfg(verus_keep_ghost)]
use crate::eff_abi::loose;
use crate::elf::Image;
#[cfg(verus_keep_ghost)]
use crate::elf::loaded;
#[cfg(verus_keep_ghost)]
use crate::mem::{mem_code, mem_post, mem_pre, mem_sym, within, MemFn};
use crate::mem::MemTab;
#[cfg(verus_keep_ghost)]
use crate::mem_img::{holds, img_ok, lemma_holds};
use crate::mem_img::{cpy_code_x, holds_x, img_ok_x, set_code_x};
#[cfg(verus_keep_ghost)]
use crate::mem_run::*;
use crate::rt_code::{alloc_code_x, free_code_x};
#[cfg(verus_keep_ghost)]
use crate::rt_glue_end::lemma_still_loaded;
use crate::rt_seg::*;
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step_rg::lemma_wrap_id;
use heap::model::*;
use vstd::prelude::*;

verus! {

/// The assembly's symbols: the allocator, the byte routines and the allocator's records.
#[derive(Clone, Copy)]
pub struct Asms { pub heap: AllocTab, pub mem: MemTab, pub recs: u64 }

/// The addresses of the four.
#[derive(Clone, Copy)]
pub struct Rust4 { pub alloc: u64, pub dealloc: u64, pub zeroed: u64, pub realloc: u64 }

pub open spec fn asms_in(img: Image, t: Asms) -> bool {
    &&& forall|f: AllocFn| holds(img, #[trigger] alloc_sym(t.heap, f), alloc_code_of(f))
    &&& holds(img, t.mem.memset, mem_code(MemFn::Memset)) && holds(img, t.mem.memcpy, mem_code(MemFn::Memcpy))
}

// ---- what a call does ----

/// The run goes from `s` to `t` without a system call.
#[verifier::opaque]
pub open spec fn to(z: Fix, s: MState, t: MState) -> bool { exists|tr: Seq<Leak>, n: nat| #[trigger] goes(z, s, t, tr, n) }

/// The function's stack, and its return address, are neither the allocator's nor free memory of its areas.
pub open spec fn clear(stk: u64, top: u64, recs: u64, s: MState) -> bool { forall|x: int| top - stk <= x < top + 8 ==> !#[trigger] loose(s, recs, x) }

/// The run `z` enters the function at `sym` in `s`.
pub open spec fn called(img: Image, sym: u64, stk: u64, recs: u64, z: Fix, s: MState) -> bool {
    on(img, stk, z, s.gpr[4], s) && s.rip == sym && heap_ok(s, recs) && clear(stk, s.gpr[4], recs, s)
}

/// It has returned in `t`, for the caller as the psABI has it.
pub open spec fn over(img: Image, stk: u64, z: Fix, s: MState, t: MState) -> bool { to(z, s, t) && sysv_ret(s, t) && on(img, stk, z, s.gpr[4], t) }

/// `t` has `b`'s memory, but for `n` bytes 0 at `r` and what the function left below its `rsp`.
pub open spec fn filled(stk: u64, top: u64, b: MState, t: MState, r: u64, n: u64) -> bool {
    &&& t.mem.dom() == b.mem.dom() && t.wr == b.wr
    &&& forall|x: u64| !(top - stk <= x < top) ==> #[trigger] t.mem[x] == if within(x as int, r, n) { 0 } else { b.mem[x] }
}

/// `t` has `b`'s memory, but for a copy of the `n` bytes at `p` at `r`, and the same.
pub open spec fn copied(stk: u64, top: u64, b: MState, t: MState, r: u64, p: u64, n: u64) -> bool {
    &&& t.mem.dom() == b.mem.dom() && t.wr == b.wr
    &&& forall|x: u64| !(top - stk <= x < top) ==> #[trigger] t.mem[x] == if within(x as int, r, n) { b.mem[(p + (x - r)) as u64] } else { b.mem[x] }
}

/// `alloc_zeroed(size, align)`: the request is served, and a block given is filled.
pub open spec fn zeroed(stk: u64, recs: u64, s: MState, a: MState, b: MState, t: MState) -> bool {
    let (top, r) = (s.gpr[4], Req::Alloc { size: s.gpr[7], align: s.gpr[6] });
    &&& low(stk, top, s, a) && heap_call(a, b, recs, r) && t.gpr[0] == step(view(s, recs), r).1
    &&& if t.gpr[0] == 0 { low(stk, top, b, t) } else { filled(stk, top, b, t, t.gpr[0], s.gpr[7]) }
}

pub open spec fn min(a: u64, b: u64) -> u64 { if a < b { a } else { b } }

/// `realloc(p, old, align, new)`: the request for the new size is served; if it is given a block, the bytes that fit are copied and the old block is given back.
pub open spec fn moved(stk: u64, recs: u64, s: MState, a: MState, b: MState, c: MState, d: MState, t: MState) -> bool {
    let (top, p, old, al, new) = (s.gpr[4], s.gpr[7], s.gpr[6], s.gpr[2], s.gpr[1]);
    let r = Req::Alloc { size: new, align: al };
    &&& low(stk, top, s, a) && heap_call(a, b, recs, r) && t.gpr[0] == step(view(s, recs), r).1
    &&& if t.gpr[0] == 0 { low(stk, top, b, t) } else {
        copied(stk, top, b, c, t.gpr[0], p, min(new, old)) && heap_call(c, d, recs, Req::Free { ptr: p, size: old, align: al }) && low(stk, top, d, t)
    }
}

/// The stack each uses.
pub const Z_STK: u64 = 16;

pub const R_STK: u64 = 48;

pub open spec fn alloc_row(img: Image, sym: u64, recs: u64) -> bool {
    forall|z: Fix, s: MState| #[trigger] called(img, sym, 0, recs, z, s) && s.gpr[7] >= 1 && s.gpr[6] >= 1 ==> exists|t: MState| #[trigger] over(img, 0, z, s, t)
        && heap_call(s, t, recs, Req::Alloc { size: s.gpr[7], align: s.gpr[6] }) && t.gpr[0] == step(view(s, recs), Req::Alloc { size: s.gpr[7], align: s.gpr[6] }).1
}

pub open spec fn dealloc_row(img: Image, sym: u64, recs: u64) -> bool {
    forall|z: Fix, s: MState| #[trigger] called(img, sym, 0, recs, z, s) && req_ok(view(s, recs), Req::Free { ptr: s.gpr[7], size: s.gpr[6], align: s.gpr[2] }) ==>
        exists|t: MState| #[trigger] over(img, 0, z, s, t) && heap_call(s, t, recs, Req::Free { ptr: s.gpr[7], size: s.gpr[6], align: s.gpr[2] })
}

pub open spec fn zeroed_row(img: Image, sym: u64, recs: u64) -> bool {
    forall|z: Fix, s: MState| #[trigger] called(img, sym, Z_STK, recs, z, s) && s.gpr[7] >= 1 && s.gpr[6] >= 1 ==>
        exists|a: MState, b: MState, t: MState| #[trigger] zeroed(Z_STK, recs, s, a, b, t) && over(img, Z_STK, z, s, t)
}

/// The old block is live, and the function's stack is not in it.
pub open spec fn old_ok(stk: u64, recs: u64, s: MState) -> bool {
    &&& req_ok(view(s, recs), Req::Free { ptr: s.gpr[7], size: s.gpr[6], align: s.gpr[2] })
    &&& forall|x: int| s.gpr[4] - stk <= x < s.gpr[4] + 8 ==> !#[trigger] within(x, s.gpr[7], s.gpr[6])
}

pub open spec fn realloc_row(img: Image, sym: u64, recs: u64) -> bool {
    forall|z: Fix, s: MState| #[trigger] called(img, sym, R_STK, recs, z, s) && old_ok(R_STK, recs, s) && s.gpr[1] >= 1 ==>
        exists|a: MState, b: MState, c: MState, d: MState, t: MState| #[trigger] moved(R_STK, recs, s, a, b, c, d, t) && over(img, R_STK, z, s, t)
}

/// **The rows of the four.**
pub open spec fn rust4_ok(img: Image, t: Asms, r: Rust4) -> bool {
    alloc_row(img, r.alloc, t.recs) && dealloc_row(img, r.dealloc, t.recs) && zeroed_row(img, r.zeroed, t.recs) && realloc_row(img, r.realloc, t.recs)
}

// ---- runs ----

proof fn lemma_to_trans(z: Fix, a: MState, b: MState, c: MState)
    requires to(z, a, b), to(z, b, c),
    ensures to(z, a, c),
{
    reveal(to);
    let (t1, n1) = choose|tr: Seq<Leak>, n: nat| #[trigger] goes(z, a, b, tr, n);
    let (t2, n2) = choose|tr: Seq<Leak>, n: nat| #[trigger] goes(z, b, c, tr, n);
    lemma_goes_trans(z, a, b, c, t1, n1, t2, n2);
}

/// One segment.
#[verifier::spinoff_prover]
proof fn lemma_go(img: Image, stk: u64, c: Ct, ds: Seq<Ct>, z: Fix, top: u64, v: Seq<u64>, s: MState) -> (r: (int, MState))
    requires seg(img, stk, v.len(), c, ds), on(img, stk, z, top, s), at_ct(c, top, v, s),
    ensures 0 <= r.0 < ds.len(), to(z, s, r.1), at_ct(ds[r.0], top, v, r.1), on(img, stk, z, top, r.1), low(stk, top, s, r.1),
{
    hide(on);
    hide(at_ct);
    hide(low);
    reveal(seg);
    reveal(to);
    assert(reaches(img, stk, ds, z, top, v, s));
    let (k, u, tr, n) = choose|k: int, u: MState, tr: Seq<Leak>, n: nat| 0 <= k < ds.len() && #[trigger] comes(img, stk, ds[k], z, top, v, s, u, tr, n);
    (k, u)
}

/// The allocator does not see its callers' stacks.
#[verifier::spinoff_prover]
proof fn lemma_low_heap(stk: u64, top: u64, recs: u64, s: MState, u: MState)
    requires heap_ok(s, recs), clear(stk, top, recs, s), low(stk, top, s, u),
    ensures heap_ok(u, recs), view(u, recs) == view(s, recs), clear(stk, top, recs, u), forall|a: int| #[trigger] own(u, recs, a) == own(s, recs, a),
{
    hide(heap_ok);
    hide(own);
    hide(view);
    assert(own_kept(s, u, recs)) by {
        assert forall|a: u64| #[trigger] own(s, recs, a as int) implies u.mem[a] == s.mem[a] by { assert(loose(s, recs, a as int)); }
    }
    lemma_own_same(s, u, recs);
}

/// `on` goes over to a state whose memory differs in writable bytes.
#[verifier::spinoff_prover]
proof fn lemma_on_kept(img: Image, stk: u64, z: Fix, top: u64, s: MState, u: MState)
    requires
        on(img, stk, z, top, s), u.mem.dom() == s.mem.dom(), u.wr == s.wr, state_ok(u), !u.df,
        forall|a: u64| s.mem.dom().contains(a) && !s.wr.contains(a) ==> #[trigger] u.mem[a] == s.mem[a],
    ensures on(img, stk, z, top, u),
{
    hide(loaded);
    lemma_still_loaded(img, 0, s, u);
}

pub open spec fn frame_same(u: MState, b: MState, top: u64) -> bool { forall|x: u64| u.gpr[4] <= x < top + 8 ==> #[trigger] b.mem[x] == u.mem[x] }

/// The allocator, from its entry `u` to its return.
#[verifier::spinoff_prover]
proof fn lemma_heap_fn(img: Image, t: Asms, f: AllocFn, stk: u64, z: Fix, top: u64, u: MState) -> (b: MState)
    requires
        asms_in(img, t), on(img, stk, z, top, u), u.rip == alloc_sym(t.heap, f), u.gpr[7] == t.recs, top - stk <= u.gpr[4] <= top,
        heap_ok(u, t.recs), clear(stk, top, t.recs, u), req_ok(view(u, t.recs), req_of(f, u)),
    ensures to(z, u, b), sysv_ret(u, b), heap_call(u, b, t.recs, req_of(f, u)), f is Alloc ==> b.gpr[0] == step(view(u, t.recs), req_of(f, u)).1, on(img, stk, z, top, b), frame_same(u, b, top),
{
    hide(loaded);
    hide(holds);
    hide(alloc_code_of);
    hide(heap_ok);
    hide(view);
    hide(own);
    hide(alloc_leak);
    hide(step);
    let recs = t.recs;
    let sp = u.gpr[4];
    let y = Fix { sp, at: u.rip, bs: alloc_code_of(f), ..z };
    lemma_wrap_id(u.rip);
    let _ = alloc_sym(t.heap, f);
    lemma_holds(img, u.rip, y, 0, u);
    lemma_wrap_id((z.rsp0 + 8) as u64);
    assert(mapped(u, sp, 8) && forall|k: int| 0 <= k < 8 ==> !own(u, recs, #[trigger] wrap(sp + k) as int)) by {
        assert forall|k: int| 0 <= k < 8 implies u.mem.dom().contains(#[trigger] wrap(sp + k)) && !own(u, recs, wrap(sp + k) as int) by {
            let x = (sp + k) as u64;
            lemma_wrap_id(x);
            assert(top - stk <= x < top + 8);
            assert(!loose(u, recs, x as int));
            if x < top { assert(u.mem.dom().contains(x)); } else { assert(u.mem.dom().contains(x)); }
        }
    }
    assert(alloc_pre(f, u));
    let (m, b) = lemma_heap_run(f, y, u);
    lemma_heap_call(f, u, b);
    let tr = alloc_leak(f, y.at, sp, alloc_pubs(f, u));
    crate::rt_glue_end::lemma_goes_as(y, z, u, b, tr, m);
    assert(to(z, u, b)) by { reveal(to); }
    assert forall|a: u64| u.mem.dom().contains(a) && !u.wr.contains(a) implies #[trigger] b.mem[a] == u.mem[a] by { if own(u, recs, a as int) { lemma_own_there(u, recs, a); } }
    lemma_on_kept(img, stk, z, top, u, b);
    assert(frame_same(u, b, top)) by {
        assert forall|x: u64| u.gpr[4] <= x < top + 8 implies #[trigger] b.mem[x] == u.mem[x] by { assert(!loose(u, recs, x as int)); assert(u.mem.dom().contains(x)); }
    }
    b
}

proof fn lemma_heap_run(f: AllocFn, y: Fix, u: MState) -> (r: (nat, MState))
    requires inside(y, u), u.rip == y.at, y.sp == u.gpr[4], y.bs == alloc_code_of(f), alloc_pre(f, u),
    ensures goes(y, u, r.1, alloc_leak(f, y.at, u.gpr[4], alloc_pubs(f, u)), r.0), alloc_post(f, u, r.1), state_ok(r.1),
{
    hide(alloc_pre);
    hide(alloc_post);
    hide(alloc_leak);
    hide(code_in);
    match f { AllocFn::Alloc => lemma_alloc(y, u), AllocFn::Free => lemma_free(y, u) }
}

/// A byte routine that writes `n` bytes at `d`, off the frame.
#[verifier::spinoff_prover]
proof fn lemma_mem_fn(img: Image, t: Asms, f: MemFn, stk: u64, z: Fix, top: u64, u: MState) -> (b: MState)
    requires
        asms_in(img, t), f is Memset || f is Memcpy, on(img, stk, z, top, u), u.rip == mem_sym(t.mem, f), top - stk <= u.gpr[4] <= top, mem_pre(f, u),
        forall|x: u64| u.gpr[7] <= x < u.gpr[7] + u.gpr[2] ==> #[trigger] u.wr.contains(x), forall|x: int| u.gpr[4] <= x < top + 8 ==> !#[trigger] within(x, u.gpr[7], u.gpr[2]),
    ensures to(z, u, b), mem_post(f, u, b), on(img, stk, z, top, b), frame_same(u, b, top),
{
    hide(loaded);
    hide(holds);
    hide(mem_code);
    hide(mem_pre);
    let sp = u.gpr[4];
    let y = Fix { sp, at: u.rip, bs: mem_code(f), ..z };
    lemma_wrap_id(u.rip);
    lemma_holds(img, u.rip, y, 0, u);
    lemma_wrap_id((z.rsp0 + 8) as u64);
    let (tr, m, b) = lemma_mem_run(f, y, u);
    crate::rt_glue_end::lemma_goes_as(y, z, u, b, tr, m);
    assert(to(z, u, b)) by { reveal(to); }
    lemma_on_kept(img, stk, z, top, u, b);
    assert forall|x: u64| sp <= x < top + 8 implies #[trigger] b.mem[x] == u.mem[x] by { assert(!within(x as int, u.gpr[7], u.gpr[2])); }
    b
}

proof fn lemma_mem_run(f: MemFn, y: Fix, u: MState) -> (r: (Seq<Leak>, nat, MState))
    requires f is Memset || f is Memcpy, inside(y, u), u.rip == y.at, y.bs == mem_code(f), mem_pre(f, u),
    ensures goes(y, u, r.2, r.0, r.1), mem_post(f, u, r.2), state_ok(r.2),
{
    hide(mem_pre);
    hide(mem_post);
    hide(code_in);
    let (m, b) = if f is Memset { crate::mem_set::lemma_set(y, u) } else { crate::mem_cpy::lemma_cpy(y, u, f) };
    let tr = if f is Memset { crate::mem_set::set_leak(y.at, u.gpr[4], u.gpr[7], u.gpr[2]) } else { crate::mem_cpy::cpy_leak(y.at, u.gpr[4], u.gpr[7], u.gpr[6], u.gpr[2]) };
    lemma_goesa_goes(y, u, b, tr, m);
    (tr, m, b)
}

// ---- cuts around a call ----

pub open spec fn saved(r: u8) -> bool { r == 3 || r == 5 || 12 <= r < 16 }

/// `k` does not speak of the value `rk`.
pub open spec fn plain(k: Kn, rk: Option<u8>) -> bool { rk matches Some(x) ==> match k { Kn::V(i) => i != x, Kn::C(_) => true, Kn::Min(i, j) => i != x && j != x } }

/// `c` is the cut after the call that `d` is the entry of; the result is the value `rk`.
pub open spec fn resumes(d: Ct, c: Ct, rk: Option<u8>, stk: u64) -> bool {
    &&& !d.ret && !c.ret && c.z is None && 8 <= d.down <= stk && c.down == d.down - 8 && d.stk@.contains((d.down, Kn::C(c.pc)))
    &&& forall|j: int| 0 <= j < c.stk@.len() ==> d.stk@.contains(#[trigger] c.stk@[j]) && 8 <= c.stk@[j].0 <= d.down && plain(c.stk@[j].1, rk)
    &&& forall|j: int| 0 <= j < c.g@.len() ==> {
        let x = #[trigger] c.g@[j];
        (rk is Some && x == (0u8, Kn::V(rk->Some_0))) || (saved(x.0) && d.g@.contains(x) && plain(x.1, rk))
    }
}

pub open spec fn with_v(v: Seq<u64>, rk: Option<u8>, x: u64) -> Seq<u64> { match rk { Some(k) => v.update(k as int, x), None => v } }

proof fn lemma_plain(k: Kn, rk: Option<u8>, v: Seq<u64>, x: u64)
    requires plain(k, rk), rk matches Some(i) ==> i < v.len(),
    ensures kn(with_v(v, rk, x), k) == kn(v, k),
{
}

proof fn lemma_slot(k: Seq<(u64, Kn)>, top: u64, v: Seq<u64>, s: MState, x: (u64, Kn))
    requires slots_at(k, top, v, s), k.contains(x),
    ensures le_bytes(s.mem, (top - x.0) as u64, 8) == kn(v, x.1),
{
    let i = choose|i: int| 0 <= i < k.len() && k[i] == x;
}

/// A register's value.
proof fn lemma_says(g: Seq<(u8, Kn)>, v: Seq<u64>, s: MState, r: u8, k: Kn)
    requires regs_at(g, v, s), g.contains((r, k)),
    ensures s.gpr[r as int] == kn(v, k),
{
    let i = choose|i: int| 0 <= i < g.len() && g[i] == (r, k);
}

#[verifier::spinoff_prover]
proof fn lemma_resume(d: Ct, c: Ct, rk: Option<u8>, stk: u64, top: u64, v: Seq<u64>, u: MState, b: MState)
    requires resumes(d, c, rk, stk), at_ct(d, top, v, u), sysv_ret(u, b), frame_same(u, b, top), stk <= top <= u64::MAX - 8, rk matches Some(i) ==> i < v.len(),
    ensures at_ct(c, top, with_v(v, rk, b.gpr[0]), b),
{
    let w = with_v(v, rk, b.gpr[0]);
    lemma_slot(d.stk@, top, v, u, (d.down, Kn::C(c.pc)));
    lemma_wrap_id((u.gpr[4] + 8) as u64);
    assert forall|j: int| 0 <= j < c.stk@.len() implies le_bytes(b.mem, (top - (#[trigger] c.stk@[j]).0) as u64, 8) == kn(w, c.stk@[j].1) by {
        let x = c.stk@[j];
        lemma_slot(d.stk@, top, v, u, x);
        lemma_plain(x.1, rk, v, b.gpr[0]);
        lemma_le_same(u.mem, b.mem, (top - x.0) as u64, 8);
    }
    assert forall|j: int| 0 <= j < c.g@.len() implies b.gpr[(#[trigger] c.g@[j]).0 as int] == kn(w, c.g@[j].1) by {
        let x = c.g@[j];
        if !(rk is Some && x == (0u8, Kn::V(rk->Some_0))) {
            lemma_says(d.g@, v, u, x.0, x.1);
            lemma_plain(x.1, rk, v, b.gpr[0]);
        }
    }
}

/// The callee-saved registers have the values of the entry.
pub open spec fn saves(d: Ct) -> bool { forall|r: u8| #[trigger] saved(r) ==> d.g@.contains((r, Kn::V(r))) }

pub open spec fn says(d: Ct, r: u8, k: Kn) -> bool { d.g@.contains((r, k)) }

/// The cut at a function's entry: the named values are its registers.
pub open spec fn entry_ct(c: Ct, sym: u64) -> bool {
    !c.ret && c.pc == sym && c.down == 0 && c.stk@.len() == 0 && c.z is None && forall|j: int| 0 <= j < c.g@.len() ==> (#[trigger] c.g@[j]).0 < 16 && c.g@[j].1 == Kn::V(c.g@[j].0)
}

/// The values of a run: the registers at entry, and what the allocator answered.
pub open spec fn vs(s: MState, r: u64) -> Seq<u64> { s.gpr.push(r) }

pub const NV: u8 = 17;

pub const RK: u8 = 16;

proof fn lemma_vs(s: MState, r: u64)
    requires state_ok(s),
    ensures vs(s, 0).len() == NV, with_v(vs(s, 0), Some(RK), r) == vs(s, r), forall|i: u8| i < 16 ==> #[trigger] kn(vs(s, r), Kn::V(i)) == s.gpr[i as int], kn(vs(s, r), Kn::V(RK)) == r,
{
    assert(with_v(vs(s, 0), Some(RK), r) =~= vs(s, r));
}

/// Back in the function's caller.
#[verifier::spinoff_prover]
proof fn lemma_over(d: Ct, s: MState, r: u64, t: MState)
    requires d.ret, saves(d), at_ct(d, s.gpr[4], vs(s, r), t), state_ok(s), !t.df, forall|x: u64| s.gpr[4] <= x < s.gpr[4] + 8 ==> #[trigger] t.mem[x] == s.mem[x], s.gpr[4] + 8 <= u64::MAX,
    ensures sysv_ret(s, t),
{
    lemma_vs(s, r);
    lemma_le_same(s.mem, t.mem, s.gpr[4], 8);
    lemma_wrap_id((s.gpr[4] + 8) as u64);
    lemma_saved_at(d, s, r, t);
}

proof fn lemma_saved_at(d: Ct, s: MState, r: u64, t: MState)
    requires saves(d), regs_at(d.g@, vs(s, r), t), state_ok(s),
    ensures t.gpr[3] == s.gpr[3], t.gpr[5] == s.gpr[5], forall|j: int| 12 <= j < 16 ==> #[trigger] t.gpr[j] == s.gpr[j],
{
    lemma_vs(s, r);
    assert forall|j: int| j == 3 || j == 5 || 12 <= j < 16 implies #[trigger] t.gpr[j] == s.gpr[j] by {
        assert(saved(j as u8));
        lemma_says(d.g@, vs(s, r), t, j as u8, Kn::V(j as u8));
    }
}

/// The start of every row: one segment from the entry.
#[verifier::spinoff_prover]
proof fn lemma_first(img: Image, sym: u64, stk: u64, recs: u64, c: Ct, ds: Seq<Ct>, z: Fix, s: MState) -> (u: MState)
    requires called(img, sym, stk, recs, z, s), entry_ct(c, sym), ds.len() == 1, seg(img, stk, NV as nat, c, ds),
    ensures
        to(z, s, u), at_ct(ds[0], s.gpr[4], vs(s, 0), u), on(img, stk, z, s.gpr[4], u), low(stk, s.gpr[4], s, u),
        heap_ok(u, recs), view(u, recs) == view(s, recs), clear(stk, s.gpr[4], recs, u), forall|a: int| #[trigger] own(u, recs, a) == own(s, recs, a),
{
    hide(loaded);
    hide(heap_ok);
    hide(low);
    hide(clear);
    hide(own);
    hide(view);
    let (top, v) = (s.gpr[4], vs(s, 0));
    lemma_vs(s, 0);
    assert(at_ct(c, top, v, s));
    let (k, u) = lemma_go(img, stk, c, ds, z, top, v, s);
    lemma_low_heap(stk, top, recs, s, u);
    u
}

// ---- __rust_alloc, __rust_dealloc ----

/// What the cut at the allocator's entry says, for a jump there with the caller's stack.
pub open spec fn tail_ct(d: Ct, t: Asms, f: AllocFn) -> bool {
    &&& !d.ret && d.down == 0 && d.pc == alloc_sym(t.heap, f) && saves(d) && says(d, 7, Kn::C(t.recs)) && says(d, 6, Kn::V(7)) && says(d, 2, Kn::V(6))
    &&& f is Free ==> says(d, 1, Kn::V(2))
}

#[verifier::spinoff_prover]
proof fn lemma_tail_call(img: Image, t: Asms, f: AllocFn, sym: u64, c: Ct, ds: Seq<Ct>, z: Fix, s: MState) -> (b: MState)
    requires
        asms_in(img, t), called(img, sym, 0, t.recs, z, s), entry_ct(c, sym), ds.len() == 1, seg(img, 0, NV as nat, c, ds), tail_ct(ds[0], t, f),
        req_ok(view(s, t.recs), if f is Alloc { Req::Alloc { size: s.gpr[7], align: s.gpr[6] } } else { Req::Free { ptr: s.gpr[7], size: s.gpr[6], align: s.gpr[2] } }),
    ensures
        over(img, 0, z, s, b),
        heap_call(s, b, t.recs, if f is Alloc { Req::Alloc { size: s.gpr[7], align: s.gpr[6] } } else { Req::Free { ptr: s.gpr[7], size: s.gpr[6], align: s.gpr[2] } }),
        f is Alloc ==> b.gpr[0] == step(view(s, t.recs), Req::Alloc { size: s.gpr[7], align: s.gpr[6] }).1,
{
    hide(loaded);
    hide(asms_in);
    hide(heap_ok);
    hide(view);
    hide(own);
    hide(step);
    let (top, v, d) = (s.gpr[4], vs(s, 0), ds[0]);
    let u = lemma_first(img, sym, 0, t.recs, c, ds, z, s);
    lemma_vs(s, 0);
    lemma_says(d.g@, v, u, 7, Kn::C(t.recs));
    lemma_says(d.g@, v, u, 6, Kn::V(7));
    lemma_says(d.g@, v, u, 2, Kn::V(6));
    if f is Free { lemma_says(d.g@, v, u, 1, Kn::V(2)); }
    let b = lemma_heap_fn(img, t, f, 0, z, top, u);
    lemma_to_trans(z, s, u, b);
    lemma_saved_at(d, s, 0, u);
    assert(u.mem =~= s.mem);
    b
}

// ---- memory after the allocator ----

/// The block just given: its bytes may be written, and are neither the allocator's nor of the frame.
#[verifier::spinoff_prover]
proof fn lemma_given(stk: u64, top: u64, recs: u64, a: MState, b: MState, size: u64, al: u64, r: u64)
    requires
        heap_ok(a, recs), clear(stk, top, recs, a), size >= 1, al >= 1, heap_call(a, b, recs, Req::Alloc { size, align: al }), r == step(view(a, recs), Req::Alloc { size, align: al }).1, r != 0,
    ensures
        r + size <= u64::MAX, clear(stk, top, recs, b),
        forall|x: u64| r <= x < r + size ==> #[trigger] b.mem.dom().contains(x) && b.wr.contains(x) && !own(b, recs, x as int),
        forall|x: int| top - stk <= x < top + 8 ==> !#[trigger] within(x, r, size),
{
    hide(heap_ok);
    hide(own);
    hide(view);
    hide(loose);
    lemma_new_block(a, b, recs, size, al, r);
    let k = cls_of(size, al);
    assert forall|x: u64| r <= x < r + size implies #[trigger] b.mem.dom().contains(x) && b.wr.contains(x) && !own(b, recs, x as int) by { lemma_block_not_own(b, recs, k, r, x as int); }
    assert forall|x: int| top - stk <= x < top + 8 implies !#[trigger] within(x, r, size) by {
        if within(x, r, size) { lemma_new_loose(a, recs, size, al, view(b, recs), r, x); assert(!loose(a, recs, x)); }
    }
    assert forall|x: int| top - stk <= x < top + 8 implies !#[trigger] loose(b, recs, x) by {
        if loose(b, recs, x) { lemma_loose_less(a, b, recs, size, al, x); assert(!loose(a, recs, x)); }
    }
}

/// `n` bytes at `a`, all mapped, and none of the return address's.
proof fn lemma_range(s: MState, a: u64, n: nat)
    requires a + n <= u64::MAX, forall|x: u64| a <= x < a + n ==> #[trigger] s.mem.dom().contains(x),
    ensures mapped(s, a, n), (forall|x: u64| a <= x < a + n ==> #[trigger] s.mem.dom().contains(x) && s.wr.contains(x)) ==> writable(s, a, n),
{
    assert forall|k: int| 0 <= k < n implies s.mem.dom().contains(#[trigger] wrap(a + k)) by { lemma_wrap_id((a + k) as u64); assert(s.mem.dom().contains((a + k) as u64)); }
    if forall|x: u64| a <= x < a + n ==> #[trigger] s.mem.dom().contains(x) && s.wr.contains(x) {
        assert forall|k: int| 0 <= k < n implies s.wr.contains(#[trigger] wrap(a + k)) by { lemma_wrap_id((a + k) as u64); assert(s.mem.dom().contains((a + k) as u64)); }
    }
}

/// The preconditions of a byte routine that writes `n` bytes at `d`, a part of the new block.
#[verifier::spinoff_prover]
proof fn lemma_mem_pre(img: Image, f: MemFn, stk: u64, z: Fix, top: u64, u: MState)
    requires
        f is Memset || f is Memcpy, on(img, stk, z, top, u), top - stk <= u.gpr[4] <= top, u.gpr[7] + u.gpr[2] <= u64::MAX,
        forall|x: u64| u.gpr[7] <= x < u.gpr[7] + u.gpr[2] ==> #[trigger] u.mem.dom().contains(x) && u.wr.contains(x),
        forall|x: int| top - stk <= x < top + 8 ==> !#[trigger] within(x, u.gpr[7], u.gpr[2]),
        f is Memcpy ==> u.gpr[6] + u.gpr[2] <= u64::MAX && forall|x: u64| u.gpr[6] <= x < u.gpr[6] + u.gpr[2] ==> #[trigger] u.mem.dom().contains(x),
    ensures mem_pre(f, u),
{
    hide(loaded);
    let (d, q, n, sp) = (u.gpr[7], u.gpr[6], u.gpr[2], u.gpr[4]);
    lemma_range(u, d, n as nat);
    if f is Memcpy { lemma_range(u, q, n as nat); }
    lemma_range(u, sp, 8);
    assert forall|k: int| 0 <= k < 8 implies !within(#[trigger] wrap(sp + k) as int, d, n) by { lemma_wrap_id((sp + k) as u64); }
}

// ---- __rust_alloc_zeroed ----

/// The cuts: at `rt_alloc`; at `memset`, by a jump; back in the caller.
pub open spec fn z_cts(d1: Ct, c1: Ct, d2: Ct, d3: Ct, t: Asms) -> bool {
    &&& d1.pc == t.heap.alloc && resumes(d1, c1, Some(RK), Z_STK) && says(d1, 7, Kn::C(t.recs)) && says(d1, 6, Kn::V(7)) && says(d1, 2, Kn::V(6))
    &&& !d2.ret && d2.pc == t.mem.memset && d2.down == 0 && saves(d2) && says(d2, 7, Kn::V(RK)) && says(d2, 6, Kn::C(0)) && says(d2, 2, Kn::V(7)) && d2.z == Some((RK, false))
    &&& d3.ret && saves(d3) && says(d3, 0, Kn::V(RK)) && d3.z == Some((RK, true))
}

/// `memset` fills the block and returns for the function.
#[verifier::spinoff_prover]
proof fn lemma_fill(img: Image, t: Asms, z: Fix, s: MState, a: MState, b: MState, u: MState, d: Ct) -> (e: MState)
    requires
        asms_in(img, t), state_ok(s), on(img, Z_STK, z, s.gpr[4], u), low(Z_STK, s.gpr[4], b, u), heap_ok(a, t.recs), clear(Z_STK, s.gpr[4], t.recs, a),
        s.gpr[7] >= 1, s.gpr[6] >= 1, heap_call(a, b, t.recs, Req::Alloc { size: s.gpr[7], align: s.gpr[6] }), b.gpr[0] == step(view(a, t.recs), Req::Alloc { size: s.gpr[7], align: s.gpr[6] }).1,
        !d.ret, d.pc == t.mem.memset, d.down == 0, saves(d), says(d, 7, Kn::V(RK)), says(d, 6, Kn::C(0)), says(d, 2, Kn::V(7)), d.z == Some((RK, false)),
        at_ct(d, s.gpr[4], vs(s, b.gpr[0]), u), forall|x: u64| s.gpr[4] <= x < s.gpr[4] + 8 ==> #[trigger] u.mem[x] == s.mem[x],
    ensures to(z, u, e), sysv_ret(s, e), on(img, Z_STK, z, s.gpr[4], e), e.gpr[0] == b.gpr[0], b.gpr[0] != 0, filled(Z_STK, s.gpr[4], b, e, b.gpr[0], s.gpr[7]),
{
    hide(loaded);
    hide(asms_in);
    hide(heap_ok);
    hide(heap_call);
    hide(clear);
    hide(own);
    hide(view);
    hide(step);
    hide(mem_pre);
    let (top, r, n) = (s.gpr[4], b.gpr[0], s.gpr[7]);
    let v = vs(s, r);
    lemma_vs(s, r);
    lemma_says(d.g@, v, u, 7, Kn::V(RK));
    lemma_says(d.g@, v, u, 6, Kn::C(0));
    lemma_says(d.g@, v, u, 2, Kn::V(7));
    lemma_given(Z_STK, top, t.recs, a, b, n, s.gpr[6], r);
    assert forall|x: u64| r <= x < r + n implies #[trigger] u.mem.dom().contains(x) && u.wr.contains(x) by { assert(b.mem.dom().contains(x)); }
    lemma_mem_pre(img, MemFn::Memset, Z_STK, z, top, u);
    assert forall|x: u64| r <= x < r + n implies #[trigger] u.wr.contains(x) by { assert(u.mem.dom().contains(x)); }
    let e = lemma_mem_fn(img, t, MemFn::Memset, Z_STK, z, top, u);
    lemma_saved_at(d, s, r, u);
    lemma_le_same(s.mem, u.mem, top, 8);
    e
}

#[verifier::spinoff_prover]
proof fn lemma_zeroed(img: Image, t: Asms, sym: u64, c0: Ct, s1: Seq<Ct>, c1: Ct, s2: Seq<Ct>, z: Fix, s: MState)
    requires
        asms_in(img, t), called(img, sym, Z_STK, t.recs, z, s), s.gpr[7] >= 1, s.gpr[6] >= 1, entry_ct(c0, sym), s1.len() == 1, s2.len() == 2, z_cts(s1[0], c1, s2[0], s2[1], t),
        seg(img, Z_STK, NV as nat, c0, s1), seg(img, Z_STK, NV as nat, c1, s2),
    ensures exists|a: MState, b: MState, t2: MState| #[trigger] zeroed(Z_STK, t.recs, s, a, b, t2) && over(img, Z_STK, z, s, t2),
{
    hide(loaded);
    hide(asms_in);
    hide(heap_ok);
    hide(own);
    hide(view);
    hide(step);
    hide(clear);
    hide(resumes);
    let (top, recs, d1) = (s.gpr[4], t.recs, s1[0]);
    let v0 = vs(s, 0);
    let a = lemma_first(img, sym, Z_STK, recs, c0, s1, z, s);
    lemma_vs(s, 0);
    assert(8 <= d1.down <= Z_STK && !d1.ret) by { reveal(resumes); }
    lemma_says(d1.g@, v0, a, 7, Kn::C(recs));
    lemma_says(d1.g@, v0, a, 6, Kn::V(7));
    lemma_says(d1.g@, v0, a, 2, Kn::V(6));
    let b = lemma_heap_fn(img, t, AllocFn::Alloc, Z_STK, z, top, a);
    let r = b.gpr[0];
    let v = vs(s, r);
    lemma_vs(s, r);
    lemma_resume(d1, c1, Some(RK), Z_STK, top, v0, a, b);
    let (k, u) = lemma_go(img, Z_STK, c1, s2, z, top, v, b);
    lemma_to_trans(z, s, a, b);
    lemma_to_trans(z, s, b, u);
    assert forall|x: u64| top <= x < top + 8 implies #[trigger] u.mem[x] == s.mem[x] by { assert(b.mem[x] == a.mem[x]); }
    if k == 0 {
        let e = lemma_fill(img, t, z, s, a, b, u, s2[0]);
        lemma_to_trans(z, s, u, e);
        assert(zeroed(Z_STK, recs, s, a, b, e));
    } else {
        let d = s2[1];
        lemma_says(d.g@, v, u, 0, Kn::V(RK));
        lemma_over(d, s, r, u);
        assert(zeroed(Z_STK, recs, s, a, b, u));
    }
}

// ---- __rust_realloc ----

/// The cuts: at `rt_alloc`, at `memcpy`, at `rt_free`, back in the caller, with the first request refused or not.
pub open spec fn r_cts(d1: Ct, c1: Ct, d2: Ct, c2: Ct, d3: Ct, c3: Ct, d4: Ct, d5: Ct, t: Asms) -> bool {
    &&& d1.pc == t.heap.alloc && resumes(d1, c1, Some(RK), R_STK) && says(d1, 7, Kn::C(t.recs)) && says(d1, 6, Kn::V(1)) && says(d1, 2, Kn::V(2))
    &&& d2.pc == t.mem.memcpy && resumes(d2, c2, None, R_STK) && says(d2, 7, Kn::V(RK)) && says(d2, 6, Kn::V(7)) && says(d2, 2, Kn::Min(1, 6)) && d2.z == Some((RK, false))
    &&& d3.pc == t.heap.free && resumes(d3, c3, None, R_STK) && says(d3, 7, Kn::C(t.recs)) && says(d3, 6, Kn::V(7)) && says(d3, 2, Kn::V(6)) && says(d3, 1, Kn::V(2))
    &&& d4.ret && saves(d4) && says(d4, 0, Kn::V(RK))
    &&& d5.ret && saves(d5) && says(d5, 0, Kn::V(RK)) && d5.z == Some((RK, true))
}

/// The old block's bytes are mapped, before and after the new one is given.
#[verifier::spinoff_prover]
proof fn lemma_old(recs: u64, a: MState, b: MState, p: u64, old: u64, al: u64, size: u64)
    requires heap_ok(a, recs), req_ok(view(a, recs), Req::Free { ptr: p, size: old, align: al }), size >= 1, heap_call(a, b, recs, Req::Alloc { size, align: al }), step(view(a, recs), Req::Alloc { size, align: al }).1 != 0,
    ensures p + old <= u64::MAX, forall|x: u64| p <= x < p + old ==> #[trigger] b.mem.dom().contains(x), req_ok(view(b, recs), Req::Free { ptr: p, size: old, align: al }),
{
    hide(heap_ok);
    hide(own);
    hide(view);
    let (k, r) = (cls_of(old, al), step(view(a, recs), Req::Alloc { size, align: al }).1);
    lemma_cls(old, al);
    lemma_new_block(a, b, recs, size, al, r);
    assert(live(view(b, recs), k, p) == live(view(a, recs), k, p));
    lemma_block_not_own(a, recs, k, p, p + old - 1);
    assert forall|x: u64| p <= x < p + old implies #[trigger] b.mem.dom().contains(x) by { lemma_block_not_own(a, recs, k, p, x as int); }
}

/// From the block's being given to `memcpy`'s return.
#[verifier::spinoff_prover]
proof fn lemma_copy(img: Image, t: Asms, z: Fix, s: MState, a: MState, b: MState, u: MState, d: Ct) -> (e: MState)
    requires
        asms_in(img, t), state_ok(s), on(img, R_STK, z, s.gpr[4], u), low(R_STK, s.gpr[4], b, u), heap_ok(a, t.recs), clear(R_STK, s.gpr[4], t.recs, a), view(a, t.recs) == view(s, t.recs),
        s.gpr[1] >= 1, old_ok(R_STK, t.recs, s), heap_call(a, b, t.recs, Req::Alloc { size: s.gpr[1], align: s.gpr[2] }), b.gpr[0] == step(view(a, t.recs), Req::Alloc { size: s.gpr[1], align: s.gpr[2] }).1,
        !d.ret, d.pc == t.mem.memcpy, 8 <= d.down <= R_STK, says(d, 7, Kn::V(RK)), says(d, 6, Kn::V(7)), says(d, 2, Kn::Min(1, 6)), d.z == Some((RK, false)),
        at_ct(d, s.gpr[4], vs(s, b.gpr[0]), u),
    ensures
        to(z, u, e), sysv_ret(u, e), on(img, R_STK, z, s.gpr[4], e), frame_same(u, e, s.gpr[4]), b.gpr[0] != 0, copied(R_STK, s.gpr[4], b, e, b.gpr[0], s.gpr[7], min(s.gpr[1], s.gpr[6])),
        heap_ok(e, t.recs), clear(R_STK, s.gpr[4], t.recs, e), req_ok(view(e, t.recs), Req::Free { ptr: s.gpr[7], size: s.gpr[6], align: s.gpr[2] }),
{
    hide(loaded);
    hide(asms_in);
    hide(heap_ok);
    hide(heap_call);
    hide(own);
    hide(view);
    hide(step);
    hide(mem_pre);
    hide(loose);
    let (top, r, n, recs) = (s.gpr[4], b.gpr[0], min(s.gpr[1], s.gpr[6]), t.recs);
    let (p, old, al, new) = (s.gpr[7], s.gpr[6], s.gpr[2], s.gpr[1]);
    let v = vs(s, r);
    lemma_vs(s, r);
    lemma_says(d.g@, v, u, 7, Kn::V(RK));
    lemma_says(d.g@, v, u, 6, Kn::V(7));
    lemma_says(d.g@, v, u, 2, Kn::Min(1, 6));
    assert(u.gpr[2] == n);
    lemma_given(R_STK, top, recs, a, b, new, al, r);
    lemma_old(recs, a, b, p, old, al, new);
    assert forall|x: int| top - R_STK <= x < top + 8 implies !#[trigger] within(x, r, n) by { assert(!within(x, r, new)); }
    assert forall|x: u64| r <= x < r + n implies #[trigger] u.mem.dom().contains(x) && u.wr.contains(x) by { assert(b.mem.dom().contains(x)); }
    assert forall|x: u64| p <= x < p + n implies #[trigger] u.mem.dom().contains(x) by { assert(b.mem.dom().contains(x)); }
    lemma_mem_pre(img, MemFn::Memcpy, R_STK, z, top, u);
    assert forall|x: u64| r <= x < r + n implies #[trigger] u.wr.contains(x) by { assert(u.mem.dom().contains(x)); }
    let e = lemma_mem_fn(img, t, MemFn::Memcpy, R_STK, z, top, u);
    assert(heap_ok(b, recs)) by { reveal(heap_call); }
    lemma_low_heap(R_STK, top, recs, b, u);
    assert(own_kept(u, e, recs)) by {
        assert forall|x: u64| #[trigger] own(u, recs, x as int) implies e.mem[x] == u.mem[x] by { if within(x as int, r, n) { assert(b.mem.dom().contains(x)); } }
    }
    lemma_own_same(u, e, recs);
    assert forall|x: u64| !(top - R_STK <= x < top) implies #[trigger] e.mem[x] == if within(x as int, r, n) { b.mem[(p + (x - r)) as u64] } else { b.mem[x] } by {
        if within(x as int, r, n) { let y = (p + (x - r)) as u64; assert(within(y as int, p, old)); assert(!(top - R_STK <= y < top)); assert(u.mem[y] == b.mem[y]); }
    }
    e
}

/// From `memcpy`'s return to the end.
#[verifier::spinoff_prover]
proof fn lemma_give_back(img: Image, t: Asms, z: Fix, s: MState, r: u64, e: MState, c2: Ct, s3: Seq<Ct>, c3: Ct, s4: Seq<Ct>) -> (q: (MState, MState, MState))
    requires
        asms_in(img, t), state_ok(s), on(img, R_STK, z, s.gpr[4], e), at_ct(c2, s.gpr[4], vs(s, r), e), s3.len() == 1, s4.len() == 1,
        seg(img, R_STK, NV as nat, c2, s3), seg(img, R_STK, NV as nat, c3, s4), heap_ok(e, t.recs), clear(R_STK, s.gpr[4], t.recs, e), req_ok(view(e, t.recs), Req::Free { ptr: s.gpr[7], size: s.gpr[6], align: s.gpr[2] }),
        s3[0].pc == t.heap.free, resumes(s3[0], c3, None, R_STK), says(s3[0], 7, Kn::C(t.recs)), says(s3[0], 6, Kn::V(7)), says(s3[0], 2, Kn::V(6)), says(s3[0], 1, Kn::V(2)),
        s4[0].ret, saves(s4[0]), says(s4[0], 0, Kn::V(RK)), forall|x: u64| s.gpr[4] <= x < s.gpr[4] + 8 ==> #[trigger] e.mem[x] == s.mem[x],
    ensures
        to(z, e, q.2), sysv_ret(s, q.2), on(img, R_STK, z, s.gpr[4], q.2), q.2.gpr[0] == r, low(R_STK, s.gpr[4], e, q.0),
        heap_call(q.0, q.1, t.recs, Req::Free { ptr: s.gpr[7], size: s.gpr[6], align: s.gpr[2] }), low(R_STK, s.gpr[4], q.1, q.2),
{
    hide(loaded);
    hide(asms_in);
    hide(heap_ok);
    hide(own);
    hide(view);
    hide(step);
    hide(resumes);
    hide(req_ok);
    hide(clear);
    let (top, recs, d3, v) = (s.gpr[4], t.recs, s3[0], vs(s, r));
    lemma_vs(s, r);
    let (_, c) = lemma_go(img, R_STK, c2, s3, z, top, v, e);
    lemma_low_heap(R_STK, top, recs, e, c);
    assert(8 <= d3.down <= R_STK && !d3.ret) by { reveal(resumes); }
    lemma_says(d3.g@, v, c, 7, Kn::C(recs));
    lemma_says(d3.g@, v, c, 6, Kn::V(7));
    lemma_says(d3.g@, v, c, 2, Kn::V(6));
    lemma_says(d3.g@, v, c, 1, Kn::V(2));
    let f = lemma_heap_fn(img, t, AllocFn::Free, R_STK, z, top, c);
    lemma_resume(d3, c3, None, R_STK, top, v, c, f);
    let (_, w) = lemma_go(img, R_STK, c3, s4, z, top, v, f);
    lemma_to_trans(z, e, c, f);
    lemma_to_trans(z, e, f, w);
    lemma_says(s4[0].g@, v, w, 0, Kn::V(RK));
    assert forall|x: u64| top <= x < top + 8 implies #[trigger] w.mem[x] == s.mem[x] by { assert(f.mem[x] == c.mem[x]); assert(c.mem[x] == e.mem[x]); }
    lemma_over(s4[0], s, r, w);
    (c, f, w)
}

#[verifier::spinoff_prover]
proof fn lemma_realloc(img: Image, t: Asms, sym: u64, c0: Ct, s1: Seq<Ct>, c1: Ct, s2: Seq<Ct>, c2: Ct, s3: Seq<Ct>, c3: Ct, s4: Seq<Ct>, z: Fix, s: MState)
    requires
        asms_in(img, t), called(img, sym, R_STK, t.recs, z, s), old_ok(R_STK, t.recs, s), s.gpr[1] >= 1, entry_ct(c0, sym), s1.len() == 1, s2.len() == 2, s3.len() == 1, s4.len() == 1,
        r_cts(s1[0], c1, s2[0], c2, s3[0], c3, s4[0], s2[1], t),
        seg(img, R_STK, NV as nat, c0, s1), seg(img, R_STK, NV as nat, c1, s2), seg(img, R_STK, NV as nat, c2, s3), seg(img, R_STK, NV as nat, c3, s4),
    ensures exists|a: MState, b: MState, c: MState, d: MState, t2: MState| #[trigger] moved(R_STK, t.recs, s, a, b, c, d, t2) && over(img, R_STK, z, s, t2),
{
    hide(loaded);
    hide(asms_in);
    hide(heap_ok);
    hide(own);
    hide(view);
    hide(step);
    hide(clear);
    hide(resumes);
    let (top, recs, d1) = (s.gpr[4], t.recs, s1[0]);
    let v0 = vs(s, 0);
    let a = lemma_first(img, sym, R_STK, recs, c0, s1, z, s);
    lemma_vs(s, 0);
    assert(8 <= d1.down <= R_STK && !d1.ret && 8 <= s2[0].down <= R_STK && !s2[0].ret) by { reveal(resumes); }
    lemma_says(d1.g@, v0, a, 7, Kn::C(recs));
    lemma_says(d1.g@, v0, a, 6, Kn::V(1));
    lemma_says(d1.g@, v0, a, 2, Kn::V(2));
    let b = lemma_heap_fn(img, t, AllocFn::Alloc, R_STK, z, top, a);
    let r = b.gpr[0];
    let v = vs(s, r);
    lemma_vs(s, r);
    lemma_resume(d1, c1, Some(RK), R_STK, top, v0, a, b);
    let (k, u) = lemma_go(img, R_STK, c1, s2, z, top, v, b);
    lemma_to_trans(z, s, a, b);
    lemma_to_trans(z, s, b, u);
    assert forall|x: u64| top <= x < top + 8 implies #[trigger] u.mem[x] == s.mem[x] by { assert(b.mem[x] == a.mem[x]); }
    if k == 0 {
        let e = lemma_copy(img, t, z, s, a, b, u, s2[0]);
        lemma_resume(s2[0], c2, None, R_STK, top, v, u, e);
        assert forall|x: u64| top <= x < top + 8 implies #[trigger] e.mem[x] == s.mem[x] by { assert(e.mem[x] == u.mem[x]); }
        let (c, d, w) = lemma_give_back(img, t, z, s, r, e, c2, s3, c3, s4);
        lemma_to_trans(z, s, u, e);
        lemma_to_trans(z, s, e, w);
        assert(moved(R_STK, recs, s, a, b, c, d, w));
    } else {
        let d = s2[1];
        lemma_says(d.g@, v, u, 0, Kn::V(RK));
        lemma_over(d, s, r, u);
        assert(moved(R_STK, recs, s, a, b, b, b, u));
    }
}

// ---- the check ----

fn kn_eq(a: Kn, b: Kn) -> (r: bool)
    ensures r == (a == b),
{
    match (a, b) { (Kn::V(i), Kn::V(j)) => i == j, (Kn::C(i), Kn::C(j)) => i == j, (Kn::Min(i, k), Kn::Min(j, l)) => i == j && k == l, _ => false }
}

fn says_x(d: &Ct, r: u8, k: Kn) -> (b: bool)
    ensures b ==> says(*d, r, k),
{
    let mut i: usize = 0;
    while i < d.g.len()
        decreases d.g@.len() - i,
    {
        if d.g[i].0 == r && kn_eq(d.g[i].1, k) { proof { assert(d.g@[i as int] == (r, k)); } return true; }
        i += 1;
    }
    false
}

fn saves_x(d: &Ct) -> (b: bool)
    ensures b ==> saves(*d),
{
    says_x(d, 3, Kn::V(3)) && says_x(d, 5, Kn::V(5)) && says_x(d, 12, Kn::V(12)) && says_x(d, 13, Kn::V(13)) && says_x(d, 14, Kn::V(14)) && says_x(d, 15, Kn::V(15))
}

fn plain_x(k: Kn, rk: Option<u8>) -> (b: bool)
    ensures b == plain(k, rk),
{
    match rk { None => true, Some(x) => match k { Kn::V(i) => i != x, Kn::C(_) => true, Kn::Min(i, j) => i != x && j != x } }
}

fn entry_x(sym: u64) -> (c: Ct)
    ensures entry_ct(c, sym),
{
    let mut g: Vec<(u8, Kn)> = Vec::new();
    let mut i: u8 = 0;
    while i < 16
        invariant i <= 16, forall|j: int| 0 <= j < g@.len() ==> (#[trigger] g@[j]).0 < 16 && g@[j].1 == Kn::V(g@[j].0),
        decreases 16 - i,
    {
        if i != 4 { g.push((i, Kn::V(i))); }
        i += 1;
    }
    Ct { pc: sym, ret: false, down: 0, g, stk: Vec::new(), z: None }
}

/// The cut after the call that `d` is the entry of.
#[verifier::spinoff_prover]
fn after_x(d: &Ct, rk: Option<u8>, stk: u64) -> (r: Option<Ct>)
    ensures r matches Some(c) ==> resumes(*d, c, rk, stk),
{
    if d.ret || d.down < 8 || d.down > stk { return None; }
    let mut back: Option<u64> = None;
    let mut ks: Vec<(u64, Kn)> = Vec::new();
    let mut i: usize = 0;
    while i < d.stk.len()
        invariant
            back matches Some(p) ==> d.stk@.contains((d.down, Kn::C(p))), i <= d.stk@.len(),
            forall|j: int| 0 <= j < ks@.len() ==> d.stk@.contains(#[trigger] ks@[j]) && 8 <= ks@[j].0 <= d.down && plain(ks@[j].1, rk),
        decreases d.stk@.len() - i,
    {
        let (off, k) = d.stk[i];
        proof { assert(d.stk@[i as int] == (off, k)); }
        if off == d.down { if let Kn::C(p) = k { back = Some(p); } } else if off >= 8 && off < d.down && plain_x(k, rk) { ks.push((off, k)); }
        i += 1;
    }
    let mut g: Vec<(u8, Kn)> = Vec::new();
    if let Some(x) = rk { g.push((0, Kn::V(x))); }
    let mut i: usize = 0;
    while i < d.g.len()
        invariant
            i <= d.g@.len(),
            forall|j: int| 0 <= j < g@.len() ==> { let x = #[trigger] g@[j]; (rk is Some && x == (0u8, Kn::V(rk->Some_0))) || (saved(x.0) && d.g@.contains(x) && plain(x.1, rk)) },
        decreases d.g@.len() - i,
    {
        let (r, k) = d.g[i];
        proof { assert(d.g@[i as int] == (r, k)); }
        if (r == 3 || r == 5 || (12 <= r && r < 16)) && plain_x(k, rk) { g.push((r, k)); }
        i += 1;
    }
    match back { Some(pc) => Some(Ct { pc, ret: false, down: d.down - 8, g, stk: ks, z: None }), None => None }
}

/// The registers a callee saves, at their values `v` of entry.
fn cut(pc: u64, ret: bool, down: u64, z: Option<(u8, bool)>, g: &[(u8, Kn)], v: &[(u8, Kn)], stk: &[(u64, Kn)]) -> (d: Ct)
    ensures d.pc == pc, d.ret == ret, d.down == down, d.z == z,
{
    let mut r: Vec<(u8, Kn)> = Vec::new();
    let mut i: usize = 0;
    while i < g.len() decreases g@.len() - i { r.push(g[i]); i += 1; }
    let mut i: usize = 0;
    while i < v.len() decreases v@.len() - i { r.push(v[i]); i += 1; }
    let mut k: Vec<(u64, Kn)> = Vec::new();
    let mut i: usize = 0;
    while i < stk.len() decreases stk@.len() - i { k.push(stk[i]); i += 1; }
    Ct { pc, ret, down, g: r, stk: k, z }
}

/// With the return address that the function pushes for the call.
fn calls(img: &Image, sym: u64, stk: u64, c: &Ct, d: Ct) -> (r: Ct)
    requires img_ok(*img),
    ensures r.pc == d.pc, r.ret == d.ret, r.down == d.down, r.z == d.z,
{
    let back = guess_ret(img, sym, stk, NV, c, d.pc, d.down);
    let mut d = d;
    d.stk.push((d.down, Kn::C(back)));
    d
}

fn one(d: Ct) -> (r: Vec<Ct>)
    ensures r@ == seq![d],
{
    let mut v = Vec::new();
    v.push(d);
    proof { assert(v@ =~= seq![d]); }
    v
}

const S3: (u8, Kn) = (3, Kn::V(3));

const S5: (u8, Kn) = (5, Kn::V(5));

const S12: (u8, Kn) = (12, Kn::V(12));

const S13: (u8, Kn) = (13, Kn::V(13));

const S14: (u8, Kn) = (14, Kn::V(14));

const S15: (u8, Kn) = (15, Kn::V(15));

#[verifier::spinoff_prover]
fn check_tail(img: &Image, t: &Asms, f: AllocFn, sym: u64) -> (r: bool)
    requires img_ok(*img), asms_in(*img, *t),
    ensures r ==> if f is Alloc { alloc_row(*img, sym, t.recs) } else { dealloc_row(*img, sym, t.recs) },
{
    hide(asms_in);
    hide(img_ok);
    hide(called);
    hide(over);
    hide(heap_call);
    hide(view);
    hide(step);
    let c = entry_x(sym);
    let to = match f { AllocFn::Alloc => t.heap.alloc, AllocFn::Free => t.heap.free };
    let free = match f { AllocFn::Alloc => false, AllocFn::Free => true };
    let ds = one(cut(to, false, 0, None, &[(7, Kn::C(t.recs)), (6, Kn::V(7)), (2, Kn::V(6)), (1, Kn::V(if free { 2 } else { 1 }))], &[S3, S5, S12, S13, S14, S15], &[]));
    let d = &ds[0];
    let r = saves_x(d) && says_x(d, 7, Kn::C(t.recs)) && says_x(d, 6, Kn::V(7)) && says_x(d, 2, Kn::V(6)) && (!free || says_x(d, 1, Kn::V(2))) && check_seg(img, sym, 0, NV, &c, &ds);
    proof {
        if r {
            assert(tail_ct(ds@[0], *t, f));
            if f is Alloc {
                assert forall|z: Fix, s: MState| #[trigger] called(*img, sym, 0, t.recs, z, s) && s.gpr[7] >= 1 && s.gpr[6] >= 1 implies exists|e: MState| #[trigger] over(*img, 0, z, s, e)
                    && heap_call(s, e, t.recs, Req::Alloc { size: s.gpr[7], align: s.gpr[6] }) && e.gpr[0] == step(view(s, t.recs), Req::Alloc { size: s.gpr[7], align: s.gpr[6] }).1 by {
                    let e = lemma_tail_call(*img, *t, f, sym, c, ds@, z, s);
                }
            } else {
                assert forall|z: Fix, s: MState| #[trigger] called(*img, sym, 0, t.recs, z, s) && req_ok(view(s, t.recs), Req::Free { ptr: s.gpr[7], size: s.gpr[6], align: s.gpr[2] }) implies
                    exists|e: MState| #[trigger] over(*img, 0, z, s, e) && heap_call(s, e, t.recs, Req::Free { ptr: s.gpr[7], size: s.gpr[6], align: s.gpr[2] }) by {
                    let e = lemma_tail_call(*img, *t, f, sym, c, ds@, z, s);
                }
            }
        }
    }
    r
}

#[verifier::spinoff_prover]
fn check_zeroed(img: &Image, t: &Asms, sym: u64) -> (r: bool)
    requires img_ok(*img), asms_in(*img, *t),
    ensures r ==> zeroed_row(*img, sym, t.recs),
{
    hide(asms_in);
    hide(img_ok);
    hide(called);
    hide(over);
    hide(zeroed);
    hide(resumes);
    let c0 = entry_x(sym);
    let d1 = cut(t.heap.alloc, false, 16, None, &[(7, Kn::C(t.recs)), (6, Kn::V(7)), (2, Kn::V(6))], &[(3, Kn::V(7)), S5, S12, S13, S14, S15], &[(8, Kn::V(3))]);
    let s1 = one(calls(img, sym, Z_STK, &c0, d1));
    let c1 = match after_x(&s1[0], Some(RK), Z_STK) { Some(c) => c, None => return false };
    let mut s2 = one(cut(t.mem.memset, false, 0, Some((RK, false)), &[(7, Kn::V(RK)), (6, Kn::C(0)), (2, Kn::V(7))], &[S3, S5, S12, S13, S14, S15], &[]));
    s2.push(cut(0, true, 0, Some((RK, true)), &[(0, Kn::V(RK))], &[S3, S5, S12, S13, S14, S15], &[]));
    let (d1, d2, d3) = (&s1[0], &s2[0], &s2[1]);
    let r = says_x(d1, 7, Kn::C(t.recs)) && says_x(d1, 6, Kn::V(7)) && says_x(d1, 2, Kn::V(6)) && saves_x(d2) && says_x(d2, 7, Kn::V(RK)) && says_x(d2, 6, Kn::C(0))
        && says_x(d2, 2, Kn::V(7)) && saves_x(d3) && says_x(d3, 0, Kn::V(RK)) && check_seg(img, sym, Z_STK, NV, &c0, &s1) && check_seg(img, sym, Z_STK, NV, &c1, &s2);
    proof {
        if r {
            assert(z_cts(s1@[0], c1, s2@[0], s2@[1], *t));
            assert forall|z: Fix, s: MState| #[trigger] called(*img, sym, Z_STK, t.recs, z, s) && s.gpr[7] >= 1 && s.gpr[6] >= 1 implies
                exists|a: MState, b: MState, e: MState| #[trigger] zeroed(Z_STK, t.recs, s, a, b, e) && over(*img, Z_STK, z, s, e) by {
                lemma_zeroed(*img, *t, sym, c0, s1@, c1, s2@, z, s);
            }
        }
    }
    r
}

#[verifier::spinoff_prover]
fn check_realloc(img: &Image, t: &Asms, sym: u64) -> (r: bool)
    requires img_ok(*img), asms_in(*img, *t),
    ensures r ==> realloc_row(*img, sym, t.recs),
{
    hide(asms_in);
    hide(img_ok);
    hide(called);
    hide(over);
    hide(moved);
    hide(resumes);
    hide(old_ok);
    let c0 = entry_x(sym);
    let ks: [(u64, Kn); 4] = [(8, Kn::V(15)), (16, Kn::V(14)), (24, Kn::V(12)), (32, Kn::V(3))];
    let d1 = cut(t.heap.alloc, false, 48, None, &[(7, Kn::C(t.recs)), (6, Kn::V(1)), (2, Kn::V(2))], &[(3, Kn::V(2)), S5, (12, Kn::V(1)), S13, (14, Kn::V(6)), (15, Kn::V(7))], &ks);
    let s1 = one(calls(img, sym, R_STK, &c0, d1));
    let c1 = match after_x(&s1[0], Some(RK), R_STK) { Some(c) => c, None => return false };
    let held: [(u8, Kn); 6] = [(3, Kn::V(2)), S5, (12, Kn::V(RK)), S13, (14, Kn::V(6)), (15, Kn::V(7))];
    let d2 = cut(t.mem.memcpy, false, 48, Some((RK, false)), &[(7, Kn::V(RK)), (6, Kn::V(7)), (2, Kn::Min(1, 6))], &held, &ks);
    let mut s2 = one(calls(img, sym, R_STK, &c1, d2));
    let c2 = match after_x(&s2[0], None, R_STK) { Some(c) => c, None => return false };
    s2.push(cut(0, true, 0, Some((RK, true)), &[(0, Kn::V(RK))], &[S3, S5, S12, S13, S14, S15], &[]));
    let d3 = cut(t.heap.free, false, 48, None, &[(7, Kn::C(t.recs)), (6, Kn::V(7)), (2, Kn::V(6)), (1, Kn::V(2))], &held, &ks);
    let s3 = one(calls(img, sym, R_STK, &c2, d3));
    let c3 = match after_x(&s3[0], None, R_STK) { Some(c) => c, None => return false };
    let s4 = one(cut(0, true, 0, None, &[(0, Kn::V(RK))], &[S3, S5, S12, S13, S14, S15], &[]));
    let r = r_says(t, &s1[0], &s2[0], &s3[0], &s4[0], &s2[1])
        && check_seg(img, sym, R_STK, NV, &c0, &s1) && check_seg(img, sym, R_STK, NV, &c1, &s2) && check_seg(img, sym, R_STK, NV, &c2, &s3) && check_seg(img, sym, R_STK, NV, &c3, &s4);
    proof {
        if r {
            assert(r_cts(s1@[0], c1, s2@[0], c2, s3@[0], c3, s4@[0], s2@[1], *t));
            assert forall|z: Fix, s: MState| #[trigger] called(*img, sym, R_STK, t.recs, z, s) && old_ok(R_STK, t.recs, s) && s.gpr[1] >= 1 implies
                exists|a: MState, b: MState, c: MState, d: MState, e: MState| #[trigger] moved(R_STK, t.recs, s, a, b, c, d, e) && over(*img, R_STK, z, s, e) by {
                lemma_realloc(*img, *t, sym, c0, s1@, c1, s2@, c2, s3@, c3, s4@, z, s);
            }
        }
    }
    r
}

fn r_says(t: &Asms, d1: &Ct, d2: &Ct, d3: &Ct, d4: &Ct, d5: &Ct) -> (r: bool)
    ensures r ==> {
        &&& says(*d1, 7, Kn::C(t.recs)) && says(*d1, 6, Kn::V(1)) && says(*d1, 2, Kn::V(2))
        &&& says(*d2, 7, Kn::V(RK)) && says(*d2, 6, Kn::V(7)) && says(*d2, 2, Kn::Min(1, 6))
        &&& says(*d3, 7, Kn::C(t.recs)) && says(*d3, 6, Kn::V(7)) && says(*d3, 2, Kn::V(6)) && says(*d3, 1, Kn::V(2))
        &&& saves(*d4) && says(*d4, 0, Kn::V(RK)) && saves(*d5) && says(*d5, 0, Kn::V(RK))
    },
{
    hide(says);
    hide(saves);
    says_x(d1, 7, Kn::C(t.recs)) && says_x(d1, 6, Kn::V(1)) && says_x(d1, 2, Kn::V(2)) && says_x(d2, 7, Kn::V(RK)) && says_x(d2, 6, Kn::V(7)) && says_x(d2, 2, Kn::Min(1, 6))
        && says_x(d3, 7, Kn::C(t.recs)) && says_x(d3, 6, Kn::V(7)) && says_x(d3, 2, Kn::V(6)) && says_x(d3, 1, Kn::V(2)) && saves_x(d4) && says_x(d4, 0, Kn::V(RK)) && saves_x(d5)
        && says_x(d5, 0, Kn::V(RK))
}

/// **The four functions at `r` do what the allocator's rows say**, with the assembly at `t`.
pub fn check_rust4(img: &Image, t: &Asms, r: &Rust4) -> (b: bool)
    ensures b ==> rust4_ok(*img, *t, *r),
{
    let (a, f, m, c) = (alloc_code_x(), free_code_x(), set_code_x(), cpy_code_x());
    if !img_ok_x(img) || !holds_x(img, t.heap.alloc, &a) || !holds_x(img, t.heap.free, &f) || !holds_x(img, t.mem.memset, &m) || !holds_x(img, t.mem.memcpy, &c) { return false; }
    proof { assert(asms_in(*img, *t)) by { assert forall|f: AllocFn| holds(*img, #[trigger] alloc_sym(t.heap, f), alloc_code_of(f)) by {} } }
    check_tail(img, t, AllocFn::Alloc, r.alloc) && check_tail(img, t, AllocFn::Free, r.dealloc) && check_zeroed(img, t, r.zeroed) && check_realloc(img, t, r.realloc)
}

} // verus!

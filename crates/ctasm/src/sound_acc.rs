//! The memory rule is sound (`sound::acc1`, `sound::acc2`): an access `acc` allows lies inside its region, mapped
//! (and writable for a store), at the same address in two related runs; a store's bytes alias no other region's.
#[cfg(verus_keep_ghost)]
use crate::elf::{covers, loaded, seg_hit, seg_idx, Image};
#[cfg(verus_keep_ghost)]
use crate::isa::*;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::{abs_ea, acc, span_len, span_ok, span_rel, Env};
#[cfg(verus_keep_ghost)]
use crate::rel::rel_ok;
#[cfg(verus_keep_ghost)]
use crate::seed::{in_image, user_top, wrap, ViewLen};
#[cfg(verus_keep_ghost)]
use crate::sem::MState;
#[cfg(verus_keep_ghost)]
use crate::sem_core::{ea, mapped, writable, wrap as cwrap};
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::sound_bytes::lemma_bytes_eq;
#[cfg(verus_keep_ghost)]
use crate::sound_lane::{lemma_bit8_ends, lemma_wrap_id};
#[cfg(verus_keep_ghost)]
use crate::sound_val::{lemma_ea_lanes, lemma_ea_val};
#[cfg(verus_keep_ghost)]
use crate::taint::*;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
use vstd::prelude::*;

verus! {

/// Region `r` takes stores: the stack, or a writable view.
pub open spec fn wreg(e: Env, r: Region) -> bool {
    match r {
        Region::Stack => true,
        Region::View(k) => k < e.seed.views@.len() && e.seed.views@[k as int].writable,
        Region::Image | Region::Len(_) => false,
    }
}

/// A segment holding `a` makes `a` an image address.
pub proof fn lemma_hit_idx(img: Image, b: u64, k: int, a: int, n: nat)
    requires 0 <= k < n <= img.segs@.len(), seg_hit(img, b, k, a),
    ensures seg_idx(img, b, a, n) >= 0,
    decreases n,
{
    if n - 1 != k && !seg_hit(img, b, (n - 1) as int, a) {
        lemma_hit_idx(img, b, k, a, (n - 1) as nat);
    }
}

/// An offset inside a region: its address is mapped (writable if the region takes stores), and for the stack and
/// the views it is the base plus the offset, without wrapping.
pub proof fn lemma_reg_addr(e: Env, f: Frame, s: MState, r: Region, q: int)
    requires frame_ok(e, f, s), in_reg(e, f, r, q),
    ensures
        s.mem.dom().contains(addr(f, r, q)),
        wreg(e, r) ==> s.wr.contains(addr(f, r, q)),
        r is Image ==> in_image(e.img, f.b, addr(f, r, q)),
        r !is Image ==> addr(f, r, q) as int == base(f, r) + q,
        r is Stack ==> in_stack_f(e, f, addr(f, r, q)),
        r matches Region::View(k) ==> in_view_f(f, k as int, addr(f, r, q)),
{
    let x = addr(f, r, q);
    match r {
        Region::Stack => {
            lemma_wrap_id(f.rsp0 + q);
            assert(in_stack_f(e, f, x));
        },
        Region::View(k) => {
            assert(f.views[k as int] == f.views[k as int]);
            lemma_wrap_id(f.views[k as int].0 + q);
            assert(in_view_f(f, k as int, x));
        },
        Region::Image => {
            assert(covers(e.img, f.b, x as int));
        },
        Region::Len(_) => {},
    }
}

/// A store's byte aliases no other region's offset: stores go to the stack and to writable views, which overlap no
/// other region, and no region wraps.
pub proof fn lemma_alias(e: Env, f: Frame, s: MState, r: Region, q: int, r2: Region, q2: int)
    requires frame_ok(e, f, s), wreg(e, r), in_reg(e, f, r, q), in_reg(e, f, r2, q2), addr(f, r, q) == addr(f, r2, q2),
    ensures r2 == r, q2 == q,
{
    lemma_reg_addr(e, f, s, r, q);
    lemma_reg_addr(e, f, s, r2, q2);
    let x = addr(f, r, q);
    match r2 {
        Region::View(k2) => {
            assert(in_view_f(f, k2 as int, x));
            if let Region::View(k) = r {
                assert(in_view_f(f, k as int, x));
            }
        },
        _ => {},
    }
}

/// Offsets `o..o + n` of `r` lie inside it, at addresses `x..x + n` that do not wrap.
pub open spec fn span_at(e: Env, f: Frame, r: Region, o: int, x: u64, n: nat) -> bool {
    &&& x + n <= 0x1_0000_0000_0000_0000int && x as int == base(f, r) + o
    &&& forall|j: int| 0 <= j < n ==> #[trigger] in_reg(e, f, r, o + j) && addr(f, r, o + j) == (x + j) as u64
}

#[verifier::spinoff_prover]
pub proof fn lemma_span_stack(e: Env, f: Frame, s: MState, lo: int, ehi: int, o: int, x: u64, n: nat)
    requires frame_ok(e, f, s), -(e.depth as int) <= lo, ehi <= 8 + 8 * e.seed.stack_args as int,
        ptr_off(f, Region::Stack, o, x), lo <= o, o + n <= ehi,
    ensures span_at(e, f, Region::Stack, o, x, n),
{
    lemma_wrap_id(f.rsp0 + o);
    assert forall|j: int| 0 <= j < n implies #[trigger] in_reg(e, f, Region::Stack, o + j)
        && addr(f, Region::Stack, o + j) == (x + j) as u64 by {
        lemma_wrap_id(f.rsp0 + o + j);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_span_view(e: Env, f: Frame, s: MState, k: u64, o: int, x: u64, n: nat)
    requires frame_ok(e, f, s), k < f.views.len(), 0 <= o, o + n <= f.views[k as int].1, n > 0,
        ptr_off(f, Region::View(k), o, x),
    ensures span_at(e, f, Region::View(k), o, x, n),
{
    let vb = f.views[k as int].0;
    assert(f.views[k as int] == f.views[k as int]);
    lemma_wrap_id(vb + o);
    assert forall|j: int| 0 <= j < n implies #[trigger] in_reg(e, f, Region::View(k), o + j)
        && addr(f, Region::View(k), o + j) == (x + j) as u64 by {
        lemma_wrap_id(vb + o + j);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_span_image(e: Env, f: Frame, s: MState, k: int, o: int, x: u64, n: nat, xl: int, xh: int)
    requires frame_ok(e, f, s), 0 <= k < e.img.segs@.len(), e.img.segs@[k].vaddr as int <= o,
        o + n <= e.img.segs@[k].vaddr as int + e.img.segs@[k].memsz as int, ptr_off(f, Region::Image, o, x), n > 0,
        crate::judge_mem::span_ro(e.img, xl, xh), xl <= o, o + n <= xh,
    ensures span_at(e, f, Region::Image, o, x, n),
{
    assert(loaded(e.img, f.b, s.mem, s.wr));
    assert(e.img.segs@[k].vaddr as int + e.img.segs@[k].memsz as int + f.b as int <= 0x1_0000_0000_0000_0000int);
    lemma_wrap_id(f.b + o);
    assert forall|j: int| 0 <= j < n implies #[trigger] in_reg(e, f, Region::Image, o + j)
        && addr(f, Region::Image, o + j) == (x + j) as u64 by {
        lemma_wrap_id(f.b + o + j);
        assert(seg_hit(e.img, f.b, k, f.b + o + j));
        lemma_hit_idx(e.img, f.b, k, f.b + o + j, e.img.segs@.len());
        let a = f.b + o + j;
        crate::sound::lemma_seg_idx_hit(e.img, f.b, a, e.img.segs@.len());
        let kk = seg_idx(e.img, f.b, a, e.img.segs@.len());
        assert(seg_hit(e.img, f.b, kk, a));
        assert(e.img.segs@[kk].vaddr as int <= o + j < e.img.segs@[kk].vaddr as int + e.img.segs@[kk].memsz as int);
        assert(!crate::elf::img_w(e.img, f.b, a));
    }
}

/// `span_ok` at a pointer's offset gives the span.
#[verifier::spinoff_prover]
pub proof fn lemma_span_ok(e: Env, f: Frame, s: MState, r: Region, rg: Range, n: nat, w: bool, o: int, x: u64)
    requires frame_ok(e, f, s), span_ok(e, r, rg.lo as int, rg.hi + n, lt_add(rg.lt, n as int), w), n > 0,
        ptr_off(f, r, o, x), rg.lo <= o <= rg.hi, lt_ok(f, rg.lt, o),
    ensures span_at(e, f, r, o, x, n), w ==> wreg(e, r),
{
    match r {
        Region::Stack => lemma_span_stack(e, f, s, rg.lo as int, rg.hi + n, o, x, n),
        Region::View(k) => {
            if e.seed.views@[k as int].len matches ViewLen::Fixed(nn) && rg.hi + n <= nn as int {
                assert(o + n <= f.views[k as int].1);
            } else {
                assert(o + n <= f.views[k as int].1);
            }
            lemma_span_view(e, f, s, k, o, x, n);
        },
        Region::Image => {
            let k = choose|k: int| #![trigger e.img.segs@[k]] 0 <= k < e.img.segs@.len()
                && e.img.segs@[k].vaddr as int <= rg.lo as int
                && rg.hi + n <= e.img.segs@[k].vaddr as int + e.img.segs@[k].memsz as int;
            lemma_span_image(e, f, s, k, o, x, n, rg.lo as int, rg.hi + n);
        },
        Region::Len(_) => {},
    }
}

/// `span_len` at a pointer's offset gives the span: the access ends at or below the length's low end (DOM-LEN).
pub proof fn lemma_span_len(e: Env, f: Frame, s: MState, a: AbsSt, r: Region, rg: Range, n: nat, w: bool, o: int, x: u64)
    requires frame_ok(e, f, s), lens_ok(f, a.lens), span_len(e, a.lens, r, rg.lo as int, rg.hi + n, w), n > 0,
        ptr_off(f, r, o, x), rg.lo <= o <= rg.hi,
    ensures span_at(e, f, r, o, x, n), w ==> wreg(e, r), rg.hi + n <= i128_max(),
{
    reveal(lens_ok);
    reveal(span_len);
    let k = r->View_0;
    assert(a.lens[k as int].0 <= f.views[k as int].1);
    lemma_span_view(e, f, s, k, o, x, n);
}

/// The offset an access `acc` allows, with its facts: by its window (`span_ok`, `span_len`) or by the facts
/// (`span_rel`, `sound_rel_acc::lemma_span_rel`).
#[verifier::spinoff_prover]
pub proof fn lemma_acc_off(e: Env, f: Frame, a: AbsSt, s: MState, m: Mem, nx: u64, n: nat, w: bool) -> (o: int)
    requires frame_ok(e, f, s), a.gpr.len() == 16, s.gpr.len() == 16,
        forall|k: int| 0 <= k < 16 ==> val_ok(f, #[trigger] a.gpr[k], s.gpr[k]), lens_ok(f, a.lens), rel_ok(e, f, a, s),
        acc(e, a, m, nx, n, w) is Some, n > 0,
    ensures ({
        let (r, rg) = acc(e, a, m, nx, n, w)->Some_0;
        let x = ea(s, m, wrap(f.b + nx));
        &&& ptr_off(f, r, o, x) && rg.lo <= o <= rg.hi && rg.hi + n <= i128_max()
        &&& span_at(e, f, r, o, x, n)
        &&& w ==> wreg(e, r)
    }),
{
    reveal(acc);
    let v = abs_ea(a, m, nx);
    let x = ea(s, m, wrap(f.b + nx));
    if v.kind is Ptr && (span_ok(e, v.kind->Ptr_0, v.range.lo as int, v.range.hi + n, lt_add(v.range.lt, n as int), w)
        || span_len(e, a.lens, v.kind->Ptr_0, v.range.lo as int, v.range.hi + n, w)) {
        lemma_ea_val(f, a, s, m, nx);
        let r = v.kind->Ptr_0;
        let o = choose|o: int| #[trigger] ptr_off(f, r, o, x) && v.range.lo <= o <= v.range.hi && lt_ok(f, v.range.lt, o);
        if span_ok(e, r, v.range.lo as int, v.range.hi + n, lt_add(v.range.lt, n as int), w) {
            lemma_span_ok(e, f, s, r, v.range, n, w, o, x);
        } else {
            lemma_span_len(e, f, s, a, r, v.range, n, w, o, x);
        }
        o
    } else {
        crate::sound_rel_acc::lemma_span_rel(e, f, a, s, m, nx, n, w)
    }
}

/// The `n` bytes at `x`, at offsets `o..o + n` of `r`, are mapped, and writable if `r` takes stores.
pub proof fn lemma_span_mapped(e: Env, f: Frame, s: MState, r: Region, o: int, x: u64, n: nat)
    requires frame_ok(e, f, s), span_at(e, f, r, o, x, n),
    ensures mapped(s, x, n), wreg(e, r) ==> writable(s, x, n),
{
    assert forall|k: int| 0 <= k < n implies s.mem.dom().contains(#[trigger] cwrap(x + k))
        && (wreg(e, r) ==> s.wr.contains(cwrap(x + k))) by {
        assert(in_reg(e, f, r, o + k));
        lemma_wrap_id(x + k);
        lemma_reg_addr(e, f, s, r, o + k);
    }
}

/// `acc1`.
pub proof fn lemma_acc1(e: Env, f: Frame, a: AbsSt, s: MState, m: Mem, nx: u64, n: nat, w: bool)
    ensures acc1(e, f, a, s, m, nx, n, w),
{
    if acc(e, a, m, nx, n, w) is Some && desc(e, f, a, s) && rel_ok(e, f, a, s) {
        let (r, rg) = acc(e, a, m, nx, n, w)->Some_0;
        let x = ea(s, m, wrap(f.b + nx));
        if n == 0 {
            reveal(acc);
            reveal(span_rel);
            lemma_ea_val(f, a, s, m, nx);
            let v = abs_ea(a, m, nx);
            let o = choose|o: int| #[trigger] ptr_off(f, r, o, x) && v.range.lo <= o <= v.range.hi && lt_ok(f, v.range.lt, o);
            assert(ptr_off(f, r, o, x));
        } else {
            let o = lemma_acc_off(e, f, a, s, m, nx, n, w);
            lemma_span_mapped(e, f, s, r, o, x, n);
            assert(ptr_off(f, r, o, x));
        }
    }
}

/// `acc2`: an access's address is public, so two related runs use the same one.
pub proof fn lemma_acc2(e: Env, f: Frame, a: AbsSt, s1: MState, s2: MState, m: Mem, nx: u64, n: nat, w: bool)
    ensures acc2(e, f, a, s1, s2, m, nx, n, w),
{
    if acc(e, a, m, nx, n, w) is Some && desc(e, f, a, s1) && desc(e, f, a, s2) && agree(e, f, a, s1, s2) {
        reveal(acc);
        let next = wrap(f.b + nx);
        lemma_ea_lanes(a, s1, s2, m, nx, next);
        let (x1, x2) = (ea(s1, m, next), ea(s2, m, next));
        assert forall|j: int| #![trigger crate::elf::byte_of(x1 as int, j)] 0 <= j < 8
            implies crate::elf::byte_of(x1 as int, j) == crate::elf::byte_of(x2 as int, j) by {
            lemma_bit8_ends(j);
        }
        lemma_bytes_eq(x1, x2);
    }
}

} // verus!

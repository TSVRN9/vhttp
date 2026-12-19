//! Exec mirrors of the judgement's operands (`judge_mem`; `judge_ctl`'s indirect targets), each equal to its spec:
//! the operand half of `post_x`'s shared layer (CT-ASM PX0). States move by value: a write consumes its state and
//! returns the next one (`opt_st`), so a group threads one state through its steps without copies.
use crate::elf::{Image, RelKind};
use crate::isa::*;
use crate::post_xv::*;
use crate::seed::{Seed, ViewLen};
use crate::taint::*;
use crate::taint_ops::{clone_vec, covers_x, eq_region, slot_at_x};
#[cfg(verus_keep_ghost)]
use crate::judge::env;
#[cfg(verus_keep_ghost)]
use crate::judge_ctl::{ind_target, target_pc};
#[cfg(verus_keep_ghost)]
use crate::judge_mem::*;
#[cfg(verus_keep_ghost)]
use crate::judge_post::with_flags;
#[cfg(verus_keep_ghost)]
use crate::taint_ops::*;
use vstd::prelude::*;

verus! {

/// Every register and stack slot `vok` (the exactness premise of the mirrors, `post_xv`).
pub open spec fn ranges_ok(a: AbsSt) -> bool {
    &&& forall|k: int| 0 <= k < a.gpr.len() ==> vok(#[trigger] a.gpr[k])
    &&& forall|k: int| 0 <= k < a.stk.len() ==> vok(#[trigger] a.stk[k].1)
}

pub open spec fn opt_st(r: Option<AbsState>) -> Option<AbsSt> {
    match r { Some(s) => Some(s@), None => None }
}

/// The region maps' view (`AbsState::view`'s `mem`).
pub open spec fn mv(v: Seq<RegionTaint>) -> Seq<RegT> { v.map_values(|t: RegionTaint| t@) }

// ---- registers and flags ----

pub fn gpr_x(a: &AbsState, r: Gpr) -> (v: AbsVal)
    requires wf(a@),
    ensures v == gpr(a@, r), ranges_ok(a@) ==> vok(v),
{
    a.gpr[gpr_ix(r)]
}

pub fn set_gpr_x(a: &mut AbsState, r: Gpr, v: AbsVal)
    requires wf(old(a)@),
    ensures final(a)@ == set_gpr(old(a)@, r, v), wf(final(a)@), ranges_ok(old(a)@) && vok(v) ==> ranges_ok(final(a)@),
{
    a.gpr.set(gpr_ix(r), v);
    proof { assert(a@.gpr =~= old(a)@.gpr.update(gpr_index(r) as int, v)); }
}

pub fn with_flags_x(a: &mut AbsState, f: Vec<FlagT>)
    requires wf(old(a)@), f@.len() == 6,
    ensures final(a)@ == with_flags(old(a)@, f@), wf(final(a)@), ranges_ok(old(a)@) ==> ranges_ok(final(a)@),
{
    a.flags = f;
}

// ---- addresses and the memory rule ----

/// `m.disp mod 2^64` (`abs_ea`'s displacement).
fn disp_x(d: i64) -> (r: i128)
    ensures r == d as int % two64(),
{
    let ghost m = 0x1_0000_0000_0000_0000int;
    proof {
        if d < 0 {
            vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(1, d as int, m);
            vstd::arithmetic::div_mod::lemma_small_mod((d + m) as nat, m as nat);
        } else {
            vstd::arithmetic::div_mod::lemma_small_mod(d as nat, m as nat);
        }
    }
    if d < 0 { d as i128 + 0x1_0000_0000_0000_0000 } else { d as i128 }
}

pub fn is_len_x(v: AbsVal) -> (r: bool)
    ensures r == is_len(v),
{
    matches!(v.kind, Kind::Ptr(Region::Len(_)))
}

pub fn is_mptr_x(v: AbsVal) -> (r: bool)
    ensures r == is_mptr(v),
{
    matches!(v.kind, Kind::Ptr(_)) && !is_len_x(v)
}

/// `nvw`.
pub fn nvw_x(l: &Vec<(i128, i128)>, v: AbsVal, w: Width) -> (r: AbsVal)
    requires vok(v),
    ensures r == nvw(l@, v, w), vok(r),
        // §15.2 N2: every 64-bit number has an unsigned view that `refine` can cut (docs/rca/2026-12-15-ctasm-numw-uview.md).
        w == Width::W8 && v.kind is Num ==> crate::taint_ops::fits(Width::W8, r),
{
    match v.kind {
        Kind::Ptr(Region::Len(k)) => {
            if k < l.len() as u64 {
                let (lo, hi) = l[k as usize];
                match (lo.checked_add(v.range.lo), hi.checked_add(v.range.hi)) {
                    (Some(a), Some(b)) => if 0 <= a && a <= b && b < 0x1_0000_0000_0000_0000 && i64::MIN as i128 <= v.range.hi
                        && v.range.hi < i64::MAX as i128 {
                        return AbsVal { sec: v.sec, kind: Kind::Num, range: Range { lo: a, hi: b,
                            lt: Some((Sym::ViewLen(k), (v.range.hi + 1) as i64)) } };
                    },
                    _ => {},
                }
            }
            if matches!(w, Width::W8) {
                AbsVal { sec: v.sec, kind: Kind::Num, range: Range { lo: 0, hi: 0xffff_ffff_ffff_ffff, lt: None } }
            } else {
                v
            }
        },
        Kind::Num => if matches!(w, Width::W8) && v.range.lo < 0 {
            AbsVal { sec: v.sec, kind: Kind::Num, range: Range { lo: 0, hi: 0xffff_ffff_ffff_ffff, lt: None } }
        } else {
            v
        },
        _ => v,
    }
}

pub fn abs_ea_x(a: &AbsState, m: Mem, next: u64) -> (v: AbsVal)
    requires wf(a@), ranges_ok(a@),
    ensures v == abs_ea(a@, m, next), vok(v),
{
    proof { reveal(ea_base); reveal(ea_idx); }
    if m.rip {
        ptr_at_x(Region::Image, next as i128 + m.disp as i128)
    } else {
        let b0 = match m.base { Some(r) => gpr_x(a, r), None => cst_x(Width::W8, 0) };
        let i0 = match m.index { Some(r) => gpr_x(a, r), None => cst_x(Width::W8, 0) };
        let b = if is_len_x(b0) && is_mptr_x(i0) { nvw_x(&a.lens, b0, Width::W8) } else { b0 };
        let i = if is_len_x(i0) && is_mptr_x(b0) { nvw_x(&a.lens, i0, Width::W8) } else { i0 };
        let x = match m.index { Some(_) => scale_val_x(i, m.scale), None => i };
        add_val_x(Width::W8, add_val_x(Width::W8, b, x), cst_x(Width::W8, disp_x(m.disp)))
    }
}

/// Some image segment holds `[xlo, ehi)` (`span_ok`'s image case).
fn seg_in_x(img: &Image, xlo: i128, ehi: i128) -> (res: bool)
    ensures res == exists|s: int| #![trigger img.segs@[s]] 0 <= s < img.segs@.len() && img.segs@[s].vaddr as int <= xlo
        && ehi <= img.segs@[s].vaddr as int + img.segs@[s].memsz as int,
{
    let mut s = 0;
    while s < img.segs.len()
        invariant
            s <= img.segs@.len(),
            forall|s2: int| #![trigger img.segs@[s2]] 0 <= s2 < s ==> !(img.segs@[s2].vaddr as int <= xlo
                && ehi <= img.segs@[s2].vaddr as int + img.segs@[s2].memsz as int),
        decreases img.segs@.len() - s,
    {
        if img.segs[s].vaddr as i128 <= xlo && ehi <= img.segs[s].vaddr as i128 + img.segs[s].memsz as i128 {
            return true;
        }
        s += 1;
    }
    false
}

/// `span_ro`.
fn span_ro_x(img: &Image, xlo: i128, ehi: i128) -> (res: bool)
    ensures res == span_ro(*img, xlo as int, ehi as int),
{
    if img.relro_lo as i128 <= xlo && ehi <= img.relro_hi as i128 {
        return true;
    }
    let mut s = 0;
    while s < img.segs.len()
        invariant
            s <= img.segs@.len(), !(img.relro_lo as int <= xlo && ehi <= img.relro_hi as int),
            forall|s2: int| #![trigger img.segs@[s2]] 0 <= s2 < s && img.segs@[s2].w ==> !((img.segs@[s2].vaddr as int) < ehi
                && xlo < img.segs@[s2].vaddr as int + img.segs@[s2].memsz as int),
        decreases img.segs@.len() - s,
    {
        if img.segs[s].w && (img.segs[s].vaddr as i128) < ehi && xlo < img.segs[s].vaddr as i128 + img.segs[s].memsz as i128 {
            proof {
                let k = s as int;
                assert(0 <= k < img.segs@.len() && img.segs@[k].w && (img.segs@[k].vaddr as int) < ehi
                    && xlo < img.segs@[k].vaddr as int + img.segs@[k].memsz as int);
            }
            return false;
        }
        s += 1;
    }
    true
}

/// `span_ok` over `[xlo, hi + n)`.
pub fn span_ok_x(img: &Image, seed: &Seed, depth: u64, r: Region, xlo: i128, hi: i128, n: i128, elt: Option<(Sym, i64)>,
    wr: bool) -> (res: bool)
    requires n >= 0,
    ensures res == span_ok(env(*img, *seed, depth as nat), r, xlo as int, hi + n, elt, wr),
{
    let ehi = match hi.checked_add(n) { Some(e) => e, None => return false };
    match r {
        Region::Stack => -(depth as i128) <= xlo && ehi <= 8 + 8 * (seed.stack_args as i128),
        Region::View(k) => {
            if k >= seed.views.len() as u64 {
                return false;
            }
            let v = seed.views[k as usize];
            let len_ok = match v.len { ViewLen::Fixed(n) => ehi <= n as i128, _ => false };
            let elt_ok = match elt { Some((Sym::ViewLen(j), c)) => j == k && c <= 1, None => false };
            (!wr || v.writable) && 0 <= xlo && (len_ok || elt_ok)
        },
        Region::Image => !wr && span_ro_x(img, xlo, ehi) && seg_in_x(img, xlo, ehi),
        Region::Len(_) => false,
    }
}

/// `span_len` over `[xlo, hi + n)`.
fn span_len_x(seed: &Seed, a: &AbsState, r: Region, xlo: i128, hi: i128, n: i128, wr: bool) -> (res: bool)
    requires n >= 0,
    ensures forall|img: Image, depth: nat| res == span_len(#[trigger] env(img, *seed, depth), a@.lens, r, xlo as int, hi + n, wr),
        res ==> hi + n <= i128_max(),
{
    proof { reveal(span_len); }
    let ehi = match hi.checked_add(n) { Some(e) => e, None => return false };
    match r {
        Region::View(k) => k < seed.views.len() as u64 && k < a.lens.len() as u64
            && (!wr || seed.views[k as usize].writable) && 0 <= xlo && ehi <= a.lens[k as usize].0,
        _ => false,
    }
}

/// `acc`: the region and offsets of an `n`-byte access at `m`, every possible span inside the region.
pub fn acc_x(img: &Image, seed: &Seed, depth: u64, a: &AbsState, m: Mem, next: u64, n: u64, wr: bool) -> (r: Option<(Region, Range)>)
    requires wf(a@), ranges_ok(a@), n <= 16,
    ensures
        r == acc(env(*img, *seed, depth as nat), a@, m, next, n as nat, wr),
        r matches Some((_, rg)) ==> rg.lo <= rg.hi && rg.hi + n <= i128_max(),
{
    proof { reveal(acc); }
    let v = abs_ea_x(a, m, next);
    if v.sec != 0 {
        return None;
    }
    if let Kind::Ptr(r) = v.kind {
        if span_ok_x(img, seed, depth, r, v.range.lo, v.range.hi, n as i128, lt_add_x(v.range.lt, n as i128), wr)
            || span_len_x(seed, a, r, v.range.lo, v.range.hi, n as i128, wr) {
            return Some((r, v.range));
        }
    }
    crate::span_rel_x::span_rel_x(img, seed, depth, a, m, n, wr)
}

/// `rel_reg`.
pub fn rel_reg_x(seed: &Seed, r: Region, wr: bool) -> (res: bool)
    ensures forall|img: Image, d: nat| res == rel_reg(#[trigger] env(img, *seed, d), r, wr),
{
    match r {
        Region::Stack => true,
        Region::View(k) => k < seed.views.len() as u64 && (!wr || seed.views[k as usize].writable),
        _ => false,
    }
}

// ---- the image's RELATIVE slots ----

/// `rel_alone`'s two disjointness clauses for slots at `o` and `oj`.
fn off_disjoint(o: u64, oj: u64) -> (r: bool)
    ensures r == ((oj as int + 8 <= o as int || o as int + 8 <= oj as int)
        && 8 <= (oj as int - o as int) % 0x1_0000_0000_0000_0000 <= 0x1_0000_0000_0000_0000 - 8),
{
    let d: u64 = if oj >= o { oj - o } else { (oj as u128 + 0x1_0000_0000_0000_0000u128 - o as u128) as u64 };
    proof {
        let m = 0x1_0000_0000_0000_0000int;
        if oj >= o {
            vstd::arithmetic::div_mod::lemma_small_mod((oj - o) as nat, m as nat);
        } else {
            vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(1, oj - o, m);
            vstd::arithmetic::div_mod::lemma_small_mod((oj - o + m) as nat, m as nat);
        }
    }
    ((oj as u128 + 8 <= o as u128) || (o as u128 + 8 <= oj as u128)) && 8 <= d && d <= 0xffff_ffff_ffff_fff8
}

fn rel_alone_x(img: &Image, k: usize) -> (r: bool)
    requires k < img.rels@.len(),
    ensures r == rel_alone(*img, k as int),
{
    let o = img.rels[k].off;
    if !matches!(img.rels[k].kind, RelKind::Relative) {
        return false;
    }
    if !(img.relro_lo <= o && o as u128 + 8 <= img.relro_hi as u128) {
        return false;
    }
    let mut j = 0;
    while j < img.rels.len()
        invariant
            j <= img.rels@.len(), k < img.rels@.len(), o == img.rels@[k as int].off,
            forall|j2: int| 0 <= j2 < j && j2 != k ==> #[trigger] img.rels@[j2].off as int + 8 <= o
                || o + 8 <= img.rels@[j2].off as int,
            forall|j2: int| 0 <= j2 < j && j2 != k ==> 8 <= #[trigger] ((img.rels@[j2].off as int - o) % 0x1_0000_0000_0000_0000)
                <= 0x1_0000_0000_0000_0000 - 8,
        decreases img.rels@.len() - j,
    {
        if j != k && !off_disjoint(o, img.rels[j].off) {
            proof {
                let jj = j as int;
                assert(img.rels@[jj].off == img.rels@[jj].off);
                assert(((img.rels@[jj].off as int - o) % 0x1_0000_0000_0000_0000) == ((img.rels@[jj].off as int - o) % 0x1_0000_0000_0000_0000));
            }
            return false;
        }
        j += 1;
    }
    true
}

/// At most one RELATIVE slot at `o` is alone: any other at `o` overlaps it.
proof fn lemma_rel_unique(img: Image, k: int, o: int)
    requires 0 <= k < img.rels@.len(), img.rels@[k].off == o,
    ensures forall|k2: int| 0 <= k2 < img.rels@.len() && #[trigger] img.rels@[k2].off == o && rel_alone(img, k2) ==> k2 == k,
{
    assert forall|k2: int| 0 <= k2 < img.rels@.len() && #[trigger] img.rels@[k2].off == o && rel_alone(img, k2) implies k2 == k by {
        if k2 != k {
            assert(img.rels@[k].off as int + 8 <= o || o + 8 <= img.rels@[k].off as int);
        }
    }
}

pub fn rel_slot_x(img: &Image, o: i128) -> (r: Option<i64>)
    ensures r == rel_slot(*img, o as int),
{
    let mut k = 0;
    while k < img.rels.len()
        invariant k <= img.rels@.len(), forall|k2: int| 0 <= k2 < k ==> #[trigger] img.rels@[k2].off != o,
        decreases img.rels@.len() - k,
    {
        if img.rels[k].off as i128 == o {
            let ok = rel_alone_x(img, k);
            proof { lemma_rel_unique(*img, k as int, o as int); }
            return if ok { Some(img.rels[k].addend) } else { None };
        }
        k += 1;
    }
    None
}

// ---- reads ----

/// `all_pub` over `[l, h)`.
pub fn all_pub_x(a: &AbsState, r: Region, l: i128, h: i128) -> (res: bool)
    ensures res == all_pub(a@, r, l as int, h - 1),
{
    match r { Region::Image => true, _ => covers_x(a, r, l, h) }
}

pub fn mem_sec_x(a: &AbsState, r: Region, rg: Range, j: i128) -> (res: bool)
    requires 0 <= j, rg.lo <= rg.hi, rg.hi + j + 1 <= i128_max(),
    ensures res == mem_sec(a@, r, rg, j as int),
{
    !all_pub_x(a, r, rg.lo + j, rg.hi + j + 1)
}

/// Lane `j` of an `n`-byte read (`load`, `mem16`).
pub fn lane_x(a: &AbsState, r: Region, rg: Range, n: u64, j: u8) -> (b: bool)
    requires j < 16, n <= 16, rg.lo <= rg.hi, rg.hi + n <= i128_max(),
    ensures b == (j < n && mem_sec(a@, r, rg, j as int)),
{
    (j as u64) < n && mem_sec_x(a, r, rg, j as i128)
}

pub proof fn lemma_slot_vok(stk: Seq<(i128, AbsVal)>, o: int)
    requires forall|k: int| 0 <= k < stk.len() ==> vok(#[trigger] stk[k].1),
    ensures slot_at(stk, o) matches Some(v) ==> vok(v),
    decreases stk.len(),
{
    if stk.len() > 0 && stk.last().0 != o {
        let s = stk.drop_last();
        assert forall|k: int| 0 <= k < s.len() implies vok(#[trigger] s[k].1) by { assert(s[k] == stk[k]); }
        lemma_slot_vok(s, o);
    }
}

pub fn load_x(img: &Image, seed: &Seed, depth: u64, a: &AbsState, r: Region, rg: Range, w: Width) -> (v: AbsVal)
    requires wf(a@), ranges_ok(a@), w != Width::W16, rg.lo <= rg.hi, rg.hi + width_bytes(w) <= i128_max(),
    ensures v == load(env(*img, *seed, depth as nat), a@, r, rg, w), vok(v),
{
    let ex = is_w8(w) && rg.lo == rg.hi;
    if ex && matches!(r, Region::Stack) {
        if let Some(v) = slot_at_x(&a.stk, rg.lo) {
            proof { lemma_slot_vok(a@.stk, rg.lo as int); }
            return v;
        }
    }
    if ex && matches!(r, Region::Image) {
        if let Some(x) = rel_slot_x(img, rg.lo) {
            return ptr_at_x(Region::Image, x as i128);
        }
    }
    let n = wb_x(w);
    let sec = mk8_x(lane_x(a, r, rg, n, 0), lane_x(a, r, rg, n, 1), lane_x(a, r, rg, n, 2), lane_x(a, r, rg, n, 3),
        lane_x(a, r, rg, n, 4), lane_x(a, r, rg, n, 5), lane_x(a, r, rg, n, 6), lane_x(a, r, rg, n, 7));
    AbsVal { sec, kind: Kind::Num, range: full_w_x(w) }
}

/// `rd`: `None` where the read may fault or the memory rule fails.
pub fn rd_x(img: &Image, seed: &Seed, depth: u64, a: &AbsState, o: Opnd, w: Width, next: u64) -> (r: Option<AbsVal>)
    requires wf(a@), ranges_ok(a@),
    ensures r == rd(env(*img, *seed, depth as nat), a@, o, w, next), r matches Some(v) ==> vok(v),
{
    if matches!(w, Width::W16) {
        return None;
    }
    match o {
        Opnd::Reg(g) => Some(trunc_x(w, gpr_x(a, g))),
        Opnd::Imm(i) => Some(cst_x(w, imm_mod_x(i, w))),
        Opnd::Xmm(x) => if x < 16 {
            Some(AbsVal { sec: (a.xmm[x as usize] as u8) & wmask_x(w), kind: Kind::Num, range: full_w_x(w) })
        } else {
            None
        },
        Opnd::RegH(g) => if matches!(w, Width::W1) {
            Some(AbsVal { sec: (gpr_x(a, g).sec >> 1u8) & 1u8, kind: Kind::Num, range: full_w_x(Width::W1) })
        } else {
            None
        },
        Opnd::Mem(m) => match acc_x(img, seed, depth, a, m, next, wb_x(w), false) {
            Some((r, rg)) => Some(load_x(img, seed, depth, a, r, rg, w)),
            None => None,
        },
    }
}

// ---- writes ----

/// `cut_ivs`.
pub fn cut_ivs_x(ivs: &Vec<(i128, i128, bool)>, l: i128, h: i128) -> (r: Vec<(i128, i128, bool)>)
    ensures r@ == cut_ivs(ivs@, l, h),
{
    let mut r: Vec<(i128, i128, bool)> = Vec::new();
    let mut i = 0;
    while i < ivs.len()
        invariant
            i <= ivs@.len(), r@.len() == 2 * i,
            forall|k: int| 0 <= k < 2 * i ==> #[trigger] r@[k] == cut_ivs(ivs@, l, h)[k],
        decreases ivs@.len() - i,
    {
        let (lo, hi, s) = ivs[i];
        r.push((lo, if hi < l { hi } else { l }, s));
        r.push((if lo > h { lo } else { h }, hi, s));
        proof {
            let c = cut_ivs(ivs@, l, h);
            assert(c[2 * i as int] == r@[2 * i as int]);
            assert(c[2 * i as int + 1] == r@[2 * i as int + 1]);
        }
        i += 1;
    }
    proof { assert(r@ =~= cut_ivs(ivs@, l, h)); }
    r
}

/// `cut_region`.
pub fn cut_region_x(mem: &Vec<RegionTaint>, r: Region, l: i128, h: i128) -> (res: Vec<RegionTaint>)
    ensures mv(res@) == cut_region(mv(mem@), r, l, h),
{
    let mut res: Vec<RegionTaint> = Vec::new();
    let mut i = 0;
    while i < mem.len()
        invariant
            i <= mem@.len(), res@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] res@[k])@ == cut_region(mv(mem@), r, l, h)[k],
        decreases mem@.len() - i,
    {
        let t = &mem[i];
        let ivs = if eq_region(t.region, r) { cut_ivs_x(&t.ivs, l, h) } else { clone_vec(&t.ivs) };
        res.push(RegionTaint { region: t.region, ivs });
        proof { assert(mv(mem@)[i as int] == mem@[i as int]@); }
        i += 1;
    }
    proof { assert(mv(res@) =~= cut_region(mv(mem@), r, l, h)); }
    res
}

/// `forall j < n. !bit16(m, j)`.
fn lanes_pub_x(m: u16, n: u64) -> (r: bool)
    requires n <= 16,
    ensures r == forall|j: int| 0 <= j < n ==> !#[trigger] bit16(m, j),
{
    let mut j: u64 = 0;
    while j < n
        invariant j <= n, n <= 16, forall|k: int| 0 <= k < j ==> !#[trigger] bit16(m, k),
        decreases n - j,
    {
        if bit16_x(m, j as u16) {
            return false;
        }
        j += 1;
    }
    true
}

/// The claims of an exact `n`-byte store at offset `lo`: one byte each, lane `j` secret iff `bit16(m, j)`.
fn claim_ivs(lo: i128, n: u64, m: u16, Ghost(sec): Ghost<spec_fn(int) -> bool>) -> (r: Vec<(i128, i128, bool)>)
    requires n <= 16, lo + n <= i128_max(), forall|j: int| 0 <= j < n ==> #[trigger] sec(j) == bit16(m, j),
    ensures r@ == Seq::new(n as nat, |j: int| ((lo + j) as i128, (lo + j + 1) as i128, sec(j))),
{
    let mut r: Vec<(i128, i128, bool)> = Vec::new();
    let mut j: u64 = 0;
    while j < n
        invariant
            j <= n, n <= 16, lo + n <= i128_max(), r@.len() == j,
            forall|j2: int| 0 <= j2 < n ==> #[trigger] sec(j2) == bit16(m, j2),
            forall|k: int| 0 <= k < j ==> #[trigger] r@[k] == ((lo + k) as i128, (lo + k + 1) as i128, sec(k)),
        decreases n - j,
    {
        r.push((lo + j as i128, lo + j as i128 + 1, bit16_x(m, j as u16)));
        j += 1;
    }
    proof { assert(r@ =~= Seq::new(n as nat, |j: int| ((lo + j) as i128, (lo + j + 1) as i128, sec(j)))); }
    r
}

/// `stk` without the slots an access over `[lo, h)` overlaps (`store`).
pub fn drop_slots_x(stk: &Vec<(i128, AbsVal)>, lo: i128, h: i128) -> (r: Vec<(i128, AbsVal)>)
    requires forall|k: int| 0 <= k < stk@.len() ==> vok(#[trigger] stk@[k].1),
    ensures
        r@ == stk@.filter(|s: (i128, AbsVal)| !(s.0 < h && lo < s.0 + 8)),
        forall|k: int| 0 <= k < r@.len() ==> vok(#[trigger] r@[k].1),
{
    let mut r: Vec<(i128, AbsVal)> = Vec::new();
    let mut i = 0;
    while i < stk.len()
        invariant
            i <= stk@.len(), r@ == stk@.take(i as int).filter(|s: (i128, AbsVal)| !(s.0 < h && lo < s.0 + 8)),
            forall|k: int| 0 <= k < stk@.len() ==> vok(#[trigger] stk@[k].1),
            forall|k: int| 0 <= k < r@.len() ==> vok(#[trigger] r@[k].1),
        decreases stk@.len() - i,
    {
        let (o, v) = stk[i];
        if !(o < h && (o > i128::MAX - 8 || lo < o + 8)) {
            r.push((o, v));
        }
        proof {
            reveal(Seq::filter);
            assert(stk@.take(i as int + 1).drop_last() =~= stk@.take(i as int));
            assert(stk@.take(i as int + 1).last() == stk@[i as int]);
        }
        i += 1;
    }
    proof { assert(stk@.take(stk@.len() as int) =~= stk@); }
    r
}

/// `store`: an `n`-byte store at offsets `rg` of `r`, lane `j` secret iff `sec(j)` (`bit16(m, j)`).
pub fn store_x(a: AbsState, r: Region, rg: Range, n: u64, m: u16, Ghost(sec): Ghost<spec_fn(int) -> bool>, v: AbsVal,
    slot: bool) -> (b: AbsState)
    requires
        wf(a@), ranges_ok(a@), vok(v), 1 <= n <= 16, rg.lo <= rg.hi, rg.hi + n <= i128_max(),
        forall|j: int| 0 <= j < n ==> #[trigger] sec(j) == bit16(m, j),
    ensures b@ == store(a@, r, rg, n as nat, sec, v, slot), wf(b@), ranges_ok(b@),
{
    let ghost a0 = a@;
    proof {
        assert(mv(a.mem@) =~= a0.mem);
        assert forall|k: int| 0 <= k < a.stk@.len() implies vok(#[trigger] a.stk@[k].1) by { assert(a.stk@[k] == a0.stk[k]); }
    }
    let h = rg.hi + n as i128;
    let ex = rg.lo == rg.hi;
    let allpub = lanes_pub_x(m, n);
    proof {
        if allpub {
            assert forall|j: int| 0 <= j < n implies !#[trigger] sec(j) by { assert(!bit16(m, j)); }
        } else {
            let j = choose|j: int| 0 <= j < n && #[trigger] bit16(m, j);
            assert(sec(j));
        }
    }
    let stack = matches!(r, Region::Stack);
    let mut mem = if ex || !allpub { cut_region_x(&a.mem, r, rg.lo, h) } else { a.mem };
    let ghost mem1 = mv(mem@);
    if ex {
        assert(rg.lo + n <= i128_max());
        assert(forall|j: int| 0 <= j < n ==> #[trigger] sec(j) == bit16(m, j));
        let ivs = claim_ivs(rg.lo, n, m, Ghost(sec));
        mem.push(RegionTaint { region: r, ivs });
    }
    let mut stk = if stack { drop_slots_x(&a.stk, rg.lo, h) } else { a.stk };
    let ghost stk1 = stk@;
    if stack && ex && slot {
        stk.push((rg.lo, v));
    }
    let b = AbsState { gpr: a.gpr, flags: a.flags, xmm: a.xmm, mem, stk, cmp: a.cmp, depth: a.depth, lens: a.lens, rel: a.rel };
    proof {
        reveal(store);
        let s = store(a0, r, rg, n as nat, sec, v, slot);
        if ex {
            assert(mv(mem@) =~= mem1.push(RegT { region: r, ivs: Seq::new(n as nat, |j: int| ((rg.lo + j) as i128, (rg.lo + j + 1) as i128, sec(j))) }));
        }
        assert(b@.mem =~= mv(mem@));
        assert(b@.mem =~= s.mem);
        assert(b@.stk =~= s.stk);
        assert forall|k: int| 0 <= k < b@.stk.len() implies vok(#[trigger] b@.stk[k].1) by {
            if k < stk1.len() { assert(b@.stk[k] == stk1[k]); }
        }
    }
    b
}

proof fn lemma_bit8_16(s: u8, j: u8)
    requires j < 8,
    ensures bit8(s, j as int) == bit16(s as u16, j as int),
{
    assert(((s >> j) & 1u8 == 1u8) == (((s as u16) >> (j as u16)) & 1u16 == 1u16)) by (bit_vector) requires j < 8;
}

/// `wr`: `None` where the write may fault or the memory rule fails.
pub fn wr_x(img: &Image, seed: &Seed, depth: u64, a: AbsState, o: Opnd, w: Width, v: AbsVal, next: u64) -> (r: Option<AbsState>)
    requires wf(a@), ranges_ok(a@), vok(v),
    ensures
        opt_st(r) == wr(env(*img, *seed, depth as nat), a@, o, w, v, next),
        r matches Some(b) ==> wf(b@) && ranges_ok(b@),
{
    if matches!(w, Width::W16) {
        return None;
    }
    match o {
        Opnd::Reg(g) => {
            let old = gpr_x(&a, g);
            let mut b = a;
            set_gpr_x(&mut b, g, merge_x(w, old, v));
            Some(b)
        },
        Opnd::RegH(g) => if matches!(w, Width::W1) {
            let old = gpr_x(&a, g);
            let mut b = a;
            set_gpr_x(&mut b, g, AbsVal { sec: (old.sec & !2u8) | ((v.sec & 1u8) << 1u8), kind: Kind::Num, range: full_w_x(Width::W8) });
            Some(b)
        } else {
            None
        },
        Opnd::Mem(m) => {
            let n = wb_x(w);
            match acc_x(img, seed, depth, &a, m, next, n, true) {
                Some((r, rg)) => {
                    proof {
                        assert forall|j: int| 0 <= j < n implies #[trigger] bit8(v.sec, j) == bit16(v.sec as u16, j) by {
                            lemma_bit8_16(v.sec, j as u8);
                        }
                    }
                    Some(store_x(a, r, rg, n, v.sec as u16, Ghost(|j: int| bit8(v.sec, j)), v, is_w8(w)))
                },
                None => None,
            }
        },
        _ => None,
    }
}

pub fn at_rsp_x(d: i64) -> (o: Opnd)
    ensures o == at_rsp(d),
{
    Opnd::Mem(Mem { base: Some(Gpr::Rsp), index: None, scale: 1, disp: d, rip: false })
}

/// `push`: store at `rsp - 8`, then `rsp -= 8`.
pub fn push_x(img: &Image, seed: &Seed, depth: u64, a: AbsState, v: AbsVal, next: u64) -> (r: Option<AbsState>)
    requires wf(a@), ranges_ok(a@), vok(v),
    ensures
        opt_st(r) == push(env(*img, *seed, depth as nat), a@, v, next),
        r matches Some(b) ==> wf(b@) && ranges_ok(b@),
{
    let rsp = gpr_x(&a, Gpr::Rsp);
    match wr_x(img, seed, depth, a, at_rsp_x(-8), Width::W8, v, next) {
        Some(b) => {
            let mut b = b;
            set_gpr_x(&mut b, Gpr::Rsp, sub_val_x(Width::W8, rsp, cst_x(Width::W8, 8)));
            Some(b)
        },
        None => None,
    }
}

/// `pop`: the value at `rsp` and the state with `rsp += 8`, no facts.
pub fn pop_x(img: &Image, seed: &Seed, depth: u64, a: AbsState, next: u64) -> (r: Option<(AbsVal, AbsState)>)
    requires wf(a@), ranges_ok(a@),
    ensures
        match pop(env(*img, *seed, depth as nat), a@, next) {
            Some((v, b)) => r matches Some((v2, b2)) && v2 == v && b2@ == b,
            None => r is None,
        },
        r matches Some((v, b)) ==> vok(v) && wf(b@) && ranges_ok(b@),
{
    match rd_x(img, seed, depth, &a, at_rsp_x(0), Width::W8, next) {
        Some(v) => {
            let rsp = gpr_x(&a, Gpr::Rsp);
            let mut b = a;
            set_gpr_x(&mut b, Gpr::Rsp, add_val_x(Width::W8, rsp, cst_x(Width::W8, 8)));
            b.rel = crate::rel::NumRel { facts: Vec::new(), cong: Vec::new() };
            proof { assert(b@ =~= crate::rel::with_rel(set_gpr(a@, Gpr::Rsp, add_val(Width::W8, gpr(a@, Gpr::Rsp), cst(Width::W8, 8))), crate::rel::rel_none())); }
            Some((v, b))
        },
        None => None,
    }
}

// ---- indirect targets ----

pub fn target_pc_x(v: AbsVal) -> (r: Option<u64>)
    ensures r == target_pc(v),
{
    if v.sec != 0 {
        None
    } else {
        match v.kind {
            Kind::Code(x) => Some(x),
            Kind::Ptr(Region::Image) => if v.range.lo == v.range.hi && 0 <= v.range.lo && v.range.lo < 0x1_0000_0000_0000_0000 {
                Some(v.range.lo as u64)
            } else {
                None
            },
            _ => None,
        }
    }
}

pub fn ind_target_x(img: &Image, seed: &Seed, depth: u64, a: &AbsState, o: Opnd, next: u64) -> (r: Option<u64>)
    requires wf(a@), ranges_ok(a@),
    ensures r == ind_target(env(*img, *seed, depth as nat), a@, o, next),
{
    match o {
        Opnd::Reg(g) => target_pc_x(gpr_x(a, g)),
        Opnd::Mem(m) => match acc_x(img, seed, depth, a, m, next, 8, false) {
            Some((Region::Image, rg)) => match rel_slot_x(img, rg.lo) {
                Some(x) => if rg.lo == rg.hi && x >= 0 { Some(x as u64) } else { None },
                None => None,
            },
            _ => None,
        },
        _ => None,
    }
}

} // verus!

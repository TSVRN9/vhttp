//! Inference's state normaliser (docs/design/ct-asm.md §6.3): a store cuts every interval of its region in two
//! (`taint_ops::cut_ivs`, empty pieces kept) and adds one interval per byte, so along a path of `k` stores a state's
//! claims grow as `2^k`. `infer` keeps each state it records in this form instead: per region, the public claims as
//! sorted, disjoint, non-adjacent, non-empty intervals (a secret or empty interval claims nothing, `pub_at`). Like
//! `infer`, unproved beyond termination and memory safety: `judge::check_cert` validates the entries it yields.
use crate::taint::*;
use vstd::prelude::*;

verus! {

/// `ivs` (sorted, disjoint, non-adjacent) with `[lo, hi)` added, merged with every interval it overlaps or touches.
fn add_iv(ivs: &Vec<(i128, i128, bool)>, lo: i128, hi: i128) -> (r: Vec<(i128, i128, bool)>) {
    let mut r: Vec<(i128, i128, bool)> = Vec::new();
    let (mut lo, mut hi) = (lo, hi);
    let mut placed = false;
    let mut k = 0;
    while k < ivs.len()
        invariant k <= ivs.len(),
        decreases ivs.len() - k,
    {
        let (a, b, _) = ivs[k];
        if b < lo {
            r.push((a, b, false));
        } else if hi < a {
            if !placed { r.push((lo, hi, false)); placed = true; }
            r.push((a, b, false));
        } else {
            if a < lo { lo = a; }
            if b > hi { hi = b; }
        }
        k += 1;
    }
    if !placed { r.push((lo, hi, false)); }
    r
}

/// A value whose range is empty (`lo > hi`: no run of the branch that refined it) as a point range above it under
/// `taint_ops::le_range`: `[lo, lo]`, or `[hi, hi]` where `lo` is no 64-bit number.
fn point_x(v: AbsVal) -> AbsVal {
    if v.range.lo <= v.range.hi { return v; }
    let p = if 0 <= v.range.lo && v.range.lo < 0x1_0000_0000_0000_0000i128 { v.range.lo } else { v.range.hi };
    AbsVal { sec: v.sec, kind: v.kind, range: Range { lo: p, hi: p, lt: v.range.lt } }
}

/// `s` with every empty register and stack-slot range made a point (`point_x`): a state a refinement left empty
/// describes no run, and recorded as it is it would fail `ranges_ok`; the point state is above it under `le`.
pub fn points_x(s: AbsState) -> (r: AbsState) {
    let mut gpr: Vec<AbsVal> = Vec::new();
    let mut k = 0;
    while k < s.gpr.len()
        invariant k <= s.gpr.len(),
        decreases s.gpr.len() - k,
    {
        gpr.push(point_x(s.gpr[k]));
        k += 1;
    }
    let mut stk: Vec<(i128, AbsVal)> = Vec::new();
    let mut k = 0;
    while k < s.stk.len()
        invariant k <= s.stk.len(),
        decreases s.stk.len() - k,
    {
        stk.push((s.stk[k].0, point_x(s.stk[k].1)));
        k += 1;
    }
    AbsState { gpr, flags: s.flags, xmm: s.xmm, mem: s.mem, stk, cmp: s.cmp, depth: s.depth, lens: s.lens, rel: s.rel }
}

/// `s` with its region claims in normal form; the registers, flags, stack slots and the rest are moved unchanged.
pub fn norm_x(s: AbsState) -> (r: AbsState) {
    let mut mem: Vec<RegionTaint> = Vec::new();
    let mut i = 0;
    while i < s.mem.len()
        invariant i <= s.mem.len(),
        decreases s.mem.len() - i,
    {
        let r = s.mem[i].region;
        let mut j = 0;
        while j < mem.len() && mem[j].region != r
            invariant j <= mem.len(),
            decreases mem.len() - j,
        {
            j += 1;
        }
        let mut ivs = if j < mem.len() { mem.remove(j).ivs } else { Vec::new() };
        let mut q = 0;
        while q < s.mem[i].ivs.len()
            invariant q <= s.mem[i as int].ivs.len(), i < s.mem.len(),
            decreases s.mem[i as int].ivs.len() - q,
        {
            let (lo, hi, sec) = s.mem[i].ivs[q];
            if !sec && lo < hi { ivs = add_iv(&ivs, lo, hi); }
            q += 1;
        }
        if ivs.len() > 0 { mem.push(RegionTaint { region: r, ivs }); }
        i += 1;
    }
    AbsState { gpr: s.gpr, flags: s.flags, xmm: s.xmm, mem, stk: s.stk, cmp: s.cmp, depth: s.depth, lens: s.lens, rel: s.rel }
}

} // verus!

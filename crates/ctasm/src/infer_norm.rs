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
    AbsState { gpr: s.gpr, flags: s.flags, xmm: s.xmm, mem, stk: s.stk, cmp: s.cmp, depth: s.depth }
}

} // verus!

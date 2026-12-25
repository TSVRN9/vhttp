//! Where the constants of the MIR are in the file. Nothing here is trusted: `ef_known::check_known` checks the table.
use ctmir::mir::{GlobalAlloc, MirCrate};
use std::collections::{BTreeMap, BTreeSet};
use x86::ef_known::KTab;
use x86::elf::Image;

/// The file's bytes at `a`, if they are the global's but for its pointers.
fn like<'a>(img: &'a Image, g: &ctmir::mir::Allocation, a: u64) -> Option<&'a [u8]> {
    let d = img.segs.iter().find(|s| !s.w && s.vaddr <= a && a - s.vaddr < s.data.len() as u64).and_then(|s| s.data[(a - s.vaddr) as usize..].get(..g.bytes.len()))?;
    let ptr = |i: usize| g.provenance.ptrs.iter().any(|p| p.0 <= i && i < p.0 + 8);
    (a % g.align == 0 && g.bytes.iter().zip(d).enumerate().all(|(i, (b, v))| b.is_none_or(|b| b == *v) || ptr(i))).then_some(d)
}

/// Where the file has global `k` at `a`, with what it points to: `None` if it has not.
fn placed(m: &ctmir::mir::MirCrate, img: &Image, k: usize, a: u64, out: &mut Vec<(usize, u64)>, code: &mut Vec<(usize, u64)>) -> bool {
    use ctmir::mir::GlobalAlloc::*;
    if out.contains(&(k, a)) { return true; }
    let Memory(g) = &m.allocs[k].alloc else { return false };
    let Some(d) = like(img, g, a) else { return false };
    out.push((k, a));
    g.provenance.ptrs.iter().all(|&(o, id)| {
        let x = u64::from_le_bytes(d[o..o + 8].try_into().unwrap());
        let off = (0..8).fold(0, |n, i| n | (g.bytes[o + i].unwrap() as u64) << (8 * i));
        let t = m.allocs.iter().position(|r| r.id == id).unwrap();
        match &m.allocs[t].alloc {
            Memory(_) => placed(m, img, t, x.wrapping_sub(off), out, code),
            VTable(..) => placed(m, img, t + 1, x.wrapping_sub(off), out, code),
            Function(j) => { code.push((ctmir::sem_eff_xe::x_fn_alloc(j).unwrap(), x)); true }
            _ => false,
        }
    })
}

/// The places that the code at `at..at + n` may point to: four bytes and what they are away from their end.
fn points(img: &Image, at: u64, n: u64, out: &mut BTreeSet<u64>) {
    let Some((g, o)) = img.segs.iter().find(|s| s.x && s.vaddr <= at && at - s.vaddr < s.data.len() as u64).map(|s| (s, (at - s.vaddr) as usize)) else { return };
    let d = &g.data[o..g.data.len().min(o + n as usize)];
    for (i, w) in d.windows(4).enumerate() { out.insert((at + i as u64 + 4).wrapping_add(i32::from_le_bytes(w.try_into().unwrap()) as i64 as u64)); }
}

/// Where the constants of the MIR are in the file: found by search, those with pointers first, as they say which copy of a string they mean. Of the places that hold the bytes of another, the one
/// that a function whose MIR names it points to (`fns`: address, size and instance of each), else one that any function points to.
pub fn constants(m: &MirCrate, img: &Image, fns: &[(u64, u64, usize)]) -> KTab {
    let (mut copy, mut code): (Vec<(usize, u64)>, Vec<_>) = (vec![], vec![]);
    let mut by: BTreeMap<usize, BTreeSet<u64>> = BTreeMap::new();
    let mut any = BTreeSet::new();
    for &(at, n, i) in fns {
        let mut to = BTreeSet::new();
        points(img, at, n, &mut to);
        let b = format!("{:?}", m.insts[i].body);
        let ids: BTreeSet<usize> = b.split("ptrs: [(0, ").skip(1).filter_map(|t| t[..t.find(')')?].parse().ok()).collect();
        for (k, a) in m.allocs.iter().enumerate() { if ids.contains(&a.id) { by.entry(k).or_default().extend(to.iter()); } }
        any.append(&mut to);
    }
    let none = BTreeSet::new();
    for ptrs in [true, false] {
        for k in 0..m.allocs.len() {
            let GlobalAlloc::Memory(g) = &m.allocs[k].alloc else { continue };
            if g.bytes.is_empty() || g.provenance.ptrs.is_empty() == ptrs || copy.iter().any(|c| c.0 == k) { continue; }
            let own = by.get(&k).unwrap_or(&none);
            // a longer one begins there, whose copy this then is
            let longer = |a: u64| m.allocs.iter().any(|r| if let GlobalAlloc::Memory(x) = &r.alloc { x.bytes.len() > g.bytes.len() && like(img, x, a).is_some() } else { false });
            let hits = img.segs.iter().filter(|g| !g.w && !g.x).flat_map(|g| g.vaddr..g.vaddr + g.data.len() as u64).filter(|a| like(img, g, *a).is_some()).filter_map(|a| {
                let (mut o, mut c) = (copy.clone(), code.clone());
                placed(m, img, k, a, &mut o, &mut c).then_some((a, o, c))
            });
            if let Some((_, o, c)) = hits.min_by_key(|h| (if own.contains(&h.0) { 0 } else if any.contains(&h.0) { 1 } else { 2 }, longer(h.0))) { (copy, code) = (o, c); }
        }
    }
    // LLVM has no global of no bytes: a pointer to it is its alignment, as `NonNull::dangling` is
    for k in 0..m.allocs.len() { if let GlobalAlloc::Memory(g) = &m.allocs[k].alloc { if g.bytes.is_empty() && copy.iter().all(|c| c.0 != k) { copy.push((k, g.align)); } } }
    code.sort();
    code.dedup();
    KTab { copy, code }
}

#[allow(dead_code)]
pub fn again(k: &KTab) -> KTab { KTab { copy: k.copy.clone(), code: k.code.clone() } }

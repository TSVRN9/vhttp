//! Where the constants of the MIR are in the file. Nothing here is trusted: `ef_known::check_known` checks the table.
use ctmir::mir::{GlobalAlloc, MirCrate};
use x86::ef_known::KTab;
use x86::elf::Image;

/// Where the file has global `k` at `a`, with what it points to: `None` if it has not.
fn placed(m: &ctmir::mir::MirCrate, img: &Image, k: usize, a: u64, out: &mut Vec<(usize, u64)>, code: &mut Vec<(usize, u64)>) -> bool {
    use ctmir::mir::GlobalAlloc::*;
    if out.contains(&(k, a)) { return true; }
    let Memory(g) = &m.allocs[k].alloc else { return false };
    let Some(d) = img.segs.iter().find(|s| !s.w && s.vaddr <= a && a - s.vaddr < s.data.len() as u64).and_then(|s| s.data[(a - s.vaddr) as usize..].get(..g.bytes.len())) else { return false };
    let ptr = |i: usize| g.provenance.ptrs.iter().any(|p| p.0 <= i && i < p.0 + 8);
    if a % g.align != 0 || !g.bytes.iter().zip(d).enumerate().all(|(i, (b, v))| ptr(i) || b.is_none_or(|b| b == *v)) { return false; }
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

/// Where the constants of the MIR are in the file: found by search, those with pointers first, as they say which copy of a string they mean.
pub fn constants(m: &MirCrate, img: &Image) -> KTab {
    let (mut copy, mut code): (Vec<(usize, u64)>, Vec<_>) = (vec![], vec![]);
    for ptrs in [true, false] {
        for k in 0..m.allocs.len() {
            let GlobalAlloc::Memory(g) = &m.allocs[k].alloc else { continue };
            if g.bytes.is_empty() || g.provenance.ptrs.is_empty() == ptrs || copy.iter().any(|c| c.0 == k) { continue; }
            let hit = img.segs.iter().filter(|g| !g.w && !g.x).flat_map(|g| g.vaddr..g.vaddr + g.data.len() as u64).find_map(|a| {
                let (mut o, mut c) = (copy.clone(), code.clone());
                placed(m, img, k, a, &mut o, &mut c).then_some((o, c))
            });
            if let Some(h) = hit { (copy, code) = h; }
        }
    }
    code.sort();
    code.dedup();
    KTab { copy, code }
}

#[allow(dead_code)]
pub fn again(k: &KTab) -> KTab { KTab { copy: k.copy.clone(), code: k.code.clone() } }

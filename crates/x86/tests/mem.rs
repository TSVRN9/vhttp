//! `check_mem` accepts an image with the four routines and refuses it with a byte changed, a relocation in the code, a
//! wrong symbol, a writable code segment or overlapping segments.
use x86::elf::{Image, Rel, RelKind, Seg};
use x86::mem::{check_mem, MemTab};
use x86::mem_img::{cmp_code_x, cpy_code_x, set_code_x};

fn image() -> (Image, MemTab) {
    let mut d = vec![0xccu8; 16];
    let cpy = 0x1000 + d.len() as u64;
    d.extend_from_slice(&cpy_code_x());
    let set = 0x1000 + d.len() as u64;
    d.extend_from_slice(&set_code_x());
    let cmp = 0x1000 + d.len() as u64;
    d.extend_from_slice(&cmp_code_x());
    d.push(0xcc);
    let n = d.len() as u64;
    let segs = vec![
        Seg { vaddr: 0x1000, data: d, memsz: n, r: true, w: false, x: true },
        Seg { vaddr: 0x3000, data: vec![0; 8], memsz: 64, r: true, w: true, x: false },
    ];
    let rels = vec![Rel { off: 0x3000, kind: RelKind::Relative, sym: vec![], addend: 0x1000 }];
    (Image { fixed: false, segs, syms: vec![], rels, relro_lo: 0, relro_hi: 0 }, MemTab { memcpy: cpy, memmove: cpy, memset: set, bcmp: cmp })
}

fn refused(change: impl Fn(&mut Image, &mut MemTab)) {
    let (mut img, mut t) = image();
    change(&mut img, &mut t);
    assert!(!check_mem(&img, &t));
}

#[test]
fn accepts_and_refuses() {
    let (img, t) = image();
    assert!(check_mem(&img, &t));
    for i in 16..img.segs[0].data.len() - 1 {
        refused(|m, _| m.segs[0].data[i] ^= 1);
    }
    refused(|m, _| m.rels[0].off = 0x1010);
    refused(|m, _| m.rels[0].kind = RelKind::GlobDat);
    refused(|m, _| m.segs[0].w = true);
    refused(|m, _| m.segs[1].vaddr = 0x1100);
    refused(|_, t| t.memset += 1);
    refused(|_, t| t.bcmp = t.memcpy);
}

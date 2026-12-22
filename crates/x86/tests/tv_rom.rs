//! `tv_rom` and `tv_step_ro` on a hand-made image: a jump table is followed only where the facts of the path fix the index, a word that
//! may be written or that a relocation covers in part is refused.
use x86::decode::decode;
use x86::elf::{Image, Rel, RelKind, Seg};
use x86::tv_rom::{rom_x, roms};
use x86::tv_step::{sym_step, Go};
use x86::tv_sym::{RLen, Rg, SFl, MS};
use x86::tv_term::{Arena, Fact, Node};

/// lea tbl(%rip),%rcx; movslq (%rcx,%rdi,4),%rax; add %rcx,%rax; jmp *%rax; ret; ret, and from 0x40 the table {0x1010, 0x1011}.
fn image(w: bool) -> (Image, Vec<u8>) {
    let code = vec![0x48, 0x8d, 0x0d, 0x39, 0, 0, 0, 0x48, 0x63, 0x04, 0xb9, 0x48, 0x01, 0xc8, 0xff, 0xe0, 0xc3, 0xc3];
    let mut data = code.clone();
    data.resize(0x40, 0xcc);
    for t in [0x1010i32, 0x1011] {
        data.extend((t - 0x1040).to_le_bytes());
    }
    data.extend([0xff; 8]);
    data.extend([0; 16]);
    let n = data.len() as u64;
    let seg = Seg { vaddr: 0x1000, data, memsz: n, r: true, w, x: !w };
    let rels = vec![Rel { off: 0x1050, kind: RelKind::Relative, sym: vec![], addend: 0x1234 }];
    (Image { segs: vec![seg], syms: vec![], rels, relro_lo: 0, relro_hi: 0, fixed: false }, code)
}

#[test]
fn words() {
    let (img, _) = image(false);
    let get = |img: &Image, at, w| rom_x(img, at, w).map(|g| match g.len { RLen::Rom { at, v, rel, .. } => (at, v, rel), _ => unreachable!() });
    assert_eq!(get(&img, 0x1048, 4), Some((0x1048, 0xffff_ffff, false)));
    assert_eq!(get(&img, 0x1050, 8), Some((0x1050, 0x1234, true)));
    assert_eq!(get(&img, 0x1050, 4), None);
    assert_eq!(get(&img, 0x104c, 8), None);
    assert_eq!(get(&img, 0x2000, 8), None);
    assert_eq!(get(&image(true).0, 0x1048, 4), None);
}

/// Where the code goes from its start, if every step is taken.
fn run(idx: Option<u64>) -> Option<u64> {
    let (img, code) = image(false);
    let mut gs: Vec<Rg> = Vec::new();
    roms(&img, &code, 0x1000, &mut gs);
    for t in [0x1040, 0x1044] { assert!(gs.iter().any(|g| matches!(g.len, RLen::Rom { at, rel: false, .. } if at == t) && g.w == 4)); }
    let mut a = Arena { ns: (0..20).map(Node::Var).collect() };
    let mut g: Vec<usize> = (4..20).collect();
    g[4] = 3;
    let fs: Vec<Fact> = idx.map(|v| Fact { t: 4 + 7, v }).into_iter().collect();
    let mut m = MS { g, fl: SFl { cf: None, zf: None, sf: None, of: None, lt: None }, stk: vec![], pc: 0x1000, hs: vec![], log: vec![], x: vec![] };
    for _ in 0..4 {
        let at = (m.pc - 0x1000) as usize;
        let (i, l) = decode(&code[at..], m.pc).expect("decodes");
        assert!(matches!(sym_step(&mut a, 64, &gs, &fs, &mut m, &i, l as u64)?.0, Go::On));
    }
    Some(m.pc)
}

#[test]
fn jump_table() {
    assert_eq!(run(Some(0)), Some(0x1010));
    assert_eq!(run(Some(1)), Some(0x1011));
    assert_eq!(run(Some(4)), None); // a relocated word
    assert_eq!(run(Some(100)), None); // past the image
    assert_eq!(run(None), None);
}

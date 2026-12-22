//! Sanity check, not a guarantee: `read_elf` reads a real x86-64 PIE, this test's own glibc-linked executable.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
use x86::elf::{read_elf, RelKind};

#[test]
fn reads_own_executable() {
    let bytes = std::fs::read(std::env::current_exe().expect("own path")).expect("own bytes");
    let img = read_elf(&bytes).expect("read_elf is Some");
    let s = img.syms.iter().find(|s| String::from_utf8_lossy(&s.name).contains("reads_own_executable")).expect("own symbol");
    assert!(s.value != 0 && s.size > 0);
    assert!(img.segs.iter().any(|g| g.x && !g.w && g.vaddr <= s.value && s.value < g.vaddr + g.memsz));
    assert!(img.rels.iter().any(|r| r.kind == RelKind::Relative));
    // glibc imports: `loaded` is false for this image (design.md §6, D8).
    assert!(img.rels.iter().any(|r| r.kind == RelKind::GlobDat && !r.sym.is_empty()));
    assert!(img.relro_hi > img.relro_lo);
    // what else `loaded` asks of the segments holds of a real link
    assert!(img.segs.iter().all(|g| g.r && !(g.w && g.x)));
    assert!(img.segs.windows(2).all(|p| p[0].vaddr + p[0].memsz <= p[1].vaddr));
}

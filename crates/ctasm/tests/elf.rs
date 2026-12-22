//! Sanity check (rule 10, not a guarantee): `read_elf` reads the shipped server. Run by hand:
//! `cargo test -p ctasm --test elf -- --ignored` on `target/ct-binary/release/server` (CT_BINARY overrides the path).
//! On 38e02b07's build `14scalar_mult_ct` is at value 0x875b0, size 499; other builds move it, so the test checks
//! that it is present, defined and sized, and that the RELATIVE slots are present.
use ctasm::elf::{read_elf, RelKind};

#[test]
#[ignore]
fn reads_server() {
    let path = std::env::var("CT_BINARY")
        .unwrap_or_else(|_| format!("{}/../../target/ct-binary/release/server", env!("CARGO_MANIFEST_DIR")));
    let bytes = std::fs::read(&path).expect("server binary");
    let img = read_elf(&bytes).expect("read_elf is Some");
    let s = img.syms.iter().find(|s| String::from_utf8_lossy(&s.name).contains("14scalar_mult_ct")).expect("scalar_mult_ct");
    assert!(s.value != 0 && s.size > 0);
    assert!(img.rels.iter().any(|r| r.kind == RelKind::Relative));
    assert!(img.rels.iter().any(|r| r.kind == RelKind::GlobDat && !r.sym.is_empty()));
    assert!(img.segs.len() >= 3 && img.relro_hi > img.relro_lo);
    println!("{} syms, {} rels, scalar_mult_ct at {:#x} size {}", img.syms.len(), img.rels.len(), s.value, s.size);
}

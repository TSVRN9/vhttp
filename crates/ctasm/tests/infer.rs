//! Sanity check (rule 10, not a guarantee): by hand, `CT_SYM=<mangled substring> cargo test -p ctasm --test infer --
//! --ignored` on the 38e02b07 build (CT_BINARY overrides the path): the root's slice argument (rdi, length rsi) secret
//! makes `infer` give `Err` naming pc 0x8773f (the fixture's `jae` on the `bt`-set flag).
use ctasm::elf::read_elf;
use ctasm::infer::infer;
use ctasm::isa::Gpr;
use ctasm::seed::{ArgView, Loc, Seed, ViewLen};

#[test]
#[ignore]
fn fixture_rejects() {
    let path = std::env::var("CT_BINARY")
        .unwrap_or_else(|_| format!("{}/../../target/ct-binary/release/server", env!("CARGO_MANIFEST_DIR")));
    let img = read_elf(&std::fs::read(&path).expect("server binary")).expect("elf");
    let want = std::env::var("CT_SYM").expect("CT_SYM");
    let sym = img.syms.iter().find(|s| String::from_utf8_lossy(&s.name).contains(&want)).expect("symbol").value;
    let seed = Seed {
        pub_bytes: vec![],
        views: vec![ArgView { ptr: Loc::Reg(Gpr::Rdi), len: ViewLen::At(Loc::Reg(Gpr::Rsi), 1), secret: true, writable: false }],
        stack_args: 0,
    };
    let e = infer(&img, sym, &seed, 10_000_000).err().expect("must reject");
    let m = String::from_utf8_lossy(&e).to_string();
    assert!(m.contains("000000000008773f"), "{m}");
}

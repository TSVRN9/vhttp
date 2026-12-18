//! Measurement, not a guarantee (rule 10; docs/design/ct-asm.md §17.4): one root's certificate size. By hand, after a
//! ct-check run has written target/ct/out/shipped: `CT_ROOT=<root path> cargo test --release -p ctasm --test
//! ctx_measure -- --ignored --nocapture`, one root per process so an outside `time -v` reads its time and peak memory.
use ctasm::elf::read_elf;
use ctasm::infer::infer;
use ctasm::pipeline_x::{find_root_x, seed_x, sym_x, SymAt, ASM_FUEL};
use ctasm::seed_abi::abi_for;
use ctmir::json::parse;
use ctmir::policy::parse_manifests;
use ctmir::schema::decode;

#[test]
#[ignore]
fn ctx_measure() {
    let root = format!("{}/../..", env!("CARGO_MANIFEST_DIR"));
    let shp = format!("{root}/target/ct/out/shipped");
    let exe = std::fs::read_to_string(format!("{shp}/executables.txt")).expect("executables.txt");
    let img = read_elf(&std::fs::read(exe.trim()).expect("executable")).expect("elf");
    let ms: Vec<_> = ["crypto", "tls", "quictls", "quic", "loader"].iter().map(|c| {
        let b = std::fs::read(format!("{shp}/mir-{c}.json")).expect("dump");
        decode(parse(&b).expect("json")).expect("crate")
    }).collect();
    let mans = vec![std::fs::read(format!("{root}/tools/ct-driver/manifest.txt")).expect("manifest"),
        std::fs::read(format!("{root}/tools/ct-driver/manifest-parsers.txt")).expect("manifest-parsers")];
    let pol = parse_manifests(&mans).expect("policy");
    let path = std::env::var("CT_ROOT").expect("CT_ROOT").into_bytes();
    let (k, i) = find_root_x(&ms, &path).expect("root in a dump");
    let abi = abi_for(&ms[k], i).expect("abi");
    let seed = seed_x(&ms[k], &pol, i, &abi).expect("seed");
    let SymAt::At(sym) = sym_x(&img, &abi.symbol) else { println!("ctx-measure absent"); return };
    match infer(&img, sym, &seed, ASM_FUEL) {
        Ok(c) => println!("ctx-measure entries={} g={} depth={} check={}", c.at.len(), c.g.len(), c.depth,
            ctasm::judge::check_cert(&img, sym, &seed, &c)),
        Err(e) => println!("ctx-measure reject {}", String::from_utf8_lossy(&e)),
    }
}

//! `rt::row_contract` on the static executable as it ships (`TV_STATIC`: `target/static`, from `scripts/static-build.sh dump`; skipped when unset).
use ctmir::eval_tab::tabs;
use ctmir::json::parse;
use ctmir::policy::parse_manifests;
use ctmir::schema::decode;
use ctmir::sem_eff_search::{largest, walk};
use rt::row_contract::varint_len_kept;
use x86::elf::read_elf;
use x86::mem::MemTab;
use x86::refine::Row;
use x86::tv::Cert;

/// The code of `varint_len` keeps its contract, given `meets`; with one bit of it changed, and with a rank that is too small, nothing is claimed.
#[test]
fn varint_len() {
    let Ok(d) = std::env::var("TV_STATIC") else { return };
    std::thread::Builder::new().stack_size(1 << 30).spawn(move || {
        let man = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tools/ct-driver/manifest.txt");
        let m = decode(parse(&std::fs::read(format!("{d}/mir/mir-os_static-bin.json")).unwrap()).expect("parse")).expect("decode");
        let mut pol = parse_manifests(&vec![std::fs::read(man).unwrap()]).ok().expect("policy");
        for x in &m.insts { if !pol.translate_crates.contains(&x.krate) { pol.translate_crates.push(x.krate.clone()); } }
        let mut img = read_elf(&std::fs::read(format!("{d}/x86_64-unknown-linux-gnu/release/os-static")).unwrap()).expect("elf");
        let map = std::fs::read_to_string(format!("{d}/mir/image.txt")).unwrap();
        let sym = |n: &str| map.lines().find(|l| l.split(' ').nth(2) == Some(n)).map(|l| u64::from_str_radix(&l[..16], 16).unwrap()).expect(n);
        let mt = MemTab { memcpy: sym("memcpy"), memmove: sym("memmove"), memset: sym("memset"), bcmp: sym("bcmp") };
        let i = m.insts.iter().position(|x| x.name == b"wire::varint::varint_len").expect("varint_len");
        let row = map.lines().map(|l| l.split(' ').collect::<Vec<_>>()).find(|p| p[3].parse() == Ok(m.insts[i].id)).expect("its symbol");
        let (at, len) = (u64::from_str_radix(row[0], 16).unwrap(), u64::from_str_radix(row[1], 16).unwrap());
        let tb = tabs(&m).expect("tabs");
        let f = walk(&m, &tb, &largest(&m, &tb).unwrap(), i).unwrap();
        let (w, mut rk) = (f.witness(largest(&m, &tb).unwrap()), f.ranks(&m));
        let tab = vec![Row { inst: i, sym: at, stk: 0, eff: false }];
        let go = |img: &_, rk: &_| varint_len_kept(img, &mt, &m, &pol, &tab, vec![Cert { cuts: vec![], len: len + 15 }], 0, &w, rk);
        assert!(go(&img, &rk));
        rk[i] -= 1;
        assert!(!go(&img, &rk));
        rk[i] += 1;
        let k = img.segs.iter().position(|g| g.x && g.vaddr <= at && at < g.vaddr + g.data.len() as u64).unwrap();
        let o = (at + len - 2 - img.segs[k].vaddr) as usize;
        img.segs[k].data[o] ^= 1;
        assert!(!go(&img, &rk));
    }).unwrap().join().unwrap()
}

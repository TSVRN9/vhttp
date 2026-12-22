//! Rows whose parameters or results are not integers (docs/x86/design.md §8.5), on the shipped functions (`TV_OS`, `TV_MIR_DIR`: the dumps'
//! directory; skipped when unset): each is accepted, and with any one bit of its code changed it is refused, unless the changed instruction
//! computes the same (`same`).
use ctmir::eval_tab::{tabs, Tabs};
use ctmir::json::parse;
use ctmir::mir::*;
use ctmir::policy::{parse_manifests, Policy};
use ctmir::schema::decode;
use x86::decode::decode as dis;
use x86::elf::{read_elf, Image, RelKind};
use x86::mem::MemTab;
use x86::refine::Row;
use vstd::prelude::Ghost;
use x86::tv::{check_cert, check_table, Cert};

/// No byte routine is at these addresses.
static NOMEM: MemTab = MemTab { memcpy: u64::MAX, memmove: u64::MAX, memset: u64::MAX, bcmp: u64::MAX };

fn on(dump: &str, f: impl Fn(&mut Image, &MirCrate, &Tabs, &Policy) + Send + 'static) {
    let (Ok(d), Ok(os)) = (std::env::var("TV_MIR_DIR"), std::env::var("TV_OS")) else { return };
    let file = format!("{d}/mir-{dump}.json");
    std::thread::Builder::new().stack_size(1 << 30).spawn(move || {
        let man = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tools/ct-driver/manifest.txt");
        let m = decode(parse(&std::fs::read(file).unwrap()).expect("parse")).expect("decode");
        let tb = tabs(&m).expect("tabs");
        let pol = parse_manifests(&vec![std::fs::read(man).unwrap()]).ok().expect("policy");
        let mut img = read_elf(&std::fs::read(os).unwrap()).expect("elf");
        img.rels.retain(|r| r.kind == RelKind::Relative);
        f(&mut img, &m, &tb, &pol)
    }).unwrap().join().unwrap()
}

/// The function `name` in the dump and in the executable, whose symbol holds `part`, after the rows `called` (instance and symbol): checked as
/// shipped, then with each bit from `from` on changed. The changes that pass and decode to another instruction, as (offset, bit), with the code.
fn flips(img: &mut Image, m: &MirCrate, tb: &Tabs, pol: &Policy, fs: &[(&str, &str, u64)], from: usize) -> (Vec<u8>, Vec<(usize, u32)>) {
    let mut tab = vec![];
    let mut lens = vec![];
    for (name, part, stk) in fs {
        let inst = m.insts.iter().position(|x| x.name == name.as_bytes()).expect(name);
        let has = |n: &[u8]| n.windows(part.len()).any(|w| w == part.as_bytes());
        let s = img.syms.iter().find(|s| has(&s.name)).expect(part);
        tab.push(Row { inst, sym: s.value, stk: *stk, eff: false });
        lens.push(s.size);
    }
    let (sym, size) = (tab[tab.len() - 1].sym, lens[tab.len() - 1] as usize);
    let check = |img: &Image| {
        let cs = lens.iter().map(|n| Cert { cuts: vec![], len: n + 15 }).collect();
        check_cert(img, &NOMEM, m, tb, pol, &tab, cs, &vec![true; tab.len() - 1])
    };
    assert!(check(img).is_some(), "{} is refused", fs[fs.len() - 1].0);
    let k = img.segs.iter().position(|g| g.x && g.vaddr <= sym && sym < g.vaddr + g.data.len() as u64).unwrap();
    let o = (sym - img.segs[k].vaddr) as usize;
    let code = img.segs[k].data[o..o + size + 15].to_vec();
    let (mut passed, mut p) = (vec![], 0);
    while p < size {
        let (ins, l) = dis(&code[p..], sym + p as u64).expect("decode");
        let mut ch = String::new();
        if p >= from { for i in p..p + l { for bit in 0..8 {
            img.segs[k].data[o + i] ^= 1 << bit;
            if check(img).is_some() && !dis(&img.segs[k].data[o + p..o + p + 15], sym + p as u64).is_some_and(|(j, n)| j == ins && n == l) {
                passed.push((i, bit));
                ch += &format!(" {}.{bit}", i - p);
            }
            img.segs[k].data[o + i] ^= 1 << bit;
        } } }
        println!("{p:4x}: {:30}{ch}", code[p..p + l].iter().map(|b| format!("{b:02x}")).collect::<String>());
        p += l;
    }
    (code, passed)
}

/// An `Option<QPACK symbol>`-like enum by its tag to a 12-byte struct behind the hidden pointer, through a jump table. The changes that
/// mean the same: REX.W of a MOVZX, and MOVSX for MOVZX of a byte the path knows to be at most 0x62.
#[test]
fn result_area() {
    on("h3", |img, m, tb, pol| {
        let (code, got) = flips(img, m, tb, pol, &[("h3::qpack::static_sum::static_sum", "static_sum10static_sum", 0)], 0);
        if code[..7] == [0x48, 0x89, 0xf8, 0x40, 0x80, 0xfe, 0x62] { assert_eq!(got, vec![(0xd, 3), (0xf, 3)]); } else { println!("another build"); }
    });
}

/// An `Option<usize>` in rax and rdx.
#[test]
fn result_pair() {
    on("loader", |img, m, tb, pol| {
        let (code, got) = flips(img, m, tb, pol, &[("loader::load::x509::uint_b", "4x5096uint_b", 64)], 0);
        if code[..8] != [0x50, 0x49, 0x89, 0xc8, 0x49, 0x29, 0xd0, 0x76] { return println!("another build"); }
        // from 0x3f on and the targets at 0xd and 0x28: calls of panics; 0x3a..0x3c: rdx, which `None` leaves open; 0: which register is pushed
        let free = |k: usize| k >= 0x3f || k == 0xd || k == 0x28 || (0x3a..0x3d).contains(&k) || k == 0;
        let rest: Vec<(usize, u32)> = got.into_iter().filter(|x| !free(x.0)).collect();
        // JL for JS and JA for JNE after a comparison with 0; SUB and SBB for CMP of a register not used again; a shift's count modulo 32; and two at the MOVs
        // that take rdx to rcx and back: TEST, and an OR whose value the next MOV replaces.
        // At the two bounds checks JA for JAE (0xc, 0x27): they differ where the index is the length, and MIR panics there, of which a row claims
        // nothing; and rax, which is 1, for the index i + 1 (0x26): where MIR returns, the length is above both
        assert_eq!(rest, vec![(0xc, 2), (0x12, 2), (0x19, 1), (0x1d, 4), (0x1d, 5), (0x26, 1), (0x27, 2), (0x2f, 5), (0x2f, 6), (0x2f, 7), (0x31, 5), (0x34, 3)]);
    });
}

/// A call, then three words behind the hidden pointer, `(u64, u64, u64)`: from where its last word is put together, 0xce, to the RET.
#[test]
fn result_after_calls() {
    on("quic", |img, m, tb, pol| {
        let (code, got) = flips(img, m, tb, pol, &[("quic::route::key::word8", "3key5word8", 64), ("quic::route::key::enc_cid_at", "3key10enc_cid_at", 256)], 0xce);
        if code[0xce..0xd1] != [0x48, 0x09, 0xd1] || code[0x102] != 0xc3 { return println!("another build"); }
        // past the RET: panics
        let got: Vec<(usize, u32)> = got.into_iter().filter(|x| x.0 <= 0x102).collect();
        // OR of values below 2^32 at 32 bits, and ADD for an OR of values with no bit in common (0xce, 0xd5); MOVZX with REX.W, and of 16 bits of a
        // byte (0xd1); a shift's count modulo 64 (0xd8); three addends in another order (0xdc); the scale of no index register (0xe2)
        assert_eq!(got, vec![(0xce, 3), (0xcf, 3), (0xd1, 3), (0xd3, 0), (0xd5, 3), (0xd6, 3), (0xdb, 6), (0xdb, 7), (0xde, 2), (0xe5, 6), (0xe5, 7)]);
    });
}

/// One table over the static executable as it ships (`TV_STATIC`: `target/static`, from `scripts/static-build.sh dump`), nothing left out of the
/// file: `check_table`'s claim holds of these rows of it. With one bit of one row's code changed there is no table.
#[test]
fn table_of_the_static_executable() {
    let Ok(d) = std::env::var("TV_STATIC") else { return };
    std::thread::Builder::new().stack_size(1 << 30).spawn(move || {
        let man = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tools/ct-driver/manifest.txt");
        let m = decode(parse(&std::fs::read(format!("{d}/mir/mir-os_static-bin.json")).unwrap()).expect("parse")).expect("decode");
        let mut pol = parse_manifests(&vec![std::fs::read(man).unwrap()]).ok().expect("policy");
        for x in &m.insts { if !pol.translate_crates.contains(&x.krate) { pol.translate_crates.push(x.krate.clone()); } }
        let mut img = read_elf(&std::fs::read(format!("{d}/x86_64-unknown-linux-gnu/release/os-static")).unwrap()).expect("elf");
        let map = std::fs::read_to_string(format!("{d}/mir/image.txt")).unwrap();
        // address, size, position of the instance
        let find = |name: &str| map.lines().find_map(|l| {
            let p: Vec<&str> = l.split(' ').collect();
            let i = m.insts.iter().position(|x| p[3].parse() == Ok(x.id))?;
            (m.insts[i].name == name.as_bytes()).then(|| (u64::from_str_radix(p[0], 16).unwrap(), u64::from_str_radix(p[1], 16).unwrap(), i))
        }).expect(name);
        // a callee comes before its caller, so that the caller keeps its leakage function
        let names = [("loader::load::x509::uint_b", 64), ("loader::load::big::mask8", 0), ("loader::load::dershape::mask64", 0), ("quic::route::key::word8", 64),
            ("quic::route::key::enc_cid_at", 256), ("crypto::mont::load_be64", 64), ("crypto::bignum::ct_mask", 0), ("h3::qpack::huffman_table::huff_sorted", 64),
            ("h3::qpack::static_sum::static_sum", 64), ("h3::message::tchar_lc", 64), ("wire::varint::varint_len", 0), ("byteq::budget::mint", 0)];
        let fs: Vec<((u64, u64, usize), u64)> = names.iter().map(|(n, k)| (find(n), *k)).collect();
        let at_ = |n: &str| map.lines().find(|l| l.split(' ').nth(2) == Some(n)).map(|l| u64::from_str_radix(&l[..16], 16).unwrap()).expect(n);
        let mt = MemTab { memcpy: at_("memcpy"), memmove: at_("memmove"), memset: at_("memset"), bcmp: at_("bcmp") };
        let go = |img: &Image| {
            let tab: Vec<Row> = fs.iter().map(|(f, stk)| Row { inst: f.2, sym: f.0, stk: *stk, eff: false }).collect();
            let cs: Vec<Cert> = fs.iter().map(|(f, _)| Cert { cuts: vec![], len: f.1 + 15 }).collect();
            check_table(img, &mt, &m, &pol, &tab, cs, Ghost::assume_new()).map(|(ct, _)| ct)
        };
        println!("rows with a leakage function: {:?}", go(&img).expect("the table is refused"));
        // `mask8` is five bytes: its last before the RET
        let at = fs[1].0.0 + 3;
        let k = img.segs.iter().position(|g| g.x && g.vaddr <= at && at < g.vaddr + g.data.len() as u64).unwrap();
        let o = (at - img.segs[k].vaddr) as usize;
        img.segs[k].data[o] ^= 1 << 5;
        assert!(go(&img).is_none());
    }).unwrap().join().unwrap()
}

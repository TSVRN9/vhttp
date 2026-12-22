//! The segment checker over a shipped function: `varint_len`'s bytes (vhttp's release binary at 0xd1500) against its MIR, and the
//! same bytes with one constant, condition or register changed, each refused.
//! `TV_MIR_DUMP=<mir-wire.json> cargo test -p x86 --test tv_check -- --nocapture`; skipped when unset.
use ctmir::eval_tab::{t_inst_body, t_int_ty, tabs, Tabs};
use ctmir::json::parse;
use ctmir::mir::*;
use ctmir::policy::{parse_manifests, Policy};
use ctmir::schema::decode;
use x86::tv_cut::Cut;
use x86::tv_leak::{pt_pub_x, PT, XT};
use x86::tv_mir::sym_entry;
use x86::tv_mt::{mt, sf_clone, Mx, MT};
use x86::tv_mode::RM;
use x86::tv_mx::{Cx, RK};
use x86::tv_layout::Sh;
use x86::tv_seg::segment;
use x86::tv_sym::{MS, SFl, SF, SV};
use x86::tv_term::{Arena, Fact, Node};

const SYM: u64 = 0xd1500;
const VARINT_LEN: [u8; 46] = [
    0xb8, 0x01, 0x00, 0x00, 0x00, // mov $0x1,%eax
    0x48, 0x83, 0xff, 0x40, // cmp $0x40,%rdi
    0x72, 0x22, // jb
    0xb8, 0x02, 0x00, 0x00, 0x00, // mov $0x2,%eax
    0x48, 0x81, 0xff, 0x00, 0x40, 0x00, 0x00, // cmp $0x4000,%rdi
    0x72, 0x14, // jb
    0x31, 0xc0, // xor %eax,%eax
    0x48, 0x81, 0xff, 0x00, 0x00, 0x00, 0x40, // cmp $0x40000000,%rdi
    0x0f, 0x93, 0xc0, // setae %al
    0x48, 0x8d, 0x04, 0x85, 0x04, 0x00, 0x00, 0x00, // lea 0x4(,%rax,4),%rax
    0xc3, // ret
];

struct In { m: MirCrate, tb: Tabs, pol: Policy }

const ENDS: x86::tv_shape::Ends = x86::tv_shape::Ends { res: None, muts: vec![] };

fn load() -> Option<In> { Some(load_from(&std::env::var("TV_MIR_DUMP").ok()?)) }

fn load_from(dump: &str) -> In {
    let bytes = std::fs::read(dump).expect("dump");
    let man = std::env::var("TV_MIR_MANIFEST").unwrap_or_else(|_| concat!(env!("CARGO_MANIFEST_DIR"), "/../../tools/ct-driver/manifest.txt").into());
    let m = decode(parse(&bytes).expect("parse")).expect("decode");
    let tb = tabs(&m).expect("tabs");
    let pol = parse_manifests(&vec![std::fs::read(man).expect("manifest")]).ok().expect("policy");
    In { m, tb, pol }
}

fn cut0(x: &In, i: usize) -> Cut {
    let mut a = Arena { ns: (0..20).map(Node::Var).collect() };
    let f = sym_entry(&x.m, &x.tb, i, &mut a, vec![SV::Int(4 + 7)]).expect("sym_entry");
    let mut g: Vec<usize> = (4..20).collect();
    g[4] = 3;
    let m = MS { g, fl: SFl { cf: None, zf: None, sf: None, of: None, lt: None }, stk: vec![], pc: SYM, log: vec![], x: vec![] };
    Cut { a, m, f, bb: 0, facts: vec![], src: vec![], fl: (0..20).map(|k| k < 4).collect() }
}

fn check(x: &In, i: usize, code: &[u8]) -> Option<(Arena, PT)> {
    let mut code = code.to_vec();
    code.extend([0xcc; 15]);
    let cx = Cx { code, sym: SYM, stk: 64, rk: RK { sh: Sh::Int(8, u64::MAX), at: RM::One(8), slots: 1, z: 0 }, en: ENDS, gs: vec![] };
    let mx = Mx { m: &x.m, tb: &x.tb, pol: &x.pol };
    let b = t_inst_body(&x.m, &x.tb, i).expect("body");
    segment(&mx, b, &cx, &vec![cut0(x, i)], 0)
}

fn leaves(t: &PT) -> usize {
    fn x(t: &XT) -> usize { match t { XT::Lk(_, w) => x(w), XT::If(_, a, b) => x(a) + x(b), _ => 1 } }
    match t { PT::Ev(_, w) => leaves(w), PT::If(_, a, b) => leaves(a) + leaves(b), PT::X(w) => x(w), PT::Dead => 0 }
}

#[test]
fn varint_len_checks() {
    let Some(x) = load() else { return };
    let i = x.m.insts.iter().position(|x| x.name == b"wire::varint::varint_len").expect("varint_len");
    {
        let c = cut0(&x, i);
        let (mut a, mut facts) = (c.a, vec![]);
        let mx = Mx { m: &x.m, tb: &x.tb, pol: &x.pol };
        let t = mt(&mx, t_inst_body(&x.m, &x.tb, i).unwrap(), &vec![0], &mut a, &mut facts, c.f, 0, true, 400);
        println!("MIR side: {}", t.is_some());
    }
    let (a, t) = check(&x, i, &VARINT_LEN).expect("varint_len is refused");
    let fl: Vec<bool> = (0..20).map(|k| k < 4).collect();
    let pb = pt_pub_x(&a, &vec![fl.clone()], &fl, &mut vec![], false, &t);
    println!("accepted: {} leaves, {} terms, leakage a function of the MIR trace: {pb}", leaves(&t), a.ns.len());
    assert!(pb);
    // (offset, new byte): a result, a bound, a condition, a register, an addend
    for (o, v) in [(1, 2), (8, 0x41), (9, 0x76), (8 - 1, 0xfe), (19, 0x41), (32, 0x41), (34, 0x92), (41, 5), (12, 3)] {
        let mut c = VARINT_LEN;
        assert_ne!(c[o], v);
        c[o] = v;
        assert!(check(&x, i, &c).is_none(), "changed byte {o} is accepted");
    }
}

/// `check_cert` on the shipped executable (`TV_OS`) without its libc imports: the row of `varint_len` is accepted with a leakage function; one with a wrong symbol,
/// too little stack, the `eff` mark or no code is refused.
#[test]
fn varint_len_table() {
    use x86::elf::{read_elf, RelKind};
    use x86::refine::Row;
    use x86::tv::{check_cert, Cert};
    let (Some(x), Ok(os)) = (load(), std::env::var("TV_OS")) else { return };
    let mut img = read_elf(&std::fs::read(os).unwrap()).expect("elf");
    let inst = x.m.insts.iter().position(|x| x.name == b"wire::varint::varint_len").expect("varint_len");
    let has = |n: &[u8], p: &[u8]| n.windows(p.len()).any(|w| w == p);
    let sym = img.syms.iter().find(|s| has(&s.name, b"6varint10varint_len")).expect("symbol").value;
    let r = Row { inst, sym, stk: 0, eff: false };
    // as linked it imports from glibc, so no state is `loaded` and no row can be accepted (`mem_img::img_ok`); task cl-x86-rt
    if img.rels.iter().any(|r| r.kind != RelKind::Relative) {
        assert!(check_cert(&img, &x.m, &x.tb, &x.pol, &r, Cert { cuts: vec![], len: 61 }).is_none());
        img.rels.retain(|r| r.kind == RelKind::Relative);
    }
    let go = |r: Row, len: u64, cuts: Vec<Cut>| check_cert(&img, &x.m, &x.tb, &x.pol, &r, Cert { cuts, len }).map(|g| g.0);
    assert_eq!(go(r, 61, vec![]), Some(true));
    assert_eq!(go(Row { sym: sym + 5, ..r }, 61, vec![]), None);
    assert_eq!(go(Row { eff: true, ..r }, 61, vec![]), None);
    assert_eq!(go(r, 46, vec![]), None);
    // a cut that no segment can prove anything about spoils the certificate, reached or not
    let mut c = cut0(&x, inst);
    c.bb = 1;
    assert_eq!(go(r, 61, vec![c]), None);
}

/// The frame of the first path that stops at a cut, and its last fact.
fn stop(t: &MT, fact: Option<(usize, u64)>) -> Option<(&SF, usize, Option<(usize, u64)>)> {
    match t {
        MT::Ev(_, x) => stop(x, fact),
        MT::If(c, x, y) => stop(x, Some((*c, 1))).or_else(|| stop(y, Some((*c, 0)))),
        MT::At(bb, f) => Some((f, *bb, fact)),
        _ => None,
    }
}

/// The body `varint_len` calls, which the same bytes refine, in two segments (a cut is at a block of the row's own body, not of one unfolded
/// in it): a cut where its second comparison begins, made from the symbolic runs of both sides up to there. With its
/// address, a register or its fact changed it is refused.
#[test]
fn varint_len_cut() {
    let Some(x) = load() else { return };
    let outer = x.m.insts.iter().position(|x| x.name == b"wire::varint::varint_len").expect("varint_len");
    let one_int = |i: usize| t_inst_body(&x.m, &x.tb, i).is_some_and(|b| b.arg_count == 1 && b.blocks.len() > 4
        && t_int_ty(&x.m, &x.tb, b.locals[1].ty).is_some() && t_int_ty(&x.m, &x.tb, b.locals[0].ty).is_some());
    let inst = (0..x.m.insts.len()).find(|&i| i != outer && one_int(i) && check(&x, i, &VARINT_LEN).is_some()).expect("callee");
    println!("callee: {}", String::from_utf8_lossy(&x.m.insts[inst].name));
    let b = t_inst_body(&x.m, &x.tb, inst).expect("body");
    let mx = Mx { m: &x.m, tb: &x.tb, pol: &x.pol };
    let mut code = VARINT_LEN.to_vec();
    code.extend([0xcc; 15]);
    let cx = Cx { code, sym: SYM, stk: 64, rk: RK { sh: Sh::Int(8, u64::MAX), at: RM::One(8), slots: 1, z: 0 }, en: ENDS, gs: vec![] };
    let mk = |stop_bb: usize, change: u8| -> Option<Cut> {
        let c0 = cut0(&x, inst);
        let (mut a, mut m) = (c0.a, c0.m);
        let t = mt(&mx, b, &vec![stop_bb], &mut a, &mut vec![], c0.f, 0, true, 400)?;
        let (f, bb, (c, v)) = stop(&t, None).and_then(|(f, bb, x)| x.map(|x| (f, bb, x)))?;
        for o in [0usize, 5, 9] {
            let (i, l) = x86::decode::decode(&VARINT_LEN[o..], SYM + o as u64).unwrap();
            m.pc = SYM + o as u64;
            x86::tv_step::sym_step(&mut a, 64, &vec![], &vec![], &mut m, &i, l as u64)?;
        }
        m.pc = SYM + 11;
        m.fl = SFl { cf: None, zf: None, sf: None, of: None, lt: None }; // a cut names no flags
        let mut facts = vec![Fact { t: c, v }];
        match change { 1 => m.pc += 5, 2 => m.g[7] = m.g[6], 3 => facts[0].v = 1 - v, _ => {} }
        Some(Cut { a, m, f: sf_clone(f), bb, facts, src: vec![], fl: (0..20).map(|k| k < 4).collect() })
    };
    // both segments check, and the cut is used: the entry's tree has a `Goto`
    fn goes(t: &PT) -> bool {
        fn x(t: &XT) -> bool { match t { XT::Lk(_, w) => x(w), XT::If(_, a, b) => x(a) || x(b), XT::Goto(_, _) => true, XT::End => false } }
        match t { PT::Ev(_, w) => goes(w), PT::If(_, a, b) => goes(a) || goes(b), PT::X(w) => x(w), PT::Dead => false }
    }
    let run = |bb: usize, change: u8| -> Option<bool> {
        let cuts = vec![cut0(&x, inst), mk(bb, change)?];
        let (_, t) = segment(&mx, b, &cx, &cuts, 0)?;
        segment(&mx, b, &cx, &cuts, 1)?;
        Some(goes(&t))
    };
    let good: Vec<usize> = (1..b.blocks.len()).filter(|&bb| run(bb, 0) == Some(true)).collect();
    println!("cut accepted at MIR blocks {good:?}");
    assert!(!good.is_empty());
    for bb in good {
        for ch in 1..4 { assert!(run(bb, ch).is_none(), "changed cut {ch} at bb{bb} is accepted"); }
    }
}

/// `crypto::mont::load_be64(b: &[u8], off: usize) -> u64` as shipped (`TV_OS`, and `TV_MIR_CRYPTO` for the dump): eight bounds checks, eight
/// reads from the caller's slice, and panic calls that no path of a completed MIR run reaches.
#[test]
fn load_be64_as_shipped() {
    use x86::elf::read_elf;
    use x86::tv_sym::{RLen, Rg};
    let (Ok(d), Ok(os)) = (std::env::var("TV_MIR_CRYPTO"), std::env::var("TV_OS")) else { return };
    let x = load_from(&d);
    let img = read_elf(&std::fs::read(os).unwrap()).expect("elf");
    let inst = x.m.insts.iter().position(|x| x.name == b"crypto::mont::load_be64").expect("load_be64");
    let has = |n: &[u8], p: &[u8]| n.windows(p.len()).any(|w| w == p);
    let s = img.syms.iter().find(|s| has(&s.name, b"4mont9load_be64")).expect("symbol");
    let g = img.segs.iter().find(|g| g.x && g.vaddr <= s.value && s.value < g.vaddr + g.data.len() as u64).unwrap();
    let o = (s.value - g.vaddr) as usize;
    let code = g.data[o..o + 0x141 + 15].to_vec();
    let fl: Vec<bool> = (0..20).map(|k| k < 4 || k == 11 || k == 10).collect();
    let entry = || {
        let mut a = Arena { ns: (0..20).map(Node::Var).collect() };
        let args = vec![SV::Shr(Box::new(SV::Arr { p: 4 + 7, n: 4 + 6, w: 1 })), SV::Int(4 + 2)];
        let f = sym_entry(&x.m, &x.tb, inst, &mut a, args).expect("sym_entry");
        let m = MS { g: (0..16).map(|i| if i == 4 { 3 } else { 4 + i }).collect(), fl: SFl { cf: None, zf: None, sf: None, of: None, lt: None }, stk: vec![], pc: s.value, log: vec![], x: vec![] };
        Cut { a, m, f, bb: 0, facts: vec![], src: vec![], fl: fl.clone() }
    };
    let b = t_inst_body(&x.m, &x.tb, inst).expect("body");
    let mx = Mx { m: &x.m, tb: &x.tb, pol: &x.pol };
    let run = |code: Vec<u8>, gs: Vec<Rg>| {
        let cx = Cx { code, sym: s.value, stk: 64, rk: RK { sh: Sh::Int(8, u64::MAX), at: RM::One(8), slots: 2, z: 0 }, en: ENDS, gs };
        segment(&mx, b, &cx, &vec![entry()], 0).map(|(a, t)| (a.ns.len(), pt_pub_x(&a, &vec![fl.clone()], &fl, &mut vec![], false, &t)))
    };
    let g = Rg { arg: 0, p: 7, len: RLen::Reg(6), w: 1, x: false };
    let got = run(code.clone(), vec![g]);
    println!("load_be64: (terms, leakage a function of public words and the MIR trace) {got:?}");
    assert!(matches!(got, Some((_, true))));
    // without the region, or with a region too short for the path's facts, it is refused
    assert!(run(code.clone(), vec![]).is_none());
    assert!(run(code.clone(), vec![Rg { len: RLen::Fix(7), ..g }]).is_none());
    // One bit changed in the part that reads and computes, 0x65 to the RET at 0xbd in the build of 2026-12-22. What passes means the same: REX.X,
    // and REX.R of a shift, name no register; REX.W of a MOVZX changes nothing; a shift takes its count modulo 64, or 32 at 32 bits.
    if code[0x65..0x6a] != [0x44, 0x0f, 0xb6, 0x04, 0x17] || code[0xbc..0xbe] != [0x59, 0xc3] {
        println!("another build: no changes tried");
        return;
    }
    let mut passed = vec![];
    for k in 0x65..=0xbd { for bit in 0..8 {
        let mut c = code.clone();
        c[k] ^= 1 << bit;
        if run(c, vec![g]).is_some() { passed.push((k, bit)); }
    } }
    let rex_w = [0x65, 0x6a, 0x70, 0x76].map(|k| (k, 3));
    let rex_x = [0x8e, 0x92, 0x96, 0x99, 0x9d, 0xa0, 0xa4, 0xaa, 0xb0, 0xb6, 0xb9].map(|k| (k, 1));
    let rex_r = [0x8e, 0x92, 0x99, 0xa0].map(|k| (k, 2));
    let count: Vec<(usize, u32)> = [0x91, 0x95, 0x9c, 0xa3].iter().flat_map(|&k| [(k, 6), (k, 7)])
        .chain([0xa9, 0xaf, 0xb5].iter().flat_map(|&k| [(k, 5), (k, 6), (k, 7)])).collect();
    let mut same: Vec<(usize, u32)> = rex_w.into_iter().chain(rex_x).chain(rex_r).chain(count).collect();
    same.sort();
    assert_eq!(passed, same);
}

/// The row of `load_be64` in the shipped executable without its libc imports: the entry, its regions and a witness call are the checker's own.
#[test]
fn load_be64_row() {
    use x86::elf::{read_elf, RelKind};
    use x86::refine::Row;
    use x86::tv::{check_cert, Cert};
    let (Ok(d), Ok(os)) = (std::env::var("TV_MIR_CRYPTO"), std::env::var("TV_OS")) else { return };
    let x = load_from(&d);
    let mut img = read_elf(&std::fs::read(os).unwrap()).expect("elf");
    img.rels.retain(|r| r.kind == RelKind::Relative);
    let inst = x.m.insts.iter().position(|x| x.name == b"crypto::mont::load_be64").expect("load_be64");
    let has = |n: &[u8], p: &[u8]| n.windows(p.len()).any(|w| w == p);
    let sym = img.syms.iter().find(|s| has(&s.name, b"4mont9load_be64")).expect("symbol").value;
    let go = |stk: u64| check_cert(&img, &x.m, &x.tb, &x.pol, &Row { inst, sym, stk, eff: false }, Cert { cuts: vec![], len: 0x141 }).map(|g| g.0);
    assert_eq!(go(8), Some(true));
    assert_eq!(go(0), None, "it pushes one word");
}

/// The row of `siphash24_16`, two shared 16-byte arrays in, rotates by constants; it pushes nothing.
#[test]
fn siphash_row() {
    use x86::elf::{read_elf, RelKind};
    use x86::refine::Row;
    use x86::tv::{check_cert, Cert};
    let (Ok(d), Ok(os)) = (std::env::var("TV_MIR_CRYPTO"), std::env::var("TV_OS")) else { return };
    let x = load_from(&d);
    let mut img = read_elf(&std::fs::read(os).unwrap()).expect("elf");
    img.rels.retain(|r| r.kind == RelKind::Relative);
    let inst = x.m.insts.iter().position(|x| x.name == b"crypto::siphash::siphash24_16").expect("siphash24_16");
    let has = |n: &[u8], p: &[u8]| n.windows(p.len()).any(|w| w == p);
    let sym = img.syms.iter().find(|s| has(&s.name, b"7siphash12siphash24_16")).expect("symbol").value;
    let got = check_cert(&img, &x.m, &x.tb, &x.pol, &Row { inst, sym, stk: 0, eff: false }, Cert { cuts: vec![], len: 0x245 + 15 }).map(|g| g.0);
    assert_eq!(got, Some(true));
}

//! The forms of `tv_step_ext`, each stepped twice from many states: by `sym_step`, whose terms are then evaluated, and by the machine
//! `step_x`. Registers, XMM registers, stack slots and every flag the terms track must agree. Then what must be refused.
use x86::decode::decode;
use x86::state::Flags;
use x86::step::step_x;
use x86::tv_step::{sym_step, Go};
use x86::tv_sym::{RLen, Rg, SFl, Slot, MS};
use x86::tv_term::{op_x, Arena, Node};
use x86::xstate::XState;

const RIP: u64 = 0x1000;
const BASE: u64 = 0x20000;
const RSP: u64 = BASE + 0x108; // 8 modulo 16, as at a function's entry
const CF: usize = 20;
const SLOT: usize = 24; // the 16 words from rsp - 128 up
const XM: usize = 40;

/// A constant of the image, two words at `BASE`.
const ROM: [u64; 2] = [0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210];

fn rom() -> Vec<Rg> {
    (0..2).map(|i| Rg { arg: 0, p: 16, len: RLen::Rom { at: BASE + 8 * i as u64, v: ROM[i], rel: false }, w: 8, x: false }).collect()
}

fn ev(a: &Arena, v: &[u64], t: usize) -> u64 {
    match a.ns[t] {
        Node::Var(k) => v[k],
        Node::Const(c) => c,
        Node::Bin(op, x, y) => op_x(op, ev(a, v, x), ev(a, v, y)),
        Node::Low(n, x) => { let r = ev(a, v, x); if n >= 8 { r } else { r & ((1u64 << (8 * n)) - 1) } },
        Node::Load(..) => panic!("no region here"),
    }
}

/// A state that knows every register, flag, XMM register but the last, and the 16 words under `rsp`.
fn sym() -> (Arena, MS) {
    let mut g: Vec<usize> = (4..20).collect();
    g[4] = 3;
    let stk = (0..16).map(|i| Slot { off: 128 - 8 * i as u64, n: 8, t: SLOT + i }).collect();
    let fl = SFl { cf: Some(CF), zf: Some(CF + 1), sf: Some(CF + 2), of: Some(CF + 3), lt: None };
    let x = (0..15).map(|i| Some((XM + 2 * i, XM + 1 + 2 * i))).collect();
    (Arena { ns: (0..XM + 32).map(Node::Var).collect() }, MS { g, fl, stk, pc: RIP, log: vec![], x })
}

fn vals(r: &mut impl FnMut() -> u64) -> Vec<u64> {
    let mut v: Vec<u64> = (0..XM + 32).map(|_| r()).collect();
    v[0] = 0; // the load base: `RIP` is the offset in the image too
    v[3] = RSP;
    for f in 0..4 { v[CF + f] &= 1; }
    v
}

fn machine(v: &[u64]) -> XState {
    let mut gpr = [0; 16];
    for i in 0..16 { gpr[i] = if i == 4 { RSP } else { v[4 + i] }; }
    let mut mem = vec![0u8; 0x200];
    for i in 0..16 {
        let at = (RSP - 128 - BASE) as usize + 8 * i;
        mem[at..at + 8].copy_from_slice(&v[SLOT + i].to_le_bytes());
    }
    for i in 0..2 { mem[8 * i..8 * i + 8].copy_from_slice(&ROM[i].to_le_bytes()); }
    let b = |k: usize| Some(v[CF + k] == 1);
    let xmm = std::array::from_fn(|i| v[XM + 2 * i] as u128 | (v[XM + 1 + 2 * i] as u128) << 64);
    XState { rip: RIP, gpr, xmm, flags: Flags { cf: b(0), zf: b(1), sf: b(2), of: b(3), pf: None, af: None }, df: false, base: BASE, mem, wlo: 0, whi: 0x200, doitm: x86::state::Doitm::Nop }
}

fn agrees(name: &str, code: &[u8]) {
    let (i, l) = decode(code, RIP).unwrap_or_else(|| panic!("{name} does not decode"));
    assert_eq!(l, code.len(), "{name}");
    let (mut a, mut m) = sym();
    let (go, _) = sym_step(&mut a, 0x100, &rom(), &vec![], &mut m, &i, l as u64).unwrap_or_else(|| panic!("{name} is refused"));
    assert!(matches!(go, Go::On) && m.pc == RIP + l as u64, "{name}");
    let mut z = 0x9e37_79b9_7f4a_7c15u64;
    let mut n = 0u64;
    let mut rnd = move || {
        z ^= z << 13; z ^= z >> 7; z ^= z << 17;
        n += 1;
        match z % 8 { 0 => 0, 1 => u64::MAX, 2 => 1 << (n % 64), 3 => z >> (n % 64), _ => z }
    };
    for _ in 0..2000 {
        let v = vals(&mut rnd);
        let mut s = machine(&v);
        assert!(step_x(0, code, &mut s), "{name}: the machine faults");
        for r in 0..16 { assert_eq!(ev(&a, &v, m.g[r]), s.gpr[r], "{name}: register {r}"); }
        for (r, x) in m.x.iter().enumerate() {
            if let Some((lo, hi)) = x { assert_eq!((ev(&a, &v, *lo), ev(&a, &v, *hi)), (s.xmm[r] as u64, (s.xmm[r] >> 64) as u64), "{name}: xmm{r}"); }
        }
        for k in &m.stk {
            let at = (RSP - k.off - BASE) as usize;
            let mut w = [0; 8];
            w[..k.n as usize].copy_from_slice(&s.mem[at..at + k.n as usize]);
            assert_eq!(ev(&a, &v, k.t), u64::from_le_bytes(w), "{name}: slot {}", k.off);
        }
        for (f, t, x) in [("cf", m.fl.cf, s.flags.cf), ("zf", m.fl.zf, s.flags.zf), ("sf", m.fl.sf, s.flags.sf), ("of", m.fl.of, s.flags.of)] {
            if let Some(t) = t { assert_eq!(Some(ev(&a, &v, t) == 1), x, "{name}: {f}"); }
        }
    }
}

#[test]
fn terms_are_the_machines_results() {
    for (n, c) in [
        ("adc rcx, rdx", &[0x48, 0x11, 0xd1][..]), ("adc ecx, edx", &[0x11, 0xd1]), ("sbb rcx, rdx", &[0x48, 0x19, 0xd1]), ("sbb ecx, edx", &[0x19, 0xd1]),
        ("adc rax, 0", &[0x48, 0x83, 0xd0, 0]), ("sbb rax, rax", &[0x48, 0x19, 0xc0]), ("adc rcx, [rsp-128]", &[0x48, 0x13, 0x4c, 0x24, 0x80]),
        ("sar rcx, 7", &[0x48, 0xc1, 0xf9, 7]), ("sar ecx, 31", &[0xc1, 0xf9, 31]), ("sar cl, 3", &[0xc0, 0xf9, 3]), ("sar cx, 15", &[0x66, 0xc1, 0xf9, 15]),
        ("mul rdx", &[0x48, 0xf7, 0xe2]), ("mul ecx", &[0xf7, 0xe1]), ("mul qword [rsp-128]", &[0x48, 0xf7, 0x64, 0x24, 0x80]),
        ("bswap rcx", &[0x48, 0x0f, 0xc9]), ("bswap ecx", &[0x0f, 0xc9]),
        ("bt rdx, rcx", &[0x48, 0x0f, 0xa3, 0xca]), ("bt edx, ecx", &[0x0f, 0xa3, 0xca]), ("bt edx, 33", &[0x0f, 0xba, 0xe2, 33]),
        ("bts rdx, rcx", &[0x48, 0x0f, 0xab, 0xca]), ("bts edx, ecx", &[0x0f, 0xab, 0xca]), ("bts rcx, rcx", &[0x48, 0x0f, 0xab, 0xc9]),
        ("shld rdx, rcx, 9", &[0x48, 0x0f, 0xa4, 0xca, 9]), ("shrd rdx, rcx, 9", &[0x48, 0x0f, 0xac, 0xca, 9]), ("shrd rdx, rcx, 63", &[0x48, 0x0f, 0xac, 0xca, 63]),
        ("rol cl, 3", &[0xc0, 0xc1, 3]), ("ror cl, 7", &[0xc0, 0xc9, 7]), ("rol cx, 8", &[0x66, 0xc1, 0xc1, 8]), ("ror cx, 3", &[0x66, 0xc1, 0xc9, 3]), ("rol ecx, 5", &[0xc1, 0xc1, 5]), ("rol rcx, 40", &[0x48, 0xc1, 0xc1, 40]),
        ("movaps xmm1, xmm2", &[0x0f, 0x28, 0xca]), ("movups xmm1, [rsp-128]", &[0x0f, 0x10, 0x4c, 0x24, 0x80]), ("movaps xmm1, [rsp-120]", &[0x0f, 0x28, 0x4c, 0x24, 0x88]),
        ("movups [rsp-128], xmm1", &[0x0f, 0x11, 0x4c, 0x24, 0x80]), ("movups [rsp-124], xmm1", &[0x0f, 0x11, 0x4c, 0x24, 0x84]), ("movaps [rsp-120], xmm1", &[0x0f, 0x29, 0x4c, 0x24, 0x88]),
        ("movups xmm1, [rip+0x1eff9]", &[0x0f, 0x10, 0x0d, 0xf9, 0xef, 0x01, 0]),
        ("movdqa xmm1, [rsp-24]", &[0x66, 0x0f, 0x6f, 0x4c, 0x24, 0xe8]), ("movdqu xmm1, [rsp-32]", &[0xf3, 0x0f, 0x6f, 0x4c, 0x24, 0xe0]),
        ("xorps xmm1, xmm1", &[0x0f, 0x57, 0xc9]), ("xorps xmm15, xmm15", &[0x45, 0x0f, 0x57, 0xff]), ("pxor xmm1, xmm2", &[0x66, 0x0f, 0xef, 0xca]),
        ("pand xmm1, xmm2", &[0x66, 0x0f, 0xdb, 0xca]), ("por xmm1, [rsp-120]", &[0x66, 0x0f, 0xeb, 0x4c, 0x24, 0x88]),
        ("movd xmm1, ecx", &[0x66, 0x0f, 0x6e, 0xc9]), ("movq xmm1, rcx", &[0x66, 0x48, 0x0f, 0x6e, 0xc9]), ("movd ecx, xmm1", &[0x66, 0x0f, 0x7e, 0xc9]),
        ("movq rcx, xmm1", &[0x66, 0x48, 0x0f, 0x7e, 0xc9]), ("movq xmm1, [rsp-128]", &[0xf3, 0x0f, 0x7e, 0x4c, 0x24, 0x80]), ("movq [rsp-120], xmm1", &[0x66, 0x0f, 0xd6, 0x4c, 0x24, 0x88]),
    ] { agrees(n, c); }
}

#[test]
fn refused() {
    for (n, c) in [
        ("movaps at an address 8 modulo 16", &[0x0f, 0x28, 0x4c, 0x24, 0x80][..]), ("a store of it", &[0x0f, 0x29, 0x4c, 0x24, 0x80]),
        ("por's operand there", &[0x66, 0x0f, 0xeb, 0x4c, 0x24, 0x80]), ("an XMM register nothing is known of", &[0x41, 0x0f, 0x28, 0xcf]),
        ("pxor with it", &[0x66, 0x41, 0x0f, 0xef, 0xcf]), ("a load no slot covers", &[0x0f, 0x10, 0x4c, 0x24, 0x84]), ("a load over the return address", &[0x0f, 0x10, 0x4c, 0x24, 0xf9]),
        ("a store over it", &[0x0f, 0x11, 0x4c, 0x24, 0xf8]), ("a store below the frame", &[0x0f, 0x11, 0x8c, 0x24, 0xf0, 0xfe, 0xff, 0xff]), ("a store to no stack address", &[0x0f, 0x11, 0x09]),
        ("a load from no region", &[0x0f, 0x10, 0x09]), ("punpcklbw", &[0x66, 0x0f, 0x60, 0xca]), ("bt of memory", &[0x48, 0x0f, 0xa3, 0x4c, 0x24, 0x80]),
        ("shld of 32 bits by cl", &[0x0f, 0xa5, 0xca]), ("shld by 0", &[0x48, 0x0f, 0xa4, 0xca, 0]), ("shrd of 32 bits", &[0x0f, 0xac, 0xca, 9]), ("rol cl, 8", &[0xc0, 0xc1, 8]), ("rol cx, 16", &[0x66, 0xc1, 0xc1, 16]),
        ("movaps from the image, at no known alignment", &[0x0f, 0x28, 0x0d, 0xf9, 0xef, 0x01, 0]), ("movups past the image's words", &[0x0f, 0x10, 0x0d, 0x01, 0xf0, 0x01, 0]),
        ("sar cx, 16", &[0x66, 0xc1, 0xf9, 16]), ("div rcx, which may be 0", &[0x48, 0xf7, 0xf1]),
    ] {
        let Some((i, l)) = decode(c, RIP) else { panic!("{n} does not decode") };
        let (mut a, mut m) = sym();
        assert!(sym_step(&mut a, 0x100, &rom(), &vec![], &mut m, &i, l as u64).is_none(), "{n} is taken");
    }
    // ADC with the carry unknown
    let (mut a, mut m) = sym();
    m.fl.cf = None;
    let (i, l) = decode(&[0x48, 0x11, 0xd1], RIP).unwrap();
    assert!(sym_step(&mut a, 0x100, &vec![], &vec![], &mut m, &i, l as u64).is_none());
}

/// With a word of the image given as `v` and as `base + v` the load base is 0 (`tv_base0`): MOVAPS from the image reads what MOVUPS does.
#[test]
fn movaps_from_an_image_at_fixed_addresses() {
    let mut gs = rom();
    let twin = Rg { arg: 0, p: 16, len: RLen::Rom { at: BASE, v: ROM[0], rel: true }, w: 8, x: false };
    gs.push(twin);
    let go = |c: &[u8], gs: &Vec<Rg>| {
        let (i, l) = decode(c, RIP).unwrap();
        let (mut a, mut m) = sym();
        sym_step(&mut a, 0x100, gs, &vec![], &mut m, &i, l as u64).map(|_| m.x[1].map(|(lo, hi)| (ev(&a, &[], lo), ev(&a, &[], hi))))
    };
    let movaps = [0x0f, 0x28, 0x0d, 0xf9, 0xef, 0x01, 0];
    assert_eq!(go(&movaps, &gs), Some(Some((ROM[0], ROM[1]))));
    // another value under `base +`, or another word: nothing says the base
    for (at, v) in [(BASE, ROM[0] + 1), (BASE + 8, ROM[0])] {
        let mut g = rom();
        g.push(Rg { len: RLen::Rom { at, v, rel: true }, ..twin });
        assert!(go(&movaps, &g).is_none());
    }
    // 8 modulo 16
    gs.push(Rg { len: RLen::Rom { at: BASE + 16, v: 5, rel: false }, ..twin });
    assert!(go(&[0x0f, 0x10, 0x0d, 1, 0xf0, 1, 0], &gs).is_some());
    assert!(go(&[0x0f, 0x28, 0x0d, 1, 0xf0, 1, 0], &gs).is_none());
}

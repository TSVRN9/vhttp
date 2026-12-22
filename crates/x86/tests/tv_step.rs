//! `sym_step` over `varint_len` as shipped (vhttp's release binary at 0xd1500): no instruction is refused.
use x86::decode::decode;
use x86::tv_step::{sym_step, Go};
use x86::tv_sym::{RLen, Rg, MS, SFl};
use x86::tv_term::{bin, bin_c, Arena, Fact, Node, Op};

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

#[test]
fn steps_varint_len() {
    let mut a = Arena { ns: (0..20).map(Node::Var).collect() };
    let fl = SFl { cf: None, zf: None, sf: None, of: None, lt: None };
    let mut g: Vec<usize> = (4..20).collect();
    g[4] = 3; // rsp is `V_RSP`
    let mut m = MS { g, fl, stk: Vec::new(), pc: 0xd1500, hs: vec![], log: vec![], x: vec![] };
    let (mut at, mut steps) = (0, 0);
    let mut refused = Vec::new();
    while at < VARINT_LEN.len() {
        let (i, l) = decode(&VARINT_LEN[at..], 0xd1500 + at as u64).expect("decodes");
        m.pc = 0xd1500 + at as u64;
        if sym_step(&mut a, 64, &vec![], &vec![], &mut m, &i, l as u64).is_none() {
            refused.push(0xd1500 + at as u64);
        }
        at += l;
        steps += 1;
    }
    println!("refused: {refused:x?}");
    assert_eq!((steps, refused), (11, Vec::new()));
}

const LOAD_BE64: [u8; 190] = [
    0x50, // push %rax
    0x48, 0x39, 0xf2, // cmp %rsi,%rdx
    0x0f, 0x83, 0xb4, 0x00, 0x00, 0x00, // jae b8bbe
    0x48, 0x8d, 0x42, 0x01, // lea 0x1(%rdx),%rax
    0x48, 0x39, 0xf0, // cmp %rsi,%rax
    0x0f, 0x83, 0xba, 0x00, 0x00, 0x00, // jae b8bd1
    0x48, 0x8d, 0x42, 0x02, // lea 0x2(%rdx),%rax
    0x48, 0x39, 0xf0, // cmp %rsi,%rax
    0x0f, 0x83, 0xbd, 0x00, 0x00, 0x00, // jae b8be1
    0x48, 0x8d, 0x42, 0x03, // lea 0x3(%rdx),%rax
    0x48, 0x39, 0xf0, // cmp %rsi,%rax
    0x0f, 0x83, 0xc0, 0x00, 0x00, 0x00, // jae b8bf1
    0x48, 0x8d, 0x42, 0x04, // lea 0x4(%rdx),%rax
    0x48, 0x39, 0xf0, // cmp %rsi,%rax
    0x0f, 0x83, 0xc3, 0x00, 0x00, 0x00, // jae b8c01
    0x48, 0x8d, 0x42, 0x05, // lea 0x5(%rdx),%rax
    0x48, 0x39, 0xf0, // cmp %rsi,%rax
    0x0f, 0x83, 0xc6, 0x00, 0x00, 0x00, // jae b8c11
    0x48, 0x8d, 0x42, 0x06, // lea 0x6(%rdx),%rax
    0x48, 0x39, 0xf0, // cmp %rsi,%rax
    0x0f, 0x83, 0xc9, 0x00, 0x00, 0x00, // jae b8c21
    0x48, 0x8d, 0x4a, 0x07, // lea 0x7(%rdx),%rcx
    0x48, 0x39, 0xf1, // cmp %rsi,%rcx
    0x0f, 0x83, 0xcc, 0x00, 0x00, 0x00, // jae b8c31
    0x44, 0x0f, 0xb6, 0x04, 0x17, // movzbl (%rdi,%rdx,1),%r8d
    0x44, 0x0f, 0xb6, 0x4c, 0x17, 0x01, // movzbl 0x1(%rdi,%rdx,1),%r9d
    0x44, 0x0f, 0xb6, 0x54, 0x17, 0x02, // movzbl 0x2(%rdi,%rdx,1),%r10d
    0x44, 0x0f, 0xb6, 0x5c, 0x17, 0x03, // movzbl 0x3(%rdi,%rdx,1),%r11d
    0x0f, 0xb6, 0x74, 0x17, 0x04, // movzbl 0x4(%rdi,%rdx,1),%esi
    0x0f, 0xb6, 0x54, 0x17, 0x05, // movzbl 0x5(%rdi,%rdx,1),%edx
    0x0f, 0xb6, 0x04, 0x07, // movzbl (%rdi,%rax,1),%eax
    0x0f, 0xb6, 0x0c, 0x0f, // movzbl (%rdi,%rcx,1),%ecx
    0x49, 0xc1, 0xe0, 0x38, // shl $0x38,%r8
    0x49, 0xc1, 0xe1, 0x30, // shl $0x30,%r9
    0x4d, 0x09, 0xc1, // or %r8,%r9
    0x49, 0xc1, 0xe2, 0x28, // shl $0x28,%r10
    0x4d, 0x09, 0xca, // or %r9,%r10
    0x49, 0xc1, 0xe3, 0x20, // shl $0x20,%r11
    0x4d, 0x09, 0xd3, // or %r10,%r11
    0xc1, 0xe6, 0x18, // shl $0x18,%esi
    0x4c, 0x09, 0xde, // or %r11,%rsi
    0xc1, 0xe2, 0x10, // shl $0x10,%edx
    0x48, 0x09, 0xf2, // or %rsi,%rdx
    0xc1, 0xe0, 0x08, // shl $0x8,%eax
    0x48, 0x09, 0xd0, // or %rdx,%rax
    0x48, 0x09, 0xc8, // or %rcx,%rax
    0x59, // pop %rcx
    0xc3, // ret
];

/// Step `crypto::mont::load_be64` as shipped (0xb8b00) along the path that returns, given `off + k < len` for `ks`; the
/// addresses refused.
fn load_be64(ks: &[u64]) -> Vec<u64> {
    let mut a = Arena { ns: (0..20).map(Node::Var).collect() };
    // rdi = the slice's pointer, rsi = its length, rdx = off
    let (off, len) = (4 + 2, 4 + 6);
    let mut fs = Vec::new();
    for &k in ks {
        let e = if k == 0 { off } else { bin_c(&mut a, Op::Add, off, k, 8) };
        let t = bin(&mut a, Op::Lt, e, len, 8);
        fs.push(Fact { t, v: 1 });
    }
    let gs = vec![Rg { arg: 0, p: 7, len: RLen::Reg(6), w: 1, x: false }];
    let fl = SFl { cf: None, zf: None, sf: None, of: None, lt: None };
    let mut g: Vec<usize> = (4..20).collect();
    g[4] = 3;
    let mut m = MS { g, fl, stk: Vec::new(), pc: 0xb8b00, hs: vec![], log: vec![], x: vec![] };
    let (mut at, mut refused, mut ret) = (0, Vec::new(), false);
    while at < LOAD_BE64.len() {
        let (i, l) = decode(&LOAD_BE64[at..], 0xb8b00 + at as u64).expect("decodes");
        m.pc = 0xb8b00 + at as u64;
        match sym_step(&mut a, 64, &gs, &fs, &mut m, &i, l as u64) {
            Some((go, _)) => ret = ret || matches!(go, Go::Ret),
            None => {
                refused.push(0xb8b00 + at as u64);
                break;
            }
        }
        at += l;
    }
    assert_eq!(ret, refused.is_empty());
    refused
}

#[test]
fn steps_load_be64() {
    assert_eq!(load_be64(&[0, 1, 2, 3, 4, 5, 6, 7]), Vec::<u64>::new());
}

#[test]
fn refuses_load_be64_without_a_bound() {
    // no `off + 3 < len`: the fourth MOVZX
    assert_eq!(load_be64(&[0, 1, 2, 4, 5, 6, 7]), vec![0xb8b76]);
}

/// `cmp (%rdi,%rdx,1),%al` reads its operand through the region, and only under the bound.
#[test]
fn steps_a_compare_with_a_region_byte() {
    let step = |bound: bool| {
        let mut a = Arena { ns: (0..20).map(Node::Var).collect() };
        let t = bin(&mut a, Op::Lt, 4 + 2, 4 + 6, 8);
        let fs = if bound { vec![Fact { t, v: 1 }] } else { Vec::new() };
        let gs = vec![Rg { arg: 0, p: 7, len: RLen::Reg(6), w: 1, x: false }];
        let fl = SFl { cf: None, zf: None, sf: None, of: None, lt: None };
        let mut g: Vec<usize> = (4..20).collect();
        g[4] = 3;
        let mut m = MS { g, fl, stk: Vec::new(), pc: 0x1000, hs: vec![], log: vec![], x: vec![] };
        let (i, l) = decode(&[0x3a, 0x04, 0x17], 0x1000).expect("decodes");
        sym_step(&mut a, 64, &gs, &fs, &mut m, &i, l as u64).is_some()
    };
    assert!(step(true) && !step(false));
}

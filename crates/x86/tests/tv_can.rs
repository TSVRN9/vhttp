//! Permissions (`Node::Can`) and holes: which loads and stores `sym_step` accepts under a fact that bytes may be read or written.
use x86::decode::decode;
use x86::tv_step::sym_step;
use x86::tv_sym::{Hole, SFl, MS};
use x86::tv_term::{bin_c, Arena, Fact, Node, Op};

const LD: &[u8] = &[0x48, 0x8b, 0x07]; // mov (%rdi),%rax
const LD8: &[u8] = &[0x48, 0x8b, 0x47, 0x08]; // mov 0x8(%rdi),%rax
const LD9: &[u8] = &[0x48, 0x8b, 0x47, 0x09]; // mov 0x9(%rdi),%rax
const LDM: &[u8] = &[0x48, 0x8b, 0x47, 0xff]; // mov -0x1(%rdi),%rax
const LDX: &[u8] = &[0x0f, 0x10, 0x07]; // movups (%rdi),%xmm0
const ST: &[u8] = &[0x48, 0x89, 0x07]; // mov %rax,(%rdi)
const ST8: &[u8] = &[0x48, 0x89, 0x47, 0x08]; // mov %rax,0x8(%rdi)
const STX: &[u8] = &[0x0f, 0x11, 0x07]; // movups %xmm0,(%rdi)
const LDS: &[u8] = &[0x48, 0x8b, 0x44, 0x24, 0xe8]; // mov -0x18(%rsp),%rax
const STS: &[u8] = &[0x48, 0x89, 0x44, 0x24, 0xe8]; // mov %rax,-0x18(%rsp)
const STAX: &[u8] = &[0x0f, 0x29, 0x44, 0x24, 0xe8]; // movaps %xmm0,-0x18(%rsp)
const STAX8: &[u8] = &[0x0f, 0x29, 0x44, 0x24, 0xf0]; // movaps %xmm0,-0x10(%rsp)
const RSP: usize = 3;
const RAX: usize = 4;
const RDI: usize = 11;

/// `rsp` and the other registers are variables; no flag, slot or write.
fn start() -> (Arena, MS) {
    let mut g: Vec<usize> = (4..20).collect();
    g[4] = RSP;
    let fl = SFl { cf: None, zf: None, sf: None, of: None, lt: None };
    (Arena { ns: (0..60).map(Node::Var).collect() }, MS { g, fl, stk: vec![], pc: 0x1000, hs: vec![], log: vec![], x: (0..16).map(|i| Some((20 + 2 * i, 21 + 2 * i))).collect() })
}

/// The fact that the `n` bytes at `p` may be read, or written if `w`.
fn can(a: &mut Arena, w: bool, p: usize, n: u64) -> Fact {
    a.ns.push(Node::Const(n));
    a.ns.push(Node::Can(w, p, a.ns.len() - 1));
    Fact { t: a.ns.len() - 1, v: 1 }
}

fn go(a: &mut Arena, m: &mut MS, fs: &Vec<Fact>, code: &[u8]) -> bool {
    let (i, l) = decode(code, m.pc).expect("decodes");
    sym_step(a, 64, &vec![], fs, m, &i, l as u64).is_some()
}

/// Each of `code` from the start state, under a permission of the `n` bytes at `rdi`.
fn all(w: bool, n: u64, code: &[&[u8]]) -> Vec<bool> {
    code.iter().map(|c| { let (mut a, mut m) = start(); let f = can(&mut a, w, RDI, n); go(&mut a, &mut m, &vec![f], c) }).collect()
}

#[test]
fn a_permission_covers_its_bytes() {
    let code = [LD, LD8, LD9, LDM, LDX, ST, ST8, STX];
    assert_eq!(all(false, 16, &code), [true, true, false, false, true, false, false, false]);
    assert_eq!(all(true, 16, &code), [true, true, false, false, true, true, true, true]);
    assert_eq!(all(true, 15, &code), [true, false, false, false, false, true, false, false]);
}

#[test]
fn nothing_without_the_fact() {
    let (mut a, mut m) = start();
    assert!(!go(&mut a, &mut m, &vec![], LD) && !go(&mut a, &mut m, &vec![], ST));
    let f = can(&mut a, true, RDI, 16);
    // the term's being 0 says nothing
    assert!(!go(&mut a, &mut m, &vec![Fact { v: 0, ..f }], LD));
}

/// What a store wrote is loaded again, and the bytes beside it are the old ones.
#[test]
fn a_load_after_a_store() {
    let (mut a, mut m) = start();
    let fs = vec![can(&mut a, true, RDI, 16)];
    assert!(go(&mut a, &mut m, &fs, ST));
    m.g[0] = 50;
    assert!(go(&mut a, &mut m, &fs, LD));
    assert_eq!(m.g[0], RAX);
    assert!(go(&mut a, &mut m, &fs, LD8));
    assert!(matches!(a.ns[m.g[0]], Node::Load(8, _)));
}

/// A hole's bytes are memory: no slot is made of them, and they need a permission.
#[test]
fn a_hole_is_memory() {
    let (mut a, mut m) = start();
    assert!(go(&mut a, &mut m, &vec![], STS));
    assert_eq!((m.stk.len(), m.log.len()), (1, 0));
    let (mut a, mut m) = start();
    m.hs = vec![Hole { off: 24, n: 16 }];
    assert!(!go(&mut a, &mut m, &vec![], STS) && !go(&mut a, &mut m, &vec![], LDS));
    let at = bin_c(&mut a, Op::Add, RSP, 24u64.wrapping_neg(), 8);
    let fs = vec![can(&mut a, true, at, 16)];
    assert!(go(&mut a, &mut m, &fs, LDS));
    assert!(matches!(a.ns[m.g[0]], Node::Load(8, _)));
    assert!(go(&mut a, &mut m, &fs, STS));
    assert_eq!((m.stk.len(), m.log.len()), (0, 1));
    assert!(go(&mut a, &mut m, &fs, STAX));
    assert_eq!((m.stk.len(), m.log.len()), (0, 3));
    // `rsp0 - 16` is no multiple of 16
    assert!(!go(&mut a, &mut m, &fs, STAX8));
}

/// A store that begins off the hole and runs into it is refused.
#[test]
fn a_store_into_a_hole_from_outside() {
    let (mut a, mut m) = start();
    m.hs = vec![Hole { off: 20, n: 4 }];
    let at = bin_c(&mut a, Op::Add, RSP, 20u64.wrapping_neg(), 8);
    let fs = vec![can(&mut a, true, at, 4)];
    assert!(!go(&mut a, &mut m, &fs, STS));
}

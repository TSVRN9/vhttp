//! `ef_same::same_val` on the terms that the machine's selections leave.
use x86::ef_iv::refute;
use x86::ef_same::same_val;
use x86::tv_mx::simp;
use x86::tv_term::*;

const F: u8 = 32;

fn show(n: &Node) -> String {
    match *n {
        Node::Var(k) => format!("v{k}"),
        Node::Const(c) => format!("{c:#x}"),
        Node::Bin(o, x, y) => format!("{} {x} {y}", match o { Op::Add => "+", Op::Sub => "-", Op::And => "&", Op::Or => "|", Op::Xor => "^", Op::Lt => "<", Op::Eq => "==", _ => "?" }),
        Node::Low(n, x) => format!("low{n} {x}"),
        Node::Load(n, x) => format!("load{n} {x}"),
        _ => "..".into(),
    }
}

struct T { a: Arena, fs: Vec<Fact> }

impl T {
    fn new() -> T { T { a: Arena { ns: vec![] }, fs: vec![] } }
    fn var(&mut self, k: usize) -> usize { intern(&mut self.a, Node::Var(k)) }
    fn c(&mut self, k: u64) -> usize { intern(&mut self.a, Node::Const(k)) }
    fn b(&mut self, op: Op, x: usize, y: usize) -> usize { bin(&mut self.a, op, x, y, F) }
    fn fact(&mut self, t: usize, v: u64) { x86::tv_mx::add_fact(&mut self.a, &mut self.fs, t, v); }
    /// `x ^ (-(c) & (x ^ y))`: `y` if `c`, else `x`.
    fn sel(&mut self, c: usize, x: usize, y: usize) -> usize { let z = self.c(0); let m = self.b(Op::Sub, z, c); let d = self.b(Op::Xor, x, y); let d = self.b(Op::And, m, d); self.b(Op::Xor, x, d) }
}

/// `max(h, l)` of two bytes, one of them loaded with the three after it: on the way where MIR found the loaded one greater, its byte.
fn max_of(v: u64) -> (T, usize, [usize; 2]) {
    let mut t = T::new();
    let (p, h) = (t.var(25), t.var(24));
    let k = t.c(0x20);
    let at = t.b(Op::Add, p, k);
    let (l1, l4) = (load(&mut t.a, 1, at), load(&mut t.a, 4, at));
    let (h1, h4) = (low(&mut t.a, 1, h), low(&mut t.a, 4, h));
    let gt = t.b(Op::Lt, h1, l1);
    t.fact(gt, v);
    let k = t.c(0x100);
    let small = t.b(Op::Lt, h, k);
    t.fact(small, 1);
    let lt = t.b(Op::Lt, l1, h1);
    let r = t.sel(lt, l4, h4);
    let r = low(&mut t.a, 1, r);
    (t, r, [h1, l1])
}

#[test]
fn a_maximum() {
    for v in [0, 1] {
        let (mut t, r, w) = max_of(v);
        let fs = t.fs;
        let s = simp(&mut t.a, &fs, r, 32);
        println!("{v}: {s} {r} {w:?}");
        for (k, n) in t.a.ns.iter().enumerate() { println!("  {k} {}", show(n)); }
        println!("{:?}", fs.iter().map(|f| (f.t, f.v)).collect::<Vec<_>>());
        assert!(!refute(&t.a, &fs, 400));
        assert!(same_val(&mut t.a, &fs, r, w[v as usize], 2), "{v}");
        assert!(!same_val(&mut t.a, &fs, r, w[1 - v as usize], 2), "{v}");
    }
}

/// One more than the greater of the two, of which MIR kept the byte `h`: on the way where neither is known to be greater they are equal.
#[test]
fn one_more_than_a_maximum() {
    let mut t = T::new();
    let (p, h, one) = (t.var(25), t.var(24), t.c(1));
    let k = t.c(0x20);
    let at = t.b(Op::Add, p, k);
    let (l1, l4, h1) = (load(&mut t.a, 1, at), load(&mut t.a, 4, at), low(&mut t.a, 1, h));
    let gt = t.b(Op::Lt, h1, l1);
    t.fact(gt, 0);
    let lt = t.b(Op::Lt, l1, h1);
    let r = t.sel(lt, l4, h);
    let r = low(&mut t.a, 1, r);
    let r = t.b(Op::Add, r, one);
    let r = low(&mut t.a, 1, r);
    let w = t.b(Op::Add, h1, one);
    let w = low(&mut t.a, 1, w);
    let v = t.b(Op::Add, l1, one);
    let v = low(&mut t.a, 1, v);
    let fs = t.fs;
    assert!(!refute(&t.a, &fs, 400));
    assert!(same_val(&mut t.a, &fs, r, w, 2));
    assert!(!same_val(&mut t.a, &fs, r, v, 2));
}

/// A fact that two bytes are the same, under a sum.
#[test]
fn the_same_byte_and_one() {
    let mut t = T::new();
    let (x, y, one) = (t.var(25), t.var(24), t.c(1));
    let (p, q) = (low(&mut t.a, 1, x), low(&mut t.a, 1, y));
    let e = t.b(Op::Eq, p, q);
    let (u, w) = (t.b(Op::Add, p, one), t.b(Op::Add, q, one));
    let (u, w) = (low(&mut t.a, 1, u), low(&mut t.a, 1, w));
    assert!(!same_val(&mut t.a, &t.fs, u, w, 2));
    t.fact(e, 1);
    assert!(same_val(&mut t.a, &t.fs, u, w, 2));
}

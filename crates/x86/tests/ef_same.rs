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

/// The greater of two bytes is the same whichever of them it is asked of: `v34` is in memory at `p`, and the machine has read more than the byte.
#[test]
fn a_maximum_either_way() {
    let mut t = T::new();
    let (p, x, h, one) = (t.var(25), t.var(24), t.var(23), t.c(1));
    let k = t.c(0x20);
    let at = t.b(Op::Add, p, k);
    let (l1, l4, h1, x1) = (load(&mut t.a, 1, at), load(&mut t.a, 4, at), low(&mut t.a, 1, h), low(&mut t.a, 1, x));
    // it is known by the name `x`
    let d = t.b(Op::Xor, l1, x);
    t.fact(d, 0);
    let hundred = t.c(0x100);
    let d = t.b(Op::Lt, x, hundred);
    t.fact(d, 1);
    let lt = t.b(Op::Lt, l1, h1);
    let r = t.sel(lt, l4, h1);
    let r = low(&mut t.a, 1, r);
    let gt = t.b(Op::Lt, h1, x1);
    let bare = t.sel(gt, h1, x1);
    let r0 = r;
    let r = t.b(Op::Add, r, one);
    let r = low(&mut t.a, 1, r);
    let gt = t.b(Op::Lt, h1, x1);
    let mut up = |t: &mut T, c, p, q| { let m = t.sel(c, p, q); let m = t.b(Op::Add, m, one); low(&mut t.a, 1, m) };
    let w = up(&mut t, gt, h1, x1);
    let lt = t.b(Op::Lt, x1, h1);
    let v = up(&mut t, lt, x1, h1);
    let fs = t.fs;
    assert!(same_val(&mut t.a, &fs, r0, bare, 2));
    for (x, y) in [(w, v), (r, v), (r, w)] { assert!(same_val(&mut t.a, &fs, x, y, 2)); }
}

/// The same with MIR's term first, the greater told of the other way round.
#[test]
fn a_maximum_mir_first() {
    for first in [false, true] { for swap in [false, true] { for one in [false, true] {
        let mut t = T::new();
        let (p, h, x) = (t.var(20), t.var(30), t.var(34));
        let (h1, x1) = (low(&mut t.a, 1, h), low(&mut t.a, 1, x));
        let mir = |t: &mut T| if swap { let c = t.b(Op::Lt, x1, h1); t.sel(c, x1, h1) } else { let c = t.b(Op::Lt, h1, x1); t.sel(c, h1, x1) };
        let y0 = if first { Some(mir(&mut t)) } else { None };
        let k = t.c(0x20);
        let at = t.b(Op::Add, p, k);
        let (l1, l4) = (load(&mut t.a, 1, at), load(&mut t.a, 4, at));
        let hundred = t.c(0x100);
        let d = t.b(Op::Lt, x, hundred);
        t.fact(d, 1);
        let d = t.b(Op::Xor, l1, x);
        t.fact(d, 0);
        // and the other has a name in memory too
        let p2 = t.var(23);
        let at2 = t.b(Op::Add, p2, k);
        let m1 = load(&mut t.a, 1, at2);
        let d = t.b(Op::Xor, m1, h1);
        if one { t.fact(h1, 1); } else { t.fact(d, 0); }
        let lt = t.b(Op::Lt, l1, h1);
        let r = t.sel(lt, l4, h1);
        let r = low(&mut t.a, 1, r);
        let y = match y0 { Some(y) => y, None => mir(&mut t) };
        let fs = t.fs;
        assert!(same_val(&mut t.a, &fs, r, y, x86::ef_same::NEST), "{first} {swap} {one}");
    } } }
}

/// A height that was just made, one more than `v28`, and one that is not below it: MIR kept the latter, the cut says the larger.
#[test]
fn the_larger_of_a_new_height() {
    let mut t = T::new();
    let (x, h, one) = (t.var(28), t.var(20), t.c(1));
    let hundred = t.c(0x100);
    let d = t.b(Op::Lt, x, hundred);
    t.fact(d, 1);
    let h1 = low(&mut t.a, 1, h);
    let n = t.b(Op::Add, x, one);
    let n = low(&mut t.a, 1, n);
    let lt = t.b(Op::Lt, h1, n);
    t.fs.push(Fact { t: lt, v: 0 });
    // the machine's register: the byte and what was above it
    let x1 = low(&mut t.a, 1, x);
    let s = t.b(Op::Add, x1, one);
    let s = low(&mut t.a, 1, s);
    let k = t.c(!0xff);
    let up = t.b(Op::And, x, k);
    let r = t.b(Op::Or, s, up);
    let r1 = low(&mut t.a, 1, r);
    let c = t.b(Op::Lt, r1, h1);
    let m = t.sel(c, r1, h1);
    let m = t.b(Op::Add, m, one);
    let m = low(&mut t.a, 1, m);
    let w = t.b(Op::Add, h1, one);
    let w = low(&mut t.a, 1, w);
    let n1 = t.b(Op::Add, n, one);
    let n1 = low(&mut t.a, 1, n1);
    let fs = t.fs;
    assert!(!refute(&t.a, &fs, 400));
    assert!(same_val(&mut t.a, &fs, m, w, 4));
    // the new height itself is not what MIR kept
    assert!(!same_val(&mut t.a, &fs, m, n1, 4));
}

/// Two that are not below one another are the same, whichever of them came first.
#[test]
fn neither_below() {
    for first in [false, true] {
        let mut t = T::new();
        let one = t.c(1);
        let (x, h) = (t.var(28), t.var(20));
        let (n, h1) = if first {
            let h1 = low(&mut t.a, 1, h);
            let n = t.b(Op::Add, x, one);
            (low(&mut t.a, 1, n), h1)
        } else {
            let n = t.b(Op::Add, x, one);
            let n = low(&mut t.a, 1, n);
            (n, low(&mut t.a, 1, h))
        };
        let (p, q) = (t.b(Op::Lt, h1, n), t.b(Op::Lt, n, h1));
        for (p, q) in [(p, q), (q, p)] {
            let fs = vec![Fact { t: p, v: 0 }, Fact { t: q, v: 0 }];
            let (a, b) = (same_val(&mut t.a, &fs, n, h1, 0), same_val(&mut t.a, &fs, h1, n, 1));
            // and one more on both
            let (n1, h2) = (t.b(Op::Add, n, one), t.b(Op::Add, h1, one));
            let (n1, h2) = (low(&mut t.a, 1, n1), low(&mut t.a, 1, h2));
            assert!(a && b && same_val(&mut t.a, &fs, n1, h2, 1) && same_val(&mut t.a, &fs, h2, n1, 1));
        }
    }
}

/// What is known of a height holds of the larger of two that it is, inside a difference too.
#[test]
fn a_difference_from_the_larger() {
    for order in 0..2 {
        let mut t = T::new();
        let (l, r, p) = (t.var(11), t.var(5), t.var(6));
        let ld = |t: &mut T, n: u8, x: usize| x86::tv_term::intern(&mut t.a, x86::tv_term::Node::Load(n, x));
        let mut h = [0; 3];
        for (i, x) in if order == 0 { [(0, l), (1, r), (2, p)] } else { [(2, p), (1, r), (0, l)] } { h[i] = ld(&mut t, 1, x); }
        let [hl, hr, hx] = h;
        let x4 = ld(&mut t, 4, p);
        let two = t.c(2);
        let d = t.b(Op::Sub, hr, hl); let d = low(&mut t.a, 1, d);
        let c = t.b(Op::Lt, d, two);
        t.fact(c, 0);
        let c = t.b(Op::Lt, hl, hx);
        t.fact(c, 0);
        // the machine's: a word, or the other's byte
        let c = t.b(Op::Lt, hx, hl);
        let m = t.sel(c, x4, hl);
        let m1 = low(&mut t.a, 1, m);
        for y in [m1, m] {
            let d = t.b(Op::Sub, hr, y); let d = low(&mut t.a, 1, d);
            let g = t.b(Op::Lt, d, two);
            let g0 = { let z = t.c(0); t.b(Op::Eq, g, z) };
            let fs: Vec<Fact> = t.fs.iter().map(|f| Fact { t: f.t, v: f.v }).collect();
            assert!(x86::ef_same::is_val(&mut t.a, &fs, g, 0) && x86::ef_same::is_val(&mut t.a, &fs, g0, 1));
            // what is known of the other height only does not do
            let few: Vec<Fact> = fs.into_iter().skip(1).collect();
            assert!(!x86::ef_same::is_val(&mut t.a, &few, g, 0));
        }
    }
}

/// The last two values are ruled out one by one, and by one comparison of what was read.
#[test]
fn the_last_two_values() {
    let mut t = T::new();
    let (p, v) = (t.var(11), t.var(23));
    let l = x86::tv_term::intern(&mut t.a, x86::tv_term::Node::Load(8, p));
    let (m1, m2) = (t.c(u64::MAX), t.c(u64::MAX - 1));
    for m in [m2, m1] { let c = t.b(Op::Eq, v, m); t.fact(c, 0); }
    let x = t.b(Op::Lt, v, m2);
    for x in [x, t.b(Op::Lt, l, m2)] {
        let mut fs: Vec<Fact> = t.fs.iter().map(|f| Fact { t: f.t, v: f.v }).collect();
        let e = x86::tv_term::intern(&mut t.a, x86::tv_term::Node::Bin(Op::Xor, l, v));
        fs.push(Fact { t: e, v: 0 });
        assert!(!x86::ef_iv::refute(&t.a, &fs, 400));
        fs.push(Fact { t: x, v: 0 });
        assert!(x86::ef_iv::refute(&t.a, &fs, 400));
    }
}

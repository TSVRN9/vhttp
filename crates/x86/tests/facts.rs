//! The facts that the walk adds to a node's when the machine's next step needs them.
use vstd::prelude::*;
use x86::ef_act::Fun;
use x86::tv_mem::Wr;
use x86::tv_term::*;

/// A function with an area of 24 bytes for its result.
fn fun(sees: bool) -> Fun {
    Fun {
        inst: 0, g: x86::tv_glue::Gl { code: vec![], sym: 0, stk: 0, up: 0, gs: vec![], stops: vec![] }, hs: vec![], need: 0, rec: 0, area: Some(24), sees, never: false, still: false, keeps: false,
        res: vec![], raws: vec![],
    }
}

/// `rt::sockaddr::to_addr`: the result is stored, then a place is read that a pointer found in memory points at. It is alive, so it is not in the area, unless the function has objects there.
#[test]
fn what_is_alive_is_off_the_area() {
    for sees in [false, true] {
        let mut a = Arena { ns: vec![Node::Var(11), Node::Var(28)] };
        let eight = konst(&mut a, 8);
        let there = intern(&mut a, Node::Live(1, eight));
        let log = vec![Wr { at: 0, n: 8, t: 1 }];
        let f = x86::ef_lent::off_lent(Ghost::assume_new(), Ghost::assume_new(), &fun(sees), &mut a, vec![Fact { t: there, v: 1 }], &log);
        // a load of eight bytes there passes by the store
        let past = x86::ef_apart::far_log(&a, &f, &log, 1, 8).is_some_and(|l| l.is_empty());
        assert_eq!(past, !sees);
        // nothing is said before the machine has written there
        assert_eq!(x86::ef_lent::off_lent(Ghost::assume_new(), Ghost::assume_new(), &fun(false), &mut a, vec![Fact { t: there, v: 1 }], &vec![]).len(), 1);
    }
}

/// `siphash`: MIR reads eight bytes one by one, LLVM all at once. With one of them missing nothing is known of the rest.
#[test]
fn bytes_side_by_side_are_a_word() {
    for gap in [None, Some(3)] {
        let mut a = Arena { ns: vec![Node::Var(28)] };
        let one = konst(&mut a, 1);
        let mut f = vec![];
        for k in (0..8).filter(|k| Some(*k) != gap) {
            let p = bin_c(&mut a, Op::Add, 0, k, 8);
            f.push(Fact { t: intern(&mut a, Node::Can(false, p, one)), v: 1 });
        }
        let r = x86::ef_joined::joined(Ghost::assume_new(), Ghost::assume_new(), &mut a, f);
        let eight = konst(&mut a, 8);
        let word = intern(&mut a, Node::Can(false, 0, eight));
        assert_eq!(r.iter().any(|x| x.t == word && x.v == 1), gap.is_none());
    }
}

/// The ASCII digit of a remainder: LLVM multiplies back in two steps in 32 bits and puts the `0` on with `|`, MIR divides and adds.
#[test]
fn a_digit() {
    let digit = |base: u64, zero: u64| {
        let mut a = Arena { ns: vec![] };
        let v = intern(&mut a, Node::Var(6));
        let q = bin_c(&mut a, Op::Div, v, 10, 8);
        let two = bin_c(&mut a, Op::Mul, q, 2, 8);
        let two = low(&mut a, 4, two);
        let ten = bin_c(&mut a, Op::Mul, two, 5, 8);
        let ten = low(&mut a, 4, ten);
        let w = low(&mut a, 4, v);
        let d = bin(&mut a, Op::Sub, w, ten, 8);
        let d = low(&mut a, 1, d);
        let machine = bin_c(&mut a, Op::Or, d, zero, 8);
        let back = bin_c(&mut a, Op::Mul, q, base, 8);
        let r = bin(&mut a, Op::Sub, v, back, 8);
        let mir = bin_c(&mut a, Op::Add, r, zero, 8);
        x86::ef_same::same_val(&mut a, &vec![], machine, mir, x86::ef_same::NEST)
    };
    assert!(digit(10, 0x30));
    // `|` is no sum where a remainder may have the bit, and 9 is another base
    assert!(!digit(10, 0x31) && !digit(10, 0x34) && !digit(9, 0x30));
}

/// An enum of 32 bytes that goes through the frame by its tag and by the 31 bytes after it, in two moves of 16 that share one byte: what is there is still the word that it was.
#[test]
fn a_word_written_across_another() {
    let mut a = Arena { ns: vec![Node::Var(28), Node::Var(3)] };
    let mut load = |a: &mut Arena, k: u64| { let p = bin_c(a, Op::Add, 0, k, 8); intern(a, Node::Load(8, p)) };
    let (l1, l9, l16, l24) = (load(&mut a, 1), load(&mut a, 9), load(&mut a, 16), load(&mut a, 24));
    let mut put = |a: &mut Arena, k: u64, t: usize| Wr { at: bin_c(a, Op::Add, 1, k, 8), n: 8, t };
    let log = vec![put(&mut a, 15, l16), put(&mut a, 23, l24), put(&mut a, 0, l1), put(&mut a, 8, l9)];
    let at = bin_c(&mut a, Op::Add, 1, 15, 8);
    let size = konst(&mut a, 31);
    let facts = vec![Fact { t: intern(&mut a, Node::Can(false, 1, size)), v: 1 }];
    let r = x86::ef_logs::read(&mut a, &facts, &log, at, 8).unwrap();
    assert!(x86::ef_same::same_val(&mut a, &facts, r, l16, x86::ef_same::NEST));
}

/// The same enum stored: LLVM puts back the tag and the words across, MIR the four words that it read. What the bytes say of each other is enough, and with one of them missing it is not.
#[test]
fn a_value_stored_by_its_tag_and_its_rest() {
    for gap in [None, Some(5)] {
        let mut a = Arena { ns: vec![Node::Var(28), Node::Var(3)] };
        let [w0, w1, w2, x1, x9] = [30, 31, 32, 33, 34].map(|v| intern(&mut a, Node::Var(v)));
        let size = konst(&mut a, 24);
        let mut facts = vec![Fact { t: intern(&mut a, Node::Can(true, 0, size)), v: 1 }];
        let mut byte = |a: &mut Arena, ws: [usize; 3], d: u64, k: u64| { let k = k + d; let t = bin_c(a, Op::Shr, ws[(k / 8) as usize], 8 * (k % 8), 8); low(a, 1, t) };
        for k in (0..16).filter(|k| Some(*k) != gap) {
            let (p, q) = (byte(&mut a, [x1, x9, x9], 0, k), byte(&mut a, [w0, w1, w2], 1, k));
            facts.push(Fact { t: bin(&mut a, Op::Eq, p, q, 8), v: 1 });
        }
        let mut put = |a: &mut Arena, k: u64, n: u8, t: usize| Wr { at: if k == 0 { 0 } else { bin_c(a, Op::Add, 0, k, 8) }, n, t };
        // LLVM has the words in its frame, and the names are what is known to be there
        let mut held = |a: &mut Arena, k: u64, x: usize| { let p = bin_c(a, Op::Add, 1, k, 8); let l = intern(a, Node::Load(8, p)); facts.push(Fact { t: bin(a, Op::Xor, l, x, 8), v: 0 }); l };
        let (h1, h9, h16) = (held(&mut a, 0, x1), held(&mut a, 8, x9), held(&mut a, 15, w2));
        let tag = low(&mut a, 1, w0);
        let m = vec![put(&mut a, 0, 1, tag), put(&mut a, 16, 8, h16), put(&mut a, 1, 8, h1), put(&mut a, 9, 8, h9)];
        let st = vec![put(&mut a, 0, 8, w0), put(&mut a, 8, 8, w1), put(&mut a, 16, 8, w2)];
        assert_eq!(x86::ef_logs::logs_same(&mut a, &facts, &m, &st, None), gap.is_none(), "{gap:?}");
    }
}

/// Two `&mut` of which nobody knows that they are apart: both sides write the one and then the other, MIR the first in smaller pieces, and one of them its frame after that. The other way
/// round it is not the same memory, and nor is it with another value in the second place.
#[test]
fn two_places_that_may_be_one() {
    for wrong in 0..3 {
        let mut a = Arena { ns: vec![Node::Var(5), Node::Var(10), Node::Var(3)] };
        let (p, q, sp) = (0, 1, 2);
        let [w, x, y] = [30, 31, 32].map(|v| intern(&mut a, Node::Var(v)));
        let mut facts = vec![];
        let (n8, slot) = (konst(&mut a, 8), bin_c(&mut a, Op::Add, sp, 0u64.wrapping_sub(16), 8));
        for (t, k) in [(p, n8), (q, n8), (slot, n8)] { facts.push(Fact { t: intern(&mut a, Node::Can(true, t, k)), v: 1 }); }
        for t in [p, q] { for (x, y) in [(t, slot), (slot, t)] { let d = intern(&mut a, Node::Bin(Op::Sub, x, y)); facts.push(Fact { t: intern(&mut a, Node::Bin(Op::Lt, d, n8)), v: 0 }); } }
        let (lo, hi) = (low(&mut a, 4, w), bin_c(&mut a, Op::Shr, w, 32, 8));
        let p4 = bin_c(&mut a, Op::Add, p, 4, 8);
        let mut m = vec![Wr { at: p, n: 8, t: w }, Wr { at: q, n: 8, t: x }];
        let st = vec![Wr { at: p, n: 4, t: lo }, Wr { at: p4, n: 4, t: hi }, Wr { at: q, n: 8, t: if wrong == 2 { y } else { x } }, Wr { at: slot, n: 8, t: y }];
        if wrong == 1 { m.swap(0, 1); }
        m.insert(0, Wr { at: slot, n: 8, t: y });
        assert_eq!(x86::ef_logs::logs_same(&mut a, &facts, &m, &st, None), wrong == 0, "{wrong}");
    }
}

/// `big::add`: MIR has gone on to a round of the copy that the machine does not have: the place in the array is below its length, and the machine has found that it is not.
#[test]
fn a_round_too_many() {
    let mut a = Arena { ns: vec![Node::Var(28), Node::Var(6), Node::Var(29)] };
    let (len, n, i) = (0, 1, 2);
    let len1 = bin_c(&mut a, Op::Add, len, 1, 8);
    // MIR: `i + (len + 1 - n) + 1`; the machine: `len - (n - i) + 2`
    let d = bin(&mut a, Op::Sub, len1, n, 8);
    let p = bin(&mut a, Op::Add, i, d, 8);
    let p1 = bin_c(&mut a, Op::Add, p, 1, 8);
    let e = bin(&mut a, Op::Sub, n, i, 8);
    let e = bin(&mut a, Op::Sub, len, e, 8);
    let q = bin_c(&mut a, Op::Add, e, 2, 8);
    let low = bin_c(&mut a, Op::Lt, len, 1 << 63, 8);
    let (f, g) = (bin(&mut a, Op::Lt, p1, len1, 8), bin(&mut a, Op::Lt, len, q, 8));
    let fs = vec![Fact { t: low, v: 1 }, Fact { t: f, v: 1 }];
    assert_eq!(x86::tv_case::decide(&mut a, &fs, g), Some(0));
    // and nothing without the bound
    assert_eq!(x86::tv_case::decide(&mut a, &vec![Fact { t: low, v: 1 }], g), None);
}

/// The machine counts in bytes and leaves at `4 * i == 64`, MIR counts words and asks whether `i` is below 16.
#[test]
fn a_stride_that_is_met() {
    let mut a = Arena { ns: vec![] };
    let v = intern(&mut a, Node::Var(28));
    let below = bin_c(&mut a, Op::Lt, v, 0x10, 8);
    let four = bin_c(&mut a, Op::Mul, v, 4, 8);
    let next = bin_c(&mut a, Op::Add, four, 4, 8);
    let met = bin_c(&mut a, Op::Eq, next, 0x40, 8);
    let on = bin_c(&mut a, Op::Add, v, 1, 8);
    let g = bin_c(&mut a, Op::Lt, on, 0x10, 8);
    let fs = vec![Fact { t: below, v: 1 }, Fact { t: met, v: 0 }];
    assert_eq!(x86::tv_case::decide(&mut a, &fs, g), Some(1));
    // one more is not told by another count
    let met = bin_c(&mut a, Op::Eq, next, 0x3c, 8);
    let fs = vec![Fact { t: below, v: 1 }, Fact { t: met, v: 0 }];
    assert_eq!(x86::tv_case::decide(&mut a, &fs, g), None);
}

/// SHA-256's majority: LLVM has `(a & (b ^ c)) ^ (b & c)`, MIR `(a & b) ^ (a & c) ^ (b & c)`; its choice is a sum with LLVM, and an exclusive or in MIR.
#[test]
fn the_functions_of_sha256() {
    let mut a = Arena { ns: vec![] };
    let w = |a: &mut Arena, v: usize| { let v = intern(a, Node::Var(v)); low(a, 4, v) };
    let (x, y, z) = (w(&mut a, 28), w(&mut a, 29), w(&mut a, 30));
    let mut b = |op: Op, x: usize, y: usize| bin(&mut a, op, x, y, 8);
    let (t, u) = (b(Op::Xor, y, z), b(Op::And, y, z));
    let t = b(Op::And, x, t);
    let llvm = b(Op::Xor, t, u);
    let (t, v) = (b(Op::And, x, y), b(Op::And, x, z));
    let t = b(Op::Xor, t, v);
    let mir = b(Op::Xor, t, u);
    let other = b(Op::Xor, t, v);
    let fs = vec![];
    assert!(x86::ef_same::same_val(&mut a, &fs, llvm, mir, x86::ef_same::NEST));
    assert!(!x86::ef_same::same_val(&mut a, &fs, llvm, other, x86::ef_same::NEST));
    let not = bin_c(&mut a, Op::Xor, x, 0xffff_ffff, 8);
    let mut b = |op: Op, x: usize, y: usize| bin(&mut a, op, x, y, 8);
    let (t, u) = (b(Op::And, x, y), b(Op::And, not, z));
    let (sum, xor, wrong) = (b(Op::Add, t, u), b(Op::Xor, t, u), b(Op::Xor, t, z));
    assert!(x86::ef_same::same_val(&mut a, &fs, sum, xor, x86::ef_same::NEST));
    assert!(!x86::ef_same::same_val(&mut a, &fs, sum, wrong, x86::ef_same::NEST));
}

/// An array read at an index is among the bytes that one fact lets the run read, and not a step further.
#[test]
fn an_index_within_what_may_be_read() {
    let mut a = Arena { ns: vec![] };
    let (rsp, i) = (intern(&mut a, Node::Var(3)), intern(&mut a, Node::Var(28)));
    let p = bin_c(&mut a, Op::Add, rsp, 0u64.wrapping_sub(0x130), 8);
    let n = konst(&mut a, 0x100);
    let can = intern(&mut a, Node::Can(false, p, n));
    let four = bin_c(&mut a, Op::Mul, i, 4, 8);
    let at = bin(&mut a, Op::Add, four, p, 8);
    let (in_it, past) = (bin_c(&mut a, Op::Lt, i, 0x40, 8), bin_c(&mut a, Op::Lt, i, 0x41, 8));
    let can = Fact { t: can, v: 1 };
    assert!(x86::tv_step_tab::in_can(&mut a, &vec![can, Fact { t: in_it, v: 1 }], at, 4));
    assert!(!x86::tv_step_tab::in_can(&mut a, &vec![can, Fact { t: past, v: 1 }], at, 4));
    assert!(!x86::tv_step_tab::in_can(&mut a, &vec![can], at, 4));
}

/// `big::pad`: an array `i + n + 1` long, written at `i + j` where `j < n + 1`; no count goes round, as each is a length.
#[test]
fn a_place_beside_what_is_there() {
    let mut a = Arena { ns: vec![] };
    let (n, m, i, j) = (intern(&mut a, Node::Var(6)), intern(&mut a, Node::Var(12)), intern(&mut a, Node::Var(29)), intern(&mut a, Node::Var(30)));
    let n1 = bin_c(&mut a, Op::Add, n, 1, 8);
    let len = bin(&mut a, Op::Add, i, n, 8);
    let len = bin_c(&mut a, Op::Add, len, 1, 8);
    let at = bin(&mut a, Op::Add, i, j, 8);
    let g = bin(&mut a, Op::Lt, at, len, 8);
    let mut below = |x: usize, y: usize| Fact { t: intern(&mut a, Node::Bin(Op::Lt, x, y)), v: 1 };
    let (f, h) = (below(j, n1), below(i, m));
    let small = [n1, m].map(|x| Fact { t: bin_c(&mut a, Op::Lt, x, 1 << 63, 8), v: 1 });
    assert_eq!(x86::tv_case::decide(&mut a, &vec![f, h, small[0], small[1]], g), Some(1));
    // the counter's own bound is needed: it might be what goes round
    assert_eq!(x86::tv_case::decide(&mut a, &vec![f, small[0], small[1]], g), None);
}

/// A loop from 0 to `n` that is at its last round, and asked that its counter is below 64: `n` is at most 64.
#[test]
fn what_the_last_round_says_of_the_count() {
    let mut a = Arena { ns: vec![] };
    let (n, i) = (intern(&mut a, Node::Var(5)), intern(&mut a, Node::Var(28)));
    let left = bin(&mut a, Op::Sub, n, i, 8);
    let (in_it, g, h) = (bin_c(&mut a, Op::Lt, i, 0x40, 8), bin_c(&mut a, Op::Lt, n, 0x42, 8), bin_c(&mut a, Op::Lt, n, 0x40, 8));
    let fs = vec![Fact { t: left, v: 1 }, Fact { t: in_it, v: 1 }];
    assert_eq!(x86::tv_case::decide(&mut a, &fs, g), Some(1));
    assert_eq!(x86::tv_case::decide(&mut a, &fs, h), None);
}

/// A counter `i` with `n - i == 1`: one round on it is `n`.
#[test]
fn a_counter_that_comes_to_the_count() {
    let mut a = Arena { ns: vec![] };
    let (n, i) = (intern(&mut a, Node::Var(33)), intern(&mut a, Node::Var(28)));
    let left = bin(&mut a, Op::Sub, n, i, 8);
    let next = bin_c(&mut a, Op::Add, i, 1, 8);
    let (p, q) = (bin(&mut a, Op::Eq, next, n, 8), bin(&mut a, Op::Eq, n, next, 8));
    let fs = vec![Fact { t: left, v: 1 }];
    assert_eq!(x86::tv_case::decide(&mut a, &fs, p), Some(1));
    assert_eq!(x86::tv_case::decide(&mut a, &fs, q), Some(1));
}

/// `not` of a byte in a wider register is what MIR's `!` of the byte is: LLVM and MIR choose between two bytes by it.
#[test]
fn the_not_of_a_byte() {
    use x86::tv_term::low;
    let mut a = Arena { ns: vec![] };
    let [v, p, r] = [28, 29, 30].map(|k| intern(&mut a, Node::Var(k)));
    let (b, l, m) = (low(&mut a, 1, v), low(&mut a, 1, p), low(&mut a, 1, r));
    let ff = konst(&mut a, 0xff);
    let n1 = bin(&mut a, Op::Sub, ff, b, 8);
    let n1 = low(&mut a, 1, n1);
    let n2 = bin_c(&mut a, Op::Xor, b, 0xff, 8);
    assert!(x86::ef_same::same_val(&mut a, &vec![], n1, n2, x86::ef_same::NEST), "the not");
    let (x, y) = (bin(&mut a, Op::And, n1, l, 8), bin(&mut a, Op::And, n2, l, 8));
    assert!(x86::ef_same::same_val(&mut a, &vec![], x, y, x86::ef_same::NEST), "under a mask");
    let k = bin(&mut a, Op::And, b, m, 8);
    let (x, y) = (bin(&mut a, Op::Or, k, x, 8), bin(&mut a, Op::Or, k, y, 8));
    assert!(x86::ef_same::same_val(&mut a, &vec![], x, y, x86::ef_same::NEST), "the choice");
}

/// A counter that is by the facts `n - 3`, and that is below `n`: one more is below `n` too.
#[test]
fn a_counter_near_its_bound() {
    let mut a = Arena { ns: vec![] };
    let i = intern(&mut a, Node::Var(28)); // older than `n - 3`
    let [d, e] = [13, 12].map(|k| intern(&mut a, Node::Var(k)));
    let d = bin(&mut a, Op::Sub, d, e, 8);
    let [n, n2, n3] = [1u64, 3, 4].map(|k| bin_c(&mut a, Op::Add, d, k.wrapping_neg(), 8));
    let mut fs = vec![];
    for (x, y, v) in [(i, n, 1), (i, n3, 0), (n3, i, 0)] { let t = bin(&mut a, Op::Lt, x, y, 8); fs.push(Fact { t, v }); }
    assert!(x86::tv_beside::behind(&a, &fs, n2, n));
    let t = bin(&mut a, Op::Lt, n2, n, 8);
    assert!(x86::ef_same::is_val(&mut a, &fs, t, 1));
    let i1 = bin_c(&mut a, Op::Add, i, 1, 8);
    let t = bin(&mut a, Op::Eq, i1, n2, 8);
    assert_eq!(x86::tv_case::decide(&mut a, &fs, t), Some(1));
    let t = bin(&mut a, Op::Eq, n2, i1, 8);
    assert_eq!(x86::tv_case::decide(&mut a, &fs, t), Some(1));
}

/// Of a fact that two terms are equal and of one about the one of them follows what is said of the other.
#[test]
fn a_pair_that_is_expected() {
    let mut a = Arena { ns: vec![] };
    let [p, n] = [10, 28].map(|k| intern(&mut a, Node::Var(k)));
    let s = bin(&mut a, Op::Add, p, n, 8);
    let s = bin_c(&mut a, Op::Add, s, 5, 8);
    let [x, y] = [52, 49].map(|k| intern(&mut a, Node::Var(k)));
    let e = bin(&mut a, Op::Eq, s, x, 8);
    let d = bin(&mut a, Op::Sub, s, y, 8);
    let mut fs = vec![Fact { t: e, v: 1 }, Fact { t: d, v: 1 }];
    let u = bin(&mut a, Op::Xor, s, x, 8);
    assert!(x86::ef_same::is_val(&mut a, &fs, u, 0));
    let w = bin(&mut a, Op::Sub, x, y, 8);
    let w = bin_c(&mut a, Op::Xor, w, 1, 8);
    assert!(x86::ef_same::is_val(&mut a, &fs, w, 0));
    let t = bin(&mut a, Op::Or, u, w, 8);
    let t = bin_c(&mut a, Op::Eq, t, 0, 8);
    assert_eq!(x86::tv_case::decide(&mut a, &fs, t), Some(1));
    fs.push(Fact { t, v: 0 });
    assert!(x86::ef_iv::refute(&a, &fs, 40) || x86::ef_void::void_x(&mut a, &fs));
}

/// The smaller of two is 0, the one is not, and MIR has found that the other is not below that one.
#[test]
fn the_smaller_of_two() {
    let mut a = Arena { ns: vec![] };
    let v: Vec<usize> = [20, 21, 22, 23].iter().map(|k| intern(&mut a, Node::Var(*k))).collect();
    let (p, q) = (bin(&mut a, Op::Sub, v[0], v[1], 8), bin(&mut a, Op::Sub, v[2], v[3], 8));
    let c = bin(&mut a, Op::Lt, p, q, 8);
    let z = konst(&mut a, 0);
    let k = intern(&mut a, Node::Bin(Op::Sub, z, c));
    let x = intern(&mut a, Node::Bin(Op::Xor, p, q));
    let m = intern(&mut a, Node::Bin(Op::And, x, k));
    let w = intern(&mut a, Node::Bin(Op::Xor, q, m));
    let l = intern(&mut a, Node::Bin(Op::Lt, m, p));
    let b = bin_c(&mut a, Op::Lt, p, 0x100, 8);
    let mut fs = vec![Fact { t: w, v: 0 }, Fact { t: l, v: 0 }, Fact { t: b, v: 0 }];
    for x in [0, 1] {
        fs.push(Fact { t: c, v: x });
        assert!(x86::ef_iv::refute(&a, &fs, 40) || x86::ef_void::void_x(&mut a, &fs), "{x}");
        fs.pop();
    }
    assert!(x86::ef_void_by::void_by(&mut a, &fs));
}

/// `sha256_cat`: the length in bits, byte by byte, by MIR of `8 * len` and by LLVM of `len`.
#[test]
fn the_bytes_of_a_length_in_bits() {
    for (k, n) in [(0x38, 1u8), (0x30, 1), (0x20, 1), (0x18, 1), (0x10, 1), (0x8, 1), (0x20, 4), (0x4, 1)] {
        let mut a = Arena { ns: vec![] };
        let v: Vec<usize> = [6, 12].iter().map(|k| intern(&mut a, Node::Var(*k))).collect();
        let len = bin(&mut a, Op::Add, v[0], v[1], 8);
        let bits = bin_c(&mut a, Op::Mul, len, 8, 8);
        let (x, y) = (bin_c(&mut a, Op::Shr, bits, k, 8), bin_c(&mut a, Op::Shr, len, k - 3, 8));
        let (x, y) = (low(&mut a, n, x), low(&mut a, n, y));
        let r = [x, y].map(|t| x86::tv_mx::simp(&mut a, &vec![], t, 16));
        assert_eq!(r[0], r[1], "{k:x}: {} / {}", walks(&a, r[0]), walks(&a, r[1]));
        // of the lower half only
        if k <= 0x1b && n == 1 {
            let h = low(&mut a, 4, len);
            let h = bin_c(&mut a, Op::Shr, h, k - 3, 8);
            let h = low(&mut a, n, h);
            assert_eq!(x86::tv_mx::simp(&mut a, &vec![], h, 16), r[0], "{k:x}, narrow");
        }
        // three bits further on it is another
        let z = bin_c(&mut a, Op::Shr, len, k, 8);
        let z = low(&mut a, n, z);
        assert_ne!(x86::tv_mx::simp(&mut a, &vec![], z, 16), r[0]);
    }
}

fn walks(a: &Arena, t: usize) -> String { match a.ns[t] { Node::Var(k) => format!("v{k}"), Node::Const(c) => format!("{c:x}"), Node::Low(n, x) => format!("low{n}({})", walks(a, x)), Node::Bin(p, x, y) => format!("({} {} {})", walks(a, x), p as u8, walks(a, y)), _ => "?".into() } }

/// `parse_ecn_at`: the end of a record is not past what a word holds, told of one part and asked of the other.
#[test]
fn a_sum_that_does_not_run_over() {
    let mut a = Arena { ns: vec![] };
    let v: Vec<usize> = [10, 29, 47].iter().map(|k| intern(&mut a, Node::Var(*k))).collect();
    let t = bin(&mut a, Op::Add, v[0], v[1], 8);
    let t = bin(&mut a, Op::Add, t, v[2], 8);
    let s = bin(&mut a, Op::Add, v[1], v[2], 8);
    let (f, q) = (intern(&mut a, Node::Bin(Op::Lt, t, v[0])), intern(&mut a, Node::Bin(Op::Lt, t, s)));
    // of a part of it that is not the rest, nothing
    let p = intern(&mut a, Node::Bin(Op::Lt, t, v[1]));
    for x in [0, 1] {
        assert_eq!(x86::tv_case::decide(&mut a, &vec![Fact { t: f, v: x }], q), Some(x));
        assert_eq!(x86::tv_case::decide(&mut a, &vec![Fact { t: f, v: x }], p), None);
    }
}

/// `mix_columns_exec`: twice a byte of GF(2^8), as MIR has it and as LLVM does, and a term with one bit wrong.
#[test]
fn a_byte_doubled_in_a_field() {
    let mut a = Arena { ns: vec![] };
    let mem = intern(&mut a, Node::Var(10));
    let x = intern(&mut a, Node::Load(1, mem));
    let y = intern(&mut a, Node::Var(11));
    let y1 = low(&mut a, 1, y);
    // MIR: (x << 1) ^ ((x >> 7) * 0x1b), and y
    let k = bin_c(&mut a, Op::Mul, x, 2, 8);
    let k = low(&mut a, 1, k);
    let h = bin_c(&mut a, Op::Shr, x, 7, 8);
    let h = bin_c(&mut a, Op::Mul, h, 0x1b, 8);
    let m = bin(&mut a, Op::Xor, k, h, 8);
    let m = bin(&mut a, Op::Xor, m, y1, 8);
    for good in [true, false] {
        // the machine: (2x & 0xfe) | (sar(x, 7) & 0x1b), in 32 bits
        let d = bin(&mut a, Op::Add, x, x, 8);
        let s = bin_c(&mut a, Op::Xor, x, 0x80, 8);
        let s = bin_c(&mut a, Op::Shr, s, 7, 8);
        let s = bin_c(&mut a, Op::Sub, s, 1, 8);
        let s = bin_c(&mut a, Op::And, s, if good { 0x1b } else { 0x1a }, 8);
        let d = bin(&mut a, Op::Xor, y, d, 8);
        let r = bin(&mut a, Op::Xor, s, d, 8);
        let r = low(&mut a, 1, r);
        assert_eq!(x86::ef_bits::by_bits(&mut a, &vec![], m, r, 2), good);
        assert_eq!(x86::ef_bits::by_bits(&mut a, &vec![], r, m, 2), good);
        // over two bytes, not by the values of one
        assert!(!x86::ef_byte::by_byte(&a, m, r));
    }
}

/// `sbox_ct`: the inverse of a byte is no sum of bits, and is what it is for each of the 256.
#[test]
fn a_function_of_one_byte() {
    let mut a = Arena { ns: vec![] };
    let v = intern(&mut a, Node::Var(11));
    let x = low(&mut a, 1, v);
    let y = bin(&mut a, Op::Mul, x, x, 8);
    let y = low(&mut a, 1, y);
    // x * x again, over the parts of x
    let (h, l) = (bin_c(&mut a, Op::Shr, x, 4, 8), bin_c(&mut a, Op::And, x, 15, 8));
    let hl = bin(&mut a, Op::Mul, h, l, 8);
    let hl = bin_c(&mut a, Op::Mul, hl, 32, 8);
    let ll = bin(&mut a, Op::Mul, l, l, 8);
    let z = bin(&mut a, Op::Add, hl, ll, 8);
    let z1 = low(&mut a, 1, z);
    let z2 = bin_c(&mut a, Op::Add, z1, 1, 8);
    assert!(x86::ef_byte::by_byte(&a, y, z1));
    assert!(!x86::ef_byte::by_byte(&a, y, z2));
    assert!(x86::ef_bits::by_bits(&mut a, &vec![], y, z1, 2));
}

/// `hmac`'s loop over the key does two of MIR's rounds in one: in the middle the counter is odd, and one more is even.
#[test]
fn the_last_bits_some_steps_on() {
    let mut a = Arena { ns: vec![] };
    let v = intern(&mut a, Node::Var(30));
    let b = bin_c(&mut a, Op::Sub, v, 1, 8);
    let f = bin_c(&mut a, Op::And, b, 1, 8);
    let fs = vec![Fact { t: f, v: 0 }];
    for (d, m, want) in [(0u64, 1u64, Some(1u64)), (1, 1, Some(0)), (2, 1, Some(1)), (1, 3, None)] {
        let x = intern(&mut a, Node::Const(d));
        let x = intern(&mut a, Node::Bin(Op::Add, v, x));
        let m = intern(&mut a, Node::Const(m));
        let t = intern(&mut a, Node::Bin(Op::And, x, m));
        for w in 0..4 { assert_eq!(x86::ef_same::like_fact(&mut a, &fs, t, w), want == Some(w), "{d} {w}"); }
    }
}

/// What `neg` leaves of a counter, MIR's index: `0x7f - v` is below 0x80 where `v` is, and no such state is one where it is not.
#[test]
fn a_number_less_a_counter() {
    let mut a = Arena { ns: vec![] };
    let v = intern(&mut a, Node::Var(30));
    let l = x86::tv_term::low(&mut a, 1, v);
    let (f1, f2) = (bin_c(&mut a, Op::Lt, v, 0x100, 8), bin_c(&mut a, Op::Lt, l, 0x80, 8));
    let n = bin_c(&mut a, Op::Mul, v, u64::MAX, 8);
    let x = bin_c(&mut a, Op::Add, n, 0x7f, 8);
    let t = bin_c(&mut a, Op::Lt, x, 0x80, 8);
    let fs = vec![Fact { t: f1, v: 1 }, Fact { t: f2, v: 1 }];
    let u = bin_c(&mut a, Op::Lt, x, 0x7f, 8);
    let mut gs = fs.clone();
    gs.push(Fact { t: u, v: 0 });
    assert!(!x86::ef_iv::refute(&a, &gs, 400));
    let fs = vec![Fact { t: f1, v: 1 }, Fact { t: f2, v: 1 }, Fact { t, v: 0 }];
    assert!(x86::ef_iv::refute(&a, &fs, 400));
}

/// A bit of a number of two words, shifted by a count that the facts make 0, chooses a word: the last lap of `gf128_mul`.
#[test]
fn the_last_lap_of_a_shift() {
    let mut a = x86::tv_term::Arena { ns: Vec::new() };
    let n = |a: &mut x86::tv_term::Arena, i| intern(a, Node::Var(i));
    let (v29, v30, v31, v36, v37) = (n(&mut a, 29), n(&mut a, 30), n(&mut a, 31), n(&mut a, 36), n(&mut a, 37));
    let m1 = u64::MAX;
    let b = bin_c(&mut a, Op::And, v36, 1, 8);
    let k = bin_c(&mut a, Op::Add, b, m1, 8);
    let p = bin(&mut a, Op::Xor, v30, v31, 8);
    let q = bin(&mut a, Op::And, v30, k, 8);
    let mir = bin(&mut a, Op::Xor, p, q, 8);
    let c = bin_c(&mut a, Op::And, v29, 0x3f, 8);
    let hi = bin(&mut a, Op::Shr, v37, c, 8);
    let lo = bin(&mut a, Op::Shr, v36, c, 8);
    let d = bin_c(&mut a, Op::Mul, v37, 2, 8);
    let e = bin_c(&mut a, Op::Xor, c, 0x3f, 8);
    let d = bin(&mut a, Op::Shl, d, e, 8);
    let w = bin(&mut a, Op::Or, lo, d, 8);
    let big = bin_c(&mut a, Op::And, v29, 0x40, 8);
    let z = bin_c(&mut a, Op::Eq, big, 0, 8);
    let zero = konst(&mut a, 0);
    let ones = bin(&mut a, Op::Sub, zero, z, 8);
    let x = bin(&mut a, Op::Xor, w, hi, 8);
    let x = bin(&mut a, Op::And, ones, x, 8);
    let x = bin(&mut a, Op::Xor, hi, x, 8);
    let x = bin_c(&mut a, Op::And, x, 1, 8);
    let y = bin_c(&mut a, Op::Mul, x, m1, 8);
    let y = bin(&mut a, Op::And, v30, y, 8);
    let y = bin(&mut a, Op::Xor, v31, y, 8);
    let fs = vec![Fact { t: v29, v: 0 }];
    assert!(x86::ef_same::same_val(&mut a, &fs, x, b, x86::ef_same::NEST));
    assert!(x86::ef_same::same_val(&mut a, &fs, y, mir, x86::ef_same::NEST));
}

/// A step of a whole block keeps the place a multiple of the block's size, and an index put into the block with `|` is a sum.
#[test]
fn a_block_begins_at_a_multiple() {
    let mut a = Arena { ns: vec![] };
    let v = intern(&mut a, Node::Var(40));
    let n = intern(&mut a, Node::Var(13));
    let t = bin_c(&mut a, Op::And, v, 15, 8);
    let fs = vec![Fact { t, v: 0 }];
    let w = bin_c(&mut a, Op::Add, v, 16, 8);
    for c in [15, 7, 3, 1] { let u = bin_c(&mut a, Op::And, w, c, 8); assert_eq!(x86::tv_case::decide(&mut a, &fs, u), Some(0), "{c}"); }
    let (x, y) = (bin_c(&mut a, Op::Or, v, 11, 8), bin_c(&mut a, Op::Add, v, 11, 8));
    let (x, y) = (bin(&mut a, Op::Lt, x, n, 8), bin(&mut a, Op::Lt, y, n, 8));
    let fs = vec![fs[0], Fact { t: y, v: 1 }];
    assert_eq!(x86::tv_case::decide(&mut a, &fs, x), Some(1));
}

/// Twice a byte in its field, as MIR works it out of the byte and the machine of the register that holds the byte.
#[test]
fn a_byte_doubled_in_its_register() {
    let mut a = Arena { ns: vec![] };
    let v = intern(&mut a, Node::Var(40));
    let b = x86::tv_term::low(&mut a, 1, v);
    let d = bin_c(&mut a, Op::Mul, b, 2, 8);
    let d = x86::tv_term::low(&mut a, 1, d);
    let e = bin_c(&mut a, Op::Mul, v, 2, 8);
    let e = x86::tv_term::low(&mut a, 1, e);
    let fs = vec![];
    assert!(x86::ef_same::same_val(&mut a, &fs, e, d, x86::ef_same::NEST), "low");
    let h = bin_c(&mut a, Op::Shr, b, 7, 8);
    let i = bin_c(&mut a, Op::Shr, v, 7, 8);
    let i = bin_c(&mut a, Op::And, i, 1, 8);
    assert!(x86::ef_same::same_val(&mut a, &fs, i, h, x86::ef_same::NEST), "high");
    let (h, i) = (bin_c(&mut a, Op::Mul, h, 0x1b, 8), bin_c(&mut a, Op::Mul, i, 0x1b, 8));
    assert!(x86::ef_same::same_val(&mut a, &fs, i, h, x86::ef_same::NEST), "times");
    let (x, y) = (bin(&mut a, Op::Xor, d, h, 8), bin(&mut a, Op::Xor, e, i, 8));
    assert!(x86::ef_same::same_val(&mut a, &fs, y, x, x86::ef_same::NEST), "both");
}

/// `Vec::extend_with`: the vector's length is counted up beside the place of the next element, and is no more than that. LLVM has left out the test that it does not wrap.
#[test]
fn a_length_no_more_than_an_address() {
    for known in [true, false] {
        let mut a = Arena { ns: vec![Node::Var(28), Node::Var(29), Node::Var(30)] };
        let s = bin(&mut a, Op::Add, 1, 2, 8);
        let (l, l1) = (bin_c(&mut a, Op::Add, s, 2u64.wrapping_neg(), 8), bin_c(&mut a, Op::Add, s, u64::MAX, 8));
        let top = bin_c(&mut a, Op::Lt, 0, 0x70u64.wrapping_neg(), 8);
        let over = bin(&mut a, Op::Lt, l1, l, 8);
        let mut fs = vec![Fact { t: top, v: 1 }, Fact { t: over, v: 1 }];
        if known { fs.push(Fact { t: bin(&mut a, Op::Lt, 0, l, 8), v: 0 }); }
        assert_eq!(x86::ef_iv::refute(&a, &fs, 40), known);
    }
}

/// `frags::runs::walk_b`: whether the last run ends where this one begins, as LLVM works it out without a branch; the key is the start by its order.
#[test]
fn two_that_differ_by_name() {
    for apart in [true, false] {
        let mut a = Arena { ns: vec![Node::Var(6), Node::Var(12), Node::Var(13), Node::Var(10), Node::Load(8, 3)] };
        let (s, some, end, key) = (0, 1, 2, 4);
        let (l, m) = (bin(&mut a, Op::Lt, key, s, 8), bin(&mut a, Op::Lt, s, key, 8));
        let e = bin(&mut a, Op::Eq, s, end, 8);
        let mut fs = vec![Fact { t: l, v: 0 }, Fact { t: m, v: 0 }, Fact { t: some, v: 1 }];
        if apart { fs.push(Fact { t: e, v: 0 }); }
        let q = bin(&mut a, Op::Eq, end, key, 8);
        let d = bin_c(&mut a, Op::Eq, q, 0, 8);
        assert_eq!(x86::tv_case::decide(&mut a, &fs, q), if apart { Some(0) } else { None }, "eq");
        assert_eq!(x86::tv_case::decide(&mut a, &fs, d), if apart { Some(1) } else { None }, "not eq");
        let b = x86::tv_term::low(&mut a, 1, some);
        let b = intern(&mut a, Node::Low(1, some)).max(b);
        let k = konst(&mut a, 0xff);
        let n = bin(&mut a, Op::Sub, k, b, 8);
        let n = x86::tv_term::low(&mut a, 1, n);
        let o = bin(&mut a, Op::Or, d, n, 8);
        let t = bin_c(&mut a, Op::And, o, 1, 8);
        let w = x86::tv_mx::simp(&mut a, &fs, n, 32);
        assert_eq!(as_const(&a, w), Some(0xfe));
        assert_eq!(x86::ef_same::is_val(&mut a, &fs, t, 1), apart, "all");
        let one = konst(&mut a, 1);
        assert_eq!(x86::ef_same::same_val(&mut a, &fs, t, one, x86::ef_same::NEST), apart, "same");
    }
}

/// `streams::ent_res`: at least a number, or nothing, as two choices, where the facts tell only that the count is below the number.
#[test]
fn a_choice_that_a_bound_decides() {
    let mut a = Arena { ns: vec![Node::Var(28)] };
    let m = bin_c(&mut a, Op::Mul, 0, 6, 8);
    let (l, k) = (bin_c(&mut a, Op::Lt, m, 0x80, 8), bin_c(&mut a, Op::Lt, m, 0x81, 8));
    let z = bin_c(&mut a, Op::Eq, 0, 0, 8);
    let fs = vec![Fact { t: l, v: 1 }, Fact { t: z, v: 0 }];
    assert_eq!(x86::tv_case::decide(&mut a, &fs, k), Some(1), "bound");
    let fs = vec![Fact { t: l, v: 1 }, Fact { t: z, v: 0 }, Fact { t: k, v: 1 }];
    let (o, n) = (konst(&mut a, 0), konst(&mut a, 0x80));
    let w = bin(&mut a, Op::Sub, o, k, 8);
    let x = bin(&mut a, Op::Xor, m, n, 8);
    let y = bin(&mut a, Op::And, w, x, 8);
    let c = bin(&mut a, Op::Xor, m, y, 8);
    let r = x86::tv_case::settle(&mut a, &fs, c);
    assert_eq!(as_const(&a, r), Some(0x80));
}

/// `Frags::insert_c_b`: the machine has compared the larger of `x` and `y`, chosen by `x < y`, with a sum; then MIR finds that `y < x`. So the larger is `x`, and what the machine's way says of it
/// is known of `x`: a way on which `x` is below that sum is none. Without what MIR then finds nothing is refused.
#[test]
fn a_choice_that_the_other_order_tells() {
    let mut a = Arena { ns: vec![Node::Var(10), Node::Var(6), Node::Var(12)] };
    let (y, x, n) = (0, 1, 2);
    let (less, d) = (bin(&mut a, Op::Lt, x, y, 8), bin(&mut a, Op::Xor, x, y, 8));
    let zero = konst(&mut a, 0);
    let m = bin(&mut a, Op::Sub, zero, less, 8);
    let e = bin(&mut a, Op::And, d, m, 8);
    let most = bin(&mut a, Op::Xor, x, e, 8);
    let sum = bin(&mut a, Op::Add, x, n, 8);
    let past = bin(&mut a, Op::Lt, most, sum, 8);
    let back = bin(&mut a, Op::Lt, y, x, 8);
    let within = bin(&mut a, Op::Lt, x, sum, 8);
    for (v, w, ok) in [(1, 1, false), (1, 0, true), (0, 1, true)] {
        let fs = vec![Fact { t: past, v: 0 }, Fact { t: within, v: w }, Fact { t: back, v }];
        let fs = x86::ef_same::settled(&mut a, fs, 2);
        assert_eq!(!x86::ef_same::clash(&a, &fs), ok, "{v} {w}");
    }
}

/// `recovery::deadline`: four times the deviation, a thousand at least, and the round trip and the delay, each sum as far as a word goes. The machine selects where MIR branches.
#[test]
fn a_deadline_that_a_word_bounds() {
    for (big, late, off) in [(false, true, 0u64), (false, false, 0), (true, true, 0), (true, false, 0), (false, true, 1), (true, false, 1)] {
        let mut a = Arena { ns: vec![Node::Var(28), Node::Var(29), Node::Var(12)] };
        let (dev, trip, delay) = (0, 1, 2);
        let pick = |a: &mut Arena, t: usize, v: usize, o: usize| { let z = konst(a, 0); let m = bin(a, Op::Sub, z, t, 8); let d = bin(a, Op::Xor, o, v, 8); let e = bin(a, Op::And, d, m, 8); bin(a, Op::Xor, o, e, 8) };
        let sum = |a: &mut Arena, x: usize, y: usize| { let s = bin(a, Op::Add, x, y, 8); let c = bin(a, Op::Lt, s, x, 8); let m = konst(a, u64::MAX); pick(a, c, m, s) };
        // the other way round, as MIR's own says it: the sum where it is no less, all ones else
        let mir = |a: &mut Arena, x: usize, y: usize| { let s = bin(a, Op::Add, x, y, 8); let c = bin(a, Op::Lt, s, x, 8); let c = bin_c(a, Op::Eq, c, 0, 8); let m = konst(a, u64::MAX); pick(a, c, s, m) };
        let two = sum(&mut a, dev, dev);
        let four = sum(&mut a, two, two);
        let low = konst(&mut a, 1000);
        let few = bin_c(&mut a, Op::Lt, four, 1000, 8);
        let mut fs = vec![];
        x86::tv_mx::add_fact(&mut a, &mut fs, few, !big as u64);
        let fs = x86::ef_same::restated(&mut a, fs, 0, &vec![]);
        // MIR has branched
        let m = if big { four } else { low };
        let m = mir(&mut a, m, trip);
        let m = if late { mir(&mut a, m, delay) } else { m };
        let c = bin_c(&mut a, Op::Lt, four, 1001 + off, 8);
        let x = pick(&mut a, c, low, four);
        let x = sum(&mut a, trip, x);
        let x = if late { sum(&mut a, x, delay) } else { x };
        let (x, m) = (x86::tv_mx::simp(&mut a, &vec![], x, 16), x86::tv_mx::simp(&mut a, &fs, m, 16));
        let r = x86::ef_same::same_val(&mut a, &fs, x, m, x86::ef_same::NEST);
        assert_eq!(r, !big || off == 0, "{big} {late} {off}");
    }
}

/// `recovery::deadline`'s loop: the machine counts down in four bytes what is left of `n`, MIR counts `i` up to it. While `n - i` is not 1 there is another round.
#[test]
fn rounds_left_in_four_bytes() {
    for (last, first) in [(false, false), (true, false), (false, true)] {
        let mut a = Arena { ns: vec![Node::Var(28), Node::Var(29)] };
        let (n, i) = (0, 1);
        let mut fs = vec![];
        for t in [n, i] { let t = bin_c(&mut a, Op::Lt, t, 1 << 32, 8); x86::tv_mx::add_fact(&mut a, &mut fs, t, 1); }
        let on = if first { let t = bin_c(&mut a, Op::Eq, n, 0, 8); x86::tv_mx::add_fact(&mut a, &mut fs, t, 0); low(&mut a, 4, n) } else {
            let t = bin(&mut a, Op::Lt, i, n, 8);
            x86::tv_mx::add_fact(&mut a, &mut fs, t, 1);
            let d = bin(&mut a, Op::Sub, n, i, 8);
            low(&mut a, 4, d)
        };
        // the machine's `dec`, and its zero flag
        let d = bin_c(&mut a, Op::Add, on, u64::MAX, 8);
        let d = low(&mut a, 4, d);
        let z = bin_c(&mut a, Op::Eq, d, 0, 8);
        let z = x86::tv_mx::simp(&mut a, &fs, z, 16);
        x86::tv_mx::add_fact(&mut a, &mut fs, z, last as u64);
        // MIR's next `<`
        let j = if first { konst(&mut a, 1) } else { let j = low(&mut a, 4, i); let j = bin_c(&mut a, Op::Add, j, 1, 8); low(&mut a, 4, j) };
        let m = low(&mut a, 4, n);
        let t = bin(&mut a, Op::Lt, j, m, 8);
        assert!(x86::ef_same::is_val(&mut a, &fs, t, !last as u64), "{last} {first}");
        assert!(!x86::ef_same::is_val(&mut a, &fs, t, last as u64));
        if last { continue; }
        // and what is left then
        x86::tv_mx::add_fact(&mut a, &mut fs, t, 1);
        let r = bin(&mut a, Op::Sub, n, j, 8);
        let r = low(&mut a, 4, r);
        assert!(x86::ef_same::same_val(&mut a, &fs, d, r, x86::ef_same::NEST), "{first}: {} {}", walks(&a, d), walks(&a, r));
    }
}

/// `draw`: the index of a byte in a table of tables, which the machine and MIR write each their own way.
#[test]
fn a_table_of_tables() {
    let mut a = Arena { ns: vec![Node::Var(28)] };
    let x = 0;
    let (h, m) = (bin_c(&mut a, Op::Shr, x, 2, 8), bin_c(&mut a, Op::And, x, 3, 8));
    let sum = |a: &mut Arena, p: usize, c: u64, q: usize, d: u64| { let (p, q) = (bin_c(a, Op::Mul, p, c, 8), bin_c(a, Op::Mul, q, d, 8)); bin(a, Op::Add, p, q, 8) };
    let (t, u, w, y) = (sum(&mut a, h, 0x81, m, 0x18), sum(&mut a, h, 0x21, x, 0x18), sum(&mut a, h, 0x22, x, 0x18), bin_c(&mut a, Op::Mul, x, 0x18, 8));
    assert!(x86::ef_same::same_val(&mut a, &vec![], t, u, 4));
    assert!(!x86::ef_same::same_val(&mut a, &vec![], t, w, 4));
    assert!(!x86::ef_same::same_val(&mut a, &vec![], t, y, 4));
    for (c, ok) in [(2, true), (4, true), (5, false)] {
        let f = vec![Fact { t: bin_c(&mut a, Op::Lt, x, c, 8), v: 1 }];
        for t in [t, u] { assert_eq!(x86::ef_same::same_val(&mut a, &f, t, y, 4), ok, "{c}"); }
    }
}

/// `ef_twice`: the machine and MIR compare one entry of a table with one byte, each with its own way of writing where the entry is.
#[test]
fn one_comparison_asked_twice() {
    let mut a = Arena { ns: vec![Node::Var(28), Node::Var(11), Node::Var(29)] };
    let (x, p, b) = (0, 1, 2);
    let (h, m) = (bin_c(&mut a, Op::Shr, x, 2, 8), bin_c(&mut a, Op::And, x, 3, 8));
    let at = |a: &mut Arena, l: usize, c: u64, r: usize, d: u64| { let (l, r) = (bin_c(a, Op::Mul, l, c, 8), bin_c(a, Op::Mul, r, d, 8)); let t = bin(a, Op::Add, p, l, 8); bin(a, Op::Add, t, r, 8) };
    let (u, t, w) = (at(&mut a, x, 0x18, h, 0x21), at(&mut a, h, 0x81, m, 0x18), at(&mut a, h, 0x80, m, 0x18));
    let ask = |a: &mut Arena, t: usize, turn: bool| { let l = x86::tv_term::intern(a, Node::Load(1, t)); let c = x86::tv_term::low(a, 1, b); if turn { x86::tv_term::intern(a, Node::Bin(Op::Eq, c, l)) } else { x86::tv_term::intern(a, Node::Bin(Op::Eq, l, c)) } };
    let q = ask(&mut a, u, false);
    for (t, turn, ok) in [(t, true, true), (t, false, true), (w, true, false)] {
        let r = ask(&mut a, t, turn);
        let fs = x86::ef_twice::twice(&mut a, vec![Fact { t: q, v: 0 }, Fact { t: r, v: 1 }], 1);
        assert_eq!(x86::ef_same::clash(&a, &fs), ok);
        // no two answers, no clash
        let fs = x86::ef_twice::twice(&mut a, vec![Fact { t: q, v: 0 }, Fact { t: r, v: 0 }], 1);
        assert!(!x86::ef_same::clash(&a, &fs));
    }
}

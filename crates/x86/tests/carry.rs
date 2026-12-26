//! The normal form of a sum's carry where LLVM and MIR write the sum in two ways.
use x86::tv_rule_carry::carry;
use x86::tv_term::*;

/// `rt::sys::res`: `u64::MAX - x`, then 1 more with a check. The sum is `0 - x`, and the check fails for 0 alone.
#[test]
fn the_carry_of_a_complement_and_one() {
    let mut a = Arena { ns: vec![Node::Var(28), Node::Const(u64::MAX), Node::Const(1)] };
    let n = bin(&mut a, Op::Sub, 1, 0, 8);
    let s = bin(&mut a, Op::Add, n, 2, 8);
    let c = carry(&mut a, s, n, 2);
    let zero = konst(&mut a, 0);
    assert!(s == bin(&mut a, Op::Sub, zero, 0, 8));
    let one = konst(&mut a, 1);
    assert!(c == bin(&mut a, Op::Lt, 0, one, 8));
}

/// A range's start `n - y` is past its end `n` only if the difference wraps.
#[test]
fn the_borrow_of_a_difference() {
    let mut a = Arena { ns: vec![Node::Var(28), Node::Var(29)] };
    let d = bin(&mut a, Op::Sub, 0, 1, 8);
    assert!(bin(&mut a, Op::Lt, 0, d, 8) == bin(&mut a, Op::Lt, 0, 1, 8));
}

/// Below 2 and not 0 is 1.
#[test]
fn the_one_that_is_left() {
    let mut a = Arena { ns: vec![Node::Var(6)] };
    let (two, zero, one) = (konst(&mut a, 2), konst(&mut a, 0), konst(&mut a, 1));
    let (l, e) = (bin(&mut a, Op::Lt, 0, two, 8), bin(&mut a, Op::Eq, 0, zero, 8));
    let t = bin(&mut a, Op::Eq, 0, one, 8);
    let f = vec![Fact { t: l, v: 1 }, Fact { t: e, v: 0 }];
    assert_eq!(x86::tv_case::decide(&mut a, &f, t), Some(1));
}

/// A count that is no more than an address where 24 bytes may be written can be counted on.
#[test]
fn a_count_below_an_address() {
    let mut a = Arena { ns: vec![Node::Var(28), Node::Var(30)] };
    let (n, zero, max) = (konst(&mut a, 24), konst(&mut a, 0), konst(&mut a, u64::MAX));
    let can = x86::tv_term::intern(&mut a, Node::Can(true, 0, n));
    let below = bin(&mut a, Op::Lt, 0, 1, 8);
    let f = vec![Fact { t: below, v: 0 }, Fact { t: can, v: 1 }];
    let room = bin(&mut a, Op::Lt, 1, max, 8);
    let full = bin(&mut a, Op::Eq, room, zero, 8);
    assert_eq!(x86::tv_case::decide(&mut a, &f, room), Some(1));
    assert_eq!(x86::tv_case::decide(&mut a, &f, full), Some(0));
}

/// MIR's running length and the machine's, one apart by a fact, against the address that both go up with.
#[test]
fn a_length_told_in_two_ways() {
    let mut a = Arena { ns: vec![Node::Var(10), Node::Var(28), Node::Var(29), Node::Var(30)] };
    let (one, m1, n24) = (konst(&mut a, 1), konst(&mut a, u64::MAX), konst(&mut a, 24));
    let can = x86::tv_term::intern(&mut a, Node::Can(true, 1, n24));
    let gone = bin(&mut a, Op::Sub, 0, 2, 8);
    let gone = bin(&mut a, Op::Eq, gone, one, 8);
    let (mir, mach) = (bin(&mut a, Op::Add, 2, 3, 8), bin(&mut a, Op::Add, 0, 3, 8));
    let (mir, mach) = (bin(&mut a, Op::Add, mir, m1, 8), bin(&mut a, Op::Add, mach, m1, 8));
    let was = bin(&mut a, Op::Lt, 1, mir, 8);
    let next = bin(&mut a, Op::Add, 1, n24, 8);
    let top = konst(&mut a, u64::MAX - 47);
    let room = bin(&mut a, Op::Lt, 1, top, 8);
    let f = vec![Fact { t: gone, v: 1 }, Fact { t: was, v: 0 }, Fact { t: can, v: 1 }, Fact { t: room, v: 1 }];
    let now = bin(&mut a, Op::Lt, next, mach, 8);
    assert_eq!(x86::tv_case::decide(&mut a, &f, now), Some(0));
    assert_eq!(x86::tv_case::decide(&mut a, &f[1..].to_vec(), now), None);
}

/// The machine reduced an index once before MIR told that the count is 0: `h + n`, less `c` if it is not below it, was not below `c`.
#[test]
fn an_index_reduced_before_the_count_was_known() {
    let mut a = Arena { ns: vec![Node::Var(10), Node::Var(28), Node::Var(29)] };
    let zero = konst(&mut a, 0);
    let (n, h, c) = (0, 1, 2);
    let s = bin(&mut a, Op::Add, n, h, 8);
    let b = bin(&mut a, Op::Lt, s, c, 8);
    let mask = bin(&mut a, Op::Sub, zero, b, 8);
    let part = bin(&mut a, Op::And, c, mask, 8);
    let sel = bin(&mut a, Op::Xor, c, part, 8);
    let i = bin(&mut a, Op::Sub, s, sel, 8);
    let out = bin(&mut a, Op::Lt, i, c, 8);
    let none = bin(&mut a, Op::Eq, n, zero, 8);
    let below = bin(&mut a, Op::Lt, h, c, 8);
    let less = bin(&mut a, Op::Sub, h, c, 8);
    let fits = bin(&mut a, Op::Lt, less, c, 8);
    let f = vec![Fact { t: none, v: 1 }, Fact { t: n, v: 0 }, Fact { t: below, v: 0 }, Fact { t: fits, v: 1 }];
    assert_eq!(x86::tv_case::decide(&mut a, &f, out), Some(1));
}

/// The machine found the reduced index past the end, and MIR learns only then on which side of `c` the index was.
#[test]
fn an_older_fact_that_a_new_one_denies() {
    let mut a = Arena { ns: vec![Node::Var(28), Node::Var(29)] };
    let zero = konst(&mut a, 0);
    let (h, c) = (0, 1);
    let b = bin(&mut a, Op::Lt, h, c, 8);
    let mask = bin(&mut a, Op::Sub, zero, b, 8);
    let part = bin(&mut a, Op::And, c, mask, 8);
    let sel = bin(&mut a, Op::Xor, c, part, 8);
    let i = bin(&mut a, Op::Sub, h, sel, 8);
    let out = bin(&mut a, Op::Lt, i, c, 8);
    let b0 = bin(&mut a, Op::Eq, b, zero, 8);
    let mut f = vec![Fact { t: out, v: 0 }];
    assert!(x86::tv_case::never(&mut a, &f, b0, 0));
    assert!(x86::tv_case::never(&mut a, &f, b, 1));
    x86::tv_case::retold(&mut a, &mut f, b0, 0);
    assert!(x86::ef_same::clash(&a, &f));
}

/// The machine leaves the loop where `b + i` is `e - 1`; MIR would go on where `i + 1 < e - b`.
#[test]
fn an_order_that_an_equation_denies() {
    let mut a = Arena { ns: vec![Node::Var(5), Node::Var(6), Node::Var(29)] };
    let one = konst(&mut a, 1);
    let last = bin(&mut a, Op::Sub, 0, one, 8);
    let at = bin(&mut a, Op::Add, 1, 2, 8);
    let done = bin(&mut a, Op::Eq, last, at, 8);
    let (next, len) = (bin(&mut a, Op::Add, 2, one, 8), bin(&mut a, Op::Sub, 0, 1, 8));
    let on = bin(&mut a, Op::Lt, next, len, 8);
    assert_eq!(x86::tv_case::decide(&mut a, &vec![Fact { t: done, v: 1 }], on), Some(0));
}

/// LLVM takes the ring's length off the address of an element, MIR off its index; the base may stand on either side.
#[test]
fn an_element_whose_address_was_reduced() {
    for turned in [false, true] {
        let mut a = Arena { ns: vec![Node::Var(5), Node::Var(6), Node::Var(29)] };
        let size = konst(&mut a, 0x38);
        let (i, l) = (bin(&mut a, Op::Mul, 1, size, 8), bin(&mut a, Op::Mul, 2, size, 8));
        let e = if turned { bin(&mut a, Op::Add, i, 0, 8) } else { bin(&mut a, Op::Add, 0, i, 8) };
        let eight = konst(&mut a, 8);
        let field = bin(&mut a, Op::Add, e, eight, 8);
        let x = bin(&mut a, Op::Sub, field, l, 8);
        let k = bin(&mut a, Op::Sub, 1, 2, 8);
        let k = bin(&mut a, Op::Mul, k, size, 8);
        let y = bin(&mut a, Op::Add, 0, k, 8);
        assert_eq!(x, bin(&mut a, Op::Add, y, eight, 8));
    }
}

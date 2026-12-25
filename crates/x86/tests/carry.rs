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

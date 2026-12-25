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

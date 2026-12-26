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

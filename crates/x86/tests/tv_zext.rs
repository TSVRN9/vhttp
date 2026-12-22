//! `tv_zext::zext8_x`: which words count as extended by the caller.
use x86::tv_step_opnd::FUEL;
use x86::tv_sym::V_GPR;
use x86::tv_term::*;
use x86::tv_zext::zext8_x;

#[test]
fn a_caller_must_extend() {
    let mut a = Arena { ns: Vec::new() };
    let v = intern(&mut a, Node::Var(V_GPR + 7));
    let byte = low(&mut a, 1, v);
    let word = low(&mut a, 2, v);
    let one = konst(&mut a, 1);
    let open = bin_c(&mut a, Op::And, v, 0xffff_ffff_0000_00ff, FUEL);
    let none: Vec<Fact> = Vec::new();
    // MOVZX, a constant, a comparison's result
    assert!(zext8_x(&mut a, &none, byte));
    assert!(zext8_x(&mut a, &none, one));
    let eq = bin_c(&mut a, Op::Eq, v, 3, FUEL);
    assert!(zext8_x(&mut a, &none, eq));
    // a register nobody extended, and one extended to 16 bits only
    assert!(!zext8_x(&mut a, &none, v));
    assert!(!zext8_x(&mut a, &none, word));
    // the callee's own argument passed on, by the fact at its entry
    let l = low(&mut a, 4, v);
    let t = bin_c(&mut a, Op::Lt, l, 2, FUEL);
    let entry = vec![Fact { t, v: 1 }];
    assert!(zext8_x(&mut a, &entry, v));
    println!("bits 32 to 63 are open, and may be: {}", zext8_x(&mut a, &none, open));
}

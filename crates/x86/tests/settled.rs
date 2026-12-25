//! `ef_same::settled`: what the machine has compared as a choice, `s - (c ^ (c & -(s < c)))`, is written without the choice once `s < c` is known.
use x86::ef_same::settled;
use x86::tv_term::{Fact, bin, intern, konst, Arena, Node, Op};

fn choice(less: u64) -> (Arena, usize, usize, usize, Vec<Fact>) {
    let mut a = Arena { ns: vec![] };
    let (c, x, y) = (intern(&mut a, Node::Var(4)), intern(&mut a, Node::Var(5)), intern(&mut a, Node::Var(6)));
    let zero = konst(&mut a, 0);
    let s = bin(&mut a, Op::Add, x, y, 8);
    let l = bin(&mut a, Op::Lt, s, c, 8);
    let m = bin(&mut a, Op::Sub, zero, l, 8);
    let m = bin(&mut a, Op::And, c, m, 8);
    let m = bin(&mut a, Op::Xor, c, m, 8);
    let i = bin(&mut a, Op::Sub, s, m, 8);
    let t = bin(&mut a, Op::Lt, i, c, 8);
    let zero = konst(&mut a, 0);
    let (n, w) = (bin(&mut a, Op::Eq, l, zero, 8), bin(&mut a, Op::Eq, t, zero, 8));
    let fs = settled(&mut a, vec![Fact { t: w, v: 1 }, Fact { t, v: 0 }, Fact { t: n, v: 1 - less }, Fact { t: l, v: less }], 2);
    (a, s, c, l, fs)
}

#[test]
fn a_choice_that_is_settled() {
    // `s < c`: the choice is `s`, and the older fact says that it is not less
    let (_, _, _, l, fs) = choice(1);
    assert!(fs.iter().any(|f| f.t == l && f.v == 0), "{:?}", fs.iter().map(|f| (f.t, f.v)).collect::<Vec<_>>());
    // `s >= c`: the choice is `s - c`
    let (mut a, s, c, _, fs) = choice(0);
    let d = bin(&mut a, Op::Sub, s, c, 8);
    let t = bin(&mut a, Op::Lt, d, c, 8);
    assert!(fs.iter().any(|f| f.t == t && f.v == 0));
}

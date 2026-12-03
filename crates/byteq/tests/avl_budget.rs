//! The budgeted avl twins (FD-7) build, query and free a tree like the ghost-cost fns. In plain Rust the budget is
//! erased, so a test passes `Tracked::assume_new()` (tests are sanity checks and carry no claim, rule 10).
use byteq::avl::*;
use vstd::prelude::*;

#[test]
fn budgeted_twins_agree_with_the_old_fns() {
    let mut t: Tree<u64> = None;
    for k in 0..100u64 {
        let (l, r) = split_b(t, k, Tracked::assume_new());
        t = join_b(l, k, k * 10, r, Tracked::assume_new());
    }
    let (old, _) = get_le(&t, 41);
    let new = get_le_b(&t, 41, Tracked::assume_new());
    assert_eq!(new.map(|(k, v)| (k, *v)), old.map(|(k, v)| (k, *v)));
    assert_eq!(first_b(&t, Tracked::assume_new()).map(|(k, v)| (k, *v)), Some((0, 0)));
    let (t2, m, v) = pop_min_b(t, Tracked::assume_new());
    assert_eq!((m, v), (0, 0));
    t = join2_b(None, t2, Tracked::assume_new());
    let n = pop_some_b(&mut t, 1000, Tracked::assume_new());
    assert!(n > 0);
    free_b(t, Tracked::assume_new());
}

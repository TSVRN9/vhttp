//! A wrong budget marker (review R2): a `tick` nested in a fn `budget` prints as `::budget::tick`, but its parent is a
//! fn, not a module, so it is no marker and pays nothing.

/// A loop paid only by the nested `tick`.
#[inline(never)]
pub fn budget(n: u64) {
    #[inline(never)]
    fn tick(_b: (), _k: u64) {}
    let mut i: u64 = 0;
    while i < n {
        tick((), 1);
        i += 1;
    }
}

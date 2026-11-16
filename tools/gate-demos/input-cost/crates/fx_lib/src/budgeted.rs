//! A budgeted file: each worker takes a `Tracked<&mut Budget>`.
use crate::budget::Budget;
use crate::Tracked;

verus! {

pub fn sum_w(d: &[u8], b: Tracked<&mut Budget>) -> u64 {
    let (mut s, mut i) = (0, 0);
    while i < d.len() {
        b.1.tick();
        s += d[i] as u64;
        i += 1;
    }
    s
}

pub fn reset_w(lines: &mut Vec<Vec<u8>>, b: Tracked<&mut Budget>) {
    b.1.tick();
    let _ = lines;
}

} // verus!

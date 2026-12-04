//! `Arena` sanity checks (rule 10: tests carry no claim): pushes across chunk boundaries read back, and the slot size
//! `arena.rs` states its requested bytes with.
use byteq::arena::*;
use byteq::capvec::{CapVec, Slot};
use vstd::prelude::*;

#[test]
fn pushes_read_back_across_chunks() {
    let mut a = Arena::new();
    let data: Vec<u8> = (0..3000u32).map(|i| (i % 251) as u8).collect();
    a.push_slice_b(&data[..1500], Tracked::assume_new());
    for &b in &data[1500..] {
        a.push_b(b, Tracked::assume_new());
    }
    assert_eq!(a.len(), 3000);
    for i in 0..3000 {
        assert_eq!(a.get(i), data[i]);
    }
    let p = a.piece(1000, 3000);
    assert_eq!(p, &data[1000..1024]);
}

#[test]
fn slot_size_is_what_arena_states() {
    assert!(std::mem::size_of::<Slot<CapVec<u8>>>() <= ARENA_SLOT_BYTES);
}

//! `head` sanity check (rule 10: tests carry no claim): the index element and slot sizes its requested bytes are stated with.
use byteq::capvec::{CapVec, Slot};
use h3::head::{Ix, IX_BYTES};
use h3::qpack::section::CHUNKS_SLOT_BYTES;

#[test]
fn ix_sizes() {
    assert!(std::mem::size_of::<Ix>() <= IX_BYTES);
    assert!(std::mem::size_of::<Slot<CapVec<Ix>>>() <= CHUNKS_SLOT_BYTES);
}

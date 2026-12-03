//! `qpack::section` sanity checks (rule 10: tests carry no claim): the record and slot sizes its requested bytes are
//! stated with.
use byteq::capvec::{CapVec, Slot};
use h3::qpack::section::*;

#[test]
fn record_sizes_are_what_section_states() {
    assert!(std::mem::size_of::<LineRec>() <= LINE_REC_BYTES);
    assert!(std::mem::size_of::<Slot<CapVec<LineRec>>>() <= CHUNKS_SLOT_BYTES);
}

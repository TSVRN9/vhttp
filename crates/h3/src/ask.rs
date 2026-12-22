//! What h3's fns ask of the allocator (row mem-turn-peak): `ask_z` bytes at most for each unit of the Budget they spend.
//! `owed(b, ask_z())`, the bytes asked so far plus `ask_z` for each unit left, never rises over such a fn.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
pub use byteq::budget::{lemma_owed_up, owed};
#[cfg(verus_keep_ghost)]
pub use byteq::capvec::slot_bytes;

verus! {

/// No slot, node or box that a budgeted fn of h3 makes per unit is larger.
pub open spec fn ask_z() -> nat {
    if most() > 1024 {
        most()
    } else {
        1024
    }
}

spec fn or(a: nat, b: nat) -> nat {
    if a > b {
        a
    } else {
        b
    }
}

/// The largest of the sizes the fns name. Verus knows no number for them (a `global size_of` would be an axiom); rustc checks
/// below that each is within 1024, so `ask_z()` is 1024.
pub closed spec fn most() -> nat {
    or(crate::conn::tbl_bytes(), or(slot_bytes::<crate::conn::Output>(), or(slot_bytes::<crate::uni_tok::UniTokEvent>(), or(slot_bytes::<crate::qpack::field_section::FieldLine>(), or(slot_bytes::<crate::qpack::section::LineRec>(), or(slot_bytes::<byteq::capvec::CapVec<crate::qpack::section::LineRec>>(), or(slot_bytes::<crate::head::Ix>(), or(slot_bytes::<byteq::capvec::CapVec<crate::head::Ix>>(), or(byteq::arena::arena_z(), or(byteq::avl::node_bytes::<()>(), vstd::layout::size_of::<(u64, u64)>()))))))))))
}

/// Each size the fns name is within `ask_z`.
pub proof fn lemma_ask_sizes()
    ensures
        crate::conn::tbl_bytes() <= ask_z(),
        slot_bytes::<crate::conn::Output>() <= ask_z(),
        slot_bytes::<crate::uni_tok::UniTokEvent>() <= ask_z(),
        slot_bytes::<crate::qpack::field_section::FieldLine>() <= ask_z(),
        slot_bytes::<crate::qpack::section::LineRec>() <= ask_z(),
        slot_bytes::<byteq::capvec::CapVec<crate::qpack::section::LineRec>>() <= ask_z(),
        slot_bytes::<crate::head::Ix>() <= ask_z(),
        slot_bytes::<byteq::capvec::CapVec<crate::head::Ix>>() <= ask_z(),
        byteq::arena::arena_z() <= ask_z(),
        byteq::avl::node_bytes::<()>() <= ask_z(),
        vstd::layout::size_of::<(u64, u64)>() <= ask_z(),
        slot_bytes::<u8>() == 1,
        slot_bytes::<u64>() == 8,
{
    byteq::capvec::lemma_slot_bytes();
}

} // verus!

const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<crate::conn::Output>>() <= 1024);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<crate::uni_tok::UniTokEvent>>() <= 1024);
const _: () = assert!(core::mem::size_of::<crate::qpack::field_section::FieldLine>() <= 1024);
const _: () = assert!(core::mem::size_of::<crate::qpack::section::LineRec>() <= 1024);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<byteq::capvec::CapVec<crate::qpack::section::LineRec>>>() <= 1024);
const _: () = assert!(core::mem::size_of::<crate::head::Ix>() <= 1024);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<byteq::capvec::CapVec<crate::head::Ix>>>() <= 1024);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<byteq::capvec::CapVec<u8>>>() <= 1024);
const _: () = assert!(core::mem::size_of::<byteq::avl::Node<()>>() <= 1024);
const _: () = assert!(core::mem::size_of::<(u64, u64)>() <= 1024);

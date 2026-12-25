//! What quic's fns ask of the allocator (row mem-turn-peak): `ask_z` bytes at most for each unit of the Budget they spend.
//! `owed(b, ask_z())`, the bytes asked so far plus `ask_z` for each unit left, never rises over such a fn.
use byteq::capvec::{CapVec, Slot};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
pub use byteq::budget::{lemma_owed_up, owed};
#[cfg(verus_keep_ghost)]
pub use byteq::avl::node_bytes;
#[cfg(verus_keep_ghost)]
pub use byteq::capvec::slot_bytes;

verus! {

/// No slot, node or box that a budgeted fn of quic makes per unit is larger.
pub open spec fn ask_z() -> nat {
    if most() > 256 {
        most()
    } else {
        256
    }
}

/// A copy of a connection ID, at its length (`exact_copy`, `slice_to_vec`).
pub open spec fn m_cid() -> nat {
    20
}

/// A Version Negotiation answer: the two IDs copied from the header, each of at most 255 bytes, and the packet of 11 bytes
/// and both.
pub open spec fn m_vn() -> nat {
    11 + 4 * 255
}

spec fn or(a: nat, b: nat) -> nat {
    if a > b {
        a
    } else {
        b
    }
}

/// The largest of the sizes the fns name. Verus knows no number for them (a `global size_of` would be an axiom); rustc checks
/// below that each is within 256, so `ask_z()` is 256.
pub closed spec fn most() -> nat {
    or(node_bytes::<CapVec<u8>>(), or(node_bytes::<u64>(), or(slot_bytes::<(u64, CapVec<u8>)>(), slot_bytes::<CapVec<u8>>())))
}

/// Each size the fns name is within `ask_z`.
pub proof fn lemma_ask_sizes()
    ensures
        node_bytes::<CapVec<u8>>() <= ask_z(),
        node_bytes::<u64>() <= ask_z(),
        slot_bytes::<(u64, CapVec<u8>)>() <= ask_z(),
        slot_bytes::<CapVec<u8>>() <= ask_z(),
        slot_bytes::<u8>() == 1,
        slot_bytes::<u64>() == 8,
{
    byteq::capvec::lemma_slot_bytes();
}

} // verus!

const _: () = assert!(core::mem::size_of::<byteq::avl::Node<byteq::capvec::CapVec<u8>>>() <= 256);
const _: () = assert!(core::mem::size_of::<byteq::avl::Node<u64>>() <= 256);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<(u64, byteq::capvec::CapVec<u8>)>>() <= 256);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<byteq::capvec::CapVec<u8>>>() <= 256);
const _: () = assert!(crate::codes::MAX_CID_LEN == 20);

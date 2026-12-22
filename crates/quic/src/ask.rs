//! What quic's fns ask of the allocator (row mem-turn-peak): `ask_z` bytes at most for each unit of the Budget they spend.
//! `owed(b, ask_z())`, the bytes asked so far plus `ask_z` for each unit left, never rises over such a fn.
use byteq::capvec::{CapVec, Slot};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
pub use byteq::budget::{lemma_owed, lemma_owed_k, lemma_owed_up, owed};
#[cfg(verus_keep_ghost)]
pub use byteq::avl::node_bytes;
#[cfg(verus_keep_ghost)]
pub use byteq::capvec::slot_bytes;

verus! {

/// No slot, node or box that a budgeted fn of quic makes per unit is larger.
pub open spec fn ask_z() -> nat {
    256
}

type FragNode = byteq::avl::Node<CapVec<u8>>;

global size_of FragNode == 64;

type RangeNode = byteq::avl::Node<u64>;

global size_of RangeNode == 40;

type PieceSlot = Slot<(u64, CapVec<u8>)>;

global size_of PieceSlot == 40;

type BytesSlot = Slot<CapVec<u8>>;

global size_of BytesSlot == 32;

/// Each size the fns name, within `ask_z` (rustc checks the `global`s).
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

//! What one call of `H3Api` may ask of the allocator, in bytes (row mem-turn-peak). `m_h3_x(n)` is the
//! cap of `x` on `n` bytes, and the clause a fn that takes a `Budget` proves is one of
//! - K1 `final(b).asked() <= old(b).asked()`,
//! - K2 `sized() ==> final(b).asked() <= old(b).asked() + m`,
//! - K3 `sized() ==> final(b).asked() <= old(b).asked() + m(n)`.
//!
//! Verus knows no number for the size of a type, and a `global size_of` would be an axiom. `sized()` says the numbers used here,
//! and rustc checks each at the end of this file. A size that a proof lacks is added in three places: `sized`, `lemma_sized`
//! and the assertions.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use byteq::avl::node_bytes;
#[cfg(verus_keep_ghost)]
use byteq::capvec::slot_bytes;
use byteq::avl::x_node_bytes;
use byteq::capvec::{x_slot_bytes, CapVec};

verus! {

/// The sizes rustc gives h3's types, each checked below.
pub closed spec fn sized() -> bool {
    &&& slot_bytes::<crate::conn::Output>() <= 296
    &&& slot_bytes::<crate::qpack::field_section::FieldLine>() <= 48
    &&& slot_bytes::<crate::uni_tok::UniTokEvent>() <= 16
    &&& node_bytes::<()>() <= 32
    &&& slot_bytes::<CapVec<u8>>() <= 32
    &&& slot_bytes::<crate::qpack::section::LineRec>() <= 20
    &&& slot_bytes::<CapVec<crate::qpack::section::LineRec>>() <= 32
    &&& slot_bytes::<crate::head::Ix>() <= 2
    &&& slot_bytes::<CapVec<crate::head::Ix>>() <= 32
    &&& crate::conn::tbl_bytes() <= 40
    &&& vstd::layout::size_of::<(u64, u64)>() <= 16
}

/// `sized()` holds: the compiler is asked for each size, and the process does not start without it (`shell::host::program`). The
/// `const` assertions below say the same at build time, so no build of the server ever takes the other way.
pub fn sizes_ok() -> (r: bool)
    ensures
        r ==> sized(),
{
    x_slot_bytes::<crate::conn::Output>() <= 296
        && x_slot_bytes::<crate::qpack::field_section::FieldLine>() <= 48
        && x_slot_bytes::<crate::uni_tok::UniTokEvent>() <= 16
        && x_node_bytes::<()>() <= 32
        && x_slot_bytes::<CapVec<u8>>() <= 32
        && x_slot_bytes::<crate::qpack::section::LineRec>() <= 20
        && x_slot_bytes::<CapVec<crate::qpack::section::LineRec>>() <= 32
        && x_slot_bytes::<crate::head::Ix>() <= 2
        && x_slot_bytes::<CapVec<crate::head::Ix>>() <= 32
        && crate::conn::x_tbl_bytes() <= 40
        && core::mem::size_of::<(u64, u64)>() <= 16
}

pub proof fn lemma_sized()
    requires
        sized(),
    ensures
        slot_bytes::<crate::conn::Output>() <= 296,
        slot_bytes::<crate::qpack::field_section::FieldLine>() <= 48,
        slot_bytes::<crate::uni_tok::UniTokEvent>() <= 16,
        node_bytes::<()>() <= 32,
        slot_bytes::<CapVec<u8>>() <= 32,
        slot_bytes::<crate::qpack::section::LineRec>() <= 20,
        slot_bytes::<CapVec<crate::qpack::section::LineRec>>() <= 32,
        slot_bytes::<crate::head::Ix>() <= 2,
        slot_bytes::<CapVec<crate::head::Ix>>() <= 32,
        crate::conn::tbl_bytes() <= 40,
        vstd::layout::size_of::<(u64, u64)>() <= 16,
        slot_bytes::<u8>() == 1,
        slot_bytes::<u64>() == 8,
{
    byteq::capvec::lemma_slot_bytes();
}

/// `new`.
pub open spec fn m_h3_new() -> nat {
    0x1000
}

/// `start`: the control and QPACK streams' first bytes.
pub open spec fn m_h3_start() -> nat {
    0x1000
}

/// `shutdown`: a GOAWAY.
pub open spec fn m_h3_shutdown() -> nat {
    0x1000
}

/// `drain_step`, `on_stream_reset`, `on_stop_sending`: a list of `MAX_OUTS` outputs and a table entry.
pub open spec fn m_h3_small() -> nat {
    0x2000
}

/// `on_stream_data` on `n` bytes. The constant holds a head and its trailers, each section at most `MAX_FIELD_SECTION_SIZE`
/// (measured: 77,928 at most); the slope the bytes passed on and a unidirectional stream's list, one slot for 2 bytes.
pub open spec fn m_h3_data(n: nat) -> nat {
    0x2_8000 + 16 * n
}

/// `send_response`, `n` the size of its field section (RFC 9114 section 4.2.2: names, values and 32 for each line) and its body.
pub open spec fn m_h3_respond(n: nat) -> nat {
    0x1_8000 + 4 * n
}

/// `send_body` on `n` bytes.
pub open spec fn m_h3_body(n: nat) -> nat {
    0x4000 + 4 * n
}

} // verus!

const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<crate::conn::Output>>() <= 296);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<crate::qpack::field_section::FieldLine>>() <= 48);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<crate::uni_tok::UniTokEvent>>() <= 16);
const _: () = assert!(core::mem::size_of::<byteq::avl::Node<()>>() <= 32);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<byteq::capvec::CapVec<u8>>>() <= 32);
const _: () = assert!(core::mem::size_of::<crate::qpack::section::LineRec>() <= 20);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<byteq::capvec::CapVec<crate::qpack::section::LineRec>>>() <= 32);
const _: () = assert!(core::mem::size_of::<crate::head::Ix>() <= 2);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<byteq::capvec::CapVec<crate::head::Ix>>>() <= 32);
const _: () = assert!(core::mem::size_of::<(u64, u64)>() <= 16);
// `tbl_bytes()`'s two nodes: at the end of conn/mod.rs, where their types are named.

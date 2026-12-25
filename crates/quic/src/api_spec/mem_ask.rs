//! What one call of `ConnApi` (`m_c_*`) and of `H3ServerApi` (`m_h3s_*`) may ask of the allocator, in bytes (row
//! mem-turn-peak; docs/areas/cl-mem0.md). The clauses and `sized()` are those of `h3::api_spec::mem_ask`.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use byteq::avl::node_bytes;
#[cfg(verus_keep_ghost)]
use byteq::capvec::{slot_bytes, CapVec};
#[cfg(verus_keep_ghost)]
use h3::api_spec::mem_ask::*;

verus! {

/// The sizes rustc gives quic's types, each checked below, and h3's.
pub closed spec fn sized() -> bool {
    &&& h3::api_spec::mem_ask::sized()
    &&& slot_bytes::<crate::frame::Frame>() <= 88
    &&& slot_bytes::<crate::datagram::PlainPacket>() <= 112
    &&& slot_bytes::<crate::recv_stream::StreamEvent>() <= 40
    &&& slot_bytes::<crate::route::CidUpdate>() <= 32
    &&& slot_bytes::<crate::h3s_event::AppEvent>() <= 296
    &&& slot_bytes::<(u64, CapVec<u8>)>() <= 40
    &&& slot_bytes::<CapVec<u8>>() <= 32
    &&& slot_bytes::<(u64, u64)>() <= 16
    &&& node_bytes::<CapVec<u8>>() <= 64
    &&& node_bytes::<u64>() <= 40
    &&& node_bytes::<crate::sent::SentRecord>() <= 104
    &&& slot_bytes::<crate::h3s_glue::PEntry>() <= 48
    &&& node_bytes::<Box<h3::head::SecRequest>>() <= 40
}

pub proof fn lemma_sized()
    requires
        sized(),
    ensures
        h3::api_spec::mem_ask::sized(),
        slot_bytes::<crate::frame::Frame>() <= 88,
        slot_bytes::<crate::datagram::PlainPacket>() <= 112,
        slot_bytes::<crate::recv_stream::StreamEvent>() <= 40,
        slot_bytes::<crate::route::CidUpdate>() <= 32,
        slot_bytes::<crate::h3s_event::AppEvent>() <= 296,
        slot_bytes::<(u64, CapVec<u8>)>() <= 40,
        slot_bytes::<CapVec<u8>>() <= 32,
        slot_bytes::<(u64, u64)>() <= 16,
        node_bytes::<CapVec<u8>>() <= 64,
        node_bytes::<u64>() <= 40,
        node_bytes::<crate::sent::SentRecord>() <= 104,
        slot_bytes::<crate::h3s_glue::PEntry>() <= 48,
        node_bytes::<Box<h3::head::SecRequest>>() <= 40,
        slot_bytes::<u8>() == 1,
        slot_bytes::<u64>() == 8,
{
    byteq::capvec::lemma_slot_bytes();
}

/// h3's clauses hold under quic's `sized()`.
pub proof fn lemma_asks()
    ensures
        sized() ==> h3::api_spec::mem_ask::sized(),
{
}

/// A list of `c` application events.
pub proof fn lemma_app_list(c: nat)
    ensures
        sized() ==> c * slot_bytes::<crate::h3s_event::AppEvent>() <= 296 * c,
{
    if sized() {
        let s = slot_bytes::<crate::h3s_event::AppEvent>();
        assert(c * s <= 296 * c) by (nonlinear_arith)
            requires
                s <= 296,
        ;
    }
}

/// One step more of a loop whose step asks for `m`, and a loop of at most `n` steps.
pub proof fn lemma_asks_step(k: nat, m: nat, n: nat)
    ensures
        (k + 1) * m == k * m + m,
        k <= n ==> k * m <= n * m,
{
    assert((k + 1) * m == k * m + m) by (nonlinear_arith);
    if k <= n {
        assert(k * m <= n * m) by (nonlinear_arith)
            requires
                k <= n,
        ;
    }
}

/// The box of a request head held for the application (`size_of::<SecRequest>()`, checked by rustc below).
pub const HELD_BOX: usize = 512;

// ---- opening a datagram ----

/// Opening a datagram of `d` bytes: the copies of its bytes, one packet slot for 21 bytes, one frame slot for a byte (twice
/// while the list is short), and the keys of an update. 173 for a byte by the code.
pub open spec fn m_open(d: nat) -> nat {
    0x4000 + 0x100 * d
}

// ---- ConnApi ----

/// What processing one unit of `plains_load` asks at most. The dearest frame is a STREAM or CRYPTO frame of one byte apart from
/// the rest: two pages, their vector and two nodes, 2,720 for a load of 2, so 1,360 for one.
pub open spec fn m_c_load() -> nat {
    0xA00
}

/// Every record acknowledged or lost at once: `MAX_RECORDS` = 1024 of at most 16 frames, 512 for each.
pub open spec fn m_c_records() -> nat {
    0x80_0000
}

/// `accept` on a first datagram of `d` bytes: the connection made. It processes nothing (`ConnApi::accept`): the datagram goes to
/// `on_datagram`, which `m_h3s_accept` counts too.
pub open spec fn m_c_accept(d: nat) -> nat {
    0x8_0000 + 4 * d
}

/// `on_datagram` on packets of load `l`: the streams they open, the records they acknowledge, and `m_c_load` for each unit.
pub open spec fn m_c_datagram(l: nat) -> nat {
    0x4_0000 + m_c_records() + m_c_load() * l
}

/// `on_timeout`.
pub open spec fn m_c_timeout() -> nat {
    0x4_0000 + m_c_records()
}

/// `poll_transmit`: one datagram of at most `MAX_DATAGRAM` bytes.
pub open spec fn m_c_transmit() -> nat {
    0x8000
}

/// `crypto_read` of at most `n` bytes.
pub open spec fn m_c_crypto_read(n: nat) -> nat {
    0x2000 + 4 * n
}

/// `crypto_write` and `stream_write` of `n` bytes: pages of 256 and their vector.
pub open spec fn m_c_write(n: nat) -> nat {
    0x2000 + 4 * n
}

/// `on_peer_params`.
pub open spec fn m_c_params() -> nat {
    0x1_0000
}

/// `on_handshake_complete`.
pub open spec fn m_c_complete() -> nat {
    0x4_0000
}

/// `close` with `n` bytes of reason, and `on_tls_alert` (`n` = 0).
pub open spec fn m_c_close(n: nat) -> nat {
    0x2000 + 2 * n
}

/// `poll_stream_events`: two lists of at most `EV_CAP` = 336 events of 40.
pub open spec fn m_c_events() -> nat {
    0x1_0000
}

/// `poll_cid_updates`.
pub open spec fn m_c_cids() -> nat {
    0x1000
}

/// `backlog_step`: at most `B_PUMP` = 4096 bytes delivered, or one step of a discard.
pub open spec fn m_c_backlog() -> nat {
    0x10_0000
}

/// `stream_reset`, `stream_release`, `stream_stop_sending`, `crypto_drop`, `on_reset_candidate`, `retire`.
pub open spec fn m_c_small() -> nat {
    0x800
}

// ---- H3ServerApi ----

/// `flush`: each of at most `H3S_PENDING_CAP` = 104 pieces written, `H3S_PENDING_BYTES` = 1 MiB in all.
pub open spec fn m_h3s_flush() -> nat {
    104 * (m_c_write(0) + 4 * m_c_small()) + 4 * 0x10_0000 + 0x1000
}

/// One of h3's outputs applied: a close at most.
pub open spec fn m_h3s_out() -> nat {
    m_c_close(0)
}

/// One call's outputs applied, at most `MAX_OUTS` = 6.
pub open spec fn m_h3s_outs() -> nat {
    6 * m_h3s_out()
}

/// One held stream event of load `l` (a byte of its data, and 1) fed to h3 and its outputs applied.
pub open spec fn m_h3s_fed(l: nat) -> nat {
    m_h3_data(l) + m_h3s_outs()
}

/// One of the held stream events fed to h3, its outputs applied (at most `MAX_OUTS` = 6) and its stream released, 16 for a byte of
/// its data apart.
pub open spec fn m_h3s_event() -> nat {
    m_h3_data(0) + m_h3s_outs() + m_c_small()
}

/// `poll_feed`: the events polled, at most 336 with 1 MiB of data, their application events, and each fed.
pub open spec fn m_h3s_feed() -> nat {
    m_c_events() + 7 * 336 * 296 + 336 * m_h3s_event() + 17 * 0x10_0000
}

/// `pump`: h3 started; the events polled, at most 336 with 1 MiB of data (`EV_DATA_CAP`); a list of 7 * 336 `AppEvent`s of 296;
/// a close; the flush.
pub open spec fn m_h3s_pump() -> nat {
    m_h3_start() + 4 * m_c_write(0) + m_c_events() + 7 * 336 * 296 + 336 * m_h3s_event() + 20 * 0x10_0000 + m_c_close(0) + m_h3s_flush()
}

/// `accept` on a first datagram of `d` bytes: opened, the connection made and the datagram processed, h3 and its queue made.
pub open spec fn m_h3s_accept(d: nat) -> nat {
    m_open(d) + m_c_accept(d) + m_c_datagram(d) + m_h3_new() + 0x4000
}

/// `receive`, `refeed`, `receive_kp`, `refeed_kp` on `d` bytes: opened and processed, no pump.
pub open spec fn m_h3s_receive(d: nat) -> nat {
    m_open(d) + m_c_datagram(d)
}

/// `on_datagram` on packets of load `l`: processed, then a pump.
pub open spec fn m_h3s_datagram(l: nat) -> nat {
    m_c_datagram(l) + m_h3s_pump()
}

/// `on_timeout`: the timers, then a pump.
pub open spec fn m_h3s_timeout() -> nat {
    m_c_timeout() + m_h3s_pump()
}

/// `transmit`.
pub open spec fn m_h3s_transmit() -> nat {
    m_c_transmit()
}

/// `send_response`, `n` the bytes of its names, values and body.
pub open spec fn m_h3s_respond(n: nat) -> nat {
    m_h3_respond(n) + 2 * m_c_small() + m_h3s_flush() + 0x1000
}

/// `send_body` on `n` bytes.
pub open spec fn m_h3s_body(n: nat) -> nat {
    m_h3_body(n) + 2 * m_c_small() + m_h3s_flush() + 0x1000
}

/// `shutdown`.
pub open spec fn m_h3s_shutdown() -> nat {
    m_h3_shutdown() + 2 * m_c_write(0) + m_h3s_flush() + 0x1000
}

/// `crypto_read` of at most `n` bytes: the bytes returned and the read.
pub open spec fn m_h3s_crypto_read(n: nat) -> nat {
    n + m_c_crypto_read(n)
}

/// `crypto_write` of `n` bytes.
pub open spec fn m_h3s_crypto_write(n: nat) -> nat {
    m_c_write(n)
}

/// `on_peer_params`.
pub open spec fn m_h3s_params() -> nat {
    m_c_params()
}

/// `on_handshake_complete`.
pub open spec fn m_h3s_complete() -> nat {
    m_c_complete()
}

/// `close` with `n` bytes of reason, and `on_tls_alert` (`n` = 0).
pub open spec fn m_h3s_close(n: nat) -> nat {
    m_c_close(n)
}

/// `poll_cid_updates`.
pub open spec fn m_h3s_cids() -> nat {
    m_c_cids()
}

/// `backlog_step`.
pub open spec fn m_h3s_backlog() -> nat {
    m_c_backlog()
}

/// `on_reset_candidate`, `discard_closed`, `crypto_drop`, `drain_h3`.
pub open spec fn m_h3s_small() -> nat {
    m_h3_small() + m_c_small()
}

} // verus!

const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<crate::frame::Frame>>() <= 88);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<crate::datagram::PlainPacket>>() <= 112);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<crate::recv_stream::StreamEvent>>() <= 40);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<crate::route::CidUpdate>>() <= 32);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<crate::h3s_event::AppEvent>>() <= 296);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<(u64, byteq::capvec::CapVec<u8>)>>() <= 40);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<byteq::capvec::CapVec<u8>>>() <= 32);
const _: () = assert!(core::mem::size_of::<<(u64, u64) as byteq::capvec::Elem>::S>() <= 16);
const _: () = assert!(core::mem::size_of::<byteq::avl::Node<byteq::capvec::CapVec<u8>>>() <= 64);
const _: () = assert!(core::mem::size_of::<byteq::avl::Node<u64>>() <= 40);
const _: () = assert!(core::mem::size_of::<byteq::avl::Node<crate::sent::SentRecord>>() <= 104);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<crate::h3s_glue::PEntry>>() <= 48);
const _: () = assert!(core::mem::size_of::<byteq::avl::Node<Box<h3::head::SecRequest>>>() <= 40);
const _: () = assert!(core::mem::size_of::<h3::head::SecRequest>() <= HELD_BOX);

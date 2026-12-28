//! What one call of `ConnApi` (`m_c_*`) and of `H3ServerApi` (`m_h3s_*`) may ask of the allocator, in bytes
//! (the Budget's meter). The clauses and `sized()` are those of `h3::api_spec::mem_ask`.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use byteq::avl::node_bytes;
#[cfg(verus_keep_ghost)]
use byteq::capvec::slot_bytes;
use byteq::avl::x_node_bytes;
use byteq::capvec::{x_slot_bytes, CapVec};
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
    &&& slot_bytes::<[u8; 16]>() <= 16
    &&& node_bytes::<CapVec<u8>>() <= 64
    &&& node_bytes::<u64>() <= 40
    &&& node_bytes::<()>() <= 32
    &&& crate::streams::entry_node() <= 640
    &&& slot_bytes::<crate::sent::RecFrame>() <= 32
    &&& slot_bytes::<crate::recovery::state::Batch>() <= 152
    &&& node_bytes::<crate::sent::SentRecord>() <= 104
    &&& crate::route::table::nodes_sized()
    &&& slot_bytes::<crate::h3s_glue::PEntry>() <= 48
    &&& node_bytes::<Box<h3::head::SecRequest>>() <= 40
}

/// `sized()` holds: the compiler is asked for each size, and the process does not start without it (`shell::host::program`). The
/// `const` assertions below say the same at build time, so no build of the server ever takes the other way.
pub fn sizes_ok() -> (r: bool)
    ensures
        r ==> sized(),
{
    h3::api_spec::mem_ask::sizes_ok()
        && x_slot_bytes::<crate::frame::Frame>() <= 88
        && x_slot_bytes::<crate::datagram::PlainPacket>() <= 112
        && x_slot_bytes::<crate::recv_stream::StreamEvent>() <= 40
        && x_slot_bytes::<crate::route::CidUpdate>() <= 32
        && x_slot_bytes::<crate::h3s_event::AppEvent>() <= 296
        && x_slot_bytes::<(u64, CapVec<u8>)>() <= 40
        && x_slot_bytes::<CapVec<u8>>() <= 32
        && x_slot_bytes::<(u64, u64)>() <= 16
        && x_slot_bytes::<[u8; 16]>() <= 16
        && x_node_bytes::<CapVec<u8>>() <= 64
        && x_node_bytes::<u64>() <= 40
        && x_node_bytes::<()>() <= 32
        && crate::streams::x_entry_node() <= 640
        && x_slot_bytes::<crate::sent::RecFrame>() <= 32
        && x_slot_bytes::<crate::recovery::state::Batch>() <= 152
        && x_node_bytes::<crate::sent::SentRecord>() <= 104
        && crate::route::table::x_nodes_sized()
        && x_slot_bytes::<crate::h3s_glue::PEntry>() <= 48
        && x_node_bytes::<Box<h3::head::SecRequest>>() <= 40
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
        slot_bytes::<[u8; 16]>() <= 16,
        node_bytes::<CapVec<u8>>() <= 64,
        node_bytes::<u64>() <= 40,
        node_bytes::<()>() <= 32,
        crate::streams::entry_node() <= 640,
        slot_bytes::<crate::sent::RecFrame>() <= 32,
        slot_bytes::<crate::recovery::state::Batch>() <= 152,
        node_bytes::<crate::sent::SentRecord>() <= 104,
        crate::route::table::nodes_sized(),
        slot_bytes::<crate::h3s_glue::PEntry>() <= 48,
        node_bytes::<Box<h3::head::SecRequest>>() <= 40,
        slot_bytes::<u8>() == 1,
        slot_bytes::<u64>() == 8,
{
    byteq::capvec::lemma_slot_bytes();
}

/// What one push asks at most on a list of frames grown by doubling from 4 slots: `n` pushes ask for 4 + 8 + .. slots, under 4 `n`.
pub open spec fn frame_push() -> nat {
    slot_bytes::<crate::frame::Frame>() * 4
}

/// The scratch buffer that a control frame of at most 25 bytes is measured in, grown by doubling: 8 + 16 + 32.
pub open spec fn ctl_scratch() -> nat {
    64
}

// ---- a datagram sent: at most `MAX_DATAGRAM` = 1200 bytes, 3 packets, 16 frames in each ----

/// Packets, or one, serialized to learn their length, each in a buffer grown by doubling from 8 bytes: under 4 for a byte and
/// 24 for a packet, 1200 bytes in all.
pub open spec fn measure() -> nat {
    0x1400
}

/// The buffer that `n` bytes are serialized into to learn their length, grown from nothing: each growth asks for at least twice the
/// last, so the last is under `2 n` (or 8) and those before it under that.
pub open spec fn scratch(n: nat) -> nat {
    4 * n + 8
}

/// `try_place`: a frame of at most 58 bytes (NEW_CONNECTION_ID) measured and pushed.
pub open spec fn place() -> nat {
    scratch(58) + frame_push()
}

/// The ranges of an ACK: a slot for each run of the record, at most `MAX_ACK_RANGES` = 32.
pub open spec fn ack_list() -> nat {
    32 * slot_bytes::<(u64, u64)>()
}

/// `ping_start`: an ACK, measured and pushed, and a PING.
pub open spec fn start() -> nat {
    ack_list() + scratch(crate::ack_track::FULL_ACK_LEN as nat) + frame_push() + scratch(1) + frame_push()
}

/// The frames of a path's datagram: `MAX_RESPONSES` = 4 PATH_RESPONSEs and a PATH_CHALLENGE.
pub open spec fn path_list() -> nat {
    5 * slot_bytes::<crate::frame::Frame>()
}

/// The number spaces a close goes out in: one byte each, 8 at the first push.
pub open spec fn spaces_list() -> nat {
    8
}

/// One packet of a close: the reason, a list for its one frame, and `make_packet`.
pub open spec fn close_one() -> nat {
    64 + frame_push() + 2 * crate::ask::m_cid() + measure()
}

/// The list of a datagram's packets: 4 slots at its first push, and no more for 3 packets.
pub open spec fn packet_list() -> nat {
    512
}

/// What `frames_b` asks for the frames of a packet of space `k`: `start`, then the control and stream frames of 1-RTT, or CRYPTO.
pub open spec fn m_frames(k: crate::payload::PacketKind) -> nat {
    if k is OneRtt {
        20_000
    } else {
        5_100
    }
}

/// A packet built and put in its datagram, the datagram so far measured.
pub open spec fn m_packet(k: crate::payload::PacketKind) -> nat {
    m_frames(k) + 0x4000
}

/// A record of a packet sent: measured, a node, and a descriptor for each frame.
pub open spec fn m_record() -> nat {
    0x1800
}

/// A PATH_CHALLENGE or PATH_RESPONSE datagram: 5 frames, the ID, the packet's list; measured to pad it; recorded; measured.
pub open spec fn m_path() -> nat {
    0x4800
}

/// A CONNECTION_CLOSE datagram: the reason of at most 64 bytes three times, the spaces, at most 2 packets of a frame, each
/// measured, their list, and the datagram measured twice.
pub open spec fn m_closing() -> nat {
    0x6000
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

/// The list of the frames of a payload of `n` bytes, 88 a slot: one slot for each byte, and above `FEW_FRAMES` = 16 also the
/// first list of 16 and the one its frames pass through (`payload::more_room`).
pub open spec fn m_frame_list(n: nat) -> nat {
    if n <= 16 {
        88 * n
    } else {
        88 * (n + 32)
    }
}

/// The buffers of the frames themselves, `n` the bytes they were read from: an ACK range takes 2 bytes at least and asks for
/// 16; data, a connection ID and a reason are copied.
pub open spec fn m_frame_bufs(n: nat) -> nat {
    8 * n
}

/// `parse_payload` on `n` bytes.
pub open spec fn m_payload(n: nat) -> nat {
    m_frame_list(n) + m_frame_bufs(n)
}

/// `open_ct` on a packet of `n` bytes (its signature is pinned by ct-check, so the caller asks): the copy header protection is
/// removed from (`hp::remove_hp`), and in `crypto::gcm_sel` the shifted ciphertext, its decryption and the plaintext kept.
pub open spec fn m_open_ct(n: nat) -> nat {
    4 * n
}

/// `open_sel_ct`: `select_ct`'s own copy too.
pub open spec fn m_open_sel(n: nat) -> nat {
    5 * n
}

/// One packet of `n` bytes opened after its header. With the header's fields it is within `240 * n`, since a packet that is
/// opened has 21 bytes.
pub open spec fn m_open_pkt(n: nat) -> nat {
    m_open_sel(n) + m_payload(n)
}

/// Opening a datagram of `d` bytes: the copies of its bytes, one packet slot for 21 bytes, one frame slot for a byte (twice
/// while the list is short), and the keys of an update. 173 for a byte by the code.
pub open spec fn m_open(d: nat) -> nat {
    0x4000 + 0x100 * d
}

/// A datagram's packet list of `c` slots.
pub proof fn lemma_packet_slots(c: nat)
    ensures
        sized() ==> c * slot_bytes::<crate::datagram::PlainPacket>() <= 112 * c,
{
    if sized() {
        assert(c * slot_bytes::<crate::datagram::PlainPacket>() <= 112 * c) by (nonlinear_arith)
            requires
                slot_bytes::<crate::datagram::PlainPacket>() <= 112,
        ;
    }
}

// ---- the route table and the admission ----

/// The Version Negotiation packet of `RouteApi::lookup`, 11 bytes and its two IDs, and the copies of the IDs, each of at most
/// 255; a lookup with another result asks for nothing.
pub open spec fn m_vn() -> nat {
    0x1000
}

/// `AdmissionApi::decide`: the token's copy of the original DCID and the MAC's input.
pub open spec fn m_decide() -> nat {
    0x1000
}

/// `AdmissionApi::retry`: the MAC's input, the pseudo-packet and its tag; the packet's own buffer is the caller's.
pub open spec fn m_retry() -> nat {
    0x4000
}

// ---- what arrives out of order, and the seal ----

/// `Frags::insert` of `n` bytes: the list of the runs it merges (40 a run, at most (n + 9) / 2 of them), the bytes written anew
/// (at most 4 * 128 more than `n`), and a slot and a node for each chunk of 256.
pub open spec fn m_frags(n: nat) -> nat {
    22 * n + 0x500
}

/// A list of `c` runs.
pub proof fn lemma_run_slots(c: nat)
    ensures
        sized() ==> c * slot_bytes::<(u64, CapVec<u8>)>() <= 40 * c,
{
    if sized() {
        assert(c * slot_bytes::<(u64, CapVec<u8>)>() <= 40 * c) by (nonlinear_arith)
            requires
                slot_bytes::<(u64, CapVec<u8>)>() <= 40,
        ;
    }
}

/// `seal_ct` on a packet of `t` bytes (pinned by ct-check, so the caller asks): the packet in the clear, and in
/// `crypto::gcm_sel` the shifted plaintext, its encryption and the packet sealed.
pub open spec fn m_seal_ct(t: nat) -> nat {
    4 * t
}

/// One packet of `t` bytes sealed: the buffers of its frames (`MAX_DATAGRAM` = 1200) and of its header (64) too.
pub open spec fn m_seal_pkt(t: nat) -> nat {
    1264 + m_seal_ct(t)
}

/// A datagram of `d` bytes in `c` packets sealed.
pub open spec fn m_seal(c: nat, d: nat) -> nat {
    1264 * c + 4 * d
}

// ---- ConnApi ----

/// What processing one unit of `plains_load` asks at most. The dearest frame is a STREAM or CRYPTO frame of one byte apart from
/// the rest: two pages, their vector and two nodes, 2,720 for a load of 2, so 1,360 for one.
pub open spec fn m_c_load() -> nat {
    0xA00
}

/// Every record acknowledged or lost at once: `MAX_RECORDS` = 1024 of at most 16 frames, 512 for each. What emptying
/// loss recovery's queue asks (`ConnApi::count_record`); `on_datagram` only queues them.
pub open spec fn m_c_records() -> nat {
    0x80_0000
}

/// What a record's processing asks, for each of the two units of weight it drops: `MAX_REC_FRAMES` = 16 frames of at most
/// 512, halved. At most `2 * MAX_RECORDS` units: `m_c_records`.
pub open spec fn m_c_weight() -> nat {
    0x1000
}

/// `m_c_weight` pays `frame_ask` for each frame of a record.
pub proof fn lemma_weight_ask()
    requires
        sized(),
    ensures
        crate::conn::rec_ask() <= 2 * m_c_weight(),
        2 * crate::api::recovery::MAX_RECORDS * m_c_weight() <= m_c_records(),
{
    lemma_sized();
}

/// `accept` on a first datagram of `d` bytes: the connection made. It processes nothing (`ConnApi::accept`): the datagram goes to
/// `on_datagram`, which `m_h3s_accept` counts too.
pub open spec fn m_c_accept(d: nat) -> nat {
    0x8_0000 + 4 * d
}

/// `on_datagram` on packets of load `l`: the streams they open, the records they acknowledge, and `m_c_load` for each unit.
pub open spec fn m_c_datagram(l: nat) -> nat {
    0x4_0000 + m_c_load() * l
}

/// `on_timeout`: six nodes of records marked lost, an ACK's list, two connection IDs.
pub open spec fn m_c_timeout() -> nat {
    0x800
}

/// The packets of a datagram of `d` bytes have a load of at most `d`.
pub proof fn lemma_load_le(l: nat, d: nat)
    requires
        l <= d,
    ensures
        m_c_datagram(l) <= m_c_datagram(d),
{
    assert(m_c_load() * l <= m_c_load() * d) by (nonlinear_arith)
        requires
            l <= d,
    ;
}

/// `poll_transmit`: room made in the records, 15,360 (three records' handlers), a path datagram, and one of at most three
/// packets, 108,544: each packet's payload is serialized up to five times to learn its length.
pub open spec fn m_c_transmit() -> nat {
    0x2_4000
}

/// `crypto_read` of at most `n` bytes.
pub open spec fn m_c_crypto_read(n: nat) -> nat {
    0x2000 + 4 * n
}

/// `stream_write` of `n` bytes: a stream's first write makes its queue, pages for `STREAM_SEND_CAP` = 16,384 bytes and their
/// vector, under twice that; and the entry with its index nodes.
pub open spec fn m_c_write(n: nat) -> nat {
    0xA000 + 4 * n
}

/// `crypto_write` of `n` bytes: the same with `CRYPTO_SEND_CAP` = 67,584.
pub open spec fn m_c_crypto_write(n: nat) -> nat {
    0x2_4000 + 4 * n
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

/// `poll_stream_events`: three lists of at most `EV_CAP` = 336 events of 40, and six index nodes of 32 for each event.
pub open spec fn m_c_events() -> nat {
    0x1_A000
}

/// `poll_cid_updates`.
pub open spec fn m_c_cids() -> nat {
    0x1000
}

/// `backlog_step`: at most `B_PUMP` bytes delivered, one record's 16 frames handled, and index nodes.
pub open spec fn m_c_backlog() -> nat {
    0x4000
}

/// `stream_reset`, `stream_release`, `stream_stop_sending`, `crypto_drop`, `on_reset_candidate`, `retire`.
pub open spec fn m_c_small() -> nat {
    0x800
}

// ---- RouteApi ----

/// `apply`: seven nodes of 64.
pub open spec fn m_route_op() -> nat {
    0x800
}

/// `remove_conn`: three nodes for each of at most `MAX_TOKENS` = 816 tokens and four for each of `PER_CONN` = 17 CIDs.
pub open spec fn m_route_remove() -> nat {
    0x2_8000
}

// ---- H3ServerApi ----

/// `flush`: each of at most `H3S_PENDING_CAP` = 104 pieces written, `H3S_PENDING_BYTES`, under 1 MiB, in all.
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

/// `accept` on a first datagram of `d` bytes: opened, its header's IDs copied, the connection made
/// and the datagram processed, h3 and its queue made.
pub open spec fn m_h3s_accept(d: nat) -> nat {
    m_open(d) + d + m_c_accept(d) + m_c_datagram(d) + m_h3_new() + 0x4000
}

/// `receive`, `refeed`, `receive_kp`, `refeed_kp` on `d` bytes: a refeed's header, opened, processed, a reset tail; no pump.
pub open spec fn m_h3s_receive(d: nat) -> nat {
    d + m_open(d) + m_c_datagram(d) + m_c_small()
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
    m_c_crypto_write(n)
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
const _: () = assert!(crate::send_stream::STREAM_SEND_CAP == 16_384 && crate::send_stream::CRYPTO_SEND_CAP == 67_584);
const _: () = assert!(4 * core::mem::size_of::<crate::datagram::OutPacket>() <= 512);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<crate::recv_stream::StreamEvent>>() <= 40);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<crate::route::CidUpdate>>() <= 32);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<crate::h3s_event::AppEvent>>() <= 296);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<(u64, byteq::capvec::CapVec<u8>)>>() <= 40);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<byteq::capvec::CapVec<u8>>>() <= 32);
const _: () = assert!(core::mem::size_of::<<(u64, u64) as byteq::capvec::Elem>::S>() <= 16);
const _: () = assert!(core::mem::size_of::<<[u8; 16] as byteq::capvec::Elem>::S>() <= 16);
const _: () = assert!(core::mem::size_of::<byteq::avl::Node<byteq::capvec::CapVec<u8>>>() <= 64);
const _: () = assert!(core::mem::size_of::<byteq::avl::Node<u64>>() <= 40);
const _: () = assert!(core::mem::size_of::<byteq::avl::Node<crate::sent::SentRecord>>() <= 104);
const _: () = assert!(core::mem::size_of::<byteq::avl::Node<()>>() <= 32);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<crate::sent::RecFrame>>() <= 32);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<crate::recovery::state::Batch>>() <= 152);
const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<crate::h3s_glue::PEntry>>() <= 48);
const _: () = assert!(core::mem::size_of::<byteq::avl::Node<Box<h3::head::SecRequest>>>() <= 40);
const _: () = assert!(core::mem::size_of::<h3::head::SecRequest>() <= HELD_BOX);

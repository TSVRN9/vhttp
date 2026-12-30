//! What one unit and one turn may ask of the allocator, in bytes. At any
//! moment of a turn the bytes held are at most those held at its start and those asked for since, so `MEM_TOTAL + TURN_MEM` bounds
//! the peak (`crate::peak`), if every buffer is reported at its size (carryover mem-ask-sites: not proved). Every unit
//! ensures its cap here if the calls below it keep theirs (`calls_capped`); the shipped connection, route table and Retry key do, under
//! `sized()`, which the server asks for before it boots (`sizes_ok`). A start is counted apart, on a
//! meter of the bytes held (`byteq::live`): `BOOT_MEM`.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use byteq::capvec::slot_bytes;
#[cfg(verus_keep_ghost)]
use quic::admission::RetryKey;
#[cfg(verus_keep_ghost)]
use quic::api::p10a::AdmissionApi;
#[cfg(verus_keep_ghost)]
use quic::api::route::RouteApi;
#[cfg(verus_keep_ghost)]
pub use quic::api_spec::mem_ask::{m_decide, m_retry, m_route_op, m_route_remove, m_vn};
#[cfg(verus_keep_ghost)]
use quictls::api::QuicServerApi;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::mem_ask::*;
#[allow(unused_imports)]
use crate::theorem::Ev;
#[cfg(verus_keep_ghost)]
use crate::host::MAX_FILE;
#[cfg(verus_keep_ghost)]
use crate::theorem::MAX_RECV;
#[cfg(verus_keep_ghost)]
use crate::units_g::state::SLOT_BYTES;
#[cfg(verus_keep_ghost)]
use loader::load::boot_mem::m_load;
#[cfg(verus_keep_ghost)]
use quic::route::MAX_CONNS;

verus! {

/// Every call the units make below them keeps its cap, and the sizes the caps are stated with are rustc's.
pub open spec fn calls_capped<'a, S: QuicServerApi<'a>, R: RouteApi>() -> bool {
    &&& S::capped()
    &&& R::capped()
    &&& RetryKey::capped()
    &&& sized()
}

/// A header line's slot.
pub proof fn lemma_line_size()
    requires
        sized(),
    ensures
        slot_bytes::<h3::qpack::field_section::FieldLine>() <= 48,
{
    lemma_sized();
    quic::api_spec::mem_ask::lemma_sized();
    h3::api_spec::mem_ask::lemma_sized();
}

/// `Handler::respond`.
pub open spec fn m_handler() -> nat {
    0x8000
}

/// Judging a request's authority, and the handler's response.
pub open spec fn m_answer() -> nat {
    0x1_0000
}

/// `units_g::tail`: `m_tail` without the removal of a slot.
pub open spec fn m_tail_calls() -> nat {
    m_cids() + 34 * m_route_op() + m_respond(0x400) + m_answer() + 2 * m_small()
}

/// A response of at most `RESP_MAX` bytes.
pub proof fn lemma_m_respond(n: nat)
    requires
        n <= 0x400,
    ensures
        m_respond(n) <= m_respond(0x400),
{
}

/// What follows the connection's call in a unit: one `poll_cid_updates` with at most `POLL_OUT_CAP` = 34 route operations, one
/// response of at most `RESP_MAX` = 1024 bytes, the retires, and a removal.
pub open spec fn m_tail() -> nat {
    m_cids() + 34 * m_route_op() + m_route_remove() + m_respond(0x400) + 0x1_0000 + 3 * m_small()
}

/// A unit on a datagram of `d` bytes: the header's copies or a reply of the shell's own, and `accept`, the dearest
/// call (`lemma_m_accept_most`).
pub open spec fn m_datagram(d: nat) -> nat {
    0x1_0000 + 4 * d + m_accept(d) + m_tail()
}

/// A transmit that sends nothing: one poll, then the CID updates and their routes.
#[verifier::opaque]
pub open spec fn m_silent_sweep() -> nat {
    m_transmit() + m_cids() + 34 * m_route_op()
}

/// What telling a connection of a datagram's token and sweeping it asks (`Unit::Told`, then a transmit that sends nothing).
#[verifier::opaque]
pub open spec fn m_told_all() -> nat {
    quictls::api_spec::mem_ask::m_reset_quiet() + m_silent_sweep()
}

/// A datagram routed to a connection leaves that much of the unit's share, which `accept` alone can take.
pub proof fn lemma_m_told_room(d: nat)
    ensures
        m_receive(d) + m_tail() + m_told_all() <= m_datagram(d),
{
    quictls::api_spec::mem_ask::lemma_m_values();
    reveal(m_told_all);
    reveal(m_silent_sweep);
}

/// A timer's unit.
pub open spec fn m_timer() -> nat {
    m_timeout() + m_tail()
}

/// A backlog unit.
pub open spec fn m_unit_pump() -> nat {
    m_pump() + m_tail()
}

/// `part` or `stop` on one connection.
pub open spec fn m_unit_part() -> nat {
    m_goaway() + m_small() + m_tail()
}

/// A transmit that sends `k` datagrams, its empty poll, and the poll of the CID updates with its route operations, which ask for less than
/// one more (`lemma_m_poll`).
pub open spec fn m_unit_transmit(k: nat) -> nat {
    (k + 2) * m_transmit()
}

/// How many events `h1` has more than `h0`.
pub open spec fn grown(h0: Seq<Ev>, h1: Seq<Ev>) -> nat {
    if h1.len() >= h0.len() {
        (h1.len() - h0.len()) as nat
    } else {
        0
    }
}

/// The unit between a turn's two timers: a datagram's or a pump.
pub open spec fn m_middle(d: nat) -> nat {
    if m_datagram(d) >= m_unit_pump() {
        m_datagram(d)
    } else {
        m_unit_pump()
    }
}

/// Emptying one connection's queue of loss recovery (`units_g::transmit::drain_unit`), ahead of its transmit.
pub open spec fn m_drain() -> nat {
    quic::api_spec::mem_ask::m_c_records()
}

/// A turn that takes in `d` bytes and sends `k` datagrams in its two transmits, each after a drain.
pub open spec fn m_turn(d: nat, k: nat) -> nat {
    2 * m_timer() + m_middle(d) + 2 * m_drain() + (k + 4) * m_transmit()
}

/// The poll of the CID updates after a transmit.
pub proof fn lemma_m_poll()
    ensures
        m_cids() + 34 * m_route_op() <= m_transmit(),
{
    lemma_m_values();
}

/// `m_turn` at the longest datagram and at `2 * MAX_POLL_DGRAMS` = 1346 datagrams.
#[allow(non_snake_case)]
pub open spec fn TURN_MEM() -> nat {
    m_turn(65_535, 1346)
}

/// `m_turn` rises in both arguments, so `TURN_MEM` bounds every turn: 908 MiB, within the 1 GiB the plan allows.
pub proof fn lemma_turn_mem(d: nat, k: nat)
    requires
        d <= 65_535,
        k <= 1346,
    ensures
        m_turn(d, k) <= TURN_MEM(),
        TURN_MEM() == 951_248_197,
{
    lemma_m_values();
    lemma_m_accept_line(d);
    lemma_m_accept_line(65_535);
}

/// What `Units::boot` may ask for on a certificate file of `f` octets and a key file of `k`: the loader's, the slot table at its
/// full length, the timers' three buffers and two rings.
pub open spec fn m_units_boot(f: nat, k: nat) -> nat {
    m_load(f, k) + MAX_CONNS as nat * (SLOT_BYTES as nat + 26)
}

/// The most bytes a start holds at any moment, up to the first turn: the two files at the longest `host::read_file` takes, what
/// `m_units_boot` gives for them, and `recv`'s buffer.
#[allow(non_snake_case)]
pub open spec fn BOOT_MEM() -> nat {
    2 * MAX_FILE as nat + m_units_boot(MAX_FILE as nat, MAX_FILE as nat) + MAX_RECV as nat
}

/// `m_units_boot` rises in both lengths, so `BOOT_MEM` bounds every start; it is below what a turn may hold.
pub proof fn lemma_boot_mem(f: nat, k: nat)
    requires
        f <= MAX_FILE,
        k <= MAX_FILE,
    ensures
        2 * MAX_FILE + m_units_boot(f, k) + MAX_RECV <= BOOT_MEM(),
        BOOT_MEM() <= 0x2700_0000,
{
}

} // verus!

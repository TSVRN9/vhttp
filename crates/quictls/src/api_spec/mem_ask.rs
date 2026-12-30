//! What one call of `QuicServerApi` may ask of the allocator, in bytes. The clauses
//! and `sized()` are those of `h3::api_spec::mem_ask`.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use quic::api_spec::mem_ask::*;
#[cfg(verus_keep_ghost)]
pub use quic::api_spec::mem_ask::{
    m_h3s_accept, m_h3s_backlog, m_h3s_close, m_h3s_complete, m_h3s_crypto_read, m_h3s_crypto_write, m_h3s_params, m_seal, m_h3s_pump,
    m_h3s_receive, m_h3s_small, m_h3s_transmit,
};
#[cfg(verus_keep_ghost)]
use byteq::capvec::slot_bytes;
use byteq::capvec::{x_slot_bytes, CapVec};
#[cfg(verus_keep_ghost)]
use tls::api::TLS_SEND_MAX;
#[cfg(verus_keep_ghost)]
pub use tls::api_spec::mem_ask::{m_tls_new, m_tls_on_crypto};

verus! {

/// The sizes of the crates below, each checked by rustc in its crate, and a chunk of the transport parameters' IDs. Open, as every
/// fn of the glue passes on clauses of both crates.
pub open spec fn sized() -> bool {
    &&& quic::api_spec::mem_ask::sized()
    &&& tls::api_spec::mem_ask::sized()
    &&& slot_bytes::<CapVec<u64>>() <= 32
}

/// `sized()` holds: the compiler is asked for each size, and the process does not start without it (`shell::host::program`). The
/// `const` assertions below say the same at build time, so no build of the server ever takes the other way.
pub fn sizes_ok() -> (r: bool)
    ensures
        r ==> sized(),
{
    quic::api_spec::mem_ask::sizes_ok()
        && tls::api_spec::mem_ask::sizes_ok()
        && x_slot_bytes::<CapVec<u64>>() <= 32
}

pub proof fn lemma_sized()
    requires
        sized(),
    ensures
        quic::api_spec::mem_ask::sized(),
        tls::api_spec::mem_ask::sized(),
{
}

/// The transport parameters' parser on `d` more bytes: its table of unknown IDs, made and filled once, and 20 for a byte.
pub open spec fn a_tp(d: nat) -> nat {
    128 * 32 + quic::tp_ids::mem_ids() + 20 * d
}

/// TLS on `d` bytes, with that parser.
pub open spec fn a_tls(d: nat) -> nat {
    m_tls_on_crypto(d) + a_tp(d)
}

/// One of TLS's events applied, the bytes it sends apart: a write, the client's parameters or a close for them, the handshake's end.
pub open spec fn a_ev() -> nat {
    m_h3s_crypto_write(0) + m_h3s_params() + m_h3s_close(0) + m_h3s_complete()
}

/// The events of one call, at most `EV_CAP` = 6 with `TLS_SEND_MAX` bytes to send, or a close before them.
pub open spec fn a_apply() -> nat {
    6 * a_ev() + 4 * TLS_SEND_MAX as nat + m_h3s_close(0)
}

/// One `feed`: at most `MAX_FEED` = 65,536 bytes read and given to TLS, its events applied, or a close.
pub open spec fn m_feed() -> nat {
    m_h3s_crypto_read(0x1_0000) + a_tls(0x1_0000) + a_apply()
}

/// `n` events that send `s` bytes, within a call's bounds.
pub proof fn lemma_apply_asks(n: nat, s: nat)
    requires
        n <= 6,
        s <= TLS_SEND_MAX,
    ensures
        n * a_ev() + 4 * s + m_h3s_close(0) <= a_apply(),
{
    assert(n * a_ev() <= 6 * a_ev()) by (nonlinear_arith)
        requires
            n <= 6,
    ;
}

/// `m_receive` is `receive_kept`'s bytes and `settle`'s.
pub proof fn lemma_receive_asks(d: nat)
    ensures
        2 * m_h3s_receive(d) + 3 * m_feed() + 2 * m_h3s_close(0) + d + m_h3s_pump() + m_h3s_small() <= m_receive(d),
{
}

/// `m_h3s_receive` rises with the bytes.
pub proof fn lemma_receive_mono(d: nat, e: nat)
    requires
        d <= e,
    ensures
        m_h3s_receive(d) <= m_h3s_receive(e),
{
}

/// `receive` on `d` bytes: processed, and once more if it completes the handshake (`maybe_refeed`); a feed for each level and
/// one after the second pass; the datagram kept (`stash_keep`); one pump.
pub open spec fn m_receive(d: nat) -> nat {
    2 * m_h3s_receive(d) + 4 * m_feed() + d + m_h3s_pump() + m_small()
}

/// `accept` on a first datagram of `d` bytes: the connection and its TLS, then what `receive` does after its first pass.
pub open spec fn m_accept(d: nat) -> nat {
    m_h3s_accept(d) + m_tls_new(196) + m_h3s_receive(d) + 4 * m_feed() + d + m_h3s_pump() + m_small()
}

/// `pump_backlog`: a step of h3's drain and of quic's backlog, one level's CRYPTO, the kept datagram (at most
/// `MAX_UDP_PAYLOAD` = 65,535 bytes) with its feed, one pump.
pub open spec fn m_pump() -> nat {
    m_h3s_backlog() + 2 * m_feed() + m_h3s_receive(65_535) + m_h3s_pump() + m_small()
}

/// `on_timeout`.
pub open spec fn m_timeout() -> nat {
    m_h3s_timeout() + m_small()
}

/// `transmit`: one datagram built and sealed (its buffer, and at most 3 packets), and the close past the AEAD's limits.
pub open spec fn m_transmit() -> nat {
    m_h3s_transmit() + 0x6000
}

/// `send_response`, `n` the bytes of its names, values and body.
pub open spec fn m_respond(n: nat) -> nat {
    m_h3s_respond(n)
}

/// `send_body` on `n` bytes.
pub open spec fn m_body(n: nat) -> nat {
    m_h3s_body(n)
}

/// `goaway`.
pub open spec fn m_goaway() -> nat {
    m_h3s_shutdown()
}

/// `on_reset_candidate`: a pump follows.
pub open spec fn m_reset() -> nat {
    m_h3s_small() + m_h3s_pump()
}

/// `on_reset_candidate` without the pump: the connection's step, and what follows a call that keeps the CRYPTO state.
pub open spec fn m_reset_quiet() -> nat {
    4 * m_h3s_small()
}

/// `poll_cid_updates`.
pub open spec fn m_cids() -> nat {
    m_h3s_cids()
}

/// `end`, `retire`; the closes and the frees beside a pump.
pub open spec fn m_small() -> nat {
    0x8000
}

/// The caps' values.
pub proof fn lemma_m_values()
    ensures
        m_h3s_pump() == 103_513_984,
        m_feed() == 6_671_336,
        m_pump() == 283_972_959,
        m_timeout() == 103_548_800,
        m_transmit() == 172_032,
        m_respond(0x400) == 9_420_800,
{
    assert(m_h3s_pump() == 103_513_984) by (compute_only);
    assert(m_feed() == 6_671_336) by (compute_only);
    assert(m_pump() == 283_972_959) by (compute_only);
    assert(m_timeout() == 103_548_800) by (compute_only);
    assert(m_transmit() == 172_032) by (compute_only);
    assert(m_respond(0x400) == 9_420_800) by (compute_only);
}

/// `m_accept` as a line: 5,639 for each byte, 148,212,272 apart from them.
pub proof fn lemma_m_accept_line(d: nat)
    ensures
        m_accept(d) == 131_435_056 + 5_095 * d,
{
    lemma_m_values();
}

/// `accept` is the dearest of the calls a datagram leads to: it makes the connection, then processes the datagram as `receive`.
pub proof fn lemma_m_accept_most(d: nat)
    ensures
        m_receive(d) <= m_accept(d),
        m_reset() <= m_receive(d),
{
}

} // verus!

const _: () = assert!(core::mem::size_of::<byteq::capvec::Slot<byteq::capvec::CapVec<u64>>>() <= 32);

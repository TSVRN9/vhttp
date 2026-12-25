//! What one call of `QuicServerApi` may ask of the allocator, in bytes (row mem-turn-peak; docs/areas/cl-mem0.md). The clauses
//! and `sized()` are those of `h3::api_spec::mem_ask`.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use quic::api_spec::mem_ask::*;
#[cfg(verus_keep_ghost)]
use tls::api_spec::mem_ask::{m_tls_new, m_tls_on_crypto};

verus! {

/// The sizes of the crates below, each checked by rustc in its crate.
pub closed spec fn sized() -> bool {
    &&& quic::api_spec::mem_ask::sized()
    &&& tls::api_spec::mem_ask::sized()
}

pub proof fn lemma_sized()
    requires
        sized(),
    ensures
        quic::api_spec::mem_ask::sized(),
        tls::api_spec::mem_ask::sized(),
{
}

/// One `feed`: at most `MAX_FEED` = 65,536 bytes read and given to TLS, its events applied (the flight written, the client's
/// parameters, the keys, the handshake's end), or a close.
pub open spec fn m_feed() -> nat {
    m_h3s_crypto_read(0x1_0000) + m_tls_on_crypto(0x1_0000) + 6 * m_h3s_crypto_write(0) + 4 * 0x2_0000 + m_h3s_params() + m_h3s_complete()
        + m_h3s_close(0) + 0x4000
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

/// `transmit`: one datagram built and sealed.
pub open spec fn m_transmit() -> nat {
    m_h3s_transmit() + 0x4000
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

/// `poll_cid_updates`.
pub open spec fn m_cids() -> nat {
    m_h3s_cids()
}

/// `end`, `retire`.
pub open spec fn m_small() -> nat {
    0x4000
}

/// The caps' values.
pub proof fn lemma_m_values()
    ensures
        m_h3s_pump() == 99_934_080,
        m_feed() == 7_553_024,
        m_pump() == 309_318_784,
        m_timeout() == 108_601_216,
        m_transmit() == 49_152,
        m_respond(0x400) == 6_012_928,
{
    assert(m_h3s_pump() == 99_934_080) by (compute_only);
    assert(m_feed() == 7_553_024) by (compute_only);
    assert(m_pump() == 309_318_784) by (compute_only);
    assert(m_timeout() == 108_601_216) by (compute_only);
    assert(m_transmit() == 49_152) by (compute_only);
    assert(m_respond(0x400) == 6_012_928) by (compute_only);
}

/// `m_receive` as a line: 5,633 for each byte, 147,496,832 apart from them.
pub proof fn lemma_m_receive_line(d: nat)
    ensures
        m_receive(d) == 147_496_832 + 5_633 * d,
{
    lemma_m_values();
}

/// `m_accept` as a line: 5,637 for each byte, 148,058,768 apart from them.
pub proof fn lemma_m_accept_line(d: nat)
    ensures
        m_accept(d) == 148_058_768 + 5_637 * d,
{
    lemma_m_values();
}

/// `accept` is the dearest of the calls a datagram leads to: it makes the connection, then processes the datagram as `receive`.
pub proof fn lemma_m_accept_most(d: nat)
    ensures
        m_receive(d) <= m_accept(d),
        m_reset() <= m_accept(d),
{
}

} // verus!

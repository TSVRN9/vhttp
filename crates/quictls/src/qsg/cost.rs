//! `QuicServerG`'s cost ledger (ruling QSG-R2; RCA docs/rca/2026-12-09-cost-callee-fixed.md): for each method, the sum
//! of what its callees' contracts require is at most what `QuicServerApi` grants it. One lemma per method, each
//! stated with the callees' own cost terms, so a constant inconsistent with a callee's frozen contract fails here.
//!
//! At the shell's units (QSG-R2's numbers): `c_qs_unit = 2^37` puts the backlog-step unit at 4.21e12 and the datagram
//! unit at 1.7e12, under `x_unit = 2^42` (4.40e12).
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::keys::x_sync;
use crate::api::*;
#[cfg(verus_keep_ghost)]
use h3::api::{x_h3_call, x_h3_send_body, x_h3_send_response};
use h3::message::SpecResponse;
use quic::codes::MAX_CID_LEN;
use quic::conn::B_PUMP;
use quic::datagram::MAX_DATAGRAM;
use quic::h3_server_api::*;
#[cfg(verus_keep_ghost)]
use quic::protect_b::{c_protect_byte, x_protect_datagram};
#[cfg(verus_keep_ghost)]
use quic::datagram::{out_datagram_len, SpecOutDatagram};
#[cfg(verus_keep_ghost)]
use h3::api::{cost_log2, lemma_h3_cost_values};
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_height::lemma_cost_log2_mono;
#[cfg(verus_keep_ghost)]
use h3::conn::{fields_size, resp_fields};

verus! {

/// A glue call's fixed part at the glue's largest size.
pub open spec fn k_h3s() -> nat {
    0x80_0000 + 0x1000 * 25
}

/// Every callee's fixed part, bounded at the callees' cap; the glue's floor.
pub proof fn lemma_cost_floor(ns: nat, d: nat, n: nat)
    requires
        ns <= mem_h3s(),
    ensures
        x_h3s_call(ns) <= k_h3s(),
        x_h3_call(ns) <= 0x4000 + 0x100 * 25,
        x_sync(ns) <= 4 * k_h3s(),
        x_qs_bytes(d, n) >= 0x200_0000 * (d + 1) + 0x20_0000_0000,
        x_qs_call(n) >= 0x20_0000_0000,
{
    lemma_h3s_cost_values();
    lemma_h3_cost_values();
    lemma_qs_cost_values();
    lemma_cost_log2_mono(ns, 0xce_0700);
    assert(cost_log2(0xce_0700) == 23) by (compute);
}

/// `x_h3s_pump(load, ns)`'s bound at the glue's largest size.
pub open spec fn pump_cap(load: nat) -> nat {
    0x10_0000 * (load + B_PUMP as nat + 1) + (load + 1) * k_h3s()
}

/// `x_h3s_pump(load, ns)` at the glue's largest size: per event `c_h3s_byte + k_h3s`, and the `B_PUMP` flush.
pub proof fn lemma_pump_le(load: nat, ns: nat)
    requires
        ns <= mem_h3s(),
    ensures
        x_h3s_pump(load, ns) <= pump_cap(load),
{
    lemma_cost_floor(ns, 0, 0);
    lemma_h3s_cost_values();
    assert((load + 1) * x_h3s_call(ns) <= (load + 1) * k_h3s()) by (nonlinear_arith)
        requires
            x_h3s_call(ns) <= k_h3s(),
    ;
}

/// `protect_copy`'s charge: the datagram's buffer, then its protection (`x_protect_datagram`, and the key phase's
/// share per packet) at its largest.
pub open spec fn x_protect_copy() -> nat {
    (MAX_DATAGRAM as nat + 1) + c_protect_byte() * MAX_DATAGRAM as nat + 1 + quic::protect_b::c_protect_pkt()
        * MAX_DATAGRAM as nat
}

/// A datagram's protection costs at most a full datagram's.
pub proof fn lemma_protect_le(d: SpecOutDatagram)
    requires
        out_datagram_len(d) <= MAX_DATAGRAM,
    ensures
        x_protect_datagram(d) <= c_protect_byte() * MAX_DATAGRAM as nat + 1,
{
    assert(c_protect_byte() * out_datagram_len(d) <= c_protect_byte() * MAX_DATAGRAM as nat) by (nonlinear_arith)
        requires
            out_datagram_len(d) <= MAX_DATAGRAM,
    ;
}

/// The key update's charge past its inputs: the next keys derived, the rotation, the secrets advanced.
pub open spec fn x_update() -> nat {
    super::kp::x_kp_keys() + quic::api::cost::x_conn(0) + 2 * crate::keys::x_next_secret()
}

/// `transmit`'s charge up to the poll: the key update's inputs, and AEAD_LIMIT_REACHED.
pub open spec fn x_pre() -> nat {
    2 * k_h3s() + super::receive::x_aead()
}

/// `seal`'s charge: `H3ServerApi::transmit`, the key update, the protection and the key sync.
pub open spec fn x_seal() -> nat {
    0x10_0000 * (MAX_DATAGRAM as nat + 1) + k_h3s() + x_update() + x_protect_copy() + 4 * k_h3s() + 1
}

/// `transmit`: `H3ServerApi::transmit`, the sync, and the datagram's copy into its `CapVec` (`new` and `push_slice_b`).
pub proof fn lemma_ledger_transmit(ns: nat, n: nat)
    ensures
        x_pre() + x_seal() <= x_qs_bytes(
            MAX_DATAGRAM as nat,
            n,
        ),
{
    lemma_cost_floor(0, MAX_DATAGRAM as nat, n);
    lemma_h3s_cost_values();
    quic::api::cost::lemma_conn_cost_values();
}

/// `on_timeout`: `H3ServerApi::on_timeout` (its call and pump), and the sync.
pub proof fn lemma_ledger_timeout(e: nat, ns: nat, n: nat)
    requires
        ns <= mem_h3s(),
    ensures
        x_h3s_call(ns) + x_h3s_pump(e, ns) + 4 * k_h3s() + quic::api::cost::x_conn(0) <= x_qs_bytes(e, n),
{
    lemma_cost_floor(ns, e, n);
    lemma_pump_le(e, ns);
    let p = x_h3s_pump(e, ns);
    let c = x_h3s_call(ns);
    let y = 4 * k_h3s();
    let q = x_qs_bytes(e, n);
    let z = quic::api::cost::x_conn(0);
    quic::api::cost::lemma_conn_cost_values();
    assert(c + p + y + z <= q) by (nonlinear_arith)
        requires
            p <= 0x10_0000 * (e + 8192 + 1) + (e + 1) * (0x80_0000 + 0x1000 * 25),
            c <= 0x80_0000 + 0x1000 * 25,
            y <= 4 * (0x80_0000 + 0x1000 * 25),
            z <= 0x1_0000_0000,
            q >= 0x200_0000 * (e + 1) + 0x20_0000_0000,
    ;
}

/// `on_reset_candidate`: `H3ServerApi::on_reset_candidate`, `pump` on the same events, and the sync.
pub proof fn lemma_ledger_reset(e: nat, ns: nat, n: nat)
    requires
        ns <= mem_h3s(),
    ensures
        x_h3s_call(ns) + pump_cap(e) + 4 * k_h3s() <= x_qs_bytes(e + B_PUMP as nat, n),
{
    lemma_cost_floor(ns, e, n);
    lemma_qs_cost_values();
    let c = x_h3s_call(ns);
    let q = x_qs_bytes(e, n);
    let p = pump_cap(e);
    assert(p == 0x10_0000 * (e + 8192 + 1) + (e + 1) * (0x80_0000 + 0x1000 * 25));
    assert(c + p + 4 * (0x80_0000 + 0x1000 * 25) <= q) by (nonlinear_arith)
        requires
            p == 0x10_0000 * (e + 8192 + 1) + (e + 1) * (0x80_0000 + 0x1000 * 25),
            c <= 0x80_0000 + 0x1000 * 25,
            q >= 0x200_0000 * (e + 1) + 0x20_0000_0000,
    ;
    assert(x_qs_bytes(e, n) <= x_qs_bytes(e + B_PUMP as nat, n)) by (nonlinear_arith)
        requires
            c_qs_byte() == 0x200_0000,
            x_qs_bytes(e, n) == c_qs_byte() * (e + 1) + x_qs_call(n),
            x_qs_bytes(e + B_PUMP as nat, n) == c_qs_byte() * (e + B_PUMP as nat + 1) + x_qs_call(n),
    ;
}

/// `send_response`: `H3ServerApi::send_response` (h3's call and a flush), and the sync.
pub proof fn lemma_ledger_respond(r: SpecResponse, ns: nat, n: nat)
    requires
        ns <= mem_h3s(),
    ensures
        x_h3_send_response(r, ns) + x_h3s_pump(0, ns) + 4 * k_h3s() <= x_qs_respond(r, n),
{
    let d = fields_size(resp_fields(r)) as nat + r.body.len();
    lemma_cost_floor(ns, d + B_PUMP as nat, n);
    lemma_pump_le(0, ns);
    lemma_h3_cost_values();
    let h = x_h3_send_response(r, ns);
    let p = x_h3s_pump(0, ns);
    let y = 4 * k_h3s();
    let q = x_qs_respond(r, n);
    assert(h == 0x100 * (d + 1) + x_h3_call(ns));
    assert(h + p + y <= q) by (nonlinear_arith)
        requires
            h <= 0x100 * (d + 1) + 0x4000 + 0x100 * 25,
            p <= 0x10_0000 * (0 + 8192 + 1) + (0 + 1) * (0x80_0000 + 0x1000 * 25),
            y <= 4 * (0x80_0000 + 0x1000 * 25),
            q >= 0x200_0000 * (d + 8192 + 1) + 0x20_0000_0000,
    ;
}

/// `send_body`: `H3ServerApi::send_body` (h3's call on the piece taken and a flush), and the sync.
pub proof fn lemma_ledger_body(d: nat, ns: nat, n: nat)
    requires
        ns <= mem_h3s(),
    ensures
        x_h3_send_body(h3s_body_taken(d), ns) + x_h3s_pump(0, ns) + 4 * k_h3s() <= x_qs_body(d, n),
{
    let t = h3s_body_taken(d);
    lemma_cost_floor(ns, t + B_PUMP as nat, n);
    lemma_pump_le(0, ns);
    lemma_h3_cost_values();
    let h = x_h3_send_body(t, ns);
    let p = x_h3s_pump(0, ns);
    let y = 4 * k_h3s();
    let q = x_qs_body(d, n);
    assert(h == 0x100 * (t + 1) + x_h3_call(ns));
    assert(h + p + y <= q) by (nonlinear_arith)
        requires
            h <= 0x100 * (t + 1) + 0x4000 + 0x100 * 25,
            p <= 0x10_0000 * (0 + 8192 + 1) + (0 + 1) * (0x80_0000 + 0x1000 * 25),
            y <= 4 * (0x80_0000 + 0x1000 * 25),
            q >= 0x200_0000 * (t + 8192 + 1) + 0x20_0000_0000,
    ;
}

/// `end`: `H3ServerApi::close` with no reason, and the sync.
pub proof fn lemma_ledger_end(ns: nat, n: nat)
    requires
        ns <= mem_h3s(),
    ensures
        x_h3s_bytes(0, ns) + 4 * k_h3s() <= x_qs_body(0, n),
{
    lemma_cost_floor(ns, B_PUMP as nat, n);
    lemma_h3s_cost_values();
}

/// `poll_cid_updates`: `H3ServerApi::poll_cid_updates` on the same updates, and the sync.
pub proof fn lemma_ledger_cids(u: nat, ns: nat, n: nat)
    requires
        ns <= mem_h3s(),
    ensures
        x_h3s_bytes(u * (MAX_CID_LEN as nat + 16), ns) + 4 * k_h3s() <= x_qs_bytes(u * (MAX_CID_LEN as nat + 16), n),
{
    let d = u * (MAX_CID_LEN as nat + 16);
    lemma_cost_floor(ns, d, n);
    lemma_h3s_cost_values();
    assert(0x10_0000 * (d + 1) <= 0x200_0000 * (d + 1)) by (nonlinear_arith);
}

/// `next_timeout`: one getter; `has_backlog`: five (`H3ServerApi::has_backlog`, `phase`, three `crypto_unread`).
pub proof fn lemma_ledger_getters(ns: nat, n: nat)
    requires
        ns <= mem_h3s(),
    ensures
        5 * x_h3s_call(ns) <= x_qs_call(n),
{
    lemma_cost_floor(ns, 0, n);
}

/// `next_timeout`: the connection's and the phase getters, and the key phase's deadline.
pub proof fn lemma_ledger_next_timeout(ns: nat, n: nat)
    requires
        ns <= mem_h3s(),
    ensures
        5 * x_h3s_call(ns) + quic::api::cost::x_conn(0) <= x_qs_call(n),
{
    lemma_cost_floor(ns, 0, n);
    quic::api::cost::lemma_conn_cost_values();
}

/// `retire`: the phase getter, `crypto_drop` and `discard_closed` (each `x_h3s_bytes(B_PUMP, ..)` at the glue's size
/// when called, at most `mem_h3s()`), and the sync.
pub proof fn lemma_ledger_retire(n: nat)
    ensures
        k_h3s() + 2 * (0x10_0000 * (B_PUMP as nat + 1) + k_h3s()) + 4 * k_h3s() + quic::api::cost::x_free_closed()
            <= x_qs_call(n),
{
    lemma_cost_floor(0, 0, n);
}

/// A `B_PUMP` glue call at any size up to the glue's cap.
pub proof fn lemma_bpump_le(ns: nat)
    requires
        ns <= mem_h3s(),
    ensures
        x_h3s_bytes(B_PUMP as nat, ns) <= 0x10_0000 * (B_PUMP as nat + 1) + k_h3s(),
{
    lemma_cost_floor(ns, 0, 0);
    lemma_h3s_cost_values();
}

/// A `MAX_DATAGRAM` glue call at any size up to the glue's cap.
pub proof fn lemma_dgram_le(ns: nat)
    requires
        ns <= mem_h3s(),
    ensures
        x_h3s_bytes(MAX_DATAGRAM as nat, ns) <= 0x10_0000 * (MAX_DATAGRAM as nat + 1) + k_h3s(),
        x_h3s_call(ns) <= k_h3s(),
{
    lemma_cost_floor(ns, 0, 0);
    lemma_h3s_cost_values();
}

/// One `on_crypto`'s output to the connection (ruling TLSI-R3b): its `Send` events, at most `TLS_SEND_MAX` bytes in all
/// (`TlsApi::on_crypto`'s send bound) and at most `EV_CAP` events, each one `crypto_write` at `x_h3s_bytes(len, ns)`.
pub open spec fn flight_cap() -> nat {
    0x10_0000 * (tls::api::TLS_SEND_MAX as nat + tls::hs_exec::EV_CAP as nat) + tls::hs_exec::EV_CAP as nat * k_h3s()
}

/// The fit check of QSG-R2 against TLS's send bound, with `TLS_SEND_MAX` symbolic: a call that completes the handshake
/// (`receive`, `accept`, `pump_backlog`) has, beyond its per-byte terms, the flight's writes, at most three TLS calls'
/// fixed parts (Initial, Handshake, the 1-RTT refeed), two `B_PUMP` glue calls (settle's pump and `crypto_drop`) and at
/// most 32 more glue calls' fixed parts, all within `c_qs_unit` (8.02e10 of 1.37e11 at `TLS_SEND_MAX` = 67,322).
pub proof fn lemma_ledger_flight()
    ensures
        flight_cap() + 3 * tls::api::x_tls_on_crypto(0) + 2 * (0x10_0000 * (B_PUMP as nat + 1) + k_h3s()) + 32 * k_h3s()
            <= c_qs_unit(),
{
    tls::api::lemma_tls_cost_values();
    lemma_qs_cost_values();
    assert(tls::hs_exec::EV_CAP == 6);
}

} // verus!

//! `QuicServerApi`'s composition (design §7.1, §9.10; SC-4, Task 23): the relations of the calls `QuicServerG` makes,
//! in order, imply `QuicServerApi`'s step relations (api_spec/qs_step.rs). The calls are `H3ServerApi`'s (the
//! connection's only door, `h3s_step_*`) and the glue's own steps. The glue's own steps are today's private
//! `QuicServer` fns, whose ensures stand in as `qs_ensures_*` (TLS through `TlsApi`, the 9c lift: fill QT-*):
//! `tls_step`, `refeed`, `feed`, `settle`, and the key sync after an `H3ServerApi` call. A step relation that does not
//! follow from its calls fails here, before `QuicServerG`'s body (a fill) exists.
//!
//! Each lemma derives the step relation's own `qs_ensures_<op>` clauses from the calls (`settle`'s or the key
//! sync's postcondition, and `H3ServerApi`'s relation), so none takes its conclusion as a premise. Named premises that
//! are the fill's, not a trait's: `pump_progress` (D13's progress, from the CRYPTO feed, the stash refeed and
//! `backlog_step`: fill QT-*) and the protection of `transmit`'s datagram under the held keys (`qs_ensures_transmit`'s
//! clauses: fill QT-*).
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_kp::*;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
use h3::message::SpecResponse;
#[allow(unused_imports)]
use quic::api_spec::conn_vocab::*;
#[allow(unused_imports)]
use quic::api_spec::h3s_compose::*;
#[allow(unused_imports)]
use quic::api_spec::h3s_ensures::*;
use quic::datagram::PathId;
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
#[allow(unused_imports)]
use quic::payload::PacketKind;
use tls::flight::Level;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use quic::h3_server_api::{h3s_held_ok, c_h3s_byte, c_h3s_level, lemma_h3s_cost_values, mem_h3s, x_h3s_bytes, x_h3s_call};

verus! {

/// What the glue's key sync leaves after an `H3ServerApi` call (`forget_failed`, `sync_keys`): no 1-RTT key outlives a
/// failed handshake, and the CRYPTO memory bound holds (today's `QuicServer` re-establishes both after every call).
pub open spec fn keys_synced(new: SpecQuicServer) -> bool {
    &&& new.v_one_rtt_forgotten()
    &&& v_crypto_held_ok(new.v_conn_spec())
}

/// `transmit_step`'s first half: the key update, then AEAD_LIMIT_REACHED. Opaque: a caller's proof context does not
/// unfold it (its unfolding is what made `transmit`'s query diverge).
#[verifier::opaque]
pub open spec fn tx_pre(old: SpecQuicServer, m: SpecQuicServer, now: u64) -> bool {
    qs_aead_close(qs_initiate(old, now), m, now)
}

/// `transmit`: our key update and AEAD_LIMIT_REACHED when due (to `m`), then `H3ServerApi::transmit` (the connection's
/// `poll_transmit`), its datagram protected under the key phase and the key slots synced (`qs_tx_kp`).
pub proof fn lemma_transmit_composes(
    old: SpecQuicServer,
    now: u64,
    m: SpecQuicServer,
    new: SpecQuicServer,
    r: Option<PathId>,
    out: Seq<u8>,
)
    requires
        tx_pre(old, m, now),
        qs_tx_kp(m, now, new, r, out),
    ensures
        transmit_step(old, now, new, r, out),
{
    reveal(tx_pre);
    reveal(transmit_step);
}

/// `on_timeout`: `H3ServerApi::on_timeout` (the connection's timers, then h3's pump), then the key sync; only the glue
/// and the key slots move. `qs_ensures_on_timeout`'s clauses follow from the glue's relation and the sync.
pub proof fn lemma_timeout_composes(
    old: SpecQuicServer,
    now: u64,
    rand: Seq<u8>,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
)
    requires
        h3s_step_on_timeout(old.h3s, new.h3s, now, rand, Seq::empty(), ev),
        new == (SpecQuicServer { h3s: new.h3s, keys: new.keys, kp: new.kp, sec: new.sec, ..old }),
        qs_kp_timeout(old, new, now),
        keys_synced(new),
        h3s_held_ok(new.h3s),
        ev.len() <= quic::h3_server_api::h3s_pump_ev_cap(),
    ensures
        timeout_step(old, now, rand, new, ev),
{
    reveal(h3s_step_on_timeout);
    assert(qs_ensures_on_timeout(old, new, now, rand, Seq::empty(), ev));
    reveal(timeout_step);
}

/// `send_response`: `H3ServerApi::send_response`, then the key sync; only the glue and the key slots move.
pub proof fn lemma_respond_composes(
    old: SpecQuicServer,
    id: u64,
    resp: SpecResponse,
    fin: bool,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
    r: Result<(), SendError>,
)
    requires
        h3s_step_send_response(old.h3s, new.h3s, id, resp, fin, Seq::empty(), ev, r),
        qs_h3s_only(old, new),
        keys_synced(new),
        h3s_held_ok(new.h3s),
    ensures
        respond_step(old, id, resp, fin, new, ev, r),
{
    reveal(h3s_step_send_response);
    assert(qs_ensures_send_response(old, new, id, resp, fin, Seq::empty(), ev, r));
    reveal(respond_step);
}

/// `send_body`: `H3ServerApi::send_body`, then the key sync; only the glue and the key slots move.
pub proof fn lemma_send_body_composes(
    old: SpecQuicServer,
    id: u64,
    data: Seq<u8>,
    fin: bool,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
    r: Result<usize, SendError>,
)
    requires
        h3s_step_send_body(old.h3s, new.h3s, id, data, fin, Seq::empty(), ev, r),
        qs_h3s_only(old, new),
        keys_synced(new),
        h3s_held_ok(new.h3s),
    ensures
        send_body_step(old, id, data, fin, new, ev, r),
{
    reveal(h3s_step_send_body);
    assert(qs_ensures_send_body(old, new, id, data, fin, Seq::empty(), ev, r));
    reveal(send_body_step);
}

/// D13's progress of one backlog step and its measure (`pump_backlog`'s, from the CRYPTO feed, the stash refeed and
/// `backlog_step`; fill QT-*): `qs_ensures_pump_backlog`'s progress clauses.
pub open spec fn pump_progress(old: SpecQuicServer, new: SpecQuicServer, prog: (nat, nat, nat)) -> bool {
    &&& old.v_has_backlog_spec() ==> prog.1 >= 1 || prog.2 >= 1 || (prog.0 >= 1 && prog.0 >= (if old.v_pending_unread()
        < quic::conn::B_PUMP {
        old.v_pending_unread()
    } else {
        quic::conn::B_PUMP as nat
    })) || (old.v_conn_spec().v_phase_spec() is Open && !(new.v_conn_spec().v_phase_spec() is Open))
    &&& old.v_conn_spec().v_stream_backlog() ==> prog.2 >= 1
    &&& old.v_has_backlog_spec() ==> new.v_backlog_measure() < old.v_backlog_measure()
}

/// `pump_backlog`: its last call is `settle` (h3's pump, a closed connection's CRYPTO bytes dropped, the key slots
/// synced), from the state `m` the backlog step left; with the step's progress, `pump_step` follows.
pub proof fn lemma_pump_composes(
    old: SpecQuicServer,
    now: u64,
    r: SpecRand,
    m: SpecQuicServer,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
    prog: (nat, nat, nat),
)
    requires
        qs_ensures_settle(m, new, Seq::empty(), ev),
        pump_progress(old, new, prog),
        ev.len() <= quic::h3_server_api::h3s_pump_ev_cap(),
        // N7 (COORD-R3b): the steps before `settle` admitted at most the stash's path.
        qs_paths(m).subset_of(qs_paths(old)),
        // N9 (SCT-R10): the backlog step issued from the draws only.
        quic::conn::conn_cids_by(old.v_conn_spec(), m.v_conn_spec(), crate::api_spec::qs_view::qs_rand_cids(r)),
        h3s_held_ok(new.h3s),
    ensures
        pump_step(old, now, r, new, ev, prog),
{
    reveal(pump_step);
    crate::qsg::paths::lemma_settle_paths(m, new, Seq::empty(), ev);
    crate::qsg::paths::lemma_qs_paths_same(m, new);
    crate::cids::lemma_settle_cids(m, new, Seq::empty(), ev);
    quic::conn::lemma_cids_by_trans(old.h3s.conn, m.h3s.conn, new.h3s.conn, crate::api_spec::qs_view::qs_rand_cids(r));
}

} // verus!

verus! {

// =====================================================================================================================
// Cost and memory: QuicServerApi's constants cover the calls it makes (RCA C23; Task 23, rulings (b)/(c))
// =====================================================================================================================

/// The calls one `QuicServerApi` call may make (the envelope `QuicServerG`'s fill stays within): at most `QS_CALLS`
/// `H3ServerApi` and `TlsApi` calls, on at most `QS_BYTES · (d + 1)` units in all for a call on `d` units, and every
/// `H3ServerApi::pump` charging per held event a glue call (`x_h3s_pump`).
pub const QS_CALLS: u64 = 8;

pub const QS_BYTES: u64 = 2;

/// Each constant covers its callees' at the envelope (the glue's calls at the glue's largest size, `mem_h3s`).
pub proof fn lemma_qs_cost_covers()
    ensures
        QS_BYTES * (c_h3s_byte() + x_h3s_call(mem_h3s()) + tls::api::c_tls_byte()) <= crate::api::c_qs_byte(),
        QS_CALLS * (x_h3s_bytes(1, mem_h3s()) + tls::api::x_tls_on_crypto(1)) <= crate::api::c_qs_unit(),
        QS_CALLS * c_h3s_level() <= crate::api::c_qs_level(),
{
    lemma_h3s_cost_values();
    tls::api::lemma_tls_cost_values();
    crate::api::lemma_qs_cost_values();
    assert(h3::api::cost_log2(0x164_0000) == 24) by (compute);
}

/// T7 bottom-up: the connection's cap holds the glue's (its connection and h3 included), TLS's and its own (the
/// stash's datagram, the key slots, the TLS call log: 1 MiB).
pub proof fn lemma_qs_mem_parts()
    ensures
        mem_h3s() + tls::api::mem_tls() + 0x10_0000 <= crate::api::mem_qs(),
{
    lemma_h3s_cost_values();
    tls::api::lemma_tls_cost_values();
    crate::api::lemma_qs_cost_values();
}

} // verus!

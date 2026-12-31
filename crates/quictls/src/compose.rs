//! `QuicServerApi`'s composition (design §7.1, §9.10; SC-4, Task 23): the relations of the calls `QuicServerG` makes,
//! in order, imply `QuicServerApi`'s step relations (api_spec/qs_step.rs). The calls are `H3ServerApi`'s (the
//! connection's only door, `h3s_step_*`) and the glue's own steps. The glue's own steps are today's private
//! `QuicServer` fns, whose ensures stand in as `qs_ensures_*` (TLS through `TlsApi`):
//! `tls_step`, `refeed`, `feed`, `settle`, and the key sync after an `H3ServerApi` call. A step relation that does not
//! follow from its calls fails here, before `QuicServerG`'s body (a fill) exists.
//!
//! Each lemma derives the step relation's own `qs_ensures_<op>` clauses from the calls (`settle`'s or the key
//! sync's postcondition, and `H3ServerApi`'s relation), so none takes its conclusion as a premise. A named premise that
//! is the fill's, not a trait's: the protection of `transmit`'s datagram under the held keys (`qs_ensures_transmit`'s
//! clauses). `accept`, `receive` and `pump_backlog` compose over the glue's own steps, so their step
//! relations are derived where those are proved: `qsg::accept::lemma_accepted_ok`, `qsg::receive`'s `receive`,
//! `qsg::pump::lemma_pump_post`.
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::api_spec::qs_ensures::*;
use crate::api_spec::qs_kp::*;
#[cfg(verus_keep_ghost)]
use quic::conn::conn_table_stuck;
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
use h3::message::SpecResponse;
#[allow(unused_imports)]
use quic::api_spec::conn_vocab::*;
#[allow(unused_imports)]
use quic::api_spec::h3s_compose::*;
#[allow(unused_imports)]
use quic::api_spec::h3s_ensures::*;
use quic::datagram::{PathId, SpecOutDatagram};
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
pub open spec fn tx_pre(old: SpecQuicServer, m: SpecQuicServer, now: u64, sends: bool) -> bool {
    qs_poll_close(qs_updated(old, now, sends), m, now)
}

/// `m` with the key phase and secrets of `i`.
pub open spec fn with_kp(m: SpecQuicServer, i: SpecQuicServer) -> SpecQuicServer {
    SpecQuicServer { kp: i.kp, sec: i.sec, ..m }
}

/// AEAD_LIMIT_REACHED is due or not whether or not our key update is made first: an update that may be made leaves the
/// confidentiality limit's half false on both sides of it, and moves no count of failures.
pub proof fn lemma_close_then_update(v: SpecQuicServer, m: SpecQuicServer, now: u64, sends: bool)
    requires
        qs_poll_close(v, m, now),
    ensures
        tx_pre(v, with_kp(m, qs_updated(v, now, sends)), now, sends),
        !sends ==> with_kp(m, qs_updated(v, now, sends)) == m,
{
    reveal(tx_pre);
    let i = qs_updated(v, now, sends);
    assert(qs_close_due(i, now) == qs_close_due(v, now));
    assert(!sends ==> with_kp(m, i) =~= m);
    if !(qs_close_due(v, now) && v.h3s.conn.v_phase_spec() is Open) && !conn_table_stuck(v.h3s.conn) {
        assert(with_kp(m, i) =~= i);
    } else {
        assert(with_kp(m, i) =~= SpecQuicServer { h3s: m.h3s, ..i });
        // a phase just begun has sealed nothing
        assert(gen_told(i, now)) by {
            reveal(gen_told);
        }
    }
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
        tx_pre(old, m, now, r is Some),
        qs_tx_kp(m, now, new, r, out),
        h3s_held_ok(new.h3s),
        crate::api_spec::qs_view::h3_on(new),
        quic::api_spec::p4d_pipe::pn_inv(new.v_conn_spec()),
        v_tls_sent(new),
        crate::api_spec::qs_sealed::tx_sealed(old, now, new, r is Some, out),
        crate::api_spec::qs_sealed::tx_turned(old, now, new, r is Some),
        crate::api_spec::qs_credit::log_credit(new.tls.cfg, new.tls.tp, new.log, new.v_conn_spec().v_out_log()),
        quic::rfc_conn::ids_logged(new.v_conn_spec()),
        quic::api_spec::conn_fed::trs_lawful(new.v_conn_spec()),
        quic::api_spec::numbered::numbered(old.v_conn_spec()),
        quic::api_spec::p9c::closes_ok(new.v_conn_spec()),
        crate::api_spec::qs_link::rx_pkts(new.v_conn_spec()) == crate::api_spec::qs_acts::got_pkts(new.log),
        crate::api_spec::qs_gone::timer_told(old),
        both_kept(old.v_conn_spec(), new.v_conn_spec()),
        quic::conn::conn_ld_ok(old.v_conn_spec()) && quic::conn::conn_ld_ok(new.v_conn_spec()),
        crate::api_spec::qs_nums::live_ahead(old),
        crate::api_spec::qs_ate::flight_shown(old, new),
    ensures
        transmit_step(old, now, new, r, out),
{
    reveal(tx_pre);
    reveal(transmit_step);
    reveal(quic::api_spec::h3s_compose::h3s_step_transmit);
    assert(!quic::conn::v_has_records(old.h3s.conn) ==> !quic::conn::v_has_records(m.h3s.conn)) by {
        reveal(quic::api_spec::conn_step::conn_step_close);
    }
    assert(!quic::conn::v_has_records(old.h3s.conn) ==> !quic::conn::v_has_records(new.h3s.conn)) by {
        reveal(crate::api_spec::qs_kp::qs_tx_kp);
    }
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
        quic::api_spec::conn_fed::trs_lawful(new.v_conn_spec()),
        h3s_step_on_timeout(old.h3s, new.h3s, now, rand, Seq::empty(), ev),
        new == (SpecQuicServer { h3s: new.h3s, keys: new.keys, kp: new.kp, sec: new.sec, ..old }),
        qs_kp_timeout(old, new, now),
        keys_synced(new),
        h3s_held_ok(new.h3s),
        crate::api_spec::qs_view::h3_on(new),
        crate::api_spec::qs_credit::few_told(new),
        crate::api_spec::qs_gone::timer_told(old),
        quic::conn::conn_ld_ok(old.v_conn_spec()) && quic::conn::conn_ld_ok(new.v_conn_spec()),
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
        crate::api_spec::qs_view::h3_on(new),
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
        crate::api_spec::qs_view::h3_on(new),
    ensures
        send_body_step(old, id, data, fin, new, ev, r),
{
    reveal(h3s_step_send_body);
    assert(qs_ensures_send_body(old, new, id, data, fin, Seq::empty(), ev, r));
    reveal(send_body_step);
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
    assert(h3::api::cost_log2(0xce_0700) == 23) by (compute);
}

/// T7: what the glue holds besides its connection and TLS: the parsed transport parameters (`TlsTp::lemma_wf`), its own
/// fields, and the stash's datagram. Their parser is not here: it lives only before there are streams, in their share
/// (`H3ServerApi::lemma_mem_early`).
pub open spec fn qsg_own_max() -> nat {
    quic::tp::tp_mem_max() + crate::qsg::QSG_OWN_BYTES as nat + quic::aead::MAX_UDP_PAYLOAD as nat
}

/// T7 bottom-up: the connection's cap holds the glue's (its connection and h3 included), TLS's and its own.
pub proof fn lemma_qs_mem_parts()
    ensures
        qsg_own_max() == 67_643,
        quic::tp_ids::mem_ids() + quic::tp::tp_mem_max() <= quic::streams::STREAMS_MEM_CAP,
        mem_h3s() + tls::api::mem_tls() + qsg_own_max() <= crate::api::mem_qs(),
{
    lemma_h3s_cost_values();
    tls::api::lemma_tls_cost_values();
    crate::api::lemma_qs_cost_values();
    assert(qsg_own_max() == 67_643) by (compute);
    assert(quic::tp_ids::mem_ids() + quic::tp::tp_mem_max() <= quic::streams::STREAMS_MEM_CAP) by (compute);
}

} // verus!

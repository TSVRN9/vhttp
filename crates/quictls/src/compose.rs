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
use crate::api_spec::qs_step::*;
use crate::api_spec::qs_view::*;
use h3::message::SpecResponse;
use quic::aead::SpecKeyPair;
use quic::api_spec::conn_view::SpecConn;
#[allow(unused_imports)]
use quic::api_spec::conn_vocab::*;
#[allow(unused_imports)]
use quic::api_spec::h3s_compose::*;
#[allow(unused_imports)]
use quic::api_spec::h3s_ensures::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::pipe_step::accept_datagram_step;
use quic::datagram::{PathId, SpecOutDatagram};
use quic::h3_server_api::SendError;
use quic::h3s_event::AppEvent;
#[allow(unused_imports)]
use quic::payload::PacketKind;
use quic::tp::TransportParams;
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

/// `receive`: `H3ServerApi::receive` (the pipeline; only the glue moves), the TLS step, the refeed when TLS completed
/// on this datagram (`H3ServerApi::refeed`, then the 1-RTT feed), the stash rule, then `settle`.
pub proof fn lemma_receive_composes(
    old: SpecQuicServer,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    s1: SpecQuicServer,
    s2: SpecQuicServer,
    s2b: SpecQuicServer,
    s3: SpecQuicServer,
    ok: bool,
    w: SpecQuicServer,
    wb: Seq<u8>,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
)
    requires
        h3s_step_receive(old.h3s, old.keys, d, path, now, r.conn, s1.h3s),
        s1 == (SpecQuicServer { h3s: s1.h3s, ..old }),
        qs_ensures_tls_step(s1, s2, now, r, feed_max(d)),
        s2.stash == s1.stash,
        !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) ==> {
            &&& qs_ensures_refeed(s2, s3, d, path, now, r, feed_max(d))
            &&& h3s_step_refeed(s2.h3s, s2.keys, d, path, now, r.refeed, s2b.h3s)
            &&& s2b == (SpecQuicServer { h3s: s2b.h3s, ..s2 })
            &&& qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, feed_max(d), ok, w, wb)
            &&& s3.stash == s2.stash
        },
        !(!old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt)) ==> s2b == s2
            && s3 == s2,
        qs_ensures_settle(SpecQuicServer { stash: stash_after(s3, d, path), ..s3 }, new, Seq::empty(), ev),
        ev.len() <= quic::h3_server_api::h3s_pump_ev_cap(),
        h3s_held_ok(new.h3s),
    ensures
        receive_step(old, d, path, now, r, new, ev),
{
    assert(new.stash == stash_after(s3, d, path));
    assert(receive_mid(old, d, path, now, r, new, ev, s1, s2, s2b, s3));
    reveal(receive_step);
}

/// `accept`: `H3ServerApi::accept` under the Initial keys alone (RFC 9001 §5.2; a refusal accepts nothing), the glue
/// around the new connection (`accept_fresh`), TLS's first step on its CRYPTO data, then `settle`.
pub proof fn lemma_accept_composes(
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    tp: TransportParams,
    k: Seq<Option<SpecKeyPair>>,
    c: Option<SpecConn>,
    s1: SpecQuicServer,
    s2: SpecQuicServer,
    res: Option<SpecQuicServer>,
    ev: Seq<AppEvent>,
)
    requires
        k.len() == 3 && k[1] is None && k[2] is None,
        accept_datagram_step(d, path, now, r.conn, tp, k, c),
        c is None ==> res is None && ev == Seq::<AppEvent>::empty(),
        c matches Some(cc) ==> {
            &&& accept_fresh(s1, cc)
            &&& s1.keys == k
            &&& qs_ensures_tls_step(s1, s2, now, r, d.len())
            &&& s2.stash == s1.stash
            &&& res matches Some(q) && qs_ensures_settle(s2, q, Seq::empty(), ev)
        },
        ev.len() <= quic::h3_server_api::h3s_pump_ev_cap(),
        res matches Some(q) ==> h3s_held_ok(q.h3s),
    ensures
        accepted_ok(d, path, now, r, tp, res, ev),
{
    if let Some(cc) = c {
        let q = res->Some_0;
        assert(accept_mid(d, path, now, r, tp, q, ev, k, cc, s1, s2));
    } else {
        assert(Seq::<AppEvent>::empty().subrange(0, 0) =~= Seq::<AppEvent>::empty());
    }
    reveal(accepted_ok);
}

/// `transmit`: `H3ServerApi::transmit` (the connection's `poll_transmit`), its datagram protected under the keys held,
/// the key slots synced; only the glue and the key slots move. The protection is the glue's own step
/// (`qs_ensures_transmit`'s clauses: `rfc_protect_datagram` of the logged datagram; fill QT-*).
pub proof fn lemma_transmit_composes(
    old: SpecQuicServer,
    now: u64,
    new: SpecQuicServer,
    dg: Option<SpecOutDatagram>,
    r: Option<PathId>,
    out: Seq<u8>,
)
    requires
        h3s_step_transmit(old.h3s, new.h3s, now, dg),
        r is Some <==> dg is Some,
        dg matches Some(x) ==> r == Some(x.path),
        qs_h3s_only(old, new),
        qs_ensures_transmit(old, new, now, Seq::empty(), out, r),
    ensures
        transmit_step(old, now, new, r, out),
{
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
        qs_h3s_only(old, new),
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
        // the steps before `settle` on an open connection, `m` their last state
        old.v_conn_spec().v_phase_spec() is Open ==> exists|v1: SpecQuicServer, v2: SpecQuicServer| #[trigger]
            pump_mid(old, now, r, new, ev, v1, v2, m),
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

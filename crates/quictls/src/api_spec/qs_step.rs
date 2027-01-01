//! `QuicServerApi`'s step relations (design §9.3, §9.10): each composes `H3ServerApi`'s steps (quic's h3s_compose.rs)
//! with the TLS glue's (today's `QuicServer::tls_step`/`refeed`/`settle` ensures, qs_ensures.rs), with frames.
//! `receive_step` is spike S8's shape over the real views. Composed relations are opaque (S8 finding 4).
//! TLS moves only by reading CRYPTO bytes (`tls_fed_by`, in `accepted_ok`, `receive_step` and `pump_step`; every other step
//! leaves it), from its start (`tls_accepted`), and those are the bytes that arrived (`v_tls_fed`, `QuicServerApi::lemma_wf`).
//! Named gap (a fill, not stated here): `accepted_ok`'s Retry clauses (§9.11, SH-9/QT).
use vstd::prelude::*;

#[allow(unused_imports)]
use super::qs_acts::*;
#[cfg(verus_keep_ghost)]
use super::qs_credit::{few_told, log_credit};
use super::qs_ensures::*;
use super::qs_heard::*;
use super::qs_kp::*;
use super::qs_late::*;
#[allow(unused_imports)]
use super::qs_taken::*;
#[cfg(verus_keep_ghost)]
use super::qs_gone::{gone_told, timer_told};
#[cfg(verus_keep_ghost)]
use super::qs_tls::ran_ok;
use super::qs_view::*;
use h3::message::SpecResponse;
use quic::aead::{SpecKeyPair, MAX_UDP_PAYLOAD};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::conn_paths_kept;
use quic::api_spec::conn_view::SpecConn;
#[allow(unused_imports)]
use quic::api_spec::conn_vocab::*;
use quic::api_spec::h3s_compose::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::pipe_step::{accept_datagram_step, allowed_accept_err};
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use quic::header::rfc_long_header;
#[allow(unused_imports)]
use quic::header::{LongType, SpecHeader};
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::keys::rfc_initial_keys;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_step::conn_step_backlog_step;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::p4d_pipe::h3s_step_refeed_kp;
use quic::datagram::{PathId, SpecOutDatagram};
use quic::h3_server_api::SendError;
#[cfg(verus_keep_ghost)]
use quic::h3_server_api::h3s_held_ok;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::tp::{rfc_transport_params, SpecTp};
use quic::tp::TransportParams;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::tp::spec_server_tp_bytes;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use tls::api::tls_start;
#[allow(unused_imports)]
use tls::api_spec::SpecTls;
use tls::flight::Level;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use tls::rfc8446_run::{lemma_fed_none, lemma_fed_one, lemma_fed_same, lemma_fed_trans, tls_fed_by};

verus! {

/// The CRYPTO bytes one TLS step may take per level: the datagram's own (`receive`'s `max`).
pub open spec fn feed_max(d: Seq<u8>) -> nat {
    if d.len() <= crate::glue::MAX_FEED {
        d.len()
    } else {
        crate::glue::MAX_FEED as nat
    }
}

/// Only the h3-over-QUIC glue and the key slots moved (a call that forwards to `H3ServerApi`, then forgets failed
/// keys and syncs discarded ones).
pub open spec fn qs_h3s_only(old: SpecQuicServer, new: SpecQuicServer) -> bool {
    new == (SpecQuicServer {
        h3s: new.h3s,
        keys: new.keys,
        kp: kp_synced(new.keys, old.kp),
        sec: sec_synced(new.keys, old.sec),
        ..old
    })
}

/// The handshake waits: it is not complete, the connection is open, and CRYPTO bytes that TLS will read are unread.
pub open spec fn hs_waits(s: SpecQuicServer) -> bool {
    !s.v_conn_spec().v_live(PacketKind::OneRtt) && s.v_conn_spec().v_phase_spec() is Open && s.v_crypto_pending_spec()
}

/// From `o` to `s` the client's handshake bytes received reach no further.
pub open spec fn crypto_stood(o: SpecQuicServer, s: SpecQuicServer) -> bool {
    &&& s.v_conn_spec().v_crypto_end_spec(PacketKind::Initial) <= o.v_conn_spec().v_crypto_end_spec(PacketKind::Initial)
    &&& s.v_conn_spec().v_crypto_end_spec(PacketKind::Handshake) <= o.v_conn_spec().v_crypto_end_spec(PacketKind::Handshake)
}

/// D13's stash rule, for the datagram `d` that `o` received and `s` is left by: one that leaves the handshake waiting
/// (`hs_waits`) is kept (its 1-RTT packets had no keys yet), if it came on a path the connection has: one from an address that no
/// packet opened from is anybody's, and holds nothing (docs/rca/2026-12-24-slot-before-open.md). The one kept before it gives way
/// only to one that brought handshake bytes further than any before: a datagram none of whose packets opened, which anyone can send
/// to the connection's ID, leaves it, and so does a copy. A handshake that waits no more clears the stash.
pub open spec fn stash_after(o: SpecQuicServer, s: SpecQuicServer, d: Seq<u8>, path: PathId) -> Option<(Seq<u8>, PathId)> {
    if !hs_waits(s) {
        None
    } else if o.stash is Some && crypto_stood(o, s) {
        o.stash
    } else if d.len() <= MAX_UDP_PAYLOAD && s.v_conn_spec().v_has_path(path) {
        Some((d, path))
    } else {
        None
    }
}

/// N6 (UNITS-C): the most events one `QuicServerApi` call returns. h3's glue sizes a pump's batch at 7 events per
/// stream event it feeds (`h3s_pump_ev_cap`: `7 * EV_CAP`, `h3s_drive::pump_core`), and each event-returning call runs
/// one pump: `settle`'s (`accept`, `receive`, `pump_backlog`), `H3ServerApi::on_timeout`'s or `on_reset_candidate`'s.
pub open spec fn qs_ev_cap() -> nat {
    qs_pumps_per_call() * quic::h3_server_api::h3s_pump_ev_cap()
}

/// The h3 pumps one event-returning `QuicServerApi` call composes (N6).
pub open spec fn qs_pumps_per_call() -> nat {
    1
}

/// `receive(d, path, now, r) -> ev`: today's `QuicServer::receive` ensures, and the composition above.
#[verifier::opaque]
pub open spec fn receive_step(
    old: SpecQuicServer,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
) -> bool {
    &&& qs_ensures_receive(old, new, d, path, now, r, Seq::empty(), ev)
    // What an open connection that stays open keeps, before and after.
    &&& old.v_conn_spec().v_phase_spec() is Open && new.v_conn_spec().v_phase_spec() is Open ==> both_kept(old.v_conn_spec(), new.v_conn_spec())
    &&& ev.len() <= qs_ev_cap()
    &&& exists|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer|
        #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c)
    // TLS moved by reading CRYPTO bytes alone.
    &&& tls_fed_by(old.tls, new.tls, r.tls)
    // The log stays one the RFC allows: its new packets are `d`'s, its new calls of TLS drew `r.tls`.
    &&& acts_ok(new.tls.cfg, new.tls.tp, new.log)
    // TLS is where the calls logged bring it, RFC 8446's server run, and answered what they give.
    &&& ran_ok(new.log, new.tls)
    // While it is open, nothing received must have ended it.
    &&& super::tls_broke::unbroken(new)
    // The streams the client allows us are those its log says.
    &&& few_told(new)
    &&& log_by(old.log, new.log, Some(d), r.tls)
    // ... and a packet taken after a call of TLS is a 1-RTT packet.
    &&& super::qs_late::fed_then_app(old.log, new.log)
    // The packets the connection processed are those of its log.
    &&& crate::api_spec::qs_link::rx_pkts(new.v_conn_spec()) == got_pkts(new.log)
    // Its path table keeps its invariant, before and after, so the active path is held (`conn_fed::trs_lawful`; RFC 9000 §8.1).
    &&& quic::api_spec::conn_fed::trs_lawful(old.v_conn_spec()) && quic::api_spec::conn_fed::trs_lawful(new.v_conn_spec())
    // RFC 9000 §8.1: a Handshake packet processed validated the address of the handshake's path.
    &&& new.v_conn_spec().v_phase_spec() is Open ==> quic::api_spec::conn_fed::hs_validated(new.v_conn_spec())
    // RFC 9001 §4.9: which packet number spaces it gave up is told by its log too.
    &&& gone_told(new)
    &&& h3s_held_ok(new.h3s)
    // RFC 9002 §6: its recovery is where its history led, open or not (so what a closing period's probe timeout is made of is told).
    &&& quic::conn::conn_ld_ok(old.v_conn_spec()) && quic::conn::conn_ld_ok(new.v_conn_spec())
    // RFC 9002 §6.2.1: what the loss detection timer reads was told by its log.
    &&& timer_told(old)
    // While it is open and TLS gave the 1-RTT keys, it holds them (so the integrity limit is counted: `qsg/limit.rs`).
    &&& super::qs_keyed::keyed(new)
    // Once TLS's handshake is complete, it reads 1-RTT packets (RFC 9001 §5.7).
    &&& new.h3s.conn.v_phase_spec() is Open && new.tls.hs.phase is Complete ==> new.h3s.conn.v_live(PacketKind::OneRtt)
    // RFC 9000 §7.4: the client's parameters it goes by are those TLS has from it, also once it has ended.
    &&& peer_told(new.h3s.conn, new.tls)
}

/// The datagram kept after `receive` is `stash_after`'s. `receive_step` also lets the server keep none (RFC 9001 §5.7 leaves
/// keeping it to us): `receive` does that only where its caller asks it to.
#[verifier::opaque]
pub open spec fn stash_kept(
    old: SpecQuicServer,
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
) -> bool {
    exists|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer|
        #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c)
            && new.stash == stash_after(old, s3c, d, path)
}

/// `a` and `b` are connections as `quic::api::conn::conn_inv` keeps them: every invariant of theirs may be read off the step.
#[verifier::opaque]
pub open spec fn both_kept(a: SpecConn, b: SpecConn) -> bool {
    quic::api::conn::conn_inv(a) && quic::api::conn::conn_inv(b)
}

/// `transmit(now, out) -> r`: the connection's `poll_transmit` through `H3ServerApi`, protected under the keys held
/// (today's ensures: `out` is `rfc_protect_datagram` of the logged datagram); only the glue and key slots move.
#[verifier::opaque]
pub open spec fn transmit_step(
    old: SpecQuicServer,
    now: u64,
    new: SpecQuicServer,
    r: Option<PathId>,
    out: Seq<u8>,
) -> bool {
    &&& exists|m: SpecQuicServer| #[trigger] qs_poll_close(qs_updated(old, now, r is Some), m, now) && qs_tx_kp(m, now, new, r, out)
    // C34 (ruling COORD-R6): every request h3 lets the application answer is held, every byte h3 emitted sent or queued.
    // A send leaves recovery's queue empty, if it was: it gives up a packet only then, and takes it in at once.
    &&& !quic::conn::v_has_records(old.h3s.conn) ==> !quic::conn::v_has_records(new.h3s.conn)
    &&& h3s_held_ok(new.h3s)
    // HTTP/3 of an open connection has started and been told all that the streams had for it.
    &&& h3_on(new)
    // RFC 9000 §12.3, RFC 9001 §6.6: every packet logged so far has a number of its own, in order, under its level's cap.
    &&& quic::api_spec::p4d_pipe::pn_inv(new.v_conn_spec())
    // RFC 9001 §4: every CRYPTO frame logged so far carries what TLS's record has sent at its level, at its offset.
    &&& v_tls_sent(new)
    // RFC 9001 §5.3, §6.1: the bytes are the packets logged, under the keys the log gives their level and generation.
    &&& super::qs_sealed::tx_sealed(old, now, new, r is Some, out)
    // RFC 9001 §6.1: when our own key update may begin.
    &&& super::qs_sealed::tx_turned(old, now, new, r is Some)
    // RFC 9000 §4.1, §4.6: all it has sent is within the credit the client gave, by the packets and the ClientHello in its log.
    &&& log_credit(new.tls.cfg, new.tls.tp, new.log, new.v_conn_spec().v_out_log())
    // RFC 9000 §5.1.1: the connection IDs it has issued are numbered in order.
    &&& quic::rfc_conn::ids_logged(new.v_conn_spec())
    // RFC 9000 §8.1: every path's history is within the anti-amplification limit.
    &&& quic::api_spec::conn_fed::trs_lawful(new.v_conn_spec())
    // RFC 9000 §12.3: each space's packets were numbered from 0 on, without a gap.
    &&& quic::api_spec::numbered::numbered(old.v_conn_spec())
    // RFC 9000 §10.2: an open connection has sent no close.
    &&& quic::api_spec::p9c::closes_ok(new.v_conn_spec())
    // The packets the connection processed are those of its log.
    &&& crate::api_spec::qs_link::rx_pkts(new.v_conn_spec()) == got_pkts(new.log)
    // RFC 9002 §7.6.1: the max_ack_delay by which persistent congestion is judged is the one that its log tells.
    // RFC 9001 §4.9: no space in use of an open connection had its keys discarded.
    &&& super::qs_nums::live_ahead(old)
    &&& timer_told(old)
    // What each connection keeps, `new`'s `out_log` with the datagram in it among it.
    &&& both_kept(old.v_conn_spec(), new.v_conn_spec())
    // RFC 9002 §6: its recovery is where its history led, open or not (so what a closing period's probe timeout is made of is told).
    &&& quic::conn::conn_ld_ok(old.v_conn_spec()) && quic::conn::conn_ld_ok(new.v_conn_spec())
    // What may carry the ServerHello leaves a connection that wrote its flight.
    &&& super::qs_ate::flight_shown(old, new)
}

/// What a transmit says of the datagrams that may carry the ServerHello (stated here for the rlimit of those who need
/// only this).
pub proof fn lemma_step_flight(old: SpecQuicServer, now: u64, new: SpecQuicServer, r: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, r, out),
    ensures
        super::qs_ate::flight_shown(old, new),
{
    reveal(transmit_step);
}

/// What a transmit says of what each connection keeps (likewise).
pub proof fn lemma_step_kept(old: SpecQuicServer, now: u64, new: SpecQuicServer, r: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, r, out),
    ensures
        both_kept(old.v_conn_spec(), new.v_conn_spec()),
{
    reveal(transmit_step);
}

/// ... and a connection that sent is not Closed.
pub proof fn lemma_step_open(old: SpecQuicServer, now: u64, new: SpecQuicServer, path: PathId, out: Seq<u8>)
    requires
        transmit_step(old, now, new, Some(path), out),
    ensures
        !(new.v_conn_spec().v_phase_spec() is Closed),
{
    let m = lemma_step_polled(old, now, new, path, out);
    reveal(super::qs_kp::qs_tx_kp);
    let dg = choose|dg: Option<quic::datagram::SpecOutDatagram>| #[trigger] quic::api_spec::h3s_compose::h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (Some(path) is Some <==> dg is Some) && (dg matches Some(x) ==> Some(path) == Some(x.path));
    lemma_h3_open(m.h3s, new.h3s, now, dg->Some_0);
}

proof fn lemma_h3_open(a: quic::api_spec::h3s_view::SpecH3Server, b: quic::api_spec::h3s_view::SpecH3Server, now: u64, d: quic::datagram::SpecOutDatagram)
    requires
        quic::api_spec::h3s_compose::h3s_step_transmit(a, b, now, Some(d)),
    ensures
        !(b.conn.v_phase_spec() is Closed),
{
    hide(quic::api_spec::conn_step::conn_step_poll_transmit);
    reveal(quic::api_spec::h3s_compose::h3s_step_transmit);
    lemma_poll_open(a.conn, b.conn, now, d);
}

/// A poll that gave a datagram left the connection not Closed.
proof fn lemma_poll_open(a: quic::api_spec::conn_view::SpecConn, b: quic::api_spec::conn_view::SpecConn, now: u64, d: quic::datagram::SpecOutDatagram)
    requires
        quic::api_spec::conn_step::conn_step_poll_transmit(a, b, now, Some(d)),
    ensures
        !(b.v_phase_spec() is Closed),
{
}

/// The state a transmit polled from.
proof fn lemma_step_polled(old: SpecQuicServer, now: u64, new: SpecQuicServer, path: PathId, out: Seq<u8>) -> (m: SpecQuicServer)
    requires
        transmit_step(old, now, new, Some(path), out),
    ensures
        super::qs_kp::qs_tx_kp(m, now, new, Some(path), out),
{
    reveal(transmit_step);
    let i = super::qs_kp::qs_updated(old, now, true);
    choose|m: SpecQuicServer| #[trigger] super::qs_kp::qs_poll_close(i, m, now) && super::qs_kp::qs_tx_kp(m, now, new, Some(path), out)
}

/// What a transmit says of its seal (stated here for the rlimit of those who need only this).
pub proof fn lemma_step_sealed(old: SpecQuicServer, now: u64, new: SpecQuicServer, path: PathId, out: Seq<u8>)
    requires
        transmit_step(old, now, new, Some(path), out),
    ensures
        ({
            let ps = new.h3s.conn.v_out_log().last().packets;
            let v = qs_updated(old, now, true);
            &&& out == super::qs_sealed::sealed_all(ps, v)
            &&& super::qs_sealed::sealed_under(new.log, ps, v)
            &&& super::qs_sealed::sealed_in_use(ps, old)
        }),
        super::qs_nums::nums_told(old),
{
    reveal(transmit_step);
    reveal(super::qs_sealed::tx_sealed);
}

/// Every datagram logged after a transmit has its destination ID's spin bit (RFC 9000 §17.4).
pub proof fn lemma_step_spun(old: SpecQuicServer, now: u64, new: SpecQuicServer, r: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, r, out),
    ensures
        quic::conn::log_spun(new.h3s.conn.v_out_log(), new.h3s.conn.paths.spin),
{
    reveal(transmit_step);
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(qs_updated(old, now, r is Some), m, now) && super::qs_kp::qs_tx_kp(m, now, new, r, out);
    reveal(super::qs_kp::qs_tx_kp);
    let dg = choose|dg: Option<quic::datagram::SpecOutDatagram>| #[trigger] quic::api_spec::h3s_compose::h3s_step_transmit(m.h3s, new.h3s, now, dg) && (r is Some <==> dg is Some)
        && (dg matches Some(x) ==> r == Some(x.path));
    crate::qsg::steps::lemma_transmit_facts(m.h3s, new.h3s, now, dg);
}

/// A RESET_STREAM with H3_REQUEST_REJECTED in the datagram sent is of a stream HTTP/3 wrote nothing on (RFC 9114 §4.1.1).
pub proof fn lemma_step_unsaid(old: SpecQuicServer, now: u64, new: SpecQuicServer, path: PathId, out: Seq<u8>)
    requires
        transmit_step(old, now, new, Some(path), out),
    ensures
        quic::h3s_rejects::packets_unsaid(old.h3s.emitted, new.h3s.conn.v_out_log().last().packets),
        new.h3s.emitted == old.h3s.emitted,
{
    reveal(transmit_step);
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(qs_updated(old, now, true), m, now) && super::qs_kp::qs_tx_kp(m, now, new, Some(path), out);
    reveal(super::qs_kp::qs_tx_kp);
    let dg = choose|dg: Option<quic::datagram::SpecOutDatagram>| #[trigger] quic::api_spec::h3s_compose::h3s_step_transmit(m.h3s, new.h3s, now, dg) && dg is Some
        && (dg matches Some(x) ==> Some(path) == Some(x.path));
    reveal(quic::api_spec::h3s_compose::h3s_step_transmit);
    assert(new.h3s.conn.v_out_log().last() == dg->0);
}

/// `accept`'s fresh glue state around the accepted connection `c`: TLS at its start, its transport parameters the
/// connection's own as a client reads them, nothing fed, no stash, no log.
pub open spec fn accept_fresh(s: SpecQuicServer, c: SpecConn) -> bool {
    &&& s.v_conn_spec() == c
    &&& rfc_transport_params(s.tls.tp, false) == Ok::<SpecTp, u64>(c.hs.local_tp@)
    &&& s.level is Initial
    &&& s.init_end == 0
    &&& s.fed_i == 0
    &&& s.fed_h == 0
    &&& s.stash is None
    // no call of TLS yet
    &&& forall|i: int| 0 <= i < s.log.len() ==> !crate::api_spec::qs_acts::is_tls(#[trigger] s.log[i])
    // TLS is at its start with the transport parameters this server sends (RFC 9001 §8.2).
    &&& tls_start(s.tls, s.tls.cfg, spec_server_tp_bytes(c.hs.local_tp@))
    // and RFC 9000 §18 reads them back
    &&& quic::tp::rfc_transport_params(spec_server_tp_bytes(c.hs.local_tp@), false) == Ok::<quic::tp::SpecTp, u64>(c.hs.local_tp@)
    // Nothing heard on any stream, nothing written, h3 new.
    &&& quic::h3_server_api::h3s_fresh(s.h3s)
    &&& forall|j: u64| #[trigger] s.h3s.v_heard(j) == Seq::<u8>::empty()
    &&& forall|j: u64| #[trigger] s.h3s.v_emitted(j) == Seq::<u8>::empty()
}

/// One feed is a TLS run.
pub proof fn lemma_feed_tls(o: SpecQuicServer, n: SpecQuicServer, l: Level, now: u64, r: SpecRand, was: bool, max: nat,
    ok: bool, w: SpecQuicServer, wb: Seq<u8>)
    requires
        qs_ensures_feed(o, n, l, now, r, was, max, ok, w, wb),
    ensures
        tls_fed_by(o.tls, n.tls, r.tls),
{
    hide(tls::api_spec::tls_next);
    lemma_fed_none(o.tls, r.tls);
    lemma_fed_one(o.tls, l, wb, r.tls);
}

/// `receive_step`'s TLS clause, from its intermediate states.
#[verifier::spinoff_prover]
pub proof fn lemma_receive_tls(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
    s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        tls_fed_by(old.tls, new.tls, r.tls),
{
    hide(qs_ensures_feed);
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        let (ok, w, wb) = choose|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
            qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, feed_max(d), ok, w, wb);
        lemma_feed_tls(s2b, s3, Level::OneRtt, now, r, true, feed_max(d), ok, w, wb);
        lemma_fed_trans(old.tls, s2.tls, s3.tls, r.tls);
    }
}

/// `receive_step`'s clauses on the log, from its intermediate states.
#[verifier::spinoff_prover]
pub proof fn lemma_receive_heard(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer,
    ev: Seq<AppEvent>, s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
    s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        log_by(old.log, new.log, Some(d), r.tls),
        acts_ok(new.tls.cfg, new.tls.tp, new.log),
{
    reveal(rx_logged);
    lemma_rx_by(old.log, s1.log, d, r.tls);
    lemma_by_trans(old.log, s1.log, s2.log, Some(d), r.tls);
    if !old.v_conn_spec().v_live(PacketKind::OneRtt) && s2.v_conn_spec().v_live(PacketKind::OneRtt) {
        lemma_rx_by(s2.log, s2b.log, d, r.tls);
        lemma_by_trans(s2.log, s2b.log, s3.log, Some(d), r.tls);
        lemma_by_trans(old.log, s2.log, s3.log, Some(d), r.tls);
    }
}

/// `accepted_ok`'s clauses on the log, from its intermediate states.
pub proof fn lemma_accept_heard(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer,
    ev: Seq<AppEvent>, k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer)
    requires
        accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2),
    ensures
        born_by(q.log, d, r.tls),
        acts_ok(q.tls.cfg, q.tls.tp, q.log),
{
    reveal(accept_mid_kp);
    reveal(accept_keys_ok);
    reveal(born_logged);
    reveal(born_by);
    let a = seq![crate::glue::TlsCall::Born { odcid: crate::cids::initial_od(d)->Some_0 }];
    lemma_rx_by(a, s1.log, d, r.tls);
    lemma_by_trans(a, s1.log, s2.log, Some(d), r.tls);
    lemma_first_by(s1.log, s2.log, Some(d), r.tls, crate::cids::initial_od(d)->Some_0);
}

/// `t` is where the datagram that opens a connection leaves TLS: from its start, with the transport parameters `t.tp`
/// that this server sends, by reading CRYPTO bytes alone.
pub open spec fn tls_accepted(t: SpecTls, rand: Seq<u8>) -> bool {
    exists|t0: SpecTls| #[trigger] tls_start(t0, t.cfg, t.tp) && tls_fed_by(t0, t, rand)
}

/// `accepted_ok`'s TLS clause, from its intermediate states.
pub proof fn lemma_accept_tls(d: Seq<u8>, path: PathId, now: u64, r: SpecRand, tp: TransportParams, q: SpecQuicServer,
    ev: Seq<AppEvent>, k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer)
    requires
        accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2),
    ensures
        tls_accepted(q.tls, r.tls),
        q.tls.tp == spec_server_tp_bytes(c.hs.local_tp@),
{
    reveal(accept_mid_kp);
    lemma_fed_same(s1.tls, q.tls, r.tls);
    assert(tls_start(s1.tls, q.tls.cfg, q.tls.tp));
}

/// The Initial keys of the client's datagram `d` (RFC 9001 §5.2: from the Destination Connection ID of its first Initial),
/// in the key slots of a fresh connection.
#[verifier::opaque]
pub open spec fn accept_keys(d: Seq<u8>) -> Seq<Option<SpecKeyPair>> {
    seq![
        match rfc_long_header(d) {
            Some(SpecHeader::Long { ty: LongType::Initial, dcid, .. }) => Some(rfc_initial_keys(dcid)),
            _ => None,
        },
        None,
        None,
    ]
}

/// `accept(d, path, now, r, tp) -> (q, ev)`: today's ensures; and a connection only through `accept_datagram` under
/// the Initial keys (`keys[0]` only, RFC 9001 §5.2), then TLS's first step, then `settle`.
#[verifier::opaque]
pub open spec fn accepted_ok(
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    tp: TransportParams,
    res: Option<SpecQuicServer>,
    ev: Seq<AppEvent>,
) -> bool {
    &&& qs_ensures_accept(d, path, now, r, tp, Seq::empty(), ev, res)
    // N6: one pump's events (`settle`), none when refused.
    &&& ev.len() <= qs_ev_cap()
    &&& res matches Some(q) ==> exists|k: Seq<Option<SpecKeyPair>>, c: SpecConn, s1: SpecQuicServer, s2: SpecQuicServer|
        #[trigger] accept_mid_kp(d, path, now, r, tp, q, ev, k, c, s1, s2)
    &&& res matches Some(q) ==> tls_accepted(q.tls, r.tls)
    // TLS is where the calls logged bring it (RFC 8446's server run).
    &&& res matches Some(q) ==> ran_ok(q.log, q.tls)
    // While it is open, nothing received must have ended it.
    &&& res matches Some(q) ==> super::tls_broke::unbroken(q)
    // The streams the client allows us are those its log says.
    &&& res matches Some(q) ==> few_told(q)
    // The packets the connection processed are those of its log.
    &&& res matches Some(q) ==> crate::api_spec::qs_link::rx_pkts(q.v_conn_spec()) == got_pkts(q.log)
    // RFC 9001 §4.9: which packet number spaces it gave up is told by its log too.
    &&& res matches Some(q) ==> gone_told(q)
    // The log is one the RFC allows, from the client's first Initial on (`born_by`).
    &&& res matches Some(q) ==> acts_ok(q.tls.cfg, q.tls.tp, q.log) && born_by(q.log, d, r.tls)
    // Refused only for a reason of `allowed_accept_err`.
    &&& res is None ==> allowed_accept_err(d, tp, accept_keys(d))
    // C34 (ruling COORD-R6): nothing owed yet is lost.
    &&& res matches Some(q) ==> h3s_held_ok(q.h3s)
    // RFC 9000 §7.4: the client's parameters it goes by are those TLS has from it, also once it has ended.
    &&& res matches Some(q) ==> peer_told(q.h3s.conn, q.tls)
    // Its path table keeps its invariant (`conn_fed::trs_lawful`): each event of each path's history was allowed when it happened.
    &&& res matches Some(q) ==> quic::api_spec::conn_fed::trs_lawful(q.v_conn_spec())
    // RFC 9002 §6: and its recovery is where its history led, open or not.
    &&& res matches Some(q) ==> quic::conn::conn_ld_ok(q.v_conn_spec())
    // Its path table keeps its invariant: each path's history is one that was allowed (`conn_fed::trs_lawful`; RFC 9000 §8.1).
    &&& res matches Some(q) ==> quic::api_spec::conn_fed::trs_lawful(q.v_conn_spec())
    &&& res matches Some(q) ==> (q.v_conn_spec().v_phase_spec() is Open ==> quic::api_spec::conn_fed::hs_validated(q.v_conn_spec()))
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-5.2
//# The secret used by clients to construct Initial packets uses the PRK
//# and the label "client in" as input to the HKDF-Expand-Label function
/// The Initial keys held are those of the Destination Connection ID of the client's first Initial.
#[verifier::opaque]
pub open spec fn accept_keys_ok(d: Seq<u8>, k: Seq<Option<SpecKeyPair>>) -> bool {
    crate::cids::initial_od(d) matches Some(od) && k[0] == Some(crate::keys::rfc_initial_keys(od))
}

pub open spec fn accept_mid(
    d: Seq<u8>,
    path: PathId,
    now: u64,
    r: SpecRand,
    tp: TransportParams,
    q: SpecQuicServer,
    ev: Seq<AppEvent>,
    k: Seq<Option<SpecKeyPair>>,
    c: SpecConn,
    s1: SpecQuicServer,
    s2: SpecQuicServer,
) -> bool {
    &&& k == accept_keys(d) && k.len() == 3 && k[1] is None && k[2] is None
    &&& accept_keys_ok(d, k)
    &&& accept_datagram_step(d, path, now, r.conn, tp, k, Some(c))
    &&& accept_fresh(s1, c)
    &&& s1.keys == k
    &&& qs_ensures_tls_step(s1, s2, now, r, d.len())
    // N7 (COORD-R3b): TLS's step keeps the stash (empty here).
    &&& s2.stash == s1.stash
    &&& qs_ensures_settle(s2, q, Seq::empty(), ev)
}

/// `on_timeout(now, rand) -> ev`: the glue's timers (connection, then pump), the key slots synced.
#[verifier::opaque]
pub open spec fn timeout_step(
    old: SpecQuicServer,
    now: u64,
    rand: Seq<u8>,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
) -> bool {
    &&& qs_ensures_on_timeout(old, new, now, rand, Seq::empty(), ev)
    // Its path table keeps its invariant, so the active path is held (`conn_fed::trs_lawful`; RFC 9000 §9).
    &&& quic::api_spec::conn_fed::trs_lawful(new.v_conn_spec())
    &&& ev.len() <= qs_ev_cap()
    &&& new == (SpecQuicServer { h3s: new.h3s, keys: new.keys, kp: new.kp, sec: new.sec, ..old })
    &&& qs_kp_timeout(old, new, now)
    &&& h3s_step_on_timeout(old.h3s, new.h3s, now, rand, Seq::empty(), ev)
    &&& h3s_held_ok(new.h3s)
    // HTTP/3 of an open connection has started and been told all that the streams had for it.
    &&& h3_on(new)
    // The streams the client allows us are those its log says.
    &&& few_told(new)
    // RFC 9002 §6.2.1: what the loss detection timer reads was told by its log.
    &&& timer_told(old)
    // RFC 9002 §6: its recovery is where its history led, open or not (so what a closing period's probe timeout is made of is told).
    &&& quic::conn::conn_ld_ok(old.v_conn_spec()) && quic::conn::conn_ld_ok(new.v_conn_spec())
}

/// `pump_backlog`'s CRYPTO feed: nothing when nothing waits to be fed, else one level's `feed` of at most `B_PUMP` bytes (`qs_ensures_feed`, whose
/// acceptance clause pins the code of a stop), a level TLS still reads (`pump_level`).
#[verifier::opaque]
pub open spec fn pump_feed(v1: SpecQuicServer, v2: SpecQuicServer, now: u64, r: SpecRand) -> bool {
    v2 == v1 && (v1.v_conn_spec().v_phase_spec() is Open ==> !v1.v_crypto_pending_spec()) || exists|l: Level, ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
        qs_ensures_feed(v1, v2, l, now, r, v1.v_conn_spec().v_live(PacketKind::OneRtt), quic::conn::B_PUMP as nat, ok, w, wb)
            && pump_level(v1, l)
}

/// 1-RTT once the handshake is complete; before that Initial while TLS is there, and Handshake until TLS has completed, once nothing waits
/// at Initial.
pub open spec fn pump_level(s: SpecQuicServer, l: Level) -> bool {
    if s.v_conn_spec().v_live(PacketKind::OneRtt) {
        l is OneRtt
    } else {
        l is Initial && s.level is Initial || l is Handshake && !(s.level is OneRtt) && (s.level is Initial ==> v_crypto_drained(s.v_conn_spec(), PacketKind::Initial))
    }
}

/// `pump_backlog`'s refeed of the stashed datagram `d` from `p` (as `receive_mid_kp`'s refeed): the pipeline under the
/// keys and key phase held (`s2b`), then the 1-RTT feed (`s3`).
pub open spec fn pump_refed(v2: SpecQuicServer, s3: SpecQuicServer, now: u64, r: SpecRand, d: Seq<u8>, p: PathId,
    s2b: SpecQuicServer) -> bool {
    &&& v2.stash == Some((d, p))
    &&& h3s_step_refeed_kp(v2.h3s, v2.keys, v2.kp, v2.failed_lh, qs_nn(v2), d, p, now, r.refeed, s2b.h3s, s2b.kp,
        s2b.failed_lh)
    &&& s2b.sec == sec_after(v2.kp, s2b.kp, v2.sec)
    &&& s2b == (SpecQuicServer { h3s: s2b.h3s, kp: s2b.kp, sec: s2b.sec, failed_lh: s2b.failed_lh, log: s2b.log, stash: None, ..v2 })
    &&& crate::api_spec::qs_taken::rx_logged(v2, s2b, d)
    // ... with what each packet made of loss recovery and the paths, one after another (row mm-rec-paths)
    &&& crate::api_spec::qs_ran::conn_moved(v2.h3s.conn, s2b.h3s.conn, v2.log, s2b.log, p)
    // under the 1-RTT keys alone, and one packet at most
    &&& only_app(v2.log, s2b.log)
    &&& crate::api_spec::qs_taken::one_got(v2.log, s2b.log)
    &&& super::tls_broke::tls_told(s2b, s3)
    // A refeed that leaves the connection alone took no packet.
    &&& s2b.h3s.conn == v2.h3s.conn ==> s2b.log == v2.log
    &&& qs_kp_glue(s2b, s3)
    &&& exists|ok: bool, w: SpecQuicServer, wb: Seq<u8>| #[trigger]
        qs_ensures_feed(s2b, s3, Level::OneRtt, now, r, true, d.len(), ok, w, wb)
}

/// `pump_backlog`'s refeed step: the stash kept or dropped and nothing else moved, or its datagram refed, then
/// AEAD_LIMIT_REACHED when due (RFC 9001 §6.6, `qs_aead_close`).
#[verifier::opaque]
pub open spec fn pump_refeed(v2: SpecQuicServer, v3: SpecQuicServer, now: u64, r: SpecRand) -> bool {
    ||| v3 == (SpecQuicServer { stash: v3.stash, ..v2 }) && (v3.stash == v2.stash || v3.stash is None)
    ||| exists|d: Seq<u8>, p: PathId, s2b: SpecQuicServer, s3: SpecQuicServer| #[trigger]
        pump_refed(v2, s3, now, r, d, p, s2b) && qs_aead_close(s3, v3, now)
}

/// `pump_backlog`'s intermediate states on an open connection: `v1` after `backlog_step` and the key sync, `v2` after
/// the CRYPTO feed, `v3` after the refeed and its AEAD_LIMIT_REACHED; then `settle`. Only the refeed opens packets
/// (`qs_kp_glue`).
pub open spec fn pump_mid(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>,
    v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer) -> bool {
    &&& conn_step_backlog_step(old.h3s.conn, v1.h3s.conn)
    // From here the connection's clock is the turn's: what the pump closes, it closes now (RFC 9000 §10.2).
    &&& v1.h3s.conn.now == quic::api_spec::ld_run::clamped(now, old.h3s.conn.now)
    &&& h3s_conn_only(old.h3s, v1.h3s)
    &&& v1 == (SpecQuicServer { h3s: v1.h3s, keys: v1.keys, kp: v1.kp, sec: v1.sec, ..old })
    &&& qs_kp_glue(old, v1)
    &&& pump_feed(v1, v2, now, r)
    &&& super::tls_broke::tls_told(v1, v2)
    &&& qs_kp_glue(v1, v2)
    // The CRYPTO feed keeps the stash: the datagram refed is the one stashed.
    &&& v2.stash == v1.stash
    // A CRYPTO feed that leaves the connection open has refused nothing.
    &&& v2.v_conn_spec().v_phase_spec() is Open && crate::api_spec::qs_tls::fold_ok(v1.log, v1.tls) ==> crate::api_spec::qs_ensures::open_told(v1, v2)
    // What the refeed finds of the client's transport parameters, as between `receive`'s two passes (`mid_sound`).
    &&& super::qs_second::mid_told(v2)
    &&& pump_refeed(v2, v3, now, r)
    &&& qs_ensures_settle(v3, new, Seq::empty(), ev)
    &&& qs_kp_glue(v3, new)
}

/// `pump_backlog(now, r) -> (ev, progress)`: today's ensures (D13's progress and measure), and on an open connection the
/// composition above, so a close carries the code its step's relation pins; and the key phase's steps (`pump_mid_kp`).
#[verifier::opaque]
pub open spec fn pump_step(
    old: SpecQuicServer,
    now: u64,
    r: SpecRand,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
    prog: (nat, nat, nat),
) -> bool {
    &&& qs_ensures_pump_backlog(old, new, now, r, Seq::empty(), ev, prog)
    // Nothing sent: only `transmit` adds to what the connection has sent.
    &&& new.v_conn_spec().v_out_log() == old.v_conn_spec().v_out_log()
    &&& quic::api_spec::numbered::shut_kept(old.v_conn_spec(), new.v_conn_spec())
    &&& quic::api_spec::conn_on::conn_on(old.v_conn_spec(), new.v_conn_spec())
    // A connection that kept its own invariants keeps them.
    &&& quic::api::conn::conn_inv(old.v_conn_spec()) ==> quic::api::conn::conn_inv(new.v_conn_spec())
    // RFC 9000 §8.1: no byte is counted as received, the connection having the stash's path, and a path is validated only by a packet of
    // the stash's datagram, on its path.
    &&& stash_on_path(old) ==> quic::api_spec::conn_fed::conn_fed(old.v_conn_spec(), new.v_conn_spec(), stash_path(old), 0)
    // RFC 9000 §13.2.5: each packet it processed is logged at `now`, from where an ACK's delay counts.
    &&& quic::api_spec::stamp::stamped(old.v_conn_spec(), new.v_conn_spec(), now)
    &&& quic::api_spec::conn_on::ran_to(old.v_conn_spec(), new.v_conn_spec(), now)
    // N6: one pump's events (`settle`).
    &&& ev.len() <= qs_ev_cap()
    // N7 (COORD-R3b): no path the connection has not received on (the stash's refeed may admit the stash's).
    &&& qs_paths(new).subset_of(qs_paths(old))
    // A connection no longer open stays so (RFC 9000 §10).
    &&& new.v_conn_spec().v_phase_spec() is Open ==> old.v_conn_spec().v_phase_spec() is Open
    // Acceptance (rule 5): on an open connection, every close is one of these steps', with its code.
    &&& old.v_conn_spec().v_phase_spec() is Open ==> exists|v1: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer|
        #[trigger] pump_mid(old, now, r, new, ev, v1, v2, v3)
    // RFC 9002 §6.2.1: once it is no longer open (and until it is Closed, after which nothing is sent), no pump samples the round trip or
    // starts an estimate again, so the probe timeout a closing period is counted by is no lower.
    &&& !(old.v_conn_spec().v_phase_spec() is Open) && !(old.v_conn_spec().v_phase_spec() is Closed) ==> crate::qsg::cuts::unsampled(
        old.h3s.conn.ld,
        new.h3s.conn.ld,
    )
    // TLS moved by reading CRYPTO bytes alone.
    &&& tls_fed_by(old.tls, new.tls, r.tls)
    // The log stays one the RFC allows: its new packets are the stash's, its new calls of TLS drew `r.tls`.
    &&& acts_ok(new.tls.cfg, new.tls.tp, new.log)
    // TLS is where the calls logged bring it, RFC 8446's server run, and answered what they give.
    &&& ran_ok(new.log, new.tls)
    // While it is open, nothing received must have ended it.
    &&& super::tls_broke::unbroken(new)
    // The streams the client allows us are those its log says.
    &&& few_told(new)
    &&& log_by(old.log, new.log, stashed(old), r.tls)
    // The packets the connection processed are those of its log.
    &&& crate::api_spec::qs_link::rx_pkts(new.v_conn_spec()) == got_pkts(new.log)
    // Its path table keeps its invariant, before and after, so the active path is held (`conn_fed::trs_lawful`; RFC 9000 §8.1).
    &&& quic::api_spec::conn_fed::trs_lawful(old.v_conn_spec()) && quic::api_spec::conn_fed::trs_lawful(new.v_conn_spec())
    // RFC 9000 §8.1: a Handshake packet processed validated the address of the handshake's path.
    &&& new.v_conn_spec().v_phase_spec() is Open ==> quic::api_spec::conn_fed::hs_validated(new.v_conn_spec())
    // RFC 9001 §4.9: which packet number spaces it gave up is told by its log too.
    &&& gone_told(new)
    // RFC 9002 §7.6.1: the max_ack_delay by which persistent congestion is judged is the one that its log tells.
    &&& timer_told(old)
    // They are 1-RTT packets, taken as the handshake completed in this call (RFC 9001 §5.7).
    &&& late(old.tls.cfg, old.tls.tp, old.log, new.log)
    // No datagram is kept but the one kept before.
    &&& new.stash == old.stash || new.stash is None
    // Open never comes back.
    &&& new.v_conn_spec().v_phase_spec() is Open ==> old.v_conn_spec().v_phase_spec() is Open
    // C34 (ruling COORD-R6): every request h3 lets the application answer is held.
    &&& h3s_held_ok(new.h3s)
    // RFC 9001 §6: the key phase and its secrets, once 1-RTT is complete, only forgotten with the 1-RTT keys.
    &&& old.kp is Some && old.v_conn_spec().v_live(PacketKind::OneRtt) ==> new.kp == kp_synced(new.keys, old.kp)
        && new.sec == sec_synced(new.keys, old.sec) && new.failed_lh == old.failed_lh
    &&& exists|s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer| #[trigger]
        pump_mid_kp(old, now, r, new, s2, s2b, s3, s3c)
    // RFC 9000 §8.2.1: only the stash's refeed starts path challenges (crate::chals).
    &&& exists|v2: SpecQuicServer, v3: SpecQuicServer| #[trigger] pump_chals(old, now, r, new, v2, v3)
    // RFC 9002 §6: its recovery is where its history led, open or not (so what a closing period's probe timeout is made of is told).
    &&& quic::conn::conn_ld_ok(old.v_conn_spec()) && quic::conn::conn_ld_ok(new.v_conn_spec())
    // RFC 9000 §7.4: the client's parameters it goes by are those TLS has from it, also once it has ended.
    &&& peer_told(new.h3s.conn, new.tls)
}

/// The path of the datagram kept.
pub open spec fn stash_path(q: SpecQuicServer) -> Option<PathId> {
    match q.stash {
        Some((_, p)) => Some(p),
        None => None,
    }
}

/// `pump_step`'s path challenges: from `old` to `v2`, before the refeed, and from `v3`, after it, none is started.
pub open spec fn pump_chals(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, v2: SpecQuicServer, v3: SpecQuicServer) -> bool {
    &&& conn_paths_kept(old.h3s.conn, v2.h3s.conn)
    &&& pump_refeed(v2, v3, now, r)
    &&& conn_paths_kept(v3.h3s.conn, new.h3s.conn)
}

/// `send_response(id, resp) -> (r, ev)`: through `H3ServerApi::send_response`, the key slots synced.
#[verifier::opaque]
pub open spec fn respond_step(
    old: SpecQuicServer,
    id: u64,
    resp: SpecResponse,
    fin: bool,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
    r: Result<(), SendError>,
) -> bool {
    &&& qs_ensures_send_response(old, new, id, resp, fin, Seq::empty(), ev, r)
    &&& qs_h3s_only(old, new)
    &&& h3s_step_send_response(old.h3s, new.h3s, id, resp, fin, Seq::empty(), ev, r)
    // C34 (ruling COORD-R6): every request h3 lets the application answer is held.
    &&& h3s_held_ok(new.h3s)
    // HTTP/3 of an open connection has started and been told all that the streams had for it.
    &&& h3_on(new)
}

/// `send_body(id, data, fin) -> (r, ev)`: through `H3ServerApi::send_body`, the key slots synced.
#[verifier::opaque]
pub open spec fn send_body_step(
    old: SpecQuicServer,
    id: u64,
    data: Seq<u8>,
    fin: bool,
    new: SpecQuicServer,
    ev: Seq<AppEvent>,
    r: Result<usize, SendError>,
) -> bool {
    &&& qs_ensures_send_body(old, new, id, data, fin, Seq::empty(), ev, r)
    &&& qs_h3s_only(old, new)
    &&& h3s_step_send_body(old.h3s, new.h3s, id, data, fin, Seq::empty(), ev, r)
    // C34 (ruling COORD-R6): every request h3 lets the application answer is held.
    &&& h3s_held_ok(new.h3s)
    // HTTP/3 of an open connection has started and been told all that the streams had for it.
    &&& h3_on(new)
}


} // verus!

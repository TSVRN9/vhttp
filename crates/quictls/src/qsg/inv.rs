//! `QuicServerG`'s own invariant over the view (`SpecQuicServer`), in parts, each a free spec fn of the fields it
//! constrains (legacy `server::parts`' form C), and the interface-only lemmas that carry it across a connection step
//! (ruling H34F-R12: stated over `ConnApi`'s vocabulary and its unfold lemmas only, never over `Connection`).
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_held::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_ensures::v_report_code;
use crate::api_spec::qs_view::*;
#[cfg(verus_keep_ghost)]
use super::rx::*;
use crate::glue::TlsCall;
#[cfg(verus_keep_ghost)]
use crate::glue::level_rank;
use quic::aead::MAX_UDP_PAYLOAD;
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
#[cfg(verus_keep_ghost)]
use quic::tp::rfc_transport_params;
#[cfg(verus_keep_ghost)]
use tls::flight::SpecTlsEvent;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::*;
use quic::datagram::PathId;
use quic::payload::PacketKind;
use tls::api_spec::SpecTls;
use tls::flight::Level;
use tls::server::SpecServerHs;
#[cfg(verus_keep_ghost)]
use tls::server::{spec_rank, SpecPhase};
#[cfg(verus_keep_ghost)]
use quic::conn::conn_no_revival;

#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_tls::*;

verus! {

/// TLS is past its ClientHello phases and has not failed: it has given the client's transport parameters.
pub open spec fn past_hello(p: SpecPhase) -> bool {
    p is WaitFinished || p is Complete
}

/// The connection holds the client's transport parameters and the stream table they install.
pub open spec fn tp_known(c: SpecConn) -> bool {
    c.v_peer_tp_known_spec() && c.v_streams_known_spec()
}

/// Once TLS is past its ClientHello phases, an open connection holds the client's transport parameters and its streams.
/// Not so between TLS's step and the application of the `PeerParams` it returned (`qsg_batch_ok`).
#[verifier::opaque]
pub open spec fn qsg_known_ok(c: SpecConn, t: SpecTls) -> bool {
    &&& c.v_phase_spec() is Open && past_hello(t.hs.phase) ==> tp_known(c)
    // An alert has closed the connection (RFC 9001 §4.8).
    &&& c.v_phase_spec() is Open ==> !(t.wire.out is Alert)
    &&& c.v_phase_spec() is Open ==> readers_empty(t.hs)
    // The connection was given every byte TLS sent, and has the room for the flight to come (out.rs).
    &&& c.v_phase_spec() is Open ==> super::out::qsg_out_open(c, t)
    // And with that alert (out.rs).
    &&& alert_closed(c, t.wire)
    // Open or not, it was given the parameters TLS read, if they parse: its PTO is of the client's max_ack_delay (RFC 9000 §10.2).
    &&& tp_applied(c, t)
}

/// Events with no `PeerParams` leave TLS's record of them.
proof fn lemma_no_params_kept(w: tls::rfc8446::SpecHsWire, evs: Seq<SpecTlsEvent>)
    requires
        forall|i: int| 0 <= i < evs.len() ==> !((#[trigger] evs[i]) is PeerParams),
    ensures
        tls::rfc8446::wire_events(w, evs).peer_tp == w.peer_tp,
    decreases evs.len(),
{
    if evs.len() > 0 {
        assert(evs.last() == evs[evs.len() - 1]);
        assert forall|i: int| 0 <= i < evs.drop_last().len() implies !((#[trigger] evs.drop_last()[i]) is PeerParams) by {
            assert(evs.drop_last()[i] == evs[i]);
        }
        lemma_no_params_kept(w, evs.drop_last());
    }
}

/// A call of TLS: the parameters it read are among its events, and a call that failed read none.
pub proof fn lemma_tp_pending(c: SpecConn, t: SpecTls, l: Level, data: Seq<u8>, rand: Seq<u8>)
    requires
        tp_applied(c, t),
    ensures
        match tls::server::spec_on_crypto(t.cfg, t.tp, t.hs, l, data, rand).1 {
            Ok(evs) => tp_pending(c, tls::api_spec::tls_next(t, l, data, rand), evs),
            Err(_) => tp_applied(c, tls::api_spec::tls_next(t, l, data, rand)),
        },
{
    if let Ok(evs) = tls::server::spec_on_crypto(t.cfg, t.tp, t.hs, l, data, rand).1 {
        if forall|i: int| 0 <= i < evs.len() ==> !((#[trigger] evs[i]) is PeerParams) {
            lemma_no_params_kept(tls::rfc8446::wire_rx(t.wire, l, data, rand), evs);
        }
    }
}

/// `lemma_tp_pending` of a state between calls.
pub proof fn lemma_feed_params(c: SpecConn, t: SpecTls, l: Level, data: Seq<u8>, rand: Seq<u8>)
    requires
        qsg_known_ok(c, t),
    ensures
        match tls::server::spec_on_crypto(t.cfg, t.tp, t.hs, l, data, rand).1 {
            Ok(evs) => tp_pending(c, tls::api_spec::tls_next(t, l, data, rand), evs),
            Err(_) => tp_applied(c, tls::api_spec::tls_next(t, l, data, rand)),
        },
{
    reveal(qsg_known_ok);
    lemma_tp_pending(c, t, l, data, rand);
}

/// `tp_applied`, or `dv`, not yet applied, brings the parameters.
pub open spec fn tp_pending(c: SpecConn, t: SpecTls, dv: Seq<SpecTlsEvent>) -> bool {
    tp_applied(c, t) || exists|i: int| 0 <= i < dv.len() && (#[trigger] dv[i]) is PeerParams
}

/// The connection holds the client's transport parameters once TLS has read ones that parse.
pub open spec fn tp_applied(c: SpecConn, t: SpecTls) -> bool {
    t.wire.peer_tp matches Some(b) && rfc_transport_params(b, true) is Ok ==> c.hs.peer_tp is Some
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.2
//# An endpoint MUST discard its Handshake keys when the TLS handshake is
//# confirmed (Section 4.1.2).
/// `qs_complete_ok` over its parts. As `qsg_known_ok`, not so while the events of TLS's last step are being applied.
/// TLS's handshake once complete is the connection's too, closed or not: its close goes out under the 1-RTT keys.
#[verifier::opaque]
pub open spec fn qsg_done_ok(c: SpecConn, t: SpecTls) -> bool {
    &&& t.hs.phase is Complete ==> c.v_live(PacketKind::OneRtt)
    &&& c.v_phase_spec() is Open && c.v_live(PacketKind::OneRtt) ==> t.hs.phase is Complete
    // and of a closed one too: TLS completed, or failed after that
    &&& c.v_live(PacketKind::OneRtt) ==> t.hs.phase is Complete || t.hs.phase is Failed
    // Nor does TLS go on once HTTP/3, or the server, has closed the connection.
    &&& crate::api_spec::qs_credit::app_done(c, t)
}

/// 1-RTT's space is live once the connection's `complete` is set, and only then.
pub proof fn lemma_live_same(c: SpecConn, o: SpecConn)
    requires
        c.live.complete == o.live.complete,
    ensures
        c.v_live(PacketKind::OneRtt) == o.v_live(PacketKind::OneRtt),
{
    lemma_unfold_v_live(c, PacketKind::OneRtt);
    lemma_unfold_v_live(o, PacketKind::OneRtt);
}

/// `v_done_step` of a step that leaves completion and HANDSHAKE_DONE alone.
pub proof fn lemma_done_same(c: SpecConn, o: SpecConn)
    requires
        c.live.complete == o.live.complete,
        c.hs.hs_done == o.hs.hs_done,
    ensures
        v_done_step(c, o),
        c.v_live(PacketKind::OneRtt) == o.v_live(PacketKind::OneRtt),
{
    lemma_live_same(c, o);
    lemma_unfold_v_done_state(c);
    lemma_unfold_v_done_state(o);
}

/// `v_done_step` composes.
pub proof fn lemma_done_trans(c: SpecConn, b: SpecConn, a: SpecConn)
    requires
        v_done_step(c, b),
        v_done_step(b, a),
    ensures
        v_done_step(c, a),
{
}

/// The connection closed with the code TLS ended the handshake with, if it did.
pub open spec fn alert_closed(c: SpecConn, w: tls::rfc8446::SpecHsWire) -> bool {
    w.out matches tls::rfc8446::SpecHsOut::Alert(e) ==> !(c.v_phase_spec() is Open) && c.v_close_spec() == Some(
        (false, v_report_code(e), Seq::<u8>::empty()),
    )
}

/// No Handshake packet processed, and the handshake not complete.
pub open spec fn hs_quiet(c: SpecConn) -> bool {
    !c.live.complete && c.spaces.recv_h.received_pns() == Set::<u64>::empty()
}

/// Every level TLS has left was read to its end (RFC 9001 §4.1.3, RFC 8446 §5.1): nothing is left in its reader.
pub open spec fn readers_empty(s: SpecServerHs) -> bool {
    &&& past_hello(s.phase) ==> s.initial.len() == 0
    &&& s.phase is Complete ==> s.handshake.len() == 0
}

/// A step that neither reopens the connection, nor changes the close it recorded, nor loses the parameters or the streams
/// of one still open.
pub open spec fn tp_base(c: SpecConn, o: SpecConn) -> bool {
    &&& quic::conn::conn_close_kept(o, c)
    &&& c.v_phase_spec() is Open ==> o.v_phase_spec() is Open && (tp_known(o) ==> tp_known(c))
}

/// A step that, on a connection still open, processed no Handshake packet and did not complete the handshake.
pub open spec fn quiet_kept(c: SpecConn, o: SpecConn) -> bool {
    c.v_phase_spec() is Open ==> hs_quiet(o) ==> hs_quiet(c)
}

/// A step that, on a connection still open, neither completes the handshake nor undoes that.
pub open spec fn done_kept(c: SpecConn, o: SpecConn) -> bool {
    &&& c.v_phase_spec() is Open ==> c.live.complete == o.live.complete
    &&& c.v_live(PacketKind::OneRtt) ==> o.v_live(PacketKind::OneRtt)
}

/// All three.
pub open spec fn tp_kept(c: SpecConn, o: SpecConn) -> bool {
    tp_base(c, o) && quiet_kept(c, o) && done_kept(c, o)
}

/// `tp_kept` from what the connection's steps state: the parameters unchanged, no streams lost while open.
pub proof fn lemma_tp_kept_of(c: SpecConn, o: SpecConn)
    requires
        c.hs.peer_tp == o.hs.peer_tp,
        conn_no_revival(o, c),
        c.live.complete == o.live.complete || c.v_live(PacketKind::OneRtt) == o.v_live(PacketKind::OneRtt),
    ensures
        tp_base(c, o),
        quic::api_spec::crypto_log::hs_same(o, c) ==> tp_kept(c, o),
{
    lemma_unfold_v_live(c, PacketKind::OneRtt);
    lemma_unfold_v_live(o, PacketKind::OneRtt);
    lemma_unfold_v_phase_spec(c);
    lemma_unfold_v_peer_tp_known_spec(c);
    lemma_unfold_v_peer_tp_known_spec(o);
    lemma_unfold_v_streams_known_spec(c);
    lemma_unfold_v_streams_known_spec(o);
}

/// `tp_kept` from a step that leaves the handshake, the streams and the phase alone.
pub proof fn lemma_tp_kept_same(c: SpecConn, o: SpecConn)
    requires
        c.hs.peer_tp == o.hs.peer_tp,
        c.streams.streams == o.streams.streams,
        c.live.complete == o.live.complete || c.v_live(PacketKind::OneRtt) == o.v_live(PacketKind::OneRtt),
        c.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        quic::conn::conn_close_kept(o, c),
        quic::api_spec::crypto_log::hs_same(o, c),
    ensures
        tp_kept(c, o),
{
    lemma_unfold_v_live(c, PacketKind::OneRtt);
    lemma_unfold_v_live(o, PacketKind::OneRtt);
    lemma_unfold_v_phase_spec(c);
    lemma_unfold_v_peer_tp_known_spec(c);
    lemma_unfold_v_peer_tp_known_spec(o);
    lemma_unfold_v_streams_known_spec(c);
    lemma_unfold_v_streams_known_spec(o);
}

/// The TLS-call log: §4.1.3, never fed a level TLS has left, and nothing unread at a key change.
#[verifier::opaque]
pub open spec fn qsg_log_ok(log: Seq<TlsCall>) -> bool {
    &&& forall|i: int|
        0 <= i < log.len() ==> (#[trigger] log[i] matches TlsCall::Fed { level, current, .. }
            ==> level_rank(level) >= level_rank(current))
    &&& forall|i: int|
        0 <= i < log.len() ==> (#[trigger] log[i] matches TlsCall::KeyChange { unread, .. } ==> unread == 0)
}

/// TLS gave no packet keys.
pub open spec fn log_no_secrets(log: Seq<TlsCall>) -> bool {
    forall|i: int| 0 <= i < log.len() ==> !(#[trigger] log[i] is Installed)
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9
//# Though an endpoint might retain older keys, new data MUST be sent at
//# the highest currently available encryption level.
/// Over the whole connection, TLS's new bytes went to the highest level whose keys it had given: no `Sent` after a higher
/// level's keys, and above Initial only after its own level's. No keys while TLS waits for a ClientHello.
#[verifier::opaque]
pub open spec fn qsg_new_data_ok(log: Seq<TlsCall>, t: SpecTls) -> bool {
    &&& forall|i: int, j: int|
        0 <= i < j < log.len() ==> (#[trigger] log[i] matches TlsCall::Installed { level: a, .. } ==> (#[trigger] log[j] matches TlsCall::Sent {
            level: b,
        } ==> level_rank(a) <= level_rank(b)))
    &&& forall|j: int|
        0 <= j < log.len() ==> (#[trigger] log[j] matches TlsCall::Sent { level: b } ==> b is Initial || exists|i: int|
            0 <= i < j && #[trigger] installs(log, i, b))
    &&& spec_rank(t.hs.phase) > 1 ==> log_no_secrets(log)
}

/// `Sent { level: l }` may join `log`.
pub open spec fn log_may_send(log: Seq<TlsCall>, l: Level) -> bool {
    &&& forall|i: int|
        0 <= i < log.len() ==> (#[trigger] log[i] matches TlsCall::Installed { level: a, .. } ==> level_rank(a) <= level_rank(l))
    &&& l is Initial || exists|i: int| 0 <= i < log.len() && #[trigger] installs(log, i, l)
}

/// `qsg_new_data_ok` as `c` joins the log and TLS goes on to `t1`.
pub proof fn lemma_new_data_push(log: Seq<TlsCall>, t0: SpecTls, t1: SpecTls, c: TlsCall)
    requires
        qsg_new_data_ok(log, t0),
        spec_rank(t1.hs.phase) <= spec_rank(t0.hs.phase),
        c matches TlsCall::Sent { level } ==> log_may_send(log, level),
        c is Installed ==> spec_rank(t1.hs.phase) <= 1,
    ensures
        qsg_new_data_ok(log.push(c), t1),
{
    reveal(qsg_new_data_ok);
    let l2 = log.push(c);
    let n = log.len() as int;
    assert(forall|i: int| 0 <= i < n ==> l2[i] == log[i]);
    assert(l2[n] == c);
    assert forall|i: int, j: int| 0 <= i < j < l2.len() implies (#[trigger] l2[i] matches TlsCall::Installed { level: a, .. }
        ==> (#[trigger] l2[j] matches TlsCall::Sent { level: b } ==> level_rank(a) <= level_rank(b))) by {
        assert(l2[i] == log[i]);
    }
    assert forall|j: int| 0 <= j < l2.len() implies (#[trigger] l2[j] matches TlsCall::Sent { level: b } ==> b is Initial
        || exists|i: int| 0 <= i < j && #[trigger] installs(l2, i, b)) by {
        if let TlsCall::Sent { level: b } = l2[j] {
            if !(b is Initial) {
                let i = if j < n {
                    assert(log[j] == l2[j]);
                    choose|i: int| 0 <= i < j && #[trigger] installs(log, i, b)
                } else {
                    choose|i: int| 0 <= i < n && #[trigger] installs(log, i, b)
                };
                assert(l2[i] == log[i]);
                assert(installs(l2, i, b));
            }
        }
    }
}

/// `qsg_log_ok` as an entry that is neither `Fed` nor `KeyChange` joins the log.
pub proof fn lemma_log_push_other(log: Seq<TlsCall>, c: TlsCall)
    requires
        qsg_log_ok(log),
        c is Installed || c is Sent,
    ensures
        qsg_log_ok(log.push(c)),
{
    reveal(qsg_log_ok);
    let l2 = log.push(c);
    assert(forall|i: int| 0 <= i < log.len() ==> l2[i] == log[i]);
}

/// TLS's receive level against `init_end` and the connection `init_rx` was when TLS left Initial.
#[verifier::opaque]
pub open spec fn qsg_init_ok(c: SpecConn, level: Level, init_end: u64, fed_i: u64, init_rx: SpecConn) -> bool {
    &&& !(level is Initial) ==> c.v_crypto_base_spec(PacketKind::Initial) >= init_end
    &&& !(level is Initial) ==> forall|p: nat| #[trigger]
        init_rx.v_crypto_received(PacketKind::Initial, p) ==> p < init_end
    &&& !(level is Initial) && init_end > 0 ==> init_rx.v_crypto_received(PacketKind::Initial, (init_end - 1) as nat)
    &&& !(level is Initial) ==> forall|p: nat| #[trigger]
        init_rx.v_crypto_received(PacketKind::Initial, p) ==> c.v_crypto_received(PacketKind::Initial, p)
    &&& level is Initial ==> init_end == 0
    &&& level is OneRtt ==> c.v_live(PacketKind::OneRtt)
    &&& !(level is Initial) ==> init_end == fed_i
}

/// The bytes handed to TLS are each level's prefix up to its read offset.
#[verifier::opaque]
pub open spec fn qsg_fed_ok(c: SpecConn, fed_i: u64, fed_h: u64) -> bool {
    &&& c.v_phase_spec() is Open && c.v_live(PacketKind::Initial) ==> c.v_crypto_base_spec(PacketKind::Initial) == fed_i
    &&& c.v_phase_spec() is Open && c.v_live(PacketKind::Handshake) ==> c.v_crypto_base_spec(PacketKind::Handshake)
        == fed_h
    &&& fed_i <= c.v_crypto_end_spec(PacketKind::Initial)
}

/// The peer's transport parameters are known only once TLS has left its ClientHello phases.
#[verifier::opaque]
pub open spec fn qsg_phase_ok(c: SpecConn, t: SpecTls) -> bool {
    c.v_peer_tp_known_spec() ==> spec_rank(t.hs.phase) <= 1
}

/// What TLS may still send (`send_pot` of its phase) is within what the connection may still take of it,
/// so `crypto_write` always has room.
#[verifier::opaque]
pub open spec fn qsg_send_ok(c: SpecConn, t: SpecTls) -> bool {
    tls::send_bound::send_pot(t.hs.phase) <= c.v_tls_left_spec()
}

/// A stashed datagram fits a UDP payload.
pub open spec fn qsg_stash_ok(stash: Option<(Seq<u8>, PathId)>) -> bool {
    stash matches Some((d, _)) ==> d.len() <= MAX_UDP_PAYLOAD
}

/// No discarded keys (RFC 9001 §4.9.1, §4.9.2) and no 1-RTT key past a failed handshake (RFC 8446 §6).
pub open spec fn qsg_keys_ok(v: SpecQuicServer) -> bool {
    &&& v.keys.len() == 3
    &&& v.keys[0] is Some ==> v.h3s.conn.v_live(PacketKind::Initial)
    &&& v.keys[1] is Some ==> v.h3s.conn.v_live(PacketKind::Handshake)
    &&& v.v_one_rtt_forgotten()
}

/// `qsg_conn_ok` less the held bound, which a datagram's CRYPTO frames may break until TLS reads them (D6): what the
/// steps inside `receive`, `accept` and `pump_backlog` carry.
pub open spec fn qsg_core_ok(v: SpecQuicServer) -> bool {
    &&& qsg_calls_ok(v)
    &&& told(v)
    &&& level_told(v)
}

/// The glue's receive level is past Initial once TLS has given the Handshake keys and they were applied, and the 1-RTT keys are
/// installed once TLS has sent its flight.
pub open spec fn level_told(v: SpecQuicServer) -> bool {
    &&& v.h3s.conn.v_phase_spec() is Open && v.tls.wire.hs is Some ==> !(v.level is Initial)
    &&& v.h3s.conn.v_phase_spec() is Open ==> !(v.tls.hs.phase is Failed)
    &&& v.h3s.conn.v_phase_spec() is Open && past_hello(v.tls.hs.phase) ==> installed(v.log, Level::OneRtt)
}

/// While the connection is open, every level TLS has left ended with what TLS read of it (`v_ended_at`).
#[verifier::opaque]
pub open spec fn ended_ok(v: SpecQuicServer) -> bool {
    v.h3s.conn.v_phase_spec() is Open ==> v_ended_at(v.h3s.conn, PacketKind::Initial, v.tls.wire.hs is Some, v.tls.wire.rx_i.len())
        && v_ended_at(v.h3s.conn, PacketKind::Handshake, v.tls.wire.out is Done, v.tls.wire.rx_h.len())
}

/// The Handshake half of `ended_ok`, which a datagram cannot break; the Initial half waits for `superseded`.
#[verifier::opaque]
pub open spec fn ended_hs(v: SpecQuicServer) -> bool {
    v.h3s.conn.v_phase_spec() is Open ==> v_ended_at(v.h3s.conn, PacketKind::Handshake, v.tls.wire.out is Done, v.tls.wire.rx_h.len())
}

/// The pipeline takes a datagram's CRYPTO frames (`g` bytes at most): none at Handshake once the handshake is complete,
/// and none at Initial then either.
pub proof fn lemma_ended_pipe(n: SpecQuicServer, o: SpecQuicServer, g: nat)
    requires
        ended_ok(o),
        qsg_known_ok(o.h3s.conn, o.tls),
        conn_inv(o.h3s.conn),
        n.h3s.conn.v_crypto_kept_g(o.h3s.conn, g),
        n.tls.wire == o.tls.wire,
    ensures
        ended_hs(n),
        o.h3s.conn.v_live(PacketKind::OneRtt) ==> ended_ok(n),
{
    let c = n.h3s.conn;
    let c0 = o.h3s.conn;
    reveal(ended_ok);
    reveal(ended_hs);
    reveal(qsg_known_ok);
    reveal(super::out::qsg_out_open);
    lemma_unfold_v_crypto_kept_g(c, c0, g);
    lemma_unfold_v_crypto_kept_bg(c, c0, None, g);
    lemma_none_new(c, c0, None, g);
    lemma_unfold_v_crypto_recv_kept(c, c0, None, g);
    lemma_unfold_v_phase_spec(c);
    lemma_unfold_v_phase_spec(c0);
    lemma_unfold_v_live(c0, PacketKind::OneRtt);
}

/// `ended_ok` reads the connection and TLS's record alone.
pub proof fn lemma_ended_same(n: SpecQuicServer, o: SpecQuicServer)
    requires
        ended_ok(o),
        n.h3s.conn == o.h3s.conn,
        n.tls.wire == o.tls.wire,
    ensures
        ended_ok(n),
{
    reveal(ended_ok);
}

/// A step of the connection alone that receives nothing keeps `ended_ok`.
pub proof fn lemma_ended_kept(n: SpecQuicServer, o: SpecQuicServer)
    requires
        ended_ok(o),
        v_fed_kept(n.h3s.conn, o.h3s.conn),
        n.tls.wire == o.tls.wire,
    ensures
        ended_ok(n),
{
    reveal(ended_ok);
}

/// `qsg_core_ok` less `told`: what holds between the read of a level's bytes and TLS's step on them.
pub open spec fn qsg_calls_ok(v: SpecQuicServer) -> bool {
    &&& qsg_batch_ok(v)
    &&& qsg_known_ok(v.h3s.conn, v.tls)
    &&& qsg_done_ok(v.h3s.conn, v.tls)
}

/// What `told` reads of a step that keeps the CRYPTO state.
pub proof fn lemma_kept_told(c: SpecConn, o: SpecConn, skip: Option<PacketKind>, g: nat)
    requires
        c.v_crypto_kept_bg(o, skip, g),
    ensures
        c.v_frames_kept_in(o),
        c.v_written_same(o),
        c.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        c.v_live(PacketKind::Initial) ==> o.v_live(PacketKind::Initial),
        c.v_live(PacketKind::Handshake) ==> o.v_live(PacketKind::Handshake),
{
    lemma_unfold_v_crypto_kept_bg(c, o, skip, g);
    lemma_recv_told(c, o, skip, g);
}

/// `lemma_kept_told` of the receive side.
pub proof fn lemma_recv_told(c: SpecConn, o: SpecConn, skip: Option<PacketKind>, g: nat)
    requires
        c.v_crypto_recv_kept(o, skip, g),
    ensures
        c.v_frames_kept_in(o),
        c.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        c.v_live(PacketKind::Initial) ==> o.v_live(PacketKind::Initial),
        c.v_live(PacketKind::Handshake) ==> o.v_live(PacketKind::Handshake),
{
    lemma_unfold_v_crypto_recv_kept(c, o, skip, g);
    lemma_unfold_v_phase_spec(c);
    lemma_unfold_v_phase_spec(o);
    lemma_unfold_v_live(c, PacketKind::Initial);
    lemma_unfold_v_live(o, PacketKind::Initial);
    lemma_unfold_v_live(c, PacketKind::Handshake);
    lemma_unfold_v_live(o, PacketKind::Handshake);
}

/// A step that keeps the CRYPTO state keeps `told_upto`.
pub proof fn lemma_upto_kept(o: SpecQuicServer, n: SpecQuicServer, m: int)
    requires
        told_upto(o, Level::Initial, Seq::empty(), m),
        n == (SpecQuicServer { h3s: n.h3s, keys: n.keys, kp: n.kp, sec: n.sec, failed_lh: n.failed_lh, level: n.level,
            init_end: n.init_end, init_rx: n.init_rx, ..o }),
        n.h3s.conn.v_crypto_kept(o.h3s.conn),
        n.h3s.conn.v_live(PacketKind::OneRtt) ==> o.h3s.conn.v_live(PacketKind::OneRtt) || answers(o.log).contains(
            tls::flight::SpecTlsEvent::Complete,
        ),
        o.h3s.conn.v_live(PacketKind::OneRtt) ==> n.h3s.conn.v_live(PacketKind::OneRtt),
    ensures
        told_upto(n, Level::Initial, Seq::empty(), m),
{
    let (c, b) = (n.h3s.conn, o.h3s.conn);
    lemma_unfold_v_crypto_kept(c, b);
    lemma_unfold_v_crypto_kept_g(c, b, 0);
    lemma_kept_told(c, b, None, 0);
    lemma_told_kept(o, n, Level::Initial, Seq::empty(), m);
}

/// `qsg_core_ok` less `qsg_known_ok` and `qsg_done_ok`: what holds while the events of TLS's last step are being applied.
pub open spec fn qsg_batch_ok(v: SpecQuicServer) -> bool {
    &&& qsg_glue_ok(v)
    &&& qsg_rx_ok(v.h3s.conn, v.tls.wire, v.fed_i, v.fed_h)
}

/// `qsg_core_ok` while `data`, read at level `l`, is owed to TLS.
pub open spec fn qsg_owed_ok(v: SpecQuicServer, l: Level, data: Seq<u8>) -> bool {
    &&& qsg_glue_ok(v)
    &&& qsg_rx_ok(v.h3s.conn, rx_owed(v.tls.wire, l, data), v.fed_i, v.fed_h)
    &&& qsg_known_ok(v.h3s.conn, v.tls)
    &&& qsg_done_ok(v.h3s.conn, v.tls)
    &&& level_told(v)
}

/// `qsg_batch_ok` less the tie of TLS's record to the CRYPTO streams.
pub open spec fn qsg_glue_ok(v: SpecQuicServer) -> bool {
    &&& qsg_log_ok(v.log)
    &&& unkeyed_ok(v.log, v.tls.hs.phase)
    &&& qsg_new_data_ok(v.log, v.tls)
    &&& qsg_init_ok(v.h3s.conn, v.level, v.init_end, v.fed_i, v.init_rx)
    &&& qsg_fed_ok(v.h3s.conn, v.fed_i, v.fed_h)
    &&& qsg_phase_ok(v.h3s.conn, v.tls)
    &&& qsg_send_ok(v.h3s.conn, v.tls)
    &&& qsg_stash_ok(v.stash)
    &&& super::out::qsg_out_ok(v.h3s.conn, v.tls.wire)
    &&& super::out::qsg_tp_ok(v.h3s.conn, v.tls)
    // TLS receives at Handshake once it gave that level's secrets
    &&& v.level is Handshake ==> v.tls.wire.hs is Some
    &&& crate::api_spec::qs_keyed::wrote_ok(v.h3s.conn, v.log)
}

/// The parts a connection step must carry (everything but the key slots, which the sync re-establishes).
pub open spec fn qsg_conn_ok(v: SpecQuicServer) -> bool {
    &&& qsg_core_ok(v)
    &&& v_crypto_held_ok(v.h3s.conn)
    &&& ended_ok(v)
}

/// The glue's invariant but for `h3_on`, which does not hold in the middle of a datagram: its events wait for HTTP/3 there.
pub open spec fn qsg_held(v: SpecQuicServer) -> bool {
    &&& qsg_conn_ok(v)
    &&& qsg_keys_ok(v)
    &&& crate::api_spec::qs_kp::qs_kp_inv(v)
}

/// The glue's invariant over its view.
pub open spec fn qsg_inv(v: SpecQuicServer) -> bool {
    &&& qsg_held(v)
    &&& h3_on(v)
}

/// Neither reopening nor completing the handshake, and with HTTP/3 as far as it was.
pub proof fn lemma_h3_on_kept(o: SpecQuicServer, n: SpecQuicServer)
    requires
        h3_on(o),
        qsg_done_ok(o.h3s.conn, o.tls),
        qsg_done_ok(n.h3s.conn, n.tls),
        n.tls == o.tls,
        o.h3s.started ==> n.h3s.started,
        n.h3s.conn.v_phase_spec() is Open ==> o.h3s.conn.v_phase_spec() is Open,
        told_all(n),
    ensures
        h3_on(n),
{
    reveal(h3_on);
    reveal(qsg_done_ok);
}

/// Once HTTP/3 of an open connection has started, no event waits for it.
pub open spec fn told_all(v: SpecQuicServer) -> bool {
    v.h3s.conn.v_phase_spec() is Open && v.h3s.started ==> v.h3s.conn.streams.events.len() == 0
}

/// A call that takes no frame and leaves HTTP/3 started or not leaves it so.
pub proof fn lemma_told_all(o: SpecQuicServer, n: SpecQuicServer)
    requires
        h3_on(o),
        n.h3s.started == o.h3s.started,
        n.h3s.conn.v_phase_spec() is Open ==> o.h3s.conn.v_phase_spec() is Open,
        quic::api_spec::conn_rx::no_events(o.h3s.conn, n.h3s.conn),
    ensures
        told_all(n),
{
    reveal(h3_on);
}

/// Both, of a call that leaves TLS alone.
pub proof fn lemma_h3_on_quiet(o: SpecQuicServer, n: SpecQuicServer)
    requires
        h3_on(o),
        qsg_done_ok(o.h3s.conn, o.tls),
        qsg_done_ok(n.h3s.conn, n.tls),
        n.tls == o.tls,
        n.h3s.started == o.h3s.started,
        n.h3s.conn.v_phase_spec() is Open ==> o.h3s.conn.v_phase_spec() is Open,
        quic::api_spec::conn_rx::no_events(o.h3s.conn, n.h3s.conn),
    ensures
        h3_on(n),
{
    lemma_told_all(o, n);
    lemma_h3_on_kept(o, n);
}

/// h3's pump starts it, or refuses the client.
pub proof fn lemma_h3_on_pumped(o: SpecQuicServer, n: SpecQuicServer)
    requires
        qsg_done_ok(o.h3s.conn, o.tls),
        qsg_known_ok(o.h3s.conn, o.tls),
        qsg_done_ok(n.h3s.conn, n.tls),
        n.tls == o.tls,
        quic::h3_server_api::h3s_start_ok(o.h3s, n.h3s),
        n.h3s.conn.v_phase_spec() is Open ==> o.h3s.conn.v_phase_spec() is Open,
        o.h3s.started ==> n.h3s.started,
        told_all(n),
        qsg_done_ok(n.h3s.conn, n.tls),
        n.h3s.conn.v_phase_spec() is Open ==> !(n.tls.hs.phase is Failed),
    ensures
        h3_on(n),
{
    reveal(h3_on);
    reveal(qsg_done_ok);
    reveal(qsg_known_ok);
    lemma_unfold_v_streams_known_spec(o.h3s.conn);
}

/// The glue installed the keys of TLS's flight.
pub proof fn lemma_keys_given(v: SpecQuicServer)
    requires
        v.h3s.conn.v_phase_spec() is Open ==> level_told(v) && v.h3s.conn.v_tls_out() == tls_out_of(v.tls.wire, v.h3s.conn.v_tls_out().key),
        crate::api_spec::qs_keyed::wrote_ok(v.h3s.conn, v.log),
        tls::api_spec::tls_left_ok(v.tls),
    ensures
        crate::api_spec::qs_opens::keys_given(v),
{
    reveal(crate::api_spec::qs_opens::keys_given);
    reveal(crate::api_spec::qs_keyed::wrote_ok);
}

/// No byte is new at Initial or Handshake in a step that takes no CRYPTO frame, nor in any once neither level is live.
pub proof fn lemma_none_new(c: SpecConn, o: SpecConn, skip: Option<PacketKind>, g: nat)
    ensures
        c.v_crypto_recv_kept(o, skip, g) && (g == 0 || !o.v_live(PacketKind::Initial)) ==> forall|p: nat| #[trigger]
            c.v_crypto_received(PacketKind::Initial, p) ==> o.v_crypto_received(PacketKind::Initial, p),
        c.v_crypto_recv_kept(o, skip, g) && (g == 0 || !o.v_live(PacketKind::Handshake)) ==> forall|p: nat| #[trigger]
            c.v_crypto_received(PacketKind::Handshake, p) ==> o.v_crypto_received(PacketKind::Handshake, p),
{
    lemma_unfold_v_crypto_recv_kept(c, o, skip, g);
    assert forall|k: PacketKind, p: nat| #[trigger] c.v_crypto_received(k, p) == c.v_crx_spec(k).arrived().contains_key(p) by {
        lemma_received_arrived(c, k, p);
    }
    assert forall|k: PacketKind, p: nat| #[trigger] o.v_crypto_received(k, p) == o.v_crx_spec(k).arrived().contains_key(p) by {
        lemma_received_arrived(o, k, p);
    }
    lemma_unfold_v_live(o, PacketKind::Initial);
    lemma_unfold_v_live(o, PacketKind::Handshake);
    lemma_unfold_v_crx_spec(c, PacketKind::Initial);
    lemma_unfold_v_crx_spec(o, PacketKind::Initial);
    lemma_unfold_v_crx_spec(c, PacketKind::Handshake);
    lemma_unfold_v_crx_spec(o, PacketKind::Handshake);
}

/// `v_crypto_received` is `CryptoStream::arrived`'s domain.
proof fn lemma_received_arrived(c: SpecConn, k: PacketKind, p: nat)
    ensures
        c.v_crypto_received(k, p) == c.v_crx_spec(k).arrived().contains_key(p),
{
    lemma_unfold_v_crypto_received(c, k, p);
    lemma_unfold_v_crx_spec(c, k);
    c.v_crx_spec(k).lemma_received(p);
}

/// `v_crypto_kept_sent` (a CRYPTO write's frame) opened over the vocabulary: the Initial read offset and end do not go
/// back, the Initial history only grows, completion is not undone, the connection does not reopen, no space comes back, a live Initial or
/// Handshake space's read offset stays while open, no level holds more, and no transport parameters appear.
pub proof fn lemma_sent_elim(c: SpecConn, o: SpecConn)
    requires
        c.v_crypto_kept_sent(o),
    ensures
        c.v_frames_same(o),
        c.v_pns_keyed(o),
        c.rx_log == o.rx_log,
        c.v_crypto_base_spec(PacketKind::Initial) >= o.v_crypto_base_spec(PacketKind::Initial),
        c.v_crypto_end_spec(PacketKind::Initial) >= o.v_crypto_end_spec(PacketKind::Initial),
        forall|p: nat| #[trigger]
            o.v_crypto_received(PacketKind::Initial, p) ==> c.v_crypto_received(PacketKind::Initial, p),
        forall|p: nat| #[trigger]
            c.v_crypto_received(PacketKind::Initial, p) ==> o.v_crypto_received(PacketKind::Initial, p),
        forall|p: nat| #[trigger]
            c.v_crypto_received(PacketKind::Handshake, p) ==> o.v_crypto_received(PacketKind::Handshake, p),
        o.v_live(PacketKind::OneRtt) ==> c.v_live(PacketKind::OneRtt),
        c.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        c.v_live(PacketKind::Initial) ==> o.v_live(PacketKind::Initial),
        c.v_live(PacketKind::Handshake) ==> o.v_live(PacketKind::Handshake),
        c.v_phase_spec() is Open && c.v_live(PacketKind::Initial) ==> c.v_crypto_base_spec(PacketKind::Initial)
            == o.v_crypto_base_spec(PacketKind::Initial),
        c.v_phase_spec() is Open && c.v_live(PacketKind::Handshake) ==> c.v_crypto_base_spec(PacketKind::Handshake)
            == o.v_crypto_base_spec(PacketKind::Handshake),
        forall|k: PacketKind| #[trigger] c.v_crypto_held(k) <= o.v_crypto_held(k),
        forall|k: PacketKind| #[trigger] c.v_crypto_load(k) <= o.v_crypto_load(k),
        c.v_peer_tp_known_spec() ==> o.v_peer_tp_known_spec(),
        c.v_crypto_backlog() <= o.v_crypto_backlog(),
{
    lemma_none_new(c, o, None, 0);
    lemma_unfold_v_crypto_kept_sent(c, o);
    lemma_unfold_v_crypto_recv_kept(c, o, None, 0);
    lemma_unfold_v_peer_tp_known_spec(c);
    lemma_unfold_v_peer_tp_known_spec(o);
    lemma_unfold_v_phase_spec(c);
    lemma_unfold_v_phase_spec(o);
    lemma_unfold_v_crypto_base_spec(c, PacketKind::Handshake);
    lemma_unfold_v_crypto_base_spec(o, PacketKind::Handshake);
    lemma_unfold_v_crypto_base_spec(c, PacketKind::Initial);
    lemma_unfold_v_crypto_base_spec(o, PacketKind::Initial);
    assert forall|k: PacketKind| #[trigger] c.v_live(k) == match k {
        PacketKind::Initial => c.live.live_i,
        PacketKind::Handshake => c.live.live_h,
        PacketKind::OneRtt => c.live.complete,
    } && o.v_live(k) == match k {
        PacketKind::Initial => o.live.live_i,
        PacketKind::Handshake => o.live.live_h,
        PacketKind::OneRtt => o.live.complete,
    } by {
        lemma_unfold_v_live(c, k);
        lemma_unfold_v_live(o, k);
    }
    assert(c.v_live(PacketKind::Initial) == c.live.live_i);
    assert(o.v_live(PacketKind::Initial) == o.live.live_i);
    assert(c.v_live(PacketKind::Handshake) == c.live.live_h);
    assert(o.v_live(PacketKind::Handshake) == o.live.live_h);
    assert(c.v_live(PacketKind::OneRtt) == c.live.complete);
    assert(o.v_live(PacketKind::OneRtt) == o.live.complete);
    assert forall|p: nat| #[trigger] o.v_crypto_received(PacketKind::Initial, p) implies c.v_crypto_received(
        PacketKind::Initial,
        p,
    ) by {
        lemma_unfold_v_crypto_received(c, PacketKind::Initial, p);
        lemma_unfold_v_crypto_received(o, PacketKind::Initial, p);
    }
    assert forall|k: PacketKind| #[trigger] c.v_crypto_held(k) <= o.v_crypto_held(k) by {
        lemma_unfold_v_crypto_held(c, k);
        lemma_unfold_v_crypto_held(o, k);
        lemma_unfold_v_crx_spec(c, k);
        lemma_unfold_v_crx_spec(o, k);
    }
    assert forall|k: PacketKind| #[trigger] c.v_crypto_load(k) <= o.v_crypto_load(k) by {
        lemma_unfold_v_crypto_load(c, k);
        lemma_unfold_v_crypto_load(o, k);
        lemma_unfold_v_crx_spec(c, k);
        lemma_unfold_v_crx_spec(o, k);
    }
}

/// `v_crypto_kept` opened over the vocabulary: `lemma_sent_elim`, and TLS may still write as much.
pub proof fn lemma_kept_elim(c: SpecConn, o: SpecConn)
    requires
        c.v_crypto_kept(o),
    ensures
        c.v_frames_same(o),
        c.v_pns_keyed(o),
        c.rx_log == o.rx_log,
        c.v_crypto_base_spec(PacketKind::Initial) >= o.v_crypto_base_spec(PacketKind::Initial),
        c.v_crypto_end_spec(PacketKind::Initial) >= o.v_crypto_end_spec(PacketKind::Initial),
        forall|p: nat| #[trigger]
            o.v_crypto_received(PacketKind::Initial, p) ==> c.v_crypto_received(PacketKind::Initial, p),
        forall|p: nat| #[trigger]
            c.v_crypto_received(PacketKind::Initial, p) ==> o.v_crypto_received(PacketKind::Initial, p),
        forall|p: nat| #[trigger]
            c.v_crypto_received(PacketKind::Handshake, p) ==> o.v_crypto_received(PacketKind::Handshake, p),
        o.v_live(PacketKind::OneRtt) ==> c.v_live(PacketKind::OneRtt),
        c.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        c.v_live(PacketKind::Initial) ==> o.v_live(PacketKind::Initial),
        c.v_live(PacketKind::Handshake) ==> o.v_live(PacketKind::Handshake),
        c.v_phase_spec() is Open && c.v_live(PacketKind::Initial) ==> c.v_crypto_base_spec(PacketKind::Initial)
            == o.v_crypto_base_spec(PacketKind::Initial),
        c.v_phase_spec() is Open && c.v_live(PacketKind::Handshake) ==> c.v_crypto_base_spec(PacketKind::Handshake)
            == o.v_crypto_base_spec(PacketKind::Handshake),
        forall|k: PacketKind| #[trigger] c.v_crypto_held(k) <= o.v_crypto_held(k),
        forall|k: PacketKind| #[trigger] c.v_crypto_load(k) <= o.v_crypto_load(k),
        c.v_peer_tp_known_spec() ==> o.v_peer_tp_known_spec(),
        c.v_crypto_backlog() <= o.v_crypto_backlog(),
        c.v_tls_left_spec() >= o.v_tls_left_spec(),
        c.v_tls_out() == o.v_tls_out(),
        c.hs.local_tp == o.hs.local_tp,
        c.hs.peer_tp == o.hs.peer_tp,
{
    lemma_unfold_v_tp_same(c, o);
    lemma_unfold_v_tls_out(c);
    lemma_unfold_v_tls_out(o);
    lemma_unfold_v_crypto_kept(c, o);
    lemma_unfold_v_crypto_kept_g(c, o, 0);
    lemma_unfold_v_crypto_kept_bg(c, o, None, 0);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_written_same(c, o);
    lemma_unfold_v_crypto_kept_sent(c, o);
    lemma_sent_elim(c, o);
}

/// A connection step that keeps the CRYPTO state keeps `qsg_batch_ok`.
pub proof fn lemma_batch_kept(v0: SpecQuicServer, v1: SpecQuicServer)
    requires
        qsg_batch_ok(v0),
        v1 == (SpecQuicServer { h3s: v1.h3s, keys: v1.keys, ..v0 }),
        v1.h3s.conn.v_crypto_kept(v0.h3s.conn),
        v1.h3s.conn.v_live(PacketKind::OneRtt) ==> v0.h3s.conn.v_live(PacketKind::OneRtt) || installed(v0.log, Level::OneRtt),
        conn_inv(v1.h3s.conn),
    ensures
        qsg_batch_ok(v1),
{
    let c = v1.h3s.conn;
    let o = v0.h3s.conn;
    lemma_kept_elim(c, o);
    crate::api_spec::tls_broke::lemma_scid_same(c, o);
    crate::api_spec::qs_keyed::lemma_wrote_kept(c, o, v0.log);
    super::out::lemma_out_kept(c, o, v0.tls);
    lemma_rx_kept_of(c, o);
    lemma_rx_kept(c, o, v0.tls.wire, v0.fed_i, v0.fed_h);
    reveal(qsg_init_ok);
    reveal(qsg_fed_ok);
    reveal(qsg_phase_ok);
    reveal(qsg_send_ok);
    assert(qsg_init_ok(c, v0.level, v0.init_end, v0.fed_i, v0.init_rx));
    assert(qsg_fed_ok(c, v0.fed_i, v0.fed_h));
    assert(qsg_phase_ok(c, v0.tls));
}

/// A CRYPTO write that leaves the connection room for what TLS may still send keeps `qsg_batch_ok`.
pub proof fn lemma_batch_sent(v0: SpecQuicServer, v1: SpecQuicServer)
    requires
        qsg_batch_ok(v0),
        v1 == (SpecQuicServer { h3s: v1.h3s, keys: v1.keys, ..v0 }),
        v1.h3s.conn.v_crypto_kept_sent(v0.h3s.conn),
        tls::send_bound::send_pot(v0.tls.hs.phase) <= v1.h3s.conn.v_tls_left_spec(),
        super::out::qsg_out_ok(v1.h3s.conn, v1.tls.wire),
        crate::api_spec::qs_keyed::wrote_ok(v1.h3s.conn, v0.log),
        conn_inv(v1.h3s.conn),
    ensures
        qsg_batch_ok(v1),
{
    let c = v1.h3s.conn;
    let o = v0.h3s.conn;
    lemma_sent_elim(c, o);
    lemma_unfold_v_crypto_kept_sent(c, o);
    crate::api_spec::tls_broke::lemma_scid_same(c, o);
    lemma_unfold_v_tp_same(c, o);
    reveal(super::out::qsg_tp_ok);
    lemma_rx_kept_sent(c, o);
    lemma_rx_kept(c, o, v0.tls.wire, v0.fed_i, v0.fed_h);
    reveal(qsg_init_ok);
    reveal(qsg_fed_ok);
    reveal(qsg_phase_ok);
    reveal(qsg_send_ok);
    assert(qsg_init_ok(c, v0.level, v0.init_end, v0.fed_i, v0.init_rx));
    assert(qsg_fed_ok(c, v0.fed_i, v0.fed_h));
    assert(qsg_phase_ok(c, v0.tls));
}

/// `lemma_batch_kept` for `qsg_core_ok`: the step keeps the transport parameters and the streams too.
pub proof fn lemma_core_kept(v0: SpecQuicServer, v1: SpecQuicServer)
    requires
        qsg_core_ok(v0),
        v1 == (SpecQuicServer { h3s: v1.h3s, keys: v1.keys, ..v0 }),
        v1.h3s.conn.v_crypto_kept(v0.h3s.conn),
        tp_kept(v1.h3s.conn, v0.h3s.conn),
        conn_inv(v1.h3s.conn),
    ensures
        qsg_core_ok(v1),
{
    lemma_batch_kept(v0, v1);
    lemma_kept_elim(v1.h3s.conn, v0.h3s.conn);
    lemma_upto_kept(v0, v1, answers(v0.log).len() as int);
    reveal(qsg_known_ok);
    reveal(qsg_done_ok);
    lemma_kept_elim(v1.h3s.conn, v0.h3s.conn);
    if v1.h3s.conn.v_phase_spec() is Open {
        super::out::lemma_open_kept(v1.h3s.conn, v0.h3s.conn, v0.tls);
    }
}

/// A connection step that keeps the CRYPTO state (`v_crypto_kept`) keeps every part but the key slots; the new
/// connection's invariant (`ConnApi::lemma_wf`, through `H3ServerApi::lemma_wf`) gives the read offset's bound.
pub proof fn lemma_conn_ok_kept(v0: SpecQuicServer, v1: SpecQuicServer)
    requires
        qsg_conn_ok(v0),
        v1 == (SpecQuicServer { h3s: v1.h3s, keys: v1.keys, ..v0 }),
        v1.h3s.conn.v_crypto_kept(v0.h3s.conn),
        tp_kept(v1.h3s.conn, v0.h3s.conn),
        conn_inv(v1.h3s.conn),
    ensures
        qsg_conn_ok(v1),
{
    let c = v1.h3s.conn;
    let o = v0.h3s.conn;
    lemma_core_kept(v0, v1);
    lemma_kept_elim(c, o);
    assert(ended_ok(v1)) by {
        reveal(ended_ok);
    }
    assert forall|k: PacketKind|
        #[trigger] c.v_crypto_held(k) <= quic::crypto_stream::MAX_CRYPTO_BUFFER && c.v_crypto_base_spec(k)
            <= c.v_crypto_contiguous_spec(k) && c.v_crypto_load(k) <= quic::crypto_stream::MAX_CRYPTO_BUFFER
            + MAX_UDP_PAYLOAD by {
        assert(o.v_crypto_held(k) <= quic::crypto_stream::MAX_CRYPTO_BUFFER);
    }
}

/// `settle`'s held bound: a step that keeps the CRYPTO state from a view within its loads, and held within bound
/// while open; once not open, every level's positions are dropped.
pub proof fn lemma_settle_held(c: SpecConn, o: SpecConn)
    requires
        c.v_crypto_kept(o),
        conn_inv(c),
        forall|k: PacketKind| #[trigger] o.v_crypto_load(k) <= quic::crypto_stream::MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD,
        o.v_phase_spec() is Open ==> v_crypto_held_ok(o),
        c.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        !(c.v_phase_spec() is Open) ==> forall|k: PacketKind| #[trigger] c.v_crypto_held(k) == 0,
    ensures
        v_crypto_held_ok(c),
{
    lemma_kept_elim(c, o);
    assert forall|k: PacketKind|
        #[trigger] c.v_crypto_held(k) <= quic::crypto_stream::MAX_CRYPTO_BUFFER && c.v_crypto_base_spec(k)
            <= c.v_crypto_contiguous_spec(k) && c.v_crypto_load(k) <= quic::crypto_stream::MAX_CRYPTO_BUFFER
            + MAX_UDP_PAYLOAD by {
        assert(o.v_crypto_load(k) <= quic::crypto_stream::MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD);
        if c.v_phase_spec() is Open {
            assert(o.v_crypto_held(k) <= quic::crypto_stream::MAX_CRYPTO_BUFFER);
        }
    }
}

/// `v_crypto_kept`'s backlog clause alone.
pub proof fn lemma_kept_backlog(c: SpecConn, o: SpecConn)
    requires
        c.v_crypto_kept(o),
    ensures
        c.v_crypto_backlog() <= o.v_crypto_backlog(),
        c.v_tls_left_spec() >= o.v_tls_left_spec(),
{
    lemma_unfold_v_crypto_kept(c, o);
    lemma_unfold_v_crypto_kept_g(c, o, 0);
    lemma_unfold_v_crypto_kept_bg(c, o, None, 0);
    lemma_unfold_v_crypto_recv_kept(c, o, None, 0);
}

/// `v_crypto_kept_but(o, skip)` opened over the vocabulary, as `lemma_kept_elim` but the read offset of `skip` may
/// move, with `v_read_same`'s received history and completion.
pub proof fn lemma_read_elim(c: SpecConn, o: SpecConn, skip: Option<PacketKind>)
    requires
        c.v_crypto_kept_but(o, skip),
        c.v_read_same(o),
    ensures
        c.v_frames_same(o),
        c.v_pns_keyed(o),
        c.rx_log == o.rx_log,
        c.v_crypto_base_spec(PacketKind::Initial) >= o.v_crypto_base_spec(PacketKind::Initial),
        c.v_crypto_end_spec(PacketKind::Initial) >= o.v_crypto_end_spec(PacketKind::Initial),
        forall|k: PacketKind, p: nat| #[trigger] c.v_crypto_received(k, p) == o.v_crypto_received(k, p),
        o.v_live(PacketKind::OneRtt) == c.v_live(PacketKind::OneRtt),
        c.v_live(PacketKind::Initial) ==> o.v_live(PacketKind::Initial),
        c.v_live(PacketKind::Handshake) ==> o.v_live(PacketKind::Handshake),
        skip != Some(PacketKind::Initial) && c.v_phase_spec() is Open && c.v_live(PacketKind::Initial)
            ==> c.v_crypto_base_spec(PacketKind::Initial) == o.v_crypto_base_spec(PacketKind::Initial),
        skip != Some(PacketKind::Handshake) && c.v_phase_spec() is Open && c.v_live(PacketKind::Handshake)
            ==> c.v_crypto_base_spec(PacketKind::Handshake) == o.v_crypto_base_spec(PacketKind::Handshake),
        forall|k: PacketKind| #[trigger] c.v_crypto_held(k) <= o.v_crypto_held(k),
        forall|k: PacketKind| #[trigger] c.v_crypto_load(k) <= o.v_crypto_load(k),
        c.v_peer_tp_known_spec() == o.v_peer_tp_known_spec(),
        c.v_crypto_backlog() <= o.v_crypto_backlog(),
        c.v_tls_left_spec() >= o.v_tls_left_spec(),
        c.v_tls_out() == o.v_tls_out(),
        c.hs.local_tp == o.hs.local_tp,
        c.hs.peer_tp == o.hs.peer_tp,
{
    lemma_unfold_v_tp_same(c, o);
    lemma_unfold_v_tls_out(c);
    lemma_unfold_v_tls_out(o);
    lemma_unfold_v_crypto_kept_but(c, o, skip);
    lemma_unfold_v_crypto_kept_bg(c, o, skip, 0);
    lemma_unfold_v_crypto_recv_kept(c, o, skip, 0);
    lemma_unfold_v_read_same(c, o);
    lemma_unfold_v_hs_known_same(c, o);
    lemma_unfold_v_peer_tp_known_spec(c);
    lemma_unfold_v_peer_tp_known_spec(o);
    lemma_unfold_v_phase_spec(c);
    lemma_unfold_v_phase_spec(o);
    lemma_unfold_v_crypto_base_spec(c, PacketKind::Handshake);
    lemma_unfold_v_crypto_base_spec(o, PacketKind::Handshake);
    lemma_unfold_v_crypto_base_spec(c, PacketKind::Initial);
    lemma_unfold_v_crypto_base_spec(o, PacketKind::Initial);
    lemma_unfold_v_crypto_end_spec(c, PacketKind::Initial);
    lemma_unfold_v_crypto_end_spec(o, PacketKind::Initial);
    assert forall|k: PacketKind| #[trigger] c.v_live(k) == match k {
        PacketKind::Initial => c.live.live_i,
        PacketKind::Handshake => c.live.live_h,
        PacketKind::OneRtt => c.live.complete,
    } && o.v_live(k) == match k {
        PacketKind::Initial => o.live.live_i,
        PacketKind::Handshake => o.live.live_h,
        PacketKind::OneRtt => o.live.complete,
    } by {
        lemma_unfold_v_live(c, k);
        lemma_unfold_v_live(o, k);
    }
    assert(c.v_live(PacketKind::Initial) == c.live.live_i);
    assert(o.v_live(PacketKind::Initial) == o.live.live_i);
    assert(c.v_live(PacketKind::Handshake) == c.live.live_h);
    assert(o.v_live(PacketKind::Handshake) == o.live.live_h);
    assert(c.v_live(PacketKind::OneRtt) == c.live.complete);
    assert(o.v_live(PacketKind::OneRtt) == o.live.complete);
    assert forall|k: PacketKind| #[trigger] c.v_crypto_held(k) <= o.v_crypto_held(k) by {
        lemma_unfold_v_crypto_held(c, k);
        lemma_unfold_v_crypto_held(o, k);
        lemma_unfold_v_crx_spec(c, k);
        lemma_unfold_v_crx_spec(o, k);
    }
    assert forall|k: PacketKind| #[trigger] c.v_crypto_load(k) <= o.v_crypto_load(k) by {
        lemma_unfold_v_crypto_load(c, k);
        lemma_unfold_v_crypto_load(o, k);
        lemma_unfold_v_crx_spec(c, k);
        lemma_unfold_v_crx_spec(o, k);
    }
}

/// A CRYPTO read of `n` bytes at `l` (at or above TLS's level), counted in the fed counts, keeps `qsg_core_ok`'s parts but
/// the record's tie (`lemma_rx_read`).
#[verifier::spinoff_prover]
pub proof fn lemma_core_read(v0: SpecQuicServer, v1: SpecQuicServer, l: Level, n: nat)
    requires
        qsg_calls_ok(v0),
        level_rank(l) >= level_rank(v0.level),
        v1 == (SpecQuicServer { h3s: v1.h3s, fed_i: v1.fed_i, fed_h: v1.fed_h, ..v0 }),
        v1.v_fed_spec(Level::Initial) == v0.v_fed_spec(Level::Initial) + (if l is Initial { n } else { 0 }),
        v1.v_fed_spec(Level::Handshake) == v0.v_fed_spec(Level::Handshake) + (if l is Handshake { n } else { 0 }),
        v1.h3s.conn.v_crypto_kept_but(v0.h3s.conn, Some(crate::glue::level_kind(l))),
        v1.h3s.conn.v_read_same(v0.h3s.conn),
        v1.h3s.conn.v_phase_spec() == v0.h3s.conn.v_phase_spec(),
        v0.h3s.conn.v_phase_spec() is Open ==> v1.h3s.conn.v_crypto_base_spec(crate::glue::level_kind(l))
            == v0.h3s.conn.v_crypto_base_spec(crate::glue::level_kind(l)) + n,
        !(v0.h3s.conn.v_phase_spec() is Open) ==> n == 0,
        tp_kept(v1.h3s.conn, v0.h3s.conn),
        conn_inv(v0.h3s.conn),
        conn_inv(v1.h3s.conn),
    ensures
        qsg_glue_ok(v1),
        qsg_known_ok(v1.h3s.conn, v1.tls),
        qsg_done_ok(v1.h3s.conn, v1.tls),
{
    let c = v1.h3s.conn;
    let o = v0.h3s.conn;
    lemma_read_elim(c, o, Some(crate::glue::level_kind(l)));
    reveal(qsg_known_ok);
    crate::api_spec::tls_broke::lemma_scid_same(c, o);
    assert(crate::api_spec::qs_keyed::wrote_ok(c, v0.log)) by {
        crate::api_spec::qs_keyed::lemma_wrote_kept(c, o, v0.log);
    }
    super::out::lemma_out_kept(c, o, v0.tls);
    if c.v_phase_spec() is Open {
        super::out::lemma_open_kept(c, o, v0.tls);
    }
    reveal(qsg_init_ok);
    reveal(qsg_fed_ok);
    reveal(qsg_phase_ok);
    reveal(qsg_send_ok);
    reveal(qsg_known_ok);
    reveal(qsg_done_ok);
    assert(c.v_crypto_base_spec(PacketKind::Initial) <= c.v_crypto_end_spec(PacketKind::Initial));
    assert(o.v_crypto_base_spec(PacketKind::Initial) <= o.v_crypto_end_spec(PacketKind::Initial));
    assert(v1.fed_i <= c.v_crypto_end_spec(PacketKind::Initial)) by {
        if l is Initial && o.v_phase_spec() is Open {
            if !o.v_live(PacketKind::Initial) {
                assert(o.v_crypto_base_spec(PacketKind::Initial) == o.v_crypto_end_spec(PacketKind::Initial));
            }
        }
    }
    assert(qsg_init_ok(c, v1.level, v1.init_end, v1.fed_i, v1.init_rx));
    assert(qsg_fed_ok(c, v1.fed_i, v1.fed_h));
    assert(qsg_phase_ok(c, v1.tls));
}

/// `v_crypto_kept` implies `v_crypto_kept_base`.
pub proof fn lemma_kept_base_of(c: SpecConn, o: SpecConn)
    requires
        c.v_crypto_kept(o),
    ensures
        c.v_crypto_kept_base(o),
{
    lemma_unfold_v_crypto_kept(c, o);
    lemma_unfold_v_crypto_kept_g(c, o, 0);
    lemma_unfold_v_crypto_kept_base(c, o);
    lemma_unfold_v_crypto_kept_but(c, o, None);
}

/// `lemma_kept_elim` from `v_crypto_kept_base`, less the transport-parameters frame.
pub proof fn lemma_base_elim(c: SpecConn, o: SpecConn)
    requires
        c.v_crypto_kept_base(o),
    ensures
        c.v_frames_same(o),
        c.v_pns_keyed(o),
        c.rx_log == o.rx_log,
        c.v_crypto_base_spec(PacketKind::Initial) >= o.v_crypto_base_spec(PacketKind::Initial),
        c.v_crypto_end_spec(PacketKind::Initial) >= o.v_crypto_end_spec(PacketKind::Initial),
        forall|p: nat| #[trigger]
            o.v_crypto_received(PacketKind::Initial, p) ==> c.v_crypto_received(PacketKind::Initial, p),
        forall|p: nat| #[trigger]
            c.v_crypto_received(PacketKind::Initial, p) ==> o.v_crypto_received(PacketKind::Initial, p),
        forall|p: nat| #[trigger]
            c.v_crypto_received(PacketKind::Handshake, p) ==> o.v_crypto_received(PacketKind::Handshake, p),
        o.v_live(PacketKind::OneRtt) ==> c.v_live(PacketKind::OneRtt),
        c.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        c.v_live(PacketKind::Initial) ==> o.v_live(PacketKind::Initial),
        c.v_live(PacketKind::Handshake) ==> o.v_live(PacketKind::Handshake),
        c.v_phase_spec() is Open && c.v_live(PacketKind::Initial) ==> c.v_crypto_base_spec(PacketKind::Initial)
            == o.v_crypto_base_spec(PacketKind::Initial),
        c.v_phase_spec() is Open && c.v_live(PacketKind::Handshake) ==> c.v_crypto_base_spec(PacketKind::Handshake)
            == o.v_crypto_base_spec(PacketKind::Handshake),
        forall|k: PacketKind| #[trigger] c.v_crypto_held(k) <= o.v_crypto_held(k),
        forall|k: PacketKind| #[trigger] c.v_crypto_load(k) <= o.v_crypto_load(k),
        c.v_crypto_backlog() <= o.v_crypto_backlog(),
        c.v_tls_left_spec() >= o.v_tls_left_spec(),
        c.v_tls_out() == o.v_tls_out(),
{
    lemma_none_new(c, o, None, 0);
    lemma_unfold_v_tls_out(c);
    lemma_unfold_v_tls_out(o);
    lemma_unfold_v_crypto_kept_base(c, o);
    lemma_unfold_v_crypto_kept_but(c, o, None);
    lemma_unfold_v_crypto_kept_bg(c, o, None, 0);
    lemma_unfold_v_crypto_recv_kept(c, o, None, 0);
    lemma_unfold_v_phase_spec(c);
    lemma_unfold_v_phase_spec(o);
    lemma_unfold_v_crypto_base_spec(c, PacketKind::Handshake);
    lemma_unfold_v_crypto_base_spec(o, PacketKind::Handshake);
    lemma_unfold_v_crypto_base_spec(c, PacketKind::Initial);
    lemma_unfold_v_crypto_base_spec(o, PacketKind::Initial);
    assert forall|k: PacketKind| #[trigger] c.v_live(k) == match k {
        PacketKind::Initial => c.live.live_i,
        PacketKind::Handshake => c.live.live_h,
        PacketKind::OneRtt => c.live.complete,
    } && o.v_live(k) == match k {
        PacketKind::Initial => o.live.live_i,
        PacketKind::Handshake => o.live.live_h,
        PacketKind::OneRtt => o.live.complete,
    } by {
        lemma_unfold_v_live(c, k);
        lemma_unfold_v_live(o, k);
    }
    assert(c.v_live(PacketKind::Initial) == c.live.live_i);
    assert(o.v_live(PacketKind::Initial) == o.live.live_i);
    assert(c.v_live(PacketKind::Handshake) == c.live.live_h);
    assert(o.v_live(PacketKind::Handshake) == o.live.live_h);
    assert(c.v_live(PacketKind::OneRtt) == c.live.complete);
    assert(o.v_live(PacketKind::OneRtt) == o.live.complete);
    assert forall|p: nat| #[trigger] o.v_crypto_received(PacketKind::Initial, p) implies c.v_crypto_received(
        PacketKind::Initial,
        p,
    ) by {
        lemma_unfold_v_crypto_received(c, PacketKind::Initial, p);
        lemma_unfold_v_crypto_received(o, PacketKind::Initial, p);
    }
    assert forall|k: PacketKind| #[trigger] c.v_crypto_held(k) <= o.v_crypto_held(k) by {
        lemma_unfold_v_crypto_held(c, k);
        lemma_unfold_v_crypto_held(o, k);
        lemma_unfold_v_crx_spec(c, k);
        lemma_unfold_v_crx_spec(o, k);
    }
    assert forall|k: PacketKind| #[trigger] c.v_crypto_load(k) <= o.v_crypto_load(k) by {
        lemma_unfold_v_crypto_load(c, k);
        lemma_unfold_v_crypto_load(o, k);
        lemma_unfold_v_crx_spec(c, k);
        lemma_unfold_v_crx_spec(o, k);
    }
}

/// `lemma_batch_kept` from `v_crypto_kept_base`: the peer's parameters may appear, while TLS is past its ClientHello
/// phases.
pub proof fn lemma_batch_kept_base(v0: SpecQuicServer, v1: SpecQuicServer)
    requires
        qsg_batch_ok(v0),
        v1 == (SpecQuicServer { h3s: v1.h3s, keys: v1.keys, ..v0 }),
        v1.h3s.conn.v_crypto_kept_base(v0.h3s.conn),
        conn_inv(v1.h3s.conn),
        spec_rank(v0.tls.hs.phase) <= 1,
        v1.h3s.conn.v_live(PacketKind::OneRtt) ==> v0.h3s.conn.v_live(PacketKind::OneRtt),
        // the client's transport parameters may be new
        super::out::qsg_tp_ok(v1.h3s.conn, v1.tls),
    ensures
        qsg_batch_ok(v1),
{
    let c = v1.h3s.conn;
    let o = v0.h3s.conn;
    lemma_base_elim(c, o);
    crate::api_spec::qs_keyed::lemma_wrote_kept(c, o, v0.log);
    reveal(super::out::qsg_out_ok);
    lemma_rx_kept_base(c, o);
    lemma_rx_kept(c, o, v0.tls.wire, v0.fed_i, v0.fed_h);
    reveal(qsg_init_ok);
    reveal(qsg_fed_ok);
    reveal(qsg_phase_ok);
    reveal(qsg_send_ok);
    assert(qsg_init_ok(c, v0.level, v0.init_end, v0.fed_i, v0.init_rx));
    assert(qsg_fed_ok(c, v0.fed_i, v0.fed_h));
    assert(qsg_phase_ok(c, v0.tls));
}

/// TLS leaves Initial (to `l`): `init_end` and `init_rx` record what the connection has received there, which TLS was
/// handed whole and read.
pub proof fn lemma_leave_initial(v0: SpecQuicServer, v1: SpecQuicServer, l: Level)
    requires
        qsg_batch_ok(v0),
        v0.level is Initial,
        !(l is Initial),
        conn_inv(v0.h3s.conn),
        v0.h3s.conn.v_crypto_end_spec(PacketKind::Initial) <= v0.h3s.conn.v_crypto_base_spec(PacketKind::Initial),
        v0.h3s.conn.v_crypto_end_spec(PacketKind::Initial) <= v0.fed_i,
        l is OneRtt ==> v0.h3s.conn.v_live(PacketKind::OneRtt),
        l is Handshake ==> v0.tls.wire.hs is Some,
        v1 == (SpecQuicServer {
            level: l,
            init_end: v0.h3s.conn.v_crypto_end_spec(PacketKind::Initial) as u64,
            init_rx: v0.h3s.conn,
            ..v0
        }),
    ensures
        qsg_batch_ok(v1),
{
    reveal(qsg_init_ok);
    reveal(qsg_fed_ok);
    let c = v0.h3s.conn;
    assert(qsg_init_ok(c, v1.level, v1.init_end, v1.fed_i, v1.init_rx));
}

/// TLS's level moves up from Handshake to 1-RTT on a completed connection.
pub proof fn lemma_level_up(v0: SpecQuicServer, v1: SpecQuicServer)
    requires
        qsg_batch_ok(v0),
        !(v0.level is Initial),
        v0.h3s.conn.v_live(PacketKind::OneRtt),
        v1 == (SpecQuicServer { level: Level::OneRtt, ..v0 }),
    ensures
        qsg_batch_ok(v1),
{
    reveal(qsg_init_ok);
}

/// The identity step keeps the CRYPTO state and the fed bound.
pub proof fn lemma_kept_refl(c: SpecConn)
    ensures
        c.v_crypto_kept(c),
        v_fed_kept(c, c),
{
    reveal(quic::api_spec::numbered::shut_kept);
    quic::api_spec::conn_rx::lemma_turned_refl(c);
    quic::api_spec::conn_rx::lemma_rx_run_refl(c);
    quic::api_spec::ld_frames::lemma_shed_refl(c.ld);
    lemma_unfold_v_tp_same(c, c);
    quic::api_spec::conn_on::lemma_on_refl(c);
    quic::api_spec::conn_fed::lemma_fed_kept(c, c, None, 0);
    lemma_unfold_v_crypto_kept(c, c);
    lemma_unfold_v_crypto_kept_g(c, c, 0);
    lemma_unfold_v_crypto_kept_bg(c, c, None, 0);
    lemma_unfold_v_crypto_recv_kept(c, c, None, 0);
    lemma_unfold_v_frames_kept_in(c, c);
    lemma_unfold_v_written_same(c, c);
    lemma_unfold_v_phase_spec(c);
    lemma_unfold_v_crypto_base_spec(c, PacketKind::Handshake);
    lemma_unfold_v_crypto_base_spec(c, PacketKind::Initial);
    lemma_unfold_v_crypto_end_spec(c, PacketKind::Initial);
    lemma_unfold_v_frames_same(c, c);
    lemma_unfold_v_pns_same(c, c);
    lemma_unfold_v_keyed_same(c, c);
    lemma_done_same(c, c);
    assert forall|p: nat| #[trigger] c.crypto.crx_i.received(p) implies c.crypto.crx_i.received(p) by {}
}

} // verus!

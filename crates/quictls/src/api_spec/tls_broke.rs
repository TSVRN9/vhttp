//! Why TLS closed a connection, said of its log alone (docs/master-theorem.md, D1): TLS refused a call with an alert, the client's
//! CRYPTO bytes were left behind at a level TLS moved past, or its transport parameters are not valid. Each is a function of the
//! packets taken and the calls of TLS, so it is what the acts of a life say too.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::qs_acts::*;
#[cfg(verus_keep_ghost)]
use super::qs_ensures::{
    allowed_qs_key_changes_err, allowed_qs_superseded_err, allowed_qs_tp_err, v_past_received, v_report_code, v_spec_key_events,
    v_tls_unconsumed,
};
use super::qs_fed::*;
use super::qs_heard::*;
use super::qs_held::*;
use super::qs_link::*;
use super::qs_tls::*;
use super::qs_view::*;
use super::tls_stop::*;
use crate::glue::*;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::*;
use quic::codes::{PROTOCOL_VIOLATION, TRANSPORT_PARAMETER_ERROR};
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::reassembly::rfc_received;
#[cfg(verus_keep_ghost)]
use quic::tp::rfc_transport_params;
use tls::api_spec::SpecTls;
use tls::config::SpecCertChain;
use tls::flight::{Level, SpecTlsEvent};
#[cfg(verus_keep_ghost)]
use tls::rfc8446_run::{lemma_params_cat, params_all, params_in};
use tls::server::*;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.3
//# When TLS
//# provides keys for a higher encryption level, if there is data from
//# a previous encryption level that TLS has not consumed, this MUST
//# be treated as a connection error of type PROTOCOL_VIOLATION.
// scope: When an endpoint receives a QUIC packet containing a CRYPTO frame from the network: the bytes are those of the packets taken.
/// TLS has left level `l` with bytes of the client's there that it did not consume: it holds them unread, or they lie past what it was
/// handed.
pub open spec fn left_unread(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, l: Level) -> bool {
    level_left(cfg, tp, log, l) && (spec_reader(tls_fold(cfg, tp, log).0, l).len() > 0 || got_past(log, level_kind(l), read_of(log, l).len()))
}

/// A CRYPTO byte of `k` at offset `n` or later arrived.
pub open spec fn got_past(log: Seq<TlsCall>, k: PacketKind, n: nat) -> bool {
    exists|p: nat| p >= n && #[trigger] rfc_received(got_crypto(log, k)).contains_key(p)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-7.4
//# An endpoint MUST treat receipt of a transport parameter with an
//# invalid value as a connection error of type
//# TRANSPORT_PARAMETER_ERROR.
//= https://www.rfc-editor.org/rfc/rfc9000#section-7.3
//# An endpoint MUST treat the following as a connection error of type
//# TRANSPORT_PARAMETER_ERROR or PROTOCOL_VIOLATION:
/// The client's transport parameters are in error with code `c`: they do not parse, or name another Source Connection ID than `scid`,
/// that of its first packet.
pub open spec fn params_bad(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, scid: Seq<u8>, c: u64) -> bool {
    params_in(tls_fold(cfg, tp, log).1) matches Some(b) && match rfc_transport_params(b, true) {
        Err(e) => e == c,
        Ok(t) => c == TRANSPORT_PARAMETER_ERROR && t.initial_source_connection_id != Some(scid),
    }
}

/// TLS's handshake over `log` broke a rule whose code is `c`.
#[verifier::opaque]
pub open spec fn tls_broke(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, scid: Seq<u8>, c: u64) -> bool {
    ||| tls_fold(cfg, tp, log).2 matches Some(e) && c == v_report_code(e)
    ||| c == PROTOCOL_VIOLATION && (left_unread(cfg, tp, log, Level::Initial) || left_unread(cfg, tp, log, Level::Handshake))
    ||| params_bad(cfg, tp, log, scid, c)
}

/// `v` recorded a transport close for what `tls_broke` names in its log.
#[verifier::opaque]
pub open spec fn closed_by_tls(v: SpecQuicServer) -> bool {
    v.h3s.conn.v_close_spec() matches Some((app, c, w)) && !app && w.len() == 0 && tls_broke(v.tls.cfg, v.tls.tp, v.log, v.h3s.conn.v_client_scid_spec(), c)
}

/// The record of `v` shows nothing that must end the connection: no packet was refused, TLS broke no rule (`tls_broke`), and no frame
/// it processed broke a MUST (`all_judged`).
#[verifier::opaque]
pub open spec fn clean(v: SpecQuicServer) -> bool {
    let c = v.h3s.conn;
    &&& none_refused(v.log)
    &&& forall|e: u64| !#[trigger] tls_broke(v.tls.cfg, v.tls.tp, v.log, c.v_client_scid_spec(), e)
    &&& quic::rfc_conn::all_judged(quic::rfc_conn::ends_of(c), c.rx_log, c.out_log)
}

/// The connection as the client's first datagram left it, before TLS's first step: its recovery is where its history led, and while it is open
/// no packet was refused and no frame taken must have ended it.
pub open spec fn born_clean(v: SpecQuicServer) -> bool {
    let c = v.h3s.conn;
    &&& quic::conn::conn_ld_ok(c)
    &&& c.v_phase_spec() is Open ==> none_refused(v.log) && quic::rfc_conn::all_judged(quic::rfc_conn::ends_of(c), c.rx_log, c.out_log)
}

/// While the connection is open its record is `clean`, and HTTP/3 was told all the streams had for it (`h3_on`); and always, no frame it
/// processed broke a MUST but the last, for which it closed (`conn_lawful`), and every packet refused has the code it closed with.
pub open spec fn unbroken(v: SpecQuicServer) -> bool {
    &&& v.h3s.conn.v_phase_spec() is Open ==> clean(v)
    &&& h3_on(v)
    &&& refused_said(v.h3s.conn, v.log)
    // no Initial packet was processed after a Handshake one (RFC 9001 §4.9.1)
    &&& crate::api_spec::qs_link::initials_early(crate::api_spec::qs_acts::got_pkts(v.log))
    &&& quic::rfc_conn::conn_lawful(v.h3s.conn)
}

/// The connection keeps why it ended (`conn_why_kept`), and what it had sent.
pub open spec fn end_kept(o: SpecQuicServer, n: SpecQuicServer) -> bool {
    &&& quic::conn::conn_why_kept(o.h3s.conn, n.h3s.conn)
    &&& quic::conn::log_grown(o.h3s.conn.v_out_log(), n.h3s.conn.v_out_log())
}

/// From `o` to `n` neither a packet nor TLS closed the connection: a close is HTTP/3's or the server's own, or for the AEAD's limits.
/// Nothing is logged.
#[verifier::opaque]
pub open spec fn aside_told(o: SpecQuicServer, n: SpecQuicServer) -> bool {
    &&& end_kept(o, n)
    &&& n.tls == o.tls && n.log == o.log
    &&& o.h3s.conn.v_phase_spec() is Open && n.h3s.conn.v_phase_spec() is Closing ==> (n.h3s.conn.v_close_spec() matches Some((app, c, w))
        && w.len() == 0 && (app || c == quic::codes::AEAD_LIMIT_REACHED))
}

/// From `o` to `n` an open connection closed, and not with an application's close: of a step that is `aside_told`, for the AEAD's limits.
pub open spec fn closes_aead(o: SpecQuicServer, n: SpecQuicServer) -> bool {
    &&& o.h3s.conn.v_phase_spec() is Open && n.h3s.conn.v_phase_spec() is Closing
    &&& n.h3s.conn.v_close_spec() matches Some((app, c, _)) && !app
}

/// What the log `b` has more than `a` is no call of TLS.
#[verifier::opaque]
pub open spec fn unfed(a: Seq<TlsCall>, b: Seq<TlsCall>) -> bool {
    forall|i: int| a.len() <= i < b.len() ==> !((#[trigger] b[i]) is Fed)
}

/// If TLS was not called from `o` to `n`, the connection has the client's transport parameters it had, and gave up no packet number space.
pub open spec fn uncalled(o: SpecQuicServer, n: SpecQuicServer) -> bool {
    unfed(o.log, n.log) ==> n.h3s.conn.hs.peer_tp == o.h3s.conn.hs.peer_tp && n.h3s.conn.live == o.h3s.conn.live
}

/// From `o` to `n` nothing closed the connection but what `tls_broke` names in the log then, and without a call of TLS nothing changed that
/// is TLS's to say (`uncalled`); one that had ended calls TLS no more, and logs nothing.
#[verifier::opaque]
pub open spec fn tls_told(o: SpecQuicServer, n: SpecQuicServer) -> bool {
    &&& uncalled(o, n)
    &&& if o.h3s.conn.v_phase_spec() is Open {
        !(n.h3s.conn.v_phase_spec() is Open) ==> closed_by_tls(n)
    } else {
        n.tls == o.tls && n.log == o.log && end_kept(o, n)
    }
}

/// No packet processed: the client's connection ID kept.
pub proof fn lemma_scid_same(c: SpecConn, o: SpecConn)
    requires
        c.v_pns_same(o),
    ensures
        c.v_client_scid_spec() == o.v_client_scid_spec(),
{
    unfold::lemma_unfold_v_pns_same(c, o);
    unfold::lemma_unfold_v_client_scid_spec(c);
    unfold::lemma_unfold_v_client_scid_spec(o);
}

/// The connection did not end.
pub proof fn lemma_tls_told_on(o: SpecQuicServer, n: SpecQuicServer)
    requires
        o.h3s.conn.v_phase_spec() is Open ==> n.h3s.conn.v_phase_spec() is Open,
        uncalled(o, n),
        !(o.h3s.conn.v_phase_spec() is Open) ==> n.tls == o.tls && n.log == o.log && end_kept(o, n),
    ensures
        tls_told(o, n),
{
    reveal(tls_told);
}

/// `n` is `m` but for its keys.
pub proof fn lemma_tls_told_same(o: SpecQuicServer, m: SpecQuicServer, n: SpecQuicServer)
    requires
        tls_told(o, m),
        n.h3s.conn == m.h3s.conn,
        n.tls == m.tls,
        n.log == m.log,
    ensures
        tls_told(o, n),
{
    reveal(tls_told);
    reveal(closed_by_tls);
}

/// The batch `dv` that TLS answered with, refused with `c`, and the log's entries of what was carried out of it.
pub proof fn lemma_batch_closed(v: SpecQuicServer, n: SpecQuicServer, dv: Seq<SpecTlsEvent>, c: u64)
    requires
        told_at(v, dv, 0),
        link_ok(v),
        v.h3s.conn.v_phase_spec() is Open,
        params_all(v.tls.wire, dv),
        v_spec_key_events(dv).1 ==> v.tls.hs.phase is Complete,
        batch_stop(v, dv) == Some(c),
        n.tls == v.tls,
        n.h3s.conn.v_client_scid_spec() == v.h3s.conn.v_client_scid_spec(),
        n.h3s.conn.v_close_spec() matches Some((app, x, w)) && !app && w.len() == 0 && x == c,
        log_by(v.log, n.log, None, seq![0u8]),
        log_by(v.log, n.log, None, seq![1u8]),
    ensures
        closed_by_tls(n),
{
    hide(link_ok);
    hide(told_at);
    lemma_batch_broke(v, dv, c);
    lemma_broke_only(v.tls.cfg, v.tls.tp, v.log, n.log, v.h3s.conn.v_client_scid_spec(), c);
    reveal(closed_by_tls);
}

/// Past the ClientHellos TLS has given the Handshake secrets.
proof fn lemma_has_secrets(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>)
    ensures
        past_hellos(tls_fold(cfg, tp, log).0) ==> level_left(cfg, tp, log, Level::Initial),
    decreases log.len(),
{
    hide(spec_on_crypto);
    reveal(level_left);
    if log.len() > 0 {
        let a = log.drop_last();
        lemma_has_secrets(cfg, tp, a);
        let (s, evs, stop) = tls_fold(cfg, tp, a);
        if stop is None && log.last() is Fed {
            let (l, data, rand) = (log.last()->Fed_level, log.last()->Fed_data, log.last()->Fed_rand);
            lemma_gives(cfg, tp, s, l, data, rand);
            if let (n, Ok(e)) = spec_on_crypto(cfg, tp, s, l, data, rand) {
                assert(tls_fold(cfg, tp, log) == (n, evs + e, None::<u64>));
                if past_hellos(s) {
                    let i = choose|i: int| 0 <= i < evs.len() && spec_secrets_level(#[trigger] evs[i], Level::Handshake);
                    assert((evs + e)[i] == evs[i]);
                    assert(spec_secrets_level(tls_fold(cfg, tp, log).1[i], Level::Handshake));
                } else if past_hellos(n) {
                    let i = choose|i: int| 0 <= i < e.len() && #[trigger] spec_secrets_level(e[i], Level::Handshake);
                    assert((evs + e)[evs.len() + i] == e[i]);
                    assert(spec_secrets_level(tls_fold(cfg, tp, log).1[evs.len() + i], Level::Handshake));
                }
            } else {
                assert(!past_hellos(tls_fold(cfg, tp, log).0));
            }
        } else {
            assert(tls_fold(cfg, tp, log) == (s, evs, stop));
        }
    }
}

/// TLS has answered the client's hello with its flight.
pub open spec fn past_hellos(s: SpecServerHs) -> bool {
    s.phase is WaitFinished || s.phase is Complete
}

/// The call that takes TLS past the ClientHellos gives the Handshake secrets; a refused one leaves it failed.
proof fn lemma_gives(cfg: Seq<SpecCertChain>, tp: Seq<u8>, s: SpecServerHs, l: Level, data: Seq<u8>, rand: Seq<u8>)
    ensures
        match spec_on_crypto(cfg, tp, s, l, data, rand) {
            (n, Ok(e)) => !past_hellos(s) && past_hellos(n) ==> exists|i: int|
                0 <= i < e.len() && #[trigger] spec_secrets_level(e[i], Level::Handshake),
            (n, Err(_)) => !past_hellos(n),
        },
{
    hide(spec_on_crypto);
    tls::whole::theorem_err_failed(cfg, tp, s, l, data, rand);
    crate::qsg::hello::lemma_hello_order(cfg, tp, s, l, data, rand);
}

/// The bytes past what TLS was given, in the connection's record and in the log's packets.
proof fn lemma_past_got(v: SpecQuicServer, l: Level)
    requires
        !(l is OneRtt),
        link_ok(v),
        v.h3s.conn.v_phase_spec() is Open,
        arrived_ok(v.h3s.conn, v.log, v.fed_i, v.fed_h, Level::Initial, Seq::empty()),
        v_past_received(v.h3s.conn, level_kind(l), v.v_fed_spec(l)),
    ensures
        got_past(v.log, level_kind(l), read_of(v.log, l).len()),
{
    reveal(taken_same);
    reveal(arrived_ok);
    let (c, k) = (v.h3s.conn, level_kind(l));
    let p = choose|p: nat| p >= v.v_fed_spec(l) && #[trigger] c.v_crypto_received(k, p);
    unfold::lemma_unfold_v_crypto_frames(c, k);
    unfold::lemma_unfold_v_crx_spec(c, k);
    unfold::lemma_unfold_v_crypto_received(c, k, p);
    c.v_crx_spec(k).lemma_received(p);
    assert(rfc_received(c.v_crypto_frames(k)) == rfc_received(got_crypto(v.log, k)));
    assert(rfc_received(got_crypto(v.log, k)).contains_key(p));
}

/// The refusal of TLS's answers `dv` (`batch_stop`) is one the log names.
#[verifier::spinoff_prover]
pub proof fn lemma_batch_broke(v: SpecQuicServer, dv: Seq<SpecTlsEvent>, c: u64)
    requires
        told_at(v, dv, 0),
        link_ok(v),
        v.h3s.conn.v_phase_spec() is Open,
        params_all(v.tls.wire, dv),
        v_spec_key_events(dv).1 ==> v.tls.hs.phase is Complete,
        batch_stop(v, dv) == Some(c),
    ensures
        tls_broke(v.tls.cfg, v.tls.tp, v.log, v.h3s.conn.v_client_scid_spec(), c),
{
    hide(link_ok);
    reveal(ran_ok);
    reveal(tls_broke);
    let (cfg, tp, log) = (v.tls.cfg, v.tls.tp, v.log);
    let evs = answers(log);
    let m = evs.len() - dv.len();
    assert(fold_ok(log, v.tls));
    lemma_has_secrets(cfg, tp, log);
    if allowed_qs_key_changes_err(v, dv) {
        assert(level_left(cfg, tp, log, Level::Initial)) by {
            if v_spec_key_events(dv).0 {
                reveal(level_left);
                let i = choose|i: int| 0 <= i < dv.len() && #[trigger] spec_secrets_level(dv[i], Level::Handshake);
                assert(evs[m + i] == dv[i]);
            }
        }
        if (v_spec_key_events(dv).0 || v_spec_key_events(dv).1) && v_tls_unconsumed(v, Level::Initial, PacketKind::Initial) {
            if v_past_received(v.h3s.conn, PacketKind::Initial, v.v_fed_spec(Level::Initial)) {
                lemma_past_got(v, Level::Initial);
            }
            assert(left_unread(cfg, tp, log, Level::Initial));
        } else {
            reveal(level_left);
            if v_past_received(v.h3s.conn, PacketKind::Handshake, v.v_fed_spec(Level::Handshake)) {
                lemma_past_got(v, Level::Handshake);
            }
            assert(left_unread(cfg, tp, log, Level::Handshake));
        }
    } else {
        let i = choose|i: int| 0 <= i < dv.len() && #[trigger] dv[i] is PeerParams && allowed_qs_tp_err(v.v_conn_spec(), dv[i]->PeerParams_0);
        reveal(params_all);
        let b = dv[i]->PeerParams_0;
        assert(v.tls.wire.peer_tp == Some(b));
        assert(params_in(evs) == Some(b));
        quic::tp::lemma_tp_code(b, 0, true, quic::tp::spec_default_tp(), 0, Seq::empty());
        assert(params_bad(cfg, tp, log, v.h3s.conn.v_client_scid_spec(), c));
    }
}

/// The alert that refused a call stops the run.
proof fn lemma_fold_alert(log: Seq<TlsCall>, t: SpecTls, l: Level, cur: Level, data: Seq<u8>, rand: Seq<u8>, e: u64)
    requires
        fold_ok(log, t),
        !(t.hs.phase is Failed),
        spec_on_crypto(t.cfg, t.tp, t.hs, l, data, rand).1 == Err::<Seq<SpecTlsEvent>, u64>(e),
    ensures
        tls_fold(t.cfg, t.tp, log.push(fed_entry(l, cur, data, rand, Err(e)))).2 == Some(e),
{
    hide(spec_on_crypto);
    let b = log.push(fed_entry(l, cur, data, rand, Err(e)));
    assert(b.drop_last() =~= log);
    assert(tls_fold(t.cfg, t.tp, log).2 is None);
}

/// And closes with its code.
pub proof fn lemma_alert_broke(log: Seq<TlsCall>, t: SpecTls, l: Level, cur: Level, data: Seq<u8>, rand: Seq<u8>, e: u64, scid: Seq<u8>)
    requires
        ran_ok(log, t),
        !(t.hs.phase is Failed),
        spec_on_crypto(t.cfg, t.tp, t.hs, l, data, rand).1 == Err::<Seq<SpecTlsEvent>, u64>(e),
    ensures
        tls_broke(t.cfg, t.tp, log.push(fed_entry(l, cur, data, rand, Err(e))), scid, v_report_code(e)),
{
    assert(fold_ok(log, t)) by { reveal(ran_ok) }
    lemma_fold_alert(log, t, l, cur, data, rand, e);
    lemma_stop_broke(t.cfg, t.tp, log.push(fed_entry(l, cur, data, rand, Err(e))), scid, e);
}

proof fn lemma_stop_broke(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, scid: Seq<u8>, e: u64)
    requires
        tls_fold(cfg, tp, log).2 == Some(e),
    ensures
        tls_broke(cfg, tp, log, scid, v_report_code(e)),
{
    reveal(tls_broke);
}

/// Data at Initial after TLS left it (`superseded`).
pub proof fn lemma_superseded_broke(v: SpecQuicServer)
    requires
        told(v),
        link_ok(v),
        v.h3s.conn.v_phase_spec() is Open,
        past_hellos(v.tls.hs),
        v.init_end == v.fed_i,
        allowed_qs_superseded_err(v),
    ensures
        tls_broke(v.tls.cfg, v.tls.tp, v.log, v.h3s.conn.v_client_scid_spec(), PROTOCOL_VIOLATION),
{
    reveal(tls_broke);
    assert(fold_ok(v.log, v.tls)) by { reveal(ran_ok) }
    lemma_has_secrets(v.tls.cfg, v.tls.tp, v.log);
    lemma_past_got(v, Level::Initial);
    assert(left_unread(v.tls.cfg, v.tls.tp, v.log, Level::Initial));
}

/// Entries that are neither a call of TLS nor a packet leave the reason: a key change, keys installed, bytes sent.
pub proof fn lemma_broke_push(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, e: TlsCall, scid: Seq<u8>, c: u64)
    requires
        e is KeyChange || e is Installed || e is Sent,
        tls_broke(cfg, tp, log, scid, c),
    ensures
        tls_broke(cfg, tp, log.push(e), scid, c),
{
    reveal(tls_broke);
    let b = log.push(e);
    lemma_fold_other(cfg, tp, log, e);
    lemma_got_push(log, e);
    assert forall|l: Level| #[trigger] left_unread(cfg, tp, b, l) == left_unread(cfg, tp, log, l) by {
        reveal(level_left);
        assert(read_of(b, l) == read_of(log, l));
        assert(got_crypto(b, level_kind(l)) == got_crypto(log, level_kind(l)));
        assert(got_past(b, level_kind(l), read_of(log, l).len()) == got_past(log, level_kind(l), read_of(log, l).len()));
    }
}

/// TLS's run is that of its calls.
proof fn lemma_fold_other(cfg: Seq<SpecCertChain>, tp: Seq<u8>, log: Seq<TlsCall>, e: TlsCall)
    requires
        !(e is Fed),
    ensures
        tls_fold(cfg, tp, log.push(e)) == tls_fold(cfg, tp, log),
        forall|l: Level| #[trigger] read_of(log.push(e), l) == read_of(log, l),
{
    hide(spec_on_crypto);
    let b = log.push(e);
    assert(b.drop_last() =~= log);
    assert forall|l: Level| #[trigger] read_of(b, l) == read_of(log, l) by {
        assert(read_of(log, l) + Seq::<u8>::empty() =~= read_of(log, l));
    }
}

/// So do the entries a batch adds (`tls_only`: under any draw).
pub proof fn lemma_broke_only(cfg: Seq<SpecCertChain>, tp: Seq<u8>, a: Seq<TlsCall>, b: Seq<TlsCall>, scid: Seq<u8>, c: u64)
    requires
        tls_broke(cfg, tp, a, scid, c),
        log_by(a, b, None, seq![0u8]),
        log_by(a, b, None, seq![1u8]),
    ensures
        tls_broke(cfg, tp, b, scid, c),
    decreases b.len(),
{
    reveal(log_by);
    reveal(log_ext);
    if b.len() == a.len() {
        assert(a =~= b);
    } else {
        let x = b.drop_last();
        let e = b.last();
        assert(b =~= x.push(e));
        assert(e == b[b.len() - 1]);
        assert(heard(e, a.len(), None, seq![0u8]) && heard(e, a.len(), None, seq![1u8]));
        assert(seq![0u8][0] != seq![1u8][0]);
        assert(e is KeyChange || e is Installed || e is Sent);
        lemma_broke_only(cfg, tp, a, x, scid, c);
        lemma_broke_push(cfg, tp, x, e, scid, c);
    }
}

} // verus!

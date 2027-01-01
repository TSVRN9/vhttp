//! TLS's events applied in order (legacy `apply_b`'s loop), one event per method, each carrying `apply_inv` from the
//! state `s` the batch started from to its next index, or stopping with `apply_stop`: closed for a refusal
//! `allowed_qs_apply_err` names on `s`.
#![allow(unused_imports)]
use vstd::prelude::*;
use tls::hs_exec::EV_CAP;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_keyed::*;
#[cfg(verus_keep_ghost)]
use super::hello::{gives_app, no_complete};
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_heard::*;
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_held::*;
use crate::api_spec::qs_kp::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::h3s_conn_only;
#[allow(unused_imports)]
use quic::api::p4d::H3sKpApi;
#[cfg(verus_keep_ghost)]
use quic::api::p4d::opt_kp_wf;
#[allow(unused_imports)]
use super::kp::*;
#[cfg(verus_keep_ghost)]
use quic::conn::{cids_kept, conn_cids_by, lemma_cids_by_trans};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_view::{h3s_moved, qs_rand_cids};

use super::apply::*;
use super::keychg::*;
use super::cost::*;
use super::inv::*;
#[cfg(verus_keep_ghost)]
use super::out::*;
use super::*;
use crate::api_spec::qs_ensures::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::tls_stop::{batch_stop, stopped};
use crate::glue::{Rand, TlsCall};
#[cfg(verus_keep_ghost)]
use crate::glue::level_kind;
use byteq::budget::Budget;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::*;
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
use quic::codes::TRANSPORT_PARAMETER_ERROR;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use tls::api::tls_events;
use tls::flight::{SpecTlsEvent, TlsEvent};
#[cfg(verus_keep_ghost)]
use tls::api::{lemma_tls_send_bytes_add, tls_params_fit, tls_send_bytes};
use quic::codes::PROTOCOL_VIOLATION;
#[cfg(verus_keep_ghost)]
use tls::server::{spec_rank, spec_secrets_level, spec_secrets_of, spec_send_level, spec_send_of, spec_sends_highest};
#[cfg(verus_keep_ghost)]
use crate::keys::x_packet_keys;

#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_tls::*;
#[cfg(verus_keep_ghost)]
#[allow(unused_imports)]
use crate::api_spec::mem_ask::*;

#[cfg(verus_keep_ghost)]
use tls::api_spec::SpecTls;

verus! {

/// One event's charge, less its bytes: at most `on_complete`'s, plus two packet-key derivations (`Secrets`). The
/// parameters were parsed as they arrived (`TlsTp`).
pub open spec fn u_ev() -> nat {
    k_bytes(2) + 2 * k_h3s() + 2 * x_packet_keys()
}

/// The bytes a `Send` event carries.
pub open spec fn send_len(e: SpecTlsEvent) -> nat {
    match e {
        SpecTlsEvent::Send { data, .. } => data.len(),
        _ => 0,
    }
}

/// From `o`, the events `dv` reached the CRYPTO queues: each level live at the end holds what it held, then the batch's
/// bytes there in order, none missing. Nothing is said of a level discarded since (`Complete` discards both): its keys
/// are gone, so it sends no CRYPTO (RFC 9001 §4.9).
#[verifier::opaque]
pub open spec fn batch_sent(c: SpecConn, o: SpecConn, dv: Seq<SpecTlsEvent>) -> bool {
    forall|k: PacketKind| #[trigger] c.v_live(k) && !(k is OneRtt) ==> o.v_live(k) && c.v_crypto_written_spec(k)
        == o.v_crypto_written_spec(k) + tls_sent(dv, k)
}

/// `batch_sent` of no event.
pub proof fn lemma_sent_none(c: SpecConn, dv: Seq<SpecTlsEvent>)
    ensures
        batch_sent(c, c, dv.take(0)),
{
    reveal(batch_sent);
    assert forall|k: PacketKind| #[trigger] c.v_crypto_written_spec(k) == c.v_crypto_written_spec(k) + tls_sent(dv.take(0), k) by {
        assert(c.v_crypto_written_spec(k) + Seq::<u8>::empty() =~= c.v_crypto_written_spec(k));
    }
}

/// `batch_sent` past the event at `i`, a `Send` that the open connection queued (`conn_step_crypto_write`).
pub proof fn lemma_sent_send(c: SpecConn, b: SpecConn, o: SpecConn, dv: Seq<SpecTlsEvent>, i: int, l: Level, data: Seq<u8>)
    requires
        0 <= i < dv.len(),
        dv[i] == (SpecTlsEvent::Send { level: l, data }),
        batch_sent(b, o, dv.take(i)),
        c.live == b.live,
        written_by(c, b, level_kind(l), data),
    ensures
        batch_sent(c, o, dv.take(i + 1)),
{
    reveal(batch_sent);
    assert(dv.take(i + 1).drop_last() =~= dv.take(i));
    assert(dv.take(i + 1).last() == dv[i]);
    assert forall|k: PacketKind| #[trigger] c.v_live(k) && !(k is OneRtt) implies o.v_live(k) && c.v_crypto_written_spec(k)
        == o.v_crypto_written_spec(k) + tls_sent(dv.take(i + 1), k) by {
        lemma_unfold_v_live(c, k);
        lemma_unfold_v_live(b, k);
        assert(b.v_crypto_written_spec(k) == o.v_crypto_written_spec(k) + tls_sent(dv.take(i), k));
        if k == level_kind(l) {
            assert(o.v_crypto_written_spec(k) + tls_sent(dv.take(i), k) + data =~= o.v_crypto_written_spec(k) + (tls_sent(
                dv.take(i),
                k,
            ) + data));
        } else {
            assert(tls_sent(dv.take(i), k) + Seq::<u8>::empty() =~= tls_sent(dv.take(i), k));
        }
    }
}

/// `batch_sent` past the event at `i`, no `Send`: the queues stay wherever the level is live still.
pub proof fn lemma_sent_other(c: SpecConn, b: SpecConn, o: SpecConn, dv: Seq<SpecTlsEvent>, i: int)
    requires
        0 <= i < dv.len(),
        !(dv[i] is Send),
        batch_sent(b, o, dv.take(i)),
        c.live == b.live && c.crypto == b.crypto || !c.v_live(PacketKind::Initial) && !c.v_live(PacketKind::Handshake),
    ensures
        batch_sent(c, o, dv.take(i + 1)),
{
    reveal(batch_sent);
    assert(dv.take(i + 1).drop_last() =~= dv.take(i));
    assert(dv.take(i + 1).last() == dv[i]);
    assert forall|k: PacketKind| #[trigger] c.v_live(k) && !(k is OneRtt) implies o.v_live(k) && c.v_crypto_written_spec(k)
        == o.v_crypto_written_spec(k) + tls_sent(dv.take(i + 1), k) by {
        lemma_unfold_v_live(c, k);
        lemma_unfold_v_live(b, k);
        lemma_unfold_v_crypto_written_spec(c, k);
        lemma_unfold_v_crypto_written_spec(b, k);
        assert(b.v_crypto_written_spec(k) == o.v_crypto_written_spec(k) + tls_sent(dv.take(i), k));
        assert(tls_sent(dv.take(i), k) + Seq::<u8>::empty() =~= tls_sent(dv.take(i), k));
    }
}

pub open spec fn no_pp_before(dv: Seq<SpecTlsEvent>, i: int) -> bool {
    forall|j: int| 0 <= j < i ==> !(#[trigger] dv[j] is PeerParams)
}

/// No `Complete` among the batch's events before index `i`.
pub open spec fn no_done_before(dv: Seq<SpecTlsEvent>, i: int) -> bool {
    forall|j: int| 0 <= j < i ==> !(#[trigger] dv[j] is Complete)
}

/// The Handshake keys came before the event at `i`.
pub open spec fn hs_before(dv: Seq<SpecTlsEvent>, i: int) -> bool {
    exists|j: int| 0 <= j < i && #[trigger] spec_secrets_level(dv[j], Level::Handshake)
}

/// No `PeerParams` before `i` is refusable on `s`.
pub open spec fn params_ok(s: SpecQuicServer, dv: Seq<SpecTlsEvent>, i: int) -> bool {
    forall|j: int| 0 <= j < i && #[trigger] dv[j] is PeerParams ==> !allowed_qs_tp_err(s.h3s.conn, dv[j]->PeerParams_0)
}

/// What the batch needs of TLS (`theorem_event_discipline`): no 1-RTT `Send`, and one `PeerParams` at most, from a
/// call that left the ClientHello phases while the peer's parameters were unknown, within a TLS extension's 0xffff
/// bytes (`tls_params_fit`, G11).
pub open spec fn events_ok(s: SpecQuicServer, dv: Seq<SpecTlsEvent>) -> bool {
    &&& !(s.tls.wire.out is Alert)
    // `theorem_secrets_once`: the connection's first secrets, once per level.
    &&& secrets_new(s.log, s.tls, dv)
    &&& tls_params_fit(dv)
    &&& forall|k: int| 0 <= k < dv.len() ==> !spec_send_level(#[trigger] dv[k], Level::OneRtt)
    &&& forall|k: int|
        0 <= k < dv.len() && #[trigger] dv[k] is PeerParams ==> !s.h3s.conn.v_peer_tp_known_spec()
            && s.tls.hs.phase is WaitFinished
    // `TlsApi::on_crypto`: the connection has room for the batch and what TLS may still send.
    &&& tls_send_bytes(dv) + tls::send_bound::send_pot(s.tls.hs.phase) <= s.h3s.conn.v_tls_left_spec()
    &&& forall|k: int, j: int|
        0 <= k < dv.len() && 0 <= j < dv.len() && #[trigger] dv[k] is PeerParams && #[trigger] dv[j] is PeerParams
            ==> k == j
    // `theorem_new_data_level`: new data at the highest level whose keys TLS has given, in the batch and before it.
    &&& spec_sends_highest(dv)
    &&& forall|k: int| 0 <= k < dv.len() && (#[trigger] spec_send_of(dv[k]) is Some) ==> log_no_secrets(s.log)
    &&& forall|k: int| 0 <= k < dv.len() && (#[trigger] spec_secrets_of(dv[k]) is Some) ==> spec_rank(s.tls.hs.phase) <= 1
    // `lemma_hello_order`: `Complete` only from a call that found the parameters known, and a call that left the
    // ClientHello phases gives them.
    &&& s.h3s.conn.v_phase_spec() is Open ==> forall|k: int|
        0 <= k < dv.len() && #[trigger] dv[k] is Complete ==> tp_known(s.h3s.conn)
    &&& s.h3s.conn.v_phase_spec() is Open && past_hello(s.tls.hs.phase) ==> tp_known(s.h3s.conn) || exists|k: int|
        0 <= k < dv.len() && #[trigger] dv[k] is PeerParams
    // The secrets given are those on TLS's record, each level's once.
    &&& tls::rfc8446_run::secrets_all(s.tls.wire, dv)
    &&& tls::rfc8446_run::params_all(s.tls.wire, dv)
    // The bytes it sends are what the connection lacks of TLS's record, at live levels (out.rs).
    &&& s.h3s.conn.v_phase_spec() is Open ==> events_out(s.h3s.conn, s.tls, dv)
    // A level TLS leaves with this batch gives its keys in it, so `key_changes` sees what is left there.
    &&& s.h3s.conn.v_phase_spec() is Open ==> readers_empty(s.tls.hs) || (if s.tls.hs.phase is Complete {
        v_spec_key_events(dv).1
    } else {
        v_spec_key_events(dv).0
    })
    // TLS is complete exactly when 1-RTT is already live or this batch completes the handshake.
    &&& s.h3s.conn.v_phase_spec() is Open ==> (s.tls.hs.phase is Complete <==> s.h3s.conn.v_live(PacketKind::OneRtt)
        || !no_done_before(dv, dv.len() as int))
}

/// The batch that gives the Handshake keys takes the glue's level past Initial (`level_told`).
#[verifier::opaque]
pub open spec fn level_due(s: SpecQuicServer, dv: Seq<SpecTlsEvent>) -> bool {
    &&& s.tls.wire.hs is Some ==> !(s.level is Initial) || v_spec_key_events(dv).0
    &&& !(s.tls.hs.phase is Failed)
    &&& past_hello(s.tls.hs.phase) ==> installed(s.log, Level::OneRtt) || (gives_app(dv, 0) && no_complete(dv, 0))
}

/// The pre-checks keep what the batch owes the level.
proof fn lemma_due_kept(o: SpecQuicServer, n: SpecQuicServer, dv: Seq<SpecTlsEvent>)
    requires
        level_due(o, dv),
        n.tls == o.tls,
        n.level == o.level,
        tls_only(o.log, n.log),
    ensures
        level_due(n, dv),
{
    reveal(level_due);
    reveal(tls_only);
    reveal(log_by);
    assert(log_by(o.log, n.log, None, Seq::empty()));
    if installed(o.log, Level::OneRtt) {
        lemma_ext_installed(o.log, n.log, Level::OneRtt);
    }
}

/// What was installed when the batch began, or what its first `i` events gave, is installed after them.
proof fn lemma_after_installed(log: Seq<TlsCall>, dv: Seq<SpecTlsEvent>, i: int, l: Level)
    requires
        0 <= i <= dv.len(),
        installed(log, l) || exists|j: int| 0 <= j < i && #[trigger] spec_secrets_level(dv[j], l),
    ensures
        installed(log_after(log, dv, i), l),
    decreases i,
{
    if i > 0 {
        let (p, q) = (log_after(log, dv, i - 1), log_after(log, dv, i));
        if spec_secrets_level(dv[i - 1], l) {
            reveal(installed);
            assert(installs(q, p.len() as int, l));
        } else {
            lemma_after_installed(log, dv, i - 1, l);
            if let Some(c) = ev_call(dv[i - 1]) {
                lemma_ext_push(p, c);
                lemma_ext_installed(p, q, l);
            }
        }
    }
}

/// The connection facts `allowed_qs_apply_err` reads, carried from `s`: the client's Source Connection ID and the peer's
/// parameters, while 1-RTT is not complete.
pub open spec fn ids_kept(c: SpecConn, o: SpecConn) -> bool {
    &&& c.v_client_scid_spec() == o.v_client_scid_spec()
    &&& c.v_peer_tp_known_spec() == o.v_peer_tp_known_spec()
    &&& c.v_streams_known_spec() == o.v_streams_known_spec()
}

/// The log's entry for `e`, if it has one.
pub open spec fn ev_call(e: SpecTlsEvent) -> Option<TlsCall> {
    match e {
        SpecTlsEvent::Send { level, .. } => Some(TlsCall::Sent { level }),
        SpecTlsEvent::Secrets { level, client, server } => Some(TlsCall::Installed { level, client, server }),
        _ => None,
    }
}

/// The log after the first `i` events of `dv`.
pub open spec fn log_after(log: Seq<TlsCall>, dv: Seq<SpecTlsEvent>, i: int) -> Seq<TlsCall>
    decreases i,
{
    if i <= 0 {
        log
    } else {
        match ev_call(dv[i - 1]) {
            Some(c) => log_after(log, dv, i - 1).push(c),
            None => log_after(log, dv, i - 1),
        }
    }
}

/// `b` is `a` and then entries of TLS's that no call made: a key change, keys installed, bytes sent.
#[verifier::opaque]
pub open spec fn tls_only(a: Seq<TlsCall>, b: Seq<TlsCall>) -> bool {
    forall|rt: Seq<u8>| #[trigger] log_by(a, b, None, rt)
}

pub proof fn lemma_only_refl(a: Seq<TlsCall>)
    ensures
        tls_only(a, a),
{
    reveal(tls_only);
    assert forall|rt: Seq<u8>| #[trigger] log_by(a, a, None, rt) by {
        lemma_by_refl(a, None, rt);
    }
}

pub proof fn lemma_only_push(a: Seq<TlsCall>, b: Seq<TlsCall>, e: TlsCall)
    requires
        tls_only(a, b),
        e is KeyChange || e is Installed || e is Sent,
    ensures
        tls_only(a, b.push(e)),
{
    reveal(tls_only);
    assert forall|rt: Seq<u8>| #[trigger] log_by(a, b.push(e), None, rt) by {
        lemma_by_push(b, e, rt);
        assert(log_by(a, b, None, rt));
        lemma_by_trans(a, b, b.push(e), None, rt);
    }
}

pub proof fn lemma_only_trans(a: Seq<TlsCall>, b: Seq<TlsCall>, c: Seq<TlsCall>)
    requires
        tls_only(a, b),
        tls_only(b, c),
    ensures
        tls_only(a, c),
{
    reveal(tls_only);
    assert forall|rt: Seq<u8>| #[trigger] log_by(a, c, None, rt) by {
        assert(log_by(a, b, None, rt) && log_by(b, c, None, rt));
        lemma_by_trans(a, b, c, None, rt);
    }
}

proof fn lemma_only_after(log: Seq<TlsCall>, dv: Seq<SpecTlsEvent>, i: int)
    requires
        i <= dv.len(),
    ensures
        tls_only(log, log_after(log, dv, i)),
    decreases i,
{
    if i <= 0 {
        lemma_only_refl(log);
    } else {
        lemma_only_after(log, dv, i - 1);
        if let Some(c) = ev_call(dv[i - 1]) {
            lemma_only_push(log, log_after(log, dv, i - 1), c);
        }
    }
}

/// Every install of `q` is a `Secrets` among the first `i` events of `dv`.
#[verifier::opaque]
spec fn keys_from(q: Seq<TlsCall>, dv: Seq<SpecTlsEvent>, i: int) -> bool {
    forall|n: int| 0 <= n < q.len() ==> (#[trigger] q[n] matches TlsCall::Installed { level, .. } ==> exists|k: int|
        0 <= k < i && #[trigger] spec_secrets_of(dv[k]) == Some(level))
}

/// Every `Secrets` among the first `i` events of `dv` is an install of `q`.
#[verifier::opaque]
spec fn keys_in(q: Seq<TlsCall>, dv: Seq<SpecTlsEvent>, i: int) -> bool {
    forall|k: int| 0 <= k < i ==> (#[trigger] spec_secrets_of(dv[k]) matches Some(l) ==> some_install(q, l))
}

/// `q` installs `l`'s keys.
#[verifier::opaque]
spec fn some_install(q: Seq<TlsCall>, l: Level) -> bool {
    exists|n: int| 0 <= n < q.len() && #[trigger] installs(q, n, l)
}

proof fn lemma_some_push(p: Seq<TlsCall>, c: TlsCall, l: Level)
    requires
        some_install(p, l) || (c matches TlsCall::Installed { level, .. } && level == l),
    ensures
        some_install(p.push(c), l),
{
    reveal(some_install);
    let q = p.push(c);
    if some_install(p, l) {
        let n = choose|n: int| 0 <= n < p.len() && #[trigger] installs(p, n, l);
        assert(q[n] == p[n]);
        assert(installs(q, n, l));
    } else {
        assert(q[p.len() as int] == c);
        assert(installs(q, p.len() as int, l));
    }
}

/// `log_after` installs what the prefix's `Secrets` gave, and no more.
proof fn lemma_log_after(log: Seq<TlsCall>, dv: Seq<SpecTlsEvent>, i: int)
    requires
        0 <= i <= dv.len(),
        log_no_secrets(log),
    ensures
        keys_from(log_after(log, dv, i), dv, i),
        keys_in(log_after(log, dv, i), dv, i),
    decreases i,
{
    let q = log_after(log, dv, i);
    if i > 0 {
        lemma_log_after(log, dv, i - 1);
        let p = log_after(log, dv, i - 1);
        assert(q == match ev_call(dv[i - 1]) { Some(c) => p.push(c), None => p });
        assert(keys_from(q, dv, i)) by {
            reveal(keys_from);
            assert forall|n: int| 0 <= n < q.len() implies (#[trigger] q[n] matches TlsCall::Installed { level, .. }
                ==> exists|k: int| 0 <= k < i && #[trigger] spec_secrets_of(dv[k]) == Some(level)) by {
                if n < p.len() {
                    assert(q[n] == p[n]);
                } else if let TlsCall::Installed { level, .. } = q[n] {
                    assert(spec_secrets_of(dv[i - 1]) == Some(level));
                }
            }
        }
        assert(keys_in(q, dv, i)) by {
            reveal(keys_in);
            assert forall|k: int| 0 <= k < i implies (#[trigger] spec_secrets_of(dv[k]) matches Some(l) ==> some_install(q, l)) by {
                if let (Some(c), Some(l)) = (ev_call(dv[i - 1]), spec_secrets_of(dv[k])) {
                    lemma_some_push(p, c, l);
                }
            }
        }
    } else {
        reveal(keys_from);
        reveal(keys_in);
    }
}

/// `dv[i]`, a `Send` at `l`, may join the log.
pub proof fn lemma_may_send(s: SpecQuicServer, dv: Seq<SpecTlsEvent>, i: int, l: Level)
    requires
        events_ok(s, dv),
        0 <= i < dv.len(),
        spec_send_of(dv[i]) == Some(l),
    ensures
        log_may_send(log_after(s.log, dv, i), l),
{
    lemma_log_after(s.log, dv, i);
    reveal(keys_from);
    reveal(keys_in);
    reveal(some_install);
}

/// The batch from `s` applied up to index `i`.
#[verifier::opaque]
pub open spec fn apply_inv(s: SpecQuicServer, v: SpecQuicServer, dv: Seq<SpecTlsEvent>, i: int) -> bool {
    let c = v.h3s.conn;
    let o = s.h3s.conn;
    &&& qsg_batch_ok(v)
    &&& v == (SpecQuicServer {
        h3s: h3s_moved(s.h3s, v.h3s),
        keys: v.keys, kp: v.kp, sec: v.sec,
        level: v.level,
        init_end: v.init_end,
        init_rx: v.init_rx,
        log: v.log,
        ..s
    })
    &&& v.log == log_after(s.log, dv, i)
    &&& kp_step(s, v)
    &&& batch_installs(s.log, v.log, dv, i)
    &&& c.v_phase_spec() is Open
    &&& v_fed_kept(c, o)
    &&& c.now == o.now
    &&& h3s_conn_only(s.h3s, v.h3s)
    &&& c.v_out_log() == o.v_out_log()
    // The events applied took no more than their bytes of the room TLS has.
    &&& c.v_tls_left_spec() + tls_send_bytes(dv.take(i)) >= o.v_tls_left_spec()
    // Each of them queued in order.
    &&& batch_sent(c, o, dv.take(i))
    &&& told_at(v, dv, i)
    &&& batch_out(c, o, dv, i)
    &&& (v_spec_key_events(dv).0 || v_spec_key_events(dv).1) ==> c.v_crypto_end_spec(PacketKind::Initial)
        <= c.v_crypto_base_spec(PacketKind::Initial) && c.v_crypto_end_spec(PacketKind::Initial) <= v.fed_i
    &&& !(s.level is Initial) || hs_before(dv, i) ==> !(v.level is Initial)
    &&& no_pp_before(dv, i) ==> (c.v_peer_tp_known_spec() ==> o.v_peer_tp_known_spec())
    &&& no_pp_before(dv, i) && !c.v_live(PacketKind::OneRtt) ==> ids_kept(c, o)
    &&& !c.v_live(PacketKind::OneRtt) && !no_pp_before(dv, i) ==> c.v_peer_tp_known_spec()
        && c.v_streams_known_spec()
    &&& c.v_live(PacketKind::OneRtt) <==> o.v_live(PacketKind::OneRtt) || !no_done_before(dv, i)
    // The parameters on TLS's record are the connection's, or still to come (`tp_applied`).
    &&& tp_rest(c, v.tls, dv, i)
}

/// `tp_applied`, but for the parameters the events from `i` on bring.
pub open spec fn tp_rest(c: SpecConn, t: SpecTls, dv: Seq<SpecTlsEvent>, i: int) -> bool {
    super::inv::tp_applied(c, t) || exists|j: int| i <= j < dv.len() && (#[trigger] dv[j]) is PeerParams
}

/// `apply_inv` before the first event.
proof fn lemma_apply_begin(s: SpecQuicServer, dv: Seq<SpecTlsEvent>)
    requires
        super::inv::tp_pending(s.h3s.conn, s.tls, dv),
        qsg_batch_ok(s),
        told_at(s, dv, 0),
        s.h3s.conn.v_phase_spec() is Open,
        (v_spec_key_events(dv).0 || v_spec_key_events(dv).1) ==> s.h3s.conn.v_crypto_end_spec(PacketKind::Initial)
            <= s.h3s.conn.v_crypto_base_spec(PacketKind::Initial) && s.h3s.conn.v_crypto_end_spec(PacketKind::Initial) <= s.fed_i,
    ensures
        apply_inv(s, s, dv, 0),
{
    lemma_kept_refl(s.h3s.conn);
    lemma_unfold_v_client_scid_spec(s.h3s.conn);
    reveal(apply_inv);
    lemma_sent_none(s.h3s.conn, dv);
    lemma_batch_out_none(s.h3s.conn, dv);
    assert(batch_installs(s.log, s.log, dv, 0)) by {
        reveal(batch_installs);
    }
    lemma_kp_same(s, s);
}

/// The batch from `s` stopped: closed for a refusal it names.
pub open spec fn apply_stop(s: SpecQuicServer, v: SpecQuicServer, dv: Seq<SpecTlsEvent>) -> bool {
    let c = v.h3s.conn;
    &&& qsg_core_ok(v)
    &&& v == (SpecQuicServer {
        h3s: h3s_moved(s.h3s, v.h3s),
        keys: v.keys, kp: v.kp, sec: v.sec,
        level: v.level,
        init_end: v.init_end,
        init_rx: v.init_rx,
        log: v.log,
        ..s
    })
    &&& tls_only(s.log, v.log)
    &&& kp_step(s, v)
    &&& v_fed_kept(c, s.h3s.conn)
    &&& c.now == s.h3s.conn.now
    &&& h3s_conn_only(s.h3s, v.h3s)
    &&& c.v_out_log() == s.h3s.conn.v_out_log()
    &&& c.v_phase_spec() is Closing
    &&& c.v_close_spec() matches Some((false, code, why)) && why == Seq::<u8>::empty() && allowed_qs_apply_err(s, dv, code)
}

/// `apply`'s charge for `n` events carrying `sb` bytes to send: the pre-checks and each event.
pub open spec fn x_apply(n: nat, sb: nat) -> nat {
    2 * k_h3s() + k_bytes(0) + n * u_ev() + 0x10_0000 * sb
}

/// The send bytes of a prefix grow by the next event's.
pub proof fn lemma_send_prefix(dv: Seq<SpecTlsEvent>, i: int)
    requires
        0 <= i < dv.len(),
    ensures
        tls_send_bytes(dv.take(i + 1)) == tls_send_bytes(dv.take(i)) + send_len(dv[i]),
{
    assert(dv.take(i + 1).drop_last() =~= dv.take(i));
    assert(dv.take(i + 1).last() == dv[i]);
}

/// A prefix sends at most what the batch does.
pub proof fn lemma_send_le(dv: Seq<SpecTlsEvent>, i: int)
    requires
        0 <= i <= dv.len(),
    ensures
        tls_send_bytes(dv.take(i)) <= tls_send_bytes(dv),
{
    lemma_tls_send_bytes_add(dv.take(i), dv.skip(i));
    assert(dv.take(i) + dv.skip(i) =~= dv);
}

/// An event that is not `PeerParams` leaves `no_pp_before` as it was.
proof fn lemma_pp_before(dv: Seq<SpecTlsEvent>, i: int)
    requires
        0 <= i < dv.len(),
        !(dv[i] is PeerParams),
    ensures
        no_pp_before(dv, i + 1) == no_pp_before(dv, i),
{
    if no_pp_before(dv, i) {
        assert forall|j: int| 0 <= j < i + 1 implies !(#[trigger] dv[j] is PeerParams) by {}
    }
}

/// An event that is not `Complete` leaves `no_done_before` as it was.
proof fn lemma_done_before(dv: Seq<SpecTlsEvent>, i: int)
    requires
        0 <= i < dv.len(),
        !(dv[i] is Complete),
    ensures
        no_done_before(dv, i + 1) == no_done_before(dv, i),
{
    if no_done_before(dv, i) {
        assert forall|j: int| 0 <= j < i + 1 implies !(#[trigger] dv[j] is Complete) by {}
    }
}

/// `x_apply` is monotone in the batch's size and bytes.
pub proof fn lemma_apply_le(n: nat, sb: nat, n2: nat, sb2: nat)
    requires
        n <= n2,
        sb <= sb2,
    ensures
        x_apply(n, sb) <= x_apply(n2, sb2),
{
    assert(n * u_ev() <= n2 * u_ev()) by (nonlinear_arith)
        requires n <= n2;
}

/// What `key_changes` needs to complete the handshake first: the parameters, and its charge, which is that of `Complete`.
proof fn lemma_done_due(s: SpecQuicServer, dv: Seq<SpecTlsEvent>)
    requires
        events_ok(s, dv),
        level_due(s, dv),
        s.h3s.conn.v_phase_spec() is Open,
    ensures
        v_spec_key_events(dv).1 ==> tp_known(s.h3s.conn) && dv.len() * u_ev() >= k_bytes(2) && installed(s.log, Level::OneRtt),
        // `key_changes`' hand-over of the client's parameters, and the close after it.
        v_spec_key_events(dv).0 ==> dv.len() * u_ev() >= 2 * k_bytes(0),
        s.tls.hs.phase is Complete ==> v_spec_key_events(dv).1 || s.h3s.conn.v_live(PacketKind::OneRtt),
{
    if v_spec_key_events(dv).0 {
        let i = choose|i: int| 0 <= i < dv.len() && #[trigger] tls::server::spec_secrets_level(dv[i], Level::Handshake);
        assert(dv.len() * u_ev() >= u_ev()) by (nonlinear_arith)
            requires
                dv.len() >= 1,
        ;
        assert(u_ev() >= 2 * k_bytes(0));
    }
    if v_spec_key_events(dv).1 {
        let i = choose|i: int| #![trigger dv[i]] 0 <= i < dv.len() && dv[i] is Complete;
        assert(!no_done_before(dv, dv.len() as int)) by {
            assert(dv[i] is Complete);
        }
        reveal(level_due);
        assert(dv.len() * u_ev() >= u_ev()) by (nonlinear_arith)
            requires dv.len() >= 1;
    }
}

/// `apply` stopped at an event (`v`), past the pre-checks (`s1`).
proof fn lemma_apply_stopped(s0: SpecQuicServer, s1: SpecQuicServer, v: SpecQuicServer, dv: Seq<SpecTlsEvent>)
    requires
        s1 == (SpecQuicServer { log: s1.log, ..s0 }),
        apply_stop(s1, v, dv),
        kp_step(s0, s1),
        tls_only(s0.log, s1.log),
    ensures
        kp_step(s0, v),
        tls_only(s0.log, v.log),
        apply_stop(s0, v, dv),
{
    lemma_kp_step_trans(s0, s1, v);
    lemma_only_trans(s0.log, s1.log, v.log);
    let code = v.h3s.conn.v_close_spec().unwrap().1;
    assert(allowed_qs_apply_err(s1, dv, code) == allowed_qs_apply_err(s0, dv, code));
}

/// `apply` through every event (`v`), past the pre-checks (`s1`).
proof fn lemma_apply_done(s0: SpecQuicServer, s1: SpecQuicServer, v: SpecQuicServer, dv: Seq<SpecTlsEvent>)
    requires
        s1 == (SpecQuicServer { log: s1.log, ..s0 }),
        apply_inv(s1, v, dv, dv.len() as int),
        kp_step(s0, s1),
        tls_only(s0.log, s1.log),
        events_ok(s1, dv),
        level_due(s0, dv),
        s0.h3s.conn.v_phase_spec() is Open,
        conn_inv(v.h3s.conn),
        readers_empty(s0.tls.hs),
    ensures
        qsg_core_ok(v),
        kp_step(s0, v),
        tls_only(s0.log, v.log),
        v == (SpecQuicServer {
            h3s: h3s_moved(s0.h3s, v.h3s),
            keys: v.keys, kp: v.kp, sec: v.sec,
            level: v.level,
            init_end: v.init_end,
            init_rx: v.init_rx,
            log: v.log,
            ..s0
        }),
        v.h3s.conn.v_phase_spec() is Open,
        v_fed_kept(v.h3s.conn, s0.h3s.conn),
        v.h3s.conn.now == s0.h3s.conn.now,
        h3s_conn_only(s0.h3s, v.h3s),
        v.h3s.conn.v_out_log() == s0.h3s.conn.v_out_log(),
        batch_sent(v.h3s.conn, s0.h3s.conn, dv),
{
    lemma_due_kept(s0, s1, dv);
    lemma_batch_end(s1, v, dv);
    reveal(apply_inv);
    lemma_only_after(s1.log, dv, dv.len() as int);
    lemma_only_trans(s0.log, s1.log, v.log);
    lemma_kp_step_trans(s0, s1, v);
    assert(dv.take(dv.len() as int) =~= dv);
}

/// `v_frames_same` composes.
pub proof fn lemma_frames_same_trans(c: SpecConn, b: SpecConn, a: SpecConn)
    requires
        c.v_frames_same(b),
        b.v_frames_same(a),
    ensures
        c.v_frames_same(a),
        c.v_pns_keyed(b) && b.v_pns_keyed(a) ==> c.v_pns_keyed(a),
{
    lemma_unfold_v_pns_same(c, b);
    lemma_unfold_v_pns_same(b, a);
    lemma_unfold_v_pns_same(c, a);
    lemma_unfold_v_keyed_same(c, b);
    lemma_unfold_v_keyed_same(b, a);
    lemma_unfold_v_keyed_same(c, a);
    lemma_unfold_v_phase_spec(c);
    lemma_unfold_v_phase_spec(b);
    lemma_unfold_v_frames_same(c, b);
    lemma_unfold_v_frames_same(b, a);
    lemma_unfold_v_frames_same(c, a);
}

/// `v_fed_kept` composes.
pub proof fn lemma_fed_kept_trans(c: SpecConn, b: SpecConn, a: SpecConn)
    requires
        v_fed_kept(c, b),
        v_fed_kept(b, a),
    ensures
        v_fed_kept(c, a),
{
    quic::api_spec::numbered::lemma_shut_trans(a, b, c);
    quic::api_spec::conn_rx::lemma_turned_trans(a, b, c);
    quic::api_spec::conn_rx::lemma_rx_run_quiet(a, b, c);
    lemma_frames_same_trans(c, b, a);
    quic::api_spec::conn_on::lemma_on_trans(a, b, c);
    quic::api_spec::conn_fed::lemma_fed_trans(a, b, c, None, 0, 0);
    quic::api_spec::ld_frames::lemma_shed_cat(a.ld, b.ld, c.ld);
    assert forall|k: PacketKind| #[trigger] c.v_crypto_held(k) <= a.v_crypto_held(k) by {
        assert(b.v_crypto_held(k) <= a.v_crypto_held(k));
    }
    assert forall|k: PacketKind| #[trigger] c.v_crypto_load(k) <= a.v_crypto_load(k) by {
        assert(b.v_crypto_load(k) <= a.v_crypto_load(k));
    }
    lemma_done_trans(c, b, a);
    if c.v_phase_spec() is Open {
        assert forall|k: PacketKind| #[trigger] v_crypto_drained(a, k) implies v_crypto_drained(c, k) by {
            assert(v_crypto_drained(b, k));
        }
    }
}

/// The parameters stay known through a batch that began with them, and are once its `PeerParams` is applied.
pub proof fn lemma_batch_known(s: SpecQuicServer, v: SpecQuicServer, dv: Seq<SpecTlsEvent>, i: int)
    requires
        apply_inv(s, v, dv, i),
        conn_inv(v.h3s.conn),
        tp_known(s.h3s.conn) || !no_pp_before(dv, i),
    ensures
        tp_known(v.h3s.conn),
{
    reveal(apply_inv);
}

/// The whole batch applied: `qsg_core_ok` again.
pub proof fn lemma_batch_end(s: SpecQuicServer, v: SpecQuicServer, dv: Seq<SpecTlsEvent>)
    requires
        events_ok(s, dv),
        level_due(s, dv),
        s.h3s.conn.v_phase_spec() is Open,
        apply_inv(s, v, dv, dv.len() as int),
        conn_inv(v.h3s.conn),
        readers_empty(s.tls.hs),
    ensures
        qsg_core_ok(v),
{
    reveal(apply_inv);
    reveal(level_due);
    reveal(qsg_known_ok);
    reveal(qsg_done_ok);
    lemma_told_end(v, dv);
    lemma_batch_out_end(v.h3s.conn, s.h3s.conn, s.tls, dv);
    if past_hello(s.tls.hs.phase) {
        lemma_after_installed(s.log, dv, dv.len() as int, Level::OneRtt);
    }
    if past_hello(s.tls.hs.phase) {
        lemma_batch_known(s, v, dv, dv.len() as int);
    }
}

/// `v_hs_known_same` opened to the facts `ids_kept` reads.
pub proof fn lemma_hs_known_ids(c: SpecConn, o: SpecConn)
    requires
        c.v_hs_known_same(o),
    ensures
        ids_kept(c, o),
{
    lemma_unfold_v_tp_same(c, o);
    lemma_unfold_v_hs_known_same(c, o);
    lemma_unfold_v_client_scid_spec(c);
    lemma_unfold_v_client_scid_spec(o);
    lemma_unfold_v_peer_tp_known_spec(c);
    lemma_unfold_v_peer_tp_known_spec(o);
    lemma_unfold_v_streams_known_spec(c);
    lemma_unfold_v_streams_known_spec(o);
}

/// TLS's bytes written, and logged: a step of the key phase.
proof fn lemma_kp_wrote(s: SpecQuicServer, v0: SpecQuicServer, v1: SpecQuicServer, v2: SpecQuicServer, e: TlsCall)
    requires
        super::kp::kp_step(s, v0),
        v1 == (SpecQuicServer { h3s: v1.h3s, ..v0 }),
        v1.h3s.conn.v_frames_same(v0.h3s.conn),
        v1.h3s.conn.v_pns_keyed(v0.h3s.conn),
        v1.h3s.conn.rx_log == v0.h3s.conn.rx_log,
        v1.h3s.conn.v_out_log() == v0.h3s.conn.v_out_log(),
        v1.h3s.conn.hs.local_tp == v0.h3s.conn.hs.local_tp,
        quic::conn::conn_close_kept(v0.h3s.conn, v1.h3s.conn),
        v1.h3s.conn.v_live(PacketKind::Initial) ==> v0.h3s.conn.v_live(PacketKind::Initial),
        e is Sent,
        v2 == (SpecQuicServer { log: v1.log.push(e), ..v1 }),
    ensures
        super::kp::kp_step(s, v2),
{
    super::kp::lemma_kp_same(v0, v1);
    super::kp::lemma_kp_logged(v1, v2, e);
    super::kp::lemma_kp_step_trans(v0, v1, v2);
    super::kp::lemma_kp_step_trans(s, v0, v2);
}

impl<'a, C: ConnApi, T: TlsApi<'a>, H: H3Api, S: H3sKpApi> QuicServerG<'a, C, T, H, S> {
    /// What `ev_send` leaves of the batch (split off it for the rlimit): TLS's bytes queued (`on_send`) from `v0` to `v1`, and logged.
    #[verifier::spinoff_prover]
    proof fn lemma_ev_sent(s: SpecQuicServer, v0: SpecQuicServer, v1: SpecQuicServer, dv: Seq<SpecTlsEvent>, i: int, l: Level, data: Seq<u8>)
        requires
            0 <= i < dv.len(),
            dv[i] == (SpecTlsEvent::Send { level: l, data }),
            !(l is OneRtt),
            events_ok(s, dv),
            s.h3s.conn.v_phase_spec() is Open,
            apply_inv(s, v0, dv, i),
            v0.h3s.conn.v_live(level_kind(l)),
            cids_kept(v0.h3s.conn, v1.h3s.conn),
            v1 == (SpecQuicServer { h3s: h3s_moved(v0.h3s, v1.h3s), ..v0 }),
            qsg_batch_ok(v1),
            v1.h3s.conn.v_crypto_kept_sent(v0.h3s.conn),
            v1.h3s.conn.v_tls_left_spec() == v0.h3s.conn.v_tls_left_spec() - data.len(),
            v1.h3s.conn.live == v0.h3s.conn.live,
            v0.h3s.conn.v_phase_spec() is Open ==> written_by(
                v1.h3s.conn,
                v0.h3s.conn,
                level_kind(l),
                data,
            ),
            v_fed_kept(v1.h3s.conn, v0.h3s.conn),
            v1.h3s.conn.now == v0.h3s.conn.now,
            h3s_conn_only(v0.h3s, v1.h3s),
            v1.h3s.conn.v_out_log() == v0.h3s.conn.v_out_log(),
            v1.h3s.conn.v_crypto_end_spec(PacketKind::Initial) == v0.h3s.conn.v_crypto_end_spec(
                PacketKind::Initial,
            ),
            v1.h3s.conn.v_hs_known_same(v0.h3s.conn),
            v1.h3s.conn.v_live(PacketKind::OneRtt) == v0.h3s.conn.v_live(
                PacketKind::OneRtt,
            ),
            v1.h3s.conn.v_phase_spec() == v0.h3s.conn.v_phase_spec(),
            quiet_kept(v1.h3s.conn, v0.h3s.conn),
            done_kept(v1.h3s.conn, v0.h3s.conn),
            v1.h3s.conn.v_tls_out() == if v0.h3s.conn.v_phase_spec() is Open
                && v0.h3s.conn.v_live(level_kind(l)) {
                v0.h3s.conn.v_tls_out().wrote(level_kind(l), data)
            } else {
                v0.h3s.conn.v_tls_out()
            },
        ensures
            apply_inv(s, SpecQuicServer { log: v1.log.push(TlsCall::Sent { level: l }), ..v1 }, dv, i + 1),
    {
        reveal(apply_inv);
        let e = TlsCall::Sent { level: l };
        let v2 = SpecQuicServer { log: v1.log.push(e), ..v1 };
        lemma_send_prefix(dv, i);
        assert(spec_send_of(dv[i]) == Some(l));
        lemma_may_send(s, dv, i, l);
        lemma_new_data_push(v1.log, v1.tls, v1.tls, TlsCall::Sent { level: l });
        lemma_ext_push(v1.log, e);
        lemma_wrote_log(v1.h3s.conn, v1.log, v2.log);
        lemma_log_push_other(v1.log, TlsCall::Sent { level: l });
        let c = v2.h3s.conn;
        let c0 = v0.h3s.conn;
        lemma_sent_elim(c, c0);
        lemma_kp_wrote(s, v0, v1, v2, e);
        lemma_other_kept(v1.log, e, v1.keys, v1.tls.cfg, v1.tls.tp);
        lemma_fed_kept_trans(c, c0, s.h3s.conn);
        lemma_hs_known_ids(c, c0);
        lemma_sent_send(c, c0, s.h3s.conn, dv, i, l, data);
        lemma_unfold_v_crypto_kept_sent(c, c0);
        lemma_recv_told(c, c0, None, 0);
        assert(crate::api_spec::qs_tls::told_at(v2, dv, i + 1)) by {
            lemma_told_sent(v0, v1, l, data, answers(v0.log).len() - dv.len() + i);
            lemma_told_next(v0, v1, dv, i);
            lemma_told_log(v1, v2, dv, i + 1, e);
        }
        lemma_push_other(v1.log, e);
        assert(batch_installs(s.log, v2.log, dv, i + 1)) by {
            lemma_batch_installs(s.log, v0.log, v2.log, dv, i);
        }
        lemma_done_before(dv, i);
        lemma_batch_out_send(c, c0, s.h3s.conn, dv, i, l, data);
        lemma_pp_before(dv, i);
    }

    /// `Send` at index `i`.
    #[verifier::spinoff_prover]
    fn ev_send(&mut self, l: Level, data: &Vec<u8>, Ghost(s): Ghost<SpecQuicServer>, Ghost(dv): Ghost<Seq<SpecTlsEvent>>,
        Ghost(i): Ghost<int>, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).s.wf(),
            0 <= i < dv.len(),
            dv[i] == (SpecTlsEvent::Send { level: l, data: data@ }),
            !(l is OneRtt),
            events_ok(s, dv),
            s.h3s.conn.v_phase_spec() is Open,
            apply_inv(s, old(self).view(), dv, i),
            old(b).n() >= u_ev() + 0x10_0000 * send_len(dv[i]),
        ensures
            // N9 (SCT-R10): no CID issued, none polled.
            cids_kept(old(self).view().h3s.conn, final(self).view().h3s.conn),
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            apply_inv(s, final(self).view(), dv, i + 1),
            old(b).n() - final(b).n() <= u_ev() + 0x10_0000 * send_len(dv[i]),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + a_ev() + 4 * send_len(dv[i]),
    {
        let ghost v0 = self.view();
        proof {
            reveal(apply_inv);
            lemma_h3s_cost_values();
            lemma_send_prefix(dv, i);
            lemma_send_le(dv, i + 1);
            self.s.lemma_wf();
            lemma_send_live(v0.h3s.conn, s.h3s.conn, s.tls, dv, i, l, data@);
            assert(spec_send_of(dv[i]) == Some(l));
            lemma_may_send(s, dv, i, l);
            if l is Handshake {
                assert(installed(v0.log, l)) by {
                    reveal(installed);
                    let n = choose|n: int| 0 <= n < v0.log.len() && #[trigger] installs(v0.log, n, l);
                    assert(installs(v0.log, n, l));
                }
            }
        }
        self.on_send(l, data, Tracked(b));
        let ghost v1 = self.view();
        let ghost e = TlsCall::Sent { level: l };
        self.log = Ghost(self.log@.push(e));
        proof {
            Self::lemma_ev_sent(s, v0, v1, dv, i, l, data@);
        }
    }

    /// `Secrets` at index `i`.
    #[verifier::spinoff_prover]
    fn ev_secrets(&mut self, l: Level, client: &[u8; 32], server: &[u8; 32], Ghost(s): Ghost<SpecQuicServer>,
        Ghost(dv): Ghost<Seq<SpecTlsEvent>>, Ghost(i): Ghost<int>, Tracked(b): Tracked<&mut Budget>)
        requires
            old(self).s.wf(),
            0 <= i < dv.len(),
            dv[i] == (SpecTlsEvent::Secrets { level: l, client: client@, server: server@ }),
            events_ok(s, dv),
            apply_inv(s, old(self).view(), dv, i),
            old(b).n() >= u_ev(),
        ensures
            // N9 (SCT-R10): no CID issued, none polled.
            cids_kept(old(self).view().h3s.conn, final(self).view().h3s.conn),
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            apply_inv(s, final(self).view(), dv, i + 1),
            old(b).n() - final(b).n() <= u_ev(),
            final(b).asked() <= old(b).asked(),
    {
        let ghost v0 = self.view();
        proof {
            lemma_send_prefix(dv, i);
            reveal(apply_inv);
            reveal(tls::rfc8446_run::secrets_all);
            assert(tls::rfc8446_run::secrets_on(s.tls.wire, dv[i]));
            crate::api_spec::qs_tls::lemma_told_gave(v0, dv, i, l, client@, server@);
            if l is Handshake {
                assert(spec_secrets_level(dv[i], Level::Handshake));
                assert(v_spec_key_events(dv).0);
            }
            lemma_batch_secret(s.log, v0.log, s.tls, dv, i);
        }
        self.on_secrets(l, client, server, Tracked(b));
        proof {
            assert(spec_secrets_of(dv[i]) == Some(l));
            reveal(apply_inv);
            lemma_kp_step_trans(s, v0, self.view());
            assert(spec_secrets_level(dv[i], l));
            lemma_batch_installs(s.log, v0.log, self.view().log, dv, i);
            lemma_told_install(v0, self.view(), dv, i, l, client@, server@);
            lemma_sent_other(self.view().h3s.conn, v0.h3s.conn, s.h3s.conn, dv, i);
            lemma_done_before(dv, i);
            lemma_batch_out_other(self.view().h3s.conn, v0.h3s.conn, s.h3s.conn, dv, i);
            assert(no_pp_before(dv, i + 1) == no_pp_before(dv, i)) by {
                if no_pp_before(dv, i) {
                    assert forall|j: int| 0 <= j < i + 1 implies !(#[trigger] dv[j] is PeerParams) by {}
                }
            }
            reveal(apply_inv);
        }
    }

    /// `PeerParams` at index `i`.
    #[verifier::spinoff_prover]
    fn ev_params(&mut self, tp: &Vec<u8>, now: u64, Ghost(s): Ghost<SpecQuicServer>,
        Ghost(dv): Ghost<Seq<SpecTlsEvent>>, Ghost(i): Ghost<int>, Tracked(b): Tracked<&mut Budget>) -> (ok: bool)
        requires
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            0 <= i < dv.len(),
            dv[i] == SpecTlsEvent::PeerParams(tp@),
            old(self).tls.ready(dv),
            events_ok(s, dv),
            apply_inv(s, old(self).view(), dv, i),
            old(b).n() >= u_ev(),
        ensures
            // N9 (SCT-R10): no CID issued, none polled.
            cids_kept(old(self).view().h3s.conn, final(self).view().h3s.conn),
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            ok ==> apply_inv(s, final(self).view(), dv, i + 1),
            !ok ==> apply_stop(s, final(self).view(), dv),
            ok == !allowed_qs_tp_err(s.h3s.conn, tp@),
            old(b).n() - final(b).n() <= u_ev(),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_params() + m_h3s_close(0),
    {
        let ghost v0 = self.view();
        let ghost c0 = v0.h3s.conn;
        proof {
            lemma_send_prefix(dv, i);
            reveal(apply_inv);
            lemma_h3s_cost_values();
            self.s.lemma_wf();
            assert forall|j: int| 0 <= j < i implies !(#[trigger] dv[j] is PeerParams) by {
                if dv[j] is PeerParams {
                    assert(dv[i] is PeerParams);
                }
            }
            assert(no_pp_before(dv, i));
            assert(dv[i] is PeerParams);
            reveal(tls::rfc8446_run::params_all);
            assert(tp@.len() <= 0xffff);
            assert(!c0.v_peer_tp_known_spec());
            // Open and not known: not complete (`conn_inv`), so the identities are `s`'s.
            assert(!c0.v_live(PacketKind::OneRtt));
            assert(ids_kept(c0, s.h3s.conn));
        }
        let ok = self.on_params(Ghost(tp@), now, Tracked(b));
        proof {
            let c = self.view().h3s.conn;
            self.s.lemma_wf();
            lemma_base_elim(c, c0);
            super::kp::lemma_kp_same(v0, self.view());
            super::kp::lemma_kp_step_trans(s, v0, self.view());
            lemma_fed_kept_trans(c, c0, s.h3s.conn);
            lemma_batch_installs(s.log, v0.log, self.view().log, dv, i);
            lemma_done_before(dv, i);
            assert(!no_pp_before(dv, i + 1)) by {
                assert(0 <= i < i + 1 && dv[i] is PeerParams);
            }
            lemma_unfold_v_crypto_kept_base(c, c0);
            lemma_unfold_v_crypto_kept_but(c, c0, None);
            lemma_kept_told(c, c0, None, 0);
            lemma_told_kept(v0, self.view(), Level::Initial, Seq::empty(), answers(v0.log).len() - dv.len() + i);
            lemma_unfold_v_client_scid_spec(c0);
            lemma_unfold_v_client_scid_spec(s.h3s.conn);
            assert(allowed_qs_tp_err(c0, tp@) == allowed_qs_tp_err(s.h3s.conn, tp@));
            if ok {
                lemma_sent_other(c, c0, s.h3s.conn, dv, i);
                lemma_told_other(self.view(), answers(v0.log).len() - dv.len() + i);
                lemma_told_next(v0, self.view(), dv, i);
                lemma_batch_out_other(c, c0, s.h3s.conn, dv, i);
            } else {
                // what gives the parameters does not complete the handshake: that needs them known
                assert forall|j: int| answers(v0.log).len() - dv.len() + i <= j < answers(v0.log).len() implies !(#[trigger] answers(v0.log)[j] is Complete) by {
                    let m = answers(v0.log).len() - dv.len();
                    assert(answers(v0.log)[m + (j - m)] == dv[j - m]);
                }
                lemma_told_stop(self.view(), answers(v0.log).len() - dv.len() + i);
            }
            if !ok {
                assert(0 <= i < dv.len() && dv[i] is PeerParams && allowed_qs_tp_err(s.h3s.conn, dv[i]->PeerParams_0));
                assert(allowed_qs_apply_err(s, dv, TRANSPORT_PARAMETER_ERROR));
                lemma_only_after(s.log, dv, i);
            }
            reveal(apply_inv);
            reveal(qsg_known_ok);
            reveal(qsg_done_ok);
        }
        ok
    }

    /// `Complete` at index `i`: the connection holds the parameters, so it never stops the batch.
    #[verifier::spinoff_prover]
    fn ev_complete(&mut self, now: u64, r: &Rand, Ghost(s): Ghost<SpecQuicServer>,
        Ghost(dv): Ghost<Seq<SpecTlsEvent>>, Ghost(i): Ghost<int>, Tracked(b): Tracked<&mut Budget>)
        requires
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            0 <= i < dv.len(),
            dv[i] is Complete,
            events_ok(s, dv),
            level_due(s, dv),
            s.h3s.conn.v_phase_spec() is Open,
            apply_inv(s, old(self).view(), dv, i),
            old(b).n() >= u_ev(),
        ensures
            // N9 (SCT-R10): the CIDs issued are the draws' only, none polled.
            conn_cids_by(old(self).view().h3s.conn, final(self).view().h3s.conn, qs_rand_cids(qs_rand(*r))),
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            apply_inv(s, final(self).view(), dv, i + 1),
            old(b).n() - final(b).n() <= u_ev(),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_complete(),
    {
        let ghost v0 = self.view();
        let ghost c0 = v0.h3s.conn;
        proof {
            lemma_send_prefix(dv, i);
            reveal(apply_inv);
            self.s.lemma_wf();
            assert(v_spec_key_events(dv).1);
            assert(tp_known(s.h3s.conn));
            lemma_batch_known(s, v0, dv, i);
            // The flight that gave the 1-RTT keys came before: a batch that gives them does not complete.
            reveal(level_due);
            lemma_after_installed(s.log, dv, i, Level::OneRtt);
        }
        self.on_complete(now, r, Tracked(b));
        proof {
            let c = self.view().h3s.conn;
            self.s.lemma_wf();
            lemma_kept_elim(c, c0);
            super::kp::lemma_kp_same(v0, self.view());
            super::kp::lemma_kp_step_trans(s, v0, self.view());
            assert(answers(v0.log)[answers(v0.log).len() - dv.len() + i] == dv[i]);
            lemma_upto_kept(v0, self.view(), answers(v0.log).len() - dv.len() + i);
            lemma_told_other(self.view(), answers(v0.log).len() - dv.len() + i);
            lemma_told_next(v0, self.view(), dv, i);
            // Complete: neither handshake level is live (`conn_inv`).
            assert(c.v_live(PacketKind::OneRtt));
            lemma_unfold_v_live(c, PacketKind::OneRtt);
            lemma_sent_other(c, c0, s.h3s.conn, dv, i);
            lemma_batch_out_other(c, c0, s.h3s.conn, dv, i);
            lemma_fed_kept_trans(c, c0, s.h3s.conn);
            lemma_batch_installs(s.log, v0.log, self.view().log, dv, i);
            assert(!no_done_before(dv, i + 1)) by {
                assert(0 <= i < i + 1 && dv[i] is Complete);
            }
            assert(no_pp_before(dv, i + 1) == no_pp_before(dv, i)) by {
                if no_pp_before(dv, i) {
                    assert forall|j: int| 0 <= j < i + 1 implies !(#[trigger] dv[j] is PeerParams) by {}
                }
            }
            reveal(apply_inv);
        }
    }

    /// The event at index `i`, by kind.
    #[verifier::spinoff_prover]
    fn apply_one(&mut self, ev: &CapVec<TlsEvent>, i: usize, now: u64, r: &Rand, Ghost(s): Ghost<SpecQuicServer>,
        Ghost(dv): Ghost<Seq<SpecTlsEvent>>, Tracked(b): Tracked<&mut Budget>) -> (ok: bool)
        requires
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            ev.wf(),
            i < ev@.len(),
            dv == tls_events(ev@),
            old(self).tls.ready(dv),
            events_ok(s, dv),
            level_due(s, dv),
            s.h3s.conn.v_phase_spec() is Open,
            apply_inv(s, old(self).view(), dv, i as int),
            old(b).n() >= u_ev() + 0x10_0000 * send_len(dv[i as int]),
        ensures
            // N9 (SCT-R10): the CIDs issued are the draws' only, none polled.
            conn_cids_by(old(self).view().h3s.conn, final(self).view().h3s.conn, qs_rand_cids(qs_rand(*r))),
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            ok ==> apply_inv(s, final(self).view(), dv, i + 1),
            !ok ==> apply_stop(s, final(self).view(), dv),
            ok == !(dv[i as int] is PeerParams && allowed_qs_tp_err(s.h3s.conn, dv[i as int]->PeerParams_0)),
            old(b).n() - final(b).n() <= u_ev() + 0x10_0000 * send_len(dv[i as int]),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + a_ev() + 4 * send_len(dv[i as int]),
    {
        proof {
            assert(dv[i as int] == ev@[i as int].deep_view());
        }
        match ev.index(i) {
            TlsEvent::Send { level, data } => {
                proof {
                    assert(!spec_send_level(dv[i as int], Level::OneRtt));
                }
                self.ev_send(*level, data, Ghost(s), Ghost(dv), Ghost(i as int), Tracked(b));
                true
            },
            TlsEvent::Secrets { level, keys } => {
                self.ev_secrets(*level, &keys.client, &keys.server, Ghost(s), Ghost(dv), Ghost(i as int), Tracked(b));
                true
            },
            TlsEvent::PeerParams(tp) => self.ev_params(tp, now, Ghost(s), Ghost(dv), Ghost(i as int), Tracked(b)),
            TlsEvent::Complete => {
                self.ev_complete(now, r, Ghost(s), Ghost(dv), Ghost(i as int), Tracked(b));
                true
            },
        }
    }

    /// The events of `ev` in order, past the pre-checks (`s1`), stopping at the first refusal.
    #[verifier::spinoff_prover]
    fn apply_events(&mut self, ev: &CapVec<TlsEvent>, now: u64, r: &Rand, Ghost(dv): Ghost<Seq<SpecTlsEvent>>,
        Tracked(b): Tracked<&mut Budget>) -> (ok: bool)
        requires
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            ev.wf(),
            dv == tls_events(ev@),
            events_ok(old(self).view(), dv),
            level_due(old(self).view(), dv),
            readers_empty(old(self).view().tls.hs),
            old(self).tls.ready(dv),
            old(self).view().h3s.conn.v_phase_spec() is Open,
            apply_inv(old(self).view(), old(self).view(), dv, 0),
            old(b).n() >= ev@.len() * u_ev() + 0x10_0000 * tls_send_bytes(dv),
        ensures
            // N9 (SCT-R10): the CIDs issued are the draws' only, none polled.
            conn_cids_by(old(self).view().h3s.conn, final(self).view().h3s.conn, qs_rand_cids(qs_rand(*r))),
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            ok ==> apply_inv(old(self).view(), final(self).view(), dv, dv.len() as int),
            !ok ==> apply_stop(old(self).view(), final(self).view(), dv),
            ok == params_ok(old(self).view(), dv, dv.len() as int),
            old(b).n() - final(b).n() <= ev@.len() * u_ev() + 0x10_0000 * tls_send_bytes(dv),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + ev@.len() * a_ev() + 4 * tls_send_bytes(dv),
    {
        let ghost s1 = self.view();
        let ghost b0 = b.n();
        proof {
            self.s.lemma_wf();
            lemma_send_le(dv, 0);
        }
        let mut i: usize = 0;
        while i < ev.len()
            invariant
                self.s.wf(),
                self.tls == old(self).tls,
                self.stash == old(self).stash,
                ev.wf(),
                opt_kp_wf(old(self).kp) ==> opt_kp_wf(self.kp),
                dv == tls_events(ev@),
                i <= ev@.len(),
                events_ok(s1, dv),
                level_due(s1, dv),
                readers_empty(s1.tls.hs),
                old(self).tls.ready(dv),
                s1.h3s.conn.v_phase_spec() is Open,
                apply_inv(s1, self.view(), dv, i as int),
                params_ok(s1, dv, i as int),
                conn_cids_by(s1.h3s.conn, self.view().h3s.conn, qs_rand_cids(qs_rand(*r))),
                s1 == old(self).view(),
                now <= s1.h3s.conn.now,
                b0 == old(b).n(),
                b0 >= ev@.len() * u_ev() + 0x10_0000 * tls_send_bytes(dv),
                b0 - b.n() <= i * u_ev() + 0x10_0000 * tls_send_bytes(dv.take(i as int)),
                sized() && S::capped() ==> b.asked() <= old(b).asked() + i * a_ev() + 4 * tls_send_bytes(dv.take(i as int)),
            decreases ev@.len() - i,
        {
            proof {
                lemma_send_prefix(dv, i as int);
                lemma_send_le(dv, i + 1);
                assert(i * u_ev() + u_ev() == (i + 1) * u_ev()) by (nonlinear_arith);
                assert((i + 1) * u_ev() <= ev@.len() * u_ev()) by (nonlinear_arith)
                    requires i + 1 <= ev@.len();
                assert(i * a_ev() + a_ev() == (i + 1) * a_ev()) by (nonlinear_arith);
                assert((i + 1) * a_ev() <= ev@.len() * a_ev()) by (nonlinear_arith)
                    requires i + 1 <= ev@.len();
            }
            let ghost cp = self.view().h3s.conn;
            assert(cp.now == s1.h3s.conn.now) by {
                reveal(apply_inv);
            }
            let ok1 = self.apply_one(ev, i, now, r, Ghost(s1), Ghost(dv), Tracked(b));
            proof {
                lemma_cids_by_trans(s1.h3s.conn, cp, self.view().h3s.conn, qs_rand_cids(qs_rand(*r)));
            }
            if !ok1 {
                assert(0 <= i < dv.len() && dv[i as int] is PeerParams);
                return false;
            }
            i += 1;
        }
        proof {
            assert(dv.take(i as int) =~= dv);
        }
        true
    }

    /// The §4.1.3 pre-checks: the batch may begin, or the connection closed.
    #[verifier::spinoff_prover]
    fn apply_checked(&mut self, ev: &CapVec<TlsEvent>, now: u64, r: &Rand, Ghost(dv): Ghost<Seq<SpecTlsEvent>>,
        Tracked(b): Tracked<&mut Budget>) -> (ok: bool)
        requires
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            old(self).tls.wf(),
            ev.wf(),
            ev@.len() <= EV_CAP,
            old(self).tls.ready(tls_events(ev@)),
            dv == tls_events(ev@),
            qsg_batch_ok(old(self).view()),
            super::inv::tp_pending(old(self).view().h3s.conn, old(self).view().tls, dv),
            events_ok(old(self).view(), dv),
            level_due(old(self).view(), dv),
            told_at(old(self).view(), dv, 0),
            old(self).view().h3s.conn.v_phase_spec() is Open,
            old(b).n() >= x_apply(ev@.len(), tls_send_bytes(dv)),
        ensures
            conn_cids_by(old(self).view().h3s.conn, final(self).view().h3s.conn, qs_rand_cids(qs_rand(*r))),
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            ok == !allowed_qs_key_changes_err(old(self).view(), dv),
            ok ==> {
                &&& final(self).view() == (SpecQuicServer { log: final(self).view().log, ..old(self).view() })
                &&& kp_step(old(self).view(), final(self).view())
                &&& tls_only(old(self).view().log, final(self).view().log)
                &&& events_ok(final(self).view(), dv)
                &&& readers_empty(old(self).view().tls.hs)
                &&& apply_inv(final(self).view(), final(self).view(), dv, 0)
            },
            !ok ==> apply_stop(old(self).view(), final(self).view(), dv) && stopped(
                final(self).view().h3s.conn, batch_stop(old(self).view(), dv)),
            ok ==> old(b).n() - final(b).n() <= 2 * k_h3s() + k_bytes(0),
            old(b).n() - final(b).n() <= x_apply(ev@.len(), tls_send_bytes(dv)),
            ok && sized() && S::capped() ==> final(b).asked() <= old(b).asked() + m_h3s_close(0),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + ev@.len() * a_ev() + m_h3s_close(0),
    {
        let ghost s0 = self.view();
        proof {
            self.s.lemma_wf();
            lemma_done_due(s0, dv);
        }
        if !self.key_changes(ev, now, r, Tracked(b)) {
            proof {
                assert(self.view().h3s.conn.v_live(PacketKind::OneRtt) || forall|j: int| answers(s0.log).len() - dv.len() <= j < answers(s0.log).len()
                    ==> !(#[trigger] answers(s0.log)[j] is Complete)) by {
                    if !v_spec_key_events(dv).1 {
                        assert forall|j: int| answers(s0.log).len() - dv.len() <= j < answers(s0.log).len() implies !(#[trigger] answers(s0.log)[j] is Complete) by {
                            assert(answers(s0.log)[answers(s0.log).len() - dv.len() + (j - (answers(s0.log).len() - dv.len()))] == dv[j - (answers(s0.log).len() - dv.len())]);
                        }
                    }
                }
                lemma_told_stop(self.view(), answers(s0.log).len() - dv.len());
                assert(allowed_qs_apply_err(s0, dv, PROTOCOL_VIOLATION));
                lemma_only_refl(s0.log);
                assert(batch_stop(s0, dv) == Some(PROTOCOL_VIOLATION));
                assert(ev@.len() >= 1 ==> ev@.len() * a_ev() >= a_ev()) by (nonlinear_arith);
            }
            return false;
        }
        proof {
            if v_spec_key_events(dv).0 || v_spec_key_events(dv).1 {
                lemma_consumed_initial(s0);
            }
            assert(readers_empty(s0.tls.hs)) by {
                assert(!allowed_qs_key_changes_err(s0, dv));
            }
            lemma_apply_begin(self.view(), dv);
        }
        true
    }

    /// TLS's batch `ev` applied: the §4.1.3 pre-checks, then each event in order, stopping at the first refusal.
    #[verifier::spinoff_prover]
    pub(super) fn apply(&mut self, ev: &CapVec<TlsEvent>, now: u64, r: &Rand, Tracked(b): Tracked<&mut Budget>) -> (ok:
        bool)
        requires
            // The call brought the clock to `now` already.
            now <= old(self).view().h3s.conn.now,
            old(self).s.wf(),
            old(self).tls.wf(),
            ev.wf(),
            ev@.len() <= EV_CAP,
            qsg_batch_ok(old(self).view()),
            super::inv::tp_pending(old(self).view().h3s.conn, old(self).view().tls, tls_events(ev@)),
            events_ok(old(self).view(), tls_events(ev@)),
            told_at(old(self).view(), tls_events(ev@), 0),
            level_due(old(self).view(), tls_events(ev@)),
            old(self).tls.ready(tls_events(ev@)),
            old(self).view().h3s.conn.v_phase_spec() is Open,
            old(b).n() >= x_apply(ev@.len(), tls_send_bytes(tls_events(ev@))),
        ensures
            // N9 (SCT-R10): the CIDs issued are the draws' only, none polled.
            conn_cids_by(old(self).view().h3s.conn, final(self).view().h3s.conn, qs_rand_cids(qs_rand(*r))),
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            kp_step(old(self).view(), final(self).view()),
            qsg_core_ok(final(self).view()),
            final(self).view() == (SpecQuicServer {
                h3s: h3s_moved(old(self).view().h3s, final(self).view().h3s),
                keys: final(self).view().keys, kp: final(self).view().kp, sec: final(self).view().sec,
                level: final(self).view().level,
                init_end: final(self).view().init_end,
                init_rx: final(self).view().init_rx,
                log: final(self).view().log,
                ..old(self).view()
            }),
            tls_only(old(self).view().log, final(self).view().log),
            v_fed_kept(final(self).view().h3s.conn, old(self).view().h3s.conn),
            final(self).view().h3s.conn.now == old(self).view().h3s.conn.now,
            h3s_conn_only(old(self).view().h3s, final(self).view().h3s),
            final(self).view().h3s.conn.v_out_log() == old(self).view().h3s.conn.v_out_log(),
            ok == (final(self).view().h3s.conn.v_phase_spec() is Open),
            // No silent drop: the batch's `Send` bytes are queued, in order. A stop closed the connection, which sends no
            // more CRYPTO.
            ok ==> batch_sent(final(self).view().h3s.conn, old(self).view().h3s.conn, tls_events(ev@)),
            // RFC 9001 §4.1.3: no key past a level with data left.
            ok ==> !allowed_qs_key_changes_err(old(self).view(), tls_events(ev@)),
            // Acceptance (the 9c lift): a stop only for a refusal `allowed_qs_apply_err` names, with its code.
            !ok ==> final(self).view().h3s.conn.v_phase_spec() is Closing && (final(self).view().h3s.conn.v_close_spec()
                matches Some((false, code, why)) && why == Seq::<u8>::empty() && allowed_qs_apply_err(
                old(self).view(),
                tls_events(ev@),
                code,
            )),
            // S4: the exact close.
            stopped(final(self).view().h3s.conn, batch_stop(old(self).view(), tls_events(ev@))),
            ok == (batch_stop(old(self).view(), tls_events(ev@)) is None),
            old(b).n() - final(b).n() <= x_apply(ev@.len(), tls_send_bytes(tls_events(ev@))),
            sized() && S::capped() ==> final(b).asked() <= old(b).asked() + ev@.len() * a_ev() + 4 * tls_send_bytes(tls_events(ev@)) + m_h3s_close(0),
    {
        let ghost s0 = self.view();
        let ghost dv = tls_events(ev@);
        proof {
            self.s.lemma_wf();
        }
        if !self.apply_checked(ev, now, r, Ghost(dv), Tracked(b)) {
            return false;
        }
        let ghost s1 = self.view();
        proof {
            lemma_send_le(dv, 0);
            lemma_due_kept(s0, s1, dv);
        }
        if !self.apply_events(ev, now, r, Ghost(dv), Tracked(b)) {
            proof {
                lemma_apply_stopped(s0, s1, self.view(), dv);
            }
            return false;
        }
        proof {
            self.s.lemma_wf();
            lemma_apply_done(s0, s1, self.view(), dv);
            assert(batch_stop(s0, dv) is None);
        }
        true
    }
}

} // verus!

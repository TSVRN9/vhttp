//! TLS's events applied in order (legacy `apply_b`'s loop), one event per method, each carrying `apply_inv` from the
//! state `s` the batch started from to its next index, or stopping with `apply_stop`: closed for a refusal
//! `allowed_qs_apply_err` names on `s`.
#![allow(unused_imports)]
use vstd::prelude::*;
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_held::*;
use crate::api_spec::qs_kp::*;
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
use super::*;
use crate::api_spec::qs_ensures::*;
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

/// What the batch needs of TLS (`theorem_event_discipline`): no 1-RTT `Send`, and one `PeerParams` at most, from a
/// call that left the ClientHello phases while the peer's parameters were unknown, within a TLS extension's 0xffff
/// bytes (`tls_params_fit`, G11).
pub open spec fn events_ok(s: SpecQuicServer, dv: Seq<SpecTlsEvent>) -> bool {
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
    // TLS is complete exactly when 1-RTT is already live or this batch completes the handshake.
    &&& s.h3s.conn.v_phase_spec() is Open ==> (s.tls.hs.phase is Complete <==> s.h3s.conn.v_live(PacketKind::OneRtt)
        || !no_done_before(dv, dv.len() as int))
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
    &&& c.v_out_log() == o.v_out_log()
    // The events applied took no more than their bytes of the room TLS has.
    &&& c.v_tls_left_spec() + tls_send_bytes(dv.take(i)) >= o.v_tls_left_spec()
    // Each of them queued in order.
    &&& batch_sent(c, o, dv.take(i))
    &&& told_at(v, dv, i)
    &&& (v_spec_key_events(dv).0 || v_spec_key_events(dv).1) ==> c.v_crypto_end_spec(PacketKind::Initial)
        <= c.v_crypto_base_spec(PacketKind::Initial) && c.v_crypto_end_spec(PacketKind::Initial) <= v.fed_i
    &&& no_pp_before(dv, i) ==> (c.v_peer_tp_known_spec() ==> o.v_peer_tp_known_spec())
    &&& no_pp_before(dv, i) && !c.v_live(PacketKind::OneRtt) ==> ids_kept(c, o)
    &&& !c.v_live(PacketKind::OneRtt) && !no_pp_before(dv, i) ==> c.v_peer_tp_known_spec()
        && c.v_streams_known_spec()
    &&& c.v_live(PacketKind::OneRtt) <==> o.v_live(PacketKind::OneRtt) || !no_done_before(dv, i)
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
    &&& kp_step(s, v)
    &&& v_fed_kept(c, s.h3s.conn)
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

/// `v_frames_same` composes.
pub proof fn lemma_frames_same_trans(c: SpecConn, b: SpecConn, a: SpecConn)
    requires
        c.v_frames_same(b),
        b.v_frames_same(a),
    ensures
        c.v_frames_same(a),
        (c.v_phase_spec() is Open ==> b.v_phase_spec() is Open) && c.v_pns_same(b) && b.v_pns_same(a) ==> c.v_pns_same(a),
{
    lemma_unfold_v_pns_same(c, b);
    lemma_unfold_v_pns_same(b, a);
    lemma_unfold_v_pns_same(c, a);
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
    lemma_frames_same_trans(c, b, a);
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
        s.h3s.conn.v_phase_spec() is Open,
        apply_inv(s, v, dv, dv.len() as int),
        conn_inv(v.h3s.conn),
    ensures
        qsg_core_ok(v),
{
    reveal(apply_inv);
    reveal(qsg_known_ok);
    reveal(qsg_done_ok);
    lemma_told_end(v, dv);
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
    lemma_unfold_v_hs_known_same(c, o);
    lemma_unfold_v_client_scid_spec(c);
    lemma_unfold_v_client_scid_spec(o);
    lemma_unfold_v_peer_tp_known_spec(c);
    lemma_unfold_v_peer_tp_known_spec(o);
    lemma_unfold_v_streams_known_spec(c);
    lemma_unfold_v_streams_known_spec(o);
}

impl<'a, C: ConnApi, T: TlsApi<'a>, H: H3Api, S: H3sKpApi> QuicServerG<'a, C, T, H, S> {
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
    {
        let ghost v0 = self.view();
        proof {
            reveal(apply_inv);
            lemma_h3s_cost_values();
            lemma_send_prefix(dv, i);
            lemma_send_le(dv, i + 1);
        }
        self.on_send(l, data, Tracked(b));
        let ghost v1 = self.view();
        let ghost e = TlsCall::Sent { level: l };
        self.log = Ghost(self.log@.push(e));
        proof {
            assert(spec_send_of(dv[i]) == Some(l));
            lemma_may_send(s, dv, i, l);
            lemma_new_data_push(v1.log, v1.tls, v1.tls, TlsCall::Sent { level: l });
            lemma_log_push_other(v1.log, TlsCall::Sent { level: l });
            let c = self.view().h3s.conn;
            let c0 = v0.h3s.conn;
            self.s.lemma_wf();
            lemma_sent_elim(c, c0);
            super::kp::lemma_kp_same(v0, v1);
            super::kp::lemma_kp_logged(v1, self.view(), e);
            super::kp::lemma_kp_step_trans(v0, v1, self.view());
            super::kp::lemma_kp_step_trans(s, v0, self.view());
            lemma_other_kept(v1.log, e, v1.keys, v1.tls.cfg, v1.tls.tp);
            lemma_fed_kept_trans(c, c0, s.h3s.conn);
            lemma_hs_known_ids(c, c0);
            lemma_sent_send(c, c0, s.h3s.conn, dv, i, l, data@);
            lemma_unfold_v_crypto_kept_sent(c, c0);
            lemma_recv_told(c, c0, None, 0);
            lemma_told_sent(v0, v1, l, data@, answers(v0.log).len() - dv.len() + i);
            lemma_told_next(v0, v1, dv, i);
            lemma_told_log(v1, self.view(), dv, i + 1, e);
            lemma_push_other(v1.log, e);
            lemma_batch_installs(s.log, v0.log, self.view().log, dv, i);
            lemma_done_before(dv, i);
            assert(no_pp_before(dv, i + 1) == no_pp_before(dv, i)) by {
                if no_pp_before(dv, i) {
                    assert forall|j: int| 0 <= j < i + 1 implies !(#[trigger] dv[j] is PeerParams) by {}
                }
            }
            reveal(apply_inv);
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
    {
        let ghost v0 = self.view();
        proof {
            lemma_send_prefix(dv, i);
            reveal(apply_inv);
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
            old(b).n() - final(b).n() <= u_ev(),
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
            if ok {
                lemma_sent_other(c, c0, s.h3s.conn, dv, i);
                lemma_told_other(self.view(), answers(v0.log).len() - dv.len() + i);
                lemma_told_next(v0, self.view(), dv, i);
            } else {
                lemma_told_stop(self.view(), answers(v0.log).len() - dv.len() + i);
            }
            if !ok {
                lemma_unfold_v_client_scid_spec(c0);
                lemma_unfold_v_client_scid_spec(s.h3s.conn);
                assert(allowed_qs_tp_err(c0, tp@) == allowed_qs_tp_err(s.h3s.conn, tp@));
                assert(0 <= i < dv.len() && dv[i] is PeerParams && allowed_qs_tp_err(s.h3s.conn, dv[i]->PeerParams_0));
                assert(allowed_qs_apply_err(s, dv, TRANSPORT_PARAMETER_ERROR));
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
            old(self).s.wf(),
            0 <= i < dv.len(),
            dv[i] is Complete,
            events_ok(s, dv),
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
            lemma_sent_other(c, c0, s.h3s.conn, dv, i);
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
            old(self).s.wf(),
            ev.wf(),
            i < ev@.len(),
            dv == tls_events(ev@),
            old(self).tls.ready(dv),
            events_ok(s, dv),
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
            old(b).n() - final(b).n() <= u_ev() + 0x10_0000 * send_len(dv[i as int]),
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
            TlsEvent::Secrets { level, client, server } => {
                self.ev_secrets(*level, client, server, Ghost(s), Ghost(dv), Ghost(i as int), Tracked(b));
                true
            },
            TlsEvent::PeerParams(tp) => self.ev_params(tp, now, Ghost(s), Ghost(dv), Ghost(i as int), Tracked(b)),
            TlsEvent::Complete => {
                self.ev_complete(now, r, Ghost(s), Ghost(dv), Ghost(i as int), Tracked(b));
                true
            },
        }
    }

    /// `apply` after its pre-checks: each event of the batch in order, up to the first refusal.
    #[verifier::spinoff_prover]
    fn apply_from(&mut self, ev: &CapVec<TlsEvent>, now: u64, r: &Rand, Ghost(s1): Ghost<SpecQuicServer>,
        Ghost(dv): Ghost<Seq<SpecTlsEvent>>, Tracked(b): Tracked<&mut Budget>) -> (ok: bool)
        requires
            old(self).s.wf(),
            old(self).view() == s1,
            ev.wf(),
            dv == tls_events(ev@),
            events_ok(s1, dv),
            old(self).tls.ready(dv),
            s1.h3s.conn.v_phase_spec() is Open,
            apply_inv(s1, s1, dv, 0),
            old(b).n() >= ev@.len() * u_ev() + 0x10_0000 * tls_send_bytes(dv),
        ensures
            conn_cids_by(s1.h3s.conn, final(self).view().h3s.conn, qs_rand_cids(qs_rand(*r))),
            final(self).s.wf(),
            final(self).tls == old(self).tls,
            final(self).stash == old(self).stash,
            opt_kp_wf(old(self).kp) ==> opt_kp_wf(final(self).kp),
            ok ==> apply_inv(s1, final(self).view(), dv, dv.len() as int),
            !ok ==> apply_stop(s1, final(self).view(), dv),
            old(b).n() - final(b).n() <= ev@.len() * u_ev() + 0x10_0000 * tls_send_bytes(dv),
    {
        let ghost b0 = b.n();
        proof {
            assert(dv.take(0) =~= Seq::<SpecTlsEvent>::empty());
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
                old(self).tls.ready(dv),
                s1.h3s.conn.v_phase_spec() is Open,
                apply_inv(s1, self.view(), dv, i as int),
                conn_cids_by(s1.h3s.conn, self.view().h3s.conn, qs_rand_cids(qs_rand(*r))),
                b0 == old(b).n(),
                b0 >= ev@.len() * u_ev() + 0x10_0000 * tls_send_bytes(dv),
                b0 - b.n() <= i * u_ev() + 0x10_0000 * tls_send_bytes(dv.take(i as int)),
            decreases ev@.len() - i,
        {
            proof {
                lemma_send_prefix(dv, i as int);
                lemma_send_le(dv, i + 1);
                assert(i * u_ev() + u_ev() == (i + 1) * u_ev()) by (nonlinear_arith);
                assert((i + 1) * u_ev() <= ev@.len() * u_ev()) by (nonlinear_arith)
                    requires i + 1 <= ev@.len();
            }
            let ghost cp = self.view().h3s.conn;
            let ok1 = self.apply_one(ev, i, now, r, Ghost(s1), Ghost(dv), Tracked(b));
            proof {
                lemma_cids_by_trans(s1.h3s.conn, cp, self.view().h3s.conn, qs_rand_cids(qs_rand(*r)));
            }
            if !ok1 {
                return false;
            }
            i += 1;
        }
        proof {
            assert(dv.take(i as int) =~= dv);
        }
        true
    }

    /// TLS's batch `ev` applied: the §4.1.3 pre-checks, then each event in order, stopping at the first refusal.
    #[verifier::spinoff_prover]
    pub(super) fn apply(&mut self, ev: &CapVec<TlsEvent>, now: u64, r: &Rand, Tracked(b): Tracked<&mut Budget>) -> (ok:
        bool)
        requires
            old(self).s.wf(),
            old(self).tls.wf(),
            ev.wf(),
            qsg_batch_ok(old(self).view()),
            events_ok(old(self).view(), tls_events(ev@)),
            told_at(old(self).view(), tls_events(ev@), 0),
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
            v_fed_kept(final(self).view().h3s.conn, old(self).view().h3s.conn),
            final(self).view().h3s.conn.v_out_log() == old(self).view().h3s.conn.v_out_log(),
            ok == (final(self).view().h3s.conn.v_phase_spec() is Open),
            // No silent drop: the batch's `Send` bytes are queued, in order. A stop closed the connection, which sends no
            // more CRYPTO.
            ok ==> batch_sent(final(self).view().h3s.conn, old(self).view().h3s.conn, tls_events(ev@)),
            // Acceptance (the 9c lift): a stop only for a refusal `allowed_qs_apply_err` names, with its code.
            !ok ==> final(self).view().h3s.conn.v_phase_spec() is Closing && (final(self).view().h3s.conn.v_close_spec()
                matches Some((false, code, why)) && why == Seq::<u8>::empty() && allowed_qs_apply_err(
                old(self).view(),
                tls_events(ev@),
                code,
            )),
            old(b).n() - final(b).n() <= x_apply(ev@.len(), tls_send_bytes(tls_events(ev@))),
    {
        let ghost s0 = self.view();
        let ghost dv = tls_events(ev@);
        let ghost b0 = b.n();
        proof {
            self.s.lemma_wf();
        }
        if !self.key_changes(ev, now, Tracked(b)) {
            proof {
                reveal(qsg_known_ok);
                reveal(qsg_done_ok);
                lemma_told_stop(self.view(), answers(s0.log).len() - dv.len());
                assert(allowed_qs_apply_err(s0, dv, PROTOCOL_VIOLATION));
            }
            return false;
        }
        let ghost s1 = self.view();
        proof {
            lemma_kept_refl(s1.h3s.conn);
            if v_spec_key_events(dv).0 || v_spec_key_events(dv).1 {
                lemma_consumed_initial(s0);
            }
            lemma_unfold_v_client_scid_spec(s1.h3s.conn);
            reveal(apply_inv);
            lemma_sent_none(s1.h3s.conn, dv);
            assert(no_done_before(dv, 0));
            assert(batch_installs(s1.log, s1.log, dv, 0)) by {
                reveal(batch_installs);
            }
            lemma_kp_same(s1, s1);
            assert(apply_inv(s1, s1, dv, 0));
            lemma_send_le(dv, 0);
        }
        let ok = self.apply_from(ev, now, r, Ghost(s1), Ghost(dv), Tracked(b));
        proof {
            reveal(apply_inv);
            lemma_kp_step_trans(s0, s1, self.view());
            assert(s1.h3s == s0.h3s);
            if ok {
                self.s.lemma_wf();
                lemma_batch_end(s1, self.view(), dv);
                assert(dv.take(dv.len() as int) =~= dv);
            } else {
                let code = self.view().h3s.conn.v_close_spec().unwrap().1;
                assert(allowed_qs_apply_err(s1, dv, code) == allowed_qs_apply_err(s0, dv, code));
            }
        }
        ok
    }
}

} // verus!

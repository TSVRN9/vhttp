//! The bytes TLS's record says were sent (`SpecHsWire::tx_i`, `tx_h`, which RFC 8446's statement `rfc8446_server` is
//! about) are the bytes QUIC was given to send (`SpecConn::tls_out`, which `log_crypto` ties to every CRYPTO frame of
//! every datagram ever sent). So the peer reads the flight RFC 8446 asks for, and no `Send` is dropped (RFC 9001 §4.1.3).
use vstd::prelude::*;

use super::hello::no_complete;
use super::inv::hs_quiet;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_ensures::v_spec_key_events;
use crate::api_spec::qs_view::*;
use crate::glue::level_kind;
use quic::api::conn::conn_inv;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::crypto_log::*;
use quic::payload::PacketKind;
use tls::api_spec::{tls_next, SpecTls};
use tls::flight::{Level, SpecTlsEvent};
use tls::rfc8446::*;
use tls::rfc8446_run::{lemma_next_params, params_all};
use quic::tp::{rfc_transport_params, SpecTp};
use tls::server::spec_rank;

verus! {

/// `w`, then the `Send`s of `dv`, in order.
pub open spec fn out_sent(w: SpecTlsOut, dv: Seq<SpecTlsEvent>) -> SpecTlsOut
    decreases dv.len(),
{
    if dv.len() == 0 {
        w
    } else {
        match dv.last() {
            SpecTlsEvent::Send { level, data } => out_sent(w, dv.drop_last()).wrote(level_kind(level), data),
            _ => out_sent(w, dv.drop_last()),
        }
    }
}

/// Each level of `a` begins `b`'s.
pub open spec fn out_prefix(a: SpecTlsOut, b: SpecTlsOut) -> bool {
    a.i.is_prefix_of(b.i) && a.h.is_prefix_of(b.h) && a.key == b.key
}

/// Whatever became of the connection, what it was given to send begins what TLS's record has: a close cuts the flight
/// short, and nothing else is ever sent.
#[verifier::opaque]
pub open spec fn qsg_out_ok(c: SpecConn, w: SpecHsWire) -> bool {
    out_prefix(c.v_tls_out(), tls_out_of(w, c.v_tls_out().key))
}

/// An open connection was given the whole of it, and completes the handshake with TLS. Until TLS leaves its ClientHello phases it gave no handshake secrets,
/// so the connection processed no Handshake packet, and both handshake spaces are live for the flight to come.
#[verifier::opaque]
pub open spec fn qsg_out_open(c: SpecConn, t: SpecTls) -> bool {
    &&& c.v_tls_out() == tls_out_of(t.wire, c.v_tls_out().key)
    &&& c.live.complete == (t.wire.out is Done)
    &&& spec_rank(t.hs.phase) > 1 ==> t.wire.hs is None && hs_quiet(c)
}

/// `v_tls_tp` over its parts.
#[verifier::opaque]
pub open spec fn qsg_tp_ok(c: SpecConn, t: SpecTls) -> bool {
    tp_told(c, t) && scid_named(c)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-7.3
//# An endpoint MUST treat the following as a connection error of type
//# TRANSPORT_PARAMETER_ERROR or PROTOCOL_VIOLATION:
/// The client's transport parameters that an open connection goes by name the Source Connection ID of its first packet.
pub open spec fn scid_named(c: SpecConn) -> bool {
    c.v_phase_spec() is Open ==> (c.hs.peer_tp matches Some(p) ==> p@.initial_source_connection_id == Some(c.v_client_scid_spec()))
}

/// `dv` has a `Send`.
pub open spec fn has_send(dv: Seq<SpecTlsEvent>) -> bool {
    exists|k: int| 0 <= k < dv.len() && #[trigger] dv[k] is Send
}

/// Of the batch `dv` that took TLS to `t`, on the connection `c` still as it was: its `Send`s are what `c` lacks of TLS's
/// record, and they come while both handshake spaces are live and stay so; its `Complete` is the record's end.
#[verifier::opaque]
pub open spec fn events_out(c: SpecConn, t: SpecTls, dv: Seq<SpecTlsEvent>) -> bool {
    &&& out_sent(c.v_tls_out(), dv) == tls_out_of(t.wire, c.v_tls_out().key)
    &&& has_send(dv) || spec_rank(t.hs.phase) > 1 ==> hs_quiet(c) && no_complete(dv, 0)
    &&& spec_rank(t.hs.phase) > 1 ==> t.wire.hs is None
    &&& (t.wire.out is Done) == (c.live.complete || !no_complete(dv, 0))
}

/// The batch `dv` from the connection `o`, applied up to index `i`: its `Send`s so far were all taken.
#[verifier::opaque]
pub open spec fn batch_out(c: SpecConn, o: SpecConn, dv: Seq<SpecTlsEvent>, i: int) -> bool {
    &&& c.v_tls_out() == out_sent(o.v_tls_out(), dv.take(i))
    &&& no_complete(dv, 0) && hs_quiet(o) ==> hs_quiet(c)
    &&& c.live.complete == (o.live.complete || !no_complete(dv.take(i), 0))
}

proof fn lemma_prefix_trans(a: SpecTlsOut, b: SpecTlsOut, c: SpecTlsOut)
    requires
        out_prefix(a, b),
        out_prefix(b, c),
    ensures
        out_prefix(a, c),
{
    assert(a.i =~= c.i.take(a.i.len() as int));
    assert(a.h =~= c.h.take(a.h.len() as int));
}

/// Sending only appends.
proof fn lemma_sent_prefix(w: SpecTlsOut, dv: Seq<SpecTlsEvent>, i: int)
    requires
        0 <= i <= dv.len(),
    ensures
        out_prefix(out_sent(w, dv.take(i)), out_sent(w, dv)),
    decreases dv.len(),
{
    if i == dv.len() {
        assert(dv.take(i) =~= dv);
    } else {
        lemma_sent_prefix(w, dv.drop_last(), i);
        assert(dv.drop_last().take(i) =~= dv.take(i));
        lemma_prefix_trans(out_sent(w, dv.take(i)), out_sent(w, dv.drop_last()), out_sent(w, dv));
    }
}

/// The first `i + 1` events hold a `Complete` where the first `i` do or the one at `i` is it.
proof fn lemma_complete_step(dv: Seq<SpecTlsEvent>, i: int)
    requires
        0 <= i < dv.len(),
    ensures
        no_complete(dv.take(i + 1), 0) == (no_complete(dv.take(i), 0) && !(dv[i] is Complete)),
{
    let a = dv.take(i + 1);
    let b = dv.take(i);
    assert(a[i] == dv[i]);
    assert(forall|k: int| 0 <= k < i ==> a[k] == b[k]);
    if no_complete(b, 0) && !(dv[i] is Complete) {
        assert forall|k: int| 0 <= k < a.len() implies !(#[trigger] a[k] is Complete) by {
            if k < i {
                assert(a[k] == b[k]);
            }
        }
    }
    if no_complete(a, 0) {
        assert forall|k: int| 0 <= k < b.len() implies !(#[trigger] b[k] is Complete) by {
            assert(a[k] == b[k]);
        }
    }
}

/// TLS's record over a batch is its `Send`s appended, its end a `Complete`, and the handshake secrets come only as `Secrets`.
pub proof fn lemma_wire_out(w: SpecHsWire, key: Seq<u8>, dv: Seq<SpecTlsEvent>)
    ensures
        tls_out_of(wire_events(w, dv), key) == out_sent(tls_out_of(w, key), dv),
        (forall|k: int| 0 <= k < dv.len() ==> !(#[trigger] dv[k] is Secrets)) ==> wire_events(w, dv).hs == w.hs,
        wire_events(w, dv).out == if no_complete(dv, 0) { w.out } else { SpecHsOut::Done },
        wire_events(w, dv).hs is Some ==> w.hs is Some || v_spec_key_events(dv).0,
    decreases dv.len(),
{
    if dv.len() > 0 {
        let p = dv.drop_last();
        lemma_wire_out(w, key, p);
        assert(forall|k: int| 0 <= k < p.len() ==> p[k] == dv[k]);
        assert(dv.last() == dv[dv.len() - 1]);
        lemma_complete_step(dv, dv.len() - 1);
        assert(dv.take(dv.len() - 1) =~= p);
        assert(dv.take(dv.len() as int) =~= dv);
        if v_spec_key_events(p).0 {
            let k = choose|k: int| 0 <= k < p.len() && #[trigger] tls::server::spec_secrets_level(p[k], Level::Handshake);
            assert(tls::server::spec_secrets_level(dv[k], Level::Handshake));
        }
        if tls::server::spec_secrets_level(dv.last(), Level::Handshake) {
            assert(tls::server::spec_secrets_level(dv[dv.len() - 1], Level::Handshake));
        }
    }
}

/// A TLS call that gives the Handshake keys says so in its events, and so its end.
pub proof fn lemma_call_ends(t0: SpecTls, l: Level, data: Seq<u8>, rand: Seq<u8>, dv: Seq<SpecTlsEvent>)
    requires
        !(t0.wire.out is Alert),
        tls::server::spec_on_crypto(t0.cfg, t0.tp, t0.hs, l, data, rand).1 == Ok::<Seq<SpecTlsEvent>, u64>(dv),
    ensures
        tls_next(t0, l, data, rand).wire.hs is Some ==> t0.wire.hs is Some || v_spec_key_events(dv).0,
        tls_next(t0, l, data, rand).wire.out is Done ==> t0.wire.out is Done || v_spec_key_events(dv).1,
{
    lemma_wire_out(wire_rx(t0.wire, l, data, rand), Seq::empty(), dv);
}

/// The clauses `QuicServerApi::lemma_wf` states.
pub proof fn lemma_out_wf(v: SpecQuicServer)
    requires
        conn_inv(v.h3s.conn),
        qsg_out_ok(v.h3s.conn, v.tls.wire),
        qsg_tp_ok(v.h3s.conn, v.tls),
        v.h3s.conn.v_phase_spec() is Open ==> qsg_out_open(v.h3s.conn, v.tls),
    ensures
        v_tls_sent(v),
        tp_told(v.h3s.conn, v.tls),
        scid_named(v.h3s.conn),
        v.h3s.conn.v_phase_spec() is Open ==> v.h3s.conn.v_tls_out() == tls_out_of(v.tls.wire, v.h3s.conn.v_tls_out().key) && (v.h3s.conn.v_live(
            PacketKind::OneRtt,
        ) <==> v.tls.wire.out is Done),
{
    let c = v.h3s.conn;
    reveal(qsg_tp_ok);
    reveal(qsg_out_ok);
    reveal(qsg_out_open);
    lemma_unfold_v_tls_out(c);
    lemma_unfold_v_out_log(c);
    lemma_unfold_v_live(c, PacketKind::OneRtt);
    lemma_log_prefix(c.out_log, c.tls_out, tls_out_of(v.tls.wire, c.tls_out.key));
}

/// `qsg_out_ok` and `qsg_tp_ok` over a step that leaves what TLS wrote and the transport parameters.
pub proof fn lemma_out_kept(c: SpecConn, o: SpecConn, t: SpecTls)
    requires
        qsg_out_ok(o, t.wire),
        qsg_tp_ok(o, t),
        c.v_tls_out() == o.v_tls_out(),
        c.hs.local_tp == o.hs.local_tp,
        c.hs.peer_tp == o.hs.peer_tp,
        c.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        c.v_client_scid_spec() == o.v_client_scid_spec(),
    ensures
        qsg_out_ok(c, t.wire),
        qsg_tp_ok(c, t),
{
    reveal(qsg_out_ok);
    reveal(qsg_tp_ok);
}

/// `qsg_tp_ok` past the client's parameters `p`, parsed from the bytes `b` on TLS's record.
pub proof fn lemma_tp_taken(c: SpecConn, o: SpecConn, t: SpecTls, b: Seq<u8>, p: SpecTp)
    requires
        qsg_tp_ok(o, t),
        c.v_tp_by(o, p),
        t.wire.peer_tp == Some(b),
        rfc_transport_params(b, true) == Ok::<SpecTp, u64>(p),
        o.hs.peer_tp is Some ==> c.hs.peer_tp == o.hs.peer_tp,
        c.v_phase_spec() is Open ==> o.v_phase_spec() is Open && (o.hs.peer_tp is None ==> p.initial_source_connection_id == Some(
            o.v_client_scid_spec(),
        )),
        c.v_client_scid_spec() == o.v_client_scid_spec(),
    ensures
        qsg_tp_ok(c, t),
{
    lemma_unfold_v_tp_by(c, o, p);
    reveal(qsg_tp_ok);
}

/// TLS called on `data`: ours stay, and the client's, once on the record, stay there.
pub proof fn lemma_tp_called(c: SpecConn, t0: SpecTls, l: Level, data: Seq<u8>, rand: Seq<u8>)
    requires
        qsg_tp_ok(c, t0),
        rfc8446_server(t0.cfg, t0.tp, tls_next(t0, l, data, rand).wire),
    ensures
        qsg_tp_ok(c, tls_next(t0, l, data, rand)),
        !(t0.wire.out is Alert) ==> (tls::server::spec_on_crypto(t0.cfg, t0.tp, t0.hs, l, data, rand).1 matches Ok(dv)
            ==> params_all(tls_next(t0, l, data, rand).wire, dv)),
{
    reveal(rfc8446_server);
    reveal(qsg_tp_ok);
    lemma_next_params(t0, l, data, rand);
}

/// `qsg_out_open` over a step that leaves what TLS wrote and, before the flight, processes no Handshake packet.
pub proof fn lemma_open_kept(c: SpecConn, o: SpecConn, t: SpecTls)
    requires
        qsg_out_open(o, t),
        c.v_tls_out() == o.v_tls_out(),
        c.live.complete == o.live.complete,
        spec_rank(t.hs.phase) > 1 ==> (hs_quiet(o) ==> hs_quiet(c)),
    ensures
        qsg_out_open(c, t),
{
    reveal(qsg_out_open);
}

/// Before the batch.
pub proof fn lemma_batch_out_none(c: SpecConn, dv: Seq<SpecTlsEvent>)
    ensures
        batch_out(c, c, dv, 0),
{
    reveal(batch_out);
}

/// Every `Send` of the batch finds its level live, and carries TLS's next bytes.
pub proof fn lemma_send_live(c: SpecConn, o: SpecConn, t: SpecTls, dv: Seq<SpecTlsEvent>, i: int, l: Level, data: Seq<u8>)
    requires
        0 <= i < dv.len(),
        dv[i] == (SpecTlsEvent::Send { level: l, data }),
        !(l is OneRtt),
        events_out(o, t, dv),
        batch_out(c, o, dv, i),
        c.v_phase_spec() is Open,
        spaces_kept(c),
    ensures
        c.v_live(level_kind(l)),
        out_prefix(c.v_tls_out().wrote(level_kind(l), data), tls_out_of(t.wire, c.v_tls_out().key)),
{
    reveal(events_out);
    reveal(batch_out);
    assert(has_send(dv));
    assert(dv.take(i + 1).drop_last() =~= dv.take(i));
    assert(dv.take(i + 1).last() == dv[i]);
    lemma_sent_prefix(o.v_tls_out(), dv, i + 1);
    lemma_unfold_v_phase_spec(c);
    lemma_unfold_v_live(c, level_kind(l));
}

/// Past the `Send` at `i`, which the connection `b` took.
pub proof fn lemma_batch_out_send(c: SpecConn, b: SpecConn, o: SpecConn, dv: Seq<SpecTlsEvent>, i: int, l: Level, data: Seq<u8>)
    requires
        0 <= i < dv.len(),
        dv[i] == (SpecTlsEvent::Send { level: l, data }),
        batch_out(b, o, dv, i),
        c.v_tls_out() == b.v_tls_out().wrote(level_kind(l), data),
        hs_quiet(b) ==> hs_quiet(c),
        c.live.complete == b.live.complete,
    ensures
        batch_out(c, o, dv, i + 1),
{
    reveal(batch_out);
    lemma_complete_step(dv, i);
    assert(dv.take(i + 1).drop_last() =~= dv.take(i));
    assert(dv.take(i + 1).last() == dv[i]);
}

/// Past the event at `i`, no `Send`.
pub proof fn lemma_batch_out_other(c: SpecConn, b: SpecConn, o: SpecConn, dv: Seq<SpecTlsEvent>, i: int)
    requires
        0 <= i < dv.len(),
        !(dv[i] is Send),
        batch_out(b, o, dv, i),
        c.v_tls_out() == b.v_tls_out(),
        if dv[i] is Complete {
            c.live.complete
        } else {
            (hs_quiet(b) ==> hs_quiet(c)) && c.live.complete == b.live.complete
        },
    ensures
        batch_out(c, o, dv, i + 1),
{
    reveal(batch_out);
    lemma_complete_step(dv, i);
    assert(dv.take(i + 1).drop_last() =~= dv.take(i));
    assert(dv.take(i + 1).last() == dv[i]);
}

/// The whole batch applied.
pub proof fn lemma_batch_out_end(c: SpecConn, o: SpecConn, t: SpecTls, dv: Seq<SpecTlsEvent>)
    requires
        events_out(o, t, dv),
        batch_out(c, o, dv, dv.len() as int),
    ensures
        qsg_out_open(c, t),
{
    reveal(events_out);
    reveal(batch_out);
    reveal(qsg_out_open);
    assert(dv.take(dv.len() as int) =~= dv);
}

/// A call's `Send`s come from the ClientHello phases alone, and no key comes while TLS stays there.
#[verifier::spinoff_prover]
proof fn lemma_called_sends(t0: SpecTls, l: Level, data: Seq<u8>, rand: Seq<u8>)
    ensures
        ({
            let (s2, r) = tls::server::spec_on_crypto(t0.cfg, t0.tp, t0.hs, l, data, rand);
            r matches Ok(dv) ==> {
                &&& spec_rank(s2.phase) <= spec_rank(t0.hs.phase)
                &&& has_send(dv) || spec_rank(s2.phase) > 1 ==> spec_rank(t0.hs.phase) > 1 && no_complete(dv, 0)
                &&& spec_rank(s2.phase) > 1 ==> forall|k: int| 0 <= k < dv.len() ==> !(#[trigger] dv[k] is Secrets)
            }
        }),
{
    hide(tls::server::spec_on_crypto);
    hide(no_complete);
    let (s2, r) = tls::server::spec_on_crypto(t0.cfg, t0.tp, t0.hs, l, data, rand);
    if let Ok(dv) = r {
        tls::server::theorem_event_discipline(t0.cfg, t0.tp, t0.hs, l, data, rand);
        tls::server::theorem_new_data_level(t0.cfg, t0.tp, t0.hs, l, data, rand);
        super::hello::lemma_hello_order(t0.cfg, t0.tp, t0.hs, l, data, rand);
        if has_send(dv) {
            let k = choose|k: int| 0 <= k < dv.len() && #[trigger] dv[k] is Send;
            assert(tls::server::spec_send_of(dv[k]) is Some);
        }
        if spec_rank(s2.phase) > 1 {
            assert forall|k: int| 0 <= k < dv.len() implies !(#[trigger] dv[k] is Secrets) by {
                assert(!(tls::server::spec_secrets_of(dv[k]) is Some));
            }
        }
    }
}

/// TLS called on `data`: its record gains the call's `Send`s, on a connection that has all of what went before.
#[verifier::spinoff_prover]
pub proof fn lemma_out_called(c: SpecConn, t0: SpecTls, l: Level, data: Seq<u8>, rand: Seq<u8>)
    requires
        qsg_out_open(c, t0),
        !(t0.wire.out is Alert),
    ensures
        qsg_out_ok(c, tls_next(t0, l, data, rand).wire),
        tls::server::spec_on_crypto(t0.cfg, t0.tp, t0.hs, l, data, rand).1 is Ok ==> !(tls_next(t0, l, data, rand).wire.out is Alert),
        tls::server::spec_on_crypto(t0.cfg, t0.tp, t0.hs, l, data, rand).1 matches Ok(dv) ==> events_out(
            c,
            tls_next(t0, l, data, rand),
            dv,
        ),
{
    hide(tls::server::spec_on_crypto);
    hide(no_complete);
    let (s2, r) = tls::server::spec_on_crypto(t0.cfg, t0.tp, t0.hs, l, data, rand);
    let t = tls_next(t0, l, data, rand);
    let w = wire_rx(t0.wire, l, data, rand);
    reveal(qsg_out_ok);
    reveal(qsg_out_open);
    reveal(events_out);
    if let Ok(dv) = r {
        lemma_wire_out(w, c.v_tls_out().key, dv);
        assert(tls_out_of(w, c.v_tls_out().key) == tls_out_of(t0.wire, c.v_tls_out().key));
        lemma_sent_prefix(c.v_tls_out(), dv, 0);
        lemma_called_sends(t0, l, data, rand);
    }
}

} // verus!

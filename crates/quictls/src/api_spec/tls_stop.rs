//! What TLS refuses closes the connection, exactly: the close TLS's step makes, as a function of the state and the CRYPTO bytes received
//! (`tls_stop`). `None` means it goes on, so each clause that names it is both the RFC's MUST (what breaks a rule closes
//! with that rule's code) and its converse (nothing else closes).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use super::qs_ensures::{allowed_qs_key_changes_err, allowed_qs_tp_err, v_past_received, v_report_code, v_tls_unconsumed};
use super::qs_view::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::glue::level_kind;
use quic::api_spec::conn_view::SpecConn;
#[allow(unused_imports)]
use quic::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]  // proof fns: erased in a plain build
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_client_scid_spec, lemma_unfold_v_hs_known_same, lemma_unfold_v_read_same};
#[allow(unused_imports)]
use quic::codes::{PROTOCOL_VIOLATION, TRANSPORT_PARAMETER_ERROR};
#[allow(unused_imports)]
use quic::payload::PacketKind;
#[allow(unused_imports)]
use tls::api_spec::SpecTls;
use tls::flight::{Level, SpecTlsEvent};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use tls::server::spec_on_crypto;
#[allow(unused_imports)]
use tls::server::SpecServerHs;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.3
//# When TLS
//# provides keys for a higher encryption level, if there is data from
//# a previous encryption level that TLS has not consumed, this MUST
//# be treated as a connection error of type PROTOCOL_VIOLATION.
// scope: When an endpoint receives a QUIC packet containing a CRYPTO frame from the network: the unread bytes came in such frames.
//= https://www.rfc-editor.org/rfc/rfc9000#section-7.4
//# An endpoint MUST treat receipt of a transport parameter with an
//# invalid value as a connection error of type
//# TRANSPORT_PARAMETER_ERROR.
/// The close TLS's events `ev` make on `s`: the keys are checked before any event is applied, so theirs comes first.
pub open spec fn batch_stop(s: SpecQuicServer, ev: Seq<SpecTlsEvent>) -> Option<u64> {
    if allowed_qs_key_changes_err(s, ev) {
        Some(PROTOCOL_VIOLATION)
    } else if exists|i: int|
        0 <= i < ev.len() && #[trigger] ev[i] is PeerParams && allowed_qs_tp_err(s.v_conn_spec(), ev[i]->PeerParams_0) {
        Some(TRANSPORT_PARAMETER_ERROR)
    } else {
        None
    }
}

/// `s` with TLS's handshake at `hs`.
pub open spec fn with_hs(s: SpecQuicServer, hs: SpecServerHs) -> SpecQuicServer {
    SpecQuicServer { tls: SpecTls { hs, ..s.tls }, ..s }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.8
//# A TLS alert is converted into a QUIC connection error.  The
//# AlertDescription value is added to 0x0100 to produce a QUIC error
//# code from the range reserved for CRYPTO_ERROR; see Section 20.1 of
//# [QUIC-TRANSPORT].
/// The close made by handing TLS the bytes `data` of level `l`, already counted in `s`: its alert's code, or that of
/// its events.
pub open spec fn bytes_stop(s: SpecQuicServer, l: Level, data: Seq<u8>, rt: Seq<u8>) -> Option<u64> {
    let step = spec_on_crypto(s.tls.cfg, s.tls.tp, s.tls.hs, l, data, rt);
    match step.1 {
        Err(e) => Some(v_report_code(e)),
        Ok(ev) => batch_stop(with_hs(s, step.0), ev),
    }
}

/// `s` with `n` more bytes of level `l` counted as handed to TLS.
pub open spec fn with_fed(s: SpecQuicServer, l: Level, n: nat) -> SpecQuicServer {
    match l {
        Level::Initial => SpecQuicServer { fed_i: (s.fed_i + n) as u64, ..s },
        Level::Handshake => SpecQuicServer { fed_h: (s.fed_h + n) as u64, ..s },
        Level::OneRtt => s,
    }
}

/// How many bytes of level `l` a feed of at most `max` hands TLS: the received stream from its read offset on.
pub open spec fn feed_len(s: SpecQuicServer, l: Level, max: nat) -> nat {
    v_crypto_read_len(s.v_conn_spec(), level_kind(l), max as u64)
}

/// The close a feed of at most `max` bytes of level `l` makes.
pub open spec fn feed_stop(s: SpecQuicServer, l: Level, max: nat, rt: Seq<u8>) -> Option<u64> {
    let n = feed_len(s, l, max);
    if n == 0 {
        None
    } else {
        bytes_stop(with_fed(s, l, n), l, v_crypto_read_bytes(s.v_conn_spec(), level_kind(l), n), rt)
    }
}

/// TLS's handshake after that feed.
pub open spec fn feed_hs(s: SpecQuicServer, l: Level, max: nat, rt: Seq<u8>) -> SpecServerHs {
    let n = feed_len(s, l, max);
    if n == 0 {
        s.tls.hs
    } else {
        spec_on_crypto(s.tls.cfg, s.tls.tp, s.tls.hs, l, v_crypto_read_bytes(s.v_conn_spec(), level_kind(l), n), rt).0
    }
}

/// A feed's outcome on an open connection: closed with `feed_stop`'s code, or open still (`ok`), and TLS's state.
pub open spec fn feed_exact(old: SpecQuicServer, new: SpecQuicServer, l: Level, max: nat, rt: Seq<u8>, ok: bool) -> bool {
    old.v_conn_spec().v_phase_spec() is Open ==> {
        &&& stopped(new.v_conn_spec(), feed_stop(old, l, max, rt))
        &&& ok == (feed_stop(old, l, max, rt) is None)
        &&& new.tls.hs == feed_hs(old, l, max, rt)
    }
}

/// The level TLS's step reads first: 1-RTT's once the handshake is complete, else the one TLS is at.
pub open spec fn first_level(s: SpecQuicServer, was: bool) -> Level {
    if was { Level::OneRtt } else { s.level }
}

/// The close of the first feed of TLS's step on `s`: 1-RTT's once the handshake is complete (`was`), else the one at
/// the level TLS reads.
pub open spec fn first_feed_stop(s: SpecQuicServer, was: bool, max: nat, rt: Seq<u8>) -> Option<u64> {
    if was {
        feed_stop(s, Level::OneRtt, max, rt)
    } else if s.level is OneRtt {
        None
    } else {
        feed_stop(s, s.level, max, rt)
    }
}

/// RFC 9001 §4.1.3's superseded Initial level: data past the end of what had arrived when TLS left it.
pub open spec fn initial_superseded(s: SpecQuicServer) -> bool {
    !(s.level is Initial) && s.v_conn_spec().v_crypto_end_spec(PacketKind::Initial) > s.init_end
}

/// The close TLS's step on `s` makes, from the superseded level's check and the first feed. A step at the Initial level
/// whose feed goes on feeds the Handshake level too (`second_feed_ok`).
pub open spec fn tls_stop(s: SpecQuicServer, max: nat, rt: Seq<u8>) -> Option<u64> {
    if initial_superseded(s) {
        Some(PROTOCOL_VIOLATION)
    } else {
        first_feed_stop(s, s.v_conn_spec().v_live(PacketKind::OneRtt), max, rt)
    }
}

/// `c` closed with `stop`'s code, a transport close with no reason text, when `stop` is one.
pub open spec fn stopped(c: SpecConn, stop: Option<u64>) -> bool {
    stop matches Some(code) ==> c.v_phase_spec() is Closing && c.v_close_spec() == Some((false, code, Seq::<u8>::empty()))
}

/// Non-vacuity witness (rule 5): TLS with nothing to read and no superseded data closes nothing; an alert closes with
/// its own code and an empty batch with none.
pub proof fn lemma_tls_stop_rejects(s: SpecQuicServer, l: Level, data: Seq<u8>, rt: Seq<u8>, max: nat, e: u64)
    ensures
        feed_len(s, l, max) == 0 ==> feed_stop(s, l, max, rt) is None,
        spec_on_crypto(s.tls.cfg, s.tls.tp, s.tls.hs, l, data, rt).1 == Err::<Seq<SpecTlsEvent>, u64>(e)
            ==> bytes_stop(s, l, data, rt) == Some(v_report_code(e)),
        batch_stop(s, Seq::empty()) is None,
{
}

/// `batch_stop` reads TLS's readers, the fed counts, the CRYPTO bytes received and the client's Source Connection ID.
pub proof fn lemma_batch_stop_same(a: SpecQuicServer, b: SpecQuicServer, ev: Seq<SpecTlsEvent>)
    requires
        a.tls.hs == b.tls.hs,
        a.fed_i == b.fed_i,
        a.fed_h == b.fed_h,
        a.v_conn_spec().v_read_same(b.v_conn_spec()),
    ensures
        batch_stop(a, ev) == batch_stop(b, ev),
{
    let (ca, cb) = (a.v_conn_spec(), b.v_conn_spec());
    lemma_unfold_v_read_same(ca, cb);
    lemma_unfold_v_hs_known_same(ca, cb);
    lemma_unfold_v_client_scid_spec(ca);
    lemma_unfold_v_client_scid_spec(cb);
    assert forall|k: PacketKind, end: nat| #[trigger] v_past_received(ca, k, end) == v_past_received(cb, k, end) by {
        if v_past_received(ca, k, end) {
            let p = choose|p: nat| p >= end && #[trigger] ca.v_crypto_received(k, p);
            assert(cb.v_crypto_received(k, p));
        }
        if v_past_received(cb, k, end) {
            let p = choose|p: nat| p >= end && #[trigger] cb.v_crypto_received(k, p);
            assert(ca.v_crypto_received(k, p));
        }
    }
    assert(v_tls_unconsumed(a, Level::Initial, PacketKind::Initial) == v_tls_unconsumed(b, Level::Initial, PacketKind::Initial));
    assert(v_tls_unconsumed(a, Level::Handshake, PacketKind::Handshake) == v_tls_unconsumed(b, Level::Handshake,
        PacketKind::Handshake));
    assert forall|i: int| 0 <= i < ev.len() && #[trigger] ev[i] is PeerParams implies allowed_qs_tp_err(
        ca, ev[i]->PeerParams_0) == allowed_qs_tp_err(cb, ev[i]->PeerParams_0) by {}
}

/// The exact close of handing TLS `data`, and TLS's state after it: `v0` as the read left it, `v` once the step is done.
#[verifier::opaque]
pub open spec fn tls_exact(v0: SpecQuicServer, v: SpecQuicServer, l: Level, data: Seq<u8>, rt: Seq<u8>, ok: bool) -> bool {
    &&& stopped(v.h3s.conn, bytes_stop(v0, l, data, rt))
    &&& ok == (bytes_stop(v0, l, data, rt) is None)
    &&& v.tls.hs == spec_on_crypto(v0.tls.cfg, v0.tls.tp, v0.tls.hs, l, data, rt).0
}

/// A read of at most `max` bytes of level `l`: `data` is what `feed_len` counts, and `w` counts it as handed over.
#[verifier::opaque]
pub open spec fn read_exact(v0: SpecQuicServer, w: SpecQuicServer, l: Level, max: nat, data: Seq<u8>) -> bool {
    &&& w == (SpecQuicServer { h3s: w.h3s, ..with_fed(v0, l, data.len()) })
    &&& w.v_conn_spec().v_read_same(v0.v_conn_spec())
    &&& data == v_crypto_read_bytes(v0.v_conn_spec(), level_kind(l), data.len())
    &&& v0.v_conn_spec().v_phase_spec() is Open ==> data.len() == feed_len(v0, l, max)
}

/// `bytes_stop` of the state after a read (`w`) is that of the state before it with the bytes counted (`f`).
proof fn lemma_bytes_stop_same(w: SpecQuicServer, f: SpecQuicServer, l: Level, data: Seq<u8>, rt: Seq<u8>)
    requires
        w.tls == f.tls,
        w.fed_i == f.fed_i,
        w.fed_h == f.fed_h,
        w.v_conn_spec().v_read_same(f.v_conn_spec()),
    ensures
        bytes_stop(w, l, data, rt) == bytes_stop(f, l, data, rt),
{
    let step = spec_on_crypto(f.tls.cfg, f.tls.tp, f.tls.hs, l, data, rt);
    if step.1 is Ok {
        lemma_batch_stop_same(with_hs(w, step.0), with_hs(f, step.0), step.1->Ok_0);
    }
}

/// The exact close of a feed that read `data` (`qs_ensures_feed`'s S4 clause).
pub proof fn lemma_feed_exact(v0: SpecQuicServer, w: SpecQuicServer, v: SpecQuicServer, l: Level, rt: Seq<u8>, max: nat,
    data: Seq<u8>, ok: bool)
    requires
        read_exact(v0, w, l, max, data),
        tls_exact(w, v, l, data, rt, ok),
        data.len() > 0,
    ensures
        feed_exact(v0, v, l, max, rt, ok),
{
    reveal(tls_exact);
    reveal(read_exact);
    lemma_bytes_stop_same(w, with_fed(v0, l, data.len()), l, data, rt);
}

} // verus!

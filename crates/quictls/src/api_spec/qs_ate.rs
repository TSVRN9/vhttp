//! TLS is handed what arrives (docs/master-theorem.md, E2): while a connection is open and holds no CRYPTO byte it could hand on, every
//! byte the log's packets carried in order, at each level, is one TLS read. Of the glue's invariant (`all_ate`, in `api::qs_inv`).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::qs_acts::*;
use super::qs_tls::*;
use super::qs_view::*;
use crate::glue::*;
#[cfg(verus_keep_ghost)]
use quic::reassembly::{lemma_contiguous_le, rfc_contiguous, rfc_received};
#[cfg(verus_keep_ghost)]
use quic::crypto_stream::MAX_CRYPTO_BUFFER;
use quic::payload::PacketKind;
use tls::api_spec::SpecTls;
use tls::flight::Level;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.3
//# When an endpoint receives a QUIC packet containing a CRYPTO frame
//# from the network, it proceeds as follows:
//
//= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.3
//# *  If the packet uses the current TLS receiving encryption level,
//#    sequence the data into the input flow as usual.
/// TLS read, at level `l`, every byte that arrived in order in the packets of `log`.
pub open spec fn ate(log: Seq<TlsCall>, l: Level) -> bool {
    rfc_contiguous(rfc_received(got_crypto(log, level_kind(l)))) <= read_of(log, l).len()
}

/// An open connection with no CRYPTO byte left to hand over handed over all there is.
#[verifier::opaque]
pub open spec fn all_ate(v: SpecQuicServer) -> bool {
    v.h3s.conn.v_phase_spec() is Open && !v.v_crypto_pending_spec() ==> forall|l: Level| #[trigger] ate(v.log, l)
}

/// How many bytes TLS's record has of level `l`.
pub open spec fn rx_len(t: SpecTls, l: Level) -> nat {
    match l {
        Level::Initial => t.wire.rx_i.len(),
        Level::Handshake => t.wire.rx_h.len(),
        Level::OneRtt => t.wire.rx_1.len(),
    }
}

/// The one level where bytes for TLS can wait.
pub open spec fn feeds_at(v: SpecQuicServer, l: Level) -> bool {
    if v.h3s.conn.v_live(PacketKind::OneRtt) {
        l is OneRtt
    } else if v.level is Initial {
        l is Initial
    } else {
        l is Handshake && !(v.level is OneRtt)
    }
}

/// Bytes of level `l` wait for TLS: it is the level read now, what arrived there in order and was not read is held, and it is no more
/// than a buffer.
pub open spec fn waits_at(v: SpecQuicServer, l: Level) -> bool {
    let (c, k) = (v.h3s.conn, level_kind(l));
    &&& feeds_at(v, l)
    &&& c.v_crypto_base_spec(k) == rx_len(v.tls, l)
    &&& rfc_contiguous(rfc_received(got_crypto(v.log, k))) <= c.v_crypto_contiguous_spec(k)
    &&& rx_len(v.tls, l) < c.v_crypto_contiguous_spec(k) <= rx_len(v.tls, l) + MAX_CRYPTO_BUFFER
}

/// TLS's record of level `l` is what the log says it read, and what it has not read waits.
pub open spec fn waits_ok(v: SpecQuicServer, l: Level) -> bool {
    &&& read_of(v.log, l).len() == rx_len(v.tls, l)
    &&& ate(v.log, l) || waits_at(v, l)
}

/// So at every level, while the connection is open: no alert ended its handshake.
#[verifier::opaque]
pub open spec fn all_waits(v: SpecQuicServer) -> bool {
    v.h3s.conn.v_phase_spec() is Open ==> !(v.tls.wire.out is Alert) && forall|l: Level| #[trigger] waits_ok(v, l)
}

/// With no packet logged there is no byte.
pub proof fn lemma_ate_born(v: SpecQuicServer, odcid: Seq<u8>)
    requires
        v.log == seq![TlsCall::Born { odcid }],
    ensures
        all_ate(v),
{
    reveal(all_ate);
    assert forall|l: Level| #[trigger] ate(v.log, l) by {
        reveal_with_fuel(got_crypto, 2);
        let m = rfc_received(got_crypto(v.log, level_kind(l)));
        assert(got_crypto(v.log, level_kind(l)) =~= Seq::empty());
        assert(!m.contains_key(0));
        lemma_contiguous_le(m, 0);
    }
}

/// Nor has TLS, at its start, read one.
pub proof fn lemma_waits_born(v: SpecQuicServer, odcid: Seq<u8>)
    requires
        v.log == seq![TlsCall::Born { odcid }],
        forall|l: Level| #[trigger] rx_len(v.tls, l) == 0,
        !(v.tls.wire.out is Alert),
    ensures
        all_waits(v),
{
    reveal(all_waits);
    assert forall|l: Level| #[trigger] waits_ok(v, l) by {
        reveal_with_fuel(got_crypto, 2);
        let m = rfc_received(got_crypto(v.log, level_kind(l)));
        assert(got_crypto(v.log, level_kind(l)) =~= Seq::empty());
        assert(!m.contains_key(0));
        lemma_contiguous_le(m, 0);
        reveal_with_fuel(read_of, 2);
        assert(rx_len(v.tls, l) == 0);
    }
}

/// What TLS says is queued to be sent: while the connection is open, the CRYPTO stream of each level it still has holds every message
/// TLS answered with there (docs/master-theorem.md, E2: `Duty::Crypto`). Of the glue's invariant (in `api::qs_inv`).
#[verifier::opaque]
pub open spec fn all_queued(v: SpecQuicServer) -> bool {
    let c = v.h3s.conn;
    c.v_phase_spec() is Open ==> forall|k: PacketKind|
        !(k is OneRtt) && c.v_live(k) ==> #[trigger] c.v_crypto_written_spec(k) == tls_sent(answers(v.log), k)
}

/// The datagram has an Initial packet with CRYPTO bytes: it may carry the ServerHello.
pub open spec fn carries_hello(d: quic::datagram::SpecOutDatagram) -> bool {
    exists|j: int, m: int|
        0 <= j < d.packets.len() && d.packets[j].kind is Initial && 0 <= m < d.packets[j].frames.len()
            && #[trigger] d.packets[j].frames[m] is Crypto
}

/// A datagram that may carry the ServerHello, sent once TLS had answered with its flight, went from a connection that
/// had written that flight: the Handshake keys had shown (docs/master-theorem.md, `hs_offered`).
#[verifier::opaque]
pub open spec fn flight_shown(old: SpecQuicServer, new: SpecQuicServer) -> bool {
    let (a, b) = (old.v_conn_spec().v_out_log(), new.v_conn_spec().v_out_log());
    a.len() < b.len() && carries_hello(b.last()) && tls_sent(answers(old.log), PacketKind::Handshake).len() > 0
        ==> quic::conn::keys_shown(old.h3s.conn)
}

/// A step that sends no datagram.
pub proof fn lemma_unsent_shown(old: SpecQuicServer, new: SpecQuicServer)
    requires
        new.v_conn_spec().v_out_log() == old.v_conn_spec().v_out_log(),
    ensures
        flight_shown(old, new),
{
    reveal(flight_shown);
}

pub proof fn lemma_all_queued(v: SpecQuicServer)
    requires
        told(v),
    ensures
        all_queued(v),
{
    reveal(all_queued);
    reveal(wrote_ok);
    let evs = answers(v.log);
    assert(evs.take(evs.len() as int) =~= evs);
}

/// A connection that lives at no handshake level.
pub proof fn lemma_queued_past(v: SpecQuicServer)
    requires
        v.h3s.conn.v_phase_spec() is Open ==> !v.h3s.conn.v_live(PacketKind::Initial) && !v.h3s.conn.v_live(PacketKind::Handshake),
    ensures
        all_queued(v),
{
    reveal(all_queued);
}

} // verus!

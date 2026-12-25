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
use quic::payload::PacketKind;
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

/// What TLS says is queued to be sent: while the connection is open, the CRYPTO stream of each level it still has holds every message
/// TLS answered with there (docs/master-theorem.md, E2: `Duty::Crypto`). Of the glue's invariant (in `api::qs_inv`).
#[verifier::opaque]
pub open spec fn all_queued(v: SpecQuicServer) -> bool {
    let c = v.h3s.conn;
    c.v_phase_spec() is Open ==> forall|k: PacketKind|
        !(k is OneRtt) && c.v_live(k) ==> #[trigger] c.v_crypto_written_spec(k) == tls_sent(answers(v.log), k)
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

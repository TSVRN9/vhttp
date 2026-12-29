//! What a datagram sent says of the packet number spaces it is not of: each that is in use, by the connection's log, can number and
//! seal a packet more (RFC 9001 §6.6, RFC 9000 §12.3, §17.1). A connection of which one cannot sends nothing at all, no close either.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::qs_acts::*;
use super::qs_kp::*;
use super::qs_link::*;
use super::qs_tls::*;
use super::qs_view::*;
use crate::glue::*;
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d_pipe::pn_inv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p9c::nums_left;
use quic::payload::PacketKind;
use tls::flight::SpecTlsEvent;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9
//# After QUIC has completed a move to a new encryption level, packet
//# protection keys for previous encryption levels can be discarded.
/// Space `k` is behind the connection: its keys are discarded by the log, or TLS answered that the handshake was complete, which
/// discarded those of Initial and Handshake for good, also of a connection TLS failed since.
pub open spec fn behind(v: SpecQuicServer, k: PacketKind) -> bool {
    gone(v.tls.cfg, v.tls.tp, v.log, k) || !(k is OneRtt) && tls_fold(v.tls.cfg, v.tls.tp, v.log).1.contains(SpecTlsEvent::Complete)
}

/// Each space not behind the connection can number a packet more, and its numbers are those of the packets logged.
#[verifier::opaque]
pub open spec fn nums_told(v: SpecQuicServer) -> bool {
    &&& pn_inv(v.h3s.conn)
    &&& forall|k: PacketKind| #[trigger] v.h3s.conn.v_no_pn(k) ==> behind(v, k)
}

/// A space no longer live, of a connection that may still send, is behind it.
#[verifier::spinoff_prover]
pub proof fn lemma_behind(v: SpecQuicServer, k: PacketKind)
    requires
        conn_inv(v.h3s.conn),
        taken_same(v.h3s.conn, v.log),
        done_told(v.h3s.conn, answers(v.log)),
        ran_ok(v.log, v.tls),
        v.h3s.conn.v_phase_spec() is Open || v.h3s.conn.v_phase_spec() is Closing,
        !v.h3s.conn.v_live(k),
        !(k is OneRtt),
    ensures
        behind(v, k),
{
    hide(done_at);
    hide(tls_fold);
    let c = v.h3s.conn;
    super::qs_keyed::lemma_live3(c);
    lemma_unfold_v_phase_spec(c);
    if c.live.complete {
        reveal(done_told);
        reveal(ran_ok);
    } else {
        assert(quic::api_spec::crypto_log::spaces_kept(c));
        assert(c.v_live(PacketKind::Handshake));
        reveal(taken_same);
        assert(k is Initial);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9
//# After QUIC has completed a move to a new encryption level, packet
//# protection keys for previous encryption levels can be discarded.
/// The other way, of an open connection: a space in use is not behind it.
pub open spec fn live_ahead(v: SpecQuicServer) -> bool {
    v.h3s.conn.v_phase_spec() is Open ==> forall|k: PacketKind| !(k is OneRtt) && #[trigger] v.h3s.conn.v_live(k) ==> !behind(v, k)
}

#[verifier::spinoff_prover]
pub proof fn lemma_live_ahead(v: SpecQuicServer)
    requires
        crate::api::qs_inv(v),
        conn_inv(v.h3s.conn),
        ran_ok(v.log, v.tls),
    ensures
        live_ahead(v),
{
    hide(done_at);
    hide(tls_fold);
    let c = v.h3s.conn;
    if c.v_phase_spec() is Open {
        assert forall|k: PacketKind| !(k is OneRtt) && #[trigger] c.v_live(k) implies !behind(v, k) by {
            super::qs_keyed::lemma_live3(c);
            assert(c.v_live(PacketKind::OneRtt) ==> !c.v_live(k));
            assert(!c.v_live(PacketKind::OneRtt));
            assert(!tls_fold(v.tls.cfg, v.tls.tp, v.log).1.contains(SpecTlsEvent::Complete)) by {
                reveal(ran_ok);
                reveal(done_stays);
            }
            if k is Initial {
                reveal(taken_same);
                assert(!gone(v.tls.cfg, v.tls.tp, v.log, k));
            } else {
                assert(!(v.tls.hs.phase is Complete));
                assert(!done_at(v.tls.cfg, v.tls.tp, v.log)) by {
                    reveal(ran_ok);
                    reveal(done_at);
                }
            }
        }
    }
}

/// `nums_told` of a connection a datagram left: `m` is it after the close that an AEAD limit made it begin first, if any.
pub proof fn lemma_nums_told(v: SpecQuicServer, m: SpecConn)
    requires
        conn_inv(v.h3s.conn),
        taken_same(v.h3s.conn, v.log),
        done_told(v.h3s.conn, answers(v.log)),
        ran_ok(v.log, v.tls),
        v.h3s.conn.v_phase_spec() is Open || v.h3s.conn.v_phase_spec() is Closing,
        nums_left(m),
        m.spaces == v.h3s.conn.spaces,
        m.live == v.h3s.conn.live,
    ensures
        nums_told(v),
{
    hide(done_at);
    let c = v.h3s.conn;
    reveal(nums_told);
    assert forall|k: PacketKind| #[trigger] c.v_no_pn(k) implies behind(v, k) by {
        reveal(quic::api_spec::conn_view::SpecConn::v_no_pn);
        lemma_unfold_v_sent(c, k);
        lemma_unfold_v_sent(m, k);
        lemma_unfold_v_live(c, k);
        lemma_unfold_v_live(m, k);
        assert(m.v_no_pn(k));
        lemma_behind(v, k);
    }
}

/// A connection with an Initial key that sealed all it may, no Handshake packet taken and no handshake complete, is refused.
pub proof fn lemma_nums_told_rejects(v: SpecQuicServer)
    requires
        v.h3s.conn.v_no_pn(PacketKind::OneRtt),
    ensures
        !nums_told(v),
{
    reveal(nums_told);
}

} // verus!

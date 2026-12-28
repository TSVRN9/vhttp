//! What a datagram sent says of the packet number spaces it is not of: each that is in use, by the connection's log, can number and
//! seal a packet more (RFC 9001 §6.6, RFC 9000 §12.3, §17.1). A connection of which one cannot sends nothing at all, no close either.
//! The largest number acknowledged, past which §17.1 lets a number run no further than four bytes tell, is the one the log's packets name.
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
use quic::ack::SpecAck;
use quic::datagram::SpecPlain;
use quic::frame::SpecFrame;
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

/// An ACK frame of a packet of `ps`, of space `k`, has the Largest Acknowledged `n`.
pub open spec fn largest_in(ps: Seq<SpecPlain>, k: PacketKind, n: u64) -> bool {
    exists|j: int, a: SpecAck| 0 <= j < ps.len() && ps[j].kind == k && #[trigger] ps[j].frames.contains(SpecFrame::Ack(a)) && a.largest == n
}

/// The largest number acknowledged in space `k` is one that the packets logged name, and while the connection is open they name no larger
/// one. (One no longer open need not read a frame it receives, RFC 9000 §10.2.1.)
pub open spec fn largest_got(v: SpecQuicServer, k: PacketKind) -> bool {
    let top = v.h3s.conn.v_sent(k).largest_acked_spec();
    &&& top matches Some(n) ==> largest_in(got_pkts(v.log), k, n)
    &&& v.h3s.conn.v_phase_spec() is Open ==> forall|n: u64| #[trigger] largest_in(got_pkts(v.log), k, n) ==> (top matches Some(y) && n <= y)
}

/// Each space not behind the connection can number a packet more, and its numbers are those of the packets logged.
#[verifier::opaque]
pub open spec fn nums_told(v: SpecQuicServer) -> bool {
    &&& pn_inv(v.h3s.conn)
    &&& forall|k: PacketKind| #[trigger] largest_got(v, k)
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

proof fn lemma_largest_got(v: SpecQuicServer, k: PacketKind)
    requires
        conn_inv(v.h3s.conn),
        taken_same(v.h3s.conn, v.log),
    ensures
        largest_got(v, k),
{
    let c = v.h3s.conn;
    quic::api_spec::ld_acked::theorem_largest_told_rfc9000_17_1(c, k);
    let ps = got_pkts(v.log);
    assert(rx_pkts(c) == ps) by {
        reveal(taken_same);
    }
    assert(forall|j: int| 0 <= j < ps.len() ==> #[trigger] ps[j] == c.rx_log[j].p);
    if let Some(n) = c.v_sent(k).largest_acked_spec() {
        let j = choose|j: int| 0 <= j < c.rx_log.len() && quic::api_spec::ld_told::names(#[trigger] c.rx_log[j], k, n);
        let a = choose|a: SpecAck| #[trigger] c.rx_log[j].p.frames.contains(SpecFrame::Ack(a)) && a.largest == n;
        assert(ps[j].frames.contains(SpecFrame::Ack(a)));
    }
    if c.v_phase_spec() is Open {
        assert forall|n: u64| #[trigger] largest_in(ps, k, n) implies (c.v_sent(k).largest_acked_spec() matches Some(y) && n <= y) by {
            let (j, a) = choose|j: int, a: SpecAck| 0 <= j < ps.len() && ps[j].kind == k && #[trigger] ps[j].frames.contains(SpecFrame::Ack(a))
                && a.largest == n;
            assert(c.rx_log[j].p.frames.contains(SpecFrame::Ack(a)));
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
    assert forall|k: PacketKind| #[trigger] largest_got(v, k) by {
        lemma_largest_got(v, k);
    }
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

/// An open connection that passed over an ACK frame of its log.
pub proof fn lemma_largest_got_rejects(v: SpecQuicServer, k: PacketKind, n: u64)
    requires
        v.h3s.conn.v_phase_spec() is Open,
        largest_in(got_pkts(v.log), k, n),
        v.h3s.conn.v_sent(k).largest_acked_spec() is None,
    ensures
        !nums_told(v),
{
    reveal(nums_told);
    assert(!largest_got(v, k));
}

} // verus!

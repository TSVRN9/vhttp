//! What the ACK and RETIRE_CONNECTION_ID frames of a datagram rest on (RFC 9000 §13.1, §19.16), over the log of what the connection took:
//! quic's `conn_acks_told`, which reads the connection's own record of packets, in the terms of the log. The delay of a 1-RTT ACK is not
//! here: the log does not say when a packet came.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_acts::got_pkts;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_kp::{qs_aead_close, qs_tx_kp, qs_updated};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_link::rx_pkts;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_step::transmit_step;
use crate::api_spec::qs_view::SpecQuicServer;
use crate::glue::*;
#[cfg(verus_keep_ghost)]
use quic::ack::ack_contains;
#[cfg(verus_keep_ghost)]
use quic::api_spec::acks::{conn_acks_told, frame_told, retire_told, retires, rx_has};
use quic::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::conn_step_poll_transmit;
use quic::datagram::{PathId, SpecOutDatagram, SpecPlain};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;

verus! {

/// Packet `n` of space `k` is among `ps`.
pub open spec fn pkt_in(ps: Seq<SpecPlain>, k: PacketKind, n: u64) -> bool {
    exists|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).kind == k && ps[j].pn == n
}

/// A frame of `ps` gave the connection ID `q`, or told us to retire it.
pub open spec fn retire_in(ps: Seq<SpecPlain>, q: u64) -> bool {
    exists|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() && retires(#[trigger] ps[j].frames[i], q)
}

/// Frame `f` of a packet of space `k`, sent once the packets `ps` had been taken, says only what they do.
pub open spec fn pkts_told(ps: Seq<SpecPlain>, k: PacketKind, f: SpecFrame) -> bool {
    match f {
        SpecFrame::Ack(a) => {
            &&& forall|n: u64| #[trigger] ack_contains(a, n) ==> pkt_in(ps, k, n)
            &&& k is OneRtt || a.delay == 0
            &&& a.ecn is None
        },
        SpecFrame::RetireConnectionId(q) => q == 0 || retire_in(ps, q),
        _ => true,
    }
}

/// Each frame of the datagram `d` is told so by the packets of the log.
#[verifier::opaque]
pub open spec fn dgram_told(log: Seq<TlsCall>, d: SpecOutDatagram) -> bool {
    forall|x: int, y: int| 0 <= x < d.packets.len() && 0 <= y < d.packets[x].frames.len() ==> pkts_told(got_pkts(log), d.packets[x].kind, #[trigger] d.packets[x].frames[y])
}

proof fn lemma_frame_pkts(l: Seq<RxPkt>, k: PacketKind, f: SpecFrame, at: u64, exp: u64)
    requires
        frame_told(l, k, f, at, exp),
    ensures
        pkts_told(l.map_values(|x: RxPkt| x.p), k, f),
{
    let ps = l.map_values(|x: RxPkt| x.p);
    match f {
        SpecFrame::Ack(a) => {
            assert forall|n: u64| #[trigger] ack_contains(a, n) implies pkt_in(ps, k, n) by {
                assert(rx_has(l, k, n));
                let j = choose|j: int| 0 <= j < l.len() && (#[trigger] l[j]).p.kind == k && l[j].p.pn == n;
                assert(ps[j] == l[j].p);
            }
        },
        SpecFrame::RetireConnectionId(q) => {
            if q != 0 {
                let (j, i) = choose|j: int, i: int| 0 <= j < l.len() && 0 <= i < l[j].p.frames.len() && retires(#[trigger] l[j].p.frames[i], q);
                assert(ps[j].frames[i] == l[j].p.frames[i]);
            }
        },
        _ => {},
    }
}

proof fn lemma_poll_told(c: SpecConn, now: u64, n: SpecConn, d: SpecOutDatagram, log: Seq<TlsCall>)
    requires
        conn_step_poll_transmit(c, n, now, Some(d)),
        rx_pkts(n) == got_pkts(log),
    ensures
        dgram_told(log, d),
{
    reveal(conn_acks_told);
    reveal(dgram_told);
    assert forall|x: int, y: int| 0 <= x < d.packets.len() && 0 <= y < d.packets[x].frames.len() implies pkts_told(
        got_pkts(log),
        d.packets[x].kind,
        #[trigger] d.packets[x].frames[y],
    ) by {
        lemma_frame_pkts(c.rx_log, d.packets[x].kind, d.packets[x].frames[y], n.v_now_spec(), c.hs.local_tp@.ack_delay_exponent);
    }
}

/// The datagram a transmit sent acknowledges and retires only what the packets of the log have.
#[verifier::spinoff_prover]
pub proof fn lemma_transmit_told(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: PathId, out: Seq<u8>)
    requires
        transmit_step(old, now, new, Some(p), out),
    ensures
        dgram_told(new.log, new.h3s.conn.v_out_log().last()),
{
    reveal(transmit_step);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(qs_updated(old, now, true), m, now) && qs_tx_kp(m, now, new, Some(p), out);
    reveal(qs_tx_kp);
    reveal(quic::api_spec::h3s_compose::h3s_step_transmit);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] quic::api_spec::h3s_compose::h3s_step_transmit(m.h3s, new.h3s, now, dg) && dg is Some;
    lemma_poll_told(m.h3s.conn, now, new.h3s.conn, dg->0, new.log);
}

/// An ACK of a packet the log did not take is refused.
pub proof fn lemma_dgram_told_rejects(log: Seq<TlsCall>, d: SpecOutDatagram, x: int, y: int, n: u64)
    requires
        0 <= x < d.packets.len(),
        0 <= y < d.packets[x].frames.len(),
        d.packets[x].frames[y] matches SpecFrame::Ack(a) && ack_contains(a, n),
        !pkt_in(got_pkts(log), d.packets[x].kind, n),
    ensures
        !dgram_told(log, d),
{
    reveal(dgram_told);
}

} // verus!

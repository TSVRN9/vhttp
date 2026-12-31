//! dq-aead-limit-hs: RFC 9001 §5.3, §6.6. The Initial and the Handshake key cannot be updated, so no more than 2^23 packets
//! are sealed under either. The proof is `hs_sealed_ok` in `conn_inv` (conn/log.rs); this is the state at the limit, run.
mod common;

use common::*;
use quic::codes::AEAD_CONF_LIMIT;
use quic::conn::*;
use quic::frame::Frame;
use quic::datagram::*;
use quic::lifecycle::Phase;
use quic::payload::PacketKind;
use vstd::prelude::Tracked;

fn at(kind: PacketKind, next: u64) -> Connection {
    let first = || PlainPacket {
        kind: PacketKind::Initial, dcid: S1.to_vec(), scid: C1.to_vec(), token: vec![], pn: 0,
        frames: vec![Frame::Crypto { offset: 0, data: vec![1; 100] }],
    };
    let mut c = Connection::accept_b(&first(), 1200, 0, 0, &rnd(1), &ltp(), Tracked::assume_new()).unwrap();
    c.on_datagram_b(0, 1200, vec![first()], None, 0, &rnd(1), true, Tracked::assume_new());
    c.crypto_write_b(kind, &[7; 90], Tracked::assume_new());
    c.skip_pns_for_test(kind, next);
    c
}

#[test]
fn the_last_packet_goes_and_the_next_closes() {
    for kind in [PacketKind::Initial, PacketKind::Handshake] {
        let mut c = at(kind, AEAD_CONF_LIMIT - 1);
        let mut last = None;
        while let Some(d) = c.poll_transmit_b(0, Tracked::assume_new()) {
            last = d.packets.iter().filter(|p| p.kind == kind).map(|p| p.pn).max().or(last);
        }
        assert_eq!(last, Some(AEAD_CONF_LIMIT - 1));
        assert_eq!(c.phase(), Phase::Closed, "{kind:?}");
    }
}

#[test]
fn nothing_goes_at_the_limit() {
    let mut c = at(PacketKind::Handshake, AEAD_CONF_LIMIT);
    assert!(c.poll_transmit_b(0, Tracked::assume_new()).is_none());
    assert_eq!(c.phase(), Phase::Closed);
}

/// RFC 9000 §12.3: no CONNECTION_CLOSE frame either (docs/rca/2026-12-25-close-from-a-spent-connection.md). The connection keeps its
/// closing period all the same (§10.2; docs/rca/2026-12-29-closing-forgotten-for-numbers.md).
#[test]
fn a_closing_connection_at_the_limit_is_silent() {
    for kind in [PacketKind::Initial, PacketKind::Handshake] {
        let mut c = at(kind, AEAD_CONF_LIMIT);
        c.close(0, false, &[], 0, Tracked::assume_new());
        assert_eq!(c.phase(), Phase::Closing);
        assert!(c.poll_transmit_b(0, Tracked::assume_new()).is_none());
        assert_eq!(c.phase(), Phase::Closing, "{kind:?}");
        let end = c.next_timeout().unwrap();
        c.on_timeout_b(end, &rnd(3), true, Tracked::assume_new());
        assert_eq!(c.phase(), Phase::Closed, "{kind:?}");
    }
}

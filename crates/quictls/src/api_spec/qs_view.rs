//! `SpecQuicServer`: one QUIC+TLS+HTTP/3 connection's view (today's `quictls::server::QuicServer`, `QuicServerApi`'s
//! planned `QuicServerG<C, T, H, S>`, design §9.3). It holds the h3-over-QUIC glue's view (connection and h3, which
//! `QuicServerG` reaches only through `S: H3ServerApi`), the handshake's view, and the glue's own fields: key slots,
//! TLS's receive level, `init_end`, the bytes fed per level, the connection when TLS left Initial, the stashed
//! datagram (D13), and the ghost TLS call log. The accessors below have `QuicServer`'s names and bodies over these
//! fields, so its ensures read the same over the view.
use vstd::prelude::*;

use crate::glue::TlsCall;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::glue::{level_rank, rx_bound};
use quic::aead::{SpecKeyPair, MAX_UDP_PAYLOAD};
use quic::api_spec::p4d::SpecKeyPhase;
use quic::api_spec::conn_view::SpecConn;
#[allow(unused_imports)]
use quic::api_spec::conn_vocab::*;
use quic::api_spec::h3s_view::SpecH3Server;
#[cfg(verus_keep_ghost)]
use quic::conn::{rand_cids, v_rec_backlog, v_rec_measure};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_paths::{conn_paths, conn_paths_kept};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_rx::{conn_rx_run, conn_turned};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_on::conn_on;
#[cfg(verus_keep_ghost)]
use h3::api::{h3_droppable, h3_load};
#[cfg(verus_keep_ghost)]
use h3::limits::{H3_MAX_PEER_STREAMS, H3_MAX_PEER_UNI};
use quic::datagram::PathId;
use quic::payload::PacketKind;
use tls::api_spec::SpecTls;
use tls::flight::Level;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use tls::rfc8446::rfc_levels_read;
use tls::rfc8446::{SpecHsOut, SpecHsWire};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::tp::{rfc_transport_params, SpecTp};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::crypto_log::log_crypto;
use quic::api_spec::crypto_log::SpecTlsOut;

verus! {

/// HTTP/3 has started on an open connection whose handshake is complete: a client that allows it too few streams is refused then. And once
/// started it has been told all that the streams have for it; before, TLS has not ended.
#[verifier::opaque]
pub open spec fn h3_on(v: SpecQuicServer) -> bool {
    v.h3s.conn.v_phase_spec() is Open ==> {
        &&& v.h3s.conn.v_live(quic::payload::PacketKind::OneRtt) ==> v.h3s.started
        &&& v.h3s.started ==> v.h3s.conn.streams.events.len() == 0
        &&& !v.h3s.started ==> !(v.tls.hs.phase is Complete) && !(v.tls.hs.phase is Failed)
    }
}

pub struct SpecQuicServer {
    pub h3s: SpecH3Server,
    pub tls: SpecTls,
    pub keys: Seq<Option<SpecKeyPair>>,
    pub level: Level,
    pub init_end: u64,
    pub fed_i: u64,
    pub fed_h: u64,
    pub init_rx: SpecConn,
    pub stash: Option<(Seq<u8>, PathId)>,
    pub log: Seq<TlsCall>,
    /// P4D-IF3: the 1-RTT key phase (RFC 9001 §6), installed with `keys[2]`, which stays the installed pair.
    pub kp: Option<SpecKeyPhase>,
    /// The secrets (client's, server's) of `kp.next`'s phase, from which the phase after it is derived (§6.1).
    pub sec: Option<(Seq<u8>, Seq<u8>)>,
    /// The received packets that failed authentication outside the key phase's count (long headers, and 1-RTT before
    /// it exists): RFC 9001 §6.6 counts every key (`p4d_pipe::rx_failed`).
    pub failed_lh: nat,
}

/// `quictls::server::Rand`'s view: `conn` for the pipeline, `refeed` for the refeed, `complete` for
/// `on_handshake_complete`, `tls` for `on_crypto`.
pub struct SpecRand {
    pub conn: Seq<u8>,
    pub refeed: Seq<u8>,
    pub complete: Seq<u8>,
    pub tls: Seq<u8>,
}

/// N9 (SCT-R10): the CIDs a call given `r` may issue: the four ranges of each of the connection's draws.
pub open spec fn qs_rand_cids(r: SpecRand) -> Seq<Seq<u8>> {
    rand_cids(r.conn) + rand_cids(r.refeed) + rand_cids(r.complete)
}

impl SpecQuicServer {
    pub open spec fn v_conn_spec(&self) -> SpecConn {
        self.h3s.conn
    }

    pub open spec fn v_keys_spec(&self) -> Seq<Option<SpecKeyPair>> {
        self.keys
    }

    pub open spec fn v_tls_log(&self) -> Seq<TlsCall> {
        self.log
    }

    pub open spec fn v_level_spec(&self) -> Level {
        self.level
    }

    /// Before completion, a connection that is no longer open holds no 1-RTT key (RFC 8446 §6).
    pub open spec fn v_one_rtt_forgotten(&self) -> bool {
        !self.h3s.conn.v_live(PacketKind::OneRtt) && !(self.h3s.conn.v_phase_spec() is Open) ==> self.keys[2] is None
    }

    /// D13's backlog: unread CRYPTO bytes at a level TLS expects while open, a stream with bytes or its FIN left to
    /// deliver while open, a non-empty teardown slot, or h3 still tracking a stream once the connection has left Open
    /// (ruling QSG-R3: h3's tables drain through `H3ServerApi::drain_h3`).
    pub open spec fn v_has_backlog_spec(&self) -> bool {
        let c = self.h3s.conn;
        ||| c.v_phase_spec() is Open && self.v_crypto_pending_spec()
        ||| c.v_phase_spec() is Open && c.v_stream_backlog()
        ||| c.v_td_pending()
        ||| v_rec_backlog(c)
        ||| !(c.v_phase_spec() is Open) && !h3_droppable(self.h3s.h3)
    }

    /// h3's part of the measure (ruling QSG-R3): its whole stream credit until the connection has left Open and h3 is
    /// closed, then the streams it still tracks, one fewer per `drain_h3`.
    pub open spec fn v_h3_measure(&self) -> nat {
        if self.h3s.conn.v_phase_spec() is Open || !self.h3s.h3.closed {
            (H3_MAX_PEER_STREAMS + H3_MAX_PEER_UNI) as nat
        } else {
            h3_load(self.h3s.h3)
        }
    }

    /// Unread CRYPTO bytes at a level at or above TLS's.
    pub open spec fn v_crypto_pending_spec(&self) -> bool {
        let c = self.h3s.conn;
        ||| level_rank(self.level) == 0 && c.v_crypto_contiguous_spec(PacketKind::Initial) > c.v_crypto_base_spec(
            PacketKind::Initial,
        )
        ||| level_rank(self.level) <= 1 && c.v_crypto_contiguous_spec(PacketKind::Handshake) > c.v_crypto_base_spec(
            PacketKind::Handshake,
        )
        ||| c.v_crypto_contiguous_spec(PacketKind::OneRtt) > c.v_crypto_base_spec(PacketKind::OneRtt)
    }

    /// `pump_backlog`'s progress measure (D13).
    pub open spec fn v_backlog_measure(&self) -> nat {
        self.h3s.conn.v_crypto_backlog() + self.h3s.conn.v_rx_measure() + v_rec_measure(self.h3s.conn) + (if self.h3s.conn.v_phase_spec() is Open {
            1nat
        } else {
            0nat
        }) + (if self.stash is Some {
            (2 * (MAX_UDP_PAYLOAD + 1) + rx_bound()) as nat
        } else {
            0nat
        }) + self.v_h3_measure()
    }

    pub open spec fn v_pending_unread(&self) -> nat {
        let c = self.h3s.conn;
        let ui = c.v_crypto_contiguous_spec(PacketKind::Initial) - c.v_crypto_base_spec(PacketKind::Initial);
        let uh = c.v_crypto_contiguous_spec(PacketKind::Handshake) - c.v_crypto_base_spec(PacketKind::Handshake);
        let u1 = c.v_crypto_contiguous_spec(PacketKind::OneRtt) - c.v_crypto_base_spec(PacketKind::OneRtt);
        if level_rank(self.level) == 0 && ui > 0 {
            ui as nat
        } else if level_rank(self.level) <= 1 && uh > 0 {
            uh as nat
        } else {
            if u1 > 0 { u1 as nat } else { 0 }
        }
    }

    /// The CRYPTO bytes of level `l` handed to TLS so far.
    pub open spec fn v_fed_spec(&self, l: Level) -> nat {
        match l {
            Level::Initial => self.fed_i as nat,
            Level::Handshake => self.fed_h as nat,
            Level::OneRtt => 0,
        }
    }
}

/// `o` with its connection moved to `n`'s: a frame that says h3 and the glue's queue and history stayed.
pub open spec fn h3s_moved(o: SpecH3Server, n: SpecH3Server) -> SpecH3Server {
    SpecH3Server { conn: n.conn, ..o }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.2
//# The server MUST send a HANDSHAKE_DONE
//# frame as soon as the handshake is complete.
/// From `o`: 1-RTT is live only because it was, HANDSHAKE_DONE's state untouched, or HANDSHAKE_DONE is owed.
pub open spec fn v_done_step(c: SpecConn, o: SpecConn) -> bool {
    c.v_live(PacketKind::OneRtt) ==> (o.v_live(PacketKind::OneRtt) && c.v_done_state() == o.v_done_state()) || c.v_done_state() is Pending
}

/// quictls's `fed_kept`, over the view.
pub open spec fn v_fed_kept(c: SpecConn, o: SpecConn) -> bool {
    &&& c.v_phase_spec() is Open ==> o.v_phase_spec() is Open && v_drained_kept(c, o)
    &&& c.v_rx_measure() <= o.v_rx_measure()
    &&& o.v_live(PacketKind::OneRtt) ==> c.v_live(PacketKind::OneRtt)
    // Discarded keys do not come back (RFC 9001 §4.9.1).
    &&& c.v_live(PacketKind::Initial) ==> o.v_live(PacketKind::Initial)
    &&& forall|k: PacketKind| #[trigger] c.v_crypto_held(k) <= o.v_crypto_held(k)
    &&& forall|k: PacketKind| #[trigger] c.v_crypto_load(k) <= o.v_crypto_load(k)
    &&& c.v_crypto_backlog() <= o.v_crypto_backlog()
    // No CRYPTO frame arrives in the glue's own steps (RFC 9000 §19.6): only the pipeline's.
    &&& c.v_frames_same(o)
    &&& c.v_pns_keyed(o)
    &&& c.rx_log == o.rx_log
    // Nor the client's connection IDs (`rx_followed`).
    &&& quic::api_spec::conn_paths::ids_stand(c.cids.peer_cids, o.cids.peer_cids) && c.hs.hs_path == o.hs.hs_path
    // RFC 9000 §12.3: what keeps a closing connection that can number nothing unable to
    &&& quic::api_spec::numbered::shut_kept(o, c)
    // No CRYPTO byte arrives in them.
    &&& forall|p: nat| #[trigger] c.v_crypto_received(PacketKind::Initial, p) ==> o.v_crypto_received(PacketKind::Initial, p)
    &&& forall|p: nat| #[trigger] c.v_crypto_received(PacketKind::Handshake, p) ==> o.v_crypto_received(PacketKind::Handshake, p)
    // Recovery's weight does not rise (QSG-R10: `pump_backlog`'s measure, D13).
    &&& v_rec_measure(c) <= v_rec_measure(o)
    // The TLS glue's steps queue no stream event: `receive`'s pump is bounded by what the pipeline queued (QSG-R8).
    &&& c.streams.events == o.streams.events
    // N7 (COORD-R3): nor move a path in or out.
    &&& conn_paths_kept(o, c)
    // RFC 9000 §9.3: only a packet moves the connection to another path, or gives one an ID.
    &&& c.paths.paths == o.paths.paths
    // RFC 9001 §4.1.2: the call that completes the handshake owes HANDSHAKE_DONE.
    &&& v_done_step(c, o)
    // Master clause A1: no frame received, and what was read of each stream is still read (qsg/reads.rs).
    &&& conn_rx_run(o, c, Seq::empty())
    // E6: what waits to be read is no further from it.
    &&& conn_turned(o, c)
    // RFC 9002, RFC 9000 §8: the histories of loss recovery and of the paths go on, and nothing is sent.
    &&& conn_on(o, c)
    // No packet is found acknowledged or lost: only an ACK frame of a packet processed does that, or the timer.
    &&& quic::api_spec::ld_frames::ld_shed(o.ld, c.ld)
    // RFC 9000 §8.1: nor is anything received.
    &&& quic::api_spec::conn_fed::conn_fed(o, c, None, 0)
    // The clock stays while the connection is open.
    &&& c.v_phase_spec() is Open ==> c.now == o.now
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-5.7
//# Endpoints in either role MUST NOT decrypt 1-RTT packets from
//# their peer prior to completing the handshake.
/// While the connection is open, its 1-RTT space is live (1-RTT packets are opened and processed) exactly when TLS's
/// handshake is complete.
pub open spec fn qs_complete_ok(v: SpecQuicServer) -> bool {
    &&& v.h3s.conn.v_phase_spec() is Open ==> (v.h3s.conn.v_live(PacketKind::OneRtt) <==> v.tls.hs.phase is Complete)
    // also of a connection closed: its close goes out under the 1-RTT keys
    &&& v.tls.hs.phase is Complete ==> v.h3s.conn.v_live(PacketKind::OneRtt)
    // 1-RTT keys go with a handshake that TLS completed, whatever became of TLS since: a client that has them showed its Finished
    &&& v.h3s.conn.v_live(PacketKind::OneRtt) ==> v.tls.hs.phase is Complete || v.tls.hs.phase is Failed
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.2
//# An endpoint MUST discard its Handshake keys when the TLS handshake is
//# confirmed (Section 4.1.2).
//
//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.1
//# Thus, a client MUST discard Initial keys when it first sends a
//# Handshake packet and a server MUST discard Initial keys when it first
//# successfully processes a Handshake packet.
/// No key of a discarded space is held: Initial's and Handshake's go with their spaces, both by the handshake's
/// completion, which confirms it for a server (RFC 9001 §4.1.2), and Initial's once a Handshake packet was processed (one
/// is in the space's received history).
pub open spec fn qs_keys_discarded(v: SpecQuicServer) -> bool {
    &&& v.keys[0] is Some ==> v.h3s.conn.v_live(PacketKind::Initial)
        && v.h3s.conn.v_recv(PacketKind::Handshake).received_pns() == Set::<u64>::empty()
    &&& v.keys[1] is Some ==> v.h3s.conn.v_live(PacketKind::Handshake)
    &&& v.h3s.conn.v_live(PacketKind::OneRtt) ==> v.keys[0] is None && v.keys[1] is None
}

/// N7 (COORD-R3, COORD-R3b): the paths the connection has received on: those it holds, and the stashed datagram's
/// (D13: a datagram whose 1-RTT packet waited for keys was received on its path, which its refeed may admit later).
pub open spec fn qs_paths(v: SpecQuicServer) -> Set<PathId> {
    conn_paths(v.v_conn_spec()) + match v.stash {
        Some((_, p)) => set![p],
        None => Set::<PathId>::empty(),
    }
}

/// The stashed datagram's path is one the connection holds, so `qs_paths` are the connection's own: a packet that opened
/// came on each.
pub open spec fn stash_on_path(v: SpecQuicServer) -> bool {
    qs_paths(v) == conn_paths(v.v_conn_spec())
}

/// From `a` to `b` no path came or went.
pub open spec fn qs_paths_same(a: SpecQuicServer, b: SpecQuicServer) -> bool {
    &&& conn_paths(b.v_conn_spec()) == conn_paths(a.v_conn_spec())
    &&& qs_paths(b) == qs_paths(a)
}

/// `b` is what arrived at the start of level `k`'s CRYPTO stream (RFC 9000 §19.6), byte for byte.
pub open spec fn v_crypto_starts(c: SpecConn, k: PacketKind, b: Seq<u8>) -> bool {
    forall|p: nat| p < b.len() ==> #[trigger] c.v_crx_spec(k).arrived().contains_key(p) && c.v_crx_spec(k).arrived()[p]
        == b[p as int]
}

/// The bytes TLS's record holds as received are the CRYPTO bytes that arrived, each level's from its first on (RFC 9001
/// §4.1.3).
pub open spec fn v_tls_fed(v: SpecQuicServer) -> bool {
    &&& v_crypto_starts(v.h3s.conn, PacketKind::Initial, v.tls.wire.rx_i)
    &&& v_crypto_starts(v.h3s.conn, PacketKind::Handshake, v.tls.wire.rx_h)
    &&& v_crypto_starts(v.h3s.conn, PacketKind::OneRtt, v.tls.wire.rx_1)
}

/// Level `k`, if it has `ended`, ended with the `n` bytes of it TLS read: no CRYPTO byte at or past them ever arrived.
pub open spec fn v_ended_at(c: SpecConn, k: PacketKind, ended: bool, n: nat) -> bool {
    ended ==> !super::qs_ensures::v_past_received(c, k, n)
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.1.3
//# When TLS
//# provides keys for a higher encryption level, if there is data from
//# a previous encryption level that TLS has not consumed, this MUST
//# be treated as a connection error of type PROTOCOL_VIOLATION.
// scope: When an endpoint receives a QUIC packet containing a CRYPTO frame from the network: the bytes that ever arrived came in such frames.
/// TLS has not failed (RFC 9001 §4.8: an alert closes the connection); no level it has left has a byte unread, in what
/// it was handed (`rfc_levels_read`) or in what arrived (`v_ended_at`: Initial ends with the Handshake keys, Handshake
/// with the client's Finished); and the connection took every handshake byte TLS sent (what it still owes the peer it sends and resends, §4). It takes the
/// handshake for complete exactly when TLS has the client's Finished verified (§4.1.1): only then does it process 1-RTT
/// packets (§5.7), and then it holds no Initial or Handshake keys (§4.9). Once TLS has answered the ClientHello, the
/// connection goes by the client's transport parameters (§8.2; which they are, `tp_told`).
pub open spec fn v_tls_going(v: SpecQuicServer) -> bool {
    &&& !(v.tls.wire.out is Alert)
    &&& rfc_levels_read(v.tls.wire)
    &&& v_ended_at(v.h3s.conn, PacketKind::Initial, v.tls.wire.hs is Some, v.tls.wire.rx_i.len())
    &&& v_ended_at(v.h3s.conn, PacketKind::Handshake, v.tls.wire.out is Done, v.tls.wire.rx_h.len())
    &&& v.h3s.conn.v_tls_out() == tls_out_of(v.tls.wire, v.h3s.conn.v_tls_out().key)
    &&& v.h3s.conn.v_live(PacketKind::OneRtt) <==> v.tls.wire.out is Done
    &&& v.tls.wire.hs is Some ==> v.h3s.conn.hs.peer_tp is Some
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.8
//# QUIC is only able to convey an alert level of "fatal".
/// The code TLS ended the handshake with (an alert's, 0x0100 plus its AlertDescription, or the RFC 9000 code of a
/// violation it found) is the code the connection closed with; every datagram it sends from then on is a
/// CONNECTION_CLOSE with it (closing.rs `lemma_close_dgram`).
pub open spec fn v_tls_failed(v: SpecQuicServer) -> bool {
    v.tls.wire.out matches SpecHsOut::Alert(e) ==> !(v.h3s.conn.v_phase_spec() is Open) && v.h3s.conn.v_close_spec()
        == Some((false, e, Seq::<u8>::empty()))
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.1
//# a server MUST discard Initial keys when it first
//# successfully processes a Handshake packet.  Endpoints MUST NOT send
//# Initial packets after this point.
// scope: Thus, a client MUST discard Initial keys when it first sends a Handshake packet and: the client's half; this is the server.
//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.2
//# An endpoint MUST discard its Handshake keys when the TLS handshake is
//# confirmed (Section 4.1.2).
/// No Initial keys once a Handshake packet was processed, and neither Initial nor Handshake keys once the handshake is
/// complete, which at a server confirms it (§4.1.2).
pub open spec fn v_keys_dropped(v: SpecQuicServer) -> bool {
    let c = v.h3s.conn;
    &&& c.spaces.recv_h.received_pns() != Set::<u64>::empty() ==> v.keys[0] is None
    &&& c.v_live(PacketKind::OneRtt) ==> v.keys[0] is None && v.keys[1] is None
}

/// The bytes on TLS's record as sent, per level, beside the static key of the connection's reset tokens (`key`).
pub open spec fn tls_out_of(w: SpecHsWire, key: Seq<u8>) -> SpecTlsOut {
    SpecTlsOut { i: w.tx_i, h: w.tx_h, key }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-8.2
//# The quic_transport_parameters extension is carried in the ClientHello
//# and the EncryptedExtensions messages during the handshake.
/// RFC 9000 §18 reads the connection's own transport parameters in the bytes TLS sends, and the client's, those the
/// connection goes by, in the bytes of the ClientHello's extension on TLS's record.
pub open spec fn tp_told(c: SpecConn, t: SpecTls) -> bool {
    &&& rfc_transport_params(t.tp, false) == Ok::<SpecTp, u64>(c.hs.local_tp@)
    &&& c.hs.peer_tp matches Some(p) ==> t.wire.peer_tp matches Some(b) && rfc_transport_params(b, true) == Ok::<SpecTp, u64>(p@)
}

/// The client's parameters that the connection `c` goes by, if it has any, are those of the ClientHello on TLS's record `t`: the part of
/// `tp_told` that each step which calls TLS says of the state it leaves, ended or not (RFC 9000 §7.4).
pub open spec fn peer_told(c: SpecConn, t: SpecTls) -> bool {
    &&& c.hs.peer_tp matches Some(p) ==> t.wire.peer_tp matches Some(b) && rfc_transport_params(b, true) == Ok::<SpecTp, u64>(p@)
    &&& failed_heard(c, t)
}

/// A connection whose TLS has failed goes by the parameters TLS read of the client, if it read any that are lawful: its closing period is
/// of their max_ack_delay (RFC 9000 §10.2), also when they and the failure came in one call.
pub open spec fn failed_heard(c: SpecConn, t: SpecTls) -> bool {
    t.hs.phase is Failed ==> (t.wire.peer_tp matches Some(b) ==> (rfc_transport_params(b, true) is Ok ==> c.hs.peer_tp is Some))
}

/// Every CRYPTO frame of every datagram the connection ever sent, first copy or retransmission, carries at its offset
/// the bytes TLS's record holds as sent at the packet's own level: the peer reads the flight `rfc8446_server` speaks of,
/// and nothing else (RFC 9001 §4, §4.9); and a NEW_CONNECTION_ID frame its CID's reset token (RFC 9000 §10.3).
pub open spec fn v_tls_sent(v: SpecQuicServer) -> bool {
    log_crypto(v.h3s.conn.v_out_log(), tls_out_of(v.tls.wire, v.h3s.conn.v_tls_out().key))
}

/// quictls's `loads_ok`, over the view.
pub open spec fn v_loads_ok(c: SpecConn) -> bool {
    forall|k: PacketKind| #[trigger] c.v_crypto_load(k) <= quic::crypto_stream::MAX_CRYPTO_BUFFER + MAX_UDP_PAYLOAD
}

} // verus!

//! The history of the good run and its one connection, written out.
#[cfg(verus_keep_ghost)]
use vstd::imap::IMap;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::alert::b_params;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[allow(unused_imports)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use h3::conn::spec_control::ctrl_preamble;
#[allow(unused_imports)]
use quic::api_spec::conn_api::SpecPathRtt;
#[cfg(verus_keep_ghost)]
use quic::ack::SpecAck;
#[allow(unused_imports)]
use quic::aead::SpecKeyPair;
#[allow(unused_imports)]
use quic::datagram::{SpecOutPacket, SpecPlain};
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::stateless::rfc_reset_token;
#[allow(unused_imports)]
use quic::tp::SpecTp;
#[cfg(verus_keep_ghost)]
use quictls::keys::{rfc_next_keys, rfc_next_secret, rfc_packet_keys};
#[allow(unused_imports)]
use tls::flight::{Level, SpecTlsEvent};
#[allow(unused_imports)]
use tls::server::SpecServerHs;

verus! {

/// What the run is made of: the four turns' times and random pools, the client's address and first packet, what TLS makes of the
/// two messages it reads, the keys, the request and its response, and the bytes of the seven datagrams.
pub struct Run {
    pub cfg: SpecConfig,
    pub from: Addr,
    pub t1: u64,
    pub t2: u64,
    pub t3: u64,
    pub t4: u64,
    pub pool1: Seq<u8>,
    pub pool2: Seq<u8>,
    pub pool3: Seq<u8>,
    pub pool4: Seq<u8>,
    /// The client's first packet, whose CRYPTO frame is `ch`.
    pub p: SpecPlain,
    pub ch: Seq<u8>,
    pub fin: Seq<u8>,
    /// TLS after the ClientHello, and after the Finished: its state and what it put out.
    pub s1: SpecServerHs,
    pub e1: Seq<SpecTlsEvent>,
    pub s2: SpecServerHs,
    pub e2: Seq<SpecTlsEvent>,
    /// The client's transport parameters.
    pub tp: SpecTp,
    /// The messages of our flight: the ServerHello, and the rest.
    pub sh: Seq<u8>,
    pub fl: Seq<u8>,
    pub pad: nat,
    pub hk: SpecKeyPair,
    pub ak: SpecKeyPair,
    /// The next 1-RTT keys (RFC 9001 §6.1).
    pub nk: SpecKeyPair,
    pub req: Seq<u8>,
    pub resp: Seq<u8>,
    pub d1: Seq<u8>,
    pub w1: Seq<u8>,
    pub d2: Seq<u8>,
    pub w2: Seq<u8>,
    pub d3: Seq<u8>,
    pub w3: Seq<u8>,
    pub d4: Seq<u8>,
    /// The history only up to the last clock read, before which the server sleeps.
    pub short: bool,
    /// The client falls silent once it has its page: the state goes by the idle timeout, before a stray byte comes.
    pub idle: bool,
    /// The client updates its keys before its request (RFC 9001 §6.1), which HANDSHAKE_DONE allows: the request, the response and
    /// the close are of generation 1.
    pub upd: bool,
    /// The turn before the connection, in which the server asks the client to prove its address.
    pub asked: Option<Asked>,
    /// The response is lost: its probe timeout expires, and it goes again in the datagram `w4` (RFC 9002 §6.2.4). `idle` goes before.
    pub lost: bool,
    pub w4: Seq<u8>,
    /// The round trip by which it is declared lost: the one its first 17 acts leave, which any run can be given (`calm::good_run`).
    pub est: SpecPathRtt,
    /// The client's `max_ack_delay` when it is declared lost, which any run can be given too.
    pub mad: u64,
}

/// The turn that ends with a Retry (RFC 9000 §8.1.2): its time and pool, the client's first Initial, and whether the socket took the Retry.
pub struct Asked {
    pub t: u64,
    pub pool: Seq<u8>,
    pub d: Seq<u8>,
    pub ok: bool,
}

/// The transport parameters we send: after a Retry they name the ID the client chose first, and the Retry's (RFC 9000 §7.3).
pub open spec fn our_tp(r: Run) -> SpecTp {
    match r.asked {
        Some(x) => crate::critic::retried::retried_params(r.cfg, crate::critic::retried::first_id(x.d), r.p.dcid, our_cid(r)),
        None => b_params(r.cfg, r.pool1, r.p.dcid),
    }
}

#[verifier::opaque]
pub open spec fn tp_of(r: Run) -> Seq<u8> {
    quic::tp::spec_server_tp_bytes(our_tp(r))
}

/// The key generation of the 1-RTT packets from the request on, and its keys.
pub open spec fn late_gen(r: Run) -> nat {
    if r.upd {
        1
    } else {
        0
    }
}

pub open spec fn late_keys(r: Run) -> SpecKeyPair {
    if r.upd {
        r.nk
    } else {
        r.ak
    }
}

/// The acknowledgment of packet `n` alone, at once.
pub open spec fn one(n: u64) -> SpecFrame {
    SpecFrame::Ack(SpecAck { largest: n, delay: 0, first_range: 0, ranges: Seq::empty(), ecn: None })
}

/// Our connection ID: the pool's first draw.
pub open spec fn our_cid(r: Run) -> Seq<u8> {
    r.pool1.subrange(0, 8)
}

/// The spare ID we issue once the handshake is complete: the pool's second draw.
pub open spec fn spare_cid(r: Run) -> Seq<u8> {
    r.pool1.subrange(24, 32)
}

pub open spec fn spare(r: Run) -> SpecFrame {
    SpecFrame::NewConnectionId { seq: 1, retire_prior_to: 0, cid: spare_cid(r), reset_token: rfc_reset_token(r.cfg.reset_key, spare_cid(r)) }
}

pub open spec fn packet(kind: PacketKind, dcid: Seq<u8>, scid: Seq<u8>, pn: u64, frames: Seq<SpecFrame>, padding: nat) -> SpecOutPacket {
    SpecOutPacket { kind, dcid, scid, pn, pn_len: 4, frames, padding, spin: false }
}

// Our packets. The client's connection ID is empty, as in Appendix A.
pub open spec fn o_hello(r: Run) -> SpecOutPacket {
    packet(
        PacketKind::Initial,
        Seq::empty(),
        our_cid(r),
        0,
        seq![one(r.p.pn), SpecFrame::Crypto { offset: 0, data: r.sh }],
        r.pad,
    )
}

pub open spec fn o_flight(r: Run) -> SpecOutPacket {
    packet(PacketKind::Handshake, Seq::empty(), our_cid(r), 0, seq![SpecFrame::Crypto { offset: 0, data: r.fl }], 0)
}

pub open spec fn o_done(r: Run) -> SpecOutPacket {
    packet(
        PacketKind::OneRtt,
        Seq::empty(),
        Seq::empty(),
        0,
        seq![SpecFrame::HandshakeDone, SpecFrame::Stream { stream_id: 3, offset: 0, data: ctrl_preamble(), fin: false }, spare(r)],
        0,
    )
}

pub open spec fn o_resp(r: Run) -> SpecOutPacket {
    packet(
        PacketKind::OneRtt,
        Seq::empty(),
        Seq::empty(),
        1,
        seq![one(0), SpecFrame::Stream { stream_id: 0, offset: 0, data: r.resp, fin: true }],
        0,
    )
}

/// The response again, in a packet of its own number.
pub open spec fn o_again(r: Run) -> SpecOutPacket {
    packet(
        PacketKind::OneRtt,
        Seq::empty(),
        Seq::empty(),
        2,
        seq![SpecFrame::Stream { stream_id: 0, offset: 0, data: r.resp, fin: true }],
        0,
    )
}

// The client's packets after the first.
pub open spec fn c_fin(r: Run) -> SpecOutPacket {
    packet(PacketKind::Handshake, our_cid(r), Seq::empty(), 0, seq![one(0), SpecFrame::Crypto { offset: 0, data: r.fin }], 0)
}

/// The client's control stream: its type, and a SETTINGS frame that sets nothing (RFC 9114 §6.2.1, §7.2.4).
pub open spec fn c_ctrl() -> Seq<u8> {
    seq![0x00u8, 0x04, 0x00]
}

pub open spec fn c_get(r: Run) -> SpecOutPacket {
    packet(
        PacketKind::OneRtt,
        our_cid(r),
        Seq::empty(),
        0,
        seq![
            SpecFrame::Stream { stream_id: 2, offset: 0, data: c_ctrl(), fin: false },
            SpecFrame::Stream { stream_id: 0, offset: 0, data: r.req, fin: true },
            one(0),
        ],
        0,
    )
}

pub open spec fn c_close(r: Run) -> SpecOutPacket {
    packet(
        PacketKind::OneRtt,
        our_cid(r),
        Seq::empty(),
        1,
        seq![
            one(1),
            SpecFrame::ConnectionClose { app: true, error_code: h3::codes::H3_NO_ERROR, frame_type: 0, reason: Seq::empty() },
        ],
        0,
    )
}

/// What the server makes of a packet of the client's.
pub open spec fn plain(q: SpecOutPacket) -> SpecPlain {
    SpecPlain { kind: q.kind, dcid: q.dcid, scid: q.scid, token: Seq::empty(), pn: q.pn, frames: q.frames }
}

/// One byte: no packet, and too short to owe a Stateless Reset (RFC 9000 §10.3).
pub open spec fn stray() -> Seq<u8> {
    seq![0x40u8]
}

/// The run ends with the response sent again.
pub open spec fn lossy(r: Run) -> bool {
    r.lost && !r.idle
}

/// The run ends with the client's close.
pub open spec fn closes(r: Run) -> bool {
    !r.idle && !r.lost
}

/// How many acts the connection has.
pub open spec fn ends(r: Run) -> nat {
    if lossy(r) {
        20
    } else {
        17
    }
}

/// Where the connection's own events begin, after the turn of the Retry if there was one.
pub open spec fn z(r: Run) -> int {
    if r.asked is Some {
        4
    } else {
        0
    }
}

/// Event `i` of the turn in which the server asks.
pub open spec fn asked_event(r: Run, x: Asked, i: int) -> Ev {
    if i == 1 {
        Ev::Clock { read: x.t, now: x.t, slept: None }
    } else if i == 2 {
        Ev::Rand { bytes: crate::critic::hello::two_pools(x.pool) }
    } else if i == 3 {
        Ev::Recv { now: x.t, from: r.from, bytes: x.d }
    } else {
        Ev::Sent { now: x.t, to: r.from, bytes: crate::critic::retry_run::retry_for(r.cfg, x.t, x.pool, r.from, x.d), ok: x.ok }
    }
}

/// Event `i` of the connection's own history.
pub open spec fn own_event(r: Run, i: int) -> Ev {
    if i == 0 {
        Ev::Start { cfg: r.cfg }
    } else if i == 1 {
        Ev::Clock { read: r.t1, now: r.t1, slept: None }
    } else if i == 2 {
        Ev::Rand { bytes: crate::critic::hello::two_pools(r.pool1) }
    } else if i == 3 {
        Ev::Recv { now: r.t1, from: r.from, bytes: r.d1 }
    } else if i == 4 {
        Ev::Sent { now: r.t1, to: r.from, bytes: r.w1, ok: true }
    } else if i == 5 {
        Ev::Clock { read: r.t2, now: r.t2, slept: None }
    } else if i == 6 {
        Ev::Rand { bytes: crate::critic::hello::two_pools(r.pool2) }
    } else if i == 7 {
        Ev::Recv { now: r.t2, from: r.from, bytes: r.d2 }
    } else if i == 8 {
        Ev::Sent { now: r.t2, to: r.from, bytes: r.w2, ok: true }
    } else if i == 9 {
        Ev::Clock { read: r.t3, now: r.t3, slept: None }
    } else if i == 10 {
        Ev::Rand { bytes: crate::critic::hello::two_pools(r.pool3) }
    } else if i == 11 {
        Ev::Recv { now: r.t3, from: r.from, bytes: r.d3 }
    } else if i == 12 {
        Ev::Sent { now: r.t3, to: r.from, bytes: r.w3, ok: true }
    } else if i == 13 {
        Ev::Clock { read: r.t4, now: r.t4, slept: Some(Some(nap(r))) }
    } else if i == 14 {
        Ev::Rand { bytes: crate::critic::hello::two_pools(r.pool4) }
    } else if lossy(r) {
        Ev::Sent { now: r.t4, to: r.from, bytes: r.w4, ok: true }
    } else {
        Ev::Recv { now: r.t4, from: r.from, bytes: if r.idle { stray() } else { r.d4 } }
    }
}

/// Event `i` of the history.
pub open spec fn event(r: Run, i: int) -> Ev {
    if i == 0 {
        own_event(r, 0)
    } else if i <= z(r) {
        asked_event(r, r.asked->0, i)
    } else {
        own_event(r, i - z(r))
    }
}

pub open spec fn hist(r: Run) -> Seq<Ev> {
    Seq::new(if r.short { 13 + z(r) as nat } else { 16 + z(r) as nat }, |i: int| event(r, i))
}

/// The run cut before its last turn.
pub open spec fn cut(r: Run) -> Run {
    Run { short: true, ..r }
}

/// The history has what the first `n` acts are about.
pub open spec fn within(r: Run, n: nat) -> bool {
    inside(r, n) && (!closes(r) ==> n <= 16)
}

/// The same, the end by the idle timeout included.
pub open spec fn inside(r: Run, n: nat) -> bool {
    n <= 17 && (r.short ==> n <= 15)
}

/// How long the server sleeps at most once the response is out: a millisecond, which no timer of RFC 9002 §6 is shorter than.
pub open spec fn nap(r: Run) -> u64 {
    (r.t3 + 1000) as u64
}

pub open spec fn two(p: SpecOutPacket, q: SpecOutPacket) -> Seq<SpecOutPacket> {
    Seq::empty().push(p).push(q)
}

pub open spec fn just(p: SpecOutPacket) -> Seq<SpecOutPacket> {
    Seq::empty().push(p)
}

/// Act `i` of the connection.
pub open spec fn act(r: Run, i: int) -> Act {
    if i == 0 {
        Act::Opened { at: 3 + z(r), off: 0, gen: 0, seen: 0, p: r.p }
    } else if i == 1 {
        Act::Tls { level: Level::Initial, data: r.ch, rand: 2 + z(r) }
    } else if i == 2 {
        Act::Sent { at: 4 + z(r), ps: two(o_hello(r), o_flight(r)), gens: Seq::empty().push(0).push(0) }
    } else if i == 3 {
        Act::Tick { at: 5 + z(r) }
    } else if i == 4 {
        Act::Opened { at: 7 + z(r), off: 0, gen: 0, seen: 4, p: plain(c_fin(r)) }
    } else if i == 5 {
        Act::Tls { level: Level::Handshake, data: r.fin, rand: 6 + z(r) }
    } else if i == 6 {
        Act::Sent { at: 8 + z(r), ps: just(o_done(r)), gens: Seq::empty().push(0) }
    } else if i == 7 {
        Act::Tick { at: 9 + z(r) }
    } else if i == 8 {
        Act::Opened { at: 11 + z(r), off: 0, gen: late_gen(r), seen: 8, p: plain(c_get(r)) }
    } else if i == 9 {
        Act::Read { id: 0, n: r.req.len(), fin: true }
    } else if i == 10 {
        Act::Read { id: 2, n: 3, fin: false }
    } else if i == 11 {
        Act::Reply { id: 0 }
    } else if i == 12 {
        Act::Acked { k: PacketKind::OneRtt, pn: 0 }
    } else if i == 13 {
        Act::Sent { at: 12 + z(r), ps: just(o_resp(r)), gens: Seq::empty().push(late_gen(r)) }
    } else if i == 14 {
        Act::Counted { k: PacketKind::OneRtt, pn: 0, grow: false }
    } else if i == 15 {
        Act::Tick { at: 13 + z(r) }
    } else if r.idle {
        Act::Gone { at: 15 + z(r) }
    } else if lossy(r) {
        if i == 16 {
            Act::Pto { k: PacketKind::OneRtt }
        } else if i == 17 {
            Act::Lost { k: PacketKind::OneRtt, pn: 1, est: r.est, mad: r.mad }
        } else if i == 18 {
            Act::Counted { k: PacketKind::OneRtt, pn: 1, grow: false }
        } else {
            Act::Sent { at: 15 + z(r), ps: just(o_again(r)), gens: Seq::empty().push(late_gen(r)) }
        }
    } else {
        Act::Opened { at: 15 + z(r), off: 0, gen: late_gen(r), seen: 16, p: plain(c_close(r)) }
    }
}

/// The first `n` acts.
pub open spec fn upto(r: Run, n: nat) -> Seq<Act> {
    Seq::new(n, |i: int| act(r, i))
}

pub open spec fn life(r: Run) -> Life {
    Life {
        odcid: r.p.dcid,
        tp: tp_of(r),
        out: Map::empty().insert(0, r.resp).insert(3, ctrl_preamble()),
        ids: IMap::empty().insert(0, (2 + z(r), crate::io::RAND_POOL as int)).insert(1, (2 + z(r), crate::io::RAND_POOL + 24)),
        chals: IMap::empty(),
        acts: upto(r, ends(r)),
    }
}

pub proof fn lemma_upto(r: Run, n: nat)
    ensures
        upto(r, n + 1).len() == n + 1,
        upto(r, n + 1).last() == act(r, n as int),
        upto(r, n + 1).drop_last() == upto(r, n),
        n <= ends(r) ==> life(r).acts.take(n as int) == upto(r, n),
{
    assert(upto(r, n + 1).drop_last() =~= upto(r, n));
    if n <= ends(r) {
        assert(upto(r, ends(r)).take(n as int) =~= upto(r, n));
    }
}

pub proof fn lemma_take(r: Run, m: nat, n: nat)
    requires
        m <= n,
    ensures
        upto(r, n).take(m as int) == upto(r, m),
{
    assert(upto(r, n).take(m as int) =~= upto(r, m));
}

// ---------------------------------------------------------------------------------------------------------------------
// What makes it a good run
// ---------------------------------------------------------------------------------------------------------------------

/// The keys TLS put out by `ev` for `k`, before any key update.
pub open spec fn keys_from(ev: Seq<SpecTlsEvent>, k: PacketKind) -> Option<SpecKeyPair> {
    match secrets(ev, level_of(k)) {
        Some((c, s)) => if k is Handshake {
            Some(SpecKeyPair { rx: rfc_packet_keys(c), tx: rfc_packet_keys(s) })
        } else {
            Some(
                SpecKeyPair {
                    rx: rfc_next_keys(c, rfc_packet_keys(c).hp),
                    tx: rfc_next_keys(s, rfc_packet_keys(s).hp),
                },
            )
        },
        None => None,
    }
}

/// The 1-RTT keys after one key update (RFC 9001 §6.1: the secrets move on, "The header protection key is not updated").
pub open spec fn next_from(ev: Seq<SpecTlsEvent>) -> Option<SpecKeyPair> {
    match secrets(ev, Level::OneRtt) {
        Some((c, s)) => Some(
            SpecKeyPair {
                rx: rfc_next_keys(rfc_next_secret(c), rfc_packet_keys(c).hp),
                tx: rfc_next_keys(rfc_next_secret(s), rfc_packet_keys(s).hp),
            },
        ),
        None => None,
    }
}

/// TLS takes the ClientHello and the Finished (RFC 8446 §2), and the client's transport parameters are lawful and its limits
/// have room for the run.
#[verifier::opaque]
pub open spec fn tls_good(r: Run) -> bool {
    let tp = tp_of(r);
    &&& r.pool1.len() == crate::io::RAND_POOL && r.pool2.len() == crate::io::RAND_POOL
    &&& tls::server::spec_on_crypto(r.cfg.chains, tp, tls_new(), Level::Initial, r.ch, crate::io::rand_of(r.pool1).tls) == (r.s1, Ok::<
        Seq<SpecTlsEvent>,
        u64,
    >(r.e1))
    &&& tls::server::spec_on_crypto(r.cfg.chains, tp, r.s1, Level::Handshake, r.fin, crate::io::rand_of(r.pool2).tls) == (r.s2, Ok::<
        Seq<SpecTlsEvent>,
        u64,
    >(r.e2))
}

/// What the rest needs of TLS's outputs.
#[verifier::opaque]
pub open spec fn events_good(r: Run) -> bool {
    &&& !(r.s1.phase is Complete) && r.s2.phase is Complete
    // each flight of the client's ends with a message, so TLS holds nothing unread
    &&& r.s1.initial.len() == 0 && r.s2.initial.len() == 0 && r.s2.handshake.len() == 0
    &&& tls_messages(r.e1, Level::Initial) == r.sh && tls_messages(r.e1, Level::Handshake) == r.fl
    // no session ticket: the server sends none (`tls::negotiate`)
    &&& tls_messages(r.e1 + r.e2, Level::OneRtt).len() == 0
    &&& keys_from(r.e1, PacketKind::Handshake) == Some(r.hk)
    &&& keys_from(r.e1 + r.e2, PacketKind::OneRtt) == Some(r.ak)
    &&& next_from(r.e1 + r.e2) == Some(r.nk)
    &&& peer_params(r.e1) matches Some(b) && peer_params(r.e1 + r.e2) == Some(b) && quic::tp::rfc_transport_params(b, true) == Ok::<SpecTp, u64>(r.tp)
}

/// Our transport parameters can be written.
#[verifier::opaque]
pub open spec fn ours_wf(r: Run) -> bool {
    quic::tp::server_tp_wf(our_tp(r))
}

/// The numbers that must have room: the client's limits for us, and ours for the client.
pub open spec fn roomy_run(r: Run) -> bool {
    &&& r.t1 <= r.t2 <= r.t3 <= r.t4 && r.t3 + 1000 <= u64::MAX && r.t4 < crate::io::CLOCK_END
    // two draws are not the same
    &&& r.pool1.len() == crate::io::RAND_POOL && r.pool2.len() == crate::io::RAND_POOL && spare_cid(r) != our_cid(r)
    &&& r.p.kind is Initial && r.p.pn < 10 && r.p.dcid.len() == 8 && r.p.scid.len() == 0
    &&& r.p.frames == seq![SpecFrame::Crypto { offset: 0, data: r.ch }]
    &&& r.ch.len() > 0 && r.fin.len() > 0 && r.req.len() > 0
    // the client's transport parameters
    &&& r.tp.initial_source_connection_id == Some(r.p.scid)
    &&& r.tp.max_udp_payload_size >= 1200
    // the least a client may allow (RFC 9000 §18.2)
    &&& r.tp.active_connection_id_limit == 2
    &&& r.tp.initial_max_streams_uni >= 1
    &&& ctrl_preamble().len() <= r.tp.initial_max_stream_data_uni
    &&& r.resp.len() <= r.tp.initial_max_stream_data_bidi_local
    &&& ctrl_preamble().len() + r.resp.len() <= r.tp.initial_max_data
    // ours
    &&& ours_wf(r)
    &&& r.cfg.params@.initial_max_streams_bidi >= 2 && r.cfg.params@.initial_max_streams_uni >= 1
    &&& r.req.len() <= r.cfg.params@.initial_max_stream_data_bidi_remote
    &&& c_ctrl().len() < r.cfg.params@.initial_max_stream_data_uni
    &&& c_ctrl().len() + r.req.len() < r.cfg.params@.initial_max_data
}

/// The request is one the server answers with `resp`.
#[verifier::opaque]
pub open spec fn http_good(r: Run) -> bool {
    &&& reply_to(r.cfg, r.req) matches Some(x) && h3::conn::spec_responses::response_wire(r.resp, x)
    // and reads it to its end with no error (RFC 9114 §4.1.2: a malformed one gets no response of the application's)
    &&& h3::request::rfc_request_stream(r.req, true).1 is None
}

} // verus!

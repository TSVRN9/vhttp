//! The master theorem's statement: what the shipped server does, for every history it can reach. docs/master-theorem.md
//! says which clause is proved, partial or missing.
//!
//! What a reader has to trust here: the history `Ev` (every datagram and time in and out), the configuration, and the RFCs'
//! spec fns over bytes. `Life` is a witness, not a claim: one connection's account of the history, as the acts of its
//! life in order. The theorem says that an account exists, and every act in it is checked against the bytes of the
//! history and the RFCs, so nothing about the implementation's own state appears.
//!
//! A clause is a spec fn named for it: `opened_ok` (B, received side), `sent_allowed` and `frame_ok` (B), `answered` (A), `tls_ok`
//! and `keys_of` (C), `broken` and `close_ok` (D), `asleep_ok` (E), `mem_bounded` (F), `cost_ok` (G).
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::handler::spec_answer;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_refused::{rfc_h3_abort, rfc_h3_close, RfcH3Trace};
#[cfg(verus_keep_ghost)]
use h3::conn::spec_control::{ctrl_preamble, goaway_frames, nonincreasing};
#[cfg(verus_keep_ghost)]
use h3::conn::spec_responses::{empty_response, response_wire};
#[allow(unused_imports)]
use h3::message::{SpecRequestHead, SpecResponse};
#[cfg(verus_keep_ghost)]
use h3::message::http_scheme;
#[cfg(verus_keep_ghost)]
use h3::request::rfc_request_stream;
#[allow(unused_imports)]
use h3::request::{ReqError, SpecReqEvent};
#[cfg(verus_keep_ghost)]
use quic::ack::ack_contains;
#[allow(unused_imports)]
use quic::ack::SpecAck;
#[allow(unused_imports)]
use quic::aead::{SpecKeyPair, SpecKeys};
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{cc_init, cc_on_acked, cc_on_lost, loss_delay_spec, rtt_ack_delay, rtt_base, rtt_init, rtt_update};
#[allow(unused_imports)]
use quic::api::recovery::{BURST, MIN_CWND};
#[allow(unused_imports)]
use quic::api_spec::conn_api::{SpecPathCc, SpecPathRtt, SpecRecord};
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::{initial_of, retry_stamp, retry_token, retry_ttl_us, rfc_retry_packet, token_check};
#[allow(unused_imports)]
use quic::api_spec::p10a::Token;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::{conf_limit, integ_limit, kp_bit};
#[allow(unused_imports)]
use quic::codes::*;
#[cfg(verus_keep_ghost)]
use quic::conn::space_idx;
#[cfg(verus_keep_ghost)]
use quic::datagram::out_packet_len;
#[allow(unused_imports)]
use quic::datagram::{SpecOutPacket, SpecPlain};
#[cfg(verus_keep_ghost)]
use quic::frame::spec_frame_type;
#[allow(unused_imports)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::header::rfc_header;
#[allow(unused_imports)]
use quic::header::SpecHeader;
#[cfg(verus_keep_ghost)]
use quic::payload::ack_eliciting;
#[cfg(verus_keep_ghost)]
use quic::protect::{protect_ok, rfc_protect_g, rfc_unprotect};
#[cfg(verus_keep_ghost)]
use quic::reassembly::{rfc_contiguous, rfc_prefix, rfc_received};
#[cfg(verus_keep_ghost)]
use quic::stateless::rfc_version_negotiation;
#[cfg(verus_keep_ghost)]
use quic::tp::rfc_transport_params;
#[allow(unused_imports)]
use quic::tp::SpecTp;
#[cfg(verus_keep_ghost)]
use quictls::keys::{rfc_initial_keys, rfc_next_keys, rfc_next_secret, rfc_packet_keys};
#[allow(unused_imports)]
use quic::payload::PacketKind;
#[allow(unused_imports)]
use tls::flight::{Level, SpecTlsEvent};
#[cfg(verus_keep_ghost)]
use tls::server::spec_on_crypto;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;
#[allow(unused_imports)]
use tls::server::{SpecPhase, SpecServerHs};

verus! {

// =====================================================================================================================
// The witness: a connection's life
// =====================================================================================================================

/// One thing a connection did. `at` and `rand` are positions in the history.
pub enum Act {
    /// A turn's clock read, `h[at]`: every one from the connection's birth to its end.
    Tick { at: int },
    /// The packet at offset `off` of the datagram `h[at]`, opened with key generation `gen`. `seen` acts had been done
    /// when its datagram was taken up: packet numbers are decoded against the largest of those.
    Opened { at: int, off: nat, gen: nat, seen: nat, p: SpecPlain },
    /// A packet that opens and whose payload or header is a connection error `code` (RFC 9000 §12.4).
    Refused { at: int, off: nat, gen: nat, seen: nat, code: u64 },
    /// TLS is handed `data`, the next CRYPTO bytes of `level`, with the random bytes of `h[rand]`.
    Tls { level: Level, data: Seq<u8>, rand: int },
    /// HTTP/3 has read stream `id` up to `n` bytes, and to its end if `fin`.
    Read { id: u64, n: nat, fin: bool },
    /// Packet `pn` of `k` is counted acknowledged; `grow`: the window may grow by it (RFC 9002 §7.8 forbids it when the
    /// window was not in use).
    Acked { k: PacketKind, pn: u64, grow: bool },
    /// Packet `pn` of `k` is declared lost (RFC 9002 §6.1).
    Lost { k: PacketKind, pn: u64 },
    /// The probe timeout of `k` expired (RFC 9002 §6.2).
    Pto { k: PacketKind },
    /// Persistent congestion on the path to `to` (RFC 9002 §7.6).
    Persist { to: Addr },
    /// The datagram `h[at]`, with the key generation of each packet.
    Sent { at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat> },
    /// The connection's state is discarded (RFC 9000 §10).
    Gone,
}

/// A connection: the Destination Connection ID of the client's first Initial, our transport parameters as TLS sends
/// them, the whole content of every stream we send on, and the acts in order.
pub struct Life {
    pub odcid: Seq<u8>,
    pub tp: Seq<u8>,
    pub out: Map<u64, Seq<u8>>,
    pub acts: Seq<Act>,
}

// =====================================================================================================================
// What the acts say was received and sent
// =====================================================================================================================

/// A frame that crossed the wire: its packet, the time, and the client's address.
pub struct Fr {
    pub k: PacketKind,
    pub pn: u64,
    pub now: u64,
    pub peer: Addr,
    pub f: SpecFrame,
}

pub open spec fn frs(k: PacketKind, pn: u64, now: u64, peer: Addr, fs: Seq<SpecFrame>) -> Seq<Fr> {
    fs.map_values(|f: SpecFrame| Fr { k, pn, now, peer, f })
}

pub open spec fn ev_now(e: Ev) -> u64 {
    match e {
        Ev::Recv { now, .. } => now,
        Ev::Sent { now, .. } => now,
        Ev::Clock { now, .. } => now,
        _ => 0,
    }
}

/// The client's address of a received or sent datagram.
pub open spec fn ev_peer(e: Ev) -> Addr {
    match e {
        Ev::Recv { from, .. } => from,
        Ev::Sent { to, .. } => to,
        _ => arbitrary(),
    }
}

pub open spec fn ev_data(e: Ev) -> Seq<u8> {
    match e {
        Ev::Recv { bytes, .. } => bytes,
        Ev::Sent { bytes, .. } => bytes,
        _ => Seq::empty(),
    }
}

/// The time at which the act after `a` happens: the last clock read's, or the first datagram's.
pub open spec fn time_of(h: Seq<Ev>, a: Seq<Act>) -> u64
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        match a.last() {
            Act::Tick { at } => ev_now(h[at]),
            Act::Opened { at, .. } if a.len() == 1 => ev_now(h[at]),
            Act::Refused { at, .. } if a.len() == 1 => ev_now(h[at]),
            _ => time_of(h, a.drop_last()),
        }
    }
}

/// The frames received, in order.
pub open spec fn frames_in(h: Seq<Ev>, a: Seq<Act>) -> Seq<Fr>
    decreases a.len(),
{
    if a.len() == 0 {
        Seq::empty()
    } else {
        frames_in(h, a.drop_last()) + match a.last() {
            Act::Opened { at, p, .. } => frs(p.kind, p.pn, time_of(h, a), ev_peer(h[at]), p.frames),
            _ => Seq::empty(),
        }
    }
}

/// The frames of a sent datagram's packets.
pub open spec fn frames_of(now: u64, to: Addr, ps: Seq<SpecOutPacket>) -> Seq<Fr>
    decreases ps.len(),
{
    if ps.len() == 0 {
        Seq::empty()
    } else {
        frames_of(now, to, ps.drop_last()) + frs(ps.last().kind, ps.last().pn, now, to, ps.last().frames)
    }
}

/// The frames sent, in order.
pub open spec fn frames_out(h: Seq<Ev>, a: Seq<Act>) -> Seq<Fr>
    decreases a.len(),
{
    if a.len() == 0 {
        Seq::empty()
    } else {
        frames_out(h, a.drop_last()) + match a.last() {
            Act::Sent { at, ps, .. } => frames_of(ev_now(h[at]), ev_peer(h[at]), ps),
            _ => Seq::empty(),
        }
    }
}

/// A sent packet, as loss detection and congestion control see it (RFC 9002 §2, A.1): `eliciting` it holds a frame
/// other than ACK, PADDING and CONNECTION_CLOSE; `counts` it is in flight, that is ack-eliciting or padded.
pub struct Pkt {
    pub k: PacketKind,
    pub pn: u64,
    pub to: Addr,
    pub time: u64,
    pub size: nat,
    pub eliciting: bool,
    pub counts: bool,
}

pub open spec fn eliciting(fs: Seq<SpecFrame>) -> bool {
    exists|i: int| 0 <= i < fs.len() && ack_eliciting(spec_frame_type(#[trigger] fs[i]))
}

pub open spec fn pkt_of(now: u64, to: Addr, p: SpecOutPacket) -> Pkt {
    Pkt {
        k: p.kind,
        pn: p.pn,
        to,
        time: now,
        size: out_packet_len(p),
        eliciting: eliciting(p.frames),
        counts: eliciting(p.frames) || p.padding > 0,
    }
}

/// The packets sent, in order.
pub open spec fn pkts(h: Seq<Ev>, a: Seq<Act>) -> Seq<Pkt>
    decreases a.len(),
{
    if a.len() == 0 {
        Seq::empty()
    } else {
        pkts(h, a.drop_last()) + match a.last() {
            Act::Sent { at, ps, .. } => ps.map_values(|p: SpecOutPacket| pkt_of(ev_now(h[at]), ev_peer(h[at]), p)),
            _ => Seq::empty(),
        }
    }
}

/// The chunks of CRYPTO data in packets of kind `k`.
pub open spec fn crypto_chunks(fs: Seq<Fr>, k: PacketKind) -> Seq<(nat, Seq<u8>)>
    decreases fs.len(),
{
    if fs.len() == 0 {
        Seq::empty()
    } else {
        let r = crypto_chunks(fs.drop_last(), k);
        match fs.last().f {
            SpecFrame::Crypto { offset, data } if fs.last().k == k => r.push((offset as nat, data)),
            _ => r,
        }
    }
}

/// The chunks of stream `id`.
pub open spec fn stream_chunks(fs: Seq<Fr>, id: u64) -> Seq<(nat, Seq<u8>)>
    decreases fs.len(),
{
    if fs.len() == 0 {
        Seq::empty()
    } else {
        let r = stream_chunks(fs.drop_last(), id);
        match fs.last().f {
            SpecFrame::Stream { stream_id, offset, data, .. } if stream_id == id => r.push((offset as nat, data)),
            _ => r,
        }
    }
}

/// The bytes delivered in order: all up to the first one missing (RFC 9000 §2.2, §7.5).
pub open spec fn in_order_of(chunks: Seq<(nat, Seq<u8>)>) -> Seq<u8> {
    let m = rfc_received(chunks);
    rfc_prefix(m, rfc_contiguous(m))
}

/// The bytes of stream `id` received in order.
pub open spec fn bytes_in(g: Seq<Fr>, id: u64) -> Seq<u8> {
    in_order_of(stream_chunks(g, id))
}

/// Stream `id` ended at `n` bytes (RFC 9000 §4.5), and was not reset.
pub open spec fn ended_at(g: Seq<Fr>, id: u64, n: nat) -> bool {
    exists|i: int| 0 <= i < g.len() && ((#[trigger] g[i]).f matches SpecFrame::Stream { stream_id, offset, data, fin }
        && stream_id == id && fin && offset + data.len() == n)
}

// =====================================================================================================================
// C. The handshake: TLS 1.3's state and secrets are functions of the CRYPTO bytes received
// =====================================================================================================================

/// The random bytes of `h[r]` that TLS uses.
pub open spec fn tls_rand(h: Seq<Ev>, r: int) -> Seq<u8> {
    match h[r] {
        Ev::Rand { bytes } => crate::io::rand_of(bytes).tls,
        _ => Seq::empty(),
    }
}

/// A server that has read nothing.
pub open spec fn tls_new() -> SpecServerHs {
    SpecServerHs {
        phase: SpecPhase::Start,
        initial: Seq::empty(),
        handshake: Seq::empty(),
        transcript: Seq::empty(),
        ch1: None,
        ch1_exts: Seq::empty(),
        client_vd: tls::schedule::zeros32(),
        err: 0,
    }
}

/// RFC 8446's server (`spec_on_crypto`) run over the bytes handed to it: its state, all it has put out (messages,
/// secrets, the client's transport parameters), and the alert that stopped it, if one did.
pub open spec fn tls(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> (SpecServerHs, Seq<SpecTlsEvent>, Option<u64>)
    decreases a.len(),
{
    if a.len() == 0 {
        (tls_new(), Seq::empty(), None)
    } else {
        let (s, ev, stop) = tls(h, cfg, l, a.drop_last());
        match a.last() {
            Act::Tls { level, data, rand } if stop is None => match spec_on_crypto(
                cfg.chains,
                l.tp,
                s,
                level,
                data,
                tls_rand(h, rand),
            ) {
                (s2, Ok(e)) => (s2, ev + e, None),
                (s2, Err(c)) => (s2, ev, Some(c)),
            },
            _ => (s, ev, stop),
        }
    }
}

pub open spec fn level_of(k: PacketKind) -> Level {
    match k {
        PacketKind::Initial => Level::Initial,
        PacketKind::Handshake => Level::Handshake,
        PacketKind::OneRtt => Level::OneRtt,
    }
}

/// The handshake is complete, and on a server confirmed (RFC 9001 §4.1.1, §4.1.2).
pub open spec fn hs_complete(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    tls(h, cfg, l, a).0.phase is Complete
}

/// The traffic secrets TLS put out for `lv`: the client's and the server's.
pub open spec fn secrets(ev: Seq<SpecTlsEvent>, lv: Level) -> Option<(Seq<u8>, Seq<u8>)>
    decreases ev.len(),
{
    if ev.len() == 0 {
        None
    } else {
        match ev.last() {
            SpecTlsEvent::Secrets { level, client, server } if level == lv => Some((client, server)),
            _ => secrets(ev.drop_last(), lv),
        }
    }
}

/// The handshake messages TLS put out for `lv`, in order.
pub open spec fn tls_messages(ev: Seq<SpecTlsEvent>, lv: Level) -> Seq<u8>
    decreases ev.len(),
{
    if ev.len() == 0 {
        Seq::empty()
    } else {
        tls_messages(ev.drop_last(), lv) + match ev.last() {
            SpecTlsEvent::Send { level, data } if level == lv => data,
            _ => Seq::empty(),
        }
    }
}

/// The client's transport parameters extension.
pub open spec fn peer_params(ev: Seq<SpecTlsEvent>) -> Option<Seq<u8>>
    decreases ev.len(),
{
    if ev.len() == 0 {
        None
    } else {
        match ev.last() {
            SpecTlsEvent::PeerParams(b) => Some(b),
            _ => peer_params(ev.drop_last()),
        }
    }
}

/// The secret after `g` key updates (RFC 9001 §6.1).
pub open spec fn nth_secret(s: Seq<u8>, g: nat) -> Seq<u8>
    decreases g,
{
    if g == 0 {
        s
    } else {
        rfc_next_secret(nth_secret(s, (g - 1) as nat))
    }
}

/// The keys of kind `k` at key generation `g` (RFC 9001 §5.1, §5.2, §6.1), once the handshake has given them: `rx` opens what the client
/// sends, `tx` protects what we send.
pub open spec fn keys_of(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, g: nat) -> Option<SpecKeyPair> {
    let ev = tls(h, cfg, l, a).1;
    match k {
        PacketKind::Initial => if g == 0 {
            Some(rfc_initial_keys(l.odcid))
        } else {
            None
        },
        PacketKind::Handshake => match secrets(ev, Level::Handshake) {
            Some((c, s)) if g == 0 => Some(SpecKeyPair { rx: rfc_packet_keys(c), tx: rfc_packet_keys(s) }),
            _ => None,
        },
        PacketKind::OneRtt => match secrets(ev, Level::OneRtt) {
            Some((c, s)) => Some(
                SpecKeyPair {
                    rx: rfc_next_keys(nth_secret(c, g), rfc_packet_keys(c).hp),
                    tx: rfc_next_keys(nth_secret(s, g), rfc_packet_keys(s).hp),
                },
            ),
            None => None,
        },
    }
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.1
//# Thus, a client MUST discard Initial keys when it first sends a
//# Handshake packet and a server MUST discard Initial keys when it first
//# successfully processes a Handshake packet.
//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.2
//# An endpoint MUST discard its Handshake keys when the TLS handshake is
//# confirmed (Section 4.1.2).
pub open spec fn discarded(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind) -> bool {
    match k {
        PacketKind::Initial => exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. }
            && p.kind is Handshake),
        PacketKind::Handshake => hs_complete(h, cfg, l, a),
        PacketKind::OneRtt => false,
    }
}

/// How many CRYPTO bytes of `lv` TLS has been handed.
pub open spec fn tls_fed(a: Seq<Act>, lv: Level) -> nat
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        tls_fed(a.drop_last(), lv) + match a.last() {
            Act::Tls { level, data, .. } if level == lv => data.len(),
            _ => 0,
        }
    }
}

pub open spec fn kind_at(lv: Level) -> PacketKind {
    match lv {
        Level::Initial => PacketKind::Initial,
        Level::Handshake => PacketKind::Handshake,
        Level::OneRtt => PacketKind::OneRtt,
    }
}

/// TLS is handed exactly the CRYPTO bytes received at a level, in order, each once, and fresh random bytes drawn
/// already.
pub open spec fn tls_ok(h: Seq<Ev>, a: Seq<Act>, lv: Level, data: Seq<u8>, r: int) -> bool {
    let b = in_order_of(crypto_chunks(frames_in(h, a), kind_at(lv)));
    let n = tls_fed(a, lv);
    &&& 0 <= r < h.len() && h[r] is Rand
    &&& data.len() > 0 && n + data.len() <= b.len()
    &&& data == b.subrange(n as int, (n + data.len()) as int)
}

/// What the token in the client Initial `h[at]` is to us (RFC 9000 §8.1.2).
pub open spec fn token_in(h: Seq<Ev>, cfg: SpecConfig, at: int) -> Token<Seq<u8>> {
    match initial_of(ev_data(h[at])) {
        Some((_, _, tok)) => token_check(cfg.retry_key, tok, ev_peer(h[at]).b@, ev_now(h[at])),
        None => Token::NotOurs,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-7.3
//# The values provided by a peer for these transport parameters MUST
//# match the values that an endpoint used in the Destination and Source
//# Connection ID fields of Initial packets that it sent (and received,
//# for servers).
/// The parameters TLS sends are the configuration's, with this connection's IDs (RFC 9000 §7.3): after a Retry, the ID
/// the client chose first (its token carries it) and the ID the Retry gave it.
pub open spec fn tp_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, scid: Seq<u8>) -> bool {
    rfc_transport_params(l.tp, false) matches Ok(t) && {
        &&& match token_in(h, cfg, born(l)) {
            Token::Valid(o) => t.original_destination_connection_id == Some(o) && t.retry_source_connection_id == Some(l.odcid),
            _ => t.original_destination_connection_id == Some(l.odcid) && t.retry_source_connection_id is None,
        }
        &&& t.initial_source_connection_id == Some(scid)
        &&& t == SpecTp {
            original_destination_connection_id: t.original_destination_connection_id,
            retry_source_connection_id: t.retry_source_connection_id,
            initial_source_connection_id: t.initial_source_connection_id,
            stateless_reset_token: t.stateless_reset_token,
            ..cfg.params@
        }
    }
}

// =====================================================================================================================
// B. The wire: received packets
// =====================================================================================================================

/// A connection ID of ours: the client's first choice, the one our long headers carry, or one we issued.
pub open spec fn ours(h: Seq<Ev>, l: Life, a: Seq<Act>, c: Seq<u8>) -> bool {
    ||| c == l.odcid
    ||| exists|i: int, j: int| #![trigger a[i]->Sent_ps[j]]
        0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && !(a[i]->Sent_ps[j].kind is OneRtt)
            && a[i]->Sent_ps[j].scid == c
    ||| exists|i: int| 0 <= i < frames_out(h, a).len() && ((#[trigger] frames_out(h, a)[i]).f matches SpecFrame::NewConnectionId {
        cid,
        ..
    } && cid == c)
}

/// The Destination Connection ID a datagram names.
pub open spec fn dcid_of(d: Seq<u8>) -> Option<Seq<u8>> {
    match rfc_header(d, quic::cid::LOCAL_CID_LEN as nat) {
        Some(SpecHeader::Long { dcid, .. }) => Some(dcid),
        Some(SpecHeader::Short { dcid, .. }) => Some(dcid),
        _ => None,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
//# Using the Length field, a sender can coalesce multiple QUIC packets
//# into one UDP datagram.
/// The offset of the packet after the one at `off`.
pub open spec fn packet_after(d: Seq<u8>, off: nat) -> nat {
    match rfc_header(d.skip(off as int), quic::cid::LOCAL_CID_LEN as nat) {
        Some(SpecHeader::Long { packet_end, .. }) if packet_end > 0 => off + packet_end,
        _ => d.len(),
    }
}

/// `off` is where packet `n` of `d` begins.
pub open spec fn nth_off(d: Seq<u8>, n: nat) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        packet_after(d, nth_off(d, (n - 1) as nat))
    }
}

pub open spec fn packet_at(d: Seq<u8>, off: nat) -> bool {
    off < d.len() && exists|n: nat| #[trigger] nth_off(d, n) == off
}

/// The largest packet number of `k` opened (RFC 9000 A.3).
pub open spec fn largest_opened(a: Seq<Act>, k: PacketKind) -> Option<u64>
    decreases a.len(),
{
    if a.len() == 0 {
        None
    } else {
        let r = largest_opened(a.drop_last(), k);
        match a.last() {
            Act::Opened { p, .. } if p.kind == k && (r matches Some(m) ==> m < p.pn) => Some(p.pn),
            _ => r,
        }
    }
}

pub open spec fn was_opened(a: Seq<Act>, k: PacketKind, pn: u64) -> bool {
    exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind == k && p.pn == pn)
}

/// RFC 9001 §5.3 to §5.5 applied to the packet at `off` of `d`, with the keys of kind `k` and generation `g`.
pub open spec fn unprotected(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Seq<u8>, off: nat, k: PacketKind, g: nat,
    lg: Option<u64>) -> Result<(Option<SpecPlain>, nat), (u64, SpecPlain)> {
    rfc_unprotect(
        d.skip(off as int),
        Seq::new(3, |i: int| if i == space_idx(k) { keys_of(h, cfg, l, a, k, g) } else { None }),
        Seq::new(3, |i: int| lg),
    )
}

/// What both kinds of received packet need: the datagram was received, the packet begins at `off`, the acts since its
/// datagram was taken up are that datagram's, keys of its kind may be used, and it is not a replay.
pub open spec fn taken_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat,
    p: SpecPlain) -> bool {
    &&& 0 <= at < h.len() && h[at] is Recv
    &&& packet_at(ev_data(h[at]), off)
    &&& seen <= a.len()
    &&& forall|i: int| seen <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { at: b, .. } ==> b == at)
    &&& ours(h, l, a, p.dcid)
    &&& !discarded(h, cfg, l, a.take(seen as int), p.kind)
    &&& !was_opened(a, p.kind, p.pn)
    //= https://www.rfc-editor.org/rfc/rfc9001#section-5.7
    //# Even if it has 1-RTT secrets, a client MUST NOT process
    //# incoming 1-RTT protected packets before the TLS handshake is
    //# complete.
    // §5.7 has the same rule for a server.
    &&& p.kind is OneRtt ==> hs_complete(h, cfg, l, a) && {
        let d = ev_data(h[at]).skip(off as int);
        let ks = keys_of(h, cfg, l, a, p.kind, gen)->0;
        kp_bit(d, 1 + quic::cid::LOCAL_CID_LEN as nat, ks.rx.hp) == (gen % 2 == 1)
    }
}

/// B, received side: an opened packet is one the datagram holds, protected by the client with this connection's keys.
pub open spec fn opened_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat,
    p: SpecPlain) -> bool {
    &&& taken_ok(h, cfg, l, a, at, off, gen, seen, p)
    &&& unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, gen, largest_opened(a.take(seen as int), p.kind)) matches Ok((Some(q), _))
        && q == p
}

pub open spec fn refused_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat, code: u64) -> bool {
    exists|p: SpecPlain| #[trigger] taken_ok(h, cfg, l, a, at, off, gen, seen, p)
        && unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, gen, largest_opened(a.take(seen as int), p.kind)) == Err::<
        (Option<SpecPlain>, nat),
        (u64, SpecPlain),
    >((code, p))
}

// =====================================================================================================================
// B. The wire: loss detection and congestion control (RFC 9002), as folds over the acts
// =====================================================================================================================

pub open spec fn is_acked(a: Seq<Act>, k: PacketKind, pn: u64) -> bool {
    exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Acked { k: k2, pn: n, .. } && k2 == k && n == pn)
}

pub open spec fn is_lost(a: Seq<Act>, k: PacketKind, pn: u64) -> bool {
    exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Lost { k: k2, pn: n } && k2 == k && n == pn)
}

/// An ACK frame received names packet `pn` of `k`.
pub open spec fn ack_got(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, pn: u64) -> bool {
    exists|i: int| 0 <= i < frames_in(h, a).len() && (#[trigger] frames_in(h, a)[i]).k == k && (frames_in(h, a)[i].f matches SpecFrame::Ack(x)
        && ack_contains(x, pn))
}

/// Packet `x` still counts: not acknowledged, not lost, its keys not discarded (RFC 9002 §6.4).
pub open spec fn outstanding(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Pkt) -> bool {
    !is_acked(a, x.k, x.pn) && !is_lost(a, x.k, x.pn) && !discarded(h, cfg, l, a, x.k)
}

pub open spec fn sum_flight(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, xs: Seq<Pkt>, to: Addr) -> nat
    decreases xs.len(),
{
    if xs.len() == 0 {
        0
    } else {
        let x = xs.last();
        sum_flight(h, cfg, l, a, xs.drop_last(), to) + if x.to == to && x.counts && outstanding(h, cfg, l, a, x) {
            x.size
        } else {
            0
        }
    }
}

/// `bytes_in_flight` on the path to `to` (RFC 9002 B.2).
pub open spec fn flight_bytes(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr) -> nat {
    sum_flight(h, cfg, l, a, pkts(h, a), to)
}

pub open spec fn find_pkt(xs: Seq<Pkt>, k: PacketKind, pn: u64) -> Option<Pkt>
    decreases xs.len(),
{
    if xs.len() == 0 {
        None
    } else if xs.last().k == k && xs.last().pn == pn {
        Some(xs.last())
    } else {
        find_pkt(xs.drop_last(), k, pn)
    }
}

pub open spec fn record_of(x: Pkt) -> SpecRecord {
    SpecRecord {
        pn: x.pn,
        time: x.time,
        path: 0,
        size: x.size as u64,
        ack_eliciting: x.eliciting,
        epoch: 0,
        path_datagram: false,
        acked_before: false,
        frames: Seq::empty(),
    }
}

/// NewReno's state on the path to `to` (RFC 9002 §7, B): only its window, threshold and recovery period are read here.
pub open spec fn cc(h: Seq<Ev>, a: Seq<Act>, to: Addr) -> SpecPathCc
    decreases a.len(),
{
    if a.len() == 0 {
        cc_init(0)
    } else {
        let p = a.drop_last();
        let c = cc(h, p, to);
        match a.last() {
            Act::Acked { k, pn, grow } => match find_pkt(pkts(h, p), k, pn) {
                Some(x) if x.to == to && x.counts => cc_on_acked(SpecPathCc { app_limited: !grow, ..c }, record_of(x)),
                _ => c,
            },
            Act::Lost { k, pn } => match find_pkt(pkts(h, p), k, pn) {
                Some(x) if x.to == to && x.counts => cc_on_lost(c, record_of(x), time_of(h, p)),
                _ => c,
            },
            //= https://www.rfc-editor.org/rfc/rfc9002#section-7.6.2
            //# When persistent congestion is declared, the sender's congestion
            //# window MUST be reduced to the minimum congestion window
            //# (kMinimumWindow), similar to a TCP sender's response on an RTO
            //# [RFC5681].
            Act::Persist { to: q } if q == to => SpecPathCc { cwnd: MIN_CWND, recovery_start: None, ..c },
            _ => c,
        }
    }
}

pub open spec fn first_ack(fs: Seq<SpecFrame>) -> Option<SpecAck>
    decreases fs.len(),
{
    if fs.len() == 0 {
        None
    } else {
        match fs[0] {
            SpecFrame::Ack(x) => Some(x),
            _ => first_ack(fs.skip(1)),
        }
    }
}

/// The client's transport parameters, or RFC 9000 §18.2's defaults until they are known.
pub open spec fn their_tp(ev: Seq<SpecTlsEvent>) -> SpecTp {
    match peer_params(ev) {
        Some(b) => match rfc_transport_params(b, true) {
            Ok(t) => t,
            Err(_) => quic::tp::spec_default_tp(),
        },
        None => quic::tp::spec_default_tp(),
    }
}

/// The client's max_ack_delay in microseconds.
pub open spec fn their_mad(ev: Seq<SpecTlsEvent>) -> u64 {
    (their_tp(ev).max_ack_delay * 1000) as u64
}

pub open spec fn u64_capped(n: nat) -> u64 {
    if n > u64::MAX {
        u64::MAX
    } else {
        n as u64
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-5.1
//# An RTT sample MUST NOT be generated on receiving an ACK frame that
//# does not newly acknowledge at least one ack-eliciting packet.
/// Some ack-eliciting packet of `k` that `x` names was not acknowledged before.
pub open spec fn newly_eliciting(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, x: SpecAck) -> bool {
    exists|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).k == k && pkts(h, a)[i].eliciting
        && ack_contains(x, pkts(h, a)[i].pn) && !is_acked(a, k, pkts(h, a)[i].pn)
}

/// The round-trip time's state on the path to `to` (RFC 9002 §5).
pub open spec fn rtt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr) -> SpecPathRtt
    decreases a.len(),
{
    if a.len() == 0 {
        rtt_init()
    } else {
        let q = a.drop_last();
        let r = rtt(h, cfg, l, q, to);
        match a.last() {
            Act::Opened { p, .. } => match first_ack(p.frames) {
                Some(x) => match find_pkt(pkts(h, q), p.kind, x.largest) {
                    Some(y) if y.to == to && !is_acked(q, p.kind, x.largest) && newly_eliciting(h, q, p.kind, x) => {
                        let ev = tls(h, cfg, l, q).1;
                        let d = u64_capped((x.delay as nat) * pow2(their_tp(ev).ack_delay_exponent as nat));
                        rtt_update(
                            r,
                            (time_of(h, a) - y.time) as u64,
                            rtt_ack_delay(p.kind, d, their_mad(ev)),
                            time_of(h, a),
                        )
                    },
                    _ => r,
                },
                None => r,
            },
            _ => r,
        }
    }
}

/// The PTOs that have expired since the last acknowledgement (RFC 9002 §6.2.1's backoff).
pub open spec fn pto_count(a: Seq<Act>) -> nat
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        match a.last() {
            Act::Pto { .. } => pto_count(a.drop_last()) + 1,
            Act::Acked { .. } => 0,
            _ => pto_count(a.drop_last()),
        }
    }
}

/// The last ack-eliciting packet of `k` still outstanding.
pub open spec fn last_eliciting(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, xs: Seq<Pkt>, k: PacketKind) -> Option<Pkt>
    decreases xs.len(),
{
    if xs.len() == 0 {
        None
    } else if xs.last().k == k && xs.last().eliciting && outstanding(h, cfg, l, a, xs.last()) {
        Some(xs.last())
    } else {
        last_eliciting(h, cfg, l, a, xs.drop_last(), k)
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
//# When an ack-eliciting packet is transmitted, the sender schedules a
//# timer for the PTO period as follows:
/// When `k`'s probe timeout expires.
pub open spec fn pto_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind) -> Option<int> {
    match last_eliciting(h, cfg, l, a, pkts(h, a), k) {
        Some(x) => Some(
            x.time + rtt_base(rtt(h, cfg, l, a, x.to), their_mad(tls(h, cfg, l, a).1), k) * pow2(pto_count(a)),
        ),
        None => None,
    }
}

/// A packet of `x`'s space sent later is acknowledged.
pub open spec fn passed_by(a: Seq<Act>, x: Pkt, n: int) -> bool {
    exists|m: u64| x.pn + n <= m && #[trigger] is_acked(a, x.k, m)
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.1
//# A packet is declared lost if it meets all of the following
//# conditions:
pub open spec fn lost_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, pn: u64) -> bool {
    find_pkt(pkts(h, a), k, pn) matches Some(x) && outstanding(h, cfg, l, a, x) && (passed_by(a, x, 3) || passed_by(a, x, 1)
        && x.time + loss_delay_spec(rtt(h, cfg, l, a, x.to)) <= time_of(h, a))
}

/// `x` and `y`, ack-eliciting packets to `to` sent after the first RTT sample, are lost with everything between them,
/// and lie further apart than the persistent congestion duration (RFC 9002 §7.6.1, §7.6.2).
pub open spec fn persistent_loss(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, i: int, j: int) -> bool {
    let xs = pkts(h, a);
    let r = rtt(h, cfg, l, a, to);
    &&& 0 <= i < j < xs.len()
    &&& xs[i].to == to && xs[j].to == to && xs[i].eliciting && xs[j].eliciting
    &&& forall|m: int| i <= m <= j ==> is_lost(a, (#[trigger] xs[m]).k, xs[m].pn)
    &&& r.first_sample_time matches Some(t) && t < xs[i].time
    &&& xs[j].time - xs[i].time > quic::api::recovery::pc_duration(r, their_mad(tls(h, cfg, l, a).1))
}

/// Datagrams a PTO still allows past the window.
pub open spec fn probes(h: Seq<Ev>, a: Seq<Act>) -> nat
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        let n = probes(h, a.drop_last());
        match a.last() {
            //= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.4
            //# An endpoint MAY send up to two full-sized datagrams containing
            //# ack-eliciting packets to avoid an expensive consecutive PTO
            //# expiration due to a single lost datagram or to transmit data from
            //# multiple packet number spaces.
            Act::Pto { .. } => 2,
            Act::Sent { ps, .. } if n > 0 && exists|i: int| 0 <= i < ps.len() && eliciting((#[trigger] ps[i]).frames) => (n
                - 1) as nat,
            _ => n,
        }
    }
}

pub open spec fn ps_len(ps: Seq<SpecOutPacket>) -> nat {
    quic::datagram::packets_len(ps)
}

/// Bytes sent since the last packet was received (RFC 9002 §7.7's bursts).
pub open spec fn burst(a: Seq<Act>) -> nat
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        match a.last() {
            Act::Opened { .. } => 0,
            Act::Sent { ps, .. } => burst(a.drop_last()) + ps_len(ps),
            _ => burst(a.drop_last()),
        }
    }
}

// =====================================================================================================================
// B. The wire: anti-amplification (RFC 9000 §8) and flow control (§4)
// =====================================================================================================================

/// The bytes received from `from` in datagrams that name this connection.
pub open spec fn bytes_from(h: Seq<Ev>, l: Life, a: Seq<Act>, n: nat, from: Addr) -> nat
    decreases n,
{
    if n == 0 || n > h.len() {
        0
    } else {
        bytes_from(h, l, a, (n - 1) as nat, from) + match h[n - 1] {
            Ev::Recv { from: f, bytes, .. } if f == from && (dcid_of(bytes) matches Some(c) && ours(h, l, a, c)) => bytes.len(),
            _ => 0,
        }
    }
}

pub open spec fn bytes_to(h: Seq<Ev>, a: Seq<Act>, to: Addr) -> nat
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        bytes_to(h, a.drop_last(), to) + match a.last() {
            Act::Sent { at, .. } if ev_peer(h[at]) == to => ev_data(h[at]).len(),
            _ => 0,
        }
    }
}

/// The client's address `to` is validated: a Handshake packet came from it (RFC 9000 §8.1), or the data of a PATH_CHALLENGE
/// sent to it came back on any path (§8.2.3).
pub open spec fn validated(h: Seq<Ev>, a: Seq<Act>, to: Addr) -> bool {
    ||| exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake
        && ev_peer(h[at]) == to)
    ||| exists|i: int, j: int| #![trigger frames_out(h, a)[i], frames_in(h, a)[j]]
        0 <= i < frames_out(h, a).len() && 0 <= j < frames_in(h, a).len() && frames_out(h, a)[i].peer == to && (frames_out(h, a)[i].f matches
            SpecFrame::PathChallenge(x) && frames_in(h, a)[j].f == SpecFrame::PathResponse(x))
}

/// The largest `max` of the frames `g` gives connection-level credit with, from `m`.
pub open spec fn max_data(fs: Seq<Fr>, m: u64) -> u64
    decreases fs.len(),
{
    if fs.len() == 0 {
        m
    } else {
        let r = max_data(fs.drop_last(), m);
        match fs.last().f {
            SpecFrame::MaxData(x) if x > r => x,
            _ => r,
        }
    }
}

pub open spec fn max_stream_data(fs: Seq<Fr>, id: u64, m: u64) -> u64
    decreases fs.len(),
{
    if fs.len() == 0 {
        m
    } else {
        let r = max_stream_data(fs.drop_last(), id, m);
        match fs.last().f {
            SpecFrame::MaxStreamData { stream_id, max } if stream_id == id && max > r => max,
            _ => r,
        }
    }
}

pub open spec fn max_streams(fs: Seq<Fr>, two_way: bool, m: u64) -> u64
    decreases fs.len(),
{
    if fs.len() == 0 {
        m
    } else {
        let r = max_streams(fs.drop_last(), two_way, m);
        match fs.last().f {
            SpecFrame::MaxStreams { bidi, max } if bidi == two_way && max > r => max,
            _ => r,
        }
    }
}

/// The end of the data a frame carries or declares for stream `id` (RFC 9000 §4.5's final size included).
pub open spec fn end_on(f: SpecFrame, id: u64) -> nat {
    match f {
        SpecFrame::Stream { stream_id, offset, data, .. } if stream_id == id => (offset + data.len()) as nat,
        SpecFrame::ResetStream { stream_id, final_size, .. } if stream_id == id => final_size as nat,
        _ => 0,
    }
}

pub open spec fn stream_of(f: SpecFrame) -> Option<u64> {
    match f {
        SpecFrame::Stream { stream_id, .. } => Some(stream_id),
        SpecFrame::ResetStream { stream_id, .. } => Some(stream_id),
        _ => None,
    }
}

/// The largest offset of stream `id` in `fs`.
pub open spec fn high(fs: Seq<Fr>, id: u64) -> nat
    decreases fs.len(),
{
    if fs.len() == 0 {
        0
    } else {
        let r = high(fs.drop_last(), id);
        let e = end_on(fs.last().f, id);
        if e > r {
            e
        } else {
            r
        }
    }
}

/// The sum over all streams of their largest offsets: what connection flow control counts (RFC 9000 §4.1).
pub open spec fn high_all(fs: Seq<Fr>) -> nat
    decreases fs.len(),
{
    if fs.len() == 0 {
        0
    } else {
        let q = fs.drop_last();
        high_all(q) + match stream_of(fs.last().f) {
            Some(id) => (high(fs, id) - high(q, id)) as nat,
            None => 0,
        }
    }
}

/// What the client lets us send on stream `id`, and in all.
pub open spec fn may_send(ev: Seq<SpecTlsEvent>, g: Seq<Fr>, id: u64) -> u64 {
    let t = their_tp(ev);
    max_stream_data(
        g,
        id,
        if id % 4 == 0 {
            t.initial_max_stream_data_bidi_local
        } else {
            t.initial_max_stream_data_uni
        },
    )
}

pub open spec fn may_send_all(ev: Seq<SpecTlsEvent>, g: Seq<Fr>) -> u64 {
    max_data(g, their_tp(ev).initial_max_data)
}

// =====================================================================================================================
// A. HTTP: what each stream we send on holds
// =====================================================================================================================

/// The bytes of stream `id` HTTP/3 has read, and whether to its end.
pub open spec fn h3_read(a: Seq<Act>, id: u64) -> (nat, bool)
    decreases a.len(),
{
    if a.len() == 0 {
        (0, false)
    } else {
        match a.last() {
            Act::Read { id: i, n, fin } if i == id => (n, fin),
            _ => h3_read(a.drop_last(), id),
        }
    }
}

/// The streams HTTP/3 has read.
pub open spec fn read_ids(a: Seq<Act>) -> Set<u64>
    decreases a.len(),
{
    if a.len() == 0 {
        Set::empty()
    } else {
        match a.last() {
            Act::Read { id, .. } => read_ids(a.drop_last()).insert(id),
            _ => read_ids(a.drop_last()),
        }
    }
}

pub open spec fn read_bytes(h: Seq<Ev>, a: Seq<Act>, id: u64) -> Seq<u8> {
    bytes_in(frames_in(h, a), id).take(h3_read(a, id).0 as int)
}

pub open spec fn read_ok(h: Seq<Ev>, a: Seq<Act>, id: u64, n: nat, fin: bool) -> bool {
    &&& h3_read(a, id).0 <= n <= bytes_in(frames_in(h, a), id).len() && !h3_read(a, id).1
    &&& fin ==> ended_at(frames_in(h, a), id, n)
}

/// The response to a request: 501 for the CONNECT this server does not implement (RFC 9110 §9.1), 421 for a scheme it
/// does not serve or an authority its certificate does not name (§15.5.20), else the handler's (`static_response`).
pub open spec fn reply(cfg: SpecConfig, q: SpecRequestHead) -> SpecResponse {
    match q {
        SpecRequestHead::Connect { .. } => empty_response(501),
        SpecRequestHead::Request(r) => if http_scheme(r.scheme) {
            spec_answer(cert_names(cfg), r)
        } else {
            empty_response(421)
        },
    }
}

/// The request the bytes read on stream `id` begin with (RFC 9114 §4.1, §7; RFC 9204).
pub open spec fn head_on(h: Seq<Ev>, a: Seq<Act>, id: u64) -> Option<SpecRequestHead> {
    let evs = rfc_request_stream(read_bytes(h, a, id), h3_read(a, id).1).0;
    if id % 4 == 0 && evs.len() > 0 {
        match evs[0] {
            SpecReqEvent::Head(q) => Some(q),
            _ => None,
        }
    } else {
        None
    }
}

/// A: what stream `id` may hold. A request stream holds the one response its request has; stream 3 is our control stream; we
/// open no other.
pub open spec fn answered(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64) -> bool {
    l.out.contains_key(id) && if id % 4 == 0 {
        head_on(h, a, id) matches Some(q) && response_wire(l.out[id], reply(cfg, q))
    } else {
        id == 3 && exists|gs: Seq<u64>| #[trigger] nonincreasing(gs) && l.out[3] == ctrl_preamble() + goaway_frames(gs)
    }
}

/// The GOAWAY identifiers our control stream has carried up to `n` bytes.
pub open spec fn goaways_in(l: Life, n: nat) -> Seq<u64> {
    choose|gs: Seq<u64>| (ctrl_preamble() + goaway_frames(gs)).is_prefix_of(l.out[3]) && (ctrl_preamble() + goaway_frames(gs)).len() <= n
        && forall|g2: Seq<u64>| (#[trigger] goaway_frames(g2)).len() > goaway_frames(gs).len() && (ctrl_preamble()
            + goaway_frames(g2)).is_prefix_of(l.out[3]) ==> (ctrl_preamble() + goaway_frames(g2)).len() > n
}

/// What HTTP/3 has read, for the RFC 9114 and 9204 errors (`rfc_h3_close`, `rfc_h3_abort`).
pub open spec fn h3_seen(h: Seq<Ev>, l: Life, a: Seq<Act>) -> RfcH3Trace {
    RfcH3Trace {
        req: Map::new(read_ids(a).filter(|id: u64| id % 4 == 0), |id: u64| read_bytes(h, a, id)),
        uni: Map::new(read_ids(a).filter(|id: u64| id % 4 == 2), |id: u64| read_bytes(h, a, id)),
        goaways: if l.out.contains_key(3) { goaways_in(l, high(frames_out(h, a), 3)) } else { Seq::empty() },
    }
}

// =====================================================================================================================
// D. Errors
// =====================================================================================================================

/// The connection IDs the client has issued and we have not been told to retire: their sequence numbers.
pub open spec fn their_seqs(g: Seq<Fr>) -> Set<u64>
    decreases g.len(),
{
    if g.len() == 0 {
        set![0u64]
    } else {
        let s = their_seqs(g.drop_last());
        match g.last().f {
            SpecFrame::NewConnectionId { seq, retire_prior_to, .. } => s.insert(seq).filter(
                |x: u64| x >= retire_prior_to,
            ),
            _ => s,
        }
    }
}

/// We have opened no stream with this server-initiated ID.
pub open spec fn never_opened(s: Seq<Fr>, id: u64) -> bool {
    forall|i: int| 0 <= i < s.len() ==> stream_of((#[trigger] s[i]).f) != Some(id)
}

/// The client may open no stream with this ID: it is at or past the limit we gave (RFC 9000 §4.6).
pub open spec fn past_streams(cfg: SpecConfig, s: Seq<Fr>, id: u64) -> bool {
    ||| id % 4 == 0 && id / 4 >= max_streams(s, true, cfg.params@.initial_max_streams_bidi)
    ||| id % 4 == 2 && id / 4 >= max_streams(s, false, cfg.params@.initial_max_streams_uni)
}

/// The final size of stream `id` is known to be `n`.
pub open spec fn final_size(g: Seq<Fr>, id: u64, n: nat) -> bool {
    ended_at(g, id, n) || exists|i: int| 0 <= i < g.len() && ((#[trigger] g[i]).f matches SpecFrame::ResetStream {
        stream_id,
        final_size,
        ..
    } && stream_id == id && final_size == n)
}

/// Data, or a final size, up to `e` on stream `id` breaks a rule with code `c`; `last`: it is the final size.
pub open spec fn data_broken(cfg: SpecConfig, g: Seq<Fr>, s: Seq<Fr>, id: u64, e: nat, last: bool, c: u64) -> bool {
    let window = if id % 4 == 0 {
        cfg.params@.initial_max_stream_data_bidi_remote
    } else {
        cfg.params@.initial_max_stream_data_uni
    };
    let more: nat = if e > high(g, id) { (e - high(g, id)) as nat } else { 0 };
    //= https://www.rfc-editor.org/rfc/rfc9000#section-19.8
    //# An endpoint MUST terminate the connection with error
    //# STREAM_STATE_ERROR if it receives a STREAM frame for a locally
    //# initiated stream that has not yet been created, or for a send-only
    //# stream.
    ||| c == STREAM_STATE_ERROR && (id % 4 == 3 || id % 4 == 1 && never_opened(s, id))
    //= https://www.rfc-editor.org/rfc/rfc9000#section-4.6
    //# An endpoint
    //# that receives a frame with a stream ID exceeding the limit it has
    //# sent MUST treat this as a connection error of type
    //# STREAM_LIMIT_ERROR; see Section 11 for details on error handling.
    ||| c == STREAM_LIMIT_ERROR && past_streams(cfg, s, id)
    //= https://www.rfc-editor.org/rfc/rfc9000#section-4.1
    //# A receiver MUST close the connection with an error of type
    //# FLOW_CONTROL_ERROR if the sender violates the advertised connection
    //# or stream data limits; see Section 11 for details on error handling.
    ||| c == FLOW_CONTROL_ERROR && id % 2 == 0 && (e > max_stream_data(s, id, window) || high_all(g) + more > max_data(
        s,
        cfg.params@.initial_max_data,
    ))
    //= https://www.rfc-editor.org/rfc/rfc9000#section-4.5
    //# Once a final size for a stream is known, it cannot change.  If a
    //# RESET_STREAM or STREAM frame is received indicating a change in the
    //# final size for the stream, an endpoint SHOULD respond with an error
    //# of type FINAL_SIZE_ERROR; see Section 11 for details on error
    //# handling.
    ||| c == FINAL_SIZE_ERROR && ((exists|n: nat| #[trigger] final_size(g, id, n) && (e > n || last && e != n)) || last && e
        < high(g, id))
}

/// A frame that names stream `id` without data: a stream of ours not created, one of the wrong direction, or past the limit.
pub open spec fn named_broken(cfg: SpecConfig, s: Seq<Fr>, id: u64, wrong_way: u64, c: u64) -> bool {
    ||| c == STREAM_STATE_ERROR && (id % 4 == wrong_way || id % 2 == 1 && never_opened(s, id))
    ||| c == STREAM_LIMIT_ERROR && past_streams(cfg, s, id)
}

/// Frame `x`, received after `g` when `s` had been sent, breaks a rule that ends the connection with `c`. What a
/// frame's own bytes break is `Act::Refused`'s.
pub open spec fn frame_broken(cfg: SpecConfig, g: Seq<Fr>, s: Seq<Fr>, x: Fr, c: u64) -> bool {
    match x.f {
        SpecFrame::Stream { stream_id, offset, data, fin } => data_broken(
            cfg,
            g,
            s,
            stream_id,
            (offset + data.len()) as nat,
            fin,
            c,
        ),
        SpecFrame::ResetStream { stream_id, final_size, .. } => data_broken(cfg, g, s, stream_id, final_size as nat, true, c),
        SpecFrame::StopSending { stream_id, .. } => named_broken(cfg, s, stream_id, 2, c),
        SpecFrame::MaxStreamData { stream_id, .. } => named_broken(cfg, s, stream_id, 2, c),
        SpecFrame::StreamDataBlocked { stream_id, .. } => named_broken(cfg, s, stream_id, 3, c),
        //= https://www.rfc-editor.org/rfc/rfc9000#section-13.1
        //# An endpoint SHOULD treat receipt of an acknowledgment for a packet it
        //# did not send as a connection error of type PROTOCOL_VIOLATION, if it
        //# is able to detect the condition.
        SpecFrame::Ack(a) => c == PROTOCOL_VIOLATION && exists|pn: u64| #[trigger] ack_contains(a, pn) && !(exists|i: int|
            0 <= i < s.len() && (#[trigger] s[i]).k == x.k && s[i].pn == pn),
        //= https://www.rfc-editor.org/rfc/rfc9000#section-19.15
        //# Receipt of the same frame multiple times MUST NOT be treated as a
        //# connection error.
        SpecFrame::NewConnectionId { seq, cid, .. } => {
            ||| c == PROTOCOL_VIOLATION && exists|i: int| 0 <= i < g.len() && ((#[trigger] g[i]).f matches
                SpecFrame::NewConnectionId { seq: q, cid: d, .. } && (q == seq) != (d == cid))
            ||| c == CONNECTION_ID_LIMIT_ERROR && their_seqs(g.push(x)).len() > cfg.params@.active_connection_id_limit
        },
        //= https://www.rfc-editor.org/rfc/rfc9000#section-19.16
        //# Receipt of a RETIRE_CONNECTION_ID frame containing a sequence number
        //# greater than any previously sent to the peer MUST be treated as a
        //# connection error of type PROTOCOL_VIOLATION.
        SpecFrame::RetireConnectionId(q) => c == PROTOCOL_VIOLATION && q > 0 && !(exists|i: int| 0 <= i < s.len() && ((
        #[trigger] s[i]).f matches SpecFrame::NewConnectionId { seq, .. } && seq >= q)),
        _ => false,
    }
}

/// One of the frames opened by act `n` breaks a rule with code `c`.
pub open spec fn act_broken(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, n: int, c: u64) -> bool {
    0 <= n < a.len() && a[n] is Opened && {
        let q = a.take(n);
        let all = frames_in(h, a.take(n + 1));
        let g = frames_in(h, q);
        exists|i: int| g.len() <= i < all.len() && frame_broken(cfg, all.take(i), frames_out(h, q), #[trigger] all[i], c)
    }
}

/// D: a violation that must end the connection, with the code it must end with; `app`: an HTTP/3 or QPACK error.
pub open spec fn broken(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, app: bool, c: u64) -> bool {
    if app {
        exists|id: u64| h3_read(a, id).0 > 0 && #[trigger] rfc_h3_close(h3_seen(h, l, a), id, h3_read(a, id).1, c)
    } else {
        let (_, ev, stop) = tls(h, cfg, l, a);
        ||| exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Refused { code, .. } && code == c)
        ||| exists|n: int| #[trigger] act_broken(h, cfg, a, n, c)
        //= https://www.rfc-editor.org/rfc/rfc9001#section-4.8
        //# A TLS alert is converted into a QUIC connection error.
        // `spec_on_crypto`'s errors are the converted codes, 0x0100 plus the alert.
        ||| stop == Some(c)
        //= https://www.rfc-editor.org/rfc/rfc9000#section-7.4
        //# An endpoint MUST treat receipt of a transport parameter with an
        //# invalid value as a connection error of type
        //# TRANSPORT_PARAMETER_ERROR.
        ||| peer_params(ev) matches Some(b) && match rfc_transport_params(b, true) {
            Err(e) => e == c,
            //= https://www.rfc-editor.org/rfc/rfc9000#section-7.3
            //# An endpoint MUST treat the following as a connection error of type
            //# TRANSPORT_PARAMETER_ERROR or PROTOCOL_VIOLATION:
            Ok(t) => c == TRANSPORT_PARAMETER_ERROR && t.initial_source_connection_id != Some(first_scid(a)),
        }
    }
}

/// The Source Connection ID of the client's first packet.
pub open spec fn first_scid(a: Seq<Act>) -> Seq<u8> {
    match a[0] {
        Act::Opened { p, .. } => p.scid,
        _ => Seq::empty(),
    }
}

/// An error an RFC lets us, but does not make us, end the connection with.
pub open spec fn may_close(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, app: bool, c: u64) -> bool {
    //= https://www.rfc-editor.org/rfc/rfc9000#section-7.5
    //# If an endpoint does not expand its buffer, it MUST close
    //# the connection with a CRYPTO_BUFFER_EXCEEDED error code.
    ||| !app && c == CRYPTO_BUFFER_EXCEEDED && exists|k: PacketKind, i: int| #![trigger crypto_chunks(frames_in(h, a), k)[i]]
        0 <= i < crypto_chunks(frames_in(h, a), k).len() && crypto_chunks(frames_in(h, a), k)[i].0 + crypto_chunks(frames_in(h, a), k)[i].1.len()
            > in_order_of(crypto_chunks(frames_in(h, a), k)).len() + 4096
    //= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
    //# If the total number of received packets that fail
    //# authentication within the connection, across all keys, exceeds the
    //# integrity limit for the selected AEAD, the endpoint MUST immediately
    //# close the connection with a connection error of type
    //# AEAD_LIMIT_REACHED and not process any more packets.
    ||| !app && c == AEAD_LIMIT_REACHED && (h.len() > integ_limit() || pkts(h, a).len() + 1 >= conf_limit())
    // An application that has nothing more to say (RFC 9114 §5.3).
    ||| app && c == h3::codes::H3_NO_ERROR
}

/// The connection is ending: a CONNECTION_CLOSE was sent, one was received, or its state is gone.
pub open spec fn closed_by_us(h: Seq<Ev>, a: Seq<Act>) -> Option<(bool, u64)>
    decreases a.len(),
{
    if a.len() == 0 {
        None
    } else {
        match closed_by_us(h, a.drop_last()) {
            Some(x) => Some(x),
            None => match a.last() {
                Act::Sent { ps, .. } => last_close(frames_of(0, arbitrary(), ps)),
                _ => None,
            },
        }
    }
}

/// The last CONNECTION_CLOSE in `fs`: of a datagram that repeats one close per level, the highest level's.
pub open spec fn last_close(fs: Seq<Fr>) -> Option<(bool, u64)>
    decreases fs.len(),
{
    if fs.len() == 0 {
        None
    } else {
        match fs.last().f {
            SpecFrame::ConnectionClose { app, error_code, .. } => Some((app, error_code)),
            _ => last_close(fs.drop_last()),
        }
    }
}

pub open spec fn closed_by_them(h: Seq<Ev>, a: Seq<Act>) -> bool {
    last_close(frames_in(h, a)) is Some
}

/// Something received must end the connection.
pub open spec fn must_close(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    exists|app: bool, c: u64| #[trigger] broken(h, cfg, l, a, app, c)
}

pub open spec fn ending(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    closed_by_us(h, a) is Some || closed_by_them(h, a) || must_close(h, cfg, l, a)
}

/// The connection may be closed with code `y` (`x`: an application's).
pub open spec fn reason_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: bool, y: u64) -> bool {
    &&& broken(h, cfg, l, a, x, y) || may_close(h, cfg, l, a, x, y) || closed_by_them(h, a) && !x && y == NO_ERROR
    &&& closed_by_us(h, a) matches Some(z) ==> z == (x, y) || !z.0 && z.1 == APPLICATION_ERROR && x
    // a violation is never passed over for a milder code
    &&& must_close(h, cfg, l, a) && !closed_by_them(h, a) ==> broken(h, cfg, l, a, x, y)
}

/// D: a CONNECTION_CLOSE carries a reason an RFC gives, and the same one each time.
pub open spec fn close_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, app: bool, c: u64) -> bool {
    if app {
        k is OneRtt && reason_ok(h, cfg, l, a, true, c)
    } else {
        //= https://www.rfc-editor.org/rfc/rfc9000#section-10.2.3
        //# A CONNECTION_CLOSE of type 0x1d MUST be replaced by a CONNECTION_CLOSE
        //# of type 0x1c when sending the frame in Initial or Handshake packets.
        reason_ok(h, cfg, l, a, false, c) || !(k is OneRtt) && c == APPLICATION_ERROR && exists|y: u64| #[trigger] reason_ok(
            h,
            cfg,
            l,
            a,
            true,
            y,
        )
    }
}

// =====================================================================================================================
// B. The wire: sent datagrams
// =====================================================================================================================

/// The bytes `ps` protect to (RFC 9001 §5.3, §5.4), one after another (RFC 9000 §12.2).
pub open spec fn wire(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ps: Seq<SpecOutPacket>, gens: Seq<nat>) -> Seq<u8>
    decreases ps.len(),
{
    if ps.len() == 0 || gens.len() != ps.len() {
        Seq::empty()
    } else {
        wire(h, cfg, l, a, ps.drop_last(), gens.drop_last()) + rfc_protect_g(
            ps.last(),
            keys_of(h, cfg, l, a, ps.last().kind, gens.last())->0.tx,
            gens.last() % 2 == 1,
        )
    }
}

/// `piece` is what `whole` holds from `offset`.
pub open spec fn is_piece(piece: Seq<u8>, whole: Seq<u8>, offset: u64) -> bool {
    offset + piece.len() <= whole.len() && piece == whole.subrange(offset as int, offset + piece.len())
}

/// Frame `f` may be sent in a packet of kind `k`; `s` holds the frames sent before it, its own datagram's included.
pub open spec fn frame_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, f: SpecFrame) -> bool {
    let g = frames_in(h, a);
    let (_, ev, _) = tls(h, cfg, l, a);
    match f {
        SpecFrame::Padding | SpecFrame::Ping => true,
        // C: the messages TLS wrote for this level, at their offsets
        SpecFrame::Crypto { offset, data } => is_piece(data, tls_messages(ev, level_of(k)), offset),
        // A, within the client's limits
        SpecFrame::Stream { stream_id, offset, data, fin } => {
            &&& answered(h, cfg, l, a, stream_id)
            &&& is_piece(data, l.out[stream_id], offset)
            &&& fin ==> stream_id % 4 == 0 && offset + data.len() == l.out[stream_id].len()
            &&& stream_id % 4 == 3 ==> stream_id / 4 < max_streams(g, false, their_tp(ev).initial_max_streams_uni)
            &&& offset + data.len() <= may_send(ev, g, stream_id)
            &&& high_all(s.push(Fr { k, pn, now: 0, peer: arbitrary(), f })) <= may_send_all(ev, g)
        },
        //= https://www.rfc-editor.org/rfc/rfc9000#section-13.1
        //# A packet MUST NOT be acknowledged until packet protection has been
        //# successfully removed and all frames contained in the packet have been
        //# processed.
        SpecFrame::Ack(x) => forall|n: u64| #[trigger] ack_contains(x, n) ==> was_opened(a, k, n),
        // the client asked (STOP_SENDING, RFC 9000 §3.5), or the request is one RFC 9114 has us abort
        SpecFrame::ResetStream { stream_id, error_code, final_size } => {
            &&& stream_id % 4 == 0 && final_size == high(s, stream_id)
            &&& rfc_h3_abort(h3_seen(h, l, a), stream_id, h3_read(a, stream_id).1, error_code) || exists|i: int|
                0 <= i < g.len() && (#[trigger] g[i]).f == (SpecFrame::StopSending { stream_id, error_code })
        },
        SpecFrame::StopSending { stream_id, error_code } => stream_id % 4 == 0 && h3_read(a, stream_id).0 > 0 && (
        error_code == h3::codes::H3_NO_ERROR && answered(h, cfg, l, a, stream_id) || rfc_h3_abort(
            h3_seen(h, l, a),
            stream_id,
            h3_read(a, stream_id).1,
            error_code,
        )),
        // credit never shrinks (RFC 9000 §4.1); what we grant is ours to choose, and `asleep_ok` has it granted in time
        SpecFrame::MaxData(m) => m >= max_data(s, cfg.params@.initial_max_data),
        SpecFrame::MaxStreamData { stream_id, max } => stream_id % 2 == 0 && !past_streams(cfg, s, stream_id) && max
            >= max_stream_data(s, stream_id, 0),
        SpecFrame::MaxStreams { bidi, max } => max >= max_streams(
            s,
            bidi,
            if bidi { cfg.params@.initial_max_streams_bidi } else { cfg.params@.initial_max_streams_uni },
        ),
        SpecFrame::DataBlocked(m) => m == may_send_all(ev, g),
        SpecFrame::StreamDataBlocked { stream_id, max } => l.out.contains_key(stream_id) && max == may_send(ev, g, stream_id),
        SpecFrame::StreamsBlocked { bidi, max } => !bidi && max == max_streams(g, false, their_tp(ev).initial_max_streams_uni),
        // a sequence number names one ID, and the client holds no more than it allows (RFC 9000 §5.1.1)
        SpecFrame::NewConnectionId { seq, cid, .. } => {
            &&& forall|i: int| 0 <= i < s.len() ==> ((#[trigger] s[i]).f matches SpecFrame::NewConnectionId { seq: q, cid: d, .. }
                ==> (q == seq) == (d == cid))
            &&& our_seqs(s, g).insert(seq).len() <= their_tp(ev).active_connection_id_limit
        },
        // an ID the client gave
        SpecFrame::RetireConnectionId(q) => q == 0 || exists|i: int| 0 <= i < g.len() && ((#[trigger] g[i]).f matches
            SpecFrame::NewConnectionId { seq, .. } && seq == q),
        SpecFrame::PathChallenge(x) => x.len() == 8,
        //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.2
        //# An endpoint MUST NOT send more than one PATH_RESPONSE frame in
        //# response to one PATH_CHALLENGE frame; see Section 13.3.
        SpecFrame::PathResponse(x) => times_in(s, f) < times_in(g, SpecFrame::PathChallenge(x)),
        SpecFrame::ConnectionClose { app, error_code, .. } => close_ok(h, cfg, l, a, k, app, error_code),
        SpecFrame::HandshakeDone => k is OneRtt && hs_complete(h, cfg, l, a),
    }
}

pub open spec fn times_in(fs: Seq<Fr>, f: SpecFrame) -> nat
    decreases fs.len(),
{
    if fs.len() == 0 {
        0
    } else {
        times_in(fs.drop_last(), f) + if fs.last().f == f { 1nat } else { 0 }
    }
}

/// The sequence numbers of the IDs we issued and the client has not retired.
pub open spec fn our_seqs(s: Seq<Fr>, g: Seq<Fr>) -> Set<u64> {
    seqs_issued(s).filter(|q: u64| !(exists|i: int| 0 <= i < g.len() && (#[trigger] g[i]).f == SpecFrame::RetireConnectionId(q)))
}

/// Every sequence number issued: 0, the ID of our first packets, and NEW_CONNECTION_ID's.
pub open spec fn seqs_issued(s: Seq<Fr>) -> Set<u64>
    decreases s.len(),
{
    if s.len() == 0 {
        set![0u64]
    } else {
        match s.last().f {
            SpecFrame::NewConnectionId { seq, .. } => seqs_issued(s.drop_last()).insert(seq),
            _ => seqs_issued(s.drop_last()),
        }
    }
}

/// The client's connection ID in our headers: the one its first packet carried, or one it issued.
pub open spec fn theirs(g: Seq<Fr>, a: Seq<Act>, c: Seq<u8>) -> bool {
    c == first_scid(a) || exists|i: int| 0 <= i < g.len() && ((#[trigger] g[i]).f matches SpecFrame::NewConnectionId { cid, .. }
        && cid == c)
}

/// Packet `j` of `ps` is well-formed and may be sent.
pub open spec fn packet_allowed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>,
    gens: Seq<nat>, j: int) -> bool {
    let p = ps[j];
    let s = frames_out(h, a) + frames_of(now, to, ps.take(j));
    &&& protect_ok(p)
    // the keys are ones the client has, or gets from the handshake bytes sent before
    &&& keys_of(h, cfg, l, a, p.kind, gens[j]) is Some && !discarded(h, cfg, l, a, p.kind)
    &&& gen_ok(h, cfg, l, a, p, gens[j])
    //= https://www.rfc-editor.org/rfc/rfc9000#section-12.3
    //# A QUIC endpoint MUST NOT reuse a packet number within the same packet
    //# number space in one connection.
    &&& forall|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).k == p.kind ==> pkts(h, a)[i].pn < p.pn
    &&& forall|i: int| 0 <= i < j ==> (#[trigger] ps[i]).kind != p.kind && ps[i].dcid == p.dcid
    &&& theirs(frames_in(h, a), a, p.dcid)
    &&& p.kind is OneRtt || tp_ok(h, cfg, l, p.scid)
    &&& forall|i: int| 0 <= i < p.frames.len() ==> frame_ok(
        h,
        cfg,
        l,
        a,
        s + frs(p.kind, p.pn, now, to, p.frames.take(i)),
        p.kind,
        p.pn,
        #[trigger] p.frames[i],
    )
}

/// The highest key generation used on 1-RTT packets sent, and opened.
pub open spec fn gen_sent(a: Seq<Act>) -> nat
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        let r = gen_sent(a.drop_last());
        match a.last() {
            Act::Sent { ps, gens, .. } if ps.len() > 0 && gens.len() == ps.len() && ps.last().kind is OneRtt && gens.last() > r => gens.last(),
            _ => r,
        }
    }
}

pub open spec fn gen_got(a: Seq<Act>) -> nat
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        let r = gen_got(a.drop_last());
        match a.last() {
            Act::Opened { gen, p, .. } if p.kind is OneRtt && gen > r => gen,
            _ => r,
        }
    }
}

/// A packet sent with key generation `n` is acknowledged.
pub open spec fn gen_acked(a: Seq<Act>, n: nat) -> bool {
    exists|i: int, j: int| #![trigger a[i]->Sent_ps[j]]
        0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && a[i]->Sent_ps[j].kind is OneRtt
            && a[i]->Sent_gens[j] == n && is_acked(a, PacketKind::OneRtt, a[i]->Sent_ps[j].pn)
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.1
//# An endpoint MUST NOT initiate a key update prior to having confirmed
//# the handshake (Section 4.1.2).  An endpoint MUST NOT initiate a
//# subsequent key update unless it has received an acknowledgment for a
//# packet that was sent protected with keys from the current key phase.
/// The key generation of a 1-RTT packet: the last one used or opened, or a new one when it may be begun.
pub open spec fn gen_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecOutPacket, g: nat) -> bool {
    p.kind is OneRtt ==> {
        let n = if gen_got(a) > gen_sent(a) { gen_got(a) } else { gen_sent(a) };
        g == n || g == n + 1 && hs_complete(h, cfg, l, a) && gen_acked(a, n)
    }
}

/// B: the datagram `h[at]` is these packets, and may be sent.
pub open spec fn sent_allowed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>) -> bool {
    let to = ev_peer(h[at]);
    let now = ev_now(h[at]);
    let d = ev_data(h[at]);
    let some = exists|i: int| 0 <= i < ps.len() && eliciting((#[trigger] ps[i]).frames);
    let ends = ending(h, cfg, l, a);
    &&& 0 <= at < h.len() && h[at] is Sent && now == time_of(h, a)
    &&& ps.len() > 0 && gens.len() == ps.len()
    &&& d == wire(h, cfg, l, a, ps, gens)
    // everything the account rests on happened before
    &&& forall|i: int| 0 <= i < a.len() ==> before(#[trigger] a[i], at)
    &&& forall|j: int| 0 <= j < ps.len() ==> packet_allowed(h, cfg, l, a, now, to, ps, #[trigger] gens_at(gens, j), j)
    &&& forall|j: int| 0 <= j < ps.len() ==> fresh_ok(h, at, #[trigger] ps[j])
    // sizes (RFC 9000 §14.1)
    &&& d.len() <= quic::datagram::MAX_DATAGRAM && d.len() <= their_tp(tls(h, cfg, l, a).1).max_udp_payload_size
    &&& (exists|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is Initial && eliciting(ps[i].frames)) ==> d.len()
        >= MIN_INITIAL_DATAGRAM
    // only to an address the client has used, and to one not validated at most three times what came from it
    &&& exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at: b, .. } && ev_peer(h[b]) == to || a[i]
        is Refused && ev_peer(h[a[i]->Refused_at]) == to)
    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.3
    //# If the recipient permits the migration, it MUST send subsequent
    //# packets to the new peer address and MUST initiate path validation
    //# (Section 8.2) to verify the peer's ownership of the address if
    //# validation is not already underway.
    &&& to == current_path(h, a) || forall|i: int| 0 <= i < ps.len() ==> probing((#[trigger] ps[i]).frames)
    &&& !validated(h, a, to) ==> bytes_to(h, a, to) + d.len() <= 3 * bytes_from(h, l, a, at as nat, to)
    //= https://www.rfc-editor.org/rfc/rfc9002#section-7
    //# An endpoint MUST NOT send a packet if it would cause bytes_in_flight
    //# (see Appendix B.2) to be larger than the congestion window, unless
    //# the packet is sent on a PTO timer expiration (see Section 6.2) or
    //# when entering recovery (see Section 7.3.2).
    &&& some ==> flight_bytes(h, cfg, l, a, to) + d.len() <= cc(h, a, to).cwnd || probes(h, a) > 0
    // D: once it is ending, only its close, and at most one if the client closed (RFC 9000 §10.2.2)
    &&& ends ==> forall|i: int, j: int| #![trigger ps[i].frames[j]]
        0 <= i < ps.len() && 0 <= j < ps[i].frames.len() ==> ps[i].frames[j] is ConnectionClose
    &&& closed_by_them(h, a) ==> closed_by_us(h, a) is None
}

/// `x` was drawn by the operating system's random source before `h[at]`.
pub open spec fn was_drawn(h: Seq<Ev>, at: int, x: Seq<u8>) -> bool {
    exists|q: int, o: int| #![trigger ev_rand(h[q]).subrange(o, o + x.len())]
        0 <= q < at && 0 <= o && o + x.len() <= ev_rand(h[q]).len() && ev_rand(h[q]).subrange(o, o + x.len()) == x
}

pub open spec fn ev_rand(e: Ev) -> Seq<u8> {
    match e {
        Ev::Rand { bytes } => bytes,
        _ => Seq::empty(),
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.1
//# The endpoint MUST use unpredictable data in every PATH_CHALLENGE
//# frame so that it can associate the peer's response with the
//# corresponding PATH_CHALLENGE.
/// Connection IDs, reset tokens (RFC 9000 §5.1, §10.3) and path challenges are random.
pub open spec fn fresh_ok(h: Seq<Ev>, at: int, p: SpecOutPacket) -> bool {
    &&& p.kind is OneRtt || was_drawn(h, at, p.scid)
    &&& forall|i: int| 0 <= i < p.frames.len() ==> match #[trigger] p.frames[i] {
        SpecFrame::NewConnectionId { cid, reset_token, .. } => was_drawn(h, at, cid) && was_drawn(h, at, reset_token),
        SpecFrame::PathChallenge(x) => was_drawn(h, at, x),
        _ => true,
    }
}

/// Act `x` rests on nothing after `h[at]`.
pub open spec fn before(x: Act, at: int) -> bool {
    match x {
        Act::Tick { at: b } => b < at,
        Act::Opened { at: b, .. } => b < at,
        Act::Refused { at: b, .. } => b < at,
        Act::Tls { rand, .. } => rand < at,
        Act::Sent { at: b, .. } => b < at,
        _ => true,
    }
}

pub open spec fn gens_at(gens: Seq<nat>, j: int) -> Seq<nat> {
    gens
}

// =====================================================================================================================
// E. Progress: the server never sleeps while it owes something it may send, nor past a time at which it must act
// =====================================================================================================================

/// The path the connection is on: the address the newest 1-RTT packet came from (RFC 9000 §9.3), else the first's.
pub open spec fn current_path(h: Seq<Ev>, a: Seq<Act>) -> Addr
    decreases a.len(),
{
    if a.len() == 0 {
        arbitrary()
    } else {
        match a.last() {
            Act::Opened { at, p, .. } if a.len() == 1 || p.kind is OneRtt && !probing(p.frames) && largest_opened(a, p.kind) == Some(
                p.pn,
            ) => ev_peer(h[at]),
            _ => current_path(h, a.drop_last()),
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.1
//# PATH_CHALLENGE, PATH_RESPONSE, NEW_CONNECTION_ID, and PADDING frames
//# are "probing frames", and all other frames are "non-probing frames".
pub open spec fn probing(fs: Seq<SpecFrame>) -> bool {
    forall|i: int| 0 <= i < fs.len() ==> (#[trigger] fs[i]) is PathChallenge || fs[i] is PathResponse || fs[i] is NewConnectionId
        || fs[i] is Padding
}

/// Nothing but the client's silence keeps a full datagram from going out: the window, the burst limit and the
/// amplification limit all have room.
pub open spec fn may_go(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    let to = current_path(h, a);
    &&& flight_bytes(h, cfg, l, a, to) + MIN_INITIAL_DATAGRAM <= cc(h, a, to).cwnd
    &&& burst(a) + MIN_INITIAL_DATAGRAM <= BURST
    &&& validated(h, a, to) || bytes_to(h, a, to) + MIN_INITIAL_DATAGRAM <= 3 * bytes_from(h, l, a, h.len(), to)
}

/// A packet that is not lost carries what `carries` looks for.
pub open spec fn carried_by(h: Seq<Ev>, a: Seq<Act>, carries: spec_fn(Fr) -> bool) -> bool {
    exists|i: int| 0 <= i < frames_out(h, a).len() && carries(#[trigger] frames_out(h, a)[i]) && !is_lost(a, frames_out(h, a)[i].k, frames_out(h, a)[i].pn)
}

/// Byte `o` of stream `id` (or its end) is owed: never sent, or sent only in packets that were lost.
pub open spec fn owes_stream(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, l: Life, id: u64, o: nat) -> bool {
    &&& answered(h, cfg, l, a, id) && !stream_stopped(h, a, id)
    &&& if id == 3 { o < ctrl_preamble().len() } else { o <= l.out[id].len() }
    &&& !carried_by(
        h,
        a,
        |x: Fr| x.f matches SpecFrame::Stream { stream_id, offset, data, fin } && stream_id == id && offset <= o && (o < offset
            + data.len() || fin && o == offset + data.len()),
    )
}

/// We reset stream `id`, or the client asked us to stop.
pub open spec fn stream_stopped(h: Seq<Ev>, a: Seq<Act>, id: u64) -> bool {
    ||| exists|i: int| 0 <= i < frames_out(h, a).len() && ((#[trigger] frames_out(h, a)[i]).f matches SpecFrame::ResetStream { stream_id, .. }
        && stream_id == id)
    ||| exists|i: int| 0 <= i < frames_in(h, a).len() && ((#[trigger] frames_in(h, a)[i]).f matches SpecFrame::StopSending { stream_id, .. }
        && stream_id == id)
}

/// The client's flow control lets byte `o` of stream `id` go.
pub open spec fn has_credit(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, o: nat) -> bool {
    let ev = tls(h, cfg, l, a).1;
    let s = frames_out(h, a);
    ||| o < high(s, id)
    ||| o < may_send(ev, frames_in(h, a), id) && high_all(s) < may_send_all(ev, frames_in(h, a)) && (id % 4 == 3 ==> id / 4 < max_streams(
        frames_in(h, a),
        false,
        their_tp(ev).initial_max_streams_uni,
    ))
    // the end alone needs no credit
    ||| o == l.out[id].len() && o == high(s, id)
}

pub open spec fn owes_crypto(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, o: nat) -> bool {
    &&& o < tls_messages(tls(h, cfg, l, a).1, level_of(k)).len() && !discarded(h, cfg, l, a, k)
    &&& !carried_by(h, a, |x: Fr| x.k == k && (x.f matches SpecFrame::Crypto { offset, data } && offset <= o < offset + data.len()))
}

/// HANDSHAKE_DONE is owed until a packet not lost carries it (RFC 9001 §4.1.2).
pub open spec fn owes_done(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    hs_complete(h, cfg, l, a) && !carried_by(h, a, |x: Fr| x.f is HandshakeDone)
}

/// The ack-eliciting packet opened by act `i` is in no ACK frame sent.
pub open spec fn unacked(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int) -> bool {
    a[i] matches Act::Opened { p, .. } && eliciting(p.frames) && !discarded(h, cfg, l, a, p.kind) && !(exists|j: int|
        0 <= j < frames_out(h, a).len() && (#[trigger] frames_out(h, a)[j]).k == p.kind && (frames_out(h, a)[j].f matches SpecFrame::Ack(x)
            && ack_contains(x, p.pn)))
}

/// Everything the connection may be waiting for with the client silent, and when: `t` is a time by which it must act.
pub open spec fn due_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int) -> bool {
    if ending(h, cfg, l, a) {
        end_at(h, cfg, l, a) == Some(t)
    } else {
        // the probe timeout (RFC 9002 §6.2), which waits for no 1-RTT packet before the handshake is confirmed and is not
        // set while the amplification limit leaves nothing to send
        ||| exists|k: PacketKind| #[trigger] pto_at(h, cfg, l, a, k) == Some(t) && (k is OneRtt ==> hs_complete(h, cfg, l, a)) && (
        validated(h, a, current_path(h, a)) || may_go(h, cfg, l, a))
        // a packet passed by an acknowledged one is lost in time (§6.1.2)
        ||| exists|i: int| 0 <= i < pkts(h, a).len() && passed_by(a, #[trigger] pkts(h, a)[i], 1) && outstanding(
            h,
            cfg,
            l,
            a,
            pkts(h, a)[i],
        ) && t == pkts(h, a)[i].time + loss_delay_spec(rtt(h, cfg, l, a, pkts(h, a)[i].to))
        // an acknowledgement goes out within our max_ack_delay, at once before the handshake is confirmed (RFC 9000 §13.2.1)
        ||| exists|i: int| 0 <= i < a.len() && #[trigger] unacked(h, cfg, l, a, i) && t == time_of(h, a.take(i)) + if a[i]->Opened_p.kind
            is OneRtt { cfg.params@.max_ack_delay * 1000 } else { 0 }
        // the idle timeout (RFC 9000 §10.1)
        ||| idle_at(h, cfg, l, a) == Some(t)
    }
}

/// Three times the current PTO, the closing and draining periods (RFC 9000 §10.2).
pub open spec fn three_ptos(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> int {
    3 * rtt_base(rtt(h, cfg, l, a, current_path(h, a)), their_mad(tls(h, cfg, l, a).1), PacketKind::OneRtt)
}

/// The first act after which the connection is ending.
pub open spec fn end_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> Option<int>
    decreases a.len(),
{
    if a.len() == 0 {
        None
    } else {
        match end_at(h, cfg, l, a.drop_last()) {
            Some(t) => Some(t),
            None => if ending(h, cfg, l, a) {
                Some(time_of(h, a) + three_ptos(h, cfg, l, a))
            } else {
                None
            },
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.1
//# An endpoint restarts its idle timer when a packet from its peer is
//# received and processed successfully.  An endpoint also restarts its
//# idle timer when sending an ack-eliciting packet if no other ack-
//# eliciting packets have been sent since last receiving and processing
//# a packet.
pub open spec fn last_active(h: Seq<Ev>, a: Seq<Act>) -> u64
    decreases a.len(),
{
    if a.len() == 0 {
        0
    } else {
        let q = a.drop_last();
        match a.last() {
            Act::Opened { .. } => time_of(h, a),
            Act::Sent { at, ps, .. } if (exists|i: int| 0 <= i < ps.len() && eliciting((#[trigger] ps[i]).frames))
                && !eliciting_since(q) => ev_now(h[at]),
            _ => last_active(h, q),
        }
    }
}

/// An ack-eliciting datagram was sent since the last packet opened.
pub open spec fn eliciting_since(a: Seq<Act>) -> bool
    decreases a.len(),
{
    a.len() > 0 && match a.last() {
        Act::Opened { .. } => false,
        Act::Sent { ps, .. } => (exists|i: int| 0 <= i < ps.len() && eliciting((#[trigger] ps[i]).frames)) || eliciting_since(
            a.drop_last(),
        ),
        _ => eliciting_since(a.drop_last()),
    }
}

/// The idle timeout: the smaller of the two advertised, a zero standing for none, but at least three PTOs.
pub open spec fn idle_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> Option<int> {
    let x = cfg.params@.max_idle_timeout;
    let y = their_tp(tls(h, cfg, l, a).1).max_idle_timeout;
    let m = if x == 0 { y } else if y == 0 || x < y { x } else { y };
    if m == 0 {
        None
    } else {
        Some(last_active(h, a) + if m * 1000 < three_ptos(h, cfg, l, a) { three_ptos(h, cfg, l, a) } else { m * 1000 })
    }
}

/// The state is dropped only once the connection's end is over, or it has been idle too long.
pub open spec fn gone_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    ||| end_at(h, cfg, l, a) matches Some(t) && t <= time_of(h, a)
    ||| idle_at(h, cfg, l, a) matches Some(t) && t <= time_of(h, a)
}

/// The pool `h[at]` drew held too few fresh connection IDs (`starved`, over the IDs of the connections `ls`): more than
/// `DRAW_K` of its 8-byte draws are in use already or equal one another.
pub open spec fn unlucky(h: Seq<Ev>, ls: Seq<Life>, at: int) -> bool {
    h[at] matches Ev::Rand { bytes } && vstd::set_lib::set_int_range(0, n_cands()).filter(
        |c: int| (exists|j: int| 0 <= j < ls.len() && #[trigger] ours(h, ls[j], ls[j].acts, cand(bytes, c))) || exists|c2: int|
            0 <= c2 < n_cands() && c2 != c && #[trigger] cand(bytes, c2) == cand(bytes, c),
    ).len() > DRAW_K
}

/// The packets of the datagram `h[at]` that open were opened. A server may pass over a datagram from an address new to
/// the connection (RFC 9000 §9: it said disable_active_migration) and one that came with a pool of random bytes that
/// held no fresh connection IDs. The acts done before it was taken up are `a`, those by the end of its turn `b`.
pub open spec fn all_opened(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int) -> bool {
    forall|off: nat, k: PacketKind, g: nat, p: SpecPlain|
        #![trigger unprotected(h, cfg, l, a, ev_data(h[at]), off, k, g, largest_opened(a, k)), taken_ok(h, cfg, l, a, at, off, g, a.len(), p)]
        taken_ok(h, cfg, l, a, at, off, g, a.len(), p) && p.kind == k && (unprotected(
            h,
            cfg,
            l,
            a,
            ev_data(h[at]),
            off,
            k,
            g,
            largest_opened(a, k),
        ) matches Ok((Some(q), _)) && q == p) ==> was_opened(b, k, p.pn) || ending(h, cfg, l, b)
}

pub open spec fn known_addr(h: Seq<Ev>, a: Seq<Act>, x: Addr) -> bool {
    exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, .. } && ev_peer(h[at]) == x)
}

/// E: what holds when the server, having done `a` for this connection, waits for a datagram until `until` (`None`: with
/// no limit). `h` is the history so far.
pub open spec fn asleep_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>) -> bool {
    let g = frames_in(h, a);
    let ev = tls(h, cfg, l, a).1;
    // it wakes in time
    &&& forall|t: int| #[trigger] due_at(h, cfg, l, a, t) ==> (until matches Some(u) && u <= t)
    &&& ending(h, cfg, l, a) || {
        // everything received has been used: by TLS, by HTTP/3, by loss detection
        &&& forall|lv: Level| #[trigger] tls_fed(a, lv) == in_order_of(crypto_chunks(g, kind_at(lv))).len() || tls(h, cfg, l, a).2 is Some
        &&& forall|id: u64| id % 2 == 0 ==> (#[trigger] h3_read(a, id)).0 == bytes_in(g, id).len() && (ended_at(g, id, h3_read(a, id).0)
            ==> h3_read(a, id).1)
        &&& forall|i: int| 0 <= i < pkts(h, a).len() && ack_got(h, a, (#[trigger] pkts(h, a)[i]).k, pkts(h, a)[i].pn) ==> !outstanding(
            h,
            cfg,
            l,
            a,
            pkts(h, a)[i],
        )
        &&& forall|to: Addr, i: int, j: int| #[trigger] persistent_loss(h, cfg, l, a, to, i, j) ==> exists|n: int| 0 <= n < a.len()
            && (#[trigger] a[n]) == (Act::Persist { to }) && n > i
        // every request that is here has its response, unless RFC 9114 has the stream aborted
        &&& forall|id: u64| (#[trigger] head_on(h, a, id)) is Some && !stream_stopped(h, a, id) ==> answered(h, cfg, l, a, id)
        // and nothing that may go is kept
        &&& may_go(h, cfg, l, a) ==> {
            &&& forall|id: u64, o: nat| #![trigger owes_stream(h, cfg, a, l, id, o)]
                hs_complete(h, cfg, l, a) && has_credit(h, cfg, l, a, id, o) ==> !owes_stream(h, cfg, a, l, id, o)
            &&& forall|k: PacketKind, o: nat| !#[trigger] owes_crypto(h, cfg, l, a, k, o)
            &&& !owes_done(h, cfg, l, a)
            &&& forall|x: Seq<u8>| times_in(frames_out(h, a), SpecFrame::PathResponse(x)) >= #[trigger] times_in(g, SpecFrame::PathChallenge(x))
        }
    }
}

// =====================================================================================================================
// The account of a history
// =====================================================================================================================

/// Act `x`, after `a`.
pub open spec fn act_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act) -> bool {
    &&& a.len() == 0 ==> match x {
        // RFC 9000 §7.2, §14.1: a connection begins with a client's Initial, in a datagram of at least 1200 bytes
        Act::Opened { at, off, p, .. } => off == 0 && p.kind is Initial && p.dcid == l.odcid && l.odcid.len() >= 8 && ev_data(
            h[at],
        ).len() >= MIN_INITIAL_DATAGRAM,
        Act::Refused { at, off, .. } => off == 0 && ev_data(h[at]).len() >= MIN_INITIAL_DATAGRAM,
        _ => false,
    }
    &&& a.len() > 0 ==> !(a.last() is Gone)
    &&& match x {
        Act::Tick { at } => 0 <= at < h.len() && h[at] is Clock,
        Act::Opened { at, off, gen, seen, p } => opened_ok(h, cfg, l, a, at, off, gen, seen, p),
        Act::Refused { at, off, gen, seen, code } => refused_ok(h, cfg, l, a, at, off, gen, seen, code),
        Act::Tls { level, data, rand } => tls_ok(h, a, level, data, rand),
        Act::Read { id, n, fin } => id % 2 == 0 && read_ok(h, a, id, n, fin),
        Act::Acked { k, pn, .. } => find_pkt(pkts(h, a), k, pn) is Some && !is_acked(a, k, pn) && ack_got(h, a, k, pn),
        Act::Lost { k, pn } => lost_ok(h, cfg, l, a, k, pn),
        Act::Pto { k } => pto_at(h, cfg, l, a, k) matches Some(t) && t <= time_of(h, a),
        Act::Persist { to } => exists|i: int, j: int| #[trigger] persistent_loss(h, cfg, l, a, to, i, j),
        Act::Sent { at, ps, gens } => sent_allowed(h, cfg, l, a, at, ps, gens),
        Act::Gone => gone_ok(h, cfg, l, a),
    }
}

/// The history position an act takes from: each datagram belongs to one connection.
pub open spec fn takes(x: Act, at: int) -> bool {
    match x {
        Act::Opened { at: b, .. } => b == at,
        Act::Refused { at: b, .. } => b == at,
        Act::Sent { at: b, .. } => b == at,
        _ => false,
    }
}

/// The acts done before the clock read `h[at]`.
pub open spec fn until_tick(l: Life, at: int) -> Option<Seq<Act>> {
    if exists|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at }) {
        Some(l.acts.take(choose|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at })))
    } else {
        None
    }
}

/// The last clock read at or before `h[at]`.
pub open spec fn tick_of(h: Seq<Ev>, at: int) -> int
    decreases at,
{
    if at <= 0 {
        0
    } else if h[at] is Clock {
        at
    } else {
        tick_of(h, at - 1)
    }
}

/// One connection's account: every act is right after those before it, every clock read of its life is there, and at
/// each of them the wait it ended was allowed.
pub open spec fn life_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    &&& l.acts.len() > 0
    &&& forall|i: int| 0 <= i < l.acts.len() ==> act_ok(h, cfg, l, l.acts.take(i), #[trigger] l.acts[i])
    &&& forall|i: int, j: int| 0 <= i < j < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Tick { at } ==> ((
    #[trigger] l.acts[j]) matches Act::Tick { at: b } ==> at < b))
    &&& forall|at: int| born(l) < at < h.len() && #[trigger] h[at] is Clock ==> until_tick(l, at) is Some || l.acts.last() is Gone
    &&& forall|at: int| 0 <= at < h.len() ==> ((#[trigger] h[at]) matches Ev::Clock { slept: Some(until), .. } ==> (until_tick(l, at)
        matches Some(a) ==> asleep_ok(h.take(at), cfg, l, a, until)))
}

/// The position of the datagram that began the connection.
pub open spec fn born(l: Life) -> int {
    match l.acts[0] {
        Act::Opened { at, .. } => at,
        Act::Refused { at, .. } => at,
        _ => 0,
    }
}

/// The lives not over when `h[at]` is received; of those, the ones whose handshake is not complete.
pub open spec fn alive(h: Seq<Ev>, ls: Seq<Life>, at: int) -> Set<int> {
    vstd::set_lib::set_int_range(0, ls.len() as int).filter(
        |j: int| born(ls[j]) < at && !(before_gone(ls[j]) matches Some(a) && a < tick_of(h, at)),
    )
}

/// The last clock read of a life that is over.
pub open spec fn before_gone(l: Life) -> Option<int> {
    if l.acts.len() > 0 && l.acts.last() is Gone {
        last_tick(l.acts)
    } else {
        None
    }
}

pub open spec fn last_tick(a: Seq<Act>) -> Option<int>
    decreases a.len(),
{
    if a.len() == 0 {
        None
    } else {
        match a.last() {
            Act::Tick { at } => Some(at),
            _ => last_tick(a.drop_last()),
        }
    }
}

/// The first clock read after `h[at]`, or the history's end.
pub open spec fn next_clock(h: Seq<Ev>, at: int) -> int
    decreases h.len() - at,
{
    if at + 1 >= h.len() || h[at + 1] is Clock {
        at + 1
    } else {
        next_clock(h, at + 1)
    }
}

/// The acts done by the end of the turn that received `h[at]`.
pub open spec fn in_turn(h: Seq<Ev>, l: Life, at: int) -> Seq<Act> {
    match until_tick(l, next_clock(h, at)) {
        Some(a) => a,
        None => l.acts,
    }
}

/// The datagram `h[at]` opens a connection: a client Initial that names no connection of ours and opens with the keys
/// its connection ID gives.
pub open spec fn opens_conn(h: Seq<Ev>, ls: Seq<Life>, at: int) -> bool {
    let d = ev_data(h[at]);
    &&& d.len() >= MIN_INITIAL_DATAGRAM
    &&& dcid_of(d) matches Some(c) && c.len() >= 8 && {
        &&& forall|j: int| 0 <= j < ls.len() && born(#[trigger] ls[j]) < at ==> !ours(h, ls[j], ls[j].acts, c)
        &&& rfc_unprotect(d, seq![Some(rfc_initial_keys(c)), None, None], seq![None, None, None]) matches Ok((Some(p), _))
            && p.kind is Initial
    }
}

/// The unsupported-version datagram `h[at]` names no connection of ours.
pub open spec fn names_none(h: Seq<Ev>, ls: Seq<Life>, at: int) -> bool {
    rfc_header(ev_data(h[at]), quic::cid::LOCAL_CID_LEN as nat) matches Some(SpecHeader::UnsupportedVersion { dcid, .. })
        && forall|j: int| 0 <= j < ls.len() ==> !ours(h, #[trigger] ls[j], ls[j].acts, dcid)
}

/// The turns in which a connection that has something to do may be passed over for others.
pub open spec fn stall_turns() -> nat {
    1024
}

/// E: a connection with something to do at the clock read `h[c[m]]` (it could not have slept until then) does something
/// within `stall_turns()` turns, whatever the other connections do; turns whose random pool was no use do not count.
pub open spec fn moves(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, m: int) -> bool {
    let c = clocks(h);
    let n = m + stall_turns();
    (until_tick(ls[j], c[m]) matches Some(a) && !(a.last() is Gone) && !asleep_ok(h.take(c[m]), cfg, ls[j], a, Some(ev_now(h[c[m]])))
        && forall|q: int| c[m] <= q < c[n] ==> !#[trigger] unlucky(h, ls, q)) ==> exists|i: int|
        until_tick(ls[j], c[m])->0.len() <= i < in_turn(h, ls[j], c[n]).len() && !((#[trigger] ls[j].acts[i]) is Tick)
}

/// The history has one clock: each read is the larger of the time read and the last one, and what a turn receives and
/// sends has its turn's time.
pub open spec fn clock_ok(h: Seq<Ev>, at: int) -> bool {
    match h[at] {
        Ev::Clock { read, now, .. } => {
            let last = ev_now(h[tick_of(h, at - 1)]);
            now == if read > last { read } else { last }
        },
        Ev::Recv { now, .. } | Ev::Sent { now, .. } => h[tick_of(h, at)] is Clock && now == ev_now(h[tick_of(h, at)]),
        Ev::Start { .. } => at == 0,
        _ => true,
    }
}

/// T: every event of the history keeps to the one clock.
pub open spec fn one_clock(h: Seq<Ev>) -> bool {
    forall|at: int| 0 <= at < h.len() ==> #[trigger] clock_ok(h, at)
}

/// The two connections never give TLS the same random draw.
pub open spec fn rand_apart(x: Life, y: Life) -> bool {
    forall|i: int, j: int| #![trigger x.acts[i], y.acts[j]]
        0 <= i < x.acts.len() && 0 <= j < y.acts.len() ==> (x.acts[i] matches Act::Tls { rand: p, .. } ==> (y.acts[j] matches Act::Tls {
            rand: q,
            ..
        } ==> p != q))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-17.2.5.1
//# This value MUST NOT be equal to the Destination
//# Connection ID field of the packet sent by the client.
/// The datagram `h[at]` is the Retry (RFC 9000 §8.1.2, §17.2.5) to the client Initial `h[at - 1]`, which names no
/// connection of ours and carries no token of ours: back to the address it came from, a new random connection ID, a
/// token only that address can use, and no more bytes than came (§8.1).
pub open spec fn retry_ok(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int) -> bool {
    let d = ev_data(h[at - 1]);
    let from = ev_peer(h[at - 1]);
    let e = (retry_stamp(ev_now(h[at])) + retry_ttl_us()) as u64;
    &&& at > 0 && h[at - 1] is Recv && ev_peer(h[at]) == from && ev_data(h[at]).len() <= d.len()
    &&& d.len() >= MIN_INITIAL_DATAGRAM && token_in(h, cfg, at - 1) is NotOurs
    &&& initial_of(d) matches Some((dcid, scid, _)) && {
        &&& forall|j: int| 0 <= j < ls.len() && born(#[trigger] ls[j]) < at ==> !ours(h, ls[j], ls[j].acts, dcid)
        &&& exists|c: Seq<u8>| #[trigger] was_drawn(h, at, c) && c.len() == quic::cid::LOCAL_CID_LEN && c != dcid && ev_data(h[at])
            == rfc_retry_packet(scid, c, retry_token(cfg.retry_key, e, from.b@, dcid), dcid)
    }
}

/// Every datagram received was taken up: by the connection it names, by a new one if it opens one and the server has
/// room (`MAX_CONNS`, `RETRY_THRESHOLD`; RFC 9000 §5.2.2 lets a server refuse) and it does not carry a token of ours that
/// expired or was another address's (§8.1.2), or by a Retry.
pub open spec fn received_ok(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int) -> bool {
    let from = ev_peer(h[at]);
    ||| exists|r: int| tick_of(h, at) < r < at && #[trigger] unlucky(h, ls, r)
    ||| {
        &&& forall|j: int| 0 <= j < ls.len() ==> (until_tick(#[trigger] ls[j], tick_of(h, at)) matches Some(a) ==> !known_addr(
            h,
            a,
            from,
        ) || all_opened(h, cfg, ls[j], a.push(Act::Tick { at: tick_of(h, at) }), in_turn(h, ls[j], at), at))
        //= https://www.rfc-editor.org/rfc/rfc9000#section-6.1
        //# If the version selected by the client is not acceptable to the
        //# server, the server responds with a Version Negotiation packet; see
        //# Section 17.2.1.
        &&& names_none(h, ls, at) ==> (rfc_version_negotiation(ev_data(h[at])) matches Some(v) ==> at + 1 < h.len() && (h[at
            + 1] matches Ev::Sent { to, bytes, .. } && to == from && bytes == v))
        &&& opens_conn(h, ls, at) ==> (exists|j: int| 0 <= j < ls.len() && born(#[trigger] ls[j]) == at) || (at + 1 < h.len()
            && h[at + 1] is Sent && retry_ok(h, cfg, ls, at + 1)) || token_in(h, cfg, at) is Stale || alive(h, ls, at).len()
            >= quic::route::MAX_CONNS || alive(h, ls, at).filter(
            |j: int| !(until_tick(ls[j], tick_of(h, at)) matches Some(a) && hs_complete(h, cfg, ls[j], a)),
        ).len() >= RETRY_THRESHOLD
    }
}

/// Every datagram sent is some connection's, or answers a datagram of an unknown version (RFC 9000 §6.1), or is a Retry.
/// A Stateless Reset, the third answer a server may give without a connection, is never sent.
pub open spec fn sent_for(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int) -> bool {
    ||| exists|j: int, i: int| #![trigger ls[j].acts[i]] 0 <= j < ls.len() && 0 <= i < ls[j].acts.len() && takes(ls[j].acts[i], at)
    ||| at > 0 && h[at - 1] is Recv && ev_peer(h[at - 1]) == ev_peer(h[at]) && rfc_version_negotiation(ev_data(h[at - 1])) == Some(
        ev_data(h[at]),
    )
    ||| retry_ok(h, cfg, ls, at)
}

/// The connections `ls` account for the whole history, and nothing in it is counted twice.
pub open spec fn accounts(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    &&& h.len() > 0 && h[0] == (Ev::Start { cfg })
    &&& forall|j: int| 0 <= j < ls.len() ==> life_ok(h, cfg, #[trigger] ls[j])
    &&& forall|j: int, k: int, i: int, m: int, at: int| #![trigger takes(ls[j].acts[i], at), takes(ls[k].acts[m], at)]
        0 <= j < ls.len() && 0 <= k < ls.len() && 0 <= i < ls[j].acts.len() && 0 <= m < ls[k].acts.len() && takes(
            ls[j].acts[i],
            at,
        ) && takes(ls[k].acts[m], at) ==> j == k
    &&& one_clock(h)
    &&& forall|j: int, k: int| 0 <= j < k < ls.len() ==> rand_apart(#[trigger] ls[j], #[trigger] ls[k])
    &&& forall|j: int, m: int| 0 <= j < ls.len() && 0 <= m && m + stall_turns() < clocks(h).len() ==> #[trigger] moves(h, cfg, ls, j, m)
    &&& forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> received_ok(h, cfg, ls, at)
    &&& forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Sent ==> sent_for(h, cfg, ls, at)
}

// =====================================================================================================================
// F and G. Memory and time
// =====================================================================================================================

/// What the server measures of itself after a turn: the bytes each connection holds, the bytes held in all, and the
/// steps each turn so far took (one entry per clock read).
pub struct Res {
    pub conns: Seq<nat>,
    pub mem: nat,
    pub steps: Seq<nat>,
}

/// The most bytes one connection holds, and the server in all.
pub open spec fn max_conn_bytes() -> nat {
    mem_conn()
}

pub open spec fn mem_bounded(r: Res) -> bool {
    &&& r.conns.len() <= quic::route::MAX_CONNS
    &&& forall|i: int| 0 <= i < r.conns.len() ==> #[trigger] r.conns[i] <= max_conn_bytes()
    &&& r.mem <= r.conns.fold_left(0nat, |s: nat, x: nat| s + x) + mem_tables()
    &&& r.mem <= MEM_TOTAL()
}

/// The positions of the clock reads: turn `i` is `h` from the `i`-th to the next.
pub open spec fn clocks(h: Seq<Ev>) -> Seq<int>
    decreases h.len(),
{
    if h.len() == 0 {
        Seq::empty()
    } else if h.last() is Clock {
        clocks(h.drop_last()).push(h.len() - 1)
    } else {
        clocks(h.drop_last())
    }
}

pub open spec fn turn_of(h: Seq<Ev>, i: int) -> Seq<Ev> {
    let c = clocks(h);
    h.subrange(c[i], if i + 1 < c.len() { c[i + 1] } else { h.len() as int })
}

/// Every turn's steps are bounded by the bytes it received and sent. That a turn ends is `turn`'s termination.
pub open spec fn cost_ok(h: Seq<Ev>, r: Res) -> bool {
    &&& r.steps.len() == clocks(h).len()
    &&& forall|i: int| 0 <= i < r.steps.len() ==> #[trigger] r.steps[i] <= x_turn(
        recv_bytes(turn_of(h, i)),
        sent_bytes(turn_of(h, i)),
        n_max(),
    )
}

// =====================================================================================================================
// The master theorem's statement
// =====================================================================================================================

/// What the server guarantees of a history `h` under configuration `cfg`, with its own measurements `r`: the connections
/// `ls` account for every datagram in and out by the RFCs' rules (A to E), within its memory (F) and time (G).
pub open spec fn master(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, r: Res) -> bool {
    &&& accounts(h, cfg, ls)
    &&& mem_bounded(r)
    &&& cost_ok(h, r)
}

/// A turn only adds to the account: `ls` becomes `ls2`.
pub open spec fn grows(ls: Seq<Life>, ls2: Seq<Life>) -> bool {
    &&& ls.len() <= ls2.len()
    &&& forall|j: int| 0 <= j < ls.len() ==> life_grows(#[trigger] ls[j], ls2[j])
}

pub open spec fn life_grows(l: Life, m: Life) -> bool {
    &&& l.odcid == m.odcid && l.tp == m.tp
    &&& l.acts.is_prefix_of(m.acts)
    &&& forall|id: u64| #[trigger] l.out.contains_key(id) ==> m.out.contains_key(id) && l.out[id].is_prefix_of(m.out[id])
}

} // verus!

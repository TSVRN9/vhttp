//! The deleted crates/server respond.rs, ported to the shipped shell (`Server<ShippedUnits>`): the static response with
//! rustls 0.23.45 as a real QUIC client, through an in-memory `Io`. Counts calls and bytes, never wall time.
#![allow(dead_code, non_snake_case)]
#[path = "../../quic/tests/common/mod.rs"]
mod qc;
use vstd::prelude::Tracked;
use quic::ack::AckFrame;
use quic::aead::{open_packet, seal_packet, KeyPair};
use quic::datagram::OutPacket;
use quic::frame::{parse_frame_body, parse_frame_type, Frame};
use quic::header::{parse_header, Header, LongType};
use quic::hp::{apply_hp, remove_hp};
use quic::payload::PacketKind;
use quic::pn::decode_pn;
use quic::protect::protect;
use quictls::keys::{initial_keys, packet_keys};
use rustls::client::danger::{HandshakeSignatureValid, ServerCertVerified, ServerCertVerifier};
use rustls::crypto::ring::{default_provider, kx_group};
use rustls::crypto::WebPkiSupportedAlgorithms;
use rustls::pki_types::{CertificateDer, ServerName, UnixTime};
use rustls::quic::{ClientConnection, KeyChange, Version};
use rustls::{DigitallySignedStruct, SignatureScheme};
use std::sync::{Arc, Mutex};
use tls::flight::Level;




// ---------------------------------------------------------------------------------------------
// rustls as a client (copied from crates/tls/tests/rustls_e2e.rs)
// ---------------------------------------------------------------------------------------------

#[derive(Debug, Default)]
struct Log(Mutex<Vec<(String, Vec<u8>)>>);

impl rustls::KeyLog for Log {
    fn log(&self, label: &str, _client_random: &[u8], secret: &[u8]) {
        self.0.lock().unwrap().push((label.to_string(), secret.to_vec()));
    }
}

impl Log {
    fn get(&self, label: &str) -> [u8; 32] {
        let v = self.0.lock().unwrap();
        let hits: Vec<_> = v.iter().filter(|(l, _)| l == label).collect();
        assert_eq!(hits.len(), 1, "{label}");
        hits[0].1.clone().try_into().unwrap()
    }
}

/// Test-only: no path validation (the chain is opaque DER), but the CertificateVerify signature
/// really is checked, with ring.
#[derive(Debug)]
struct Verifier {
    schemes: Vec<SignatureScheme>,
    algs: WebPkiSupportedAlgorithms,
}

impl ServerCertVerifier for Verifier {
    fn verify_server_cert(
        &self,
        _end_entity: &CertificateDer<'_>,
        _intermediates: &[CertificateDer<'_>],
        _server_name: &ServerName<'_>,
        _ocsp: &[u8],
        _now: UnixTime,
    ) -> Result<ServerCertVerified, rustls::Error> {
        Ok(ServerCertVerified::assertion())
    }

    fn verify_tls12_signature(
        &self,
        _msg: &[u8],
        _cert: &CertificateDer<'_>,
        _dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, rustls::Error> {
        Err(rustls::Error::General("TLS 1.2".into()))
    }

    fn verify_tls13_signature(
        &self,
        msg: &[u8],
        cert: &CertificateDer<'_>,
        dss: &DigitallySignedStruct,
    ) -> Result<HandshakeSignatureValid, rustls::Error> {
        rustls::crypto::verify_tls13_signature(msg, cert, dss, &self.algs)
    }

    fn supported_verify_schemes(&self) -> Vec<SignatureScheme> {
        self.schemes.clone()
    }
}

/// The client's transport parameters (preflight C2): `initial_source_connection_id` `scid`,
/// `active_connection_id_limit` 4, `initial_max_streams_uni` 3, `initial_max_data` 65536,
/// `initial_max_stream_data_uni` 16384, `initial_max_stream_data_bidi_local` 16384 (so the server can answer a request).
fn client_tp(scid: &[u8]) -> Vec<u8> {
    let mut tp = vec![0x0f, scid.len() as u8];
    tp.extend_from_slice(scid);
    tp.extend(qc::hex("0e0104 090103 040480010000 070480004000 050480004000"));
    tp
}

/// A rustls client offering ALPN `h3` and then `pad` 40-byte dummy protocols (the server picks `h3`): `pad` 41-byte
/// entries more in its ClientHello. A padded client offers P-256 only, so the server answers without a
/// HelloRetryRequest and the inflated ClientHello is sent once.
fn rustls_client(pad: usize, name: &'static str, scid: &[u8]) -> (ClientConnection, Arc<Log>) {
    let mut provider = default_provider();
    provider.kx_groups = if pad == 0 { vec![kx_group::X25519, kx_group::SECP256R1] } else { vec![kx_group::SECP256R1] };
    let algs = provider.signature_verification_algorithms;
    let mut c = rustls::ClientConfig::builder_with_provider(Arc::new(provider))
        .with_protocol_versions(&[&rustls::version::TLS13])
        .unwrap()
        .dangerous()
        .with_custom_certificate_verifier(Arc::new(Verifier {
            schemes: vec![SignatureScheme::ECDSA_NISTP256_SHA256, SignatureScheme::RSA_PSS_SHA256],
            algs,
        }))
        .with_no_client_auth();
    let log = Arc::new(Log::default());
    c.key_log = log.clone();
    c.alpn_protocols = vec![b"h3".to_vec()];
    for i in 0..pad {
        c.alpn_protocols.push(format!("dummy-protocol-{i:025}").into_bytes());
    }
    let name = name.try_into().unwrap();
    (ClientConnection::new(Arc::new(c), Version::V1, name, client_tp(scid)).unwrap(), log)
}

// ---------------------------------------------------------------------------------------------
// The test client: rustls plus QUIC packet protection (client view of the keys)
// ---------------------------------------------------------------------------------------------

/// In-order CRYPTO delivery of one level.
#[derive(Default)]
struct Reader {
    next: u64,
    held: Vec<(u64, Vec<u8>)>,
}

impl Reader {
    fn feed(&mut self, off: u64, data: &[u8]) -> Vec<u8> {
        self.held.push((off, data.to_vec()));
        let mut out = Vec::new();
        loop {
            let mut moved = false;
            for (o, d) in &self.held {
                if *o <= self.next && *o + d.len() as u64 > self.next {
                    out.extend_from_slice(&d[(self.next - *o) as usize..]);
                    self.next = *o + d.len() as u64;
                    moved = true;
                }
            }
            if !moved {
                return out;
            }
        }
    }
}

fn idx(l: Level) -> usize {
    match l {
        Level::Initial => 0,
        Level::Handshake => 1,
        Level::OneRtt => 2,
    }
}

fn kind(l: Level) -> PacketKind {
    match l {
        Level::Initial => PacketKind::Initial,
        Level::Handshake => PacketKind::Handshake,
        Level::OneRtt => PacketKind::OneRtt,
    }
}

pub struct Client {
    tls: ClientConnection,
    log: Arc<Log>,
    odcid: [u8; 8],
    scid: Vec<u8>,
    dcid: Vec<u8>,
    /// The client view: `rx` is the server's key, `tx` the client's.
    keys: [Option<KeyPair>; 3],
    pn: [u64; 3],
    rx: [Reader; 3],
    tx_off: [u64; 3],
    largest: [Option<u64>; 3],
    /// TLS output not yet put in a packet, by write level.
    out: Vec<(Level, Vec<u8>)>,
    level: Level,
}

/// The frames a test client sends: PING, CRYPTO, STREAM, ACK, CONNECTION_CLOSE, RETIRE_CONNECTION_ID and PATH_RESPONSE.
fn dup(fs: &[Frame]) -> Vec<Frame> {
    fs.iter()
        .map(|f| match f {
            Frame::Ping => Frame::Ping,
            Frame::Crypto { offset, data } => Frame::Crypto { offset: *offset, data: data.clone() },
            Frame::ConnectionClose { app, error_code, frame_type, reason } => {
                Frame::ConnectionClose { app: *app, error_code: *error_code, frame_type: *frame_type, reason: reason.clone() }
            },
            Frame::Stream { stream_id, offset, data, fin } => {
                Frame::Stream { stream_id: *stream_id, offset: *offset, data: data.clone(), fin: *fin }
            },
            Frame::Ack(a) => Frame::Ack(quic::ack::AckFrame {
                largest: a.largest,
                delay: a.delay,
                first_range: a.first_range,
                ranges: a.ranges.clone(),
                ecn: a.ecn,
            }),
            Frame::RetireConnectionId(s) => Frame::RetireConnectionId(*s),
            Frame::PathResponse(d) => Frame::PathResponse(*d),
            Frame::NewConnectionId { seq, retire_prior_to, cid, reset_token } => Frame::NewConnectionId {
                seq: *seq,
                retire_prior_to: *retire_prior_to,
                cid: cid.clone(),
                reset_token: *reset_token,
            },
            _ => panic!("dup"),
        })
        .collect()
}

fn swapped(k: KeyPair) -> KeyPair {
    KeyPair { rx: k.tx, tx: k.rx }
}

impl Client {
    pub fn handshaking(&self) -> bool {
        self.tls.is_handshaking()
    }

    pub fn new() -> Client {
        Client::with_alpn_pad(0)
    }

    /// A client whose ClientHello carries `pad` 40-byte dummy ALPN protocols after `h3`.
    pub fn with_alpn_pad(pad: usize) -> Client {
        Client::with_pad_odcid(pad, qc::S1)
    }

    /// The largest packet number received at 1-RTT, if any.
    pub fn largest_one_rtt(&self) -> Option<u64> {
        self.largest[2]
    }

    /// A client whose first Initial goes to `odcid` (a server tells connections apart by it).
    pub fn with_odcid(odcid: [u8; 8]) -> Client {
        Client::with_pad_odcid(0, odcid)
    }

    /// A client that asks for `name` (server_name); none is sent for an IP address.
    pub fn asking(name: &'static str) -> Client {
        Client::with_all(0, qc::S1, name, qc::C1.to_vec())
    }

    fn with_pad_odcid(pad: usize, odcid: [u8; 8]) -> Client {
        Client::with_all(pad, odcid, "localhost", qc::C1.to_vec())
    }

    /// A client that chose a zero-length connection ID, as browsers do.
    pub fn without_cid() -> Client {
        Client::with_all(0, qc::S1, "localhost", Vec::new())
    }

    fn with_all(pad: usize, odcid: [u8; 8], name: &'static str, scid: Vec<u8>) -> Client {
        let (tls, log) = rustls_client(pad, name, &scid);
        let mut c = Client {
            tls,
            log,
            odcid,
            scid,
            dcid: odcid.to_vec(),
            keys: [Some(swapped(initial_keys(&odcid))), None, None],
            pn: [0; 3],
            rx: Default::default(),
            tx_off: [0; 3],
            largest: [None; 3],
            out: Vec::new(),
            level: Level::Initial,
        };
        c.pull();
        c
    }

    /// Everything rustls has to send, with the keys of each `KeyChange`.
    fn pull(&mut self) {
        loop {
            let mut buf = Vec::new();
            let kc = self.tls.write_hs(&mut buf);
            if !buf.is_empty() {
                self.out.push((self.level, buf));
            }
            match kc {
                Some(KeyChange::Handshake { .. }) => {
                    self.level = Level::Handshake;
                    self.keys[1] = Some(KeyPair {
                        rx: packet_keys(&self.log.get("SERVER_HANDSHAKE_TRAFFIC_SECRET")),
                        tx: packet_keys(&self.log.get("CLIENT_HANDSHAKE_TRAFFIC_SECRET")),
                    });
                },
                Some(KeyChange::OneRtt { .. }) => {
                    self.level = Level::OneRtt;
                    self.keys[2] = Some(KeyPair {
                        rx: packet_keys(&self.log.get("SERVER_TRAFFIC_SECRET_0")),
                        tx: packet_keys(&self.log.get("CLIENT_TRAFFIC_SECRET_0")),
                    });
                },
                None => return,
            }
        }
    }

    /// The pending TLS output as CRYPTO frames at each level's next offset.
    fn crypto_parts(&mut self) -> Vec<(Level, Vec<Frame>)> {
        let mut parts: Vec<(Level, Vec<Frame>)> = Vec::new();
        for (l, d) in std::mem::take(&mut self.out) {
            let off = self.tx_off[idx(l)];
            self.tx_off[idx(l)] += d.len() as u64;
            parts.push((l, vec![Frame::Crypto { offset: off, data: d }]));
        }
        parts
    }

    fn packet(&mut self, l: Level, frames: Vec<Frame>, padding: usize) -> Vec<u8> {
        let i = idx(l);
        let pn = self.pn[i];
        self.pn[i] += 1;
        let p = OutPacket {
            kind: kind(l),
            dcid: self.dcid.clone(),
            scid: self.scid.clone(),
            pn,
            pn_len: 4,
            frames,
            padding,
            spin: false,
        };
        let mut v = Vec::new();
        protect(&p, &self.keys[i].as_ref().unwrap().tx, &mut v);
        v
    }

    /// One datagram of coalesced packets, Initial then Handshake then 1-RTT (RFC 9000 §12.2). An
    /// Initial packet is padded so that the datagram is 1200 bytes.
    pub fn dgram(&mut self, parts: Vec<(Level, Vec<Frame>)>) -> Vec<u8> {
        let mut parts = parts;
        parts.sort_by_key(|(l, _)| idx(*l));
        let mut rest = Vec::new();
        for (l, f) in parts.iter().filter(|(l, _)| *l != Level::Initial) {
            let p = self.packet(*l, dup(f), 0);
            rest.extend(p);
        }
        let mut out = Vec::new();
        if let Some((_, f)) = parts.iter().find(|(l, _)| *l == Level::Initial) {
            let pn = self.pn[0];
            let want = 1200 - rest.len();
            let mut padding = 0;
            loop {
                self.pn[0] = pn;
                let p = self.packet(Level::Initial, dup(f), padding);
                if p.len() == want {
                    out = p;
                    break;
                }
                // The Length varint can grow a byte with the padding.
                if p.len() > want {
                    padding -= p.len() - want;
                } else {
                    padding += want - p.len();
                }
            }
        }
        out.extend(rest);
        out
    }

    /// The pending ClientHello, taken out of the pending output: the caller puts its bytes in packets itself.
    pub fn take_ch(&mut self) -> Vec<u8> {
        let out = std::mem::take(&mut self.out);
        assert_eq!(out.len(), 1);
        assert_eq!(out[0].0, Level::Initial);
        let ch = out[0].1.clone();
        assert_eq!(self.tx_off[0], 0);
        self.tx_off[0] = ch.len() as u64;
        ch
    }

    /// One padded Initial datagram carrying `ch[a..b]` at offset `a`.
    pub fn ch_dgram(&mut self, ch: &[u8], a: usize, b: usize) -> Vec<u8> {
        self.dgram(vec![(Level::Initial, vec![Frame::Crypto { offset: a as u64, data: ch[a..b].to_vec() }])])
    }

    /// One padded Initial datagram carrying a CONNECTION_CLOSE (NO_ERROR).
    pub fn close_dgram(&mut self) -> Vec<u8> {
        self.dgram(vec![(
            Level::Initial,
            vec![Frame::ConnectionClose { app: false, error_code: 0, frame_type: 0, reason: vec![] }],
        )])
    }

    /// Everything pending, as one datagram (none when nothing is pending), with `extra_one_rtt`
    /// last.
    pub fn datagrams(&mut self, extra_one_rtt: Option<Vec<Frame>>) -> Vec<Vec<u8>> {
        let mut parts = self.crypto_parts();
        if let Some(f) = extra_one_rtt {
            parts.push((Level::OneRtt, f));
        }
        if parts.is_empty() {
            return vec![];
        }
        vec![self.dgram(parts)]
    }

    /// A client-side opener (preflight C3): `open_datagram` parses frames as a server does and
    /// rejects HANDSHAKE_DONE. CRYPTO goes in order to rustls.
    pub fn absorb(&mut self, d: &[u8]) -> Vec<(PacketKind, Vec<Frame>)> {
        let mut res = Vec::new();
        let mut i = 0;
        while i < d.len() {
            let (l, o, end) = match parse_header(&d[i..], self.scid.len()).0.expect("header") {
                Header::Long { ty: LongType::Initial, scid, pn_offset, packet_end, .. } => {
                    if self.dcid == self.odcid.to_vec() {
                        self.dcid = scid;
                    }
                    (Level::Initial, pn_offset, packet_end)
                },
                Header::Long { ty: LongType::Handshake, pn_offset, packet_end, .. } => {
                    (Level::Handshake, pn_offset, packet_end)
                },
                Header::Short { pn_offset, .. } => (Level::OneRtt, pn_offset, d.len() - i),
                h => panic!("unexpected {:?}", h),
            };
            let pkt = &d[i..i + end];
            i += end;
            let k = match &self.keys[idx(l)] {
                Some(k) => k.rx,
                None => panic!("server sent a {:?} packet to a client without keys", l),
            };
            let u = remove_hp(pkt, o, &k.hp).0;
            let n = (u[0] & 3) as usize + 1;
            let mut t = 0u64;
            for b in &u[o..o + n] {
                t = t << 8 | *b as u64;
            }
            let pn = decode_pn(self.largest[idx(l)], t, n as u8);
            let pt = open_packet(&k, pn, &u[..o + n], &u[o + n..]).expect("server packet opens");
            self.largest[idx(l)] = Some(self.largest[idx(l)].map_or(pn, |x| x.max(pn)));
            let mut frames = Vec::new();
            let mut p = 0;
            while p < pt.len() {
                let (ty, m) = parse_frame_type(&pt[p..]).0.unwrap();
                if ty == 0x1e {
                    frames.push(Frame::HandshakeDone);
                    p += m;
                    continue;
                }
                let (f, q) = parse_frame_body(ty, &pt[p + m..], Tracked::assume_new()).0.unwrap();
                p += m + q;
                frames.push(f);
            }
            for f in &frames {
                if let Frame::Crypto { offset, data } = f {
                    let bytes = self.rx[idx(l)].feed(*offset, data);
                    if !bytes.is_empty() {
                        self.tls.read_hs(&bytes).expect("rustls accepts the server's bytes");
                        self.pull();
                    }
                }
            }
            res.push((kind(l), frames));
        }
        res
    }
}

pub type Pkts = Vec<(PacketKind, Vec<Frame>)>;

use h3::frame::{parse_frame_header, serialize_frame_header, FrameHeader};
use h3::qpack::field_section::{decode_field_section, encode_field_section, FieldLine};
use shell::io::{Io, Pool};
use shell::server::Server;
use shell::theorem::{Addr, MAX_RECV};
use shell::units::Units;
use shell::units_g::qsg_needs::ShippedUnits;
use std::collections::VecDeque;


fn addr(port: u16) -> Addr {
    let mut b = [0u8; 19];
    b[0] = 4;
    b[11] = 0xff;
    b[12] = 0xff;
    b[13..17].copy_from_slice(&[127, 0, 0, 1]);
    b[17..19].copy_from_slice(&port.to_be_bytes());
    let mut local = [0u8; 16];
    local[10..].copy_from_slice(&[0xff, 0xff, 127, 0, 0, 1]);
    Addr { b, local, link: [0; 4] }
}

/// Datagrams in, datagrams out, a clock that moves one microsecond per read, and bytes that no two `random` calls share.
struct MockIo {
    inq: VecDeque<(Vec<u8>, Addr)>,
    out: Vec<(Vec<u8>, Addr)>,
    now: u64,
    draws: u64,
    /// Every byte drawn is this one, so no two connection IDs of a draw differ.
    flat: Option<u8>,
    /// The same of the first pool's public bytes alone: no timer unit gets IDs, and the two pools still share none.
    flat_first: Option<u8>,
    idle: u32,
    /// Every `send` fails, as a full or unreachable socket's does.
    down: bool,
    /// The clock and the deadline of each wait nothing arrived in.
    waits: Vec<(u64, Option<u64>)>,
    /// The times the socket was asked, with nothing there, past the deadline given: no wait (`shell::fair`).
    polls: usize,
    /// The operator asked the server to stop.
    stop: bool,
    /// `wake_by`'s bound.
    until: Option<u64>,
}

impl MockIo {
    fn new() -> MockIo {
        MockIo { inq: VecDeque::new(), out: Vec::new(), now: 0, draws: 0, flat: None, flat_first: None, idle: 0, down: false, waits: Vec::new(), polls: 0, stop: false, until: None }
    }
}

/// Byte `i` of draw `n` (SplitMix64). Eight drawn bytes have to differ from one draw to another, as a real source's do: an answer to
/// data that two paths were challenged with validates neither.
fn mixed(n: u64, i: u64) -> u8 {
    let mut z = (n << 32 | i).wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    (z >> 56) as u8
}

impl Io for MockIo {
    fn recv(&mut self, buf: &mut [u8; MAX_RECV], wait_until: Option<u64>) -> Option<(usize, Addr)> {
        let wait_until = [wait_until, self.until].into_iter().flatten().min();
        match self.inq.pop_front() {
            Some((d, a)) => {
                buf[..d.len()].copy_from_slice(&d);
                Some((d.len(), a))
            },
            None => {
                // Nothing arrives: the wait runs to its deadline, at most 50 ms (the idle timeout stays far off).
                if wait_until.map_or(false, |w| w <= self.now) {
                    self.polls += 1;
                    return None;
                }
                self.waits.push((self.now, wait_until));
                self.now = wait_until.map_or(self.now, |w| w.min(self.now + 50_000).max(self.now));
                self.idle += 1;
                None
            },
        }
    }
    fn send(&mut self, d: &[u8], to: Addr) -> bool {
        if self.down {
            return false;
        }
        self.out.push((d.to_vec(), to));
        true
    }
    fn clock(&mut self) -> u64 {
        self.now += 1;
        self.now
    }
    fn random(&mut self, out: &mut Pool, more: &mut Pool) {
        self.draws += 1;
        for (i, x) in [&mut out.open[..], &mut out.sec, &mut more.open, &mut more.sec].into_iter().flatten().enumerate() {
            *x = mixed(self.draws as u64, i as u64);
            *x = self.flat.unwrap_or(*x);
        }
        if let Some(x) = self.flat_first {
            out.open.fill(x);
        }
    }
    fn stopped(&mut self) -> bool {
        self.stop
    }
    fn wake_by(&mut self, t: u64) {
        self.until = Some(t);
    }
    fn log(&mut self, _line: &[u8]) {}
}

const DATA: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../os/tests/data/");

struct Rig {
    s: Option<Server<'static, ShippedUnits<'static>>>,
    io: MockIo,
}

impl Rig {
    fn new() -> Rig {
        Rig::with(&std::fs::read(format!("{DATA}cert.pem")).unwrap(), &std::fs::read(format!("{DATA}key.pem")).unwrap())
            .expect("boot")
    }

    /// The server booted on these PEM bytes; `None` when the verified loader refuses them.
    fn with(cert: &[u8], key: &[u8]) -> Option<Rig> {
        let args = vec![b"--cert".to_vec(), b"cert.pem".to_vec(), b"--key".to_vec(), b"key.pem".to_vec(), b"127.0.0.1:4433".to_vec()];
        let cfg: &'static mut Option<shell::server::ServerConfig> = Box::leak(Box::new(None));
        let mut io = MockIo::new();
        let s = Server::boot(&args, cert, key, true, &mut io, cfg, vstd::prelude::Tracked::assume_new()).ok()?;
        Some(Rig { s: Some(s), io })
    }

    fn turn(&mut self) {
        self.s = Some(Server::turn(self.s.take().unwrap(), &mut self.io));
    }

    /// Feeds `ds` from `from`, then turns until a turn reads nothing and sends nothing three times running; returns the
    /// server's datagrams.
    fn exchange(&mut self, from: Addr, ds: Vec<Vec<u8>>) -> Vec<Vec<u8>> {
        self.exchange_all(from, ds).into_iter().map(|(d, _)| d).collect()
    }

    /// `exchange`, only what went to `from` (other connections' retransmissions left out).
    fn answers(&mut self, from: Addr, ds: Vec<Vec<u8>>) -> Vec<Vec<u8>> {
        let out = self.exchange_all(from.clone(), ds);
        out.into_iter().filter(|(_, a)| a.b == from.b).map(|(d, _)| d).collect()
    }

    fn exchange_all(&mut self, from: Addr, ds: Vec<Vec<u8>>) -> Vec<(Vec<u8>, Addr)> {
        self.io.inq.extend(ds.into_iter().map(|d| (d, from.clone())));
        let mut quiet = 0;
        for _ in 0..100_000 {
            let n = self.io.out.len();
            let had = self.io.inq.len();
            self.s = Some(Server::turn(self.s.take().unwrap(), &mut self.io));
            if self.io.out.len() == n && had == 0 {
                quiet += 1;
                if quiet == 3 {
                    return std::mem::take(&mut self.io.out);
                }
            } else {
                quiet = 0;
            }
        }
        panic!("the server never went quiet");
    }
}

fn absorb_all(c: &mut Client, ds: &[Vec<u8>], got: &mut Vec<(u64, Vec<u8>)>) -> Vec<PacketKind> {
    let mut kinds = Vec::new();
    for r in ds {
        for (k, frames) in c.absorb(r) {
            kinds.push(k);
            for f in frames {
                if let (PacketKind::OneRtt, Frame::Stream { stream_id, offset, data, .. }) = (k, f) {
                    let i = match got.iter().position(|(id, _)| *id == stream_id) {
                        Some(i) => i,
                        None => {
                            got.push((stream_id, Vec::new()));
                            got.len() - 1
                        },
                    };
                    assert_eq!(got[i].1.len() as u64, offset);
                    got[i].1.extend_from_slice(&data);
                }
            }
        }
    }
    kinds
}

fn step(r: &mut Rig, c: &mut Client, from: Addr, ds: Vec<Vec<u8>>, got: &mut Vec<(u64, Vec<u8>)>) -> Vec<PacketKind> {
    let out = r.exchange(from, ds);
    absorb_all(c, &out, got)
}

fn get() -> Vec<u8> {
    request("GET", "localhost", &[])
}

fn request(method: &str, authority: &str, headers: &[(&str, &str)]) -> Vec<u8> {
    let mut l = vec![(":method", method), (":scheme", "https"), (":authority", authority), (":path", "/")];
    l.extend_from_slice(headers);
    let l: Vec<_> = l.iter().map(|(n, v)| FieldLine { name: n.as_bytes().to_vec(), value: v.as_bytes().to_vec() }).collect();
    let mut b = Vec::new();
    encode_field_section(&l, &mut b);
    let mut out = Vec::new();
    serialize_frame_header(0x01, b.len() as u64, &mut out);
    out.extend(b);
    out
}

fn stream(id: u64, off: u64, d: &[u8], fin: bool) -> Frame {
    Frame::Stream { stream_id: id, offset: off, data: d.to_vec(), fin }
}

fn check_response(w: &[u8]) {
    let FrameHeader::Complete { ty: 1, len, hdr_len } = parse_frame_header(w).0 else { panic!("no HEADERS") };
    let end = hdr_len + len as usize;
    let fields = decode_field_section(&w[hdr_len..end]).0.unwrap();
    assert_eq!(fields.len(), 2);
    assert_eq!((&fields[0].name[..], &fields[0].value[..]), (&b":status"[..], &b"200"[..]));
    assert_eq!((&fields[1].name[..], &fields[1].value[..]), (&b"content-type"[..], &b"text/plain"[..]));
    let body = shell::handler::RESPONSE_BODY;
    let mut data = vec![0x00, body.len() as u8];
    data.extend_from_slice(body);
    assert_eq!(&w[end..], &data[..]);
}

/// The response's fields after `:status` and its content, `:status` first.
fn parsed(w: &[u8]) -> (String, Vec<(String, String)>, Vec<u8>) {
    let FrameHeader::Complete { ty: 1, len, hdr_len } = parse_frame_header(w).0 else { panic!("no HEADERS") };
    let end = hdr_len + len as usize;
    let text = |b: &[u8]| String::from_utf8(b.to_vec()).unwrap();
    let mut f: Vec<_> = decode_field_section(&w[hdr_len..end]).0.unwrap().iter().map(|f| (text(&f.name), text(&f.value))).collect();
    let (n, status) = f.remove(0);
    assert_eq!(n, ":status");
    let body = if end == w.len() {
        Vec::new()
    } else {
        let FrameHeader::Complete { ty: 0, len, hdr_len } = parse_frame_header(&w[end..]).0 else { panic!("no DATA") };
        assert_eq!(end + hdr_len + len as usize, w.len());
        w[end + hdr_len..].to_vec()
    };
    (status, f, body)
}

/// Each request on its own stream of one connection, everything received acknowledged, and its parsed response.
fn answers(reqs: &[Vec<u8>]) -> Vec<(String, Vec<(String, String)>, Vec<u8>)> {
    let mut r = Rig::new();
    let mut c = Client::new();
    let from = addr(50003);
    let mut got = Vec::new();
    handshake(&mut r, &mut c, &from, &mut got);
    for (i, q) in reqs.iter().enumerate() {
        let mut frames = if i == 0 { vec![stream(2, 0, &[0x00, 0x04, 0x00], false)] } else { vec![] };
        frames.push(stream(4 * i as u64, 0, q, true));
        if let Some(largest) = c.largest[idx(Level::OneRtt)] {
            frames.push(Frame::Ack(AckFrame { largest, delay: 0, first_range: largest, ranges: vec![].into(), ecn: None }));
        }
        let ds = c.datagrams(Some(frames));
        step(&mut r, &mut c, from.clone(), ds, &mut got);
    }
    for _ in 0..4 {
        let ds = c.datagrams(Some(vec![Frame::Ping]));
        step(&mut r, &mut c, from.clone(), ds, &mut got);
    }
    (0..reqs.len()).map(|i| parsed(&got.iter().find(|(id, _)| *id == 4 * i as u64).unwrap_or_else(|| panic!("no response to request {i}")).1)).collect()
}

/// The handshake, `rounds` at most, through the server.
fn handshake(r: &mut Rig, c: &mut Client, from: &Addr, got: &mut Vec<(u64, Vec<u8>)>) {
    for round in 0..8u64 {
        if !c.handshaking() && round > 1 {
            break;
        }
        let ds = c.datagrams(None);
        step(r, c, from.clone(), ds, got);
    }
    assert!(!c.handshaking());
}

fn serve(requests: u64) -> Vec<(u64, Vec<u8>)> {
    let mut r = Rig::new();
    let mut c = Client::new();
    let from = addr(50000);
    let mut got = Vec::new();
    handshake(&mut r, &mut c, &from, &mut got);
    // One request per datagram here; `two_requests_in_one_datagram_both_answered` sends both at once (C34).
    for i in 0..requests {
        let mut frames = if i == 0 { vec![stream(2, 0, &[0x00, 0x04, 0x00], false)] } else { vec![] };
        frames.push(stream(4 * i, 0, &get(), true));
        let ds = c.datagrams(Some(frames));
        step(&mut r, &mut c, from.clone(), ds, &mut got);
    }
    // A later datagram lets a response that waited for room go out.
    for _ in 0..4 {
        let ds = c.datagrams(Some(vec![Frame::Ping]));
        step(&mut r, &mut c, from.clone(), ds, &mut got);
    }
    got
}

/// dq-local-addr, RFC 9000 §9, §18.2: an open connection's datagram that comes to another address of the server's is dropped, and nothing
/// leaves from there, be the client's own address the old one or new; at the address the connection began at the server answers.
#[test]
fn stays_at_the_address_the_connection_began_at() {
    let mut r = Rig::new();
    let mut c = Client::new();
    let from = addr(50010);
    let mut got = Vec::new();
    handshake(&mut r, &mut c, &from, &mut got);
    // The client's Finished, which `handshake` leaves unsent: this client sends nothing twice, and what goes astray below is lost.
    let ds = c.datagrams(None);
    step(&mut r, &mut c, from, ds, &mut got);
    for port in [50010, 50011] {
        let mut astray = addr(port);
        astray.local[15] = 2;
        let ds = c.datagrams(Some(vec![stream(2, 0, &[0x00, 0x04, 0x00], false), stream(0, 0, &get(), true)]));
        let out = r.exchange_all(astray, ds);
        assert!(out.iter().all(|(_, to)| to.local == from.local && to.b == from.b), "sent from a new address");
        let out: Vec<_> = out.into_iter().map(|(d, _)| d).collect();
        absorb_all(&mut c, &out, &mut got);
        assert!(!got.iter().any(|(id, _)| *id == 0), "a request to another address was taken");
    }
    for i in 0..4 {
        let f = if i == 0 { vec![stream(2, 0, &[0x00, 0x04, 0x00], false), stream(0, 0, &get(), true)] } else { vec![Frame::Ping] };
        let ds = c.datagrams(Some(f));
        let out = r.exchange_all(from, ds);
        assert!(out.iter().all(|(_, to)| to.local == from.local));
        let out: Vec<_> = out.into_iter().map(|(d, _)| d).collect();
        absorb_all(&mut c, &out, &mut got);
    }
    check_response(&got.iter().find(|(id, _)| *id == 0).expect("a response on stream 0").1);
}

/// dq-sni, RFC 8446 §9.2, RFC 6066 §3: whatever name the client asks for, or none, the handshake goes on with the one certificate, and
/// each request is judged by its own authority.
#[test]
fn a_name_refuses_no_handshake() {
    for name in ["localhost", "elsewhere.example", "127.0.0.1"] {
        let mut r = Rig::new();
        let mut c = Client::asking(name);
        let from = addr(50013);
        let mut got = Vec::new();
        handshake(&mut r, &mut c, &from, &mut got);
        for i in 0..4 {
            let f = if i == 0 { vec![stream(2, 0, &[0x00, 0x04, 0x00], false), stream(0, 0, &get(), true)] } else { vec![Frame::Ping] };
            let ds = c.datagrams(Some(f));
            step(&mut r, &mut c, from, ds, &mut got);
        }
        check_response(&got.iter().find(|(id, _)| *id == 0).unwrap_or_else(|| panic!("no response for {name}")).1);
    }
}

#[test]
fn get_gets_the_static_response() {
    let got = serve(1);
    let r = got.iter().find(|(id, _)| *id == 0).expect("a response on stream 0");
    check_response(&r.1);
}

/// RFC 9110 §15.5.6, §15.6.2 and §13.2.2 on the wire: 405 with Allow, 501, and the preconditions (rfcgap-method-semantics,
/// rfcgap-preconditions).
#[test]
fn methods_and_preconditions() {
    let cases: [(&str, &[(&str, &str)], &str); 14] = [
        ("GET", &[], "200"),
        ("HEAD", &[], "200"),
        ("PUT", &[], "405"),
        ("DELETE", &[("if-match", "\"a\"")], "405"),
        ("OPTIONS", &[], "405"),
        ("PATCH", &[], "501"),
        ("get", &[], "501"),
        ("GET", &[("if-none-match", "*")], "304"),
        ("HEAD", &[("if-none-match", "*")], "304"),
        ("GET", &[("if-none-match", "\"a\", W/\"b\"")], "200"),
        ("GET", &[("if-match", "\"a\"")], "412"),
        ("GET", &[("if-match", "*")], "200"),
        ("GET", &[("if-none-match", "*"), ("if-match", "\"a\"")], "412"),
        ("GET", &[("if-match", "*"), ("cookie", "a=b"), ("if-none-match", "*")], "304"),
    ];
    let reqs: Vec<_> = cases.iter().map(|(m, h, _)| request(m, "localhost", h)).collect();
    for ((m, h, want), (status, fields, body)) in cases.iter().zip(answers(&reqs)) {
        assert_eq!(status, *want, "{m} {h:?}");
        let f: Vec<_> = fields.iter().map(|(n, v)| (n.as_str(), v.as_str())).collect();
        assert_eq!(f, match *want { "200" => vec![("content-type", "text/plain")], "405" => vec![("allow", "GET, HEAD")], _ => vec![] });
        assert_eq!(body, if *want == "200" && *m == "GET" { shell::handler::RESPONSE_BODY.to_vec() } else { vec![] });
    }
}

/// RFC 9110 §7.4: an authority the certificate (DNS:localhost, IP:127.0.0.1) does not name is answered 421, before the
/// method or a precondition is looked at.
#[test]
fn authority_outside_the_certificate_is_misdirected() {
    let long = "a".repeat(600);
    let cases: [(&str, &str, &str); 11] = [
        ("GET", "localhost", "200"),
        ("GET", "localhost.", "200"),
        ("GET", "LocalHost:4433", "200"),
        ("GET", "127.0.0.1:4433", "200"),
        ("GET", "example.com", "421"),
        ("GET", "localhost..", "421"),
        ("GET", "127.0.0.2", "421"),
        ("GET", "[::1]", "421"),
        ("PUT", "example.com", "421"),
        ("PUT", "localhost", "405"),
        ("GET", &long, "421"),
    ];
    let reqs: Vec<_> = cases.iter().map(|(m, a, _)| request(m, a, &[])).collect();
    for ((m, a, want), (status, fields, body)) in cases.iter().zip(answers(&reqs)) {
        assert_eq!(status, *want, "{m} {a}");
        assert!(*want != "421" || fields.is_empty() && body.is_empty());
    }
}

/// A server asked to stop with a request in hand (RFC 9114 §5.2): the request is answered, the client is told by a GOAWAY
/// naming the first request it did not take, a new client gets CONNECTION_REFUSED, and once `DRAIN` has passed the connection is
/// closed with H3_NO_ERROR and the run ends.
#[test]
fn stop_answers_tells_and_ends() {
    let mut r = Rig::new();
    let mut c = Client::new();
    let from = addr(50004);
    let mut got = Vec::new();
    handshake(&mut r, &mut c, &from, &mut got);
    let ds = c.datagrams(Some(vec![stream(2, 0, &[0x00, 0x04, 0x00], false), stream(0, 0, &get(), true)]));
    r.io.inq.extend(ds.into_iter().map(|d| (d, from.clone())));
    let late = addr(50005);
    let mut c2 = Client::with_odcid([9; 8]);
    r.io.inq.extend(c2.datagrams(None).into_iter().map(|d| (d, late.clone())));
    r.io.stop = true;
    let t0 = r.io.now;
    shell::run(r.s.take().unwrap(), &mut r.io);
    assert!(r.io.now - t0 >= shell::DRAIN && r.io.now - t0 < shell::DRAIN + 1_000_000);
    let (refused, out): (Vec<_>, Vec<_>) = std::mem::take(&mut r.io.out).into_iter().partition(|(_, a)| a.b == late.b);
    assert!(!refused.is_empty());
    for (d, _) in &refused {
        assert_refusal(d, &[9; 8], &qc::C1, CONNECTION_REFUSED);
    }
    assert!(out.iter().all(|(_, a)| a.b == from.b));
    r.io.out = out;
    let mut closes = Vec::new();
    for (d, _) in std::mem::take(&mut r.io.out) {
        for (k, frames) in c.absorb(&d) {
            for f in frames {
                match f {
                    Frame::Stream { stream_id, offset, data, .. } => {
                        let i = got.iter().position(|(id, _)| *id == stream_id).unwrap_or_else(|| {
                            got.push((stream_id, Vec::new()));
                            got.len() - 1
                        });
                        // a retransmission repeats what was read
                        if got[i].1.len() as u64 == offset {
                            got[i].1.extend_from_slice(&data);
                        }
                    },
                    Frame::ConnectionClose { app, error_code, .. } => closes.push((k, app, error_code)),
                    _ => {},
                }
            }
        }
    }
    let on = |id| &got.iter().find(|(i, _)| *i == id).unwrap().1;
    check_response(on(0));
    assert!(on(3).ends_with(&[0x07, 0x01, 0x04]), "{:x?}", on(3));
    assert_eq!(closes, [(PacketKind::OneRtt, true, 0x100)]);
}

/// With no connection the run ends at once.
#[test]
fn stop_without_connections_ends_at_once() {
    let mut r = Rig::new();
    r.io.stop = true;
    shell::run(r.s.take().unwrap(), &mut r.io);
    assert!(r.io.out.is_empty() && r.io.now < 10_000);
}

/// RFC 9000 §9.3: a client whose NAT gives it another port for each request, and which answers each PATH_CHALLENGE, gets each response there
/// (docs/rca/2026-12-27-rebound-client-shut-out.md): `MAX_PATHS` addresses in all, 16. With 4 the fifth got nothing.
#[test]
fn rebound_client() {
    assert_eq!(quic::path::MAX_PATHS, 16);
    let (mut r, mut c, mut got) = (Rig::new(), Client::new(), Vec::new());
    handshake(&mut r, &mut c, &addr(51000), &mut got);
    for i in 0..quic::path::MAX_PATHS as u64 {
        let from = addr(51000 + i as u16);
        let mut frames = if i == 0 { vec![stream(2, 0, &[0x00, 0x04, 0x00], false)] } else { vec![] };
        frames.push(stream(4 * i, 0, &get(), true));
        for _ in 0..4 {
            let largest = c.largest[idx(Level::OneRtt)].unwrap();
            frames.push(Frame::Ack(AckFrame { largest, delay: 0, first_range: largest, ranges: vec![].into(), ecn: None }));
            let ds = c.datagrams(Some(frames));
            frames = vec![Frame::Ping];
            for d in r.answers(from.clone(), ds) {
                for (_, fs) in c.absorb(&d) {
                    for f in fs {
                        match f {
                            Frame::PathChallenge(x) => frames.push(Frame::PathResponse(x)),
                            Frame::Stream { stream_id, data, .. } if stream_id == 4 * i => got.push((stream_id, data.to_vec())),
                            _ => {},
                        }
                    }
                }
            }
        }
        let w: Vec<u8> = got.iter().filter(|(id, _)| *id == 4 * i).flat_map(|(_, d)| d.clone()).collect();
        assert!(!w.is_empty(), "no response at address {i}");
        check_response(&w);
    }
}

/// RFC 9000 §9, §9.3: a client with a zero-length connection ID that moves to another address and takes another of the server's IDs
/// there is challenged and answered at the new one (docs/rca/2026-12-27-moved-client-without-a-cid.md). It got nothing at either.
#[test]
fn moved_client_without_a_cid() {
    let (mut r, mut c, mut got) = (Rig::new(), Client::without_cid(), Vec::new());
    let (a, b) = (addr(52000), addr(52001));
    handshake(&mut r, &mut c, &a, &mut got);
    // The client's Finished; the server's answer brings its connection IDs.
    let ds = c.datagrams(None);
    let mut spare = None;
    for d in r.exchange(a, ds) {
        for (_, fs) in c.absorb(&d) {
            for f in fs {
                if let Frame::NewConnectionId { cid, .. } = f {
                    spare = Some(cid);
                }
            }
        }
    }
    c.dcid = spare.expect("a second connection ID of the server's");
    let mut frames = vec![stream(2, 0, &[0x00, 0x04, 0x00], false), stream(0, 0, &get(), true)];
    let (mut challenged, mut body) = (false, Vec::new());
    for _ in 0..4 {
        let ds = c.datagrams(Some(frames));
        frames = vec![Frame::Ping];
        let out = r.exchange_all(b, ds);
        for (d, to) in out {
            let got = c.absorb(&d);
            if to.b != b.b {
                // §9.3.3: the address left is challenged, and nothing else goes there.
                assert!(got.iter().all(|(_, fs)| fs.iter().all(|f| matches!(f, Frame::PathChallenge(_) | Frame::Padding))), "sent to the address left");
                continue;
            }
            for (_, fs) in got {
                for f in fs {
                    match f {
                        Frame::PathChallenge(x) => {
                            challenged = true;
                            frames.push(Frame::PathResponse(x));
                        },
                        Frame::Stream { stream_id: 0, data, .. } => body.extend(data.to_vec()),
                        _ => {},
                    }
                }
            }
        }
    }
    assert!(challenged, "no PATH_CHALLENGE at the new address");
    assert!(!body.is_empty(), "no response at the new address");
    check_response(&body);
}

/// Row mm-revert-too-small. RFC 9000 §14.2: no datagram but a probe or a close goes on a path found to carry no 1200 bytes. The client moves to
/// `b`, answers the short challenge there, loses the one in 1200 bytes, and is heard at `b` again once its time is over. It then moves to `n`,
/// which never answers. The server reverts to `a`, though it validated `b` last and heard the client there since: `master::last_valid` names `b`,
/// which is `too_small`, so `reverts_past` lets the server go past it.
#[test]
fn a_revert_passes_over_a_path_that_carries_no_1200_bytes() {
    let (mut r, mut c, mut got) = (Rig::new(), Client::without_cid(), Vec::new());
    let (a, b, n) = (addr(52020), addr(52021), addr(52022));
    handshake(&mut r, &mut c, &a, &mut got);
    let ds = c.datagrams(None);
    let mut spare = None;
    for d in r.exchange(a, ds) {
        for (_, fs) in c.absorb(&d) {
            for f in fs {
                if let Frame::NewConnectionId { cid, .. } = f {
                    spare = Some(cid);
                }
            }
        }
    }
    let ack = |c: &Client| {
        let largest = c.largest[idx(Level::OneRtt)].unwrap();
        Frame::Ack(AckFrame { largest, delay: 0, first_range: largest, ranges: vec![].into(), ecn: None })
    };
    // One datagram from `from`, then turns with no time passing but the clock's own reads.
    let say = |r: &mut Rig, c: &mut Client, from: Addr, fs: Vec<Frame>| {
        let ds = c.datagrams(Some(fs));
        r.io.out.clear();
        r.io.inq.extend(ds.into_iter().map(|d| (d, from)));
        r.io.until = Some(0);
        for _ in 0..8 {
            r.turn();
        }
        r.io.until = None;
        let mut out = Vec::new();
        for (d, to) in std::mem::take(&mut r.io.out) {
            for (_, fs) in c.absorb(&d) {
                out.push((to.b, d.len(), fs));
            }
        }
        out
    };
    let challenge = |out: &[([u8; 19], usize, Vec<Frame>)], at: &Addr| {
        out.iter().filter(|x| x.0 == at.b).flat_map(|x| x.2.iter().filter_map(move |f| match f {
            Frame::PathChallenge(d) => Some((*d, x.1)),
            _ => None,
        })).next_back()
    };
    // To `b`, in small datagrams: the challenge there is a short one, and its answer brings the one in 1200 bytes.
    c.dcid = spare.expect("a second connection ID of the server's");
    let f = vec![ack(&c), Frame::Ping];
    let out = say(&mut r, &mut c, b, f);
    let (short, len) = challenge(&out, &b).expect("a challenge at b");
    assert!(len < 1200);
    let f = vec![ack(&c), Frame::PathResponse(short)];
    let out = say(&mut r, &mut c, b, f);
    let f = vec![ack(&c), Frame::Ping];
    let out2 = say(&mut r, &mut c, b, f);
    let (_, len) = challenge(&out, &b).or(challenge(&out2, &b)).expect("the probe of 1200 bytes");
    assert_eq!(len, 1200);
    // Its time passes: `b` is marked, and the connection is back on `a`.
    r.io.now += 4_000_000;
    r.turn();
    // A packet the client sent from `b` before it left there comes late: after the probe's time, and after one from `n`, which it
    // moves to with a request whose response stays unacknowledged.
    let f = vec![ack(&c), Frame::Ping];
    let late = c.datagrams(Some(f));
    let f = vec![ack(&c), stream(2, 0, &[0x00, 0x04, 0x00], false), stream(0, 0, &get(), true)];
    let out = say(&mut r, &mut c, n, f);
    assert!(challenge(&out, &n).is_some(), "no challenge at n");
    r.io.now += 1_000_000;
    r.io.out.clear();
    r.io.inq.extend(late.into_iter().map(|d| (d, b)));
    let probing = |f: &Frame| matches!(f, Frame::PathChallenge(_) | Frame::PathResponse(_) | Frame::NewConnectionId { .. } | Frame::Padding);
    let t = r.io.now;
    r.io.until = Some(0);
    for _ in 0..4 {
        r.turn();
    }
    r.io.until = None;
    // The time of the challenge at `n` passes, that of a second probe at `b` not yet.
    let mut back = None;
    while back.is_none() && r.io.now < t + 2_500_000 {
        for (d, to) in std::mem::take(&mut r.io.out) {
            for (_, fs) in c.absorb(&d) {
                if fs.iter().any(|f| !probing(f)) && to.b != n.b {
                    back = Some(to.b[18]);
                }
                assert!(to.b != b.b || fs.iter().all(probing), "data to b");
            }
        }
        r.io.now += 100_000;
        r.turn();
    }
    assert_eq!(back, Some(a.b[18]), "the revert goes to a (b is {})", b.b[18]);
}

/// RFC 9000 §9.3.2, §8.2.4 (docs/rca/2026-12-29-validation-expired-served-late.md): two connections' timers are due at once and the
/// turn's timer goes to the other one. The datagram's connection, whose validation of its new path is over, is back at the address it
/// had validated before it takes the datagram or sends for it.
/// A server whose client `c` (at `a`) moved to `b` and is challenged there, unanswered, with another connection (`o`) whose
/// probe timeout is due earlier than that validation. `.4`: the challenge's data.
fn challenged_elsewhere() -> (Rig, Client, [Addr; 3], u64, [u8; 8]) {
    // The other connection: a flight out and unanswered, so its probe timeout (999 ms, no round trip known) is armed.
    let (mut r, mut other, mut c) = (Rig::new(), Client::with_odcid([7; 8]), Client::without_cid());
    let mut got = Vec::new();
    let (a, b, o) = (addr(52010), addr(52011), addr(52012));
    handshake(&mut r, &mut c, &a, &mut got);
    let ds = c.datagrams(None);
    let mut spare = None;
    for d in r.exchange(a, ds) {
        for (_, fs) in c.absorb(&d) {
            for f in fs {
                if let Frame::NewConnectionId { cid, .. } = f {
                    spare = Some(cid);
                }
            }
        }
    }
    let ds = other.datagrams(None);
    r.io.inq.extend(ds.into_iter().map(|d| (d, o)));
    while !r.io.inq.is_empty() {
        r.turn();
    }
    let its_probe = r.io.now + 999_000;
    r.io.now = its_probe - 2_000;
    // The client moves to `b`, is challenged there, and is heard there no more.
    c.dcid = spare.expect("a second connection ID of the server's");
    let ack = |c: &Client| {
        let largest = c.largest[idx(Level::OneRtt)].unwrap();
        Frame::Ack(AckFrame { largest, delay: 0, first_range: largest, ranges: vec![].into(), ecn: None })
    };
    let f = vec![ack(&c), Frame::Ping];
    let ds = c.datagrams(Some(f));
    r.io.out.clear();
    r.io.inq.extend(ds.into_iter().map(|d| (d, b)));
    r.turn();
    assert!(r.io.out.iter().any(|(_, to)| to.b == b.b), "nothing to the new address");
    // what waits is taken in; no time passes
    r.io.until = Some(0);
    for _ in 0..3 {
        r.turn();
    }
    r.io.until = None;
    let mut challenge = None;
    for (d, to) in std::mem::take(&mut r.io.out) {
        if to.b != o.b {
            for (_, fs) in c.absorb(&d) {
                for f in fs {
                    if let (Frame::PathChallenge(x), true) = (f, to.b == b.b) {
                        challenge = Some(x);
                    }
                }
            }
        }
    }
    (r, c, [a, b, o], its_probe, challenge.expect("a challenge at the new address"))
}

#[test]
fn a_validation_over_is_acted_on_before_the_datagram() {
    let (mut r, mut c, [a, b, o], its_probe, challenge) = challenged_elsewhere();
    // Both are due: the other's probe timeout, the earlier one, and the validation of `b`. The answer to the challenge there comes
    // now, too late (§8.2.4): the connection is back on `a`, and an answer is a probing frame that does not move it (§9.3).
    r.io.now = its_probe + 5_000_000;
    let ds = c.datagrams(Some(vec![Frame::PathResponse(challenge)]));
    r.io.inq.extend(ds.into_iter().map(|d| (d, b)));
    r.turn();
    assert!(r.io.inq.is_empty(), "the datagram was not this turn's work");
    let probing = |f: &Frame| matches!(f, Frame::PathChallenge(_) | Frame::PathResponse(_) | Frame::NewConnectionId { .. } | Frame::Padding);
    let mut acked = false;
    for (d, to) in std::mem::take(&mut r.io.out) {
        if to.b == o.b {
            continue;
        }
        for (_, fs) in c.absorb(&d) {
            acked |= to.b == a.b && fs.iter().any(|f| matches!(f, Frame::Ack(_)));
            assert!(to.b != b.b || fs.iter().all(probing), "sent on the failed path: {fs:?}");
        }
    }
    assert!(acked, "the answer was not acknowledged at the address the connection is on");
}

/// The same for `Server::part`: what it sends a connection whose validation is over goes where the connection is.
/// And on a draw with no connection IDs for the timer unit: the timer is served all the same, so nothing goes where the
/// validation failed (docs/rca/2026-12-31-starved-timer-sent-late.md).
#[test]
fn a_validation_over_is_acted_on_before_a_part_on_a_draw_without_ids() {
    let (mut r, mut c, [a, b, _], its_probe, _) = challenged_elsewhere();
    r.io.now = its_probe + 5_000_000;
    r.io.stop = true;
    let s = shell::server::Server::stop(r.s.take().unwrap());
    r.io.out.clear();
    r.io.flat_first = Some(0xaa);
    let _s = shell::server::Server::part(s, 0, false, &mut r.io);
    let mut told = false;
    for (d, to) in std::mem::take(&mut r.io.out) {
        for (_, fs) in c.absorb(&d) {
            assert!(to.b != b.b, "sent on the failed path: {fs:?}");
            told |= to.b == a.b && fs.iter().any(|f| matches!(f, Frame::Stream { .. }));
        }
    }
    assert!(told, "no GOAWAY at the address the connection is on");
}

#[test]
fn a_validation_over_is_acted_on_before_a_part() {
    let (mut r, mut c, [a, b, _], its_probe, _) = challenged_elsewhere();
    r.io.now = its_probe + 5_000_000;
    r.io.stop = true;
    let s = shell::server::Server::stop(r.s.take().unwrap());
    r.io.out.clear();
    let _s = shell::server::Server::part(s, 0, false, &mut r.io);
    let mut told = false;
    for (d, to) in std::mem::take(&mut r.io.out) {
        for (_, fs) in c.absorb(&d) {
            assert!(to.b != b.b, "sent on the failed path: {fs:?}");
            told |= to.b == a.b && fs.iter().any(|f| matches!(f, Frame::Stream { .. }));
        }
    }
    assert!(told, "no GOAWAY at the address the connection is on");
}

/// A draw with no IDs for the timer unit ahead of a backlog step puts nothing off: the timer is served all the same and
/// issues none (RFC 9000 §5.1.1), and the step is taken in the same turn.
#[test]
fn a_backlog_step_without_ids_is_taken() {
    let (mut r, mut c, from, mut got) = (Rig::new(), Client::new(), addr(52020), Vec::new());
    handshake(&mut r, &mut c, &from, &mut got);
    let frames = vec![stream(2, 0, &[0x00, 0x04, 0x00], false), stream(0, 0, &get(), true), stream(4, 0, &get(), true)];
    let ds = c.datagrams(Some(frames));
    // one turn takes them, sends the first response and leaves the second to a backlog step
    r.io.inq.extend(ds.into_iter().map(|d| (d, from)));
    r.turn();
    assert!(r.io.inq.is_empty());
    for (d, _) in std::mem::take(&mut r.io.out) {
        absorb_all(&mut c, &[d], &mut got);
    }
    assert!(got.iter().all(|(id, _)| *id != 4), "no backlog step left to put off");
    // its probe timeout passes with the step still waiting
    r.io.now += 1_500_000;
    r.io.flat_first = Some(0xaa);
    r.turn();
    for (d, _) in std::mem::take(&mut r.io.out) {
        absorb_all(&mut c, &[d], &mut got);
    }
    check_response(&got.iter().find(|(id, _)| *id == 4).expect("the step was not taken").1);
}

/// The work's connection has a timer due and is not the one the turn's first half served: its unit runs ahead of the work,
/// and what it queued is sent in the same turn, though the datagram itself (junk) asks for nothing.
#[test]
fn a_timer_served_ahead_of_the_work_is_sent_in_its_turn() {
    let (mut r, mut other, mut c) = (Rig::new(), Client::with_odcid([7; 8]), Client::without_cid());
    let (o, a) = (addr(52030), addr(52031));
    let mut got = Vec::new();
    // two flights out and unanswered, `other`'s probe timeout the earlier one
    for (from, ds) in [(o, other.datagrams(None)), (a, c.datagrams(None))] {
        r.io.inq.extend(ds.into_iter().map(|d| (d, from)));
        r.io.until = Some(0);
        while !r.io.inq.is_empty() {
            r.turn();
        }
        for _ in 0..3 {
            r.turn();
        }
        r.io.until = None;
        r.io.now += 1_000;
    }
    for (d, to) in std::mem::take(&mut r.io.out) {
        if to.b == a.b {
            absorb_all(&mut c, &[d], &mut got);
        }
    }
    r.io.now += 2_000_000;
    let mut junk = vec![0x40];
    junk.extend_from_slice(&c.dcid);
    junk.extend_from_slice(&[0x5a; 40]);
    r.io.inq.push_back((junk, a));
    r.turn();
    assert!(r.io.inq.is_empty(), "the datagram was not this turn's work");
    let to: Vec<_> = r.io.out.iter().map(|(_, t)| t.b).collect();
    assert!(to.contains(&o.b), "the first half's probe was not sent");
    assert!(to.contains(&a.b), "the probe served ahead of the work was not sent");
}

#[test]
fn two_requests_answered_in_order() {
    let got = serve(2);
    for id in [0, 4] {
        let r = got.iter().find(|(i, _)| *i == id).unwrap_or_else(|| panic!("no response on stream {id}"));
        check_response(&r.1);
    }
}

/// C34 regression (docs/rca/2026-12-13-second-request-dropped.md): two requests in one datagram are both answered,
/// the second from the glue's held heads on a later unit.
#[test]
fn two_requests_in_one_datagram_both_answered() {
    let mut r = Rig::new();
    let mut c = Client::new();
    let from = addr(50002);
    let mut got = Vec::new();
    handshake(&mut r, &mut c, &from, &mut got);
    let frames = vec![stream(2, 0, &[0x00, 0x04, 0x00], false), stream(0, 0, &get(), true), stream(4, 0, &get(), true)];
    let ds = c.datagrams(Some(frames));
    step(&mut r, &mut c, from.clone(), ds, &mut got);
    for _ in 0..4 {
        let ds = c.datagrams(Some(vec![Frame::Ping]));
        step(&mut r, &mut c, from.clone(), ds, &mut got);
    }
    for id in [0, 4] {
        let r = got.iter().find(|(i, _)| *i == id).unwrap_or_else(|| panic!("no response on stream {id}"));
        check_response(&r.1);
    }
}

/// D13 through the shell: an inflated ClientHello whose bytes `[1, N)` came first, then the 1-byte gap fill. The
/// turns that follow pump the backlog, so the server's replies hold its Initial and Handshake flight; the exchange then
/// completes and the static response arrives, with no other datagram needed to move the handshake on.
#[test]
fn gap_filled_client_hello_completes_without_another_datagram() {
    let mut r = Rig::new();
    let mut c = Client::with_alpn_pad(200);
    let from = addr(50001);
    let mut got = Vec::new();
    let ch = c.take_ch();
    assert!(ch.len() >= 8192);
    let mut ds = Vec::new();
    let mut a = 1;
    while a < ch.len() {
        let b = (a + 1100).min(ch.len());
        ds.push(c.ch_dgram(&ch, a, b));
        a = b;
    }
    step(&mut r, &mut c, from.clone(), ds, &mut got);
    let gap = c.ch_dgram(&ch, 0, 1);
    let kinds = step(&mut r, &mut c, from.clone(), vec![gap], &mut got);
    assert!(kinds.contains(&PacketKind::Initial) && kinds.contains(&PacketKind::Handshake), "{kinds:?}");
    for round in 0..8u64 {
        if !c.handshaking() && round > 1 {
            break;
        }
        let ds = c.datagrams(None);
        step(&mut r, &mut c, from.clone(), ds, &mut got);
    }
    assert!(!c.handshaking());
    let ds = c.datagrams(Some(vec![stream(2, 0, &[0x00, 0x04, 0x00], false), stream(0, 0, &get(), true)]));
    step(&mut r, &mut c, from.clone(), ds, &mut got);
    for _ in 0..4 {
        let ds = c.datagrams(Some(vec![Frame::Ping]));
        step(&mut r, &mut c, from.clone(), ds, &mut got);
    }
    let r = got.iter().find(|(id, _)| *id == 0).expect("a response on stream 0");
    check_response(&r.1);
}


// ---- the deleted shell.rs and initial_exchange.rs, through `Server` ---------------------------------------------------

fn pem(f: &str) -> Vec<u8> {
    std::fs::read(format!("{DATA}{f}")).unwrap()
}

#[test]
fn loads_p256_pem() {
    assert!(Rig::with(&pem("cert.pem"), &pem("key.pem")).is_some());
}

#[test]
fn rejects_mismatched_key() {
    assert!(Rig::with(&pem("cert.pem"), &pem("leaf-key.pem")).is_none());
}

#[test]
fn rejects_rsa_key() {
    assert!(Rig::with(&pem("cert.pem"), &pem("rsa-key.pem")).is_none());
}

#[test]
fn loader_fails_closed() {
    let (cert, key, leaf_key) = (pem("cert.pem"), pem("key.pem"), pem("leaf-key.pem"));
    let cat = |a: &[u8], b: &[u8]| [a, b].concat();
    let keys = String::from_utf8(key.clone()).unwrap();
    // Two keys, a key in the certificate file, junk outside blocks, a damaged body.
    assert!(Rig::with(&cert, &cat(&key, &leaf_key)).is_none());
    assert!(Rig::with(&cat(&cert, &key), &key).is_none());
    // Junk outside blocks is accepted by the verified loader (RFC 7468 allows explanatory text), unlike the legacy one.
    assert!(Rig::with(&cert, &cat(b"junk\n", &key)).is_some());
    assert!(Rig::with(&cert, keys.replace("MIG", "MIH").as_bytes()).is_none());
    assert!(Rig::with(&cert, keys.replace("-----END PRIVATE KEY-----", "-----END KEY-----").as_bytes()).is_none());
    assert!(Rig::with(b"", &key).is_none());
    assert!(Rig::with(&cert, b"").is_none());
}

fn assert_a2_close(d: &[u8]) {
    use quic::aead::KeyPair;
    let kc = [Some(KeyPair { rx: qc::SERVER, tx: qc::CLIENT }), None, None];
    let (p, used) = quic::protect::unprotect(d, &quic::protect::lend_keys(&kc), &[None; 3], Tracked::assume_new()).0.ok().unwrap();
    assert_eq!(used, d.len());
    let p = p.unwrap();
    assert!(matches!(p.kind, PacketKind::Initial));
    assert!(p.dcid.is_empty());
    assert_eq!(p.scid.len(), 8);
    assert_eq!(p.pn, 0);
    assert_eq!(p.frames, [Frame::ConnectionClose { app: false, error_code: 0x178, frame_type: 0, reason: vec![] }]);
}

/// `d` is one Initial holding only CONNECTION_CLOSE `code`, to SCID `scid` from `dcid`, under `dcid`'s Initial keys
/// (RFC 9000 §5.2.2).
fn assert_refusal(d: &[u8], dcid: &[u8], scid: &[u8], code: u64) {
    let kc = [Some(swapped(initial_keys(dcid))), None, None];
    let (p, used) = quic::protect::unprotect(d, &quic::protect::lend_keys(&kc), &[None; 3], Tracked::assume_new()).0.ok().unwrap();
    assert_eq!(used, d.len());
    let p = p.unwrap();
    assert!(matches!(p.kind, PacketKind::Initial));
    assert_eq!((&p.dcid[..], &p.scid[..], p.pn), (scid, dcid, 0));
    assert_eq!(p.frames, [Frame::ConnectionClose { app: false, error_code: code, frame_type: 0, reason: vec![] }]);
}

const CONNECTION_REFUSED: u64 = 0x02;
const INVALID_TOKEN: u64 = 0x0b;

/// A.2's Initial (a ClientHello without h3) is answered by one Initial holding CONNECTION_CLOSE 0x178; the same
/// datagram again finds the registered connection (no second connection, nothing else sent that fails).
#[test]
fn a2_gets_close_0x178() {
    let mut r = Rig::new();
    let out = r.exchange(addr(1), vec![qc::A2.to_vec()]);
    assert_eq!(out.len(), 1);
    assert_a2_close(&out[0]);
    assert!(r.exchange(addr(1), vec![qc::A2.to_vec()]).len() <= 1);
}

/// A connection that timed out is gone: the same Initial from the same address is accepted again.
#[test]
fn timeout_close_frees_slot() {
    let mut r = Rig::new();
    assert_eq!(r.exchange(addr(1), vec![qc::A2.to_vec()]).len(), 1);
    r.io.now += 60_000_000;
    r.exchange(addr(1), vec![]);
    r.io.now += 60_000_000;
    let out = r.exchange(addr(1), vec![qc::A2.to_vec()]);
    assert_eq!(out.len(), 1);
    assert_a2_close(&out[0]);
}

/// One random pool per turn (2026-11-07 audit finding 4): the pool the turn draws is the only one it uses.
#[test]
fn one_random_draw_per_turn() {
    let mut r = Rig::new();
    let d0 = r.io.draws;
    assert_eq!(d0, 1, "boot draws the table key's pool");
    r.io.inq.push_back((qc::A2.to_vec(), addr(1)));
    r.io.inq.push_back((qc::A2.to_vec(), addr(1)));
    r.s = Some(Server::turn(r.s.take().unwrap(), &mut r.io));
    r.s = Some(Server::turn(r.s.take().unwrap(), &mut r.io));
    assert_eq!(r.io.draws, d0 + 2);
    assert_eq!(r.io.out.len(), 2);
}

fn initial_1199() -> Vec<u8> {
    use quic::datagram::OutPacket;
    let p = OutPacket {
        kind: PacketKind::Initial,
        dcid: qc::S1.to_vec(),
        scid: vec![],
        pn: 2,
        pn_len: 4,
        frames: vec![Frame::Crypto { offset: 0, data: qc::A2_CRYPTO.to_vec() }],
        padding: 916,
        spin: false,
    };
    let mut d = Vec::new();
    quic::protect::protect(&p, &qc::CLIENT, &mut d);
    assert_eq!(d.len(), 1199);
    d
}

#[test]
fn initial_1199_ignored() {
    let mut r = Rig::new();
    assert!(r.exchange(addr(1), vec![initial_1199()]).is_empty());
    let out = r.exchange(addr(1), vec![qc::A2.to_vec()]);
    assert_eq!(out.len(), 1);
    assert_a2_close(&out[0]);
}

/// `RETRY_HS`th handshake on: the server asks for a Retry (`quic::api_spec::p10a::retry_hs_at`).
const RETRY_HS: u64 = 8;

/// Fills the server with `RETRY_HS` handshakes that never go past their first flight.
fn load(r: &mut Rig) {
    for i in 0..RETRY_HS {
        let mut c = Client::with_odcid([0x40 + i as u8; 8]);
        assert!(!r.exchange(addr(100 + i as u16), c.datagrams(None)).is_empty());
    }
}

/// The new SCID and the token of the one Retry packet in `out`, which answers an Initial from SCID `qc::C1`.
fn retry_of(out: &[Vec<u8>]) -> (Vec<u8>, Vec<u8>) {
    assert_eq!(out.len(), 1);
    let d = &out[0];
    assert_eq!((d[0] & 0xf0, &d[1..5]), (0xf0, &[0, 0, 0, 1][..]));
    let n = 6 + qc::C1.len();
    assert_eq!((d[5] as usize, &d[6..n]), (qc::C1.len(), &qc::C1[..]));
    let m = n + 1 + d[n] as usize;
    (d[n + 1..m].to_vec(), d[m..d.len() - 16].to_vec())
}

/// A padded client Initial to `dcid` with `token`, carrying `ch`.
fn token_initial(dcid: &[u8], token: &[u8], ch: &[u8], pn: u64) -> Vec<u8> {
    let k = swapped(initial_keys(dcid)).tx;
    let mut pt = Vec::new();
    pt.extend_from_slice(&[0x06, 0x00, 0x40 | (ch.len() >> 8) as u8, ch.len() as u8]);
    pt.extend_from_slice(ch);
    let mut h = vec![0xc3, 0, 0, 0, 1, dcid.len() as u8];
    h.extend_from_slice(dcid);
    h.push(qc::C1.len() as u8);
    h.extend_from_slice(&qc::C1);
    h.extend_from_slice(&[0x40 | (token.len() >> 8) as u8, token.len() as u8]);
    h.extend_from_slice(token);
    let len = 1200 - h.len() - 2;
    pt.resize(len - 4 - 16, 0);
    h.extend_from_slice(&[0x40 | (len >> 8) as u8, len as u8]);
    let o = h.len();
    h.extend_from_slice(&(pn as u32).to_be_bytes());
    let ct = seal_packet(&k, pn, &h, &pt);
    h.extend_from_slice(&ct);
    apply_hp(&mut h, 0, o, &k.hp);
    h
}

/// Under load an Initial without a token gets a Retry and no connection; the token brings one from the same address
/// only, and none once it has expired (RFC 9000 §8.1.2, §8.1.3).
#[test]
fn retry_under_load() {
    let mut r = Rig::new();
    load(&mut r);
    let from = addr(9);
    let mut c = Client::new();
    let ch = c.take_ch();
    let first = c.ch_dgram(&ch, 0, ch.len());
    let out = r.answers(from.clone(), vec![first.clone()]);
    let (scid, token) = retry_of(&out);
    assert_ne!(scid, qc::S1.to_vec());
    assert!(out[0].len() <= first.len());
    // From another address: INVALID_TOKEN, neither another Retry nor a connection (RFC 9000 §8.1.2).
    let again = token_initial(&scid, &token, &ch, 1);
    let out = r.answers(addr(10), vec![again.clone()]);
    assert_eq!(out.len(), 1);
    assert_refusal(&out[0], &scid, &qc::C1, INVALID_TOKEN);
    // A token that is not ours counts as none: a Retry.
    let mut bad = token.clone();
    bad[0] ^= 1;
    retry_of(&r.answers(addr(11), vec![token_initial(&scid, &bad, &ch, 1)]));
    // From its own address, a connection: the server's first flight opens with an Initial packet.
    let out = r.answers(from, vec![again]);
    assert_eq!(out[0][0] & 0xf0, 0xc0);
}

#[test]
fn expired_retry_token_is_closed() {
    let mut r = Rig::new();
    let from = addr(9);
    load(&mut r);
    let mut c = Client::new();
    let ch = c.take_ch();
    let first = c.ch_dgram(&ch, 0, ch.len());
    let (scid, token) = retry_of(&r.answers(from.clone(), vec![first]));
    r.io.now += 10_000_001;
    r.exchange(addr(1), vec![]);
    let d = token_initial(&scid, &token, &ch, 1);
    let out = r.answers(from, vec![d]);
    assert_eq!(out.len(), 1);
    assert_refusal(&out[0], &scid, &qc::C1, INVALID_TOKEN);
}

fn unknown_version(len: usize) -> Vec<u8> {
    let mut d = vec![0xc0, 0x1a, 0x2a, 0x3a, 0x4a, 0x08];
    d.extend_from_slice(&qc::S1);
    d.push(0);
    d.resize(len, 0);
    d
}

fn vn_reply() -> Vec<u8> {
    let mut exp = vec![0xc0, 0, 0, 0, 0, 0x00, 0x08];
    exp.extend_from_slice(&qc::S1);
    exp.extend_from_slice(&[0, 0, 0, 1]);
    exp
}

const PROBE_DCID: [u8; 8] = [0xa5; 8];
const PROBE_SCID: [u8; 4] = [0x5a; 4];

/// An unknown-version Initial whose connection IDs differ from `unknown_version`'s.
fn probe() -> Vec<u8> {
    let mut d = vec![0xc0, 0x1a, 0x2a, 0x3a, 0x4a, 0x08];
    d.extend_from_slice(&PROBE_DCID);
    d.push(PROBE_SCID.len() as u8);
    d.extend_from_slice(&PROBE_SCID);
    d.resize(1200, 0);
    d
}

fn probe_vn() -> Vec<u8> {
    let mut exp = vec![0xc0, 0, 0, 0, 0, PROBE_SCID.len() as u8];
    exp.extend_from_slice(&PROBE_SCID);
    exp.push(PROBE_DCID.len() as u8);
    exp.extend_from_slice(&PROBE_DCID);
    exp.extend_from_slice(&[0, 0, 0, 1]);
    exp
}

#[test]
fn unknown_version_gets_one_vn() {
    let mut r = Rig::new();
    assert_eq!(r.exchange(addr(1), vec![probe()]), vec![probe_vn()]);
    assert_eq!(r.exchange(addr(1), vec![unknown_version(1200)]), vec![vn_reply()]);
}

#[test]
fn small_unknown_version_dropped() {
    let mut r = Rig::new();
    assert!(r.exchange(addr(1), vec![unknown_version(1199)]).is_empty());
}

/// `n` bytes of a short header packet to `dcid`.
fn short(dcid: &[u8], n: usize) -> Vec<u8> {
    let mut d = vec![0x4e; n];
    d[1..1 + dcid.len()].copy_from_slice(dcid);
    d
}

/// RFC 9000 §10.3: a short header packet for no connection gets one reset, smaller than it and at most 43 bytes, its token
/// the one the boot draw's key gives the connection ID; one of 21 bytes, or a long header, gets nothing.
#[test]
fn unknown_connection_gets_a_reset() {
    let mut r = Rig::new();
    let mut pool = Pool::zero();
    r.io.draws = 0;
    r.io.random(&mut pool, &mut Pool::zero());
    let cid = [0x77u8; 8];
    let key = ring::hmac::Key::new(ring::hmac::HMAC_SHA256, &pool.sec[48..64]);
    let mac = ring::hmac::sign(&key, &cid);
    for (n, want) in [(22, 21), (43, 42), (44, 43), (1200, 43)] {
        let out = r.exchange(addr(9), vec![short(&cid, n)]);
        assert_eq!(out.len(), 1);
        assert_eq!((out[0].len(), out[0][0] & 0xc0), (want, 0x40));
        assert_eq!(&out[0][want - 16..], &mac.as_ref()[..16]);
    }
    assert!(r.exchange(addr(9), vec![short(&cid, 21)]).is_empty());
    let mut long = short(&cid, 1200);
    long[..15].copy_from_slice(&[0xe0, 0, 0, 0, 1, 8, 1, 2, 3, 4, 5, 6, 7, 8, 0]);
    assert!(r.exchange(addr(9), vec![long]).is_empty());
}

/// The reset for a dropped connection carries the token the connection issued with the ID, so its client knows it; while the
/// connection lives a packet to any ID it issued, retired ones included, gets no reset.
#[test]
fn dropped_connection_is_reset_with_the_issued_token() {
    let mut r = Rig::new();
    let (from, mut c) = (addr(50001), Client::new());
    let mut ids = Vec::new();
    handshake(&mut r, &mut c, &from, &mut Vec::new());
    for _ in 0..3 {
        let ds = c.datagrams(Some(vec![Frame::Ping]));
        for d in r.exchange(from.clone(), ds) {
            for (_, fs) in c.absorb(&d) {
                for f in fs {
                    if let Frame::NewConnectionId { seq, cid, reset_token, .. } = f {
                        ids.push((seq, cid, reset_token));
                    }
                }
            }
        }
    }
    assert_eq!(ids.len(), 3);
    let ds = c.datagrams(Some(vec![Frame::RetireConnectionId(ids[0].0)]));
    r.exchange(from.clone(), ds);
    for (_, cid, token) in &ids {
        let out = r.exchange(from.clone(), vec![short(cid, 100)]);
        assert!(out.iter().all(|d| !d.ends_with(token)));
    }
    for _ in 0..3 {
        r.io.now += 60_000_000;
        r.exchange(from.clone(), vec![]);
    }
    for (_, cid, token) in &ids {
        let out = r.exchange(from.clone(), vec![short(cid, 100)]);
        assert_eq!(out.len(), 1);
        assert_eq!(out[0].len(), 43);
        assert!(out[0].ends_with(token));
    }
}

/// Turns until the server waits with nothing due, then returns that wait's deadline.
fn sleep_deadline(r: &mut Rig) -> Option<u64> {
    let n = r.io.waits.len();
    for _ in 0..100 {
        r.turn();
        if r.io.waits.len() > n {
            return r.io.waits[n].1;
        }
    }
    panic!("the server never waited");
}

/// A datagram for no connection costs one turn that sends one Stateless Reset and touches no connection, and a datagram
/// for one connection leaves the other alone.
#[test]
fn datagram_touches_only_its_connection() {
    let mut r = Rig::new();
    let (a, b) = (addr(50001), addr(50002));
    let (mut ca, mut cb) = (Client::with_odcid([0xa1; 8]), Client::with_odcid([0xb2; 8]));
    // stream IDs repeat across connections, and each gets SETTINGS in its handshake (0.5-RTT)
    let (mut got_a, mut got_b) = (Vec::new(), Vec::new());
    handshake(&mut r, &mut ca, &a, &mut got_a);
    handshake(&mut r, &mut cb, &b, &mut got_b);
    let before = sleep_deadline(&mut r);
    assert!(before.is_some());
    for i in 0..50u8 {
        // a short header packet with a DCID nobody holds
        let mut junk = vec![0xee ^ i; 60];
        junk[0] = 0x40;
        let waits = r.io.waits.len();
        r.io.inq.push_back((junk, a.clone()));
        r.turn();
        assert!(r.io.inq.is_empty() && r.io.waits.len() == waits);
        let out = std::mem::take(&mut r.io.out);
        assert!(out.len() == 1 && out[0].0.len() == 43 && out[0].1.b == a.b);
    }
    // no timer moved
    assert_eq!(sleep_deadline(&mut r), before);
    for d in ca.datagrams(Some(vec![Frame::Ping])) {
        r.io.inq.push_back((d, a.clone()));
    }
    while !r.io.inq.is_empty() || r.io.out.is_empty() {
        r.turn();
    }
    assert!(r.io.out.iter().all(|(_, to)| to.b == a.b));
}

/// While a backlog waits, a datagram is taken at least every second turn, and the backlog is still served to its end.
#[test]
fn backlog_and_datagrams_alternate() {
    let mut r = Rig::new();
    let mut c = Client::with_alpn_pad(200);
    // a ClientHello longer than one backlog step, its first byte last
    let ch = c.take_ch();
    let mut a = 1;
    while a < ch.len() {
        let b = (a + 1100).min(ch.len());
        r.io.inq.push_back((c.ch_dgram(&ch, a, b), addr(1)));
        a = b;
    }
    r.io.inq.push_back((c.ch_dgram(&ch, 0, 1), addr(1)));
    while !r.io.inq.is_empty() {
        r.turn();
    }
    let mut junk = vec![0xee; 60];
    junk[0] = 0x40;
    let (mut skipped, mut in_a_row) = (0, 0);
    for _ in 0..50 {
        // the socket never runs dry
        r.io.inq.push_back((junk.clone(), addr(2)));
        let n = r.io.inq.len();
        r.turn();
        if r.io.inq.len() == n {
            skipped += 1;
            in_a_row += 1;
            assert!(in_a_row <= 1, "the datagrams waited for two units");
        } else {
            in_a_row = 0;
        }
    }
    assert!(skipped > 0, "no backlog step ran while datagrams waited");
    assert!(r.io.out.iter().any(|(_, to)| to.b == addr(1).b), "the connection was never served");
}

/// A wait is never until a time already past, and a woken server is back waiting after a few turns.
#[test]
fn timers_wake_the_server_without_a_spin() {
    let mut r = Rig::new();
    let mut c = Client::new();
    // the server's flight goes unacknowledged, so its PTO, then its idle timer, fire
    let ds = c.datagrams(None);
    r.exchange(addr(1), ds);
    let mut turns = 0;
    while r.io.waits.last().map_or(true, |w| w.1.is_some()) {
        r.turn();
        turns += 1;
        assert!(turns < 10_000, "the connection never timed out");
    }
    let waits = r.io.waits.len();
    assert!(waits > 4, "no timer ran");
    assert!(r.io.waits.iter().all(|(now, w)| w.map_or(true, |w| w > *now)));
    assert!(turns <= 4 * waits, "{turns} turns for {waits} waits");
}

/// A failed send is a lost datagram (RFC 9002 §6.2): the connection's PTO sends the flight again.
#[test]
fn failed_sends_are_retransmitted() {
    let mut r = Rig::new();
    let mut c = Client::new();
    let from = addr(1);
    let mut got = Vec::new();
    r.io.down = true;
    let ds = c.datagrams(None);
    assert!(r.exchange(from.clone(), ds).is_empty());
    assert!(r.io.waits.len() > 0);
    r.io.down = false;
    // The failed sends count against the amplification limit and the PTO probes are PINGs, so the client probes and
    // acknowledges as RFC 9002 §6.2.2.1 has it: the acknowledgement marks the lost flight.
    for _ in 0..200 {
        if !c.handshaking() {
            return;
        }
        let mut parts = c.crypto_parts();
        for (i, l) in [Level::Initial, Level::Handshake].into_iter().enumerate() {
            let ack = c.largest[i].map(|largest| Frame::Ack(AckFrame { largest, delay: 0, first_range: 0, ranges: vec![].into(), ecn: None }));
            if c.keys[i].is_some() {
                let frames = ack.into_iter().chain([Frame::Ping]);
                match parts.iter_mut().find(|p| p.0 == l) {
                    Some(p) => p.1.extend(frames),
                    None => parts.push((l, frames.collect())),
                }
            }
        }
        let ds = vec![c.dgram(parts)];
        step(&mut r, &mut c, from.clone(), ds, &mut got);
    }
    panic!("the flight never came again");
}

/// RFC 8446 §9.1: the shipped server boots on an RSA key with its primality certificate, and a client that
/// checks the CertificateVerify signature (rsa_pss_rsae_sha256) completes the handshake and is answered.
#[test]
fn rsa_key_boots_and_signs() {
    let f = |n: &str| std::fs::read(format!("{}/../loader/tests/data/{n}", env!("CARGO_MANIFEST_DIR"))).unwrap();
    let mut r = Rig::with(&f("rsa-cert.pem"), &f("rsa-key.pem")).expect("the RSA key boots");
    let mut c = Client::new();
    let from = addr(50000);
    let mut got = Vec::new();
    handshake(&mut r, &mut c, &from, &mut got);
    let ds = c.datagrams(Some(vec![stream(2, 0, &[0x00, 0x04, 0x00], false), stream(0, 0, &get(), true)]));
    step(&mut r, &mut c, from.clone(), ds, &mut got);
    let ds = c.datagrams(Some(vec![Frame::Ping]));
    step(&mut r, &mut c, from, ds, &mut got);
    check_response(&got.iter().find(|(id, _)| *id == 0).expect("a response").1);
}

/// The shipped units without the loop around them, so that a test sees the slots.
struct Bare {
    u: ShippedUnits<'static>,
    io: MockIo,
}

impl Bare {
    fn new() -> Bare {
        let args = vec![b"--cert".to_vec(), b"cert.pem".to_vec(), b"--key".to_vec(), b"key.pem".to_vec(), b"127.0.0.1:4433".to_vec()];
        let cfg = Box::leak(Box::new(None));
        let u = ShippedUnits::boot(&args, &pem("cert.pem"), &pem("key.pem"), &[1; 16], &[2; 32], &[3; 16], cfg, vstd::prelude::Tracked::assume_new());
        Bare { u: u.ok().expect("boot"), io: MockIo::new() }
    }

    /// One datagram delivered and what its connection then sends.
    fn feed(&mut self, d: &[u8], from: &Addr) -> Vec<(Vec<u8>, Addr)> {
        let (now, mut pool) = (self.io.clock(), Pool::zero());
        self.io.random(&mut pool, &mut Pool::zero());
        let ((slot, _, _), _) = self.u.on_datagram(d, from.clone(), now, &mut pool, &mut self.io, Tracked::assume_new());
        if let Some(c) = slot {
            self.u.transmit(c, now, &mut self.io, Tracked::assume_new());
        }
        std::mem::take(&mut self.io.out)
    }

    /// The ports of the addresses the one connection holds.
    fn held(&self) -> Vec<u16> {
        let conns: Vec<_> = self.u.slots.iter().flatten().collect();
        assert_eq!(conns.len(), 1);
        conns[0].addrs.iter().flatten().map(|a| u16::from_be_bytes([a.b[17], a.b[18]])).collect()
    }
}

/// docs/rca/2026-12-24-slot-before-open.md: datagrams with the connection's ID and nothing else right, from made-up addresses, take none
/// of its address slots, neither while unread CRYPTO would have one kept for its keys nor later; so a client whose address changes is
/// still followed (RFC 9000 §9). Before the fix each such datagram took one.
#[test]
fn unopened_datagrams_take_no_address() {
    // A ClientHello longer than one backlog step, its first byte last: its CRYPTO waits unread.
    let (mut b, mut c) = (Bare::new(), Client::with_alpn_pad(200));
    let ch = c.take_ch();
    let mut a = 1;
    while a < ch.len() {
        let e = (a + 1100).min(ch.len());
        b.feed(&c.ch_dgram(&ch, a, e), &addr(1));
        a = e;
    }
    b.feed(&c.ch_dgram(&ch, 0, 1), &addr(1));
    for p in 2..6 {
        b.feed(&short(&c.odcid, 40), &addr(p));
        assert_eq!(b.held(), [1]);
    }

    let (mut b, mut c) = (Bare::new(), Client::new());
    for _ in 0..4 {
        for d in c.datagrams(None) {
            for (r, _) in b.feed(&d, &addr(1)) {
                c.absorb(&r);
            }
        }
    }
    assert!(!c.handshaking());
    for p in 2..6 {
        b.feed(&short(&c.dcid, 40), &addr(p));
        assert_eq!(b.held(), [1]);
    }
    let ping = c.datagrams(Some(vec![Frame::Ping])).remove(0);
    let out = b.feed(&ping, &addr(9));
    assert_eq!(b.held(), [1, 9]);
    assert!(out.iter().any(|(_, to)| to.b == addr(9).b));
    // A copy of a packet processed opens and is not processed again.
    b.feed(&ping, &addr(10));
    assert_eq!(b.held(), [1, 9]);
}

/// `n` clients, each from an address of its own, finish the handshake and are heard no more; before that they acknowledge all they got if `acked`.
/// A day later: how many slots are held, and whether one more client gets an answer.
fn after_a_day(n: u16, acked: bool) -> (usize, bool) {
    let mut r = Rig::new();
    let client = |i: u16| Client::with_odcid([0x51, 7, 7, 7, 7, 7, (i >> 8) as u8, i as u8]);
    for i in 0..n {
        let (mut c, from) = (client(i), addr(20_000 + i));
        for _ in 0..6 {
            let ds = c.datagrams(None);
            let out = r.answers(from.clone(), ds);
            absorb_all(&mut c, &out, &mut Vec::new());
        }
        assert!(!c.handshaking());
        for _ in 0..if acked { 3 } else { 0 } {
            let largest = c.largest_one_rtt().expect("a 1-RTT packet");
            let ack = Frame::Ack(AckFrame { largest, delay: 0, first_range: largest, ranges: vec![].into(), ecn: None });
            let ds = c.datagrams(Some(vec![ack]));
            let out = r.answers(from.clone(), ds);
            absorb_all(&mut c, &out, &mut Vec::new());
        }
    }
    // the clock goes to each deadline that the server waits for
    let day = r.io.now + 24 * 3_600 * 1_000_000;
    for _ in 0..200_000 {
        r.turn();
        if r.io.now >= day {
            break;
        }
        if let Some((_, until)) = r.io.waits.pop() {
            r.io.now = until.map_or(day, |t| t.min(day)).max(r.io.now);
        }
        r.io.out.clear();
    }
    assert!(r.io.now >= day);
    let held = (0..256).filter(|c| r.s.as_ref().unwrap().holds(*c)).count();
    let mut c = client(n);
    let ds = c.datagrams(None);
    (held, !r.answers(addr(20_000 + n), ds).is_empty())
}

/// RFC 9000 §10.1: "the connection is silently closed and its state is discarded when it remains idle for longer than" the timeout. The control: so it is
/// when the client had acknowledged everything.
#[test]
fn clients_that_are_gone_free_their_slots() {
    assert_eq!(after_a_day(3, true), (0, true));
}

/// And when a packet was left unacknowledged: 102 clients that finish the handshake and vanish shut the server for good (row mm-idle-endless), before the
/// idle timeout was reckoned without the backoff of the probes that such a client never answers.
#[test]
fn clients_that_vanish_free_the_table() {
    assert_eq!(after_a_day(quic::route::MAX_CONNS as u16, false), (0, true));
}

/// RFC 9000 §10.3.1: a reset token is compared with those of the remote address the datagram came from, and no other. A client
/// that gives sixteen zero bytes as a token must not take the datagrams of another address that end so: they are answered as if it
/// had not (here with a Stateless Reset, §10.3), and the connection goes on.
#[test]
fn a_reset_token_counts_at_its_own_address_only() {
    let mut r = Rig::new();
    let (a, b) = (addr(50001), addr(50002));
    let mut c = Client::new();
    let mut got = Vec::new();
    handshake(&mut r, &mut c, &a, &mut got);
    let ds = c.datagrams(None);
    step(&mut r, &mut c, a.clone(), ds, &mut got);
    // Retire Prior To 1 makes the server send with the new ID, so that its token counts (§10.3.1).
    let new_id = Frame::NewConnectionId { seq: 1, retire_prior_to: 1, cid: vec![0xcc; 8], reset_token: [0; 16] };
    let ds = c.datagrams(Some(vec![new_id]));
    let out = r.exchange(a.clone(), ds);
    assert!(out.iter().any(|d| d[0] & 0x80 == 0 && d[1..9] == [0xcc; 8]), "nothing went under the new ID");
    let mut junk = vec![0x40; 100];
    junk[1..9].copy_from_slice(&[0x5b; 8]);
    junk[84..].fill(0);
    let out = r.answers(b, vec![junk]);
    assert_eq!(out.len(), 1, "the other address's datagram was swallowed");
    let ds = c.datagrams(Some(vec![Frame::Ping]));
    assert!(!r.answers(a, ds).is_empty(), "the connection was drained from another address");
}

/// RFC 9000 §10.3.1: nor does such a token keep another address's Initial from opening a connection, or its packet of an unknown version
/// from Version Negotiation (§6).
#[test]
fn a_reset_token_of_another_address_takes_no_initial_and_no_unknown_version() {
    let mut r = Rig::new();
    let a = addr(50001);
    let mut c = Client::new();
    let mut got = Vec::new();
    handshake(&mut r, &mut c, &a, &mut got);
    let ds = c.datagrams(None);
    step(&mut r, &mut c, a.clone(), ds, &mut got);
    let token = [0x77; 16];
    let new_id = Frame::NewConnectionId { seq: 1, retire_prior_to: 1, cid: vec![0xcc; 8], reset_token: token };
    let ds = c.datagrams(Some(vec![new_id]));
    let out = r.exchange(a.clone(), ds);
    assert!(out.iter().any(|d| d[0] & 0x80 == 0 && d[1..9] == [0xcc; 8]), "nothing went under the new ID");
    let mut unknown = vec![0xc0, 0x1a, 0x2a, 0x3a, 0x4a, 8, 1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 7, 6, 5, 4, 3, 2, 1];
    unknown.resize(1200 - 16, 0);
    unknown.extend_from_slice(&token);
    let out = r.answers(addr(50002), vec![unknown]);
    assert!(out.len() == 1 && out[0][1..5] == [0; 4], "no Version Negotiation");
    let mut ds = Client::with_odcid([0x31; 8]).datagrams(None);
    ds[0].extend_from_slice(&token);
    assert!(!r.answers(addr(50003), ds).is_empty(), "the Initial was swallowed");
    let ds = c.datagrams(Some(vec![Frame::Ping]));
    assert!(!r.answers(a, ds).is_empty(), "the connection was drained from another address");
}

/// A short packet of no connection of ours that ends in `token`.
fn ends_in(token: [u8; 16]) -> Vec<u8> {
    let mut junk = vec![0x40; 100];
    junk[1..9].copy_from_slice(&[0x5b; 8]);
    junk[84..].copy_from_slice(&token);
    junk
}

/// RFC 9000 §10.3.1: a token is compared with those of the remote address the datagram came from, so two clients at two addresses that give the same
/// token are each reset by it at their own.
#[test]
fn two_clients_with_one_token_are_each_reset_at_their_own_address() {
    let mut r = Rig::new();
    let token = [0x66; 16];
    let new_id = Frame::NewConnectionId { seq: 1, retire_prior_to: 1, cid: vec![0xcc; 8], reset_token: token };
    let mut clients = Vec::new();
    for (from, c) in [(addr(50001), Client::new()), (addr(50002), Client::with_odcid([0x31; 8]))] {
        let (mut c, mut got) = (c, Vec::new());
        handshake(&mut r, &mut c, &from, &mut got);
        let ds = c.datagrams(None);
        step(&mut r, &mut c, from.clone(), ds, &mut got);
        let ds = c.datagrams(Some(vec![new_id.clone()]));
        let out = r.answers(from.clone(), ds);
        assert!(out.iter().any(|d| d[0] & 0x80 == 0 && d[1..9] == [0xcc; 8]), "nothing went under the new ID");
        absorb_all(&mut c, &out, &mut got);
        clients.push((from, c));
    }
    for (from, mut c) in clients {
        assert!(r.answers(from.clone(), vec![ends_in(token)]).is_empty(), "the reset was answered");
        let ds = c.datagrams(Some(vec![Frame::Ping]));
        assert!(r.answers(from, ds).is_empty(), "the reset did not end its connection");
    }
}

/// RFC 9000 §10.3.1: a connection's token counts at the addresses its ID was sent to whoever else gave the same one, and also once that other has retired
/// it (docs/rca/2026-12-30-token-of-the-other-lost.md).
#[test]
fn a_token_retired_by_one_client_still_resets_the_other() {
    let mut r = Rig::new();
    let token = [0x66; 16];
    let new_id = Frame::NewConnectionId { seq: 1, retire_prior_to: 1, cid: vec![0xcc; 8], reset_token: token };
    let mut clients = Vec::new();
    for (from, c) in [(addr(50001), Client::new()), (addr(50002), Client::with_odcid([0x31; 8]))] {
        let (mut c, mut got) = (c, Vec::new());
        handshake(&mut r, &mut c, &from, &mut got);
        let ds = c.datagrams(None);
        step(&mut r, &mut c, from.clone(), ds, &mut got);
        let ds = c.datagrams(Some(vec![new_id.clone()]));
        let out = r.answers(from.clone(), ds);
        assert!(out.iter().any(|d| d[0] & 0x80 == 0 && d[1..9] == [0xcc; 8]), "nothing went under the new ID");
        absorb_all(&mut c, &out, &mut got);
        clients.push((from, c, got));
    }
    let (b, mut c, mut got) = clients.pop().unwrap();
    let (a, mut first, mut got1) = clients.pop().unwrap();
    // the first client, whose token the table has, retires it
    let again = Frame::NewConnectionId { seq: 2, retire_prior_to: 2, cid: vec![0xee; 8], reset_token: [0x77; 16] };
    let ds = first.datagrams(Some(vec![again]));
    step(&mut r, &mut first, a, ds, &mut got1);
    assert!(r.answers(b.clone(), vec![ends_in(token)]).is_empty(), "the reset was answered");
    let ds = c.datagrams(Some(vec![Frame::Ping]));
    assert!(r.answers(b, ds).is_empty(), "the reset did not end its connection");
    let _ = &mut got;
}

/// The same behind the first one's ID: the token's connection is told (docs/rca/2026-12-30-told-lookup-read-the-table.md).
#[test]
fn a_token_retired_by_one_client_still_resets_the_other_behind_its_id() {
    let mut r = Rig::new();
    let token = [0x66; 16];
    let new_id = Frame::NewConnectionId { seq: 1, retire_prior_to: 1, cid: vec![0xcc; 8], reset_token: token };
    let mut clients = Vec::new();
    for (from, c) in [(addr(50001), Client::new()), (addr(50002), Client::with_odcid([0x31; 8]))] {
        let (mut c, mut got) = (c, Vec::new());
        handshake(&mut r, &mut c, &from, &mut got);
        let ds = c.datagrams(None);
        step(&mut r, &mut c, from.clone(), ds, &mut got);
        let ds = c.datagrams(Some(vec![new_id.clone()]));
        let out = r.answers(from.clone(), ds);
        assert!(out.iter().any(|d| d[0] & 0x80 == 0 && d[1..9] == [0xcc; 8]), "nothing went under the new ID");
        absorb_all(&mut c, &out, &mut got);
        clients.push((from, c, got));
    }
    let (b, mut c, _) = clients.pop().unwrap();
    let (a, mut first, mut got1) = clients.pop().unwrap();
    let again = Frame::NewConnectionId { seq: 2, retire_prior_to: 2, cid: vec![0xee; 8], reset_token: [0x77; 16] };
    let ds = first.datagrams(Some(vec![again]));
    step(&mut r, &mut first, a, ds, &mut got1);
    let mut reset = ends_in(token);
    reset[1..9].copy_from_slice(&first.dcid);
    assert!(r.answers(b.clone(), vec![reset]).is_empty(), "the reset was answered");
    let ds = c.datagrams(Some(vec![Frame::Ping]));
    assert!(r.answers(b, ds).is_empty(), "the reset did not end its connection");
}

/// RFC 9000 §10.3.1 asks for the check where the datagram cannot be decrypted: one that the connection it names could keep until its keys come (RFC 9001
/// §5.7) is not kept, and the token's connection is told (docs/rca/2026-12-31-kept-datagram-not-checked.md). Both connections at one address.
#[test]
fn a_reset_behind_the_id_of_a_connection_still_in_its_handshake() {
    let mut r = Rig::new();
    let token = [0x66; 16];
    let new_id = Frame::NewConnectionId { seq: 1, retire_prior_to: 1, cid: vec![0xcc; 8], reset_token: token };
    let from = addr(50001);
    let (mut c, mut got) = (Client::new(), Vec::new());
    handshake(&mut r, &mut c, &from, &mut got);
    let ds = c.datagrams(None);
    step(&mut r, &mut c, from.clone(), ds, &mut got);
    let ds = c.datagrams(Some(vec![new_id]));
    let out = r.answers(from.clone(), ds);
    absorb_all(&mut c, &out, &mut got);
    // the second one's ClientHello is too long to be read at once, and its first byte comes last: the server keeps the datagram
    // that follows that byte while it reads
    let (mut b, mut got1) = (Client::with_pad_odcid(350, [0x31; 8]), Vec::new());
    let ch = b.take_ch();
    let (mut ds, mut a) = (Vec::new(), 1);
    while a < ch.len() {
        let end = (a + 1100).min(ch.len());
        ds.push(b.ch_dgram(&ch, a, end));
        a = end;
    }
    step(&mut r, &mut b, from.clone(), ds, &mut got1);
    let mut reset = ends_in(token);
    reset[1..9].copy_from_slice(&b.dcid);
    let gap = b.ch_dgram(&ch, 0, 1);
    step(&mut r, &mut b, from.clone(), vec![gap, reset], &mut got1);
    let ds = c.datagrams(Some(vec![Frame::Ping]));
    assert!(r.answers(from, ds).is_empty(), "the reset did not end its connection");
}

/// RFC 9000 §10.3.1: the comparison is with "all stateless reset tokens associated with the remote address", and is skipped only where a packet of the
/// datagram was processed. A datagram whose first bytes name one connection, which cannot open it, and whose end is another's token at that one's address
/// is a Stateless Reset for the other.
#[test]
fn a_reset_behind_another_connections_id_is_heard() {
    let mut r = Rig::new();
    let token = [0x66; 16];
    let new_id = Frame::NewConnectionId { seq: 1, retire_prior_to: 1, cid: vec![0xcc; 8], reset_token: token };
    let (a, b) = (addr(50001), addr(50002));
    let (mut c, mut got) = (Client::new(), Vec::new());
    handshake(&mut r, &mut c, &a, &mut got);
    let ds = c.datagrams(None);
    step(&mut r, &mut c, a.clone(), ds, &mut got);
    let ds = c.datagrams(Some(vec![new_id]));
    let out = r.answers(a.clone(), ds);
    assert!(out.iter().any(|d| d[0] & 0x80 == 0 && d[1..9] == [0xcc; 8]), "nothing went under the new ID");
    absorb_all(&mut c, &out, &mut got);
    let (mut other, mut got2) = (Client::with_odcid([0x31; 8]), Vec::new());
    handshake(&mut r, &mut other, &b, &mut got2);
    let ds = other.datagrams(None);
    step(&mut r, &mut other, b.clone(), ds, &mut got2);
    // the first client's reset, its unpredictable bytes hitting the other connection's ID
    let mut reset = ends_in(token);
    reset[1..9].copy_from_slice(&other.dcid);
    assert!(r.answers(a.clone(), vec![reset]).is_empty(), "the reset was answered");
    let ds = other.datagrams(Some(vec![Frame::Ping]));
    assert!(!r.answers(b, ds).is_empty(), "the named connection did not go on");
    let ds = c.datagrams(Some(vec![Frame::Ping]));
    assert!(r.answers(a, ds).is_empty(), "the reset did not end its connection");
}

/// A connection with two paths: the ID given with token `first` was used at the first address alone, and another at the second. Returns the second
/// address.
fn two_paths_two_ids(first: [u8; 16]) -> (Rig, Client, Addr) {
    let (mut r, mut c, mut got) = (Rig::new(), Client::new(), Vec::new());
    let (a, b) = (addr(50001), addr(50002));
    handshake(&mut r, &mut c, &a, &mut got);
    let ds = c.datagrams(None);
    let mut spare = None;
    for d in r.exchange(a.clone(), ds) {
        for (_, fs) in c.absorb(&d) {
            for f in fs {
                if let Frame::NewConnectionId { cid, .. } = f {
                    spare = Some(cid);
                }
            }
        }
    }
    let ids = vec![
        Frame::NewConnectionId { seq: 1, retire_prior_to: 1, cid: vec![0xcc; 8], reset_token: first },
        Frame::NewConnectionId { seq: 2, retire_prior_to: 1, cid: vec![0xdd; 8], reset_token: [0x22; 16] },
    ];
    let ds = c.datagrams(Some(ids));
    let out = r.answers(a.clone(), ds);
    assert!(out.iter().any(|d| d[0] & 0x80 == 0 && d[1..9] == [0xcc; 8]), "nothing went under the new ID");
    absorb_all(&mut c, &out, &mut got);
    // The client moves to another address, and to another of the server's IDs (§9.5): so does the server.
    c.dcid = spare.expect("a second connection ID of the server's");
    let mut frames = vec![Frame::Ping];
    let mut under_second = false;
    for _ in 0..4 {
        let ds = c.datagrams(Some(frames));
        frames = vec![Frame::Ping];
        for d in r.answers(b.clone(), ds) {
            assert!(d[0] & 0x80 != 0 || d[1..9] != [0xcc; 8], "the first ID went to the second address");
            under_second |= d[0] & 0x80 == 0 && d[1..9] == [0xdd; 8];
            for (_, fs) in c.absorb(&d) {
                for f in fs {
                    if let Frame::PathChallenge(x) = f {
                        frames.push(Frame::PathResponse(x));
                    }
                }
            }
        }
    }
    assert!(under_second, "nothing went to the second address under the second ID");
    (r, c, b)
}

/// RFC 9000 §10.3.1: "tokens associated with the remote address on which the datagram was received". A connection with two paths has each token at the
/// addresses its ID was sent to: the token of the ID used at the first address drains nothing from the second (row reset-token-addr).
#[test]
fn a_reset_token_counts_only_where_its_id_was_sent() {
    let first = [0x11; 16];
    let (mut r, mut c, b) = two_paths_two_ids(first);
    r.answers(b.clone(), vec![ends_in(first)]);
    let ds = c.datagrams(Some(vec![Frame::Ping]));
    assert!(!r.answers(b, ds).is_empty(), "the connection was drained");
}

/// ... and from the second address it is a datagram of nobody's, answered with a Stateless Reset (RFC 9000 §10.3).
#[test]
fn a_token_from_another_path_is_answered_as_nobodys() {
    let first = [0x11; 16];
    let (mut r, _, b) = two_paths_two_ids(first);
    assert_eq!(r.answers(b, vec![ends_in(first)]).len(), 1, "the first address's token was taken at the second");
}

/// RFC 9000 §8.1: "servers MUST count all of the payload bytes received in datagrams that are uniquely attributed to a single connection." A draw with no
/// fresh connection ID in it costs a connection no datagram (row owes-uncounted): the client's Finished and its request
/// come in such turns, and are answered.
#[test]
fn a_starved_draw_drops_no_datagram_of_a_connection() {
    let (mut r, mut c, from, mut got) = (Rig::new(), Client::new(), addr(50000), Vec::new());
    let ds = c.datagrams(None);
    step(&mut r, &mut c, from.clone(), ds, &mut got);
    let mut starved = 0;
    for round in 0..5 {
        let asks = vec![stream(2, 0, &[0x00, 0x04, 0x00], false), stream(0, 0, &get(), true)];
        let ds = c.datagrams(if round == 4 { Some(asks) } else { None });
        r.io.flat = Some(0x5a);
        for d in ds {
            r.io.inq.push_back((d, from.clone()));
            r.turn();
            assert!(r.io.inq.is_empty(), "the starved turn took the datagram");
            starved += 1;
        }
        r.io.flat = None;
        step(&mut r, &mut c, from.clone(), vec![], &mut got);
        assert!(round < 3 || !c.handshaking());
    }
    assert!(starved >= 2);
    check_response(&got.iter().find(|(id, _)| *id == 0).expect("the request is answered").1);
}

/// The history of docs/rca/2026-12-30-expiry-replaced-before-the-timer.md: `b` is validated by a small challenge, the probe of 1200 bytes there
/// has no answer in time, and the client turns back to `a` before its timer had a turn of its own. The timer is served before the datagram, so
/// the path is given up (RFC 9000 §14.2) and the server does not follow the client back to `b`. In this schedule a turn's timer half reaches the
/// connection before its datagrams, so it passes without the unit ahead too; `a_validation_over_is_acted_on_before_the_datagram` is the one that
/// fails without it.
#[test]
fn an_expired_probe_is_given_up_before_the_client_turns_away() {
    let (mut r, mut c, [a, b, o], _, challenge) = challenged_elsewhere();
    // the small challenge is answered in time, and the probe of 1200 bytes goes
    let ds = c.datagrams(Some(vec![Frame::PathResponse(challenge)]));
    r.io.inq.extend(ds.into_iter().map(|d| (d, b)));
    r.turn();
    r.io.until = Some(0);
    for _ in 0..3 {
        r.turn();
    }
    r.io.until = None;
    let mut probe = false;
    for (d, to) in std::mem::take(&mut r.io.out) {
        if to.b != o.b {
            let n = d.len();
            for (_, fs) in c.absorb(&d) {
                probe |= to.b == b.b && n >= 1200 && fs.iter().any(|f| matches!(f, Frame::PathChallenge(x) if *x != challenge));
            }
        }
    }
    assert!(probe, "no probe of 1200 bytes on the new path");
    // its time passes; the client is heard from `a`, then from `b`
    r.io.now += 10_000_000;
    let ds = c.datagrams(Some(vec![Frame::Ping]));
    r.io.inq.extend(ds.into_iter().map(|d| (d, a)));
    r.turn();
    let ds = c.datagrams(Some(vec![Frame::Ping]));
    r.io.inq.extend(ds.into_iter().map(|d| (d, b)));
    r.turn();
    r.turn();
    let probing = |f: &Frame| matches!(f, Frame::PathChallenge(_) | Frame::PathResponse(_) | Frame::NewConnectionId { .. } | Frame::Padding);
    for (d, to) in std::mem::take(&mut r.io.out) {
        if to.b != o.b {
            for (_, fs) in c.absorb(&d) {
                assert!(to.b != b.b || fs.iter().all(probing), "sent on the path without its 1200 bytes: {fs:?}");
            }
        }
    }
}

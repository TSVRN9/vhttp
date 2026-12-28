//! The deleted e2e.rs, ported to the shipped path (`QuicServerG`): rustls 0.23.45 (ring) as a QUIC client, in memory
//! (RFC 9001 §4.1.2, §4.1.3, §4.6.2, §4.8, §4.9.1, §4.9.2, §8.3). The budget is erased in plain Rust (`Tracked::assume_new`).
#![allow(dead_code, non_snake_case)]
#[path = "../../quic/tests/common/mod.rs"]
mod qc;
#[path = "../../tls/tests/common/mod.rs"]
mod tc;

use quic::aead::{open_packet, KeyPair, PacketKeys};
use quic::datagram::OutPacket;
use quic::frame::{parse_frame_body, parse_frame_type, Frame};
use quic::header::{parse_header, Header, LongType};
use quic::hp::remove_hp;
use quic::lifecycle::Phase;
use quic::conn::Connection;
use quic::h3s_event::AppEvent;
use quic::h3s_glue::H3ServerG;
use h3::conn::H3Conn;
use tls::recorded::TlsServer;
use byteq::capvec::CapVec;
use vstd::prelude::Tracked;
use quic::payload::PacketKind;
use quic::pn::decode_pn;
use quic::protect::protect;
use quictls::keys::{initial_keys, packet_keys};
use quictls::glue::Rand;
use quictls::qsg::QuicServerG;
use rustls::client::danger::{HandshakeSignatureValid, ServerCertVerified, ServerCertVerifier};
use rustls::crypto::ring::{default_provider, kx_group};
use rustls::crypto::WebPkiSupportedAlgorithms;
use rustls::pki_types::{CertificateDer, ServerName, UnixTime};
use rustls::quic::{ClientConnection, KeyChange, Version};
use rustls::{DigitallySignedStruct, SignatureScheme};
use std::sync::{Arc, Mutex, OnceLock};
use tls::config::ServerConfig;
use tls::flight::Level;

pub const NOW: u64 = 10;

fn cfg() -> &'static ServerConfig {
    static C: OnceLock<ServerConfig> = OnceLock::new();
    C.get_or_init(tc::ecdsa_cfg)
}

pub fn R(n: u8) -> Rand {
    Rand { conn: qc::rnd(n), refeed: qc::rnd(n + 50), complete: qc::rnd(n + 100), tls: tls::codes::TlsRand { hello: [n; 32], scalar: [n; 32], salt: [n; 32] } }
}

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

/// The client's transport parameters (preflight C2): `initial_source_connection_id` C1,
/// `active_connection_id_limit` 4, `initial_max_streams_uni` 3, `initial_max_data` 65536,
/// `initial_max_stream_data_uni` 16384, `initial_max_stream_data_bidi_local` 16384 (so the server can answer a request).
fn client_tp() -> Vec<u8> {
    qc::hex("0f08c1c1c1c1c1c1c1c1 0e0104 090103 040480010000 070480004000 050480004000")
}

/// A rustls client offering ALPN `h3` and then `pad` 40-byte dummy protocols (the server picks `h3`): `pad` 41-byte
/// entries more in its ClientHello. A padded client offers P-256 only, so the server answers without a
/// HelloRetryRequest and the inflated ClientHello is sent once.
fn rustls_client(pad: usize) -> (ClientConnection, Arc<Log>) {
    let mut provider = default_provider();
    provider.kx_groups = if pad == 0 { vec![kx_group::X25519, kx_group::SECP256R1] } else { vec![kx_group::SECP256R1] };
    let algs = provider.signature_verification_algorithms;
    let mut c = rustls::ClientConfig::builder_with_provider(Arc::new(provider))
        .with_protocol_versions(&[&rustls::version::TLS13])
        .unwrap()
        .dangerous()
        .with_custom_certificate_verifier(Arc::new(Verifier {
            schemes: vec![SignatureScheme::ECDSA_NISTP256_SHA256],
            algs,
        }))
        .with_no_client_auth();
    let log = Arc::new(Log::default());
    c.key_log = log.clone();
    c.alpn_protocols = vec![b"h3".to_vec()];
    for i in 0..pad {
        c.alpn_protocols.push(format!("dummy-protocol-{i:025}").into_bytes());
    }
    let name = "localhost".try_into().unwrap();
    (ClientConnection::new(Arc::new(c), Version::V1, name, client_tp()).unwrap(), log)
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
    scid: [u8; 8],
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

/// The frames a test client sends are PING, CRYPTO and STREAM.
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

    fn with_pad_odcid(pad: usize, odcid: [u8; 8]) -> Client {
        let (tls, log) = rustls_client(pad);
        let mut c = Client {
            tls,
            log,
            odcid,
            scid: qc::C1,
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
            scid: self.scid.to_vec(),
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
                Some(k) => k.rx.copied(),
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
/// keyless ack-eliciting packet).

type QuicServer = QuicServerG<'static, Connection, TlsServer<'static>, H3Conn, H3ServerG<Connection, H3Conn>>;

fn est(s: &QuicServer) -> bool {
    s.is_established(Tracked::assume_new())
}
fn backlog(s: &QuicServer) -> bool {
    s.has_backlog(Tracked::assume_new())
}
fn phase(s: &QuicServer) -> Phase {
    s.s.phase(Tracked::assume_new())
}
fn key_slots(s: &QuicServer) -> [bool; 3] {
    [s.keys[0].is_some(), s.keys[1].is_some(), s.keys[2].is_some()]
}
fn do_accept(d: &[u8]) -> QuicServer {
    QuicServer::accept(cfg(), d, 0, 0, &R(1), &qc::ltp(), Tracked::assume_new()).0.expect("accepted")
}

/// Server datagrams until `None`, each opened by the client; every `Some` is non-empty (3e: no
/// keyless ack-eliciting packet).
fn pull_server(s: &mut QuicServer, c: &mut Client, log: &mut Vec<(bool, Pkts)>) {
    for _ in 0..32 {
        let complete = s.s.conn.handshake_complete();
        let (p, out) = s.transmit(NOW, Tracked::assume_new());
        match p {
            Some(_) => {
                assert!(out.len() > 0, "a Some with an empty datagram");
                log.push((complete, c.absorb(out.as_slice())));
            },
            None => return,
        }
    }
    panic!("transmit never returned None");
}

fn accept(c: &mut Client) -> (QuicServer, Vec<(bool, Pkts)>) {
    let ds = c.datagrams(None);
    assert_eq!(ds.len(), 1);
    assert_eq!(ds[0].len(), 1200);
    let mut s = do_accept(&ds[0]);
    let mut log = Vec::new();
    pull_server(&mut s, c, &mut log);
    (s, log)
}

fn send(s: &mut QuicServer, d: &[u8], n: u8) -> CapVec<AppEvent> {
    s.receive(d, 0, NOW, &R(n), Tracked::assume_new())
}

/// Shuttles both ways until the client's handshake and the server's are complete.
fn run(s: &mut QuicServer, c: &mut Client, max_rounds: usize) -> Vec<(bool, Pkts)> {
    let mut log = Vec::new();
    for round in 0..max_rounds {
        if !c.tls.is_handshaking() && s.s.conn.handshake_complete() && round > 0 {
            return log;
        }
        for (j, d) in c.datagrams(None).into_iter().enumerate() {
            send(s, &d, 2 + (round * 4 + j) as u8);
        }
        pull_server(s, c, &mut log);
    }
    assert!(!c.tls.is_handshaking() && s.s.conn.handshake_complete(), "not complete in {max_rounds} rounds");
    log
}

fn established() -> (QuicServer, Client, Vec<(bool, Pkts)>) {
    let mut c = Client::new();
    let (mut s, mut log) = accept(&mut c);
    log.extend(run(&mut s, &mut c, 6));
    (s, c, log)
}

fn has(pkts: &Pkts, k: PacketKind, f: impl Fn(&Frame) -> bool) -> bool {
    pkts.iter().any(|(pk, fs)| *pk == k && fs.iter().any(&f))
}

fn close_in(log: &[(bool, Pkts)], k: PacketKind, code: u64) -> bool {
    log.iter().any(|(_, p)| {
        has(p, k, |f| matches!(f, Frame::ConnectionClose { app: false, error_code, .. } if *error_code == code))
    })
}

fn done(log: &[(bool, Pkts)]) -> bool {
    log.iter().any(|(_, p)| has(p, PacketKind::OneRtt, |f| matches!(f, Frame::HandshakeDone)))
}

/// The server up to the point where the client holds the whole server flight: the HRR round and
/// the flight round are done; the client's Finished is pending.
pub fn flight() -> (QuicServer, Client, Vec<(bool, Pkts)>) {
    let mut c = Client::new();
    let (mut s, mut log) = accept(&mut c);
    let d = c.datagrams(None);
    assert_eq!(d.len(), 1);
    send(&mut s, &d[0], 2);
    pull_server(&mut s, &mut c, &mut log);
    assert!(!c.tls.is_handshaking());
    assert!(!c.out.is_empty(), "no Finished pending");
    assert_eq!(key_slots(&s), [true, true, true]);
    (s, c, log)
}

// ---------------------------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------------------------

#[test]
fn rustls_quic_handshake() {
    let mut c = Client::new();
    let (mut s, mut log) = accept(&mut c);
    log.extend(run(&mut s, &mut c, 6));
    assert!(!c.tls.is_handshaking());
    assert_eq!(c.tls.alpn_protocol(), Some(&b"h3"[..]));
    assert!(s.s.conn.handshake_complete());
    // §4.1.2: the first datagram after completion holds HANDSHAKE_DONE.
    let after: Vec<_> = log.iter().filter(|(c, _)| *c).collect();
    assert!(!after.is_empty());
    assert!(
        has(&after[0].1, PacketKind::OneRtt, |f| matches!(f, Frame::HandshakeDone)),
        "first datagram after completion: {:?}",
        after[0].1
    );
    // §4.9.2: the Handshake keys are discarded at completion.
    assert_eq!(key_slots(&s), [false, false, true]);
    for (_, p) in &after {
        assert!(p.iter().all(|(k, _)| *k == PacketKind::OneRtt), "{:?}", p);
    }
}

/// RFC 9114 §7.2.4.2: h3's SETTINGS (stream 3) go out after our flight, before anything of the client's Finished; alone in
/// their datagram, and with no HANDSHAKE_DONE before the handshake completes.
#[test]
fn settings_before_client_finished() {
    let (s, _c, log) = flight();
    assert!(!s.s.conn.handshake_complete());
    let first = |k: PacketKind| log.iter().position(|(_, p)| p.iter().any(|(pk, _)| *pk == k));
    let early: Vec<_> = log.iter().filter(|(_, p)| p.iter().any(|(k, _)| *k == PacketKind::OneRtt)).collect();
    assert!(!early.is_empty(), "no 1-RTT packet: {:?}", log);
    assert!(first(PacketKind::Handshake) < first(PacketKind::OneRtt), "{:?}", log);
    assert!(
        early.iter().any(|(_, p)| has(p, PacketKind::OneRtt, |f| {
            // The control stream's type 0x00, then the SETTINGS frame's 0x04.
            matches!(f, Frame::Stream { stream_id: 3, offset: 0, data, .. } if data.starts_with(&[0, 4]))
        })),
        "{:?}",
        early
    );
    for (complete, p) in &early {
        assert!(!complete && p.len() == 1, "{:?}", p);
    }
    assert!(!done(&log));
}

#[test]
fn initial_keys_dropped_on_first_handshake_packet() {
    let (mut s, mut c, mut log) = flight();
    // Before its Finished, the client sends a lone Handshake PING.
    let d = c.dgram(vec![(Level::Handshake, vec![Frame::Ping])]);
    let before = log.len();
    send(&mut s, &d, 3);
    assert_eq!(key_slots(&s), [false, true, true]);
    pull_server(&mut s, &mut c, &mut log);
    let fin = c.datagrams(None);
    send(&mut s, &fin[0], 4);
    pull_server(&mut s, &mut c, &mut log);
    for (_, p) in &log[before..] {
        assert!(!p.iter().any(|(k, _)| *k == PacketKind::Initial), "{:?}", p);
    }
    assert!(s.s.conn.handshake_complete());
}

#[test]
fn finished_coalesced_with_one_rtt() {
    let (mut s, mut c, _) = flight();
    let d = c.datagrams(Some(vec![Frame::Ping]));
    send(&mut s, &d[0], 3);
    assert!(s.s.conn.handshake_complete());
    assert_eq!(s.s.conn.largest_pn(PacketKind::OneRtt), Some(0));
}

/// A 1-RTT CRYPTO frame coalesced behind the client's Finished: `refeed_one_rtt` processes it
/// after TLS completes, and TLS must see it in the same datagram (any 1-RTT CRYPTO byte is
/// unexpected_message), not at the client's next datagram.
#[test]
fn finished_coalesced_with_one_rtt_crypto_0x10a() {
    let (mut s, mut c, mut log) = flight();
    let d = c.datagrams(Some(vec![Frame::Crypto { offset: 0, data: vec![0x18, 0, 0, 1, 0] }]));
    send(&mut s, &d[0], 3);
    assert!(s.s.conn.handshake_complete());
    assert_eq!(phase(&s), Phase::Closing);
    pull_server(&mut s, &mut c, &mut log);
    assert!(close_in(&log, PacketKind::OneRtt, 0x10a), "{:?}", log);
}

/// The Finished completed the handshake, so the close goes out in a 1-RTT packet (RFC 9000 §10.2.3) and the Handshake keys
/// are gone (RFC 9001 §4.9.2).
#[test]
fn finished_trailing_bytes_pv() {
    let (mut s, mut c, mut log) = flight();
    let mut parts = c.crypto_parts();
    match &mut parts[0].1[0] {
        Frame::Crypto { data, .. } => data.push(0x14),
        _ => unreachable!(),
    }
    let d = c.dgram(parts);
    send(&mut s, &d, 3);
    pull_server(&mut s, &mut c, &mut log);
    assert!(close_in(&log, PacketKind::OneRtt, 0x0a), "{:?}", log);
    assert!(!close_in(&log, PacketKind::Handshake, 0x0a), "{:?}", log);
    assert_eq!(key_slots(&s), [false, false, true]);
    assert!(!done(&log));
}

#[test]
fn tampered_finished_0x133() {
    let (mut s, mut c, mut log) = flight();
    let mut parts = c.crypto_parts();
    match &mut parts[0].1[0] {
        Frame::Crypto { data, .. } => *data.last_mut().unwrap() ^= 1,
        _ => unreachable!(),
    }
    let d = c.dgram(parts);
    send(&mut s, &d, 3);
    pull_server(&mut s, &mut c, &mut log);
    assert!(close_in(&log, PacketKind::Handshake, 0x133), "{:?}", log);
    assert!(!done(&log));
    assert!(!key_slots(&s)[2]);
}

/// A 0-RTT long header (type 0xd0) to `dcid`, whose Length covers 30 bytes of `[0x06; 30]`.
fn zero_rtt(dcid: &[u8]) -> Vec<u8> {
    let mut v = vec![0xd0, 0, 0, 0, 1, dcid.len() as u8];
    v.extend_from_slice(dcid);
    v.push(8);
    v.extend_from_slice(&qc::C1);
    v.push(30);
    v.extend_from_slice(&[0x06; 30]);
    v
}

#[test]
fn zero_rtt_dropped() {
    // Behind the first Initial.
    let mut c = Client::new();
    let mut d = c.datagrams(None).remove(0);
    d.extend(zero_rtt(&qc::S1));
    let mut s = do_accept(&d);
    let mut log = Vec::new();
    pull_server(&mut s, &mut c, &mut log);
    log.extend(run(&mut s, &mut c, 6));
    assert!(s.s.conn.handshake_complete());
    assert_eq!(phase(&s), Phase::Open);
    assert!(done(&log));

    // In front of CH2: the first packet is a drop, so `receive` takes CH2's last 16 bytes as a
    // reset candidate.
    let mut c = Client::new();
    let (mut s, mut log) = accept(&mut c);
    let ch2 = c.datagrams(None).remove(0);
    let mut d = zero_rtt(&c.dcid);
    d.extend(ch2);
    send(&mut s, &d, 2);
    assert_eq!(phase(&s), Phase::Open);
    pull_server(&mut s, &mut c, &mut log);
    log.extend(run(&mut s, &mut c, 6));
    assert!(s.s.conn.handshake_complete());
    assert_eq!(phase(&s), Phase::Open);
    assert!(done(&log));
}

#[test]
fn post_handshake_error_closes_under_one_rtt() {
    let (mut s, mut c, _) = established();
    assert_eq!(key_slots(&s), [false, false, true]);
    let d = c.dgram(vec![(Level::OneRtt, vec![Frame::Crypto { offset: 0, data: vec![0x18, 0, 0, 1, 0] }])]);
    send(&mut s, &d, 3);
    let mut log = Vec::new();
    pull_server(&mut s, &mut c, &mut log);
    assert!(close_in(&log, PacketKind::OneRtt, 0x10a), "{:?}", log);
    assert_eq!(key_slots(&s), [false, false, true]);
}

/// RFC 9001 §4.1.3 (M2): Initial CRYPTO data past the consumed end, then the client's first
/// Handshake packet in the same datagram, whose processing discards Initial before the glue runs
/// TLS.
#[test]
fn initial_data_past_end_with_handshake_pv() {
    let (mut s, mut c, mut log) = flight();
    let mut parts = c.crypto_parts();
    parts.push((Level::Initial, vec![Frame::Crypto { offset: c.tx_off[0], data: vec![7; 5] }]));
    let d = c.dgram(parts);
    assert_eq!(d.len(), 1200);
    send(&mut s, &d, 3);
    pull_server(&mut s, &mut c, &mut log);
    assert!(close_in(&log, PacketKind::Handshake, 0x0a), "{:?}", log);
    assert!(!close_in(&log, PacketKind::Initial, 0x0a), "{:?}", log);
    assert!(!done(&log));
}

/// The datagram that closes leaves nothing unread: the Finished in its Handshake packet was never
/// fed (`superseded` closed first), and its bytes are dropped, not kept for a TLS that reads no more.
#[test]
fn closing_datagram_drops_unread_crypto() {
    let (mut s, mut c, _) = flight();
    let mut parts = c.crypto_parts();
    parts.push((Level::Initial, vec![Frame::Crypto { offset: c.tx_off[0], data: vec![7; 5] }]));
    let d = c.dgram(parts);
    send(&mut s, &d, 3);
    assert_eq!(phase(&s), Phase::Closing);
    let h = PacketKind::Handshake;
    assert!(s.s.conn.crypto_end(h) > 0);
    assert_eq!(s.s.conn.crypto_base(h), s.s.conn.crypto_end(h));
}

/// RFC 9001 §4.1.3 (M1, Handshake to 1-RTT): Handshake CRYPTO bytes buffered past a gap when the
/// 1-RTT keys install. The handshake is complete by then: as `finished_trailing_bytes_pv`.
#[test]
fn gapped_handshake_at_one_rtt_pv() {
    let (mut s, mut c, mut log) = flight();
    let mut parts = c.crypto_parts();
    let fin_end = c.tx_off[1];
    parts[0].1.push(Frame::Crypto { offset: fin_end + 10, data: vec![9; 4] });
    let d = c.dgram(parts);
    send(&mut s, &d, 3);
    pull_server(&mut s, &mut c, &mut log);
    assert!(close_in(&log, PacketKind::OneRtt, 0x0a), "{:?}", log);
    assert!(!close_in(&log, PacketKind::Handshake, 0x0a), "{:?}", log);
    assert_eq!(key_slots(&s), [false, false, true]);
    assert!(!done(&log));
}

/// The ClientHello's bytes per datagram in the gap-fill tests: a CRYPTO frame this big fits one padded Initial.
const CH_PIECE: usize = 1100;

/// A ClientHello of at least 8 KiB (`h3` and 200 dummy ALPN protocols), and its bytes `[from, len)` as padded
/// Initials of `CH_PIECE` bytes each, in order.
pub fn big_ch(c: &mut Client, from: usize) -> (Vec<u8>, Vec<Vec<u8>>) {
    let ch = c.take_ch();
    assert!(ch.len() >= 8192, "ClientHello {} bytes", ch.len());
    let mut ds = Vec::new();
    let mut a = from;
    while a < ch.len() {
        let b = (a + CH_PIECE).min(ch.len());
        ds.push(c.ch_dgram(&ch, a, b));
        a = b;
    }
    (ch, ds)
}

/// The gap-fill pattern (D13): the ClientHello's bytes `[1, N)` in padded Initials, accepted and received, then the
/// datagram with `[0, 1)` alone. Returns the server after the first datagrams and that gap datagram, not yet sent.
pub fn gap_fill(c: &mut Client) -> (QuicServer, Vec<u8>) {
    let (ch, ds) = big_ch(c, 1);
    let mut s = do_accept(&ds[0]);
    for (j, d) in ds[1..].iter().enumerate() {
        send(&mut s, d, 2 + j as u8);
        // Every byte so far is out of order: nothing for TLS, nothing to pump.
        assert!(!backlog(&s));
    }
    let gap = c.ch_dgram(&ch, 0, 1);
    (s, gap)
}

/// The inflated ClientHello is accepted when it arrives in order, one datagram's worth at a time: each datagram's
/// bytes go to TLS in its own call, so no backlog is left.
#[test]
fn big_client_hello_accepted_unsplit() {
    let mut c = Client::with_alpn_pad(200);
    let (_, ds) = big_ch(&mut c, 0);
    let mut s = do_accept(&ds[0]);
    assert!(!backlog(&s));
    for (j, d) in ds[1..].iter().enumerate() {
        send(&mut s, d, 2 + j as u8);
        assert!(!backlog(&s));
    }
    let mut log = Vec::new();
    pull_server(&mut s, &mut c, &mut log);
    log.extend(run(&mut s, &mut c, 6));
    assert!(s.s.conn.handshake_complete());
    assert_eq!(c.tls.alpn_protocol(), Some(&b"h3"[..]));
}

/// D13: the 1-byte gap fill makes the whole ClientHello contiguous, but its call hands TLS at most the datagram's
/// size; `pump_backlog` hands over the rest in at most 4 calls, and the handshake completes with no other datagram.
#[test]
fn gap_filled_client_hello_needs_pump() {
    let mut c = Client::with_alpn_pad(200);
    let (mut s, gap) = gap_fill(&mut c);
    send(&mut s, &gap, 40);
    assert!(backlog(&s));
    let mut n = 0u8;
    while backlog(&s) {
        assert!(n < 4, "still backlog after {n} pumps");
        s.pump_backlog(NOW, &R(60 + n), Tracked::assume_new());
        n += 1;
    }
    let mut log = Vec::new();
    pull_server(&mut s, &mut c, &mut log);
    assert!(log.iter().any(|(_, p)| p.iter().any(|(k, _)| *k == PacketKind::Handshake)), "no Handshake flight");
    log.extend(run(&mut s, &mut c, 6));
    assert!(s.s.conn.handshake_complete());
}

/// Review Focus 3, end to end: the gap fill, then the client's Initial CONNECTION_CLOSE before any pump. TLS is fed
/// nothing more (its fed counts stay); the unread ClientHello goes to the teardown slot, which keeps `has_backlog`
/// until `pump_backlog` frees it, within the shell's 32 calls.
#[test]
fn closing_with_backlog_frees_slots() {
    let mut c = Client::with_alpn_pad(200);
    let (mut s, gap) = gap_fill(&mut c);
    send(&mut s, &gap, 40);
    assert!(backlog(&s));
    let fed = (s.fed_i, s.fed_h);
    let cc = c.close_dgram();
    send(&mut s, &cc, 41);
    assert_ne!(phase(&s), Phase::Open);
    assert_eq!((s.fed_i, s.fed_h), fed);
    assert!(backlog(&s));
    let mut n = 0u8;
    while backlog(&s) {
        assert!(n < 32, "still backlog after {n} pumps");
        s.pump_backlog(NOW, &R(60 + n), Tracked::assume_new());
        assert_eq!((s.fed_i, s.fed_h), fed);
        n += 1;
    }
    assert!(!s.s.conn.teardown_pending());
}


/// D13, end to end: a request whose bytes arrive with byte 0 last. The frame filling the gap hands h3 one byte (a
/// frame delivers at most its own length, D12); the rest waits in the stream queue (`has_backlog`), and
/// `pump_backlog` delivers it until none is left: the whole body reaches h3.
#[test]
fn stream_backlog_pumped() {
    use h3::conn::Output;
    use h3::frame::serialize_frame_header;
    use h3::qpack::field_section::{encode_field_section, FieldLine};
    let (mut s, mut c, _) = established();
    // The key discards' teardown slots first (the CRYPTO send contexts' sets, D10 (e)), as the shell's loop does.
    let mut k = 0u8;
    while backlog(&s) {
        assert!(k < 32, "still backlog after {k} pumps");
        s.pump_backlog(NOW, &R(100 + k), Tracked::assume_new());
        k += 1;
    }
    let fl = |n: &[u8], v: &[u8]| FieldLine { name: n.to_vec(), value: v.to_vec() };
    let mut h = Vec::new();
    encode_field_section(
        &[fl(b":method", b"POST"), fl(b":scheme", b"https"), fl(b":authority", b"localhost"), fl(b":path", b"/")],
        &mut h,
    );
    // Within the test's stream window (100 bytes, `qc::ltp`).
    let body = vec![b'x'; 50];
    let mut w = Vec::new();
    serialize_frame_header(0x01, h.len() as u64, &mut w);
    w.extend_from_slice(&h);
    serialize_frame_header(0x00, body.len() as u64, &mut w);
    w.extend_from_slice(&body);
    let (mut got, mut req, mut end) = (0, false, false);
    let mut tally = |ev: &CapVec<AppEvent>| {
        for e in ev.to_refs() {
            match e {
                AppEvent::H3(Output::RequestBody { stream_id: 0, data }) => got += data.len(),
                AppEvent::H3(Output::RequestEnd { stream_id: 0, .. }) => end = true,
                _ => {},
            }
        }
    };
    let tail = Frame::Stream { stream_id: 0, offset: 1, data: w[1..].to_vec(), fin: true };
    let d = c.dgram(vec![(Level::OneRtt, vec![tail])]);
    tally(&send(&mut s, &d, 70));
    assert!(!backlog(&s));
    let head = Frame::Stream { stream_id: 0, offset: 0, data: w[..1].to_vec(), fin: false };
    let d = c.dgram(vec![(Level::OneRtt, vec![head])]);
    tally(&send(&mut s, &d, 71));
    assert!(backlog(&s));
    assert_eq!(phase(&s), Phase::Open);
    let mut n = 0u8;
    // C34: the request head is held by the glue until answered (`next_request`), which keeps the backlog up.
    while backlog(&s) && !req {
        assert!(n < 32, "still backlog after {n} pumps");
        tally(&s.pump_backlog(NOW, &R(72 + n), Tracked::assume_new()).0);
        req = matches!(s.next_request(Tracked::assume_new()), Some((0, _)));
        n += 1;
    }
    assert!(req && end, "request {req}, end {end}");
    assert_eq!(got, body.len());
}

/// Every call is budgeted on the shipped path: the whole handshake through `accept`, `receive`, `pump_backlog`,
/// `on_timeout`, `transmit`, then `retire` and `next_timeout` (the old budgeted-twins test).
#[test]
fn handshake_through_every_call_then_retire() {
    let (mut s, mut c, log) = established();
    assert!(done(&log), "no HANDSHAKE_DONE");
    assert!(est(&s));
    s.on_timeout(NOW, &[0u8; quic::conn::RAND_LEN], Tracked::assume_new());
    let mut log = Vec::new();
    pull_server(&mut s, &mut c, &mut log);
    let _ = s.next_timeout(Tracked::assume_new());
    assert!(!s.is_closed(Tracked::assume_new()));
    s.retire(Tracked::assume_new());
    assert!(est(&s));
}

// ---------------------------------------------------------------------------------------------
// Key update (RFC 9001 §6): the client's side by hand, from rustls's traffic secrets
// ---------------------------------------------------------------------------------------------

/// The client's 1-RTT secrets and Key Phase bit; `update` moves both directions one phase on.
struct Phases {
    rx: [u8; 32],
    tx: [u8; 32],
    bit: bool,
}

impl Phases {
    fn new(c: &Client) -> Phases {
        Phases { rx: c.log.get("SERVER_TRAFFIC_SECRET_0"), tx: c.log.get("CLIENT_TRAFFIC_SECRET_0"), bit: false }
    }

    fn update(&mut self, c: &mut Client) {
        self.rx = quictls::keys::next_secret(&self.rx, Tracked::assume_new());
        self.tx = quictls::keys::next_secret(&self.tx, Tracked::assume_new());
        self.bit = !self.bit;
        let old = c.keys[2].as_ref().unwrap();
        let (rx, tx) = (packet_keys(&self.rx), packet_keys(&self.tx));
        let (rh, th) = (old.rx.hp, old.tx.hp);
        c.keys[2] = Some(KeyPair { rx: PacketKeys { hp: rh, ..rx }, tx: PacketKeys { hp: th, ..tx } });
    }

    /// A 1-RTT packet of the current phase.
    fn seal(&self, c: &mut Client, frames: Vec<Frame>) -> Vec<u8> {
        let pn = c.pn[2];
        c.pn[2] += 1;
        let k = &c.keys[2].as_ref().unwrap().tx;
        let mut v = vec![0x43 | if self.bit { 4 } else { 0 }];
        v.extend_from_slice(&c.dcid);
        let o = v.len();
        v.extend_from_slice(&(pn as u32).to_be_bytes());
        let mut pt = Vec::new();
        quic::payload::serialize_payload(&frames, PacketKind::OneRtt, &mut pt);
        pt.resize(pt.len().max(8), 0);
        let ct = quic::aead::seal_packet(k, pn, &v, &pt);
        v.extend(ct);
        quic::hp::apply_hp(&mut v, 0, o, &k.hp);
        v
    }
}

/// The server's answer to `d`, opened with the client's current keys.
fn answer(s: &mut QuicServer, c: &mut Client, d: &[u8]) -> Vec<(bool, Pkts)> {
    send(s, d, 40);
    let mut log = Vec::new();
    pull_server(s, c, &mut log);
    log
}

/// Two PINGs, the second one's packet number and the server's answer: it acknowledges every second packet at once (RFC 9000
/// §13.2.2).
fn pings(s: &mut QuicServer, c: &mut Client, ph: &Phases) -> (u64, Vec<(bool, Pkts)>) {
    let d = ph.seal(c, vec![Frame::Ping]);
    let mut log = answer(s, c, &d);
    let pn = c.pn[2];
    let d = ph.seal(c, vec![Frame::Ping]);
    log.extend(answer(s, c, &d));
    (pn, log)
}

fn acked(log: &[(bool, Pkts)], pn: u64) -> bool {
    log.iter().any(|(_, p)| has(p, PacketKind::OneRtt, |f| matches!(f, Frame::Ack(a) if a.largest == pn)))
}

/// §6.2: every update of a client that waits for an acknowledgment in the current phase is followed, both directions.
#[test]
fn key_updates_followed() {
    let (mut s, mut c, _) = established();
    let mut ph = Phases::new(&c);
    for _ in 0..4 {
        ph.update(&mut c);
        // the client opens with the new phase's keys alone: the server's send keys moved with the client's
        let (pn, log) = pings(&mut s, &mut c, &ph);
        assert!(acked(&log, pn));
        assert_eq!(phase(&s), Phase::Open);
    }
}

/// A packet the server opens and then drops (more PATH_CHALLENGEs than it answers) begins the update and is never
/// acknowledged; once another packet of the phase is, the client may update again.
#[test]
fn key_update_begun_by_a_dropped_packet() {
    let (mut s, mut c, _) = established();
    let mut ph = Phases::new(&c);
    ph.update(&mut c);
    let begins = c.pn[2];
    let d = ph.seal(&mut c, (0..=quic::path::MAX_RESPONSES as u8).map(|i| Frame::PathChallenge([i; 8])).collect());
    answer(&mut s, &mut c, &d);
    let (pn, log) = pings(&mut s, &mut c, &ph);
    // the ACK covers the two PINGs and leaves the dropped packet out
    assert_eq!(pn, begins + 2);
    assert!(log.iter().any(|(_, p)| has(p, PacketKind::OneRtt, |f| {
        matches!(f, Frame::Ack(a) if a.largest == pn && a.first_range == 1)
    })));
    ph.update(&mut c);
    let (pn, log) = pings(&mut s, &mut c, &ph);
    assert!(acked(&log, pn));
    assert_eq!(phase(&s), Phase::Open);
}

/// §6.2: a second update with nothing of the first one's phase acknowledged is KEY_UPDATE_ERROR.
#[test]
fn consecutive_key_updates_refused() {
    let (mut s, mut c, _) = established();
    let mut ph = Phases::new(&c);
    ph.update(&mut c);
    let d = ph.seal(&mut c, (0..=quic::path::MAX_RESPONSES as u8).map(|i| Frame::PathChallenge([i; 8])).collect());
    answer(&mut s, &mut c, &d);
    // the server's close comes under the first update's keys
    let first = c.keys[2].as_ref().unwrap().rx.copied();
    ph.update(&mut c);
    let d = ph.seal(&mut c, vec![Frame::Ping]);
    c.keys[2].as_mut().unwrap().rx = first;
    let log = answer(&mut s, &mut c, &d);
    assert!(close_in(&log, PacketKind::OneRtt, 0x0e));
    assert_eq!(phase(&s), Phase::Closing);
}

// ---------------------------------------------------------------------------------------------
// What a connection leaves in freed memory (docs/areas/cl-wipes.md)
// ---------------------------------------------------------------------------------------------

mod scan {
    use std::alloc::{GlobalAlloc, Layout, System};
    use std::cell::{Cell, RefCell};

    thread_local! {
        static ARMED: Cell<bool> = const { Cell::new(false) };
        static FREED: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) };
    }

    struct Keeping;

    unsafe impl GlobalAlloc for Keeping {
        unsafe fn alloc(&self, l: Layout) -> *mut u8 {
            // zeroed, so that no block is read before it was written
            System.alloc_zeroed(l)
        }
        unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
            if ARMED.try_with(|a| a.replace(false)).unwrap_or(false) {
                let block = (0..l.size()).map(|i| unsafe { p.add(i).read_volatile() }).collect();
                FREED.with(|f| f.borrow_mut().push(block));
                ARMED.with(|a| a.set(true));
            }
            System.dealloc(p, l)
        }
        // `realloc` is the trait's own: alloc, copy, dealloc, so a block that grows is read too
    }

    #[global_allocator]
    static ALLOC: Keeping = Keeping;

    /// `f`, keeping a copy of each block it frees.
    pub fn watched<T>(f: impl FnOnce() -> T) -> T {
        ARMED.with(|a| a.set(true));
        let r = f();
        ARMED.with(|a| a.set(false));
        r
    }

    /// The blocks kept so far that hold `needle`.
    pub fn holding(needle: &[u8]) -> usize {
        FREED.with(|f| f.borrow().iter().filter(|b| b.windows(needle.len()).any(|w| w == needle)).count())
    }
}

/// No heap block the server frees, over a handshake and the drop of the connection, holds a traffic secret, a packet key
/// or a header protection key. The client (rustls, which wipes by its own rules) is not watched. It reads freed heap
/// blocks only: not stacks, registers or the connection's own place. The IVs are not asked for: stale stack octets that
/// the compiler copies into the unused part of an enum element have held one (row sc-wipe-padding).
#[test]
fn a_connection_frees_no_secret() {
    // the scan sees what it looks for
    scan::watched(|| drop(vec![0xA5u8; 32]));
    assert_eq!(scan::holding(&[0xA5; 16]), 1);
    let mut c = Client::new();
    let ds = c.datagrams(None);
    let mut s = scan::watched(|| do_accept(&ds[0]));
    let mut keys: Vec<PacketKeys> = Vec::new();
    for round in 0..8u8 {
        loop {
            let (p, out) = scan::watched(|| s.transmit(NOW, Tracked::assume_new()));
            if p.is_none() {
                break;
            }
            c.absorb(out.as_slice());
        }
        for k in c.keys.iter().flatten() {
            keys.push(k.rx.copied());
            keys.push(k.tx.copied());
        }
        for (j, d) in c.datagrams(None).into_iter().enumerate() {
            scan::watched(|| drop(send(&mut s, &d, 2 + round * 4 + j as u8)));
        }
    }
    assert!(!c.tls.is_handshaking() && s.s.conn.handshake_complete());
    scan::watched(|| drop(s));
    for label in ["CLIENT_HANDSHAKE_TRAFFIC_SECRET", "SERVER_HANDSHAKE_TRAFFIC_SECRET", "CLIENT_TRAFFIC_SECRET_0", "SERVER_TRAFFIC_SECRET_0"] {
        assert_eq!(scan::holding(&c.log.get(label)[..16]), 0, "{label}");
    }
    assert!(keys.len() >= 4);
    for (i, k) in keys.iter().enumerate() {
        assert_eq!((scan::holding(&k.key), scan::holding(&k.hp)), (0, 0), "packet keys {i}");
    }
}

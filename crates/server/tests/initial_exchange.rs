#[path = "../../quic/tests/common/mod.rs"]
mod common;
use common::*;
use quic::aead::KeyPair;
use quic::datagram::OutPacket;
use quic::payload::PacketKind;
use quic::frame::Frame;
use quic::protect::{protect, unprotect};
use server::{bind, load_config, run};
use std::net::{SocketAddr, UdpSocket};
use std::thread;
use std::time::Duration;

fn start() -> SocketAddr {
    let s = bind("127.0.0.1:0".parse().unwrap()).unwrap();
    let a = s.local_addr().unwrap();
    let cfg: &'static _ = Box::leak(Box::new(
        load_config(include_bytes!("data/cert.pem"), include_bytes!("data/key.pem"), vec![]).unwrap(),
    ));
    thread::spawn(move || run(s, cfg));
    a
}

fn client(server: SocketAddr) -> UdpSocket {
    let s = UdpSocket::bind("127.0.0.1:0").unwrap();
    // A hang guard only (a reply takes well under 1 s unloaded); no test passes or fails on this bound.
    s.set_read_timeout(Some(Duration::from_secs(30))).unwrap();
    s.connect(server).unwrap();
    s
}

/// Checked by order, under premises: the shell (lib.rs `run`) reads, answers and sends one datagram before it reads the next,
/// loopback delivers in order and loses nothing, and a datagram creates no later sends. Under those, an unknown-version
/// Initial with its own connection IDs gets a stateless Version Negotiation naming them, so that reply being the next datagram
/// read means the datagrams before it drew no reply. The stateless cases are also checked exactly, in-process, below.
fn assert_silent(s: &UdpSocket) {
    s.send(&probe()).unwrap();
    let mut buf = [0u8; 3600];
    let n = s.recv(&mut buf).unwrap();
    assert_eq!(&buf[..n], &probe_vn()[..]);
}

const PROBE_DCID: [u8; 8] = [0xa5; 8];
const PROBE_SCID: [u8; 4] = [0x5a; 4];

/// An unknown-version Initial whose connection IDs differ from `unknown_version`'s, so its Version Negotiation cannot equal a
/// reply to any other datagram of these tests.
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

fn vn_reply() -> Vec<u8> {
    let mut exp = vec![0xc0, 0, 0, 0, 0, 0x00, 0x08];
    exp.extend_from_slice(&S1);
    exp.extend_from_slice(&[0, 0, 0, 1]);
    exp
}

fn rng(b: &mut [u8]) -> std::io::Result<()> {
    b.fill(7);
    Ok(())
}

/// What `Server::on_datagram` does with `d` in-process: the replies it queues and the connections it holds afterwards.
fn in_process(d: &[u8]) -> (Vec<Vec<u8>>, usize) {
    let cfg = load_config(include_bytes!("data/cert.pem"), include_bytes!("data/key.pem"), vec![]).unwrap();
    let mut s = server::Server::new(&cfg, rng);
    let mut send = Vec::new();
    s.on_datagram(d, "127.0.0.1:9".parse().unwrap(), 1, &mut send).unwrap();
    (send.into_iter().map(|(b, _)| b).collect(), s.conn_count())
}

#[test]
fn in_process_unknown_version_is_one_vn_and_no_state() {
    assert_eq!(in_process(&probe()), (vec![probe_vn()], 0));
    assert_eq!(in_process(&unknown_version(1200)), (vec![vn_reply()], 0));
}

#[test]
fn in_process_small_datagrams_are_dropped_with_no_state() {
    assert_eq!(in_process(&unknown_version(1199)), (vec![], 0));
}

fn assert_a2_reply(s: &UdpSocket) {
    let kc = [Some(KeyPair { rx: SERVER, tx: CLIENT }), None, None];
    let mut buf = [0u8; 3600];
    let n = s.recv(&mut buf).unwrap();
    let (p, used) = unprotect(&buf[..n], &kc, &[None; 3]).0.ok().unwrap();
    assert_eq!(used, n);
    let p = p.unwrap();
    assert!(matches!(p.kind, PacketKind::Initial));
    assert!(p.dcid.is_empty());
    assert_eq!(p.scid.len(), 8);
    assert_eq!(p.pn, 0);
    assert_eq!(p.frames, [Frame::ConnectionClose { app: false, error_code: 0x178, frame_type: 0, reason: vec![] }]);
    assert_silent(s);
}

#[test]
fn a2_gets_close_0x178() {
    let c = client(start());
    c.send(&A2).unwrap();
    assert_a2_reply(&c);
}

fn initial_1199() -> Vec<u8> {
    let p = OutPacket {
        kind: PacketKind::Initial,
        dcid: S1.to_vec(),
        scid: vec![],
        pn: 2,
        pn_len: 4,
        frames: vec![Frame::Crypto { offset: 0, data: A2_CRYPTO.to_vec() }],
        padding: 916,
        spin: false,
    };
    let mut d = Vec::new();
    protect(&p, &CLIENT, &mut d);
    assert_eq!(d.len(), 1199);
    d
}

#[test]
fn initial_1199_ignored() {
    let c = client(start());
    c.send(&initial_1199()).unwrap();
    assert_silent(&c);
    c.send(&A2).unwrap();
    assert_a2_reply(&c);
}

#[test]
fn in_process_initial_1199_is_dropped_with_no_state() {
    assert_eq!(in_process(&initial_1199()), (vec![], 0));
}

fn unknown_version(len: usize) -> Vec<u8> {
    let mut d = vec![0xc0, 0x1a, 0x2a, 0x3a, 0x4a, 0x08];
    d.extend_from_slice(&S1);
    d.push(0);
    d.resize(len, 0);
    d
}

#[test]
fn unknown_version_gets_vn() {
    let c = client(start());
    c.send(&unknown_version(1200)).unwrap();
    let mut buf = [0u8; 3600];
    let n = c.recv(&mut buf).unwrap();
    assert_eq!(&buf[..n], &vn_reply()[..]);
    assert_silent(&c);
}

#[test]
fn small_unknown_version_dropped() {
    let c = client(start());
    c.send(&unknown_version(1199)).unwrap();
    assert_silent(&c);
}

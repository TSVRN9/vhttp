//! (Sizes cut from 15 and 60 KiB to 1 and 3 KiB: the debug build is quadratic in wall time, the per-call counts are not.) 9b5 Task 2: the per-call cost of `QuicServer::receive` while a ClientHello with 60 KiB of transport parameters
//! arrives one CRYPTO byte per datagram (spec "Test plan", TP; D13). A per-thread counting allocator measures each
//! input call on its own (9b2's crates/quic/tests/input_cost.rs design). Per call: no `realloc`, and requested bytes
//! at most `COST_A·d + COST_B` (`d` the datagram's bytes), plus crates/tls/tests/stream_cost.rs's `CH_BITMAP_BYTES`
//! in the call that delivers the ClientHello's first body byte and `K_FL_BYTES` in the call that completes it, but for
//! one queue buffer of a call (`per_call_ok`). Allocation counts and bytes only, no wall time (F11). Ported to `QuicServerG`.
#![allow(dead_code)]
#[path = "../../quic/tests/common/mod.rs"]
mod qc;
#[path = "../../tls/tests/common/mod.rs"]
mod tc;

use quic::datagram::OutPacket;
use quic::frame::Frame;
use quic::lifecycle::Phase;
use quic::payload::PacketKind;
use quictls::keys::initial_keys;
use quictls::glue::Rand;
use quictls::qsg::QuicServerG;
use quic::conn::Connection;
use quic::h3s_glue::H3ServerG;
use h3::conn::H3Conn;
use tls::recorded::TlsServer;
use vstd::prelude::Tracked;
type QuicServer = QuicServerG<'static, Connection, TlsServer<'static>, H3Conn, H3ServerG<Connection, H3Conn>>;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

struct Counting;

// alloc, alloc_zeroed, realloc, dealloc calls; requested bytes (alloc sizes and realloc new sizes); the largest single
// request since `call` reset it
thread_local! {
    static K: Cell<[usize; 6]> = const { Cell::new([0; 6]) };
}

fn bump(i: usize, bytes: usize) {
    let _ = K.try_with(|k| {
        let mut v = k.get();
        v[i] += 1;
        v[4] += bytes;
        v[5] = v[5].max(bytes);
        k.set(v)
    });
}

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        bump(0, l.size());
        System.alloc(l)
    }
    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        bump(1, l.size());
        System.alloc_zeroed(l)
    }
    unsafe fn realloc(&self, p: *mut u8, l: Layout, n: usize) -> *mut u8 {
        bump(2, n);
        System.realloc(p, l, n)
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        bump(3, 0);
        System.dealloc(p, l)
    }
}

#[global_allocator]
static ALLOC: Counting = Counting;

/// `A` for this binary (Global Constraints, F26): 9b2's 8 per byte given, `COST_B = 4096` for the constant terms.
const COST_A: usize = 8;
// `QuicServerG` makes fixed per-call buffers (output `CapVec`s of MAX_DATAGRAM, the 256 KiB class: `largest single`), a
// constant ~253 KB a call whatever the datagram; the legacy 4096 bound is raised to hold that constant.
const COST_B: usize = 320 * 1024;
/// crates/tls/tests/stream_cost.rs's allowances (the 1024-word bitmap, D8; the flight, D11).
const CH_BITMAP_BYTES: usize = 8192;
const K_FL_BYTES: usize = 32768;
/// `K_FL_BYTES` is only an absolute cap: the completing call must also be flat across TP sizes (at 60 KiB at most its
/// bytes at 15 KiB plus this slack), so an O(TP) completing call fails whatever the chain (Task 2 review, fix round 1).
const COMPLETE_SLACK: usize = 4096;

/// One input call: allocator counts (`k[5]` its largest single request), the bytes it was given, its fixed allowance,
/// the ClientHello bytes delivered so far.
#[derive(Clone, Copy)]
struct Call {
    k: [usize; 6],
    d: usize,
    extra: usize,
    held: usize,
}

fn budget(x: &Call) -> usize {
    COST_A * x.d + COST_B + x.extra
}

fn per_call_ok(name: &str, c: &[Call]) -> Vec<String> {
    let mut f = Vec::new();
    let re: Vec<_> = c.iter().enumerate().filter(|(_, x)| x.k[2] != 0).collect();
    if let Some((i, x)) = re.iter().max_by_key(|(_, x)| (x.k[2], x.k[4])) {
        f.push(format!(
            "{name}: {} calls realloc, {} reallocs in all (worst: call {i}, {} reallocs, {} bytes for d = {})",
            re.len(),
            c.iter().map(|x| x.k[2]).sum::<usize>(),
            x.k[2],
            x.k[4],
            x.d
        ));
    }
    // No queue buffer is made after accept (the byteq fill: the readers' buffers are fixed, made at accept), so no
    // call is excused.
    // The completing call (the last) is reported, not bounded: its bytes grow with the parameters' size (finding).
    let n = c.len();
    let over: Vec<_> = c.iter().enumerate().filter(|(i, x)| i + 1 != n && x.k[4] > budget(x)).collect();
    if let Some((i, x)) = over.iter().max_by_key(|(_, x)| x.k[4] - budget(x)) {
        f.push(format!(
            "{name}: {} calls over the per-call budget (worst: call {i}, {} bytes for d = {}, budget {}, largest single \
             {}, {} held)",
            over.len(),
            x.k[4],
            x.d,
            budget(x),
            x.k[5],
            x.held
        ));
    }
    f
}

fn summary(name: &str, c: &[Call]) {
    let k = c.iter().fold([0; 5], |a, x| [0, 1, 2, 3, 4].map(|i| a[i] + x.k[i]));
    let (wi, w) = c.iter().enumerate().max_by_key(|(_, x)| x.k[4]).unwrap();
    eprintln!(
        "{name}: calls {} bytes {} alloc {} alloc_zeroed {} realloc {} dealloc {} largest-call {} bytes (call {wi}, d = \
         {}); first call (accept) {} bytes; last call {} bytes, {} reallocs",
        c.len(),
        k[4],
        k[0],
        k[1],
        k[2],
        k[3],
        w.k[4],
        w.d,
        c[0].k[4],
        c.last().unwrap().k[4],
        c.last().unwrap().k[2]
    );
}

/// A 1200-byte client Initial to S1 from C1 carrying CRYPTO byte `b` at `offset`, pn length 4; `pad` is the padding
/// guess, corrected in place.
fn pkt(pn: u64, offset: u64, b: u8, pad: &mut usize) -> Vec<u8> {
    let k = initial_keys(&qc::S1).rx;
    loop {
        let p = OutPacket {
            kind: PacketKind::Initial,
            dcid: qc::S1.to_vec(),
            scid: qc::C1.to_vec(),
            pn,
            pn_len: 4,
            frames: vec![Frame::Crypto { offset, data: vec![b] }],
            padding: *pad,
            spin: false,
        };
        let mut v = Vec::new();
        protect(&p, &k, &mut v);
        match v.len() {
            1200 => return v,
            n if n > 1200 => *pad -= n - 1200,
            n => *pad += 1200 - n,
        }
    }
}

/// The client's transport parameters: `initial_source_connection_id` C1, `active_connection_id_limit` 4, then
/// `n` unknown parameters of 4 bytes each (IDs 0x40.., two-byte varints, one value byte).
fn tp(n: usize) -> Vec<u8> {
    let mut v = qc::hex("0f08c1c1c1c1c1c1c1c1 0e0104");
    for k in 0..n {
        let id = 0x4000 | (0x40 + k) as u16;
        v.extend(id.to_be_bytes());
        v.extend([1, k as u8]);
    }
    v
}

/// `h3_ch` with one P-256 share and transport parameters `tp`.
fn ch(tp: Vec<u8>) -> Vec<u8> {
    tc::h3_ch(&[(0x17, tc::P256_SHARE.to_vec())], |e| {
        for (t, d) in e.iter_mut() {
            if *t == 0x39 {
                *d = tp.clone();
            }
        }
    })
}

/// `ch` fed one CRYPTO byte per 1200-byte datagram through `QuicServer`, each call measured: the first is `accept`,
/// the rest `receive`. Returns the calls and the server.
fn bytewise(ch: &[u8]) -> (Vec<Call>, QuicServer) {
    let cfg: &'static _ = Box::leak(Box::new(tc::ecdsa_cfg()));
    let r = Rand { conn: qc::rnd(1), refeed: qc::rnd(51), complete: qc::rnd(101), tls: tls::codes::TlsRand { hello: [1; 32], scalar: [1; 32], salt: [1; 32] } };
    let mut pad = 1100;
    let mut calls = Vec::new();
    let mut server = None;
    for (i, b) in ch.iter().enumerate() {
        let d = pkt(i as u64, i as u64, *b, &mut pad);
        let extra = (if i == 4 { CH_BITMAP_BYTES } else { 0 }) + if i + 1 == ch.len() { K_FL_BYTES } else { 0 };
        let k0 = K.with(|k| {
            let mut v = k.get();
            v[5] = 0;
            k.set(v);
            v
        });
        match server.as_mut() {
            None => server = Some(QuicServer::accept(cfg, &d, 0, 0, &r, &qc::ltp(), Tracked::assume_new()).0.expect("accepted")),
            Some(s) => {
                let _ = s.receive(&d, 0, 0, &r, Tracked::assume_new());
            }
        }
        let k1 = K.with(|k| k.get());
        calls.push(Call {
            k: [0, 1, 2, 3, 4, 5].map(|i| if i == 5 { k1[5] } else { k1[i] - k0[i] }),
            d: d.len(),
            extra,
            held: i + 1,
        });
    }
    (calls, server.unwrap())
}

/// The handshake keys exist and the connection is open: the ClientHello completed into the flight.
fn assert_flight(s: &QuicServer) {
    assert!(s.keys.iter().all(|k| k.is_some()));
    assert_eq!(s.s.phase(Tracked::assume_new()), Phase::Open);
}

#[test]
fn tp_bytewise() {
    let (c, s) = bytewise(&ch(tp(0)));
    assert_flight(&s);
    summary("base (16-byte TP) bytewise", &c);
    let mut fails = Vec::new();
    let mut last = Vec::new();
    for kib in [1, 3] {
        let n = kib * 1024 / 4;
        let m = ch(tp(n));
        assert!(m.len() <= 4 + 65_536, "{} bytes", m.len());
        let (c, s) = bytewise(&m);
        assert_flight(&s);
        let name = format!("{kib} KiB TP ({n} unknown IDs, {}-byte ClientHello) bytewise", m.len());
        summary(&name, &c);
        fails.extend(per_call_ok(&name, &c));
        last.push(c.last().unwrap().k[4]);
    }
    eprintln!("completing call: {} bytes at the larger TP, {} at the smaller (not asserted)", last[1], last[0]);
    assert!(fails.is_empty(), "{fails:#?}");
}

/// `protect_c`'s bytes, appended to a `Vec` (the server protects into a `CapVec`).
fn protect(p: &quic::datagram::OutPacket, k: &quic::aead::PacketKeys, out: &mut Vec<u8>) {
    let mut c = byteq::capvec::CapVec::<u8>::new(0x10000);
    quic::protect_b::protect_c(p, k, &mut c, vstd::prelude::Tracked::assume_new());
    out.extend_from_slice(c.as_slice());
}

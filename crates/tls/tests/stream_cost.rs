//! 9b5 Task 2: the per-call cost of `ServerHandshake::on_crypto` on ClientHellos and Finished messages fed in pieces
//! (spec "Test plan", D8, D11; the bound "The bound this phase proves"). A per-thread counting allocator measures each
//! call on its own (9b2's crates/quic/tests/input_cost.rs design). Per call: no `realloc`, and requested bytes at most
//! `COST_A·d + COST_B`, plus `CH_BITMAP_BYTES` in the call that delivers a ClientHello's first body byte and
//! `K_FL_BYTES` in the call that completes it, but for one queue buffer of a call given ClientHello bytes
//! (`per_call_ok`). Allocation counts and bytes only, no wall time (F11). Task 13 rewrites this file for the merged
//! APIs (9b2's `MAX_TLS_FEED`, 9b4's event returns; F11).
mod common;

use vstd::prelude::Tracked;
use common::*;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use tls::codes::{HRR_RANDOM, MAX_HS_BODY};
use tls::config::ServerConfig;
use tls::flight::{Level, TlsEvent};
use tls::server::{ServerHandshake, EV_CAP};
use vstd::prelude::Tracked;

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

/// `A` for this binary (Global Constraints, F26): 9b2's 8 per byte given (`7d + 4` units for a queue push, D4), and
/// `COST_B = 4096` for the constant terms.
const COST_A: usize = 8;
const COST_B: usize = 4096;
/// byteq's `MIN_CAP` (9b2 D4); named apart so the RFC-quantity gate, which reads constants by name, never sees it.
const QUEUE_MIN_CAP: usize = 64;
/// The 1024-word extension bitmap (spec D8, F8), allocated in the call that delivers a ClientHello's first body byte,
/// at most twice per connection (CH1, CH2).
const CH_BITMAP_BYTES: usize = 8192;
/// The flight's (or the HRR's) requested bytes in the ClientHello-completing call (spec D11), measured in Task 2 at
/// this file's chain (`cfg64()`, one ECDSA chain): `base(P256)` fed whole requests 31,423 bytes in its one call
/// (parse, flight and 109 reallocs together, an upper bound on the flight), rounded up. Task 16 re-measures it at the
/// 64 KiB chain cap.
const K_FL_BYTES: usize = 32768;
/// `K_FL_BYTES` is only an absolute cap: the completing call must also be flat across message sizes (its bytes at the
/// largest size at most its bytes at the smallest plus this slack, `COST_B`'s constant terms), so a completing call that
/// is O(message) fails at every chain size (fix round 1 of the Task 2 review).
const COMPLETE_SLACK: usize = 4096;
/// The fixed event buffer every call returns by move (`EV_CAP` slots), freed by the caller.
const EV_BYTES: usize = EV_CAP * std::mem::size_of::<TlsEvent>();

/// One input call: its kind, allocator counts (`k[5]` its largest single request), the bytes it was given, its fixed
/// allowance (`CH_BITMAP_BYTES`, `K_FL_BYTES`), the bytes of the current message given so far (an upper bound on what
/// the stream retains after 9b5: CH1's fields for P4).
#[derive(Clone, Copy)]
struct Call {
    tag: &'static str,
    k: [usize; 6],
    d: usize,
    extra: usize,
    held: usize,
}

fn budget(x: &Call) -> usize {
    COST_A * x.d + COST_B + x.extra
}

/// 9b2's rule: in a test whose structure is a `ByteQueue` after 9b5 (`queue`: a ClientHello's retained fields), one
/// allocation of a call given bytes may exceed the budget if it can be a queue buffer, at most `3·held + MIN_CAP`.
fn bytes_ok(x: &Call, queue: bool) -> bool {
    x.k[4] <= budget(x) || exempt(x, queue)
}

fn exempt(x: &Call, queue: bool) -> bool {
    let b = budget(x);
    queue && x.k[4] > b && x.d > 0 && x.k[4] - x.k[5] <= b && x.k[5] <= 3 * x.held + QUEUE_MIN_CAP
}

/// A queue allocates a new buffer at most twice per doubling of its peak from `MIN_CAP`.
fn exempt_cap(peak: usize) -> usize {
    2 * (peak / QUEUE_MIN_CAP).max(1).ilog2() as usize + 4
}

/// Each call: no realloc, and `bytes_ok`; at most `exempt_cap` excused calls. Returns the failures.
fn per_call_ok(name: &str, c: &[Call], queue: bool) -> Vec<String> {
    let mut f = Vec::new();
    let re: Vec<_> = c.iter().enumerate().filter(|(_, x)| x.k[2] != 0).collect();
    if let Some((i, x)) = re.iter().max_by_key(|(_, x)| (x.k[2], x.k[4])) {
        f.push(format!(
            "{name}: {} calls realloc, {} reallocs in all (worst: call {i} ({}), {} reallocs, {} bytes for d = {})",
            re.len(),
            c.iter().map(|x| x.k[2]).sum::<usize>(),
            x.tag,
            x.k[2],
            x.k[4],
            x.d
        ));
    }
    let peak = c.iter().map(|x| x.held).max().unwrap_or(0);
    let ex = c.iter().filter(|x| exempt(x, queue)).count();
    if ex > exempt_cap(peak) {
        f.push(format!("{name}: {ex} calls excused as queue buffers, more than {} (peak {peak})", exempt_cap(peak)));
    }
    let over: Vec<_> = c.iter().enumerate().filter(|(_, x)| !bytes_ok(x, queue)).collect();
    if let Some((i, x)) = over.iter().max_by_key(|(_, x)| x.k[4] - budget(x).min(x.k[4])) {
        f.push(format!(
            "{name}: {} calls over the per-call budget (worst: call {i} ({}), {} bytes for d = {}, budget {}, \
             largest single {}, {} held)",
            over.len(),
            x.tag,
            x.k[4],
            x.d,
            budget(x),
            x.k[5],
            x.held
        ));
    }
    f
}

/// Requested bytes at most 3x per doubling of the message size (the spec's "flat in n", carried as totals; F11).
fn doubling_ok(name: &str, rows: &[(usize, usize)]) -> Vec<String> {
    rows.windows(2)
        .filter(|w| w[1].1 > 3 * w[0].1)
        .map(|w| format!("{name}: requested bytes {} at m={} -> {} at m={} (> 3x)", w[0].1, w[0].0, w[1].1, w[1].0))
        .collect()
}

/// The completing call's bytes (rows of (size, bytes), smallest size first; every call given the same `d`) at the
/// largest size at most at the smallest plus `COMPLETE_SLACK`.
fn complete_flat(name: &str, rows: &[(usize, usize)]) -> Vec<String> {
    let (m0, b0) = rows[0];
    let (m1, b1) = rows[rows.len() - 1];
    if b1 > b0 + COMPLETE_SLACK {
        vec![format!("{name}: completing call {b1} bytes at m={m1} > {b0} at m={m0} + {COMPLETE_SLACK} (O(message))")]
    } else {
        vec![]
    }
}

fn summary(name: &str, c: &[Call]) {
    let k = c.iter().fold([0; 5], |a, x| [0, 1, 2, 3, 4].map(|i| a[i] + x.k[i]));
    let (wi, w) = c.iter().enumerate().max_by_key(|(_, x)| x.k[4]).unwrap();
    eprintln!(
        "{name}: calls {} bytes {} alloc {} alloc_zeroed {} realloc {} dealloc {} largest-call {} bytes (call {wi}, {}, \
         d = {})",
        c.len(),
        k[4],
        k[0],
        k[1],
        k[2],
        k[3],
        w.k[4],
        w.tag,
        w.d
    );
}

/// A message writer that records where every grammar element starts (`at`), for the boundary splits.
#[derive(Default)]
struct W {
    b: Vec<u8>,
    at: Vec<usize>,
}

impl W {
    fn put(&mut self, x: &[u8]) {
        self.at.push(self.b.len());
        self.b.extend_from_slice(x);
    }
    fn u16(&mut self, x: u16) {
        self.put(&x.to_be_bytes())
    }
    /// A vector with a `w`-byte length prefix whose content `f` writes.
    fn vec(&mut self, w: usize, f: impl FnOnce(&mut W)) {
        let s = self.b.len();
        self.put(&[0, 0, 0][..w]);
        f(self);
        let n = self.b.len() - s - w;
        assert!(n >> (8 * w) == 0, "{n} bytes do not fit a {w}-byte length");
        for i in 0..w {
            self.b[s + i] = (n >> (8 * (w - 1 - i))) as u8;
        }
    }
    fn u16s(&mut self, xs: &[u16]) {
        self.vec(2, |w| xs.iter().for_each(|x| w.u16(*x)))
    }
    fn ext(&mut self, ty: u16, f: impl FnOnce(&mut W)) {
        self.u16(ty);
        self.vec(2, f)
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Shape {
    /// one unknown extension filling the message
    BigUnknown,
    /// at least 16,000 empty unknown extensions
    EmptyUnknowns,
    /// a key_share list of 1-byte shares, the real share last
    Shares,
    /// the largest cipher-suite count that fits beside the extensions needed to parse (F9), 0x1301 last
    Suites,
    /// an ALPN list of 1-byte names, "h3" last
    Alpn,
    /// a signature_algorithms list of unknown schemes, 0x0403 last
    SigAlgs,
}

const SHAPES: [Shape; 6] =
    [Shape::BigUnknown, Shape::EmptyUnknowns, Shape::Shares, Shape::Suites, Shape::Alpn, Shape::SigAlgs];

/// The real key share: P-256 (the server proceeds to its flight) or X25519 (it answers with the HRR).
#[derive(Clone, Copy, PartialEq)]
enum Share {
    P256,
    X25519,
}

fn share(w: &mut W, s: Share) {
    let (g, kx) = match s {
        Share::P256 => (0x17, P256_SHARE),
        Share::X25519 => (0x1d, X25519_SHARE),
    };
    w.u16(g);
    w.vec(2, |w| w.put(kx));
}

fn a2_tp() -> Vec<u8> {
    split_ch(A2_CH).1.into_iter().find(|(t, _)| *t == 0x39).unwrap().1
}

/// A ClientHello of shape `s` with `n` flood elements (0 for `base`). Every shape but `Suites` carries every
/// recognized extension a ClientHello may carry and still be accepted (all but cookie and oid_filters), pre_shared_key
/// last; `Suites` carries only those needed to parse and negotiate.
fn build(s: Shape, n: usize, sh: Share) -> W {
    let mut w = W::default();
    w.put(&[1]);
    w.vec(3, |w| {
        w.u16(0x0303);
        w.put(&A2_CH[6..38]);
        w.vec(1, |_| {});
        w.vec(2, |w| {
            if s == Shape::Suites {
                (0..n).for_each(|k| w.u16(0xc000 | (k as u16 & 0x0fff)));
            }
            w.u16(0x1301);
            w.u16(0x1302);
        });
        w.vec(1, |w| w.put(&[0]));
        w.vec(2, |w| {
            let full = s != Shape::Suites;
            if full {
                w.ext(0, |w| {
                    w.vec(2, |w| {
                        w.put(&[0]);
                        w.vec(2, |w| w.put(b"example.com"));
                    })
                });
            }
            w.ext(10, |w| w.u16s(&[0x17]));
            w.ext(13, |w| {
                w.vec(2, |w| {
                    if s == Shape::SigAlgs {
                        (0..n).for_each(|k| w.u16(0x0a00 | (k as u16 & 0xff)));
                    }
                    w.u16(0x0403);
                    w.u16(0x0804);
                })
            });
            w.ext(16, |w| {
                w.vec(2, |w| {
                    if s == Shape::Alpn {
                        (0..n).for_each(|_| w.vec(1, |w| w.put(b"x")));
                    }
                    w.vec(1, |w| w.put(b"h3"));
                })
            });
            w.ext(43, |w| w.vec(1, |w| w.u16(0x0304)));
            if full {
                w.ext(45, |w| w.vec(1, |w| w.put(&[1])));
                w.ext(50, |w| w.u16s(&[0x0403]));
                w.ext(42, |_| {});
            }
            w.ext(51, |w| {
                w.vec(2, |w| {
                    if s == Shape::Shares {
                        (0..n).for_each(|k| {
                            w.u16(0x0a0a);
                            w.vec(2, |w| w.put(&[k as u8]));
                        });
                    }
                    share(w, sh);
                })
            });
            w.ext(0x39, |w| w.put(&a2_tp()));
            match s {
                Shape::BigUnknown if n > 0 => w.ext(0xfa0a, |w| w.put(&vec![0x5a; n])),
                Shape::EmptyUnknowns => (0..n).for_each(|k| w.ext(0x1000 + k as u16, |_| {})),
                _ => {},
            }
            if full {
                // OfferedPsks: one identity of 1 byte with its age, one 32-byte binder (syntax only; PSK is declined).
                w.ext(41, |w| {
                    w.vec(2, |w| {
                        w.vec(2, |w| w.put(&[0xaa]));
                        w.put(&[0; 4]);
                    });
                    w.vec(2, |w| w.vec(1, |w| w.put(&[0xbb; 32])));
                });
            }
        });
    });
    w
}

/// Bytes each flood element adds (the unknown extension's header is in `base` once `n > 0`, so 4 more there).
fn elem(s: Shape) -> usize {
    match s {
        Shape::BigUnknown => 1,
        Shape::EmptyUnknowns => 4,
        Shape::Shares => 5,
        Shape::Suites | Shape::Alpn | Shape::SigAlgs => 2,
    }
}

/// Shape `s` with the most flood elements for which the body is at most `m` bytes.
fn shape(s: Shape, m: usize, sh: Share) -> W {
    let fixed = build(s, 0, sh).b.len() - 4 + if s == Shape::BigUnknown { 4 } else { 0 };
    let mut n = (m - fixed) / elem(s);
    if s == Shape::Suites {
        // cipher_suites<2..2^16-2>, with 0x1301 and 0x1302 after the flood
        n = n.min(0xfffe / 2 - 2);
    }
    let w = build(s, n, sh);
    let body = w.b.len() - 4;
    assert!(body <= m && m - body < elem(s), "{s:?}: body {body} for m {m}");
    if m == MAX_HS_BODY {
        match s {
            Shape::EmptyUnknowns => assert!(n >= 16_000),
            Shape::Suites => assert!(n + 2 > 32_600, "{n} suites"),
            _ => {},
        }
    }
    w
}

fn base(sh: Share) -> Vec<u8> {
    build(Shape::Alpn, 0, sh).b
}

/// `ecdsa_cfg`'s chain with 59 more chain schemes: the table `D` of its distinct schemes (the chain's, the two key
/// schemes, the three SHA-1 values) has 64 entries, O5's cap. None is offered, so selection takes pass 2.
fn cfg64() -> ServerConfig {
    ecdsa_cfg_schemes((0..59).map(|k| 0x0700 + k).collect())
}

const R: [u8; 96] = [7u8; 96];
const TP: [u8; 2] = [1, 0];

type Out = (Result<(), u64>, Vec<TlsEvent>);

/// Feeds `msg` at `level` in the pieces between `cuts` (sorted interior offsets), each call measured into `calls`;
/// `ch`: the message is a ClientHello (its allowances, `CH_BITMAP_BYTES` and `K_FL_BYTES`). Stops at an error.
fn feed(
    hs: &mut ServerHandshake,
    level: Level,
    msg: &[u8],
    cuts: &[usize],
    ch: bool,
    tag: &'static str,
    calls: &mut Vec<Call>,
    ev: &mut Vec<TlsEvent>,
) -> Result<(), u64> {
    let mut a = 0;
    for &b in cuts.iter().chain([msg.len()].iter()) {
        if b <= a {
            continue;
        }
        let extra = if ch {
            (if a <= 4 && 4 < b { CH_BITMAP_BYTES } else { 0 }) + if b == msg.len() { K_FL_BYTES } else { 0 }
        } else {
            0
        };
        let k0 = K.with(|k| {
            let mut v = k.get();
            v[5] = 0;
            k.set(v);
            v
        });
        let r = on_crypto_vec(hs, level, &msg[a..b], &R, ev);
        let k1 = K.with(|k| k.get());
        calls.push(Call {
            tag,
            k: [0, 1, 2, 3, 4, 5].map(|i| if i == 5 { k1[5] } else { k1[i] - k0[i] }),
            d: b - a,
            extra,
            held: b,
        });
        r?;
        a = b;
    }
    Ok(())
}

/// A fresh handshake on `cfg` fed the ClientHello `msg` in the pieces between `cuts`.
fn run_ch(cfg: &ServerConfig, msg: &[u8], cuts: &[usize], tag: &'static str) -> (Vec<Call>, Out) {
    let mut hs = ServerHandshake::new_b(cfg, TP.to_vec(), Tracked::assume_new());
    let mut calls = Vec::new();
    // the test's event list sized up front, so a push in the test helper `on_crypto_vec` never grows it
    let mut ev = Vec::with_capacity(2 * EV_CAP);
    let r = feed(&mut hs, Level::Initial, msg, cuts, true, tag, &mut calls, &mut ev);
    (calls, (r, ev))
}

/// "Whole": chunks of at most 65,536 bytes (9b2's `MAX_TLS_FEED`, F11).
fn whole(len: usize) -> Vec<usize> {
    (1..).map(|i| i * 65_536).take_while(|&c| c < len).collect()
}

fn bytewise(len: usize) -> Vec<usize> {
    (1..len).collect()
}

/// Every grammar element's start `b`, cut at `b - 1`, `b` and `b + 1` (inside each length prefix and `uint16`,
/// between a share's group and its key).
fn boundaries(w: &W) -> Vec<usize> {
    let mut v: Vec<usize> =
        w.at.iter().flat_map(|&b| [b.wrapping_sub(1), b, b + 1]).filter(|&c| 0 < c && c < w.b.len()).collect();
    v.sort_unstable();
    v.dedup();
    v
}

fn is_send(e: &TlsEvent) -> Option<&[u8]> {
    match e {
        TlsEvent::Send { level: Level::Initial, data } => Some(data),
        _ => None,
    }
}

/// The whole feed reached the end of the parse: the flight (P-256) or the HRR (X25519), not a header rejection.
fn assert_answered(name: &str, o: &Out, sh: Share) {
    assert_eq!(o.0, Ok(()), "{name}: whole feed");
    match sh {
        Share::P256 => {
            assert_eq!(o.1.len(), 5, "{name}: flight");
            assert!(matches!(o.1[0], TlsEvent::PeerParams(_)), "{name}: flight");
            assert!(is_send(&o.1[1]).is_some_and(|d| d[0] == 2 && d[6..38] != HRR_RANDOM), "{name}: ServerHello");
        },
        Share::X25519 => {
            assert_eq!(o.1.len(), 1, "{name}: HRR");
            assert!(is_send(&o.1[0]).is_some_and(|d| d[0] == 2 && d[6..38] == HRR_RANDOM), "{name}: HRR");
        },
    }
}

#[test]
fn ch_bytewise_shapes() {
    let cfg = cfg64();
    let mut fails = Vec::new();
    let (c, o) = run_ch(&cfg, &base(Share::P256), &[], "base whole");
    assert_answered("base", &o, Share::P256);
    summary("base whole (K_FL_BYTES)", &c);
    for s in SHAPES {
        let mut rows = Vec::new();
        let mut last = Vec::new();
        for m in [MAX_HS_BODY / 4, MAX_HS_BODY / 2, MAX_HS_BODY] {
            let w = shape(s, m, Share::P256);
            let (c, want) = run_ch(&cfg, &w.b, &whole(w.b.len()), "whole");
            assert_answered(&format!("{s:?} m={m}"), &want, Share::P256);
            let name = format!("{s:?} m={m} whole");
            summary(&name, &c);
            fails.extend(per_call_ok(&name, &c, true));
            for (how, cuts) in [("bytewise", bytewise(w.b.len())), ("boundaries", boundaries(&w))] {
                let name = format!("{s:?} m={m} {how}");
                let (c, got) = run_ch(&cfg, &w.b, &cuts, how);
                summary(&name, &c);
                fails.extend(per_call_ok(&name, &c, true));
                if got != want {
                    fails.push(format!("{name}: result {:?} differs from the whole feed's", got.0));
                }
                if how == "bytewise" {
                    rows.push((m, c.iter().map(|x| x.k[4]).sum()));
                    last.push((m, c.last().unwrap().k[4]));
                }
            }
        }
        fails.extend(doubling_ok(&format!("{s:?} bytewise"), &rows));
        fails.extend(complete_flat(&format!("{s:?} bytewise"), &last));
    }
    assert!(fails.is_empty(), "{fails:#?}");
}

/// splitmix64 (no dev-dependency; F28).
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

/// 1,000 seeded split patterns per shape at `MAX_HS_BODY` (X25519, so each ends at the HRR and no signature runs):
/// each pattern cuts at 1 to 16 random offsets, half of them within 8 bytes of a grammar boundary, plus `whole`'s cuts,
/// and its result equals the whole feed's.
#[test]
fn ch_random_splits_equal() {
    let cfg = cfg64();
    let mut rng = Rng(0x9b5_2);
    for s in SHAPES {
        let w = shape(s, MAX_HS_BODY, Share::X25519);
        let len = w.b.len();
        let (_, want) = run_ch(&cfg, &w.b, &whole(len), "whole");
        assert_answered(&format!("{s:?}"), &want, Share::X25519);
        for p in 0..1000 {
            let mut cuts: Vec<usize> = (0..1 + rng.below(16))
                .map(|_| {
                    if rng.below(2) == 0 {
                        rng.below(len)
                    } else {
                        (w.at[rng.below(w.at.len())] + rng.below(17)).saturating_sub(8).min(len - 1)
                    }
                })
                .collect();
            // every piece at most 65,536 bytes by construction (9b2's `MAX_TLS_FEED`)
            cuts.extend(whole(len));
            cuts.sort_unstable();
            let (_, got) = run_ch(&cfg, &w.b, &cuts, "random");
            assert_eq!(got, want, "{s:?} pattern {p} cuts {cuts:?}");
        }
    }
}

/// After the flight, a Finished whose length says 65,536, one byte per call: `decode_error` at its last byte and not
/// before, every call within the budget, and at most 32 bytes requested over all of them (the spec's "no allocation
/// beyond 32 bytes", P2's token), apart from each call's fixed `EV_CAP` event buffer.
#[test]
fn finished_long_length_bytewise() {
    let cfg = cfg64();
    let mut hs = ServerHandshake::new_b(&cfg, TP.to_vec(), Tracked::assume_new());
    let mut ev = Vec::new();
    let mut calls = Vec::new();
    let ch = base(Share::P256);
    let r = feed(&mut hs, Level::Initial, &ch, &[], true, "ch", &mut calls, &mut ev);
    assert_answered("base", &(r, ev), Share::P256);
    let mut fin = vec![0x14, 0x01, 0x00, 0x00];
    fin.resize(4 + 65_536, 0);
    let mut calls = Vec::new();
    let mut ev = Vec::new();
    let r = feed(&mut hs, Level::Handshake, &fin, &bytewise(fin.len()), false, "fin", &mut calls, &mut ev);
    summary("finished 65,536 bytewise", &calls);
    let mut fails = per_call_ok("finished 65,536 bytewise", &calls, false);
    // P2: a 32-byte token; past 32 bytes the body is consumed without being kept.
    let total: usize = calls.iter().map(|x| x.k[4].saturating_sub(EV_BYTES)).sum();
    if total > 32 {
        fails.push(format!("finished 65,536 bytewise: {total} bytes requested in all, more than the 32-byte token"));
    }
    if r != Err(0x132) || calls.len() != fin.len() || !ev.is_empty() {
        fails.push(format!("result {r:?} after {} of {} calls, events {ev:?}", calls.len(), fin.len()));
    }
    assert!(fails.is_empty(), "{fails:#?}");
}

type Exts = Vec<(u16, Vec<u8>)>;

fn set(e: &mut Exts, ty: u16, d: Vec<u8>) {
    e.iter_mut().find(|(t, _)| *t == ty).expect("extension present").1 = d;
}

fn u16_list(xs: &[u16]) -> Vec<u8> {
    let n = 2 * xs.len();
    let mut v = vec![(n >> 8) as u8, n as u8];
    v.extend(xs.iter().flat_map(|x| x.to_be_bytes()));
    v
}

/// CH2s (P-256) differing from CH1 (`h3_ch` with X25519) in each typed field `spec_same_except_shares` compares but
/// `legacy_session_id` (4a rejects any non-empty one): random, cipher_suites, versions, groups, sig_algs,
/// sig_algs_cert, alpn, server_name, transport_params.
fn ch2_variants() -> Vec<(&'static str, Vec<u8>, Exts)> {
    let p256 = (0x17, P256_SHARE.to_vec());
    let (h, e) = split_ch(&h3_ch(&[p256.clone()], |_| {}));
    let mut random = h.clone();
    random[2] ^= 1;
    let ed = |f: &dyn Fn(&mut Exts)| {
        let mut x = e.clone();
        f(&mut x);
        x
    };
    vec![
        ("random", random, e.clone()),
        ("cipher_suites", head(0x0303, &[], &[0x1301], &[0]), e.clone()),
        ("versions", h.clone(), ed(&|x| set(x, 0x2b, vec![4, 3, 4, 3, 3]))),
        ("groups", h.clone(), ed(&|x| set(x, 0x0a, u16_list(&[0x17, 0x18])))),
        ("sig_algs", h.clone(), ed(&|x| set(x, 0x0d, u16_list(&[0x0403, 0x0804])))),
        ("sig_algs_cert", h.clone(), ed(&|x| x.push((50, u16_list(&[0x0403]))))),
        ("alpn", h.clone(), ed(&|x| set(x, 0x10, vec![0, 9, 2, b'h', b'3', 5, b'h', b'3', b'-', b'2', b'9']))),
        ("server_name", h.clone(), ed(&|x| set(x, 0, [&[0, 14, 0, 0, 11][..], b"example.org"].concat()))),
        ("transport_params", h.clone(), ed(&|x| set(x, 0x39, vec![1, 1, 7]))),
    ]
}

/// CH1 → HRR → CH2 one byte per call, CH2 differing in each typed field in turn, without and with a later CH2 decode
/// error (an early_data extension with a body, after the difference; F20): `illegal_parameter`, or `decode_error`,
/// at CH2's last byte and not before; every call within the budget.
#[test]
fn hrr_ch2_bytewise() {
    let cfg = cfg64();
    let ch1 = h3_ch(&[(0x1d, X25519_SHARE.to_vec())], |_| {});
    let mut fails = Vec::new();
    for (field, h, e) in ch2_variants() {
        for late_error in [false, true] {
            let mut e = e.clone();
            if late_error {
                e.push((42, vec![0]));
            }
            let ch2 = join_ch(&h, &e);
            let name = format!("CH2 {field}{}", if late_error { " + decode error" } else { "" });
            let mut hs = ServerHandshake::new_b(&cfg, TP.to_vec(), Tracked::assume_new());
            let mut calls = Vec::new();
            let mut ev = Vec::new();
            assert_eq!(feed(&mut hs, Level::Initial, &ch1, &[], true, "ch1", &mut calls, &mut ev), Ok(()));
            assert_answered("CH1", &(Ok(()), ev), Share::X25519);
            let mut ev = Vec::new();
            let r = feed(&mut hs, Level::Initial, &ch2, &bytewise(ch2.len()), true, "ch2", &mut calls, &mut ev);
            let want = if late_error { 0x132 } else { 0x12f };
            if r != Err(want) || calls.len() != 1 + ch2.len() || !ev.is_empty() {
                fails.push(format!("{name}: {r:?} after {} of {} calls, events {ev:?}", calls.len() - 1, ch2.len()));
            }
            summary(&name, &calls);
            fails.extend(per_call_ok(&name, &calls, true));
        }
    }
    assert!(fails.is_empty(), "{fails:#?}");
}

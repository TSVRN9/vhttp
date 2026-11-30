//! 9b3 Task 1: the per-call cost of h3's network-input calls (spec D13, RCA docs/rca/2026-11-14-cookie-merge.md).
//! A per-thread counting allocator measures each input call on its own (9b2's crates/quic/tests/input_cost.rs design).
//! Per call: no `realloc`, and requested bytes at most `COST_A·d + COST_B`, but for one queue buffer of a call given
//! bytes, and, for the call that completes a buffered frame of `f` bytes, `fa·f + COST_B` more (`per_call_ok`): `fa` is
//! `H3_F` for a request stream's frame (QPACK decode expands it), `COST_A` elsewhere.
//! None is ignored; Task 1 committed them against the pre-9b3 code.
use h3::conn::{H3Conn, Output, MAX_OUTS};
use h3::frame::serialize_frame_header;
use h3::message::RequestHead;
use h3::qpack::field_section::FieldLine;
use byteq::capvec::CapVec;
use h3::request::{ReqEvent, RequestStream, MAX_REQ_EVENTS};
use h3::uni::{SeenUni, UniEvent, UniStream};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

/// The filled prefix, in order (a slot-type `CapVec` has no `into_vec`).
fn drain<T: byteq::capvec::Elem>(mut v: CapVec<T>) -> Vec<T> {
    let mut r = Vec::with_capacity(v.len());
    while let Some(x) = v.pop() {
        r.push(x);
    }
    r.reverse();
    r
}

/// The filled prefix by reference (a slot-type `CapVec` has no `as_slice`).
fn items<T: byteq::capvec::Elem>(v: &CapVec<T>) -> Vec<&T> {
    (0..v.len()).map(|i| v.index(i)).collect()
}


struct Counting;

// alloc, alloc_zeroed, realloc, dealloc calls; requested bytes (alloc sizes and realloc new sizes); the largest single
// request since `Run::call` reset it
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

/// 9b2's per-call budget: `COST_A` per byte given, `COST_B` for the constant terms.
const COST_A: usize = 8;
const COST_B: usize = 4096;
/// The decoded bytes per encoded byte of a field line, proved (`lemma_line_expansion` in
/// crates/h3/src/qpack/field_section.rs): a static entry is at most 76 bytes and its line at least 1 byte, a Huffman
/// string decodes to at most 8/5 of its bytes (`lemma_decoded_len`), a raw one to its bytes.
const EXPAND: usize = 76;
/// h3's per-byte constant for the frame a call completes (controller ruling after Task 4: QPACK decode expands its
/// input, so 9b2's `COST_A` is not it). An encoded byte can be a whole line, so `decode_lines_bounded`'s `out` takes
/// at most one `FieldLine` slot per encoded byte (`CapVec::new(min(lines.len(), budget/32))`) and `build_headers`'
/// one more; each line's `EXPAND` bytes per encoded byte are copied by the decoder and once more (`build_headers` for a
/// regular field, `validate_request` for a pseudo-header), plus a 2-byte "; " per cookie line. A `host` value is copied
/// a third time (`request_authority_x`, when `:authority` is absent); `host` is not in the static table, so its value
/// is a string literal of at most 8/5 bytes per encoded byte, within the slots' slack. Still O(f).
const H3_F: usize = 2 * std::mem::size_of::<FieldLine>() + 2 * EXPAND + 2;
/// byteq's `MIN_CAP` (9b2 D4); named apart so the RFC-quantity gate, which reads constants by name, never sees it.
const QUEUE_MIN_CAP: usize = 64;

/// One input call: its kind, allocator counts (`k[5]` its largest single request), the bytes it was given, `f` (the
/// bytes of every frame completed in this call, 0: none), the bytes the stream holds after it.
// `f` counts a frame wholly inside the call's data like one completed across calls (controller ruling, 9b3 Task 8 M5).
#[derive(Clone, Copy)]
struct Call {
    tag: &'static str,
    k: [usize; 6],
    d: usize,
    f: usize,
    held: usize,
}

#[derive(Default)]
struct Run(Vec<Call>);

impl Run {
    /// Measures `g` alone (it returns the bytes held after the call): the record is pushed after the counters are read.
    fn call(&mut self, tag: &'static str, d: usize, f: usize, g: impl FnOnce() -> usize) {
        let a = K.with(|k| {
            let mut v = k.get();
            v[5] = 0;
            k.set(v);
            v
        });
        let held = g();
        let b = K.with(|k| k.get());
        self.0.push(Call {
            tag,
            k: [0, 1, 2, 3, 4, 5].map(|i| if i == 5 { b[5] } else { b[i] - a[i] }),
            d,
            f,
            held,
        });
    }

    fn bytes(&self) -> usize {
        self.0.iter().map(|x| x.k[4]).sum()
    }

    fn reallocs(&self) -> usize {
        self.0.iter().map(|x| x.k[2]).sum()
    }
}

/// `fa`: the per-byte constant of the frame a call completes, `H3_F` on a request stream, else `COST_A`.
fn budget(x: &Call, fa: usize) -> usize {
    COST_A * x.d + COST_B + if x.f > 0 { fa * x.f + COST_B } else { 0 }
}

/// 9b2's rule: in a test whose structure is a `ByteQueue` (`queue`), one allocation of a call given bytes may exceed the
/// budget if it can be a queue buffer, at most `3·(bytes held after the call) + MIN_CAP`.
fn bytes_ok(x: &Call, queue: bool, fa: usize) -> bool {
    x.k[4] <= budget(x, fa) || exempt(x, queue, fa)
}

fn exempt(x: &Call, queue: bool, fa: usize) -> bool {
    let b = budget(x, fa);
    queue && x.k[4] > b && x.d > 0 && x.k[4] - x.k[5] <= b && x.k[5] <= 3 * x.held + QUEUE_MIN_CAP
}

/// A queue allocates a new buffer at most twice per doubling of its peak from `MIN_CAP`.
fn exempt_cap(peak: usize) -> usize {
    2 * (peak / QUEUE_MIN_CAP).max(1).ilog2() as usize + 4
}

/// Each call: no realloc, and `bytes_ok`; at most `exempt_cap` excused calls. Returns the failures, worst call first.
fn per_call_ok(name: &str, m: usize, c: &[Call], queue: bool, fa: usize) -> Vec<String> {
    let mut f = Vec::new();
    let re: Vec<_> = c.iter().enumerate().filter(|(_, x)| x.k[2] != 0).collect();
    if let Some((i, x)) = re.iter().max_by_key(|(_, x)| (x.k[2], x.k[4])) {
        f.push(format!(
            "{name} n={m}: {} calls realloc, {} reallocs in all (worst: call {i} ({}), {} reallocs, {} bytes for d = {})",
            re.len(),
            c.iter().map(|x| x.k[2]).sum::<usize>(),
            x.tag,
            x.k[2],
            x.k[4],
            x.d
        ));
    }
    let peak = c.iter().map(|x| x.held).max().unwrap_or(0);
    let ex = c.iter().filter(|x| exempt(x, queue, fa)).count();
    if ex > exempt_cap(peak) {
        f.push(format!(
            "{name} n={m}: {ex} calls excused as queue buffers, more than {} (peak {peak} held)",
            exempt_cap(peak)
        ));
    }
    let over: Vec<_> = c.iter().enumerate().filter(|(_, x)| !bytes_ok(x, queue, fa)).collect();
    if let Some((i, x)) = over.iter().max_by_key(|(_, x)| x.k[4] - budget(x, fa).min(x.k[4])) {
        f.push(format!(
            "{name} n={m}: {} calls over the per-call budget (worst: call {i} ({}), {} bytes for d = {}, f = {}, budget {}, \
             largest single {}, {} held after)",
            over.len(),
            x.tag,
            x.k[4],
            x.d,
            x.f,
            budget(x, fa),
            x.k[5],
            x.held
        ));
    }
    f
}

/// Requested bytes at most 3x per doubling of n.
fn doubling_ok(name: &str, rows: &[(usize, usize)]) -> Vec<String> {
    rows.windows(2)
        .filter(|w| w[1].1 > 3 * w[0].1)
        .map(|w| {
            format!(
                "{name}: requested bytes {} at n={} -> {} at n={} (> 3x)",
                w[0].1, w[0].0, w[1].1, w[1].0
            )
        })
        .collect()
}

fn report(name: &str, m: usize, r: &Run) {
    let c = &r.0;
    let sum = |i: usize| c.iter().map(|x| x.k[i]).sum::<usize>();
    let big = c.iter().enumerate().max_by_key(|(_, x)| x.k[4]).unwrap();
    eprintln!(
        "{name} n={m}: calls {} requested {} alloc {} alloc_zeroed {} realloc {} dealloc {} largest-call {} bytes (call {}, \
         d = {}) peak-held {}",
        c.len(),
        sum(4),
        sum(0),
        sum(1),
        sum(2),
        sum(3),
        big.1.k[4],
        big.0,
        big.1.d,
        c.iter().map(|x| x.held).max().unwrap()
    );
}

// ------------------------------------------------------------------ frame builders (the RCA's method)

fn frame(ty: u64, payload: &[u8]) -> Vec<u8> {
    let mut o = Vec::new();
    serialize_frame_header(ty, payload.len() as u64, &mut o);
    o.extend_from_slice(payload);
    o
}

/// A HEADERS frame: the field-section prefix (Required Insert Count 0, Delta Base 0), `:method GET`, `:scheme https`,
/// `:path /` (static indexed lines 17, 23, 1), `:authority a` (static name reference 0), then `lines`.
fn headers(lines: &[u8]) -> Vec<u8> {
    let mut p = vec![0x00, 0x00, 0xD1, 0xD7, 0xC1, 0x50, 0x01, b'a'];
    p.extend_from_slice(lines);
    frame(0x01, &p)
}

/// `n` literal lines with static name reference `idx` (< 16), each with a raw value of `v` (< 127) bytes `a`.
fn named_lines(idx: u8, n: usize, v: usize) -> Vec<u8> {
    assert!(idx < 16 && v < 127);
    let mut o = Vec::new();
    for _ in 0..n {
        o.extend_from_slice(&[0x50 | idx, v as u8]);
        o.extend(std::iter::repeat_n(b'a', v));
    }
    o
}

/// `cookie` (static 5) lines.
fn cookie_lines(n: usize, v: usize) -> Vec<u8> {
    named_lines(5, n, v)
}

/// `date` (static 6) lines: not merged.
fn date_lines(n: usize, v: usize) -> Vec<u8> {
    named_lines(6, n, v)
}

/// `accept` (static 29, a 4-bit prefix integer 15 + 14) lines with empty values.
fn accept_lines(n: usize) -> Vec<u8> {
    [0x5F, 0x0E, 0x00].repeat(n)
}

/// A QUIC varint (RFC 9000 §16).
fn varint(x: u64, o: &mut Vec<u8>) {
    match x {
        0..=63 => o.push(x as u8),
        64..=16383 => o.extend_from_slice(&(0x4000 | x as u16).to_be_bytes()),
        16384..=0x3fff_ffff => o.extend_from_slice(&(0x8000_0000 | x as u32).to_be_bytes()),
        _ => o.extend_from_slice(&(0xc000_0000_0000_0000 | x).to_be_bytes()),
    }
}

/// The first `n` non-reserved SETTINGS identifiers in order: 0, 1, then 6 on (2-5 are HTTP/2's, codes.rs; F5).
fn settings_ids(n: usize) -> Vec<u64> {
    (0u64..).filter(|i| !(2..=5).contains(i)).take(n).collect()
}

/// A SETTINGS payload: each id with value 0.
fn settings_payload(ids: &[u64]) -> Vec<u8> {
    let mut o = Vec::new();
    for &i in ids {
        varint(i, &mut o);
        varint(0, &mut o);
    }
    o
}

fn fresh_seen() -> SeenUni {
    SeenUni {
        control: false,
        encoder: false,
        decoder: false,
    }
}

// ------------------------------------------------------------------ request streams

/// Feeds `fr` to a fresh `RequestStream`, `step` bytes per call (the last call completes the frame); returns the run
/// and the events.
fn feed_request(fr: &[u8], step: usize, tag: &'static str) -> (Run, Vec<ReqEvent>) {
    let mut s = RequestStream::new();
    let mut r = Run::default();
    let mut all = Vec::new();
    for (i, ch) in fr.chunks(step).enumerate() {
        let last = (i + 1) * step >= fr.len();
        let mut ev = CapVec::new(0);
        r.call(tag, ch.len(), if last { fr.len() } else { 0 }, || {
            ev = req_call(&mut s, ch);
            s.buffered_len()
        });
        all.extend(drain(ev));
    }
    (r, all)
}

/// One `on_data` call (no FIN) with its `MAX_REQ_EVENTS` event buffer, which the call's allocations include.
fn req_call(s: &mut RequestStream, b: &[u8]) -> CapVec<ReqEvent> {
    let mut ev = CapVec::new(MAX_REQ_EVENTS);
    assert_eq!(s.on_data(b, false, &mut ev).0, Ok(()));
    ev
}

/// The request's headers: (name, value length).
fn head_fields(ev: &[ReqEvent]) -> Vec<(Vec<u8>, usize)> {
    let [ReqEvent::Head(RequestHead::Request(q))] = ev else {
        panic!("expected one request head")
    };
    q.headers.iter().map(|f| (f.name.clone(), f.value.len())).collect()
}

/// The completing (last) call of `r`: at most `H3_F·frame + COST_B`.
fn completing_ok(name: &str, m: usize, r: &Run, fr: usize) -> Vec<String> {
    let x = r.0.last().unwrap();
    eprintln!(
        "  {name} n={m}: completing call requested {} (d = {}, realloc {}), frame {fr}",
        x.k[4], x.d, x.k[2]
    );
    if x.k[4] > H3_F * fr + COST_B {
        vec![format!(
            "{name} n={m}: the completing call requested {} > {H3_F}·{fr} + {COST_B}",
            x.k[4]
        )]
    } else {
        vec![]
    }
}

#[test]
fn cookie_lines_linear() {
    let (v, mut fails, mut whole, mut bytewise) = (34, Vec::new(), Vec::new(), Vec::new());
    for m in [226, 452, 904] {
        let fr = headers(&cookie_lines(m, v));
        if m == 226 {
            assert_eq!(fr.len(), 8147, "the RCA's frame bytes at n = 226");
        }
        for (step, tag, rows) in [(fr.len(), "whole", &mut whole), (1, "bytewise", &mut bytewise)] {
            let (r, ev) = feed_request(&fr, step, tag);
            let h = head_fields(&ev);
            assert_eq!(h, vec![(b"cookie".to_vec(), m * v + (m - 1) * 2)]);
            report(&format!("cookie_lines_linear {tag}"), m, &r);
            fails.extend(per_call_ok(&format!("cookie_lines_linear {tag}"), m, &r.0, true, H3_F));
            fails.extend(completing_ok(&format!("cookie_lines_linear {tag}"), m, &r, fr.len()));
            rows.push((m, r.bytes()));
        }
    }
    fails.extend(doubling_ok("cookie_lines_linear whole", &whole));
    fails.extend(doubling_ok("cookie_lines_linear bytewise", &bytewise));
    assert!(fails.is_empty(), "{fails:#?}");
}

/// The rescan's time is mutant 9b3-M8's to catch.
#[test]
fn cookie_rescans_linear() {
    let (mut fails, mut rows) = (Vec::new(), Vec::new());
    for m in [215, 430, 860] {
        let mut lines = accept_lines(m);
        lines.extend(cookie_lines(m, 0));
        let fr = headers(&lines);
        let (r, ev) = feed_request(&fr, fr.len(), "whole");
        let h = head_fields(&ev);
        assert_eq!(h.len(), m + 1);
        assert_eq!(h[m], (b"cookie".to_vec(), (m - 1) * 2));
        report("cookie_rescans_linear", m, &r);
        if r.reallocs() != 0 {
            fails.push(format!("cookie_rescans_linear n={m}: {} reallocs", r.reallocs()));
        }
        fails.extend(completing_ok("cookie_rescans_linear", m, &r, fr.len()));
        rows.push((m, r.bytes()));
    }
    fails.extend(doubling_ok("cookie_rescans_linear", &rows));
    assert!(fails.is_empty(), "{fails:#?}");
}

#[test]
fn huffman_max_expansion() {
    // 6,400 'a' (HPACK code 00011, 5 bits): 32,000 bits, 4,000 bytes, no padding.
    let mut enc = Vec::new();
    let (mut acc, mut bits) = (0u64, 0);
    for _ in 0..6400 {
        acc = (acc << 5) | 0b00011;
        bits += 5;
        while bits >= 8 {
            bits -= 8;
            enc.push((acc >> bits) as u8);
        }
    }
    assert_eq!((enc.len(), bits), (4000, 0));
    // A literal line with a literal name `x` (001 N=0 H=0, length 1), then a Huffman value of 4,000 bytes (H=1, a 7-bit
    // prefix integer 127 + 3,873).
    let mut line = vec![0x21, b'x', 0xFF, 0xA1, 0x1E];
    line.extend_from_slice(&enc);
    let fr = headers(&line);
    let (r, ev) = feed_request(&fr, fr.len(), "whole");
    assert_eq!(head_fields(&ev), vec![(b"x".to_vec(), 6400)]);
    report("huffman_max_expansion", 6400, &r);
    assert_eq!(r.reallocs(), 0, "huffman_max_expansion: reallocs in the call");
}

#[test]
fn headers_bytewise() {
    let fr = headers(&date_lines(413, 120));
    assert_eq!(fr.len(), 50399, "the RCA's frame bytes");
    let (r, ev) = feed_request(&fr, 1, "byte");
    assert_eq!(head_fields(&ev).len(), 413);
    report("headers_bytewise", 413, &r);
    let l = r.0.len() - 1;
    let fails = per_call_ok("headers_bytewise", 413, &r.0[..l], true, H3_F);
    assert!(fails.is_empty(), "{fails:#?}");
}

#[test]
fn data_frames_events() {
    let mut s = RequestStream::new();
    assert_eq!(req_call(&mut s, &headers(&[])).len(), 1);
    let n = 5461;
    let data: Vec<u8> = (0..n).flat_map(|i| [0x00, 0x01, i as u8]).collect();
    let mut r = Run::default();
    let mut ev = CapVec::new(0);
    r.call("data", data.len(), 0, || {
        ev = req_call(&mut s, &data);
        s.buffered_len()
    });
    let ev = drain(ev);
    report("data_frames_events", n, &r);
    let bodies: Vec<usize> = ev
        .iter()
        .filter_map(|e| if let ReqEvent::Body(b) = e { Some(b.len()) } else { None })
        .collect();
    let mut fails = per_call_ok("data_frames_events", n, &r.0, true, H3_F);
    if ev.len() > 4 || bodies != vec![n] {
        fails.push(format!(
            "data_frames_events: {} events, {} Body events ({} bytes in all), want at most 4 events and one Body of {n}",
            ev.len(),
            bodies.len(),
            bodies.iter().sum::<usize>()
        ));
    }
    assert!(fails.is_empty(), "{fails:#?}");
}

// ------------------------------------------------------------------ uni streams

/// Feeds `b` to a fresh `UniStream`, cut every `step` bytes (call ends); `done(i)` is the frame or instruction bytes call `i`
/// completes. Returns the run and the events.
fn feed_uni(b: &[u8], step: usize, tag: &'static str, done: impl Fn(usize, usize) -> usize) -> (Run, Vec<UniEvent>) {
    let (mut s, mut seen, mut r, mut all) = (UniStream::new(), fresh_seen(), Run::default(), Vec::new());
    for (i, ch) in b.chunks(step).enumerate() {
        let mut ev = CapVec::new(0);
        r.call(tag, ch.len(), done(i * step, ch.len()), || {
            // `H3Conn::uni_data`'s per-call event capacity, allocated in the call.
            let mut e = CapVec::new(ch.len() / 3 + 1);
            assert_eq!(s.on_data(ch, false, &mut seen, &mut e).0, Ok(()));
            ev = e;
            s.buffered_len()
        });
        all.extend(drain(ev));
    }
    (r, all)
}

#[test]
fn control_bytewise() {
    // 60 one-byte ids (0, 1, 6-63) and 301 two-byte ones: 361 pairs, a 1,023-byte payload.
    let ids = settings_ids(361);
    let p = settings_payload(&ids);
    assert_eq!(p.len(), 1023);
    assert!(p.len() as u64 <= h3::limits::MAX_SETTINGS_FRAME);
    let fr = frame(0x04, &p);
    let mut b = vec![0x00];
    b.extend_from_slice(&fr);
    let end = b.len();
    let (r, ev) = feed_uni(&b, 1, "byte", |at, d| if at + d == end { fr.len() } else { 0 });
    let want: Vec<(u64, u64)> = ids.iter().map(|&i| (i, 0)).collect();
    assert_eq!(ev, vec![UniEvent::PeerSettings(want)]);
    report("control_bytewise", ids.len(), &r);
    let fails = per_call_ok("control_bytewise", ids.len(), &r.0, true, COST_A);
    assert!(fails.is_empty(), "{fails:#?}");
}

#[test]
fn control_preamble_one_call() {
    // The control stream type and a largest SETTINGS frame (361 pairs, a 1,023-byte payload) in one call: d = 1,027,
    // the frame wholly inside the call's bytes, so `f` is its 1,026 bytes.
    let ids = settings_ids(361);
    let p = settings_payload(&ids);
    let fr = frame(0x04, &p);
    let mut b = vec![0x00];
    b.extend_from_slice(&fr);
    let d = b.len();
    let f = fr.len();
    let (r, ev) = feed_uni(&b, d, "preamble", |_, _| f);
    let want: Vec<(u64, u64)> = ids.iter().map(|&i| (i, 0)).collect();
    assert_eq!(ev, vec![UniEvent::PeerSettings(want)]);
    report("control_preamble_one_call", ids.len(), &r);
    let fails = per_call_ok("control_preamble_one_call", ids.len(), &r.0, true, COST_A);
    assert!(fails.is_empty(), "{fails:#?}");
}

#[test]
fn qpack_bytewise() {
    // The decoder stream (type 0x03), then 2,000 Stream Cancellations (01 + a 6-bit prefix integer) of ids 63 + 8i:
    // 0x7F then one or two continuation bytes, so 3-byte calls cut instructions.
    let mut b = vec![0x03];
    for i in 0..2000u64 {
        b.push(0x7F);
        let x = 8 * i;
        if x < 128 {
            b.push(x as u8);
        } else {
            b.extend_from_slice(&[0x80 | (x & 0x7F) as u8, (x >> 7) as u8]);
        }
    }
    let (r, ev) = feed_uni(&b, 3, "3 bytes", |_, _| 0);
    assert!(ev.is_empty());
    report("qpack_bytewise", 2000, &r);
    let mut fails = per_call_ok("qpack_bytewise", 2000, &r.0, true, COST_A);
    if let Some((i, x)) = r.0.iter().enumerate().find(|(_, x)| x.held > 11) {
        fails.push(format!(
            "qpack_bytewise: {} bytes held after call {i}, more than 11",
            x.held
        ));
    }
    assert!(fails.is_empty(), "{fails:#?}");
}

// ------------------------------------------------------------------ the connection

/// The client's control stream (2) with an empty SETTINGS, on a started connection.
fn ready() -> H3Conn {
    let mut c = H3Conn::new();
    let mut out = Vec::new();
    c.start(&mut out);
    let mut b = vec![0x00];
    b.extend(frame(0x04, &[]));
    let mut out = CapVec::new(MAX_OUTS);
    c.on_stream_data(2, &b, false, &mut out);
    assert!(out.len() == 0);
    c
}

#[test]
fn stream_table_flat() {
    let mut c = ready();
    let mut r = Run::default();
    let fr = headers(&[]);
    let n = 100u64;
    // `held` is 0: H3Conn exposes no buffered count, and nothing is buffered after a whole frame (the strictest
    // queue allowance).
    for i in 0..n {
        let mut out = CapVec::new(MAX_OUTS);
        r.call("open", fr.len(), 0, || {
            c.on_stream_data(4 * i, &fr, false, &mut out);
            0
        });
        assert!(matches!(items(&out)[..], [Output::Request { stream_id, .. }] if *stream_id == 4 * i));
    }
    for i in (0..n).rev() {
        let mut out = CapVec::new(MAX_OUTS);
        r.call("data", 3, 0, || {
            c.on_stream_data(4 * i, &[0x00, 0x01, b'x'], false, &mut out);
            0
        });
        assert!(matches!(items(&out)[..], [Output::RequestBody { stream_id, data }] if *stream_id == 4 * i && data == b"x"));
    }
    report("stream_table_flat", n as usize, &r);
    let fails = per_call_ok("stream_table_flat", n as usize, &r.0, false, COST_A);
    assert!(fails.is_empty(), "{fails:#?}");
}

/// D10: a CONNECT (501) and a request with a non-http scheme (421) are answered on the input path with constant frames
/// (`01 08 00 00 5F 09 03 '501'`, `01 04 00 00 FF 06`): no realloc in the call.
#[test]
fn answers_constant() {
    // CONNECT (static 15) with `:authority a:1` (static name 0).
    let connect = frame(0x01, &[0x00, 0x00, 0xCF, 0x50, 0x03, b'a', b':', b'1']);
    // GET, `:scheme ftp` (static name 22: 0x5F 0x07), `:path /`, `:authority a`.
    let ftp = frame(0x01, &[0x00, 0x00, 0xD1, 0x5F, 0x07, 0x03, b'f', b't', b'p', 0xC1, 0x50, 0x01, b'a']);
    let want_501 = [0x01, 0x08, 0x00, 0x00, 0x5F, 0x09, 0x03, b'5', b'0', b'1'];
    let want_421 = [0x01, 0x04, 0x00, 0x00, 0xFF, 0x06];
    let mut c = ready();
    let mut r = Run::default();
    for (i, (fr, want)) in [(&connect, &want_501[..]), (&ftp, &want_421[..])].into_iter().enumerate() {
        let mut out = CapVec::new(MAX_OUTS);
        r.call("answer", fr.len(), fr.len(), || {
            c.on_stream_data(4 * i as u64, fr, false, &mut out);
            0
        });
        let [Output::StreamWrite { stream_id, data, fin: true }, Output::StopSending { code: 0x100, .. }] = items(&out)[..] else {
            panic!("expected the answer then STOP_SENDING(H3_NO_ERROR)")
        };
        assert_eq!((*stream_id, &data[..]), (4 * i as u64, want));
    }
    report("answers_constant", 2, &r);
    let fails = per_call_ok("answers_constant", 2, &r.0, false, H3_F);
    assert!(fails.is_empty(), "{fails:#?}");
}

// ------------------------------------------------------------------ 9b5 Task 8: bytes as they arrive (9b5 F10)
// 9b5's additions, kept together at the end of the file. Each ignored test fails today in `per_call_ok` (every call,
// the completing one included, has `f = 0`: no completion allowance) and is un-ignored by the task it names.

/// Feeds `fr` to a fresh `RequestStream`, `step` bytes per call, every call measured with `f = 0`, stopping at the
/// first error. Returns the run, the outcome and the events.
fn feed_flat(fr: &[u8], step: usize, tag: &'static str) -> (Run, Result<(), h3::request::ReqError>, Vec<ReqEvent>) {
    let (mut s, mut r, mut all) = (RequestStream::new(), Run::default(), Vec::new());
    for ch in fr.chunks(step) {
        let mut res = Ok(());
        let mut kept = CapVec::new(0);
        r.call(tag, ch.len(), 0, || {
            let mut ev = CapVec::new(MAX_REQ_EVENTS);
            res = s.on_data(ch, false, &mut ev).0;
            kept = ev;
            s.buffered_len()
        });
        all.extend(drain(kept));
        if res.is_err() {
            return (r, res, all);
        }
    }
    (r, Ok(()), all)
}

/// The outcome and events of `fr` cut at `cuts` (increasing, inside `fr`), unmeasured.
fn feed_cuts(fr: &[u8], cuts: &[usize]) -> (Result<(), h3::request::ReqError>, Vec<String>) {
    let (mut s, mut all, mut at) = (RequestStream::new(), Vec::new(), 0);
    for &e in cuts.iter().chain([fr.len()].iter()) {
        let mut ev = CapVec::new(MAX_REQ_EVENTS);
        let res = s.on_data(&fr[at..e], false, &mut ev).0;
        all.extend(drain(ev));
        at = e;
        if res.is_err() {
            return (res, canon(&all));
        }
    }
    (Ok(()), canon(&all))
}

/// The events, every byte of every field: `ReqEvent` has no `PartialEq`.
fn canon(ev: &[ReqEvent]) -> Vec<String> {
    let lines = |l: &[FieldLine]| l.iter().map(|f| format!("{:?}={:?}", f.name, f.value)).collect::<Vec<_>>().join(",");
    ev.iter()
        .map(|e| match e {
            ReqEvent::Head(RequestHead::Request(q)) => format!(
                "head {:?} {:?} {:?} {:?} [{}]",
                q.method,
                q.scheme,
                q.authority,
                q.path,
                lines(&q.headers)
            ),
            ReqEvent::Head(RequestHead::Connect { authority }) => format!("connect {authority:?}"),
            ReqEvent::Body(b) => format!("body {b:?}"),
            ReqEvent::Trailers(t) => format!("trailers [{}]", lines(t)),
            ReqEvent::End => "end".to_string(),
        })
        .collect()
}

/// A QPACK prefix integer (RFC 9204 §4.1.1, RFC 7541 §5.1): `first`'s bits above the `n`-bit prefix, then `x`.
fn prefix_int(first: u8, n: u32, x: u64, o: &mut Vec<u8>) {
    let m = (1u64 << n) - 1;
    if x < m {
        o.push(first | x as u8);
        return;
    }
    o.push(first | m as u8);
    let mut r = x - m;
    while r >= 128 {
        o.push(0x80 | (r & 0x7F) as u8);
        r >>= 7;
    }
    o.push(r as u8);
}

/// HPACK Huffman (RFC 7541 §5.2, Appendix B) through h3's own code table, padded with the EOS prefix; the bit offset
/// (from the code's start) at which each byte boundary inside a code falls is added to `offs`.
fn huff(s: &[u8], offs: &mut std::collections::BTreeSet<u32>) -> Vec<u8> {
    let (mut o, mut acc, mut bits, mut at) = (Vec::new(), 0u64, 0u32, 0u64);
    for &c in s {
        let (code, len) = h3::qpack::huffman_table::huff_code(c as u16);
        for b in at..at + len as u64 {
            if b % 8 == 0 && b > at {
                offs.insert((b - at) as u32);
            }
        }
        if at % 8 == 0 {
            offs.insert(0);
        }
        at += len as u64;
        acc = (acc << len) | code as u64;
        bits += len as u32;
        while bits >= 8 {
            bits -= 8;
            o.push((acc >> bits) as u8);
        }
    }
    if bits > 0 {
        o.push(((acc << (8 - bits)) | ((1u64 << (8 - bits)) - 1)) as u8);
    }
    o
}

/// A literal field line with a literal name (RFC 9204 §4.5.6), each string Huffman-coded when `h`.
fn literal_line(name: &[u8], value: &[u8], h: bool, offs: &mut std::collections::BTreeSet<u32>) -> Vec<u8> {
    let mut o = Vec::new();
    let (n, v) = if h { (huff(name, offs), huff(value, offs)) } else { (name.to_vec(), value.to_vec()) };
    prefix_int(0x20 | if h { 0x08 } else { 0 }, 3, n.len() as u64, &mut o);
    o.extend_from_slice(&n);
    prefix_int(if h { 0x80 } else { 0 }, 7, v.len() as u64, &mut o);
    o.extend_from_slice(&v);
    o
}

/// The pseudo-header lines of `headers` against the decoded budget: `:method GET`, `:scheme https`, `:path /`,
/// `:authority a`, each `name + value + 32` (RFC 9114 §4.2.2).
const PSEUDO_SIZE: usize = (7 + 3 + 32) + (7 + 5 + 32) + (5 + 1 + 32) + (10 + 1 + 32);

#[test]
#[ignore = "9b5 Task 10: the request stream decodes the whole HEADERS frame in the completing call"]
fn headers_bytewise_flat() {
    let fr = headers(&date_lines(413, 120));
    assert_eq!(fr.len(), 50399, "9b3's frame bytes");
    let (r, res, ev) = feed_flat(&fr, 1, "byte");
    assert_eq!(res, Ok(()));
    assert_eq!(head_fields(&ev).len(), 413);
    report("headers_bytewise_flat", 413, &r);
    let fails = per_call_ok("headers_bytewise_flat", 413, &r.0, true, H3_F);
    assert!(fails.is_empty(), "{fails:#?}");
}

#[test]
#[ignore = "9b5 Task 10: the request stream decodes the whole HEADERS frame in the completing call (F17)"]
fn huffman_bytewise() {
    // A value of 13-bit codes, the longest the payload cap (MAX_FIELD_SECTION_SIZE) allows: its decoded length (about
    // 0.6 of the decoded budget, Σ name + value + 32) stays inside the budget, and the encoded string is close to
    // 64 KiB. 13 and 8 are coprime, so with one byte per call most call boundaries fall mid-code and the decoder's
    // saved partial code is resumed on nearly every call.
    let x = (0x21u8..0x7F).find(|&c| h3::qpack::huffman_table::huff_code(c as u16).1 == 13).unwrap();
    let budget = h3::limits::MAX_FIELD_SECTION_SIZE as usize;
    // the payload besides the value's bytes: the section prefix and pseudo lines (8), the name's length byte and its one
    // byte (2), the value's 3-byte length (`prefix_int` of a 16-bit length on 7 bits)
    let l = (budget - 8 - 2 - 3) * 8 / 13;
    let line = literal_line(b"x", &vec![x; l], true, &mut Default::default());
    let fr = headers(&line);
    let payload = fr.len() - 5; // the type byte and a 4-byte length
    assert!(payload <= budget && payload + 13 > budget, "a 64 KiB Huffman string: payload {payload}");
    assert!(l + PSEUDO_SIZE + 1 + 32 <= budget, "the decoded size fits the budget");
    let (r, res, ev) = feed_flat(&fr, 1, "byte");
    assert_eq!(res, Ok(()));
    assert_eq!(head_fields(&ev), vec![(b"x".to_vec(), l)]);
    report("huffman_bytewise", l, &r);
    let fails = per_call_ok("huffman_bytewise", l, &r.0, true, H3_F);
    assert!(fails.is_empty(), "{fails:#?}");
}

#[test]
#[ignore = "9b5 Task 10: the request stream decodes the whole HEADERS frame in the completing call"]
fn static_lines_bytewise() {
    // `age: 0` (static 2, an indexed line 0xC2), the smallest entry (36 against the budget): 1,815 lines fit the
    // decoded budget, 2,048 lines (the most a section can charge, F14) end in H3_EXCESSIVE_LOAD (RFC 9114 §4.2.2).
    assert_eq!(h3::qpack::static_table::static_entry(2), Some((&b"age"[..], &b"0"[..])));
    let fit = (h3::limits::MAX_FIELD_SECTION_SIZE as usize - PSEUDO_SIZE) / 36;
    let mut fails = Vec::new();
    for n in [fit, 2048] {
        let fr = headers(&vec![0xC2; n]);
        let (r, res, ev) = feed_flat(&fr, 1, "byte");
        let whole = feed_cuts(&fr, &[]);
        assert_eq!((&res, canon(&ev)), (&whole.0, whole.1), "n = {n}: bytewise equals whole");
        if n == fit {
            assert_eq!((res, head_fields(&ev)), (Ok(()), vec![(b"age".to_vec(), 1); n]));
        } else {
            assert_eq!(res, Err(h3::request::ReqError::Stream(h3::codes::H3_EXCESSIVE_LOAD)));
        }
        report("static_lines_bytewise", n, &r);
        fails.extend(per_call_ok("static_lines_bytewise", n, &r.0, true, H3_F));
    }
    assert!(fails.is_empty(), "{fails:#?}");
}

#[test]
#[ignore = "9b5 Task 10: the request stream decodes and merges the cookie lines in the completing call"]
fn cookie_bytewise() {
    let (m, v) = (904, 34);
    let fr = headers(&cookie_lines(m, v));
    let (r, res, ev) = feed_flat(&fr, 1, "byte");
    assert_eq!(res, Ok(()));
    assert_eq!(head_fields(&ev), vec![(b"cookie".to_vec(), m * v + (m - 1) * 2)]);
    report("cookie_bytewise", m, &r);
    let fails = per_call_ok("cookie_bytewise", m, &r.0, true, H3_F);
    assert!(fails.is_empty(), "{fails:#?}");
}

#[test]
#[ignore = "9b5 Task 11: the control stream checks a SETTINGS frame's identifiers in the completing call"]
fn settings_bytewise_flat() {
    // The most distinct pairs that fit MAX_SETTINGS_FRAME (361: 60 one-byte identifiers, then two-byte ones; 512
    // pairs of two bytes would need 512 one-byte identifiers, and only 60 are not reserved), then the same frame with
    // its last pair a duplicate of the first (H3_SETTINGS_ERROR, RFC 9114 §7.2.4).
    let cap = h3::limits::MAX_SETTINGS_FRAME as usize;
    let n = (1..).take_while(|&k| settings_payload(&settings_ids(k)).len() <= cap).last().unwrap();
    assert_eq!(n, 361);
    let ids = settings_ids(n);
    let mut dup = ids.clone();
    *dup.last_mut().unwrap() = ids[0];
    let mut fails = Vec::new();
    for (tag, ids) in [("distinct", &ids), ("duplicate last", &dup)] {
        let fr = frame(0x04, &settings_payload(ids));
        let mut b = vec![0x00];
        b.extend_from_slice(&fr);
        let (mut s, mut seen, mut r, mut ev) = (UniStream::new(), fresh_seen(), Run::default(), Vec::new());
        let mut res = Ok(());
        for ch in b.chunks(1) {
            let mut kept = CapVec::new(0);
            r.call("byte", 1, 0, || {
                let mut e = CapVec::new(ch.len() / 3 + 1);
                res = s.on_data(ch, false, &mut seen, &mut e).0;
                kept = e;
                s.buffered_len()
            });
            ev.extend(drain(kept));
            if res.is_err() {
                break;
            }
        }
        if tag == "distinct" {
            assert_eq!((res, ev), (Ok(()), vec![UniEvent::PeerSettings(ids.iter().map(|&i| (i, 0)).collect())]));
        } else {
            assert_eq!((res, ev.len()), (Err(h3::codes::H3_SETTINGS_ERROR), 0));
        }
        report(&format!("settings_bytewise_flat {tag}"), n, &r);
        fails.extend(per_call_ok(&format!("settings_bytewise_flat {tag}"), n, &r.0, true, COST_A));
    }
    assert!(fails.is_empty(), "{fails:#?}");
}

/// 9b5 F28: a HEADERS frame cut in two at every byte, so at every continuation byte of every prefix integer and at
/// every bit offset 0-7 inside a Huffman code, and fed one byte per call, gives the whole feed's outcome and events.
#[test]
fn adversarial_splits() {
    let mut offs = std::collections::BTreeSet::new();
    let mut lines = Vec::new();
    // An indexed static line past the 6-bit prefix (a continuation byte): the first regular field at 63 or above.
    let hi = (63..h3::qpack::static_table::STATIC_TABLE_LEN)
        .find(|&i| !h3::qpack::static_table::static_entry(i).unwrap().0.starts_with(b":"))
        .unwrap();
    prefix_int(0xC0, 6, hi, &mut lines);
    // A static name reference past the 4-bit prefix (`accept`, 29) with a raw value of 300 bytes (two continuation
    // bytes after the 7-bit prefix).
    prefix_int(0x50, 4, 29, &mut lines);
    prefix_int(0x00, 7, 300, &mut lines);
    lines.extend(std::iter::repeat_n(b'v', 300));
    // A Huffman name past the 3-bit prefix, and a Huffman value of 5-bit `a`s and 13-bit codes, past 255 bytes.
    let long = (0x21u8..0x7F).find(|&c| h3::qpack::huffman_table::huff_code(c as u16).1 == 13).unwrap();
    let mut value = vec![b'a'; 400];
    value.extend(std::iter::repeat_n(long, 16));
    lines.extend(literal_line(b"x-adversarial-split", &value, true, &mut offs));
    let fr = headers(&lines);
    assert!((0..8).all(|b| offs.contains(&b)), "a byte boundary at every bit offset inside a code: {offs:?}");
    let whole = feed_cuts(&fr, &[]);
    let ReqEvent::Head(RequestHead::Request(_)) = &feed_flat(&fr, fr.len(), "whole").2[0] else {
        panic!("the whole frame is a request")
    };
    assert_eq!(whole.0, Ok(()));
    for p in 1..fr.len() {
        assert_eq!(feed_cuts(&fr, &[p]), whole, "cut at {p} of {}", fr.len());
    }
    let (_, res, ev) = feed_flat(&fr, 1, "byte");
    assert_eq!((res, canon(&ev)), whole, "one byte per call");
}

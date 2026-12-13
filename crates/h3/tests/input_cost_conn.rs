//! The deleted `LegacyH3Conn` cost tests (crates/h3/tests/input_cost.rs before 56f10630), on the verified `H3Conn`
//! through `H3Api`: counting allocator per call (bytes and allocation counts, never wall time).
#![allow(dead_code, unused_imports)]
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
/// The fixed frame buffer a call may open a stream with (scaffold spec §6.6: `ByteQueue::new(cap)` asks for `2·cap` bytes,
/// once, when the stream opens), the larger of a request stream's and a uni stream's: the constant term
/// `request::c_req_new()` of `on_stream_data`'s proved cost.
const STREAM_OPEN: usize = 2 * h3::request::REQ_BUF_CAP;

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
    COST_A * x.d + COST_B + STREAM_OPEN + if x.f > 0 { fa * x.f + COST_B } else { 0 }
}

/// Within the budget, which counts a stream's opening buffer as the constant it is in the proved cost: nothing is excused.
fn bytes_ok(x: &Call, fa: usize) -> bool {
    x.k[4] <= budget(x, fa)
}

/// Each call: no realloc, and `bytes_ok`. Returns the failures, worst call first.
fn per_call_ok(name: &str, m: usize, c: &[Call], _queue: bool, fa: usize) -> Vec<String> {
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
    let over: Vec<_> = c.iter().enumerate().filter(|(_, x)| !bytes_ok(x, fa)).collect();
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

use h3::api::H3Api;
use h3::conn::{H3Conn, Output};
use vstd::prelude::Tracked;

/// The client's control stream (2) with an empty SETTINGS, on a started connection.
fn ready() -> H3Conn {
    let mut c = <H3Conn as H3Api>::new(Tracked::assume_new());
    let _ = c.start(Tracked::assume_new());
    let mut b = vec![0x00];
    b.extend(frame(0x04, &[]));
    let out = c.on_stream_data(2, &b, false, Tracked::assume_new());
    assert!(out.len() == 0);
    c
}

#[test]
fn stream_table_flat() {
    let mut c = ready();
    let mut r = Run::default();
    let fr = headers(&[]);
    let n = 100u64;
    // `held` is 0: nothing is buffered after a whole frame (the strictest queue allowance).
    for i in 0..n {
        let mut out = None;
        r.call("open", fr.len(), 0, || {
            out = Some(c.on_stream_data(4 * i, &fr, false, Tracked::assume_new()));
            0
        });
        let out = out.unwrap();
        assert!(matches!(items(&out)[..], [Output::Request { stream_id, .. }] if *stream_id == 4 * i));
    }
    for i in (0..n).rev() {
        let mut out = None;
        r.call("data", 3, 0, || {
            out = Some(c.on_stream_data(4 * i, &[0x00, 0x01, b'x'], false, Tracked::assume_new()));
            0
        });
        let out = out.unwrap();
        assert!(matches!(items(&out)[..], [Output::RequestBody { stream_id, data }] if *stream_id == 4 * i && data.len() == 1));
    }
    report("stream_table_flat", n as usize, &r);
    let fails = per_call_ok("stream_table_flat", n as usize, &r.0, false, COST_A);
    assert!(fails.is_empty(), "{fails:#?}");
}

/// D10: a CONNECT (501) and a request with a non-http scheme (421) are answered on the input path with constant frames
/// (`01 08 00 00 5F 09 03 '501'`, `01 04 00 00 FF 06`): no realloc in the call.
#[test]
fn answers_constant() {
    let connect = frame(0x01, &[0x00, 0x00, 0xCF, 0x50, 0x03, b'a', b':', b'1']);
    let ftp = frame(0x01, &[0x00, 0x00, 0xD1, 0x5F, 0x07, 0x03, b'f', b't', b'p', 0xC1, 0x50, 0x01, b'a']);
    let want_501 = [0x01, 0x08, 0x00, 0x00, 0x5F, 0x09, 0x03, b'5', b'0', b'1'];
    let want_421 = [0x01, 0x04, 0x00, 0x00, 0xFF, 0x06];
    let mut c = ready();
    let mut r = Run::default();
    for (i, (fr, want)) in [(&connect, &want_501[..]), (&ftp, &want_421[..])].into_iter().enumerate() {
        let mut out = None;
        r.call("answer", fr.len(), fr.len(), || {
            out = Some(c.on_stream_data(4 * i as u64, fr, false, Tracked::assume_new()));
            0
        });
        let out = out.unwrap();
        let [Output::StreamWrite { stream_id, data, fin: true }, Output::StopSending { code: 0x100, .. }] = items(&out)[..] else {
            panic!("expected the answer then STOP_SENDING(H3_NO_ERROR)")
        };
        assert_eq!((*stream_id, &data[..]), (4 * i as u64, want));
    }
    report("answers_constant", 2, &r);
    let fails = per_call_ok("answers_constant", 2, &r.0, false, H3_F);
    assert!(fails.is_empty(), "{fails:#?}");
}

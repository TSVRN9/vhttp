//! C15 ratio tests (cat-C15-ratio): every streaming op of h3, at n, 2n and 4n bytes: allocations, requested bytes and
//! copied bytes grow at most linearly, and one small call after n bytes executes no more instructions for a larger n
//! (crates/quic/tests/common/work.rs). Through `H3Conn`, the shipped machine: request, control and QPACK streams in, a
//! byte per call, responses and body pieces out.
#[path = "../../quic/tests/common/work.rs"]
mod work;
use byteq::capvec::CapVec;
use h3::api::H3Api;
use h3::conn::{H3Conn, Output};
use h3::frame::serialize_frame_header;
use h3::message::Response;
use h3::qpack::field_section::FieldLine;
use vstd::prelude::Tracked;
use work::{linear, Meter};

fn frame_header(ty: u64, len: usize) -> Vec<u8> {
    let mut o = Vec::new();
    serialize_frame_header(ty, len as u64, &mut o);
    o
}

fn frame(ty: u64, payload: &[u8]) -> Vec<u8> {
    [&frame_header(ty, payload.len()), payload].concat()
}

/// `:method GET`, `:scheme https`, `:path /`, `:authority a` (crates/h3/tests/input_cost.rs), then `lines`.
fn headers(lines: &[u8]) -> Vec<u8> {
    frame(0x01, &[&[0x00, 0x00, 0xD1, 0xD7, 0xC1, 0x50, 0x01, b'a'], lines].concat())
}

fn items(v: &CapVec<Output>) -> Vec<&Output> {
    (0..v.len()).map(|i| v.index(i)).collect()
}

/// A started connection.
fn started() -> H3Conn {
    let mut c = <H3Conn as H3Api>::new(Tracked::assume_new());
    let _ = c.start(Tracked::assume_new());
    c
}

/// A started connection with the client's control stream (2), an empty SETTINGS on it.
fn ready() -> H3Conn {
    let mut c = started();
    assert_eq!(give(&mut Meter::default(), false, &mut c, 2, &[0x00, 0x04, 0x00], false).len(), 0);
    c
}

fn give(w: &mut Meter, p: bool, c: &mut H3Conn, id: u64, d: &[u8], fin: bool) -> CapVec<Output> {
    let o = w.call(p, || c.on_stream_data(id, d, fin, Tracked::assume_new()));
    assert!(!items(&o).iter().any(|x| matches!(x, Output::CloseConnection { .. } | Output::ResetStream { .. })));
    o
}

/// `b` on stream `id`, one byte per call, the last call probed; what each output is, by `f`.
fn bytewise(w: &mut Meter, c: &mut H3Conn, id: u64, b: &[u8], mut f: impl FnMut(&Output)) {
    for i in 0..b.len() {
        let o = give(w, i + 1 == b.len(), c, id, &b[i..i + 1], false);
        items(&o).into_iter().for_each(&mut f);
    }
}

/// A request's HEADERS a byte per call; the last byte completes a field section of n bytes.
fn request_headers(name: &str, n: usize, line: &[u8]) {
    linear(name, n, |n, w| {
        let (mut c, mut reqs) = (ready(), 0);
        let b = headers(&line.repeat(n / line.len()));
        bytewise(w, &mut c, 0, &b, |o| reqs += matches!(o, Output::Request { stream_id: 0, .. }) as usize);
        assert_eq!(reqs, 1);
    });
}

/// `cookie` lines (static 5) of 30 bytes, merged into one field (RFC 9114 §4.2.1).
#[test]
fn request_cookies() {
    request_headers("request_cookies", 2048, &[&[0x55, 30][..], &[b'a'; 30]].concat());
}

/// `date` lines (static 6) of 30 bytes: not merged.
#[test]
fn request_fields() {
    request_headers("request_fields", 2048, &[&[0x56, 30][..], &[b'a'; 30]].concat());
}

/// `age: 0` (static 2), one byte per line: the most lines a byte can carry.
#[test]
fn request_static_lines() {
    request_headers("request_static_lines", 128, &[0xC2]);
}

/// One DATA frame of n bytes, a byte per call.
#[test]
fn request_body() {
    linear("request_body", 4096, |n, w| {
        let (mut c, mut got) = (ready(), 0);
        give(w, false, &mut c, 0, &headers(&[]), false);
        let b = [frame_header(0x00, n), vec![7; n]].concat();
        bytewise(w, &mut c, 0, &b, |o| {
            if let Output::RequestBody { data, .. } = o {
                got += data.len();
            }
        });
        assert_eq!(got, n);
    });
}

/// n one-byte DATA frames, in one call and in calls of 3 bytes that split every frame.
#[test]
fn request_small_data_frames() {
    let run = |step: usize| {
        move |n: usize, w: &mut Meter| {
            let (mut c, mut got) = (ready(), 0);
            give(w, false, &mut c, 0, &headers(&[]), false);
            let b = [0x00, 0x01, 7].repeat(n);
            let (first, rest) = b.split_at(1);
            give(w, false, &mut c, 0, first, false);
            for d in rest.chunks(step.min(b.len())) {
                for o in items(&give(w, step == 3 && d.len() < 3, &mut c, 0, d, false)) {
                    if let Output::RequestBody { data, .. } = o {
                        got += data.len();
                    }
                }
            }
            assert_eq!(got, n);
        }
    };
    linear("request_small_data_frames, one call", 4096, run(usize::MAX));
    linear("request_small_data_frames, split", 4096, run(3));
}

/// A SETTINGS frame of n distinct identifiers, a byte per call; the last byte completes the duplicate check.
#[test]
fn control_settings() {
    linear("control_settings", 64, |n, w| {
        // 6 on: below it are HTTP/2's reserved identifiers (RFC 9114 §7.2.4.1); two-byte varints throughout
        let ids: Vec<u8> = (0..n as u16).flat_map(|i| [0x40 | ((64 + i) >> 8) as u8, (64 + i) as u8, 0x00]).collect();
        let mut c = started();
        bytewise(w, &mut c, 2, &[&[0x00][..], &frame(0x04, &ids)].concat(), |_| panic!("no output"));
    });
}

/// n bytes of an unknown frame on the control stream, then n of Stream Cancellations and capacity-0 instructions on the
/// QPACK streams, and n of an unknown uni stream.
#[test]
fn uni_streams() {
    linear("uni_streams", 4096, |n, w| {
        let mut c = ready();
        bytewise(w, &mut c, 2, &[frame_header(0x21, n), vec![0xaa; n]].concat(), |_| panic!("no output"));
        for (id, ty, instruction) in [(6, 0x02, 0x20), (10, 0x03, 0x44), (14, 0x21, 0xaa)] {
            let b = [vec![ty], vec![instruction; n]].concat();
            // type 0x21 gets a STOP_SENDING, the QPACK streams nothing
            bytewise(w, &mut c, id, &b, |o| assert!(matches!(o, Output::StopSending { stream_id: 14, .. })));
        }
    });
}

/// n requests of a fixed size, each reset or finished in turn: the stream tables' work per stream.
#[test]
fn many_requests() {
    linear("many_requests", 24, |n, w| {
        let (mut c, h) = (ready(), headers(&[]));
        for i in 0..n as u64 {
            assert_eq!(give(w, false, &mut c, 4 * i, &h, false).len(), 1);
        }
        for i in 0..n as u64 {
            give(w, false, &mut c, 4 * i, &[0x00, 0x01, 7], i % 2 == 0);
            if i % 2 == 1 {
                w.run(|| c.on_stream_reset(4 * i, 0x10c, Tracked::assume_new()));
            }
        }
    });
}

/// The bytes written on stream 0.
fn written(o: &CapVec<Output>) -> usize {
    items(o).iter().map(|x| if let Output::StreamWrite { stream_id: 0, data, .. } = x { data.len() } else { 0 }).sum()
}

fn answerable() -> H3Conn {
    let mut c = ready();
    give(&mut Meter::default(), false, &mut c, 0, &headers(&[]), true);
    c
}

/// A response head with n bytes of field lines, and one with an n-byte body.
#[test]
fn response() {
    linear("response head", 2048, |n, w| {
        let mut c = answerable();
        let headers = (0..n / 32).map(|_| FieldLine { name: b"x-ratio".to_vec(), value: vec![b'~'; 25] }).collect();
        let r = Response { status: 200, headers, body: vec![] };
        let (res, o) = w.run(|| c.send_response(0, &r, true, Tracked::assume_new()));
        assert!(res.is_ok() && written(&o) > n / 2);
    });
    linear("response body", 4096, |n, w| {
        let mut c = answerable();
        let r = Response { status: 200, headers: vec![].into_iter().collect(), body: vec![7; n] };
        let (res, o) = w.run(|| c.send_response(0, &r, true, Tracked::assume_new()));
        assert!(res.is_ok() && written(&o) > n);
    });
}

/// n bytes of body, 16 per `send_body`.
#[test]
fn response_body_pieces() {
    linear("response_body_pieces", 16384, |n, w| {
        let mut c = answerable();
        let r = Response { status: 200, headers: vec![].into_iter().collect(), body: vec![] };
        assert!(w.run(|| c.send_response(0, &r, false, Tracked::assume_new())).0.is_ok());
        for i in (0..n).step_by(16) {
            let last = i + 16 == n;
            let (res, o) = w.call(last, || c.send_body(0, &[7; 16], last, Tracked::assume_new()));
            assert!(res.is_ok() && written(&o) == 18);
        }
    });
}

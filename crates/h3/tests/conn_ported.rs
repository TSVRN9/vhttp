//! The deleted `LegacyH3Conn` tests (crates/h3/tests/conn.rs before 56f10630), ported to the verified `H3Conn` through
//! `H3Api`. `LegacyH3Conn` below is a test-only adapter over `H3Conn` that reads each `Output` back into the owned
//! form the old assertions used; the budget is erased in plain Rust (`Tracked::assume_new`, rule 10).
#![allow(dead_code)]
use byteq::capvec::CapVec;
use h3::api::H3Api;
use h3::codes::*;
use h3::conn::{H3Conn, Output as NewOutput};
use h3::frame::{parse_frame_header, serialize_frame_header, Frame, FrameHeader};
use h3::message::Response;
use h3::qpack::field_section::{encode_field_section, FieldLine};
use h3::qpack::section::Section;
use vstd::prelude::Tracked;

pub struct Head {
    pub method: Vec<u8>,
    pub scheme: Vec<u8>,
    pub authority: Vec<u8>,
    pub path: Vec<u8>,
}

pub enum Output {
    StreamWrite { stream_id: u64, data: Vec<u8>, fin: bool },
    ResetStream { stream_id: u64, code: u64 },
    StopSending { stream_id: u64, code: u64 },
    CloseConnection { code: u64 },
    Request { stream_id: u64, head: Head },
    RequestBody { stream_id: u64, data: Vec<u8> },
    RequestEnd { stream_id: u64, trailers: Vec<FieldLine> },
}

/// The filled prefix, in order (a slot-type `CapVec` has no `into_vec`).
fn drain<T: byteq::capvec::Elem>(mut v: CapVec<T>) -> Vec<T> {
    let mut r = Vec::with_capacity(v.len());
    while let Some(x) = v.pop() {
        r.push(x);
    }
    r.reverse();
    r
}

fn name_of(s: &Section, i: usize) -> Vec<u8> {
    let mut v = Vec::new();
    while v.len() < s.name_len(i) {
        v.extend_from_slice(s.name_piece(i, v.len()));
    }
    v
}

fn value_of(s: &Section, i: usize) -> Vec<u8> {
    let mut v = Vec::new();
    while v.len() < s.value_len(i) {
        v.extend_from_slice(&[s.value_byte(i, v.len())]);
    }
    v
}

fn conv(o: NewOutput) -> Output {
    match o {
        NewOutput::StreamWrite { stream_id, data, fin } => Output::StreamWrite { stream_id, data, fin },
        NewOutput::ResetStream { stream_id, code } => Output::ResetStream { stream_id, code },
        NewOutput::StopSending { stream_id, code } => Output::StopSending { stream_id, code },
        NewOutput::CloseConnection { code } => Output::CloseConnection { code },
        NewOutput::Request { stream_id, head } => {
            let s = head.section();
            let h = Head {
                method: value_of(s, head.method_line()),
                scheme: value_of(s, head.scheme_line()),
                authority: head.authority_line().map(|i| value_of(s, i)).unwrap_or_default(),
                path: value_of(s, head.path_line()),
            };
            Output::Request { stream_id, head: h }
        },
        NewOutput::RequestBody { stream_id, data } => Output::RequestBody { stream_id, data: drain(data) },
        NewOutput::RequestEnd { stream_id, trailers } => Output::RequestEnd {
            stream_id,
            trailers: (0..trailers.len())
                .map(|i| {
                    let s = trailers.section();
                    let l = trailers.line(i);
                    let name = name_of(s, l);
                    let value = if name == b"cookie" {
                        let v: Vec<_> =
                            (0..trailers.cookie_count()).map(|k| value_of(s, trailers.cookie_line(k))).collect();
                        v.join(&b"; "[..])
                    } else {
                        value_of(s, l)
                    };
                    FieldLine { name, value }
                })
                .collect(),
        },
    }
}

pub struct LegacyH3Conn(H3Conn);

impl LegacyH3Conn {
    pub fn new() -> Self {
        LegacyH3Conn(<H3Conn as H3Api>::new(Tracked::assume_new()))
    }
    fn push(out: &mut Vec<Output>, o: CapVec<NewOutput>) {
        out.extend(drain(o).into_iter().map(conv));
    }
    pub fn start(&mut self, out: &mut Vec<Output>) {
        Self::push(out, self.0.start(Tracked::assume_new()));
    }
    pub fn shutdown(&mut self, out: &mut Vec<Output>) {
        Self::push(out, self.0.shutdown(Tracked::assume_new()));
    }
    pub fn on_stream_data(&mut self, id: u64, b: &[u8], fin: bool, out: &mut Vec<Output>) {
        Self::push(out, self.0.on_stream_data(id, b, fin, Tracked::assume_new()));
    }
    pub fn on_stream_reset(&mut self, id: u64, code: u64, out: &mut Vec<Output>) {
        Self::push(out, self.0.on_stream_reset(id, code, Tracked::assume_new()));
    }
    pub fn on_stop_sending(&mut self, id: u64, code: u64, out: &mut Vec<Output>) {
        Self::push(out, self.0.on_stop_sending(id, code, Tracked::assume_new()));
    }
    pub fn send_response(&mut self, id: u64, r: &Response, out: &mut Vec<Output>) -> Result<(), ()> {
        let (res, o) = self.0.send_response(id, r, true, Tracked::assume_new());
        Self::push(out, o);
        res
    }
}

fn data(c: &mut LegacyH3Conn, id: u64, b: &[u8], fin: bool, out: &mut Vec<Output>) {
    c.on_stream_data(id, b, fin, out);
}

fn reset(c: &mut LegacyH3Conn, id: u64, code: u64, out: &mut Vec<Output>) {
    c.on_stream_reset(id, code, out);
}

fn stop_sending(c: &mut LegacyH3Conn, id: u64, code: u64, out: &mut Vec<Output>) {
    c.on_stop_sending(id, code, out);
}

fn fl(n: &str, v: &str) -> FieldLine {
    FieldLine { name: n.as_bytes().to_vec(), value: v.as_bytes().to_vec() }
}

fn frame(ty: u64, payload: &[u8]) -> Vec<u8> {
    let mut o = Vec::new();
    serialize_frame_header(ty, payload.len() as u64, &mut o);
    o.extend_from_slice(payload);
    o
}

fn headers(fields: &[FieldLine]) -> Vec<u8> {
    let mut p = Vec::new();
    encode_field_section(fields, &mut p);
    frame(0x01, &p)
}

fn get(path: &str) -> Vec<u8> {
    headers(&[
        fl(":method", "GET"),
        fl(":scheme", "https"),
        fl(":authority", "example.com"),
        fl(":path", path),
    ])
}

/// The client's control stream: type 0x00, then SETTINGS with `pairs` (single-byte varints).
fn client_control(pairs: &[(u8, u8)]) -> Vec<u8> {
    let p: Vec<u8> = pairs.iter().flat_map(|(k, v)| [*k, *v]).collect();
    let mut b = vec![0x00];
    b.extend(frame(0x04, &p));
    b
}

fn resp(status: u16, h: &[(&str, &str)], body: &str) -> Response {
    Response { status, headers: h.iter().map(|(n, v)| fl(n, v)).collect(), body: body.as_bytes().to_vec() }
}

/// Splits `b` into frames: (type, payload).
fn frames(mut b: &[u8]) -> Vec<(u64, Vec<u8>)> {
    let mut v = Vec::new();
    while !b.is_empty() {
        let FrameHeader::Complete { ty, len, hdr_len } = parse_frame_header(b).0 else {
            panic!("incomplete frame header")
        };
        let end = hdr_len + len as usize;
        v.push((ty, b[hdr_len..end].to_vec()));
        b = &b[end..];
    }
    v
}

/// The one write on `id`: its frames and FIN flag.
fn write_on(out: &[Output], id: u64) -> (Vec<(u64, Vec<u8>)>, bool) {
    let w: Vec<_> = out
        .iter()
        .filter_map(|o| match o {
            Output::StreamWrite { stream_id, data, fin } if *stream_id == id => Some((data, *fin)),
            _ => None,
        })
        .collect();
    assert_eq!(w.len(), 1, "expected one write on stream {id}");
    (frames(w[0].0), w[0].1)
}

fn status_of(fr: &[(u64, Vec<u8>)]) -> Vec<u8> {
    assert_eq!(fr[0].0, 0x01);
    let f = decode_field_section(&fr[0].1).0.unwrap();
    assert_eq!(f[0].name, b":status");
    f[0].value.clone()
}

fn is_close(o: &Output, c: u64) -> bool {
    matches!(o, Output::CloseConnection { code } if *code == c)
}

fn is_reset(o: &Output, id: u64, c: u64) -> bool {
    matches!(o, Output::ResetStream { stream_id, code } if *stream_id == id && *code == c)
}

fn is_stop(o: &Output, id: u64, c: u64) -> bool {
    matches!(o, Output::StopSending { stream_id, code } if *stream_id == id && *code == c)
}

/// A started connection whose peer control stream (2) has sent `pairs`.
fn ready(pairs: &[(u8, u8)]) -> LegacyH3Conn {
    let mut c = LegacyH3Conn::new();
    let mut out = Vec::new();
    c.start(&mut out);
    data(&mut c, 2, &client_control(pairs), false, &mut out);
    assert_eq!(out.len(), 1);
    c
}

#[test]
fn start_sends_settings() {
    let mut c = LegacyH3Conn::new();
    let mut out = Vec::new();
    c.start(&mut out);
    assert_eq!(out.len(), 1);
    let Output::StreamWrite { stream_id: 3, data, fin: false } = &out[0] else { panic!() };
    assert_eq!(&data[..2], &[0x00, 0x04]);
    let fr = frames(&data[1..]);
    assert_eq!(fr.len(), 1);
    assert_eq!(
        parse_frame_payload(fr[0].0, &fr[0].1).0,
        Ok(Frame::Settings(vec![(6, 32768), (0x21, 0)]))
    );
    // A second start writes nothing (a second SETTINGS is H3_FRAME_UNEXPECTED at the peer).
    c.start(&mut out);
    assert_eq!(out.len(), 1);
}

#[test]
fn end_to_end_get() {
    let mut c = ready(&[]);
    let mut out = Vec::new();
    data(&mut c, 0, &get("/index.html"), true, &mut out);
    assert_eq!(out.len(), 2);
    let Output::Request { stream_id: 0, head } = &out[0] else { panic!() };
    assert_eq!(head.method, b"GET");
    assert_eq!(head.scheme, b"https");
    assert_eq!(head.authority, b"example.com");
    assert_eq!(head.path, b"/index.html");
    let Output::RequestEnd { stream_id: 0, trailers } = &out[1] else { panic!() };
    assert!(trailers.is_empty());

    let mut out = Vec::new();
    assert_eq!(c.send_response(0, &resp(200, &[("content-type", "text/plain")], "hi"), &mut out), Ok(()));
    let (fr, fin) = write_on(&out, 0);
    assert!(fin);
    assert_eq!(fr.len(), 2);
    let f = decode_field_section(&fr[0].1).0.unwrap();
    assert_eq!(f.len(), 2);
    assert_eq!((f[0].name.as_slice(), f[0].value.as_slice()), (&b":status"[..], &b"200"[..]));
    assert_eq!((f[1].name.as_slice(), f[1].value.as_slice()), (&b"content-type"[..], &b"text/plain"[..]));
    assert_eq!(fr[1], (0x00, b"hi".to_vec()));
    // One response per request.
    let mut out = Vec::new();
    assert_eq!(c.send_response(0, &resp(200, &[], ""), &mut out), Err(()));
    assert!(out.is_empty());
}

/// Outputs with body chunks concatenated, for comparing chunkings.
fn summary(out: &[Output]) -> Vec<String> {
    let mut v: Vec<String> = Vec::new();
    for o in out {
        let s = match o {
            Output::Request { stream_id, head } => format!("req {stream_id} {:?}", head.method),
            Output::RequestBody { stream_id, data } => {
                if let Some(last) = v.last_mut() {
                    if last.starts_with(&format!("body {stream_id} ")) {
                        last.push_str(&String::from_utf8_lossy(data));
                        continue;
                    }
                }
                format!("body {stream_id} {}", String::from_utf8_lossy(data))
            }
            Output::RequestEnd { stream_id, trailers } => format!("end {stream_id} {}", trailers.len()),
            _ => "other".to_string(),
        };
        v.push(s);
    }
    v
}

#[test]
fn chunked_request_with_body_and_trailers() {
    let mut b = headers(&[
        fl(":method", "POST"),
        fl(":scheme", "https"),
        fl(":authority", "example.com"),
        fl(":path", "/"),
        fl("content-length", "5"),
    ]);
    b.extend(frame(0x00, b"he"));
    b.extend(frame(0x00, b"llo"));
    // RFC 9114 §4.2.1: the application gets several cookie lines as one, in a trailer section too.
    b.extend(headers(&[fl("cookie", "a=1"), fl("x-t", "1"), fl("cookie", "b=2")]));
    let mut c = ready(&[]);
    let mut out = Vec::new();
    for x in &b {
        data(&mut c, 4, &[*x], false, &mut out);
    }
    data(&mut c, 4, &[], true, &mut out);
    let mut whole = ready(&[]);
    let mut out_whole = Vec::new();
    data(&mut whole, 4, &b, true, &mut out_whole);
    assert_eq!(summary(&out), summary(&out_whole));
    let mut body = Vec::new();
    let mut ended = false;
    for o in &out {
        match o {
            Output::Request { stream_id: 4, head } => assert_eq!(head.method, b"POST"),
            Output::RequestBody { stream_id: 4, data } => body.extend_from_slice(data),
            Output::RequestEnd { stream_id: 4, trailers } => {
                assert_eq!(trailers.len(), 2);
                assert_eq!((&trailers[0].name[..], &trailers[0].value[..]), (&b"cookie"[..], &b"a=1; b=2"[..]));
                assert_eq!((&trailers[1].name[..], &trailers[1].value[..]), (&b"x-t"[..], &b"1"[..]));
                ended = true;
            }
            _ => panic!("unexpected output"),
        }
    }
    assert_eq!(body, b"hello");
    assert!(ended);
}

#[test]
fn bad_response_rejected() {
    for r in [
        resp(200, &[("X-Up", "1")], ""),
        resp(200, &[("connection", "close")], ""),
        resp(200, &[(":path", "/")], ""),
        // TE is connection-specific outside a request header (RFC 9114 §4.2).
        resp(200, &[("te", "trailers")], ""),
        resp(200, &[("te", "gzip")], ""),
        resp(600, &[], ""),
        // Interim statuses are never a whole response; HTTP/3 has no 101.
        resp(100, &[], ""),
        resp(101, &[], ""),
        resp(199, &[], ""),
        // content-length must equal the body length; 204 and 304 carry no content.
        resp(200, &[("content-length", "3")], "hi"),
        resp(200, &[("content-length", "x")], "hi"),
        resp(204, &[], "hi"),
        resp(304, &[], "hi"),
        resp(205, &[], "hi"),
        // A 304's content-length is unconstrained in value, not in syntax.
        resp(304, &[("content-length", "x")], ""),
    ] {
        let mut c = ready(&[]);
        let mut out = Vec::new();
        data(&mut c, 0, &get("/"), true, &mut out);
        let mut out = Vec::new();
        assert_eq!(c.send_response(0, &r, &mut out), Err(()));
        assert!(out.is_empty());
        // The stream is still answerable.
        assert_eq!(c.send_response(0, &resp(204, &[], ""), &mut out), Ok(()));
    }
    // An accepted 200 with a matching content-length.
    let mut c = ready(&[]);
    let mut out = Vec::new();
    data(&mut c, 0, &get("/"), true, &mut out);
    let mut out = Vec::new();
    assert_eq!(c.send_response(0, &resp(200, &[("content-length", "2")], "hi"), &mut out), Ok(()));
    assert_eq!(out.len(), 1);
    // No Head delivered on that stream: Err.
    let mut c = ready(&[]);
    let mut out = Vec::new();
    assert_eq!(c.send_response(8, &resp(200, &[], ""), &mut out), Err(()));
    assert!(out.is_empty());
}

#[test]
fn peer_field_section_limit() {
    // Peer MAX_FIELD_SECTION_SIZE = 50: :status alone is 7 + 3 + 32 = 42.
    let mut c = ready(&[(0x06, 50)]);
    let mut out = Vec::new();
    data(&mut c, 0, &get("/"), true, &mut out);
    let mut out = Vec::new();
    assert_eq!(c.send_response(0, &resp(200, &[("a", "b")], ""), &mut out), Err(()));
    assert!(out.is_empty());
    assert_eq!(c.send_response(0, &resp(200, &[], "x"), &mut out), Ok(()));
}

#[test]
fn connect_gets_501() {
    let mut c = ready(&[]);
    let mut out = Vec::new();
    let b = headers(&[fl(":method", "CONNECT"), fl(":authority", "example.com:443")]);
    data(&mut c, 0, &b, false, &mut out);
    let (fr, fin) = write_on(&out, 0);
    assert!(fin);
    assert_eq!(status_of(&fr), b"501");
    assert!(out.iter().any(|o| is_stop(o, 0, H3_NO_ERROR)));
    assert!(!out.iter().any(|o| matches!(o, Output::Request { .. })));
    // The rest of the CONNECT stream is ignored.
    let mut out = Vec::new();
    data(&mut c, 0, &frame(0x00, b"tunnel"), false, &mut out);
    assert!(out.is_empty());
}

#[test]
fn malformed_connect_is_message_error() {
    for a in ["u@example.com:443", "example.com", "example.com:", ":443"] {
        let mut c = ready(&[]);
        let mut out = Vec::new();
        let b = headers(&[fl(":method", "CONNECT"), fl(":authority", a)]);
        data(&mut c, 0, &b, false, &mut out);
        assert_eq!(out.len(), 2, "{a}");
        assert!(is_reset(&out[0], 0, H3_MESSAGE_ERROR), "{a}");
        assert!(is_stop(&out[1], 0, H3_MESSAGE_ERROR), "{a}");
    }
}

#[test]
fn te_in_trailers_is_message_error() {
    let mut b = headers(&[
        fl(":method", "POST"),
        fl(":scheme", "https"),
        fl(":authority", "example.com"),
        fl(":path", "/"),
        fl("te", "trailers"),
    ]);
    b.extend(frame(0x00, b"x"));
    b.extend(headers(&[fl("te", "trailers")]));
    let mut c = ready(&[]);
    let mut out = Vec::new();
    data(&mut c, 0, &b, true, &mut out);
    assert!(matches!(out[0], Output::Request { stream_id: 0, .. }));
    assert!(!out.iter().any(|o| matches!(o, Output::RequestEnd { .. })));
    assert!(out.iter().any(|o| is_reset(o, 0, H3_MESSAGE_ERROR)));
}

#[test]
fn second_critical_stream() {
    // RFC 9114 §6.2.1, RFC 9204 §4.2: a second control, encoder or decoder stream.
    for (first, ty) in [(2u64, 0x00u8), (6, 0x02), (6, 0x03)] {
        let mut c = ready(&[]);
        let mut out = Vec::new();
        if first != 2 {
            data(&mut c, first, &[ty], false, &mut out);
            assert!(out.is_empty());
        }
        data(&mut c, 10, &[ty], false, &mut out);
        assert_eq!(out.len(), 1, "type {ty}");
        assert!(is_close(&out[0], H3_STREAM_CREATION_ERROR), "type {ty}");
    }
}

#[test]
fn goaway_above_highest_request() {
    let mut c = ready(&[]);
    let mut out = Vec::new();
    data(&mut c, 8, &get("/"), true, &mut out);
    data(&mut c, 0, &get("/"), true, &mut out);
    let mut out = Vec::new();
    c.shutdown(&mut out);
    let (fr, _) = write_on(&out, 3);
    assert_eq!(parse_frame_payload(fr[0].0, &fr[0].1).0, Ok(Frame::Goaway(12)));
}

#[test]
fn non_http_scheme_gets_421() {
    let mut c = ready(&[]);
    let mut out = Vec::new();
    let b = headers(&[
        fl(":method", "GET"),
        fl(":scheme", "ftp"),
        fl(":authority", "example.com"),
        fl(":path", "/"),
    ]);
    data(&mut c, 0, &b, true, &mut out);
    assert_eq!(out.len(), 1);
    let (fr, _) = write_on(&out, 0);
    assert_eq!(status_of(&fr), b"421");
}

/// RFC 9110 §5.4: a header section over our limit, announced or decoded, in one piece or many, is answered 431 with
/// nothing delivered, and the rest of the stream ignored; with the FIN no STOP_SENDING follows. A trailer section over
/// it resets the stream.
#[test]
fn too_large_head_gets_431() {
    let mut p = vec![0x00u8, 0x00];
    p.extend(std::iter::repeat(0xc0u8 | 31).take(2000));
    let mut announced = Vec::new();
    serialize_frame_header(0x01, 32769, &mut announced);
    for (b, step) in [(frame(0x01, &p), 4096), (frame(0x01, &p), 7), (announced.clone(), 1), (announced.clone(), 4096)] {
        let mut c = ready(&[]);
        let mut out = Vec::new();
        for x in b.chunks(step) {
            data(&mut c, 0, x, false, &mut out);
        }
        assert_eq!(out.len(), 2);
        let (fr, fin) = write_on(&out, 0);
        assert!(fin);
        assert_eq!(status_of(&fr), b"431");
        assert!(is_stop(&out[1], 0, H3_NO_ERROR));
        assert_eq!(c.send_response(0, &resp(200, &[], ""), &mut out), Err(()));
        let mut out = Vec::new();
        data(&mut c, 0, b"more", true, &mut out);
        assert!(out.is_empty());
        // The connection goes on.
        data(&mut c, 4, &get("/"), true, &mut out);
        assert!(matches!(&out[0], Output::Request { .. }));
    }
    let mut c = ready(&[]);
    let mut out = Vec::new();
    data(&mut c, 0, &frame(0x01, &p), true, &mut out);
    assert_eq!(out.len(), 1);
    assert_eq!(status_of(&write_on(&out, 0).0), b"431");
    let mut c = ready(&[]);
    let mut out = Vec::new();
    data(&mut c, 0, &get("/"), false, &mut out);
    let mut out = Vec::new();
    data(&mut c, 0, &frame(0x01, &p), false, &mut out);
    assert_eq!(out.len(), 2);
    assert!(is_reset(&out[0], 0, H3_EXCESSIVE_LOAD) && is_stop(&out[1], 0, H3_EXCESSIVE_LOAD));
}

/// RFC 9114 §4.1.2: an invalid `:method` or `:path` value is a stream error H3_MESSAGE_ERROR, by the stream machine's
/// fold, whether its line is a literal, a Huffman string or a static entry; `OPTIONS *` is delivered.
#[test]
fn invalid_pseudo_values_reset() {
    let rq = |m: &str, p: &str| headers(&[fl(":method", m), fl(":scheme", "https"), fl(":authority", "a"), fl(":path", p)]);
    for (m, p) in [("GET", "foo"), ("GET", "*"), ("HEAD", "*"), ("G T", "/"), ("options", "*"), ("OPTIONX", "*"), ("OPTIONS", "*x")] {
        for step in [1, 7, 4096] {
            let mut c = ready(&[]);
            let mut out = Vec::new();
            for b in rq(m, p).chunks(step) {
                data(&mut c, 0, b, false, &mut out);
            }
            assert_eq!(out.len(), 2, "{m} {p}");
            assert!(is_reset(&out[0], 0, H3_MESSAGE_ERROR) && is_stop(&out[1], 0, H3_MESSAGE_ERROR));
        }
    }
    for (m, p) in [("OPTIONS", "*"), ("OPTIONS", "/"), ("PURGE", "/x y"), ("DELETE", "/")] {
        let mut c = ready(&[]);
        let mut out = Vec::new();
        data(&mut c, 0, &rq(m, p), true, &mut out);
        assert!(matches!(&out[0], Output::Request { .. }), "{m} {p}");
    }
}

/// RFC 9110 §15.3.6 (205), §15.3.5 (204), §15.4.5 (304): a response head sent with its body to follow admits no content
/// piece; the refusal changes nothing, and an empty piece still ends the response.
#[test]
fn no_content_pieces_refused() {
    for status in [200u16, 204, 205, 206, 304] {
        let mut c = ready(&[]);
        let mut out = Vec::new();
        data(&mut c, 0, &get("/"), true, &mut out);
        let (r, _) = c.0.send_response(0, &resp(status, &[], ""), false, Tracked::assume_new());
        assert!(r.is_ok(), "{status}");
        let admits = status == 200 || status == 206;
        for fin in [false, true] {
            let mut c2 = ready(&[]);
            data(&mut c2, 0, &get("/"), true, &mut out);
            assert!(c2.0.send_response(0, &resp(status, &[], ""), false, Tracked::assume_new()).0.is_ok());
            let (r, o) = c2.0.send_body(0, b"x", fin, Tracked::assume_new());
            assert_eq!((r.is_ok(), o.len()), (admits, admits as usize), "{status} {fin}");
        }
        assert!(c.0.send_body(0, b"", false, Tracked::assume_new()).0.is_ok(), "{status}");
        let (r, o) = c.0.send_body(0, b"", true, Tracked::assume_new());
        assert!(r.is_ok() && o.len() == 1, "{status}");
    }
}

/// RFC 9110 §4.2.2: `:443` names no host; the stream machine's fold refuses it like the whole-section check.
#[test]
fn empty_host_resets() {
    for (n, a) in [(":authority", ":443"), ("host", ":443"), (":authority", ":"), ("host", ":")] {
        let mut c = ready(&[]);
        let mut out = Vec::new();
        let mut f = vec![fl(":method", "GET"), fl(":scheme", "https"), fl(":path", "/")];
        f.push(fl(n, a));
        data(&mut c, 0, &headers(&f), false, &mut out);
        assert_eq!(out.len(), 2, "{n} {a}");
        assert!(is_reset(&out[0], 0, H3_MESSAGE_ERROR) && is_stop(&out[1], 0, H3_MESSAGE_ERROR));
    }
}

/// RFC 9114 §4.1.2: a `:scheme` or `:authority` RFC 3986 §3.1, §3.2 do not allow resets the stream, by the stream machine's fold,
/// whatever the chunks.
#[test]
fn scheme_and_authority_grammar_resets() {
    let rq = |s: &str, a: &str| headers(&[fl(":method", "GET"), fl(":scheme", s), fl(":authority", a), fl(":path", "/")]);
    for (s, a) in [("1x", "h"), ("a b", "h"), ("https", "a b"), ("https", "h:xyz"), ("https", "[::1"), ("ftp", "h%4"), ("ftp", "u@h/")] {
        for step in [1, 7, 4096] {
            let mut c = ready(&[]);
            let mut out = Vec::new();
            for b in rq(s, a).chunks(step) {
                data(&mut c, 0, b, false, &mut out);
            }
            assert_eq!(out.len(), 2, "{s} {a}");
            assert!(is_reset(&out[0], 0, H3_MESSAGE_ERROR) && is_stop(&out[1], 0, H3_MESSAGE_ERROR));
        }
    }
    for (s, a) in [("https", "[2001:db8::1]:8443"), ("https", "%41.example:")] {
        let mut c = ready(&[]);
        let mut out = Vec::new();
        data(&mut c, 0, &rq(s, a), true, &mut out);
        assert!(matches!(&out[0], Output::Request { .. }), "{s} {a}");
    }
}

#[test]
fn stream_error_resets() {
    let mut c = ready(&[]);
    let mut out = Vec::new();
    let b = headers(&[
        fl(":method", "GET"),
        fl(":scheme", "https"),
        fl(":authority", "example.com"),
        fl(":path", "/"),
        fl("Accept", "*/*"),
    ]);
    data(&mut c, 0, &b, false, &mut out);
    assert_eq!(out.len(), 2);
    assert!(is_reset(&out[0], 0, H3_MESSAGE_ERROR) && is_stop(&out[1], 0, H3_MESSAGE_ERROR));
    // Data still in flight on the reset stream is ignored, not a new request.
    let mut out = Vec::new();
    data(&mut c, 0, &frame(0x00, b"x"), false, &mut out);
    assert!(out.is_empty());
    // Other streams are unaffected.
    data(&mut c, 4, &get("/"), true, &mut out);
    assert!(matches!(out[0], Output::Request { stream_id: 4, .. }));
}

#[test]
fn goaway() {
    let mut c = ready(&[]);
    let mut out = Vec::new();
    data(&mut c, 0, &get("/"), true, &mut out);
    let mut out = Vec::new();
    c.shutdown(&mut out);
    let (fr, fin) = write_on(&out, 3);
    assert!(!fin);
    assert_eq!(fr.len(), 1);
    assert_eq!(parse_frame_payload(fr[0].0, &fr[0].1).0, Ok(Frame::Goaway(4)));
    let mut out = Vec::new();
    data(&mut c, 4, &get("/"), true, &mut out);
    assert!(out.iter().any(|o| is_reset(o, 4, H3_REQUEST_REJECTED)));
    assert!(!out.iter().any(|o| matches!(o, Output::Request { .. })));
    // Stream 0 was accepted before the GOAWAY: it can still be answered.
    let mut out = Vec::new();
    assert_eq!(c.send_response(0, &resp(200, &[], ""), &mut out), Ok(()));
    // A second GOAWAY never carries a larger ID.
    let mut out = Vec::new();
    c.shutdown(&mut out);
    let (fr, _) = write_on(&out, 3);
    assert_eq!(parse_frame_payload(fr[0].0, &fr[0].1).0, Ok(Frame::Goaway(4)));
}

#[test]
fn goaway_before_start_and_without_requests() {
    let mut c = LegacyH3Conn::new();
    let mut out = Vec::new();
    c.shutdown(&mut out);
    let w: Vec<u8> = out
        .iter()
        .flat_map(|o| match o {
            Output::StreamWrite { stream_id: 3, data, .. } => data.clone(),
            _ => panic!("unexpected output"),
        })
        .collect();
    assert_eq!(w[0], 0x00);
    let fr = frames(&w[1..]);
    assert_eq!(fr.len(), 2);
    assert!(matches!(parse_frame_payload(fr[0].0, &fr[0].1).0, Ok(Frame::Settings(_))));
    assert_eq!(parse_frame_payload(fr[1].0, &fr[1].1).0, Ok(Frame::Goaway(0)));
}

#[test]
fn latch() {
    let mut c = LegacyH3Conn::new();
    let mut out = Vec::new();
    c.start(&mut out);
    let mut out = Vec::new();
    // A control stream whose first frame is not SETTINGS.
    data(&mut c, 2, &[0x00, 0x07, 0x01, 0x00], false, &mut out);
    assert_eq!(out.len(), 1);
    assert!(is_close(&out[0], H3_MISSING_SETTINGS));
    let mut out = Vec::new();
    data(&mut c, 0, &get("/"), true, &mut out);
    data(&mut c, 6, &[0x00], false, &mut out);
    data(&mut c, 1, &[0x00], false, &mut out);
    reset(&mut c, 2, 0, &mut out);
    stop_sending(&mut c, 3, 0, &mut out);
    c.shutdown(&mut out);
    c.start(&mut out);
    assert!(out.is_empty());
    assert_eq!(c.send_response(0, &resp(200, &[], ""), &mut out), Err(()));
    assert!(out.is_empty());
}

#[test]
fn bad_stream_id() {
    for id in [1u64, 3, 7] {
        let mut c = ready(&[]);
        let mut out = Vec::new();
        data(&mut c, id, &[0x00], false, &mut out);
        assert_eq!(out.len(), 1);
        assert!(is_close(&out[0], H3_STREAM_CREATION_ERROR));
    }
}

#[test]
fn stop_sending_control() {
    let mut c = ready(&[]);
    let mut out = Vec::new();
    stop_sending(&mut c, 3, H3_NO_ERROR, &mut out);
    assert_eq!(out.len(), 1);
    assert!(is_close(&out[0], H3_CLOSED_CRITICAL_STREAM));
}

#[test]
fn stop_sending_request() {
    let mut c = ready(&[]);
    let mut out = Vec::new();
    data(&mut c, 0, &get("/"), false, &mut out);
    let mut out = Vec::new();
    stop_sending(&mut c, 0, H3_REQUEST_CANCELLED, &mut out);
    assert!(out.is_empty());
    assert_eq!(c.send_response(0, &resp(200, &[], ""), &mut out), Err(()));
    assert!(out.is_empty());
}

#[test]
fn stream_resets() {
    // A critical stream reset closes the connection; the error code doesn't matter.
    let mut c = ready(&[]);
    let mut out = Vec::new();
    reset(&mut c, 2, 0x1234, &mut out);
    assert_eq!(out.len(), 1);
    assert!(is_close(&out[0], H3_CLOSED_CRITICAL_STREAM));
    // The encoder and decoder streams are critical too.
    for ty in [0x02u8, 0x03] {
        let mut c = ready(&[]);
        let mut out = Vec::new();
        data(&mut c, 6, &[ty], false, &mut out);
        assert!(out.is_empty());
        reset(&mut c, 6, 0, &mut out);
        assert_eq!(out.len(), 1);
        assert!(is_close(&out[0], H3_CLOSED_CRITICAL_STREAM));
    }
    // An unknown-type uni stream reset is silent.
    let mut c = ready(&[]);
    let mut out = Vec::new();
    data(&mut c, 6, &[0x21], false, &mut out);
    reset(&mut c, 6, 0, &mut out);
    assert!(out.is_empty());
    // A request stream reset mid-request: our sending part is reset with H3_REQUEST_INCOMPLETE.
    let mut c = ready(&[]);
    let mut out = Vec::new();
    data(&mut c, 0, &get("/"), false, &mut out);
    let mut out = Vec::new();
    reset(&mut c, 0, H3_REQUEST_CANCELLED, &mut out);
    assert_eq!(out.len(), 1);
    assert!(is_reset(&out[0], 0, H3_REQUEST_INCOMPLETE));
    let mut out = Vec::new();
    assert_eq!(c.send_response(0, &resp(200, &[], ""), &mut out), Err(()));
    // After the request ended, unanswered: H3_REQUEST_CANCELLED.
    data(&mut c, 4, &get("/"), true, &mut out);
    let mut out = Vec::new();
    reset(&mut c, 4, 0, &mut out);
    assert_eq!(out.len(), 1);
    assert!(is_reset(&out[0], 4, H3_REQUEST_CANCELLED));
    // Already answered: nothing to reset.
    let mut out = Vec::new();
    data(&mut c, 8, &get("/"), false, &mut out);
    assert_eq!(c.send_response(8, &resp(200, &[], ""), &mut out), Ok(()));
    let mut out = Vec::new();
    reset(&mut c, 8, 0, &mut out);
    assert!(out.is_empty());
}

#[test]
fn critical_stream_fin() {
    // The control stream (2, already open), then a new encoder or decoder stream (6).
    for (id, b) in [(2u64, vec![]), (6, vec![0x02u8]), (6, vec![0x03])] {
        let mut c = ready(&[]);
        let mut out = Vec::new();
        data(&mut c, id, &b, true, &mut out);
        assert_eq!(out.len(), 1);
        assert!(is_close(&out[0], H3_CLOSED_CRITICAL_STREAM));
    }
}

#[test]
fn only_open_directions_aborted() {
    // Rejected with the request complete: no STOP_SENDING.
    let mut c = ready(&[]);
    let mut out = Vec::new();
    data(&mut c, 0, &get("/"), true, &mut out);
    c.shutdown(&mut out);
    let mut out = Vec::new();
    data(&mut c, 4, &get("/"), true, &mut out);
    assert_eq!(out.len(), 1);
    assert!(is_reset(&out[0], 4, H3_REQUEST_REJECTED));
    // Answered early, then the rest of the request is malformed: the sent response is not reset.
    let mut c = ready(&[]);
    let mut out = Vec::new();
    data(&mut c, 0, &get("/"), false, &mut out);
    assert_eq!(c.send_response(0, &resp(200, &[], ""), &mut out), Ok(()));
    let mut out = Vec::new();
    data(&mut c, 0, &headers(&[fl(":path", "/")]), false, &mut out);
    assert_eq!(out.len(), 1);
    assert!(is_stop(&out[0], 0, H3_MESSAGE_ERROR));
}

fn head_req() -> Vec<u8> {
    headers(&[
        fl(":method", "HEAD"),
        fl(":scheme", "https"),
        fl(":authority", "example.com"),
        fl(":path", "/"),
    ])
}

/// RFC 9110 §8.6, §9.3.2, §15.3.5, §15.4.5.
#[test]
fn head_and_bodiless_statuses() {
    let cases: [(Vec<u8>, Response, bool); 6] = [
        // HEAD: the GET's content-length, no content.
        (head_req(), resp(200, &[("content-length", "5")], ""), true),
        (head_req(), resp(200, &[], "hi"), false),
        // 304: content-length allowed, no content.
        (get("/"), resp(304, &[("content-length", "5")], ""), true),
        // 204: no content-length at all.
        (get("/"), resp(204, &[("content-length", "0")], ""), false),
        // HEAD: the value is free, the syntax is not.
        (head_req(), resp(200, &[("content-length", "x")], ""), false),
        // A GET response still needs content-length equal to the body.
        (get("/"), resp(200, &[("content-length", "5")], ""), false),
    ];
    for (req, r, ok) in cases {
        let mut c = ready(&[]);
        let mut out = Vec::new();
        data(&mut c, 0, &req, true, &mut out);
        let mut out = Vec::new();
        assert_eq!(c.send_response(0, &r, &mut out), if ok { Ok(()) } else { Err(()) });
        assert_eq!(out.len(), if ok { 1 } else { 0 });
    }
}

/// D10: the input path's constant 501 (CONNECT), 421 (a non-http scheme) and 431 (a header section too large) are the bytes `send_response` writes for
/// the same empty response.
#[test]
fn answers_match_send_response() {
    let mut c = ready(&[]);
    let mut out = Vec::new();
    let connect = headers(&[fl(":method", "CONNECT"), fl(":authority", "a:1")]);
    let ftp = headers(&[fl(":method", "GET"), fl(":scheme", "ftp"), fl(":authority", "a"), fl(":path", "/")]);
    data(&mut c, 0, &connect, true, &mut out);
    data(&mut c, 4, &ftp, true, &mut out);
    data(&mut c, 8, &get("/"), true, &mut out);
    data(&mut c, 12, &get("/"), true, &mut out);
    let mut large = Vec::new();
    serialize_frame_header(0x01, 32769, &mut large);
    data(&mut c, 16, &large, false, &mut out);
    data(&mut c, 20, &get("/"), true, &mut out);
    assert!(c.send_response(20, &resp(431, &[], ""), &mut out).is_ok());
    assert!(c.send_response(8, &resp(501, &[], ""), &mut out).is_ok());
    assert!(c.send_response(12, &resp(421, &[], ""), &mut out).is_ok());
    let raw = |id: u64| {
        out.iter()
            .find_map(|o| match o {
                Output::StreamWrite { stream_id, data, fin: true } if *stream_id == id => Some(data.clone()),
                _ => None,
            })
            .unwrap()
    };
    assert_eq!(raw(0), raw(8));
    assert_eq!(raw(4), raw(12));
    assert_eq!(raw(0), [0x01, 0x08, 0x00, 0x00, 0x5F, 0x09, 0x03, b'5', b'0', b'1']);
    assert_eq!(raw(4), [0x01, 0x04, 0x00, 0x00, 0xFF, 0x06]);
    assert_eq!(raw(16), raw(20));
    assert_eq!(raw(16), [0x01, 0x08, 0x00, 0x00, 0x5F, 0x09, 0x03, b'4', b'3', b'1']);
}

/// Review Focus 6 (the stream table on `byteq::avl`): a FIN for an ID whose entry is gone. A request that ended and was
/// answered is forgotten; a later FIN on its ID is a new stream holding no request, reset with H3_REQUEST_INCOMPLETE,
/// and forgotten in turn, while the other streams' entries are untouched.
#[test]
fn table_fin_after_entry_gone() {
    let mut c = ready(&[]);
    let mut out = Vec::new();
    data(&mut c, 4, &get("/a"), false, &mut out);
    data(&mut c, 0, &get("/"), true, &mut out);
    assert_eq!(c.send_response(0, &resp(200, &[], ""), &mut out), Ok(()));
    let mut out = Vec::new();
    data(&mut c, 0, &[], true, &mut out);
    assert_eq!(out.len(), 1);
    assert!(is_reset(&out[0], 0, H3_REQUEST_INCOMPLETE));
    let mut out = Vec::new();
    assert_eq!(c.send_response(0, &resp(200, &[], ""), &mut out), Err(()));
    assert!(out.is_empty());
    data(&mut c, 4, &[], true, &mut out);
    assert_eq!(summary(&out), ["end 4 0"]);
    assert_eq!(c.send_response(4, &resp(200, &[], ""), &mut out), Ok(()));
}

/// Review Focus 6: a reset (and a STOP_SENDING) for an unknown ID outputs nothing and leaves the tables as they were:
/// the tracked streams still answer, and the reset ID is still new.
#[test]
fn table_reset_unknown() {
    let mut c = ready(&[]);
    let mut out = Vec::new();
    data(&mut c, 0, &get("/"), true, &mut out);
    data(&mut c, 6, &[0x21], false, &mut out);
    let mut out = Vec::new();
    reset(&mut c, 8, 0, &mut out);
    reset(&mut c, 10, 0, &mut out);
    stop_sending(&mut c, 12, 0, &mut out);
    assert!(out.is_empty());
    data(&mut c, 8, &get("/b"), true, &mut out);
    assert_eq!(summary(&out), ["req 8 [71, 69, 84]", "end 8 0"]);
    assert_eq!(c.send_response(0, &resp(200, &[], ""), &mut out), Ok(()));
    assert_eq!(c.send_response(8, &resp(200, &[], ""), &mut out), Ok(()));
    let mut out = Vec::new();
    reset(&mut c, 6, 0, &mut out);
    assert!(out.is_empty());
}

/// Review Focus 6: 100 entries updated in reverse ID order (each update a take and a put in the tree), then ended and
/// answered in reverse order (each answer drops its entry): every call reaches its own stream's entry.
#[test]
fn table_reverse_updates() {
    let n = 100u64;
    let mut c = ready(&[]);
    for i in 0..n {
        let mut out = Vec::new();
        data(&mut c, 4 * i, &get("/"), false, &mut out);
        assert_eq!(summary(&out), [format!("req {} [71, 69, 84]", 4 * i)]);
    }
    for i in (0..n).rev() {
        let mut out = Vec::new();
        data(&mut c, 4 * i, &frame(0x00, &[b'0' + (i % 10) as u8]), false, &mut out);
        assert_eq!(summary(&out), [format!("body {} {}", 4 * i, i % 10)]);
    }
    for i in (0..n).rev() {
        let mut out = Vec::new();
        data(&mut c, 4 * i, &[], true, &mut out);
        assert_eq!(summary(&out), [format!("end {} 0", 4 * i)]);
        assert_eq!(c.send_response(4 * i, &resp(200, &[], ""), &mut out), Ok(()));
        assert_eq!(c.send_response(4 * i, &resp(200, &[], ""), &mut out), Err(()));
    }
    for i in 0..n {
        let mut out = Vec::new();
        reset(&mut c, 4 * i, 0, &mut out);
        assert!(out.is_empty());
    }
}

/// The budgeted `parse_frame_payload`, with a fresh budget.
fn parse_frame_payload(ty: u64, p: &[u8]) -> (Result<h3::frame::Frame, u64>, ()) {
    (h3::frame::parse_frame_payload_b(ty, p, vstd::prelude::Tracked::assume_new()), ())
}

/// The budgeted `decode_field_section`, with a fresh budget.
fn decode_field_section(b: &[u8]) -> (Result<Vec<h3::qpack::field_section::FieldLine>, u64>, ()) {
    let r = h3::qpack::field_section::decode_field_section_bounded_b(b, u64::MAX, vstd::prelude::Tracked::assume_new());
    (r.map_err(|e| match e {
        h3::qpack::field_section::BoundedError::Qpack(c) => c,
        h3::qpack::field_section::BoundedError::OverBudget => panic!("no budget to exceed"),
    }), ())
}

//! Sanity check (rule 10: no claim) that the payload-free request machine `ReqStream<HdrDec>` reports what the 9b5
//! machine `RequestStream` reports, on whole and byte-by-byte deliveries. Budgets are `Tracked::assume_new()`.
use byteq::capvec::CapVec;
use h3::codes::*;
use h3::frame::serialize_frame_header;
use h3::head_dec::HdrDec;
use h3::message::RequestHead;
use h3::qpack::field_section::{encode_field_section, FieldLine};
use h3::req_steps::ReqOut;
use h3::req_stream::ReqStream;
use h3::request::*;
use vstd::prelude::Tracked;

fn drain<T: byteq::capvec::Elem>(mut v: CapVec<T>) -> Vec<T> {
    let mut r = Vec::with_capacity(v.len());
    while let Some(x) = v.pop() {
        r.push(x);
    }
    r.reverse();
    r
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

fn req(method: &str, extra: &[(&str, &str)]) -> Vec<u8> {
    let mut f = vec![fl(":method", method), fl(":scheme", "https"), fl(":authority", "example.com"), fl(":path", "/")];
    f.extend(extra.iter().map(|(n, v)| fl(n, v)));
    headers(&f)
}

#[derive(Debug, PartialEq)]
enum Ev {
    Head(Vec<u8>, usize),
    Body(Vec<u8>),
    Trailers(usize),
    End,
}

fn push_body(out: &mut Vec<Ev>, b: Vec<u8>) {
    assert!(!b.is_empty(), "empty Body chunk");
    if let Some(Ev::Body(prev)) = out.last_mut() {
        prev.extend_from_slice(&b);
    } else {
        out.push(Ev::Body(b));
    }
}

fn old_run(chunks: &[&[u8]], fin: bool) -> (Result<(), ReqError>, Vec<Ev>) {
    let mut s = RequestStream::new();
    let mut out = Vec::new();
    for (i, c) in chunks.iter().enumerate() {
        let last = i + 1 == chunks.len();
        let mut e = CapVec::new(MAX_REQ_EVENTS);
        let r = s.on_data_b(c, fin && last, &mut e, Tracked::assume_new());
        for ev in drain(e) {
            match ev {
                ReqEvent::Head(RequestHead::Request(r)) => out.push(Ev::Head(r.method, r.headers.len())),
                ReqEvent::Head(RequestHead::Connect { .. }) => out.push(Ev::Head(b"CONNECT".to_vec(), 0)),
                ReqEvent::Body(b) => push_body(&mut out, b),
                ReqEvent::Trailers(t) => out.push(Ev::Trailers(t.len())),
                ReqEvent::End => out.push(Ev::End),
            }
        }
        if r.is_err() || last {
            return (r, out);
        }
    }
    unreachable!()
}

fn new_events(o: ReqOut, out: &mut Vec<Ev>) {
    if let Some(h) = o.head {
        if h.is_connect() {
            out.push(Ev::Head(b"CONNECT".to_vec(), 0));
        } else {
            let s = h.section();
            let m = h.method_line();
            let v: Vec<u8> = (0..s.value_len(m)).map(|k| s.value_byte(m, k)).collect();
            out.push(Ev::Head(v, h.header_count()));
        }
    }
    if let Some(b) = o.body {
        push_body(out, b.as_slice().to_vec());
    }
    if let Some(t) = o.trailers {
        out.push(Ev::Trailers(t.len()));
    }
    if o.end {
        out.push(Ev::End);
    }
}

fn new_run(chunks: &[&[u8]], fin: bool) -> (Result<(), ReqError>, Vec<Ev>) {
    let mut s: ReqStream<HdrDec> = ReqStream::new();
    let mut out = Vec::new();
    for (i, c) in chunks.iter().enumerate() {
        let last = i + 1 == chunks.len();
        let (o, r) = s.on_data_b(c, fin && last, Tracked::assume_new());
        new_events(o, &mut out);
        if r.is_err() || last {
            return (r, out);
        }
    }
    unreachable!()
}

fn agree(bytes: &[u8], fin: bool) {
    let whole = [bytes];
    assert_eq!(new_run(&whole, fin), old_run(&whole, fin), "whole: {bytes:?}");
    let mut parts: Vec<&[u8]> = bytes.chunks(1).collect();
    parts.push(&[]);
    assert_eq!(new_run(&parts, fin), old_run(&parts, fin), "bytewise: {bytes:?}");
}

#[test]
fn agrees_with_request_stream() {
    let post = [req("POST", &[("content-length", "5")]), frame(0x00, b"he"), frame(0x00, b"llo")].concat();
    let cookies = req("GET", &[("cookie", "a=1"), ("accept", "*/*"), ("cookie", "b=2")]);
    let trailers = [req("POST", &[]), frame(0x00, b"x"), headers(&[fl("x-t", "1")])].concat();
    let trailer_cookies =
        [req("POST", &[]), headers(&[fl("cookie", "a=1"), fl("x-t", "1"), fl("cookie", "b=2")])].concat();
    let unknown = [frame(0x21, b"zzz"), req("GET", &[]), frame(0x21, b"")].concat();
    let short = [req("POST", &[("content-length", "5")]), frame(0x00, b"hell")].concat();
    let over = [req("POST", &[("content-length", "1")]), frame(0x00, b"hello")].concat();
    let data_first = frame(0x00, b"x");
    let bad_head = headers(&[fl(":method", "GET")]);
    let empty_headers = frame(0x01, b"");
    let after_trailers = [trailers.clone(), frame(0x00, b"y")].concat();
    let settings = [req("GET", &[]), frame(0x04, b"")].concat();
    let connect = headers(&[fl(":method", "CONNECT"), fl(":authority", "example.com:443")]);
    for b in [
        req("GET", &[]),
        post,
        cookies,
        trailers,
        trailer_cookies,
        unknown,
        short,
        over,
        data_first,
        bad_head,
        empty_headers,
        after_trailers,
        settings,
        connect,
    ] {
        agree(&b, true);
        agree(&b, false);
        agree(&b[..b.len() - 1], true);
    }
    assert_eq!(new_run(&[&[]], true).0, Err(ReqError::Stream(H3_REQUEST_INCOMPLETE)));
}

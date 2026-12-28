//! h3 connection sanity tests (rule 10). CUTOVER: the `LegacyH3Conn` tests went with it; `H3Conn` carries its
//! behaviour as proved relations (h3/src/conn).
use h3::codes::*;
use h3::frame::{parse_frame_header, parse_frame_payload, serialize_frame_header, Frame, FrameHeader};
use h3::message::Response;
use h3::qpack::field_section::{decode_field_section, encode_field_section, FieldLine};
use byteq::capvec::CapVec;

/// The filled prefix, in order (a slot-type `CapVec` has no `into_vec`).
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

/// `H3Api` on `H3Conn` (sanity, rule 10): a POST with a body and trailers comes out as its head, its body as it
/// arrives, then its end with the trailer section; the response is accepted once; a reset forgets the stream.
#[test]
fn h3api_request_lifecycle() {
    use h3::api::H3Api;
    use h3::conn::{H3Conn, Output as NewOutput};
    use vstd::prelude::Tracked;
    fn kinds(o: CapVec<NewOutput>) -> Vec<String> {
        drain(o)
            .into_iter()
            .map(|w| match w {
                NewOutput::StreamWrite { stream_id, .. } => format!("write {stream_id}"),
                NewOutput::ResetStream { stream_id, code } => format!("reset {stream_id} {code}"),
                NewOutput::StopSending { stream_id, code } => format!("stop {stream_id} {code}"),
                NewOutput::CloseConnection { code } => format!("close {code}"),
                NewOutput::Request { stream_id, .. } => format!("req {stream_id}"),
                NewOutput::RequestBody { stream_id, data } => {
                    format!("body {stream_id} {}", String::from_utf8(drain(data)).unwrap())
                }
                NewOutput::RequestEnd { stream_id, .. } => format!("end {stream_id}"),
            })
            .collect()
    }
    let mut c = <H3Conn as H3Api>::new(Tracked::assume_new());
    assert_eq!(kinds(c.start(Tracked::assume_new())), vec!["write 3"]);
    assert!(kinds(c.on_stream_data(2, &client_control(&[]), false, Tracked::assume_new())).is_empty());
    let head = headers(&[fl(":method", "POST"), fl(":scheme", "https"), fl(":authority", "example.com"), fl(":path", "/")]);
    assert_eq!(kinds(c.on_stream_data(0, &head, false, Tracked::assume_new())), vec!["req 0"]);
    let mut rest = frame(0x00, b"hi");
    rest.extend(headers(&[fl("x-t", "1")]));
    assert_eq!(kinds(c.on_stream_data(0, &rest, false, Tracked::assume_new())), vec!["body 0 hi"]);
    assert_eq!(kinds(c.on_stream_data(0, &[], true, Tracked::assume_new())), vec!["end 0"]);
    let r = resp(200, &[("content-type", "text/plain")], "ok");
    let (res, o) = c.send_response(0, &r, true, Tracked::assume_new());
    assert_eq!((res, kinds(o)), (Ok(()), vec!["write 0".to_string()]));
    assert_eq!(c.send_response(0, &r, true, Tracked::assume_new()).0, Err(()));
    assert_eq!(kinds(c.on_stream_data(4, &get("/a"), false, Tracked::assume_new())), vec!["req 4"]);
    assert_eq!(kinds(c.on_stream_reset(4, 0, false, Tracked::assume_new())), vec![format!("reset 4 {H3_REQUEST_INCOMPLETE}")]);
    assert_eq!(c.send_response(4, &r, true, Tracked::assume_new()).0, Err(()));
    assert_eq!(kinds(c.on_stop_sending(3, 0, Tracked::assume_new())), vec![format!("close {H3_CLOSED_CRITICAL_STREAM}")]);
}

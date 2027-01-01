//! The deleted h3_server.rs tests (the HTTP/3 adapter over `Connection`), ported to the verified `H3ServerG` through
//! `H3ServerApi`. `H3Server` below is a test-only adapter over `H3ServerG<Connection, H3Conn>`; the budget is erased.
#![allow(dead_code, non_snake_case)]
#[path = "common/work.rs"]
mod work;
use h3::conn::Output;
use h3::conn::H3Conn;
use h3::api::H3Api;
use byteq::capvec::CapVec;
use quic::h3s_event::AppEvent;
use quic::h3_server_api::{H3ServerApi, SendError};
use quic::h3s_glue::{H3ServerG, PendQ};
use vstd::prelude::{Ghost, Tracked};
use h3::frame::{parse_frame_header, serialize_frame_header, FrameHeader};
use h3::message::Response;
use h3::qpack::field_section::{decode_field_section, encode_field_section, FieldLine};
use quic::ack::AckFrame;
use quic::conn::*;
use quic::datagram::*;
use quic::frame::Frame;
use quic::lifecycle::Phase;
use quic::payload::PacketKind;
use quic::tp::*;

fn rnd(n: u8) -> [u8; 129] {
    let mut r = [0u8; 129];
    for (j, b) in r.iter_mut().enumerate() {
        *b = n.wrapping_add(j as u8);
    }
    r
}

const S1: [u8; 8] = [0x83, 0x94, 0xc8, 0xf0, 0x3e, 0x51, 0x57, 0x08];
const C1: [u8; 8] = [0xc1; 8];
const L0: [u8; 8] = [1, 2, 3, 4, 5, 6, 7, 8];

fn D(x: u8) -> [u8; 8] {
    [x; 8]
}

fn A(l: u64, d: u64, f: u64, r: Vec<(u64, u64)>) -> AckFrame {
    AckFrame { largest: l, delay: d, first_range: f, ranges: r.into(), ecn: None }
}

fn CC(app: bool, c: u64, r: &[u8]) -> Frame {
    Frame::ConnectionClose { app, error_code: c, frame_type: 0, reason: r.to_vec() }
}

fn ltp() -> TransportParams {
    let mut t = default_transport_params();
    t.max_idle_timeout = 30000;
    t.initial_max_data = 1000;
    t.initial_max_stream_data_bidi_remote = 100;
    t.initial_max_stream_data_uni = 100;
    t.initial_max_streams_bidi = 10;
    t.initial_max_streams_uni = 3;
    t.active_connection_id_limit = 2;
    t.disable_active_migration = true;
    t
}

fn ptp() -> TransportParams {
    let mut t = default_transport_params();
    t.initial_source_connection_id = Some(C1.to_vec());
    t.initial_max_data = 1000;
    t.initial_max_stream_data_bidi_local = 100;
    t.initial_max_stream_data_uni = 100;
    t.initial_max_streams_uni = 3;
    t.active_connection_id_limit = 4;
    t
}

fn pkt(kind: PacketKind, dcid: &[u8], scid: &[u8], pn: u64, frames: Vec<Frame>) -> PlainPacket {
    PlainPacket { kind, dcid: dcid.to_vec(), scid: scid.to_vec(), token: vec![], pn, frames }
}

fn ini(pn: u64, f: Vec<Frame>) -> PlainPacket {
    pkt(PacketKind::Initial, &S1, &C1, pn, f)
}

fn ini2(pn: u64, f: Vec<Frame>) -> PlainPacket {
    pkt(PacketKind::Initial, &L0, &C1, pn, f)
}

fn hs(pn: u64, f: Vec<Frame>) -> PlainPacket {
    pkt(PacketKind::Handshake, &L0, &C1, pn, f)
}

fn one(pn: u64, f: Vec<Frame>) -> PlainPacket {
    pkt(PacketKind::OneRtt, &L0, &[], pn, f)
}

fn one_on(pn: u64, dcid: &[u8], f: Vec<Frame>) -> PlainPacket {
    pkt(PacketKind::OneRtt, dcid, &[], pn, f)
}

fn first_frames() -> Vec<Frame> {
    vec![Frame::Crypto { offset: 0, data: vec![1; 100] }]
}

fn conn() -> Connection {
    conn_of(ltp())
}

fn conn_of(l: TransportParams) -> Connection {
    let mut c = Connection::accept_b(&ini(2, first_frames()), 1200, 0, 0, &rnd(1), &l, Tracked::assume_new()).unwrap();
    c.on_datagram_b(0, 1200, vec![ini(2, first_frames())], None, 0, &rnd(1), true, Tracked::assume_new());
    c
}

fn established_with(p: TransportParams) -> Connection {
    established_of(ltp(), p)
}

fn established_of(l: TransportParams, p: TransportParams) -> Connection {
    let mut c = conn_of(l);
    c.on_datagram_b(0, 1200, vec![hs(0, vec![Frame::Ping])], None, 10, &rnd(9), true, Tracked::assume_new());
    c.on_peer_params(&p, 10);
    c.on_handshake_complete_b(b"h3", 10, &rnd(2), Tracked::assume_new());
    c
}

fn established_rx() -> Connection {
    established_with(ptp())
}

/// Polls until None; a frame left due forever fails here rather than hanging the suite.
fn drain(c: &mut Connection, now: u64) -> Vec<OutDatagram> {
    let mut v = Vec::new();
    while let Some(d) = c.poll_transmit_b(now, Tracked::assume_new()) {
        v.push(d);
        assert!(v.len() <= 1024, "poll_transmit never returned None");
    }
    v
}

fn established_tx_with(p: TransportParams) -> Connection {
    let mut c = established_with(p);
    drain(&mut c, 10);
    c
}

fn established() -> Connection {
    established_tx_with(ptp())
}


/// The ACK frame for these distinct packet numbers.
fn ack_of(pns: &[u64]) -> AckFrame {
    let mut s = pns.to_vec();
    s.sort_unstable();
    s.reverse();
    let mut ranges = Vec::new();
    let largest = s[0];
    let mut low = s[0];
    let mut first = None;
    let mut top = s[0];
    let mut pending_gap = 0;
    for &p in &s[1..] {
        if p + 1 == low {
            low = p;
            continue;
        }
        match first {
            None => first = Some(top - low),
            Some(_) => ranges.push((pending_gap, top - low)),
        }
        pending_gap = low - p - 2;
        top = p;
        low = p;
    }
    match first {
        None => first = Some(top - low),
        Some(_) => ranges.push((pending_gap, top - low)),
    }
    AckFrame { largest, delay: 0, first_range: first.unwrap(), ranges: ranges.into(), ecn: None }
}

fn stream(id: u64, off: u64, d: &[u8], fin: bool) -> Frame {
    Frame::Stream { stream_id: id, offset: off, data: d.to_vec(), fin }
}

fn fl(n: &[u8], v: &[u8]) -> FieldLine {
    FieldLine { name: n.to_vec(), value: v.to_vec() }
}

/// A HEADERS frame of these fields.
fn headers(f: &[FieldLine]) -> Vec<u8> {
    let mut b = Vec::new();
    encode_field_section(f, &mut b);
    let mut out = Vec::new();
    serialize_frame_header(0x01, b.len() as u64, &mut out);
    out.extend_from_slice(&b);
    out
}

fn get() -> Vec<u8> {
    headers(&[fl(b":method", b"GET"), fl(b":scheme", b"https"), fl(b":authority", b"example.com"), fl(b":path", b"/")])
}

/// A CONNECT, which h3 answers 501 by itself.
fn connect() -> Vec<u8> {
    headers(&[fl(b":method", b"CONNECT"), fl(b":authority", b"example.com:443")])
}

fn resp(body: &[u8]) -> Response {
    Response { status: 200, headers: vec![], body: body.to_vec() }
}

fn est_with(p: TransportParams) -> H3Server {
    est_of(ltp(), p)
}

fn est_of(l: TransportParams, p: TransportParams) -> H3Server {
    let mut s = H3Server::new(established_of(l, p));
    let mut app = Vec::new();
    s.pump(&mut app);
    assert!(app.is_empty());
    s
}

fn est() -> H3Server {
    est_with(ptp())
}

fn big_ptp() -> TransportParams {
    let mut p = ptp();
    p.initial_max_data = 1 << 30;
    p.initial_max_stream_data_bidi_local = 1 << 30;
    p
}

fn dgram(s: &mut H3Server, pn: u64, f: Vec<Frame>, now: u64, app: &mut Vec<AppEvent>) {
    s.on_datagram(0, 300, vec![one(pn, f)], None, now, &rnd(pn as u8), app);
}

fn poll_all(s: &mut H3Server, now: u64) -> Vec<OutDatagram> {
    let mut v = Vec::new();
    while let Some(d) = H3ServerApi::transmit(&mut s.0, now, Tracked::assume_new()) {
        v.push(d);
        assert!(v.len() <= 1024, "transmit never returned None");
    }
    v
}

fn polled_frames(v: &[OutDatagram]) -> Vec<&Frame> {
    v.iter().flat_map(|d| d.packets.iter()).flat_map(|p| p.frames.iter()).collect()
}

fn any_frame(v: &[OutDatagram], f: &Frame) -> bool {
    polled_frames(v).iter().any(|g| *g == f)
}

fn stream3(v: &[OutDatagram]) -> bool {
    polled_frames(v).iter().any(|g| matches!(g, Frame::Stream { stream_id: 3, .. }))
}

fn one_rtt_pns(v: &[OutDatagram]) -> Vec<u64> {
    v.iter().flat_map(|d| d.packets.iter()).filter(|p| p.kind == PacketKind::OneRtt).map(|p| p.pn).collect()
}

/// Copies every polled `Stream{id, ..}` payload into `buf` by offset, and returns whether a FIN was seen.
fn collect(v: &[OutDatagram], id: u64, buf: &mut Vec<u8>) -> bool {
    let mut fin_seen = false;
    for f in polled_frames(v) {
        if let Frame::Stream { stream_id, offset, data, fin } = f {
            if *stream_id == id {
                let end = *offset as usize + data.len();
                if buf.len() < end {
                    buf.resize(end, 0);
                }
                buf[*offset as usize..end].copy_from_slice(data);
                fin_seen |= *fin;
            }
        }
    }
    fin_seen
}

/// A server with a GET answered by 3 MiB, most of it deferred. The next peer PN is 1.
fn deferred() -> H3Server {
    let mut s = est_with(big_ptp());
    let mut app = Vec::new();
    dgram(&mut s, 0, vec![stream(0, 0, &get(), true)], 40, &mut app);
    assert_eq!(app.len(), 1);
    assert!(matches!(s.next_request(), Some((0, _))));
    let body = vec![0x5a; 3 << 20];
    let r = Response { status: 200, headers: vec![], body };
    assert_eq!(s.send_response(0, &r, &mut app), Ok(()));
    assert!(!s.can_send());
    s
}

/// Stop at the first `Busy`: while stream 0's response waits for send room no request is next, a `send_response` to
/// either held request is refused `Busy` and moves nothing, and once it drained the held requests come in stream order.
#[test]
fn busy_keeps_later_requests_in_order() {
    let mut s = est_with(big_ptp());
    let mut app = Vec::new();
    let reqs = vec![stream(8, 0, &get(), true), stream(4, 0, &get(), true), stream(0, 0, &get(), true)];
    dgram(&mut s, 0, reqs, 40, &mut app);
    assert!(matches!(s.next_request(), Some((0, _))));
    // One flush hands over at most `B_PUMP` bytes, so about half of this waits.
    let r = Response { status: 200, headers: vec![], body: vec![0x5a; 2 * B_PUMP as usize] };
    assert_eq!(s.send_response(0, &r, &mut app), Ok(()));
    assert!(!s.can_send());
    let held = s.pending_bytes();
    assert!(held > 0);
    for id in [4, 8] {
        assert!(s.next_request().is_none());
        assert_eq!(s.send_response(id, &resp(b"x"), &mut app), Err(SendError::Busy));
        assert_eq!(s.pending_bytes(), held);
    }
    // Rounds of poll and ack; each held request is answered as soon as it is next.
    let (mut all, mut answered) = (Vec::new(), Vec::new());
    for round in 0..20 {
        let now = 50 + round * 100;
        if let Some((id, _)) = s.next_request() {
            assert!(s.can_send());
            if answered.is_empty() {
                assert!(!polled_frames(&all).iter().any(|g| matches!(g, Frame::Stream { stream_id: 4 | 8, .. })));
            }
            assert_eq!(s.send_response(id, &resp(b"x"), &mut app), Ok(()));
            answered.push(id);
        }
        let v = poll_all(&mut s, now);
        let pns = one_rtt_pns(&v);
        all.extend(v);
        if !pns.is_empty() {
            dgram(&mut s, 1 + round, vec![Frame::Ack(ack_of(&pns))], now, &mut app);
        }
        // Acknowledged records leave the window in the connection's own steps.
        while quic::api::conn::ConnApi::has_backlog(s.conn(), Tracked::assume_new()) {
            own_step(&mut s, now, &mut app);
        }
    }
    assert_eq!(answered, [4, 8]);
    for id in [0, 4, 8] {
        assert!(collect(&all, id, &mut Vec::new()), "no FIN on stream {id}");
    }
}

/// Rounds of poll, ack everything, until nothing is deferred; every polled datagram goes to `all`.
fn drain_deferred(s: &mut H3Server, mut pn: u64, all: &mut Vec<OutDatagram>) -> u64 {
    let mut app = Vec::new();
    let mut rounds = 0;
    while !s.can_send() {
        rounds += 1;
        assert!(rounds <= 200, "deferred response did not drain");
        let v = poll_all(s, 50 + rounds * 100);
        let pns = one_rtt_pns(&v);
        all.extend(v);
        assert!(!pns.is_empty());
        dgram(s, pn, vec![Frame::Ack(ack_of(&pns))], 50 + rounds * 100, &mut app);
        pn += 1;
        assert_eq!(s.conn().phase(), Phase::Open);
    }
    pn
}

/// Rounds of poll, ack everything, until nothing more is polled: the send buffer's last bytes.
fn drain_buffered(s: &mut H3Server, mut pn: u64, all: &mut Vec<OutDatagram>) {
    let mut app = Vec::new();
    for round in 0..200 {
        let v = poll_all(s, 400 + round);
        let pns = one_rtt_pns(&v);
        all.extend(v);
        if pns.is_empty() {
            return;
        }
        dgram(s, pn, vec![Frame::Ack(ack_of(&pns))], 400 + round, &mut app);
        pn += 1;
    }
    panic!("the send buffer did not drain");
}

fn val(s: &h3::qpack::section::Section, i: usize) -> Vec<u8> {
    let mut v = Vec::new();
    while v.len() < s.value_len(i) {
        v.extend_from_slice(s.value_piece(i, v.len()));
    }
    v
}

fn drain_ev(mut v: CapVec<AppEvent>, app: &mut Vec<AppEvent>) {
    let mut r = Vec::new();
    while let Some(x) = v.pop() {
        r.push(x);
    }
    r.reverse();
    app.extend(r);
}

/// `H3Server::new(conn)`: the glue around an existing connection, nothing started.
/// `tail`: the body bytes of a response the application still feeds (`send_body`; a whole response over the piece cap
/// is `Rejected`), as `(stream, bytes, taken)`.
pub struct H3Server(H3ServerG<Connection, H3Conn>, Option<(u64, Vec<u8>, usize)>);

impl H3Server {
    fn new(conn: Connection) -> H3Server {
        H3Server(H3ServerG {
            conn,
            h3: <H3Conn as H3Api>::new(Tracked::assume_new()),
            started: false,
            h3_closed: false,
            goaways: 0,
            pend: PendQ::new(Tracked::assume_new()),
            es: Ghost::assume_new(),
            heard: Ghost::assume_new(),
            emitted: Ghost::assume_new(),
            written: Ghost::assume_new(),
            held: None,
            turned: Ghost::assume_new(),
        }, None)
    }
    fn conn(&self) -> &Connection {
        &self.0.conn
    }
    fn conn_mut(&mut self) -> &mut Connection {
        &mut self.0.conn
    }
    fn pending_bytes(&self) -> usize {
        self.0.pend.bytes()
    }
    fn can_send(&self) -> bool {
        self.1.is_none() && self.0.can_send()
    }
    fn next_request(&self) -> Option<(u64, &h3::head::SecRequest)> {
        H3ServerApi::next_request(&self.0, Tracked::assume_new())
    }
    fn pump(&mut self, app: &mut Vec<AppEvent>) {
        drain_ev(H3ServerApi::pump(&mut self.0, Tracked::assume_new()), app);
    }
    fn shutdown(&mut self, app: &mut Vec<AppEvent>) {
        drain_ev(H3ServerApi::shutdown(&mut self.0, Tracked::assume_new()), app);
    }
    fn on_timeout(&mut self, now: u64, rand: &[u8; RAND_LEN], app: &mut Vec<AppEvent>) {
        drain_ev(H3ServerApi::on_timeout(&mut self.0, now, rand, Tracked::assume_new()), app);
    }
    fn on_datagram(
        &mut self,
        path: PathId,
        len: usize,
        packets: Vec<PlainPacket>,
        error: Option<(u64, PlainPacket)>,
        now: u64,
        rand: &[u8; RAND_LEN],
        app: &mut Vec<AppEvent>,
    ) {
        drain_ev(H3ServerApi::on_datagram(&mut self.0, path, len, packets, error, now, rand, Tracked::assume_new()), app);
        self.feed(app);
    }
    fn send_response(&mut self, id: u64, r: &Response, app: &mut Vec<AppEvent>) -> Result<(), SendError> {
        let big = r.body.len() > 8192;
        let head = Response { status: r.status, headers: r.headers.clone(), body: if big { vec![] } else { r.body.clone() } };
        let (res, ev) = H3ServerApi::send_response(&mut self.0, id, &head, !big, Tracked::assume_new());
        drain_ev(ev, app);
        if big && res.is_ok() {
            self.1 = Some((id, r.body.clone(), 0));
            self.feed(app);
        }
        res
    }
    /// The application's side: more of the pending body, after every input.
    fn feed(&mut self, app: &mut Vec<AppEvent>) {
        while let Some((id, body, off)) = self.1.take() {
            let (res, ev) = H3ServerApi::send_body(&mut self.0, id, &body[off..], true, Tracked::assume_new());
            drain_ev(ev, app);
            match res {
                Ok(n) if off + n == body.len() => return,
                Ok(n) if n > 0 => self.1 = Some((id, body, off + n)),
                _ => {
                    self.1 = Some((id, body, off));
                    return;
                },
            }
        }
    }
}


#[test]
fn min_uni_literal() {
    assert_eq!(h3::limits::MIN_PEER_UNI_STREAMS, 3);
    assert_eq!(quic::stream_id::MAX_OWN_UNI, 3);
    let mut t = ltp();
    t.initial_max_streams_uni = 2;
    assert!(Connection::accept_b(&ini(2, first_frames()), 1200, 0, 0, &rnd(1), &t, Tracked::assume_new()).is_none());
}

#[test]
fn control_stream_opened() {
    let mut s = est();
    let v = poll_all(&mut s, 20);
    let want = stream(3, 0, &[0x00, 0x04, 0x07, 0x06, 0x80, 0x00, 0x80, 0x00, 0x21, 0x00], false);
    assert!(any_frame(&v, &want));
}

#[test]
fn drain_gated_on_started() {
    let mut s = H3Server::new(conn());
    let mut app = Vec::new();
    s.pump(&mut app);
    assert!(app.is_empty());
    assert!(!stream3(&poll_all(&mut s, 5)));
}

#[test]
fn get_end_to_end() {
    let mut s = est();
    poll_all(&mut s, 20);
    let mut app = Vec::new();
    dgram(&mut s, 0, vec![stream(2, 0, &[0x00, 0x04, 0x00], false), stream(0, 0, &get(), true)], 40, &mut app);
    // C34: the request head is held by the glue (`next_request`), not pushed among the events.
    assert_eq!(app.len(), 1);
    match s.next_request() {
        Some((0, head)) => {
            assert_eq!(val(head.section(), head.method_line()), b"GET".to_vec());
            assert_eq!(val(head.section(), head.scheme_line()), b"https".to_vec());
            assert_eq!(val(head.section(), head.authority_line().unwrap()), b"example.com".to_vec());
            assert_eq!(val(head.section(), head.path_line()), b"/".to_vec());
        }
        _ => panic!("expected the request"),
    }
    match &app[0] {
        AppEvent::H3(Output::RequestEnd { stream_id: 0, trailers }) => assert_eq!(trailers.len(), 0),
        _ => panic!("expected the request's end"),
    }
    let r = Response { status: 200, headers: vec![fl(b"content-type", b"text/plain")], body: b"hi".to_vec() };
    assert_eq!(s.send_response(0, &r, &mut app), Ok(()));
    let v = poll_all(&mut s, 41);
    let mut w = Vec::new();
    assert!(collect(&v, 0, &mut w));
    let FrameHeader::Complete { ty: 1, len, hdr_len } = parse_frame_header(&w).0 else { panic!("no HEADERS") };
    let end = hdr_len + len as usize;
    let fields = decode_field_section(&w[hdr_len..end]).0.unwrap();
    assert_eq!(fields.len(), 2);
    assert_eq!((&fields[0].name[..], &fields[0].value[..]), (&b":status"[..], &b"200"[..]));
    assert_eq!((&fields[1].name[..], &fields[1].value[..]), (&b"content-type"[..], &b"text/plain"[..]));
    assert_eq!(&w[end..], &[0x00, 0x02, b'h', b'i']);
}

#[test]
fn stop_sending_forwarded() {
    let mut s = est();
    poll_all(&mut s, 20);
    let mut app = Vec::new();
    dgram(&mut s, 0, vec![Frame::StopSending { stream_id: 3, error_code: 0 }], 40, &mut app);
    assert!(any_frame(&poll_all(&mut s, 41), &CC(true, 0x104, &[])));

    let mut s = est();
    poll_all(&mut s, 20);
    let mut app = Vec::new();
    dgram(&mut s, 0, vec![stream(0, 0, &get(), false)], 40, &mut app);
    dgram(&mut s, 1, vec![Frame::StopSending { stream_id: 0, error_code: 0x10c }], 41, &mut app);
    assert!(matches!(s.send_response(0, &resp(b"x"), &mut app), Err(SendError::Rejected)));
    let v = poll_all(&mut s, 42);
    assert!(any_frame(&v, &Frame::ResetStream { stream_id: 0, error_code: 0x10c, final_size: 0 }));
    assert!(!polled_frames(&v).iter().any(|g| matches!(g, Frame::Stream { stream_id: 0, .. })));
}

/// sc-rejected-response: content in a HEAD response is refused (RFC 9110 §9.3.2) and the glue cancels the request
/// (RFC 9114 §4.1.1): RESET_STREAM with H3_REQUEST_CANCELLED, no response bytes.
#[test]
fn rejected_response_cancels_request() {
    let mut s = est();
    poll_all(&mut s, 20);
    let mut app = Vec::new();
    let head = headers(&[fl(b":method", b"HEAD"), fl(b":scheme", b"https"), fl(b":authority", b"example.com"), fl(b":path", b"/")]);
    dgram(&mut s, 0, vec![stream(0, 0, &head, true)], 40, &mut app);
    assert!(matches!(s.send_response(0, &resp(b"x"), &mut app), Err(SendError::Rejected)));
    let v = poll_all(&mut s, 41);
    assert!(any_frame(&v, &Frame::ResetStream { stream_id: 0, error_code: 0x10c, final_size: 0 }));
    assert!(!polled_frames(&v).iter().any(|g| matches!(g, Frame::Stream { stream_id: 0, .. })));
}

/// The client's SETTINGS allow a header section of 10 bytes (RFC 9114 §4.2.2), and any response's is larger: the request is
/// cancelled, RESET_STREAM with H3_REQUEST_CANCELLED, no response bytes.
#[test]
fn response_over_peer_limit_cancels_request() {
    let mut s = est();
    poll_all(&mut s, 20);
    let mut app = Vec::new();
    dgram(&mut s, 0, vec![stream(2, 0, &[0x00, 0x04, 0x02, 0x06, 0x0a], false)], 40, &mut app);
    dgram(&mut s, 1, vec![stream(0, 0, &get(), true)], 41, &mut app);
    assert!(matches!(s.send_response(0, &resp(b"x"), &mut app), Err(SendError::Rejected)));
    let v = poll_all(&mut s, 42);
    assert!(any_frame(&v, &Frame::ResetStream { stream_id: 0, error_code: 0x10c, final_size: 0 }));
    assert!(!polled_frames(&v).iter().any(|g| matches!(g, Frame::Stream { stream_id: 0, .. })));
}

#[test]
fn reset_forwarded() {
    let mut s = est();
    let g = get();
    let mut app = Vec::new();
    dgram(&mut s, 0, vec![stream(0, 0, &g, false)], 40, &mut app);
    dgram(&mut s, 1, vec![Frame::ResetStream { stream_id: 0, error_code: 0x10c, final_size: g.len() as u64 }], 41, &mut app);
    assert_eq!(app.len(), 1);
    assert!(matches!(&app[0], AppEvent::Aborted(0)));
}

#[test]
fn h3_conn_error_closes() {
    let mut s = est();
    poll_all(&mut s, 20);
    let mut app = Vec::new();
    dgram(&mut s, 0, vec![stream(2, 0, &[0x00, 0x07, 0x01, 0x00], false)], 40, &mut app);
    assert!(any_frame(&poll_all(&mut s, 41), &CC(true, 0x10a, &[])));
}

/// RFC 9114 §6.2.1: the peer resetting its control stream closes the connection.
#[test]
fn peer_control_reset_closes() {
    let mut s = est();
    poll_all(&mut s, 20);
    let mut app = Vec::new();
    dgram(&mut s, 0, vec![stream(2, 0, &[0x00, 0x04, 0x00], false)], 40, &mut app);
    dgram(&mut s, 1, vec![Frame::ResetStream { stream_id: 2, error_code: 0, final_size: 3 }], 41, &mut app);
    assert!(any_frame(&poll_all(&mut s, 42), &CC(true, 0x104, &[])));
}

#[test]
fn peer_uni_too_small() {
    for n in [2, 0] {
        let mut p = ptp();
        p.initial_max_streams_uni = n;
        let mut s = est_with(p);
        let v = poll_all(&mut s, 20);
        assert!(any_frame(&v, &CC(true, 0x101, &[])));
        assert!(!stream3(&v));
    }
}

/// The close leaves events queued by the same datagram; h3 never started, so none may reach it.
#[test]
fn too_small_never_drains() {
    let mut p = ptp();
    p.initial_max_streams_uni = 2;
    let mut c = established_with(p);
    c.on_datagram_b(0, 300, vec![one(0, vec![stream(0, 0, &get(), true)])], None, 40, &rnd(3), true, Tracked::assume_new());
    let mut s = H3Server::new(c);
    let mut app = Vec::new();
    s.pump(&mut app);
    s.pump(&mut app);
    s.on_timeout(41, &rnd(4), &mut app);
    assert!(app.is_empty());
}

/// `shutdown` before the transport can write must not lose SETTINGS, which h3 emits only once.
#[test]
fn shutdown_before_started_keeps_settings() {
    let mut s = H3Server::new(conn());
    let mut app = Vec::new();
    s.shutdown(&mut app);
    assert!(s.can_send());
    s.conn_mut().on_datagram_b(0, 1200, vec![hs(0, vec![Frame::Ping])], None, 10, &rnd(9), true, Tracked::assume_new());
    s.conn_mut().on_peer_params(&ptp(), 10);
    s.conn_mut().on_handshake_complete_b(b"h3", 10, &rnd(2), Tracked::assume_new());
    s.pump(&mut app);
    let want = stream(3, 0, &[0x00, 0x04, 0x07, 0x06, 0x80, 0x00, 0x80, 0x00, 0x21, 0x00], false);
    assert!(any_frame(&poll_all(&mut s, 20), &want));
}

/// Phase 4c Task 2 (preflight C8): the clock reaches `now`.
#[test]
fn h3_on_timeout_now() {
    let mut s = H3Server::new(established());
    let mut app = Vec::new();
    s.on_timeout(50, &rnd(4), &mut app);
    assert!(s.conn().now() >= 50);
}

/// A connection error alone closes (RFC 9000 §17.2, §17.3.1).
#[test]
fn h3_on_datagram_passes_error() {
    let mut s = H3Server::new(established());
    let mut app = Vec::new();
    s.on_datagram(0, 100, vec![], Some((0x0a, one(5, vec![]))), 30, &rnd(3), &mut app);
    assert_eq!(s.conn().phase(), Phase::Closing);
}

/// docs/rca/2026-12-20-sent-size-before-padding.md: a small ack-eliciting Initial goes out in 1200 bytes, and the window
/// and burst room (RFC 9002 §7, §7.7) pay for all 1200, the padding included, with a Handshake packet coalesced or not.
#[test]
fn padded_initial_counts_its_padding() {
    for coalesced in [false, true] {
        let mut c = conn();
        drain(&mut c, 0);
        c.crypto_write_b(PacketKind::Initial, &[7; 20], Tracked::assume_new());
        if coalesced {
            c.crypto_write_b(PacketKind::Handshake, &[8; 20], Tracked::assume_new());
        }
        let before = c.send_room(0, Tracked::assume_new());
        let d = c.poll_transmit_b(0, Tracked::assume_new()).unwrap();
        assert_eq!(d.packets.len(), 1 + coalesced as usize);
        assert!(d.packets[0].padding > 1000);
        assert_eq!(quic::datagram::datagram_len(&d), 1200);
        assert_eq!(before - c.send_room(0, Tracked::assume_new()), 1200);
    }
}

/// One datagram of four PATH_CHALLENGEs draws one 1200-byte datagram with the four PATH_RESPONSEs, counted
/// in its path's flight until acknowledged; once the window is spent, further responses wait.
#[test]
fn path_responses_share_a_counted_datagram() {
    let mut c = established();
    c.on_datagram_b(0, 1200, vec![one(0, vec![Frame::Ack(ack_of(&[0]))])], None, 20, &rnd(3), true, Tracked::assume_new());
    drain(&mut c, 20);
    let room = c.send_room(0, Tracked::assume_new());
    let mut sent = 0;
    for n in 0..20u64 {
        let f = (0..4).map(|x| Frame::PathChallenge(D(4 * n as u8 + x))).collect();
        c.on_datagram_b(0, 62, vec![one(n + 1, f)], None, 30, &rnd(4), true, Tracked::assume_new());
        let before = c.send_room(0, Tracked::assume_new());
        let out: Vec<_> = drain(&mut c, 30).into_iter().filter(|d| {
            d.packets.iter().any(|p| p.frames.iter().any(|f| matches!(f, Frame::PathResponse(_))))
        }).collect();
        if before < 1200 {
            assert!(out.is_empty());
            break;
        }
        assert_eq!(out.len(), 1);
        assert_eq!(datagram_len(&out[0]), 1200);
        assert_eq!(out[0].packets[0].frames.len(), 4);
        assert_eq!(before - c.send_room(0, Tracked::assume_new()), 1200);
        sent += 1200;
    }
    assert!(sent > 0 && sent <= room);
    assert!(c.send_room(0, Tracked::assume_new()) < 1200);
}

// ---- C15 ratio tests (cat-C15-ratio, common/work.rs) of the composed server; the layers' own are in ratio.rs.

/// One datagram of `f` to `s`, then everything `s` sends; the packet numbers to acknowledge. Both are probed if `p`.
fn exchange(w: &mut work::Meter, p: bool, s: &mut H3Server, pn: u64, f: Vec<Frame>, app: &mut Vec<AppEvent>, all: &mut Vec<OutDatagram>) -> Vec<u64> {
    let (now, r, ps) = (50 + pn, rnd(pn as u8), vec![one(pn, f)]);
    w.call(p, || s.on_datagram(0, 300, ps, None, now, &r, app));
    // `pump_backlog`, as the shell runs it: acknowledged records are freed one step at a time.
    let mut steps = 0;
    while w.run(|| quic::api::conn::ConnApi::has_backlog(s.conn(), Tracked::assume_new())) {
        w.call(p, || s.pump(app));
        w.call(p, || H3ServerApi::backlog_step(&mut s.0, now, Tracked::assume_new()));
        steps += 1;
        assert!(steps <= 4096, "the backlog never drained");
    }
    w.call(p, || s.pump(app));
    let mut v = Vec::new();
    while let Some(d) = w.call(p, || H3ServerApi::transmit(&mut s.0, now, Tracked::assume_new())) {
        v.push(d);
        assert!(v.len() <= 1024, "transmit never returned None");
    }
    let pns = one_rtt_pns(&v);
    all.append(&mut v);
    pns
}

/// A request body of n bytes, 16 per datagram, each datagram acknowledging what the last one was answered with.
#[test]
fn ratio_request_body() {
    work::linear("ratio_request_body", 1024, |n, w| {
        let (mut s, mut app, mut all) = (est(), Vec::new(), Vec::new());
        let mut head = get();
        serialize_frame_header(0x00, n as u64, &mut head);
        let mut pns = exchange(w, false, &mut s, 0, vec![stream(0, 0, &head, false)], &mut app, &mut all);
        let (mut got, m) = (0, n / 16);
        for i in 0..m {
            let mut f = vec![stream(0, (head.len() + 16 * i) as u64, &[7; 16], i + 1 == m)];
            if !pns.is_empty() {
                f.push(Frame::Ack(ack_of(&pns)));
            }
            pns = exchange(w, i + 1 == m, &mut s, 1 + i as u64, f, &mut app, &mut all);
            for e in app.drain(..) {
                if let AppEvent::H3(Output::RequestBody { data, .. }) = e {
                    got += data.len();
                }
            }
        }
        assert_eq!(got, n);
    });
}

/// A response body of n bytes, `piece` per `send_body`, handed over as the server takes it; each round's datagrams are
/// acknowledged in the next, those after the last piece probed if `p`. Returns the server's packets once all of it went
/// out, or None if it stops sending first.
fn respond(w: &mut work::Meter, p: bool, n: usize, piece: usize) -> Option<Vec<OutDatagram>> {
    let (mut s, mut app, mut all) = (est_with(big_ptp()), Vec::new(), Vec::new());
    let mut pns = exchange(w, false, &mut s, 0, vec![stream(0, 0, &get(), true)], &mut app, &mut all);
    let head = Response { status: 200, headers: vec![], body: vec![] };
    let (r, _) = w.run(|| H3ServerApi::send_response(&mut s.0, 0, &head, false, Tracked::assume_new()));
    assert!(r.is_ok());
    let (mut off, mut idle) = (0, 0);
    for pn in 1.. {
        while off < n {
            let d = vec![7; piece.min(n - off)];
            let last = off + d.len() == n;
            match w.run(|| H3ServerApi::send_body(&mut s.0, 0, &d, last, Tracked::assume_new())).0 {
                Ok(k) => off += k,
                Err(e) => {
                    assert_eq!(e, SendError::Busy);
                    break;
                },
            }
        }
        let f = if pns.is_empty() { Frame::Ping } else { Frame::Ack(ack_of(&pns)) };
        let before = all.len();
        pns = exchange(w, p && off == n, &mut s, pn, vec![f], &mut app, &mut all);
        if collect(&all, 0, &mut Vec::new()) {
            return Some(all);
        }
        // Everything sent is acknowledged: a round that sends no stream data is owed nothing.
        idle = if polled_frames(&all[before..]).iter().any(|f| matches!(f, Frame::Stream { .. })) { 0 } else { idle + 1 };
        if idle == 10 {
            return None;
        }
    }
    unreachable!()
}

/// 8 KiB at most in all; longer ones are `response_longer_than_one_burst` and `response_of_one_mebibyte`.
#[test]
fn ratio_response_body() {
    work::linear("ratio_response_body", 2048, |n, w| {
        let mut body = Vec::new();
        assert!(collect(&respond(w, true, n, 16).expect("the response stops"), 0, &mut body) && body.len() > n);
    });
}

/// A 32 KiB response to a client that acknowledges every packet and never blocks it by flow control: each datagram that
/// authenticates opens a new burst allowance (RFC 9002 §7.7; docs/rca/2026-12-22-burst-never-reset.md).
#[test]
fn response_longer_than_one_burst() {
    let all = respond(&mut work::Meter::default(), false, 32768, 1024);
    assert!(all.is_some(), "the server stopped sending with response data owed and nothing in flight");
}

/// The same for 1 MiB, every byte of it.
#[test]
fn response_of_one_mebibyte() {
    let n = 1 << 20;
    let all = respond(&mut work::Meter::default(), false, n, 16384).expect("the server stopped sending with response data owed");
    let mut body = Vec::new();
    assert!(collect(&all, 0, &mut body) && body.len() > n);
}

/// A response of 12,000 bytes, more than one call moves to the connection: while its stream has room for what is held, the
/// server says it has work, and that work alone moves it all, with no datagram from the client
/// (docs/rca/2026-12-25-slept-on-queued-bytes.md).
#[test]
fn queued_bytes_are_work() {
    let (mut s, mut app) = (est_with(big_ptp()), Vec::new());
    let mut w = work::Meter::default();
    exchange(&mut w, false, &mut s, 0, vec![stream(0, 0, &get(), true)], &mut app, &mut Vec::new());
    assert!(s.send_response(0, &resp(&[7; 12000]), &mut app).is_ok());
    assert!(s.pending_bytes() > 0, "one call moved it all: the test needs a longer body");
    let mut steps = 0;
    while H3ServerApi::has_backlog(&s.0, Tracked::assume_new()) && steps < 100 {
        s.pump(&mut app);
        steps += 1;
    }
    assert!((1..100).contains(&steps), "{steps} steps");
    assert_eq!(s.pending_bytes(), 0);
}

/// Between two steps of the backlog the server holds response bytes that nothing keeps back: it has sent all it has to send,
/// no input waits, and the next step sends more with no datagram from the client. The shell reads its clock between the two
/// (`shell::moves::keeps` allows no such debt there: docs/areas/cl-asleep29.md).
#[test]
fn queued_bytes_owed_between_steps() {
    let (mut s, mut app) = (est_with(big_ptp()), Vec::new());
    let mut w = work::Meter::default();
    exchange(&mut w, false, &mut s, 0, vec![stream(0, 0, &get(), true)], &mut app, &mut Vec::new());
    assert!(s.send_response(0, &resp(&[7; 12000]), &mut app).is_ok());
    let sent = |v: &[OutDatagram]| -> usize {
        polled_frames(v).iter().map(|f| if let Frame::Stream { stream_id: 0, data, .. } = f { data.len() } else { 0 }).sum()
    };
    let first = sent(&poll_all(&mut s, 60));
    assert!(first > 0 && first < 12000, "{first}");
    assert!(poll_all(&mut s, 60).is_empty());
    assert!(s.pending_bytes() > 0 && H3ServerApi::has_backlog(&s.0, Tracked::assume_new()));
    s.pump(&mut app);
    assert!(sent(&poll_all(&mut s, 60)) > 0, "the window had no room: not a debt");
}

/// RFC 9000 §8.2.1: a path validated with challenges below 1200 bytes "MUST" be validated again at 1200. One datagram
/// answers three such challenges; the first two spend its probe draws, so the active path's own probe starts with the
/// next packet on it.
#[test]
fn third_path_gets_its_1200_byte_probe() {
    let mut c = established();
    let mut chal = [None; 4];
    let note = |out: Vec<OutDatagram>, chal: &mut [Option<([u8; 8], usize)>; 4]| {
        for d in &out {
            for f in d.packets.iter().flat_map(|p| p.frames.iter()) {
                if let Frame::PathChallenge(x) = f {
                    chal[d.path as usize] = Some((*x, datagram_len(d)));
                }
            }
        }
    };
    // The client's address changes three times (NAT rebinding: the same connection IDs), each time in a small datagram.
    for q in 1..4u64 {
        c.on_datagram_b(q, 40, vec![one(q, vec![Frame::Ping])], None, 20 + q, &rnd(20 * q as u8), true, Tracked::assume_new());
        note(drain(&mut c, 20 + q), &mut chal);
    }
    let sent = chal;
    let f = (1..4).map(|q| {
        let (x, n) = sent[q].expect("challenged");
        assert!(n < 1200);
        Frame::PathResponse(x)
    }).collect();
    c.on_datagram_b(3, 62, vec![one(4, f)], None, 30, &rnd(90), true, Tracked::assume_new());
    for q in 1..4 {
        assert_eq!(c.path_state(q), Some(quic::path::PathState::Validated));
    }
    note(drain(&mut c, 30), &mut chal);
    c.on_datagram_b(3, 40, vec![one(5, vec![Frame::Ping])], None, 40, &rnd(120), true, Tracked::assume_new());
    note(drain(&mut c, 40), &mut chal);
    for q in 1..4 {
        let (x, n) = chal[q].unwrap();
        assert!(x != sent[q].unwrap().0, "path {q} was not probed again");
        assert_eq!(n, 1200);
    }
}

/// What `backlog_step` and the pump after it do for the shell's own step of a connection.
fn own_step(s: &mut H3Server, now: u64, app: &mut Vec<AppEvent>) {
    H3ServerApi::backlog_step(&mut s.0, now, Tracked::assume_new());
    s.pump(app);
}

fn wide_ltp() -> TransportParams {
    let mut l = ltp();
    l.initial_max_streams_bidi = 100;
    l.initial_max_data = 1 << 20;
    l.initial_max_stream_data_bidi_remote = 1 << 16;
    l
}

/// The DATA frame's header for `n` bytes.
fn data_head(n: u64) -> Vec<u8> {
    let mut v = vec![0u8, 0x80, 0, 0, 0];
    v[1..5].copy_from_slice(&(0x8000_0000u32 | n as u32).to_be_bytes());
    v
}

/// Sends the next `n` bytes of stream `4 * i`, the first of them last, so that all are there at once.
fn fill(s: &mut H3Server, pn: &mut u64, off: &mut [u64], i: usize, n: u64, app: &mut Vec<AppEvent>) {
    let (id, from, end) = (4 * i as u64, off[i], off[i] + n);
    let mut at = from + 1;
    while at < end {
        let k = (end - at).min(1000);
        dgram(s, *pn, vec![stream(id, at, &vec![7; k as usize], false)], 42, app);
        *pn += 1;
        at += k;
    }
    dgram(s, *pn, vec![stream(id, from, &[7], false)], 42, app);
    *pn += 1;
    off[i] = end;
}

/// A stream's whole window is read within the bound of `master::moves` (E6), though every other stream has bytes to read whenever its turn
/// comes (docs/rca/2026-12-26-crowded-stream.md). With steps of 4,096 bytes it took 1,600, and the bound is 1,283.
#[test]
fn crowded_stream_is_read() {
    let mut s = est_of(wide_ltp(), big_ptp());
    let mut app = Vec::new();
    let post = headers(&[fl(b":method", b"POST"), fl(b":scheme", b"https"), fl(b":authority", b"example.com"), fl(b":path", b"/")]);
    let (mut pn, mut off) = (0, vec![0u64; 100]);
    for i in 0..100 {
        let mut d = post.clone();
        d.extend(data_head(1 << 29));
        off[i] = d.len() as u64;
        dgram(&mut s, pn, vec![stream(4 * i as u64, 0, &d, false)], 40, &mut app);
        pn += 1;
    }
    let off0 = off[0];
    for _ in 0..200 {
        own_step(&mut s, 40, &mut app);
    }
    for i in 1..100 {
        fill(&mut s, &mut pn, &mut off, i, 9000, &mut app);
    }
    let n = (1 << 16) - off[0];
    fill(&mut s, &mut pn, &mut off, 0, n, &mut app);
    let mut read = vec![0u64; 100];
    let (base, mut most, mut window) = (off0, 1u64 << 20, vec![1u64 << 16; 100]);
    let mut steps = 0u64;
    loop {
        // What each stream was read of; the one just read is filled again.
        for e in app.drain(..) {
            if let AppEvent::H3(Output::RequestBody { stream_id, data }) = e {
                read[stream_id as usize / 4] += data.len() as u64;
            }
        }
        if read[0] == n {
            break;
        }
        let v = poll_all(&mut s, 43 + steps);
        for f in polled_frames(&v) {
            match f {
                Frame::MaxData(m) => most = *m,
                Frame::MaxStreamData { stream_id, max } => window[*stream_id as usize / 4] = *max,
                _ => {},
            }
        }
        let acks = one_rtt_pns(&v);
        if !acks.is_empty() {
            dgram(&mut s, pn, vec![Frame::Ack(ack_of(&acks))], 43 + steps, &mut app);
            pn += 1;
        }
        for i in 1..100 {
            let sent: u64 = off.iter().sum();
            if off[i] - base - read[i] < 1000 && off[i] + 5000 <= window[i] && sent + 5000 <= most {
                fill(&mut s, &mut pn, &mut off, i, 5000, &mut app);
            }
        }
        own_step(&mut s, 43 + steps, &mut app);
        steps += 1;
        assert_eq!(s.conn().phase(), Phase::Open);
        assert!(steps < 5000);
    }
    assert!(steps + 2 <= 5 * (1 + (1 << 20) / 4096), "{steps} steps");
}

/// The answer to a request does not wait behind writes to streams the client stopped (h3 answers a CONNECT itself),
/// however many streams the client opens (`shell::held_back::lemma_none_ahead`).
#[test]
fn stopped_streams_do_not_starve() {
    for every in [1u64, 2, 4, 10] {
        for most in [16, 20, 34, 100] {
            let mut s = est_of(wide_ltp(), big_ptp());
            let mut app = Vec::new();
            let (mut next, mut limit, mut acks, mut steps) = (4, 100, Vec::new(), 0);
            for turn in 0.. {
                let mut f = Vec::new();
                if turn == 0 {
                    f.push(stream(0, 0, &get(), true));
                }
                if !acks.is_empty() {
                    f.push(Frame::Ack(ack_of(&acks)));
                }
                for _ in 0..(if turn == 0 { 100 } else { most }) {
                    if next < 4 * limit {
                        f.push(Frame::StopSending { stream_id: next, error_code: 0x10c });
                        f.push(stream(next, 0, &connect(), true));
                        next += 4;
                    }
                }
                dgram(&mut s, turn, f, 50 + turn, &mut app);
                if turn % every == 0 {
                    own_step(&mut s, 50 + turn, &mut app);
                    steps += 1;
                }
                if s.next_request().is_some() {
                    break;
                }
                assert!(steps <= 100, "{steps} steps");
                let v = poll_all(&mut s, 50 + turn);
                for g in polled_frames(&v) {
                    if let Frame::MaxStreams { bidi: true, max } = g {
                        limit = *max;
                    }
                }
                acks = one_rtt_pns(&v);
            }
            assert!(steps <= 1, "every {every}, {most} streams: {steps} steps");
        }
    }
}

/// A client that stops streams for ever, as fast as its credit comes back, keeps no output queued:
/// each pump drops the entries of streams reset (docs/rca/2026-12-26-dead-entries-hold-replies.md).
#[test]
fn stopped_streams_leave_the_queue() {
    for per in [0u64, 1, 2, 4] {
        let mut s = est_of(wide_ltp(), big_ptp());
        let mut app = Vec::new();
        let (mut next, mut limit, mut acks) = (0u64, 100u64, Vec::new());
        let (mut run, mut longest) = (0, 0);
        for turn in 0..600u64 {
            let mut f = if acks.is_empty() { vec![Frame::Ping] } else { vec![Frame::Ack(ack_of(&acks))] };
            while next < 4 * limit && f.len() < 60 {
                f.push(Frame::StopSending { stream_id: next, error_code: 0x10c });
                f.push(stream(next, 0, &connect(), true));
                next += 4;
            }
            dgram(&mut s, turn, f, 50 + turn, &mut app);
            run = if s.can_send() { 0 } else { run + 1 };
            longest = longest.max(run);
            for _ in 0..per {
                own_step(&mut s, 50 + turn, &mut app);
                run = if s.can_send() { 0 } else { run + 1 };
                longest = longest.max(run);
            }
            let v = poll_all(&mut s, 50 + turn);
            for g in polled_frames(&v) {
                if let Frame::MaxStreams { bidi: true, max } = g {
                    limit = *max;
                }
            }
            acks = one_rtt_pns(&v);
        }
        assert_eq!(s.conn().phase(), Phase::Open);
        assert!(per == 0 || limit > 5000, "credit came back: {limit}");
        assert!(longest == 0, "{per} steps a datagram: {longest} pumps");
    }
}

/// A GOAWAY that waits for memory (ten responses sent and none acknowledged hold all there is) holds up no response: the client may
/// never acknowledge, and the request was accepted before the server stopped.
#[test]
fn queued_goaway_holds_no_response() {
    let mut waited = false;
    for n in 1..40u64 {
        let mut s = est_of(wide_ltp(), big_ptp());
        let mut app = Vec::new();
        // The SETTINGS are acknowledged: our control stream holds no memory of its own any more.
        let a = ack_of(&one_rtt_pns(&poll_all(&mut s, 20)));
        dgram(&mut s, 100, vec![Frame::Ack(a)], 40, &mut app);
        own_step(&mut s, 41, &mut app);
        for i in 0..=n {
            dgram(&mut s, i, vec![stream(4 * i, 0, &get(), true)], 50 + i, &mut app);
        }
        for i in 0..n {
            assert!(s.can_send());
            s.send_response(4 * i, &resp(b"x"), &mut app).unwrap();
            poll_all(&mut s, 100 + i);
        }
        if s.pending_bytes() != 0 {
            break;
        }
        s.shutdown(&mut app);
        if s.pending_bytes() == 0 {
            continue;
        }
        waited = true;
        assert!(s.can_send(), "after {n} responses the GOAWAY keeps the next one back");
        assert_eq!(s.next_request().map(|r| r.0), Some(4 * n));
        s.send_response(4 * n, &resp(b"x"), &mut app).unwrap();
    }
    assert!(waited, "no GOAWAY waited");
}

/// The stream-credit and reset frames of the server's answers to `frames`, one datagram each.
fn answers(s: &mut H3Server, pn: &mut u64, now: &mut u64, frames: Vec<Frame>, app: &mut Vec<AppEvent>) -> Vec<OutDatagram> {
    dgram(s, *pn, frames, *now, app);
    *pn += 1;
    let mut all = Vec::new();
    for _ in 0..6 {
        *now += 100;
        let v = poll_all(s, *now);
        let pns = one_rtt_pns(&v);
        all.extend(v);
        if !pns.is_empty() {
            dgram(s, *pn, vec![Frame::Ack(ack_of(&pns))], *now, app);
            *pn += 1;
        }
        while quic::api::conn::ConnApi::has_backlog(s.conn(), Tracked::assume_new()) {
            own_step(s, *now, app);
        }
    }
    all
}

/// RFC 9114 §4.1 (docs/rca/2026-12-28-unread-reset-request-left-open.md): a request reset before any of its bytes could
/// be handed over (no data sent, the data lost, or only its tail here) has its response stream reset with
/// H3_REQUEST_INCOMPLETE, and its place in MAX_STREAMS comes back: twice the first limit of requests may be cancelled so.
#[test]
fn a_request_reset_unread_is_closed() {
    let g = get();
    let n = g.len() as u64;
    let kinds: [(&str, Option<Frame>, u64); 3] = [
        ("no data", None, 0),
        ("data lost", None, n),
        ("tail only", Some(stream(0, 3, &g[3..], true)), n),
    ];
    for (what, first, fs) in kinds {
        let mut s = est();
        let (mut pn, mut now, mut app) = (0u64, 40u64, Vec::new());
        let mut limit = ltp().initial_max_streams_bidi;
        for i in 0..2 * ltp().initial_max_streams_bidi {
            assert!(i < limit, "{what}: request {i} past the credit {limit}");
            let id = 4 * i;
            let mut all = Vec::new();
            if let Some(Frame::Stream { offset, data, fin, .. }) = &first {
                all.extend(answers(&mut s, &mut pn, &mut now, vec![stream(id, *offset, data, *fin)], &mut app));
            }
            let rst = Frame::ResetStream { stream_id: id, error_code: 0x10c, final_size: fs };
            all.extend(answers(&mut s, &mut pn, &mut now, vec![rst], &mut app));
            let incomplete = Frame::ResetStream { stream_id: id, error_code: 0x10d, final_size: 0 };
            assert!(any_frame(&all, &incomplete), "{what}: request {i} left open");
            for f in polled_frames(&all) {
                if let Frame::MaxStreams { bidi: true, max } = f {
                    limit = limit.max(*max);
                }
            }
            assert_eq!(s.conn().phase(), Phase::Open);
        }
    }
}

/// A request answered before its end and then reset by the client: the answer is not cut off (the request was read).
#[test]
fn a_reset_after_an_early_answer_keeps_it() {
    let c = connect();
    let mut s = est();
    let mut app = Vec::new();
    dgram(&mut s, 0, vec![stream(0, 0, &c, false)], 40, &mut app);
    let rst = Frame::ResetStream { stream_id: 0, error_code: 0x100, final_size: c.len() as u64 };
    dgram(&mut s, 1, vec![rst], 40, &mut app);
    let v = poll_all(&mut s, 50);
    assert!(!polled_frames(&v).iter().any(|f| matches!(f, Frame::ResetStream { stream_id: 0, .. })));
    assert!(collect(&v, 0, &mut Vec::new()), "the 501 and its FIN");
}

/// The client asks the server to stop its control stream (`window` its limit on the streams we open), and the close is polled 100 ms late:
/// whether any of the stream was carried, the period's end at the close, and after the send.
fn late_close_of_a_stopped_control_stream(window: u64) -> (bool, u64, u64) {
    let mut p = ptp();
    p.initial_max_stream_data_uni = window;
    let mut s = est_with(p);
    let carried = stream3(&poll_all(&mut s, 20));
    let mut app = Vec::new();
    dgram(&mut s, 0, vec![Frame::StopSending { stream_id: 3, error_code: 0 }], 40, &mut app);
    let end = s.0.next_timeout(Tracked::assume_new()).unwrap();
    assert!(any_frame(&poll_all(&mut s, 100_040), &CC(true, 0x104, &[])));
    (carried, end, s.0.next_timeout(Tracked::assume_new()).unwrap())
}

/// Once some of the stream went the request breaks RFC 9114 §6.2.1 and the server must close: the period began with it and keeps its end.
#[test]
fn a_late_required_close_of_a_critical_stream_keeps_its_end() {
    let (carried, end, after) = late_close_of_a_stopped_control_stream(100);
    assert!(carried);
    assert_eq!(after, end);
}

/// With none of it carried the server need not close, though 1-RTT packets went: the client, told late, is given the whole period from then.
#[test]
fn a_late_close_for_a_stop_of_an_unsent_control_stream_restarts_the_period() {
    let (carried, end, after) = late_close_of_a_stopped_control_stream(0);
    assert!(!carried);
    assert_eq!(after, end + 100_000);
}

/// A response queued behind answers that the send buffers have no room for goes on at the next pump once its stream has room
/// (docs/rca/2027-01-01-blocked-writes-ahead.md): such writes take none of a flush's `F_CALLS`.
#[test]
fn blocked_writes_hold_nothing_back() {
    let mut s = est_of(wide_ltp(), big_ptp());
    let mut app = Vec::new();
    let a = ack_of(&one_rtt_pns(&poll_all(&mut s, 20)));
    dgram(&mut s, 0, vec![stream(0, 0, &get(), true), Frame::Ack(a)], 40, &mut app);
    assert!(s.send_response(0, &resp(&vec![7; 0x1_0000]), &mut app).is_ok());
    let mut mine = one_rtt_pns(&poll_all(&mut s, 50));
    for i in 1..100u64 {
        dgram(&mut s, i, vec![stream(4 * i, 0, &connect(), true)], 51, &mut app);
    }
    let at = |s: &H3Server| (0..s.0.pend.len).map(|k| (s.0.pend.at(k).id, s.0.pend.at(k).off)).find(|e| e.0 == 0);
    let (mut pn, mut behind) = (100, 0);
    for now in 53..200 {
        if !mine.is_empty() {
            dgram(&mut s, pn, vec![Frame::Ack(ack_of(&mine))], now, &mut app);
            pn += 1;
            mine.clear();
        }
        H3ServerApi::backlog_step(&mut s.0, now, Tracked::assume_new());
        let (room, before) = (quic::api::conn::ConnApi::stream_room(s.conn(), 0, Tracked::assume_new()), at(&s));
        s.pump(&mut app);
        if let (Some((_, off)), true) = (before, room > 0) {
            assert!(at(&s).is_none_or(|e| e.1 > off), "now {now}: room for {room} and nothing handed on past {off}");
            behind += usize::from(s.0.pend.len > 48);
        }
        for p in poll_all(&mut s, now).iter().flat_map(|d| d.packets.iter()) {
            if p.frames.iter().any(|f| matches!(f, Frame::Stream { stream_id: 0, .. })) {
                mine.push(p.pn);
            }
        }
    }
    assert!(behind > 8, "{behind}: the test needs the response behind many writes");
}

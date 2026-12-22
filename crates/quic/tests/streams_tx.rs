use vstd::prelude::Tracked;
use byteq::list::List;
use quic::codes::*;
use quic::frame::{parse_frame, serialize_frame, Frame};
use quic::recv_stream::StreamEvent;
use quic::streams::*;
use quic::tp::*;

fn local() -> TransportParams {
    let mut t = default_transport_params();
    t.initial_max_data = 1000;
    t.initial_max_stream_data_bidi_remote = 100;
    t.initial_max_stream_data_uni = 100;
    t.initial_max_streams_bidi = 10;
    t.initial_max_streams_uni = 3;
    t
}

fn peer() -> TransportParams {
    let mut t = default_transport_params();
    t.initial_max_data = 1000;
    t.initial_max_stream_data_bidi_local = 100;
    t.initial_max_stream_data_uni = 100;
    t.initial_max_streams_uni = 3;
    t
}

#[allow(non_snake_case)]
fn S(stream_id: u64, offset: u64, d: &[u8], fin: bool) -> Frame {
    Frame::Stream { stream_id, offset, data: d.to_vec(), fin }
}

#[allow(non_snake_case)]
fn D(id: u64, d: &[u8], fin: bool) -> StreamEvent {
    StreamEvent::Data { id, data: d.to_vec(), fin }
}

fn fresh() -> Streams {
    Streams::new(&local(), &peer(), Tracked::assume_new())
}

fn with(l: &TransportParams, p: &TransportParams) -> Streams {
    Streams::new(l, p, Tracked::assume_new())
}

/// One frame into `s`, returning the result and the events it pushed, which the application takes at once
/// (EVCAP-R3/R4: a queued event gates the stream's next delivery and holds its entry).
fn feed(s: &mut Streams, f: Frame) -> (Result<(), u64>, Vec<StreamEvent>) {
    let mut ev = byteq::list::List::new();
    let r = s.on_frame(&f, &mut ev, Tracked::assume_new());
    s.on_polled_all(&ev, Tracked::assume_new());
    (r, ev.into_vec())
}

fn poll(s: &mut Streams, budget: usize) -> Vec<Frame> {
    let mut out = byteq::list::List::new();
    s.poll_frames(budget, &mut out, Tracked::assume_new());
    out.into_vec()
}

fn enc(f: &Frame) -> Vec<u8> {
    let mut b = Vec::new();
    serialize_frame(f, &mut b);
    b
}

#[test]
fn write_and_poll() {
    let mut s = fresh();
    assert_eq!(feed(&mut s, S(0, 0, b"GET", true)).0, Ok(()));
    assert_eq!(s.write_b(0, b"hello", true, Tracked::assume_new()), Ok(()));
    assert_eq!(poll(&mut s, 1200), vec![S(0, 0, b"hello", true)]);
}

fn local_uni_open_frames() -> Vec<Frame> {
    let mut p = peer();
    p.initial_max_streams_uni = 1;
    let mut s = with(&local(), &p);
    assert_eq!(s.write_b(3, &[0x00, 0x04, 0x00], false, Tracked::assume_new()), Ok(()));
    s.flush_b(3, Tracked::assume_new());
    for id in [7, 2, 1, 4, 11] {
        assert_eq!(s.write_b(id, b"x", false, Tracked::assume_new()), Err(()));
    }
    let out = poll(&mut s, 1200);
    assert_eq!(out, vec![S(3, 0, &[0, 4, 0], false)]);
    assert_eq!(feed(&mut s, Frame::MaxStreams { bidi: false, max: 3 }).0, Ok(()));
    assert_eq!(s.write_b(11, b"x", false, Tracked::assume_new()), Err(()));
    assert_eq!(s.write_b(7, b"x", false, Tracked::assume_new()), Ok(()));
    out
}

#[test]
fn local_uni_open() {
    local_uni_open_frames();
}

#[test]
fn tp_direction_mapping_tx() {
    let mut p = peer();
    p.initial_max_stream_data_bidi_local = 4;
    p.initial_max_stream_data_bidi_remote = 1000;
    p.initial_max_stream_data_uni = 6;
    let mut s = with(&local(), &p);
    assert_eq!(feed(&mut s, S(0, 0, b"GET", true)).0, Ok(()));
    assert_eq!(s.write_b(0, b"0123456789", true, Tracked::assume_new()), Ok(()));
    assert_eq!(s.write_b(3, b"abcdefghij", false, Tracked::assume_new()), Ok(()));
    assert_eq!(poll(&mut s, 1200), vec![S(0, 0, b"0123", false), S(3, 0, b"abcdef", false)]);
    assert_eq!(feed(&mut s, Frame::MaxStreamData { stream_id: 0, max: 10 }).0, Ok(()));
    assert_eq!(poll(&mut s, 1200), vec![S(0, 4, b"456789", true)]);
}

#[test]
fn conn_send_limit() {
    let mut p = peer();
    p.initial_max_data = 5;
    let mut s = with(&local(), &p);
    assert_eq!(feed(&mut s, S(0, 0, b"GET", true)).0, Ok(()));
    assert_eq!(s.write_b(0, b"0123456789", true, Tracked::assume_new()), Ok(()));
    assert_eq!(poll(&mut s, 1200), vec![S(0, 0, b"01234", false)]);
    assert_eq!(feed(&mut s, Frame::MaxData(3)).0, Ok(()));
    assert_eq!(poll(&mut s, 1200), vec![]);
    assert_eq!(feed(&mut s, Frame::MaxData(8)).0, Ok(()));
    assert_eq!(poll(&mut s, 1200), vec![S(0, 5, b"567", false)]);
}

/// A frame fills its budget exactly; a room short of `POLL_MIN` promises nothing, and the unflushed tail below `FLOOR`
/// waits for its flush point (9b2 D10 (c)).
#[test]
fn budget() {
    let bytes: Vec<u8> = (0..1300u32).map(|i| i as u8).collect();
    let mut p = peer();
    p.initial_max_data = 2000;
    p.initial_max_stream_data_bidi_local = 2000;
    let mut s = with(&local(), &p);
    assert_eq!(feed(&mut s, S(0, 0, b"GET", true)).0, Ok(()));
    assert_eq!(s.write_b(0, &bytes, false, Tracked::assume_new()), Ok(()));
    let out = poll(&mut s, 600);
    assert_eq!(out, vec![S(0, 0, &bytes[0..596], false)]);
    let e = enc(&out[0]);
    assert_eq!((&e[..4], e.len()), (&[0x0a, 0x00, 0x42, 0x54][..], 600));
    let out = poll(&mut s, 600);
    assert_eq!(out, vec![S(0, 596, &bytes[596..1190], false)]);
    let e = enc(&out[0]);
    assert_eq!((&e[..6], e.len()), (&[0x0e, 0x00, 0x42, 0x54, 0x42, 0x52][..], 600));
    assert_eq!(poll(&mut s, 4), vec![]);
    assert_eq!(poll(&mut s, 1200), vec![]);
    s.flush_b(0, Tracked::assume_new());
    assert_eq!(poll(&mut s, POLL_MIN), vec![S(0, 1190, &bytes[1190..1300], false)]);
}

/// A control frame goes out with `CTL_MIN` bytes of room and waits below it (ruling POLLC-R1).
#[test]
fn control_frame_budget() {
    let mut s = fresh();
    assert_eq!(feed(&mut s, S(0, 0, b"GET", true)).0, Ok(()));
    assert_eq!(feed(&mut s, Frame::StopSending { stream_id: 0, error_code: 7 }).0, Ok(()));
    assert_eq!(poll(&mut s, CTL_MIN - 1), vec![]);
    assert_eq!(
        poll(&mut s, CTL_MIN),
        vec![Frame::ResetStream { stream_id: 0, error_code: 7, final_size: 0 }]
    );
}

fn credit_streams() -> (Streams, Vec<Frame>) {
    let mut l = local();
    l.initial_max_data = 10;
    l.initial_max_stream_data_bidi_remote = 10;
    let mut s = with(&l, &peer());
    assert_eq!(feed(&mut s, S(0, 0, &[0; 6], false)).0, Ok(()));
    let out = poll(&mut s, 1200);
    assert_eq!(out, vec![Frame::MaxData(16), Frame::MaxStreamData { stream_id: 0, max: 16 }]);
    (s, out)
}

#[test]
fn credit_updates_emitted() {
    let (mut s, _) = credit_streams();
    assert_eq!(poll(&mut s, 1200), vec![]);
    assert_eq!(feed(&mut s, S(0, 6, &[0; 10], false)).0, Ok(()));
    assert_eq!(feed(&mut s, S(4, 0, &[0], false)).0, Err(FLOW_CONTROL_ERROR));
}

#[test]
fn lost_credit_resent() {
    let (mut s, _) = credit_streams();
    s.on_frame_lost_b(&Frame::MaxData(16), Tracked::assume_new());
    assert_eq!(poll(&mut s, 1200), vec![Frame::MaxData(16)]);
}

#[test]
fn stop_sending_resets() {
    let mut s = fresh();
    assert_eq!(feed(&mut s, S(0, 0, b"GET", true)).0, Ok(()));
    let (r, ev) = feed(&mut s, Frame::StopSending { stream_id: 0, error_code: 7 });
    assert_eq!(r, Ok(()));
    assert_eq!(ev.last(), Some(&StreamEvent::StopSending { id: 0, code: 7 }));
    assert_eq!(
        poll(&mut s, 1200),
        vec![Frame::ResetStream { stream_id: 0, error_code: 7, final_size: 0 }]
    );
    assert_eq!(s.write_b(0, b"x", true, Tracked::assume_new()), Err(()));
}

fn stop_after_partial_frames() -> Vec<Frame> {
    let mut s = fresh();
    let mut all = Vec::new();
    assert_eq!(feed(&mut s, S(0, 0, b"GET", true)).0, Ok(()));
    assert_eq!(s.write_b(0, b"hello", false, Tracked::assume_new()), Ok(()));
    s.flush_b(0, Tracked::assume_new());
    let out = poll(&mut s, 1200);
    assert_eq!(out, vec![S(0, 0, b"hello", false)]);
    all.extend(out);
    assert_eq!(feed(&mut s, Frame::StopSending { stream_id: 0, error_code: 9 }).0, Ok(()));
    let out = poll(&mut s, 1200);
    assert_eq!(out, vec![Frame::ResetStream { stream_id: 0, error_code: 9, final_size: 5 }]);
    all.extend(out);
    s.on_frame_lost_b(&S(0, 0, b"hello", false), Tracked::assume_new());
    assert_eq!(poll(&mut s, 1200), vec![]);
    all.into()
}

#[test]
fn stop_sending_after_partial() {
    stop_after_partial_frames();
}

#[test]
fn app_reset_and_stop() {
    let mut s = fresh();
    let mut ev = byteq::list::List::new();
    assert_eq!(s.on_frame(&S(0, 0, b"GET", false), &mut ev, Tracked::assume_new()), Ok(()));
    s.on_polled_all(&ev, Tracked::assume_new());
    s.reset(0, 0x10c, Tracked::assume_new());
    s.stop_sending(0, 0x10c, Tracked::assume_new());
    assert_eq!(
        poll(&mut s, 1200),
        vec![
            Frame::ResetStream { stream_id: 0, error_code: 0x10c, final_size: 0 },
            Frame::StopSending { stream_id: 0, error_code: 0x10c },
        ]
    );
    assert_eq!(s.on_frame(&S(0, 3, b"x", true), &mut ev, Tracked::assume_new()), Ok(()));
    assert_eq!(ev, vec![D(0, b"GET", false), D(0, b"x", true)]);
    s.on_polled(&ev[1], Tracked::assume_new());
    assert_eq!(s.open_streams(), 1);
    s.on_frame_acked(&Frame::ResetStream { stream_id: 0, error_code: 0x10c, final_size: 0 }, Tracked::assume_new());
    assert_eq!(s.open_streams(), 1);
    s.release(0, Tracked::assume_new());
    assert_eq!(s.open_streams(), 0);
}

#[test]
fn reset_one_direction() {
    let mut s = fresh();
    let mut ev = byteq::list::List::new();
    assert_eq!(s.on_frame(&S(0, 0, b"GET", false), &mut ev, Tracked::assume_new()), Ok(()));
    let f = Frame::ResetStream { stream_id: 0, error_code: 1, final_size: 3 };
    assert_eq!(s.on_frame(&f, &mut ev, Tracked::assume_new()), Ok(()));
    assert_eq!(ev, vec![D(0, b"GET", false), StreamEvent::Reset { id: 0, code: 1 }]);
    assert_eq!(s.write_b(0, b"resp", true, Tracked::assume_new()), Ok(()));
    assert_eq!(feed(&mut s, Frame::MaxStreamData { stream_id: 0, max: 200 }).0, Ok(()));
    assert_eq!(poll(&mut s, 1200), vec![S(0, 0, b"resp", true)]);
}

#[test]
fn max_streams_credit() {
    let mut s = fresh();
    assert_eq!(feed(&mut s, S(2, 0, b"a", true)).0, Ok(()));
    assert_eq!(feed(&mut s, S(6, 0, b"b", true)).0, Ok(()));
    // H34-R1: the credit returns when the application releases the streams, not when both parts end.
    assert_eq!(poll(&mut s, 1200), vec![]);
    s.release(2, Tracked::assume_new());
    s.release(6, Tracked::assume_new());
    assert_eq!(poll(&mut s, 1200), vec![Frame::MaxStreams { bidi: false, max: 5 }]);
    assert_eq!(feed(&mut s, S(10, 0, b"c", true)).0, Ok(()));
    assert_eq!(feed(&mut s, S(14, 0, b"d", true)).0, Ok(()));
    assert_eq!(feed(&mut s, S(18, 0, b"e", false)).0, Ok(()));
    assert_eq!(feed(&mut s, S(22, 0, b"f", false)).0, Err(STREAM_LIMIT_ERROR));
}

#[test]
fn ack_frees_stream() {
    let mut s = fresh();
    assert_eq!(feed(&mut s, S(0, 0, b"GET", true)).0, Ok(()));
    assert_eq!(s.write_b(0, b"ok", true, Tracked::assume_new()), Ok(()));
    let out = poll(&mut s, 1200);
    assert_eq!(out.len(), 1);
    s.on_frame_acked(&out[0], Tracked::assume_new());
    assert_eq!(s.open_streams(), 1);
    s.release(0, Tracked::assume_new());
    assert_eq!(s.open_streams(), 0);
    assert_eq!(feed(&mut s, S(0, 0, b"GET", true)), (Ok(()), vec![]));
}

#[test]
fn emitted_frames_roundtrip() {
    let mut all = credit_streams().1;
    all.extend(stop_after_partial_frames());
    all.extend(local_uni_open_frames());
    assert_eq!(all.len(), 5);
    for f in &all {
        let b = enc(f);
        let (g, n) = parse_frame(&b, Tracked::assume_new()).expect("parses");
        assert_eq!((&g, n), (f, b.len()));
    }
}

//! A trace through the streams layer's ops. In plain Rust the budget is erased, so a test passes
//! `Tracked::assume_new()` (tests are sanity checks and carry no claim, rule 10).
use byteq::list::List;
use quic::frame::Frame;
use quic::recv_stream::StreamEvent;
use quic::streams::*;
use quic::tp::*;
use vstd::prelude::*;

fn params() -> (TransportParams, TransportParams) {
    let mut l = default_transport_params();
    l.initial_max_data = 1000;
    l.initial_max_stream_data_bidi_remote = 100;
    l.initial_max_stream_data_uni = 100;
    l.initial_max_streams_bidi = 10;
    l.initial_max_streams_uni = 3;
    let mut p = default_transport_params();
    p.initial_max_data = 1000;
    p.initial_max_stream_data_bidi_local = 100;
    p.initial_max_stream_data_uni = 100;
    p.initial_max_streams_uni = 3;
    (l, p)
}

fn stream(id: u64, off: u64, d: &[u8], fin: bool) -> Frame {
    Frame::Stream { stream_id: id, offset: off, data: d.to_vec(), fin }
}

/// Out-of-order data delivered whole and in order, then a write cut off by a reset.
#[test]
fn deliver_write_reset_ack() {
    let (l, p) = params();
    let mut s = Streams::new(&l, &p, Tracked::assume_new());
    // The application takes each call's events at once: a queued one gates its stream's next delivery (EVCAP-R3).
    let mut ev: List<StreamEvent> = List::new();
    for f in [stream(4, 3, b"lo", true), stream(4, 0, b"hel", false), stream(0, 0, b"x", true)] {
        let mut now = byteq::list::List::new();
        assert_eq!(s.on_frame(&f, &mut now, Tracked::assume_new()), Ok(()));
        s.on_polled_all(&now, Tracked::assume_new());
        ev.append(&mut now, Tracked::assume_new());
    }
    for _ in 0..4 {
        let mut now = byteq::list::List::new();
        s.deliver_some(1 << 20, &mut now, Tracked::assume_new());
        s.on_polled_all(&now, Tracked::assume_new());
        ev.append(&mut now, Tracked::assume_new());
    }
    let mut got = std::collections::BTreeMap::new();
    for e in &ev {
        match e {
            StreamEvent::Data { id, data, fin } => {
                let g: &mut (Vec<u8>, bool) = got.entry(*id).or_default();
                g.0.extend_from_slice(data);
                g.1 |= *fin;
            },
            _ => panic!("only data was sent"),
        }
    }
    assert_eq!(got, [(0, (b"x".to_vec(), true)), (4, (b"hello".to_vec(), true))].into());
    let room = s.send_room_b(3, Tracked::assume_new());
    assert_eq!(s.write_b(3, b"abc", true, Tracked::assume_new()), Ok(()));
    s.reset(3, 7, Tracked::assume_new());
    let mut out = byteq::list::List::new();
    s.poll_frames(1200, &mut out, Tracked::assume_new());
    let resets: Vec<_> = out.iter().filter(|f| matches!(f, Frame::ResetStream { .. })).collect();
    assert_eq!(resets, [&Frame::ResetStream { stream_id: 3, error_code: 7, final_size: 0 }]);
    assert!(!out.iter().any(|f| matches!(f, Frame::Stream { .. })));
    for f in &out {
        s.on_frame_acked(f, Tracked::assume_new());
    }
    assert!(room > 0);
}

/// RCA 2026-12-13-poll-window-starvation (sanity only, rule 10; the guarantee is `poll_frames`'s `tx_due` clause):
/// a RESET_STREAM pending on the twentieth entry goes out with the first poll, found through the pending set.
#[test]
fn reset_past_the_scan_window_goes_out() {
    let (mut l, p) = params();
    l.initial_max_streams_bidi = 40;
    let mut s = Streams::new(&l, &p, Tracked::assume_new());
    let mut ev: List<StreamEvent> = List::new();
    for i in 0..20u64 {
        assert!(s.on_frame(&stream(4 * i, 0, b"x", false), &mut ev, Tracked::assume_new()).is_ok());
    }
    s.reset(4 * 19, 7, Tracked::assume_new());
    let mut out = byteq::list::List::new();
    s.poll_frames(1200, &mut out, Tracked::assume_new());
    assert!(out.iter().any(|f| matches!(f, Frame::ResetStream { stream_id: 76, error_code: 7, .. })));
}

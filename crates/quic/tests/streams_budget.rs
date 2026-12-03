//! The budgeted streams twins (FD-7 T17, L-QS) behave like the ghost-cost fns. In plain Rust the budget is erased, so
//! a test passes `Tracked::assume_new()` (tests are sanity checks and carry no claim, rule 10).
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

#[test]
fn streams_twins_agree_with_the_old_fns() {
    let (l, p) = params();
    let (mut a, mut b) = (Streams::new(&l, &p), Streams::new(&l, &p));
    let (mut ea, mut eb): (Vec<StreamEvent>, Vec<StreamEvent>) = (Vec::new(), Vec::new());
    for f in [stream(4, 3, b"lo", true), stream(4, 0, b"hel", false), stream(0, 0, b"x", true)] {
        let ra = a.on_frame(&f, &mut ea).0;
        let rb = b.on_frame_b(&f, &mut eb, Tracked::assume_new());
        assert_eq!(ra, rb);
    }
    assert_eq!(ea, eb);
    for _ in 0..4 {
        a.deliver_some(1 << 20, &mut ea);
        b.deliver_some_b(1 << 20, &mut eb, Tracked::assume_new());
    }
    assert_eq!(ea, eb);
    assert_eq!(a.write(3, b"abc", true), b.write_b(3, b"abc", true, Tracked::assume_new()));
    a.reset(3, 7);
    b.reset_b(3, 7, Tracked::assume_new());
    let (mut oa, mut ob) = (Vec::new(), Vec::new());
    a.poll_frames(1200, &mut oa);
    b.poll_frames(1200, &mut ob);
    assert_eq!(oa, ob);
    for f in &oa {
        a.on_frame_acked(f);
        b.on_frame_acked_b(f, Tracked::assume_new());
    }
    for id in [0, 3, 4] {
        assert_eq!(a.send_room(id), b.send_room(id));
    }
}

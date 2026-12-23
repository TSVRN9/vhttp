//! C15 ratio tests (cat-C15-ratio): every streaming op of quic's stream layer, at n, 2n and 4n bytes: allocations,
//! requested bytes and copied bytes grow at most linearly, and one small call after n bytes executes no more instructions
//! for a larger n (common/work.rs). The shipped (`_b`) ops, a small piece per call. The composed server's are in
//! h3_server_g.rs.
#[path = "common/work.rs"]
mod work;
use byteq::list::List;
use byteq::capvec::CapVec;
use quic::crypto_stream::CryptoStream;
use quic::frame::Frame;
use quic::recv_stream::{RecvStream, StreamEvent};
use quic::send_stream::{SendState, SendStream};
use quic::streams::Streams;
use quic::tp::{default_transport_params, TransportParams};
use vstd::prelude::Tracked;
use work::{linear, over, ratios, Meter};

/// The budget is ghost: a test has none to pass.
macro_rules! bud {
    () => {
        Tracked::assume_new()
    };
}

fn bytes(m: usize) -> Vec<u8> {
    (0..m).map(|i| (i * 7) as u8).collect()
}

/// The counters see what they claim: a `memmove` per byte is quadratic in copied bytes, and a call that rebuilds its
/// history through a `CapVec`, one `push` per byte, is caught by its instructions.
#[test]
fn counters_catch_quadratic() {
    let r = ratios(1024, |n, w| {
        let mut v = vec![7u8; n];
        w.run(|| {
            while !v.is_empty() {
                v.remove(0);
            }
        });
    });
    assert_eq!(r[0], [0, 0, 1024 * 1023 / 2, 0]);
    assert_eq!(over(1024, &r).len(), 1, "{r:?}");
    let r = ratios(1024, |n, w| {
        let (v, mut to) = (vec![1u8; n], CapVec::new(n));
        w.probe(|| {
            for x in &v {
                to.push(std::hint::black_box(*x));
            }
        });
    });
    assert!(r[0][3] > 8 * 1024 && over(1024, &r).len() == 1, "{r:?}");
}

/// CRYPTO bytes given and read in the same call.
fn crypto_frame(w: &mut Meter, p: bool, c: &mut CryptoStream, off: usize, d: &[u8], got: &mut Vec<u8>) {
    let out = w.call(p, || {
        assert_eq!(c.on_crypto_c_b(off as u64, d, bud!()), Ok(()));
        let mut out = CapVec::new((c.unread() as usize).min(d.len()));
        c.read(d.len() as u64, &mut out, bud!());
        out
    });
    got.extend_from_slice(out.as_slice());
}

#[test]
fn crypto_in_order() {
    linear("crypto_in_order", 4096, |n, w| {
        let (s, mut c, mut got) = (bytes(n), CryptoStream::new(), Vec::new());
        for i in 0..n {
            crypto_frame(w, i + 1 == n, &mut c, i, &s[i..i + 1], &mut got);
        }
        assert_eq!(got, s);
    });
}

/// One byte per frame, last byte first (the last frame joins the n held bytes), then the run read 16 bytes at a time.
#[test]
fn crypto_reversed() {
    linear("crypto_reversed", 4096, |n, w| {
        let (s, mut c, mut got) = (bytes(n), CryptoStream::new(), Vec::new());
        for i in (0..n).rev() {
            crypto_frame(w, i == 0, &mut c, i, &s[i..i + 1], &mut got);
        }
        while got.len() < n {
            let out = w.call(got.len() == 1, || {
                let mut out = CapVec::new(16);
                c.read(16, &mut out, bud!());
                out
            });
            assert!(out.len() > 0);
            got.extend_from_slice(out.as_slice());
        }
        assert_eq!(got, s);
    });
}

/// n separate one-byte fragments, then the store retired and freed piece by piece.
#[test]
fn crypto_teardown() {
    linear("crypto_teardown", 1024, |n, w| {
        let mut c = CryptoStream::new();
        for i in 0..n {
            w.call(i + 1 == n, || assert_eq!(c.on_crypto_c_b(2 * i as u64 + 1, &[7], bud!()), Ok(())));
        }
        w.probe(|| c.retire(bud!()));
        while c.has_td() {
            w.run(|| c.free_some(bud!()));
        }
    });
}

/// STREAM frames of `d` bytes at `offs`, each followed by a delivery of at most `d` and the application's poll, then what
/// is left in deliveries of `d`.
fn receive(w: &mut Meter, n: usize, d: usize, offs: impl Iterator<Item = usize>) {
    let s = bytes(n);
    let mut st = RecvStream::new(0, n as u64);
    let mut got = Vec::new();
    let deliver = |w: &mut Meter, p: bool, st: &mut RecvStream, got: &mut Vec<u8>| {
        let mut ev = byteq::list::List::new();
        w.call(p, || {
            st.deliver(d as u64, &mut ev, bud!());
            ev.iter().for_each(|_| {
                st.take();
            });
        });
        for e in &ev {
            if let StreamEvent::Data { data, .. } = e {
                got.extend_from_slice(data);
            }
        }
    };
    let mut left = n / d;
    for o in offs {
        left -= 1;
        w.call(left == 0, || assert!(st.on_data(o as u64, &s[o..o + d], o + d == n, u64::MAX, bud!()).is_ok()));
        deliver(w, left == 0, &mut st, &mut got);
    }
    while st.has_ready() {
        deliver(w, false, &mut st, &mut got);
    }
    assert_eq!(got, s);
}

#[test]
fn recv_in_order() {
    linear("recv_in_order", 4096, |n, w| receive(w, n, 1, 0..n));
}

#[test]
fn recv_reversed() {
    linear("recv_reversed", 4096, |n, w| receive(w, n, 1, (0..n).rev()));
}

/// n bytes in writes of one, each flushed and polled, every piece lost once, then acknowledged last first.
#[test]
fn send_write_poll_lose_ack() {
    linear("send_write_poll_lose_ack", 4096, |n, w| {
        let s = bytes(n);
        let mut st = SendStream::with_cap(n as u64, n);
        let mut sent = Vec::new();
        for i in 0..n {
            w.call(i + 1 == n, || assert_eq!(st.write_b(&s[i..i + 1], i + 1 == n, bud!()), Ok(())));
            w.run(|| st.flush());
            while let Some(c) = w.call(i + 1 == n, || st.poll_data(16, u64::MAX, bud!())) {
                sent.push((c.off, c.data.len() as u64, c.fin));
            }
        }
        for &(o, l, f) in &sent {
            w.call(f, || st.on_data_lost(o, l, f, bud!()));
        }
        let (mut again, mut got) = (Vec::new(), vec![0; n]);
        while let Some(c) = w.run(|| st.poll_data(1200, u64::MAX, bud!())) {
            got[c.off as usize..c.off as usize + c.data.len()].copy_from_slice(&c.data);
            again.push((c.off, c.data.len() as u64, c.fin));
        }
        assert_eq!(got, s);
        for &(o, l, f) in again.iter().rev() {
            w.call(o == 0, || st.on_data_acked(o, l, f, bud!()));
        }
        assert_eq!(st.state_exec(), SendState::DataRecvd);
    });
}

/// One write of n bytes sent 16 at a time, every other piece acknowledged, then reset and its range sets freed.
#[test]
fn send_reset_reap() {
    linear("send_reset_reap", 16384, |n, w| {
        let s = bytes(n);
        let mut st = SendStream::with_cap(n as u64, n);
        w.run(|| assert_eq!(st.write_b(&s, false, bud!()), Ok(())));
        let mut i = 0;
        while let Some(c) = w.run(|| st.poll_data(16, u64::MAX, bud!())) {
            if i % 2 == 1 {
                w.run(|| st.on_data_acked(c.off, c.data.len() as u64, false, bud!()));
            }
            i += 1;
        }
        w.probe(|| assert!(st.reset(3, bud!())));
        while st.has_td() {
            w.run(|| st.reap(4096, bud!()));
        }
    });
}

/// Transport parameters that never block n bytes on `streams` streams.
fn open_tp(streams: u64) -> TransportParams {
    let mut t = default_transport_params();
    t.initial_max_data = 1 << 30;
    t.initial_max_stream_data_bidi_remote = 1 << 20;
    t.initial_max_stream_data_bidi_local = 1 << 20;
    t.initial_max_stream_data_uni = 1 << 20;
    t.initial_max_streams_bidi = streams;
    t.initial_max_streams_uni = 3;
    t
}

/// One frame from the peer, the deliveries it leaves, and the application's poll of the events.
fn feed(w: &mut Meter, p: bool, s: &mut Streams, f: &Frame, got: &mut Vec<u8>) {
    let mut ev = byteq::list::List::new();
    w.call(p, || {
        assert_eq!(s.on_frame(f, &mut ev, bud!()), Ok(()));
        s.on_polled_all(&ev, bud!());
    });
    loop {
        for e in std::mem::replace(&mut ev, byteq::list::List::new()) {
            if let StreamEvent::Data { data, .. } = e {
                got.extend(data);
            }
        }
        if !s.stream_backlog() {
            return;
        }
        w.run(|| {
            s.deliver_some(4096, &mut ev, bud!());
            s.on_polled_all(&ev, bud!());
        });
    }
}

/// Polls 1200-byte frame batches until none is left.
fn poll(w: &mut Meter, p: bool, s: &mut Streams) -> List<Frame> {
    let mut all = Vec::new();
    loop {
        let mut out = byteq::list::List::new();
        w.call(p, || s.poll_frames(1200, &mut out, bud!()));
        if out.is_empty() {
            return all.into();
        }
        all.extend(out);
    }
}

/// The stream table's receive half: n bytes on one stream, one per frame, last byte first.
#[test]
fn streams_receive() {
    linear("streams_receive", 4096, |n, w| {
        let (b, mut got) = (bytes(n), Vec::new());
        let mut s = Streams::new(&open_tp(10), &open_tp(10), Tracked::assume_new());
        for o in (0..n).rev() {
            let f = Frame::Stream { stream_id: 0, offset: o as u64, data: vec![b[o]], fin: o + 1 == n };
            feed(w, o == 0, &mut s, &f, &mut got);
        }
        assert_eq!(got, b);
    });
}

/// The table's send half: n bytes written 16 at a time and polled, every frame lost, polled again and acknowledged.
#[test]
fn streams_send() {
    linear("streams_send", 4096, |n, w| {
        let b = bytes(n);
        let mut s = Streams::new(&open_tp(10), &open_tp(10), Tracked::assume_new());
        feed(w, false, &mut s, &Frame::Stream { stream_id: 0, offset: 0, data: vec![], fin: true }, &mut Vec::new());
        let mut sent = Vec::new();
        for o in (0..n).step_by(16) {
            let last = o + 16 == n;
            w.call(last, || assert_eq!(s.write_b(0, &b[o..o + 16], last, bud!()), Ok(())));
            w.run(|| s.flush_b(0, bud!()));
            sent.extend(poll(w, last, &mut s));
        }
        for (i, f) in sent.iter().enumerate() {
            w.call(i + 1 == sent.len(), || s.on_frame_lost_b(f, bud!()));
        }
        // Bytes the range gate held back go out once acknowledgements free it.
        let mut got = vec![0; n];
        loop {
            let again = poll(w, false, &mut s);
            if again.is_empty() {
                break;
            }
            for (i, f) in again.iter().enumerate() {
                if let Frame::Stream { stream_id: 0, offset, data, .. } = f {
                    got[*offset as usize..*offset as usize + data.len()].copy_from_slice(data);
                }
                w.call(i == 0, || s.on_frame_acked(f, bud!()));
            }
        }
        assert_eq!(got, b);
    });
}

/// n open streams with a one-byte request each, then answered one by one: the table's own work per stream. At most
/// `MAX_LOCAL_STREAMS` (100) can be open.
#[test]
fn streams_many() {
    linear("streams_many", 25, |n, w| {
        let mut s = Streams::new(&open_tp(n as u64), &open_tp(n as u64), Tracked::assume_new());
        let mut got = Vec::new();
        for i in 0..n as u64 {
            let f = Frame::Stream { stream_id: 4 * i, offset: 0, data: vec![i as u8], fin: true };
            feed(w, false, &mut s, &f, &mut got);
        }
        assert_eq!(got.len(), n);
        for i in 0..n as u64 {
            w.run(|| assert_eq!(s.write_b(4 * i, &[1], true, bud!()), Ok(())));
            let sent = poll(w, false, &mut s);
            assert!(sent.iter().any(|f| f == &Frame::Stream { stream_id: 4 * i, offset: 0, data: vec![1], fin: true }));
            for f in &sent {
                w.run(|| s.on_frame_acked(f, bud!()));
            }
        }
    });
}

use vstd::prelude::Tracked;
use quic::send_stream::*;

#[allow(non_snake_case)]
fn C(off: u64, data: &[u8], fin: bool, new_bytes: u64) -> Chunk {
    Chunk { off, data: data.to_vec(), fin, new_bytes }
}

#[test]
fn send_flow() {
    let mut s = SendStream::new(5);
    assert_eq!(s.write_b(b"abcdefgh", true, Tracked::assume_new()), Ok(()));
    assert_eq!(s.state_exec(), SendState::Ready);
    assert_eq!(s.poll_data(100, 100, Tracked::assume_new()), Some(C(0, b"abcde", false, 5)));
    assert_eq!(s.state_exec(), SendState::Send);
    assert_eq!(s.poll_data(100, 100, Tracked::assume_new()), None);
    s.on_max_stream_data(4);
    assert_eq!(s.max(), 5);
    s.on_max_stream_data(8);
    assert_eq!(s.poll_data(100, 100, Tracked::assume_new()), Some(C(5, b"fgh", true, 3)));
    assert_eq!(s.state_exec(), SendState::DataSent);
    assert_eq!(s.sent_end(), 8);
}

#[test]
fn conn_limited() {
    let mut s = SendStream::new(100);
    assert_eq!(s.write_b(b"abcdef", false, Tracked::assume_new()), Ok(()));
    assert_eq!(s.poll_data(100, 2, Tracked::assume_new()), Some(C(0, b"ab", false, 2)));
    assert_eq!(s.poll_data(100, 0, Tracked::assume_new()), None);
}

#[test]
fn fin_only() {
    let mut s = SendStream::new(0);
    assert_eq!(s.write_b(b"", true, Tracked::assume_new()), Ok(()));
    assert_eq!(s.poll_data(100, 0, Tracked::assume_new()), Some(C(0, b"", true, 0)));
    assert_eq!(s.state_exec(), SendState::DataSent);
}

/// A short piece goes whole or not at all: the room is short of the 6 bytes to the FIN.
#[test]
fn max_len_split() {
    let mut s = SendStream::new(100);
    assert_eq!(s.write_b(b"abcdef", true, Tracked::assume_new()), Ok(()));
    assert_eq!(s.poll_data(4, 100, Tracked::assume_new()), None);
    assert_eq!(s.poll_data(6, 100, Tracked::assume_new()), Some(C(0, b"abcdef", true, 6)));
}

/// A lost short piece is resent whole: no split below `FLOOR` (D10 (c)).
#[test]
fn retransmit_same_bytes() {
    let mut s = SendStream::new(100);
    assert_eq!(s.write_b(b"abcdef", true, Tracked::assume_new()), Ok(()));
    assert_eq!(s.poll_data(100, 100, Tracked::assume_new()), Some(C(0, b"abcdef", true, 6)));
    s.on_data_lost(0, 6, true, Tracked::assume_new());
    assert_eq!(s.poll_data(4, 0, Tracked::assume_new()), None);
    assert_eq!(s.poll_data(6, 0, Tracked::assume_new()), Some(C(0, b"abcdef", true, 0)));
    s.on_data_acked(0, 6, true, Tracked::assume_new());
    assert_eq!(s.state_exec(), SendState::DataRecvd);
    assert_eq!(s.poll_data(100, 100, Tracked::assume_new()), None);
}

#[test]
fn all_acks_required() {
    let mut s = SendStream::new(100);
    assert_eq!(s.write_b(b"ab", false, Tracked::assume_new()), Ok(()));
    s.flush();
    assert_eq!(s.poll_data(100, 100, Tracked::assume_new()), Some(C(0, b"ab", false, 2)));
    assert_eq!(s.write_b(b"cd", true, Tracked::assume_new()), Ok(()));
    assert_eq!(s.poll_data(100, 100, Tracked::assume_new()), Some(C(2, b"cd", true, 2)));
    s.on_data_acked(2, 2, true, Tracked::assume_new());
    assert_eq!(s.state_exec(), SendState::DataSent);
    s.on_data_acked(0, 2, false, Tracked::assume_new());
    assert_eq!(s.state_exec(), SendState::DataRecvd);
}

#[test]
fn reset_stops_stream() {
    let mut s = SendStream::new(100);
    assert_eq!(s.write_b(b"abcdef", false, Tracked::assume_new()), Ok(()));
    // Three bytes of connection credit: a credit cut ends a short piece.
    assert_eq!(s.poll_data(100, 3, Tracked::assume_new()), Some(C(0, b"abc", false, 3)));
    assert!(s.reset(9, Tracked::assume_new()));
    assert_eq!(s.state_exec(), SendState::ResetSent);
    assert_eq!(s.poll_data(100, 100, Tracked::assume_new()), None);
    assert_eq!(s.pending_reset(), Some((9, 3)));
    s.commit_reset();
    assert_eq!(s.pending_reset(), None);
    s.on_data_lost(0, 3, false, Tracked::assume_new());
    assert_eq!(s.poll_data(100, 100, Tracked::assume_new()), None);
    assert_eq!(s.write_b(b"x", false, Tracked::assume_new()), Err(()));
    s.on_reset_lost();
    assert_eq!(s.pending_reset(), Some((9, 3)));
    s.commit_reset();
    s.on_reset_acked();
    assert_eq!(s.state_exec(), SendState::ResetRecvd);
    assert!(!s.reset(1, Tracked::assume_new()));
}

#[test]
fn stop_sending_forces_reset() {
    let mut s = SendStream::new(100);
    assert!(s.on_stop_sending(5, Tracked::assume_new()));
    assert_eq!(s.pending_reset(), Some((5, 0)));

    let mut s = SendStream::new(100);
    assert_eq!(s.write_b(b"ab", true, Tracked::assume_new()), Ok(()));
    assert!(s.poll_data(100, 100, Tracked::assume_new()).is_some());
    assert_eq!(s.state_exec(), SendState::DataSent);
    assert!(s.on_stop_sending(6, Tracked::assume_new()));
    assert_eq!(s.pending_reset(), Some((6, 2)));

    let mut s = SendStream::new(100);
    assert_eq!(s.write_b(b"ab", true, Tracked::assume_new()), Ok(()));
    assert!(s.poll_data(100, 100, Tracked::assume_new()).is_some());
    s.on_data_acked(0, 2, true, Tracked::assume_new());
    assert_eq!(s.state_exec(), SendState::DataRecvd);
    assert!(!s.on_stop_sending(7, Tracked::assume_new()));
    assert_eq!(s.pending_reset(), None);

    let mut s = SendStream::new(100);
    assert!(s.reset(1, Tracked::assume_new()));
    assert!(!s.on_stop_sending(8, Tracked::assume_new()));
}

#[test]
fn write_rules() {
    let mut s = SendStream::new(100);
    assert_eq!(s.write_b(b"a", true, Tracked::assume_new()), Ok(()));
    assert_eq!(s.write_b(b"b", false, Tracked::assume_new()), Err(()));
    assert_eq!(s.write_b(b"", true, Tracked::assume_new()), Err(()));
}

#[test]
fn next_off_tracks_poll() {
    let mut s = SendStream::new(100);
    assert_eq!(s.write_b(b"abcd", false, Tracked::assume_new()), Ok(()));
    s.flush();
    assert_eq!(s.next_off(Tracked::assume_new()), Some(0));
    assert_eq!(s.poll_data(100, 100, Tracked::assume_new()), Some(C(0, b"abcd", false, 4)));
    assert_eq!(s.next_off(Tracked::assume_new()), None);
    s.on_data_lost(0, 4, false, Tracked::assume_new());
    assert_eq!(s.next_off(Tracked::assume_new()), Some(0));
    assert_eq!(s.poll_data(100, 100, Tracked::assume_new()), Some(C(0, b"abcd", false, 0)));
    assert_eq!(s.write_b(b"ef", true, Tracked::assume_new()), Ok(()));
    assert_eq!(s.next_off(Tracked::assume_new()), Some(4));
    assert_eq!(s.poll_data(100, 100, Tracked::assume_new()), Some(C(4, b"ef", true, 2)));
    assert_eq!(s.next_off(Tracked::assume_new()), None);
    assert!(s.reset(0, Tracked::assume_new()));
    assert_eq!(s.next_off(Tracked::assume_new()), None);
}

/// Sends everything at room `m`, returning the pieces in order.
fn send_all(s: &mut SendStream, m: u64) -> Vec<(u64, u64)> {
    let mut v = Vec::new();
    while let Some(c) = s.poll_data(m, u64::MAX, Tracked::assume_new()) {
        v.push((c.off, c.data.len() as u64));
    }
    v
}

#[test]
fn ack_releases_capacity() {
    // Everything written is acked: the send buffer keeps no allocation.
    const W: usize = STREAM_SEND_CAP;
    let mut s = SendStream::with_cap(W as u64, W);
    assert_eq!(s.write_b(&vec![7u8; W], true, Tracked::assume_new()), Ok(()));
    assert!(s.buf_capacity() >= W);
    let p = send_all(&mut s, 1200);
    let (lo, hi) = p.split_at(p.len() / 2);
    for (i, &(o, n)) in hi.iter().enumerate() {
        s.on_data_acked(o, n, i == hi.len() - 1, Tracked::assume_new());
    }
    assert!(s.buf_capacity() >= W / 2);
    for &(o, n) in lo {
        s.on_data_acked(o, n, false, Tracked::assume_new());
    }
    assert_eq!(s.state_exec(), SendState::DataRecvd);
    assert_eq!(s.buf_capacity(), 0);
}

/// A lost range of 600 is cut only leaving both parts at least `FLOOR`; one of 400 goes whole or not at all; a `None`
/// sends no new byte either (D10 (c)).
#[test]
fn floor_skips_small_room() {
    let mut s = SendStream::new(1 << 20);
    assert_eq!(s.write_b(&[1; 600], false, Tracked::assume_new()), Ok(()));
    assert_eq!(send_all(&mut s, 600), vec![(0, 600)]);
    s.on_data_lost(0, 600, false, Tracked::assume_new());
    assert_eq!(s.poll_data(255, u64::MAX, Tracked::assume_new()), None);
    let c = s.poll_data(300, u64::MAX, Tracked::assume_new()).unwrap();
    assert_eq!((c.off, c.data.len()), (0, 300));
    assert_eq!(s.range_sets().1, vec![(300, 600)]);

    let mut s = SendStream::new(1 << 20);
    assert_eq!(s.write_b(&[1; 1000], false, Tracked::assume_new()), Ok(()));
    let c = s.poll_data(400, u64::MAX, Tracked::assume_new()).unwrap();
    assert_eq!((c.off, c.data.len()), (0, 400));
    s.on_data_lost(0, 400, false, Tracked::assume_new());
    assert_eq!(s.poll_data(300, u64::MAX, Tracked::assume_new()), None);
    assert_eq!(s.sent_end(), 400);
    let c = s.poll_data(400, u64::MAX, Tracked::assume_new()).unwrap();
    assert_eq!((c.off, c.data.len()), (0, 400));
}

/// Tiny writes wait for a flush point or `FLOOR` bytes: nine 10-byte writes send nothing until `flush`, then go as one
/// piece; 300 unflushed bytes go at once.
#[test]
fn small_writes_coalesce() {
    let mut s = SendStream::new(1 << 20);
    for _ in 0..9 {
        assert_eq!(s.write_b(&[2; 10], false, Tracked::assume_new()), Ok(()));
        assert_eq!(s.poll_data(1200, u64::MAX, Tracked::assume_new()), None);
    }
    s.flush();
    assert_eq!(send_all(&mut s, 1200), vec![(0, 90)]);
    let mut s = SendStream::new(1 << 20);
    assert_eq!(s.write_b(&[2; 300], false, Tracked::assume_new()), Ok(()));
    assert_eq!(send_all(&mut s, 1200), vec![(0, 300)]);
}

/// Flushed bytes never wait behind an unflushed tail (review M1).
#[test]
fn flush_point_before_tail() {
    let mut s = SendStream::new(1 << 20);
    assert_eq!(s.write_b(&[3; 100], false, Tracked::assume_new()), Ok(()));
    s.flush();
    assert_eq!(s.write_b(&[3; 50], false, Tracked::assume_new()), Ok(()));
    assert_eq!(send_all(&mut s, 1200), vec![(0, 100)]);
}

/// At most `MAX_FLUSH` short pieces open: the fifth waits until the first one's ACK closes its slot; a lone FIN needs
/// no slot.
#[test]
fn flush_slots_cap() {
    let mut s = SendStream::new(1 << 20);
    let mut sent = Vec::new();
    for _ in 0..5 {
        assert_eq!(s.write_b(&[4; 10], false, Tracked::assume_new()), Ok(()));
        s.flush();
        sent.extend(send_all(&mut s, 1200));
    }
    assert_eq!(sent, vec![(0, 10), (10, 10), (20, 10), (30, 10)]);
    s.on_data_acked(0, 10, false, Tracked::assume_new());
    assert_eq!(send_all(&mut s, 1200), vec![(40, 10)]);
    assert_eq!(s.write_b(&[], true, Tracked::assume_new()), Ok(()));
    assert_eq!(s.poll_data(1200, u64::MAX, Tracked::assume_new()), Some(C(50, b"", true, 0)));
}

/// A credit cut ends a short piece, which takes a slot: four such pieces and the fifth waits.
#[test]
fn credit_cut_short_piece() {
    let mut s = SendStream::new(100);
    assert_eq!(s.write_b(&[5; 1000], false, Tracked::assume_new()), Ok(()));
    assert_eq!(send_all(&mut s, 1200), vec![(0, 100)]);
    for (k, m) in [110u64, 120, 130].into_iter().enumerate() {
        s.on_max_stream_data(m);
        assert_eq!(send_all(&mut s, 1200), vec![(100 + 10 * k as u64, 10)]);
    }
    s.on_max_stream_data(140);
    assert_eq!(s.poll_data(1200, u64::MAX, Tracked::assume_new()), None);
}

/// A seeded xorshift: the same run every time.
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
}

/// Each byte of `[acked_base, sent_end)` lies in exactly one of acked, lost and in flight, and none outside it.
fn partition_ok(s: &SendStream, written: u64) {
    let (a, l, f) = s.range_sets();
    let base = written - s.buffered() as u64;
    let mut seen = std::collections::BTreeMap::new();
    for (k, v) in [a, l, f].iter().enumerate() {
        for &(x, y) in v {
            for b in x..y {
                assert!(seen.insert(b, k).is_none(), "byte {b} in two sets");
            }
        }
    }
    assert_eq!(seen.len() as u64, s.sent_end() - base, "bytes outside the sets");
    assert!(seen.keys().all(|&b| base <= b && b < s.sent_end()));
}

/// Seeded writes, polls at random rooms, ACKs and losses of random pieces in flight: after every call the partition
/// holds, an acknowledged byte never shows up lost again, and the stream reaches Data Recvd.
#[test]
fn partition_never_forgets() {
    let mut rng = Rng(0x8a_9b2);
    let mut s = SendStream::with_cap(1 << 20, 1 << 17);
    let mut written = 0u64;
    let mut acked = std::collections::BTreeSet::new();
    for step in 0..4000 {
        match rng.below(6) {
            0 if written < 60_000 => {
                let n = 1 + rng.below(700);
                assert_eq!(s.write_b(&vec![6; n as usize], false, Tracked::assume_new()), Ok(()));
                written += n;
                if rng.below(2) == 0 {
                    s.flush();
                }
            },
            1 | 2 => {
                let _ = s.poll_data(1 + rng.below(1400), u64::MAX, Tracked::assume_new());
            },
            3 | 4 | 5 => {
                let f = s.range_sets().2;
                if !f.is_empty() {
                    let (x, y) = f[rng.below(f.len() as u64) as usize];
                    if rng.below(3) == 0 {
                        s.on_data_lost(x, y - x, false, Tracked::assume_new());
                    } else {
                        s.on_data_acked(x, y - x, false, Tracked::assume_new());
                        acked.extend(x..y);
                    }
                }
            },
            _ => {},
        }
        partition_ok(&s, written);
        for &(x, y) in &s.range_sets().1 {
            assert!((x..y).all(|b| !acked.contains(&b)), "step {step}: acked byte lost again");
        }
    }
    assert_eq!(s.write_b(&[], true, Tracked::assume_new()), Ok(()));
    while s.state_exec() != SendState::DataRecvd {
        let _ = send_all(&mut s, 1200);
        for (x, y) in s.range_sets().2 {
            s.on_data_acked(x, y - x, y == written, Tracked::assume_new());
        }
        if s.range_sets().2.is_empty() && s.sent_end() == written {
            s.on_data_acked(written, 0, true, Tracked::assume_new());
        }
        partition_ok(&s, written);
    }
}

/// The selective-ACK adversary (9b2 ruling 11's experiment): 64 KiB sent in 1200-byte pieces, all lost; each round
/// polls with rooms 1..8 (each `None`: the floor) then 1200, acknowledges every other piece in flight and loses the
/// rest (parity over all pieces); after 8 rounds everything is acknowledged. After every call the three sets hold at
/// most `buffered()/256 + 4` entries (D10 (d)).
#[test]
fn send_ranges_bounded_under_selective_acks() {
    const W: usize = 64 << 10;
    let mut s = SendStream::with_cap(W as u64, W);
    assert_eq!(s.write_b(&vec![8u8; W], true, Tracked::assume_new()), Ok(()));
    let bound = |s: &SendStream| {
        let (a, l, f) = s.range_counts();
        assert!(a + l + f <= s.buffered() / 256 + 4, "{a} + {l} + {f} > {} / 256 + 4", s.buffered());
    };
    for (o, n) in send_all(&mut s, 1200) {
        s.on_data_lost(o, n, o + n == W as u64, Tracked::assume_new());
        bound(&s);
    }
    let mut parity = 0u64;
    for round in 0..8u64 {
        assert_eq!(s.poll_data(1 + round, u64::MAX, Tracked::assume_new()), None);
        bound(&s);
        while s.poll_data(1200, u64::MAX, Tracked::assume_new()).is_some() {
            bound(&s);
        }
        for (x, y) in s.range_sets().2 {
            parity += 1;
            if parity % 2 == 0 {
                s.on_data_acked(x, y - x, y == W as u64, Tracked::assume_new());
            } else {
                s.on_data_lost(x, y - x, y == W as u64, Tracked::assume_new());
            }
            bound(&s);
        }
    }
    while s.state_exec() != SendState::DataRecvd {
        for (o, n) in send_all(&mut s, 1200) {
            s.on_data_acked(o, n, o + n == W as u64, Tracked::assume_new());
            bound(&s);
        }
    }
}

/// The `MAX_SEND_RANGES` gate really closing (a throttle on new data, D10 (d)): 64 KiB sent as 130 pieces of 256 bytes,
/// the 65 odd ones acknowledged, so 65 acked ranges: no new byte goes while unsent bytes remain. Acknowledging pieces 0
/// and 2 drops the prefix to 63 acked ranges, and new bytes go again.
#[test]
fn range_gate_closes() {
    const W: usize = 64 << 10;
    let mut s = SendStream::with_cap(W as u64, W);
    assert_eq!(s.write_b(&vec![9u8; W], true, Tracked::assume_new()), Ok(()));
    let mut p = Vec::new();
    for _ in 0..130 {
        let c = s.poll_data(256, u64::MAX, Tracked::assume_new()).unwrap();
        p.push((c.off, c.data.len() as u64));
    }
    assert!(p.iter().all(|&(_, n)| n == 256));
    for &(o, n) in p.iter().skip(1).step_by(2) {
        s.on_data_acked(o, n, false, Tracked::assume_new());
    }
    assert_eq!(s.range_counts().0, 65);
    assert!(s.sent_end() < W as u64);
    assert_eq!(s.poll_data(1200, u64::MAX, Tracked::assume_new()), None);
    s.on_data_acked(p[0].0, p[0].1, false, Tracked::assume_new());
    s.on_data_acked(p[2].0, p[2].1, false, Tracked::assume_new());
    assert_eq!(s.range_counts().0, 63);
    let c = s.poll_data(1200, u64::MAX, Tracked::assume_new()).unwrap();
    assert_eq!(c.off, 130 * 256);
}

/// A stream of `w` bytes sent in `FLOOR`-byte pieces, odd pieces acknowledged and even ones lost: about `w / 256` nodes
/// in its acked and lost sets.
fn ranged(w: usize) -> SendStream {
    let mut s = SendStream::with_cap(w as u64, w);
    assert_eq!(s.write_b(&vec![5u8; w], false, Tracked::assume_new()), Ok(()));
    let mut p = Vec::new();
    while let Some(c) = s.poll_data(256, u64::MAX, Tracked::assume_new()) {
        p.push((c.off, c.data.len() as u64));
    }
    for (i, &(o, n)) in p.iter().enumerate() {
        if i % 2 == 1 {
            s.on_data_acked(o, n, false, Tracked::assume_new());
        } else {
            s.on_data_lost(o, n, false, Tracked::assume_new());
        }
    }
    s
}

/// D10 (e), Review Focus 7: `reset` moves the stream's thousands of acked and lost ranges to its teardown slot whole
/// (its own sets empty at once), and `reap(4096)` frees them, each call fewer, at least one node per call.
#[test]
fn reset_moves_trees() {
    let mut s = ranged(1 << 20);
    let (a, l, f) = s.range_counts();
    assert!(a >= 2000 && l >= 2000 && f == 0, "{a} acked, {l} lost, {f} in flight");
    assert!(s.reset(3, Tracked::assume_new()));
    assert_eq!(s.range_counts(), (0, 0, 0));
    assert_eq!(s.td_len(), a + l);
    assert!(s.has_td());
    let mut calls = 0;
    while s.has_td() {
        let before = s.td_len();
        let _ = s.reap(4096, Tracked::assume_new());
        assert!(s.td_len() < before);
        calls += 1;
    }
    assert_eq!(s.td_len(), 0);
    // `pop_some`'s budget: `(4096 - 1) / (6·(h + 1) + 1)` nodes per call at height h, at least 1.
    assert!(calls >= 2 && calls < a + l, "{calls} calls for {} nodes", a + l);
    assert!(!s.reset(4, Tracked::assume_new()));
}

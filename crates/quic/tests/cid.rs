//! Phase 3d connection IDs: our issued CIDs (limits, uniqueness, RETIRE_CONNECTION_ID rules)
//! and the peer's CIDs (NEW_CONNECTION_ID semantics, Retire Prior To, limits, reset tokens).
use quic::cid::*;
use quic::codes::{CONNECTION_ID_LIMIT_ERROR, PROTOCOL_VIOLATION};
use quic::frame::Frame;
use quic::stateless::reset_token;
use vstd::prelude::Tracked;

#[allow(non_snake_case)]
fn T(x: u8) -> [u8; 16] {
    [x; 16]
}

#[allow(non_snake_case)]
fn R(x: u8) -> [u8; 24] {
    [x; 24]
}

const A: [u8; 8] = [0xa1; 8];
const B: [u8; 8] = [0xb1; 8];

fn local() -> LocalCids {
    LocalCids::new([0xa0; 8], &KEY).0
}

/// The static key of `local`'s reset tokens.
const KEY: [u8; 16] = [0x5c; 16];

fn peer() -> PeerCids {
    PeerCids::new(&[0xc0; 8])
}

#[allow(non_snake_case)]
fn N(p: &mut PeerCids, seq: u64, rpt: u64, cid: &[u8], tok: [u8; 16]) -> Result<(), u64> {
    p.on_new_cid(seq, rpt, cid, tok, 2, Tracked::assume_new())
}

fn ncid(seq: u64, x: u8) -> Frame {
    Frame::NewConnectionId { seq, retire_prior_to: 0, cid: vec![x; 8], reset_token: reset_token(&KEY, &[x; 8]).0 }
}

/// Sends every pending NEW_CONNECTION_ID frame.
fn send_all(l: &mut LocalCids) -> Vec<Frame> {
    let mut v = Vec::new();
    while let Some(f) = l.pending_frame(Tracked::assume_new()) {
        v.push(f);
        l.commit_pending();
    }
    v
}

/// Commits every pending RETIRE_CONNECTION_ID frame and returns their sequence numbers.
fn retires(p: &mut PeerCids) -> Vec<u64> {
    let mut v = Vec::new();
    while let Some(f) = p.pending_retire() {
        match f {
            Frame::RetireConnectionId(s) => v.push(s),
            _ => panic!("not a RETIRE_CONNECTION_ID"),
        }
        p.commit_retire();
    }
    v
}

fn seqs_active(p: &PeerCids, cids: &[[u8; 8]]) -> Vec<bool> {
    cids.iter().map(|c| p.is_active(c, Tracked::assume_new())).collect()
}

#[test]
fn issue_sequence() {
    let mut l = local();
    assert_eq!(l.active_len(), 1);
    assert!(l.issue(&R(1), 4, Tracked::assume_new()));
    assert_eq!(l.pending_frame(Tracked::assume_new()), Some(ncid(1, 1)));
    assert!(l.issue(&R(2), 4, Tracked::assume_new()));
    assert!(l.issue(&R(3), 4, Tracked::assume_new()));
    assert!(!l.issue(&R(4), 4, Tracked::assume_new()));
    assert_eq!(l.active_len(), 4);
    assert_eq!(send_all(&mut l), vec![ncid(1, 1), ncid(2, 2), ncid(3, 3)]);
    let mut l = local();
    assert!(l.issue(&R(1), 2, Tracked::assume_new()));
    assert!(!l.issue(&R(2), 2, Tracked::assume_new()));
    // ISSUE_CAP_ACTIVE binds even when the peer allows more.
    let mut l = local();
    for x in 1..=3 {
        assert!(l.issue(&R(x), 8, Tracked::assume_new()));
    }
    assert!(!l.issue(&R(4), 8, Tracked::assume_new()));
}

#[test]
fn no_reissue() {
    let mut l = local();
    let mut r = [9u8; 24];
    r[..8].copy_from_slice(&[0xa0; 8]);
    assert!(!l.issue(&r, 4, Tracked::assume_new()));
    assert!(l.issue(&R(1), 4, Tracked::assume_new()));
    assert_eq!(l.seq_of(&[1; 8], Tracked::assume_new()), Some(1));
    assert_eq!(l.seq_of(&[0xa0; 8], Tracked::assume_new()), Some(0));
    assert_eq!(l.seq_of(&[9; 8], Tracked::assume_new()), None);
}

#[test]
fn retire_rules() {
    let mut l = local();
    assert!(l.issue(&R(1), 4, Tracked::assume_new()));
    assert!(l.issue(&R(2), 4, Tracked::assume_new()));
    // Issued but never sent (preflight I3).
    assert_eq!(l.on_retire(2, &[0xff; 8], Tracked::assume_new()), Err(PROTOCOL_VIOLATION));
    assert_eq!(l.on_retire(1, &[0xff; 8], Tracked::assume_new()), Err(PROTOCOL_VIOLATION));
    assert_eq!(send_all(&mut l).len(), 2);
    assert_eq!(l.on_retire(5, &[0xff; 8], Tracked::assume_new()), Err(PROTOCOL_VIOLATION));
    assert_eq!(l.on_retire(1, &[1; 8], Tracked::assume_new()), Err(PROTOCOL_VIOLATION));
    assert!(l.is_active(&[1; 8], Tracked::assume_new()));
    assert_eq!(l.on_retire(1, &[0xa0; 8], Tracked::assume_new()), Ok(Some([1; 8])));
    assert_eq!(l.on_retire(1, &[0xa0; 8], Tracked::assume_new()), Ok(None));
    assert!(!l.is_active(&[1; 8], Tracked::assume_new()));
    assert!(l.is_active(&[2; 8], Tracked::assume_new()));
    assert!(l.is_active(&[0xa0; 8], Tracked::assume_new()));
    assert_eq!(l.active_len(), 2);
}

#[test]
fn lifetime_cap() {
    let mut l = local();
    for s in 1..=15u8 {
        assert!(l.issue(&R(s), 4, Tracked::assume_new()), "issue {s}");
        assert_eq!(send_all(&mut l), vec![ncid(s as u64, s)]);
        assert_eq!(l.on_retire(s as u64, &[0xa0; 8], Tracked::assume_new()), Ok(Some([s; 8])));
    }
    assert!(!l.issue(&R(16), 4, Tracked::assume_new()));
    assert_eq!(l.active_len(), 1);
}

#[test]
fn lost_frame_repends_once() {
    let mut l = local();
    assert!(l.issue(&R(1), 4, Tracked::assume_new()));
    assert_eq!(send_all(&mut l).len(), 1);
    l.on_frame_lost(1, Tracked::assume_new());
    l.on_frame_lost(1, Tracked::assume_new());
    l.on_frame_lost(0, Tracked::assume_new());
    assert_eq!(send_all(&mut l), vec![ncid(1, 1)]);
    assert_eq!(l.on_retire(1, &[0xa0; 8], Tracked::assume_new()), Ok(Some([1; 8])));
    l.on_frame_lost(1, Tracked::assume_new());
    assert_eq!(l.pending_frame(Tracked::assume_new()), None);
    // A pending frame whose CID the peer retires is never sent.
    assert!(l.issue(&R(2), 4, Tracked::assume_new()));
    assert_eq!(send_all(&mut l).len(), 1);
    l.on_frame_lost(2, Tracked::assume_new());
    assert_eq!(l.on_retire(2, &[0xa0; 8], Tracked::assume_new()), Ok(Some([2; 8])));
    assert_eq!(l.pending_frame(Tracked::assume_new()), None);
}

#[test]
fn zero_length_peer() {
    let mut p = PeerCids::new(&[]);
    assert_eq!(p.on_new_cid(1, 0, &[1; 8], T(1), 2, Tracked::assume_new()), Err(PROTOCOL_VIOLATION));
    assert_eq!(p.current(Tracked::assume_new()), &[] as &[u8]);
}

#[test]
fn limit() {
    let mut p = peer();
    assert_eq!(N(&mut p, 1, 0, &[1; 8], T(1)), Ok(()));
    assert_eq!(N(&mut p, 2, 0, &[2; 8], T(2)), Err(CONNECTION_ID_LIMIT_ERROR));
    // Nothing changed on the error (preflight I4).
    assert!(!p.is_active(&[2; 8], Tracked::assume_new()));
    assert_eq!(p.pending_retire(), None);
    assert_eq!(N(&mut p, 2, 1, &[2; 8], T(2)), Ok(()));
}

#[test]
fn limit_after_retire() {
    let mut p = peer();
    assert_eq!(N(&mut p, 1, 0, &A, T(1)), Ok(()));
    assert_eq!(N(&mut p, 2, 1, &B, T(2)), Ok(()));
    assert_eq!(seqs_active(&p, &[[0xc0; 8], A, B]), vec![false, true, true]);
    assert_eq!(p.pending_retire(), Some(Frame::RetireConnectionId(0)));
}

#[test]
fn rpt_switches_current() {
    let mut p = peer();
    assert_eq!(p.current(Tracked::assume_new()), &[0xc0; 8]);
    assert_eq!(N(&mut p, 1, 1, &A, T(1)), Ok(()));
    assert_eq!(p.current(Tracked::assume_new()), &A);
    assert_eq!(N(&mut p, 2, 2, &B, T(2)), Ok(()));
    assert_eq!(p.current(Tracked::assume_new()), &B);
    assert_eq!(retires(&mut p), vec![0, 1]);
    assert_eq!(p.largest_rpt(), 2);
}

#[test]
fn retire_of_used_non_current() {
    // current stays put while a CID another destination uses is retired (the 3d2 I2 hook).
    let mut p = peer();
    assert_eq!(N(&mut p, 2, 1, &B, T(2)), Ok(()));
    assert_eq!(p.current(Tracked::assume_new()), &B);
    assert_eq!(N(&mut p, 1, 0, &A, T(1)), Ok(()));
    assert_eq!(p.use_next(Tracked::assume_new()), Some(A.to_vec()));
    assert_eq!(p.use_next(Tracked::assume_new()), None);
    assert_eq!(p.on_new_cid(4, 2, &[4; 8], T(4), 3, Tracked::assume_new()), Ok(()));
    assert_eq!(p.current(Tracked::assume_new()), &B);
    assert!(!p.is_active(&A, Tracked::assume_new()));
    assert_eq!(retires(&mut p), vec![0, 1]);
}

#[test]
fn duplicate_ok() {
    let mut p = peer();
    assert_eq!(N(&mut p, 1, 0, &A, T(1)), Ok(()));
    assert_eq!(N(&mut p, 1, 0, &A, T(1)), Ok(()));
    assert_eq!(N(&mut p, 1, 0, &B, T(1)), Err(PROTOCOL_VIOLATION));
    assert_eq!(N(&mut p, 1, 0, &A, T(9)), Err(PROTOCOL_VIOLATION));
    let mut p = peer();
    assert_eq!(N(&mut p, 1, 0, &A, T(1)), Ok(()));
    assert_eq!(N(&mut p, 3, 0, &A, T(3)), Err(PROTOCOL_VIOLATION));
    let mut p = peer();
    assert_eq!(N(&mut p, 1, 0, &A, T(1)), Ok(()));
    assert_eq!(N(&mut p, 2, 1, &B, T(1)), Err(PROTOCOL_VIOLATION));
    // The handshake CID under a new sequence number.
    let mut p = peer();
    assert_eq!(N(&mut p, 1, 0, &[0xc0; 8], T(1)), Err(PROTOCOL_VIOLATION));
}

#[test]
fn repeat_with_higher_rpt_retires() {
    let mut p = peer();
    assert_eq!(N(&mut p, 1, 0, &A, T(1)), Ok(()));
    assert_eq!(N(&mut p, 2, 0, &B, T(2)), Err(CONNECTION_ID_LIMIT_ERROR));
    // The same frame again, now with Retire Prior To 1: seq 0 is retired (§5.1.2).
    assert_eq!(N(&mut p, 1, 1, &A, T(1)), Ok(()));
    assert_eq!(p.largest_rpt(), 1);
    assert_eq!(p.current(Tracked::assume_new()), &A);
    assert!(p.is_active(&A, Tracked::assume_new()));
    assert!(!p.is_active(&[0xc0; 8], Tracked::assume_new()));
    assert_eq!(p.pending_retire(), Some(Frame::RetireConnectionId(0)));
    // Repeating it again changes nothing more.
    assert_eq!(N(&mut p, 1, 1, &A, T(1)), Ok(()));
    assert_eq!(N(&mut p, 1, 0, &A, T(1)), Ok(()));
    assert_eq!(retires(&mut p), vec![0]);
    assert_eq!(p.largest_rpt(), 1);
    // Room was made: a new CID fits now.
    assert_eq!(N(&mut p, 2, 0, &B, T(2)), Ok(()));
}

#[test]
fn non_increasing_rpt() {
    let mut p = peer();
    assert_eq!(N(&mut p, 1, 1, &A, T(1)), Ok(()));
    assert_eq!(retires(&mut p), vec![0]);
    assert_eq!(N(&mut p, 2, 0, &B, T(2)), Ok(()));
    assert_eq!(p.pending_retire(), None);
    assert_eq!(seqs_active(&p, &[A, B]), vec![true, true]);
    assert_eq!(p.largest_rpt(), 1);
}

#[test]
fn seq_below_rpt() {
    // Retire Prior To 2 retires seqs 0 and 1 at once, seq 1 before it ever arrives; a late or
    // replayed seq 1 is then already retired (§19.15 "unless it has already done so").
    let mut p = peer();
    assert_eq!(N(&mut p, 2, 2, &B, T(2)), Ok(()));
    assert_eq!(p.pending_retire(), Some(Frame::RetireConnectionId(0)));
    assert_eq!(N(&mut p, 1, 0, &A, T(1)), Ok(()));
    assert!(!p.is_active(&A, Tracked::assume_new()));
    assert_eq!(N(&mut p, 1, 0, &A, T(1)), Ok(()));
    p.commit_retire();
    assert_eq!(p.pending_retire(), Some(Frame::RetireConnectionId(1)));
    p.commit_retire();
    assert_eq!(p.pending_retire(), None);
    assert_eq!(N(&mut p, 1, 0, &A, T(1)), Ok(()));
    assert_eq!(p.pending_retire(), None);
    p.retire_acked(1, Tracked::assume_new());
    assert_eq!(N(&mut p, 1, 0, &A, T(1)), Ok(()));
    assert_eq!(p.pending_retire(), None);
}

#[test]
fn replay_of_retired_seq_with_many_owed() {
    // Review Important 1: a byte-identical replay is never a connection error (§19.15).
    let mut p = peer();
    assert_eq!(N(&mut p, 1, 0, &A, T(1)), Ok(()));
    assert_eq!(N(&mut p, 2, 2, &B, T(2)), Ok(()));
    p.commit_retire();
    p.commit_retire();
    p.retire_acked(1, Tracked::assume_new());
    // Seq 0 unacknowledged and 2..=17 owed: 17, more than the 16 that may go unacknowledged. No error: one waits.
    for k in 3..=18u8 {
        assert_eq!(N(&mut p, k as u64, k as u64, &[k; 8], T(k)), Ok(()), "k = {k}");
    }
    assert_eq!(N(&mut p, 1, 0, &A, T(1)), Ok(()));
    assert_eq!(N(&mut p, 2, 2, &B, T(2)), Ok(()));
    assert_eq!(retires(&mut p), (2..=16).collect::<Vec<u64>>());
    assert_eq!(p.current(Tracked::assume_new()), &[18; 8]);
    p.retire_acked(0, Tracked::assume_new());
    assert_eq!(retires(&mut p), vec![17]);
}

#[test]
fn rpt_jump_retires_unseen() {
    let mut p = peer();
    // Retire Prior To 3 retires 0, 1 and 2 at once; 1 and 2 were never received.
    assert_eq!(N(&mut p, 3, 3, &[3; 8], T(3)), Ok(()));
    assert_eq!(retires(&mut p), vec![0, 1, 2]);
    // Their late NEW_CONNECTION_ID frames are already retired: nothing more is queued.
    assert_eq!(N(&mut p, 1, 0, &A, T(1)), Ok(()));
    assert_eq!(N(&mut p, 2, 1, &B, T(2)), Ok(()));
    assert_eq!(p.pending_retire(), None);
    assert!(!p.is_active(&A, Tracked::assume_new()) && !p.is_active(&B, Tracked::assume_new()));
    for s in 0..3 {
        p.retire_acked(s, Tracked::assume_new());
    }
    // A jump by any number is no error (§5.1.2 MAY): 16 = 2 * PEER_CID_CAP go, and each acknowledgment lets one more go.
    assert_eq!(N(&mut p, 1000, 1000, &[20; 8], T(20)), Ok(()));
    assert_eq!(p.largest_rpt(), 1000);
    assert!(!p.is_active(&[3; 8], Tracked::assume_new()));
    assert_eq!(p.current(Tracked::assume_new()), &[20; 8]);
    let mut went = Vec::new();
    loop {
        let now = retires(&mut p);
        if now.is_empty() {
            break;
        }
        assert!(now.len() <= 16);
        for s in &now {
            p.retire_acked(*s, Tracked::assume_new());
        }
        went.extend(now);
    }
    assert_eq!(went, (3..1000).collect::<Vec<u64>>());
    assert!(p.retire_capacity() <= 33);
}

#[test]
fn retire_lost_requeues() {
    let mut p = peer();
    assert_eq!(N(&mut p, 1, 1, &A, T(1)), Ok(()));
    assert_eq!(retires(&mut p), vec![0]);
    p.retire_lost(0, Tracked::assume_new());
    p.retire_lost(0, Tracked::assume_new());
    assert_eq!(retires(&mut p), vec![0]);
    p.retire_acked(0, Tracked::assume_new());
    p.retire_lost(0, Tracked::assume_new());
    assert_eq!(p.pending_retire(), None);
}

#[test]
fn retire_backlog() {
    let mut p = peer();
    // 2 * PEER_CID_CAP = 16 retirements may go unacknowledged, whatever local_limit (2 here); the 17th waits.
    for k in 1..=17u8 {
        assert_eq!(p.on_new_cid(k as u64, k as u64, &[k; 8], T(k), 2, Tracked::assume_new()), Ok(()), "k = {k}");
    }
    assert_eq!(p.current(Tracked::assume_new()), &[17; 8]);
    // A late or replayed sequence number below Retire Prior To is already retired: Ok, and
    // it adds nothing to the backlog.
    assert_eq!(p.on_new_cid(0, 0, &[9; 8], T(9), 2, Tracked::assume_new()), Ok(()));
    assert_eq!(p.on_new_cid(3, 0, &[3; 8], T(3), 2, Tracked::assume_new()), Ok(()));
    assert_eq!(retires(&mut p), (0..16).collect::<Vec<u64>>());
    // One lost goes again before the one that waits.
    p.retire_lost(5, Tracked::assume_new());
    assert_eq!(retires(&mut p), vec![5]);
    p.retire_acked(3, Tracked::assume_new());
    assert_eq!(p.on_new_cid(3, 0, &[3; 8], T(3), 2, Tracked::assume_new()), Ok(()));
    assert_eq!(retires(&mut p), vec![16]);
    p.retire_acked(0, Tracked::assume_new());
    // Each list's length is at most 2 * PEER_CID_CAP, so each allocation is at most 16 (the pending ring has 17 slots).
    assert!(p.retire_capacity() <= 33);
}

fn tokens(p: &PeerCids) -> Vec<[u8; 16]> {
    let v = p.used_tokens();
    (0..v.len()).map(|i| *v.index(i)).collect()
}

#[test]
fn reset_token_used_only() {
    let mut p = peer();
    assert_eq!(N(&mut p, 1, 0, &A, T(1)), Ok(()));
    assert!(!p.matches_reset(&T(1), 0));
    assert_eq!(p.used_tokens().len(), 0);
    assert!(p.has_unused());
    assert_eq!(N(&mut p, 2, 1, &B, T(2)), Ok(()));
    assert_eq!(p.current(Tracked::assume_new()), &A);
    // RFC 9000 §10.3.1: current, but no datagram went out under it yet.
    assert!(!p.matches_reset(&T(1), 0));
    assert_eq!(p.used_tokens().len(), 0);
    p.mark_sent(&A, 0, Tracked::assume_new());
    assert!(p.matches_reset(&T(1), 0));
    // ... for the address it went to, and no other path's.
    assert!(!p.matches_reset(&T(1), 1));
    assert!(!p.matches_reset(&T(2), 0));
    assert!(!p.matches_reset(&[0; 16], 0));
    assert_eq!(tokens(&p), vec![T(1)]);
    assert_eq!(p.use_next(Tracked::assume_new()), Some(B.to_vec()));
    assert!(!p.matches_reset(&T(2), 0));
    assert_eq!(tokens(&p), vec![T(1)]);
    p.mark_sent(&B, 0, Tracked::assume_new());
    assert!(p.matches_reset(&T(2), 0));
    assert!(!p.has_unused());
    let mut u = tokens(&p);
    u.sort();
    assert_eq!(u, vec![T(1), T(2)]);
}

/// RFC 9000 §10.3.1: a path's slot taken for another address looks for none of the tokens of what went to the one before it.
#[test]
fn unmarked_slot_forgets_its_tokens() {
    let mut p = peer();
    assert_eq!(N(&mut p, 1, 0, &A, T(1)), Ok(()));
    p.mark_sent(&A, 1, Tracked::assume_new());
    // path 17 has path 1's slot
    assert!(p.matches_reset(&T(1), 1));
    assert!(p.matches_reset(&T(1), 17));
    p.mark_sent(&A, 0, Tracked::assume_new());
    p.unmark_slot(1, Tracked::assume_new());
    assert!(!p.matches_reset(&T(1), 1));
    assert!(!p.matches_reset(&T(1), 17));
    // ... and the other paths keep theirs
    assert!(p.matches_reset(&T(1), 0));
}

/// sc-cf-path-evict: a CID retired with its path is owed a RETIRE_CONNECTION_ID and no late frame brings it back.
#[test]
fn evicted_cid_stays_retired() {
    let mut p = peer();
    assert_eq!(p.on_new_cid(1, 0, &A, T(1), 8, Tracked::assume_new()), Ok(()));
    assert_eq!(p.use_next(Tracked::assume_new()), Some(A.to_vec()));
    p.mark_sent(&A, 0, Tracked::assume_new());
    assert!(p.matches_reset(&T(1), 0));
    // The latest CID stays: a late Retire Prior To must leave one to send with.
    assert!(!p.evict_cid(&A, Tracked::assume_new()));
    assert_eq!(p.on_new_cid(2, 0, &B, T(2), 8, Tracked::assume_new()), Ok(()));
    assert!(!p.evict_cid(&[9; 8], Tracked::assume_new()));
    assert!(p.evict_cid(&A, Tracked::assume_new()));
    assert!(!p.is_active(&A, Tracked::assume_new()));
    assert!(!p.matches_reset(&T(1), 0));
    assert_eq!(p.pending_retire(), Some(Frame::RetireConnectionId(1)));
    p.commit_retire();
    assert_eq!(p.pending_retire(), None);
    // Lost, owed again, then acknowledged; a repeat of its NEW_CONNECTION_ID adds nothing.
    p.retire_lost(1, Tracked::assume_new());
    assert_eq!(p.pending_retire(), Some(Frame::RetireConnectionId(1)));
    p.commit_retire();
    p.retire_acked(1, Tracked::assume_new());
    p.retire_lost(1, Tracked::assume_new());
    assert_eq!(p.pending_retire(), None);
    assert_eq!(p.on_new_cid(1, 0, &A, T(1), 8, Tracked::assume_new()), Ok(()));
    assert!(!p.is_active(&A, Tracked::assume_new()));
    // Its increased Retire Prior To counts.
    assert_eq!(p.on_new_cid(1, 1, &A, T(1), 8, Tracked::assume_new()), Ok(()));
    assert_eq!(p.largest_rpt(), 1);
    assert_eq!(p.pending_retire(), Some(Frame::RetireConnectionId(0)));
    assert_eq!(p.current(Tracked::assume_new()), &B);
}

/// Evictions stop at their own cap and leave the peer's Retire Prior To its whole room.
#[test]
fn evictions_leave_the_peers_room() {
    let mut p = peer();
    for s in 1..=9u8 {
        assert_eq!(p.on_new_cid(s as u64, 0, &[s; 8], T(s), 8, Tracked::assume_new()), Ok(()));
        if s > 1 {
            assert_eq!(p.evict_cid(&[s - 1; 8], Tracked::assume_new()), true, "{s}");
        }
    }
    // Eight owed: one more waits until the peer acknowledges one.
    assert_eq!(p.on_new_cid(10, 0, &[10; 8], T(10), 8, Tracked::assume_new()), Ok(()));
    assert!(!p.evict_cid(&[9; 8], Tracked::assume_new()));
    p.commit_retire();
    p.retire_acked(1, Tracked::assume_new());
    assert!(p.evict_cid(&[9; 8], Tracked::assume_new()));
    // Retirements by Retire Prior To are no error, however many, with evictions as without.
    assert_eq!(p.on_new_cid(17, 16, &[17; 8], T(17), 8, Tracked::assume_new()), Ok(()));
    assert_eq!(p.current(Tracked::assume_new()), &[17; 8]);
    assert_eq!(p.on_new_cid(18, 17, &[18; 8], T(18), 8, Tracked::assume_new()), Ok(()));
    assert_eq!(p.current(Tracked::assume_new()), &[17; 8]);
}

/// Out-of-order evictions share ranges, so a long-lived connection does not run out of them.
#[test]
fn evictions_never_run_out() {
    let mut p = peer();
    let c = |s: u64| [s.to_be_bytes(), [0; 8]].concat()[..8].to_vec();
    let t = |s: u64| -> [u8; 16] { [s.to_be_bytes(), [1; 8]].concat().try_into().unwrap() };
    assert_eq!(p.on_new_cid(1, 0, &c(1), t(1), 8, Tracked::assume_new()), Ok(()));
    for s in (2..2000u64).step_by(2) {
        assert_eq!(p.on_new_cid(s, 0, &c(s), t(s), 8, Tracked::assume_new()), Ok(()));
        assert_eq!(p.on_new_cid(s + 1, 0, &c(s + 1), t(s + 1), 8, Tracked::assume_new()), Ok(()));
        for q in [s, s - 1] {
            assert!(p.evict_cid(&c(q), Tracked::assume_new()), "{q}");
            assert_eq!(p.pending_retire(), Some(Frame::RetireConnectionId(q)));
            p.commit_retire();
            p.retire_acked(q, Tracked::assume_new());
        }
    }
    assert_eq!(p.on_new_cid(7, 0, &c(7), t(7), 8, Tracked::assume_new()), Ok(()));
    assert!(!p.is_active(&c(7), Tracked::assume_new()));
}

//! Phase 3d path table (RFC 9000 §8.2, §19.17).
use quic::api::p10a::PathEvictApi;
use quic::path::*;
use vstd::prelude::*;

#[allow(non_snake_case)]
fn D(x: u8) -> [u8; 8] {
    [x; 8]
}

/// Path 0 validated, path 1 inserted and challenged with D(9) at `t`, the challenge sent.
fn challenged(t: u64, padded: bool) -> Paths {
    let mut p = Paths::new(0);
    p.set_validated(0);
    assert!(p.insert(1));
    p.start_challenge(1, D(9), t, vstd::prelude::Ghost::assume_new());
    assert_eq!(p.take_challenge(1, padded, t, 999_000), Some(D(9)));
    p
}

#[test]
fn respond_echo() {
    let mut p = Paths::new(0);
    p.on_challenge(0, D(1));
    assert!(p.has_response(0));
    assert_eq!(p.take_response(0), Some(D(1)));
    assert_eq!(p.take_response(0), None);
    assert!(!p.has_response(0));
}

#[test]
fn two_challenges() {
    let mut p = Paths::new(0);
    p.on_challenge(0, D(1));
    p.on_challenge(0, D(2));
    assert_eq!(p.take_response(0), Some(D(1)));
    assert_eq!(p.take_response(0), Some(D(2)));
    assert_eq!(p.take_response(0), None);
}

#[test]
fn response_cap() {
    let mut p = Paths::new(0);
    for x in 1..=5 {
        p.on_challenge(0, D(x));
    }
    for x in 1..=4 {
        assert_eq!(p.take_response(0), Some(D(x)));
    }
    assert_eq!(p.take_response(0), None);
}

#[test]
fn response_any_path() {
    let mut p = challenged(100, true);
    assert_eq!(p.on_response(D(9)), Some(1));
    assert_eq!(p.state(1), PathState::Validated);
    assert_eq!(p.budget(1), u64::MAX);
    assert_eq!(p.last_validated(), Some(1));
    assert!(!p.needs_mtu_probe(1));
}

/// The same data went to two paths, two draws meeting by chance: the answer is to no one challenge (RFC 9000 §8.2.1) and
/// validates neither (docs/rca/2026-12-30-one-answer-two-challenged-paths.md).
#[test]
fn an_answer_two_paths_would_take_validates_neither() {
    let mut p = challenged(100, true);
    assert!(p.insert(2));
    p.start_challenge(2, D(9), 100, vstd::prelude::Ghost::assume_new());
    // one challenge sent and one only owed: the answer is path 1's
    let mut q = challenged(100, true);
    assert!(q.insert(2));
    q.start_challenge(2, D(9), 100, vstd::prelude::Ghost::assume_new());
    assert_eq!(q.on_response(D(9)), Some(1));
    assert_eq!(p.take_challenge(2, true, 100, 999_000), Some(D(9)));
    assert_eq!(p.on_response(D(9)), None);
    assert_eq!((p.state(1), p.state(2)), (PathState::Validating, PathState::Validating));
    assert_eq!(p.last_validated(), Some(0));
}

/// Two paths validated already, both challenged again with one data: the answer validates neither once more, and the last
/// validated stays (`master::validated_by`). With data one path alone has, that path is the last again.
#[test]
fn an_answer_to_shared_data_leaves_the_last_validated() {
    let mut p = challenged(100, true);
    assert_eq!(p.on_response(D(9)), Some(1));
    assert!(p.insert(2));
    p.start_challenge(2, D(8), 100, vstd::prelude::Ghost::assume_new());
    assert_eq!(p.take_challenge(2, true, 100, 999_000), Some(D(8)));
    assert_eq!(p.on_response(D(8)), Some(2));
    let mut q = challenged(100, true);
    assert_eq!(q.on_response(D(9)), Some(1));
    assert!(q.insert(2));
    q.start_challenge(2, D(8), 100, vstd::prelude::Ghost::assume_new());
    assert_eq!(q.take_challenge(2, true, 100, 999_000), Some(D(8)));
    assert_eq!(q.on_response(D(8)), Some(2));
    for (r, d) in [(&mut p, D(7)), (&mut q, D(6))] {
        r.start_challenge(1, D(7), 200, vstd::prelude::Ghost::assume_new());
        assert_eq!(r.take_challenge(1, true, 200, 999_000), Some(D(7)));
        r.start_challenge(2, d, 200, vstd::prelude::Ghost::assume_new());
        assert_eq!(r.take_challenge(2, true, 200, 999_000), Some(d));
    }
    assert_eq!(p.on_response(D(7)), None);
    assert_eq!(p.last_validated(), Some(2));
    assert_eq!(q.on_response(D(7)), Some(1));
    assert_eq!(q.last_validated(), Some(1));
}

/// Data that one path's challenge had, its answer taken, drawn again for another: the answer to it may be the late one of the
/// first, and validates nothing.
#[test]
fn data_of_an_answered_challenge_drawn_again_validates_nothing() {
    let mut p = challenged(100, true);
    assert_eq!(p.on_response(D(9)), Some(1));
    assert!(p.insert(2));
    p.start_challenge(2, D(9), 200, vstd::prelude::Ghost::assume_new());
    assert_eq!(p.take_challenge(2, true, 200, 999_000), Some(D(9)));
    assert_eq!(p.on_response(D(9)), None);
    assert_eq!(p.state(2), PathState::Validating);
}

#[test]
fn wrong_response_ignored() {
    let mut p = challenged(100, true);
    assert_eq!(p.on_response(D(8)), None);
    assert_eq!(p.state(1), PathState::Validating);
    assert_eq!(p.last_validated(), Some(0));
}

#[test]
fn unsent_challenge_not_answered() {
    let mut p = Paths::new(0);
    p.start_challenge(0, D(9), 0, vstd::prelude::Ghost::assume_new());
    assert!(p.challenge_owed(0));
    assert_eq!(p.on_response(D(9)), None);
    assert_eq!(p.take_challenge(0, true, 0, 1000), Some(D(9)));
    assert!(!p.challenge_owed(0));
    assert_eq!(p.take_challenge(0, true, 0, 1000), None);
}

#[test]
fn mtu_second_validation() {
    let mut p = challenged(0, false);
    assert_eq!(p.on_response(D(9)), Some(1));
    assert!(p.needs_mtu_probe(1));
    p.start_challenge(1, D(10), 10, vstd::prelude::Ghost::assume_new());
    assert!(!p.needs_mtu_probe(1));
    assert_eq!(p.take_challenge(1, true, 10, 1), Some(D(10)));
    assert_eq!(p.on_response(D(10)), Some(1));
    assert!(!p.needs_mtu_probe(1));
    assert_eq!(p.state(1), PathState::Validated);
}

#[test]
fn validation_timeout() {
    let mut p = challenged(100, true);
    assert_eq!(p.deadline(), Some(2_997_100));
    assert_eq!(p.on_timeout(2_997_099, 999_000), None);
    assert_eq!(p.on_timeout(2_997_100, 999_000), Some(1));
    assert_eq!(p.state(1), PathState::Unvalidated);
    assert_eq!(p.deadline(), None);
    assert_eq!(p.on_timeout(u64::MAX, 999_000), None);
}

#[test]
fn failed_mtu_probe_keeps_validated() {
    let mut p = challenged(0, false);
    assert_eq!(p.on_response(D(9)), Some(1));
    p.start_challenge(1, D(10), 10, vstd::prelude::Ghost::assume_new());
    assert_eq!(p.deadline(), None);
    assert_eq!(p.take_challenge(1, true, 10, 1), Some(D(10)));
    assert_eq!(p.deadline(), Some(13));
    assert_eq!(p.on_timeout(13, 1), Some(1));
    assert_eq!(p.state(1), PathState::Validated);
    assert!(p.needs_mtu_probe(1));
}

/// 3d final review I2: path 1 validated by an unpadded response is `last_validated`; its MTU
/// probe expires. It is marked failed and the handshake path is the fallback again.
#[test]
fn failed_mtu_probe_recorded() {
    let mut p = challenged(0, false);
    p.set_active(1);
    assert_eq!(p.on_response(D(9)), Some(1));
    assert_eq!(p.last_validated(), Some(1));
    assert!(!p.mtu_failed(1));
    p.start_challenge(1, D(10), 10, vstd::prelude::Ghost::assume_new());
    assert_eq!(p.take_challenge(1, true, 10, 1), Some(D(10)));
    assert_eq!(p.on_timeout(13, 1), Some(1));
    assert!(p.mtu_failed(1));
    assert!(!p.mtu_failed(0));
    assert_eq!(p.last_validated(), Some(0));
    // A second failure leaves no fallback to the failed path.
    let mut q = Paths::new(0);
    assert!(q.insert(1));
    q.start_challenge(1, D(1), 0, vstd::prelude::Ghost::assume_new());
    q.take_challenge(1, false, 0, 1);
    assert_eq!(q.on_response(D(1)), Some(1));
    q.start_challenge(1, D(2), 0, vstd::prelude::Ghost::assume_new());
    q.take_challenge(1, true, 0, 1);
    assert_eq!(q.on_timeout(3, 1), Some(1));
    assert_eq!(q.last_validated(), None);
    // A later padded validation clears the failure.
    q.start_challenge(1, D(3), 5, vstd::prelude::Ghost::assume_new());
    q.take_challenge(1, true, 5, 1);
    assert_eq!(q.on_response(D(3)), Some(1));
    assert!(!q.mtu_failed(1) && q.mtu_ok(1));
    assert_eq!(q.last_validated(), Some(1));
}

/// An MTU-confirmed validated path whose challenge expires is not an MTU failure.
#[test]
fn expired_challenge_mtu_ok_path() {
    let mut p = Paths::new(0);
    p.set_validated(0);
    p.start_challenge(0, D(4), 0, vstd::prelude::Ghost::assume_new());
    p.take_challenge(0, true, 0, 1);
    assert_eq!(p.on_timeout(3, 1), Some(0));
    assert!(!p.mtu_failed(0));
    assert_eq!(p.last_validated(), Some(0));
}

/// Validates path `id` (its MTU not confirmed) and fails its MTU probe if `fail`.
fn validate(p: &mut Paths, id: u64, fail: bool) {
    p.start_challenge(id, D(id as u8 + 20), 0, vstd::prelude::Ghost::assume_new());
    p.take_challenge(id, false, 0, 1);
    assert_eq!(p.on_response(D(id as u8 + 20)), Some(id));
    if fail {
        fail_mtu(p, id);
    }
}

fn fail_mtu(p: &mut Paths, id: u64) {
    p.start_challenge(id, D(id as u8 + 40), 0, vstd::prelude::Ghost::assume_new());
    p.take_challenge(id, true, 0, 1);
    assert_eq!(p.on_timeout(3, 1), Some(id));
}

/// sc-cf-validated-history: after 0→1→2→3, failing 3, 2 and 1 in turn falls back to 2, 1 and 0 (RFC 9000 §9.3.2).
#[test]
fn whole_history_remembered() {
    let mut p = Paths::new(0);
    p.set_validated(0);
    for id in 1..4 {
        assert!(p.insert(id));
        validate(&mut p, id, false);
        assert_eq!(p.last_validated(), Some(id));
    }
    for id in [3, 2, 1] {
        fail_mtu(&mut p, id);
        assert_eq!(p.last_validated(), Some(id - 1));
    }
    // Validated again, a path is the newest once; the others keep their order.
    validate(&mut p, 2, false);
    validate(&mut p, 1, false);
    validate(&mut p, 2, true);
    assert_eq!(p.last_validated(), Some(1));
    fail_mtu(&mut p, 1);
    assert_eq!(p.last_validated(), Some(0));
}

#[test]
fn response_room_counts() {
    let mut p = Paths::new(0);
    assert_eq!(p.response_room(0), MAX_RESPONSES);
    p.on_challenge(0, D(1));
    assert_eq!(p.response_room(0), MAX_RESPONSES - 1);
    for x in 2..=5 {
        p.on_challenge(0, D(x));
    }
    assert_eq!(p.response_room(0), 0);
    p.take_response(0);
    assert_eq!(p.response_room(0), 1);
}

#[test]
fn timeout_lowest_first() {
    let mut p = Paths::new(0);
    assert!(p.insert(1));
    p.start_challenge(1, D(1), 0, vstd::prelude::Ghost::assume_new());
    p.take_challenge(1, true, 0, 1);
    p.start_challenge(0, D(2), 5, vstd::prelude::Ghost::assume_new());
    p.take_challenge(0, true, 5, 1);
    assert_eq!(p.deadline(), Some(3));
    assert_eq!(p.on_timeout(100, 1), Some(0));
    assert_eq!(p.on_timeout(100, 1), Some(1));
    assert_eq!(p.on_timeout(100, 1), None);
}

#[test]
fn path_cap() {
    let mut p = Paths::new(0);
    let m = MAX_PATHS as u64;
    for id in 1..m {
        assert!(p.insert(id));
    }
    assert!(!p.insert(m));
    assert_eq!(p.index(m - 1), Some(MAX_PATHS - 1));
    assert_eq!(p.index(m), None);
}

fn evict(p: &mut Paths) -> Option<u64> {
    p.evict_for_new(Tracked::assume_new())
}

/// sc-cf-path-evict: a full table gives up its oldest path neither active nor the last validated, one not validated
/// before one that is.
#[test]
fn evicts_oldest_unvalidated() {
    let mut p = Paths::new(0);
    p.set_validated(0);
    let m = MAX_PATHS as u64;
    for id in 1..m {
        assert!(p.insert(id));
    }
    p.set_active(1);
    p.on_recv(2, 100);
    assert_eq!(evict(&mut p), Some(2));
    assert_eq!((p.len(), p.active(), p.index(2), p.index(3)), (MAX_PATHS - 1, 1, None, Some(2)));
    assert_eq!(p.last_validated(), Some(0));
    // An evicted path's id is never used again; its slot's next one is a new path: nothing received, nothing to send.
    assert!(!p.insert(2));
    assert!(p.insert(2 + m));
    assert_eq!((p.budget(2 + m), p.len()), (0, MAX_PATHS));
    for id in 3..m {
        assert_eq!(evict(&mut p), Some(id));
    }
    assert_eq!(evict(&mut p), Some(2 + m));
    // Only then path 0, the last one validated: it stays, and so does the active one.
    assert_eq!(evict(&mut p), None);
    assert_eq!(p.len(), 2);
}

/// A client that moves validates each path: the table still has room, at the cost of its oldest validated one.
#[test]
fn evicts_oldest_validated_of_a_mover() {
    let mut p = Paths::new(0);
    p.set_validated(0);
    let m = MAX_PATHS as u64;
    for id in 1..m {
        assert!(p.insert(id));
        p.set_validated(id);
        p.set_active(id);
    }
    assert_eq!(p.last_validated(), Some(m - 1));
    assert_eq!(evict(&mut p), Some(0));
    assert!(p.insert(m));
    assert_eq!(evict(&mut p), Some(m));
    assert!(p.insert(2 * m));
    p.set_validated(2 * m);
    p.set_active(2 * m);
    assert_eq!(evict(&mut p), Some(1));
    assert_eq!((p.last_validated(), p.len()), (Some(2 * m), MAX_PATHS - 1));
}

#[test]
fn per_path_amp() {
    let mut p = Paths::new(0);
    assert!(p.insert(1));
    p.on_recv(1, 100);
    assert_eq!(p.budget(1), 300);
    assert_eq!(p.budget(0), 0);
    p.on_sent(1, 300);
    assert_eq!(p.budget(1), 0);
}

#[test]
fn cids_and_active() {
    let mut p = Paths::new(0);
    assert!(p.insert(7));
    assert_eq!(p.dcid(7), None);
    p.set_dcid(7, Some(&[1, 2, 3]), Ghost::assume_new());
    assert_eq!(p.dcid(7), Some(&[1u8, 2, 3][..]));
    p.set_dcid(7, None, Ghost::assume_new());
    assert_eq!(p.dcid(7), None);
    p.set_peer_used(7, &[4, 5]);
    assert_eq!(p.peer_used(7), Some(&[4u8, 5][..]));
    assert_eq!(p.peer_used(0), None);
    assert_eq!(p.active(), 0);
    p.set_active(7);
    assert_eq!(p.active(), 7);
    assert_eq!(p.last_validated(), None);
}

#[test]
fn capacity_bounded() {
    let mut p = Paths::new(0);
    for i in 1..100u64 {
        p.insert(i);
    }
    for r in 0..1000u32 {
        for x in 0..10u8 {
            p.on_challenge(0, D(x ^ r as u8));
        }
        while p.take_response(0).is_some() {}
    }
    assert!(p.capacities(0).0 <= MAX_PATHS);
    assert!(p.capacities(0).1 <= MAX_RESPONSES);
}

#[test]
fn handshake_path_mtu_ok() {
    let mut p = Paths::new(0);
    assert!(!p.mtu_ok(0));
    p.set_validated(0);
    assert!(p.mtu_ok(0));
    assert!(!p.needs_mtu_probe(0));
}

#[test]
fn unpadded_response_keeps_mtu_ok() {
    let mut p = challenged(0, true);
    assert_eq!(p.on_response(D(9)), Some(1));
    p.start_challenge(1, D(10), 10, vstd::prelude::Ghost::assume_new());
    assert_eq!(p.take_challenge(1, false, 10, 1000), Some(D(10)));
    assert_eq!(p.on_response(D(10)), Some(1));
    assert!(p.mtu_ok(1));
    assert!(!p.needs_mtu_probe(1));
}

/// RFC 9000 §8.2.4: the time of a challenge is fixed as it is sent; a shorter probe timeout later does not cut it.
#[test]
fn a_later_shorter_pto_does_not_cut_a_challenge_short() {
    let mut p = Paths::new(0);
    assert!(p.insert(1));
    p.start_challenge(1, D(9), 0, vstd::prelude::Ghost::assume_new());
    assert_eq!(p.take_challenge(1, true, 0, 1_000), Some(D(9)));
    assert_eq!(p.on_timeout(300, 100), None);
    assert_eq!(p.deadline(), Some(3_000));
    assert_eq!(p.on_timeout(3_000, 100), Some(1));
}

/// A kept challenge outlives later ones that are answered and so not kept: after `path::MAX_PAST + 1` later sends, the
/// answer to it is no longer one that counts (`master::counted_at`, RFC 9000 §8.2.4), though the path still holds its data
/// (docs/rca/2026-12-30-a-kept-challenge-older-than-the-newest.md).
#[test]
fn an_answer_older_than_the_newest_sends_is_not_taken() {
    let answer_first_after = |later: u8| {
        let mut p = challenged(100, false);
        for k in 1..=later {
            let t = 100 + 10_000_000 * u64::from(k);
            p.start_challenge(1, D(9 + k), t, vstd::prelude::Ghost::assume_new());
            assert_eq!(p.take_challenge(1, true, t, 999_000), Some(D(9 + k)));
            assert_eq!(p.on_response(D(9 + k)), Some(1));
        }
        p.on_response(D(9))
    };
    assert_eq!(answer_first_after(8), Some(1));
    assert_eq!(answer_first_after(9), None);
}

/// The data of a challenge given up can be drawn again: its answer confirms the 1200 bytes the first one went in, though the
/// one now out went short (docs/rca/2026-12-31-the-1200-bytes-a-drawn-twice-challenge-carried.md).
#[test]
fn an_answer_counts_the_1200_bytes_of_a_kept_challenge_with_the_same_data() {
    let mut p = challenged(100, true);
    let t = 10_000_000;
    p.start_challenge(1, D(9), t, vstd::prelude::Ghost::assume_new());
    assert_eq!(p.take_challenge(1, false, t, 999_000), Some(D(9)));
    assert_eq!(p.on_response(D(9)), Some(1));
    assert!(!p.needs_mtu_probe(1));
}

/// A probe of 1200 bytes given up is not undone by an answer to an older, short challenge that comes after it: the path is
/// validated, and marked as one that carries no 1200 bytes, as it would be had that answer come first
/// (docs/rca/2026-12-31-a-late-answer-past-a-lost-probe.md). One to a challenge sent after the probe is as any.
#[test]
fn a_late_answer_older_than_a_lost_probe_leaves_the_path_marked() {
    let lost_probe = || {
        let mut p = challenged(0, false);
        assert_eq!(p.on_timeout(2_997_000, 999_000), Some(1));
        p.start_challenge(1, D(10), 3_000_000, vstd::prelude::Ghost::assume_new());
        assert_eq!(p.take_challenge(1, true, 3_000_000, 1), Some(D(10)));
        assert_eq!(p.on_timeout(3_000_003, 1), Some(1));
        p
    };
    let mut p = lost_probe();
    assert_eq!(p.on_response(D(9)), Some(1));
    assert_eq!(p.state(1), PathState::Validated);
    assert!(p.mtu_failed(1));
    assert_eq!(p.last_validated(), Some(0));
    let mut q = lost_probe();
    q.start_challenge(1, D(11), 4_000_000, vstd::prelude::Ghost::assume_new());
    assert_eq!(q.take_challenge(1, false, 4_000_000, 1), Some(D(11)));
    assert_eq!(q.on_timeout(4_000_003, 1), Some(1));
    assert_eq!(q.on_response(D(11)), Some(1));
    assert!(!q.mtu_failed(1));
    assert_eq!(q.last_validated(), Some(1));
}

/// What says a path carries 1200 bytes is an answer to data that went in that size among the newest `MAX_PAST` + 1 sends, as
/// `master::counted_at` has it: not a kept challenge older than that, whose data were drawn again for a short one
/// (docs/rca/2026-12-31-a-wide-challenge-older-than-the-newest.md).
#[test]
fn an_old_kept_challenge_of_1200_bytes_says_nothing_of_a_short_one_with_its_data() {
    let mut p = challenged(0, false);
    let mut t = 10_000_000;
    let mut ask = |p: &mut Paths, d: u8, padded: bool| {
        p.on_timeout(t, 999_000);
        p.start_challenge(1, D(d), t, vstd::prelude::Ghost::assume_new());
        assert_eq!(p.take_challenge(1, padded, t, 1), Some(D(d)));
        t += 10_000_000;
    };
    // `D(1)` in 1200 bytes, given up; `D(1)` again and six others, short, given up; a short one that is answered and validates
    // the path, so is not kept; and a probe.
    ask(&mut p, 1, true);
    ask(&mut p, 1, false);
    for d in 2..8 {
        ask(&mut p, d, false);
    }
    ask(&mut p, 8, false);
    assert_eq!(p.on_response(D(8)), Some(1));
    assert!(!p.mtu_ok(1));
    ask(&mut p, 10, true);
    // The answer to `D(1)`: of the newest nine sends only the short one had it.
    assert_eq!(p.on_response(D(1)), Some(1));
    assert!(!p.mtu_ok(1), "the one of 1200 bytes is the tenth newest");
}

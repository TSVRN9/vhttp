//! A path's whole history (RFC 9000 §8, §9): every event of the path, in order (`AmpEv`, kept as a ghost beside its
//! byte counts), and the path's state as the RFC's fold over them. `path_ok` ties each path of the table to its fold, so
//! no op moves a path without an event, and no event happens that its rule does not allow.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use super::chals_by::asked_data;

#[cfg(verus_keep_ghost)]
use crate::amp::{amp_ok, recv_sum, sent_sum, validated_in};
use crate::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use crate::lifecycle::{spec_sat3, spec_sat_add};
#[cfg(verus_keep_ghost)]
use crate::path::MAX_RESPONSES;
use crate::path::{PathState, SpecPath};
#[cfg(verus_keep_ghost)]
use crate::path::newest;
#[cfg(verus_keep_ghost)]
use crate::path::{lost_push, lost_trim, past_has, past_older, past_push, past_trim, past_wide, MAX_PAST, PAST_CAP};

verus! {

/// What the path's events decide: its validation, its challenge, and the responses it owes.
pub struct PathVal {
    pub state: PathState,
    pub challenge: Option<([u8; 8], u64, bool)>,
    pub owed: bool,
    pub mtu_ok: bool,
    pub mtu_failed: bool,
    pub responses: Seq<[u8; 8]>,
    pub rcvd: Seq<[u8; 8]>,
    pub taken: Seq<[u8; 8]>,
    pub past: Seq<([u8; 8], bool)>,
    pub lost: u8,
    pub sent: Seq<([u8; 8], bool)>,
}

pub open spec fn val_of(p: SpecPath) -> PathVal {
    PathVal {
        state: p.state,
        challenge: p.challenge,
        owed: p.owed,
        mtu_ok: p.mtu_ok,
        mtu_failed: p.mtu_failed,
        responses: p.responses,
        rcvd: p.challenges_rcvd,
        taken: p.responses_taken,
        past: p.past,
        lost: p.lost,
        sent: p.sent,
    }
}

/// A new path's: not validated, nothing asked, nothing owed.
pub open spec fn val0() -> PathVal {
    PathVal {
        state: PathState::Unvalidated,
        challenge: None,
        owed: false,
        mtu_ok: false,
        mtu_failed: false,
        responses: Seq::empty(),
        rcvd: Seq::empty(),
        taken: Seq::empty(),
        past: Seq::empty(),
        lost: 0,
        sent: Seq::empty(),
    }
}

/// When the challenge sent is given up.
//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.4
//# Endpoints SHOULD abandon path validation based on a timer.
pub open spec fn val_expiry(v: PathVal) -> u64 {
    (v.challenge->0).1
}

/// Event `e` may happen to a path at `v`.
pub open spec fn val_may(v: PathVal, e: AmpEv) -> bool {
    match e {
        // A response echoes the oldest challenge not yet answered.
        AmpEv::Echoed(x) => v.responses.len() > 0 && v.responses[0] == x,
        // A challenge goes out once per start, with the data it was started with; in 1200 bytes on a validated path,
        // which §8.1 does not limit (§8.2.1).
        AmpEv::Asked { data, padded, .. } => v.owed && (v.challenge matches Some(c) && c.0 == data) && (v.state is Validated ==> padded),
        //= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.3
        //# Path validation succeeds when a PATH_RESPONSE frame is received that
        //# contains the data that was sent in a previous PATH_CHALLENGE frame.
        AmpEv::Answered(x) => (!v.owed && (v.challenge matches Some(c) && c.0 == x)) || past_has(v.past, x),
        AmpEv::Expired { now, .. } => !v.owed && v.challenge is Some && now >= val_expiry(v),
        // A challenge that went and whose time runs is not replaced (§8.2.3: its answer is still taken).
        AmpEv::Started { now, .. } => !v.owed && v.challenge is Some ==> now >= val_expiry(v),
        _ => true,
    }
}

/// The path after event `e`.
pub open spec fn val_step(v: PathVal, e: AmpEv) -> PathVal {
    match e {
        AmpEv::Recv(_) | AmpEv::Sent(_) | AmpEv::Used(_) => v,
        // The handshake validated the address (§8.1); its Initial datagrams were 1200 bytes both ways (§14.1).
        AmpEv::Validated => PathVal { state: PathState::Validated, mtu_ok: true, mtu_failed: false, ..v },
        AmpEv::Challenged(x) => PathVal {
            responses: if v.responses.len() < MAX_RESPONSES { v.responses.push(x) } else { v.responses },
            rcvd: v.rcvd.push(x),
            ..v
        },
        AmpEv::Echoed(x) => PathVal { responses: v.responses.drop_first(), taken: v.taken.push(x), ..v },
        AmpEv::Started { data, now } => PathVal {
            lost: match v.challenge {
                Some(c) if !v.owed => lost_push(v.past, v.lost),
                _ => v.lost,
            },
            past: match v.challenge {
                Some(c) if !v.owed => past_push(v.past, (c.0, c.2)),
                _ => v.past,
            },
            challenge: Some((data, now, false)),
            owed: true,
            state: if v.state is Unvalidated { PathState::Validating } else { v.state },
            ..v
        },
        AmpEv::Asked { data, padded, now, pto_us } => PathVal { challenge: Some((data, spec_sat_add(now, spec_sat3(pto_us)), padded)), owed: false, past: past_trim(v.past), lost: lost_trim(v.past, v.lost), sent: past_push(v.sent, (data, padded)), ..v },
        // (`path::answered_path`)
        AmpEv::Answered(x) => {
            let cur = !v.owed && (v.challenge matches Some(c) && c.0 == x);
            let wide = v.mtu_ok || past_wide(v.sent, x);
            let retire = !cur && !wide && !v.owed && (v.challenge matches Some(c) && !c.2);
            let older = !(v.state is Validated) && !cur && past_older(v.past, x, v.lost);
            PathVal {
                state: PathState::Validated,
                lost: if !older { 0 } else if retire { lost_push(v.past, v.lost) } else { v.lost },
                challenge: if cur || retire { None } else { v.challenge },
                mtu_ok: wide,
                mtu_failed: !cur && !wide && (v.mtu_failed || older),
                past: if retire { past_push(v.past, ((v.challenge->0).0, false)) } else { v.past },
                ..v
            }
        },
        AmpEv::Expired { .. } => PathVal {
            state: if v.state is Validated { PathState::Validated } else { PathState::Unvalidated },
            challenge: None,
            lost: if (v.challenge->0).2 && !v.mtu_ok {
                (past_push(v.past, ((v.challenge->0).0, true)).len() - 1) as u8
            } else {
                lost_push(v.past, v.lost)
            },
            past: past_push(v.past, ((v.challenge->0).0, (v.challenge->0).2)),
            mtu_failed: v.mtu_failed || (v.state is Validated && !v.mtu_ok),
            ..v
        },
    }
}

/// The path after the events `t`.
pub open spec fn val_run(t: Seq<AmpEv>) -> PathVal
    decreases t.len(),
{
    if t.len() == 0 {
        val0()
    } else {
        val_step(val_run(t.drop_last()), t.last())
    }
}

/// Only a send times a challenge (RFC 9000 §8.2.1): one that waits after events none of which sent one waited before them.
pub proof fn lemma_timed_before(a: Seq<AmpEv>, b: Seq<AmpEv>)
    requires
        super::path_heard::tr_grew(a, b),
        forall|m: int| a.len() <= m < b.len() ==> !(#[trigger] b[m] is Asked),
        !val_run(b).owed,
        val_run(b).challenge is Some,
    ensures
        !val_run(a).owed,
        val_run(a).challenge == val_run(b).challenge,
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let c = b.drop_last();
        assert(super::path_heard::tr_grew(a, c)) by {
            assert(a =~= c.take(a.len() as int)) by {
                assert(a =~= b.take(a.len() as int));
            }
        }
        assert forall|m: int| a.len() <= m < c.len() implies !(#[trigger] c[m] is Asked) by {
            assert(c[m] == b[m]);
        }
        assert(!(b[b.len() - 1] is Asked));
        lemma_timed_before(a, c);
    }
}

/// Each event was allowed when it happened.
pub open spec fn run_may(t: Seq<AmpEv>) -> bool
    decreases t.len(),
{
    t.len() > 0 ==> run_may(t.drop_last()) && val_may(val_run(t.drop_last()), t.last())
}

/// What came before was allowed.
pub proof fn lemma_may_before(a: Seq<AmpEv>, b: Seq<AmpEv>)
    requires
        super::path_heard::tr_grew(a, b),
        run_may(b),
    ensures
        run_may(a),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        lemma_may_before(a, b.drop_last());
    }
}

/// Each answer a path took was to one of the newest `PAST_CAP` challenges it had sent by then
/// (`master::answer_counts`, RFC 9000 §8.2.4).
pub open spec fn answers_new(t: Seq<AmpEv>) -> bool
    decreases t.len(),
{
    t.len() > 0 ==> answers_new(t.drop_last()) && (t.last() matches AmpEv::Answered(x) ==> newest(asked_data(t.drop_last())).contains(x@))
}

/// How many challenges with the data `y` the history `t` started.
pub open spec fn started_n(t: Seq<AmpEv>, y: Seq<u8>) -> nat
    decreases t.len(),
{
    if t.len() == 0 {
        0
    } else {
        started_n(t.drop_last(), y) + if t.last() matches AmpEv::Started { data, .. } && data@ == y { 1nat } else { 0 }
    }
}

/// How many of the challenges started, `c` (`SpecPath::chals`), have the data `y`.
pub open spec fn drew_n(c: Seq<(int, Seq<u8>)>, y: Seq<u8>) -> nat
    decreases c.len(),
{
    if c.len() == 0 {
        0
    } else {
        drew_n(c.drop_last(), y) + if c.last().1 == y { 1nat } else { 0 }
    }
}

/// The challenges started are the history's.
pub open spec fn starts_kept(t: Seq<AmpEv>, c: Seq<(int, Seq<u8>)>) -> bool {
    forall|y: Seq<u8>| #[trigger] started_n(t, y) == drew_n(c, y)
}

/// The connection IDs of ours that the peer used on the path, a packet each.
pub open spec fn used_ids(t: Seq<AmpEv>) -> Seq<Seq<u8>>
    decreases t.len(),
{
    if t.len() == 0 {
        Seq::empty()
    } else if let AmpEv::Used(x) = t.last() {
        used_ids(t.drop_last()).push(x)
    } else {
        used_ids(t.drop_last())
    }
}

/// An ID used was used at an event.
pub proof fn lemma_used_at(t: Seq<AmpEv>, x: Seq<u8>) -> (n: int)
    requires
        used_ids(t).contains(x),
    ensures
        0 <= n < t.len(),
        t[n] == AmpEv::Used(x),
    decreases t.len(),
{
    let d = t.drop_last();
    if t.last() == AmpEv::Used(x) {
        t.len() - 1
    } else {
        let k = choose|k: int| 0 <= k < used_ids(t).len() && used_ids(t)[k] == x;
        assert(used_ids(d)[k] == x);
        let n = lemma_used_at(d, x);
        assert(d[n] == t[n]);
        n
    }
}

/// The path's state is its history's, and its history is allowed.
#[verifier::opaque]
pub open spec fn path_ran(p: SpecPath) -> bool {
    val_of(p) == val_run(p.amp_trace) && run_may(p.amp_trace) && answers_new(p.amp_trace) && starts_kept(p.amp_trace, p.chals) && p.peer_dcids == used_ids(p.amp_trace)
}

pub proof fn lemma_ran_new(p: SpecPath)
    requires
        p.amp_trace == Seq::<AmpEv>::empty(),
        val_of(p) == val0(),
        p.chals.len() == 0,
        p.peer_dcids == Seq::<Seq<u8>>::empty(),
    ensures
        path_ran(p),
{
    reveal(path_ran);
}

/// The challenge a path waits on, once sent, is the newest it sent.
pub proof fn lemma_out_sent(p: SpecPath)
    requires
        path_ran(p),
        !p.owed,
        p.challenge is Some,
    ensures
        asked_data(p.amp_trace).len() > 0,
        asked_data(p.amp_trace).last() == (p.challenge->0).0@,
{
    reveal(path_ran);
    lemma_run_out(p.amp_trace);
}

proof fn lemma_run_out(t: Seq<AmpEv>)
    requires
        run_may(t),
    ensures
        ({
            let v = val_run(t);
            !v.owed && v.challenge is Some ==> asked_data(t).len() > 0 && asked_data(t).last() == (v.challenge->0).0@
        }),
    decreases t.len(),
{
    if t.len() > 0 {
        lemma_run_out(t.drop_last());
        match t.last() {
            AmpEv::Asked { data, .. } => {
                assert(asked_data(t) =~= asked_data(t.drop_last()).push(data@));
            },
            _ => {
                assert(asked_data(t) =~= asked_data(t.drop_last()));
            },
        }
    }
}

/// One event more.
pub proof fn lemma_ran_step(a: SpecPath, b: SpecPath, e: AmpEv)
    requires
        path_ran(a),
        val_may(val_of(a), e),
        e matches AmpEv::Answered(x) ==> newest(asked_data(a.amp_trace)).contains(x@),
        b.amp_trace == a.amp_trace.push(e),
        val_of(b) == val_step(val_of(a), e),
        if let AmpEv::Started { data, .. } = e {
            exists|i: int| b.chals == #[trigger] a.chals.push((i, data@))
        } else {
            b.chals == a.chals
        },
        b.peer_dcids == if let AmpEv::Used(x) = e { a.peer_dcids.push(x) } else { a.peer_dcids },
    ensures
        path_ran(b),
        asked_data(b.amp_trace) == if let AmpEv::Asked { data, .. } = e { asked_data(a.amp_trace).push(data@) } else { asked_data(a.amp_trace) },
{
    reveal(path_ran);
    assert(b.amp_trace.drop_last() =~= a.amp_trace);
    assert(asked_data(b.amp_trace) =~= if let AmpEv::Asked { data, .. } = e { asked_data(a.amp_trace).push(data@) } else { asked_data(a.amp_trace) });
    assert forall|y: Seq<u8>| #[trigger] started_n(b.amp_trace, y) == drew_n(b.chals, y) by {
        assert(started_n(a.amp_trace, y) == drew_n(a.chals, y));
        if e is Started {
            assert(b.chals.drop_last() =~= a.chals);
        }
    }
}

/// What is not an event of the path's leaves both alone.
pub proof fn lemma_ran_same(a: SpecPath, b: SpecPath)
    requires
        path_ran(a),
        b.amp_trace == a.amp_trace,
        val_of(b) == val_of(a),
        b.chals == a.chals,
        b.peer_dcids == a.peer_dcids,
    ensures
        path_ran(b),
{
    reveal(path_ran);
}

/// Every prefix of an allowed history is one, and its next event was allowed.
pub proof fn lemma_run_prefix(t: Seq<AmpEv>, n: int)
    requires
        run_may(t),
        0 <= n <= t.len(),
    ensures
        run_may(t.take(n)),
        n < t.len() ==> val_may(val_run(t.take(n)), t[n]) && val_run(t.take(n + 1)) == val_step(val_run(t.take(n)), t[n]),
    decreases t.len(),
{
    if n == t.len() {
        assert(t.take(n) =~= t);
    } else {
        let d = t.drop_last();
        lemma_run_prefix(d, n);
        assert(d.take(n) =~= t.take(n));
        assert(t.take(n + 1).drop_last() =~= t.take(n));
        if n < d.len() {
            assert(d.take(n + 1) =~= t.take(n + 1));
        } else {
            assert(d =~= t.take(n));
        }
    }
}

// ---- What the history says of the RFC's rules.

/// The challenge outstanding after `t` was sent at `i` of `t`, if it is no longer owed, and not answered or given up since (an
/// answer to a kept one, with other data, leaves it out).
pub open spec fn asked_at(t: Seq<AmpEv>, i: int, c: ([u8; 8], u64, bool)) -> bool {
    &&& 0 <= i < t.len()
    &&& t[i] matches AmpEv::Asked { data, padded, now, pto_us } && data == c.0 && padded == c.2 && c.1 == spec_sat_add(now, spec_sat3(pto_us))
    &&& forall|j: int| i < j < t.len() ==> !answer_of(#[trigger] t[j], c.0) && !(t[j] is Expired) && !(t[j] is Started)
}

/// Event `e` is the answer with the data `x`.
pub open spec fn answer_of(e: AmpEv, x: [u8; 8]) -> bool {
    e matches AmpEv::Answered(y) && y == x
}

pub proof fn lemma_asked(t: Seq<AmpEv>) -> (i: int)
    requires
        run_may(t),
        val_run(t).challenge is Some,
        !val_run(t).owed,
    ensures
        asked_at(t, i, val_run(t).challenge->0),
    decreases t.len(),
{
    let d = t.drop_last();
    match t.last() {
        AmpEv::Asked { .. } => t.len() - 1,
        _ => {
            let i = lemma_asked(d);
            assert(d[i] == t[i]);
            let c = val_run(t).challenge->0;
            assert forall|j: int| i < j < t.len() implies !answer_of(#[trigger] t[j], c.0) && !(t[j] is Expired) && !(t[j] is Started) by {
                if j < d.len() {
                    assert(d[j] == t[j]);
                }
            }
            i
        },
    }
}

/// Event `e` sent a challenge with the data `x`.
pub open spec fn asked_with(e: AmpEv, x: [u8; 8]) -> bool {
    e matches AmpEv::Asked { data, .. } && data == x
}

/// The data of a kept challenge was sent.
pub proof fn lemma_past_asked(t: Seq<AmpEv>, x: [u8; 8]) -> (i: int)
    requires
        run_may(t),
        past_has(val_run(t).past, x),
    ensures
        0 <= i < t.len(),
        asked_with(t[i], x),
    decreases t.len(),
{
    let d = t.drop_last();
    let v = val_run(d);
    if past_has(v.past, x) {
        let i = lemma_past_asked(d, x);
        assert(d[i] == t[i]);
        i
    } else {
        // Then the event kept the challenge that was out.
        assert(v.challenge is Some && !v.owed && (v.challenge->0).0 == x) by {
            let w = val_run(t).past;
            let b = choose|b: bool| #[trigger] w.contains((x, b));
            let k = choose|k: int| 0 <= k < w.len() && w[k] == (x, b);
            if t.last() is Asked {
                assert(w == past_trim(v.past));
                if w != v.past {
                    assert(v.past[k + 1] == (x, b));
                }
                assert(v.past.contains((x, b)));
            } else if w != v.past {
                let c = v.challenge->0;
                let e = (c.0, if t.last() is Answered { false } else { c.2 });
                assert(w == past_push(v.past, e));
                if k < w.len() - 1 {
                    let m = if v.past.len() < PAST_CAP { k } else { k + 1 };
                    assert(v.past[m] == (x, b));
                    assert(v.past.contains((x, b)));
                }
            }
        }
        let i = lemma_asked(d);
        assert(d[i] == t[i]);
        i
    }
}

/// How the address was validated by event `n`: the handshake did, or the peer answered a challenge we had sent there.
pub open spec fn validated_by(t: Seq<AmpEv>, n: int) -> bool {
    ||| t[n] is Validated
    ||| t[n] matches AmpEv::Answered(x) && exists|i: int| 0 <= i < n && #[trigger] asked_with(t[i], x)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.3
//# Path validation succeeds when a PATH_RESPONSE frame is received that
//# contains the data that was sent in a previous PATH_CHALLENGE frame.
/// A path is validated only by the handshake, or by a PATH_RESPONSE with the data of a PATH_CHALLENGE sent on it before.
pub proof fn theorem_validated_rfc9000_8_2_3(p: SpecPath) -> (n: int)
    requires
        path_ran(p),
        p.state is Validated,
    ensures
        0 <= n < p.amp_trace.len(),
        validated_by(p.amp_trace, n),
{
    reveal(path_ran);
    lemma_validated(p.amp_trace)
}

proof fn lemma_validated(t: Seq<AmpEv>) -> (n: int)
    requires
        run_may(t),
        val_run(t).state is Validated,
    ensures
        0 <= n < t.len(),
        validated_by(t, n),
    decreases t.len(),
{
    let d = t.drop_last();
    let n = t.len() - 1;
    assert(t.take(n) =~= d);
    match t.last() {
        AmpEv::Validated => n,
        AmpEv::Answered(x) => {
            let v = val_run(d);
            let i = if !v.owed && (v.challenge matches Some(c) && c.0 == x) {
                lemma_asked(d)
            } else {
                lemma_past_asked(d, x)
            };
            assert(d[i] == t[i]);
            assert(asked_with(t[i], x));
            n
        },
        _ => {
            let m = lemma_validated(d);
            assert(d[m] == t[m]);
            assert(d.take(m) =~= t.take(m));
            m
        },
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.1
//# However, an endpoint SHOULD NOT send
//# multiple PATH_CHALLENGE frames in a single packet.
/// Every challenge sent carries the data its start drew, and one start sends one challenge.
pub proof fn theorem_asked_rfc9000_8_2_1(t: Seq<AmpEv>, n: int) -> (i: int)
    requires
        run_may(t),
        0 <= n < t.len(),
        t[n] is Asked,
    ensures
        0 <= i < n,
        t[i] matches AmpEv::Started { data, .. } && data == t[n]->Asked_data,
        forall|j: int| i < j < n ==> !(#[trigger] t[j] is Asked),
{
    lemma_run_prefix(t, n);
    let u = t.take(n);
    let i = lemma_started(u);
    assert(u[i] == t[i]);
    assert forall|j: int| i < j < n implies !(#[trigger] t[j] is Asked) by {
        assert(u[j] == t[j]);
    }
    i
}

proof fn lemma_started(t: Seq<AmpEv>) -> (i: int)
    requires
        val_run(t).owed,
        run_may(t),
    ensures
        0 <= i < t.len(),
        val_run(t).challenge is Some,
        t[i] matches AmpEv::Started { data, .. } && data == (val_run(t).challenge->0).0,
        forall|j: int| i < j < t.len() ==> !(#[trigger] t[j] is Asked),
    decreases t.len(),
{
    let d = t.drop_last();
    match t.last() {
        AmpEv::Started { .. } => t.len() - 1,
        _ => {
            let i = lemma_started(d);
            assert(d[i] == t[i]);
            assert forall|j: int| i < j < t.len() implies !(#[trigger] t[j] is Asked) by {
                if j < d.len() {
                    assert(d[j] == t[j]);
                }
            }
            i
        },
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.4
//# A value of
//# three times the larger of the current PTO or the PTO for the new path
//# (using kInitialRtt, as defined in [QUIC-RECOVERY]) is RECOMMENDED.
/// A validation is given up only once three PTOs, as they were when its challenge was sent, have passed since (the timer is set then).
pub proof fn theorem_expired_rfc9000_8_2_4(t: Seq<AmpEv>, n: int) -> (i: int)
    requires
        run_may(t),
        0 <= n < t.len(),
        t[n] is Expired,
    ensures
        exists|c: ([u8; 8], u64, bool)| #[trigger] asked_at(t.take(n), i, c) && t[n]->Expired_now >= spec_sat_add(t[i]->Asked_now, spec_sat3(t[i]->Asked_pto_us)),
{
    lemma_run_prefix(t, n);
    let i = lemma_asked(t.take(n));
    assert(asked_at(t.take(n), i, val_run(t.take(n)).challenge->0));
    assert(t.take(n)[i] == t[i]);
    i
}

/// The challenge sent at `s` of `t` still waits, no event since having had its answer or a clock at which its time was over;
/// or, sent short of 1200 bytes, it was dropped for an earlier answer that validated the path (§8.2.1).
pub proof fn lemma_still_waits(t: Seq<AmpEv>, s: int)
    requires
        run_may(t),
        0 <= s < t.len(),
        t[s] is Asked,
        forall|e: int| s < e < t.len() ==> (#[trigger] t[e] matches AmpEv::Expired { now, .. } ==> now < spec_sat_add(t[s]->Asked_now, spec_sat3(t[s]->Asked_pto_us))),
        forall|e: int| s < e < t.len() ==> (#[trigger] t[e] matches AmpEv::Started { now, .. } ==> now < spec_sat_add(t[s]->Asked_now, spec_sat3(t[s]->Asked_pto_us))),
        forall|e: int| s < e < t.len() ==> (#[trigger] t[e] matches AmpEv::Answered(x) ==> x != t[s]->Asked_data),
    ensures
        ({
            let v = val_run(t);
            ||| !v.owed && v.challenge == Some((t[s]->Asked_data, spec_sat_add(t[s]->Asked_now, spec_sat3(t[s]->Asked_pto_us)), t[s]->Asked_padded))
            ||| !t[s]->Asked_padded && v.state is Validated
        }),
    decreases t.len(),
{
    let d = t.drop_last();
    assert(val_may(val_run(d), t.last()));
    if s < t.len() - 1 {
        assert forall|e: int| s < e < d.len() implies (#[trigger] d[e] matches AmpEv::Expired { now, .. } ==> now < spec_sat_add(d[s]->Asked_now, spec_sat3(d[s]->Asked_pto_us))) by {
            assert(d[e] == t[e]);
        }
        assert forall|e: int| s < e < d.len() implies (#[trigger] d[e] matches AmpEv::Started { now, .. } ==> now < spec_sat_add(d[s]->Asked_now, spec_sat3(d[s]->Asked_pto_us))) by {
            assert(d[e] == t[e]);
        }
        assert forall|e: int| s < e < d.len() implies (#[trigger] d[e] matches AmpEv::Answered(x) ==> x != d[s]->Asked_data) by {
            assert(d[e] == t[e]);
        }
        assert(d[s] == t[s]);
        lemma_still_waits(d, s);
        assert(t[t.len() - 1] == t.last());
    }
}

/// Of a path not confirmed to carry 1200 bytes: a challenge that is out on it, validated, went in that size; and only such a
/// path fails its MTU check. No handshake validated one that is so.
pub open spec fn mtu_kept(v: PathVal) -> bool {
    &&& v.state is Validated && !v.mtu_ok && !v.owed && v.challenge is Some ==> (v.challenge->0).2
    &&& v.mtu_failed ==> v.state is Validated && !v.mtu_ok
}

proof fn lemma_mtu_kept(t: Seq<AmpEv>)
    requires
        run_may(t),
    ensures
        mtu_kept(val_run(t)),
        !val_run(t).mtu_ok ==> forall|n: int| 0 <= n < t.len() ==> !(#[trigger] t[n] is Validated),
    decreases t.len(),
{
    if t.len() > 0 {
        let d = t.drop_last();
        lemma_mtu_kept(d);
        if !val_run(t).mtu_ok {
            assert(!val_run(d).mtu_ok);
            assert forall|n: int| 0 <= n < t.len() implies !(#[trigger] t[n] is Validated) by {
                if n < d.len() {
                    assert(d[n] == t[n]);
                }
            }
        }
    }
}

/// The index of an expiry that gave up a challenge of 1200 bytes, where the path is marked or remembers one (`lost`).
proof fn lemma_mtu_expired(t: Seq<AmpEv>) -> (n: int)
    requires
        run_may(t),
        val_run(t).mtu_failed || val_run(t).lost > 0,
    ensures
        0 <= n < t.len(),
        t[n] is Expired,
        !val_run(t.take(n)).owed,
        val_run(t.take(n)).challenge matches Some(c) && c.2,
    decreases t.len(),
{
    let d = t.drop_last();
    let n = t.len() - 1;
    assert(t.take(n) =~= d);
    if val_run(d).mtu_failed || val_run(d).lost > 0 {
        let m = lemma_mtu_expired(d);
        assert(d[m] == t[m]);
        assert(d.take(m) =~= t.take(m));
        m
    } else {
        lemma_mtu_kept(d);
        n
    }
}

/// The challenge asked at `s` of `t`, in a datagram of 1200 bytes, is the one given up at `e`: nothing between answered it, and
/// three PTOs, as they were at `s`, had passed.
pub open spec fn mtu_gave_up(t: Seq<AmpEv>, s: int, e: int) -> bool {
    &&& 0 <= s < e < t.len()
    &&& t[e] is Expired
    &&& exists|c: ([u8; 8], u64, bool)| #[trigger] asked_at(t.take(e), s, c) && c.2
    &&& t[s] matches AmpEv::Asked { padded, now, pto_us, .. } && padded && t[e]->Expired_now >= spec_sat_add(now, spec_sat3(pto_us))
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-14.2
//# If a QUIC endpoint determines that the PMTU between any pair of local
//# and remote IP addresses cannot support the smallest allowed maximum
//# datagram size of 1200 bytes, it MUST immediately cease sending QUIC
//# packets, except for those in PMTU probes or those containing
//# CONNECTION_CLOSE frames, on the affected path.
/// A path marked as carrying no 1200 bytes: a challenge sent on it in a datagram of that size stayed unanswered for three PTOs,
/// as they were at the send; and no handshake showed that it carries as much.
pub proof fn theorem_mtu_failed_rfc9000_14_2(p: SpecPath) -> (w: (int, int))
    requires
        path_ran(p),
        p.mtu_failed,
    ensures
        mtu_gave_up(p.amp_trace, w.0, w.1),
        p.state is Validated && !p.mtu_ok,
        forall|n: int| 0 <= n < p.amp_trace.len() ==> !(#[trigger] p.amp_trace[n] is Validated),
{
    reveal(path_ran);
    let t = p.amp_trace;
    lemma_mtu_kept(t);
    let j = lemma_mtu_expired(t);
    lemma_run_prefix(t, j);
    let i = lemma_asked(t.take(j));
    let c = val_run(t.take(j)).challenge->0;
    assert(c.2);
    assert(asked_at(t.take(j), i, c));
    assert(t.take(j)[i] == t[i]);
    (i, j)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
//# Prior to validating the client address, servers MUST NOT send more
//# than three times as many bytes as the number of bytes they have
//# received.
/// At every send to an address not validated by then, the bytes sent there, this datagram's among them, are at most three
/// times those received from it by then.
pub proof fn theorem_amp_rfc9000_8_1(t: Seq<AmpEv>, n: int)
    requires
        amp_ok(t),
        0 <= n < t.len(),
        t[n] is Sent,
        !validated_in(t.take(n)),
    ensures
        sent_sum(t.take(n)) + t[n]->Sent_0 <= 3 * recv_sum(t.take(n)),
{
    let u = t.take(n + 1);
    assert(u.drop_last() =~= t.take(n));
    assert(u.last() == t[n]);
    assert(!validated_in(u));
}

// ---- §14.2: a challenge of 1200 bytes stays taken until one such is answered.

/// What the path still answers for, oldest first: the kept challenges, then the one out.
pub open spec fn still_kept(v: PathVal) -> Seq<([u8; 8], bool)> {
    match v.challenge {
        Some(c) if !v.owed => v.past.push((c.0, c.2)),
        _ => v.past,
    }
}

/// Each challenge of 1200 bytes among the newest sent is still kept, no older there than among the sent, unless the path
/// takes 1200 bytes.
#[verifier::opaque]
pub open spec fn wide_ring(v: PathVal) -> bool {
    &&& v.past.len() <= PAST_CAP
    &&& v.sent.len() <= PAST_CAP
    &&& !v.mtu_ok ==> forall|i: int| 0 <= i < v.sent.len() && (#[trigger] v.sent[i]).1 ==> kept_as(still_kept(v), v.sent[i].0, v.sent.len() - i)
}

/// `d` is in `s`, at most `n` from its end.
pub open spec fn kept_as(s: Seq<([u8; 8], bool)>, d: [u8; 8], n: int) -> bool {
    exists|j: int| 0 <= j < s.len() && (#[trigger] s[j]).0 == d && s.len() - j <= n
}

/// One more kept: what is at most `PAST_CAP` from the end stays.
proof fn lemma_kept_push(s: Seq<([u8; 8], bool)>, e: ([u8; 8], bool), d: [u8; 8], n: int)
    requires
        s.len() <= PAST_CAP,
        n <= PAST_CAP,
        kept_as(s.push(e), d, n),
    ensures
        kept_as(past_push(s, e), d, n),
{
    let k = s.push(e);
    let j = choose|j: int| 0 <= j < k.len() && (#[trigger] k[j]).0 == d && k.len() - j <= n;
    let r = past_push(s, e);
    if s.len() < PAST_CAP {
        assert(r[j] == k[j]);
    } else {
        assert(r[j - 1] == k[j]);
    }
}

proof fn lemma_wide_step(v: PathVal, e: AmpEv)
    requires
        wide_ring(v),
        val_may(v, e),
    ensures
        wide_ring(val_step(v, e)),
{
    reveal(wide_ring);
    let w = val_step(v, e);
    if !w.mtu_ok {
        assert(!v.mtu_ok);
        assert forall|i: int| 0 <= i < w.sent.len() && (#[trigger] w.sent[i]).1 implies kept_as(still_kept(w), w.sent[i].0, w.sent.len() - i) by {
            let d = w.sent[i].0;
            let n = w.sent.len() - i;
            match e {
                AmpEv::Asked { data, padded, .. } => {
                    let k = still_kept(w);
                    if i == w.sent.len() - 1 {
                        assert(k[k.len() - 1].0 == d);
                    } else {
                        let o = if v.sent.len() < PAST_CAP { i } else { i + 1 };
                        assert(v.sent[o] == w.sent[i]);
                        assert(v.sent.len() - o == n - 1);
                        assert(kept_as(v.past, d, n - 1));
                        let j = choose|j: int| 0 <= j < v.past.len() && (#[trigger] v.past[j]).0 == d && v.past.len() - j <= n - 1;
                        if v.past.len() > MAX_PAST {
                            assert(k[j - 1] == v.past[j]);
                        } else {
                            assert(k[j] == v.past[j]);
                        }
                    }
                },
                AmpEv::Started { .. } => {
                    assert(v.sent[i] == w.sent[i]);
                    assert(kept_as(still_kept(v), d, n));
                    match v.challenge {
                        Some(c) if !v.owed => lemma_kept_push(v.past, (c.0, c.2), d, n),
                        _ => {},
                    }
                },
                AmpEv::Expired { .. } => {
                    assert(v.sent[i] == w.sent[i]);
                    assert(kept_as(still_kept(v), d, n));
                    let c = v.challenge->0;
                    lemma_kept_push(v.past, (c.0, c.2), d, n);
                },
                AmpEv::Answered(x) => {
                    assert(v.sent[i] == w.sent[i]);
                    assert(kept_as(still_kept(v), d, n));
                    // A padded answer would show the size.
                    assert(!past_wide(v.sent, x));
                    assert(w.sent.contains((d, true)));
                    let s = still_kept(v);
                    let j = choose|j: int| 0 <= j < s.len() && (#[trigger] s[j]).0 == d && s.len() - j <= n;
                    match v.challenge {
                        Some(c) if !v.owed => {
                            if c.0 == x {
                                assert(j < v.past.len());
                                assert(still_kept(w)[j] == s[j]);
                            } else if !c.2 {
                                lemma_kept_push(v.past, (c.0, c.2), d, n);
                            }
                        },
                        _ => {},
                    }
                },
                _ => {
                    assert(v.sent[i] == w.sent[i]);
                    assert(kept_as(still_kept(v), d, n));
                },
            }
        }
    }
}

proof fn lemma_wide_run(t: Seq<AmpEv>)
    requires
        run_may(t),
    ensures
        wide_ring(val_run(t)),
    decreases t.len(),
{
    if t.len() == 0 {
        reveal(wide_ring);
    } else {
        lemma_wide_run(t.drop_last());
        lemma_wide_step(val_run(t.drop_last()), t.last());
    }
}

/// What was sent changes by a send alone, and `mtu_ok` is never taken back.
proof fn lemma_sizes_run(a: Seq<AmpEv>, b: Seq<AmpEv>)
    requires
        super::path_heard::tr_grew(a, b),
        forall|n: int| a.len() <= n < b.len() ==> !(#[trigger] b[n] is Asked),
    ensures
        val_run(b).sent == val_run(a).sent,
        val_run(a).mtu_ok ==> val_run(b).mtu_ok,
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        assert(super::path_heard::tr_grew(a, b.drop_last()));
        assert forall|n: int| a.len() <= n < b.drop_last().len() implies !(#[trigger] b.drop_last()[n] is Asked) by {
            assert(b.drop_last()[n] == b[n]);
        }
        lemma_sizes_run(a, b.drop_last());
        assert(!(b[b.len() - 1] is Asked));
    }
}

/// ... said of two states of a path.
pub proof fn lemma_sizes_grew(p: SpecPath, r: SpecPath)
    requires
        path_ran(p),
        path_ran(r),
        super::path_heard::tr_grew(p.amp_trace, r.amp_trace),
        forall|n: int| p.amp_trace.len() <= n < r.amp_trace.len() ==> !(#[trigger] r.amp_trace[n] is Asked),
    ensures
        crate::conn::size_kept(p, r),
{
    reveal(path_ran);
    lemma_sizes_run(p.amp_trace, r.amp_trace);
    assert(val_run(p.amp_trace) == val_of(p));
    assert(val_run(r.amp_trace) == val_of(r));
}

/// RFC 9000 §14.2: while a path has not shown that it takes 1200 bytes, it still takes the data of each of the newest
/// challenges it sent in a datagram of that size.
pub proof fn lemma_wide_taken(p: SpecPath, d: [u8; 8])
    requires
        path_ran(p),
        crate::path::past_wide(p.sent, d),
        !p.mtu_ok,
    ensures
        crate::path::takes(p, d),
{
    reveal(path_ran);
    lemma_wide_run(p.amp_trace);
    reveal(wide_ring);
    let v = val_run(p.amp_trace);
    assert(v == val_of(p));
    let i = choose|i: int| 0 <= i < v.sent.len() && v.sent[i] == (d, true);
    assert(v.sent[i].1);
    assert(kept_as(still_kept(v), d, v.sent.len() - i));
    let s = still_kept(v);
    let j = choose|j: int| 0 <= j < s.len() && (#[trigger] s[j]).0 == d && s.len() - j <= v.sent.len() - i;
    if j < v.past.len() {
        assert(v.past[j] == s[j]);
        assert(v.past.contains((d, s[j].1)));
    }
}

} // verus!

//! RFC 9000 §13.3: what counts as sent was sent, and is not lost. A frame that must reach the client is owed, or in a packet in flight
//! (or one detected acknowledged or lost whose report waits, `carry`), or in one acknowledged (`acked_once`). `told_held` says so of
//! HANDSHAKE_DONE, of every state a connection reaches: with nothing waiting (`rec_has_backlog`), a frame not owed is in no lost packet
//! alone.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::ld_heard::did_one;
use super::ld_run::*;
#[cfg(verus_keep_ghost)]
use super::ld_sent::*;
#[cfg(verus_keep_ghost)]
use super::ld_once::*;
#[cfg(verus_keep_ghost)]
use crate::conn::one_a_level;
#[cfg(verus_keep_ghost)]
use crate::api::recovery::*;
use crate::api_spec::conn_api::{SpecRecord, SpecRecovery};
use crate::conn::HsDone;
use crate::datagram::{PathId, SpecOutPacket};
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::frame::{frame_wf, spec_frame_type};
#[cfg(verus_keep_ghost)]
use crate::payload::{frame_permitted, frames_sendable};
#[cfg(verus_keep_ghost)]
use crate::rec_frames::{desc_spec, descs};
#[cfg(verus_keep_ghost)]
use crate::conn::{done_rec, done_rec_to, done_report};
use crate::payload::PacketKind;
use crate::sent::RecFrame;

verus! {

/// Something that a packet carries and we send until it is acknowledged: a frame, byte `at` of our CRYPTO data or of stream `id`, or
/// the end of that stream.
pub enum Claim {
    Is(RecFrame),
    Crypto { at: int },
    Byte { id: u64, at: int },
    End { id: u64 },
}

/// The frames of a record hold it.
pub open spec fn bears(fs: Seq<RecFrame>, q: Claim) -> bool {
    match q {
        Claim::Is(f) => fs.contains(f),
        Claim::Crypto { at } => exists|i: int| 0 <= i < fs.len() && ((#[trigger] fs[i]) matches RecFrame::Crypto { off, len } && off <= at < off + len),
        Claim::Byte { id, at } => exists|i: int|
            0 <= i < fs.len() && ((#[trigger] fs[i]) matches RecFrame::Stream { id: d, off, len, .. } && d == id && off <= at < off + len),
        Claim::End { id } => exists|i: int| 0 <= i < fs.len() && ((#[trigger] fs[i]) matches RecFrame::Stream { id: d, fin, .. } && d == id && fin),
    }
}

/// A 1-RTT packet in flight carried `f`.
#[verifier::opaque]
pub open spec fn aloft(s: LdState, f: Claim) -> bool {
    exists|x: int| 0 <= x < s.fl[2].len() && bears((#[trigger] s.fl[2][x]).frames, f)
}

/// ... or one detected acknowledged or lost, whose report waits.
#[verifier::opaque]
pub open spec fn waits(v: SpecRecovery, f: Claim) -> bool {
    exists|i: int, j: int|
        0 <= i < v.backlog.len() && v.backlog[i].space == 2 && v.backlog[i].next <= j < v.backlog[i].records.len()
            && bears((#[trigger] v.backlog[i].records[j]).frames, f)
}

pub open spec fn carry(s: LdState, f: Claim) -> bool {
    aloft(s, f) || waits(s.v, f)
}

/// Step `t` acknowledged the 1-RTT packet of record `q`.
pub open spec fn acks_rec(r: LdRun, t: int, x: int) -> bool {
    r.steps[t].act matches LdAct::Acked { k, i, j, .. } && k is OneRtt && i <= x < j
}

/// The client acknowledged a 1-RTT packet that carried `f`, among the first `m` steps.
#[verifier::opaque]
pub open spec fn acked_once(r: LdRun, m: int, f: Claim) -> bool {
    exists|t: int, x: int| 0 <= t < m && #[trigger] acks_rec(r, t, x) && bears(r.at(t).fl[2][x].frames, f)
}

/// A record below 1-RTT is of CRYPTO data alone (RFC 9000 §12.4, Table 3).
pub open spec fn low_ok(r: SpecRecord) -> bool {
    forall|i: int| 0 <= i < r.frames.len() ==> #[trigger] r.frames[i] is Crypto
}

/// So is each that recovery holds.
#[verifier::opaque]
pub open spec fn low(s: LdState) -> bool {
    &&& forall|i: int, x: int| 0 <= i < 2 && 0 <= x < s.fl[i].len() ==> low_ok(#[trigger] s.fl[i][x])
    &&& forall|i: int, j: int|
        0 <= i < s.v.backlog.len() && s.v.backlog[i].space != 2 && 0 <= j < s.v.backlog[i].records.len() ==> low_ok(#[trigger] s.v.backlog[i].records[j])
}

/// HANDSHAKE_DONE's state `done` is what became of the packets that carried it, and at most one record carries it (`lone_done`).
#[verifier::opaque]
pub open spec fn told_held(r: LdRun, done: HsDone) -> bool {
    &&& told_kept(r, done)
    &&& lone_done(r, done)
}

/// A space given up stays so.
pub proof fn lemma_gen_prefix(o: LdRun, n: LdRun)
    requires
        ld_ok(n),
        n.grew(o),
    ensures
        n.now_state().v.space_gen[2] == 0 ==> o.now_state().v.space_gen[2] == 0,
{
    let i = o.steps.len() as int;
    assert(i <= n.steps.len()) by {
        reveal(LdRun::grew);
    }
    lemma_run_at(o, n, i);
    if n.now_state().v.space_gen[2] == 0 {
        lemma_gen_back(n, i, n.steps.len() as int);
    }
}

/// HANDSHAKE_DONE counts as sent, or as acknowledged, only once the handshake is complete (RFC 9000 §19.20).
pub open spec fn done_late(r: LdRun, done: HsDone, complete: bool) -> bool {
    (done is Sent || done is Acked) && r.now_state().v.space_gen[2] == 0 ==> complete
}

/// A report moves the frame's state only out of Sent.
pub proof fn lemma_late_pump(r: LdRun, done: HsDone, complete: bool)
    requires
        ld_ok(r),
        told_held(r, done),
        done_late(r, done, complete),
        r.now_state().v.space_gen[2] == 0,
    ensures
        done_report(done, pump_report(r.now_state().v)) != done ==> done is Sent,
{
    let v = r.now_state().v;
    lemma_at_shape(r, r.steps.len() as int);
    reveal(told_held);
    reveal(told_kept);
    if let Some((_, q)) = pump_report(v) {
        lemma_done_in(q.frames);
        if q.frames.contains(RecFrame::HandshakeDone) {
            reveal(low);
            let b = v.backlog[0];
            assert(b.next < b.records.len());
            if b.space != 2 {
                assert(low_ok(b.records[b.next as int]));
                let i = choose|i: int| 0 <= i < q.frames.len() && q.frames[i] == RecFrame::HandshakeDone;
                assert(q.frames[i] is Crypto);
            }
            super::ld_once::lemma_report_sent(r, done);
        }
    }
}

/// `told_held` but for the records' count.
#[verifier::opaque]
pub open spec fn told_kept(r: LdRun, done: HsDone) -> bool {
    &&& low(r.now_state())
    &&& r.now_state().v.space_gen[2] == 0 && done is Sent ==> carry(r.now_state(), Claim::Is(RecFrame::HandshakeDone))
    &&& done is Acked ==> acked_once(r, r.steps.len() as int, Claim::Is(RecFrame::HandshakeDone))
}

// =====================================================================================================================
// One step
// =====================================================================================================================

proof fn lemma_aloft_at(s: LdState, x: int, f: Claim)
    requires
        0 <= x < s.fl[2].len(),
        bears(s.fl[2][x].frames, f),
    ensures
        aloft(s, f),
{
    reveal(aloft);
}

proof fn lemma_waits_at(v: SpecRecovery, i: int, j: int, f: Claim)
    requires
        0 <= i < v.backlog.len(),
        v.backlog[i].space == 2,
        v.backlog[i].next <= j < v.backlog[i].records.len(),
        bears(v.backlog[i].records[j].frames, f),
    ensures
        waits(v, f),
{
    reveal(waits);
}

/// Detected records join the backlog; what waited waits.
proof fn lemma_push_waits(v: SpecRecovery, w: SpecRecovery, k: PacketKind, lost: bool, recs: Seq<SpecRecord>, f: Claim, mad: u64)
    requires
        detected(v, w, k, lost, recs, mad),
    ensures
        waits(v, f) ==> waits(w, f),
        k is OneRtt ==> forall|x: int| 0 <= x < recs.len() && bears((#[trigger] recs[x]).frames, f) ==> waits(w, f),
{
    if waits(v, f) {
        reveal(waits);
        let (i, j) = choose|i: int, j: int|
            0 <= i < v.backlog.len() && v.backlog[i].space == 2 && v.backlog[i].next <= j < v.backlog[i].records.len()
                && bears((#[trigger] v.backlog[i].records[j]).frames, f);
        assert(w.backlog[i] == v.backlog[i]);
        lemma_waits_at(w, i, j, f);
    }
    if k is OneRtt {
        assert forall|x: int| 0 <= x < recs.len() && bears((#[trigger] recs[x]).frames, f) implies waits(w, f) by {
            lemma_waits_at(w, v.backlog.len() as int, x, f);
        }
    }
}

/// `lemma_carry_step` of an eviction.
#[verifier::spinoff_prover]
proof fn lemma_carry_evicted(a: LdState, act: LdAct, b: LdState, f: Claim)
    requires
        a.fl.len() == 3,
        a.v.space_gen.len() == 3,
        ld_step(a, act, b),
        act is Evicted,
        b.v.space_gen[2] == 0,
        carry(a, f),
    ensures
        carry(b, f),
{
    let s = a.fl[2];
    let k = act->Evicted_k;
    let u = a.fl[sp(k)];
    let e = evict_n(a, k);
    assert(u.subrange(1, 1 + e).len() == e);
    lemma_evict_recs(u, e);
    lemma_push_waits(a.v, b.v, k, true, u.subrange(1, 1 + e), f, act->Evicted_mad);
    if aloft(a, f) {
        reveal(aloft);
        let x = choose|x: int| 0 <= x < s.len() && bears((#[trigger] s[x]).frames, f);
        if k is OneRtt {
            if x < 1 {
                assert(b.fl[2][x].frames == s[x].frames);
            } else if x < 1 + e {
                assert(u.subrange(1, 1 + e)[x - 1] == s[x]);
            } else {
                assert(b.fl[2][x - e].frames == s[x].frames);
            }
        } else {
            assert(b.fl[2] == s);
        }
    }
}

/// No step but a report's or the space's end takes a frame out of `carry`.
#[verifier::spinoff_prover]
proof fn lemma_carry_step(a: LdState, act: LdAct, b: LdState, f: Claim)
    requires
        a.fl.len() == 3,
        a.v.space_gen.len() == 3,
        ld_step(a, act, b),
        !(act is Pump),
        b.v.space_gen[2] == 0,
        carry(a, f),
    ensures
        carry(b, f),
{
    let s = a.fl[2];
    match act {
        LdAct::Sent { k, r, probe } => {
            if aloft(a, f) {
                reveal(aloft);
                let x = choose|x: int| 0 <= x < s.len() && bears((#[trigger] s[x]).frames, f);
                assert(b.fl[2][x] == s[x]);
            } else {
                reveal(waits);
            }
        },
        LdAct::Acked { k, lo, hi, i, j } => {
            let u = a.fl[sp(k)];
            lemma_push_waits(a.v, b.v, k, false, u.subrange(i, j), f, 0);
            if aloft(a, f) {
                reveal(aloft);
                let x = choose|x: int| 0 <= x < s.len() && bears((#[trigger] s[x]).frames, f);
                if k is OneRtt {
                    if i <= x < j {
                        assert(u.subrange(i, j)[x - i] == s[x]);
                    } else if x < i {
                        assert(b.fl[2][x] == s[x]);
                    } else {
                        let t = s.subrange(j, s.len() as int);
                        assert(t[x - j] == s[x]);
                        assert(b.fl[2][i + (x - j)] == first_after_acked(t)[x - j]);
                        assert(b.fl[2][i + (x - j)].frames == s[x].frames);
                    }
                } else {
                    assert(b.fl[2] == s);
                }
            }
        },
        LdAct::Lost { k, now, q, n, mad } => {
            let u = a.fl[sp(k)];
            lemma_push_waits(a.v, b.v, k, true, u.take(n), f, mad);
            if aloft(a, f) {
                reveal(aloft);
                let x = choose|x: int| 0 <= x < s.len() && bears((#[trigger] s[x]).frames, f);
                if k is OneRtt {
                    if x < n {
                        assert(u.take(n)[x] == s[x]);
                    } else {
                        assert(b.fl[2][x - n] == s[x]);
                    }
                } else {
                    assert(b.fl[2] == s);
                }
            }
        },
        LdAct::Evicted { .. } => {
            lemma_carry_evicted(a, act, b, f);
        },
        _ => {
            assert(b.fl[2] == s && b.v.backlog == a.v.backlog);
            reveal(aloft);
            reveal(waits);
        },
    }
}

/// The step that sends a 1-RTT packet with `f`.
pub(super) proof fn lemma_carry_sent(a: LdState, act: LdAct, b: LdState, f: Claim)
    requires
        a.fl.len() == 3,
        ld_step(a, act, b),
        act matches LdAct::Sent { k, r, .. } && k is OneRtt && bears(r.frames, f),
    ensures
        carry(b, f),
{
    let s = b.fl[2];
    assert(s.last() == act->Sent_r);
    lemma_aloft_at(b, s.len() - 1, f);
}

/// A report: what it took waits no more, all else as before.
pub(super) proof fn lemma_carry_pump(a: LdState, act: LdAct, b: LdState, f: Claim)
    requires
        rec_inv(a.v),
        ld_step(a, act, b),
        act is Pump,
        a.v.space_gen[2] == 0,
        carry(a, f),
        !carry(b, f),
    ensures
        pump_report(a.v) matches Some((_, r)) && bears(r.frames, f),
{
    if aloft(a, f) {
        reveal(aloft);
        assert(b.fl == a.fl);
        assert(aloft(b, f));
    } else {
        reveal(waits);
        let (v, w) = (a.v, b.v);
        let (i, j) = choose|i: int, j: int|
            0 <= i < v.backlog.len() && v.backlog[i].space == 2 && v.backlog[i].next <= j < v.backlog[i].records.len()
                && bears((#[trigger] v.backlog[i].records[j]).frames, f);
        assert(v.backlog[i].gen <= v.space_gen[2]);
        if v.teardown > 0 {
            assert(w.backlog[i].records[j] == v.backlog[i].records[j]);
            assert(waits(w, f));
        } else if i == 0 && j == v.backlog[0].next {
        } else if v.backlog[0].next + 1 >= v.backlog[0].records.len() {
            assert(w.backlog =~= v.backlog.skip(1));
            assert(w.backlog[i - 1] == v.backlog[i]);
            lemma_waits_at(w, i - 1, j, f);
        } else {
            assert(w.backlog[i].records[j] == v.backlog[i].records[j]);
            lemma_waits_at(w, i, j, f);
        }
    }
}

/// What a step sends below 1-RTT is CRYPTO data.
pub open spec fn sends_low(act: LdAct) -> bool {
    act matches LdAct::Sent { k, r, .. } ==> k is OneRtt || low_ok(r)
}

#[verifier::spinoff_prover]
proof fn lemma_low_fl(a: LdState, act: LdAct, b: LdState)
    requires
        a.fl.len() == 3,
        rec_inv(a.v),
        ld_step(a, act, b),
        sends_low(act),
        low(a),
    ensures
        forall|i: int, x: int| 0 <= i < 2 && 0 <= x < b.fl[i].len() ==> low_ok(#[trigger] b.fl[i][x]),
{
    reveal(low);
    assert forall|i: int, x: int| 0 <= i < 2 && 0 <= x < b.fl[i].len() implies low_ok(#[trigger] b.fl[i][x]) by {
        let s = a.fl[i];
        match act {
            LdAct::Sent { k, r, probe } => {
                if x < s.len() {
                    assert(b.fl[i][x] == s[x]);
                }
            },
            LdAct::Acked { k, lo, hi, i: i0, j } if sp(k) == i => {
                if x < i0 {
                    assert(b.fl[i][x] == s[x]);
                } else {
                    assert(s.subrange(j, s.len() as int)[x - i0] == s[j + x - i0]);
                    assert(b.fl[i][x].frames == s[j + x - i0].frames);
                    assert(low_ok(s[j + x - i0]));
                }
            },
            LdAct::Lost { k, now, q, n, .. } if sp(k) == i => assert(b.fl[i][x] == s[n + x]),
            LdAct::Evicted { k, .. } if sp(k) == i => {
                lemma_evict_recs(s, evict_n(a, k));
                let y = if x < 1 { x } else { x + evict_n(a, k) };
                assert(b.fl[i][x].frames == s[y].frames);
                assert(low_ok(s[y]));
            },
            _ => assert(b.fl[i] == s),
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_low_step(a: LdState, act: LdAct, b: LdState)
    requires
        a.fl.len() == 3,
        rec_inv(a.v),
        ld_step(a, act, b),
        sends_low(act),
        low(a),
    ensures
        low(b),
{
    lemma_low_fl(a, act, b);
    reveal(low);
    let (v, w) = (a.v, b.v);
    assert forall|i: int, j: int|
        0 <= i < w.backlog.len() && w.backlog[i].space != 2 && 0 <= j < w.backlog[i].records.len() implies low_ok(#[trigger] w.backlog[i].records[j]) by {
        let i0 = if act is Pump && w.backlog.len() < v.backlog.len() { i + 1 } else { i };
        if i0 < v.backlog.len() {
            assert(w.backlog[i].records == v.backlog[i0].records && w.backlog[i].space == v.backlog[i0].space);
            assert(low_ok(v.backlog[i0].records[j]));
        } else {
            match act {
                LdAct::Acked { k, lo, hi, i: x, j: y } => assert(w.backlog[i].records[j] == a.fl[sp(k)][x + j]),
                LdAct::Lost { k, now, q, n, .. } => assert(w.backlog[i].records[j] == a.fl[sp(k)][j]),
                LdAct::Evicted { k, .. } => assert(w.backlog[i].records[j] == a.fl[sp(k)][1 + j]),
                _ => {},
            }
        }
    }
}

// =====================================================================================================================
// Along a run
// =====================================================================================================================

pub proof fn lemma_acked_more(o: LdRun, n: LdRun, f: Claim)
    requires
        n.grew(o),
        acked_once(o, o.steps.len() as int, f),
    ensures
        acked_once(n, n.steps.len() as int, f),
{
    reveal(acked_once);
    reveal(LdRun::grew);
    let m = o.steps.len() as int;
    let (t, x) = choose|t: int, x: int| 0 <= t < m && #[trigger] acks_rec(o, t, x) && bears(o.at(t).fl[2][x].frames, f);
    assert forall|i: int| 0 <= i < m implies n.steps[i] == o.steps[i] by {
        assert(n.steps.subrange(0, m)[i] == n.steps[i]);
    }
    assert(n.at(t) == o.at(t));
    assert(acks_rec(n, t, x));
}

/// No step adds a space or takes one.
#[verifier::spinoff_prover]
proof fn lemma_step_len(a: LdState, act: LdAct, b: LdState)
    requires
        a.fl.len() == 3,
        ld_step(a, act, b),
    ensures
        b.fl.len() == 3,
{
}

pub(super) proof fn lemma_at_shape(r: LdRun, m: int)
    requires
        ld_ok(r),
        0 <= m <= r.steps.len(),
    ensures
        r.at(m).fl.len() == 3,
        rec_inv(r.at(m).v),
    decreases m,
{
    hide(ld_step);
    if m > 0 {
        lemma_at_shape(r, m - 1);
        super::ld_fate::lemma_fit(r, m - 1);
        super::ld_thm::lemma_at(r, m - 1);
        let (a, act, b) = (r.at(m - 1), r.steps[m - 1].act, r.at(m));
        lemma_step_len(a, act, b);
    } else {
        lemma_ld_init_fit(r.first);
        reveal(ld_fit);
    }
}

/// The space's generation only grows.
pub(super) proof fn lemma_gen_back(r: LdRun, i: int, m: int)
    requires
        ld_ok(r),
        0 <= i <= m <= r.steps.len(),
        r.at(m).v.space_gen[2] == 0,
    ensures
        r.at(i).v.space_gen[2] == 0,
    decreases m - i,
{
    if i < m {
        lemma_at_shape(r, m - 1);
        super::ld_thm::lemma_at(r, m - 1);
        let (a, act, b) = (r.at(m - 1), r.steps[m - 1].act, r.at(m));
        assert(ld_step(a, act, b));
        assert(a.v.space_gen[2] == 0) by {
            if act is Pump {
                assert(b.v.space_gen == a.v.space_gen);
            }
        }
        lemma_gen_back(r, i, m - 1);
    }
}

/// With no report between.
pub(super) proof fn lemma_carry_on(r: LdRun, i: int, m: int, f: Claim)
    requires
        ld_ok(r),
        0 <= i <= m <= r.steps.len(),
        forall|t: int| i <= t < m ==> !((#[trigger] r.steps[t]).act is Pump),
        r.at(m).v.space_gen[2] == 0,
        carry(r.at(i), f),
    ensures
        carry(r.at(m), f),
    decreases m - i,
{
    if i < m {
        lemma_gen_back(r, m - 1, m);
        lemma_carry_on(r, i, m - 1, f);
        lemma_at_shape(r, m - 1);
        super::ld_thm::lemma_at(r, m - 1);
        lemma_carry_step(r.at(m - 1), r.steps[m - 1].act, r.at(m), f);
    }
}

proof fn lemma_low_on(r: LdRun, i: int, m: int)
    requires
        ld_ok(r),
        0 <= i <= m <= r.steps.len(),
        forall|t: int| i <= t < m ==> sends_low((#[trigger] r.steps[t]).act),
        low(r.at(i)),
    ensures
        low(r.at(m)),
    decreases m - i,
{
    if i < m {
        lemma_low_on(r, i, m - 1);
        lemma_at_shape(r, m - 1);
        super::ld_thm::lemma_at(r, m - 1);
        lemma_low_step(r.at(m - 1), r.steps[m - 1].act, r.at(m));
    }
}

/// Of the acknowledged records in the backlog after `m` steps, each was acknowledged by one of them.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_backlog_acked(r: LdRun, m: int, i: int, j: int, f: Claim)
    requires
        ld_ok(r),
        0 <= m <= r.steps.len(),
        0 <= i < r.at(m).v.backlog.len(),
        !r.at(m).v.backlog[i].lost,
        r.at(m).v.backlog[i].space == 2,
        0 <= j < r.at(m).v.backlog[i].records.len(),
        bears(r.at(m).v.backlog[i].records[j].frames, f),
    ensures
        acked_once(r, m, f),
    decreases m,
{
    if m > 0 {
        let (a, act, b) = (r.at(m - 1), r.steps[m - 1].act, r.at(m));
        lemma_at_shape(r, m - 1);
        super::ld_thm::lemma_at(r, m - 1);
        let (v, w) = (a.v, b.v);
        // the batch in the step before
        let i0 = if act is Pump && w.backlog.len() < v.backlog.len() { i + 1 } else { i };
        if i0 < v.backlog.len() {
            assert(w.backlog[i].records == v.backlog[i0].records && w.backlog[i].lost == v.backlog[i0].lost && w.backlog[i].space
                == v.backlog[i0].space);
            lemma_backlog_acked(r, m - 1, i0, j, f);
            reveal(acked_once);
            let (t, x) = choose|t: int, x: int| 0 <= t < m - 1 && #[trigger] acks_rec(r, t, x) && bears(r.at(t).fl[2][x].frames, f);
            assert(acks_rec(r, t, x));
        } else {
            assert(act is Acked);
            let (k, x0, y0) = (act->Acked_k, act->Acked_i, act->Acked_j);
            assert(k is OneRtt);
            assert(w.backlog[i].records[j] == a.fl[2][x0 + j]);
            assert(acks_rec(r, m - 1, x0 + j));
            reveal(acked_once);
        }
    }
}

// =====================================================================================================================
// HANDSHAKE_DONE
// =====================================================================================================================

pub proof fn lemma_done_in(fs: Seq<RecFrame>)
    ensures
        done_rec(fs) == fs.contains(RecFrame::HandshakeDone),
{
    reveal(done_rec_to);
    if done_rec(fs) {
        let i = choose|i: int| 0 <= i < fs.len() && #[trigger] fs[i] is HandshakeDone;
        assert(fs[i] == RecFrame::HandshakeDone);
    }
    if fs.contains(RecFrame::HandshakeDone) {
        let i = choose|i: int| 0 <= i < fs.len() && fs[i] == RecFrame::HandshakeDone;
        assert(fs[i] is HandshakeDone);
    }
}

/// Nothing counts as sent yet.
pub proof fn lemma_told_none(r: LdRun, done: HsDone)
    requires
        r.steps.len() == 0,
        !(done is Sent || done is Acked),
    ensures
        told_held(r, done),
{
    reveal(told_held);
    reveal(told_kept);
    reveal(low);
    super::ld_once::lemma_lone_start(r, done);
}

proof fn lemma_low_start(r: LdRun)
    ensures
        low(r.at(0)),
{
    reveal(low);
}

/// Nothing counts as sent.
pub proof fn lemma_told_low(r: LdRun, done: HsDone)
    requires
        ld_ok(r),
        forall|i: int| 0 <= i < r.steps.len() ==> sends_low((#[trigger] r.steps[i]).act),
        !(done is Sent) && !(done is Acked),
        lone_done(r, done),
    ensures
        told_held(r, done),
{
    lemma_low_start(r);
    lemma_low_on(r, 0, r.steps.len() as int);
    reveal(told_held);
    reveal(told_kept);
}

/// The send-only level opened: HANDSHAKE_DONE is no more owed for it (half_rtt.rs).
pub proof fn lemma_told_early(r: LdRun)
    requires
        told_held(r, HsDone::No),
    ensures
        told_held(r, HsDone::Early),
{
    reveal(told_held);
    reveal(told_kept);
    super::ld_once::lemma_lone_change(r, r.steps.len() as int, HsDone::No, HsDone::Early);
}

/// The history went on with no report, and nothing more counts as sent.
pub proof fn lemma_told_on(o: LdRun, n: LdRun, done: HsDone, done2: HsDone)
    requires
        ld_ok(o),
        told_held(o, done),
        n.grew(o),
        ok_kept(o, n),
        forall|i: int| o.steps.len() <= i < n.steps.len() ==> !((#[trigger] n.steps[i]).act is Pump) && sends_low(n.steps[i].act)
            && !sends_done(n.steps[i].act),
        done2 is Sent ==> done is Sent,
        done2 is Acked ==> done is Acked,
        n.now_state().v.space_gen[2] == 0 ==> (done is Sent ==> done2 is Sent) && (done is Acked ==> done2 is Acked),
    ensures
        told_held(n, done2),
{
    reveal(told_held);
    lemma_kept_on(o, n, done, done2);
    let (i, m) = (o.steps.len() as int, n.steps.len() as int);
    assert(i <= m) by {
        reveal(LdRun::grew);
    }
    lemma_ld_ok_on(o, n);
    super::ld_once::lemma_lone_prefix(o, n, done);
    if n.now_state().v.space_gen[2] == 0 {
        super::ld_once::lemma_lone_on(n, i, m, done);
        super::ld_once::lemma_lone_change(n, m, done, done2);
    } else {
        reveal(super::ld_once::lone_at);
    }
}

proof fn lemma_ld_ok_on(o: LdRun, n: LdRun)
    requires
        ld_ok(o),
        ok_kept(o, n),
    ensures
        ld_ok(n),
{
    reveal(ok_kept);
}

/// `lemma_told_on` of all but the records' count, sends at 1-RTT or not.
proof fn lemma_kept_on(o: LdRun, n: LdRun, done: HsDone, done2: HsDone)
    requires
        ld_ok(o),
        told_kept(o, done),
        n.grew(o),
        ok_kept(o, n),
        forall|i: int| o.steps.len() <= i < n.steps.len() ==> !((#[trigger] n.steps[i]).act is Pump) && sends_low(n.steps[i].act),
        done2 is Sent ==> done is Sent,
        done2 is Acked ==> done is Acked,
    ensures
        told_kept(n, done2),
{
    reveal(told_kept);
    let (f, f1) = (Claim::Is(RecFrame::HandshakeDone), RecFrame::HandshakeDone);
    if done2 is Acked {
        lemma_acked_more(o, n, f);
    }
    let (i, m) = (o.steps.len() as int, n.steps.len() as int);
    assert(i <= m) by {
        reveal(LdRun::grew);
    }
    lemma_run_at(o, n, i);
    lemma_low_on(n, i, m);
    if done2 is Sent && n.now_state().v.space_gen[2] == 0 {
        lemma_gen_back(n, i, m);
        lemma_carry_on(n, i, m, f);
    }
}

pub(super) proof fn lemma_run_at(o: LdRun, n: LdRun, i: int)
    requires
        n.grew(o),
        0 <= i <= o.steps.len(),
    ensures
        n.at(i) == o.at(i),
{
    reveal(LdRun::grew);
    if i > 0 {
        assert(n.steps.subrange(0, o.steps.len() as int)[i - 1] == n.steps[i - 1]);
    }
}

/// A report, told to HANDSHAKE_DONE's state.
pub proof fn lemma_told_pump(o: LdRun, n: LdRun, act: LdAct, done: HsDone)
    requires
        ld_ok(o),
        told_held(o, done),
        did_one(o, n, act),
        act is Pump,
    ensures
        told_held(n, done_report(done, pump_report(o.now_state().v))),
{
    let (f, f1) = (Claim::Is(RecFrame::HandshakeDone), RecFrame::HandshakeDone);
    let m = o.steps.len() as int;
    let p = pump_report(o.now_state().v);
    let d2 = done_report(done, p);
    assert(n.grew(o)) by {
        reveal(LdRun::grew);
        assert(n.steps.subrange(0, m) =~= o.steps);
    }
    lemma_run_at(o, n, m);
    super::ld_thm::lemma_at(n, m);
    lemma_at_shape(n, m);
    reveal(told_held);
    reveal(told_kept);
    assert(low(n.now_state())) by {
        lemma_low_step(n.at(m), act, n.at(m + 1));
    }
    if let Some((_, r)) = p {
        lemma_done_in(r.frames);
        reveal(low);
        let b = o.now_state().v.backlog[0];
        assert(b.next < b.records.len());
        if b.space != 2 && r.frames.contains(f1) {
            assert(low_ok(b.records[b.next as int]));
            let i = choose|i: int| 0 <= i < r.frames.len() && r.frames[i] == f1;
            assert(r.frames[i] is Crypto);
        }
    }
    assert(super::ld_once::reports_low(o.now_state().v));
    super::ld_once::lemma_lone_pump(o, n, act, done, d2);
    if d2 is Acked {
        if done is Acked {
            lemma_acked_more(o, n, f);
        } else {
            lemma_backlog_acked(o, m, 0, o.now_state().v.backlog[0].next as int, f);
            lemma_acked_more(o, n, f);
        }
    }
    if d2 is Sent && n.now_state().v.space_gen[2] == 0 {
        lemma_gen_back(n, m, m + 1);
        if !carry(n.now_state(), f) {
            lemma_carry_pump(n.at(m), act, n.at(m + 1), f);
        }
    }
}
/// Each packet in flight of the datagram has its record, of its own frames.
proof fn lemma_stretch_carries(o: LdRun, n: LdRun, ps: Seq<SpecOutPacket>, q: PathId, t: u64)
    requires
        sent_more(sents(o.steps), sents(n.steps), ps, q, t),
    ensures
        sents(n.steps).len() == sents(o.steps).len() + flying(ps).len(),
        forall|x: int| sents(o.steps).len() <= x < sents(n.steps).len() ==> carries(sents(n.steps)[x], #[trigger] flying(ps)[x - sents(o.steps).len()], q, t),
{
    let (a, b) = (sents(o.steps), sents(n.steps));
    assert forall|x: int| a.len() <= x < b.len() implies carries(b[x], #[trigger] flying(ps)[x - a.len()], q, t) by {
        reveal(sent_more);
        let y = x - a.len();
        assert(carries(b[a.len() + y], flying(ps)[y], q, t));
    }
    reveal(sent_more);
}

/// The Initial and Handshake packets it records carry CRYPTO alone.
pub(super) proof fn lemma_stretch_low(o: LdRun, n: LdRun, ps: Seq<SpecOutPacket>, q: PathId, t: u64)
    requires
        ld_ok(o),
        ld_mute(o, n),
        sent_more(sents(o.steps), sents(n.steps), ps, q, t),
        forall|i: int| 0 <= i < ps.len() ==> frames_sendable((#[trigger] ps[i]).frames, ps[i].kind),
    ensures
        forall|i: int| o.steps.len() <= i < n.steps.len() ==> sends_low((#[trigger] n.steps[i]).act),
{
    let (i0, m) = (o.steps.len() as int, n.steps.len() as int);
    let (a, b) = (sents(o.steps), sents(n.steps));
    assert(n.grew(o) && ok_kept(o, n) && forall|i: int| i0 <= i < m ==> mute_act((#[trigger] n.steps[i]).act)) by {
        reveal(ld_dry);
        reveal(ld_unloaded);
    }
    assert(n.steps.take(i0) =~= o.steps && i0 <= m) by {
        reveal(LdRun::grew);
        assert(n.steps.take(i0) =~= n.steps.subrange(0, i0));
    }
    assert(n.steps.take(m) =~= n.steps);
    lemma_stretch_carries(o, n, ps, q, t);
    assert forall|i: int| i0 <= i < m implies sends_low((#[trigger] n.steps[i]).act) by {
        if let LdAct::Sent { k, r, .. } = n.steps[i].act {
            if !(k is OneRtt) {
                let x = lemma_sent_at(n, i, i0, m);
                let p = flying(ps)[x - a.len()];
                let j = lemma_flying_of_at(ps, x - a.len());
                assert(frames_sendable(ps[j].frames, ps[j].kind));
                lemma_low_descs(p.frames, k);
            }
        }
    }
}


/// The packets `ps` sent from `o` to `n`, by no report; HANDSHAKE_DONE counts as sent if one carries it.
#[verifier::spinoff_prover]
pub proof fn lemma_told_sent(o: LdRun, n: LdRun, ps: Seq<SpecOutPacket>, q: PathId, t: u64, done: HsDone, done2: HsDone)
    requires
        ld_ok(o),
        ld_mute(o, n),
        sent_more(sents(o.steps), sents(n.steps), ps, q, t),
        forall|i: int| 0 <= i < ps.len() ==> frames_sendable((#[trigger] ps[i]).frames, ps[i].kind),
        told_held(o, done),
        done2 == done || done2 is Sent && exists|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).frames.contains(SpecFrame::HandshakeDone),
        // It goes only while it is owed, and in one packet: one a level (RFC 9000 §12.2).
        forall|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).frames.contains(SpecFrame::HandshakeDone) ==> done is Pending && done2 is Sent,
        one_a_level(ps),
    ensures
        told_held(n, done2),
{
    let (f, f1) = (Claim::Is(RecFrame::HandshakeDone), RecFrame::HandshakeDone);
    let (i0, m) = (o.steps.len() as int, n.steps.len() as int);
    let (a, b) = (sents(o.steps), sents(n.steps));
    assert(n.grew(o) && ok_kept(o, n) && forall|i: int| i0 <= i < m ==> mute_act((#[trigger] n.steps[i]).act)) by {
        reveal(ld_dry);
        reveal(ld_unloaded);
    }
    assert(n.steps.take(i0) =~= o.steps && i0 <= m) by {
        reveal(LdRun::grew);
        assert(n.steps.take(i0) =~= n.steps.subrange(0, i0));
    }
    assert(n.steps.take(m) =~= n.steps);
    lemma_stretch_low(o, n, ps, q, t);
    assert(forall|x: int| a.len() <= x < b.len() ==> carries(b[x], #[trigger] flying(ps)[x - a.len()], q, t)) by {
        lemma_stretch_carries(o, n, ps, q, t);
    }
    assert(b.len() == a.len() + flying(ps).len()) by {
        reveal(sent_more);
    }
    reveal(told_held);
    lemma_kept_on(o, n, done, done);
    lemma_ld_ok_on(o, n);
    if done2 != done {
        assert forall|i: int| 0 <= i < ps.len() implies frames_sendable((#[trigger] ps[i]).frames, ps[i].kind) by {}
        lemma_told_done(o, n, ps, q, t, done);
    }
    assert(sent_from(o, n, ps)) by {
        assert(sents(n.steps.take(i0)) == a);
        lemma_sent_from(o, n, ps, q, t);
    }
    lemma_lone_stretch(o, n, ps, done, done2);
}

/// Each 1-RTT step since `o` that sends HANDSHAKE_DONE sends a packet of `ps` that carries it.
spec fn sent_from(o: LdRun, n: LdRun, ps: Seq<SpecOutPacket>) -> bool {
    forall|t: int| #![trigger n.steps[t]] o.steps.len() <= t < n.steps.len() && sends_done(n.steps[t].act) ==> {
        let y = sents(n.steps.take(t)).len() - sents(o.steps).len();
        &&& 0 <= y < flying(ps).len()
        &&& flying(ps)[y].kind is OneRtt
        &&& flying(ps)[y].frames.contains(SpecFrame::HandshakeDone)
    }
}

#[verifier::spinoff_prover]
proof fn lemma_sent_from(o: LdRun, n: LdRun, ps: Seq<SpecOutPacket>, q: PathId, t: u64)
    requires
        o.steps.len() <= n.steps.len(),
        n.steps.take(o.steps.len() as int) == o.steps,
        forall|x: int| sents(o.steps).len() <= x < sents(n.steps).len() ==> carries(sents(n.steps)[x], #[trigger] flying(ps)[x - sents(o.steps).len()], q, t),
        sents(n.steps).len() == sents(o.steps).len() + flying(ps).len(),
    ensures
        sent_from(o, n, ps),
{
    let (i0, m) = (o.steps.len() as int, n.steps.len() as int);
    let (a, b) = (sents(o.steps), sents(n.steps));
    assert(n.steps.take(m) =~= n.steps);
    assert forall|s: int| #![trigger n.steps[s]] i0 <= s < m && sends_done(n.steps[s].act) implies {
        let y = sents(n.steps.take(s)).len() - a.len();
        &&& 0 <= y < flying(ps).len()
        &&& flying(ps)[y].kind is OneRtt
        &&& flying(ps)[y].frames.contains(SpecFrame::HandshakeDone)
    } by {
        let x = lemma_sent_at(n, s, i0, m);
        assert(x == sents(n.steps.take(s)).len());
        let p = flying(ps)[x - a.len()];
        assert(carries(b[x], p, q, t));
        lemma_done_desc(p.frames);
    }
}

/// A packet's record carries HANDSHAKE_DONE only if a frame of it is one.
proof fn lemma_done_desc(fs: Seq<SpecFrame>)
    ensures
        descs(fs).contains(RecFrame::HandshakeDone) ==> fs.contains(SpecFrame::HandshakeDone),
    decreases fs.len(),
{
    if fs.len() > 0 && descs(fs).contains(RecFrame::HandshakeDone) {
        let d = descs(fs.drop_last());
        lemma_done_desc(fs.drop_last());
        let z = choose|z: int| 0 <= z < descs(fs).len() && descs(fs)[z] == RecFrame::HandshakeDone;
        if z < d.len() {
            assert(d[z] == descs(fs)[z]);
            let i = choose|i: int| 0 <= i < fs.drop_last().len() && fs.drop_last()[i] == SpecFrame::HandshakeDone;
            assert(fs[i] == SpecFrame::HandshakeDone);
        } else {
            assert(desc_spec(fs.last()) == Some(RecFrame::HandshakeDone));
            assert(fs[fs.len() - 1] == SpecFrame::HandshakeDone);
        }
    }
}

/// One packet a level, among those in flight too.
proof fn lemma_flying_level(ps: Seq<SpecOutPacket>)
    requires
        one_a_level(ps),
    ensures
        one_a_level(flying(ps)),
    decreases ps.len(),
{
    reveal(one_a_level);
    reveal_with_fuel(flying, 2);
    if ps.len() > 0 {
        let d = ps.drop_last();
        assert forall|i: int, j: int| 0 <= i < j < d.len() implies (#[trigger] d[i]).kind != (#[trigger] d[j]).kind by {
            assert(d[i] == ps[i] && d[j] == ps[j]);
            assert(ps[i].kind != ps[j].kind);
        }
        lemma_flying_level(d);
        let (f, g) = (flying(d), flying(ps));
        assert forall|i: int, j: int| 0 <= i < j < g.len() implies (#[trigger] g[i]).kind != (#[trigger] g[j]).kind by {
            if j < f.len() {
                assert(g[i] == f[i] && g[j] == f[j]);
            } else {
                let x = lemma_flying_of_at(d, i);
                assert(d[x] == ps[x]);
                assert(g[i] == ps[x] && g[j] == ps[ps.len() - 1]);
            }
        }
    }
}

/// The records' count over a stretch that sent `ps` and reported nothing.
#[verifier::spinoff_prover]
proof fn lemma_lone_stretch(o: LdRun, n: LdRun, ps: Seq<SpecOutPacket>, done: HsDone, done2: HsDone)
    requires
        ld_ok(o),
        ld_ok(n),
        n.grew(o),
        lone_done(o, done),
        forall|i: int| o.steps.len() <= i < n.steps.len() ==> !((#[trigger] n.steps[i]).act is Pump),
        sent_from(o, n, ps),
        sents(n.steps).len() == sents(o.steps).len() + flying(ps).len(),
        forall|x: int| sents(o.steps).len() <= x < sents(n.steps).len() ==> (#[trigger] sents(n.steps)[x]).1.frames == descs(flying(ps)[x - sents(o.steps).len()].frames)
            && sents(n.steps)[x].0 == flying(ps)[x - sents(o.steps).len()].kind,
        n.steps.take(o.steps.len() as int) == o.steps,
        done2 == done || done2 is Sent && exists|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).frames.contains(SpecFrame::HandshakeDone),
        forall|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).frames.contains(SpecFrame::HandshakeDone) ==> done is Pending && done2 is Sent,
        forall|i: int| 0 <= i < ps.len() ==> frames_sendable((#[trigger] ps[i]).frames, ps[i].kind),
        one_a_level(ps),
    ensures
        lone_done(n, done2),
{
    let (i0, m) = (o.steps.len() as int, n.steps.len() as int);
    let (a, b) = (sents(o.steps), sents(n.steps));
    super::ld_once::lemma_lone_prefix(o, n, done);
    if n.now_state().v.space_gen[2] != 0 {
        reveal(super::ld_once::lone_at);
        return;
    }
    assert(n.steps.take(m) =~= n.steps);
    assert(i0 <= m) by {
        reveal(LdRun::grew);
    }
    if exists|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).frames.contains(SpecFrame::HandshakeDone) {
        let i = choose|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).frames.contains(SpecFrame::HandshakeDone);
        let z = choose|z: int| 0 <= z < ps[i].frames.len() && ps[i].frames[z] == SpecFrame::HandshakeDone;
        assert(frames_sendable(ps[i].frames, ps[i].kind));
        assert(frame_permitted(spec_frame_type(ps[i].frames[z]), ps[i].kind));
        assert(ps[i].kind is OneRtt);
        assert(elic(ps[i]));
        let y = lemma_flying_has(ps, i);
        lemma_descs_has(ps[i].frames, z);
        let x = a.len() + y;
        let t0 = lemma_sent_when(n, m, i0, x);
        assert(b[x].1.frames == descs(flying(ps)[x - a.len()].frames));
        assert(sends_done(n.steps[t0].act));
        lemma_flying_level(ps);
        reveal(one_a_level);
        assert forall|t: int| i0 <= t < m && t != t0 implies !sends_done((#[trigger] n.steps[t]).act) by {
            if sends_done(n.steps[t].act) {
                let x1 = lemma_sent_at(n, t, i0, m);
                let x0 = lemma_sent_at(n, t0, i0, m);
                lemma_sent_apart(n, t, t0);
                lemma_sent_apart(n, t0, t);
                let (y1, y0) = (x1 - a.len(), sents(n.steps.take(t0)).len() - a.len());
                assert(x0 == sents(n.steps.take(t0)).len());
                assert(y1 != y0);
                assert(flying(ps)[y1].kind is OneRtt && flying(ps)[y0].kind is OneRtt);
            }
        }
        super::ld_once::lemma_lone_sent(n, i0, t0, m);
    } else {
        assert forall|t: int| i0 <= t < m implies !sends_done((#[trigger] n.steps[t]).act) by {
            if sends_done(n.steps[t].act) {
                let y = sents(n.steps.take(t)).len() - a.len();
                let j = lemma_flying_of_at(ps, y);
                assert(ps[j].frames.contains(SpecFrame::HandshakeDone));
            }
        }
        super::ld_once::lemma_lone_on(n, i0, m, done);
    }
}

/// Two sends are of two records.
proof fn lemma_sent_apart(r: LdRun, t: int, u: int)
    requires
        0 <= t < r.steps.len(),
        0 <= u < r.steps.len(),
        r.steps[t].act is Sent,
    ensures
        t < u ==> sents(r.steps.take(t)).len() < sents(r.steps.take(u)).len(),
{
    if t < u {
        super::ld_fate::lemma_sents_take(r.steps, t);
        super::ld_fate::lemma_sents_grow(r.steps, t + 1, u);
    }
}

/// `lemma_told_sent`, where one of `ps` carried HANDSHAKE_DONE (split from it for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_told_done(o: LdRun, n: LdRun, ps: Seq<SpecOutPacket>, q: PathId, t: u64, done: HsDone)
    requires
        ld_ok(n),
        told_kept(n, done),
        o.steps.len() <= n.steps.len(),
        n.steps.take(o.steps.len() as int) == o.steps,
        forall|i: int| o.steps.len() <= i < n.steps.len() ==> mute_act((#[trigger] n.steps[i]).act),
        forall|x: int| sents(o.steps).len() <= x < sents(n.steps).len() ==> carries(sents(n.steps)[x], #[trigger] flying(ps)[x - sents(o.steps).len()], q, t),
        sents(n.steps).len() == sents(o.steps).len() + flying(ps).len(),
        forall|i: int| 0 <= i < ps.len() ==> frames_sendable((#[trigger] ps[i]).frames, ps[i].kind),
        exists|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).frames.contains(SpecFrame::HandshakeDone),
    ensures
        told_kept(n, HsDone::Sent),
{
    let (f, f1) = (Claim::Is(RecFrame::HandshakeDone), RecFrame::HandshakeDone);
    let (i0, m) = (o.steps.len() as int, n.steps.len() as int);
    let (a, b) = (sents(o.steps), sents(n.steps));
    assert(n.steps.take(m) =~= n.steps);
    let i = choose|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).frames.contains(SpecFrame::HandshakeDone);
    let z = choose|z: int| 0 <= z < ps[i].frames.len() && ps[i].frames[z] == SpecFrame::HandshakeDone;
    assert(frame_permitted(spec_frame_type(ps[i].frames[z]), ps[i].kind));
    assert(elic(ps[i]));
    let y = lemma_flying_has(ps, i);
    lemma_descs_has(ps[i].frames, z);
    let x = a.len() + y;
    assert(carries(b[x], flying(ps)[x - a.len()], q, t));
    let t0 = lemma_sent_when(n, m, i0, x);
    reveal(told_kept);
    if n.now_state().v.space_gen[2] == 0 {
        lemma_at_shape(n, t0);
        super::ld_thm::lemma_at(n, t0);
        lemma_carry_sent(n.at(t0), n.steps[t0].act, n.at(t0 + 1), f);
        lemma_carry_on(n, t0 + 1, m, f);
    }
}

/// The same, of a stretch that sent nothing.
pub proof fn lemma_told_unsent(o: LdRun, n: LdRun, done: HsDone)
    requires
        ld_ok(o),
        ld_mute(o, n),
        sents(n.steps) == sents(o.steps),
        told_held(o, done),
    ensures
        told_held(n, done),
{
    lemma_more_none(sents(o.steps), 0, 0);
    assert(one_a_level(Seq::<SpecOutPacket>::empty())) by {
        reveal(one_a_level);
    }
    lemma_told_sent(o, n, Seq::empty(), 0, 0, done, done);
}

pub proof fn lemma_descs_has(fs: Seq<SpecFrame>, z: int)
    requires
        0 <= z < fs.len(),
        desc_spec(fs[z]) is Some,
    ensures
        descs(fs).contains(desc_spec(fs[z])->0),
    decreases fs.len(),
{
    let d = descs(fs.drop_last());
    let g = desc_spec(fs[z])->0;
    if z < fs.len() - 1 {
        assert(fs.drop_last()[z] == fs[z]);
        lemma_descs_has(fs.drop_last(), z);
        let i = choose|i: int| 0 <= i < d.len() && d[i] == g;
        assert(descs(fs)[i] == g);
    } else {
        assert(descs(fs)[d.len() as int] == g);
    }
}

pub(super) proof fn lemma_low_descs(fs: Seq<SpecFrame>, k: PacketKind)
    requires
        frames_sendable(fs, k),
        !(k is OneRtt),
    ensures
        forall|i: int| 0 <= i < descs(fs).len() ==> #[trigger] descs(fs)[i] is Crypto,
    decreases fs.len(),
{
    if fs.len() > 0 {
        assert forall|i: int| 0 <= i < fs.drop_last().len() implies frame_wf(#[trigger] fs.drop_last()[i]) && frame_permitted(spec_frame_type(fs.drop_last()[i]), k) by {
            assert(fs.drop_last()[i] == fs[i]);
        }
        lemma_low_descs(fs.drop_last(), k);
        let g = fs[fs.len() - 1];
        assert(frame_permitted(spec_frame_type(g), k));
        let d = descs(fs.drop_last());
        assert(!(g is Stream)) by {
            if let SpecFrame::Stream { offset, fin, .. } = g {
                let (x, y) = (if offset > 0 { 4u64 } else { 0 }, if fin { 1u64 } else { 0 });
                assert(8 <= (8u64 | x | 2 | y) < 16) by (bit_vector)
                    requires
                        x == 0 || x == 4,
                        y == 0 || y == 1,
                ;
                assert(spec_frame_type(g) == (8u64 | x | 2 | y));
            }
        }
        assert(desc_spec(g) matches Some(x) ==> x is Crypto);
        assert forall|i: int| 0 <= i < descs(fs).len() implies #[trigger] descs(fs)[i] is Crypto by {
            if i < d.len() {
                assert(descs(fs)[i] == d[i]);
            }
        }
    }
}

pub proof fn lemma_flying_has(ps: Seq<SpecOutPacket>, i: int) -> (y: int)
    requires
        0 <= i < ps.len(),
        in_flight(ps[i]),
    ensures
        0 <= y < flying(ps).len(),
        flying(ps)[y] == ps[i],
    decreases ps.len(),
{
    if i == ps.len() - 1 {
        flying(ps).len() - 1
    } else {
        assert(ps.drop_last()[i] == ps[i]);
        lemma_flying_has(ps.drop_last(), i)
    }
}

pub(super) proof fn lemma_flying_of_at(ps: Seq<SpecOutPacket>, y: int) -> (i: int)
    requires
        0 <= y < flying(ps).len(),
    ensures
        0 <= i < ps.len(),
        ps[i] == flying(ps)[y],
    decreases ps.len(),
{
    let d = ps.drop_last();
    if y < flying(d).len() {
        let i = lemma_flying_of_at(d, y);
        assert(d[i] == ps[i]);
        i
    } else {
        ps.len() - 1
    }
}

/// The place among the packets sent of the one step `t` sent.
pub(super) proof fn lemma_sent_at(r: LdRun, t: int, i: int, m: int) -> (x: int)
    requires
        0 <= i <= t < m <= r.steps.len(),
        r.steps[t].act is Sent,
    ensures
        sents(r.steps.take(i)).len() <= x < sents(r.steps.take(m)).len(),
        sents(r.steps.take(m))[x] == (r.steps[t].act->Sent_k, r.steps[t].act->Sent_r),
        x == sents(r.steps.take(t)).len(),
{
    let x = sents(r.steps.take(t)).len() as int;
    super::ld_fate::lemma_sents_take(r.steps, t);
    super::ld_fate::lemma_sents_grow(r.steps, i, t);
    super::ld_fate::lemma_sents_grow(r.steps, t + 1, m);
    assert(sents(r.steps.take(m)).take(sents(r.steps.take(t + 1)).len() as int)[x] == sents(r.steps.take(m))[x]);
    x
}

/// The step that sent the `x`th packet.
pub(super) proof fn lemma_sent_when(r: LdRun, m: int, i: int, x: int) -> (t: int)
    requires
        0 <= i <= m <= r.steps.len(),
        sents(r.steps.take(i)).len() <= x < sents(r.steps.take(m)).len(),
    ensures
        i <= t < m,
        r.steps[t].act matches LdAct::Sent { k, r: q, .. } && (k, q) == sents(r.steps.take(m))[x],
    decreases m,
{
    if i == m {
        assert(false);
        0
    } else {
        super::ld_fate::lemma_sents_take(r.steps, m - 1);
        if x < sents(r.steps.take(m - 1)).len() {
            lemma_sent_when(r, m - 1, i, x)
        } else {
            m - 1
        }
    }
}

} // verus!

//! RFC 9000 §13.3, the other half of `ld_set`: no acknowledgement is lost on the way. Each frame of the streams that an acknowledged 1-RTT
//! packet carried counts as acknowledged (`Streams::marks_spec`), or the report of a packet that did waits (`due`); once one was reported
//! it counts (`ld_reported::told_once`). Before the streams are there (the client's parameters bring them) no 1-RTT packet was sent.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::conn_marks::{st_all, st_got, st_took};
use super::ld_held::*;
#[cfg(verus_keep_ghost)]
use super::ld_heard::did_one;
#[cfg(verus_keep_ghost)]
use super::ld_reported::{lemma_told_acked, lemma_told_more, lemma_told_still, told_once};
use super::ld_run::*;
#[cfg(verus_keep_ghost)]
use super::ld_sent::{carries, flying, sent_more};
#[cfg(verus_keep_ghost)]
use super::ld_set::packs;
#[cfg(verus_keep_ghost)]
use crate::rec_frames::descs;
#[cfg(verus_keep_ghost)]
use super::ld_thm::*;
#[cfg(verus_keep_ghost)]
use crate::api::recovery::{pump_report, rec_has_backlog, rec_inv, sp};
use crate::api_spec::conn_api::{SpecRecord, SpecRecovery};
use crate::datagram::{PathId, SpecOutPacket};
#[cfg(verus_keep_ghost)]
use crate::conn::{told_report, told_to};
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::streams::{strm, tx_id};
use crate::streams::Streams;

verus! {

/// The report of an acknowledged 1-RTT packet that carried `q` waits.
#[verifier::opaque]
pub open spec fn due(v: SpecRecovery, q: Claim) -> bool {
    exists|i: int, j: int| 0 <= i < v.backlog.len() && due_at(v, i, j) && bears((#[trigger] v.backlog[i].records[j]).frames, q)
}

pub open spec fn due_at(v: SpecRecovery, i: int, j: int) -> bool {
    v.backlog[i].space == 2 && !v.backlog[i].lost && v.backlog[i].next <= j < v.backlog[i].records.len()
}

/// No 1-RTT packet was sent.
#[verifier::opaque]
pub open spec fn unspoken(r: LdRun) -> bool {
    forall|t: int, k: PacketKind, p: SpecRecord| 0 <= t < r.steps.len() && #[trigger] sent_at(r, t, k, p) ==> !(k is OneRtt)
}

/// If the act sent a 1-RTT packet, the streams said all it did of a stream's sending part.
pub open spec fn voiced(act: LdAct, st: Option<Streams>) -> bool {
    act matches LdAct::Sent { k, r, .. } ==> (k is OneRtt ==> forall|q: Claim| tx_id(q) is Some && #[trigger] bears(r.frames, q) ==> st_all(st, q))
}

#[verifier::opaque]
pub open spec fn all_voiced(r: LdRun, st: Option<Streams>) -> bool {
    forall|t: int| 0 <= t < r.steps.len() ==> voiced((#[trigger] r.steps[t]).act, st)
}

/// Step `t` sent a packet with `q`.
pub open spec fn sent_it(r: LdRun, t: int, q: Claim) -> bool {
    r.steps[t].act matches LdAct::Sent { r: p, .. } && bears(p.frames, q)
}

/// What the streams say they sent, a packet had.
#[verifier::opaque]
pub open spec fn all_sent(r: LdRun, st: Option<Streams>) -> bool {
    forall|q: Claim| #[trigger] st_all(st, q) ==> exists|t: int| 0 <= t < r.steps.len() && #[trigger] sent_it(r, t, q)
}

/// No Initial or Handshake packet had a frame of theirs.
#[verifier::opaque]
pub open spec fn all_low(r: LdRun) -> bool {
    forall|t: int| 0 <= t < r.steps.len() ==> sends_low((#[trigger] r.steps[t]).act)
}

proof fn lemma_all_low_on(o: LdRun, n: LdRun)
    requires
        all_low(o),
        n.grew(o),
        forall|i: int| o.steps.len() <= i < n.steps.len() ==> sends_low((#[trigger] n.steps[i]).act),
    ensures
        all_low(n),
{
    reveal(all_low);
    let i = o.steps.len() as int;
    assert(forall|t: int| 0 <= t < i ==> #[trigger] n.steps[t] == o.steps[t]) by {
        reveal(LdRun::grew);
        assert(forall|t: int| 0 <= t < i ==> n.steps.subrange(0, i)[t] == #[trigger] n.steps[t]);
    }
}

/// The streams said no more from `o` to `n` than was sent.
pub open spec fn said_more(o: LdRun, n: LdRun, st: Option<Streams>, st2: Option<Streams>) -> bool {
    forall|q: Claim| #[trigger] st_all(st2, q) ==> st_all(st, q) || exists|t: int| o.steps.len() <= t < n.steps.len() && #[trigger] sent_it(n, t, q)
}

#[verifier::spinoff_prover]
proof fn lemma_all_sent_on(o: LdRun, n: LdRun, st: Option<Streams>, st2: Option<Streams>)
    requires
        all_sent(o, st),
        n.grew(o),
        said_more(o, n, st, st2),
    ensures
        all_sent(n, st2),
{
    reveal(all_sent);
    let i = o.steps.len() as int;
    assert(i <= n.steps.len() && forall|t: int| 0 <= t < i ==> #[trigger] n.steps[t] == o.steps[t]) by {
        reveal(LdRun::grew);
        assert(forall|t: int| 0 <= t < i ==> n.steps.subrange(0, i)[t] == #[trigger] n.steps[t]);
    }
    assert forall|q: Claim| #[trigger] st_all(st2, q) implies exists|t: int| 0 <= t < n.steps.len() && #[trigger] sent_it(n, t, q) by {
        if st_all(st, q) {
            let t = choose|t: int| 0 <= t < i && #[trigger] sent_it(o, t, q);
            assert(n.steps[t] == o.steps[t]);
            assert(sent_it(n, t, q));
        }
    }
}

#[verifier::opaque]
pub open spec fn caught(r: LdRun, st: Option<Streams>) -> bool {
    &&& st is None ==> unspoken(r)
    &&& all_voiced(r, st)
    &&& all_sent(r, st)
    &&& all_low(r)
    &&& st is Some && r.now_state().v.space_gen[2] == 0 ==> forall|q: Claim| strm(q) && #[trigger] acked_once(r, r.steps.len() as int, q) ==> due(r.now_state().v, q)
        || st_took(st, q)
    &&& reported(r, st)
}

/// What was reported to the streams counts.
#[verifier::opaque]
pub open spec fn reported(r: LdRun, st: Option<Streams>) -> bool {
    st is Some && r.now_state().v.space_gen[2] == 0 ==> forall|q: Claim| strm(q) && #[trigger] told_once(r, r.steps.len() as int, q) ==> st_took(st, q)
}

/// So it stays while nothing is reported.
proof fn lemma_reported_on(o: LdRun, n: LdRun, st: Option<Streams>, st2: Option<Streams>)
    requires
        ld_ok(n),
        n.grew(o),
        reported(o, st),
        st is None ==> unspoken(n),
        st is Some ==> st2 is Some && got_on(st, st2),
        o.steps.len() <= n.steps.len(),
        forall|t: int| o.steps.len() <= t < n.steps.len() ==> !((#[trigger] n.steps[t]).act is Pump),
    ensures
        reported(n, st2),
{
    reveal(reported);
    let (i, m) = (o.steps.len() as int, n.steps.len() as int);
    if st2 is Some && n.now_state().v.space_gen[2] == 0 {
        lemma_gen_back(n, i, m);
        lemma_run_at(o, n, i);
        assert forall|q: Claim| strm(q) && #[trigger] told_once(n, m, q) implies st_took(st2, q) by {
            if st is None {
                lemma_told_acked(n, m, q);
                lemma_unspoken_acks(n, m, q);
            } else {
                lemma_told_still(o, n, q);
                assert(st_took(st, q));
            }
        }
    }
}

/// The report `act` to the streams.
#[verifier::spinoff_prover]
proof fn lemma_reported_pump(o: LdRun, n: LdRun, act: LdAct, st: Option<Streams>, st2: Option<Streams>)
    requires
        ld_ok(o),
        ld_ok(n),
        n.grew(o),
        did_one(o, n, act),
        act is Pump,
        reported(o, st),
        all_voiced(o, st),
        st is None ==> unspoken(n),
        st is Some ==> st2 is Some && told_report(st, pump_report(o.now_state().v), st2),
    ensures
        reported(n, st2),
{
    reveal(reported);
    let m = o.steps.len() as int;
    if st2 is Some && n.now_state().v.space_gen[2] == 0 {
        lemma_gen_back(n, m, m + 1);
        lemma_run_at(o, n, m);
        lemma_at(n, m);
        lemma_at_shape(n, m);
        assert forall|q: Claim| strm(q) && #[trigger] told_once(n, m + 1, q) implies st_took(st2, q) by {
            if st is None {
                lemma_told_acked(n, m + 1, q);
                lemma_unspoken_acks(n, m + 1, q);
            } else {
                lemma_told_more(o, n, q);
                if told_once(o, m, q) {
                    assert(st_took(st, q));
                    lemma_got_kept(o.now_state().v, st, st2, q);
                } else {
                    let v = o.at(m).v;
                    let b = v.backlog[0];
                    assert(b.gen <= v.space_gen[2]) by { reveal(rec_inv); }
                    if tx_id(q) is Some {
                        assert(acked_once(o, m, q)) by {
                            lemma_told_acked(n, m + 1, q);
                            assert(acked_once(n, m, q)) by {
                                reveal(acked_once);
                                let (t, x) = choose|t: int, x: int| 0 <= t < m + 1 && #[trigger] acks_rec(n, t, x) && bears(n.at(t).fl[2][x].frames, q);
                                assert(acks_rec(n, t, x) && t < m);
                            }
                            lemma_acked_back(o, n, q);
                        }
                        lemma_acked_voiced(o, m, st, q);
                    }
                    reveal(told_to);
                    let fs = b.records[b.next as int].frames;
                    assert(fs.take(fs.len() as int) =~= fs);
                }
            }
        }
    }
}

/// The streams count as acknowledged what they did.
pub open spec fn got_on(st: Option<Streams>, st2: Option<Streams>) -> bool {
    &&& forall|q: Claim| strm(q) && #[trigger] st_got(st, q) ==> st_got(st2, q)
    &&& forall|q: Claim| strm(q) && #[trigger] st_took(st, q) ==> st_took(st2, q)
    &&& forall|q: Claim| #[trigger] st_all(st, q) ==> st_all(st2, q)
}

/// So none was acknowledged.
#[verifier::spinoff_prover]
proof fn lemma_unspoken_acks(r: LdRun, m: int, q: Claim)
    requires
        ld_ok(r),
        unspoken(r),
        0 <= m <= r.steps.len(),
    ensures
        !acked_once(r, m, q),
{
    if acked_once(r, m, q) {
        reveal(acked_once);
        let (t, x) = choose|t: int, x: int| 0 <= t < m && #[trigger] acks_rec(r, t, x) && bears(r.at(t).fl[2][x].frames, q);
        let k = PacketKind::OneRtt;
        lemma_at(r, t);
        lemma_flight(r, t, k);
        assert(0 <= x < r.at(t).fl[sp(k)].len());
        assert(sent_before(r, t, k, r.at(t).fl[sp(k)][x]));
        reveal(unspoken);
    }
}

proof fn lemma_unspoken_voiced(r: LdRun, st: Option<Streams>)
    requires
        unspoken(r),
    ensures
        all_voiced(r, st),
{
    reveal(unspoken);
    reveal(all_voiced);
    assert forall|t: int| 0 <= t < r.steps.len() implies voiced((#[trigger] r.steps[t]).act, st) by {
        if let LdAct::Sent { k, r: p, .. } = r.steps[t].act {
            assert(sent_at(r, t, k, p));
        }
    }
}

/// What was acknowledged of a stream's sending part, the streams had said.
#[verifier::spinoff_prover]
proof fn lemma_acked_voiced(r: LdRun, m: int, st: Option<Streams>, q: Claim)
    requires
        ld_ok(r),
        all_voiced(r, st),
        0 <= m <= r.steps.len(),
        acked_once(r, m, q),
        tx_id(q) is Some,
    ensures
        st_all(st, q),
{
    reveal(acked_once);
    let (t, x) = choose|t: int, x: int| 0 <= t < m && #[trigger] acks_rec(r, t, x) && bears(r.at(t).fl[2][x].frames, q);
    let k = PacketKind::OneRtt;
    lemma_at(r, t);
    lemma_flight(r, t, k);
    assert(0 <= x < r.at(t).fl[sp(k)].len());
    let y = r.at(t).fl[sp(k)][x];
    assert(sent_before(r, t, k, y));
    let (j, p) = choose|j: int, p: SpecRecord| 0 <= j < t && #[trigger] sent_at(r, j, k, p) && same_packet(p, y);
    reveal(all_voiced);
    assert(voiced(r.steps[j].act, st));
    assert(bears(p.frames, q));
}

/// The history went on, with nothing sent that the streams did not say.
proof fn lemma_voiced_on(o: LdRun, n: LdRun, st: Option<Streams>, st2: Option<Streams>)
    requires
        all_voiced(o, st),
        n.grew(o),
        forall|q: Claim| #[trigger] st_all(st, q) ==> st_all(st2, q),
        forall|i: int| o.steps.len() <= i < n.steps.len() ==> voiced((#[trigger] n.steps[i]).act, st2),
    ensures
        all_voiced(n, st2),
{
    reveal(all_voiced);
    assert forall|t: int| 0 <= t < n.steps.len() implies voiced((#[trigger] n.steps[t]).act, st2) by {
        if t < o.steps.len() {
            reveal(LdRun::grew);
            assert(n.steps.subrange(0, o.steps.len() as int)[t] == o.steps[t]);
            assert(voiced(o.steps[t].act, st));
        }
    }
}

/// No step yet, or none but of an Initial packet.
pub proof fn lemma_caught_none(r: LdRun, st: Option<Streams>)
    requires
        forall|t: int| 0 <= t < r.steps.len() ==> ((#[trigger] r.steps[t]).act matches LdAct::Sent { k, .. } ==> !(k is OneRtt)),
        ld_ok(r),
        forall|q: Claim| !#[trigger] st_all(st, q),
        forall|t: int| 0 <= t < r.steps.len() ==> sends_low((#[trigger] r.steps[t]).act),
    ensures
        caught(r, st),
{
    reveal(all_low);
    reveal(caught);
    reveal(all_sent);
    assert(unspoken(r)) by {
        reveal(unspoken);
    }
    lemma_unspoken_voiced(r, st);
    assert forall|q: Claim| !#[trigger] acked_once(r, r.steps.len() as int, q) by {
        lemma_unspoken_acks(r, r.steps.len() as int, q);
    }
    reveal(reported);
    assert forall|q: Claim| !#[trigger] told_once(r, r.steps.len() as int, q) by {
        if told_once(r, r.steps.len() as int, q) {
            lemma_told_acked(r, r.steps.len() as int, q);
        }
    }
}

/// One step that is no report.
#[verifier::spinoff_prover]
proof fn lemma_due_step(r: LdRun, m: int, q: Claim)
    requires
        ld_ok(r),
        0 <= m < r.steps.len(),
        !(r.steps[m].act is Pump),
        r.at(m + 1).v.space_gen[2] == 0,
        acked_once(r, m + 1, q),
    ensures
        acked_once(r, m, q) || due(r.at(m + 1).v, q),
        due(r.at(m).v, q) ==> due(r.at(m + 1).v, q),
{
    lemma_at_shape(r, m);
    lemma_at(r, m);
    let (a, act, b) = (r.at(m), r.steps[m].act, r.at(m + 1));
    assert(ld_step(a, act, b));
    let n = a.v.backlog.len() as int;
    assert(forall|i: int| 0 <= i < n ==> b.v.backlog.len() >= n && #[trigger] b.v.backlog[i] == a.v.backlog[i]);
    reveal(due);
    if due(a.v, q) {
        let (i, j) = choose|i: int, j: int| 0 <= i < a.v.backlog.len() && due_at(a.v, i, j) && bears((#[trigger] a.v.backlog[i].records[j]).frames, q);
        assert(b.v.backlog[i] == a.v.backlog[i]);
        assert(due_at(b.v, i, j) && bears(b.v.backlog[i].records[j].frames, q));
    }
    reveal(acked_once);
    let (t, x) = choose|t: int, x: int| 0 <= t < m + 1 && #[trigger] acks_rec(r, t, x) && bears(r.at(t).fl[2][x].frames, q);
    if t == m {
        let (i, j) = (act->Acked_i, act->Acked_j);
        assert(b.v.backlog[n].records == a.fl[2].subrange(i, j));
        assert(b.v.backlog[n].records[x - i] == a.fl[2][x]);
        assert(due_at(b.v, n, x - i));
    } else {
        assert(acks_rec(r, t, x));
    }
}

/// The history went on with no report.
#[verifier::spinoff_prover]
proof fn lemma_due_on(r: LdRun, i: int, m: int, q: Claim)
    requires
        ld_ok(r),
        0 <= i <= m <= r.steps.len(),
        forall|t: int| i <= t < m ==> !((#[trigger] r.steps[t]).act is Pump),
        r.at(m).v.space_gen[2] == 0,
        acked_once(r, m, q),
    ensures
        acked_once(r, i, q) && !due(r.at(i).v, q) || due(r.at(m).v, q),
    decreases m - i,
{
    if i < m {
        lemma_gen_back(r, m - 1, m);
        lemma_due_step(r, m - 1, q);
        if acked_once(r, m - 1, q) {
            lemma_due_on(r, i, m - 1, q);
        }
    }
}

/// What was acknowledged by step `i` was in the run up to it.
proof fn lemma_acked_back(o: LdRun, n: LdRun, q: Claim)
    requires
        n.grew(o),
        acked_once(n, o.steps.len() as int, q),
    ensures
        acked_once(o, o.steps.len() as int, q),
{
    reveal(acked_once);
    let m = o.steps.len() as int;
    let (t, x) = choose|t: int, x: int| 0 <= t < m && #[trigger] acks_rec(n, t, x) && bears(n.at(t).fl[2][x].frames, q);
    lemma_run_at(o, n, t);
    reveal(LdRun::grew);
    assert(n.steps[t] == o.steps[t]);
    assert(acks_rec(o, t, x));
}

/// No report, and no 1-RTT packet before the streams are there: every call but a report's.
#[verifier::spinoff_prover]
pub proof fn lemma_caught_on(o: LdRun, n: LdRun, st: Option<Streams>, st2: Option<Streams>)
    requires
        ld_ok(o),
        caught(o, st),
        n.grew(o),
        ok_kept(o, n),
        forall|i: int| o.steps.len() <= i < n.steps.len() ==> !((#[trigger] n.steps[i]).act is Pump),
        st is None ==> forall|i: int| o.steps.len() <= i < n.steps.len() ==> ((#[trigger] n.steps[i]).act matches LdAct::Sent { k, .. } ==> !(k is OneRtt)),
        st is Some ==> st2 is Some && got_on(st, st2),
        st is Some ==> forall|i: int| o.steps.len() <= i < n.steps.len() ==> voiced((#[trigger] n.steps[i]).act, st2),
        said_more(o, n, st, st2),
        forall|i: int| o.steps.len() <= i < n.steps.len() ==> sends_low((#[trigger] n.steps[i]).act),
    ensures
        caught(n, st2),
{
    reveal(caught);
    lemma_all_low_on(o, n);
    lemma_all_sent_on(o, n, st, st2);
    let (i, m) = (o.steps.len() as int, n.steps.len() as int);
    assert(i <= m && forall|t: int| 0 <= t < i ==> #[trigger] n.steps[t] == o.steps[t]) by {
        reveal(LdRun::grew);
    }
    lemma_run_at(o, n, i);
    if st is None {
        assert(unspoken(n)) by {
            reveal(unspoken);
            assert forall|t: int, k: PacketKind, p: SpecRecord| 0 <= t < m && #[trigger] sent_at(n, t, k, p) implies !(k is OneRtt) by {
                if t < i {
                    assert(n.steps[t] == o.steps[t]);
                    assert(sent_at(o, t, k, p));
                }
            }
        }
        lemma_unspoken_voiced(n, st2);
        assert forall|q: Claim| !#[trigger] acked_once(n, m, q) by {
            lemma_unspoken_acks(n, m, q);
        }
    } else {
        lemma_voiced_on(o, n, st, st2);
    }
    lemma_reported_on(o, n, st, st2);
    if st is Some && n.now_state().v.space_gen[2] == 0 {
        lemma_gen_back(n, i, m);
        assert forall|q: Claim| strm(q) && #[trigger] acked_once(n, m, q) implies due(n.now_state().v, q) || st_took(st2, q) by {
            lemma_due_on(n, i, m, q);
            if !due(n.at(m).v, q) {
                lemma_acked_back(o, n, q);
                assert(st_took(st, q));
            }
        }
    }
}

/// A packet of `ps` with `q` is one of the steps.
#[verifier::spinoff_prover]
proof fn lemma_packed_sent(o: LdRun, n: LdRun, ps: Seq<SpecOutPacket>, d: PathId, t: u64, q: Claim) -> (t0: int)
    requires
        n.grew(o),
        sent_more(sents(o.steps), sents(n.steps), ps, d, t),
        packs(ps, q),
    ensures
        o.steps.len() <= t0 < n.steps.len(),
        sent_it(n, t0, q),
{
    let (i0, m) = (o.steps.len() as int, n.steps.len() as int);
    let (a, b) = (sents(o.steps), sents(n.steps));
    assert(n.steps.take(i0) =~= o.steps && i0 <= m) by {
        reveal(LdRun::grew);
        assert(n.steps.take(i0) =~= n.steps.subrange(0, i0));
    }
    assert(n.steps.take(m) =~= n.steps);
    let i = choose|i: int| 0 <= i < ps.len() && bears(descs((#[trigger] ps[i]).frames), q);
    let p = ps[i];
    assert(descs(p.frames).len() > 0);
    let e = super::ld_set::lemma_descs_eliciting(p.frames);
    assert(super::ld_sent::elic(p));
    let y = lemma_flying_has(ps, i);
    let x = a.len() + y;
    assert(b.len() == a.len() + flying(ps).len() && carries(b[x], flying(ps)[y], d, t)) by {
        reveal(sent_more);
        assert(b[a.len() + y] == b[x]);
    }
    lemma_sent_when(n, m, i0, x)
}

/// The packets a poll sent, of 1-RTT only once the streams are there.
pub proof fn lemma_caught_sent(o: LdRun, n: LdRun, ps: Seq<SpecOutPacket>, d: PathId, t: u64, st: Option<Streams>, st2: Option<Streams>)
    requires
        ld_ok(o),
        ld_mute(o, n),
        caught(o, st),
        sent_more(sents(o.steps), sents(n.steps), ps, d, t),
        forall|i: int| 0 <= i < ps.len() ==> st is Some || !((#[trigger] ps[i]).kind is OneRtt),
        st is Some ==> st2 is Some && got_on(st, st2),
        forall|q: Claim| tx_id(q) is Some && #[trigger] packs(ps, q) ==> st_all(st2, q),
        forall|q: Claim| #[trigger] st_all(st2, q) ==> st_all(st, q) || packs(ps, q),
        forall|i: int| 0 <= i < ps.len() ==> crate::payload::frames_sendable((#[trigger] ps[i]).frames, ps[i].kind),
    ensures
        caught(n, st2),
{
    lemma_stretch_low(o, n, ps, d, t);
    reveal(ld_dry);
    reveal(ld_unloaded);
    assert forall|q: Claim| #[trigger] st_all(st2, q) implies st_all(st, q) || exists|t0: int| o.steps.len() <= t0 < n.steps.len() && #[trigger] sent_it(n, t0, q) by {
        if !st_all(st, q) {
            let t0 = lemma_packed_sent(o, n, ps, d, t, q);
        }
    }
    let (i0, m) = (o.steps.len() as int, n.steps.len() as int);
    assert(n.steps.take(i0) =~= o.steps && i0 <= m) by {
        reveal(LdRun::grew);
        assert(n.steps.take(i0) =~= n.steps.subrange(0, i0));
    }
    assert(n.steps.take(m) =~= n.steps);
    {
        assert forall|i: int| i0 <= i < m implies voiced((#[trigger] n.steps[i]).act, st2) && (st is None ==> (n.steps[i].act matches LdAct::Sent { k, .. } ==> !(k is OneRtt))) by {
            if n.steps[i].act is Sent {
                let x = lemma_sent_at(n, i, i0, m);
                let y = x - sents(o.steps).len();
                assert(sents(n.steps).len() == sents(o.steps).len() + flying(ps).len()) by {
                    reveal(sent_more);
                }
                assert(carries(sents(n.steps)[x], flying(ps)[y], d, t)) by {
                    reveal(sent_more);
                    assert(carries(sents(n.steps)[sents(o.steps).len() + y], flying(ps)[y], d, t));
                }
                let z = lemma_flying_of_at(ps, y);
                assert(st is Some || !(ps[z].kind is OneRtt));
                assert(n.steps[i].act->Sent_r.frames == descs(ps[z].frames));
                assert forall|q: Claim| tx_id(q) is Some && #[trigger] bears(n.steps[i].act->Sent_r.frames, q) implies st_all(st2, q) by {
                    assert(packs(ps, q));
                }
            }
        }
    }
    lemma_caught_on(o, n, st, st2);
}

/// A stretch that sent nothing.
pub proof fn lemma_caught_unsent(o: LdRun, n: LdRun, st: Option<Streams>, st2: Option<Streams>)
    requires
        ld_ok(o),
        ld_mute(o, n),
        caught(o, st),
        sents(n.steps) == sents(o.steps),
        st is Some ==> st2 is Some && got_on(st, st2),
        forall|q: Claim| #[trigger] st_all(st2, q) ==> st_all(st, q),
    ensures
        caught(n, st2),
{
    super::ld_sent::lemma_more_none(sents(o.steps), 0, 0);
    assert forall|q: Claim| !#[trigger] packs(Seq::empty(), q) by {}
    lemma_caught_sent(o, n, Seq::empty(), 0, 0, st, st2);
}

/// A report.
#[verifier::spinoff_prover]
pub proof fn lemma_caught_pump(o: LdRun, n: LdRun, act: LdAct, st: Option<Streams>, st2: Option<Streams>)
    requires
        ld_ok(o),
        caught(o, st),
        did_one(o, n, act),
        act is Pump,
        st is Some ==> st2 is Some && told_report(st, pump_report(o.now_state().v), st2),
        st is None ==> forall|q: Claim| !#[trigger] st_all(st2, q),
    ensures
        caught(n, st2),
{
    reveal(caught);
    let m = o.steps.len() as int;
    assert(n.grew(o)) by {
        reveal(LdRun::grew);
        assert(n.steps.subrange(0, m) =~= o.steps);
    }
    assert(said_more(o, n, st, st2)) by {
        reveal(told_to);
    }
    lemma_all_sent_on(o, n, st, st2);
    lemma_all_low_on(o, n);
    if st is None {
        assert(unspoken(n)) by {
            reveal(unspoken);
            assert forall|t: int, k: PacketKind, p: SpecRecord| 0 <= t < m + 1 && #[trigger] sent_at(n, t, k, p) implies !(k is OneRtt) by {
                if t < m {
                    assert(n.steps[t] == o.steps[t]);
                    assert(sent_at(o, t, k, p));
                }
            }
        }
        lemma_unspoken_voiced(n, st2);
        assert forall|q: Claim| !#[trigger] acked_once(n, m + 1, q) by {
            if acked_once(n, m + 1, q) {
                assert(acked_once(n, m, q)) by {
                    reveal(acked_once);
                    let (t, x) = choose|t: int, x: int| 0 <= t < m + 1 && #[trigger] acks_rec(n, t, x) && bears(n.at(t).fl[2][x].frames, q);
                    assert(acks_rec(n, t, x) && t < m);
                }
                lemma_acked_back(o, n, q);
                lemma_unspoken_acks(o, m, q);
            }
        }
    } else {
        assert forall|q: Claim| #[trigger] st_all(st, q) implies st_all(st2, q) by {
            reveal(told_to);
        }
        lemma_voiced_on(o, n, st, st2);
    }
    lemma_reported_pump(o, n, act, st, st2);
    if st is Some && n.now_state().v.space_gen[2] == 0 {
        lemma_run_at(o, n, m);
        lemma_at(n, m);
        lemma_at_shape(n, m);
        lemma_gen_back(n, m, m + 1);
        assert forall|q: Claim| strm(q) && #[trigger] acked_once(n, m + 1, q) implies due(n.now_state().v, q) || st_took(st2, q) by {
            assert(acked_once(n, m, q)) by {
                reveal(acked_once);
                let (t, x) = choose|t: int, x: int| 0 <= t < m + 1 && #[trigger] acks_rec(n, t, x) && bears(n.at(t).fl[2][x].frames, q);
                assert(acks_rec(n, t, x) && t < m);
            }
            lemma_acked_back(o, n, q);
            lemma_got_kept(o.now_state().v, st, st2, q);
            if !st_took(st, q) {
                if tx_id(q) is Some {
                    lemma_acked_voiced(o, m, st, q);
                }
                lemma_due_pump(n.at(m), act, n.at(m + 1), st, st2, q);
            }
        }
    }
}

proof fn lemma_got_kept(v: SpecRecovery, st: Option<Streams>, st2: Option<Streams>, q: Claim)
    requires
        strm(q),
        st is Some,
        st2 is Some,
        told_report(st, pump_report(v), st2),
    ensures
        st_took(st, q) ==> st_took(st2, q),
{
    reveal(told_to);
}

#[verifier::spinoff_prover]
proof fn lemma_due_pump(a: LdState, act: LdAct, b: LdState, st: Option<Streams>, st2: Option<Streams>, q: Claim)
    requires
        rec_inv(a.v),
        ld_step(a, act, b),
        act is Pump,
        a.v.space_gen[2] == 0,
        due(a.v, q),
        strm(q),
        tx_id(q) is Some ==> st_all(st, q),
        st is Some,
        st2 is Some,
        told_report(st, pump_report(a.v), st2),
    ensures
        due(b.v, q) || st_took(st2, q),
{
    reveal(due);
    let (v, w) = (a.v, b.v);
    let (i, j) = choose|i: int, j: int| 0 <= i < v.backlog.len() && due_at(v, i, j) && bears((#[trigger] v.backlog[i].records[j]).frames, q);
    assert(v.backlog[i].gen <= v.space_gen[2]);
    if v.teardown > 0 {
        assert(w.backlog[i].records[j] == v.backlog[i].records[j]);
        assert(due_at(w, i, j));
    } else if i == 0 && j == v.backlog[0].next {
        reveal(told_to);
        let fs = v.backlog[0].records[j].frames;
        assert(fs.take(fs.len() as int) =~= fs);
    } else if v.backlog[0].next + 1 >= v.backlog[0].records.len() {
        assert(w.backlog =~= v.backlog.skip(1));
        assert(w.backlog[i - 1] == v.backlog[i]);
        assert(due_at(w, i - 1, j));
    } else {
        assert(w.backlog[i].records[j] == v.backlog[i].records[j]);
        assert(due_at(w, i, j));
    }
}

/// Once every report is made, each frame of the streams that was acknowledged counts so.
pub proof fn lemma_caught_all(r: LdRun, st: Option<Streams>, q: Claim)
    requires
        caught(r, st),
        st is Some,
        r.now_state().v.space_gen[2] == 0,
        !rec_has_backlog(r.now_state().v),
        strm(q),
        acked_once(r, r.steps.len() as int, q),
    ensures
        st_took(st, q),
{
    reveal(caught);
    reveal(due);
}

/// Each frame of the streams whose acknowledgment was reported counts so, though others wait.
pub proof fn lemma_caught_told(r: LdRun, st: Option<Streams>, q: Claim)
    requires
        caught(r, st),
        st is Some,
        r.now_state().v.space_gen[2] == 0,
        strm(q),
        told_once(r, r.steps.len() as int, q),
    ensures
        st_took(st, q),
{
    reveal(caught);
    reveal(reported);
}

/// What it refuses: an acknowledged packet's STREAM bytes that do not count as acknowledged, and no report on its way.
pub proof fn lemma_caught_rejects(r: LdRun, st: Option<Streams>, id: u64, at: int)
    requires
        r.now_state().v.space_gen[2] == 0,
        !rec_has_backlog(r.now_state().v),
        acked_once(r, r.steps.len() as int, Claim::Byte { id, at }),
        st is Some,
        !st_got(st, Claim::Byte { id, at }),
    ensures
        !caught(r, st),
{
    if caught(r, st) {
        lemma_caught_all(r, st, Claim::Byte { id, at });
    }
}

} // verus!

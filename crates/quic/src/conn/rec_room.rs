//! QC6CUT5-R4 (QC6CUT6-R1..R3): a probe is always recordable. `poll_transmit` first frees record slots while a probe is
//! owed and fewer than a datagram's three packets fit in the table (`room_short`): a pump step frees one when the
//! backlog has work, else the oldest record of a store is evicted to it as lost (ngtcp2's `reclaim_on_pto` and its
//! bounded table, `remove_excessive_lost_pkt`). Each round is a constant number of tree operations and one pump step,
//! and there are at most three, so the call's cost stays a constant (rule 7). No timer moves earlier: a round only
//! empties stores, and keeps every other input of `rs_term` (`rs_freed`).
use super::*;
#[cfg(verus_keep_ghost)]
use crate::api::recovery::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_api::{SpecRecord, SpecRecovery};
#[cfg(verus_keep_ghost)]
use crate::api_spec::ld_held::told_held;
#[cfg(verus_keep_ghost)]
use crate::api_spec::{conn_marks::{marks_got, marks_out}, ld_caught::caught, ld_set::{set_held, waits_held}};
#[cfg(verus_keep_ghost)]
use crate::rec_link::store_link;
#[cfg(verus_keep_ghost)]
use crate::recovery::spaces::{lemma_full_has, rec_exact};
#[cfg(verus_keep_ghost)]
use crate::recovery::spaces::loss_time_of;
use crate::api_spec::evict::slot_of;
#[cfg(verus_keep_ghost)]
use crate::api::cost::x_rec;
#[cfg(verus_keep_ghost)]
use crate::sent_store::c_st_first;
#[cfg(verus_keep_ghost)]
use crate::sent_store::recs_view;

verus! {

broadcast use {crate::api_spec::ld_run::group_ld_grew, crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

/// What the loss detection timer reads of the recovery besides the loss times: the last sends, the owed probes, the PTO
/// backoff and every path's smoothed RTT and variance.
pub open spec fn timer_same(v: SpecRecovery, w: SpecRecovery) -> bool {
    &&& w.last_sent == v.last_sent
    &&& w.probes_owed == v.probes_owed
    &&& w.pto_count == v.pto_count
    &&& forall|q: PathId| #[trigger] v.rtt.contains_key(q) ==> w.rtt.contains_key(q) && w.rtt[q].smoothed
        == v.rtt[q].smoothed && w.rtt[q].var == v.rtt[q].var
}

/// What a free round may move of the loss times: nothing; or, with no Initial and no Handshake record left and a 1-RTT probe owed (so
/// no space has a PTO armed), the 1-RTT loss time goes, or to a later time. One space's loss time holds back every space's PTO (RFC
/// 9002 §6.2.1), so anywhere else clearing it would arm a PTO that may be due.
pub open spec fn loss_later(a: RecSpaces, b: RecSpaces) -> bool {
    let (v, w) = (a.view(), b.view());
    w.loss_time == v.loss_time || {
        &&& a.store(PacketKind::Initial).ents().len() == 0 && a.store(PacketKind::Handshake).ents().len() == 0
        &&& v.probes_owed[2] > 0
        &&& v.loss_time.len() == 3 && v.loss_time[2] is Some
        &&& w.loss_time == v.loss_time.update(2, w.loss_time[2])
        &&& w.loss_time[2] matches Some(t) ==> t >= v.loss_time[2]->0
    }
}

/// A free round on `rs`: the timer inputs kept and which stores hold a record, no loss time set earlier (`loss_later`), and the
/// burst gate live (the table is full, so an eviction leaves another record in flight).
pub open spec fn rs_freed(a: RecSpaces, b: RecSpaces) -> bool {
    &&& crate::api_spec::ld_run::sents(b.ld().steps) == crate::api_spec::ld_run::sents(a.ld().steps)
    &&& b.clock() == a.clock()
    &&& timer_same(a.view(), b.view())
    &&& b.view().burst_sent == a.view().burst_sent
    &&& burst_kept(a.view(), b.view())
    &&& loss_later(a, b)
    &&& forall|k: PacketKind| (#[trigger] b.store(k).ents().len() > 0) == (a.store(k).ents().len() > 0)
    &&& acked_done(Some(b.view())) ==> acked_done(Some(a.view()))
    &&& forall|s: u64| #[trigger] acked_ret(Some(b.view()), s) ==> acked_ret(Some(a.view()), s)
}

/// A space that had an ACK frame holds four records or more: the next eviction is of such a space, and gives up three packets.
pub open spec fn acked_full(rs: RecSpaces) -> bool {
    exists|k: PacketKind| (#[trigger] rs.store(k)).largest_acked_spec() is Some && rs.store(k).ents().len() >= 4
}

/// How many records wait of the oldest batch.
pub open spec fn lot(v: SpecRecovery) -> int {
    if v.backlog.len() == 0 {
        0
    } else {
        v.backlog[0].records.len() - v.backlog[0].next
    }
}

/// Nothing waits but at most `m` records of one lot given up, and the table is still so full that taking them is taking from a scarce
/// one (`ld_run::scarce`): what an eviction leaves of an empty queue, and the pump steps after it take.
pub open spec fn drains(v: SpecRecovery, m: int) -> bool {
    &&& v.teardown == 0
    &&& v.backlog.len() <= 1
    &&& lot(v) <= m
    &&& v.backlog.len() == 1 ==> lot(v) >= 1 && v.records_total + 5 >= MAX_RECORDS + lot(v)
}

/// One pump step on `rs`: a free round with its stores as they were, one record freed when the pump had work.
pub open spec fn pump_round(a: RecSpaces, b: RecSpaces) -> bool {
    &&& crate::api_spec::ld_run::ld_quiet(a.ld(), b.ld())
    &&& rs_freed(a, b)
    &&& forall|k: PacketKind| #[trigger] b.store(k) == a.store(k)
    &&& rec_has_backlog(a.view()) ==> b.view().records_total + 1 == a.view().records_total
    &&& !rec_has_backlog(a.view()) ==> b.view() == a.view()
}

/// One free round on the recovery: what an eviction did when nothing waited (`a` to `b`), and the pump step after it (`b` to `c`).
#[verifier::spinoff_prover]
proof fn lemma_round_rs(a: RecSpaces, b: RecSpaces, c: RecSpaces, mad: u64, backlog: bool)
    requires
        b.wf(),
        c.wf(),
        crate::api_spec::ld_heard::did_one(b.ld(), c.ld(), crate::api_spec::ld_run::LdAct::Pump { mad, now: b.ld().now_state().clock }),
        pump_round(b, c),
        b.view().records_total + 5 > MAX_RECORDS,
        backlog == rec_has_backlog(a.view()),
        rec_has_backlog(b.view()),
        backlog ==> a == b,
        b.view().records_total == a.view().records_total,
        !backlog ==> rs_freed(a, b) && crate::api_spec::ld_run::ld_making(a.ld(), b.ld(), mad) && crate::api_spec::ld_run::gave_up(a.ld(), b.ld())
            && drains(b.view(), 3),
    ensures
        rs_freed(a, c),
        crate::api_spec::ld_run::ld_room(a.ld(), c.ld(), mad),
        c.view().records_total + 1 == a.view().records_total,
        drains(a.view(), 3) ==> drains(c.view(), 3) && lot(c.view()) == lot(b.view()) - 1,
        forall|k: PacketKind| #[trigger] c.store(k) == b.store(k),
{
    if backlog {
        lemma_freed_refl(a);
    }
    lemma_freed_trans(a, b, c);
    let act = crate::api_spec::ld_run::LdAct::Pump { mad, now: b.ld().now_state().clock };
    crate::api_spec::ld_run::lemma_kind_then(b.ld(), act, c.ld().steps.last().to);
    assert(crate::api_spec::ld_run::scarce(act, b.ld().now_state())) by {
        b.lemma_wf();
        b.lemma_ld_state();
    }
    assert(crate::api_spec::ld_run::ld_making(b.ld(), c.ld(), mad));
    if backlog {
        assert(crate::api_spec::ld_run::ld_room(b.ld(), c.ld(), mad));
    } else {
        crate::api_spec::ld_run::lemma_paid(a.ld(), b.ld(), c.ld(), act, mad);
    }
    if drains(a.view(), 3) {
        lemma_pump_drains(b, c, mad, 3);
    }
}

/// A pump step takes one of the records waiting.
#[verifier::spinoff_prover]
proof fn lemma_pump_drains(a: RecSpaces, b: RecSpaces, mad: u64, m: int)
    requires
        a.wf(),
        b.wf(),
        drains(a.view(), m),
        rec_has_backlog(a.view()),
        b.view().records_total + 1 == a.view().records_total,
        crate::api_spec::ld_heard::did_one(a.ld(), b.ld(), crate::api_spec::ld_run::LdAct::Pump { mad, now: a.ld().now_state().clock }),
    ensures
        drains(b.view(), m - 1),
        lot(b.view()) == lot(a.view()) - 1,
{
    a.lemma_wf();
    b.lemma_wf();
    let act = crate::api_spec::ld_run::LdAct::Pump { mad, now: a.ld().now_state().clock };
    crate::api_spec::ld_run::lemma_ld_last(a.ld(), act, b.ld().steps.last().to);
    assert(b.ld().now_state() == b.ld().steps.last().to);
}

pub proof fn lemma_freed_trans(a: RecSpaces, b: RecSpaces, c: RecSpaces)
    requires
        rs_freed(a, b),
        rs_freed(b, c),
    ensures
        rs_freed(a, c),
{
    assert forall|k: PacketKind| (#[trigger] c.store(k).ents().len() > 0) == (a.store(k).ents().len() > 0) by {
        assert((b.store(k).ents().len() > 0) == (a.store(k).ents().len() > 0));
    }
    assert(loss_later(a, c)) by {
        assert((b.store(PacketKind::Initial).ents().len() > 0) == (a.store(PacketKind::Initial).ents().len() > 0));
        assert((b.store(PacketKind::Handshake).ents().len() > 0) == (a.store(PacketKind::Handshake).ents().len() > 0));
        if b.view().loss_time != a.view().loss_time && c.view().loss_time != b.view().loss_time {
            assert(c.view().loss_time =~= a.view().loss_time.update(2, c.view().loss_time[2]));
        }
    }
}

pub proof fn lemma_freed_refl(a: RecSpaces)
    ensures
        rs_freed(a, a),
{
}

/// A pump step adds no record to those that wait to be reported.
pub(super) proof fn lemma_pump_acked(v: SpecRecovery, w: SpecRecovery, mad: u64, now: u64)
    requires
        rec_step_pump(v, w, mad, now),
    ensures
        acked_done(Some(w)) ==> acked_done(Some(v)),
        forall|s: u64| #[trigger] acked_ret(Some(w), s) ==> acked_ret(Some(v), s),
        pump_report(v) matches Some((l, r)) ==> !l && done_rec(r.frames) && v.backlog[0].next < v.backlog[0].records.len()
            ==> acked_done(Some(v)),
{
    if pump_report(v) is Some && v.backlog[0].next < v.backlog[0].records.len() {
        let j = v.backlog[0].next as int;
        if !v.backlog[0].lost && done_rec(v.backlog[0].records[j].frames) {
            lemma_acked_at(v, 0, j);
        }
    }
    if acked_done(Some(w)) {
        let (i, j) = lemma_acked_where(w);
        let i0 = if w.backlog.len() < v.backlog.len() { i + 1 } else { i };
        assert(v.backlog[i0].records[j] == w.backlog[i].records[j]);
        lemma_acked_at(v, i0, j);
    }
    assert forall|s: u64| #[trigger] acked_ret(Some(w), s) implies acked_ret(Some(v), s) by {
        let (i, j) = super::lemma_acked_ret_where(w, s);
        let i0 = if w.backlog.len() < v.backlog.len() { i + 1 } else { i };
        assert(v.backlog[i0].records[j] == w.backlog[i].records[j]);
        super::lemma_acked_ret_at(v, i0, j, s);
    }
}

/// The one report of a pump step out of `v`: a retirement it counts as acknowledged has its record among `v`'s.
pub(super) proof fn lemma_report_acked(v: SpecRecovery, p: PeerCids, l: LocalCids, p2: PeerCids, l2: LocalCids)
    requires
        super::ids_report(p, l, pump_report(v), p2, l2),
        pump_report(v) is Some ==> v.backlog[0].next < v.backlog[0].records.len(),
    ensures
        rets_acked(Some(v), p, p2),
{
    reveal(super::ids_report);
    reveal(rets_acked);
    if let Some((lost, r)) = pump_report(v) {
        if !lost {
            assert forall|s: u64| #[trigger] p2.acked().contains(s) implies p.acked().contains(s) || acked_ret(Some(v), s) by {
                if !p.acked().contains(s) {
                    super::lemma_acked_ret_at(v, 0, v.backlog[0].next as int, s);
                }
            }
        }
    }
}

/// An evicted batch is lost, not acknowledged.
proof fn lemma_push_acked(v: SpecRecovery, w: SpecRecovery, k: PacketKind, recs: Seq<SpecRecord>, mad: u64)
    requires
        rec_step_push(v, w, k, true, recs, mad),
    ensures
        acked_done(Some(w)) ==> acked_done(Some(v)),
        forall|s: u64| #[trigger] acked_ret(Some(w), s) ==> acked_ret(Some(v), s),
{
    if acked_done(Some(w)) {
        let (i, j) = lemma_acked_where(w);
        assert(i < v.backlog.len());
        assert(v.backlog[i] == w.backlog[i]);
        lemma_acked_at(v, i, j);
    }
    assert forall|s: u64| #[trigger] acked_ret(Some(w), s) implies acked_ret(Some(v), s) by {
        let (i, j) = super::lemma_acked_ret_where(w, s);
        assert(i < v.backlog.len());
        assert(v.backlog[i] == w.backlog[i]);
        super::lemma_acked_ret_at(v, i, j, s);
    }
}

/// A pump step keeps the timer inputs (persistent congestion resets a path's minimum RTT only, §7.6.2).
pub proof fn lemma_pump_timer(v: SpecRecovery, w: SpecRecovery, mad: u64, now: u64)
    requires
        rec_step_pump(v, w, mad, now),
    ensures
        timer_same(v, w),
        w.burst_sent == v.burst_sent,
        w.loss_time == v.loss_time,
        acked_done(Some(w)) ==> acked_done(Some(v)),
        forall|s: u64| #[trigger] acked_ret(Some(w), s) ==> acked_ret(Some(v), s),
{
    lemma_pump_acked(v, w, mad, now);
    if v.teardown == 0 && v.backlog.len() > 0 {
        let b = v.backlog[0];
        let r = b.records[b.next as int];
        let mid = pump_mid(v, b, r, now);
        if b.next + 1 >= b.records.len() && b.lost && pc_due(v, b) {
            let done = SpecRecovery { backlog: v.backlog.skip(1), ..mid };
            assert(w == pc_apply(done, b.records, b.floor, b.est, b.mad));
            assert forall|q: PathId| #[trigger] v.rtt.contains_key(q) implies w.rtt.contains_key(q) && w.rtt[q].smoothed
                == v.rtt[q].smoothed && w.rtt[q].var == v.rtt[q].var by {
                assert(done.rtt == v.rtt);
            }
        }
    }
}

/// No part of the loss detection timer is due earlier after a free round.
proof fn lemma_ld_freed(a: RecSpaces, b: RecSpaces, e: crate::api::ld_timer::LdEnv)
    requires
        a.wf(),
        b.wf(),
        rs_freed(a, b),
        a.view().rtt.contains_key(e.active),
        forall|k: PacketKind| #[trigger] rec_flight(b.view(), k) == rec_flight(a.view(), k),
    ensures
        forall|k: PacketKind, t: u64| #![trigger later(crate::api::ld_timer::ld_term(b.view(), e, k), t)]
            later(crate::api::ld_timer::ld_term(a.view(), e, k), t) ==> later(crate::api::ld_timer::ld_term(b.view(), e, k), t),
{
    use crate::api::ld_timer::*;
    let (v, w) = (a.view(), b.view());
    assert forall|k: PacketKind| #[trigger] rfc_pto_time(w, e, k) == rfc_pto_time(v, e, k) by {
        assert(rec_flight(w, k) == rec_flight(v, k));
    }
    assert forall|k: PacketKind, t: u64| #![trigger later(ld_term(w, e, k), t)] later(ld_term(v, e, k), t) implies later(ld_term(w, e, k), t) by {
        if w.loss_time == v.loss_time {
            assert(rfc_loss_time_and_space(w, e) == rfc_loss_time_and_space(v, e));
            assert(ld_term(w, e, k) == ld_term(v, e, k));
        } else {
            a.lemma_flight_store(PacketKind::Initial);
            a.lemma_flight_store(PacketKind::Handshake);
            assert(!rec_flight(v, PacketKind::Initial) && !rec_flight(v, PacketKind::Handshake));
            assert(rfc_pto_time(v, e, PacketKind::OneRtt) is None);
            assert(rfc_pto_time(w, e, k) is None) by {
                match k {
                    PacketKind::Initial => {},
                    PacketKind::Handshake => {},
                    PacketKind::OneRtt => {},
                }
            }
            assert(rfc_loss_time(w, e, k) is Some ==> rfc_loss_time(v, e, k) is Some && rfc_loss_time(w, e, k)->0 >= rfc_loss_time(v, e, k)->0) by {
                match k {
                    PacketKind::Initial => {},
                    PacketKind::Handshake => {},
                    PacketKind::OneRtt => {},
                }
            }
        }
    }
}

/// The bytes that freeing one record's room asks for at most: the evicted records' nodes, and what its handlers ask.
pub open(super) spec fn free_ask() -> nat {
    3 * byteq::avl::node_bytes::<crate::sent::SentRecord>() + super::rec_pump::rec_ask()
}

/// One given up (`c1`), if any, and one reported by `act`: what counts as sent still does, or is owed again.
proof fn lemma_free_held(c0: Connection, c1: Connection, c2: Connection, act: crate::api_spec::ld_run::LdAct)
    requires
        c0.rs.wf(),
        c1.rs.wf(),
        c0.peer_cids.wf(),
        c1 == (Connection { rs: c1.rs, ..c0 }),
        crate::api_spec::ld_run::ld_mute(c0.rs.ld(), c1.rs.ld()),
        crate::api_spec::ld_run::sents(c1.rs.ld().steps) == crate::api_spec::ld_run::sents(c0.rs.ld().steps),
        crate::api_spec::ld_heard::did_one(c1.rs.ld(), c2.rs.ld(), act),
        act is Pump,
        c2.hs_done == done_report(c0.hs_done, pump_report(c1.rs.view())),
        Connection::ids_left(c1, c2),
        super::ids_report(c1.peer_cids, c1.local_cids, pump_report(c1.rs.view()), c2.peer_cids, c2.local_cids),
        super::told_report(c1.streams, pump_report(c1.rs.view()), c2.streams),
        (c1.streams is Some) == (c2.streams is Some),
    ensures
        Connection::marked_held(c0) ==> Connection::marked_held(c2),
{
    if Connection::marked_held(c0) {
        let (r0, r1, r2, done) = (c0.rs, c1.rs, c2.rs, c0.hs_done);
        r0.lemma_wf();
        r1.lemma_wf();
        r1.lemma_ld_state();
        crate::api_spec::ld_held::lemma_told_unsent(r0.ld(), r1.ld(), done);
        crate::api_spec::ld_held::lemma_told_pump(r1.ld(), r2.ld(), act, done);
        let (o0, g0) = (marks_out(c0.streams, c0.local_cids, c0.peer_cids), marks_got(c0.streams, c0.local_cids, c0.peer_cids));
        crate::api_spec::ld_set::lemma_set_unsent(r0.ld(), r1.ld(), o0, g0, o0, g0);
        let w0 = c0.peer_cids.retire_unacked_spec();
        reveal(crate::api_spec::ld_run::ld_dry);
        reveal(crate::api_spec::ld_run::ld_unloaded);
        crate::api_spec::ld_set::lemma_waits_on(r0.ld(), r1.ld(), w0, c1.peer_cids.retire_unacked_spec());
        assert(crate::api_spec::ld_held::low(r1.ld().now_state())) by {
            reveal(crate::api_spec::ld_held::told_held);
        }
        crate::api_spec::conn_marks::lemma_marks_reported(
            pump_report(r1.view()), c1.streams, c1.local_cids, c1.peer_cids, c2.streams, c2.local_cids, c2.peer_cids);
        crate::api_spec::ld_set::lemma_set_pump(r1.ld(), r2.ld(), act, o0, g0,
            marks_out(c2.streams, c2.local_cids, c2.peer_cids), marks_got(c2.streams, c2.local_cids, c2.peer_cids));
        reveal(super::ids_report);
        assert forall|s: u64| #[trigger] c2.peer_cids.retire_unacked_spec().contains(s) implies c1.peer_cids.retire_unacked_spec().contains(s)
            && !(pump_report(r1.view()) matches Some((_, r)) && crate::api_spec::ld_held::bears(r.frames,
            crate::api_spec::ld_held::Claim::Is(crate::sent::RecFrame::RetireConnectionId(s)))) by {
            if let Some((_, rec)) = pump_report(r1.view()) {
                if rec.frames.contains(crate::sent::RecFrame::RetireConnectionId(s)) {
                    let i = choose|i: int| 0 <= i < rec.frames.len() && rec.frames[i] == crate::sent::RecFrame::RetireConnectionId(s);
                    assert(rec.frames[i] == crate::sent::RecFrame::RetireConnectionId(s));
                }
            }
        }
        crate::api_spec::ld_set::lemma_waits_pump(r1.ld(), r2.ld(), act, c1.peer_cids.retire_unacked_spec(), c2.peer_cids.retire_unacked_spec());
        crate::api_spec::ld_caught::lemma_caught_unsent(r0.ld(), r1.ld(), c0.streams, c0.streams);
        crate::api_spec::ld_caught::lemma_caught_pump(r1.ld(), r2.ld(), act, c1.streams, c2.streams);
        assert(super::streams_tidy(c1.streams, c2.streams)) by {
            reveal(super::told_to);
        }
        if let (Some(a), Some(b)) = (c1.streams, c2.streams) {
            crate::streams::lemma_tidy_on(a, b);
        }
    }
}

impl Connection {
    /// What counts as sent, or as acknowledged, is so by the recovery's history (`conn_held::held`).
    pub open(super) spec fn marked_held(c: Connection) -> bool {
        &&& told_held(c.rs.ld(), c.hs_done)
        &&& set_held(c.rs.ld(), marks_out(c.streams, c.local_cids, c.peer_cids), marks_got(c.streams, c.local_cids, c.peer_cids))
        &&& waits_held(c.rs.ld(), c.peer_cids.retire_unacked_spec())
        &&& caught(c.rs.ld(), c.streams)
        &&& c.streams matches Some(s) ==> crate::streams::tidy(s)
    }

    /// QC6CUT5-R4: a probe is to go (`probe_due`) and fewer than three records (a datagram's packets) can be taken. A
    /// probe owed that the next poll cannot send gives nothing up (RFC 9002 §6.2.4; docs/rca/2026-12-30-evict-no-probe.md).
    pub open(super) spec fn room_short(&self) -> bool {
        &&& self.probe_due()
        &&& self.rs.view().records_total + 3 > MAX_RECORDS
    }

    /// What a free round leaves of the connection: `rs`, the pump's report's targets (`rec_kept`) and nothing else.
    pub open(super) spec fn freed_frame(o: Connection, c: Connection) -> bool {
        &&& Connection::freed_part(o, c)
        &&& crate::api_spec::ld_run::ld_room(o.rs.ld(), c.rs.ld(), o.peer_mad_spec())
        // RFC 9000 §13.3: a frame lost with a record given up is owed again.
        &&& Connection::marked_held(o) ==> Connection::marked_held(c)
    }

    /// ... but for its history.
    pub open(super) spec fn freed_part(o: Connection, c: Connection) -> bool {
        &&& Connection::pns_kept(c, o)
        &&& o.tx_open() ==> c.tx_open()
        &&& Connection::ids_left(o, c)
        &&& rets_acked(o.rs_view(), o.peer_cids, c.peer_cids)
        &&& c.peer_cids.entries() == o.peer_cids.entries()
        &&& done_kept(o.hs_done, c.hs_done)
        &&& done_moved(o.rs_view(), o.hs_done, c.hs_done)
        &&& c.written_same(o)
        &&& c.local_cids.reset_key_spec() == o.local_cids.reset_key_spec()
        &&& c.local_cids.ever_spec() == o.local_cids.ever_spec()
        &&& c == (Connection {
            streams: c.streams,
            ctx_i: c.ctx_i,
            ctx_h: c.ctx_h,
            hs_done: c.hs_done,
            peer_cids: c.peer_cids,
            local_cids: c.local_cids,
            rs: c.rs,
            ..o
        })
    }

    /// The oldest records of a store of four or more evicted to the backlog as lost (QC6CUT6-R2; `evict_n` of them, one
    /// batch), so no store empties and every loss time stays (`rs_freed`). The table is full and the pump has no work, so by
    /// the exact count (QC6CUT6-R1) some store holds four.
    pub(super) fn evict_rec_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).room_short(),
            old(self).rs.view().records_total > 3,
            !rec_has_backlog(old(self).rs.view()),
            old(bud).n() >= c_evict(),
        ensures
            final(bud).asked() <= old(bud).asked() + 3 * byteq::avl::node_bytes::<crate::sent::SentRecord>(),
            final(self).wf(),
            *final(self) == (Connection { rs: final(self).rs, ..*old(self) }),
            crate::api_spec::ld_run::ld_making(old(self).rs.ld(), final(self).rs.ld(), old(self).peer_mad_spec()),
            crate::api_spec::ld_run::gave_up(old(self).rs.ld(), final(self).rs.ld()),
            crate::api_spec::ld_run::ld_unloaded(old(self).rs.ld(), final(self).rs.ld()),
            rs_freed(old(self).rs, final(self).rs),
            final(self).rs.view().records_total == old(self).rs.view().records_total,
            rec_has_backlog(final(self).rs.view()),
            drains(final(self).rs.view(), 3),
            lot(final(self).rs.view()) == if acked_full(old(self).rs) { 3int } else { 1int },
            !acked_full(old(self).rs) ==> !acked_full(final(self).rs),
            forall|k: PacketKind| #[trigger] final(self).rs.pieces(k) == old(self).rs.pieces(k),
            Connection::pns_kept(*final(self), *old(self)),
            old(bud).n() - final(bud).n() <= c_evict(),
    {
        proof {
            reveal(parts::wf_pn);
            reveal(parts::wf_parts);
        }
        let ghost c0 = *self;
        proof {
            assert(c0.wf_pn());
            assert(c0.wf_parts());
        }
        let mad = self.peer_mad();
        rs_evict(&mut self.rs, mad, Tracked(bud));
        let ghost evicted = self.rs;
        let q = slot_of(self.paths.active());
        proof {
            self.paths.lemma_wf();
            assert(self.paths.ids().contains(self.paths.active_spec()));
            crate::api_spec::evict::lemma_slots(self.paths.ids());
            evicted.lemma_wf();
            assert(evicted.view().cc.contains_key(path_slot(self.paths.active_spec())));
        }
        rs_relose(&mut self.rs, q, Tracked(bud));
        proof {
            lemma_freed_trans(c0.rs, evicted, self.rs);
            super::sizes::lemma_rs_sub_trans(c0.rs, evicted, self.rs);
            crate::api_spec::ld_run::lemma_unloaded_chain(c0.rs.ld(), evicted.ld(), self.rs.ld());
            crate::api_spec::ld_run::lemma_gave_up(c0.rs.ld(), evicted.ld(), self.rs.ld());
            assert(crate::api_spec::ld_run::ld_making(evicted.ld(), self.rs.ld(), mad));
            crate::api_spec::ld_run::lemma_making_chain(c0.rs.ld(), evicted.ld(), self.rs.ld(), mad);
            super::sizes::lemma_sizes_ok_sub(c0.out_log@, c0.rs, self.rs);
            Connection::lemma_rs_conn(c0, *self);
        }
    }

    /// One free round: the oldest record evicted when the pump has no work, then a pump step, which frees one record
    /// (QC6CUT6-R1).
    #[verifier::spinoff_prover]
    pub(super) fn free_one_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(self).room_short() ==> old(self).rs.view().records_total > 3,
            !old(self).room_short() ==> drains(old(self).rs.view(), 3) && rec_has_backlog(old(self).rs.view()),
            old(bud).n() >= c_free_one(),
        ensures
            final(bud).asked() <= old(bud).asked() + free_ask(),
            final(self).wf(),
            final(self).settled(),
            Connection::freed_frame(*old(self), *final(self)),
            Connection::streams_quiet(*old(self), *final(self)),
            final(self).rx_measure() <= old(self).rx_measure(),
            rs_freed(old(self).rs, final(self).rs),
            final(self).rs.view().records_total + 1 == old(self).rs.view().records_total,
            // A lot given up is taken one record a round.
            drains(old(self).rs.view(), 3) ==> drains(final(self).rs.view(), 3),
            rec_has_backlog(old(self).rs.view()) && drains(old(self).rs.view(), 3) ==> lot(final(self).rs.view()) == lot(old(self).rs.view()) - 1,
            !rec_has_backlog(old(self).rs.view()) ==> lot(final(self).rs.view()) == if acked_full(old(self).rs) { 2int } else { 0 },
            !acked_full(old(self).rs) ==> !acked_full(final(self).rs),
            old(bud).n() - final(bud).n() <= c_free_one(),
    {
        proof {
            reveal(parts::wf_pn);
        }
        let ghost c0 = *self;
        let backlog = self.rs.has_backlog_core();
        if !backlog {
            self.evict_rec_b(Tracked(bud));
        }
        let ghost c1 = *self;
        proof {
            assert(c1.settled());
            Connection::lemma_rx_measure_le(c0, c1);
            if !backlog {
                assert(c1.rs.ld().grew(c0.rs.ld())) by {
                    reveal(crate::api_spec::ld_run::ld_making);
                    assert(crate::api_spec::ld_run::ld_making(c0.rs.ld(), c1.rs.ld(), c0.peer_mad_spec()));
                }
                lemma_crypt_ran(c0.ctx_i, c0.ctx_h, c0.rs.ld(), c1.rs.ld());
            }
        }
        self.pump_rec_b(Tracked(bud));
        proof {
            let act = crate::api_spec::ld_run::LdAct::Pump { mad: c1.peer_mad_spec(), now: c1.rs.ld().now_state().clock };
            assert(c1.rs.wf()) by { reveal(parts::wf_pn); }
            assert(c1.rs.view().records_total + 5 > MAX_RECORDS && self.rs.wf()) by {
                reveal(parts::wf_parts);
                reveal(parts::wf_pn);
                assert(c1.wf_parts());
                assert(self.wf_pn());
                c1.rs.lemma_wf();
            }
            lemma_round_rs(c0.rs, c1.rs, self.rs, c1.peer_mad_spec(), backlog);
            if backlog {
                assert(drains(c1.rs.view(), 3) ==> lot(self.rs.view()) == lot(c0.rs.view()) - 1);
            }
            if !acked_full(c0.rs) {
                assert(!acked_full(c1.rs));
                if acked_full(self.rs) {
                    let k = choose|k: PacketKind| (#[trigger] self.rs.store(k)).largest_acked_spec() is Some && self.rs.store(k).ents().len() >= 4;
                    assert(self.rs.store(k) == c1.rs.store(k));
                }
            }
            assert(c0.peer_cids.wf()) by { reveal(parts::wf_parts); reveal(parts::wf_cidq); }
            lemma_free_held(c0, c1, *self, act);
            Connection::lemma_quiet_trans(c0, c1, *self);
            super::lemma_rets_acked_same(c0.rs_view(), c0.peer_cids, c1.peer_cids);
            super::lemma_rets_acked_trans(c0.rs_view(), c1.rs_view(), c0.peer_cids, c1.peer_cids, self.peer_cids);
        }
    }

    /// A free round leaves what probe is to go: it gives packets up, and changes neither what is owed nor what fits.
    proof fn lemma_freed_due(o: Connection, c: Connection)
        requires
            Connection::freed_frame(o, c),
            rs_freed(o.rs, c.rs),
        ensures
            c.probe_due() == o.probe_due(),
    {
        reveal(Connection::hs_keyed);
        reveal(Connection::no_pn);
        Connection::lemma_pns_sent(c, o);
        assert forall|k: PacketKind| #[trigger] c.no_pn(k) == o.no_pn(k) by {
            assert(c.sent(k) == o.sent(k));
        }
        assert forall|k: PacketKind| #[trigger] c.live(k) == o.live(k) by {}
        assert(c.nums_left() == o.nums_left()) by {
            if c.nums_left() {
                assert forall|k: PacketKind| #[trigger] o.no_pn(k) implies !o.live(k) && !(k is OneRtt) by {
                    assert(c.no_pn(k) && c.live(k) == o.live(k));
                }
            }
            if o.nums_left() {
                assert forall|k: PacketKind| #[trigger] c.no_pn(k) implies !c.live(k) && !(k is OneRtt) by {
                    assert(o.no_pn(k) && c.live(k) == o.live(k));
                }
            }
        }
        assert(c.rs.view().probes_owed == o.rs.view().probes_owed);
        assert forall|k: PacketKind| #[trigger] c.probe_goes(k) == o.probe_goes(k) by {
            assert(c.header_bytes_spec(k) == o.header_bytes_spec(k));
            assert(c.hs_keyed() == o.hs_keyed());
            assert(c.rs_view()->0.probes_owed == o.rs_view()->0.probes_owed);
        }
    }

    /// Space `k` owes a probe that fits in `left` bytes (`probe_goes`).
    fn probe_goes_b(&self, k: PacketKind, left: usize) -> (r: bool)
        requires
            self.wf(),
            self.nums_left(),
            left == self.left_for_ack(),
        ensures
            r == self.probe_goes(k),
    {
        proof {
            reveal(parts::wf_parts);
            reveal(parts::wf_pn);
            self.paths.lemma_wf();
            reveal(Connection::no_pn);
            assert(self.live(k) ==> !self.no_pn(k));
        }
        let owed = self.rs.probe_state_core(k, 0, false).0;
        if !owed || !self.is_live(k) || matches!(k, PacketKind::Handshake) && !self.is_hs_keyed() {
            return false;
        }
        let q = self.paths.active();
        if self.paths.mtu_failed(q) || matches!(k, PacketKind::Initial) && left < MIN_INITIAL_DATAGRAM {
            return false;
        }
        self.probe_room(k, left)
    }

    /// `probe_due`, of an open connection.
    fn probe_due_b(&self) -> (r: bool)
        requires
            self.wf(),
            self.lc.phase_spec() is Open,
        ensures
            r == self.probe_due(),
    {
        if !self.pns_left() {
            return false;
        }
        proof {
            reveal(parts::wf_parts);
            self.paths.lemma_wf();
        }
        let b = self.paths.budget(self.paths.active());
        let left = if b > MAX_DATAGRAM as u64 { MAX_DATAGRAM } else { b as usize };
        self.probe_goes_b(PacketKind::Initial, left) || self.probe_goes_b(PacketKind::Handshake, left)
            || self.probe_goes_b(PacketKind::OneRtt, left)
    }

    /// A free round if `room_short`, or (`clean`: nothing waited before the rounds) while a lot given up still waits, else nothing.
    pub(super) fn free_step_b(&mut self, clean: bool, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            clean ==> drains(old(self).rs.view(), 3),
            old(bud).n() >= c_free_one(),
        ensures
            final(bud).asked() <= old(bud).asked() + free_ask(),
            final(self).wf(),
            final(self).settled(),
            Connection::freed_frame(*old(self), *final(self)),
            Connection::streams_quiet(*old(self), *final(self)),
            final(self).rx_measure() <= old(self).rx_measure(),
            rs_freed(old(self).rs, final(self).rs),
            old(self).room_short() ==> final(self).rs.view().records_total + 1 == old(self).rs.view().records_total,
            !old(self).room_short() && !(clean && rec_has_backlog(old(self).rs.view())) ==> *final(self) == *old(self),
            !(old(self).phase_spec() is Open) ==> *final(self) == *old(self),
            old(self).probe_due() ==> final(self).probe_due(),
            clean && old(self).phase_spec() is Open && rec_has_backlog(old(self).rs.view()) ==> drains(final(self).rs.view(), 3)
                && lot(final(self).rs.view()) == lot(old(self).rs.view()) - 1,
            clean && old(self).phase_spec() is Open && !rec_has_backlog(old(self).rs.view()) && old(self).room_short() ==> drains(final(self).rs.view(), 3)
                && lot(final(self).rs.view()) == if acked_full(old(self).rs) { 2int } else { 0 },
            !rec_has_backlog(old(self).rs.view()) && !acked_full(old(self).rs) ==> !acked_full(final(self).rs),
            clean && *final(self) == *old(self) ==> drains(final(self).rs.view(), 3),
            final(self).rs.view().records_total <= old(self).rs.view().records_total,
            old(bud).n() - final(bud).n() <= c_free_one(),
    {
        proof {
            reveal(parts::wf_pn);
        }
        let waiting = self.rs.has_backlog_core();
        let short = match self.lc.phase() {
            Phase::Open => {
                let (_, few) = self.rs.room_state_core();
                clean && waiting || few && self.probe_due_b()
            },
            _ => false,
        };
        if short {
            let ghost o = *self;
            self.free_one_b(Tracked(bud));
            proof { Connection::lemma_freed_due(o, *self); }
        } else {
            proof {
                lemma_freed_refl(self.rs);
                super::lemma_rets_acked_same(self.rs_view(), self.peer_cids, self.peer_cids);
            }
        }
    }

    /// QC6CUT5-R4: up to three free rounds, after which a probe owed has a record slot for each packet of the datagram.
    #[verifier::spinoff_prover]
    pub(super) fn free_room_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).settled(),
            old(bud).n() >= c_free(),
        ensures
            final(bud).asked() <= old(bud).asked() + 3 * free_ask(),
            final(self).wf(),
            final(self).settled(),
            Connection::freed_frame(*old(self), *final(self)),
            !(old(self).phase_spec() is Open) ==> *final(self) == *old(self),
            Connection::streams_quiet(*old(self), *final(self)),
            final(self).rx_measure() <= old(self).rx_measure(),
            rs_freed(old(self).rs, final(self).rs),
            !final(self).room_short(),
            !old(self).room_short() ==> *final(self) == *old(self),
            old(self).probe_due() ==> final(self).probe_due(),
            !rec_has_backlog(old(self).rs.view()) ==> !rec_has_backlog(final(self).rs.view()),
            old(bud).n() - final(bud).n() <= c_free(),
    {
        proof {
            reveal(parts::wf_pn);
        }
        let ghost c0 = *self;
        let clean = !self.rs.has_backlog_core();
        proof {
            self.rs.lemma_wf();
            if clean {
                lemma_no_backlog(self.rs.view());
            }
        }
        self.free_step_b(clean, Tracked(bud));
        let ghost c1 = *self;
        self.free_step_b(clean, Tracked(bud));
        let ghost c2 = *self;
        self.free_step_b(clean, Tracked(bud));
        proof {
            lemma_freed_trans(c0.rs, c1.rs, c2.rs);
            lemma_freed_trans(c0.rs, c2.rs, self.rs);
            Connection::lemma_quiet_trans(c0, c1, c2);
            Connection::lemma_quiet_trans(c0, c2, *self);
            super::lemma_rets_acked_trans(c0.rs_view(), c1.rs_view(), c0.peer_cids, c1.peer_cids, c2.peer_cids);
            super::lemma_rets_acked_trans(c0.rs_view(), c2.rs_view(), c0.peer_cids, c2.peer_cids, self.peer_cids);
            crate::api_spec::ld_run::lemma_room_chain(c0.rs.ld(), c1.rs.ld(), c2.rs.ld(), c0.peer_mad_spec());
            crate::api_spec::ld_run::lemma_room_chain(c0.rs.ld(), c2.rs.ld(), self.rs.ld(), c0.peer_mad_spec());
            c0.rs.lemma_wf();
            if self.room_short() {
                assert(c2.room_short());
                assert(c1.room_short());
                assert(c0.room_short());
            }
        }
    }

    /// No timer of a free round's result is due earlier: every input of the loss detection timer is kept (`rs_freed`), and
    /// nothing else a timer reads moved.
    pub(super) proof fn lemma_freed_timers(o: Connection, c: Connection)
        requires
            o.wf(),
            c.wf(),
            Connection::freed_part(o, c),
            rs_freed(o.rs, c.rs),
        ensures
            forall|t: u64| #[trigger] o.timers_later(t) ==> c.timers_later(t),
            c.pto_spec() == o.pto_spec(),
    {
        reveal(parts::wf_pn);
        reveal(parts::wf_parts);
        assert(o.wf_pn());
        assert(c.wf_pn());
        assert(o.wf_parts());
        let (a, b) = (o.rs, c.rs);
        a.lemma_wf();
        b.lemma_wf();
        o.paths.lemma_wf();
        let q = o.paths.active_spec();
        assert(o.paths.ids().contains(q));
        crate::api_spec::evict::lemma_slots(o.paths.ids());
        assert(a.view().cc.contains_key(path_slot(q)));
        assert(a.view().rtt.contains_key(path_slot(q)));
        // QC6CUT6-R6: every path's RTT estimate and the backoff kept, so the PTO.
        assert forall|p: PathId| #[trigger] slots(o.paths.ids()).contains(p) implies b.view().rtt[p].smoothed == a.view().rtt[p].smoothed
            && b.view().rtt[p].var == a.view().rtt[p].var by {
            assert(a.view().cc.contains_key(p));
            assert(a.view().rtt.contains_key(p));
        }
        lemma_pto_max_same(a.view(), b.view(), slots(o.paths.ids()), o.peer_mad_spec());
        assert(c.pto_spec() == o.pto_spec());
        assert forall|k: PacketKind| #[trigger] rec_flight(b.view(), k) == rec_flight(a.view(), k) by {
            a.lemma_flight_store(k);
            b.lemma_flight_store(k);
            assert((b.store(k).ents().len() > 0) == (a.store(k).ents().len() > 0));
        }
        assert(c.ld_env() == o.ld_env());
        lemma_ld_freed(a, b, o.ld_env());
        assert forall|k: PacketKind, t: u64| #![trigger later(c.rs_term(k), t)] later(o.rs_term(k), t) implies later(c.rs_term(k), t) by {
            assert(later(crate::api::ld_timer::ld_term(a.view(), o.ld_env(), k), t) ==> later(crate::api::ld_timer::ld_term(b.view(), o.ld_env(), k), t));
        }
        assert forall|t: u64| #[trigger] o.timers_later(t) implies c.timers_later(t) by {
            if c.lc.phase_spec() is Open {
                assert forall|k: PacketKind| later(#[trigger] c.rs_term(k), t) by {
                    assert(later(o.rs_term(k), t));
                }
            }
        }
    }

    /// A quiet step is a send's step.
    proof fn lemma_quiet_stx(o: Connection, m: Connection)
        requires
            o.wf(),
            m.events == o.events,
            m.phase_spec() == o.phase_spec(),
            m.close_spec() == o.close_spec() && m.closes() == o.closes(),
            Connection::streams_quiet(o, m),
            Connection::tx_ended(o, m),
        ensures
            Connection::streams_tx(Connection::unpolled(o), Connection::unpolled(m)),
    {
        let e = Seq::<SpecFrame>::empty();
        lemma_frame_set_empty();
        assert(e.skip(0) =~= e && e.subrange(0, 0) =~= e);
        let u = Connection::unpolled(m);
        assert(Connection::tx_ended(o, u)) by {
            reveal(Connection::pn_out);
            Connection::lemma_retired_same(m, u);
            assert forall|k: PacketKind| #[trigger] u.crypto_held(k) == m.crypto_held(k) by {}
            assert forall|k: PacketKind| #[trigger] u.tx_live(k) == m.tx_live(k) && u.pn_spent(k) == m.pn_spent(k) by {}
            assert forall|k: PacketKind| #[trigger] m.tx_live(k) == u.tx_live(k) && u.pn_spent(k) == m.pn_spent(k) by {}
        }
        Connection::lemma_unpolled_ended(o, u);
        reveal(parts::wf_streams);
        assert(o.wf_streams());
        if let Some(s0) = o.streams {
            let s1 = m.streams->0;
            if s1 == s0 {
                lemma_peer_step_refl(s0, Seq::<SpecStreamEvent>::empty());
                lemma_hist_refl(s0, ISet::empty());
            } else {
                lemma_peer_quiet(s0, s1);
            }
            lemma_polled_same(s0, s1, Seq::empty());
        }
    }

    /// `send_ends` from the state after the free rounds back to `poll_transmit`'s argument.
    proof fn lemma_freed_ends(o: Connection, m: Connection, n: Connection, sent: bool)
        requires
            Connection::freed_frame(o, m),
            n.send_ends(m, sent),
            m.tx_open() ==> n.tx_open(),
            forall|k: PacketKind| #[trigger] m.sent(k) == o.sent(k) && m.live(k) == o.live(k),
        ensures
            n.send_ends(o, sent),
    {
        if n.no_pn_for(m) {
            reveal(Connection::no_pn);
            let k = choose|k: PacketKind| (m.tx_live(k) || n.tx_live(k)) && #[trigger] m.no_pn(k);
            assert(m.sent(k) == o.sent(k) && m.live(k) == o.live(k));
            assert((o.tx_live(k) || n.tx_live(k)) && o.no_pn(k));
        }
        if n.phase_spec() is Open && !sent {
            assert forall|k: PacketKind| #[trigger] n.sent(k).next_pn_spec() == o.sent(k).next_pn_spec() by {
                assert(m.sent(k) == o.sent(k));
            }
        }
    }

    /// `transmit_ok` from the state after the free rounds back to `poll_transmit`'s argument.
    proof fn lemma_freed_sent(o: Connection, m: Connection, n: Connection, d: SpecOutDatagram)
        requires
            Connection::freed_frame(o, m),
            writes_kept(o.streams, m.streams),
            transmit_ok(m, n, d),
            m.tx_open() ==> n.tx_open(),
            forall|k: PacketKind| #[trigger] m.sent(k) == o.sent(k) && m.live(k) == o.live(k),
        ensures
            transmit_ok(o, n, d),
    {
        lemma_datagram_written(o.streams, m.streams, d);
        assert forall|k: PacketKind| #[trigger] acks_told(o.recv(k), n.recv(k), k, d.packets) by {
            match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
            assert(m.recv(k) == o.recv(k));
            assert(acks_told(m.recv(k), n.recv(k), k, d.packets));
        }
        assert forall|i: int| 0 <= i < d.packets.len() implies o.tx_keyed((#[trigger] d.packets[i]).kind) || (d.packets[i].kind is OneRtt
            && n.tx_open()) by {
            reveal(Connection::tx_keyed);
            reveal(Connection::hs_keyed);
            assert(m.live(d.packets[i].kind) == o.live(d.packets[i].kind));
        }
        assert forall|i: int| 0 <= i < d.packets.len() implies n.packet_said(o, #[trigger] d.packets[i]) by {
            assert(n.packet_said(m, d.packets[i]));
            super::tx_spec::lemma_retire_same(d.packets[i].frames, m.peer_cids, o.peer_cids);
            assert(retires_other(d.packets[i], o.peer_cids)) by {
                reveal(retires_other);
            }
        }
    }

    /// `poll_transmit`'s postcondition, from the state after its free rounds back to its argument: a free round moves
    /// nothing the transmit relation reads but `rs`, the streams (quietly) and the pump's report targets.
    pub(super) proof fn lemma_freed_tx(o: Connection, m: Connection, n: Connection, now: u64, r: Option<OutDatagram>)
        requires
            o.wf(),
            m.wf(),
            Connection::freed_frame(o, m),
            !(o.phase_spec() is Open) ==> m == o,
            Connection::streams_quiet(o, m),
            rs_freed(o.rs, m.rs),
            Connection::poll_transmit_ensures(m, n, now, r),
            Connection::streams_tx(Connection::unpolled(m), n),
            n.half_opened(o),
        ensures
            Connection::poll_transmit_ensures(o, n, now, r),
            Connection::streams_tx(Connection::unpolled(o), n),
    {
        Connection::lemma_rec_pump_frame(o, m);
        Connection::lemma_crypto_kept_trans(o, m, n);
        Connection::lemma_freed_timers(o, m);
        Connection::lemma_pns_sent(m, o);
        lemma_rec_left_same(o.rs.view(), m.rs.view());
        Connection::lemma_quiet_stx(o, m);
        Connection::lemma_stx_writes(Connection::unpolled(o), Connection::unpolled(m));
        assert(m.poll_left() == o.poll_left());
        assert forall|k: PacketKind| #[trigger] m.sent(k) == o.sent(k) && m.live(k) == o.live(k) by {}
        if let Some(d) = r {
            Connection::lemma_freed_sent(o, m, n, d@);
            assert(n.responses_echoed(o, d@));
            assert(o.challenges_recorded(d@));
            assert(o.phase_spec() is Closing ==> only_close(d@) && n.close_sent(o, out_datagram_len(d@)));
            assert(o.mtu_failed_at(d@.path) ==> mtu_failed_frames(d@));
            assert(path_expanded(d@, o.budget_at(d@.path), o.sent_at(d@.path)));
        }
        assert(o.phase_spec() is Draining || o.phase_spec() is Closed ==> r is None);
        if o.phase_spec() is Open {
            assert forall|k: PacketKind| #[trigger] o.live(k) && o.sent(k).next_pn_spec() == pn_end(k) implies r is None
                && n.phase_spec() is Closed by {
                assert(m.live(k) == o.live(k));
                assert(m.sent(k) == o.sent(k));
            }
        }
        if o.phase_spec() is Open {
            Connection::lemma_freed_ends(o, m, n, r is Some);
        }
        assert(now < u64::MAX && o.timers_later(now) ==> n.timers_later(now));
        assert(n.crypto_kept(o));
        assert(drained_kept(n, o));
        super::lemma_rets_acked_trans(o.rs_view(), m.rs_view(), o.peer_cids, m.peer_cids, n.peer_cids);
        Connection::lemma_stx_trans(Connection::unpolled(o), Connection::unpolled(m), n);
    }
}

/// With no backlog and no teardown, every record counted is a space's in flight.
proof fn lemma_no_backlog(v: SpecRecovery)
    requires
        rec_exact(v),
        !rec_has_backlog(v),
    ensures
        v.records_total == v.space_count[0] + v.space_count[1] + v.space_count[2],
        forall|k: PacketKind| #[trigger] bl_count(v, k) == 0,
{
    assert(v.backlog =~= Seq::<crate::api_spec::conn_api::SpecRecBatch>::empty());
    assert(stale_left(v) == 0);
}

/// The burst gate and what waits to be reported read no loss time.
proof fn lemma_loss_only(v: SpecRecovery, w: SpecRecovery)
    requires
        w == (SpecRecovery { loss_time: w.loss_time, ..v }),
    ensures
        burst_kept(v, w),
        acked_done(Some(w)) ==> acked_done(Some(v)),
        forall|s: u64| #[trigger] acked_ret(Some(w), s) ==> acked_ret(Some(v), s),
{
    reveal(burst_ok);
    assert forall|full: bool| #[trigger] burst_ok(v, full) implies burst_ok(w, full) by {
        if burst_spent(w) {
            let k = choose|k: PacketKind| #[trigger] rec_timed(v, k, full);
            assert(rec_timed(w, k, full));
        }
    }
    if acked_done(Some(w)) {
        let (i, j) = lemma_acked_where(w);
        assert(v.backlog[i].records[j] == w.backlog[i].records[j]);
        lemma_acked_at(v, i, j);
    }
    assert forall|s: u64| #[trigger] acked_ret(Some(w), s) implies acked_ret(Some(v), s) by {
        let (i, j) = super::lemma_acked_ret_where(w, s);
        assert(v.backlog[i].records[j] == w.backlog[i].records[j]);
        super::lemma_acked_ret_at(v, i, j, s);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
//# The PTO timer MUST NOT be set if a timer is set for time threshold
//# loss detection; see Section 6.1.2.
/// The 1-RTT loss time set anew for what is left after an eviction: one set for a packet given up would hold the next probe
/// timeout back. Only where it arms nothing earlier (`loss_later`).
#[verifier::spinoff_prover]
fn rs_relose(rs: &mut RecSpaces, q: PathId, Tracked(bud): Tracked<&mut Budget>)
    requires
        old(rs).wf(),
        timers::lt_ok(*old(rs)),
        old(rs).view().rtt.contains_key(q),
        old(bud).n() >= 2 * x_rec(0) + 2 * c_st_first(),
    ensures
        final(bud).asked() <= old(bud).asked(),
        final(rs).wf(),
        crate::recovery::spaces::epochs_kept(old(rs).view(), final(rs).view()),
        timers::lt_ok(*final(rs)),
        rs_freed(*old(rs), *final(rs)),
        crate::api_spec::ld_run::ld_unloaded(old(rs).ld(), final(rs).ld()),
        forall|mad: u64| #[trigger] crate::api_spec::ld_run::ld_making(old(rs).ld(), final(rs).ld(), mad),
        final(rs).ld() == old(rs).ld() || final(rs).ld().steps.len() == old(rs).ld().steps.len() + 1 && final(rs).ld().steps.last().act is LossTime,
        final(rs).ld().grew(old(rs).ld()),
        final(rs).view().records_total == old(rs).view().records_total,
        rec_has_backlog(final(rs).view()) == rec_has_backlog(old(rs).view()),
        final(rs).view().backlog == old(rs).view().backlog,
        final(rs).view().teardown == old(rs).view().teardown,
        forall|k: PacketKind| #[trigger] final(rs).pieces(k) == old(rs).pieces(k),
        forall|k: PacketKind| #[trigger] final(rs).store(k) == old(rs).store(k),
        super::sizes::rs_sub(*old(rs), *final(rs)),
        final(rs).view().space_gen == old(rs).view().space_gen,
        final(rs).view().cc.dom() == old(rs).view().cc.dom(),
        old(bud).n() - final(bud).n() <= 2 * x_rec(0) + 2 * c_st_first(),
        // where it arms nothing earlier, the 1-RTT loss time is that of the oldest packet left
        old(rs).store(PacketKind::Initial).ents().len() == 0 && old(rs).store(PacketKind::Handshake).ents().len() == 0 && old(rs).view().probes_owed[2] > 0 ==> ({
            let now = loss_time_of(old(rs).store(PacketKind::OneRtt), loss_delay_spec(old(rs).view().rtt[q]));
            old(rs).view().loss_time[2] matches Some(was) && (now matches Some(t) ==> t >= was) ==> final(rs).view().loss_time[2] == now
        }),
{
    let ghost r0 = *rs;
    proof {
        rs.lemma_wf();
        lemma_freed_refl(r0);
        super::sizes::lemma_rs_sub_refl(r0);
        crate::api_spec::ld_run::lemma_unloaded_refl(r0.ld());
        crate::api_spec::ld_run::lemma_grew_refl(r0.ld());
        assert forall|mad: u64| #[trigger] crate::api_spec::ld_run::ld_making(r0.ld(), r0.ld(), mad) by {
            crate::api_spec::ld_run::lemma_making_refl(r0.ld(), mad);
        }
    }
    let k = PacketKind::OneRtt;
    if !rs.store_empty_core(PacketKind::Initial) || !rs.store_empty_core(PacketKind::Handshake) || !rs.probe_state_core(k, 0, false).0 {
        return;
    }
    let was = match rs.rec().timer_core(k, q, 0).0 {
        Some(t) => t,
        None => return,
    };
    let delay = rs.rec().loss_delay(q, Tracked(bud));
    if let Some(t) = rs.loss_time_peek_b(k, delay, Tracked(bud)) {
        if t < was {
            return;
        }
    }
    proof {
        rs.lemma_put_off(k, q);
    }
    rs.loss_time_b(k, delay, Ghost(q), Tracked(bud));
    proof {
        rs.lemma_did_one(r0, crate::api_spec::ld_run::LdAct::LossTime { k, q });
        assert(rs.ld().grew(r0.ld())) by {
            reveal(crate::recovery::spaces::RecSpaces::ld_did);
        }
        rs.lemma_did_facts(r0, crate::api_spec::ld_run::LdAct::LossTime { k, q });
        assert(rs.view().loss_time =~= r0.view().loss_time.update(2, rs.view().loss_time[2]));
        assert forall|k2: PacketKind| #[trigger] rs.store(k2) == r0.store(k2) by {}
        assert(rs.view() == (SpecRecovery { loss_time: rs.view().loss_time, ..r0.view() }));
        assert(timer_same(r0.view(), rs.view()));
        lemma_loss_only(r0.view(), rs.view());
        assert(loss_later(r0, *rs));
        super::sizes::lemma_rs_sub_eq(r0, *rs);
    }
}

/// What one eviction of space `k` leaves (split from `rs_evict` for the rlimit): `rs_freed`, the numbers and the sizes kept.
#[verifier::spinoff_prover]
proof fn lemma_rs_evicted(r0: RecSpaces, r2: RecSpaces, k: PacketKind, mad: u64)
    requires
        r0.wf(),
        r2.wf(),
        timers::lt_ok(r0),
        r0.view().records_total > 3,
        crate::api_spec::ld_run::probe_owed(r0.view()),
        r0.view().records_total + 3 > MAX_RECORDS,
        !rec_has_backlog(r0.view()),
        r0.store(k).ents().len() >= 4,
        r0.store(PacketKind::Initial).ents().len() + r0.store(PacketKind::Handshake).ents().len()
            + r0.store(PacketKind::OneRtt).ents().len() == r0.view().records_total,
        r2.ld_did(r0, crate::api_spec::ld_run::LdAct::Evicted { k, mad }),
        r2.clock() == r0.clock(),
        r2.others_same(r0, k),
        r2.store(k).next_pn_spec() == r0.store(k).next_pn_spec(),
        r2.store(k).largest_acked_spec() == r0.store(k).largest_acked_spec(),
        r2.store(k).ents() == r0.store(k).ents().skip(crate::api_spec::ld_run::evict_n(r0.ld_state(), k)),
        rec_step_push(r0.view(), r2.view(), k, true, recs_view(r0.store(k).ents().take(crate::api_spec::ld_run::evict_n(r0.ld_state(), k))), mad),
    ensures
        rs_freed(r0, r2),
        timers::lt_ok(r2),
        forall|k2: PacketKind| #[trigger] r2.store(k2).next_pn_spec() == r0.store(k2).next_pn_spec(),
        forall|k2: PacketKind| #[trigger] r2.store(k2).largest_acked_spec() == r0.store(k2).largest_acked_spec(),
        super::sizes::rs_sub(r0, r2),
        crate::api_spec::ld_run::ld_making(r0.ld(), r2.ld(), mad),
        r2.ld().steps.len() == r0.ld().steps.len() + 1 && r2.ld().steps.last().act is Evicted,
        crate::api_spec::ld_run::ld_unloaded(r0.ld(), r2.ld()),
{
    let (i, h, o) = (PacketKind::Initial, PacketKind::Handshake, PacketKind::OneRtt);
    r0.lemma_wf();
    r0.lemma_ld_state();
    r2.lemma_wf();
    assert(crate::api_spec::ld_run::crowded(r0.ld().now_state()));
    r2.lemma_did_facts(r0, crate::api_spec::ld_run::LdAct::Evicted { k, mad });
    r2.lemma_did_one(r0, crate::api_spec::ld_run::LdAct::Evicted { k, mad });
    let r1 = r2;
    assert forall|k2: PacketKind| sp(k2) != sp(k) implies #[trigger] r2.store(k2) == r0.store(k2) by {
    }
    lemma_push_acked(r0.view(), r2.view(), k, recs_view(r0.store(k).ents().take(crate::api_spec::ld_run::evict_n(r0.ld_state(), k))), mad);
    assert(rs_freed(r0, r2)) by {
        // At most three of the store's four or more leave it, so it still holds one.
        assert(r0.store(i).ents().len() + r0.store(h).ents().len() + r0.store(o).ents().len() == r0.view().records_total);
        assert(r2.store(i) == r1.store(i) && r2.store(h) == r1.store(h) && r2.store(o) == r1.store(o));
        assert(r2.store(i).ents().len() > 0 || r2.store(h).ents().len() > 0 || r2.store(o).ents().len() > 0);
        r2.lemma_flight_store(i);
        r2.lemma_flight_store(h);
        r2.lemma_flight_store(o);
        assert(burst_kept(r0.view(), r2.view())) by {
            reveal(burst_ok);
            r0.lemma_flight_store(i);
            r0.lemma_flight_store(h);
            r0.lemma_flight_store(o);
            assert forall|full: bool| #[trigger] burst_ok(r0.view(), full) implies burst_ok(r2.view(), full) by {
                if burst_spent(r2.view()) {
                    let x = choose|x: PacketKind| #[trigger] rec_timed(r0.view(), x, full);
                    assert(rec_timed(r2.view(), i, full) || rec_timed(r2.view(), h, full) || rec_timed(r2.view(), o, full));
                }
            }
        }
        assert forall|k2: PacketKind| (#[trigger] r2.store(k2).ents().len() > 0) == (r0.store(k2).ents().len() > 0) by {
            if sp(k2) != sp(k) {
                assert(r2.store(k2) == r0.store(k2));
            }
        }
    }
    assert(timers::lt_ok(r2)) by {
        assert forall|k2: PacketKind| #[trigger] r2.store(k2).ents().len() == 0 implies r2.view().loss_time[sp(k2)] is None by {
            if sp(k2) != sp(k) {
                assert(r2.store(k2) == r0.store(k2));
                assert(r0.store(k2).ents().len() == 0);
            }
        }
    }
    assert forall|k2: PacketKind| #[trigger] r2.store(k2).next_pn_spec() == r0.store(k2).next_pn_spec()
        && r2.store(k2).largest_acked_spec() == r0.store(k2).largest_acked_spec() by {
        if sp(k2) != sp(k) {
            assert(r2.store(k2) == r0.store(k2));
        }
    }
    super::sizes::lemma_sub_skip(r0.store(k).ents(), crate::api_spec::ld_run::evict_n(r0.ld_state(), k));
    super::sizes::lemma_rs_sub_step(r0, r2, k);
}

/// `evict_rec_b`'s work on `rs` alone (split for the rlimit).
#[verifier::spinoff_prover]
fn rs_evict(rs: &mut RecSpaces, mad: u64, Tracked(bud): Tracked<&mut Budget>)
    requires
        old(rs).wf(),
        timers::lt_ok(*old(rs)),
        old(rs).view().records_total > 3,
        crate::api_spec::ld_run::probe_owed(old(rs).view()),
        old(rs).view().records_total + 3 > MAX_RECORDS,
        !rec_has_backlog(old(rs).view()),
        old(bud).n() >= c_evict(),
    ensures
        final(bud).asked() <= old(bud).asked() + 3 * byteq::avl::node_bytes::<crate::sent::SentRecord>(),
        final(rs).wf(),
        crate::recovery::spaces::epochs_kept(old(rs).view(), final(rs).view()),
        timers::lt_ok(*final(rs)),
        rs_freed(*old(rs), *final(rs)),
        crate::api_spec::ld_run::ld_making(old(rs).ld(), final(rs).ld(), mad),
        final(rs).ld().steps.len() == old(rs).ld().steps.len() + 1 && final(rs).ld().steps.last().act is Evicted,
        crate::api_spec::ld_run::ld_unloaded(old(rs).ld(), final(rs).ld()),
        final(rs).view().records_total == old(rs).view().records_total,
        rec_has_backlog(final(rs).view()),
        drains(final(rs).view(), 3),
        lot(final(rs).view()) == if acked_full(*old(rs)) { 3int } else { 1int },
        !acked_full(*old(rs)) ==> !acked_full(*final(rs)),
        forall|k: PacketKind| #[trigger] final(rs).pieces(k) == old(rs).pieces(k),
        forall|k: PacketKind| #[trigger] final(rs).store(k).next_pn_spec() == old(rs).store(k).next_pn_spec(),
        super::sizes::rs_sub(*old(rs), *final(rs)),
        forall|k: PacketKind| #[trigger] final(rs).store(k).largest_acked_spec() == old(rs).store(k).largest_acked_spec(),
        final(rs).view().space_gen == old(rs).view().space_gen,
        final(rs).view().cc.dom() == old(rs).view().cc.dom(),
        old(bud).n() - final(bud).n() <= crate::sent_store::c_st_three() + x_rec(0),
{
    let ghost r0 = *rs;
    let (i, h, o) = (PacketKind::Initial, PacketKind::Handshake, PacketKind::OneRtt);
    proof {
        rs.lemma_wf();
        assert(store_link(r0.view(), i, recs_view(r0.store(i).ents())));
        assert(store_link(r0.view(), h, recs_view(r0.store(h).ents())));
        assert(store_link(r0.view(), o, recs_view(r0.store(o).ents())));
        lemma_full_has(r0.view(), recs_view(r0.store(i).ents()), recs_view(r0.store(h).ents()), recs_view(r0.store(o).ents()));
        crate::api::cost::lemma_rec_cost_values();
        crate::sent_store::lemma_st_costs();
        // More than nine records in three stores: some store holds four.
        lemma_no_backlog(r0.view());
        r0.lemma_flight_store(i);
        r0.lemma_flight_store(h);
        r0.lemma_flight_store(o);
        assert(r0.view().space_count[0] == r0.store(i).ents().len());
        assert(r0.view().space_count[1] == r0.store(h).ents().len());
        assert(r0.view().space_count[2] == r0.store(o).ents().len());
        assert(r0.store(i).ents().len() + r0.store(h).ents().len() + r0.store(o).ents().len() == r0.view().records_total);
    }
    // A space that had an ACK frame first: its eviction makes all the room a poll needs.
    let ai = rs.has_four_core(i) && rs.largest_acked_core(i).is_some();
    let ah = rs.has_four_core(h) && rs.largest_acked_core(h).is_some();
    let ao = rs.has_four_core(o) && rs.largest_acked_core(o).is_some();
    let k = if ai {
        i
    } else if ah {
        h
    } else if ao {
        o
    } else if rs.has_four_core(i) {
        i
    } else if rs.has_four_core(h) {
        h
    } else {
        o
    };
    proof {
        assert(acked_full(r0) <==> ai || ah || ao) by {
            if acked_full(r0) {
                let k2 = choose|k2: PacketKind| (#[trigger] r0.store(k2)).largest_acked_spec() is Some && r0.store(k2).ents().len() >= 4;
                assert(k2 == i || k2 == h || k2 == o);
            }
        }
        assert(acked_full(r0) <==> r0.store(k).largest_acked_spec() is Some);
        r0.lemma_ld_state();
        assert(r0.ld_state().la[sp(k)] == r0.store(k).largest_acked_spec());
    }
    rs.evict_b(k, mad, Tracked(bud));
    proof {
        lemma_rs_evicted(r0, *rs, k, mad);
    }
}

} // verus!

//! Clauses E1 and E3 of the master statement (docs/master-theorem.md) over the server's views: between two turns no
//! connection holds output it may send, and no wait lasts past a deadline of any connection.
//! `flushed` gives the transmit poll that found nothing to send; here quic says what such a poll leaves (`owes_none`). `timers_armed`
//! gives each connection's timer and `fair::sleep_ok` the wait's limit; here they are joined for each deadline by itself (`in_time`).
//! What holds output back is quic's to say: `v_ack_fits`, `v_probe_fits`, `v_stream_fits`, `v_crypto_fits`, `v_path_fits`.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::dropped::{slot_sound, slots_sound};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::fair::{run_fair, sleep_ok, step_fair, view_sound, woven, woven_at, Run};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::flushed::{flushed, flushed_but, spent_at, swept_at};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::requests::at_rest;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::units::{slot_due, timer_due, work_due};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::wake::{armed, slept_ok, timer_of, timers_armed};
use crate::wire::Ask;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_vocab::unfold::*;
#[cfg(verus_keep_ghost)]  // a lemma: erased in a plain build
use quic::api_spec::conn_vocab::trans::lemma_polled_quiet;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use quictls::api::qs_poll_cids_step;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::h3s_compose::h3s_step_transmit;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::api_spec::owed::{acks_tied, lemma_answer_timed, answer_by, unanswered};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::conn::later;
use quic::datagram::{PathId, SpecOutDatagram};
use quic::lifecycle::Phase;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quic::path::{expiry, timed};
use quic::payload::PacketKind;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api_spec::qs_kp::{qs_kp_deadline, qs_next_timeout_kp, qs_tx_kp};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use quictls::api_spec::qs_step::transmit_step;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// E1, quic's half: connection `q` holds nothing it may send. No probe that fits is owed (RFC 9002 §6.2.4); where a 1-RTT
/// packet fits, no HANDSHAKE_DONE, connection ID, retirement, reset, stop, credit, or stream bytes the client's credit lets go; no
/// CRYPTO byte that fits; no challenge or answer to one that fits. Its acknowledgements go by time: `wakes`. All of that is of an Open
/// connection; one that is Closing holds no CONNECTION_CLOSE back but for the limits on it (RFC 9000 §8.1, §10.2.1).
/// Its loss recovery stands where its history does.
/// Every handshake space in use can number a packet more (RFC 9001 §6.6: the poll closes a connection one of whose spaces cannot).
#[verifier::opaque]
pub open spec fn hs_numbers_left(c: SpecConn) -> bool {
    forall|k: PacketKind| !(k is OneRtt) && #[trigger] c.v_live(k) ==> c.v_sent(k).next_pn_spec() < quic::conn::pn_end(k)
}

#[verifier::opaque]
pub open spec fn owes_none(q: SpecQuicServer) -> bool {
    let c = q.v_conn_spec();
    &&& c.v_probes_out()
    &&& c.v_streams_out()
    &&& c.v_crypto_out()
    &&& c.v_paths_out()
    &&& c.v_close_out()
    &&& c.v_phase_spec() is Open ==> c.rs == Some(c.ld.now_state().v)
    // the glue closed where a PATH_RESPONSE was owed over a full table
    &&& !quic::conn::conn_table_stuck(c)
    &&& c.v_phase_spec() is Open ==> hs_numbers_left(c)
    // RFC 9000 §12.3: a poll closes a connection with a space in use that can number no packet
    &&& c.v_phase_spec() is Open ==> !c.v_pn_dry()
}

/// What a turn begins from, that waited as `slept` says and then read the clock: no connection holds output it may send, every
/// timer is its connection's, and the wait was no longer than they allow (`slept_ok`).
#[verifier::opaque]
pub open spec fn clocked_ok(s: SpecServer, slept: Option<Option<u64>>) -> bool {
    &&& forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> owes_none(s.slots[c].q)
    // RFC 9002 §6, §7: nor a record of what was found acknowledged or lost and not yet taken in.
    &&& forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> none_waiting(s.slots[c].q)
    &&& timers_armed(s)
    &&& slept_ok(s, slept)
    &&& slots_sound(s)
}

/// Slot `c` as a wait would find it: its connection holds no output it may send, and has no work left. So at a wait, of every slot
/// (`lemma_waited_slot`); and at any clock read, of a slot that no turn and no queue has work for (`lemma_clocked_slot`).
#[verifier::opaque]
pub open spec fn slot_flushed(s: SpecServer, c: ConnId) -> bool {
    &&& s.slots.contains_key(c) && owes_none(s.slots[c].q) && slot_sound(s.slots[c].q) && !work_due(s.slots[c].q)
}

/// Slot `c` as any clock read finds it, with work left or not: its connection holds no output it may send.
#[verifier::opaque]
pub open spec fn slot_sent(s: SpecServer, c: ConnId) -> bool {
    s.slots.contains_key(c) && owes_none(s.slots[c].q) && slot_sound(s.slots[c].q)
}

/// ... with nothing in recovery's queue, so it sent again all it had to.
#[verifier::opaque]
pub open spec fn slot_counted(s: SpecServer, c: ConnId) -> bool {
    slot_sent(s, c) && !quic::api::recovery::rec_has_backlog(s.slots[c].q.h3s.conn.ld.now_state().v)
}

/// ... and its timer is armed, not due, and no earlier than `until`: for all that waits for time, a wait until then could begin.
#[verifier::opaque]
pub open spec fn slot_waited(s: SpecServer, c: ConnId, until: Option<u64>) -> bool {
    &&& s.slots.contains_key(c) && owes_none(s.slots[c].q) && slot_sound(s.slots[c].q) && armed(s, c)
    &&& timer_of(s, c) matches Some(t) ==> s.last_now < t && (until matches Some(u) && u <= t)
}

/// A slot of a server that waited until `until` is one that waited.
pub proof fn lemma_waited_slot(s: SpecServer, c: ConnId, until: Option<u64>)
    requires
        clocked_ok(s, Some(until)),
        s.slots.contains_key(c),
    ensures
        slot_flushed(s, c),
        slot_waited(s, c, until),
{
    reveal(clocked_ok);
    reveal(slots_sound);
    reveal(slot_waited);
    reveal(slot_flushed);
    assert(at_rest(s));
    assert(!timer_due(s, s.last_now));
    if s.timers.contains_key(c) {
        assert(!(s.timers[c] <= s.last_now));
    }
}

/// Every slot of a clock read has sent all it could, and, if its timer is not due, could wait until it for what waits for time.
pub proof fn lemma_sent_slot(s: SpecServer, slept: Option<Option<u64>>, c: ConnId)
    requires
        clocked_ok(s, slept),
        s.slots.contains_key(c),
    ensures
        slot_sent(s, c),
        slot_counted(s, c),
        !slot_due(s, c, s.last_now) ==> slot_waited(s, c, timer_of(s, c)),
{
    reveal(clocked_ok);
    reveal(slots_sound);
    reveal(slot_waited);
    reveal(slot_sent);
    reveal(slot_counted);
    reveal(slot_sound);
    reveal(quic::conn::conn_ld_ok);
}

/// An open one with no work left has nothing in recovery's queue.
pub proof fn lemma_flushed_counted(s: SpecServer, c: ConnId)
    requires
        slot_flushed(s, c),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        slot_counted(s, c),
{
    reveal(slot_flushed);
    reveal(slot_sent);
    reveal(slot_counted);
    reveal(owes_none);
    reveal(crate::units::work_due);
}

/// One with no work left has.
pub proof fn lemma_flushed_sent(s: SpecServer, c: ConnId)
    requires
        slot_flushed(s, c),
    ensures
        slot_sent(s, c),
{
    reveal(slot_flushed);
    reveal(slot_sent);
}

/// A slot with no work left at a clock read is flushed, and, if its timer is not due, could wait until it.
pub proof fn lemma_clocked_slot(s: SpecServer, slept: Option<Option<u64>>, c: ConnId)
    requires
        clocked_ok(s, slept),
        s.slots.contains_key(c),
        !work_due(s.slots[c].q),
    ensures
        slot_flushed(s, c),
        !slot_due(s, c, s.last_now) ==> slot_waited(s, c, timer_of(s, c)),
{
    reveal(clocked_ok);
    reveal(slots_sound);
    reveal(slot_waited);
    reveal(slot_flushed);
}

/// A server with no connection may begin a turn whenever it likes, if it set no limit to its wait.
pub proof fn lemma_clocked_empty(s: SpecServer, slept: Option<Option<u64>>)
    requires
        s.slots.dom() =~= Set::<ConnId>::empty(),
        s.timers.dom() =~= Set::<ConnId>::empty(),
        s.backlog.len() == 0,
        slept matches Some(until) ==> until is None,
    ensures
        clocked_ok(s, slept),
{
    reveal(clocked_ok);
    reveal(slots_sound);
}

/// A server whose connections are as a poll left them.
pub proof fn lemma_clocked(v: SpecServer, run: Seq<SpecServer>, units: Seq<Unit>, slept: Option<Option<u64>>)
    requires
        crate::compose::explained(v, run, units),
        flushed(run, units, run.len() - 1),
        timers_armed(v),
        slept_ok(v, slept),
        slots_sound(v),
    ensures
        clocked_ok(v, slept),
{
    reveal(clocked_ok);
    reveal(crate::compose::explained);
    assert forall|c: ConnId| #[trigger] v.slots.contains_key(c) implies owes_none(v.slots[c].q) by {
        lemma_flushed_none(run, units, run.len() - 1, c);
    }
    assert forall|c: ConnId| #[trigger] v.slots.contains_key(c) implies none_waiting(v.slots[c].q) by {
        lemma_flushed_empty(v.hist, v.cfg, run, units, run.len() - 1, c);
    }
}

/// The wait `a` ends by the deadline `t`, if there is one.
pub open spec fn in_time(a: Ask, t: Option<u64>) -> bool {
    t matches Some(t) ==> a.by_time(t)
}

/// The wait `a` ends in time to answer each packet that connection `c` processed and has not acknowledged, by when that packet came and
/// not by what the connection noted of it (RFC 9000 §13.2.1, quoted at `answer_by`).
pub open spec fn answers(c: SpecConn, a: Ask) -> bool {
    forall|j: int| 0 <= j < c.rx_log.len() && unanswered(c, #[trigger] c.rx_log[j]) ==> a.by_time(answer_by(c, c.rx_log[j]))
}

/// E3: the wait `a` ends by every deadline of connection `q`: while Open the idle timeout (RFC 9000 §10.1), the handshake's end,
/// each space's acknowledgement (§13.2.1) and loss detection timer (RFC 9002 §6.2); while closing or draining its end (§10.2);
/// until it is Closed each path validation's (§8.2.4) and the previous keys' (RFC 9001 §6.5).
#[verifier::opaque]
pub open spec fn wakes(q: SpecQuicServer, a: Ask) -> bool {
    let c = q.v_conn_spec();
    let ph = c.v_phase_spec();
    &&& ph is Open ==> {
        &&& in_time(a, c.v_idle_term())
        &&& in_time(a, c.v_hs_term())
        &&& forall|k: PacketKind| in_time(a, #[trigger] c.v_ack_term(k))
        &&& answers(c, a)
        &&& forall|k: PacketKind| in_time(a, #[trigger] c.v_rs_term(k))
    }
    &&& ph is Closing || ph is Draining ==> in_time(a, c.lc.lc.deadline_spec())
    &&& !(ph is Closed) ==> {
        &&& in_time(a, qs_kp_deadline(q))
        &&& forall|p: PathId| #[trigger]
            c.paths.paths.has(p) && timed(c.paths.paths.path(p)) ==> in_time(a, Some(expiry(c.paths.paths.path(p))))
    }
}

/// E1 and E3 of a schedule: at every view between two turns no connection owes what it may send, and the wait of the turn
/// that follows, if it made one, ends by every deadline of every connection; one that could block (`Ask::sleeps`) began with no
/// acknowledgement due at the server's clock.
#[verifier::opaque]
pub open spec fn settled(r: Run) -> bool {
    &&& forall|k: int, c: ConnId|
        0 <= k < r.views.len() && #[trigger] r.views[k].slots.contains_key(c) ==> owes_none(r.views[k].slots[c].q)
    &&& forall|k: int, c: ConnId|
        #![trigger r.ts[k], r.views[k].slots[c]]
        0 <= k < r.ts.len() && !(r.ts[k].src is Aside) && r.views[k].slots.contains_key(c) && r.ts[k].ask is Some ==> {
            let (q, a) = (r.views[k].slots[c].q, r.ts[k].ask->0);
            wakes(q, a) && (a.sleeps() ==> q.v_conn_spec().v_acks_later(r.views[k].last_now))
        }
}

/// A poll that found nothing to send and left the connection open: every handshake space in use has a number left.
#[verifier::spinoff_prover]
proof fn lemma_spent_numbers(a: SpecConn, b: SpecConn, now: u64)
    requires
        quic::api_spec::conn_step::conn_step_poll_transmit(a, b, now, None),
        quic::api_spec::p4d_pipe::pn_inv(b),
        b.v_phase_spec() is Open,
    ensures
        hs_numbers_left(b),
{
    reveal(quic::api_spec::conn_step::conn_step_poll_transmit);
    reveal(hs_numbers_left);
    reveal(quic::api_spec::p4d_pipe::pn_inv);
    assert forall|k: PacketKind| !(k is OneRtt) && #[trigger] b.v_live(k) implies b.v_sent(k).next_pn_spec() < quic::conn::pn_end(k) by {
        assert(a.v_phase_spec() is Open);
        lemma_unfold_v_live(a, k);
        lemma_unfold_v_live(b, k);
        assert(a.v_live(k));
        assert(b.v_sent(k).next_pn_spec() <= quic::conn::pn_end(k));
        assert(b.v_sent(k).next_pn_spec() == a.v_sent(k).next_pn_spec());
    }
}

/// The transmit poll that found nothing to send leaves nothing that may go.
proof fn lemma_spent_none(a: SpecQuicServer, now: u64, b: SpecQuicServer)
    requires
        transmit_step(a, now, b, None, Seq::empty()),
    ensures
        owes_none(b),
{
    reveal(transmit_step);
    reveal(qs_tx_kp);
    reveal(h3s_step_transmit);
    reveal(owes_none);
    lemma_unfold_v_phase_spec(b.v_conn_spec());
    quic::api_spec::conn_vocab::trans::lemma_pn_dry_out(b.v_conn_spec());
    // stuck after the poll, it was before it, and the glue would have closed
    let u = quictls::api_spec::qs_kp::qs_updated(a, now, false);
    let m = choose|m: SpecQuicServer| #[trigger] quictls::api_spec::qs_kp::qs_poll_close(u, m, now) && qs_tx_kp(m, now, b, None, Seq::empty());
    assert(!quic::conn::conn_table_stuck(m.h3s.conn));
    assert(!quic::conn::conn_table_stuck(b.h3s.conn));
    if b.v_conn_spec().v_phase_spec() is Open {
        lemma_spent_numbers(m.h3s.conn, b.h3s.conn, now);
    }
}

/// A slot with no work left was last transmitted on, which leaves no record waiting, and the poll of its CID updates after it
/// takes no step of loss recovery.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_flushed_empty(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, n: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        flushed(run, units, n),
        n < run.len(),
        run[n].slots.contains_key(c),
    ensures
        none_waiting(run[n].slots[c].q),
{
    reveal(crate::flushed::swept_at);
    reveal(flushed);
    let k = choose|k: int| 0 <= k < n - 1 && #[trigger] swept_at(run, units, k, c) && run[k + 2].slots[c] == run[n].slots[c];
    assert(unit_ok(run[k], units[k], run[k + 1]));
    let (a, b) = (run[k + 1].slots[c].q, run[k + 2].slots[c].q);
    assert(none_waiting(a));
    reveal(qs_poll_cids_step);
}

/// ... and so for each slot but the one yet to be swept.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_flushed_but_empty(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, n: int, t: Option<ConnId>, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        flushed_but(run, units, n, t),
        t != Some(c),
        n < run.len(),
        run[n].slots.contains_key(c),
    ensures
        none_waiting(run[n].slots[c].q),
{
    reveal(crate::flushed::swept_at);
    reveal(flushed_but);
    let k = choose|k: int| 0 <= k < n - 1 && #[trigger] swept_at(run, units, k, c) && run[k + 2].slots[c] == run[n].slots[c];
    assert(unit_ok(run[k], units[k], run[k + 1]));
    let (a, b) = (run[k + 1].slots[c].q, run[k + 2].slots[c].q);
    assert(none_waiting(a));
    reveal(qs_poll_cids_step);
}

/// Nor does the poll of the CID updates after it.
proof fn lemma_swept_none(a: SpecQuicServer, b: SpecQuicServer)
    requires
        owes_none(a),
        exists|out: Seq<quic::route::CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out),
    ensures
        owes_none(b),
{
    reveal(qs_poll_cids_step);
    reveal(owes_none);
    let out = choose|out: Seq<quic::route::CidUpdate>| #[trigger] qs_poll_cids_step(a, b, out);
    lemma_polled_quiet(a.v_conn_spec(), b.v_conn_spec(), Seq::empty(), out);
    // nor does it change what a full table with a PATH_RESPONSE owed reads
    let (x, y) = (a.h3s.conn, b.h3s.conn);
    quic::api_spec::conn_vocab::trans::lemma_pn_dry_out(x);
    quic::api_spec::conn_vocab::trans::lemma_pn_dry_out(y);
    lemma_unfold_v_phase_spec(x);
    lemma_unfold_v_phase_spec(y);
    assert forall|p: quic::datagram::PathId| #[trigger] quic::conn::owed_ch(y, p) == quic::conn::owed_ch(x, p) by {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(x, p);
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(y, p);
    }
    assert(!quic::conn::conn_table_stuck(y));
    reveal(hs_numbers_left);
}

proof fn lemma_flushed_none(run: Seq<SpecServer>, units: Seq<Unit>, n: int, c: ConnId)
    requires
        flushed(run, units, n),
        run[n].slots.contains_key(c),
    ensures
        owes_none(run[n].slots[c].q),
{
    reveal(crate::flushed::swept_at);
    reveal(flushed);
    let k = choose|k: int| 0 <= k < n - 1 && #[trigger] swept_at(run, units, k, c) && run[k + 2].slots[c] == run[n].slots[c];
    let (a, b) = (run[k + 1].slots[c].q, run[k + 2].slots[c].q);
    lemma_spent_none(run[k].slots[c].q, run[k].last_now, a);
    lemma_swept_none(a, b);
}

/// A wait that ends by a timer `r` ends by all that `r` covers.
proof fn lemma_in_time(a: Ask, r: Option<u64>, t: Option<u64>)
    requires
        in_time(a, r),
        t matches Some(d) ==> r matches Some(m) && m <= d,
    ensures
        in_time(a, t),
{
}

/// Each packet not answered has the ACK timer run for it.
proof fn lemma_answers(c: SpecConn, a: Ask)
    requires
        acks_tied(c),
        forall|k: PacketKind| in_time(a, #[trigger] c.v_ack_term(k)),
    ensures
        answers(c, a),
{
    assert forall|j: int| 0 <= j < c.rx_log.len() && unanswered(c, #[trigger] c.rx_log[j]) implies a.by_time(answer_by(c, c.rx_log[j])) by {
        lemma_answer_timed(c, j);
        assert(in_time(a, c.v_ack_term(c.rx_log[j].p.kind)));
    }
}

/// An open connection has forgotten no packet that asks for an acknowledgement.
proof fn lemma_sound_acks(q: SpecQuicServer)
    requires
        slot_sound(q),
        q.v_conn_spec().v_phase_spec() is Open,
    ensures
        acks_tied(q.v_conn_spec()),
{
    reveal(slot_sound);
}

proof fn lemma_wakes(q: SpecQuicServer, r: Option<u64>, a: Ask)
    requires
        slot_sound(q),
        qs_next_timeout_kp(q, r),
        in_time(a, r),
    ensures
        wakes(q, a),
{
    reveal(wakes);
    let c = q.v_conn_spec();
    lemma_unfold_v_timers_cover(c, r);
    lemma_unfold_v_phase_spec(c);
    if c.v_phase_spec() is Open {
        lemma_in_time(a, r, c.v_idle_term());
        lemma_in_time(a, r, c.v_hs_term());
        assert forall|k: PacketKind| in_time(a, #[trigger] c.v_ack_term(k)) by {
            lemma_in_time(a, r, c.v_ack_term(k));
        }
        lemma_sound_acks(q);
        lemma_answers(c, a);
        assert forall|k: PacketKind| in_time(a, #[trigger] c.v_rs_term(k)) by {
            lemma_in_time(a, r, c.v_rs_term(k));
        }
    }
}

/// No timer due: no acknowledgement due.
proof fn lemma_acks_not_due(q: SpecQuicServer, r: Option<u64>, now: u64)
    requires
        qs_next_timeout_kp(q, r),
        later(r, now),
    ensures
        q.v_conn_spec().v_acks_later(now),
{
    let c = q.v_conn_spec();
    lemma_unfold_v_timers_cover(c, r);
    lemma_unfold_v_acks_later(c, now);
}

proof fn lemma_view_wakes(v: SpecServer, a: Ask, c: ConnId)
    requires
        timers_armed(v),
        slots_sound(v),
        sleep_ok(v, Some(a)),
        v.slots.contains_key(c),
    ensures
        wakes(v.slots[c].q, a),
        a.sleeps() ==> v.slots[c].q.v_conn_spec().v_acks_later(v.last_now),
{
    reveal(sleep_ok);
    assert(armed(v, c));
    assert(slot_sound(v.slots[c].q)) by {
        reveal(slots_sound);
    }
    lemma_wakes(v.slots[c].q, timer_of(v, c), a);
    if a.sleeps() {
        assert(at_rest(v));
        lemma_acks_not_due(v.slots[c].q, timer_of(v, c), v.last_now);
    }
}

/// E1 and E3 over the run: of every schedule whose views are the server's own.
pub proof fn theorem_settled(r: Run, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        run_fair(r),
        woven(r, run, units),
    ensures
        settled(r),
{
    reveal(settled);
    reveal(woven);
    reveal(run_fair);
    let at = choose|at: Seq<int>| #[trigger] woven_at(r, run, units, at);
    assert forall|k: int, c: ConnId|
        0 <= k < r.views.len() && #[trigger] r.views[k].slots.contains_key(c) implies owes_none(r.views[k].slots[c].q) by {
        assert(run[at[k]] == r.views[k]);
        lemma_flushed_none(run, units, at[k], c);
    }
    assert forall|k: int, c: ConnId|
        #![trigger r.ts[k], r.views[k].slots[c]]
        0 <= k < r.ts.len() && !(r.ts[k].src is Aside) && r.views[k].slots.contains_key(c) && r.ts[k].ask is Some implies {
            let (q, a) = (r.views[k].slots[c].q, r.ts[k].ask->0);
            wakes(q, a) && (a.sleeps() ==> q.v_conn_spec().v_acks_later(r.views[k].last_now))
        } by {
        assert(step_fair(r.views[k], r.nexts[k], r.ts[k], r.views[k + 1], r.nexts[k + 1]));
        assert(sleep_ok(r.views[k], r.ts[k].ask)) by {
            reveal(step_fair);
        }
        assert(view_sound(r.views[k]));
        lemma_view_wakes(r.views[k], r.ts[k].ask->0, c);
    }
}

} // verus!

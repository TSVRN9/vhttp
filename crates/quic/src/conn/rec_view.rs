//! CONN-IF (ruling QC6A2-R10): the budgeted chain's recovery (`rs`, design D18) over the view, so `ConnApi`'s
//! `conn_has_backlog` and `backlog_step`'s progress clause see the recovery backlog the pump drains (RFC 9002 §6,
//! A.7: acknowledged and lost records are processed after OnAckReceived; lazily here, one bounded step per call, rule
//! 7). The shell calls `backlog_step` while `conn_has_backlog` holds, so a recovery backlog alone keeps it called.
use super::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::ld_run::{ld_by, ld_ok, LdAct, LdCause, LdRun};
#[allow(unused_imports)]
use crate::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::recovery::{rec_has_backlog, rec_weight, stale_left};
#[cfg(verus_keep_ghost)]
use crate::{rec_link::store_link, sent_store::recs_view};

verus! {

broadcast use {crate::api_spec::ld_run::group_ld_grew, crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

/// The view's recovery has records or teardown nodes left for the pump (D18's `rec_has_backlog`); none on a
/// connection without the budgeted chain's recovery.
pub open spec fn v_rec_backlog(v: SpecConn) -> bool {
    match v.rs {
        Some(r) => rec_has_backlog(r) || rec_one_rtt_left(v.v_phase_spec() is Closed, r),
        None => false,
    }
}

/// A Closed connection's 1-RTT records wait to be moved to the teardown (`rec_one_rtt_left`).
pub open spec fn v_rec_left(v: SpecConn) -> bool {
    v.rs matches Some(r) && rec_one_rtt_left(v.v_phase_spec() is Closed, r)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-10.2
//# Once its closing or draining state ends, an endpoint SHOULD discard
//# all connection state.
/// N8 (C33): a Closed connection's 1-RTT recovery space still holds records (its store, or its live batches) that no
/// discard has moved to the teardown yet: work for the pump (`retire_rs_one_rtt_b`, one O(1) move), so a connection
/// is droppable only once its records are in the teardown and freed a node per step (rule 7).
pub open spec fn rec_one_rtt_left(closed: bool, r: crate::api_spec::conn_api::SpecRecovery) -> bool {
    &&& closed
    &&& r.space_gen[crate::api::recovery::sp(PacketKind::OneRtt)] == 0
    &&& r.space_count[crate::api::recovery::sp(PacketKind::OneRtt)] > 0
}

/// The pump's progress measure over the view (D18's `rec_measure`: records left in the backlog's batches, teardown
/// nodes); 0 without the budgeted chain's recovery.
pub open spec fn v_rec_measure(v: SpecConn) -> nat {
    match v.rs {
        Some(r) => rec_weight(r),
        None => 0,
    }
}

/// Loss recovery has a record, or a discarded space's node, still to process (`rec_has_backlog`).
pub open spec fn v_has_records(v: SpecConn) -> bool {
    v.rs matches Some(r) && rec_has_backlog(r)
}

/// `backlog_step`'s recovery half: the pump never raises its measure, and lowers it while the recovery has a backlog
/// (with `v_rx_measure` not rising, so the sum `v_rx_measure + v_rec_measure` falls: ruling CIF-R2, K = 1).
pub open spec fn conn_rec_step(old: SpecConn, new: SpecConn) -> bool {
    &&& v_rec_measure(new) <= v_rec_measure(old)
    &&& v_rec_backlog(old) ==> v_rec_measure(new) < v_rec_measure(old)
    &&& (new.rs is Some) == (old.rs is Some)
    &&& crate::api_spec::ld_run::ld_quiet(old.ld, new.ld)
    // Closed teardown: a pump leaves a Closed connection no 1-RTT records outside its teardown.
    &&& new.v_phase_spec() is Closed ==> !v_rec_left(new)
}

/// An op that does not send leaves the recovery's weight no higher (QC6CUT2-R3): batching, a pump step, a discard
/// (`api::recovery::rec_weight`), and the burst gate live (`burst_live`); it takes no packet number (RFC 9000 §12.3).
#[verifier::opaque]
pub open spec fn conn_rec_kept(old: SpecConn, new: SpecConn) -> bool {
    &&& v_rec_measure(new) <= v_rec_measure(old)
    &&& old.v_burst_live() ==> new.v_burst_live()
    &&& (new.rs is Some) == (old.rs is Some)
    // RFC 9002: loss recovery's history goes on, and no packet is sent.
    &&& crate::api_spec::ld_run::ld_quiet(old.ld, new.ld)
    // T4: nor does a space take a packet number.
    &&& new.v_tx_pns_same(old)
    // A connection that is not open does not open again, and while it closes, what says whether a space can be numbered stays.
    &&& !(old.v_phase_spec() is Open) ==> !(new.v_phase_spec() is Open) && (new.v_phase_spec() is Closing ==> old.v_phase_spec() is Closing
        && new.v_tx_frozen(old))
}

/// The recovery is where its history led, and every step of that history is one RFC 9002 allows (`api_spec::ld_run`): the
/// theorem every reachable view has by `conn_inv`.
#[verifier::opaque]
pub open spec fn conn_ld_ok(v: SpecConn) -> bool {
    let s = v.ld.now_state();
    v.rs matches Some(r) && {
        &&& ld_ok(v.ld)
        &&& s.v == r
        &&& s.next == seq![v.spaces.sent_i.next_pn, v.spaces.sent_h.next_pn, v.spaces.sent_1.next_pn]
        &&& s.la == seq![v.spaces.sent_i.largest_acked, v.spaces.sent_h.largest_acked, v.spaces.sent_1.largest_acked]
        // RFC 9002 §6.4: a space's packets are given up with its keys, and not before; none is in flight without keys.
        &&& v.live.live_i == (r.space_gen[0] == 0)
        &&& v.live.live_h == (r.space_gen[1] == 0)
        &&& !v.live.live_i ==> s.fl[0].len() == 0
        &&& !v.live.live_h ==> s.fl[1].len() == 0
        // 1-RTT packets are sent from our flight on (RFC 9001 §4.1.4), before the handshake is complete.
        &&& !v.live.complete && v.hs.hs_done is No ==> s.fl[2].len() == 0
        // RFC 9002 A.10: no loss time outlives its packet. A space has one only while its oldest packet in flight is
        // below the largest acknowledged.
        &&& forall|k: PacketKind| #[trigger] s.v.loss_time[crate::api::recovery::sp(k)] is Some ==> passed_head(s, k)
    }
}

/// The oldest packet of `k` in flight is below the largest number of the space an ACK frame named.
pub open spec fn passed_head(s: crate::api_spec::ld_run::LdState, k: PacketKind) -> bool {
    let f = s.fl[crate::api::recovery::sp(k)];
    f.len() > 0 && (s.la[crate::api::recovery::sp(k)] matches Some(l) && f[0].pn < l)
}

/// An accepted connection's loss recovery starts here: the first path, and no step yet (RFC 9002 A.4, B.3); and its clock.
pub open spec fn conn_accept_ld(r: Option<SpecConn>, path: PathId, now: u64) -> bool {
    r matches Some(c) ==> {
        &&& c.now == now
        &&& c.ld == LdRun { first: path_slot(path), steps: Seq::empty() }
        &&& c.rs == Some(crate::api::recovery::rec_init(path_slot(path)))
        // RFC 9000 §10.1: idle since then.
        &&& c.lc.idle == crate::lifecycle::IdleTimer { last: now, eliciting_since_rx: false }
    }
}

/// The op leaves loss recovery alone: it takes no step.
pub open spec fn conn_rec_same(old: SpecConn, new: SpecConn) -> bool {
    new.rs == old.rs && new.ld == old.ld
}

/// Space `k` given up if its keys were still held (`live`).
pub open spec fn ld_drops(o: LdRun, n: LdRun, k: PacketKind, live: bool) -> bool {
    if live { crate::api_spec::ld_heard::did_one(o, n, LdAct::Discard { k }) } else { n == o }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.4
//# When Initial and Handshake packet protection keys are discarded
//# (see Section 4.9 of [QUIC-TLS]), all packets that were sent with those keys
//# can no longer be acknowledged because their acknowledgments cannot be
//# processed.
/// The Initial space, then the Handshake space given up, each if its keys were still held (`li`, `lh`).
pub open spec fn ld_emptied(o: LdRun, n: LdRun, li: bool, lh: bool) -> bool {
    exists|m: LdRun| #[trigger] ld_drops(o, m, PacketKind::Initial, li) && ld_drops(m, n, PacketKind::Handshake, lh)
}

/// The call that completes the handshake gives up the Initial and the Handshake space; any other takes no step.
pub open spec fn conn_ld_completed(old: SpecConn, new: SpecConn) -> bool {
    if new.live.complete && !old.live.complete {
        ld_emptied(old.ld, new.ld, old.live.live_i, old.live.live_h)
    } else {
        conn_rec_same(old, new)
    }
}

/// `discard_closed` does so on a Closed connection, and nothing else.
pub open spec fn conn_ld_closed(old: SpecConn, new: SpecConn) -> bool {
    if old.v_phase_spec() is Closed {
        ld_emptied(old.ld, new.ld, old.live.live_i, old.live.live_h)
    } else {
        conn_rec_same(old, new)
    }
}

/// A poll's steps of loss recovery are a sender's: numbers, packets sent, room made for a probe; and last, if it sent nothing (`none`), the
/// window's use known.
pub open spec fn conn_ld_sent(old: SpecConn, new: SpecConn, none: bool) -> bool {
    &&& (new.rs is Some) == (old.rs is Some)
    &&& crate::api_spec::ld_run::ld_polled(old.ld, new.ld, old.v_peer_mad_spec(), none)
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2
//# A PTO timer expiration event does not indicate packet loss and MUST
//# NOT cause prior unacknowledged packets to be marked as lost.
/// A timeout takes the steps of A.9 and no other (`caused`): it declares lost what §6.1 does at its time, by the active
/// path's time threshold, and a PTO marks nothing. The active path has an estimator, and room where a probe is let out.
pub open spec fn conn_ld_timed(old: SpecConn, new: SpecConn) -> bool {
    &&& ld_by(old.ld, new.ld, LdCause::Timer { e: new.v_ld_env(), t: new.v_now_spec() })
    &&& new.v_phase_spec() is Open ==> new.ld.now_state().v.rtt.contains_key(new.v_ld_env().active)
    &&& new.v_phase_spec() is Open ==> let_out(new, new.v_ld_env())
    // RFC 9002 §7.7: the timer gave a new burst if it declared a loss or a PTO, and else none.
    &&& new.ld.now_state().v.burst_sent == if crate::api_spec::ld_out::ran_out(new.ld, old.ld.steps.len() as int) { 0 } else { old.ld.now_state().v.burst_sent }
}

/// If §8.1's limit lets a probe of some space out by `e`, the active path has room by its history.
#[verifier::opaque]
pub open spec fn let_out(c: SpecConn, e: crate::api::ld_timer::LdEnv) -> bool {
    (exists|i: int| 0 <= i < 3 && !#[trigger] e.blocked[i]) ==> exists|q: PathId| #[trigger] c.paths.paths.has(q) && crate::api_spec::evict::path_slot(q) == e.active
        && crate::amp::has_room(crate::api_spec::path_heard::tr(c.paths.paths, q)) && crate::api_spec::path_run::run_may(crate::api_spec::path_heard::tr(c.paths.paths, q))
}

/// The timer makes no room.
pub proof fn lemma_let_before(o: SpecConn, n: SpecConn, e: crate::api::ld_timer::LdEnv)
    requires
        forall|q: PathId| #[trigger] n.paths.paths.has(q) == o.paths.paths.has(q),
        crate::api_spec::conn_paths::conn_paths_timed(o, n),
        let_out(n, e),
    ensures
        let_out(o, e),
{
    reveal(crate::api_spec::path_heard::paths_step);
    reveal(let_out);
    if exists|i: int| 0 <= i < 3 && !#[trigger] e.blocked[i] {
        let q = choose|q: PathId| #[trigger] n.paths.paths.has(q) && crate::api_spec::evict::path_slot(q) == e.active && crate::amp::has_room(crate::api_spec::path_heard::tr(n.paths.paths, q))
            && crate::api_spec::path_run::run_may(crate::api_spec::path_heard::tr(n.paths.paths, q));
        let (x, y) = (crate::api_spec::path_heard::tr(o.paths.paths, q), crate::api_spec::path_heard::tr(n.paths.paths, q));
        assert(crate::api_spec::path_heard::tr_grew(x, y));
        assert forall|i: int| x.len() <= i < y.len() implies (#[trigger] y[i]) is Expired || y[i] is Started by {
            let w = crate::api_spec::path_heard::PathWhy::Timer(o.v_pto_spec());
            assert(crate::api_spec::path_heard::why_ok(w, crate::api_spec::path_heard::tr(n.paths.paths, q)[i], n.now, Seq::empty()));
        }
        crate::api_spec::path_run::lemma_may_before(x, y);
        crate::amp::lemma_room_still(crate::api_spec::path_heard::tr(o.paths.paths, q), crate::api_spec::path_heard::tr(n.paths.paths, q));
        assert(o.paths.paths.has(q));
    }
}

/// A backlog step declares the oldest packet waiting, by the peer's `max_ack_delay` (RFC 9002 B.4 to B.8): no step skips it.
/// With none waiting it may do nothing.
#[verifier::opaque]
pub open spec fn conn_ld_pumped(old: SpecConn, new: SpecConn) -> bool {
    ||| crate::api_spec::ld_heard::pumped(old.ld, new.ld, old.v_peer_mad_spec(), old.v_phase_spec() is Closed)
    ||| new.ld == old.ld && (old.rs matches Some(v) ==> !crate::api::recovery::rec_has_backlog(v))
}

pub(super) proof fn lemma_ld_pumped(o: Connection, c: Connection)
    requires
        crate::api_spec::ld_heard::pumped(o.rs.ld(), c.rs.ld(), o.peer_mad_spec(), o.phase_spec() is Closed),
    ensures
        conn_ld_pumped(o.view_spec(), c.view_spec()),
{
    reveal(conn_ld_pumped);
    super::bridge::lemma_bridge_peer_mad_spec();
    super::bridge::lemma_bridge_phase_spec();
}

/// With no packet waiting a step that leaves the history alone is a pump's.
pub proof fn lemma_ld_unpumped(o: SpecConn, n: SpecConn)
    requires
        n.ld == o.ld,
        o.rs matches Some(v) ==> !crate::api::recovery::rec_has_backlog(v),
    ensures
        conn_ld_pumped(o, n),
{
    reveal(conn_ld_pumped);
}

/// `conn_ld_ok` of every well-formed connection.
pub(super) proof fn lemma_conn_ld_ok(c: Connection)
    requires
        c.wf(),
    ensures
        conn_ld_ok(c.view_spec()),
{
    reveal(conn_ld_ok);
    reveal(parts::wf_pn);
    assert(c.wf_pn());
    c.rs.lemma_fl(PacketKind::Initial);
    c.rs.lemma_fl(PacketKind::Handshake);
    c.rs.lemma_fl(PacketKind::OneRtt);
    c.rs.lemma_wf();
    c.rs.lemma_ld_state();
    let (s, v) = (c.rs.ld_state(), c.view_spec());
    let (i, h, o) = (PacketKind::Initial, PacketKind::Handshake, PacketKind::OneRtt);
    assert(s.next[0] == c.rs.store(i).next_pn_spec() && s.next[1] == c.rs.store(h).next_pn_spec() && s.next[2] == c.rs.store(o).next_pn_spec());
    assert(s.la[0] == c.rs.store(i).largest_acked_spec() && s.la[1] == c.rs.store(h).largest_acked_spec() && s.la[2] == c.rs.store(o).largest_acked_spec());
    assert(s.next =~= seq![v.spaces.sent_i.next_pn, v.spaces.sent_h.next_pn, v.spaces.sent_1.next_pn]);
    assert(s.la =~= seq![v.spaces.sent_i.largest_acked, v.spaces.sent_h.largest_acked, v.spaces.sent_1.largest_acked]);
    assert forall|k: PacketKind| #[trigger] s.v.loss_time[crate::api::recovery::sp(k)] is Some implies passed_head(s, k) by {
        assert(super::timers::lt_held(c.rs.store(k)));
        c.rs.lemma_fl(k);
        c.rs.store(k).lemma_wf();
        match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
    }
}

/// `rs_left` is `conn_rec_kept` over the views. Broadcast inside conn only (the modules that ensure it), so the
/// relation stays opaque to quictls.
pub proof fn lemma_rs_kept_view(o: Connection, c: Connection)
    requires
        Connection::rs_left(o, c),
    ensures
        #[trigger] conn_rec_kept(o.view_spec(), c.view_spec()),
{
    reveal(conn_rec_kept);
    super::bridge::lemma_bridge_phase_spec();
    super::bridge::lemma_bridge_live();
    assert(o.view_spec().v_phase_spec() == o.phase_spec());
    assert(c.view_spec().v_phase_spec() == c.phase_spec());
    super::bridge::lemma_bridge_tx_pns_same();
    assert(c.view_spec().v_tx_pns_same(o.view_spec()) == c.tx_pns_same(o));
    lemma_bridge_tx_frozen();
    assert(c.view_spec().v_tx_frozen(o.view_spec()) == c.tx_frozen(o));
}

/// `v_tx_frozen` is `tx_frozen` on the view.
proof fn lemma_bridge_tx_frozen()
    ensures
        forall|cn: Connection, o: Connection| #![trigger cn.view_spec().v_tx_frozen(o.view_spec())] #![trigger cn.tx_frozen(o)] cn.view_spec().v_tx_frozen(o.view_spec()) == cn.tx_frozen(o),
{
    super::bridge::lemma_bridge_sent();
    super::bridge::lemma_bridge_tx_live();
    assert forall|cn: Connection, o: Connection| #![trigger cn.view_spec().v_tx_frozen(o.view_spec())] #![trigger cn.tx_frozen(o)] cn.view_spec().v_tx_frozen(o.view_spec()) == cn.tx_frozen(o) by {
        let (v, w) = (cn.view_spec(), o.view_spec());
        assert forall|k: PacketKind| (#[trigger] v.v_sent(k)) == cn.sent(k) && w.v_sent(k) == o.sent(k) && v.v_tx_live(k) == cn.tx_live(k)
            && w.v_tx_live(k) == o.tx_live(k) by {}
        if v.v_tx_frozen(w) {
            assert forall|k: PacketKind| (#[trigger] cn.sent(k)).largest_acked_spec() == o.sent(k).largest_acked_spec() && (o.tx_live(k)
                ==> cn.tx_live(k)) by {
                assert(v.v_sent(k) == cn.sent(k));
            }
        }
        if cn.tx_frozen(o) {
            assert forall|k: PacketKind| (#[trigger] v.v_sent(k)).largest_acked_spec() == w.v_sent(k).largest_acked_spec() && (w.v_tx_live(k)
                ==> v.v_tx_live(k)) by {
                assert(w.v_sent(k) == o.sent(k));
                assert(cn.sent(k).largest_acked_spec() == o.sent(k).largest_acked_spec());
            }
        }
    }
}

/// A view is `conn_rec_kept` of itself (the satisfiability witnesses' no-op steps).
pub proof fn lemma_rec_kept_refl(z: SpecConn)
    ensures
        conn_rec_kept(z, z),
{
    reveal(conn_rec_kept);
}

/// Views with the same recovery, the handshake's completion not undone, are `conn_rec_kept` (every op of the satisfiability trace but the send and the pump).
pub proof fn lemma_rec_kept_same(a: SpecConn, b: SpecConn)
    requires
        a.rs == b.rs,
        a.live.complete ==> b.live.complete,
        a.ld == b.ld,
        b.v_phase_spec() is Open ==> a.v_phase_spec() is Open,
        b.v_tx_pns_same(a),
        !(a.v_phase_spec() is Open) ==> !(b.v_phase_spec() is Open) && (b.v_phase_spec() is Closing ==> a.v_phase_spec() is Closing && b.v_tx_frozen(a)),
    ensures
        conn_rec_kept(a, b),
{
    reveal(conn_rec_kept);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_live(a, PacketKind::OneRtt);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_live(b, PacketKind::OneRtt);
    if a.v_burst_live() && b.v_phase_spec() is Open && a.rs is Some {
        crate::api::recovery::lemma_burst_full(a.rs->0, a.live.complete);
    }
}

impl Connection {
    /// QC-6b: every space's packet numbers (`sent`) as in `o`: each store's next and largest acknowledged.
    pub(super) open(super) spec fn pns_kept(c: Connection, o: Connection) -> bool {
        forall|k: PacketKind| #[trigger] c.rs.store(k).next_pn_spec() == o.rs.store(k).next_pn_spec()
            && c.rs.store(k).largest_acked_spec() == o.rs.store(k).largest_acked_spec()
    }

    /// `pns_kept` composes.
    pub(super) proof fn lemma_pns_trans(a: Connection, b: Connection, c: Connection)
        requires
            Connection::pns_kept(b, a),
            Connection::pns_kept(c, b),
        ensures
            Connection::pns_kept(c, a),
    {
    }

    /// `pns_kept` is every space's `sent` as in `o`.
    pub(super) proof fn lemma_pns_sent(c: Connection, o: Connection)
        requires
            Connection::pns_kept(c, o),
        ensures
            forall|k: PacketKind| #[trigger] c.sent(k) == o.sent(k),
    {
        reveal(Connection::sent);
        assert forall|k: PacketKind| #[trigger] c.sent(k) == o.sent(k) by {
            match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        }
    }

    /// What an op that does not send leaves of the budgeted chain's recovery (QC6CUT2-R3): its presence, and its
    /// weight no higher, and the burst gate live. `conn_rec_kept` over the views.
    pub open(super) spec fn rs_left(o: Connection, c: Connection) -> bool {
        Connection::rs_base(o, c) && Connection::shut_keeps(o, c)
    }

    /// A connection that is not open does not open again, and while it closes, a space that was in use stays so and hears of no larger
    /// acknowledged number (`v_tx_frozen`): so one that could be numbered no more (RFC 9000 §12.3) stays so.
    pub open(super) spec fn shut_keeps(o: Connection, c: Connection) -> bool {
        !(o.phase_spec() is Open) ==> !(c.phase_spec() is Open) && (c.phase_spec() is Closing ==> o.phase_spec() is Closing && c.tx_frozen(o))
    }

    /// ... and what an op leaves of the recovery, whatever it does to the spaces (a discard's part of `rs_left`).
    pub open(super) spec fn rs_base(o: Connection, c: Connection) -> bool {
        &&& c.rec_w() <= o.rec_w()
        // Closed teardown: of an ended connection with no 1-RTT record outside its teardown, none comes back.
        &&& !(o.phase_spec() is Open) && !crate::conn::rec_view::rec_one_rtt_left(true, o.rs.view())
            ==> !crate::conn::rec_view::rec_one_rtt_left(true, c.rs.view()) && !(c.phase_spec() is Open)
        &&& Connection::burst_kept(o, c)
        // RFC 9002: loss recovery's history goes on, and no packet is sent.
        &&& crate::api_spec::ld_run::ld_quiet(o.rs.ld(), c.rs.ld())
        &&& c.tx_pns_same(o)
    }

    /// No space in use came or went since `o`, and none heard of a larger acknowledged number (`v_tx_frozen`).
    pub open(super) spec fn tx_frozen(&self, o: Connection) -> bool {
        forall|k: PacketKind| (#[trigger] self.sent(k)).largest_acked_spec() == o.sent(k).largest_acked_spec() && (o.tx_live(k) ==> self.tx_live(k))
    }

    /// `rs_left`, and no packet logged as processed: every op but `on_datagram`, whose log is written last.
    pub open(super) spec fn rs_kept(o: Connection, c: Connection) -> bool {
        Connection::rs_left(o, c) && c.rx_log == o.rx_log
    }

    /// The burst gate is live on an Open connection (RFC 9002 §7.7, `burst_ok`): while the limit leaves no room for a
    /// packet, a timed record is in flight, so an ACK or a timer that opens a new allowance is still to come. A connection that
    /// is not Open sends nothing the limit gates.
    pub open spec fn burst_live(&self) -> bool {
        self.phase_spec() is Open ==> crate::api::recovery::burst_ok_opt(self.rs_view(), self.live(PacketKind::OneRtt))
    }

    /// An op leaves the burst gate live.
    pub open(super) spec fn burst_kept(o: Connection, c: Connection) -> bool {
        o.burst_live() ==> c.burst_live()
    }

    /// `rs_kept`'s weight half: what a frame of a packet in progress leaves. Its ACK may take the last record out of flight
    /// with the burst spent; the packet's own allowance (`after_frames_b`) then opens the gate, or the connection closes.
    pub open(super) spec fn rw_kept(o: Connection, c: Connection) -> bool {
        &&& c.rec_w() <= o.rec_w()
        &&& crate::api_spec::ld_run::ld_quiet(o.rs.ld(), c.rs.ld())
        &&& c.tx_pns_same(o)
    }

    /// `rec_measure_spec`, readable in conn.
    pub open(super) spec fn rec_w(&self) -> nat {
        rec_weight(self.rs.view())
    }

    /// `v_rec_backlog` of the view, for specs outside conn (quictls's `has_backlog_spec`).
    pub closed spec fn rec_backlog_spec(&self) -> bool {
        self.rec_pump_spec() || self.rec_left_spec()
    }

    /// The recovery pump's own work (D18's `rec_has_backlog`).
    pub closed spec fn rec_pump_spec(&self) -> bool {
        rec_has_backlog(self.rs.view())
    }

    /// N8: a Closed connection's 1-RTT records not yet moved to the teardown (`rec_one_rtt_left`).
    pub open(super) spec fn rec_left_spec(&self) -> bool {
        rec_one_rtt_left(self.phase_spec() is Closed, self.rs.view())
    }

    /// `v_rec_measure` of the view, for specs outside conn (quictls's `backlog_measure`).
    pub closed spec fn rec_measure_spec(&self) -> nat {
        rec_weight(self.rs.view())
    }

    /// Both are the view's (`v_rec_backlog`, `v_rec_measure`).
    pub proof fn lemma_rec_view(&self)
        ensures
            v_rec_backlog(self.view_spec()) == self.rec_backlog_spec(),
            v_rec_measure(self.view_spec()) == self.rec_measure_spec(),
    {
        super::bridge::lemma_bridge_phase_spec();
        assert(self.view_spec().v_phase_spec() == self.phase_spec());
    }

    /// `v_has_records` of the view.
    pub proof fn lemma_has_records_view(&self)
        ensures
            v_has_records(self.view_spec()) == self.rec_pump_spec(),
    {
    }

    /// `rec_pump_spec`, O(1).
    pub fn has_rec_pump(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == self.rec_pump_spec(),
    {
        proof {
            reveal(parts::wf_pn);
        }
        self.rs.has_backlog_core()
    }

    /// D18: the recovery pump has work (`rec_backlog_spec`, O(1)).
    pub fn has_rec_backlog(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == self.rec_backlog_spec(),
    {
        proof {
            reveal(parts::wf_pn);
            reveal(parts::wf_parts);
            reveal(Connection::phase_spec);
        }
        let closed = matches!(self.lc.phase(), Phase::Closed);
        let r = &self.rs;
        r.has_backlog_core() || (closed && r.space_live(PacketKind::OneRtt) && r.space_count_core(PacketKind::OneRtt) > 0)
    }

    /// The pump's progress over the views (`conn_rec_step`): the weight no higher, and lower while there is a backlog.
    pub(super) proof fn lemma_rec_step_w(o: Connection, c: Connection)
        requires
            crate::api_spec::ld_run::ld_quiet(o.rs.ld(), c.rs.ld()),
            c.rec_w() <= o.rec_w(),
            o.rec_backlog_spec() ==> c.rec_w() < o.rec_w(),
            !c.rec_left_spec(),
        ensures
            conn_rec_step(o.view_spec(), c.view_spec()),
            c.rec_measure_spec() <= o.rec_measure_spec(),
            o.rec_backlog_spec() ==> c.rec_measure_spec() < o.rec_measure_spec(),
    {
        o.lemma_rec_view();
        c.lemma_rec_view();
        c.lemma_rec_parts();
        super::bridge::lemma_bridge_phase_spec();
    }

    /// `rs_kept` composes.
    pub proof fn lemma_rs_kept_trans(a: Connection, b: Connection, c: Connection)
        requires
            Connection::rs_kept(a, b),
            Connection::rs_kept(b, c),
        ensures
            Connection::rs_kept(a, c),
    {
    }

    /// `rs_kept` is reflexive.
    pub proof fn lemma_rs_kept_refl(a: Connection)
        ensures
            Connection::rs_left(a, a),
            Connection::rs_kept(a, a),
    {
    }

    /// The recovery's backlog and weight depend on `rs` alone.
    pub(super) proof fn lemma_rec_same(a: Connection, b: Connection)
        requires
            a.rs == b.rs,
            a.phase_spec() == b.phase_spec(),
        ensures
            a.rec_backlog_spec() == b.rec_backlog_spec(),
            a.rec_w() == b.rec_w(),
    {
    }

    /// The recovery's work, by part: the pump's and a Closed connection's 1-RTT records left (N8).
    pub(super) proof fn lemma_rec_parts(&self)
        ensures
            self.rec_backlog_spec() == (self.rec_pump_spec() || self.rec_left_spec()),
            self.rec_pump_spec() == rec_has_backlog(self.rs.view()),
            self.rec_left_spec() == rec_one_rtt_left(self.phase_spec() is Closed, self.rs.view()),
    {
    }

    /// `rec_backlog_spec` is `rec_has_backlog` of the recovery's view.
    pub(super) proof fn lemma_rec_backlog_rs(&self)
        ensures
            self.rec_pump_spec() == rec_has_backlog(self.rs.view()),
    {
    }
}

} // verus!

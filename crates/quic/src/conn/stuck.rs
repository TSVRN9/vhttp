//! The table of packets sent is full and a PATH_RESPONSE or HANDSHAKE_DONE is owed (ruled 2026-12-28). A response may take
//! the records kept for probes, but not the last one: with all `MAX_RECORDS` in flight none is free, and no packet of it goes until the
//! client acknowledges one. RFC 9000 §8.2.2 lets only congestion control delay it, so the glue ends the connection instead
//! (`table_stuck`). Recovery's queue is empty then, so every record is of a packet in flight.
use super::*;
use crate::api::recovery::MAX_RECORDS;
#[cfg(verus_keep_ghost)]
use crate::recovery::spaces::rec_exact;
#[cfg(verus_keep_ghost)]
use crate::api::recovery::rec_has_backlog;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_api::SpecRecovery;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use crate::api_spec::ld_fate::lemma_sents_grow;
#[cfg(verus_keep_ghost)]
use crate::api_spec::ld_run::{dry_act, ld_dry, ld_ok, ld_step, sents, LdRun, LdStep};

verus! {

/// Every record of the table is of a packet in flight.
pub open spec fn full_now(v: SpecRecovery) -> bool {
    v.records_total >= MAX_RECORDS && !rec_has_backlog(v)
}

/// The table of the view `v` is `full_now`.
pub open spec fn view_full(v: SpecConn) -> bool {
    v.rs matches Some(r) && full_now(r)
}

/// A poll's numbering and timer steps, with no packet sent among them, leave the table as it was.
proof fn lemma_unsent_upto(o: LdRun, n: LdRun, i: int)
    requires
        ld_ok(n),
        n.grew(o),
        forall|j: int| o.steps.len() <= j < n.steps.len() ==> dry_act((#[trigger] n.steps[j]).act),
        sents(n.steps) == sents(o.steps),
        o.steps.len() <= i <= n.steps.len(),
    ensures
        n.at(i).v.records_total == o.now_state().v.records_total,
        n.at(i).v.backlog == o.now_state().v.backlog,
        n.at(i).v.teardown == o.now_state().v.teardown,
    decreases i,
{
    reveal(LdRun::grew);
    let k = o.steps.len() as int;
    assert(n.steps.take(k) =~= o.steps);
    if i == k {
        assert(n.at(i) == o.now_state()) by {
            if i > 0 {
                assert(n.steps.take(k)[i - 1] == o.steps[i - 1]);
            }
        }
    } else {
        lemma_unsent_upto(o, n, i - 1);
        let st = n.steps[i - 1];
        assert(dry_act(st.act) && ld_step(n.at(i - 1), st.act, st.to) && n.at(i) == st.to) by {
            reveal(ld_ok);
            assert(ld_step(n.at(i - 1), n.steps[i - 1].act, n.steps[i - 1].to));
        }
        if st.act is Sent {
            reveal(sents);
            assert(n.steps.take(i).drop_last() =~= n.steps.take(i - 1));
            assert(sents(n.steps.take(i)).len() == sents(n.steps.take(i - 1)).len() + 1);
            lemma_sents_grow(n.steps, k, i - 1);
            lemma_sents_grow(n.steps, i, n.steps.len() as int);
            assert(n.steps.take(n.steps.len() as int) =~= n.steps);
        }
    }
}

/// A poll's numbering and timer steps take no acknowledgement.
proof fn lemma_dry_la(o: LdRun, n: LdRun, i: int)
    requires
        ld_ok(n),
        ld_dry(o, n),
        o.steps.len() <= i <= n.steps.len(),
    ensures
        n.at(i).la == o.now_state().la,
    decreases i,
{
    reveal(LdRun::grew);
    reveal(ld_dry);
    let k = o.steps.len() as int;
    assert(n.steps.take(k) =~= o.steps);
    if i == k {
        if i > 0 {
            assert(n.steps.take(k)[i - 1] == o.steps[i - 1]);
        }
    } else {
        lemma_dry_la(o, n, i - 1);
        let st = n.steps[i - 1];
        assert(dry_act(st.act) && ld_step(n.at(i - 1), st.act, st.to) && n.at(i) == st.to) by {
            reveal(ld_ok);
            assert(ld_step(n.at(i - 1), n.steps[i - 1].act, n.steps[i - 1].to));
        }
    }
}

impl Connection {
    /// A poll that took no packet number leaves a connection as out of them as it was: it hears of no acknowledgement either.
    pub(super) proof fn lemma_unsent_numbers(m: Connection, n: Connection, c: Connection)
        requires
            m.wf(),
            n.wf(),
            Connection::tx_frame(Connection { now: n.now, polled: Ghost(Seq::empty()), ..m }, n),
            n.tx_pns_same(m),
            Connection::marked(n, c),
        ensures
            c.pn_out() == m.pn_out(),
    {
        reveal(Connection::tx_frame);
        reveal(parts::wf_pn);
        reveal(Connection::sent);
        m.rs.lemma_ld_state();
        n.rs.lemma_ld_state();
        m.rs.lemma_wf();
        n.rs.lemma_wf();
        let (a, b) = (m.rs.ld(), n.rs.ld());
        assert(a.steps.len() <= b.steps.len()) by {
            reveal(LdRun::grew);
            reveal(ld_dry);
        }
        lemma_dry_la(a, b, b.steps.len() as int);
        assert forall|k: PacketKind| #![trigger c.tx_live(k)] #![trigger m.tx_live(k)] c.tx_live(k) == m.tx_live(k) && c.sent(k) == m.sent(k) by {
            assert(n.sent(k).next_pn_spec() == m.sent(k).next_pn_spec());
            assert(n.rs.store(k).largest_acked_spec() == m.rs.store(k).largest_acked_spec());
        }
        Connection::lemma_pn_out_same(m, c);
    }

    /// The steps before a poll's run leave an open connection as out of numbers, or its 1-RTT space opened and out of them.
    pub(super) proof fn lemma_freed_numbers(o: Connection, m: Connection)
        requires
            Connection::freed_frame(o, m),
            o.pn_out(),
        ensures
            m.pn_out(),
    {
        Connection::lemma_pns_sent(m, o);
        reveal(Connection::pn_out);
        let k = choose|k: PacketKind| #[trigger] o.tx_live(k) && o.pn_spent(k);
        assert(m.tx_live(k) && m.pn_spent(k));
    }

    /// A connection closing with no close sent has one to send where the path takes it and a number is left (`close_out`), so a poll that sent
    /// none found no room: the path's history, and so its budget, is as it was.
    pub(super) proof fn lemma_unsent_closing(o: Connection, c: Connection, now: u64, r: Option<OutDatagram>)
        requires
            o.wf(),
            c.wf(),
            Connection::poll_transmit_ensures(o, c, now, r),
            r is None ==> c.view_spec().paths.paths.active_spec() == o.view_spec().paths.paths.active_spec(),
            r is None ==> crate::api_spec::conn_paths::conn_paths_sent(o.view_spec(), c.view_spec(), None),
            r is None && !(o.phase_spec() is Open) ==> c.pn_out() == o.pn_out(),
        ensures
            r is None && o.view_spec().v_phase_spec() is Closing && o.view_spec().v_closes() == 0 && !(c.view_spec().v_phase_spec() is Closed)
                && !o.view_spec().v_pn_out() ==> o.view_spec().v_budget_at(o.view_spec().paths.paths.active_spec()) < CLOSE_DATAGRAM_MAX,
    {
        super::bridge::lemma_bridge_phase_spec();
        super::bridge::lemma_bridge_closes();
        super::bridge::lemma_bridge_budget_at();
        super::bridge::lemma_bridge_pn_out();
        assert(o.view_spec().paths.paths == o.paths && c.view_spec().paths.paths == c.paths) by {
            lemma_bridge_stuck(o);
            lemma_bridge_stuck(c);
        }
        if r is None && o.view_spec().v_phase_spec() is Closing && o.view_spec().v_closes() == 0 && !(c.view_spec().v_phase_spec() is Closed)
            && !o.view_spec().v_pn_out() {
            assert(o.phase_spec() is Closing && !(c.phase_spec() is Draining));
            assert(c.phase_spec() is Closing);
            assert(c.closes() == 0 && c.close_out());
            assert(c.budget_at(c.paths.active_spec()) < CLOSE_DATAGRAM_MAX);
            assert(o.paths.wf() && c.paths.wf()) by {
                reveal(parts::wf_parts);
                reveal(parts::wf_pn);
            }
            o.paths.lemma_wf();
            c.paths.lemma_wf();
            reveal(crate::api_spec::path_heard::paths_sent);
            assert(crate::api_spec::path_heard::tr_same(o.paths, c.paths));
            o.paths.lemma_budget_same(c.paths, o.paths.active_spec());
        }
    }

    /// A poll that sent nothing fills no table (apart for the rlimit).
    #[verifier::spinoff_prover]
    pub(super) proof fn lemma_unsent_stuck(o: Connection, c: Connection, now: u64, r: Option<OutDatagram>)
        requires
            o.wf(),
            c.wf(),
            Connection::poll_transmit_ensures(o, c, now, r),
            crate::api_spec::echoes::echoes_out(o.view_spec(), c.view_spec(), match r { Some(d) => Some(d@), None => None }),
            r is None && c.view_spec().v_phase_spec() is Open ==> o.view_spec().v_phase_spec() is Open && (view_full(c.view_spec()) ==> view_full(o.view_spec())
                && (super::done_owed(c.view_spec()) ==> super::done_owed(o.view_spec()))),
        ensures
            r is None && super::conn_table_stuck(c.view_spec()) ==> super::conn_table_stuck(o.view_spec()),
    {
        if r is None && super::conn_table_stuck(c.view_spec()) {
            if !super::done_owed(c.view_spec()) {
                let p = choose|p: PathId| #[trigger] super::owed_ch(c.view_spec(), p) > 0;
                assert(super::owed_ch(o.view_spec(), p) > 0) by { reveal(crate::api_spec::echoes::echoes_out); }
            }
            Connection::lemma_counted(o);
            assert(super::conn_table_stuck(o.view_spec()));
        }
    }

    /// A send leaves the active path.
    pub(super) proof fn lemma_active_kept(m: Connection, n: Connection, c: Connection)
        requires
            Connection::tx_frame(Connection { now: n.now, polled: Ghost(Seq::empty()), ..m }, n),
            Connection::marked(n, c),
        ensures
            c.paths.active_spec() == m.paths.active_spec(),
    {
        reveal(Connection::tx_frame);
    }

    /// A poll that sent nothing on an open connection fills no table: a free round takes a record away, and only a packet sent
    /// adds one.
    pub(super) proof fn lemma_unsent_full(o: Connection, m: Connection, n: Connection, c: Connection, now: u64)
        requires
            o.wf(),
            m.wf(),
            n.wf(),
            m.rs.view().records_total >= MAX_RECORDS ==> m.rs == o.rs && (m.hs_done is Pending ==> o.hs_done is Pending) && m.complete
                == o.complete,
            n.phase_spec() is Open ==> super::dues_sent(m.dues(), n.dues(), None),
            !(o.phase_spec() is Open) ==> m == o,
            Connection::tx_frame(Connection { now: n.now, polled: Ghost(Seq::empty()), ..m }, n),
            Connection::sent_counted(m, n, None),
            Connection::marked(n, c),
            n.phase_spec() is Open ==> m.phase_spec() is Open,
            c.phase_spec() is Open,
            // nothing went: no path's history or budget moved
            m.paths == o.paths,
            crate::api_spec::path_heard::paths_sent(m.paths, n.paths, None, now),
            !o.pn_out(),
        ensures
            o.view_spec().v_phase_spec() is Open,
            view_full(c.view_spec()) ==> view_full(o.view_spec()) && (done_owed(c.view_spec()) ==> done_owed(o.view_spec())),
    {
        super::bridge::lemma_bridge_pn_out();
        super::lemma_dues_none_done(m.dues(), n.dues());
        reveal(crate::api_spec::path_heard::paths_sent);
        reveal(parts::wf_parts);
        assert(o.paths.wf() && c.paths.wf()) by {
            reveal(parts::wf_pn);
        }
        o.paths.lemma_wf();
        c.paths.lemma_wf();
        reveal(Connection::tx_frame);
        o.paths.lemma_budget_same(c.paths, o.paths.active_spec());
        lemma_bridge_stuck(o);
        lemma_bridge_stuck(c);
        reveal(Connection::phase_spec);
        reveal(parts::wf_pn);
        super::bridge::lemma_bridge_phase_spec();
        reveal(ld_dry);
        reveal(LdRun::grew);
        m.rs.lemma_wf();
        n.rs.lemma_wf();
        m.rs.lemma_ld_state();
        n.rs.lemma_ld_state();
        assert(c.rs.view().records_total == n.rs.view().records_total && c.rs.view().backlog == n.rs.view().backlog
            && c.rs.view().teardown == n.rs.view().teardown);
        let (a, b) = (m.rs.ld(), n.rs.ld());
        assert(sents(b.steps) == sents(a.steps));
        assert(a.steps.len() <= b.steps.len());
        lemma_unsent_upto(a, b, b.steps.len() as int);
    }
}

/// Recovery's records are those of loss recovery's history, counted exactly (`rec_exact`).
pub open spec fn table_counted(v: SpecConn) -> bool {
    v.rs matches Some(r) && rec_exact(r) && r == v.ld.now_state().v
}

/// The handshake is complete and HANDSHAKE_DONE is owed: no record carries it and none was acknowledged (`held`). And the active path
/// may be sent a close: where §8.1 lets less go (`CLOSE_DATAGRAM_MAX`), no full datagram may go either, so HANDSHAKE_DONE is not due
/// there, and the close that would end the connection for it could not be sent at once. Nor could it with no packet number left: there
/// the poll closes the connection without one (RFC 9000 §12.3).
pub open spec fn done_owed(v: SpecConn) -> bool {
    v.hs.hs_done is Pending && v.live.complete && v.paths.paths.budget_spec(v.paths.paths.active_spec()) >= CLOSE_DATAGRAM_MAX
        && !v.v_pn_out()
}

/// Open, every record of a packet in flight, and HANDSHAKE_DONE owed or a PATH_RESPONSE queued on a path.
pub open spec fn conn_table_stuck(v: SpecConn) -> bool {
    &&& v.v_phase_spec() is Open
    &&& table_counted(v)
    &&& view_full(v)
    &&& done_owed(v) || exists|p: PathId| #[trigger] owed_ch(v, p) > 0
}

impl Connection {
    /// A well-formed connection counts its table.
    pub(super) proof fn lemma_counted(cn: Connection)
        requires
            cn.wf(),
        ensures
            table_counted(cn.view_spec()),
    {
        reveal(parts::wf_pn);
        reveal(parts::wf_parts);
        lemma_bridge_stuck(cn);
        cn.rs.lemma_wf();
        cn.rs.lemma_ld_state();
    }

    /// Whether the connection is `conn_table_stuck`: `MAX_PATHS` paths are looked at, no more.
    pub(super) fn table_stuck_b(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == conn_table_stuck(self.view_spec()),
    {
        proof {
            reveal(parts::wf_pn);
            reveal(parts::wf_parts);
            reveal(Connection::phase_spec);
            lemma_bridge_stuck(*self);
            Connection::lemma_counted(*self);
            self.paths.lemma_wf();
            super::bridge::lemma_bridge_pn_out();
            if self.nums_left() {
                self.lemma_numbers_in();
            }
            reveal(Connection::pn_out);
        }
        if !matches!(self.lc.phase(), Phase::Open) || !self.rs.table_full_core() || self.rs.has_backlog_core() {
            return false;
        }
        if matches!(self.hs_done, HsDone::Pending) && self.complete && self.paths.budget(self.paths.active()) >= CLOSE_DATAGRAM_MAX
            && self.pns_left() {
            return true;
        }
        let n = self.paths.len();
        let mut i: usize = 0;
        while i < n
            invariant
                self.wf(),
                self.paths.wf(),
                self.phase_spec() is Open,
                self.rs.view().records_total >= MAX_RECORDS,
                !rec_has_backlog(self.rs.view()),
                table_counted(self.view_spec()),
                n == self.paths.ids().len(),
                i <= n,
                forall|j: int| 0 <= j < i ==> self.paths.path(#[trigger] self.paths.ids()[j]).responses.len() == 0,
            decreases n - i,
        {
            let q = self.paths.id_at(i);
            assert(self.paths.has(q)) by {
                assert(self.paths.ids()[i as int] == q);
            }
            if self.paths.has_response(q) {
                proof {
                    lemma_bridge_stuck(*self);
                    assert(owed_ch(self.view_spec(), q) > 0);
                }
                return true;
            }
            i += 1;
        }
        assert forall|p: PathId| #[trigger] owed_ch(self.view_spec(), p) == 0 by {
            lemma_bridge_stuck(*self);
            if self.paths.has(p) {
                let j = choose|j: int| 0 <= j < self.paths.ids().len() && self.paths.ids()[j] == p;
                assert(self.paths.ids()[j] == p);
            }
        }
        false
    }
}

/// What `conn_table_stuck` reads of the view. (Not in conn/bridge.rs, which tools/sc_conn_view.py writes.)
proof fn lemma_bridge_stuck(cn: Connection)
    ensures
        cn.view_spec().v_phase_spec() == cn.phase_spec(),
        cn.view_spec().rs == Some(cn.rs.view()),
        cn.view_spec().ld == cn.rs.ld(),
        cn.view_spec().paths.paths == cn.paths,
        cn.view_spec().hs.hs_done == cn.hs_done,
        cn.view_spec().live.complete == cn.complete,
        forall|q: PathId| #[trigger] cn.view_spec().v_has_path(q) == cn.paths.has(q),
{
    super::bridge::lemma_bridge_phase_spec();
    assert forall|q: PathId| #[trigger] cn.view_spec().v_has_path(q) == cn.paths.has(q) by {
        crate::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(cn.view_spec(), q);
    }
}

} // verus!

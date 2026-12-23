//! H34F-R15 (rule 7): `wf_ev`, the event queue's match with the streams' pending events and its `EV_CAP` bound, across
//! each op that moves the streams or the queue. One lemma per streams relation, each from `ev_moved`.
use super::*;

verus! {

impl Connection {
    /// An op's streams and queue (QS-4's `conn_peer_step_by` over the fields): the queue grows by appending what the
    /// streams' step pushed; no streams created; the peer's transport parameters kept.
    pub open(super) spec fn ev_moved(o: Connection, c: Connection, fin: Option<u64>, rst: Option<u64>) -> bool {
        let n = ev_pushed(o.events@, c.events@);
        &&& ev_appended(o.events@, c.events@)
        &&& c.peer_tp == o.peer_tp
        &&& match o.streams {
            Some(s0) => match c.streams {
                Some(s1) => peer_step_by(s0, s1, n, fin, rst),
                None => exists|s1: Streams| s1.wf() && #[trigger] peer_step_by(s0, s1, n, fin, rst),
            },
            None => c.streams is None && n.len() == 0,
        }
    }

    /// The buried streams are kept, or come of `o`'s streams and already fit beside the queue (`bury_streams`).
    pub open(super) spec fn dead_kept(o: Connection, c: Connection) -> bool {
        c.dead == o.dead || (o.streams is Some || o.dead is Some) && parts::dead_ev_ok(c.dead, c.events@)
    }

    pub(super) proof fn lemma_ev_moved(o: Connection, c: Connection, fin: Option<u64>, rst: Option<u64>)
        requires
            o.wf_ev(),
            o.wf_streams(),
            c.streams matches Some(s1) ==> s1.wf(),
            Connection::ev_moved(o, c, fin, rst),
            Connection::dead_kept(o, c),
        ensures
            c.wf_ev(),
    {
        reveal(parts::wf_ev);
        reveal(parts::wf_streams);
        let q0 = event_views(o.events@);
        let q1 = event_views(c.events@);
        let n = ev_pushed(o.events@, c.events@);
        assert(q1 == q0 + n);
        assert(q1.len() == c.events@.len());
        if let Some(s0) = o.streams {
            let s1 = match c.streams {
                Some(s1) => s1,
                None => choose|s1: Streams| s1.wf() && #[trigger] peer_step_by(s0, s1, n, fin, rst),
            };
            lemma_ev_match_step(s0, s1, q0, n, fin, rst);
            lemma_ev_bound(s1, q1);
            lemma_ev_cap();
            lemma_ev_bytes_match(s1, q1);
        } else {
            assert(n.len() == 0);
            assert(q1.len() == q0.len());
            assert(q1 =~= q0);
        }
    }

    /// The transmit chain (`streams_tx`).
    pub(super) proof fn lemma_ev_tx(o: Connection, c: Connection)
        requires
            o.wf_ev(),
            o.wf_streams(),
            c.streams matches Some(s1) ==> s1.wf(),
            Connection::streams_tx(o, c),
            c.peer_tp == o.peer_tp,
            Connection::dead_kept(o, c),
        ensures
            c.wf_ev(),
    {
        let e = o.events@;
        assert(ev_pushed(e, e) =~= Seq::<SpecStreamEvent>::empty());
        assert(event_views(e) + ev_pushed(e, e) =~= event_views(e));
        Connection::lemma_ev_plain(o, c);
    }

    /// A `streams_quiet` op with the queue kept.
    pub(super) proof fn lemma_ev_quiet(o: Connection, c: Connection)
        requires
            o.wf_ev(),
            o.wf_streams(),
            c.streams matches Some(s1) ==> s1.wf(),
            Connection::streams_quiet(o, c),
            c.events@ == o.events@,
            c.peer_tp == o.peer_tp,
            Connection::dead_kept(o, c),
        ensures
            c.wf_ev(),
    {
        reveal(parts::wf_streams);
        let e = o.events@;
        assert(ev_pushed(e, e) =~= Seq::<SpecStreamEvent>::empty());
        assert(event_views(e) + ev_pushed(e, e) =~= event_views(e));
        if let Some(s0) = o.streams {
            let s1 = c.streams->0;
            if s1 == s0 {
                lemma_peer_step_refl(s0, ev_pushed(e, e));
            } else {
                lemma_peer_quiet(s0, s1);
            }
        }
        Connection::lemma_ev_plain(o, c);
    }

    /// `stream_stop_sending` (`streams_stopped`, the queue kept).
    pub(super) proof fn lemma_ev_stopped(o: Connection, c: Connection, id: u64)
        requires
            o.wf_ev(),
            o.wf_streams(),
            c.streams matches Some(s1) ==> s1.wf(),
            Connection::streams_stopped(o, c, id),
            c.events@ == o.events@,
            c.peer_tp == o.peer_tp,
            Connection::dead_kept(o, c),
        ensures
            c.wf_ev(),
    {
        reveal(parts::wf_streams);
        let e = o.events@;
        assert(ev_pushed(e, e) =~= Seq::<SpecStreamEvent>::empty());
        assert(event_views(e) + ev_pushed(e, e) =~= event_views(e));
        if let Some(s0) = o.streams {
            lemma_peer_stopped(s0, c.streams->0, id);
        }
        Connection::lemma_ev_plain(o, c);
    }

    /// A `streams_app` op with the queue kept.
    pub(super) proof fn lemma_ev_app(o: Connection, c: Connection, fin: Option<u64>, rst: Option<u64>, w: Option<(u64, Seq<u8>)>)
        requires
            o.wf_ev(),
            o.wf_streams(),
            c.streams matches Some(s1) ==> s1.wf(),
            Connection::streams_app(o, c, fin, rst, w),
            c.events@ == o.events@,
            c.peer_tp == o.peer_tp,
            Connection::dead_kept(o, c),
        ensures
            c.wf_ev(),
    {
        reveal(parts::wf_streams);
        let e = o.events@;
        assert(ev_pushed(e, e) =~= Seq::<SpecStreamEvent>::empty());
        assert(event_views(e) + ev_pushed(e, e) =~= event_views(e));
        if let Some(s0) = o.streams {
            let s1 = c.streams->0;
            if s1 == s0 {
                lemma_peer_step_refl(s0, ev_pushed(e, e));
                lemma_peer_step_by(s0, s0, ev_pushed(e, e), fin, rst);
            } else {
                lemma_peer_app(s0, s1, fin, rst, w);
            }
        }
        Connection::lemma_ev_moved(o, c, fin, rst);
    }

    /// `stream_release` (`streams_released`, the queue kept).
    pub(super) proof fn lemma_ev_released(o: Connection, c: Connection, id: u64)
        requires
            o.wf_ev(),
            Connection::streams_released(o, c, id),
            c.events@ == o.events@,
            c.peer_tp == o.peer_tp,
            Connection::dead_kept(o, c),
        ensures
            c.wf_ev(),
    {
        reveal(parts::wf_ev);
        if let Some(s0) = o.streams {
            lemma_ev_match_release(s0, c.streams->0, event_views(o.events@), id);
        }
    }

    /// A plain step's `ev_moved` (no FIN, no reset of the op's own).
    pub(super) proof fn lemma_ev_plain(o: Connection, c: Connection)
        requires
            o.wf_ev(),
            o.wf_streams(),
            c.streams matches Some(s1) ==> s1.wf(),
            c.peer_tp == o.peer_tp,
            match o.streams {
                Some(s0) => ev_appended(o.events@, c.events@) && match c.streams {
                    Some(s1) => peer_step(s0, s1, ev_pushed(o.events@, c.events@)),
                    None => exists|s1: Streams| s1.wf() && #[trigger] peer_step(s0, s1, ev_pushed(o.events@, c.events@)),
                },
                None => c.streams is None && (c.events@ == o.events@ || (ev_appended(o.events@, c.events@)
                    && ev_pushed(o.events@, c.events@).len() == 0)),
            },
            Connection::dead_kept(o, c),
        ensures
            c.wf_ev(),
    {
        let n = ev_pushed(o.events@, c.events@);
        if c.events@ == o.events@ {
            let e = o.events@;
            assert(ev_pushed(e, e) =~= Seq::<SpecStreamEvent>::empty());
            assert(event_views(e) + ev_pushed(e, e) =~= event_views(e));
        }
        if let Some(s0) = o.streams {
            if let Some(s1) = c.streams {
                lemma_peer_step_by(s0, s1, n, None, None);
            } else {
                let s1 = choose|s1: Streams| s1.wf() && #[trigger] peer_step(s0, s1, n);
                lemma_peer_step_by(s0, s1, n, None, None);
                assert(s1.wf() && peer_step_by(s0, s1, n, None, None));
            }
        }
        Connection::lemma_ev_moved(o, c, None, None);
    }

    /// `on_peer_params`: fresh streams, nothing queued (no events before the peer's parameters).
    pub(super) proof fn lemma_ev_fresh(o: Connection, c: Connection)
        requires
            o.wf_ev(),
            o.peer_tp is None,
            c.peer_tp is Some,
            c.events@ == o.events@,
            c.streams matches Some(s) ==> s.wf() && (forall|x: u64| #[trigger] s.rx_trace(x) == Seq::<SpecRecvIn>::empty())
                && (forall|x: u64| !#[trigger] s.send_reset(x)),
            Connection::dead_kept(o, c),
        ensures
            c.wf_ev(),
    {
        reveal(parts::wf_ev);
        assert(o.events@.len() == 0);
        assert(event_views(c.events@) =~= Seq::<SpecStreamEvent>::empty());
        if let Some(s) = c.streams {
            lemma_ev_match_fresh(s);
        }
    }

    /// H34F-R15: `poll_stream_events`' streams: none stay none, else a `poll_steps` over the events handed over.
    pub open(super) spec fn streams_polled(o: Connection, c: Connection) -> bool {
        match (o.streams, c.streams) {
            (None, None) => true,
            (Some(s0), Some(s1)) => poll_steps(s0, s1, event_views(o.events@)),
            _ => false,
        }
    }

    /// `streams_polled` over the view.
    pub(super) proof fn lemma_conn_polled(o: Connection, c: Connection)
        requires
            Connection::streams_polled(o, c),
        ensures
            conn_poll_step(o.view_spec(), c.view_spec()),
    {
    }

    /// `poll_stream_events`' body keeps `wf`: the streams took every queued event (`poll_steps`), so none is pending
    /// and the queue, now empty, matches; the measures do not rise.
    pub(super) proof fn lemma_poll_wf(o: Connection, c: Connection)
        requires
            o.wf(),
            c == (Connection { streams: c.streams, events: c.events, ..o }),
            c.events@.len() == 0,
            Connection::streams_polled(o, c),
            c.streams matches Some(s1) ==> s1.wf(),
        ensures
            c.wf(),
            c.rx_measure() <= o.rx_measure(),
    {
        reveal(parts::wf_streams);
        reveal(parts::wf_parts);
        reveal(parts::wf_ev);
        assert(o.wf_ev());
        assert(o.wf_streams());
        if let Some(s0) = o.streams {
            let s1 = c.streams->0;
            lemma_poll_steps_all(s0, s1, event_views(o.events@));
            assert(event_views(c.events@) =~= Seq::<SpecStreamEvent>::empty());
        }
        lemma_ev_cap();
        assert(event_views(c.events@) =~= Seq::<SpecStreamEvent>::empty());
        assert(c.wf_ev());
        Connection::lemma_streams_conn(o, c);
        assert(c.wf_parts());
        assert(c.wf_streams());
    }

    /// No streams, nothing queued (`accept`).
    pub(super) proof fn lemma_ev_empty(c: Connection)
        requires
            c.streams is None,
            c.dead is None,
            c.events@.len() == 0,
        ensures
            c.wf_ev(),
    {
        reveal(parts::wf_ev);
        assert(event_views(c.events@) =~= Seq::<SpecStreamEvent>::empty());
    }

    /// `cid_updates`' bound, for its reservation (`CID_UPDATES_CAP`), and each payload's.
    pub(super) proof fn lemma_cid_upd_len(&self)
        requires
            self.wf_parts(),
            self.wf_cidq(),
        ensures
            self.cid_updates@.len() <= CID_UPDATES_CAP,
            cid_payloads_ok(self.cid_updates@),
    {
        reveal(parts::wf_parts); reveal(parts::wf_cidq);
        self.local_cids.lemma_wf();
    }

    /// T7: the queue's length, for its reservation (`EV_CAP`), and its payloads' bytes.
    pub(super) proof fn lemma_ev_bytes(&self)
        requires
            self.wf_ev(),
        ensures
            self.events@.len() <= EV_CAP,
            ev_bytes(self.events@) <= EV_DATA_CAP as nat,
    {
        reveal(parts::wf_ev);
    }

    /// The queue's bound, for its reservation (`EV_CAP`).
    pub(super) proof fn lemma_ev_len(&self)
        requires
            self.wf_ev(),
        ensures
            self.events@.len() <= EV_CAP,
    {
        reveal(parts::wf_ev);
    }
}

} // verus!

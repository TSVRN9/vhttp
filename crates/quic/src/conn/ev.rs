//! H34F-R15 (rule 7): `wf_ev`, the event queue's match with the streams' pending events and its `EV_CAP` bound, across
//! each op that moves the streams or the queue. One lemma per streams relation, each from `ev_moved`.
use super::*;
#[cfg(verus_keep_ghost)]
use crate::rfc_conn::log_frames;
#[cfg(verus_keep_ghost)]
use crate::api_spec::grants::{lemma_high_all, lemma_high_cat, lemma_on_cat, on_stream, rfc_high};
#[cfg(verus_keep_ghost)]
use crate::api_spec::sent_log::{acks_known, pns_once, resets_exact, resets_ok, sent_within};

verus! {

impl Connection {
    /// `wf_ends` over an op that sends nothing and forgets no byte sent.
    pub(super) proof fn lemma_ends_moved(o: Connection, c: Connection)
        requires
            o.wf_ev(),
            c.peer_tp == o.peer_tp,
            c.out_log@ == o.out_log@,
            o.streams is Some && c.streams is Some ==> ends_up(o.streams->0, c.streams->0),
            o.streams is None ==> c.streams is None,
        ensures
            parts::wf_ends(c.streams, c.out_log@, c.peer_tp is None),
    {
        reveal(parts::wf_ends);
        reveal(parts::wf_ev);
        if c.streams is Some || c.peer_tp is None {
            assert forall|id: u64| #[trigger] rfc_high(log_frames(c.out_log@), id) <= sent_on(c.streams, id) by {
                assert(rfc_high(log_frames(o.out_log@), id) <= sent_on(o.streams, id));
                if let Some(s0) = o.streams {
                    assert(s0.ends_spec().contains_key(id) ==> c.streams->0.ends_spec().contains_key(id));
                }
            }
            assert forall|id: u64| #[trigger] on_stream(log_frames(c.out_log@), id) implies sent_known(c.streams, id) by {
                assert(sent_known(o.streams, id));
                assert(o.streams->0.ends_spec().contains_key(id));
            }
        }
    }

    /// An op that sends nothing: the streams' sent bytes, the log and the frames polled as they were.
    pub open(super) spec fn nothing_sent(o: Connection, c: Connection) -> bool {
        &&& c.out_log@ == o.out_log@
        &&& c.polled@ == o.polled@
        &&& c.owe@ == o.owe@
        &&& c.peer_tp == o.peer_tp
        &&& o.streams is None ==> c.streams is None
        &&& c.streams matches Some(s1) ==> ends_same(o.streams->0, s1) && forall|x: u64| #[trigger] o.streams->0.send_reset(x)
            ==> s1.send_reset(x)
    }

    /// `wf_sent` over such an op.
    pub(super) proof fn lemma_sent_moved(o: Connection, c: Connection)
        requires
            o.wf_ev(),
            Connection::nothing_sent(o, c),
        ensures
            parts::wf_sent(c.streams, c.out_log@, c.polled@, c.owe@, c.peer_tp is None),
    {
        reveal(parts::wf_sent);
        reveal(parts::wf_ev);
        reveal(resets_of);
        if let Some(s1) = c.streams {
            let s0 = o.streams->0;
            let fs = log_frames(o.out_log@);
            assert forall|j: u64| #[trigger] sent_up_to(s1, j) <= rfc_high(fs, j) || data_to(c.owe@, j, sent_up_to(s1, j)) by {
                assert(s1.ends_spec().contains_key(j) ==> sent_up_to(s1, j) <= sent_up_to(s0, j));
                assert(s0.ends_spec().contains_key(j) ==> s1.ends_spec().contains_key(j));
                assert(sent_up_to(s1, j) == sent_up_to(s0, j));
            }
        }
    }

    /// `wf_sent` once `fresh`, what a stream poll returned, is owed to the next datagram.
    pub(super) proof fn lemma_sent_polled(o: Connection, c: Connection, fresh: Seq<SpecFrame>)
        requires
            o.wf_ev(),
            c.wf_evs(),
            c.out_log@ == o.out_log@,
            c.peer_tp == o.peer_tp,
            c.polled@ == o.polled@ + fresh,
            c.owe@ == o.owe@ + fresh,
            match (o.streams, c.streams) {
                (Some(s0), Some(s1)) => {
                    &&& tx_gained(s0, s1, fresh)
                    &&& forall|x: u64| #[trigger] s1.send_reset(x) == s0.send_reset(x)
                    &&& forall|x: u64| #[trigger] s0.reset_code(x) is Some ==> s1.reset_code(x) == s0.reset_code(x)
                },
                (None, None) => true,
                _ => false,
            },
        ensures
            c.wf_ev(),
    {
        reveal(parts::wf_sent);
        reveal(resets_of);
        assert forall|i: int| 0 <= i < c.owe@.len() implies c.polled@.contains(#[trigger] c.owe@[i]) by {
            if i < o.owe@.len() {
                assert(c.owe@[i] == o.owe@[i]);
                let q = choose|q: int| 0 <= q < o.polled@.len() && o.polled@[q] == o.owe@[i];
                assert(c.polled@[q] == o.owe@[i]);
            } else {
                assert(c.polled@[o.polled@.len() + (i - o.owe@.len())] == c.owe@[i]);
            }
        }
        if let Some(s1) = c.streams {
            let s0 = o.streams->0;
            let fs = log_frames(o.out_log@);
            assert forall|j: u64| #[trigger] sent_up_to(s1, j) <= rfc_high(fs, j) || data_to(c.owe@, j, sent_up_to(s1, j)) by {
                let (m0, m1) = (sent_up_to(s0, j), sent_up_to(s1, j));
                if m1 <= m0 {
                    if data_to(o.owe@, j, m0) {
                        assert(data_to(o.owe@, j, m1));
                        lemma_data_to_cat(o.owe@, fresh, j, m1);
                    }
                } else {
                    lemma_data_to_cat(o.owe@, fresh, j, m1);
                }
            }
        }
    }

    /// Nothing polled, nothing owed.
    pub(super) proof fn lemma_owe_none(&self)
        requires
            self.wf(),
            self.polled@.len() == 0,
        ensures
            self.owe@.len() == 0,
    {
        reveal(parts::wf_sent);
        assert(self.wf_ev());
        if self.owe@.len() > 0 {
            assert(self.polled@.contains(self.owe@[0]));
        }
    }

    /// `conn_inv`'s facts of the log: `wf_pn`, `wf_ends` and `wf_sent`, with `Streams::lemma_send_limits`.
    pub(super) proof fn lemma_sent_log(&self)
        requires
            self.wf(),
        ensures
            pns_once(self.view_spec()),
            sent_within(self.view_spec()),
            resets_exact(self.view_spec()),
            acks_known(self.view_spec()),
            !self.rx_open@ ==> crate::rfc_acks::conn_got_in(self.view_spec()),
    {
        reveal(acks_known);
        super::bridge::lemma_bridge_recv();
        reveal(Connection::recv);
        reveal(parts::wf_acks);
        assert(self.wf_acks());
        reveal(resets_exact);
        reveal(parts::wf_sent);
        reveal(pns_once);
        reveal(sent_within);
        reveal(parts::wf_pn);
        reveal(parts::wf_ends);
        reveal(parts::wf_streams);
        assert(self.wf_pn() && self.wf_ev() && self.wf_streams());
        let log = self.out_log@;
        assert forall|k: PacketKind, i: int, j: int|
            #![trigger log_pns(log, k)[i], log_pns(log, k)[j]]
            0 <= i < j < log_pns(log, k).len() implies log_pns(log, k)[i] < log_pns(log, k)[j] by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        if let Some(s) = self.streams {
            let fs = log_frames(log);
            s.lemma_send_limits();
            assert forall|id: u64| #[trigger] rfc_high(fs, id) > 0 implies s.ends_spec().contains_key(id) && rfc_high(fs, id)
                <= s.ends_spec()[id] by {
                assert(rfc_high(fs, id) <= sent_on(self.streams, id));
            }
            lemma_high_all(fs, s.ends_spec());
            assert forall|id: u64| #[trigger] on_stream(fs, id) implies s.ends_spec().contains_key(id) && rfc_high(fs, id)
                <= s.ends_spec()[id] by {
                assert(sent_known(self.streams, id));
                assert(rfc_high(fs, id) <= sent_on(self.streams, id));
            }
        }
    }

    /// `wf_ends` over a datagram logged within the limits.
    pub(super) proof fn lemma_ends_sent(o: Connection, c: Connection, d: SpecOutDatagram)
        requires
            o.wf_ev(),
            o.wf_streams(),
            c.streams == o.streams,
            c.peer_tp == o.peer_tp,
            c.out_log@ == o.out_log@.push(d),
            within_limits(o.streams, d.packets),
            o.owe@.len() == 0 || o.placed(d),
            c.owe@.len() == 0,
        ensures
            parts::wf_ends(c.streams, c.out_log@, c.peer_tp is None),
            parts::wf_sent(c.streams, c.out_log@, c.polled@, c.owe@, c.peer_tp is None),
    {
        assert(o.streams matches Some(s) ==> s.wf()) by {
            reveal(parts::wf_streams);
        }
        lemma_sent_push(o.streams, o.out_log@, d, o.polled@, o.owe@, c.polled@, c.owe@, o.peer_tp is None);
        reveal(parts::wf_ends);
        reveal(parts::wf_streams);
        assert(c.out_log@.drop_last() =~= o.out_log@);
        if c.streams is Some || c.peer_tp is None {
            assert forall|id: u64| #[trigger] rfc_high(log_frames(c.out_log@), id) <= sent_on(c.streams, id) by {
                assert(rfc_high(log_frames(o.out_log@), id) <= sent_on(o.streams, id));
                lemma_within_high(o.streams, d.packets, id);
                lemma_high_cat(log_frames(o.out_log@), packets_frames(d.packets), id);
            }
            assert forall|id: u64| #[trigger] on_stream(log_frames(c.out_log@), id) implies sent_known(c.streams, id) by {
                lemma_on_cat(log_frames(o.out_log@), packets_frames(d.packets), id);
                if on_stream(log_frames(o.out_log@), id) {
                    assert(sent_known(o.streams, id));
                } else {
                    lemma_within_known(o.streams, d.packets, id);
                }
            }
        }
    }

    /// An op's streams and queue (QS-4's `conn_peer_step_by` over the fields): the queue grows by appending what the
    /// streams' step pushed; no streams created; the peer's transport parameters kept.
    pub open(super) spec fn ev_moved(o: Connection, c: Connection, fin: Option<u64>, rst: Option<u64>) -> bool {
        let n = ev_pushed(o.events@, c.events@);
        &&& ev_appended(o.events@, c.events@)
        &&& c.peer_tp == o.peer_tp
        &&& c.out_log@ == o.out_log@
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
            c.wf_evs(),
            Connection::nothing_sent(o, c) ==> c.wf_ev(),
    {
        if Connection::nothing_sent(o, c) {
            Connection::lemma_sent_moved(o, c);
        }
        reveal(parts::wf_ev);
        reveal(parts::wf_streams);
        reveal(peer_step_by);
        Connection::lemma_ends_moved(o, c);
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
            c.out_log@ == o.out_log@,
            Connection::dead_kept(o, c),
        ensures
            c.wf_evs(),
            Connection::nothing_sent(o, c) ==> c.wf_ev(),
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
            c.out_log@ == o.out_log@,
            Connection::dead_kept(o, c),
        ensures
            c.wf_evs(),
            Connection::nothing_sent(o, c) ==> c.wf_ev(),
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

    /// A `streams_app` op with the queue kept.
    pub(super) proof fn lemma_ev_app(o: Connection, c: Connection, fin: Option<u64>, rst: Option<u64>, w: Option<(u64, Seq<u8>)>)
        requires
            o.wf_ev(),
            o.wf_streams(),
            c.streams matches Some(s1) ==> s1.wf(),
            Connection::streams_app(o, c, fin, rst, w),
            c.events@ == o.events@,
            c.peer_tp == o.peer_tp,
            c.out_log@ == o.out_log@,
            Connection::dead_kept(o, c),
        ensures
            c.wf_evs(),
            Connection::nothing_sent(o, c) ==> c.wf_ev(),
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
            c.out_log@ == o.out_log@,
            Connection::dead_kept(o, c),
        ensures
            c.wf_evs(),
            Connection::nothing_sent(o, c) ==> c.wf_ev(),
    {
        if Connection::nothing_sent(o, c) {
            Connection::lemma_sent_moved(o, c);
        }
        reveal(parts::wf_ev);
        Connection::lemma_ends_moved(o, c);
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
            c.out_log@ == o.out_log@,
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
            c.wf_evs(),
            Connection::nothing_sent(o, c) ==> c.wf_ev(),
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
            c.out_log@ == o.out_log@,
            c.events@ == o.events@,
            c.streams matches Some(s) ==> s.ends_spec() == Map::<u64, nat>::empty(),
            c.streams matches Some(s) ==> s.wf() && (forall|x: u64| #[trigger] s.rx_trace(x) == Seq::<SpecRecvIn>::empty())
                && (forall|x: u64| !#[trigger] s.send_reset(x)),
            Connection::dead_kept(o, c),
            c.polled@ == o.polled@,
            c.owe@ == o.owe@,
        ensures
            c.wf_ev(),
    {
        reveal(parts::wf_ev);
        reveal(parts::wf_ends);
        reveal(parts::wf_sent);
        reveal(resets_of);
        assert forall|id: u64| #[trigger] rfc_high(log_frames(c.out_log@), id) <= sent_on(c.streams, id) by {
            assert(rfc_high(log_frames(o.out_log@), id) <= sent_on(o.streams, id));
        }
        assert forall|id: u64| #[trigger] on_stream(log_frames(c.out_log@), id) implies sent_known(c.streams, id) by {
            assert(sent_known(o.streams, id));
        }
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
        Connection::lemma_ends_moved(o, c);
        Connection::lemma_sent_moved(o, c);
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
            c.out_log@.len() == 0,
            c.owe@.len() == 0,
        ensures
            c.wf_ev(),
    {
        reveal(parts::wf_sent);
        reveal(resets_of);
        reveal(parts::wf_ev);
        reveal(parts::wf_ends);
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

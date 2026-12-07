//! QS-4 (ruling L-H3S-R3): the connection's half of h3's stream-count fact (ruling G1), over `Connection` and over its
//! view `SpecConn`, for the glue (H3-4) to discharge `H3Api::on_stream_data`'s requires without a runtime check.
//!
//! - (a) `lemma_peer_open_le_limit`: per peer stream type, the streams open (and the room the peer has under the
//!   MAX_STREAMS we sent) number at most our `initial_max_streams_*`, at most `MAX_LOCAL_STREAMS`, which is h3's
//!   `H3_MAX_PEER_STREAMS` (RFC 9000 §4.6; RFC 9114 §6.2).
//! - (b) `conn_peer_step`, the history form: an op appends events to `events`, each stream's receive history grows by
//!   exactly its events among them, and a removed stream's receiving part is terminal, so it left the open set only
//!   after its terminal event (FIN data or Reset, RFC 9000 §3.2) was appended. Every appended receive event names a
//!   stream under the peer limit at the op's start.
//!
//! The glue's pigeonhole, per op, from its start state `s0`, per type b:
//! - a stream h3 starts tracking is in `s0.peer_room(b)` (`push_ok`; its history was empty, so it was not removed);
//! - |`s0.peer_room(b)`| <= `MAX_LOCAL_STREAMS` = `H3_MAX_PEER_STREAMS`;
//! - every stream h3 already tracks must also be in `s0.peer_room(b)`, i.e. not transport-removed. For a
//!   unidirectional stream this follows from (b): its removal follows its terminal event, which h3 untracks on. For a
//!   bidirectional (request) stream it does NOT follow from (b) alone: h3 keeps a request until its own send side
//!   closes, after the receive side's terminal event, and the transport may remove the stream once both parts are
//!   terminal. The missing clause (QS-4-report.md, open): a stream is removed only after its sending part ended
//!   through an h3-visible cause (h3's own FIN or reset, or a StopSending event appended to `events` first).
//!
//! A close moves the streams to `dead` (RFC 9000 §10: the connection's streams end with it): the open set empties with
//! no terminal events, the events already appended stay in `events`, and no event is appended after (`conn_peer_step`'s
//! `None` arms). Ops on `Connection` state `conn_peer_step` once their owners add it (QS-4-report.md, proposals).
use super::*;
#[allow(unused_imports)]
use crate::api_spec::conn_view::SpecConn;

verus! {

/// Freshly opened streams (`Streams::new`): no receive history, nothing removed.
pub open spec fn streams_fresh(s: Streams) -> bool {
    &&& s.wf()
    &&& forall|x: u64| #[trigger] s.rx_spec(x).events.len() == 0 && !s.is_removed(x)
}

/// What `ConnApi::wf` gives of the view's streams (proposed `conn_inv` conjunct, QC-9): `Connection::wf`'s
/// `wf_streams`.
pub open spec fn conn_peer_inv(v: SpecConn) -> bool {
    v.streams.streams matches Some(s) ==> s.wf()
}

/// The view's open peer streams of type `b` (none once the connection has left Open).
pub open spec fn v_peer_open(v: SpecConn, b: bool) -> Set<u64> {
    match v.streams.streams {
        Some(s) => s.peer_open(b),
        None => Set::empty(),
    }
}

/// The view's room for peer streams of type `b`: open, or still openable under the MAX_STREAMS we sent.
pub open spec fn v_peer_room(v: SpecConn, b: bool) -> Set<u64> {
    match v.streams.streams {
        Some(s) => s.peer_room(b),
        None => Set::empty(),
    }
}

/// QS-4's relation for one connection op from `old` to `new` (every op but `poll_stream_events`, whose own relation
/// moves `events` out with the streams unchanged): `events` grows by appending, and the streams take a `peer_step`
/// with what was appended. Streams first created (`on_peer_params`) start fresh with nothing appended; streams closed
/// (moved to `dead`) took a step to some state first; with no streams nothing is appended.
pub open spec fn conn_peer_step(old: SpecConn, new: SpecConn) -> bool {
    let n = ev_pushed(old.streams.events, new.streams.events);
    &&& ev_appended(old.streams.events, new.streams.events)
    &&& match old.streams.streams {
        Some(s0) => match new.streams.streams {
            Some(s1) => peer_step(s0, s1, n),
            None => exists|s1: Streams| s1.wf() && #[trigger] peer_step(s0, s1, n),
        },
        None => match new.streams.streams {
            Some(s1) => exists|s: Streams|
                streams_fresh(s) && peer_limits_kept(s, s1) && #[trigger] peer_step(s, s1, n),
            None => n.len() == 0,
        },
    }
}

/// The peer limits as in `old` while the streams exist (every op but `poll_transmit`'s MAX_STREAMS commit).
pub open spec fn conn_limits_kept(old: SpecConn, new: SpecConn) -> bool {
    old.streams.streams matches Some(s0) && new.streams.streams matches Some(s1) ==> peer_limits_kept(s0, s1)
}

/// (a) over the view: per type, open <= room <= our `initial_max_streams_*` <= `MAX_LOCAL_STREAMS` =
/// `H3_MAX_PEER_STREAMS` (RFC 9000 §4.6, RFC 9114 §6.2).
pub proof fn lemma_v_peer_open_le_limit(v: SpecConn)
    requires
        conn_peer_inv(v),
    ensures
        forall|b: bool|
            {
                &&& #[trigger] v_peer_room(v, b).len() <= MAX_LOCAL_STREAMS
                &&& v_peer_open(v, b).subset_of(v_peer_room(v, b))
                &&& v_peer_open(v, b).len() <= v_peer_room(v, b).len()
            },
        MAX_LOCAL_STREAMS == h3::limits::H3_MAX_PEER_STREAMS,
{
    crate::h3_server_compose::lemma_h3_peer_streams();
    assert forall|b: bool|
        {
            &&& #[trigger] v_peer_room(v, b).len() <= MAX_LOCAL_STREAMS
            &&& v_peer_open(v, b).subset_of(v_peer_room(v, b))
            &&& v_peer_open(v, b).len() <= v_peer_room(v, b).len()
        } by {
        if let Some(s) = v.streams.streams {
            s.lemma_peer_room();
            assert(s.peer_room(b).len() <= s.init_max_streams(b));
        } else {
            assert(v_peer_open(v, b) =~= Set::<u64>::empty());
            assert(v_peer_room(v, b) =~= Set::<u64>::empty());
        }
    }
}

/// Two ops in a row are one. The peer limits are kept across the first while it has streams, and across the
/// second when the first created them; streams never come back after a close (RFC 9000 §10).
pub proof fn lemma_conn_peer_step_trans(a: SpecConn, b: SpecConn, c: SpecConn)
    requires
        conn_peer_step(a, b),
        conn_peer_step(b, c),
        conn_limits_kept(a, b),
        a.streams.streams is None ==> conn_limits_kept(b, c),
        a.streams.streams is Some && b.streams.streams is None ==> c.streams.streams is None,
    ensures
        conn_peer_step(a, c),
{
    let ea = a.streams.events;
    let eb = b.streams.events;
    let ec = c.streams.events;
    let n1 = ev_pushed(ea, eb);
    let n2 = ev_pushed(eb, ec);
    assert(event_views(ea).len() == ea.len());
    assert(event_views(eb).len() == eb.len());
    assert(event_views(ec) =~= event_views(ea) + (n1 + n2));
    assert(ev_pushed(ea, ec) =~= n1 + n2);
    assert(ev_appended(ea, ec));
    if b.streams.streams is Some {
        let s1 = b.streams.streams->0;
        // The step into `b`, from `a`'s streams or from fresh ones.
        let s0 = if a.streams.streams is Some {
            a.streams.streams->0
        } else {
            choose|s: Streams| streams_fresh(s) && peer_limits_kept(s, s1) && #[trigger] peer_step(s, s1, n1)
        };
        assert(peer_step(s0, s1, n1) && peer_limits_kept(s0, s1));
        if c.streams.streams is Some {
            let s2 = c.streams.streams->0;
            lemma_peer_step_trans(s0, s1, s2, n1, n2);
            if a.streams.streams is None {
                assert(streams_fresh(s0) && peer_limits_kept(s0, s2) && peer_step(s0, s2, n1 + n2));
            }
        } else {
            let s2 = choose|s2: Streams| s2.wf() && #[trigger] peer_step(s1, s2, n2);
            lemma_peer_step_trans(s0, s1, s2, n1, n2);
            if a.streams.streams is Some {
                assert(s2.wf() && peer_step(s0, s2, n1 + n2));
            }
        }
    } else {
        if a.streams.streams is Some {
            let s0 = a.streams.streams->0;
            assert(n2.len() == 0);
            assert(n1 + n2 =~= n1);
            let s1 = choose|s1: Streams| s1.wf() && #[trigger] peer_step(s0, s1, n1);
            assert(s1.wf() && peer_step(s0, s1, n1 + n2));
        } else {
            assert(n1.len() == 0);
            assert(n1 + n2 =~= n2);
            if c.streams.streams is Some {
                let s2 = c.streams.streams->0;
                let s = choose|s: Streams| streams_fresh(s) && peer_limits_kept(s, s2) && #[trigger] peer_step(s, s2, n2);
                assert(streams_fresh(s) && peer_limits_kept(s, s2) && peer_step(s, s2, n1 + n2));
            } else {
                assert(n2.len() == 0);
            }
        }
    }
}

/// `on_peer_params`' streams, fresh, with nothing appended: the `None` to `Some` arm.
pub proof fn lemma_conn_peer_step_open(old: SpecConn, new: SpecConn)
    requires
        old.streams.streams is None,
        new.streams.streams matches Some(s1) && streams_fresh(s1),
        new.streams.events == old.streams.events,
    ensures
        conn_peer_step(old, new),
{
    let s1 = new.streams.streams->0;
    let e = old.streams.events;
    assert(ev_pushed(e, e) =~= Seq::<SpecStreamEvent>::empty());
    assert(event_views(e) + ev_pushed(e, e) =~= event_views(e));
    assert forall|x: u64| #[trigger] s1.rx_spec(x).events == s1.rx_spec(x).events by {}
    lemma_peer_step_quiet(s1, s1, ev_pushed(e, e));
    assert(streams_fresh(s1) && peer_limits_kept(s1, s1) && peer_step(s1, s1, ev_pushed(e, e)));
}

impl Connection {
    /// The connection's streams while Open (moved to `dead` by a close).
    pub closed spec fn streams_view(&self) -> Option<Streams> {
        self.streams
    }

    /// (a) at the connection: per peer stream type, the open streams, and the room under the MAX_STREAMS we sent,
    /// number at most our `initial_max_streams_*`, at most `MAX_LOCAL_STREAMS` = h3's `H3_MAX_PEER_STREAMS`
    /// (RFC 9000 §4.6; RFC 9114 §6.2, §7.2.4.2).
    pub proof fn lemma_peer_open_le_limit(&self)
        requires
            self.wf(),
        ensures
            self.streams_view() matches Some(s) ==> s.wf() && forall|b: bool|
                {
                    &&& #[trigger] s.peer_room(b).len() <= s.init_max_streams(b)
                    &&& s.init_max_streams(b) <= MAX_LOCAL_STREAMS
                    &&& s.peer_open(b).subset_of(s.peer_room(b))
                    &&& s.peer_open(b).len() <= s.peer_room(b).len()
                },
            MAX_LOCAL_STREAMS == h3::limits::H3_MAX_PEER_STREAMS,
    {
        reveal(parts::wf_streams);
        crate::h3_server_compose::lemma_h3_peer_streams();
        if let Some(s) = self.streams {
            assert(self.wf_streams());
            s.lemma_peer_room();
        }
    }
}

} // verus!

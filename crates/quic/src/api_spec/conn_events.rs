//! H34F-R14, from the client's side (practice H34F-R12): `ConnApi`'s `on_datagram` relation alone, with no `Connection`
//! in sight, bounds what the call adds to the events the connection holds for h3: at most the packets' load
//! (`plains_load`). A STREAM frame delivers at most its own data length (`Deliver { max: data.len() }`); buffered bytes
//! beyond it wait for `backlog_step`'s `deliver_some` (D13, `B_PUMP` per call).
use vstd::prelude::*;

use super::conn_step::*;
use super::conn_view::*;
#[allow(unused_imports)]
use super::conn_vocab::*;
use super::conn_vocab::unfold::lemma_unfold_v_events_spec;
use crate::crypto_count::plains_load;
use crate::datagram::{PathId, SpecPlain};
use crate::recv_stream::event_views;
use crate::streams::{ev_pushed, h3s_events_load, lemma_events_load_cat};

verus! {

/// `on_datagram` adds exactly its appended events' load to the held events' load, and that is at most the packets'.
pub proof fn lemma_events_on_datagram(
    old: SpecConn,
    new: SpecConn,
    path: PathId,
    datagram_len: usize,
    packets: Seq<SpecPlain>,
    error: Option<(u64, SpecPlain)>,
    now: u64,
    rand: Seq<u8>,
)
    requires
        conn_step_on_datagram(old, new, path, datagram_len, packets, error, now, rand),
    ensures
        h3s_events_load(event_views(new.v_events_spec())) == h3s_events_load(event_views(old.v_events_spec()))
            + h3s_events_load(ev_pushed(old.streams.events, new.streams.events)),
        h3s_events_load(event_views(new.v_events_spec())) <= h3s_events_load(event_views(old.v_events_spec()))
            + plains_load(packets),
{
    lemma_unfold_v_events_spec(old);
    lemma_unfold_v_events_spec(new);
    lemma_events_load_cat(event_views(old.streams.events), ev_pushed(old.streams.events, new.streams.events));
}

/// A further pass pushes no more than its packets carry.
pub proof fn lemma_events_on_pass(
    old: SpecConn,
    new: SpecConn,
    path: PathId,
    datagram_len: usize,
    packets: Seq<SpecPlain>,
    error: Option<(u64, SpecPlain)>,
    now: u64,
    rand: Seq<u8>,
    first: bool,
)
    requires
        conn_step_pass(old, new, path, datagram_len, packets, error, now, rand, first),
    ensures
        h3s_events_load(event_views(new.v_events_spec())) == h3s_events_load(event_views(old.v_events_spec()))
            + h3s_events_load(ev_pushed(old.streams.events, new.streams.events)),
        h3s_events_load(event_views(new.v_events_spec())) <= h3s_events_load(event_views(old.v_events_spec()))
            + plains_load(packets),
{
    lemma_unfold_v_events_spec(old);
    lemma_unfold_v_events_spec(new);
    lemma_events_load_cat(event_views(old.streams.events), ev_pushed(old.streams.events, new.streams.events));
}

} // verus!

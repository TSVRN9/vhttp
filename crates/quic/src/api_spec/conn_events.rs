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
use crate::streams::{ev_pushed, h3s_events_load, h3s_events_weight, lemma_events_load_cat, lemma_events_weight, EV_WEIGHT};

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
        h3s_events_weight(event_views(new.v_events_spec())) <= h3s_events_weight(event_views(old.v_events_spec()))
            + EV_WEIGHT as nat * plains_load(packets),
{
    lemma_unfold_v_events_spec(old);
    lemma_unfold_v_events_spec(new);
    let e = ev_pushed(old.streams.events, new.streams.events);
    lemma_events_load_cat(event_views(old.streams.events), e);
    lemma_events_weight(event_views(old.streams.events), e);
    assert(EV_WEIGHT as nat * h3s_events_load(e) <= EV_WEIGHT as nat * plains_load(packets)) by (nonlinear_arith)
        requires
            h3s_events_load(e) <= plains_load(packets),
    ;
}

} // verus!

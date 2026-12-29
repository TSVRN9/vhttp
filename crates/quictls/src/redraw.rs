//! A connection short of an ID waits for one (RFC 9000 §5.1.1) only after its draw was refused: the redraw is armed, or what
//! the last call that issued was given to draw from repeated (`v_short_refused`). Read off the step relations.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::cids::lemma_pump_cids;
use quic::api_spec::conn_paths::{v_short_refused, v_wants_id};
use quic::api_spec::conn_step::conn_step_on_timeout;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec;
use quic::api_spec::h3s_compose::{h3s_conn_only, h3s_step_on_timeout, h3s_step_pump};
use quic::api_spec::h3s_view::SpecH3Server;
use quic::h3s_event::AppEvent;

verus! {

/// Open and short of an ID with no redraw armed: `rand` was drawn from and repeated.
pub open spec fn asked(v: SpecConn, rand: Seq<u8>) -> bool {
    v.v_phase_spec() is Open && v.redraw_at == u64::MAX ==> v_short_refused(v, rand)
}

/// The timer path: `on_timeout` of the connection draws, and h3's pump moves nothing of it.
pub proof fn lemma_timeout_asked(o: SpecH3Server, n: SpecH3Server, now: u64, rand: Seq<u8>, ev: Seq<AppEvent>)
    requires
        h3s_step_on_timeout(o, n, now, rand, Seq::empty(), ev),
    ensures
        asked(n.conn, rand),
{
    reveal(h3s_step_on_timeout);
    reveal(h3s_step_pump);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(o.conn, m.conn, now, rand) && h3s_conn_only(o, m) && h3s_step_pump(m, n, Seq::empty(), ev);
    lemma_pump_cids(m, n, Seq::empty(), ev);
    lemma_unfold_v_phase_spec(m.conn);
    lemma_unfold_v_phase_spec(n.conn);
}

} // verus!

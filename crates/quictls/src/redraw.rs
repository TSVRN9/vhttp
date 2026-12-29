//! RFC 9000 §5.1.1: after `on_timeout` a connection is short of a connection ID with no redraw armed only if a draw it
//! was given to draw from repeated. Every other call keeps it so (`quic::api_spec::conn_paths::v_armed_kept`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::cids::lemma_pump_cids;
use quic::api_spec::conn_paths::{v_armed, v_short_refused, v_wants_id};
use quic::api_spec::conn_step::conn_step_on_timeout;
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec;
use quic::api_spec::h3s_compose::{h3s_conn_only, h3s_step_on_timeout, h3s_step_pump};
use quic::api_spec::h3s_view::SpecH3Server;
use quic::h3s_event::AppEvent;

verus! {

/// The timer's step, from `o`, and h3's pump after it: left short with no redraw armed, `rand` held a real repeat.
pub proof fn lemma_timeout_refused(o: SpecH3Server, n: SpecH3Server, now: u64, rand: Seq<u8>, ev: Seq<AppEvent>)
    requires
        h3s_step_on_timeout(o, n, now, rand, Seq::empty(), ev),
    ensures
        !v_armed(n.conn) ==> quic::cid::draw_repeated(n.conn.cids.local_cids, o.conn.cids.local_cids.ever_spec().len() as int, rand),
{
    reveal(v_armed);
    reveal(h3s_step_on_timeout);
    reveal(h3s_step_pump);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_timeout(o.conn, m.conn, now, rand) && h3s_conn_only(o, m) && h3s_step_pump(m, n, Seq::empty(), ev);
    lemma_pump_cids(m, n, Seq::empty(), ev);
    lemma_unfold_v_phase_spec(m.conn);
    lemma_unfold_v_phase_spec(n.conn);
}

} // verus!

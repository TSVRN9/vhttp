//! A connection short of an ID waits for one (RFC 9000 §5.1.1) only after its draw was refused: the redraw is armed, or what
//! the last call that issued was given to draw from repeated (`v_short_refused`). Read off the step relations.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::cids::lemma_pump_cids;
use quic::api_spec::conn_paths::{v_short_refused, v_wants_id};
use quic::api_spec::conn_step::conn_step_on_timeout;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec;
use quic::api_spec::h3s_compose::{h3s_conn_only, h3s_on_datagram_mid, h3s_step_on_datagram, h3s_step_on_timeout, h3s_step_pump};
use quic::datagram::PathId;
use quic::datagram::SpecPlain;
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

/// The datagram path as far as h3's pump: the connection arms the redraw while it is short of an ID (`arm_redraw`).
pub proof fn lemma_datagram_asked(
    o: SpecH3Server,
    n: SpecH3Server,
    path: PathId,
    datagram_len: usize,
    packets: Seq<SpecPlain>,
    error: Option<(u64, SpecPlain)>,
    now: u64,
    rand: Seq<u8>,
    ev: Seq<AppEvent>,
)
    requires
        h3s_step_on_datagram(o, n, path, datagram_len, packets, error, now, rand, Seq::empty(), ev),
        // one with no packet may leave all as it was
        asked(o.conn, rand),
    ensures
        // a clock at its last value arms none (`Duty::Wake` asks no time that late either)
        n.conn.now < u64::MAX ==> asked(n.conn, rand),
{
    reveal(h3s_step_on_datagram);
    reveal(h3s_step_pump);
    let m = choose|m: SpecH3Server| #[trigger]
        h3s_on_datagram_mid(o, m, n, path, datagram_len, packets, error, now, rand, Seq::empty(), ev);
    lemma_pump_cids(m, n, Seq::empty(), ev);
    lemma_unfold_v_phase_spec(m.conn);
    lemma_unfold_v_phase_spec(n.conn);
    assert(n.conn.redraw_at == m.conn.redraw_at && (v_wants_id(n.conn) ==> v_wants_id(m.conn)) && n.conn.now >= m.conn.now);
    if n.conn.v_phase_spec() is Open && n.conn.redraw_at == u64::MAX && n.conn.now < u64::MAX && v_wants_id(n.conn) {
        assert(packets.len() == 0 && m.conn.cids == o.conn.cids && v_wants_id(o.conn));
        lemma_unfold_v_phase_spec(o.conn);
    }
}

} // verus!

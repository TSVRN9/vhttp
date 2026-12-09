//! `pump_backlog` (legacy `pump_backlog_b` over `S` and `T`): h3's drain once the connection has left Open, the
//! connection's `backlog_step`, one level's CRYPTO feed of `B_PUMP` bytes while open, the stash refed once 1-RTT
//! completed, then `settle`. Here: D13's measure argument over the steps' views (`lemma_pump_measure`).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::*;
use crate::api_spec::qs_view::*;
use quic::aead::MAX_UDP_PAYLOAD;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::conn_step_backlog_step;
#[cfg(verus_keep_ghost)]
use quic::conn::{v_rec_backlog, v_rec_measure};
#[cfg(verus_keep_ghost)]
use quic::conn::rx_cap;
#[cfg(verus_keep_ghost)]
use h3::api::{h3_droppable, h3_load, h3_load_ok, h3_step_drain};

verus! {

/// h3's part of the measure does not rise: a closed h3 is left as it is (G13), and every table stays within the
/// stream credit.
pub open spec fn h3_kept(o: SpecQuicServer, n: SpecQuicServer) -> bool {
    &&& o.h3s.h3.closed ==> n.h3s.h3 == o.h3s.h3
    &&& h3_load_ok(n.h3s.h3)
    &&& n.h3s.conn.v_phase_spec() is Open ==> o.h3s.conn.v_phase_spec() is Open
}

/// A step that raises no part of `v_backlog_measure`, the stash kept.
pub open spec fn m_kept(o: SpecQuicServer, n: SpecQuicServer) -> bool {
    &&& n.h3s.conn.v_crypto_backlog() <= o.h3s.conn.v_crypto_backlog()
    &&& n.h3s.conn.v_rx_measure() <= o.h3s.conn.v_rx_measure()
    &&& v_rec_measure(n.h3s.conn) <= v_rec_measure(o.h3s.conn)
    &&& h3_kept(o, n)
    &&& n.stash == o.stash
}

pub proof fn lemma_h3_measure_kept(o: SpecQuicServer, n: SpecQuicServer)
    requires
        h3_kept(o, n),
    ensures
        n.v_h3_measure() <= o.v_h3_measure(),
{
}

pub proof fn lemma_m_kept(o: SpecQuicServer, n: SpecQuicServer)
    requires
        m_kept(o, n),
    ensures
        n.v_backlog_measure() <= o.v_backlog_measure(),
{
    lemma_h3_measure_kept(o, n);
}

/// The refeed of the stash: the reads backlog grows by at most the datagram, the streams' measure stays within
/// `rx_cap` (G10), and the stash's term, which covers both, is gone.
pub open spec fn refeed_kept(o: SpecQuicServer, n: SpecQuicServer) -> bool {
    &&& o.stash is Some
    &&& n.stash is None
    &&& n.h3s.conn.v_crypto_backlog() <= o.h3s.conn.v_crypto_backlog() + MAX_UDP_PAYLOAD
    &&& n.h3s.conn.v_rx_measure() <= rx_cap()
    &&& v_rec_measure(n.h3s.conn) <= v_rec_measure(o.h3s.conn)
    &&& h3_kept(o, n)
}

pub proof fn lemma_refeed_measure(o: SpecQuicServer, n: SpecQuicServer)
    requires
        refeed_kept(o, n),
    ensures
        n.v_backlog_measure() < o.v_backlog_measure(),
{
    lemma_h3_measure_kept(o, n);
}

/// The drain that opens a pump of a connection no longer Open whose h3 still tracks a stream (QSG-R3): h3 closes and
/// its load falls, the rest kept.
pub proof fn lemma_drain_measure(o: SpecQuicServer, n: SpecQuicServer)
    requires
        !(o.h3s.conn.v_phase_spec() is Open),
        !h3_droppable(o.h3s.h3),
        h3_load_ok(o.h3s.h3),
        h3_step_drain(o.h3s.h3, n.h3s.h3),
        n == (SpecQuicServer { h3s: n.h3s, ..o }),
        n.h3s.conn == o.h3s.conn,
    ensures
        n.v_backlog_measure() < o.v_backlog_measure(),
        n.h3s.h3.closed,
{
}

/// D13 over the pump's views: `va` after the drain (if any), `v1` after `backlog_step` and the sync, `v2` after the
/// CRYPTO feed, `v3` after the refeed (if any), `v4` after `settle`. A backlog makes the measure fall.
pub proof fn lemma_pump_measure(
    v0: SpecQuicServer,
    va: SpecQuicServer,
    v1: SpecQuicServer,
    v2: SpecQuicServer,
    v3: SpecQuicServer,
    v4: SpecQuicServer,
    drained: bool,
    refed: bool,
)
    requires
        drained == (!(v0.h3s.conn.v_phase_spec() is Open) && !h3_droppable(v0.h3s.h3)),
        h3_load_ok(v0.h3s.h3),
        drained ==> h3_step_drain(v0.h3s.h3, va.h3s.h3) && va == (SpecQuicServer { h3s: va.h3s, ..v0 })
            && va.h3s.conn == v0.h3s.conn,
        !drained ==> va == v0,
        conn_step_backlog_step(va.h3s.conn, v1.h3s.conn),
        m_kept(va, v1),
        v1.v_crypto_pending_spec() == va.v_crypto_pending_spec(),
        m_kept(v1, v2),
        v1.h3s.conn.v_phase_spec() is Open && v1.v_crypto_pending_spec() && v2.h3s.conn.v_phase_spec() is Open
            ==> v2.h3s.conn.v_crypto_backlog() < v1.h3s.conn.v_crypto_backlog(),
        refed ==> refeed_kept(v2, v3),
        !refed ==> m_kept(v2, v3),
        m_kept(v3, v4),
    ensures
        v0.v_has_backlog_spec() ==> v4.v_backlog_measure() < v0.v_backlog_measure(),
        v4.v_backlog_measure() <= v0.v_backlog_measure(),
{
    if drained {
        lemma_drain_measure(v0, va);
    }
    lemma_m_kept(va, v1);
    lemma_m_kept(v1, v2);
    if refed {
        lemma_refeed_measure(v2, v3);
    } else {
        lemma_m_kept(v2, v3);
    }
    lemma_m_kept(v3, v4);
    let c0 = va.h3s.conn;
    let c1 = v1.h3s.conn;
    if v0.v_has_backlog_spec() && !drained && !refed {
        // va == v0: one of the connection's backlogs, its step, or the CRYPTO feed lowers a part strictly.
        lemma_h3_measure_kept(va, v1);
        lemma_h3_measure_kept(v1, v2);
        if c0.v_crypto_td_total() > 0 {
        } else if c0.v_phase_spec() is Open && va.v_crypto_pending_spec() {
            if v2.h3s.conn.v_phase_spec() is Open {
            } else {
            }
        } else {
        }
    }
}

} // verus!

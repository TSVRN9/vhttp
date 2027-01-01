//! What `client_reset` needs where the token at a datagram's end drained the connection (RFC 9000 §10.3.1): the token is one to take, also where a
//! packet in error had closed the connection first.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::theorem::*;
use crate::exact::reset_now;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quic::rfc_resets::{reset_told, token_held};
#[cfg(verus_keep_ghost)]
use quictls::why_known::{lemma_drain_known, reasoned_by};
use quictls::api_spec::qs_step::receive_step;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[cfg(verus_keep_ghost)]
use quictls::resets::{lemma_receive_drained, quiet};
#[cfg(verus_keep_ghost)]
use quictls::resets_idle::lemma_receive_idle;

verus! {

/// `receive` left the connection reset: the logs show the token at the datagram's end. It is one to take, or the connection was closing, or a
/// packet in error of this datagram closed it first, and its record says why.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_received(p: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, rnd: SpecRand, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(p, d, path, now, rnd, q, ev),
        reset_now(Some(p), q, d),
        quic::api::conn::conn_inv(p.h3s.conn),
    ensures
        d.len() >= 21 && token_held(q.h3s.conn, d.subrange(d.len() - 16, d.len() as int)),
        reset_told(q.h3s.conn, d.subrange(d.len() - 16, d.len() as int)) || p.h3s.conn.v_phase_spec() is Closing || (reasoned_by((false, false), q)
            && (q.h3s.conn.v_close_spec() matches Some((app, _, _)) && !app)),
{
    hide(quic::api_spec::p4d_pipe::rx_of_kp);
    if !(p.h3s.conn.v_phase_spec() is Open) {
        // One that was closing: the act asks the token outright.
    } else if !quiet(q.h3s.conn) && q.h3s.conn.rx_log != p.h3s.conn.rx_log {
        // It was closed for an error and drained by the token in the same datagram.
        lemma_drain_known(p, d, path, now, rnd, q, ev);
    } else if quiet(q.h3s.conn) {
        lemma_receive_drained(p, d, path, now, rnd, q, ev);
    } else if q.h3s.conn.rx_log == p.h3s.conn.rx_log {
        // Nothing of it was processed: the token at its end drained it, a packet in error or not.
        lemma_receive_idle(p, d, path, now, rnd, q, ev);
    }
}

/// Where the unit took a datagram, each connection it found has its own invariant.
#[verifier::opaque]
pub open spec fn conns_fine(s: SpecServer, u: Unit) -> bool {
    u is Datagram || u is Told ==> forall|x: ConnId| #[trigger] s.slots.contains_key(x) ==> quic::api::conn::conn_inv(s.slots[x].q.h3s.conn)
}

/// A datagram's unit of a run finds them so.
#[verifier::spinoff_prover]
pub proof fn lemma_conns_inv(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        conns_fine(run[k], units[k]),
{
    reveal(conns_fine);
    let (old, u) = (run[k], units[k]);
    assert(unit_turn(old, u));
    if u is Datagram || u is Told {
        assert(crate::dropped::slots_sound(old));
        assert forall|x: ConnId| #[trigger] old.slots.contains_key(x) implies quic::api::conn::conn_inv(old.slots[x].q.h3s.conn) by {
            assert(crate::dropped::slot_sound(old.slots[x].q)) by {
                reveal(crate::dropped::slots_sound);
            }
            reveal(crate::dropped::slot_sound);
        }
    }
}

} // verus!

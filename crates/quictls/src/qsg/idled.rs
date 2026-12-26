//! The idle timer across the server's calls (RFC 9000 §10.1): a call that hears restarts it at its own time, by the packets it processed
//! (`ran`'s `rx_timed`, `conn_why_kept`'s `idle_went`), and one that sends, by the datagram it sent.
use vstd::prelude::*;

#[allow(unused_imports)]
use super::rans::*;
#[allow(unused_imports)]
use crate::api_spec::qs_kp::*;
#[allow(unused_imports)]
use crate::api_spec::qs_step::*;
#[allow(unused_imports)]
use crate::api_spec::qs_view::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_now_spec, lemma_unfold_v_phase_spec};
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::clamped;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::{elic, idle_sent, lemma_flying_elic};
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket};
#[cfg(verus_keep_ghost)]
use quic::rfc_conn::rx_timed;
use quic::h3s_event::AppEvent;

verus! {

/// A datagram with an ack-eliciting packet in it.
pub open spec fn elicits(ps: Seq<SpecOutPacket>) -> bool {
    exists|i: int| 0 <= i < ps.len() && elic(#[trigger] ps[i])
}

/// `transmit`, by a connection that stays open.
#[verifier::spinoff_prover]
pub proof fn lemma_idle_transmit(old: SpecQuicServer, now: u64, new: SpecQuicServer, p: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, p, out),
        new.h3s.conn.v_phase_spec() is Open,
    ensures
        old.h3s.conn.v_phase_spec() is Open,
        new.h3s.conn.now == clamped(now, old.h3s.conn.now),
        p is None ==> new.h3s.conn.lc.idle == old.h3s.conn.lc.idle,
        p is Some ==> idle_sent(old.h3s.conn.lc.idle, new.h3s.conn.lc.idle, elicits(new.h3s.conn.v_out_log().last().packets), new.h3s.conn.now),
{
    reveal(transmit_step);
    let i = qs_updated(old, now, p is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_aead_close(i, m, now) && qs_tx_kp(m, now, new, p, out);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg)
        && (p is Some <==> dg is Some) && (dg matches Some(x) ==> p == Some(x.path));
    reveal(h3s_step_transmit);
    let (a, b) = (m.h3s.conn, new.h3s.conn);
    lemma_unfold_v_phase_spec(a);
    lemma_unfold_v_phase_spec(b);
    lemma_unfold_v_now_spec(a);
    lemma_unfold_v_now_spec(b);
    assert(a.v_phase_spec() is Open && a == old.h3s.conn);
    if let Some(d) = dg {
        assert(b.v_out_log().last() == d);
        lemma_flying_elic(
            quic::api_spec::ld_run::sents(a.ld.steps),
            quic::api_spec::ld_run::sents(b.ld.steps),
            d.packets,
            quic::api_spec::evict::path_slot(d.path),
            clamped(b.now, a.ld.now_state().clock),
        );
    }
}

/// `receive`: the packets it processed came now.
pub proof fn lemma_idle_receive(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
        new.h3s.conn.v_phase_spec() is Open,
    ensures
        rx_timed(old.h3s.conn, new.h3s.conn, clamped(now, old.h3s.conn.now)),
{
    lemma_ran_receive(old, d, path, now, r, new, ev);
}

/// So those of the datagram kept that `pump_backlog` fed again.
pub proof fn lemma_idle_pump(old: SpecQuicServer, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, prog: (nat, nat, nat))
    requires
        pump_step(old, now, r, new, ev, prog),
        old.h3s.conn.v_phase_spec() is Open,
        new.h3s.conn.v_phase_spec() is Open,
    ensures
        rx_timed(old.h3s.conn, new.h3s.conn, clamped(now, old.h3s.conn.now)),
{
    let v1 = lemma_ran_pump(old, now, r, new, ev, prog);
}

} // verus!

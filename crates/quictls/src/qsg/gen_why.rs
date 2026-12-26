//! RFC 9001 §6.1, §6.6: why a key phase at its limit cannot be followed by an update of ours (`gen_told`), read off the connection's invariant.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::inv::qsg_core_ok;
#[cfg(verus_keep_ghost)]
use super::kp::{kp_held, kp_ok};
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_acts::got_pkts;
#[allow(unused_imports)]
use crate::api_spec::qs_kp::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::qs_link::{rx_pkts, taken_same};
#[allow(unused_imports)]
use crate::api_spec::qs_view::*;
#[allow(unused_imports)]
use crate::glue::TlsCall;
#[allow(unused_imports)]
use quic::ack::SpecAck;
#[cfg(verus_keep_ghost)]
use quic::api::conn::conn_inv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p4d::*;
#[allow(unused_imports)]
use quic::frame::SpecFrame;
#[allow(unused_imports)]
use quic::payload::PacketKind;

verus! {

/// The place among the packets taken of entry `i`'s packet.
proof fn lemma_got_from(log: Seq<TlsCall>, i: int) -> (j: int)
    requires
        0 <= i < log.len(),
        log[i] is Got,
    ensures
        0 <= j < got_pkts(log).len(),
        got_pkts(log)[j] == log[i]->Got_p,
    decreases log.len(),
{
    let l = log.drop_last();
    if i < l.len() {
        assert(l[i] == log[i]);
        lemma_got_from(l, i)
    } else {
        got_pkts(l).len() as int
    }
}

/// Where the largest number acknowledged is below `f`, or there is none, no ACK frame of the log names one from `f` on.
#[verifier::spinoff_prover]
proof fn lemma_acks_before(v: SpecQuicServer, f: u64)
    requires
        conn_inv(v.h3s.conn),
        rx_pkts(v.h3s.conn) == got_pkts(v.log),
        v.h3s.conn.v_phase_spec() is Open,
        v.h3s.conn.v_sent(PacketKind::OneRtt).largest_acked matches Some(a) ==> a < f,
    ensures
        acks_before(v.log, f),
{
    let c = v.h3s.conn;
    let log = v.log;
    assert forall|i: int, a: SpecAck| 0 <= i < log.len() && log[i] is Got && log[i]->Got_p.kind is OneRtt && #[trigger] log[i]->Got_p.frames.contains(
        SpecFrame::Ack(a)) implies a.largest < f by {
        let j = lemma_got_from(log, i);
        assert(rx_pkts(c)[j] == c.rx_log[j].p);
        quic::api_spec::ld_acked::theorem_acked_all_rfc9001_6_1(c, j, a);
    }
}

/// A phase whose keys before are held, and which has received no packet, is not the first, and all it opened is older.
proof fn lemma_unmet(k: SpecKeyPhase)
    requires
        kp_inv(k),
        k.prev_rx is Some,
        k.first_rx is None,
    ensures
        gen_unmet(k),
{
    reveal(kp_history);
    assert forall|z: (u64, nat)| #[trigger] k.rx.contains(z) implies z.1 < k.gen by {
        let i = choose|i: int| 0 <= i < k.rx.len() && k.rx[i] == z;
        assert(k.rx[i].1 <= k.gen);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_gen_told(v: SpecQuicServer, now: u64)
    requires
        qsg_core_ok(v),
        kp_ok(v),
        conn_inv(v.h3s.conn),
        v.h3s.conn.v_phase_spec() is Open,
    ensures
        gen_told(v, now),
{
    reveal(gen_told);
    if let Some(k) = v.kp {
        assert(!v.h3s.conn.v_live(PacketKind::OneRtt) ==> !(v.tls.hs.phase is Complete)) by {
            reveal(super::inv::qsg_done_ok);
        }
        if k.sent >= ku_close_at() && !qs_may(v, k, now) && v.h3s.conn.v_live(PacketKind::OneRtt) {
            assert(kp_inv(k));
            assert(rx_pkts(v.h3s.conn) == got_pkts(v.log)) by {
                reveal(taken_same);
            }
            if k.prev_rx is Some && k.first_rx is None {
                lemma_unmet(k);
            } else if let Some(f) = k.first_tx {
                lemma_acks_before(v, f);
            }
            assert(gen_out(v.log, v.tls.hs.phase is Complete, k));
        }
    }
}

} // verus!

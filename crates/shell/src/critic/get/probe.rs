//! The good run's client falls silent before its close (docs/areas, mastercheck): the probe timeout of the response expires, and the
//! statement lets the server count it (RFC 9002 §6.2.1).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::get::asleep::{lemma_newest, lemma_stream_elicits};
#[cfg(verus_keep_ghost)]
use crate::critic::get::calm::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::folds::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::run::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::state::*;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

verus! {

/// The response's packet is outstanding after the sleep, and is the last one sent.
#[verifier::spinoff_prover]
proof fn lemma_resp_waits(r: Run)
    requires
        good_run(r),
    ensures
        packets(r, 16).len() > 0 && packets(r, 16).last() == pkt_of(r.t3, r.from, o_resp(r)),
        packets(r, 16).last().k is OneRtt && packets(r, 16).last().eliciting,
        outstanding(hist(r), r.cfg, life(r), upto(r, 16), packets(r, 16).last()),
{
    lemma_discarded(r, 16);
    lemma_opened(r, 16);
    lemma_stream_elicits(o_resp(r).frames);
}

/// The response's packet is still out after the sleep.
#[verifier::spinoff_prover]
pub proof fn lemma_resp_out(r: Run)
    requires
        good_run(r),
    ensures
        last_eliciting(hist(r), r.cfg, life(r), upto(r, 16), pkts(hist(r), upto(r, 16)), PacketKind::OneRtt) == Some(
            pkt_of(r.t3, r.from, o_resp(r)),
        ),
{
    lemma_packets(r, 16);
    lemma_resp_waits(r);
    lemma_newest(hist(r), r.cfg, life(r), upto(r, 16), packets(r, 16), PacketKind::OneRtt);
}

/// No packet waits for its loss time: the only one acknowledged is the first of its space.
proof fn lemma_none_passed(r: Run, t: int)
    requires
        good_run(r),
    ensures
        !lost_at(hist(r), r.cfg, life(r), upto(r, 16), t),
{
    crate::critic::get::settles::lemma_none_waits(r, 16, t);
}

/// The timer runs, and once the clock reads its time the server may count it.
pub proof fn lemma_good_pto(r: Run)
    requires
        good_run(r),
    ensures
        pto_at(hist(r), r.cfg, life(r), upto(r, 16), PacketKind::OneRtt) matches Some(t) && r.t3 < t && (t <= r.t4 ==> act_ok(
            hist(r),
            r.cfg,
            life(r),
            upto(r, 16),
            Act::Pto { k: PacketKind::OneRtt },
        )),
{
    let (h, l, a) = (hist(r), life(r), upto(r, 16));
    lemma_resp_out(r);
    assert forall|t: int| !#[trigger] lost_at(h, r.cfg, l, a, t) by {
        lemma_none_passed(r, t);
    }
    lemma_complete(r, 16);
    lemma_path(r, 16);
    lemma_validated(r, 16);
    crate::critic::get::state::lemma_none_stranded(r, 16);
    lemma_event(r);
    lemma_upto(r, 15);
    vstd::arithmetic::power2::lemma_pow2_pos(pto_count(h, r.cfg, l, a));
    let b = quic::api::recovery::rtt_base(rtt(h, r.cfg, l, a, r.from), their_mad(tls(h, r.cfg, l, a).1), PacketKind::OneRtt);
    let n = pow2(pto_count(h, r.cfg, l, a));
    assert(b * n >= 1000) by (nonlinear_arith)
        requires
            b >= 1000,
            n >= 1,
    ;
}

} // verus!

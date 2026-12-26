//! The good run whose client falls silent (docs/areas/cl-witness.md): the state goes by the idle timeout (RFC 9000 §10.1), and what comes
//! later finds nothing.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::alert::act_fine;
#[cfg(verus_keep_ghost)]
use crate::critic::get::asleep::lemma_active;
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
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::SpecPathRtt;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

verus! {

/// The smaller of the two idle timeouts, a zero standing for none (RFC 9000 §10.1), in milliseconds.
pub open spec fn idle_ms(r: Run) -> u64 {
    let (x, y) = (r.cfg.params@.max_idle_timeout, r.tp.max_idle_timeout);
    if x == 0 {
        y
    } else if y == 0 || x < y {
        x
    } else {
        y
    }
}

/// No round trip took longer than this: the clock read no more, and the estimate starts at a third of a second.
pub open spec fn slowest(r: Run) -> int {
    if r.t3 < K_INITIAL_RTT_US { K_INITIAL_RTT_US as int } else { r.t3 as int }
}

/// The server wakes for the last time once the connection was idle for its timeout, and for three probe timeouts however they were
/// measured.
pub open spec fn late(r: Run) -> bool {
    &&& idle_ms(r) > 0
    &&& r.t3 + idle_ms(r) * 1000 <= r.t4
    &&& r.t3 + 3 * (5 * slowest(r) + K_GRANULARITY_US + r.tp.max_ack_delay * 1000) <= r.t4
}

pub open spec fn within_rtt(x: SpecPathRtt, m: int) -> bool {
    x.smoothed <= m && x.var <= m
}

/// The averages stay below what they average.
proof fn lemma_update_within(x: SpecPathRtt, latest: u64, d: u64, now: u64, m: int)
    requires
        within_rtt(x, m),
        latest <= m,
    ensures
        within_rtt(rtt_update(x, latest, d, now), m),
{
}

proof fn lemma_found(xs: Seq<Pkt>, k: PacketKind, pn: u64)
    ensures
        find_pkt(xs, k, pn) matches Some(y) ==> exists|i: int| 0 <= i < xs.len() && #[trigger] xs[i] == y,
    decreases xs.len(),
{
    if xs.len() > 0 {
        lemma_found(xs.drop_last(), k, pn);
        if let Some(y) = find_pkt(xs.drop_last(), k, pn) {
            let i = choose|i: int| 0 <= i < xs.drop_last().len() && #[trigger] xs.drop_last()[i] == y;
            assert(xs[i] == y);
        }
        assert(xs[xs.len() - 1] == xs.last());
    }
}

/// A packet the run had sent by act `m` was sent no later than act `m`.
proof fn lemma_sent_by_then(r: Run, m: nat, k: PacketKind, pn: u64)
    requires
        within(r, m),
        roomy_run(r),
    ensures
        find_pkt(pkts(hist(r), upto(r, m)), k, pn) matches Some(y) ==> 0 <= y.time <= when(r, m + 1),
{
    let xs = packets(r, m);
    lemma_packets(r, m);
    lemma_found(xs, k, pn);
    assert forall|i: int| 0 <= i < xs.len() implies (#[trigger] xs[i]).time <= when(r, m + 1) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3);
    }
}

/// The estimate after some frames of a packet, from the one before it.
#[verifier::spinoff_prover]
proof fn lemma_rtt_frames(r: Run, m: nat, n: int)
    requires
        m < 16,
        within(r, m + 1),
        roomy_run(r),
        act(r, m as int) is Opened,
        within_rtt(rtt(hist(r), r.cfg, life(r), upto(r, m), r.from), slowest(r)),
    ensures
        within_rtt(rtt_acked(hist(r), r.cfg, life(r), upto(r, m), act(r, m as int), n, r.from), slowest(r)),
    decreases n,
{
    let (h, q, o) = (hist(r), upto(r, m), act(r, m as int));
    let p = o->Opened_p;
    if 0 < n <= p.frames.len() {
        lemma_rtt_frames(r, m, n - 1);
        lemma_upto(r, m);
        lemma_when(r, m + 1);
        assert(q.push(o) =~= upto(r, m + 1));
        assert(when(r, m + 1) <= slowest(r));
        if let SpecFrame::Ack(x) = p.frames[n - 1] {
            lemma_sent_by_then(r, m, p.kind, x.largest);
            let s = rtt_acked(h, r.cfg, life(r), q, o, n - 1, r.from);
            if let Some(y) = find_pkt(pkts(h, q), p.kind, x.largest) {
                let now = time_of(h, q.push(o));
                assert forall|d: u64| within_rtt(#[trigger] rtt_update(s, (now - y.time) as u64, d, now), slowest(r)) by {
                    lemma_update_within(s, (now - y.time) as u64, d, now, slowest(r));
                }
            }
        }
    }
}

/// The estimate at every act but the last.
pub proof fn lemma_rtt_low(r: Run, n: nat)
    requires
        n <= 16,
        within(r, n),
        roomy_run(r),
    ensures
        within_rtt(rtt(hist(r), r.cfg, life(r), upto(r, n), r.from), slowest(r)),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_upto(r, m);
        lemma_rtt_low(r, m);
        lemma_each(m as int);
        if act(r, m as int) is Opened {
            lemma_rtt_frames(r, m, act(r, m as int)->Opened_p.frames.len() as int);
        }
    }
}

/// Three probe timeouts fit in the silence.
pub proof fn lemma_base_low(x: SpecPathRtt, mad: u64, m: int)
    requires
        within_rtt(x, m),
        m >= 0,
    ensures
        rtt_base(x, mad, PacketKind::OneRtt) <= 5 * m + K_GRANULARITY_US + mad,
{
}

/// The idle timeout has expired when the clock is read last.
#[verifier::spinoff_prover]
pub proof fn lemma_idle_over(r: Run)
    requires
        good_run(r),
        r.idle,
        late(r),
    ensures
        idle_at(hist(r), r.cfg, life(r), upto(r, 16), false) matches Some(t) && t <= r.t4,
{
    let (h, l, a) = (hist(r), life(r), upto(r, 16));
    lemma_active(r);
    lemma_upto(r, 15);
    assert(last_active(h, a) == r.t3);
    lemma_complete(r, 16);
    lemma_tls(r, 16);
    lemma_path(r, 16);
    lemma_rtt_low(r, 16);
    let mad = their_mad(tls(h, r.cfg, l, a).1);
    lemma_base_low(rtt(h, r.cfg, l, a, r.from), mad, slowest(r));
    assert forall|i: int| 0 <= i < a.len() implies !((#[trigger] a[i]) is Pto) by {
        lemma_each(i);
    }
    crate::critic::acts::lemma_no_backoff(h, r.cfg, l, a);
    lemma_idle_is(h, r.cfg, l, a);
}

/// The idle timeout with no backoff.
proof fn lemma_idle_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        pto_count(h, cfg, l, a) == 0,
    ensures
        kept_for(h, cfg, l, a, false) == three_ptos(h, cfg, l, a),
{
    vstd::arithmetic::power2::lemma2_to64();
    assert(three_ptos(h, cfg, l, a) * 1 == three_ptos(h, cfg, l, a));
}

/// So the state may go.
#[verifier::spinoff_prover]
pub proof fn lemma_gone_act(r: Run)
    requires
        good_run(r),
        r.idle,
        late(r),
    ensures
        act_fine(hist(r), r.cfg, life(r), upto(r, 16), act(r, 16)),
{
    let (h, a) = (hist(r), upto(r, 16));
    lemma_idle_over(r);
    lemma_when(r, 16);
    lemma_event(r);
    assert forall|i: int, b: int| 0 <= i < a.len() && #[trigger] takes(a[i], b) implies b < 15 + z(r) by {
        lemma_each(i);
    }
    assert(a.last() == act(r, 15));
    reveal(act_fine);
}

} // verus!

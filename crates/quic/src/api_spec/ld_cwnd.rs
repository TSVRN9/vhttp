//! What each step of loss recovery does to the congestion window of a connection's one path (RFC 9002 §7, B.5 to B.8), as the layers above
//! tell it: only the packet that the controller takes moves the window, and persistent congestion after a lost batch
//! (`lemma_cwnd_step`); the time a loss is judged at is that of the last packet sent (`lemma_last_time`).
use super::conn_api::*;
use super::ld_aloft::{lemma_sents_in, n_sent};
use super::ld_fate::{lemma_fit, lemma_sents_grow, lemma_sents_take, live};
use super::ld_fold::{takes, waiting};
use super::ld_path::{homed, lemma_homed, lemma_unreset, unreset};
use super::ld_rtt::declares;
use super::ld_run::*;
use super::ld_thm::lemma_at;
use vstd::prelude::*;
use crate::api::recovery::*;
use crate::datagram::PathId;

verus! {

/// `c` and `d` have one window, threshold and recovery period. (Its bytes in flight are the packets', `ld_aloft::lemma_load`; whether the
/// application limits it, each packet counted says.)
pub open spec fn same_window(c: SpecPathCc, d: SpecPathCc) -> bool {
    c.cwnd == d.cwnd && c.ssthresh == d.ssthresh && c.recovery_start == d.recovery_start && c.ca_acked == d.ca_acked && c.epoch == d.epoch
}

/// After persistent congestion.
pub open spec fn window_reset(c: SpecPathCc) -> SpecPathCc {
    SpecPathCc { cwnd: MIN_CWND, recovery_start: None, ca_acked: 0, ..c }
}

/// The records `r` and `q` weigh the same.
pub open spec fn same_weight(r: SpecRecord, q: SpecRecord) -> bool {
    r.size == q.size && r.time == q.time && r.epoch == q.epoch && r.path_datagram == q.path_datagram
}

/// What the controller makes of a packet depends on no more than these.
pub proof fn lemma_window_same(c: SpecPathCc, d: SpecPathCc, r: SpecRecord, q: SpecRecord, now: u64)
    requires
        same_window(c, d),
        same_weight(r, q),
    ensures
        same_window(cc_on_lost(c, r, now), cc_on_lost(d, q, now)),
        c.app_limited == d.app_limited ==> same_window(cc_on_acked(c, r), cc_on_acked(d, q)),
        same_window(window_reset(c), window_reset(d)),
{
}

/// The window after step `i` of a history on slot `z` alone.
pub proof fn lemma_cwnd_step(r: LdRun, i: int, z: PathId)
    requires
        ld_ok(r),
        homed(r, z),
        unreset(r),
        0 <= i < r.steps.len(),
    ensures
        ({
            let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
            let (p, c, d) = (takes(s, act), s.v.cc[z], t.v.cc[z]);
            if p.len() > 0 && (p[0].lost || live(s.v, p[0])) {
                let e = if p[0].lost { cc_on_lost(c, p[0].r, s.clock) } else { cc_on_acked(c, p[0].r) };
                &&& act is Pump && p[0].r.path == z
                &&& same_window(d, if declares(s, act, t.v, z) { window_reset(e) } else { e })
            } else {
                same_window(d, c) && !declares(s, act, t.v, z)
            }
        }),
{
    let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
    lemma_homed(r, z, i);
    lemma_homed(r, z, i + 1);
    lemma_unreset(r, z, i);
    lemma_at(r, i);
    lemma_fit(r, i);
    assert(!(act is Reset)) by {
        reveal(unreset);
    }
    if act is Pump {
        lemma_cwnd_pump(s, act->Pump_mad, t, z);
    } else {
        lemma_cwnd_other(s, act, t, z);
    }
}

proof fn lemma_cwnd_other(s: LdState, act: LdAct, t: LdState, z: PathId)
    requires
        ld_step(s, act, t),
        !(act is Pump) && !(act is Reset),
        s.v.cc.dom() == set![z],
        s.v.cc.contains_key(z),
    ensures
        same_window(t.v.cc[z], s.v.cc[z]),
{
}

proof fn lemma_cwnd_pump(s: LdState, mad: u64, t: LdState, z: PathId)
    requires
        rec_step_pump(s.v, t.v, mad, s.clock),
        rec_inv(s.v),
        s.v.cc.dom() == set![z],
        s.v.cc.contains_key(z) && s.v.rtt.contains_key(z),
    ensures
        ({
            let act = LdAct::Pump { mad, now: s.clock };
            let (p, c, d) = (takes(s, act), s.v.cc[z], t.v.cc[z]);
            if p.len() > 0 && (p[0].lost || live(s.v, p[0])) {
                let e = if p[0].lost { cc_on_lost(c, p[0].r, s.clock) } else { cc_on_acked(c, p[0].r) };
                p[0].r.path == z && same_window(d, if declares(s, act, t.v, z) { window_reset(e) } else { e })
            } else {
                same_window(d, c) && !declares(s, act, t.v, z)
            }
        }),
{
    hide(pc_declared);
    let v = s.v;
    if v.teardown == 0 && v.backlog.len() > 0 {
        let x = v.backlog[0];
        let r = x.records[x.next as int];
        assert(v.cc.contains_key(r.path));
        assert(v.cc.dom().contains(r.path));
        assert(r.path == z);
        if x.lost && pc_takes(x) && pc_due(v, x) {
            let done = SpecRecovery { backlog: t.v.backlog, ..pump_mid(v, x, r, s.clock) };
            assert(t.v == pc_apply(done, pc_before(x), pc_upto(x), x.floor, x.est, x.mad));
            assert(done.cc.contains_key(z) && done.rtt == v.rtt);
            super::ld_rtt::lemma_declared_same(pc_upto(x), z, done.cc[z], t.v.cc[z], pc_rtt(done.rtt[z], x.floor), pc_rtt(t.v.rtt[z], x.floor), est_dur(x.est, z, x.mad));
            super::ld_rtt::lemma_declared_same(pc_before(x), z, done.cc[z], t.v.cc[z], pc_rtt(done.rtt[z], x.floor), pc_rtt(t.v.rtt[z], x.floor), est_dur(x.est, z, x.mad));
        }
    }
}

/// The time that a loss is judged at: the last packet's.
pub proof fn lemma_last_time(r: LdRun, i: int)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
        n_sent(r, i) > 0,
    ensures
        n_sent(r, i) <= sents(r.steps).len(),
        r.at(i).clock == sents(r.steps)[n_sent(r, i) - 1].1.time,
    decreases i,
{
    lemma_sents_in(r, i, n_sent(r, i) - 1);
    if i == 0 {
        assert(r.steps.take(0) =~= Seq::<LdStep>::empty());
        reveal_with_fuel(sents, 1);
    } else {
        lemma_at(r, i - 1);
        lemma_sents_take(r.steps, i - 1);
        if !(r.steps[i - 1].act is Sent) {
            lemma_last_time(r, i - 1);
        }
    }
}

} // verus!

//! Per-path RFC 9002 state (wt-6 plan Task 2, D5, D8): the RTT estimator `PathRtt` (§5) and the NewReno controller
//! `PathCc` (§7). Each operation's ensures is `RecoveryApi`'s own spec (`rtt_update`, `rtt_base`, `loss_delay_spec`,
//! `pc_duration`, `cc_on_acked`, `cc_on_lost`), so the RFC sentences quoted there are what these bodies meet.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api::recovery::*;
use crate::api_spec::conn_api::{SpecPathCc, SpecPathRtt, SpecRecord};
use crate::datagram::MAX_DATAGRAM;
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::recovery::sat_add;

verus! {

/// RFC 9002 §5 on one path (D5).
#[derive(Clone, Copy)]
pub struct PathRtt {
    latest: u64,
    min: u64,
    smoothed: u64,
    var: u64,
    has_sample: bool,
    first_sample_time: Option<u64>,
}

impl View for PathRtt {
    type V = SpecPathRtt;

    closed spec fn view(&self) -> SpecPathRtt {
        SpecPathRtt {
            latest: self.latest,
            min: self.min,
            smoothed: self.smoothed,
            var: self.var,
            has_sample: self.has_sample,
            first_sample_time: self.first_sample_time,
        }
    }
}

proof fn lemma_ewma(s: u64, a: u64)
    ensures
        s - s / 8 + a / 8 <= u64::MAX,
        s - s / 4 + a / 4 <= u64::MAX,
{
    assert(s - s / 8 + a / 8 <= u64::MAX) by (nonlinear_arith);
    assert(s - s / 4 + a / 4 <= u64::MAX) by (nonlinear_arith);
}

impl PathRtt {
    /// RFC 9002 §6.2.2: kInitialRtt before any sample.
    pub fn new() -> (r: PathRtt)
        ensures
            r@ == rtt_init(),
    {
        PathRtt {
            latest: 0,
            min: 0,
            smoothed: K_INITIAL_RTT_US,
            var: K_INITIAL_RTT_US / 2,
            has_sample: false,
            first_sample_time: None,
        }
    }

    /// One sample (§5.2, §5.3), with the acknowledgment delay `d` the space allows.
    pub fn update(&mut self, latest: u64, d: u64, now: u64)
        ensures
            final(self)@ == rtt_update(old(self)@, latest, d, now),
    {
        if !self.has_sample {
            self.latest = latest;
            self.min = latest;
            self.smoothed = latest;
            self.var = latest / 2;
            self.has_sample = true;
            self.first_sample_time = Some(now);
        } else {
            let min = if self.min <= latest {
                self.min
            } else {
                latest
            };
            let adjusted = if latest >= min && latest - min >= d {
                latest - d
            } else {
                latest
            };
            let diff = if self.smoothed >= adjusted {
                self.smoothed - adjusted
            } else {
                adjusted - self.smoothed
            };
            proof {
                lemma_ewma(self.smoothed, adjusted);
                lemma_ewma(self.var, diff);
            }
            let s = self.smoothed;
            let v = self.var;
            self.latest = latest;
            self.min = min;
            self.smoothed = s - s / 8 + adjusted / 8;
            self.var = v - v / 4 + diff / 4;
        }
    }

    /// D7: the PTO before backoff, `smoothed + max(4·var, kGranularity)` plus `max_ack_delay` for 1-RTT.
    pub fn base(&self, mad: u64, k: PacketKind) -> (r: u64)
        ensures
            r == rtt_base(self@, mad, k),
            r >= K_GRANULARITY_US,
    {
        let v2 = byteq::vecs::sat_add(self.var, self.var);
        let v4 = byteq::vecs::sat_add(v2, v2);
        let g = if v4 >= K_GRANULARITY_US {
            v4
        } else {
            K_GRANULARITY_US
        };
        let a = match k {
            PacketKind::OneRtt => mad,
            _ => 0,
        };
        byteq::vecs::sat_add(byteq::vecs::sat_add(self.smoothed, g), a)
    }

    /// §6.1.2's loss delay.
    pub fn loss_delay(&self) -> (r: u64)
        ensures
            r == loss_delay_spec(self@),
            r >= K_GRANULARITY_US,
    {
        let m = if self.smoothed >= self.latest {
            self.smoothed
        } else {
            self.latest
        };
        let t = byteq::vecs::sat_add(m, m / 8);
        if t >= K_GRANULARITY_US {
            t
        } else {
            K_GRANULARITY_US
        }
    }

    /// §7.6.1's persistent-congestion duration.
    pub fn pc_dur(&self, mad: u64) -> (r: u64)
        ensures
            r == pc_duration(self@, mad),
    {
        let b = self.base(mad, PacketKind::OneRtt);
        byteq::vecs::sat_add(byteq::vecs::sat_add(b, b), b)
    }

    pub fn has_sample(&self) -> (r: bool)
        ensures
            r == self@.has_sample,
    {
        self.has_sample
    }

    pub fn first_sample_time(&self) -> (r: Option<u64>)
        ensures
            r == self@.first_sample_time,
    {
        self.first_sample_time
    }

    /// §5.2's SHOULD after persistent congestion: `min_rtt` to the latest sample.
    pub fn min_to_latest(&mut self)
        ensures
            final(self)@ == (SpecPathRtt { min: old(self)@.latest, ..old(self)@ }),
    {
        self.min = self.latest;
    }
}

/// RFC 9002 §7 NewReno on one path (D8), with the slot's epoch (D13).
#[derive(Clone, Copy)]
pub struct PathCc {
    cwnd: u64,
    ssthresh: u64,
    recovery_start: Option<u64>,
    bif: u64,
    ca_acked: u64,
    app_limited: bool,
    epoch: u32,
}

impl View for PathCc {
    type V = SpecPathCc;

    closed spec fn view(&self) -> SpecPathCc {
        SpecPathCc {
            cwnd: self.cwnd,
            ssthresh: self.ssthresh,
            recovery_start: self.recovery_start,
            bytes_in_flight: self.bif,
            ca_acked: self.ca_acked,
            app_limited: self.app_limited,
            epoch: self.epoch,
        }
    }
}

impl PathCc {
    /// RFC 9002 §7.2's initial window, in `epoch`.
    pub fn new(epoch: u32) -> (r: PathCc)
        ensures
            r@ == cc_init(epoch),
    {
        PathCc {
            cwnd: INITIAL_CWND,
            ssthresh: u64::MAX,
            recovery_start: None,
            bif: 0,
            ca_acked: 0,
            app_limited: false,
            epoch,
        }
    }

    pub fn cwnd(&self) -> (r: u64)
        ensures
            r == self@.cwnd,
    {
        self.cwnd
    }

    pub fn bif(&self) -> (r: u64)
        ensures
            r == self@.bytes_in_flight,
    {
        self.bif
    }

    pub fn epoch(&self) -> (r: u32)
        ensures
            r == self@.epoch,
    {
        self.epoch
    }

    /// D8 `on_sent`: an in-flight packet's bytes join the path's.
    pub fn add_bytes(&mut self, size: u64)
        requires
            old(self)@.bytes_in_flight + size <= u64::MAX,
        ensures
            final(self)@ == (SpecPathCc { bytes_in_flight: (old(self)@.bytes_in_flight + size) as u64, ..old(self)@ }),
    {
        self.bif = self.bif + size;
    }

    /// D11: a discarded space's bytes leave with no congestion response.
    pub fn sub_bytes(&mut self, size: u64)
        ensures
            final(self)@ == (SpecPathCc { bytes_in_flight: sub0(old(self)@.bytes_in_flight, size), ..old(self)@ }),
    {
        self.bif = if self.bif >= size {
            self.bif - size
        } else {
            0
        };
    }

    /// D8 `on_acked`, record `r` (§7.3.2, §7.3.3, §7.8; RFC 9000 §9.4 through the epoch).
    pub fn on_acked(&mut self, size: u64, time: u64, epoch: u32, Ghost(r): Ghost<SpecRecord>)
        requires
            r.size == size,
            r.time == time,
            r.epoch == epoch,
        ensures
            final(self)@ == cc_on_acked(old(self)@, r),
    {
        let bif = if self.bif >= size {
            self.bif - size
        } else {
            0
        };
        self.bif = bif;
        let before = match self.recovery_start {
            Some(s) => time <= s,
            None => false,
        };
        if self.app_limited || before || epoch != self.epoch {
        } else if self.cwnd < self.ssthresh {
            let c = byteq::vecs::sat_add(self.cwnd, size);
            self.cwnd = if c <= MAX_CWND {
                c
            } else {
                MAX_CWND
            };
        } else {
            let a = byteq::vecs::sat_add(self.ca_acked, size);
            if a >= self.cwnd {
                self.ca_acked = a - self.cwnd;
                let c = byteq::vecs::sat_add(self.cwnd, MAX_DATAGRAM as u64);
                self.cwnd = if c <= MAX_CWND {
                    c
                } else {
                    MAX_CWND
                };
            } else {
                self.ca_acked = a;
            }
        }
    }

    /// D8 `on_lost` at `now` (§7.3.1, §7.3.2; OD6 for path datagrams).
    pub fn on_lost(
        &mut self,
        size: u64,
        time: u64,
        epoch: u32,
        path_datagram: bool,
        now: u64,
        Ghost(r): Ghost<SpecRecord>,
    )
        requires
            r.size == size,
            r.time == time,
            r.epoch == epoch,
            r.path_datagram == path_datagram,
        ensures
            final(self)@ == cc_on_lost(old(self)@, r, now),
    {
        let bif = if self.bif >= size {
            self.bif - size
        } else {
            0
        };
        self.bif = bif;
        let before = match self.recovery_start {
            Some(s) => time <= s,
            None => false,
        };
        if !path_datagram && epoch == self.epoch && !before {
            let ss = self.cwnd / 2;
            self.recovery_start = Some(now);
            self.ssthresh = ss;
            self.cwnd = if ss >= MIN_CWND {
                ss
            } else {
                MIN_CWND
            };
            self.ca_acked = 0;
        }
    }

    /// §7.6.2: persistent congestion.
    pub fn persistent(&mut self)
        ensures
            final(self)@ == (SpecPathCc { cwnd: MIN_CWND, recovery_start: None, ca_acked: 0, ..old(self)@ }),
    {
        self.cwnd = MIN_CWND;
        self.recovery_start = None;
        self.ca_acked = 0;
    }

    /// D13: RFC 9000 §9.4's reset to initial values in the next epoch; the bytes in flight stay (P-acct).
    pub fn reset_validated(&mut self)
        requires
            old(self)@.epoch < u32::MAX,
        ensures
            final(self)@ == (SpecPathCc {
                bytes_in_flight: old(self)@.bytes_in_flight,
                ..cc_init((old(self)@.epoch + 1) as u32)
            }),
    {
        self.cwnd = INITIAL_CWND;
        self.ssthresh = u64::MAX;
        self.recovery_start = None;
        self.ca_acked = 0;
        self.app_limited = false;
        self.epoch = self.epoch + 1;
    }

    /// §7.8.
    pub fn set_app_limited(&mut self, limited: bool)
        ensures
            final(self)@ == (SpecPathCc { app_limited: limited, ..old(self)@ }),
    {
        self.app_limited = limited;
    }
}

} // verus!

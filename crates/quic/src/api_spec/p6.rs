//! CONN-IF-2, Phase 6's interface (spec only): the recovery rows still open after QC-6b and QC6-CUT* (the old-path clause of RFC 9000 §9.4 is proved).
//! - Active-path amp blocking (closed, P6-FILL): RFC 9002 §6.2.2.1's "no additional data can be sent" is read on the path a probe goes on (the
//!   active path, where `probe_fits` and `room_spec` already look), not `hs_path` (`amp_blocked_on`).
//! - PATH_RESPONSE amplification (closed; ruling CONN-IF2-R4): owed PATH_RESPONSEs of a path leave in one datagram, so path-response
//!   datagrams on a path never outnumber the datagrams received on it (`resp_ratio_ok`).
//! - the RTT half of RFC 9000 §9.4: an RTT sample updates only the estimator of the path the acknowledged
//!   packet was sent on, and only if it was sent in that path's current epoch (`rtt_sample_framed`).
//!
#![allow(unused_imports)]
use vstd::prelude::*;

use super::conn_api::{SpecRecord, SpecRecovery};
use super::conn_view::SpecConn;
use crate::amp::AmpEv;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::amp::{amp_ok, sent_sum};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::conn::{log_sends, sent_entries};
use crate::datagram::{PathId, SpecOutDatagram};
use crate::frame::SpecFrame;
use crate::path::{Paths, PathState, SpecPath};
use crate::sent::SentRecord;
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use crate::sent_store::rec_view;

verus! {

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.2.1
//# If
//# no additional data can be sent, the server's PTO timer MUST NOT be
//# armed until datagrams have been received from the client because
//# packets sent on PTO count against the anti-amplification limit.
/// RFC 9000 §8.1 blocks every send on path `q`: not validated and no budget left.
pub open spec fn amp_blocked_on(ps: Paths, q: PathId) -> bool {
    !(ps.state_spec(q) is Validated) && ps.budget_spec(q) == 0
}

/// The blocking `rec_due` reads (`Connection::amp_blocked_spec`'s body, P6-FILL):
/// the active path, the one `poll_transmit` sends a probe on.
pub open spec fn amp_blocked_active(v: SpecConn) -> bool {
    amp_blocked_on(v.paths.paths, v.paths.paths.active_spec())
}

/// The datagrams received on a path: its amplification trace's `Recv` events (one per datagram, `AmpBudget::on_recv`).
pub open spec fn recv_count(t: Seq<AmpEv>) -> nat
    decreases t.len(),
{
    if t.len() == 0 {
        0
    } else {
        recv_count(t.drop_last()) + if t.last() is Recv {
            1nat
        } else {
            0nat
        }
    }
}

/// A datagram carries a PATH_RESPONSE.
pub open spec fn has_response(d: SpecOutDatagram) -> bool {
    exists|i: int, j: int|
        0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() && #[trigger] d.packets[i].frames[j]
            is PathResponse
}

/// The datagrams of `log` sent on `q` that carry a PATH_RESPONSE.
pub open spec fn resp_count(log: Seq<SpecOutDatagram>, q: PathId) -> nat
    decreases log.len(),
{
    if log.len() == 0 {
        0
    } else {
        resp_count(log.drop_last(), q) + if log.last().path == q && has_response(log.last()) {
            1nat
        } else {
            0nat
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.2
//# On receiving a PATH_CHALLENGE frame, an endpoint MUST respond by
//# echoing the data contained in the PATH_CHALLENGE frame in a
//# PATH_RESPONSE frame.
/// 1 while path state `p` owes a PATH_RESPONSE: the datagram its owed responses will share.
pub open spec fn resp_due(p: SpecPath) -> nat {
    if p.responses.len() > 0 {
        1
    } else {
        0
    }
}

/// `resp_ratio_ok` on path `q` (state `p`), inductive: the PATH_RESPONSE datagrams sent and the one owed number at most
/// the datagrams received.
#[verifier::opaque]
pub open spec fn resp_ok(log: Seq<SpecOutDatagram>, p: SpecPath, q: PathId) -> bool {
    resp_count(log, q) + resp_due(p) <= recv_count(p.amp_trace)
}

/// Path `q` (state `p`) received more datagrams than it sent PATH_RESPONSE datagrams: it may come to owe one.
#[verifier::opaque]
pub open spec fn resp_slack(log: Seq<SpecOutDatagram>, p: SpecPath, q: PathId) -> bool {
    resp_count(log, q) < recv_count(p.amp_trace)
}

/// `b` continues `a`, so it holds at least `a`'s receipts.
pub proof fn lemma_recv_count_grew(a: Seq<AmpEv>, b: Seq<AmpEv>)
    requires
        a.len() <= b.len(),
        forall|i: int| 0 <= i < a.len() ==> #[trigger] b[i] == a[i],
    ensures
        recv_count(a) <= recv_count(b),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        lemma_recv_count_grew(a, b.drop_last());
    }
}

/// No datagram logged on `q`: no response on it.
pub proof fn lemma_resp_count_absent(log: Seq<SpecOutDatagram>, q: PathId)
    requires
        forall|i: int| 0 <= i < log.len() ==> (#[trigger] log[i]).path != q,
    ensures
        resp_count(log, q) == 0,
    decreases log.len(),
{
    if log.len() > 0 {
        assert(log[log.len() - 1].path != q);
        assert forall|i: int| 0 <= i < log.drop_last().len() implies (#[trigger] log.drop_last()[i]).path != q by {
            assert(log.drop_last()[i] == log[i]);
        }
        lemma_resp_count_absent(log.drop_last(), q);
    }
}

/// Nothing logged: `resp_ratio_ok` holds.
pub proof fn lemma_resp_ratio_empty(v: SpecConn)
    requires
        v.out_log.len() == 0,
    ensures
        resp_ratio_ok(v),
{
    reveal(resp_ratio_ok);
}

/// Path state `a` became `b` with its trace kept or continued: `resp_ok` holds still if `b` owes a response only
/// where `a` did or had the slack for one.
pub proof fn lemma_resp_edit(log: Seq<SpecOutDatagram>, a: SpecPath, b: SpecPath, q: PathId)
    requires
        resp_ok(log, a, q),
        b.responses.len() == 0 || b.responses.len() == a.responses.len() || resp_slack(log, a, q),
        a.amp_trace.len() <= b.amp_trace.len(),
        forall|i: int| 0 <= i < a.amp_trace.len() ==> #[trigger] b.amp_trace[i] == a.amp_trace[i],
    ensures
        resp_ok(log, b, q),
{
    reveal(resp_ok);
    reveal(resp_slack);
    lemma_recv_count_grew(a.amp_trace, b.amp_trace);
}

/// Datagram `d` logged and charged on `d.path`, whose state `a` became `b`.
pub proof fn lemma_resp_sent(log: Seq<SpecOutDatagram>, d: SpecOutDatagram, a: SpecPath, b: SpecPath, n: nat)
    requires
        resp_ok(log, a, d.path),
        b.responses == a.responses,
        b.amp_trace == a.amp_trace.push(AmpEv::Sent(n)),
        has_response(d) ==> a.responses.len() == 0 && resp_slack(log, a, d.path),
    ensures
        resp_ok(log.push(d), b, d.path),
{
    reveal(resp_ok);
    reveal(resp_slack);
    assert(log.push(d).drop_last() =~= log);
    assert(b.amp_trace.drop_last() =~= a.amp_trace);
}

/// Datagram `d` logged on another path.
pub proof fn lemma_resp_sent_other(log: Seq<SpecOutDatagram>, d: SpecOutDatagram, p: SpecPath, q: PathId)
    requires
        resp_ok(log, p, q),
        q != d.path,
    ensures
        resp_ok(log.push(d), p, q),
{
    reveal(resp_ok);
    assert(log.push(d).drop_last() =~= log);
}

/// A datagram received on `q`, whose state `a` became `b`: the slack its PATH_CHALLENGEs need.
pub proof fn lemma_resp_recv(log: Seq<SpecOutDatagram>, a: SpecPath, b: SpecPath, q: PathId, n: nat)
    requires
        resp_ok(log, a, q),
        b.amp_trace == a.amp_trace.push(AmpEv::Recv(n)),
    ensures
        resp_slack(log, b, q),
{
    reveal(resp_ok);
    reveal(resp_slack);
    assert(b.amp_trace.drop_last() =~= a.amp_trace);
}

/// Ruling CONN-IF2-R4: on every path, no more PATH_RESPONSE datagrams than datagrams received. Each
/// challenge is still answered (the MUST above): owed responses share one datagram, so a 62-byte datagram of challenges
/// draws one padded 1200-byte datagram (19:1, on a path whose address is already validated or within §8.1's budget).
/// A conjunct of `conn_inv` (`ConnApi::lemma_wf`), from the connection's per-path `resp_ok`.
#[verifier::opaque]
pub open spec fn resp_ratio_ok(v: SpecConn) -> bool {
    forall|q: PathId|
        #[trigger] v.paths.paths.ever(q) ==> resp_count(v.out_log, q) <= recv_count(v.paths.paths.path(q).amp_trace)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.1
//# Prior to validating the client address, servers MUST NOT send more
//# than three times as many bytes as the number of bytes they have
//# received.
/// §8.1 over the whole connection, on every path there ever was: the sends its amplification trace counts are the datagrams logged on
/// it, each with its size, and until the trace's `Validated` they are within three times the bytes received. When a
/// `Validated` may come is `conn_step_on_datagram`'s (`frame_fx`, `packet_recorded`). A conjunct of `conn_inv`.
#[verifier::opaque]
pub open spec fn sends_bounded(v: SpecConn) -> bool {
    forall|q: PathId| #[trigger] v.paths.paths.ever(q) ==> {
        let t = v.paths.paths.path(q).amp_trace;
        amp_ok(t) && sent_entries(t) == log_sends(v.out_log, q)
    }
}

/// Nothing sent yet: `sends_bounded` holds.
pub proof fn lemma_sends_none(v: SpecConn)
    requires
        v.out_log.len() == 0,
        v.paths.paths.retired_spec() == Map::<PathId, SpecPath>::empty(),
        forall|q: PathId, i: int| #[trigger] v.paths.paths.has(q) && 0 <= i < v.paths.paths.path(q).amp_trace.len()
            ==> #[trigger] v.paths.paths.path(q).amp_trace[i] is Recv,
    ensures
        sends_bounded(v),
{
    reveal(sends_bounded);
    assert forall|q: PathId| #[trigger] v.paths.paths.ever(q) implies {
        let t = v.paths.paths.path(q).amp_trace;
        amp_ok(t) && sent_entries(t) == log_sends(v.out_log, q)
    } by {
        let t = v.paths.paths.path(q).amp_trace;
        lemma_only_recv(t);
        assert forall|i: int| #![trigger t.take(i)] 0 <= i <= t.len() implies sent_sum(t.take(i)) == 0 by {
            lemma_only_recv(t.take(i));
        }
    }
}

proof fn lemma_only_recv(t: Seq<AmpEv>)
    requires
        forall|i: int| 0 <= i < t.len() ==> #[trigger] t[i] is Recv,
    ensures
        sent_sum(t) == 0,
        sent_entries(t) == Seq::<nat>::empty(),
    decreases t.len(),
{
    if t.len() > 0 {
        assert forall|i: int| 0 <= i < t.len() - 1 implies #[trigger] t.drop_last()[i] is Recv by {
            assert(t.drop_last()[i] == t[i]);
        }
        lemma_only_recv(t.drop_last());
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.4
//# On confirming a peer's ownership of its new address, an endpoint MUST
//# immediately reset the congestion controller and round-trip time
//# estimator for the new path to initial values (see Appendices A.3 and
//# B.3 of [QUIC-RECOVERY]) unless the only change in the peer's address
//# is its port number.
/// The RTT half of §9.4 (ledger line 937): an acknowledgment whose largest newly acknowledged record is `r`
/// changes no other path's estimator, and none at all when `r` was sent before its path's last reset (another
/// epoch). 6's fill adds it to `rs_on_ack`'s ensures (conn/rec_ack.rs) and `RecoveryApi::on_rtt_sample`'s requires
/// takes the path from the record, not the caller.
pub open spec fn rtt_sample_framed(old: SpecRecovery, new: SpecRecovery, r: SpecRecord) -> bool {
    &&& new.rtt.dom() == old.rtt.dom()
    &&& forall|q: PathId| #[trigger] old.rtt.contains_key(q) && q != r.path ==> new.rtt[q] == old.rtt[q]
    &&& old.cc.contains_key(r.path) && r.epoch != old.cc[r.path].epoch ==> new.rtt[r.path] == old.rtt[r.path]
}

/// `rtt_sample_framed` at `rs_on_ack`'s boundary: the estimators are untouched, or the store `ents` (before the
/// call) held a record of the Largest Acknowledged `pn` and the change is framed by that record's path and epoch.
#[verifier::opaque]
pub open spec fn rtt_ack_framed(old: SpecRecovery, new: SpecRecovery, ents: Seq<(u64, SentRecord)>, pn: u64) -> bool {
    ||| new.rtt == old.rtt
    ||| exists|i: int|
        0 <= i < ents.len() && ents[i].0 == pn && #[trigger] rtt_sample_framed(old, new, rec_view(ents[i].1))
}

/// Non-vacuity witnesses: `recv_count` counts receipts only, `resp_count` only response datagrams on its path.
pub proof fn lemma_recv_count_rejects()
    ensures
        recv_count(seq![AmpEv::Recv(10), AmpEv::Sent(30)]) == 1,
        resp_count(seq![SpecOutDatagram { path: 1, packets: Seq::empty() }], 1) == 0,
{
    let t = seq![AmpEv::Recv(10), AmpEv::Sent(30)];
    assert(t.drop_last() =~= seq![AmpEv::Recv(10)]);
    assert(t.drop_last().drop_last() =~= Seq::<AmpEv>::empty());
    reveal_with_fuel(recv_count, 3);
    let l = seq![SpecOutDatagram { path: 1, packets: Seq::empty() }];
    assert(l.drop_last() =~= Seq::<SpecOutDatagram>::empty());
    assert(!has_response(l.last()));
    reveal_with_fuel(resp_count, 2);
}

} // verus!

//! CONN-IF-2, Phase 6's interface (spec only): the recovery rows still open after QC-6b and QC6-CUT* (the old-path clause of RFC 9000 §9.4 is proved).
//! - bind-amp-path: RFC 9002 §6.2.2.1's "no additional data can be sent" is read on the path a probe goes on (the
//!   active path, where `probe_fits` and `room_spec` already look), not `hs_path` (`amp_blocked_on`).
//! - bind-path-amp (ruling CONN-IF2-R4, E2): owed PATH_RESPONSEs of a path leave in one datagram, so path-response
//!   datagrams on a path never outnumber the datagrams received on it (`resp_ratio_ok`).
//! - req-6, the RTT half of RFC 9000 §9.4: an RTT sample updates only the estimator of the path the acknowledged
//!   packet was sent on, and only if it was sent in that path's current epoch (`rtt_sample_framed`).
//!
#![allow(unused_imports)]
use vstd::prelude::*;

use super::conn_api::{SpecRecord, SpecRecovery};
use super::conn_view::SpecConn;
use crate::amp::AmpEv;
use crate::datagram::{PathId, SpecOutDatagram};
use crate::frame::SpecFrame;
use crate::path::{Paths, PathState};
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

/// bind-amp-path: the blocking `rec_due` must read (`Connection::amp_blocked_spec`'s replacement body, fill P6-AMP):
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
/// bind-path-amp (ruling CONN-IF2-R4): on every path, no more PATH_RESPONSE datagrams than datagrams received. Each
/// challenge is still answered (the MUST above): owed responses share one datagram, so a 62-byte datagram of challenges
/// draws one padded 1200-byte datagram (19:1, on a path whose address is already validated or within §8.1's budget).
/// 6's fill adds `resp_ratio_ok(new)` to `ConnApi::wf`'s invariants (`conn_inv`) or `conn_step_poll_transmit`.
pub open spec fn resp_ratio_ok(v: SpecConn) -> bool {
    forall|q: PathId|
        #[trigger] v.paths.paths.has(q) ==> resp_count(v.out_log, q) <= recv_count(v.paths.paths.path(q).amp_trace)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.4
//# On confirming a peer's ownership of its new address, an endpoint MUST
//# immediately reset the congestion controller and round-trip time
//# estimator for the new path to initial values (see Appendices A.3 and
//# B.3 of [QUIC-RECOVERY]) unless the only change in the peer's address
//# is its port number.
/// req-6 (the RTT half of §9.4, ledger line 937): an acknowledgment whose largest newly acknowledged record is `r`
/// changes no other path's estimator, and none at all when `r` was sent before its path's last reset (another
/// epoch). 6's fill adds it to `rs_on_ack`'s ensures (conn/rec_ack.rs) and `RecoveryApi::on_rtt_sample`'s requires
/// takes the path from the record, not the caller.
pub open spec fn rtt_sample_framed(old: SpecRecovery, new: SpecRecovery, r: SpecRecord) -> bool {
    &&& new.rtt.dom() == old.rtt.dom()
    &&& forall|q: PathId| #[trigger] old.rtt.contains_key(q) && q != r.path ==> new.rtt[q] == old.rtt[q]
    &&& old.cc.contains_key(r.path) && r.epoch != old.cc[r.path].epoch ==> new.rtt[r.path] == old.rtt[r.path]
}

/// `rtt_sample_framed` at `rs_on_ack`'s boundary (req-6): the estimators are untouched, or the store `ents` (before the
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

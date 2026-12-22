//! What a received datagram does to the history of loss recovery (`ld_run`): each of its events is a step of it, and an
//! ACK frame's steps are that frame's (RFC 9002 A.7).
use super::ld_run::*;
use crate::ack::{ack_contains, SpecAck};
use crate::api::recovery::sp;
use crate::payload::PacketKind;
use vstd::prelude::*;

verus! {

/// The history went on from `o` to `n` by the one step `act`.
pub open spec fn did_one(o: LdRun, n: LdRun, act: LdAct) -> bool {
    n.steps.len() > 0 && n == o.then(act, n.steps.last().to)
}

/// The ACK frame `a` of space `k` processed at `now`, the peer's `mad`, took the history from `o` to `n`: first its
/// Largest Acknowledged, then only what the frame causes, and no packet in flight that it acknowledges is left.
#[verifier::opaque]
pub open spec fn ld_ack(o: LdRun, n: LdRun, k: PacketKind, a: SpecAck, now: u64, mad: u64) -> bool {
    &&& exists|q: u64| #[trigger] ld_by(o, n, LdCause::Ack { k, a, now, q, mad })
    &&& o.steps.len() < n.steps.len()
    &&& n.steps[o.steps.len() as int].act == LdAct::Named { k, largest: a.largest }
    &&& forall|x: int| 0 <= x < n.last().fl[sp(k)].len() ==> !ack_contains(a, (#[trigger] n.last().fl[sp(k)][x]).pn)
}

/// `ld_ack` at the call's time `now`, or at the latest send's if the clock went back.
pub open spec fn ld_acked(o: LdRun, n: LdRun, k: PacketKind, a: SpecAck, now: u64, mad: u64) -> bool {
    ld_ack(o, n, k, a, if now > o.last().clock { now } else { o.last().clock }, mad)
}

pub proof fn lemma_ld_ack(o: LdRun, m: LdRun, n: LdRun, k: PacketKind, a: SpecAck, now: u64, q: u64, mad: u64)
    requires
        did_one(o, m, LdAct::Named { k, largest: a.largest }),
        n.grew(m),
        ld_by(o, n, LdCause::Ack { k, a, now, q, mad }),
        forall|x: int| 0 <= x < n.last().fl[sp(k)].len() ==> !ack_contains(a, (#[trigger] n.last().fl[sp(k)][x]).pn),
    ensures
        ld_ack(o, n, k, a, now, mad),
{
    reveal(ld_ack);
    reveal(LdRun::grew);
    let i = o.steps.len() as int;
    assert(n.steps.subrange(0, m.steps.len() as int)[i] == m.steps[i]);
}

} // verus!

//! RFC 9002 §5.3, §6.1.2: the time threshold an ACK frame's loss pass takes is that of the path the server was sending on
//! when it processed the frame (`acks_active`, a conjunct of `rx_paths_ok`, so of `conn_step_on_datagram`; `passes_on`, a
//! conjunct of the ACK event's `rx_rec_ev_ok`).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::ld_run::{LdAct, LdStep};
#[cfg(verus_keep_ghost)]
use crate::conn::{pos_lt, RxRecEv};
#[cfg(verus_keep_ghost)]
use crate::datagram::{PathId, SpecPlain};
#[cfg(verus_keep_ghost)]
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::payload::PacketKind;

verus! {

/// Every loss pass and loss time among the steps of `s` from `from` on is path `q`'s.
#[verifier::opaque]
pub open spec fn passes_on(s: Seq<LdStep>, from: int, q: PathId) -> bool {
    forall|x: int| from <= x < s.len() ==> match (#[trigger] s[x]).act {
        LdAct::Lost { q: q2, .. } => q2 == q,
        LdAct::LossTime { q: q2, .. } => q2 == q,
        _ => true,
    }
}

/// Path `q` may be the active one at frame `j` of packet `i` of the datagram `packets`, which came on `path` to a
/// connection sending on `a0`: it is `a0`; or an earlier frame is a NEW_CONNECTION_ID, which moves the connection to
/// another path when it leaves the active one no connection ID (`Connection::rewrite_active`); or an earlier 1-RTT packet
/// moved it to the datagram's path (RFC 9000 §9.3).
pub open spec fn active_at(a0: PathId, path: PathId, packets: Seq<SpecPlain>, i: int, j: int, q: PathId) -> bool {
    ||| q == a0
    ||| exists|i2: int, j2: int| 0 <= i2 < packets.len() && 0 <= j2 < packets[i2].frames.len() && pos_lt((i2, j2), (i, j))
        && #[trigger] packets[i2].frames[j2] is NewConnectionId
    ||| q == path && exists|i2: int| 0 <= i2 < i && i2 < packets.len() && (#[trigger] packets[i2]).kind is OneRtt
}

/// Each ACK frame's event names a path that may have been active at its frame.
pub open spec fn acks_active(a0: PathId, path: PathId, packets: Seq<SpecPlain>, evs: Seq<RxRecEv>) -> bool {
    forall|x: int| 0 <= x < evs.len() ==> (#[trigger] evs[x] matches RxRecEv::Ack(i, j, q)
        ==> active_at(a0, path, packets, i as int, j as int, q))
}

/// The path active at `(i, j)` from `a0` is `s`, and `q` may be from `s` at `(i2, j2)`, no earlier: it may be from `a0`.
pub proof fn lemma_active_trans(a0: PathId, path: PathId, packets: Seq<SpecPlain>, i: int, j: int, s: PathId, i2: int, j2: int, q: PathId)
    requires
        active_at(a0, path, packets, i, j, s),
        active_at(s, path, packets, i2, j2, q),
        i < i2 || i == i2 && j <= j2,
    ensures
        active_at(a0, path, packets, i2, j2, q),
{
    if q == s && s != a0 {
        if exists|x: int, y: int| 0 <= x < packets.len() && 0 <= y < packets[x].frames.len() && pos_lt((x, y), (i, j))
            && #[trigger] packets[x].frames[y] is NewConnectionId {
            let (x, y) = choose|x: int, y: int| 0 <= x < packets.len() && 0 <= y < packets[x].frames.len() && pos_lt((x, y), (i, j))
                && #[trigger] packets[x].frames[y] is NewConnectionId;
            assert(pos_lt((x, y), (i2, j2)));
        } else {
            let x = choose|x: int| 0 <= x < i && x < packets.len() && (#[trigger] packets[x]).kind is OneRtt;
            assert(0 <= x < i2);
        }
    }
}

/// `e2`'s events, taken once the connection sends on `s` at `(i, j)` of a datagram begun on `a0`, follow `e1`'s.
pub proof fn lemma_acks_cat(a0: PathId, path: PathId, packets: Seq<SpecPlain>, e1: Seq<RxRecEv>, e2: Seq<RxRecEv>, i: int, j: int, s: PathId)
    requires
        acks_active(a0, path, packets, e1),
        acks_active(s, path, packets, e2),
        active_at(a0, path, packets, i, j, s),
        forall|x: int| 0 <= x < e2.len() ==> (#[trigger] e2[x] matches RxRecEv::Ack(i2, j2, _) ==> i < i2 || i == i2 && j <= j2),
    ensures
        acks_active(a0, path, packets, e1 + e2),
{
    let e = e1 + e2;
    assert forall|x: int| 0 <= x < e.len() implies (#[trigger] e[x] matches RxRecEv::Ack(i2, j2, q)
        ==> active_at(a0, path, packets, i2 as int, j2 as int, q)) by {
        if x < e1.len() {
            assert(e[x] == e1[x]);
        } else {
            assert(e[x] == e2[x - e1.len()]);
            if let RxRecEv::Ack(i2, j2, q) = e[x] {
                lemma_active_trans(a0, path, packets, i, j, s, i2 as int, j2 as int, q);
            }
        }
    }
}

} // verus!

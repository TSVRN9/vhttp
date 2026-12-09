//! QC6-LIFT (ruling CIMPL-R1, carryover sc-qc6-recv-rec-steps): what `on_datagram` does to the budgeted chain's
//! recovery `rs`, stated over its view `SpecRecovery` so that `ConnApi`'s `conn_step_on_datagram` carries it.
//!
//! The call's recovery work is a chain of events in datagram order (`RxRecEv`), each one of RecoveryApi's step
//! relations (api/recovery.rs):
//! - a datagram on a path the connection did not have gives the path its slot (RFC 9000 §9, wt-6 D13);
//! - the first Handshake packet discards the Initial space (RFC 9001 §4.9.1);
//! - an ACK frame runs RFC 9002 A.7 on its space (`rec_ack_step`);
//! - a PATH_RESPONSE that validates a new path resets its slot (RFC 9000 §9.4).
//!
//! Soundness (`rx_rec_ev_ok`): every change of `rs` is such an event, drawn from the datagram. Completeness
//! (`rx_rec_complete`): the events the call owes are present, pinned by what the call leaves in the connection's view
//! (`RxRecReq`): every packet it recorded as received (RFC 9000 §13.1: a packet is acknowledged only once processed, so
//! a recorded packet is one whose frames were all handled; read from `RecvPns::received`, the history a space's discard
//! keeps, ruling CACK-R1) has an event for each of its ACK frames; a path it added has
//! its slot; a discarded Initial space has its discard; a path it validated by PATH_RESPONSE has its reset. A packet the
//! call stopped in (an error that closed the connection, or a frame that left it no longer Open) is not recorded, so its
//! ACK frames before the stop are covered by soundness only: the connection then sends nothing that recovery governs
//! (RFC 9000 §10.2).
//!
//! Every existential below is a value held by the sent-packet stores, which `SpecRecovery` does not hold; each names
//! the store-level relation of the same step that ties it down (recovery/spaces.rs, `RecSpaces`).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::*;
use crate::ack::SpecAck;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::ack::ack_contains;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::recovery::{
    rec_step_add_path, rec_step_discard, rec_step_loss_time, rec_step_newly, rec_step_push, rec_step_sample,
    rec_step_validated,
};
use crate::api_spec::conn_api::{SpecRecord, SpecRecovery};
use crate::datagram::SpecPlain;
use crate::frame::SpecFrame;

verus! {

/// One recovery event of a datagram's processing.
pub enum RxRecEv {
    /// The datagram's path `q`, new to the connection, gets its slot.
    AddPath(PathId),
    /// The Initial space is discarded (RFC 9001 §4.9.1), once Handshake packet `i` is recorded.
    DiscardInitial(nat),
    /// The ACK frame `j` of packet `i`.
    Ack(nat, nat),
    /// Path `q` validated by the PATH_RESPONSE frame `j` of packet `i` (RFC 9000 §9.4).
    Validated(PathId, nat, nat),
}

/// The events the call owes, read from the connection's view before (`old`) and after (`new`) the call.
pub struct RxRecReq {
    /// `(k, pn)`: packet `pn` of space `k` recorded as received by this call (`RecvPns::received`, which the Initial
    /// discard a Handshake packet triggers in the same call keeps; ruling CACK-R1).
    pub recorded: spec_fn((PacketKind, u64)) -> bool,
    /// The datagram's path was added.
    pub new_path: bool,
    /// The Initial space was live before the call and is not after it.
    pub discarded: bool,
    /// Paths validated by this call, other than the handshake path (validated by the handshake itself, RFC 9000
    /// §8.1, not by a PATH_RESPONSE).
    pub validated: spec_fn(PathId) -> bool,
}

/// The `j`-th frame of the `i`-th packet, if any.
pub open spec fn rx_frame(packets: Seq<SpecPlain>, i: nat, j: nat) -> Option<SpecFrame> {
    if i < packets.len() && j < packets[i as int].frames.len() {
        Some(packets[i as int].frames[j as int])
    } else {
        None
    }
}

/// The position in the datagram an event comes from: `AddPath` before every frame, `DiscardInitial(i)` after packet
/// `i`'s frames (it runs once the packet is recorded), an ACK or PATH_RESPONSE at its frame.
pub open spec fn rx_ev_pos(packets: Seq<SpecPlain>, e: RxRecEv) -> (int, int) {
    match e {
        RxRecEv::AddPath(_) => (-1, 0),
        RxRecEv::DiscardInitial(i) => (i as int, if i < packets.len() { packets[i as int].frames.len() as int } else { 0 }),
        RxRecEv::Ack(i, j) => (i as int, j as int),
        RxRecEv::Validated(_, i, j) => (i as int, j as int),
    }
}

/// `x` strictly before `y` in datagram order.
pub open spec fn pos_lt(x: (int, int), y: (int, int)) -> bool {
    x.0 < y.0 || (x.0 == y.0 && x.1 < y.1)
}

/// The events in datagram order: at strictly increasing positions (so at most one per position, `AddPath` first).
pub open spec fn rx_evs_in_order(packets: Seq<SpecPlain>, evs: Seq<RxRecEv>) -> bool {
    forall|x: int, y: int|
        0 <= x < y < evs.len() ==> pos_lt(rx_ev_pos(packets, #[trigger] evs[x]), rx_ev_pos(packets, #[trigger] evs[y]))
}

/// RFC 9002 A.7 (`OnAckReceived`) for an ACK frame `a` of space `k`, at the call's time `now`, with the peer's
/// `max_ack_delay` `mad`:
/// - the in-flight records the frame acknowledges move to the backlog as acknowledged batches, each record inside one
///   of the frame's ranges (`rec_acked_batches`);
/// - if none was newly acknowledged, nothing else changes (A.7 returns; ruling CIMPL-R2, RFC 9002 §6.2.1 read with
///   A.7: the backoff is reset by an acknowledgment of a new packet);
/// - else: an RTT sample when the Largest Acknowledged was newly acknowledged (§5.1), the PTO backoff reset (§6.2.1),
///   the loss pass (§6.1: a batch of lost records) and the space's loss time (§6.1.2).
pub open spec fn rec_ack_step(o: SpecRecovery, n: SpecRecovery, k: PacketKind, a: SpecAck, now: u64, mad: u64) -> bool {
    exists|m1: SpecRecovery, cnt: nat|
        {
            &&& #[trigger] rec_acked_batches(o, m1, k, a, cnt)
            &&& if cnt == 0 {
                n == o
            } else {
                rec_ack_after(m1, n, k, a, now, mad)
            }
        }
}

/// What follows the acknowledged batches when one record or more was newly acknowledged.
pub open spec fn rec_ack_after(m1: SpecRecovery, n: SpecRecovery, k: PacketKind, a: SpecAck, now: u64, mad: u64) -> bool {
    // `t`: the call's time clamped to the latest send (ruling QC6A2-R4). Tie: `t == max(now, RecSpaces::clock())`
    // (conn/rec_ack.rs `on_ack_frame_rs`); the clock is the stores' latest send time.
    exists|t: u64, m2: SpecRecovery, m3: SpecRecovery, m4: SpecRecovery|
        t >= now && #[trigger] rec_ack_chain(m1, m2, m3, m4, n, k, a, t, mad)
}

/// `rec_ack_after`'s chain at the clamped time `t`: the sample, the backoff reset, the loss pass, the loss time.
pub open spec fn rec_ack_chain(
    m1: SpecRecovery,
    m2: SpecRecovery,
    m3: SpecRecovery,
    m4: SpecRecovery,
    n: SpecRecovery,
    k: PacketKind,
    a: SpecAck,
    t: u64,
    mad: u64,
) -> bool {
    // `q`, `latest`: the Largest Acknowledged's path and `t` minus its send time. Tie: `RecSpaces::sent_time_b` finds
    // the record of `a.largest` in `store(k)` (its `time` and `path`), and the sample is taken iff it is there.
    &&& (m2 == m1 || exists|q: PathId, latest: u64| #[trigger] rec_step_sample(m1, m2, k, q, latest, a.delay, mad, t))
    &&& rec_step_newly(m2, m3)
    // `recs`: the records `on_lost_b` declares lost. Tie: `lost_cut(store(k).ents(), largest_acked, t, delay, n)`
    // (recovery/spaces.rs `on_lost_b`), the packet and time thresholds over the store's records.
    &&& (m4 == m3 || exists|recs: Seq<SpecRecord>| recs.len() > 0 && #[trigger] rec_step_push(m3, m4, k, true, recs))
    // `lt`: the space's next loss time. Tie: `loss_time_of(store(k), delay)` (`RecSpaces::loss_time_b`).
    &&& exists|lt: Option<u64>| #[trigger] rec_step_loss_time(m4, n, k, lt)
}

/// `rec_ack_step` at a time `t` (the clamped one, `max(now, clock)`) holds at any earlier `now`: the clamped time is
/// `rec_ack_after`'s witness.
pub proof fn lemma_rec_ack_step_now(o: SpecRecovery, n: SpecRecovery, k: PacketKind, a: SpecAck, t: u64, now: u64, mad: u64)
    requires
        rec_ack_step(o, n, k, a, t, mad),
        now <= t,
    ensures
        rec_ack_step(o, n, k, a, now, mad),
{
    let (m1, cnt) = choose|m1: SpecRecovery, cnt: nat| #[trigger] rec_acked_batches(o, m1, k, a, cnt) && if cnt == 0 {
        n == o
    } else {
        rec_ack_after(m1, n, k, a, t, mad)
    };
    if cnt > 0 {
        let (t2, m2, m3, m4) = choose|t2: u64, m2: SpecRecovery, m3: SpecRecovery, m4: SpecRecovery|
            t2 >= t && #[trigger] rec_ack_chain(m1, m2, m3, m4, n, k, a, t2, mad);
        assert(rec_ack_after(m1, n, k, a, now, mad));
    }
    assert(rec_acked_batches(o, m1, k, a, cnt));
}

/// `cnt` acknowledged batches of space `k` take `o` to `m`, each non-empty and each record inside one of `a`'s ranges
/// (RFC 9000 §13.2.3's ACK Ranges; RFC 9002 A.7 `DetectAndRemoveAckedPackets`). The batches' records are existential:
/// tie `range_cut(store(k).ents(), lo, hi, i, j)` (recovery/spaces.rs `on_ack_range_b`), the in-flight records of one
/// range of the frame.
pub open spec fn rec_acked_batches(o: SpecRecovery, m: SpecRecovery, k: PacketKind, a: SpecAck, cnt: nat) -> bool
    decreases cnt,
{
    if cnt == 0 {
        m == o
    } else {
        exists|mid: SpecRecovery, recs: Seq<SpecRecord>|
            {
                &&& rec_acked_batches(o, mid, k, a, (cnt - 1) as nat)
                &&& recs.len() > 0
                &&& forall|x: int| 0 <= x < recs.len() ==> ack_contains(a, #[trigger] recs[x].pn)
                &&& #[trigger] rec_step_push(mid, m, k, false, recs)
            }
    }
}

/// Event `e` takes `o` to `n`, drawn from the datagram (`path`, `packets`), at the call's time `now`, with the peer's
/// `max_ack_delay` `mad`.
pub open spec fn rx_rec_ev_ok(
    o: SpecRecovery,
    n: SpecRecovery,
    e: RxRecEv,
    path: PathId,
    packets: Seq<SpecPlain>,
    now: u64,
    mad: u64,
) -> bool {
    match e {
        RxRecEv::AddPath(q) => q == path && rec_step_add_path(o, n, q),
        // `nodes`: the Initial store's records. Tie: `RecSpaces::discard_b`'s `rec_step_discard(.., store(k).ents().len())`.
        RxRecEv::DiscardInitial(i) => i < packets.len() && packets[i as int].kind is Handshake
            && exists|nodes: nat| #[trigger] rec_step_discard(o, n, PacketKind::Initial, nodes),
        RxRecEv::Ack(i, j) => match rx_frame(packets, i, j) {
            Some(SpecFrame::Ack(a)) => rec_ack_step(o, n, packets[i as int].kind, a, now, mad),
            _ => false,
        },
        RxRecEv::Validated(q, i, j) => rx_frame(packets, i, j) matches Some(SpecFrame::PathResponse(_))
            && rec_step_validated(o, n, q),
    }
}

/// The events the call owes are among `evs`.
pub open spec fn rx_rec_complete(evs: Seq<RxRecEv>, path: PathId, packets: Seq<SpecPlain>, req: RxRecReq) -> bool {
    &&& req.new_path ==> evs.contains(RxRecEv::AddPath(path))
    &&& req.discarded ==> exists|i: nat| #[trigger] evs.contains(RxRecEv::DiscardInitial(i))
    &&& forall|k: PacketKind, pn: u64| #[trigger] (req.recorded)((k, pn)) ==> exists|i: int|
        {
            &&& 0 <= i < packets.len()
            &&& #[trigger] packets[i].kind == k
            &&& packets[i].pn == pn
            &&& forall|j: int| 0 <= j < packets[i].frames.len() && #[trigger] packets[i].frames[j] is Ack
                ==> evs.contains(RxRecEv::Ack(i as nat, j as nat))
        }
    &&& forall|q: PathId| #[trigger] (req.validated)(q) ==> exists|i: nat, j: nat|
        #[trigger] evs.contains(RxRecEv::Validated(q, i, j))
}

/// The chain `t` of recovery views through the events `evs`: from `o` to `n`, in datagram order, each event sound,
/// together complete.
pub open spec fn rx_rec_chain(
    o: SpecRecovery,
    n: SpecRecovery,
    evs: Seq<RxRecEv>,
    t: Seq<SpecRecovery>,
    path: PathId,
    packets: Seq<SpecPlain>,
    now: u64,
    mad: u64,
    req: RxRecReq,
) -> bool {
    &&& t.len() == evs.len() + 1
    &&& t[0] == o
    &&& t.last() == n
    &&& rx_evs_in_order(packets, evs)
    &&& forall|x: int| 0 <= x < evs.len() ==> rx_rec_ev_ok(t[x], t[x + 1], #[trigger] evs[x], path, packets, now, mad)
    &&& rx_rec_complete(evs, path, packets, req)
}

/// `on_datagram`'s recovery work: `rs` before and after (`None` on the pre-cutover chain, which has none), a chain of
/// events in datagram order, each sound and together complete.
#[verifier::opaque]
pub open spec fn rx_rec_steps(
    o: Option<SpecRecovery>,
    n: Option<SpecRecovery>,
    path: PathId,
    packets: Seq<SpecPlain>,
    now: u64,
    mad: u64,
    req: RxRecReq,
) -> bool {
    match (o, n) {
        (None, None) => true,
        (Some(o), Some(n)) => exists|evs: Seq<RxRecEv>, t: Seq<SpecRecovery>| #[trigger] rx_rec_chain(o, n, evs, t, path, packets, now, mad, req),
        _ => false,
    }
}

/// `rx_rec_steps`' body (it is opaque at the relation's level for the rlimit).
pub proof fn lemma_rx_rec_steps_unfold(
    o: Option<SpecRecovery>,
    n: Option<SpecRecovery>,
    path: PathId,
    packets: Seq<SpecPlain>,
    now: u64,
    mad: u64,
    req: RxRecReq,
)
    ensures
        rx_rec_steps(o, n, path, packets, now, mad, req) == match (o, n) {
            (None, None) => true,
            (Some(o), Some(n)) => exists|evs: Seq<RxRecEv>, t: Seq<SpecRecovery>| #[trigger] rx_rec_chain(o, n, evs, t, path, packets, now, mad, req),
            _ => false,
        },
{
    reveal(rx_rec_steps);
}

/// The call that owes nothing and does nothing to `rs` meets the relation (the empty chain): the relation is not
/// vacuous at an unchanged recovery.
pub proof fn lemma_rx_rec_steps_none(o: SpecRecovery, path: PathId, packets: Seq<SpecPlain>, now: u64, mad: u64)
    ensures
        rx_rec_steps(
            Some(o),
            Some(o),
            path,
            packets,
            now,
            mad,
            RxRecReq { recorded: |x: (PacketKind, u64)| false, new_path: false, discarded: false, validated: |q: PathId| false },
        ),
{
    let req = RxRecReq { recorded: |x: (PacketKind, u64)| false, new_path: false, discarded: false, validated: |q: PathId| false };
    lemma_rx_rec_steps_unfold(Some(o), Some(o), path, packets, now, mad, req);
    let evs = Seq::<RxRecEv>::empty();
    let t = seq![o];
    assert(t.last() == o);
    assert(rx_evs_in_order(packets, evs));
    assert(rx_rec_chain(o, o, evs, t, path, packets, now, mad, req));
}

impl Connection {
    /// The events `on_datagram` owes on `rs` (`RxRecReq`), read from the connection before (`old`) and after (`self`)
    /// the call on `path`.
    pub open(super) spec fn rx_rec_req(&self, old: Connection, path: PathId) -> RxRecReq {
        RxRecReq {
            recorded: |x: (PacketKind, u64)| self.recv(x.0).received().contains(x.1) && !old.recv(x.0).received().contains(x.1),
            new_path: !old.has_path(path) && self.has_path(path),
            discarded: old.live(PacketKind::Initial) && !self.live(PacketKind::Initial),
            validated: |q: PathId|
                q != old.hs_path && old.has_path(q) && !(old.paths.state_spec(q) is Validated)
                    && self.paths.state_spec(q) is Validated,
        }
    }
}

} // verus!

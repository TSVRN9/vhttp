//! QC6-LIFT (ruling CIMPL-R1): what `on_datagram` does to the budgeted chain's
//! recovery `rs`, stated over its view `SpecRecovery` so that `ConnApi`'s `conn_step_on_datagram` carries it.
//!
//! The call's recovery work is a chain of events in datagram order (`RxRecEv`), each one of RecoveryApi's step
//! relations (api/recovery.rs):
//! - a datagram on a path the connection did not have gives the path its slot (RFC 9000 §9, wt-6 D13);
//! - the first Handshake packet discards the Initial space (RFC 9001 §4.9.1);
//! - an ACK frame runs RFC 9002 A.7 on its space (`rec_ack_step`);
//! - a PATH_RESPONSE that validates a new path resets its slot (RFC 9000 §9.4);
//! - each packet recorded opens a new burst allowance (RFC 9002 §7.7; docs/design/burst-allowance.md).
//!
//! Soundness (`rx_rec_ev_ok`): every change of `rs` is such an event, drawn from the datagram. Completeness
//! (`rx_rec_complete`): the events the call owes are present, pinned by what the call leaves in the connection's view
//! (`RxRecReq`): every packet it recorded as received (RFC 9000 §13.1: a packet is acknowledged only once processed, so
//! a recorded packet is one whose frames were all handled; read from `RecvPns::received_pns`, the history a space's discard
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
    rec_step_burst_reset, rec_step_discard, rec_step_loss_time, rec_step_newly, rec_step_push, rec_step_sample,
    rec_step_validated, ack_delay_us,
};
use crate::api::recovery::AckTp;
use crate::api_spec::conn_api::{SpecRecord, SpecRecovery};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api_spec::ld_heard::{did_one, ld_acked, ld_on, space_kept};
use crate::api_spec::ld_run::{LdAct, LdRun};
use crate::datagram::SpecPlain;
use crate::frame::SpecFrame;

verus! {

broadcast use {crate::api_spec::ld_run::group_ld_grew, crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

/// One recovery event of a datagram's processing.
pub enum RxRecEv {
    /// The datagram's path `q`, new to the connection, gets its slot: a free one, or an evicted path's
    /// (`api_spec::evict::rec_path_in`).
    AddPath(PathId),
    /// The Initial space is discarded (RFC 9001 §4.9.1), once Handshake packet `i` is recorded, or once it ended the connection.
    DiscardInitial(nat),
    /// The ACK frame `j` of packet `i`.
    Ack(nat, nat),
    /// The PATH_CHALLENGE frame `j` of packet `i`: a response is owed (RFC 9000 §8.2.2). It leaves the recovery alone.
    Challenge(nat, nat),
    /// Path `q` validated by the PATH_RESPONSE frame `j` of packet `i` (RFC 9000 §9.4).
    Validated(PathId, nat, nat),
    /// A new burst allowance, once packet `i`, which authenticated, is recorded (RFC 9002 §7.7).
    Burst(nat),
    /// The connection moves to another path, at position `j` of packet `i` (`rx_moved_ok`). It leaves the recovery
    /// alone; no other event moves the active path.
    Moved(nat, nat),
}

/// The events the call owes, read from the connection's view before (`old`) and after (`new`) the call.
pub struct RxRecReq {
    /// `(k, pn)`: packet `pn` of space `k` recorded as received by this call (`RecvPns::received_pns`, which the Initial
    /// discard a Handshake packet triggers in the same call keeps; ruling CACK-R1).
    pub recorded: spec_fn((PacketKind, u64)) -> bool,
    /// The datagram's path was added.
    pub new_path: bool,
    /// The Initial space was live before the call and is not after it.
    pub discarded: bool,
    /// The connection is not open after the call.
    pub shut: bool,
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

/// Packet `i`'s number of frames.
pub open spec fn rx_frames_len(packets: Seq<SpecPlain>, i: nat) -> int {
    if i < packets.len() { packets[i as int].frames.len() as int } else { 0 }
}

/// The position in the datagram an event comes from: `AddPath` before every frame, `DiscardInitial(i)` then `Burst(i)`
/// after packet `i`'s frames (the packet is recorded between them), an ACK or PATH_RESPONSE at its frame.
pub open spec fn rx_ev_pos(packets: Seq<SpecPlain>, e: RxRecEv) -> (int, int) {
    match e {
        RxRecEv::AddPath(_) => (-1, 0),
        RxRecEv::DiscardInitial(i) => (i as int, rx_frames_len(packets, i)),
        RxRecEv::Burst(i) => (i as int, rx_frames_len(packets, i) + 1),
        RxRecEv::Ack(i, j) | RxRecEv::Challenge(i, j) => (i as int, j as int),
        RxRecEv::Validated(_, i, j) => (i as int, j as int),
        RxRecEv::Moved(i, j) => (i as int, j as int),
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
/// `max_ack_delay` `tp`:
/// - the in-flight records the frame acknowledges move to the backlog as acknowledged batches, each record inside one
///   of the frame's ranges (`rec_acked_batches`);
/// - if none was newly acknowledged, nothing else changes (A.7 returns; ruling CIMPL-R2, RFC 9002 §6.2.1 read with
///   A.7: the backoff is reset by an acknowledgment of a new packet);
/// - else: an RTT sample when the Largest Acknowledged was newly acknowledged (§5.1) on its path, only if it was sent in
///   the path's current epoch (RFC 9000 §9.4), the PTO backoff reset (§6.2.1), the loss pass (§6.1: a batch of lost
///   records) and the space's loss time (§6.1.2).
pub open spec fn rec_ack_step(o: SpecRecovery, n: SpecRecovery, k: PacketKind, a: SpecAck, now: u64, tp: AckTp) -> bool {
    exists|m1: SpecRecovery, cnt: nat|
        {
            &&& #[trigger] rec_acked_batches(o, m1, k, a, cnt)
            &&& if cnt == 0 {
                n == o
            } else {
                rec_ack_after(m1, n, k, a, now, tp, o.backlog.len())
            }
        }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-5.1
//# To avoid generating multiple RTT samples for a single packet, an ACK
//# frame SHOULD NOT be used to update RTT estimates if it does not newly
//# acknowledge the largest acknowledged packet.
//
//= https://www.rfc-editor.org/rfc/rfc9002#section-5.1
//# An RTT sample MUST NOT be generated on receiving an ACK frame that
//# does not newly acknowledge at least one ack-eliciting packet.
/// `s` is the Largest Acknowledged of `a`, ack-eliciting, and a record of an acknowledged batch the call pushed: at index `base` (the
/// backlog's length before the call) or later in `m`'s backlog.
pub open spec fn acked_largest(m: SpecRecovery, base: nat, a: SpecAck, s: SpecRecord) -> bool {
    &&& s.pn == a.largest
    &&& s.ack_eliciting
    &&& exists|i: int, x: int|
        base <= i < m.backlog.len() && 0 <= x < m.backlog[i].records.len() && #[trigger] m.backlog[i].records[x] == s
}

/// What follows the acknowledged batches (pushed from `base` on) when one record or more was newly acknowledged.
pub open spec fn rec_ack_after(m1: SpecRecovery, n: SpecRecovery, k: PacketKind, a: SpecAck, now: u64, tp: AckTp, base: nat) -> bool {
    // `t`: the call's time clamped to the latest send (ruling QC6A2-R4). Tie: `t == max(now, RecSpaces::clock())`
    // (conn/rec_ack.rs `on_ack_frame_rs`); the clock is the stores' latest send time.
    exists|t: u64, m2: SpecRecovery, m3: SpecRecovery, m4: SpecRecovery|
        t >= now && #[trigger] rec_ack_chain(m1, m2, m3, m4, n, k, a, t, tp, base)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.4
//# Packets sent on the old path MUST NOT contribute to
//# congestion control or RTT estimation for the new path.
/// `rec_ack_after`'s chain at the clamped time `t`: the sample (RTT half of RFC 9000 §9.4: never from a record of an
/// earlier epoch of its path), the backoff reset, the loss pass, the loss time.
pub open spec fn rec_ack_chain(
    m1: SpecRecovery,
    m2: SpecRecovery,
    m3: SpecRecovery,
    m4: SpecRecovery,
    n: SpecRecovery,
    k: PacketKind,
    a: SpecAck,
    t: u64,
    tp: AckTp,
    base: nat,
) -> bool {
    // The sample: from `s`, the Largest Acknowledged's record this call moved to the backlog, on its path, with `t`
    // minus its send time, and only if `s` was sent in the path's current epoch. Tie: `RecSpaces::sent_time_b` finds
    // the record of `a.largest` in `store(k)` (its `time`, `path` and `epoch`) before the ranges move it.
    &&& (m2 == m1 || exists|s: SpecRecord| #[trigger] acked_largest(m1, base, a, s) && s.epoch == m1.cc[s.path].epoch
        && rec_step_sample(m1, m2, k, s.path, crate::api::recovery::sub0(t, s.time), ack_delay_us(a.delay, tp.exp), tp.mad, t))
    &&& rec_step_newly(m2, m3, k, t)
    // `recs`: the records `on_lost_b` declares lost. Tie: `lost_cut(store(k).ents(), largest_acked, t, delay, n)`
    // (recovery/spaces.rs `on_lost_b`), the packet and time thresholds over the store's records.
    &&& (m4 == m3 || exists|recs: Seq<SpecRecord>| recs.len() > 0 && #[trigger] rec_step_push(m3, m4, k, true, recs, tp.mad))
    // `lt`: the space's next loss time. Tie: `loss_time_of(store(k), delay)` (`RecSpaces::loss_time_b`).
    &&& exists|lt: Option<u64>| #[trigger] rec_step_loss_time(m4, n, k, lt)
}

/// `rec_ack_step` at a time `t` (the clamped one, `max(now, clock)`) holds at any earlier `now`: the clamped time is
/// `rec_ack_after`'s witness.
pub proof fn lemma_rec_ack_step_now(o: SpecRecovery, n: SpecRecovery, k: PacketKind, a: SpecAck, t: u64, now: u64, tp: AckTp)
    requires
        rec_ack_step(o, n, k, a, t, tp),
        now <= t,
    ensures
        rec_ack_step(o, n, k, a, now, tp),
{
    let (m1, cnt) = choose|m1: SpecRecovery, cnt: nat| #[trigger] rec_acked_batches(o, m1, k, a, cnt) && if cnt == 0 {
        n == o
    } else {
        rec_ack_after(m1, n, k, a, t, tp, o.backlog.len())
    };
    if cnt > 0 {
        let (t2, m2, m3, m4) = choose|t2: u64, m2: SpecRecovery, m3: SpecRecovery, m4: SpecRecovery|
            t2 >= t && #[trigger] rec_ack_chain(m1, m2, m3, m4, n, k, a, t2, tp, o.backlog.len());
        assert(rec_ack_after(m1, n, k, a, now, tp, o.backlog.len()));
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
                &&& #[trigger] rec_step_push(mid, m, k, false, recs, 0)
            }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3
//# An endpoint only changes the address to which it sends packets in
//# response to the highest-numbered non-probing packet.
/// A packet that may move the connection to the path it came on: 1-RTT and not probing (§9.1, `frames_probe`).
pub open spec fn rx_moves(p: SpecPlain) -> bool {
    p.kind is OneRtt && !crate::api_spec::conn_paths::frames_probe(p.frames)
}

/// The recovery, its history, and the path the connection sends on.
pub struct RecSt {
    pub v: SpecRecovery,
    pub ld: LdRun,
    pub active: PathId,
}

/// `Moved(i, j)` takes `o` to `n` on the datagram (`path`, `packets`): at frame `j` of packet `i`, a NEW_CONNECTION_ID
/// that retired the active path's connection ID (RFC 9000 §5.1.2), or past the packet's record: to the path the
/// datagram came on (§9.3), or where the split of an ID of the peer's that two addresses shared (§9.5) left the
/// connection, the active path having lost it with no other unused (`Connection::none_robbed`, which bounds that move;
/// `n.active` is that path or the one the packet came on, if both happen).
pub open spec fn rx_moved_ok(o: RecSt, n: RecSt, i: nat, j: nat, path: PathId, packets: Seq<SpecPlain>) -> bool {
    &&& n.v == o.v
    &&& n.ld == o.ld
    &&& i < packets.len()
    // RFC 9000 §12.4: either way the datagram has a 1-RTT packet.
    &&& has_short(packets)
    &&& (rx_frame(packets, i, j) matches Some(SpecFrame::NewConnectionId { .. }))
        || j == rx_frames_len(packets, i) + 2
}

/// Event `e` takes `o` to `n`, drawn from the datagram (`path`, `packets`), at the call's time `now`, with the peer's
/// `max_ack_delay` `tp`.
pub open spec fn rx_rec_ev_ok(
    o: RecSt,
    n: RecSt,
    e: RxRecEv,
    path: PathId,
    packets: Seq<SpecPlain>,
    now: u64,
    tp: AckTp,
    at: PathId,
) -> bool {
    &&& !(e is Moved) ==> n.active == o.active
    &&& match e {
        RxRecEv::AddPath(q) => {
            let s = crate::api_spec::evict::path_slot(q);
            &&& q == path && crate::api_spec::evict::rec_path_in(o.v, n.v, q)
            &&& did_one(o.ld, n.ld, LdAct::Path { q: s }) || did_one(o.ld, n.ld, LdAct::Reset { q: s })
        },
        // `nodes`: the Initial store's records. Tie: `RecSpaces::discard_b`'s `rec_step_discard(.., store(k).ents().len())`.
        RxRecEv::DiscardInitial(i) => i < packets.len() && packets[i as int].kind is Handshake
            && exists|nodes: nat| #[trigger] rec_step_discard(o.v, n.v, PacketKind::Initial, nodes)
            && did_one(o.ld, n.ld, LdAct::Discard { k: PacketKind::Initial }),
        RxRecEv::Ack(i, j) => match rx_frame(packets, i, j) {
            Some(SpecFrame::Ack(a)) => rec_ack_step(o.v, n.v, packets[i as int].kind, a, now, tp)
                && ld_acked(o.ld, n.ld, packets[i as int].kind, a, now, tp) && space_kept(o.ld, packets[i as int].kind)
                // RFC 9002 §6.1.2: the time threshold is that of the path `at`, the one active as the datagram arrived: a NEW_CONNECTION_ID that
                // moves the connection between two frames (RFC 9000 §5.1.2) does not move the threshold under the next one.
                && ld_on(o.ld, n.ld, crate::api_spec::evict::path_slot(at)),
            _ => false,
        },
        RxRecEv::Challenge(i, j) => rx_frame(packets, i, j) matches Some(SpecFrame::PathChallenge(_)) && n == o,
        RxRecEv::Validated(q, i, j) => rx_frame(packets, i, j) matches Some(SpecFrame::PathResponse(_))
            && rec_step_validated(o.v, n.v, crate::api_spec::evict::path_slot(q))
            && did_one(o.ld, n.ld, LdAct::Reset { q: crate::api_spec::evict::path_slot(q) }),
        RxRecEv::Burst(i) => i < packets.len() && rec_step_burst_reset(o.v, n.v) && did_one(o.ld, n.ld, LdAct::Burst),
        RxRecEv::Moved(i, j) => rx_moved_ok(o, n, i, j, path, packets),
    }
}

/// An event that runs once its packet is recorded does so for a packet this call recorded: a packet dropped, a
/// duplicate, or one whose frame failed opens no allowance. The Initial space also goes with a Handshake packet that ended the
/// connection, which is not recorded.
pub open spec fn rx_ev_recorded(e: RxRecEv, packets: Seq<SpecPlain>, req: RxRecReq) -> bool {
    match e {
        RxRecEv::Burst(i) => i < packets.len() && (req.recorded)((packets[i as int].kind, packets[i as int].pn)),
        RxRecEv::DiscardInitial(i) => i < packets.len() && ((req.recorded)((packets[i as int].kind, packets[i as int].pn))
            || (req.shut && req.discarded)),
        // A path's slot only for a path the call added.
        RxRecEv::AddPath(_) => req.new_path,
        _ => true,
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-7.7
//# Senders MUST either use pacing or limit such bursts.
/// The burst allowance over the call, exactly: a new one iff the call recorded a packet (one that authenticated, passed
/// the gate and was processed) or the packet that ended the connection took the Initial space with it (RFC 9002 §6.4), else as it was.
pub open spec fn rx_burst_step(o: Option<SpecRecovery>, n: Option<SpecRecovery>, req: RxRecReq) -> bool {
    match (o, n) {
        (Some(v), Some(w)) => w.burst_sent == if (req.shut && req.discarded) || exists|x: (PacketKind, u64)| #[trigger] (req.recorded)(x) {
            0
        } else {
            v.burst_sent
        },
        _ => true,
    }
}

/// A frame processed has its event, if it is one of the kinds that owe one: an ACK, a PATH_CHALLENGE.
pub open spec fn rx_frame_has(evs: Seq<RxRecEv>, f: SpecFrame, i: nat, j: nat) -> bool {
    &&& f is Ack ==> evs.contains(RxRecEv::Ack(i, j))
    &&& f is PathChallenge ==> evs.contains(RxRecEv::Challenge(i, j))
}

/// The events the call owes are among `evs`, and those that follow a record follow one.
pub open spec fn rx_rec_complete(evs: Seq<RxRecEv>, path: PathId, packets: Seq<SpecPlain>, req: RxRecReq) -> bool {
    &&& req.new_path ==> evs.contains(RxRecEv::AddPath(path))
    &&& req.discarded ==> exists|i: nat| #[trigger] evs.contains(RxRecEv::DiscardInitial(i))
    &&& forall|k: PacketKind, pn: u64| #[trigger] (req.recorded)((k, pn)) ==> exists|i: int|
        {
            &&& 0 <= i < packets.len()
            &&& #[trigger] packets[i].kind == k
            &&& packets[i].pn == pn
            &&& forall|j: int| 0 <= j < packets[i].frames.len() ==> rx_frame_has(evs, #[trigger] packets[i].frames[j], i as nat, j as nat)
            &&& evs.contains(RxRecEv::Burst(i as nat))
        }
    &&& forall|e: RxRecEv| #[trigger] evs.contains(e) ==> rx_ev_recorded(e, packets, req)
    &&& forall|q: PathId| #[trigger] (req.validated)(q) ==> exists|i: nat, j: nat|
        #[trigger] evs.contains(RxRecEv::Validated(q, i, j))
}

/// The chain `t` of recovery views through the events `evs`: from `o` to `n`, in datagram order, each event sound,
/// together complete.
pub open spec fn rx_rec_chain(
    o: RecSt,
    n: RecSt,
    evs: Seq<RxRecEv>,
    t: Seq<RecSt>,
    path: PathId,
    packets: Seq<SpecPlain>,
    now: u64,
    tp: AckTp,
    at: PathId,
    req: RxRecReq,
) -> bool {
    &&& t.len() == evs.len() + 1
    &&& t[0] == o
    &&& t.last() == n
    &&& rx_evs_in_order(packets, evs)
    &&& forall|x: int| 0 <= x < evs.len() ==> rx_rec_ev_ok(t[x], t[x + 1], #[trigger] evs[x], path, packets, now, tp, at)
    &&& rx_rec_complete(evs, path, packets, req)
}

/// `on_datagram`'s recovery work: `rs` before and after (`None` on the pre-cutover chain, which has none), a chain of
/// events in datagram order, each sound and together complete.
#[verifier::opaque]
pub open spec fn rx_rec_steps(
    o: Option<SpecRecovery>,
    n: Option<SpecRecovery>,
    ol: LdRun,
    nl: LdRun,
    path: PathId,
    packets: Seq<SpecPlain>,
    now: u64,
    tp: AckTp,
    req: RxRecReq,
    w: RxPaths,
) -> bool {
    match (o, n) {
        (None, None) => true,
        (Some(o), Some(n)) => exists|evs: Seq<RxRecEv>, t: Seq<RecSt>| #[trigger] rx_rec_chain(RecSt { v: o, ld: ol, active: w.a.active_spec() }, RecSt { v: n, ld: nl, active: w.b.active_spec() }, evs, t, path, packets, now, tp, w.a.active_spec(), req)
            && rx_paths_ok(w, evs, path, packets, now, tp),
        _ => false,
    }
}

/// `rx_rec_steps`' body (it is opaque at the relation's level for the rlimit).
pub proof fn lemma_rx_rec_steps_unfold(
    o: Option<SpecRecovery>,
    n: Option<SpecRecovery>,
    ol: LdRun,
    nl: LdRun,
    path: PathId,
    packets: Seq<SpecPlain>,
    now: u64,
    tp: AckTp,
    req: RxRecReq,
    w: RxPaths,
)
    ensures
        rx_rec_steps(o, n, ol, nl, path, packets, now, tp, req, w) == match (o, n) {
            (None, None) => true,
            (Some(o), Some(n)) => exists|evs: Seq<RxRecEv>, t: Seq<RecSt>| #[trigger] rx_rec_chain(RecSt { v: o, ld: ol, active: w.a.active_spec() }, RecSt { v: n, ld: nl, active: w.b.active_spec() }, evs, t, path, packets, now, tp, w.a.active_spec(), req)
            && rx_paths_ok(w, evs, path, packets, now, tp),
            _ => false,
        },
{
    reveal(rx_rec_steps);
}

/// A packet recorded is one of the datagram's.
pub proof fn lemma_recorded_among(
    o: RecSt,
    n: RecSt,
    path: PathId,
    packets: Seq<SpecPlain>,
    now: u64,
    tp: AckTp,
    req: RxRecReq,
    w: RxPaths,
    k: PacketKind,
    pn: u64,
)
    requires
        rx_rec_steps(Some(o.v), Some(n.v), o.ld, n.ld, path, packets, now, tp, req, w),
        o.active == w.a.active_spec(),
        n.active == w.b.active_spec(),
        (req.recorded)((k, pn)),
    ensures
        exists|i: int| 0 <= i < packets.len() && (#[trigger] packets[i]).kind == k,
{
    let at = w.a.active_spec();
    lemma_rx_rec_steps_unfold(Some(o.v), Some(n.v), o.ld, n.ld, path, packets, now, tp, req, w);
    let (evs, t) = choose|evs: Seq<RxRecEv>, t: Seq<RecSt>| #[trigger] rx_rec_chain(o, n, evs, t, path, packets, now, tp, at, req)
        && rx_paths_ok(w, evs, path, packets, now, tp);
    assert(rx_rec_complete(evs, path, packets, req));
}

impl Connection {
    /// `on_datagram` processes a Handshake packet only if the datagram has one (RFC 9001 §4.9.1).
    pub(super) proof fn lemma_hs_moved(o: Connection, c: Connection, path: PathId, packets: Seq<SpecPlain>, now: u64, tp: AckTp, w: RxPaths)
        requires
            Connection::dgram_out(o, c),
            rx_rec_steps(o.rs_view(), c.rs_view(), o.ld_run(), c.ld_run(), path, packets, now, tp, c.rx_rec_req(o, path), w),
            exists|took: Seq<bool>, e: Option<(u64, SpecPlain)>| took.len() == packets.len() && #[trigger] c.dgram_in(o, packets, took, e),
        ensures
            crate::api_spec::crypto_log::hs_moved_by(o.view_spec(), c.view_spec(), packets),
    {
        reveal(Connection::dgram_frame);
        reveal(Connection::dgram_in);
        if forall|i: int| 0 <= i < packets.len() ==> !((#[trigger] packets[i]).kind is Handshake) {
            let a = o.recv_h.received_pns();
            let b = c.recv_h.received_pns();
            assert forall|pn: u64| b.contains(pn) implies a.contains(pn) by {
                if !a.contains(pn) {
                    assert(c.recv(PacketKind::Handshake).received_pns().contains(pn)
                        && !o.recv(PacketKind::Handshake).received_pns().contains(pn));
                    lemma_recorded_among(o.rec_st(), c.rec_st(), path, packets, now, tp, c.rx_rec_req(o, path),
                        w, PacketKind::Handshake, pn);
                }
            }
        }
    }
}

/// Every event but a new allowance and a discard (which opens one, `rec_step_discard`) keeps the burst counted.
proof fn lemma_ev_burst(o: RecSt, n: RecSt, e: RxRecEv, path: PathId, packets: Seq<SpecPlain>, now: u64, tp: AckTp, at: PathId)
    requires
        rx_rec_ev_ok(o, n, e, path, packets, now, tp, at),
    ensures
        n.v.burst_sent == if e is Burst || e is DiscardInitial { 0 } else { o.v.burst_sent },
{
    if let RxRecEv::Ack(i, j) = e {
        let a = rx_frame(packets, i, j)->0->Ack_0;
        let k = packets[i as int].kind;
        let (m1, cnt) = choose|m1: SpecRecovery, cnt: nat| #[trigger] rec_acked_batches(o.v, m1, k, a, cnt) && if cnt == 0 {
            n.v == o.v
        } else {
            rec_ack_after(m1, n.v, k, a, now, tp, o.v.backlog.len())
        };
        lemma_batches_burst(o.v, m1, k, a, cnt);
    }
}

/// Acknowledged batches keep the burst counted.
proof fn lemma_batches_burst(o: SpecRecovery, m: SpecRecovery, k: PacketKind, a: SpecAck, cnt: nat)
    requires
        rec_acked_batches(o, m, k, a, cnt),
    ensures
        m.burst_sent == o.burst_sent,
    decreases cnt,
{
    if cnt > 0 {
        let (mid, recs) = choose|mid: SpecRecovery, recs: Seq<SpecRecord>|
            {
                &&& rec_acked_batches(o, mid, k, a, (cnt - 1) as nat)
                &&& recs.len() > 0
                &&& forall|x: int| 0 <= x < recs.len() ==> ack_contains(a, #[trigger] recs[x].pn)
                &&& #[trigger] rec_step_push(mid, m, k, false, recs, 0)
            };
        lemma_batches_burst(o, mid, k, a, (cnt - 1) as nat);
    }
}

/// The chain's burst after its first `x` events: 0 from the first new allowance on.
proof fn lemma_chain_burst(o: RecSt, n: RecSt, evs: Seq<RxRecEv>, t: Seq<RecSt>, path: PathId, packets: Seq<SpecPlain>, now: u64, tp: AckTp, at: PathId, req: RxRecReq, x: int)
    requires
        rx_rec_chain(o, n, evs, t, path, packets, now, tp, at, req),
        0 <= x <= evs.len(),
    ensures
        t[x].v.burst_sent == if exists|y: int| 0 <= y < x && ((#[trigger] evs[y]) is Burst || evs[y] is DiscardInitial) {
            0
        } else {
            o.v.burst_sent
        },
    decreases x,
{
    if x > 0 {
        lemma_chain_burst(o, n, evs, t, path, packets, now, tp, at, req, x - 1);
        lemma_ev_burst(t[x - 1], t[x], evs[x - 1], path, packets, now, tp, at);
        if exists|y: int| 0 <= y < x - 1 && ((#[trigger] evs[y]) is Burst || evs[y] is DiscardInitial) {
            let y = choose|y: int| 0 <= y < x - 1 && ((#[trigger] evs[y]) is Burst || evs[y] is DiscardInitial);
            assert(0 <= y < x && (evs[y] is Burst || evs[y] is DiscardInitial));
        }
    }
}

/// `rx_rec_steps` pins the burst allowance (`rx_burst_step`).
pub proof fn lemma_rx_burst(o: Option<SpecRecovery>, n: Option<SpecRecovery>, ol: LdRun, nl: LdRun, path: PathId, packets: Seq<SpecPlain>, now: u64, tp: AckTp, req: RxRecReq, w: RxPaths)
    requires
        rx_rec_steps(o, n, ol, nl, path, packets, now, tp, req, w),
    ensures
        rx_burst_step(o, n, req),
{
    let at = w.a.active_spec();
    lemma_rx_rec_steps_unfold(o, n, ol, nl, path, packets, now, tp, req, w);
    if o is Some && n is Some {
        let (v, u) = (RecSt { v: o->0, ld: ol, active: w.a.active_spec() }, RecSt { v: n->0, ld: nl, active: w.b.active_spec() });
        let (evs, t) = choose|evs: Seq<RxRecEv>, t: Seq<RecSt>| #[trigger] rx_rec_chain(v, u, evs, t, path, packets, now, tp, at, req)
            && rx_paths_ok(w, evs, path, packets, now, tp);
        let l = evs.len() as int;
        lemma_chain_burst(v, u, evs, t, path, packets, now, tp, at, req, l);
        assert(t[l] == u);
        if exists|x: (PacketKind, u64)| #[trigger] (req.recorded)(x) {
            let x = choose|x: (PacketKind, u64)| #[trigger] (req.recorded)(x);
            assert((req.recorded)((x.0, x.1)));
            let i = choose|i: int|
                {
                    &&& 0 <= i < packets.len()
                    &&& #[trigger] packets[i].kind == x.0
                    &&& packets[i].pn == x.1
                    &&& forall|j: int| 0 <= j < packets[i].frames.len() ==> rx_frame_has(evs, #[trigger] packets[i].frames[j], i as nat, j as nat)
                    &&& evs.contains(RxRecEv::Burst(i as nat))
                };
            let y = choose|y: int| 0 <= y < evs.len() && evs[y] == RxRecEv::Burst(i as nat);
            assert(evs[y] is Burst);
        } else if req.shut && req.discarded {
            let i = choose|i: nat| #[trigger] evs.contains(RxRecEv::DiscardInitial(i));
            let y = choose|y: int| 0 <= y < evs.len() && evs[y] == RxRecEv::DiscardInitial(i);
            assert(evs[y] is DiscardInitial);
        } else if exists|y: int| 0 <= y < l && ((#[trigger] evs[y]) is Burst || evs[y] is DiscardInitial) {
            let y = choose|y: int| 0 <= y < l && ((#[trigger] evs[y]) is Burst || evs[y] is DiscardInitial);
            assert(evs.contains(evs[y]));
            assert(rx_ev_recorded(evs[y], packets, req));
            assert(false);
        }
    }
}

/// The call that owes no event and leaves `rs` as it was meets the relation (the empty chain): the relation is not
/// vacuous at an unchanged recovery (ConnApi's witnesses, api_spec/conn_vocab/sat.rs).
pub proof fn lemma_rx_rec_steps_quiet(
    o: Option<SpecRecovery>,
    l: LdRun,
    path: PathId,
    packets: Seq<SpecPlain>,
    now: u64,
    tp: AckTp,
    req: RxRecReq,
    w: RxPaths,
)
    requires
        !req.new_path,
        !req.discarded,
        forall|x: (PacketKind, u64)| !#[trigger] (req.recorded)(x),
        forall|q: PathId| !#[trigger] (req.validated)(q),
        rx_paths_ok(w, Seq::empty(), path, packets, now, tp),
        w.b.active_spec() == w.a.active_spec(),
    ensures
        rx_rec_steps(o, o, l, l, path, packets, now, tp, req, w),
{
    let at = w.a.active_spec();
    lemma_rx_rec_steps_unfold(o, o, l, l, path, packets, now, tp, req, w);
    if let Some(v) = o {
        let r = RecSt { v, ld: l, active: w.a.active_spec() };
        let evs = Seq::<RxRecEv>::empty();
        let t = seq![r];
        assert(t.last() == r);
        assert(rx_evs_in_order(packets, evs));
        assert(rx_rec_complete(evs, path, packets, req));
        assert(rx_rec_chain(r, r, evs, t, path, packets, now, tp, at, req));
    }
}

impl Connection {
    /// The paths' step of a call on a datagram of `len` bytes with the random bytes `rand`, from `old` to `self`.
    pub open(super) spec fn rx_paths(&self, old: Connection, len: nat, rand: Seq<u8>) -> RxPaths {
        RxPaths { a: old.paths, b: self.paths, hs: old.hs_path, len, rand, first: true }
    }

    /// The events `on_datagram` owes on `rs` (`RxRecReq`), read from the connection before (`old`) and after (`self`)
    /// the call on `path`.
    pub open(super) spec fn rx_rec_req(&self, old: Connection, path: PathId) -> RxRecReq {
        RxRecReq {
            recorded: |x: (PacketKind, u64)| self.recv(x.0).received_pns().contains(x.1) && !old.recv(x.0).received_pns().contains(x.1),
            new_path: !old.has_path(path) && self.has_path(path),
            discarded: old.live(PacketKind::Initial) && !self.live(PacketKind::Initial),
            shut: !(self.phase_spec() is Open),
            validated: |q: PathId|
                q != old.hs_path && old.has_path(q) && !(old.paths.state_spec(q) is Validated)
                    && self.paths.state_spec(q) is Validated,
        }
    }
}

// ---------------------------------------------------------------------------------------------------------------------
// The threading through rx.rs (CONN-ACK): segments of the event chain, from one frame to the whole datagram.
// ---------------------------------------------------------------------------------------------------------------------

/// The datagram's fixed inputs to its recovery events: its path, its packets, the call's time and the peer's ACK
/// parameters.
pub struct RxCx {
    pub path: PathId,
    pub packets: Seq<SpecPlain>,
    pub now: u64,
    pub tp: AckTp,
    /// The path active as the datagram arrived: whose time threshold its ACK frames' loss passes use.
    pub at: PathId,
    /// The datagram's length and the call's random bytes: what the paths' step reads (`api_spec::path_heard`).
    pub len: nat,
    pub rand: Seq<u8>,
}

/// The path table before and after the call, the handshake's path, and what the paths' step reads of the call.
pub struct RxPaths {
    pub a: Paths,
    pub b: Paths,
    pub hs: PathId,
    pub len: nat,
    pub rand: Seq<u8>,
    /// This is the datagram's first pass, which counts its bytes (RFC 9000 §8.1); a further one (`api_spec::passes`) counts them only on a
    /// path it adds.
    pub first: bool,
}

/// One of `ps` is a 1-RTT packet.
pub open spec fn has_short(ps: Seq<SpecPlain>) -> bool {
    exists|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).kind is OneRtt
}

/// `w` for the datagram's first pass, or for a further one.
pub open spec fn paths_in(w: RxPaths, first: bool) -> RxPaths {
    if first {
        w
    } else {
        RxPaths { first: false, ..w }
    }
}

/// The paths' step over the datagram whose packets' work is `evs` (RFC 9000 §8, §9).
pub open spec fn rx_paths_ok(w: RxPaths, evs: Seq<RxRecEv>, path: PathId, packets: Seq<SpecPlain>, now: u64, tp: AckTp) -> bool {
    &&& crate::api_spec::path_heard::paths_heard(w.a, w.b, evs, w.hs, RxCx { path, packets, now, tp, at: w.a.active_spec(), len: w.len, rand: w.rand }, w.first)
    // RFC 9000 §9.4: what is reset is the state of a path whose trace says why.
    &&& crate::api_spec::path_reset::resets_traced(w.a, w.b, evs, packets)
}

/// `t` is a chain of the recovery and its history from `o` to `n` through the events `evs`, each sound.
pub open spec fn rx_sound_t(o: RecSt, n: RecSt, evs: Seq<RxRecEv>, t: Seq<RecSt>, cx: RxCx) -> bool {
    &&& t.len() == evs.len() + 1
    &&& t[0] == o
    &&& t.last() == n
    &&& forall|x: int| 0 <= x < evs.len() ==> rx_rec_ev_ok(t[x], t[x + 1], #[trigger] evs[x], cx.path, cx.packets, cx.now, cx.tp, cx.at)
}

/// The events `evs` take `o` to `n`, each sound.
pub open spec fn rx_sound(o: RecSt, n: RecSt, evs: Seq<RxRecEv>, cx: RxCx) -> bool {
    exists|t: Seq<RecSt>| #[trigger] rx_sound_t(o, n, evs, t, cx)
}

/// Every event of `e1` comes before every event of `e2` in datagram order.
pub open spec fn rx_evs_before(packets: Seq<SpecPlain>, e1: Seq<RxRecEv>, e2: Seq<RxRecEv>) -> bool {
    forall|x: int, y: int|
        0 <= x < e1.len() && 0 <= y < e2.len() ==> pos_lt(rx_ev_pos(packets, #[trigger] e1[x]), rx_ev_pos(packets, #[trigger] e2[y]))
}

/// Packet `i`'s ACK frames each have their event in `evs`.
pub open spec fn rx_acks_in(evs: Seq<RxRecEv>, packets: Seq<SpecPlain>, i: int) -> bool {
    forall|j: int| 0 <= j < packets[i].frames.len() ==> rx_frame_has(evs, #[trigger] packets[i].frames[j], i as nat, j as nat)
}

pub proof fn lemma_sound_nil(o: RecSt, cx: RxCx)
    ensures
        rx_sound(o, o, Seq::<RxRecEv>::empty(), cx),
{
    let t = seq![o];
    assert(t.last() == o);
    assert(rx_sound_t(o, o, Seq::<RxRecEv>::empty(), t, cx));
}

pub proof fn lemma_sound_one(o: RecSt, n: RecSt, e: RxRecEv, cx: RxCx)
    requires
        rx_rec_ev_ok(o, n, e, cx.path, cx.packets, cx.now, cx.tp, cx.at),
    ensures
        rx_sound(o, n, seq![e], cx),
{
    let t = seq![o, n];
    assert(t.last() == n);
    assert(seq![e][0] == e);
    assert(rx_sound_t(o, n, seq![e], t, cx));
}

pub proof fn lemma_sound_cat(o: RecSt, m: RecSt, n: RecSt, e1: Seq<RxRecEv>, e2: Seq<RxRecEv>, cx: RxCx)
    requires
        rx_sound(o, m, e1, cx),
        rx_sound(m, n, e2, cx),
    ensures
        rx_sound(o, n, e1 + e2, cx),
{
    let t1 = choose|t: Seq<RecSt>| #[trigger] rx_sound_t(o, m, e1, t, cx);
    let t2 = choose|t: Seq<RecSt>| #[trigger] rx_sound_t(m, n, e2, t, cx);
    let t = t1 + t2.skip(1);
    let e = e1 + e2;
    assert(t.len() == e.len() + 1);
    assert(t[0] == o);
    assert(t.last() == n) by {
        if e2.len() == 0 {
            assert(t[t.len() - 1] == t1[t1.len() - 1]);
        } else {
            assert(t[t.len() - 1] == t2[t2.len() - 1]);
        }
    }
    assert forall|x: int| 0 <= x < e.len() implies rx_rec_ev_ok(t[x], t[x + 1], #[trigger] e[x], cx.path, cx.packets, cx.now, cx.tp, cx.at) by {
        if x < e1.len() {
            assert(e[x] == e1[x]);
            assert(t[x] == t1[x]);
            assert(t[x + 1] == t1[x + 1]);
        } else {
            let y = x - e1.len();
            assert(e[x] == e2[y]);
            assert(t[x] == t2[y]) by {
                if y == 0 {
                    assert(t[x] == t1[t1.len() - 1]);
                }
            }
            assert(t[x + 1] == t2[y + 1]);
        }
    }
    assert(rx_sound_t(o, n, e, t, cx));
}

pub proof fn lemma_order_cat(packets: Seq<SpecPlain>, e1: Seq<RxRecEv>, e2: Seq<RxRecEv>)
    requires
        rx_evs_in_order(packets, e1),
        rx_evs_in_order(packets, e2),
        rx_evs_before(packets, e1, e2),
    ensures
        rx_evs_in_order(packets, e1 + e2),
{
    let e = e1 + e2;
    assert forall|x: int, y: int| 0 <= x < y < e.len() implies pos_lt(rx_ev_pos(packets, #[trigger] e[x]), rx_ev_pos(packets, #[trigger] e[y])) by {
        if y < e1.len() {
            assert(e[x] == e1[x] && e[y] == e1[y]);
        } else if x < e1.len() {
            assert(e[x] == e1[x] && e[y] == e2[y - e1.len()]);
        } else {
            assert(e[x] == e2[x - e1.len()] && e[y] == e2[y - e1.len()]);
        }
    }
}

/// The events of `e1 + e2` are those of `e1` and of `e2`.
pub proof fn lemma_contains_cat(e1: Seq<RxRecEv>, e2: Seq<RxRecEv>)
    ensures
        forall|v: RxRecEv| #[trigger] (e1 + e2).contains(v) <==> e1.contains(v) || e2.contains(v),
{
    assert forall|v: RxRecEv| #[trigger] (e1 + e2).contains(v) implies e1.contains(v) || e2.contains(v) by {
        let i = choose|i: int| 0 <= i < (e1 + e2).len() && (e1 + e2)[i] == v;
        if i < e1.len() {
            assert(e1[i] == v);
        } else {
            assert(e2[i - e1.len()] == v);
        }
    }
    assert forall|v: RxRecEv| e1.contains(v) || e2.contains(v) implies #[trigger] (e1 + e2).contains(v) by {
        if e1.contains(v) {
            let i = choose|i: int| 0 <= i < e1.len() && e1[i] == v;
            assert((e1 + e2)[i] == v);
        } else {
            let i = choose|i: int| 0 <= i < e2.len() && e2[i] == v;
            assert((e1 + e2)[e1.len() + i] == v);
        }
    }
}

/// Completeness for the same requirements stated twice.
pub proof fn lemma_complete_as(e: Seq<RxRecEv>, path: PathId, packets: Seq<SpecPlain>, r1: RxRecReq, r: RxRecReq)
    requires
        rx_rec_complete(e, path, packets, r1),
        r.new_path == r1.new_path,
        r.discarded == r1.discarded,
        r.shut == r1.shut,
        forall|x: (PacketKind, u64)| #[trigger] (r.recorded)(x) <==> (r1.recorded)(x),
        forall|q: PathId| #[trigger] (r.validated)(q) ==> (r1.validated)(q),
    ensures
        rx_rec_complete(e, path, packets, r),
{
    assert forall|v: RxRecEv| #[trigger] e.contains(v) implies rx_ev_recorded(v, packets, r) by {
        assert(rx_ev_recorded(v, packets, r1));
    }
    assert forall|k: PacketKind, pn: u64| #[trigger] (r.recorded)((k, pn)) implies (r1.recorded)((k, pn)) by {}
}

/// Completeness composes: what `r` owes, `r1` or `r2` owed, `e1` and `e2` cover.
pub proof fn lemma_complete_cat(e1: Seq<RxRecEv>, e2: Seq<RxRecEv>, path: PathId, packets: Seq<SpecPlain>, r1: RxRecReq, r2: RxRecReq, r: RxRecReq)
    requires
        rx_rec_complete(e1, path, packets, r1),
        rx_rec_complete(e2, path, packets, r2),
        r.new_path == (r1.new_path || r2.new_path),
        r.discarded == (r1.discarded || r2.discarded),
        r1.shut ==> r.shut,
        r2.shut ==> r.shut,
        forall|x: (PacketKind, u64)| #[trigger] (r.recorded)(x) <==> (r1.recorded)(x) || (r2.recorded)(x),
        forall|q: PathId| #[trigger] (r.validated)(q) ==> (r1.validated)(q) || (r2.validated)(q),
    ensures
        rx_rec_complete(e1 + e2, path, packets, r),
{
    let e = e1 + e2;
    lemma_contains_cat(e1, e2);
    if r.discarded {
        if r1.discarded {
            let i = choose|i: nat| #[trigger] e1.contains(RxRecEv::DiscardInitial(i));
            assert(e.contains(RxRecEv::DiscardInitial(i)));
        } else {
            let i = choose|i: nat| #[trigger] e2.contains(RxRecEv::DiscardInitial(i));
            assert(e.contains(RxRecEv::DiscardInitial(i)));
        }
    }
    assert forall|k: PacketKind, pn: u64| #[trigger] (r.recorded)((k, pn)) implies exists|i: int|
        {
            &&& 0 <= i < packets.len()
            &&& #[trigger] packets[i].kind == k
            &&& packets[i].pn == pn
            &&& forall|j: int| 0 <= j < packets[i].frames.len() ==> rx_frame_has(e, #[trigger] packets[i].frames[j], i as nat, j as nat)
            &&& e.contains(RxRecEv::Burst(i as nat))
        } by {
        if (r1.recorded)((k, pn)) {
            let i = choose|i: int|
                {
                    &&& 0 <= i < packets.len()
                    &&& #[trigger] packets[i].kind == k
                    &&& packets[i].pn == pn
                    &&& forall|j: int| 0 <= j < packets[i].frames.len() ==> rx_frame_has(e1, #[trigger] packets[i].frames[j], i as nat, j as nat)
                    &&& e1.contains(RxRecEv::Burst(i as nat))
                };
            assert(packets[i].kind == k);
        } else {
            assert((r2.recorded)((k, pn)));
            let i = choose|i: int|
                {
                    &&& 0 <= i < packets.len()
                    &&& #[trigger] packets[i].kind == k
                    &&& packets[i].pn == pn
                    &&& forall|j: int| 0 <= j < packets[i].frames.len() ==> rx_frame_has(e2, #[trigger] packets[i].frames[j], i as nat, j as nat)
                    &&& e2.contains(RxRecEv::Burst(i as nat))
                };
            assert(packets[i].kind == k);
        }
    }
    assert forall|v: RxRecEv| #[trigger] e.contains(v) implies rx_ev_recorded(v, packets, r) by {
        if e1.contains(v) {
            assert(rx_ev_recorded(v, packets, r1));
        } else {
            assert(rx_ev_recorded(v, packets, r2));
        }
    }
    assert forall|q: PathId| #[trigger] (r.validated)(q) implies exists|i: nat, j: nat| #[trigger] e.contains(RxRecEv::Validated(q, i, j)) by {
        if (r1.validated)(q) {
            let (i, j) = choose|i: nat, j: nat| #[trigger] e1.contains(RxRecEv::Validated(q, i, j));
            assert(e.contains(RxRecEv::Validated(q, i, j)));
        } else {
            let (i, j) = choose|i: nat, j: nat| #[trigger] e2.contains(RxRecEv::Validated(q, i, j));
            assert(e.contains(RxRecEv::Validated(q, i, j)));
        }
    }
}

/// CACK-R1: in a datagram of an Initial packet carrying an ACK (frame 0) then a Handshake packet, a recorded Initial
/// packet owes its ACK's event.
pub proof fn lemma_complete_initial_ack(evs: Seq<RxRecEv>, path: PathId, packets: Seq<SpecPlain>, req: RxRecReq)
    requires
        packets.len() == 2,
        packets[0].kind is Initial,
        packets[0].frames.len() > 0,
        packets[0].frames[0] is Ack,
        packets[1].kind is Handshake,
        (req.recorded)((PacketKind::Initial, packets[0].pn)),
        rx_rec_complete(evs, path, packets, req),
    ensures
        evs.contains(RxRecEv::Ack(0, 0)),
{
    let pn = packets[0].pn;
    let i = choose|i: int|
        {
            &&& 0 <= i < packets.len()
            &&& #[trigger] packets[i].kind == PacketKind::Initial
            &&& packets[i].pn == pn
            &&& forall|j: int| 0 <= j < packets[i].frames.len() ==> rx_frame_has(evs, #[trigger] packets[i].frames[j], i as nat, j as nat)
            &&& evs.contains(RxRecEv::Burst(i as nat))
        };
    assert(i == 0);
    assert(packets[0].frames[0] is Ack);
}

/// CACK-R1's non-vacuity witness (RCA docs/rca/2026-12-09-recorded-vacuous-after-discard.md): an Initial packet
/// recorded, then its space reset as the Initial discard a coalesced Handshake packet triggers does (`RecvPns::restart`,
/// conn/close.rs): `seen()` is empty, the history still holds the packet, so `rx_rec_req.recorded` holds for it and
/// completeness demands its ACK's event.
#[cfg(verus_keep_ghost)]
pub fn sat_cack_r1(Tracked(bud): Tracked<&mut Budget>)
    requires
        old(bud).n() >= c_rp_add(),
    ensures
        final(bud).asked() <= old(bud).asked() + 2 * crate::conn::m_pns(),
{
    proof {
        bud.ask(crate::conn::m_pns());
    }
    let mut r = crate::ack_track::RecvPns::new(PacketKind::Initial);
    let ghost r0 = r;
    r.on_packet_b(5, true, 0, Tracked(bud));
    r.restart(PacketKind::Initial);
    proof {
        bud.ask(crate::conn::m_pns());
        assert(r.seen() == Set::<u64>::empty());
        assert(r.received_pns().contains(5u64));
        let a = SpecAck { largest: 0, delay: 0, first_range: 0, ranges: Seq::empty(), ecn: None };
        let packets = seq![
            SpecPlain { kind: PacketKind::Initial, dcid: Seq::empty(), scid: Seq::empty(), token: Seq::empty(), pn: 5,
                frames: seq![SpecFrame::Ack(a)] },
            SpecPlain { kind: PacketKind::Handshake, dcid: Seq::empty(), scid: Seq::empty(), token: Seq::empty(), pn: 0,
                frames: seq![SpecFrame::Ping] },
        ];
        // `rx_rec_req`'s `recorded` for space Initial, read from the space's state before and after.
        let req = RxRecReq {
            recorded: |x: (PacketKind, u64)| x.0 == PacketKind::Initial && r.received_pns().contains(x.1)
                && !r0.received_pns().contains(x.1),
            new_path: false,
            discarded: true,
            shut: false,
            validated: |q: PathId| false,
        };
        assert((req.recorded)((PacketKind::Initial, packets[0].pn)));
        assert forall|evs: Seq<RxRecEv>| #[trigger] rx_rec_complete(evs, 0, packets, req) implies evs.contains(
            RxRecEv::Ack(0, 0)) by {
            lemma_complete_initial_ack(evs, 0, packets, req);
        }
    }
}

} // verus!

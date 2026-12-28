//! Receive: an ACK frame on the budgeted chain's recovery `rs` (QC6-CUT4 L3; RFC 9002 A.7).

use super::*;
use crate::api_spec::ld_run::*;
use crate::api::recovery::{decode_ack_delay, AckTp};
use crate::api_spec::conn_api::{SpecRecord, SpecRecovery};
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use super::ack_exact::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::recovery::{ack_delay_us, rec_step_loss_time, rec_step_push, rec_step_sample};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api_spec::p6::{rtt_ack_framed, rtt_sample_framed};
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::api_spec::ld_heard::{acks_new, lemma_only_ranges, lemma_ranges_cat, lemma_ranges_one, only_ranges, ranges_on, tail_len};

verus! {

broadcast use {crate::api_spec::ld_run::group_ld_grew, crate::recovery::spaces::RecSpaces::lemma_did_grew, crate::api_spec::path_heard::lemma_tr_refl};

/// One ACK range's step on `rs`: `on_ack_range_b`, O(log n) (`c_st_range` is `h_st`-based).
pub open spec fn c_rs_range() -> nat {
    crate::sent_store::c_st_range() + crate::api::cost::x_rec(0)
}

/// The ranges' part of `rs_on_ack` for a frame of `n` ACK Ranges: the First ACK Range and every one of the `n` more
/// (RFC 9000 §19.3.1), `on_ack_range_b` each. No range is skipped: quinn and quiche walk them all (ruling P6ACK-R1).
pub open spec fn c_rs_ranges(n: nat) -> nat {
    (n + 1) * c_rs_range()
}

/// `rs_on_ack`'s fixed part: the RTT sample's lookup and step, the PTO backoff's reset, the loss delay and the loss pass.
pub open spec fn c_rs_fixed() -> nat {
    (byteq::avl::c_get() * (crate::sent_store::h_st() + 1) + crate::api::cost::x_rec(0)) + crate::api::cost::x_rec(0)
        + crate::api::cost::x_rec(0) + c_rs_loss()
}

/// `rs_on_ack`'s bound for a frame of `n` ACK Ranges. The frame's load `1 + n` (`crypto_count::frame_load`: one unit
/// per ACK Range, each at least two of the frame's bytes) covers it at `c_unit()` per unit (`lemma_rs_ack_room`).
pub open spec fn c_rs_ack(n: nat) -> nat {
    c_rs_ranges(n) + c_rs_fixed()
}

/// Rule 7 for an ACK frame: its cost is `c_unit()` per unit of its load, so O(d) in the frame's bytes with every
/// range's O(log n) step inside the unit (`h_st` bounds the store's height), and 3 to spare for the packet's scans.
pub proof fn lemma_rs_ack_room(n: nat)
    ensures
        c_rs_ack(n) + 3 <= c_unit() * (1 + n),
{
    crate::api::cost::lemma_rec_cost_values();
    crate::sent_store::lemma_st_costs();
    assert(byteq::avl::c_get() * (crate::sent_store::h_st() + 1) <= 0x1000) by (compute);
    let u = c_rs_range();
    assert(u + c_rs_fixed() + 3 <= c_unit());
    assert(c_rs_ranges(n) == u + n * u) by (nonlinear_arith)
        requires c_rs_ranges(n) == (n + 1) * u;
    assert(n * u <= n * c_unit()) by (nonlinear_arith)
        requires u <= c_unit();
    assert(c_unit() * (1 + n) == c_unit() + n * c_unit()) by (nonlinear_arith);
}

/// Spaces other than `k`'s keep their stores and loss times.
pub open spec fn others_kept(o: RecSpaces, r: RecSpaces, k: PacketKind) -> bool {
    forall|k2: PacketKind| crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) ==> #[trigger] r.store(k2)
        == o.store(k2) && r.view().loss_time[crate::api::recovery::sp(k2)] == o.view().loss_time[crate::api::recovery::sp(k2)]
}

/// What an ACK step on `rs` keeps: every store's packet numbers, every piece, the space generations and the paths.
pub open spec fn rs_ack_kept(o: RecSpaces, r: RecSpaces) -> bool {
    &&& r.wf()
    &&& crate::api::recovery::rec_weight(r.view()) <= crate::api::recovery::rec_weight(o.view())
    &&& forall|k2: PacketKind| #[trigger] r.store(k2).next_pn_spec() == o.store(k2).next_pn_spec()
    &&& forall|k2: PacketKind| #[trigger] r.pieces(k2) == o.pieces(k2)
    &&& r.view().space_gen == o.view().space_gen
    &&& r.view().cc.dom() == o.view().cc.dom()
    &&& crate::recovery::spaces::epochs_kept(o.view(), r.view())
    &&& r.clock() == o.clock()
    &&& crate::api_spec::ld_run::ld_quiet(o.ld(), r.ld())
    // COORD-CT121: records only leave or keep their sizes.
    &&& super::sizes::rs_sub(o, r)
}

/// `largest` raised to `a` (RFC 9000 §13.2.1's largest acknowledged).
pub open spec fn raised(l: Option<u64>, a: u64) -> Option<u64> {
    Some(
        match l {
            Some(x) => if x > a {
                x
            } else {
                a
            },
            None => a,
        },
    )
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
//# The PTO backoff factor is reset when an acknowledgment is received,
//# except in the following case.
//
//= https://www.rfc-editor.org/rfc/rfc9002#section-5.1
//# An endpoint generates an RTT sample on receiving an ACK frame that
//# meets the following two conditions:
/// RFC 9002 A.7 on `rs` for an ACK frame `a` of space `k` received at `now`: the Largest Acknowledged checked and raised
/// (§13.1), the First ACK Range and every ACK Range moved to the backlog (their frames are reported by
/// the pump, ruling L-QC-1). If no range moved a record, A.7 returns there (ruling CIMPL-R2). Else an RTT sample when
/// the Largest Acknowledged is newly acknowledged (it is held, so it is in flight and ack-eliciting; on the path it was
/// sent on, and only if it was sent in that path's current epoch, RFC 9000 §9.4), the PTO backoff reset (§6.2.1; a server has no exception), and the loss pass with the active path's delay:
/// `rec_ack_step` (conn/rx_rec.rs).
#[verifier::spinoff_prover]
pub fn rs_on_ack(
    r: &mut RecSpaces,
    k: PacketKind,
    a: &AckFrame,
    now: u64,
    active: PathId,
    tp: AckTp,
    Tracked(bud): Tracked<&mut Budget>,
) -> (res: Result<(), u64>)
    requires
        old(r).wf(),
        rfc_ack_ranges_valid(a.largest, a.first_range, a.ranges@),
        old(r).clock() <= now,
        old(r).view().cc.contains_key(active),
        old(bud).n() >= c_rs_ack(a.ranges@.len() as nat),
    ensures
        final(bud).asked() <= old(bud).asked() + ack_ask(a.ranges@.len()),
        (res is Err) == (a.largest >= old(r).store(k).next_pn_spec()),
        res is Err ==> res == Err::<(), u64>(crate::codes::PROTOCOL_VIOLATION) && *final(r) == *old(r),
        res is Err ==> crate::sent_store::allowed_ack_largest_err(a.largest, old(r).store(k).next_pn_spec()),
        rs_ack_kept(*old(r), *final(r)),
        res is Ok ==> final(r).store(k).largest_acked_spec() == raised(old(r).store(k).largest_acked_spec(), a.largest),
        forall|k2: PacketKind| k2 != k ==> #[trigger] final(r).store(k2).largest_acked_spec() == old(r).store(k2).largest_acked_spec(),
        lt_ok(*old(r)) ==> lt_ok(*final(r)),
        res is Ok ==> rec_ack_step(old(r).view(), final(r).view(), k, a@, now, tp),
        // RFC 9000 §9.4's RTT half, against the record the store held for the Largest Acknowledged.
        res is Ok ==> rtt_ack_framed(old(r).view(), final(r).view(), old(r).store(k).ents(), a.largest),
        // P6ACK-R2: complete and exact, every packet in flight the frame acknowledges and no other.
        res is Ok ==> ack_exact(*old(r), *final(r), k, a@),
        // Every step it takes is the frame's: only packets in its ranges acknowledged, only those §6.1 names lost.
        res is Ok ==> crate::api_spec::ld_heard::ld_ack(old(r).ld(), final(r).ld(), k, a@, now, tp.mad),
        // And those it obliges.
        res is Ok ==> crate::api_spec::ld_heard::ld_ran(old(r).ld(), final(r).ld(), k, a@, now, tp),
        // RFC 9002 §6.1.2: the loss pass is by the `active` path's time threshold.
        res is Ok ==> crate::api_spec::ack_path::passes_on(final(r).ld().steps, old(r).ld().steps.len() as int, active),
        old(bud).n() - final(bud).n() <= c_rs_ack(a.ranges@.len() as nat),
{
    hide(lt_ok);
    hide(others_kept);
    hide(rec_ack_step);
    hide(rec_ack_after);
    hide(rec_acked_batches);
    hide(acked_largest);
    hide(none_acked);
    hide(grown);
    hide(ack_contains);
    hide(crate::api_spec::ld_heard::ended);
    hide(crate::api_spec::ld_heard::sampled);
    let ghost o = *r;
    let ghost b0 = bud.n();
    let res = r.on_ack_largest(k, a.largest);
    if res.is_err() {
        proof {
            lemma_rtt_same(o.view(), r.view(), o.store(k).ents(), a.largest);
            super::sizes::lemma_rs_sub_refl(o);
        }
        return res;
    }
    proof {
        crate::api::cost::lemma_rec_cost_values();
        crate::sent_store::lemma_st_costs();
        r.lemma_wf();
        lemma_same_sp_others(*r, o, k);
        super::sizes::lemma_sub_refl(o.store(k).ents());
        super::sizes::lemma_rs_sub_step(o, *r, k);
    }
    let ghost r1 = *r;
    let ghost c = LdCause::Ack { k, a: a@, now, q: active, mad: tp.mad };
    proof {
        lemma_by_refl(r1.ld(), c);
        r.store(k).lemma_wf();
        assert(r.store(k).largest_acked_spec() == raised(o.store(k).largest_acked_spec(), a.largest));
    }
    // §5.1: the lookup precedes the ranges, which move the record to the backlog.
    proof {
        vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(range_ask() as int, a.ranges@.len() as int + 1, 1);
    }
    let sample = r.sent_time_b(k, a.largest, Tracked(bud));
    let moved = rs_ack_ranges(r, k, a, Ghost(sample), Ghost(c), Tracked(bud));
    let ghost base = r1.view().backlog.len();
    let ghost r2 = *r;
    proof {
        super::sizes::lemma_rs_sub_trans(o, r1, r2);
    }
    let ghost cnt = choose|cnt: nat| #[trigger] rec_acked_batches(r1.view(), r2.view(), k, a@, cnt) && (moved <==> cnt > 0);
    proof {
        lemma_batches_rtt(r1.view(), r2.view(), k, a@, cnt);
        lemma_batches_acked(r1.view(), r2.view(), k, a@, cnt);
        assert(rs_ranged(o, r1, r2, k, a@, c, cnt));
    }
    //= https://www.rfc-editor.org/rfc/rfc9002#appendix-A.7
    //# if (newly_acked_packets.empty()):
    //#   return
    // CIMPL-R2: nothing newly acknowledged, so no sample, no backoff reset and no loss pass.
    if !moved {
        proof { lemma_on_ack_still(o, r1, r2, k, a@, now, active, tp); }
        return res;
    }
    proof {
        // `rec_ack_step` allows what follows only here; stated before the pass, whose facts make a failed search
        // for it exceed the rlimit.
        assert(cnt > 0);
        r1.lemma_wf();
        r.lemma_wf();
    }
    rs_ack_after(r, k, a, now, active, tp, sample, Ghost(base), Tracked(bud));
    proof {
        super::sizes::lemma_rs_sub_trans(o, r2, *r);
        lemma_on_ack_moved(o, r1, r2, *r, k, a@, now, active, tp, sample, cnt);
    }
    res
}

/// `rs_on_ack` past the ranges when none moved a record (`r2`): nothing newly acknowledged (A.7's early return).
proof fn lemma_on_ack_still(o: RecSpaces, r1: RecSpaces, r: RecSpaces, k: PacketKind, a: SpecAck, now: u64, active: PathId, tp: AckTp)
    requires
        rs_ranged(o, r1, r, k, a, LdCause::Ack { k, a, now, q: active, mad: tp.mad }, 0),
        forall|k2: PacketKind| #[trigger] r.store(k2).ents().len() == r1.store(k2).ents().len(),
    ensures
        rs_acked(o, r, k, a, now, active, tp),
{
    let c = LdCause::Ack { k, a, now, q: active, mad: tp.mad };
    lemma_batches_rtt(r1.view(), r.view(), k, a, 0);
    lemma_rtt_same(o.view(), r.view(), o.store(k).ents(), a.largest);
    lemma_step_of(o.view(), r.view(), r.view(), k, a, now, tp, 0);
    lemma_ranges_lt(o, r1, r, k);
    lemma_exact_ranges(o, r1, r, k, a);
    lemma_by_refl(r.ld(), c);
    lemma_ack_heard(o, r1, r, r, k, a, now, active, tp.mad);
    lemma_no_batch(r1.view(), r.view(), k, a);
    r1.lemma_did_one(o, LdAct::Named { k, largest: a.largest });
    lemma_grew_refl(r.ld());
    lemma_only_ranges(o.ld(), r1.ld(), r.ld(), r.ld(), LdAct::Named { k, largest: a.largest }, 0);
    lemma_none_new(o, r, k, a, now, tp);
}

/// `rs_on_ack` past `rs_ack_after` (`r2` to `r`), when `cnt` ranges moved a record.
proof fn lemma_on_ack_moved(o: RecSpaces, r1: RecSpaces, r2: RecSpaces, r: RecSpaces, k: PacketKind, a: SpecAck, now: u64, active: PathId, tp: AckTp,
    sample: Option<(u64, PathId, u32)>, cnt: nat)
    requires
        cnt > 0,
        rs_ranged(o, r1, r2, k, a, LdCause::Ack { k, a, now, q: active, mad: tp.mad }, cnt),
        r.wf(),
        ld_by(r2.ld(), r.ld(), LdCause::Ack { k, a, now, q: active, mad: tp.mad }),
        forall|k2: PacketKind| #[trigger] r.store(k2).largest_acked_spec() == r2.store(k2).largest_acked_spec(),
        r.store(k).ents().len() == 0 ==> r.view().loss_time[crate::api::recovery::sp(k)] is None,
        others_kept(r2, r, k),
        rec_ack_after(r2.view(), r.view(), k, a, now, tp, r1.view().backlog.len()),
        moved_to(r2.store(k).ents(), r.store(k).ents(), r.view().backlog, r2.view().backlog.len(), k, true, 0, u64::MAX),
        grown(r2.view().backlog, r.view().backlog),
        sample is None ==> r.view().rtt == r2.view().rtt,
        sample matches Some((_, q, e)) ==> forall|s: SpecRecord|
            s.path == q && s.epoch == e ==> #[trigger] rtt_sample_framed(r2.view(), r.view(), s),
        crate::api_spec::ld_heard::ended(r.ld().steps, k, now, active),
        r.ld().steps.len() == r2.ld().steps.len() + 3 + samples(sample, r2.view()),
        sample matches Some((t, q, e)) ==> e == r2.view().cc[q].epoch ==> crate::api_spec::ld_heard::sampled(r.ld().steps,
            r.ld().steps.len() - 4, k, a, now, tp, (t, q, e)),
        sample matches Some((t, q, e)) ==> exists|i: int|
            0 <= i < o.store(k).ents().len() && #[trigger] o.store(k).ents()[i].0 == a.largest && o.store(k).ents()[i].1.time == t
                && o.store(k).ents()[i].1.path == q && o.store(k).ents()[i].1.epoch == e,
        sample is None ==> forall|i: int| 0 <= i < o.store(k).ents().len() ==> #[trigger] o.store(k).ents()[i].0 != a.largest,
    ensures
        rs_acked(o, r, k, a, now, active, tp),
{
    lemma_batches_rtt(r1.view(), r2.view(), k, a, cnt);
    lemma_after_lt(o, r1, r2, r, k);
    lemma_exact_lost(o, r1, r2, r, k, a);
    lemma_ack_heard(o, r1, r2, r, k, a, now, active, tp.mad);
    lemma_moved_new(o, r1, r2, k, a, LdCause::Ack { k, a, now, q: active, mad: tp.mad }, cnt);
    r1.lemma_did_one(o, LdAct::Named { k, largest: a.largest });
    assert(r.ld().grew(r2.ld())) by { reveal(ld_by); }
    lemma_only_ranges(o.ld(), r1.ld(), r2.ld(), r.ld(), LdAct::Named { k, largest: a.largest }, 3 + samples(sample, r2.view()));
    lemma_none_left(r2, k, a);
    assert(r.ld().at(r2.ld().steps.len() as int) == r2.ld().now_state()) by { reveal(crate::api_spec::ld_run::LdRun::grew); }
    lemma_ran(o, r2.view(), r, k, a, now, active, tp, sample);
    lemma_step_of(o.view(), r2.view(), r.view(), k, a, now, tp, cnt);
    lemma_on_ack_framed(o.view(), r2.view(), r.view(), o.store(k).ents(), a.largest, sample);
}

/// How many samples the frame gives: one if its Largest Acknowledged was held (`sample`), sent in its path's current epoch.
pub open spec fn samples(sample: Option<(u64, PathId, u32)>, v: SpecRecovery) -> int {
    match sample {
        Some((_, q, e)) => if e == v.cc[q].epoch { 1 } else { 0 },
        None => 0,
    }
}

/// `rs_on_ack` from `o` once the frame's Largest Acknowledged is named (`r1`) and its ranges are moved (`r`) in `cnt` batches.
pub open spec fn rs_ranged(o: RecSpaces, r1: RecSpaces, r: RecSpaces, k: PacketKind, a: SpecAck, c: LdCause, cnt: nat) -> bool {
    &&& o.wf()
    &&& r1.wf()
    &&& r.wf()
    &&& r1.view() == o.view()
    &&& r1.store(k).ents() == o.store(k).ents()
    &&& forall|k2: PacketKind| k2 != k ==> #[trigger] r1.store(k2) == o.store(k2)
    &&& r1.ld_did(o, LdAct::Named { k, largest: a.largest })
    &&& ld_by(r1.ld(), r.ld(), c)
    &&& ranges_on(r1.ld(), r.ld())
    &&& forall|k2: PacketKind| #[trigger] r.store(k2).largest_acked_spec() == r1.store(k2).largest_acked_spec()
    &&& forall|k2: PacketKind| crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) ==> #[trigger] r.store(k2) == r1.store(k2)
    &&& r.view().loss_time == r1.view().loss_time
    &&& rec_acked_batches(r1.view(), r.view(), k, a, cnt)
    &&& none_acked(r.store(k).ents(), a)
    &&& ack_split(r1.store(k).ents(), r.store(k).ents(), r.view().backlog, r1.view().backlog.len(), k, a)
    &&& r1.view().backlog.len() <= r.view().backlog.len()
}

/// What `rs_on_ack` says of an ACK frame `a` of space `k` taken at `now`, beside what it keeps.
pub open spec fn rs_acked(o: RecSpaces, r: RecSpaces, k: PacketKind, a: SpecAck, now: u64, active: PathId, tp: AckTp) -> bool {
    &&& forall|k2: PacketKind| k2 != k ==> #[trigger] r.store(k2).largest_acked_spec() == o.store(k2).largest_acked_spec()
    &&& lt_ok(o) ==> lt_ok(r)
    &&& rec_ack_step(o.view(), r.view(), k, a, now, tp)
    &&& rtt_ack_framed(o.view(), r.view(), o.store(k).ents(), a.largest)
    &&& ack_exact(o, r, k, a)
    &&& crate::api_spec::ld_heard::ld_ack(o.ld(), r.ld(), k, a, now, tp.mad)
    &&& crate::api_spec::ld_heard::ld_ran(o.ld(), r.ld(), k, a, now, tp)
    &&& crate::api_spec::ack_path::passes_on(r.ld().steps, o.ld().steps.len() as int, active)
}

/// The frame's steps, its name and what it causes, pass no other path than `q`.
proof fn lemma_ack_passes(o: LdRun, m: LdRun, n: LdRun, k: PacketKind, a: crate::ack::SpecAck, now: u64, q: PathId, mad: u64)
    requires
        crate::api_spec::ld_heard::did_one(o, m, LdAct::Named { k, largest: a.largest }),
        ld_by(m, n, LdCause::Ack { k, a, now, q, mad }),
    ensures
        crate::api_spec::ack_path::passes_on(n.steps, o.steps.len() as int, q),
{
    reveal(crate::api_spec::ack_path::passes_on);
    reveal(ld_by);
    reveal(LdRun::grew);
    assert forall|x: int| o.steps.len() <= x < n.steps.len() implies match (#[trigger] n.steps[x]).act {
        LdAct::Lost { q: q2, .. } => q2 == q,
        LdAct::LossTime { q: q2, .. } => q2 == q,
        _ => true,
    } by {
        if x == o.steps.len() {
            assert(n.steps.subrange(0, m.steps.len() as int)[x] == m.steps[x]);
        } else {
            assert(caused(LdCause::Ack { k, a, now, q, mad }, n.steps[x].act));
        }
    }
}

proof fn lemma_no_batch(o: SpecRecovery, m: SpecRecovery, k: PacketKind, a: crate::ack::SpecAck)
    requires
        rec_acked_batches(o, m, k, a, 0),
    ensures
        m == o,
{
}

/// A frame that moved no record acknowledges none in flight: it obliges nothing.
proof fn lemma_none_new(o: RecSpaces, r: RecSpaces, k: PacketKind, a: crate::ack::SpecAck, now: u64, tp: AckTp)
    requires
        o.wf(),
        r.wf(),
        ack_exact(o, r, k, a),
        r.view().backlog.len() == o.view().backlog.len(),
        only_ranges(r.ld().steps, (o.ld().steps.len() + 1) as int, r.ld().steps.len() as int),
        none_acked(r.store(k).ents(), a),
    ensures
        crate::api_spec::ld_heard::ld_ran(o.ld(), r.ld(), k, a, now, tp),
{
    reveal(ack_exact);
    reveal(ack_split);
    reveal(crate::api_spec::ld_heard::ld_ran);
    o.lemma_fl(k);
    r.lemma_fl(k);
    let (e0, n) = (o.store(k).ents(), r.store(k).ents());
    if crate::api_spec::ld_heard::acks_new(o.ld().now_state(), k, a) {
        let x = choose|x: int| 0 <= x < o.ld().now_state().fl[crate::api::recovery::sp(k)].len()
            && ack_contains(a, (#[trigger] o.ld().now_state().fl[crate::api::recovery::sp(k)][x]).pn);
        assert(e0[x].0 == e0[x].1.pn);
        assert(held(n, crate::sent_store::rec_view(e0[x].1)));
        let y = choose|y: int| 0 <= y < n.len() && crate::sent_store::rec_view((#[trigger] n[y]).1) == crate::sent_store::rec_view(e0[x].1);
        assert(!ack_contains(a, n[y].0));
        assert(false);
    }
    lemma_none_left(r, k, a);
}

/// The store holds none that the frame acknowledges, so none is in flight.
proof fn lemma_none_left(r: RecSpaces, k: PacketKind, a: SpecAck)
    requires
        r.wf(),
        none_acked(r.store(k).ents(), a),
    ensures
        crate::api_spec::ld_heard::none_left(r.ld().now_state(), k, a),
{
    r.lemma_fl(k);
    let s = r.store(k).ents();
    assert forall|x: int| 0 <= x < r.ld().now_state().fl[crate::api::recovery::sp(k)].len() implies !ack_contains(a,
        (#[trigger] r.ld().now_state().fl[crate::api::recovery::sp(k)][x]).pn) by {
        assert(!ack_contains(a, s[x].0));
    }
}

/// A batch pushed: the frame acknowledges a packet that was in flight.
proof fn lemma_moved_new(o: RecSpaces, r1: RecSpaces, r: RecSpaces, k: PacketKind, a: SpecAck, c: LdCause, cnt: nat)
    requires
        cnt > 0,
        rs_ranged(o, r1, r, k, a, c, cnt),
    ensures
        acks_new(o.ld().now_state(), k, a),
{
    let (v, w) = (r1.view(), r.view());
    let (mid, recs) = choose|mid: SpecRecovery, recs: Seq<SpecRecord>|
        {
            &&& rec_acked_batches(v, mid, k, a, (cnt - 1) as nat)
            &&& recs.len() > 0
            &&& forall|x: int| 0 <= x < recs.len() ==> ack_contains(a, #[trigger] recs[x].pn)
            &&& #[trigger] rec_step_push(mid, w, k, false, recs)
        };
    lemma_batches_acked(v, mid, k, a, (cnt - 1) as nat);
    let y = mid.backlog.len() as int;
    assert(w.backlog[y].records == recs);
    let e0 = o.store(k).ents();
    assert(held(e0, w.backlog[y].records[0])) by { reveal(ack_split); }
    let m = choose|m: int| 0 <= m < e0.len() && (#[trigger] e0[m]).0 == recs[0].pn && same_rec(recs[0], crate::sent_store::rec_view(e0[m].1));
    o.lemma_fl(k);
    assert(o.ld().now_state().fl[crate::api::recovery::sp(k)][m].pn == recs[0].pn);
}

/// `ld_ran` past the ranges, from `rs_ack_after`'s ends and `sent_time_b`'s lookup of the Largest Acknowledged.
proof fn lemma_ran(o: RecSpaces, m: SpecRecovery, r: RecSpaces, k: PacketKind, a: crate::ack::SpecAck, now: u64, q: PathId, tp: AckTp, sample: Option<(u64, PathId, u32)>)
    requires
        o.wf(),
        m.cc == o.view().cc,
        acks_new(o.ld().now_state(), k, a),
        only_ranges(r.ld().steps, (o.ld().steps.len() + 1) as int, r.ld().steps.len() - 3 - samples(sample, m)),
        crate::api_spec::ld_heard::ended(r.ld().steps, k, now, q),
        sample matches Some((t, p, e)) ==> e == m.cc[p].epoch ==> crate::api_spec::ld_heard::sampled(r.ld().steps, r.ld().steps.len() - 4, k, a, now, tp, (t, p, e)),
        sample is None ==> forall|i: int| 0 <= i < o.store(k).ents().len() ==> #[trigger] o.store(k).ents()[i].0 != a.largest,
        sample matches Some((t, p, e)) ==> exists|i: int|
            0 <= i < o.store(k).ents().len() && #[trigger] o.store(k).ents()[i].0 == a.largest && o.store(k).ents()[i].1.time == t
                && o.store(k).ents()[i].1.path == p && o.store(k).ents()[i].1.epoch == e,
        crate::api_spec::ld_heard::none_left(r.ld().at(r.ld().steps.len() - 3 - samples(sample, m)), k, a),
    ensures
        crate::api_spec::ld_heard::ld_ran(o.ld(), r.ld(), k, a, now, tp),
{
    reveal(crate::api_spec::ld_heard::ld_ran);
    o.lemma_fl(k);
    let s = o.ld().now_state();
    let ents = o.store(k).ents();
    o.lemma_wf();
    o.lemma_ld_state();
    assert(s.v == o.view());
    if samples(sample, m) == 1 {
        let (t, p, e) = sample->0;
        let i = choose|i: int| 0 <= i < ents.len() && #[trigger] ents[i].0 == a.largest && ents[i].1.time == t && ents[i].1.path == p
            && ents[i].1.epoch == e;
        let f = s.fl[crate::api::recovery::sp(k)];
        assert(f[i].pn == a.largest && f[i].path == p && f[i].epoch == e);
        assert(crate::api_spec::ld_heard::sample_due(s, k, a));
    }
    if crate::api_spec::ld_heard::sample_due(s, k, a) {
        let x = choose|x: int| 0 <= x < s.fl[crate::api::recovery::sp(k)].len() && (#[trigger] s.fl[crate::api::recovery::sp(k)][x]).pn == a.largest
            && s.fl[crate::api::recovery::sp(k)][x].epoch == s.v.cc[s.fl[crate::api::recovery::sp(k)][x].path].epoch;
        assert(ents[x].0 == a.largest);
        let (t, p, e) = sample->0;
        let i = choose|i: int| 0 <= i < ents.len() && #[trigger] ents[i].0 == a.largest && ents[i].1.time == t && ents[i].1.path == p
            && ents[i].1.epoch == e;
        o.lemma_wf();
        o.lemma_ld_state();
        o.store(k).lemma_wf();
        assert forall|z: int| 0 <= z < s.fl[crate::api::recovery::sp(k)].len() && (#[trigger] s.fl[crate::api::recovery::sp(k)][z]).pn == a.largest implies z
            == i && crate::api_spec::ld_heard::sent_as(s.fl[crate::api::recovery::sp(k)][z]) == (t, p, e) by {
            assert(ents[z].0 == a.largest);
            if i < z { assert(ents[i].0 < ents[z].0); }
            if z < i { assert(ents[z].0 < ents[i].0); }
        }
        assert(x == i);
        assert(s.v == o.view());
    }
}

/// The frame's steps in the history: named first, nothing it acknowledges left in flight.
proof fn lemma_ack_heard(o: RecSpaces, r1: RecSpaces, r2: RecSpaces, r: RecSpaces, k: PacketKind, a: crate::ack::SpecAck, now: u64, q: PathId, mad: u64)
    requires
        r.wf(),
        r1.ld_did(o, LdAct::Named { k, largest: a.largest }),
        ld_by(r1.ld(), r2.ld(), LdCause::Ack { k, a, now, q, mad }),
        ld_by(r2.ld(), r.ld(), LdCause::Ack { k, a, now, q, mad }),
        ack_exact(o, r, k, a),
    ensures
        crate::api_spec::ld_heard::ld_ack(o.ld(), r.ld(), k, a, now, mad),
        crate::api_spec::ack_path::passes_on(r.ld().steps, o.ld().steps.len() as int, q),
{
    reveal(ack_exact);
    let c = LdCause::Ack { k, a, now, q, mad };
    lemma_by_trans(r1.ld(), r2.ld(), r.ld(), c);
    r1.lemma_did_one(o, LdAct::Named { k, largest: a.largest });
    lemma_ack_passes(o.ld(), r1.ld(), r.ld(), k, a, now, q, mad);
    r1.lemma_did_one(o, LdAct::Named { k, largest: a.largest });
    r.lemma_fl(k);
    let s = r.store(k).ents();
    assert forall|x: int| 0 <= x < r.ld().now_state().fl[crate::api::recovery::sp(k)].len() implies !ack_contains(a, (#[trigger] r.ld().now_state().fl[crate::api::recovery::sp(k)][x]).pn) by {
        assert(!ack_contains(a, s[x].0));
    }
    crate::api_spec::ld_heard::lemma_ld_ack(o.ld(), r1.ld(), r.ld(), k, a, now, q, mad);
}

/// `rs_on_ack`'s `rtt_ack_framed` clause from `rs_ack_after`'s (its `old` is `m`, past the ranges, which kept the estimators and
/// controllers) and `sent_time_b`'s lookup of the Largest Acknowledged `pn` in `ents`.
proof fn lemma_on_ack_framed(
    o: SpecRecovery,
    m: SpecRecovery,
    n: SpecRecovery,
    ents: Seq<(u64, crate::sent::SentRecord)>,
    pn: u64,
    sample: Option<(u64, PathId, u32)>,
)
    requires
        m.rtt == o.rtt,
        m.cc == o.cc,
        sample is None ==> n.rtt == m.rtt,
        sample matches Some((_, q, e)) ==> forall|s: SpecRecord|
            s.path == q && s.epoch == e ==> #[trigger] rtt_sample_framed(m, n, s),
        sample matches Some((time, q, e)) ==> exists|i: int|
            0 <= i < ents.len() && #[trigger] ents[i].0 == pn && ents[i].1.time == time && ents[i].1.path == q
                && ents[i].1.epoch == e,
    ensures
        rtt_ack_framed(o, n, ents, pn),
{
    reveal(rtt_ack_framed);
    if let Some((time, q, e)) = sample {
        let i = choose|i: int|
            0 <= i < ents.len() && #[trigger] ents[i].0 == pn && ents[i].1.time == time && ents[i].1.path == q
                && ents[i].1.epoch == e;
        let s = crate::sent_store::rec_view(ents[i].1);
        assert(rtt_sample_framed(m, n, s));
        assert(rtt_sample_framed(o, n, s));
    }
}

/// The RTT sample from the Largest Acknowledged's record, if it was held (RFC 9002 §5.1): `rec_ack_chain`'s first step.
fn rs_ack_sample(
    r: &mut RecSpaces,
    k: PacketKind,
    a: &AckFrame,
    now: u64,
    tp: AckTp,
    sample: Option<(u64, PathId, u32)>,
    Ghost(base): Ghost<nat>,
    Ghost(c): Ghost<LdCause>,
    Tracked(bud): Tracked<&mut Budget>,
)
    requires
        old(r).wf(),
        old(r).clock() <= now,
        c matches LdCause::Ack { k: k2, a: a2, now: n2, mad, .. } && k2 == k && a2 == a@ && n2 == now && mad == tp.mad,
        batches_acked(old(r).view(), base, k),
        sample matches Some((_, q, _)) ==> old(r).view().cc.contains_key(q),
        sample matches Some((t, q, e)) ==> exists|s: SpecRecord|
            #[trigger] acked_largest(old(r).view(), base, a@, s) && s.time == t && s.path == q && s.epoch == e,
        old(bud).n() >= crate::api::cost::x_rec(0),
    ensures
        final(bud).asked() <= old(bud).asked(),
        final(r).wf(),
        ld_by(old(r).ld(), final(r).ld(), c),
        newly(old(r).ld().steps, k) ==> newly(final(r).ld().steps, k),
        crate::api::recovery::rec_weight(final(r).view()) <= crate::api::recovery::rec_weight(old(r).view()),
        crate::recovery::spaces::epochs_kept(old(r).view(), final(r).view()),
        final(r).clock() == old(r).clock(),
        forall|k2: PacketKind| #[trigger] final(r).store(k2) == old(r).store(k2),
        forall|k2: PacketKind| #[trigger] final(r).pieces(k2) == old(r).pieces(k2),
        final(r).view() == (SpecRecovery { rtt: final(r).view().rtt, ..old(r).view() }),
        final(r).view().rtt.dom() == old(r).view().rtt.dom(),
        final(r).view() == old(r).view() || exists|s: SpecRecord| #[trigger] acked_largest(old(r).view(), base, a@, s)
            && s.epoch == old(r).view().cc[s.path].epoch && rec_step_sample(old(r).view(), final(r).view(), k, s.path,
            crate::api::recovery::sub0(now, s.time), ack_delay_us(a@.delay, tp.exp), tp.mad, now),
        final(r).ld().steps.len() == old(r).ld().steps.len() + samples(sample, old(r).view()),
        sample is None ==> final(r).view().rtt == old(r).view().rtt,
        sample matches Some((t, q, e)) ==> e == old(r).view().cc[q].epoch ==> crate::api_spec::ld_heard::sampled(final(r).ld().steps,
            final(r).ld().steps.len() - 1, k, a@, now, tp, (t, q, e)),
        sample matches Some((_, q, e)) ==> final(r).view().rtt == old(r).view().rtt || e == old(r).view().cc[q].epoch
            && exists|x: crate::api_spec::conn_api::SpecPathRtt| final(r).view().rtt == old(r).view().rtt.insert(q, x),
        old(bud).n() - final(bud).n() <= crate::api::cost::x_rec(0),
{
    let ghost r2 = *r;
    proof {
        lemma_by_refl(r2.ld(), c);
        r.lemma_wf();
        assert(a@.delay == a.delay);
    }
    if let Some((t, q, e)) = sample {
        // RFC 9000 §9.4: a record of an earlier epoch of its path gives no sample.
        if e == r.epoch_core(q) {
            let latest = if now >= t { now - t } else { 0 };
            let delay = decode_ack_delay(a.delay, tp.exp);
            let ghost s = choose|s: SpecRecord|
                    #[trigger] acked_largest(r2.view(), base, a@, s) && s.time == t && s.path == q && s.epoch == e;
            proof { lemma_largest_acked_in(r2.view(), base, k, a@, s); }
            r.on_sample_b(k, q, latest, delay, tp.mad, now, Ghost(s), Tracked(bud));
            proof {
                r.lemma_did_by(r2, LdAct::Sample { k, r: s, ack_delay: delay, mad: tp.mad, now }, r2.ld(), c);
                r.lemma_did_facts(r2, LdAct::Sample { k, r: s, ack_delay: delay, mad: tp.mad, now });
                r.lemma_did_one(r2, LdAct::Sample { k, r: s, ack_delay: delay, mad: tp.mad, now });
                assert(crate::api::recovery::rec_step_sample(r2.view(), r.view(), k, s.path, crate::api::recovery::sub0(now, s.time), ack_delay_us(a@.delay, tp.exp), tp.mad, now));
            }
        }
    }
    proof {
        assert(r.view().rtt.dom() =~= r2.view().rtt.dom());
    }
}

/// `rs_on_ack` once a range moved a record (RFC 9002 A.7 past its early return): the RTT sample when the Largest
/// Acknowledged was held (`sample`, looked up before the ranges), the PTO backoff reset, the loss pass and the loss
/// time: `rec_ack_after` at `now`.
fn rs_ack_after(
    r: &mut RecSpaces,
    k: PacketKind,
    a: &AckFrame,
    now: u64,
    active: PathId,
    tp: AckTp,
    sample: Option<(u64, PathId, u32)>,
    Ghost(base): Ghost<nat>,
    Tracked(bud): Tracked<&mut Budget>,
)
    requires
        old(r).wf(),
        old(r).clock() <= now,
        newly(old(r).ld().steps, k),
        batches_acked(old(r).view(), base, k),
        old(r).view().cc.contains_key(active),
        sample matches Some((_, q, _)) ==> old(r).view().cc.contains_key(q),
        // The Largest Acknowledged's record, looked up before the ranges moved it from `base` on.
        sample matches Some((t, q, e)) ==> exists|s: SpecRecord|
            #[trigger] acked_largest(old(r).view(), base, a@, s) && s.time == t && s.path == q && s.epoch == e,
        old(r).store(k).largest_acked_spec() is Some,
        old(bud).n() >= 3 * crate::api::cost::x_rec(0) + c_rs_loss(),
    ensures
        final(bud).asked() <= old(bud).asked() + range_ask(),
        rs_ack_kept(*old(r), *final(r)),
        ld_by(old(r).ld(), final(r).ld(), LdCause::Ack { k, a: a@, now, q: active, mad: tp.mad }),
        forall|k2: PacketKind| #[trigger] final(r).store(k2).largest_acked_spec() == old(r).store(k2).largest_acked_spec(),
        final(r).store(k).ents().len() == 0 ==> final(r).view().loss_time[crate::api::recovery::sp(k)] is None,
        others_kept(*old(r), *final(r), k),
        rec_ack_after(old(r).view(), final(r).view(), k, a@, now, tp, base),
        moved_to(old(r).store(k).ents(), final(r).store(k).ents(), final(r).view().backlog, old(r).view().backlog.len(), k, true, 0, u64::MAX),
        grown(old(r).view().backlog, final(r).view().backlog),
        // RFC 9000 §9.4's RTT half: only the sampled record's path, and only in its current epoch.
        sample is None ==> final(r).view().rtt == old(r).view().rtt,
        sample matches Some((_, q, e)) ==> forall|s: SpecRecord|
            s.path == q && s.epoch == e ==> #[trigger] rtt_sample_framed(old(r).view(), final(r).view(), s),
        crate::api_spec::ld_heard::ended(final(r).ld().steps, k, now, active),
        final(r).ld().steps.len() == old(r).ld().steps.len() + 3 + samples(sample, old(r).view()),
        sample matches Some((t, q, e)) ==> e == old(r).view().cc[q].epoch ==> crate::api_spec::ld_heard::sampled(final(r).ld().steps,
            final(r).ld().steps.len() - 4, k, a@, now, tp, (t, q, e)),
        old(bud).n() - final(bud).n() <= 3 * crate::api::cost::x_rec(0) + c_rs_loss(),
{
    let ghost r2 = *r;
    let ghost c = LdCause::Ack { k, a: a@, now, q: active, mad: tp.mad };
    proof {
        lemma_by_refl(r2.ld(), c);
        r.lemma_wf();
    }
    rs_ack_sample(r, k, a, now, tp, sample, Ghost(base), Ghost(c), Tracked(bud));
    let ghost rm = *r;
    let ghost m2 = r.view();
    r.on_ack_newly_b(k, now, Tracked(bud));
    let ghost r3 = *r;
    proof {
        r.lemma_did_by(rm, LdAct::Newly { k, now }, r2.ld(), c);
        r.lemma_did_one(rm, LdAct::Newly { k, now });
        r.lemma_wf();
        assert(r3.view().cc.dom() == r2.view().cc.dom());
    }
    let delay = r.rec().loss_delay(active, Tracked(bud));
    rs_ack_loss(r, k, now, delay, Ghost(active), Ghost(c), Tracked(bud));
    proof {
        lemma_by_trans(r2.ld(), r3.ld(), r.ld(), c);
        crate::api_spec::ld_heard::lemma_ended(rm.ld(), r3.ld(), r.ld(), k, a@, now, active, tp, if sample is Some { sample->0 } else { (0, 0, 0) });
        assert(r3.store(k) == r2.store(k));
        assert(r3.view().backlog == r2.view().backlog);
        super::sizes::lemma_rs_sub_eq(r2, r3);
        super::sizes::lemma_rs_sub_trans(r2, r3, *r);
        let (m4, lt) = choose|m4: SpecRecovery, lt: Option<u64>| #[trigger] rec_step_loss_time(m4, r.view(), k, lt)
            && (m4 == r3.view() || exists|recs: Seq<SpecRecord>| recs.len() > 0 && #[trigger] rec_step_push(r3.view(), m4, k, true, recs));
        assert(rec_ack_chain(r2.view(), m2, r3.view(), m4, r.view(), k, a@, now, tp, base));
        assert(rec_ack_after(r2.view(), r.view(), k, a@, now, tp, base));
        assert(r.view().rtt == m2.rtt);
        if let Some((t, q, e)) = sample {
            assert(r2.view().rtt.contains_key(q));
            lemma_rtt_framed(r2.view(), r.view(), q, e);
        }
    }
}

/// No estimator moved: `rtt_ack_framed` for any record.
proof fn lemma_rtt_same(o: SpecRecovery, n: SpecRecovery, ents: Seq<(u64, crate::sent::SentRecord)>, pn: u64)
    requires
        n.rtt == o.rtt,
    ensures
        rtt_ack_framed(o, n, ents, pn),
{
    reveal(rtt_ack_framed);
}

/// A sample on `q` in its current epoch `e`, or none: framed for every record of `q` sent in `e`.
proof fn lemma_rtt_framed(o: SpecRecovery, n: SpecRecovery, q: PathId, e: u32)
    requires
        o.rtt.contains_key(q),
        n.rtt == o.rtt || o.cc.contains_key(q) && e == o.cc[q].epoch && exists|x: crate::api_spec::conn_api::SpecPathRtt| n.rtt == o.rtt.insert(q, x),
    ensures
        forall|s: SpecRecord| s.path == q && s.epoch == e ==> #[trigger] rtt_sample_framed(o, n, s),
{
    if n.rtt != o.rtt {
        let x = choose|x: crate::api_spec::conn_api::SpecPathRtt| n.rtt == o.rtt.insert(q, x);
        assert(n.rtt.dom() =~= o.rtt.dom());
    }
}

/// Acknowledged batches move records to the backlog only: the estimators and controllers stay.
proof fn lemma_batches_rtt(o: SpecRecovery, m: SpecRecovery, k: PacketKind, a: crate::ack::SpecAck, cnt: nat)
    requires
        rec_acked_batches(o, m, k, a, cnt),
    ensures
        m.rtt == o.rtt,
        m.cc == o.cc,
    decreases cnt,
{
    if cnt > 0 {
        let (mid, recs) = choose|mid: SpecRecovery, recs: Seq<SpecRecord>|
            {
                &&& rec_acked_batches(o, mid, k, a, (cnt - 1) as nat)
                &&& recs.len() > 0
                &&& forall|x: int| 0 <= x < recs.len() ==> ack_contains(a, #[trigger] recs[x].pn)
                &&& #[trigger] rec_step_push(mid, m, k, false, recs)
            };
        lemma_batches_rtt(o, mid, k, a, (cnt - 1) as nat);
    }
}

/// Spaces other than `k`'s keep their stores after a step that keeps `others_same`.
proof fn lemma_same_sp_others(r: RecSpaces, o: RecSpaces, k: PacketKind)
    requires
        r.others_same(o, k),
    ensures
        forall|k2: PacketKind| k2 != k ==> #[trigger] r.store(k2) == o.store(k2),
{
    assert forall|k2: PacketKind| k2 != k implies #[trigger] r.store(k2) == o.store(k2) by {
        assert(crate::api::recovery::sp(k2) != crate::api::recovery::sp(k)) by {
            match k2 { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
            match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        }
    }
}

/// The ranges of `a` on `rs` (the store's Largest Acknowledged already checked): the First ACK Range, then each
/// `(gap, len)` walking down (RFC 9000 §19.3.1), every one (ruling P6ACK-R1). `moved`: some range moved a record, that
/// is `cnt > 0` acknowledged batches (`rec_acked_batches`, each one range's `range_push`). Every record the frame
/// acknowledges has left the store: no acknowledged packet is ignored (RFC 9002 A.7's `DetectAndRemoveAckedPackets`).
fn rs_ack_ranges(
    r: &mut RecSpaces,
    k: PacketKind,
    a: &AckFrame,
    Ghost(sample): Ghost<Option<(u64, u64, u32)>>,
    Ghost(c): Ghost<LdCause>,
    Tracked(bud): Tracked<&mut Budget>,
) -> (moved: bool)
    requires
        // `sample`: the Largest Acknowledged's lookup (`RecSpaces::sent_time_b`).
        sample matches Some((t, q, e)) ==> exists|i: int|
            0 <= i < old(r).store(k).ents().len() && #[trigger] old(r).store(k).ents()[i].0 == a.largest && old(r).store(
                k,
            ).ents()[i].1.time == t && old(r).store(k).ents()[i].1.path == q && old(r).store(k).ents()[i].1.epoch == e,
        old(r).wf(),
        ack_cause(c, k) && c->a == a@,
        rfc_ack_ranges_valid(a.largest, a.first_range, a.ranges@),
        old(r).store(k).largest_acked_spec() matches Some(l) && a.largest <= l < old(r).store(k).next_pn_spec(),
        old(bud).n() >= c_rs_ranges(a.ranges@.len() as nat),
    ensures
        final(bud).asked() <= old(bud).asked() + (a.ranges@.len() + 1) * range_ask(),
        rs_ack_kept(*old(r), *final(r)),
        ld_by(old(r).ld(), final(r).ld(), c),
        newly(final(r).ld().steps, k) == (newly(old(r).ld().steps, k) || moved),
        ranges_on(old(r).ld(), final(r).ld()),
        forall|k2: PacketKind| #[trigger] final(r).store(k2).largest_acked_spec() == old(r).store(k2).largest_acked_spec(),
        forall|k2: PacketKind| crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) ==> #[trigger] final(r).store(k2) == old(r).store(k2),
        final(r).view().loss_time == old(r).view().loss_time,
        exists|cnt: nat| #[trigger] rec_acked_batches(old(r).view(), final(r).view(), k, a@, cnt) && (moved <==> cnt > 0),
        !moved ==> forall|k2: PacketKind| #[trigger] final(r).store(k2).ents().len() == old(r).store(k2).ents().len(),
        // The Largest Acknowledged's record, if held, is in a batch the call pushed (the First ACK Range's).
        sample matches Some((t, q, e)) ==> exists|s: SpecRecord|
            #[trigger] acked_largest(final(r).view(), old(r).view().backlog.len(), a@, s) && s.time == t && s.path == q && s.epoch == e,
        // Complete: no record left in the store is one the frame acknowledges; and exact.
        none_acked(final(r).store(k).ents(), a@),
        ack_split(old(r).store(k).ents(), final(r).store(k).ents(), final(r).view().backlog, old(r).view().backlog.len(), k, a@),
        old(r).view().backlog.len() <= final(r).view().backlog.len(),
        old(bud).n() - final(bud).n() <= c_rs_ranges(a.ranges@.len() as nat),
{
    let ghost o = *r;
    let ghost b0 = bud.n();
    let s0 = a.largest - a.first_range;
    let ghost u = c_rs_range();
    proof {
        crate::api::cost::lemma_rec_cost_values();
        crate::sent_store::lemma_st_costs();
        assert(c_rs_ranges(a.ranges@.len() as nat) >= u) by (nonlinear_arith)
            requires c_rs_ranges(a.ranges@.len() as nat) == (a.ranges@.len() + 1) * u;
    }
    let ghost (e0, bl) = (o.store(k).ents(), o.view().backlog.len());
    proof {
        lemma_keyed(o, k);
        lemma_split_start(e0, o.view().backlog, k, a@);
        assert(crate::ack::ack_range(a@, -1) == (s0 as int, a.largest as int));
    }
    let mut moved = rs_range_step(r, k, s0, a.largest, Ghost(-1), Ghost(c), Tracked(bud));
    let ghost r1 = *r;
    let ghost mut cnt: nat = 0;
    proof {
        // Seed stability: name the step's witness and tie `a@.largest` before the lemma's existential requires.
        let (i0, j0) = choose|i: int, j: int| #[trigger] range_push(o, r1, k, s0, a.largest, i, j) && moved == (i < j);
        assert(a@.largest == a.largest);
        assert(range_push(o, r1, k, s0, a@.largest, i0, j0));
        lemma_largest_pushed(o, r1, k, a@, s0);
        assert(0 * u == 0) by (nonlinear_arith);
        assert(crate::ack::ack_range(a@, -1) == (s0 as int, a.largest as int));
        lemma_unacked_from(o.store(k).ents(), r1.store(k).ents(), a@, -1, s0, a.largest);
        lemma_split_range(e0, e0, r1.store(k).ents(), o.view().backlog, r1.view().backlog, bl, k, a@, -1, s0, a.largest);
        lemma_batch_first(o, *r, k, a@, s0, a.largest, moved);
        if moved {
            cnt = 1;
        }
    }
    let n = a.ranges.len();
    let mut s = s0;
    let mut i: usize = 0;
    while i < n
        invariant
            rfc_ack_ranges_valid(a.largest, a.first_range, a.ranges@),
            n == a.ranges@.len(),
            i <= n,
            s0 == a.largest - a.first_range,
            s as int == crate::ack::spec_ack_smallest(s0 as int, a.ranges@.take(i as int)),
            s <= a.largest,
            o.store(k).largest_acked_spec() matches Some(l) && a.largest <= l < o.store(k).next_pn_spec(),
            rs_ack_kept(o, *r),
            ack_cause(c, k) && c->a == a@,
            ld_by(o.ld(), r.ld(), c),
            newly(r.ld().steps, k) == (newly(o.ld().steps, k) || moved),
            ranges_on(o.ld(), r.ld()),
            forall|k2: PacketKind| #[trigger] r.store(k2).largest_acked_spec() == o.store(k2).largest_acked_spec(),
            forall|k2: PacketKind| crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) ==> #[trigger] r.store(k2) == o.store(k2),
            r.view().loss_time == o.view().loss_time,
            ents_unacked(r.store(k).ents(), a@, i as int),
            e0 == o.store(k).ents(),
            bl == o.view().backlog.len(),
            bl <= r.view().backlog.len(),
            ack_split(e0, r.store(k).ents(), r.view().backlog, bl, k, a@),
            rec_acked_batches(o.view(), r.view(), k, a@, cnt),
            moved <==> cnt > 0,
            !moved ==> forall|k2: PacketKind| #[trigger] r.store(k2).ents().len() == o.store(k2).ents().len(),
            r1.view().backlog.len() <= r.view().backlog.len(),
            forall|y: int| 0 <= y < r1.view().backlog.len() ==> #[trigger] r.view().backlog[y] == r1.view().backlog[y],
            u == c_rs_range(),
            b0 == old(bud).n(),
            b0 >= c_rs_ranges(n as nat),
            b0 - bud.n() <= u + i * u,
            bud.asked() <= old(bud).asked() + (i + 1) * range_ask(),
        decreases n - i,
    {
        let ghost ti = a.ranges@.take(i as int + 1);
        proof {
            assert(a.ranges@ =~= ti + a.ranges@.skip(i as int + 1));
            crate::ack::lemma_ranges_prefix(s0 as int, ti, a.ranges@.skip(i as int + 1));
            assert(ti.drop_last() =~= a.ranges@.take(i as int));
            assert(ti.last() == a.ranges@[i as int]);
            assert(u + i * u + u == u + (i + 1) * u) by (nonlinear_arith);
            assert(u + i * u + u <= (n + 1) * u) by (nonlinear_arith)
                requires i + 1 <= n, u >= 0;
            assert(c_rs_ranges(n as nat) == (n + 1) * u);
        }
        let (gap, len) = a.ranges.index(i);
        let hi = s - gap - 2;
        let lo = hi - len;
        let ghost rp = *r;
        assert(crate::ack::ack_range(a@, i as int) == (lo as int, hi as int));
        let m = rs_range_step(r, k, lo, hi, Ghost(i as int), Ghost(c), Tracked(bud));
        proof {
            assert forall|y: int| 0 <= y < r1.view().backlog.len() implies #[trigger] r.view().backlog[y] == r1.view().backlog[y] by {
                assert(r.view().backlog[y] == rp.view().backlog[y]);
            }
            assert(crate::ack::ack_range(a@, i as int) == (lo as int, hi as int));
            lemma_unacked_from(rp.store(k).ents(), r.store(k).ents(), a@, i as int, lo, hi);
            lemma_split_range(e0, rp.store(k).ents(), r.store(k).ents(), rp.view().backlog, r.view().backlog, bl, k, a@, i as int, lo, hi);
            lemma_by_trans(o.ld(), rp.ld(), r.ld(), c);
            lemma_ranges_cat(o.ld(), rp.ld(), r.ld());
            lemma_batch_next(o, rp, *r, k, a@, cnt, i as int, lo, hi, m);
            super::sizes::lemma_rs_sub_trans(o, rp, *r);
            if m {
                cnt = cnt + 1;
            }
            if !moved && !m {
                assert forall|k2: PacketKind| #[trigger] r.store(k2).ents().len() == o.store(k2).ents().len() by {
                    assert(r.store(k2).ents().len() == rp.store(k2).ents().len());
                }
            }
        }
        moved = moved || m;
        s = lo;
        proof {
            vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way(range_ask() as int, i as int + 1, 1);
        }
        i += 1;
    }
    proof {
        assert(u + i * u <= (n + 1) * u) by (nonlinear_arith)
            requires i <= n, u >= 0;
        assert(c_rs_ranges(n as nat) == (n + 1) * u);
        lemma_unacked_all(r.store(k).ents(), a@);
        assert forall|x: int| 0 <= x < o.store(k).ents().len() && #[trigger] o.store(k).ents()[x].0 == a.largest
            implies acked_largest(r.view(), o.view().backlog.len(), a@, crate::sent_store::rec_view(o.store(k).ents()[x].1)) by {
            let (bi, bx) = choose|bi: int, bx: int| o.view().backlog.len() <= bi < r1.view().backlog.len()
                && 0 <= bx < r1.view().backlog[bi].records.len()
                && #[trigger] r1.view().backlog[bi].records[bx] == crate::sent_store::rec_view(o.store(k).ents()[x].1);
            assert(r.view().backlog[bi] == r1.view().backlog[bi]);
        }
        if let Some((t, q, e)) = sample {
            let x = choose|x: int| 0 <= x < o.store(k).ents().len() && #[trigger] o.store(k).ents()[x].0 == a.largest
                && o.store(k).ents()[x].1.time == t && o.store(k).ents()[x].1.path == q && o.store(k).ents()[x].1.epoch == e;
            assert(acked_largest(r.view(), o.view().backlog.len(), a@, crate::sent_store::rec_view(o.store(k).ents()[x].1)));
        }
    }
    moved
}

/// After the First ACK Range's step (`[s0, a.largest]`): the Largest Acknowledged's record, if held, is in the batch
/// that step pushed.
proof fn lemma_largest_pushed(o: RecSpaces, r: RecSpaces, k: PacketKind, a: SpecAck, s0: u64)
    requires
        o.wf(),
        s0 <= a.largest,
        exists|i: int, j: int| #[trigger] range_push(o, r, k, s0, a.largest, i, j),
    ensures
        forall|x: int| 0 <= x < o.store(k).ents().len() && #[trigger] o.store(k).ents()[x].0 == a.largest
            ==> acked_largest(r.view(), o.view().backlog.len(), a, crate::sent_store::rec_view(o.store(k).ents()[x].1)),
{
    let (i, j) = choose|i: int, j: int| #[trigger] range_push(o, r, k, s0, a.largest, i, j);
    let e = o.store(k).ents();
    assert forall|x: int| 0 <= x < e.len() && #[trigger] e[x].0 == a.largest
        implies acked_largest(r.view(), o.view().backlog.len(), a, crate::sent_store::rec_view(e[x].1)) by {
        o.lemma_wf();
        o.store(k).lemma_wf();
        assert(crate::sent_store::ent_ok(e[x], o.store(k).next_pn_spec(), o.store(k).t_last_spec()));
        assert(i <= x < j);
        let recs = crate::sent_store::recs_view(e.subrange(i, j));
        assert(e.subrange(i, j)[x - i] == e[x]);
        assert(recs[x - i] == crate::sent_store::rec_view(e[x].1));
        let bi = o.view().backlog.len() as int;
        assert(r.view().backlog[bi].records == recs);
        assert(r.view().backlog[bi].records[x - i] == crate::sent_store::rec_view(e[x].1));
    }
}

/// One range's batch (`rec_acked_batches`' tie): `range_cut` finds the in-flight records `[i, j)` of `[lo, hi]` in space
/// `k`'s store (recovery/spaces.rs `on_ack_range_b`), and when there are some they move to the backlog as one
/// acknowledged batch; else the view is as it was and the store's records as many.
pub open spec fn range_push(o: RecSpaces, n: RecSpaces, k: PacketKind, lo: u64, hi: u64, i: int, j: int) -> bool {
    &&& crate::sent_store::range_cut(o.store(k).ents(), lo, hi, i, j)
    &&& if i < j {
        crate::api::recovery::rec_step_push(o.view(), n.view(), k, false, crate::sent_store::recs_view(o.store(k).ents().subrange(i, j)))
    } else {
        &&& n.view() == o.view()
        &&& n.store(k).ents().len() == o.store(k).ents().len()
    }
}

/// A range's batch extends `rec_acked_batches` when it moved records (each inside the range, so inside the frame's
/// ranges, `ack_contains`); else the batches are as they were.
proof fn lemma_batch_push(o: SpecRecovery, rp: RecSpaces, r: RecSpaces, k: PacketKind, a: SpecAck, cnt: nat, idx: int, lo: u64, hi: u64, m: bool)
    requires
        rp.wf(),
        rec_acked_batches(o, rp.view(), k, a, cnt),
        -1 <= idx < a.ranges.len(),
        crate::ack::ack_range(a, idx) == (lo as int, hi as int),
        exists|i: int, j: int| #[trigger] range_push(rp, r, k, lo, hi, i, j) && m == (i < j),
    ensures
        rec_acked_batches(o, r.view(), k, a, if m { cnt + 1 } else { cnt }),
        !m ==> r.store(k).ents().len() == rp.store(k).ents().len(),
{
    let (i, j) = choose|i: int, j: int| #[trigger] range_push(rp, r, k, lo, hi, i, j) && m == (i < j);
    if m {
        let e = rp.store(k).ents();
        let recs = crate::sent_store::recs_view(e.subrange(i, j));
        rp.lemma_wf();
        rp.store(k).lemma_wf();
        assert forall|x: int| 0 <= x < recs.len() implies ack_contains(a, #[trigger] recs[x].pn) by {
            assert(e.subrange(i, j)[x] == e[i + x]);
            assert(crate::sent_store::ent_ok(e[i + x], rp.store(k).next_pn_spec(), rp.store(k).t_last_spec()));
            assert(lo <= e[i + x].0 <= hi);
            assert(crate::ack::ack_range(a, idx).0 <= recs[x].pn <= crate::ack::ack_range(a, idx).1);
        }
        assert(recs.len() > 0);
        assert(rec_acked_batches(o, r.view(), k, a, cnt + 1));
    }
}

/// `lemma_batch_push` for the First ACK Range, from no batch.
proof fn lemma_batch_first(o: RecSpaces, r: RecSpaces, k: PacketKind, a: SpecAck, lo: u64, hi: u64, m: bool)
    requires
        o.wf(),
        crate::ack::ack_range(a, -1) == (lo as int, hi as int),
        exists|i: int, j: int| #[trigger] range_push(o, r, k, lo, hi, i, j) && m == (i < j),
    ensures
        rec_acked_batches(o.view(), r.view(), k, a, if m { 1 } else { 0 }),
        !m ==> r.store(k).ents().len() == o.store(k).ents().len(),
{
    assert(rec_acked_batches(o.view(), o.view(), k, a, 0));
    lemma_batch_push(o.view(), o, r, k, a, 0, -1, lo, hi, m);
}

/// `lemma_batch_push` inside the walk (range `idx` of the frame's Gap/ACK Range pairs).
proof fn lemma_batch_next(o: RecSpaces, rp: RecSpaces, r: RecSpaces, k: PacketKind, a: SpecAck, cnt: nat, idx: int, lo: u64, hi: u64, m: bool)
    requires
        rp.wf(),
        rec_acked_batches(o.view(), rp.view(), k, a, cnt),
        0 <= idx < a.ranges.len(),
        crate::ack::ack_range(a, idx) == (lo as int, hi as int),
        exists|i: int, j: int| #[trigger] range_push(rp, r, k, lo, hi, i, j) && m == (i < j),
    ensures
        rec_acked_batches(o.view(), r.view(), k, a, if m { cnt + 1 } else { cnt }),
        !m ==> r.store(k).ents().len() == rp.store(k).ents().len(),
{
    lemma_batch_push(o.view(), rp, r, k, a, cnt, idx, lo, hi, m);
}

/// `c` is an ACK frame of space `k`.
pub open spec fn ack_cause(c: LdCause, k: PacketKind) -> bool {
    c matches LdCause::Ack { k: k2, .. } && k2 == k
}

/// Every batch from `base` on is one acknowledged in space `k`.
#[verifier::opaque]
pub open spec fn batches_acked(v: SpecRecovery, base: nat, k: PacketKind) -> bool {
    forall|i: int| base <= i < v.backlog.len() ==> !(#[trigger] v.backlog[i]).lost && v.backlog[i].space == crate::api::recovery::sp(k)
}

/// The batches an ACK's ranges push are.
proof fn lemma_batches_acked(o: SpecRecovery, m: SpecRecovery, k: PacketKind, a: SpecAck, cnt: nat)
    requires
        rec_acked_batches(o, m, k, a, cnt),
    ensures
        batches_acked(m, o.backlog.len(), k),
        o.backlog.len() <= m.backlog.len(),
    decreases cnt,
{
    reveal(batches_acked);
    if cnt > 0 {
        let (mid, recs) = choose|mid: SpecRecovery, recs: Seq<SpecRecord>|
            {
                &&& rec_acked_batches(o, mid, k, a, (cnt - 1) as nat)
                &&& recs.len() > 0
                &&& forall|x: int| 0 <= x < recs.len() ==> ack_contains(a, #[trigger] recs[x].pn)
                &&& #[trigger] rec_step_push(mid, m, k, false, recs)
            };
        lemma_batches_acked(o, mid, k, a, (cnt - 1) as nat);
        assert forall|i: int| o.backlog.len() <= i < m.backlog.len() implies !(#[trigger] m.backlog[i]).lost
            && m.backlog[i].space == crate::api::recovery::sp(k) by {
            if i < mid.backlog.len() {
                assert(m.backlog[i] == mid.backlog[i]);
            }
        }
    }
}

/// The Largest Acknowledged's record is among the packets detected acknowledged.
proof fn lemma_largest_acked_in(v: SpecRecovery, base: nat, k: PacketKind, a: SpecAck, s: SpecRecord)
    requires
        batches_acked(v, base, k),
        acked_largest(v, base, a, s),
    ensures
        acked_in(v, k, s),
{
    reveal(batches_acked);
    let (i, x) = choose|i: int, x: int|
        base <= i < v.backlog.len() && 0 <= x < v.backlog[i].records.len() && #[trigger] v.backlog[i].records[x] == s;
    assert(v.backlog[i].records[x] == s && !v.backlog[i].lost);
}

/// `rs_range_step`'s ensures from `on_ack_range_b`'s (split for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_range_step(o: RecSpaces, r: RecSpaces, k: PacketKind, lo: u64, hi: u64, idx: int, c: LdCause, moved: bool)
    requires
        o.wf(),
        r.wf(),
        lo <= hi,
        ack_cause(c, k) && -1 <= idx < c->a.ranges.len(),
        crate::ack::ack_range(c->a, idx) == (lo as int, hi as int),
        o.store(k).largest_acked_spec() matches Some(l) && hi <= l < o.store(k).next_pn_spec(),
        crate::api::recovery::rec_weight(r.view()) <= crate::api::recovery::rec_weight(o.view()),
        crate::recovery::spaces::epochs_kept(o.view(), r.view()),
        r.clock() == o.clock(),
        r.others_same(o, k),
        r.store(k).next_pn_spec() == o.store(k).next_pn_spec(),
        r.store(k).issued() == o.store(k).issued(),
        r.store(k).largest_acked_spec() == o.store(k).largest_acked_spec(),
        exists|i: int, j: int|
        {
            &&& crate::sent_store::range_cut(o.store(k).ents(), lo, hi, i, j)
            &&& moved == (i < j)
            &&& r.ld_did(o, LdAct::Acked { k, lo, hi, i, j })
            &&& r.store(k).ents() == o.store(k).ents().subrange(0, i) + crate::sent_store::mark_first(
                o.store(k).ents().subrange(j, o.store(k).ents().len() as int),
            )
            &&& if i < j {
                crate::api::recovery::rec_step_push(o.view(), r.view(), k, false, crate::sent_store::recs_view(o.store(k).ents().subrange(i, j)))
            } else {
                r.view() == o.view()
            }
        },
        forall|k2: PacketKind| #[trigger] r.pieces(k2) == o.pieces(k2),
    ensures
        rs_ack_kept(o, r),
        ld_by(o.ld(), r.ld(), c),
        newly(r.ld().steps, k) == (newly(o.ld().steps, k) || moved),
        ranges_on(o.ld(), r.ld()),
        forall|k2: PacketKind| #[trigger] r.store(k2).largest_acked_spec() == o.store(k2).largest_acked_spec(),
        forall|k2: PacketKind| crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) ==> #[trigger] r.store(k2) == o.store(k2),
        r.view().loss_time == o.view().loss_time,
        exists|i: int, j: int| #[trigger] range_push(o, r, k, lo, hi, i, j) && moved == (i < j),
        exists|i: int, j: int| #[trigger] range_cut_ents(o.store(k).ents(), r.store(k).ents(), lo, hi, i, j),
        grown(o.view().backlog, r.view().backlog),
        moved_to(o.store(k).ents(), r.store(k).ents(), r.view().backlog, o.view().backlog.len(), k, false, lo, hi),
{
    lemma_same_sp_others(r, o, k);
    o.lemma_wf();
    r.lemma_wf();
    let (i, j) = choose|i: int, j: int|
        {
            &&& crate::sent_store::range_cut(o.store(k).ents(), lo, hi, i, j)
            &&& moved == (i < j)
            &&& r.ld_did(o, LdAct::Acked { k, lo, hi, i, j })
            &&& r.store(k).ents() == o.store(k).ents().subrange(0, i) + crate::sent_store::mark_first(
                o.store(k).ents().subrange(j, o.store(k).ents().len() as int),
            )
            &&& if i < j {
                crate::api::recovery::rec_step_push(o.view(), r.view(), k, false, crate::sent_store::recs_view(o.store(k).ents().subrange(i, j)))
            } else {
                r.view() == o.view()
            }
        };
    assert forall|k2: PacketKind| #[trigger] r.store(k2).next_pn_spec() == o.store(k2).next_pn_spec() by {}
    assert forall|k2: PacketKind| #[trigger] r.store(k2).largest_acked_spec() == o.store(k2).largest_acked_spec() by {}
    assert(r.view().loss_time == o.view().loss_time);
    lemma_by_refl(o.ld(), c);
    r.lemma_did_by(o, LdAct::Acked { k, lo, hi, i, j }, o.ld(), c);
    r.lemma_did_facts(o, LdAct::Acked { k, lo, hi, i, j });
    r.lemma_did_one(o, LdAct::Acked { k, lo, hi, i, j });
    lemma_ranges_one(o.ld(), r.ld(), LdAct::Acked { k, lo, hi, i, j });
    lemma_range_moved(o, r, k, lo, hi, i, j);
    assert(range_push(o, r, k, lo, hi, i, j));
    assert(range_cut_ents(o.store(k).ents(), r.store(k).ents(), lo, hi, i, j));
    super::sizes::lemma_sub_cut(o.store(k).ents(), i, j);
    super::sizes::lemma_rs_sub_step(o, r, k);
}

/// The bytes one range of an ACK, or the loss after it, asks for at most: the nodes of a split's two joins.
pub open spec fn range_ask() -> nat {
    2 * byteq::avl::node_bytes::<crate::sent::SentRecord>()
}

/// The bytes that processing an ACK of `n` ranges after the first asks for at most.
pub open spec fn ack_ask(n: nat) -> nat {
    (n + 2) * range_ask()
}

/// One range `[lo, hi]` of an ACK on `rs`: `on_ack_range_b`, with what `rs_ack_ranges` keeps and its batch
/// (`range_push`).
fn rs_range_step(r: &mut RecSpaces, k: PacketKind, lo: u64, hi: u64, Ghost(idx): Ghost<int>, Ghost(c): Ghost<LdCause>, Tracked(bud): Tracked<&mut Budget>) -> (moved: bool)
    requires
        old(r).wf(),
        lo <= hi,
        ack_cause(c, k) && -1 <= idx < c->a.ranges.len(),
        crate::ack::ack_range(c->a, idx) == (lo as int, hi as int),
        old(r).store(k).largest_acked_spec() matches Some(l) && hi <= l < old(r).store(k).next_pn_spec(),
        old(bud).n() >= crate::sent_store::c_st_range() + crate::api::cost::x_rec(0),
    ensures
        final(bud).asked() <= old(bud).asked() + range_ask(),
        rs_ack_kept(*old(r), *final(r)),
        ld_by(old(r).ld(), final(r).ld(), c),
        newly(final(r).ld().steps, k) == (newly(old(r).ld().steps, k) || moved),
        ranges_on(old(r).ld(), final(r).ld()),
        forall|k2: PacketKind| #[trigger] final(r).store(k2).largest_acked_spec() == old(r).store(k2).largest_acked_spec(),
        forall|k2: PacketKind| crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) ==> #[trigger] final(r).store(k2) == old(r).store(k2),
        final(r).view().loss_time == old(r).view().loss_time,
        exists|i: int, j: int| #[trigger] range_push(*old(r), *final(r), k, lo, hi, i, j) && moved == (i < j),
        exists|i: int, j: int| #[trigger] range_cut_ents(old(r).store(k).ents(), final(r).store(k).ents(), lo, hi, i, j),
        grown(old(r).view().backlog, final(r).view().backlog),
        moved_to(old(r).store(k).ents(), final(r).store(k).ents(), final(r).view().backlog, old(r).view().backlog.len(), k, false, lo, hi),
        old(bud).n() - final(bud).n() <= crate::sent_store::c_st_range() + crate::api::cost::x_rec(0),
{
    let ghost o = *r;
    let moved = r.on_ack_range_b(k, lo, hi, Tracked(bud));
    proof { lemma_range_step(o, *r, k, lo, hi, idx, c, moved); }
    moved
}

/// A range step's store: the records of `[lo, hi]` (`i..j`) cut out, the next one marked.
pub open spec fn range_cut_ents(e: Seq<(u64, crate::sent::SentRecord)>, n: Seq<(u64, crate::sent::SentRecord)>, lo: u64, hi: u64, i: int, j: int) -> bool {
    &&& crate::sent_store::range_cut(e, lo, hi, i, j)
    &&& n == e.subrange(0, i) + crate::sent_store::mark_first(e.subrange(j, e.len() as int))
}

/// No record of `s` lies in one of `a`'s ranges before range `i` (range -1 is the First ACK Range).
pub open spec fn ents_unacked(s: Seq<(u64, crate::sent::SentRecord)>, a: crate::ack::SpecAck, i: int) -> bool {
    forall|x: int, y: int| 0 <= x < s.len() && -1 <= y < i ==>
        !(crate::ack::ack_range(a, y).0 <= (#[trigger] s[x]).0 && (s[x].0 as int) <= #[trigger] crate::ack::ack_range(a, y).1)
}

/// A range step for range `i` (`[lo, hi]`) extends `ents_unacked` past range `i`: what is left keeps its packet
/// numbers and holds none of `[lo, hi]`.
proof fn lemma_unacked_from(e: Seq<(u64, crate::sent::SentRecord)>, n: Seq<(u64, crate::sent::SentRecord)>, a: crate::ack::SpecAck, i: int, lo: u64, hi: u64)
    requires
        -1 <= i,
        ents_unacked(e, a, i),
        crate::ack::ack_range(a, i) == (lo as int, hi as int),
        exists|ci: int, cj: int| #[trigger] range_cut_ents(e, n, lo, hi, ci, cj),
    ensures
        ents_unacked(n, a, i + 1),
{
    let (ci, cj) = choose|ci: int, cj: int| #[trigger] range_cut_ents(e, n, lo, hi, ci, cj);
    let t = e.subrange(cj, e.len() as int);
    assert forall|x: int, y: int| 0 <= x < n.len() && -1 <= y < i + 1 implies
        !(crate::ack::ack_range(a, y).0 <= (#[trigger] n[x]).0 && (n[x].0 as int) <= #[trigger] crate::ack::ack_range(a, y).1) by {
        let w = if x < ci { x } else { x - ci + cj };
        if x < ci {
            assert(n[x] == e[x]);
        } else {
            assert(n[x] == crate::sent_store::mark_first(t)[x - ci]);
            assert(t[x - ci] == e[w]);
        }
        assert(n[x].0 == e[w].0);
        if y < i {
            assert(!(crate::ack::ack_range(a, y).0 <= e[w].0 && (e[w].0 as int) <= crate::ack::ack_range(a, y).1));
        }
    }
}

/// Past the last range no record of `s` is one `a` acknowledges.
proof fn lemma_unacked_all(s: Seq<(u64, crate::sent::SentRecord)>, a: crate::ack::SpecAck)
    requires
        ents_unacked(s, a, a.ranges.len() as int),
    ensures
        none_acked(s, a),
{
    assert forall|x: int| 0 <= x < s.len() implies !ack_contains(a, #[trigger] s[x].0) by {
        if ack_contains(a, s[x].0) {
            let y = choose|y: int| -1 <= y < a.ranges.len() && (#[trigger] crate::ack::ack_range(a, y)).0 <= s[x].0
                <= crate::ack::ack_range(a, y).1;
            assert(!(crate::ack::ack_range(a, y).0 <= s[x].0 && (s[x].0 as int) <= crate::ack::ack_range(a, y).1));
        }
    }
}

/// Every record is stored under its packet number.
proof fn lemma_keyed(r: RecSpaces, k: PacketKind)
    requires
        r.wf(),
    ensures
        forall|x: int| 0 <= x < r.store(k).ents().len() ==> (#[trigger] r.store(k).ents()[x]).0 == r.store(k).ents()[x].1.pn,
{
    r.lemma_wf();
    r.store(k).lemma_wf();
    let e = r.store(k).ents();
    assert forall|x: int| 0 <= x < e.len() implies (#[trigger] e[x]).0 == e[x].1.pn by {
        assert(crate::sent_store::ent_ok(e[x], r.store(k).next_pn_spec(), r.store(k).t_last_spec()));
    }
}

/// Two steps on space `k` alone.
proof fn lemma_others_two(o: RecSpaces, m: RecSpaces, n: RecSpaces, k: PacketKind)
    requires
        forall|k2: PacketKind| k2 != k ==> #[trigger] m.store(k2) == o.store(k2),
        forall|k2: PacketKind| crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) ==> #[trigger] n.store(k2) == m.store(k2),
    ensures
        forall|k2: PacketKind| k2 != k ==> #[trigger] n.store(k2) == o.store(k2),
{
    assert forall|k2: PacketKind| k2 != k implies #[trigger] n.store(k2) == o.store(k2) by {
        assert(m.store(k2) == o.store(k2));
        match k2 { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
    }
}

/// `rec_ack_step` from its parts: `cnt` batches to `m`, then nothing or `rec_ack_after`.
proof fn lemma_step_of(o: SpecRecovery, m: SpecRecovery, n: SpecRecovery, k: PacketKind, a: SpecAck, now: u64, tp: AckTp, cnt: nat)
    requires
        rec_acked_batches(o, m, k, a, cnt),
        if cnt == 0 { n == m } else { rec_ack_after(m, n, k, a, now, tp, o.backlog.len()) },
    ensures
        rec_ack_step(o, n, k, a, now, tp),
{
}

/// `rs_on_ack`'s Largest Acknowledged and `lt_ok` clauses when no range moved a record: `o` to `r1` raises space `k`'s
/// Largest Acknowledged, `r1` to `r` is the ranges.
proof fn lemma_ranges_lt(o: RecSpaces, r1: RecSpaces, r: RecSpaces, k: PacketKind)
    requires
        r1.view() == o.view(),
        r1.store(k).ents() == o.store(k).ents(),
        forall|k2: PacketKind| k2 != k ==> #[trigger] r1.store(k2) == o.store(k2),
        forall|k2: PacketKind| #[trigger] r.store(k2).largest_acked_spec() == r1.store(k2).largest_acked_spec(),
        forall|k2: PacketKind| #[trigger] r.store(k2).ents().len() == r1.store(k2).ents().len(),
        r.view().loss_time == r1.view().loss_time,
    ensures
        forall|k2: PacketKind| k2 != k ==> #[trigger] r.store(k2).largest_acked_spec() == o.store(k2).largest_acked_spec(),
        lt_ok(o) ==> lt_ok(r),
{
    assert forall|k2: PacketKind| k2 != k implies #[trigger] r.store(k2).largest_acked_spec() == o.store(k2).largest_acked_spec() by {
        assert(r1.store(k2) == o.store(k2));
    }
    if lt_ok(o) {
        assert forall|k2: PacketKind| #[trigger] r.store(k2).ents().len() == 0 implies r.view().loss_time[crate::api::recovery::sp(k2)] is None by {
            assert(r.store(k2).ents().len() == r1.store(k2).ents().len());
            if k2 != k {
                assert(r1.store(k2) == o.store(k2));
            }
            assert(o.store(k2).ents().len() == 0);
        }
    }
}

/// `lemma_ranges_lt` when a range moved a record: `r1` to `r2` is the ranges, `r2` to `r` is `rs_ack_after`.
proof fn lemma_after_lt(o: RecSpaces, r1: RecSpaces, r2: RecSpaces, r: RecSpaces, k: PacketKind)
    requires
        r1.view() == o.view(),
        forall|k2: PacketKind| k2 != k ==> #[trigger] r1.store(k2) == o.store(k2),
        forall|k2: PacketKind| #[trigger] r2.store(k2).largest_acked_spec() == r1.store(k2).largest_acked_spec(),
        forall|k2: PacketKind| crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) ==> #[trigger] r2.store(k2) == r1.store(k2),
        r2.view().loss_time == r1.view().loss_time,
        forall|k2: PacketKind| #[trigger] r.store(k2).largest_acked_spec() == r2.store(k2).largest_acked_spec(),
        r.store(k).ents().len() == 0 ==> r.view().loss_time[crate::api::recovery::sp(k)] is None,
        others_kept(r2, r, k),
    ensures
        forall|k2: PacketKind| k2 != k ==> #[trigger] r.store(k2).largest_acked_spec() == o.store(k2).largest_acked_spec(),
        lt_ok(o) ==> lt_ok(r),
{
    assert forall|k2: PacketKind| k2 != k implies #[trigger] r.store(k2).largest_acked_spec() == o.store(k2).largest_acked_spec() by {
        assert(r1.store(k2) == o.store(k2));
        assert(r2.store(k2).largest_acked_spec() == r1.store(k2).largest_acked_spec());
    }
    lemma_others_two(o, r1, r2, k);
    if lt_ok(o) {
        assert forall|k2: PacketKind| #[trigger] r.store(k2).ents().len() == 0 implies r.view().loss_time[crate::api::recovery::sp(k2)] is None by {
            if k2 != k {
                assert(r2.store(k2) == o.store(k2));
                assert(crate::api::recovery::sp(k2) != crate::api::recovery::sp(k)) by {
                    match k2 { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                    match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                }
                assert(r.store(k2) == r2.store(k2));
            }
        }
    }
}

/// `ack_exact` from the Largest Acknowledged's raise (`o` to `r1`) and the ranges (`r1` to `r`).
proof fn lemma_exact_ranges(o: RecSpaces, r1: RecSpaces, r: RecSpaces, k: PacketKind, a: SpecAck)
    requires
        r1.view() == o.view(),
        r1.store(k).ents() == o.store(k).ents(),
        forall|k2: PacketKind| k2 != k ==> #[trigger] r1.store(k2) == o.store(k2),
        forall|k2: PacketKind| crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) ==> #[trigger] r.store(k2) == r1.store(k2),
        none_acked(r.store(k).ents(), a),
        ack_split(r1.store(k).ents(), r.store(k).ents(), r.view().backlog, r1.view().backlog.len(), k, a),
    ensures
        ack_exact(o, r, k, a),
{
    reveal(ack_exact);
    lemma_others_two(o, r1, r, k);
}

/// `lemma_exact_ranges` up to `r2`, then the loss pass (`r2` to `r`).
proof fn lemma_exact_lost(o: RecSpaces, r1: RecSpaces, r2: RecSpaces, r: RecSpaces, k: PacketKind, a: SpecAck)
    requires
        r1.view() == o.view(),
        r1.store(k).ents() == o.store(k).ents(),
        forall|k2: PacketKind| k2 != k ==> #[trigger] r1.store(k2) == o.store(k2),
        forall|k2: PacketKind| crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) ==> #[trigger] r2.store(k2) == r1.store(k2),
        others_kept(r2, r, k),
        none_acked(r2.store(k).ents(), a),
        ack_split(r1.store(k).ents(), r2.store(k).ents(), r2.view().backlog, r1.view().backlog.len(), k, a),
        r1.view().backlog.len() <= r2.view().backlog.len(),
        moved_to(r2.store(k).ents(), r.store(k).ents(), r.view().backlog, r2.view().backlog.len(), k, true, 0, u64::MAX),
        grown(r2.view().backlog, r.view().backlog),
    ensures
        ack_exact(o, r, k, a),
{
    reveal(ack_exact);
    lemma_split_lost(o.store(k).ents(), r2.store(k).ents(), r.store(k).ents(), r2.view().backlog, r.view().backlog,
        o.view().backlog.len(), k, a);
    lemma_others_two(o, r1, r2, k);
    lemma_others_two(o, r2, r, k);
}

/// `on_ack_range_b`'s cut `[i, j)` as `moved_to`.
proof fn lemma_range_moved(o: RecSpaces, r: RecSpaces, k: PacketKind, lo: u64, hi: u64, i: int, j: int)
    requires
        o.wf(),
        range_push(o, r, k, lo, hi, i, j),
        range_cut_ents(o.store(k).ents(), r.store(k).ents(), lo, hi, i, j),
    ensures
        moved_to(o.store(k).ents(), r.store(k).ents(), r.view().backlog, o.view().backlog.len(), k, false, lo, hi),
        grown(o.view().backlog, r.view().backlog),
{
    lemma_keyed(o, k);
    let (e, n) = (o.store(k).ents(), r.store(k).ents());
    let t = e.subrange(j, e.len() as int);
    let f = crate::sent_store::mark_first(t);
    assert forall|y: int| i <= y < n.len() implies (#[trigger] n[y]).0 == e[y + j - i].0 && same_rec(
        crate::sent_store::rec_view(n[y].1),
        crate::sent_store::rec_view(e[y + j - i].1),
    ) by {
        assert(n[y] == f[y - i]);
        assert(t[y - i] == e[y + j - i]);
    }
    let c = crate::api_spec::conn_api::SpecRecBatch {
        lost: false,
        space: crate::api::recovery::sp(k) as nat,
        gen: o.view().space_gen[crate::api::recovery::sp(k)],
        records: crate::sent_store::recs_view(e.subrange(i, j)),
        next: 0,
        floor: crate::api::recovery::pc_floor(o.view(), k),
    };
    lemma_moved(e, n, o.view().backlog, r.view().backlog, c, k, lo, hi, i, j);
}

/// `on_lost_b`'s cut, the oldest `n` records, as `moved_to`.
proof fn lemma_lost_moved(o: RecSpaces, r: RecSpaces, k: PacketKind, n: int)
    requires
        o.wf(),
        0 <= n <= o.store(k).ents().len(),
        r.store(k).ents() == o.store(k).ents().skip(n),
        if n > 0 {
            rec_step_push(o.view(), r.view(), k, true, crate::sent_store::recs_view(o.store(k).ents().take(n)))
        } else {
            r.view() == o.view()
        },
    ensures
        moved_to(o.store(k).ents(), r.store(k).ents(), r.view().backlog, o.view().backlog.len(), k, true, 0, u64::MAX),
        grown(o.view().backlog, r.view().backlog),
{
    lemma_keyed(o, k);
    let e = o.store(k).ents();
    assert(e.take(n) =~= e.subrange(0, n));
    let c = crate::api_spec::conn_api::SpecRecBatch {
        lost: true,
        space: crate::api::recovery::sp(k) as nat,
        gen: o.view().space_gen[crate::api::recovery::sp(k)],
        records: crate::sent_store::recs_view(e.subrange(0, n)),
        next: 0,
        floor: crate::api::recovery::pc_floor(o.view(), k),
    };
    lemma_moved(e, r.store(k).ents(), o.view().backlog, r.view().backlog, c, k, 0, u64::MAX, 0, n);
}

/// The loss pass of an ACK that newly acknowledged a record (RFC 9002 A.7 `DetectAndRemoveLostPackets`, §6.1), then
/// the space's loss time (§6.1.2): `rec_ack_chain`'s last two steps, tied to `on_lost_b`'s `lost_cut` and
/// `loss_time_b`'s `loss_time_of`.
fn rs_ack_loss(r: &mut RecSpaces, k: PacketKind, t: u64, delay: u64, Ghost(q): Ghost<PathId>, Ghost(c): Ghost<LdCause>, Tracked(bud): Tracked<&mut Budget>)
    requires
        old(r).wf(),
        ack_cause(c, k) && c->Ack_now == t && c->q == q,
        old(r).view().rtt.contains_key(q),
        delay == crate::api::recovery::loss_delay_spec(old(r).view().rtt[q]),
        old(r).store(k).largest_acked_spec() is Some,
        old(bud).n() >= c_rs_loss(),
    ensures
        final(bud).asked() <= old(bud).asked() + range_ask(),
        crate::api_spec::ld_heard::passed(old(r).ld(), final(r).ld(), k, t, q),
        final(r).wf(),
        // Every packet it declares lost is one §6.1 declares lost.
        ld_by(old(r).ld(), final(r).ld(), c),
        crate::recovery::spaces::epochs_kept(old(r).view(), final(r).view()),
        crate::api::recovery::rec_weight(final(r).view()) <= crate::api::recovery::rec_weight(old(r).view()),
        forall|k2: PacketKind| #[trigger] final(r).store(k2).next_pn_spec() == old(r).store(k2).next_pn_spec(),
        forall|k2: PacketKind| #[trigger] final(r).pieces(k2) == old(r).pieces(k2),
        final(r).view().space_gen == old(r).view().space_gen,
        final(r).view().cc.dom() == old(r).view().cc.dom(),
        final(r).clock() == old(r).clock(),
        forall|k2: PacketKind| #[trigger] final(r).store(k2).largest_acked_spec() == old(r).store(k2).largest_acked_spec(),
        final(r).view().loss_time[crate::api::recovery::sp(k)] == crate::recovery::spaces::loss_time_of(final(r).store(k), delay),
        forall|k2: PacketKind| crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) ==> #[trigger] final(r).store(k2)
            == old(r).store(k2) && final(r).view().loss_time[crate::api::recovery::sp(k2)] == old(r).view().loss_time[crate::api::recovery::sp(k2)],
        lt_ok(*old(r)) ==> lt_ok(*final(r)),
        super::sizes::rs_sub(*old(r), *final(r)),
        moved_to(old(r).store(k).ents(), final(r).store(k).ents(), final(r).view().backlog, old(r).view().backlog.len(), k, true, 0, u64::MAX),
        grown(old(r).view().backlog, final(r).view().backlog),
        exists|m4: SpecRecovery, lt: Option<u64>| #[trigger] crate::api::recovery::rec_step_loss_time(m4, final(r).view(), k, lt)
            && (m4 == old(r).view() || exists|recs: Seq<SpecRecord>| recs.len() > 0 && #[trigger] crate::api::recovery::rec_step_push(old(r).view(), m4, k, true, recs)),
        old(bud).n() - final(bud).n() <= c_rs_loss(),
{
    let ghost r0 = *r;
    proof {
        crate::api::cost::lemma_rec_cost_values();
        crate::sent_store::lemma_st_costs();
    }
    r.on_lost_b(k, t, delay, Ghost(q), Tracked(bud));
    let ghost r1 = *r;
    proof {
        lemma_same_sp_others(r1, r0, k);
        let la = r0.store(k).largest_acked_spec()->0;
        let n = choose|n: int|
            {
                &&& #[trigger] crate::sent_store::lost_cut(r0.store(k).ents(), la, t, delay, n)
                &&& r1.ld_did(r0, LdAct::Lost { k, now: t, q, n })
                &&& r1.store(k).ents() == r0.store(k).ents().skip(n)
                &&& if n > 0 {
                    crate::api::recovery::rec_step_push(r0.view(), r1.view(), k, true, crate::sent_store::recs_view(r0.store(k).ents().take(n)))
                } else {
                    r1.view() == r0.view()
                }
            };
        lemma_by_refl(r0.ld(), c);
        r1.lemma_did_by(r0, LdAct::Lost { k, now: t, q, n }, r0.ld(), c);
        r1.lemma_did_one(r0, LdAct::Lost { k, now: t, q, n });
        lemma_lost_moved(r0, r1, k, n);
        if n > 0 {
            assert(crate::sent_store::recs_view(r0.store(k).ents().take(n)).len() > 0);
        }
        assert(r1.view().loss_time == r0.view().loss_time);
    }
    r.loss_time_b(k, delay, Ghost(q), Tracked(bud));
    proof {
        r.lemma_did_by(r1, LdAct::LossTime { k, q }, r0.ld(), c);
        r.lemma_did_one(r1, LdAct::LossTime { k, q });
        assert(r.ld().steps.take(r0.ld().steps.len() as int) =~= r0.ld().steps);
        assert(r.store(k) == r1.store(k));
        let lt = crate::recovery::spaces::loss_time_of(r1.store(k), delay);
        r1.lemma_wf();
        assert(r.view().loss_time == r1.view().loss_time.update(crate::api::recovery::sp(k), lt));
        assert(crate::api::recovery::rec_step_loss_time(r1.view(), r.view(), k, lt));
        assert forall|k2: PacketKind| #[trigger] r.store(k2).largest_acked_spec() == r0.store(k2).largest_acked_spec()
            && r.store(k2).next_pn_spec() == r0.store(k2).next_pn_spec() by {
            if crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) {
                assert(r1.store(k2) == r0.store(k2));
            } else {
                assert(k2 == k) by {
                    match k2 { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                    match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                }
            }
        }
        assert forall|k2: PacketKind| crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) implies #[trigger] r.store(k2)
            == r0.store(k2) && r.view().loss_time[crate::api::recovery::sp(k2)] == r0.view().loss_time[crate::api::recovery::sp(k2)] by {
            assert(r.store(k2) == r1.store(k2));
        }
        assert forall|k2: PacketKind| #[trigger] r.store(k2).ents().len() == 0 && lt_ok(r0)
            implies r.view().loss_time[crate::api::recovery::sp(k2)] is None by {
            if crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) {
                assert(r.store(k2) == r0.store(k2));
            }
        }
        let n = choose|n: int| #[trigger] crate::sent_store::lost_cut(r0.store(k).ents(), r0.store(k).largest_acked_spec()->0, t, delay, n)
            && r1.store(k).ents() == r0.store(k).ents().skip(n);
        super::sizes::lemma_sub_skip(r0.store(k).ents(), n);
        super::sizes::lemma_rs_sub_step(r0, *r, k);
    }
}

/// `on_ack_frame_rs`'s tie after the ACK (split for the rlimit): `rs` stepped by `rs_on_ack` and nothing else, so
/// `wf` holds again.
proof fn lemma_ack_conn(c0: Connection, c1: Connection)
    requires
        c0.wf(),
        c1 == (Connection { rs: c1.rs, ..c0 }),
        rs_ack_kept(c0.rs, c1.rs),
        lt_ok(c0.rs) ==> lt_ok(c1.rs),
    ensures
        c1.wf(),
{
    reveal(parts::wf_pn);
    assert(c0.wf_pn());
    super::sizes::lemma_sizes_ok_sub(c0.out_log@, c0.rs, c1.rs);
    super::sizes::lemma_rs_sub_empty(c0.rs, c1.rs);
    Connection::lemma_rs_conn(c0, c1);
}

impl Connection {
    /// An ACK frame of space `k` on the budgeted chain (QC6-CUT5 O1; RFC 9002 A.7): `rs_on_ack` on `rs` with the clock
    /// clamped to the latest send (ruling QC6A2-R4), the active path's estimator and the peer's `max_ack_delay`. The
    /// acknowledged records' frames are the backlog's (`backlog_step`, ruling L-QC-1).
    #[verifier::spinoff_prover]
    pub(super) fn on_ack_frame_rs(
        &mut self,
        k: PacketKind,
        a: &AckFrame,
        now: u64,
        Tracked(bud): Tracked<&mut Budget>,
    ) -> (r: Result<(), u64>)
        requires
            old(self).wf(),
            old(self).phase_spec() is Open,
            rfc_ack_ranges_valid(a.largest, a.first_range, a.ranges@),
            crate::frame::frame_wf(SpecFrame::Ack(a@)),
            old(bud).n() >= c_rs_ack(a.ranges@.len() as nat),
        ensures
            final(bud).asked() <= old(bud).asked() + ack_ask(a.ranges@.len()),
            Connection::n9_kept(*old(self), *final(self)),
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            r matches Err(c) ==> c <= VARINT_MAX,
            // Both ways: an ACK of a packet we did not send is refused, and no other (RFC 9000 §13.1).
            r is Err <==> crate::sent_store::allowed_ack_largest_err(a.largest, old(self).sent(k).next_pn_spec()),
            r is Err ==> r == Err::<(), u64>(crate::codes::PROTOCOL_VIOLATION),
            // C8: the refusal in the RFC's quantities, the wire trace and the frame's field.
            r matches Err(c) ==> frame_refused(old(self).out_log(), k, SpecFrame::Ack(a@), c),
            Connection::rw_kept(*old(self), *final(self)),
            forall|src: ISet<SpecFrame>| #[trigger] Connection::streams_rx(*old(self), *final(self), src),
            final(self).events == old(self).events,
            // QC6-LIFT: the step on `rs` (RFC 9002 A.7; `rec_ack_step` at the call's time, before the clamp), and nothing
            // else moves.
            r is Ok ==> rec_ack_step(old(self).rs_view()->0, final(self).rs_view()->0, k, a@, now, old(self).peer_ack_tp_spec()),
            r is Ok ==> crate::api_spec::ld_heard::ld_acked(old(self).ld_run(), final(self).ld_run(), k, a@, now, old(self).peer_ack_tp_spec()),
            r is Err ==> final(self).rs == old(self).rs,
            // T4: the verdict, and what moved (frame_stop.rs).
            old(self).phase_spec() is Open ==> forall|d: Seq<u8>| #[trigger] Connection::frame_judged(*old(self), *final(self), k, d, SpecFrame::Ack(a@), r),
            // P6ACK-R2.
            r is Ok ==> ack_exact(old(self).rs, final(self).rs, k, a@),
            *final(self) == (Connection { rs: final(self).rs, ..*old(self) }),
            old(bud).n() - final(bud).n() <= c_rs_ack(a.ranges@.len() as nat),
            // RFC 9002 §6.1.2: the loss pass is by the active path's time threshold.
            r is Ok ==> crate::api_spec::ack_path::passes_on(final(self).ld_run().steps, old(self).ld_run().steps.len() as int, path_slot(old(self).paths.active_spec())),
    {
        let ghost c0 = *self;
        proof {
            reveal(parts::wf_pn);
            reveal(parts::wf_parts);
            self.paths.lemma_wf();
            assert(c0.wf_pn());
        }
        let a_path = self.paths.active();
        let tp = self.peer_ack_tp();
        proof {
            assert(self.paths.ids().contains(a_path));
            crate::api_spec::evict::lemma_slots(self.paths.ids());
            assert(self.rs.view().cc.contains_key(path_slot(a_path)));
            self.rs.lemma_wf();
        }
        let c = self.rs.clock_val();
        let t = if now > c { now } else { c };
        let ghost r0 = self.rs;
        let res = rs_on_ack(&mut self.rs, k, a, t, slot_of(a_path), tp, Tracked(bud));
        proof {
            lemma_ack_conn(c0, *self);
            Connection::lemma_rx_cut(c0, *self);
            if res is Ok {
                lemma_crypt_ack(self.ctx_i, self.ctx_h, r0.ld(), self.rs.ld(), k, a@, t, tp.mad);
            }
            if res is Err {
                lemma_ack_largest_rfc(c0.out_log@, k, a.largest, r0.store(k).next_pn_spec());
            }
            reveal(Connection::frame_judged); reveal(super::frame_stop::given_by);
            reveal(frame_stop);
            reveal(frame_moves);
            assert(r0.store(PacketKind::Initial).next_pn_spec() == self.rs.store(PacketKind::Initial).next_pn_spec());
            assert(r0.store(PacketKind::Handshake).next_pn_spec() == self.rs.store(PacketKind::Handshake).next_pn_spec());
            assert(r0.store(PacketKind::OneRtt).next_pn_spec() == self.rs.store(PacketKind::OneRtt).next_pn_spec());
            if res is Ok {
                r0.lemma_fl(k);
                lemma_rec_ack_step_now(r0.view(), self.rs.view(), k, a@, t, now, tp);
            }
        }
        res
    }
}

} // verus!

//! Receive: an ACK frame on the budgeted chain's recovery `rs` (QC6-CUT4 L3; RFC 9002 A.7).

use super::*;
use crate::api_spec::conn_api::{SpecRecord, SpecRecovery};
use crate::sent::MAX_ACK_RANGES_IN;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::api::recovery::{rec_step_loss_time, rec_step_push, rec_step_sample};

verus! {

/// The ranges' part of `rs_on_ack`: the First ACK Range and the next `MAX_ACK_RANGES_IN`, `on_ack_range_b` each.
pub open spec fn c_rs_ranges() -> nat {
    ((MAX_ACK_RANGES_IN + 1) * (crate::sent_store::c_st_range() + crate::api::cost::x_rec(0))) as nat
}

/// `rs_on_ack`'s bound: the ranges, the RTT sample's lookup and step, the PTO backoff's reset, the loss delay and the
/// loss pass. One frame's `c_unit()` covers it (`lemma_rs_ack_room`).
pub open spec fn c_rs_ack() -> nat {
    c_rs_ranges() + (byteq::avl::c_get() * (crate::sent_store::h_st() + 1) + crate::api::cost::x_rec(0))
        + crate::api::cost::x_rec(0) + crate::api::cost::x_rec(0) + c_rs_loss()
}

pub proof fn lemma_rs_ack_room()
    ensures
        c_rs_ack() <= c_unit(),
{
    crate::api::cost::lemma_rec_cost_values();
    crate::sent_store::lemma_st_costs();
    assert(byteq::avl::c_get() * (crate::sent_store::h_st() + 1) <= 0x1000) by (compute);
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
/// (§13.1), the First ACK Range and the next `MAX_ACK_RANGES_IN` moved to the backlog (their frames are reported by
/// the pump, ruling L-QC-1). If no range moved a record, A.7 returns there (ruling CIMPL-R2). Else an RTT sample when
/// the Largest Acknowledged is newly acknowledged (it is held, so it is in flight and ack-eliciting; on the path it was
/// sent on), the PTO backoff reset (§6.2.1; a server has no exception), and the loss pass with the active path's delay:
/// `rec_ack_step` (conn/rx_rec.rs).
pub fn rs_on_ack(
    r: &mut RecSpaces,
    k: PacketKind,
    a: &AckFrame,
    now: u64,
    active: PathId,
    mad: u64,
    Tracked(bud): Tracked<&mut Budget>,
) -> (res: Result<(), u64>)
    requires
        old(r).wf(),
        rfc_ack_ranges_valid(a.largest, a.first_range, a.ranges@),
        old(r).clock() <= now,
        old(r).view().cc.contains_key(active),
        old(bud).n() >= c_rs_ack(),
    ensures
        (res is Err) == (a.largest >= old(r).store(k).next_pn_spec()),
        res is Err ==> res == Err::<(), u64>(crate::codes::PROTOCOL_VIOLATION) && *final(r) == *old(r),
        res is Err ==> crate::sent_store::allowed_ack_largest_err(a.largest, old(r).store(k).next_pn_spec()),
        rs_ack_kept(*old(r), *final(r)),
        res is Ok ==> final(r).store(k).largest_acked_spec() == raised(old(r).store(k).largest_acked_spec(), a.largest),
        forall|k2: PacketKind| k2 != k ==> #[trigger] final(r).store(k2).largest_acked_spec() == old(r).store(k2).largest_acked_spec(),
        lt_ok(*old(r)) ==> lt_ok(*final(r)),
        res is Ok ==> rec_ack_step(old(r).view(), final(r).view(), k, a@, now, mad),
        old(bud).n() - final(bud).n() <= c_rs_ack(),
{
    let ghost o = *r;
    let ghost b0 = bud.n();
    let res = r.on_ack_largest(k, a.largest);
    if res.is_err() {
        return res;
    }
    proof {
        crate::api::cost::lemma_rec_cost_values();
        crate::sent_store::lemma_st_costs();
        r.lemma_wf();
        lemma_same_sp_others(*r, o, k);
    }
    let ghost r1 = *r;
    // §5.1: the lookup precedes the ranges, which move the record to the backlog.
    let sample = r.sent_time_b(k, a.largest, Tracked(bud));
    let moved = rs_ack_ranges(r, k, a, Tracked(bud));
    let ghost r2 = *r;
    let ghost cnt = choose|cnt: nat| #[trigger] rec_acked_batches(r1.view(), r2.view(), k, a@, cnt) && (moved <==> cnt > 0);
    //= https://www.rfc-editor.org/rfc/rfc9002#appendix-A.7
    //# if (newly_acked_packets.empty()):
    //#   return
    // CIMPL-R2: nothing newly acknowledged, so no sample, no backoff reset and no loss pass.
    if !moved {
        proof {
            assert(rec_acked_batches(o.view(), r2.view(), k, a@, cnt));
            assert(rec_ack_step(o.view(), r.view(), k, a@, now, mad));
            assert forall|k2: PacketKind| k2 != k implies #[trigger] r.store(k2).largest_acked_spec() == o.store(k2).largest_acked_spec() by {
                assert(r1.store(k2) == o.store(k2));
            }
            if lt_ok(o) {
                assert forall|k2: PacketKind| #[trigger] r.store(k2).ents().len() == 0 implies r.view().loss_time[crate::api::recovery::sp(k2)] is None by {
                    assert(r.store(k2).ents().len() == r1.store(k2).ents().len());
                    assert(r1.store(k2).ents().len() == o.store(k2).ents().len()) by {
                        if crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) {
                            assert(r1.store(k2) == o.store(k2));
                        } else {
                            assert(k2 == k) by {
                                match k2 { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                                match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                            }
                        }
                    }
                }
            }
        }
        return res;
    }
    proof {
        r1.lemma_wf();
        r.lemma_wf();
    }
    rs_ack_after(r, k, a, now, active, mad, sample, Tracked(bud));
    proof {
        assert forall|k2: PacketKind| k2 != k implies #[trigger] r.store(k2).largest_acked_spec() == o.store(k2).largest_acked_spec() by {
            assert(r1.store(k2) == o.store(k2));
        }
        if lt_ok(o) {
            assert forall|k2: PacketKind| #[trigger] r.store(k2).ents().len() == 0 implies r.view().loss_time[crate::api::recovery::sp(k2)] is None by {
                if crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) {
                    assert(r.store(k2) == o.store(k2));
                    assert(r.view().loss_time[crate::api::recovery::sp(k2)] == o.view().loss_time[crate::api::recovery::sp(k2)]);
                } else {
                    assert(r.store(k2) == r.store(k)) by {
                        match k2 { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                        match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                    }
                }
            }
        }
        assert(rec_acked_batches(o.view(), r2.view(), k, a@, cnt));
        assert(rec_ack_step(o.view(), r.view(), k, a@, now, mad));
    }
    res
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
    mad: u64,
    sample: Option<(u64, PathId)>,
    Tracked(bud): Tracked<&mut Budget>,
)
    requires
        old(r).wf(),
        old(r).clock() <= now,
        old(r).view().cc.contains_key(active),
        sample matches Some((_, q)) ==> old(r).view().cc.contains_key(q),
        old(r).store(k).largest_acked_spec() is Some,
        old(bud).n() >= 3 * crate::api::cost::x_rec(0) + c_rs_loss(),
    ensures
        rs_ack_kept(*old(r), *final(r)),
        forall|k2: PacketKind| #[trigger] final(r).store(k2).largest_acked_spec() == old(r).store(k2).largest_acked_spec(),
        final(r).store(k).ents().len() == 0 ==> final(r).view().loss_time[crate::api::recovery::sp(k)] is None,
        forall|k2: PacketKind| crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) ==> #[trigger] final(r).store(k2)
            == old(r).store(k2) && final(r).view().loss_time[crate::api::recovery::sp(k2)] == old(r).view().loss_time[crate::api::recovery::sp(k2)],
        rec_ack_after(old(r).view(), final(r).view(), k, a@, now, mad),
        old(bud).n() - final(bud).n() <= 3 * crate::api::cost::x_rec(0) + c_rs_loss(),
{
    let ghost r2 = *r;
    proof {
        r.lemma_wf();
    }
    if let Some((t, q)) = sample {
        let latest = if now >= t { now - t } else { 0 };
        r.on_sample_b(k, q, latest, a.delay, mad, now, Tracked(bud));
        proof {
            assert(crate::api::recovery::rec_step_sample(r2.view(), r.view(), k, q, latest, a@.delay, mad, now));
        }
    }
    let ghost m2 = r.view();
    proof {
        assert(a@.delay == a.delay);
        assert(m2 == r2.view() || exists|q: PathId, latest: u64| #[trigger] rec_step_sample(r2.view(), m2, k, q, latest, a@.delay, mad, now));
    }
    r.on_ack_newly_b(Tracked(bud));
    let ghost r3 = *r;
    proof {
        r.lemma_wf();
        assert(r3.view().cc.dom() == r2.view().cc.dom());
    }
    let delay = r.rec().loss_delay(active, Tracked(bud));
    rs_ack_loss(r, k, now, delay, Tracked(bud));
    proof {
        assert(r3.store(k) == r2.store(k));
        let (m4, lt) = choose|m4: SpecRecovery, lt: Option<u64>| #[trigger] rec_step_loss_time(m4, r.view(), k, lt)
            && (m4 == r3.view() || exists|recs: Seq<SpecRecord>| recs.len() > 0 && #[trigger] rec_step_push(r3.view(), m4, k, true, recs));
        assert(rec_ack_chain(r2.view(), m2, r3.view(), m4, r.view(), k, a@, now, mad));
        assert(rec_ack_after(r2.view(), r.view(), k, a@, now, mad));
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
/// `(gap, len)` walking down (RFC 9000 §19.3.1), up to `MAX_ACK_RANGES_IN`. `moved`: some range moved a record, that is
/// `cnt > 0` acknowledged batches (`rec_acked_batches`, each one range's `range_push`).
fn rs_ack_ranges(r: &mut RecSpaces, k: PacketKind, a: &AckFrame, Tracked(bud): Tracked<&mut Budget>) -> (moved: bool)
    requires
        old(r).wf(),
        rfc_ack_ranges_valid(a.largest, a.first_range, a.ranges@),
        a.largest < old(r).store(k).next_pn_spec(),
        old(bud).n() >= c_rs_ranges(),
    ensures
        rs_ack_kept(*old(r), *final(r)),
        forall|k2: PacketKind| #[trigger] final(r).store(k2).largest_acked_spec() == old(r).store(k2).largest_acked_spec(),
        forall|k2: PacketKind| crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) ==> #[trigger] final(r).store(k2) == old(r).store(k2),
        final(r).view().loss_time == old(r).view().loss_time,
        exists|cnt: nat| #[trigger] rec_acked_batches(old(r).view(), final(r).view(), k, a@, cnt) && (moved <==> cnt > 0),
        !moved ==> forall|k2: PacketKind| #[trigger] final(r).store(k2).ents().len() == old(r).store(k2).ents().len(),
        old(bud).n() - final(bud).n() <= c_rs_ranges(),
{
    let ghost o = *r;
    let ghost b0 = bud.n();
    let s0 = a.largest - a.first_range;
    let ghost u = crate::sent_store::c_st_range() + crate::api::cost::x_rec(0);
    proof {
        crate::api::cost::lemma_rec_cost_values();
        crate::sent_store::lemma_st_costs();
    }
    let mut moved = rs_range_step(r, k, s0, a.largest, Tracked(bud));
    let ghost mut cnt: nat = 0;
    proof {
        assert(0 * u == 0) by (nonlinear_arith);
        assert(crate::ack::ack_range(a@, -1) == (s0 as int, a.largest as int));
        lemma_batch_first(o, *r, k, a@, s0, a.largest, moved);
        if moved {
            cnt = 1;
        }
    }
    let n = if a.ranges.len() < MAX_ACK_RANGES_IN { a.ranges.len() } else { MAX_ACK_RANGES_IN };
    let mut s = s0;
    let mut i: usize = 0;
    while i < n
        invariant
            rfc_ack_ranges_valid(a.largest, a.first_range, a.ranges@),
            n <= a.ranges@.len(),
            n <= MAX_ACK_RANGES_IN,
            i <= n,
            s0 == a.largest - a.first_range,
            s as int == crate::ack::spec_ack_smallest(s0 as int, a.ranges@.take(i as int)),
            s <= a.largest,
            a.largest < o.store(k).next_pn_spec(),
            rs_ack_kept(o, *r),
            forall|k2: PacketKind| #[trigger] r.store(k2).largest_acked_spec() == o.store(k2).largest_acked_spec(),
            forall|k2: PacketKind| crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) ==> #[trigger] r.store(k2) == o.store(k2),
            r.view().loss_time == o.view().loss_time,
            rec_acked_batches(o.view(), r.view(), k, a@, cnt),
            moved <==> cnt > 0,
            !moved ==> forall|k2: PacketKind| #[trigger] r.store(k2).ents().len() == o.store(k2).ents().len(),
            u == crate::sent_store::c_st_range() + crate::api::cost::x_rec(0),
            b0 == old(bud).n(),
            b0 >= c_rs_ranges(),
            b0 - bud.n() <= u + i * u,
        decreases n - i,
    {
        let ghost ti = a.ranges@.take(i as int + 1);
        proof {
            assert(a.ranges@ =~= ti + a.ranges@.skip(i as int + 1));
            crate::ack::lemma_ranges_prefix(s0 as int, ti, a.ranges@.skip(i as int + 1));
            assert(ti.drop_last() =~= a.ranges@.take(i as int));
            assert(ti.last() == a.ranges@[i as int]);
            assert(u + i * u + u == u + (i + 1) * u) by (nonlinear_arith);
            assert(u + i * u + u <= (MAX_ACK_RANGES_IN + 1) * u) by (nonlinear_arith)
                requires i + 1 <= MAX_ACK_RANGES_IN, u >= 0;
            assert(c_rs_ranges() == (MAX_ACK_RANGES_IN + 1) * u);
        }
        let (gap, len) = a.ranges.index(i);
        let hi = s - gap - 2;
        let lo = hi - len;
        let ghost rp = *r;
        let m = rs_range_step(r, k, lo, hi, Tracked(bud));
        proof {
            assert(crate::ack::ack_range(a@, i as int) == (lo as int, hi as int));
            lemma_batch_next(o, rp, *r, k, a@, cnt, i as int, lo, hi, m);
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
        i += 1;
    }
    proof {
        assert(u + i * u <= (MAX_ACK_RANGES_IN + 1) * u) by (nonlinear_arith)
            requires i <= MAX_ACK_RANGES_IN, u >= 0;
    }
    moved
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

/// One range `[lo, hi]` of an ACK on `rs`: `on_ack_range_b`, with what `rs_ack_ranges` keeps and its batch
/// (`range_push`).
fn rs_range_step(r: &mut RecSpaces, k: PacketKind, lo: u64, hi: u64, Tracked(bud): Tracked<&mut Budget>) -> (moved: bool)
    requires
        old(r).wf(),
        lo <= hi,
        hi < old(r).store(k).next_pn_spec(),
        old(bud).n() >= crate::sent_store::c_st_range() + crate::api::cost::x_rec(0),
    ensures
        rs_ack_kept(*old(r), *final(r)),
        forall|k2: PacketKind| #[trigger] final(r).store(k2).largest_acked_spec() == old(r).store(k2).largest_acked_spec(),
        forall|k2: PacketKind| crate::api::recovery::sp(k2) != crate::api::recovery::sp(k) ==> #[trigger] final(r).store(k2) == old(r).store(k2),
        final(r).view().loss_time == old(r).view().loss_time,
        exists|i: int, j: int| #[trigger] range_push(*old(r), *final(r), k, lo, hi, i, j) && moved == (i < j),
        old(bud).n() - final(bud).n() <= crate::sent_store::c_st_range() + crate::api::cost::x_rec(0),
{
    let ghost o = *r;
    let moved = r.on_ack_range_b(k, lo, hi, Tracked(bud));
    proof {
        lemma_same_sp_others(*r, o, k);
        o.lemma_wf();
        r.lemma_wf();
        let (i, j) = choose|i: int, j: int|
            {
                &&& crate::sent_store::range_cut(o.store(k).ents(), lo, hi, i, j)
                &&& moved == (i < j)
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
        assert(range_push(o, *r, k, lo, hi, i, j));
    }
    moved
}

/// The loss pass of an ACK that newly acknowledged a record (RFC 9002 A.7 `DetectAndRemoveLostPackets`, §6.1), then
/// the space's loss time (§6.1.2): `rec_ack_chain`'s last two steps, tied to `on_lost_b`'s `lost_cut` and
/// `loss_time_b`'s `loss_time_of`.
fn rs_ack_loss(r: &mut RecSpaces, k: PacketKind, t: u64, delay: u64, Tracked(bud): Tracked<&mut Budget>)
    requires
        old(r).wf(),
        old(r).store(k).largest_acked_spec() is Some,
        old(bud).n() >= c_rs_loss(),
    ensures
        final(r).wf(),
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
        exists|m4: SpecRecovery, lt: Option<u64>| #[trigger] crate::api::recovery::rec_step_loss_time(m4, final(r).view(), k, lt)
            && (m4 == old(r).view() || exists|recs: Seq<SpecRecord>| recs.len() > 0 && #[trigger] crate::api::recovery::rec_step_push(old(r).view(), m4, k, true, recs)),
        old(bud).n() - final(bud).n() <= c_rs_loss(),
{
    let ghost r0 = *r;
    proof {
        crate::api::cost::lemma_rec_cost_values();
        crate::sent_store::lemma_st_costs();
    }
    r.on_lost_b(k, t, delay, Tracked(bud));
    let ghost r1 = *r;
    proof {
        lemma_same_sp_others(r1, r0, k);
        let la = r0.store(k).largest_acked_spec()->0;
        let n = choose|n: int|
            {
                &&& #[trigger] crate::sent_store::lost_cut(r0.store(k).ents(), la, t, delay, n)
                &&& r1.store(k).ents() == r0.store(k).ents().skip(n)
                &&& if n > 0 {
                    crate::api::recovery::rec_step_push(r0.view(), r1.view(), k, true, crate::sent_store::recs_view(r0.store(k).ents().take(n)))
                } else {
                    r1.view() == r0.view()
                }
            };
        if n > 0 {
            assert(crate::sent_store::recs_view(r0.store(k).ents().take(n)).len() > 0);
        }
        assert(r1.view().loss_time == r0.view().loss_time);
    }
    r.loss_time_b(k, delay, Tracked(bud));
    proof {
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
    }
}

/// `on_ack_frame_rs`'s tie after the ACK (split for the rlimit): every mirror's largest acknowledged is its store's,
/// the mirrors otherwise as they were.
proof fn lemma_ack_tie(c0: Connection, m: Connection, c: Connection, r0: RecSpaces, r1: RecSpaces, k: PacketKind, largest: u64, ok: bool)
    requires
        forall|j: PacketKind| #[trigger] m.sent(j) == c0.sent(j) && m.sent(j).wf()
            && c0.sent(j).largest_acked_spec() == r0.store(j).largest_acked_spec(),
        ok ==> r1.store(k).largest_acked_spec() == raised(r0.store(k).largest_acked_spec(), largest),
        !ok ==> r1 == r0,
        forall|k2: PacketKind| k2 != k ==> #[trigger] r1.store(k2).largest_acked_spec() == r0.store(k2).largest_acked_spec(),
        ok ==> forall|j: PacketKind| #[trigger] c.sent(j).wf(),
        ok ==> c.sent(k).largest_acked_spec() == raised(m.sent(k).largest_acked_spec(), largest),
        ok ==> forall|j: PacketKind| j != k ==> #[trigger] c.sent(j) == m.sent(j),
        ok ==> forall|j: PacketKind| #[trigger] c.sent(j).next_pn_spec() == m.sent(j).next_pn_spec()
            && c.sent(j).inflight_spec() == m.sent(j).inflight_spec(),
        forall|j: PacketKind| !ok ==> #[trigger] c.sent(j) == m.sent(j),
    ensures
        forall|j: PacketKind| #[trigger] c.sent(j).largest_acked_spec() == r1.store(j).largest_acked_spec()
            && c.sent(j).wf() && c.sent(j).next_pn_spec() == c0.sent(j).next_pn_spec()
            && c.sent(j).inflight_spec() == c0.sent(j).inflight_spec(),
{
    assert forall|j: PacketKind| #[trigger] c.sent(j).largest_acked_spec() == r1.store(j).largest_acked_spec()
        && c.sent(j).wf() && c.sent(j).next_pn_spec() == c0.sent(j).next_pn_spec()
        && c.sent(j).inflight_spec() == c0.sent(j).inflight_spec() by {
        assert(m.sent(j) == c0.sent(j));
        if !ok {
            assert(c.sent(j) == m.sent(j));
        } else if j != k {
            assert(c.sent(j) == m.sent(j));
            assert(r1.store(j).largest_acked_spec() == r0.store(j).largest_acked_spec());
        } else {
            assert(c.sent(j).next_pn_spec() == m.sent(j).next_pn_spec());
        }
    }
}

impl Connection {
    /// The mirror `sent(k)`'s largest acknowledged raised to `a` (QC6CUT4-R5; split from `on_ack_frame_rs` for the
    /// rlimit). No other field moves.
    fn raise_mirror(&mut self, k: PacketKind, a: u64)
        requires
            forall|j: PacketKind| #[trigger] old(self).sent(j).wf(),
            a < old(self).sent(k).next_pn_spec(),
        ensures
            forall|j: PacketKind| #[trigger] final(self).sent(j).wf(),
            *final(self) == (Connection { sent_i: final(self).sent_i, sent_h: final(self).sent_h, sent_1: final(self).sent_1, ..*old(self) }),
            final(self).sent(k).wf(),
            final(self).sent(k).largest_acked_spec() == raised(old(self).sent(k).largest_acked_spec(), a),
            forall|j: PacketKind| j != k ==> #[trigger] final(self).sent(j) == old(self).sent(j),
            !(k is Initial) ==> final(self).sent_i == old(self).sent_i,
            !(k is Handshake) ==> final(self).sent_h == old(self).sent_h,
            !(k is OneRtt) ==> final(self).sent_1 == old(self).sent_1,
            forall|j: PacketKind| #[trigger] final(self).sent(j).next_pn_spec() == old(self).sent(j).next_pn_spec()
                && final(self).sent(j).inflight_spec() == old(self).sent(j).inflight_spec(),
    {
        match k {
            PacketKind::Initial => self.sent_i.raise_largest_acked(a),
            PacketKind::Handshake => self.sent_h.raise_largest_acked(a),
            PacketKind::OneRtt => self.sent_1.raise_largest_acked(a),
        }
        proof {
            assert forall|j: PacketKind| #[trigger] self.sent(j).next_pn_spec() == old(self).sent(j).next_pn_spec()
                && self.sent(j).inflight_spec() == old(self).sent(j).inflight_spec() by {
                match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                match j { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
            }
            assert forall|j: PacketKind| #[trigger] self.sent(j).wf() by {
                assert(old(self).sent(j).wf());
                match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
                match j { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
            }
        }
    }

    /// `on_ack_frame_rs`'s end (split for the rlimit): on Ok the mirror `sent(k)` raised with the store's largest
    /// acknowledged (QC6CUT4-R5), then `rs` put back; `wf` holds again.
    #[verifier::spinoff_prover]
    fn restore_after_ack(&mut self, rs: RecSpaces, k: PacketKind, largest: u64, ok: bool, Ghost(c0): Ghost<Connection>, Ghost(r0): Ghost<RecSpaces>)
        requires
            c0.wf(),
            c0.rs == Some(r0),
            *old(self) == (Connection { rs: None, ..c0 }),
            rs_ack_kept(r0, rs),
            lt_ok(r0) ==> lt_ok(rs),
            ok ==> largest < r0.store(k).next_pn_spec(),
            ok ==> rs.store(k).largest_acked_spec() == raised(r0.store(k).largest_acked_spec(), largest),
            !ok ==> rs == r0,
            forall|k2: PacketKind| k2 != k ==> #[trigger] rs.store(k2).largest_acked_spec() == r0.store(k2).largest_acked_spec(),
        ensures
            final(self).wf(),
            *final(self) == (Connection { rs: final(self).rs, sent_i: final(self).sent_i, sent_h: final(self).sent_h, sent_1: final(self).sent_1, ..c0 }),
            final(self).rs == Some(rs),
            forall|j: PacketKind| #[trigger] final(self).sent(j).inflight_spec() == c0.sent(j).inflight_spec()
                && final(self).sent(j).next_pn_spec() == c0.sent(j).next_pn_spec(),
    {
        let ghost m = *self;
        proof {
            reveal(parts::wf_pn);
            reveal(parts::wf_parts);
            assert(c0.wf_pn());
            Connection::lemma_parts_facts(c0);
            assert forall|j: PacketKind| #[trigger] m.sent(j) == c0.sent(j) && m.sent(j).wf()
                && c0.sent(j).largest_acked_spec() == r0.store(j).largest_acked_spec() by {
                match j { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
            }
        }
        if ok {
            self.raise_mirror(k, largest);
            proof {
                assert forall|j: PacketKind| #[trigger] self.sent(j).next_pn_spec() == m.sent(j).next_pn_spec()
                    && self.sent(j).inflight_spec() == m.sent(j).inflight_spec() by {}
            }
        }
        let ghost m2 = *self;
        proof {
            assert forall|j: PacketKind| !ok ==> #[trigger] m2.sent(j) == m.sent(j) by {}
            lemma_ack_tie(c0, m, m2, r0, rs, k, largest, ok);
        }
        self.rs = Some(rs);
        proof {
            assert forall|j: PacketKind| #[trigger] self.sent(j) == m2.sent(j) by {
                match j { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
            }
            Connection::lemma_rs_conn(c0, *self);
        }
    }

    /// An ACK frame of space `k` on the budgeted chain (QC6-CUT5 O1; RFC 9002 A.7): `rs_on_ack` on `rs` with the clock
    /// clamped to the latest send (ruling QC6A2-R4), the active path's estimator and the peer's `max_ack_delay`; on Ok
    /// the mirror `sent(k).largest_acked` is raised with the store's (QC6CUT4-R5), which `pn_encode_len` reads. The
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
            old(self).budgeted(),
            rfc_ack_ranges_valid(a.largest, a.first_range, a.ranges@),
            old(bud).n() >= c_rs_ack(),
        ensures
            Connection::n9_kept(*old(self), *final(self)),
            final(self).paths == old(self).paths,
            final(self).wf(),
            final(self).frames_kept(*old(self)),
            r matches Err(c) ==> c <= VARINT_MAX,
            r is Err ==> crate::sent_store::allowed_ack_largest_err(a.largest, old(self).sent(k).next_pn_spec()),
            r is Err ==> r == Err::<(), u64>(crate::codes::PROTOCOL_VIOLATION),
            final(self).budgeted() == old(self).budgeted(),
            Connection::rs_kept(*old(self), *final(self)),
            Connection::streams_rx(*old(self), *final(self)),
            final(self).events == old(self).events,
            // QC6-LIFT: the step on `rs` (RFC 9002 A.7; `rec_ack_step` at the call's time, before the clamp), and nothing
            // else moves but the mirrors' largest acknowledged.
            r is Ok ==> rec_ack_step(old(self).rs_view()->0, final(self).rs_view()->0, k, a@, now, old(self).peer_mad_spec()),
            r is Err ==> final(self).rs == old(self).rs,
            *final(self) == (Connection { rs: final(self).rs, sent_i: final(self).sent_i, sent_h: final(self).sent_h, sent_1: final(self).sent_1, ..*old(self) }),
            old(bud).n() - final(bud).n() <= c_rs_ack(),
    {
        let ghost c0 = *self;
        proof {
            reveal(parts::wf_pn);
            reveal(parts::wf_parts);
            self.paths.lemma_wf();
            assert(c0.wf_pn());
        }
        let a_path = self.paths.active();
        let mad = self.peer_mad();
        let mut tmp: Option<RecSpaces> = None;
        core::mem::swap(&mut self.rs, &mut tmp);
        let mut rs = match tmp {
            Some(x) => x,
            None => {
                proof {
                    assert(false);
                }
                return Ok(());
            },
        };
        proof {
            assert(rs.view().cc.contains_key(a_path));
            rs.lemma_wf();
        }
        let c = rs.clock_val();
        let t = if now > c { now } else { c };
        let ghost r0 = rs;
        let res = rs_on_ack(&mut rs, k, a, t, a_path, mad, Tracked(bud));
        let ok = res.is_ok();
        self.restore_after_ack(rs, k, a.largest, ok, Ghost(c0), Ghost(r0));
        proof {
            Connection::lemma_rx_cut(c0, *self);
            if ok {
                lemma_rec_ack_step_now(r0.view(), rs.view(), k, a@, t, now, mad);
            }
        }
        res
    }
}

} // verus!

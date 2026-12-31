//! `RecoveryApi`'s relations keep its invariant (F-QREC, coordinator ruling 2026-12-03): under the amended requires
//! (R2-R4), every step relation takes a view meeting `rec_inv` and the accounting `rec_acct` to one meeting both. This
//! is the spec-level half of the trait's implementability (the witness `sat_RecoveryApi` shows one chain; these show
//! every chain); `quic::recovery::state` proves its `wf` through them.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::recovery::*;
use crate::api_spec::conn_api::*;
use crate::datagram::{PathId, MAX_DATAGRAM};
use crate::path::MAX_PATHS;
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::recovery::{sat_add, sat_shl};

verus! {

// =====================================================================================================================
// The accounting invariant
// =====================================================================================================================

/// The spaces discarded so far (Initial and Handshake, once each, R3).
pub open spec fn disc(v: SpecRecovery) -> nat {
    (if v.space_gen[0] > 0 {
        1nat
    } else {
        0nat
    }) + (if v.space_gen[1] > 0 {
        1nat
    } else {
        0nat
    }) + (if v.space_gen[2] > 0 {
        1nat
    } else {
        0nat
    })
}

/// The space index of `k` as `bl_count`'s argument.
pub open spec fn kind_of(i: int) -> PacketKind {
    if i == 0 {
        PacketKind::Initial
    } else if i == 1 {
        PacketKind::Handshake
    } else {
        PacketKind::OneRtt
    }
}

/// What the amended requires let an implementation keep beside `rec_inv`: the live backlog is part of each space's
/// count and bytes (and what is outside it averages at most a datagram per record), no bytes on a path without a
/// slot, records no newer than their slot's epoch, and the stale records and the teardown bounded by the discards.
pub open spec fn rec_acct(v: SpecRecovery) -> bool {
    &&& v.space_gen[0] <= 1
    &&& v.space_gen[1] <= 1
    &&& v.space_gen[2] <= 1
    &&& forall|k: PacketKind| #[trigger] bl_count(v, k) <= v.space_count[sp(k)]
    &&& forall|k: PacketKind, q: PathId| #[trigger] bl_bytes(v, k, q) <= sb(v, sp(k), q)
    &&& forall|k: PacketKind, q: PathId|
        sb(v, sp(k), q) - #[trigger] bl_bytes(v, k, q) <= MAX_DATAGRAM * (v.space_count[sp(k)] - bl_count(v, k))
    &&& forall|i: int, q: PathId| 0 <= i < 3 && !v.cc.contains_key(q) ==> #[trigger] sb(v, i, q) == 0
    &&& forall|i: int, j: int|
        0 <= i < v.backlog.len() && 0 <= j < v.backlog[i].records.len() ==> (#[trigger] v.backlog[i].records[j]).epoch
            <= v.cc[v.backlog[i].records[j].path].epoch
    &&& forall|i: int| 0 <= i < v.backlog.len() ==> (#[trigger] v.backlog[i]).records.len() <= MAX_RECORDS
    &&& stale_left(v) + v.teardown <= MAX_RECORDS * disc(v)
}

// =====================================================================================================================
// Sums over sequences
// =====================================================================================================================

pub proof fn lemma_bytes_on_le(recs: Seq<SpecRecord>, q: PathId)
    requires
        forall|j: int| 0 <= j < recs.len() ==> (#[trigger] recs[j]).size <= MAX_DATAGRAM,
    ensures
        bytes_on(recs, q) <= MAX_DATAGRAM * recs.len(),
    decreases recs.len(),
{
    if recs.len() > 0 {
        assert forall|j: int| 0 <= j < recs.skip(1).len() implies (#[trigger] recs.skip(1)[j]).size <= MAX_DATAGRAM by {
            assert(recs.skip(1)[j] == recs[j + 1]);
        }
        lemma_bytes_on_le(recs.skip(1), q);
        assert(recs[0].size <= MAX_DATAGRAM);
    }
}

/// The front record of a batch, processed: its bytes leave `bytes_on`.
pub proof fn lemma_left_step(b: SpecRecBatch, q: PathId)
    requires
        b.next < b.records.len(),
    ensures
        left_of(b).len() == left_of(SpecRecBatch { next: b.next + 1, ..b }).len() + 1,
        bytes_on(left_of(b), q) == bytes_on(left_of(SpecRecBatch { next: b.next + 1, ..b }), q) + (if b.records[
            b.next as int].path == q {
            b.records[b.next as int].size as nat
        } else {
            0
        }),
{
    let b2 = SpecRecBatch { next: b.next + 1, ..b };
    assert(left_of(b).skip(1) =~= left_of(b2));
    assert(left_of(b)[0] == b.records[b.next as int]);
}

/// The sums with one batch appended.
pub proof fn lemma_sums_push(s: Seq<SpecRecBatch>, x: SpecRecBatch, gens: Seq<u32>, i: nat, q: PathId)
    requires
        x.next <= x.records.len(),
    ensures
        bl_count_s(s.push(x), gens, i) == bl_count_s(s, gens, i) + (if bl_live(x, gens, i) {
            left_of(x).len()
        } else {
            0
        }),
        bl_bytes_s(s.push(x), gens, i, q) == bl_bytes_s(s, gens, i, q) + (if bl_live(x, gens, i) {
            bytes_on(left_of(x), q)
        } else {
            0
        }),
        stale_left_s(s.push(x), gens) == stale_left_s(s, gens) + (if x.gen != gens[x.space as int] {
            left_of(x).len()
        } else {
            0
        }),
        backlog_left(s.push(x)) == backlog_left(s) + (x.records.len() - x.next),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(s =~= Seq::<SpecRecBatch>::empty());
        assert(s.push(x).skip(1) =~= s);
        assert(s.push(x)[0] == x);
    } else {
        lemma_sums_push(s.skip(1), x, gens, i, q);
        assert(s.push(x).skip(1) =~= s.skip(1).push(x));
        assert(s.push(x)[0] == s[0]);
    }
}

/// The sums with the front batch replaced.
pub proof fn lemma_sums_front(s: Seq<SpecRecBatch>, x: SpecRecBatch, gens: Seq<u32>, i: nat, q: PathId)
    requires
        s.len() > 0,
        x.next <= x.records.len(),
    ensures
        bl_count_s(s, gens, i) == (if bl_live(s[0], gens, i) {
            left_of(s[0]).len()
        } else {
            0
        }) + bl_count_s(s.skip(1), gens, i),
        bl_count_s(s.update(0, x), gens, i) == (if bl_live(x, gens, i) {
            left_of(x).len()
        } else {
            0
        }) + bl_count_s(s.skip(1), gens, i),
        bl_bytes_s(s, gens, i, q) == (if bl_live(s[0], gens, i) {
            bytes_on(left_of(s[0]), q)
        } else {
            0
        }) + bl_bytes_s(s.skip(1), gens, i, q),
        bl_bytes_s(s.update(0, x), gens, i, q) == (if bl_live(x, gens, i) {
            bytes_on(left_of(x), q)
        } else {
            0
        }) + bl_bytes_s(s.skip(1), gens, i, q),
        stale_left_s(s, gens) == (if s[0].gen != gens[s[0].space as int] {
            left_of(s[0]).len()
        } else {
            0
        }) + stale_left_s(s.skip(1), gens),
        stale_left_s(s.update(0, x), gens) == (if x.gen != gens[x.space as int] {
            left_of(x).len()
        } else {
            0
        }) + stale_left_s(s.skip(1), gens),
        backlog_left(s.update(0, x)) == (x.records.len() - x.next) + backlog_left(s.skip(1)),
{
    assert(s.update(0, x).skip(1) =~= s.skip(1));
    assert(s.update(0, x)[0] == x);
}

/// A discard of space `i0` (its generation advanced): its live batches turn stale; other spaces keep theirs.
pub proof fn lemma_sums_discard(s: Seq<SpecRecBatch>, gens: Seq<u32>, i0: int, i: nat, q: PathId)
    requires
        0 <= i0 < gens.len(),
        gens[i0] < u32::MAX,
        forall|j: int| 0 <= j < s.len() ==> (#[trigger] s[j]).space < gens.len() && s[j].gen <= gens[s[j].space as int],
    ensures
        ({
            let g2 = gens.update(i0, (gens[i0] + 1) as u32);
            &&& i != i0 ==> bl_count_s(s, g2, i) == bl_count_s(s, gens, i)
            &&& i != i0 ==> bl_bytes_s(s, g2, i, q) == bl_bytes_s(s, gens, i, q)
            &&& i == i0 ==> bl_count_s(s, g2, i) == 0
            &&& i == i0 ==> bl_bytes_s(s, g2, i, q) == 0
            &&& stale_left_s(s, g2) == stale_left_s(s, gens) + bl_count_s(s, gens, i0 as nat)
        }),
    decreases s.len(),
{
    if s.len() > 0 {
        assert forall|j: int| 0 <= j < s.skip(1).len() implies (#[trigger] s.skip(1)[j]).space < gens.len()
            && s.skip(1)[j].gen <= gens[s.skip(1)[j].space as int] by {
            assert(s.skip(1)[j] == s[j + 1]);
        }
        lemma_sums_discard(s.skip(1), gens, i0, i, q);
        assert(s[0].space < gens.len());
    }
}

/// All unprocessed records: the live ones of each space and the stale ones.
pub proof fn lemma_left_split(s: Seq<SpecRecBatch>, gens: Seq<u32>)
    requires
        gens.len() == 3,
        forall|j: int| 0 <= j < s.len() ==> (#[trigger] s[j]).space < 3 && s[j].next <= s[j].records.len(),
    ensures
        backlog_left(s) == bl_count_s(s, gens, 0) + bl_count_s(s, gens, 1) + bl_count_s(s, gens, 2) + stale_left_s(
            s,
            gens,
        ),
    decreases s.len(),
{
    if s.len() > 0 {
        assert forall|j: int| 0 <= j < s.skip(1).len() implies (#[trigger] s.skip(1)[j]).space < 3
            && s.skip(1)[j].next <= s.skip(1)[j].records.len() by {
            assert(s.skip(1)[j] == s[j + 1]);
        }
        lemma_left_split(s.skip(1), gens);
        assert(s[0].space < 3);
        assert(left_of(s[0]).len() == s[0].records.len() - s[0].next);
    }
}

/// A space's live backlog bytes on `q` are at most a datagram per live record.
pub proof fn lemma_bl_bytes_le(s: Seq<SpecRecBatch>, gens: Seq<u32>, i: nat, q: PathId)
    requires
        forall|j: int| 0 <= j < s.len() ==> (#[trigger] s[j]).next <= s[j].records.len(),
        forall|j: int, l: int|
            0 <= j < s.len() && 0 <= l < s[j].records.len() ==> (#[trigger] s[j].records[l]).size <= MAX_DATAGRAM,
    ensures
        bl_bytes_s(s, gens, i, q) <= MAX_DATAGRAM * bl_count_s(s, gens, i),
    decreases s.len(),
{
    if s.len() > 0 {
        assert forall|j: int| 0 <= j < s.skip(1).len() implies (#[trigger] s.skip(1)[j]).next
            <= s.skip(1)[j].records.len() by {
            assert(s.skip(1)[j] == s[j + 1]);
        }
        assert forall|j: int, l: int|
            0 <= j < s.skip(1).len() && 0 <= l < s.skip(1)[j].records.len() implies (
            #[trigger] s.skip(1)[j].records[l]).size <= MAX_DATAGRAM by {
            assert(s.skip(1)[j] == s[j + 1]);
        }
        lemma_bl_bytes_le(s.skip(1), gens, i, q);
        let b = s[0];
        assert forall|l: int| 0 <= l < left_of(b).len() implies (#[trigger] left_of(b)[l]).size <= MAX_DATAGRAM by {
            assert(left_of(b)[l] == b.records[l + b.next]);
        }
        lemma_bytes_on_le(left_of(b), q);
        vstd::arithmetic::mul::lemma_mul_is_distributive_add(
            MAX_DATAGRAM as int,
            if bl_live(b, gens, i) {
                left_of(b).len() as int
            } else {
                0
            },
            bl_count_s(s.skip(1), gens, i) as int,
        );
    }
}

// =====================================================================================================================
// What the two invariants give
// =====================================================================================================================

/// The held records (`rec_measure`) are at most `3 · N`: the live ones are counted by `records_total`, the stale ones
/// and the teardown's by the (at most two) discards.
pub proof fn lemma_held_bound(v: SpecRecovery)
    requires
        rec_inv(v),
        rec_acct(v),
    ensures
        rec_measure(v) <= 3 * MAX_RECORDS,
{
    lemma_left_split(v.backlog, v.space_gen);
    assert(bl_count(v, PacketKind::Initial) <= v.space_count[0]);
    assert(bl_count(v, PacketKind::Handshake) <= v.space_count[1]);
    assert(bl_count(v, PacketKind::OneRtt) <= v.space_count[2]);
}

/// `rec_inv`'s window bound: a path's bytes are at most a datagram per record of all spaces.
pub proof fn lemma_bif_bound(v: SpecRecovery, q: PathId)
    requires
        v.space_count.len() == 3,
        v.space_gen.len() == 3,
        forall|j: int| 0 <= j < v.backlog.len() ==> (#[trigger] v.backlog[j]).next <= v.backlog[j].records.len(),
        forall|j: int, l: int|
            0 <= j < v.backlog.len() && 0 <= l < v.backlog[j].records.len() ==> (
            #[trigger] v.backlog[j].records[l]).size <= MAX_DATAGRAM,
        forall|k: PacketKind| #[trigger] bl_count(v, k) <= v.space_count[sp(k)],
        forall|k: PacketKind, q: PathId|
            sb(v, sp(k), q) - #[trigger] bl_bytes(v, k, q) <= MAX_DATAGRAM * (v.space_count[sp(k)] - bl_count(v, k)),
    ensures
        sb(v, 0, q) + sb(v, 1, q) + sb(v, 2, q) <= MAX_DATAGRAM * (v.space_count[0] + v.space_count[1]
            + v.space_count[2]),
{
    lemma_bl_bytes_le(v.backlog, v.space_gen, 0, q);
    lemma_bl_bytes_le(v.backlog, v.space_gen, 1, q);
    lemma_bl_bytes_le(v.backlog, v.space_gen, 2, q);
    assert(bl_bytes(v, PacketKind::Initial, q) <= MAX_DATAGRAM * bl_count(v, PacketKind::Initial));
    assert(bl_bytes(v, PacketKind::Handshake, q) <= MAX_DATAGRAM * bl_count(v, PacketKind::Handshake));
    assert(bl_bytes(v, PacketKind::OneRtt, q) <= MAX_DATAGRAM * bl_count(v, PacketKind::OneRtt));
    let c0 = v.space_count[0] as int;
    let c1 = v.space_count[1] as int;
    let c2 = v.space_count[2] as int;
    let b0 = bl_count(v, PacketKind::Initial) as int;
    let b1 = bl_count(v, PacketKind::Handshake) as int;
    let b2 = bl_count(v, PacketKind::OneRtt) as int;
    assert(sb(v, 0, q) <= MAX_DATAGRAM * c0) by (nonlinear_arith)
        requires
            sb(v, 0, q) - bl_bytes(v, PacketKind::Initial, q) <= MAX_DATAGRAM * (c0 - b0),
            bl_bytes(v, PacketKind::Initial, q) <= MAX_DATAGRAM * b0,
    ;
    assert(sb(v, 1, q) <= MAX_DATAGRAM * c1) by (nonlinear_arith)
        requires
            sb(v, 1, q) - bl_bytes(v, PacketKind::Handshake, q) <= MAX_DATAGRAM * (c1 - b1),
            bl_bytes(v, PacketKind::Handshake, q) <= MAX_DATAGRAM * b1,
    ;
    assert(sb(v, 2, q) <= MAX_DATAGRAM * c2) by (nonlinear_arith)
        requires
            sb(v, 2, q) - bl_bytes(v, PacketKind::OneRtt, q) <= MAX_DATAGRAM * (c2 - b2),
            bl_bytes(v, PacketKind::OneRtt, q) <= MAX_DATAGRAM * b2,
    ;
}

// =====================================================================================================================
// Each relation keeps both invariants
// =====================================================================================================================

/// `new`'s state meets both.
pub proof fn lemma_init_acct(first: PathId)
    ensures
        rec_inv(rec_init(first)),
        rec_acct(rec_init(first)),
{
    let v = rec_init(first);
    assert(v.cc.dom() =~= set![first]);
    assert(v.rtt.dom() =~= set![first]);
    assert(set![first].len() == 1) by {
        assert(set![first] =~= Set::<u64>::empty().insert(first));
    }
    assert(v.backlog =~= Seq::<SpecRecBatch>::empty());
}

/// A step that changes no field `rec_acct` reads keeps it.
pub proof fn lemma_acct_frame(old: SpecRecovery, new: SpecRecovery)
    requires
        rec_acct(old),
        new.backlog == old.backlog,
        new.space_gen == old.space_gen,
        new.space_count == old.space_count,
        new.space_bytes == old.space_bytes,
        new.teardown == old.teardown,
        new.cc.dom() == old.cc.dom(),
        forall|q: PathId| #[trigger] old.cc.contains_key(q) ==> new.cc[q].epoch >= old.cc[q].epoch,
        forall|i: int, j: int|
            0 <= i < old.backlog.len() && 0 <= j < old.backlog[i].records.len() ==> old.cc.contains_key(
                #[trigger] old.backlog[i].records[j].path,
            ),
    ensures
        rec_acct(new),
{
    assert forall|k: PacketKind| #[trigger] bl_count(new, k) == bl_count(old, k) by {}
    assert forall|k: PacketKind, q: PathId| #[trigger] bl_bytes(new, k, q) == bl_bytes(old, k, q) by {}
    assert forall|i: int, q: PathId| #[trigger] sb(new, i, q) == sb(old, i, q) by {}
    assert(stale_left(new) == stale_left(old));
    assert(disc(new) == disc(old));
}

/// The relations that touch only fields neither invariant reads (or `probe_first` with its owed probe).
pub proof fn lemma_pres_small(old: SpecRecovery, new: SpecRecovery, k: PacketKind, q: PathId, t: Option<u64>, limited: bool, others: Seq<bool>)
    requires
        rec_inv(old),
        rec_acct(old),
        others.len() == 3,
        rec_step_newly(old, new, k, q) || rec_step_ack_only_clear(old, new, k) || rec_step_loss_time(old, new, k, t)
            || rec_step_drop_probe(old, new, k) || rec_step_burst_reset(old, new) || rec_step_pto_fired(
            old,
            new,
            k,
            others,
        ) || (old.cc.contains_key(q) && rec_step_app_limited(old, new, q, limited)),
    ensures
        rec_inv(new),
        rec_acct(new),
{
    if old.cc.contains_key(q) && rec_step_app_limited(old, new, q, limited) {
        assert(new.cc.dom() =~= old.cc.dom());
    }
    lemma_acct_frame(old, new);
}

/// D5: a sample changes one estimator.
pub proof fn lemma_pres_sample(old: SpecRecovery, new: SpecRecovery, k: PacketKind, q: PathId, latest: u64, d: u64, mad: u64, now: u64)
    requires
        rec_inv(old),
        rec_acct(old),
        old.rtt.contains_key(q),
        rec_step_sample(old, new, k, q, latest, d, mad, now),
    ensures
        rec_inv(new),
        rec_acct(new),
{
    assert(new.rtt.dom() =~= old.rtt.dom());
    lemma_acct_frame(old, new);
}

/// D13: a new slot for `q`, which no record or byte names yet.
pub proof fn lemma_pres_add_path(old: SpecRecovery, new: SpecRecovery, q: PathId)
    requires
        rec_inv(old),
        rec_acct(old),
        !old.cc.contains_key(q),
        old.cc.dom().len() < MAX_PATHS,
        rec_step_add_path(old, new, q),
    ensures
        rec_inv(new),
        rec_acct(new),
{
    assert(new.cc.dom() =~= old.cc.dom().insert(q));
    assert(new.rtt.dom() =~= old.rtt.dom().insert(q));
    assert(new.cc.dom().len() == old.cc.dom().len() + 1);
    assert(sb(old, 0, q) == 0 && sb(old, 1, q) == 0 && sb(old, 2, q) == 0);
    assert forall|q2: PathId| #[trigger] new.cc.contains_key(q2) implies {
        &&& MIN_CWND <= new.cc[q2].cwnd <= MAX_CWND
        &&& new.cc[q2].ca_acked < new.cc[q2].cwnd
        &&& new.cc[q2].bytes_in_flight <= MAX_RECORDS * MAX_DATAGRAM
        &&& new.cc[q2].bytes_in_flight == sb(new, 0, q2) + sb(new, 1, q2) + sb(new, 2, q2)
    } by {
        if q2 != q {
            assert(old.cc.contains_key(q2));
        }
    }
    assert forall|j: int| 0 <= j < new.backlog.len() implies {
        let b = #[trigger] new.backlog[j];
        &&& b.space < 3
        &&& b.gen <= new.space_gen[b.space as int]
        &&& 0 < b.records.len()
        &&& b.next < b.records.len()
        &&& forall|l: int|
            0 <= l < b.records.len() ==> new.cc.contains_key(#[trigger] b.records[l].path) && b.records[l].size
                <= MAX_DATAGRAM
    } by {
        let b = old.backlog[j];
        assert forall|l: int| 0 <= l < b.records.len() implies new.cc.contains_key(#[trigger] b.records[l].path) by {
            assert(old.cc.contains_key(b.records[l].path));
        }
    }
    assert forall|i: int, j: int|
        0 <= i < new.backlog.len() && 0 <= j < new.backlog[i].records.len() implies (
        #[trigger] new.backlog[i].records[j]).epoch <= new.cc[new.backlog[i].records[j].path].epoch by {
        let b = old.backlog[i];
        assert(old.cc.contains_key(b.records[j].path));
    }
    assert forall|k: PacketKind| #[trigger] bl_count(new, k) == bl_count(old, k) by {}
    assert forall|k: PacketKind, q2: PathId| #[trigger] bl_bytes(new, k, q2) == bl_bytes(old, k, q2) by {}
    assert(stale_left(new) == stale_left(old));
    assert forall|i: int, q2: PathId| 0 <= i < 3 && !new.cc.contains_key(q2) implies #[trigger] sb(new, i, q2) == 0 by {
        assert(!old.cc.contains_key(q2));
        assert(sb(old, i, q2) == 0);
    }
}

/// D13: `q`'s slot reset to initial values in a new epoch, its bytes kept.
pub proof fn lemma_pres_validated(old: SpecRecovery, new: SpecRecovery, q: PathId)
    requires
        rec_inv(old),
        rec_acct(old),
        old.cc.contains_key(q),
        old.cc[q].epoch < u32::MAX,
        rec_step_validated(old, new, q),
    ensures
        rec_inv(new),
        rec_acct(new),
{
    assert(new.cc.dom() =~= old.cc.dom());
    assert(new.rtt.dom() =~= old.rtt.dom());
    assert forall|i: int, j: int|
        0 <= i < old.backlog.len() && 0 <= j < old.backlog[i].records.len() implies old.cc.contains_key(
        #[trigger] old.backlog[i].records[j].path,
    ) by {
        let b = old.backlog[i];
    }
    lemma_acct_frame(old, new);
}

/// `lemma_pres_sent`: the sums, for a packet in flight (split for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_sent_acct(
    old: SpecRecovery,
    new: SpecRecovery,
    k: PacketKind,
    pn: u64,
    time: u64,
    q: PathId,
    size: u64,
    in_flight: bool,
    probe: bool,
)
    requires
        rec_inv(old),
        rec_acct(old),
        old.cc.contains_key(q),
        size <= MAX_DATAGRAM,
        in_flight ==> old.records_total < MAX_RECORDS,
        in_flight ==> old.space_gen[sp(k)] == 0,
        rec_step_sent(old, new, k, pn, time, q, size, in_flight, probe),
        in_flight,
    ensures
        rec_acct(new),
{
    let i = sp(k);
    assert(new.cc.dom() =~= old.cc.dom());
    assert forall|j: int, q2: PathId| #[trigger] sb(new, j, q2) == if j == i && q2 == q {
        (sb(old, j, q2) + size) as u64
    } else {
        sb(old, j, q2)
    } by {
        if j == i {
            assert(new.space_bytes[j] == old.space_bytes[j].insert(q, (sb(old, i, q) + size) as u64));
        }
    }
    assert forall|k2: PacketKind| #[trigger] bl_count(new, k2) == bl_count(old, k2) by {}
    assert forall|k2: PacketKind, q2: PathId| #[trigger] bl_bytes(new, k2, q2) == bl_bytes(old, k2, q2) by {}
    assert(stale_left(new) == stale_left(old));
    assert(disc(new) == disc(old));
    assert forall|k2: PacketKind, q2: PathId|
        sb(new, sp(k2), q2) - #[trigger] bl_bytes(new, k2, q2) <= MAX_DATAGRAM * (new.space_count[sp(k2)] - bl_count(
            new,
            k2,
        )) by {
        assert(sb(old, sp(k2), q2) - bl_bytes(old, k2, q2) <= MAX_DATAGRAM * (old.space_count[sp(k2)] - bl_count(
            old,
            k2,
        )));
    }
    assert(rec_acct(new));
}

/// D4: a packet sent. In flight: its bytes and count join its space and path.
#[verifier::spinoff_prover]
pub proof fn lemma_pres_sent(
    old: SpecRecovery,
    new: SpecRecovery,
    k: PacketKind,
    pn: u64,
    time: u64,
    q: PathId,
    size: u64,
    in_flight: bool,
    probe: bool,
)
    requires
        rec_inv(old),
        rec_acct(old),
        old.cc.contains_key(q),
        size <= MAX_DATAGRAM,
        in_flight ==> old.records_total < MAX_RECORDS,
        in_flight ==> old.space_gen[sp(k)] == 0,
        rec_step_sent(old, new, k, pn, time, q, size, in_flight, probe),
    ensures
        rec_inv(new),
        rec_acct(new),
{
    if !in_flight {
        lemma_acct_frame(old, new);
        return;
    }
    assert(new.cc.dom() =~= old.cc.dom());
    lemma_sent_acct(old, new, k, pn, time, q, size, in_flight, probe);
    assert forall|q2: PathId| #[trigger] new.cc.contains_key(q2) implies new.cc[q2].bytes_in_flight <= MAX_RECORDS
        * MAX_DATAGRAM by {
        lemma_bif_bound(new, q2);
        assert(new.cc[q2].bytes_in_flight == sb(new, 0, q2) + sb(new, 1, q2) + sb(new, 2, q2));
    }
}

/// `lemma_pres_discard`: what the backlog's sums lose (split for the rlimit).
proof fn lemma_discard_sums(old: SpecRecovery, new: SpecRecovery, k: PacketKind, nodes: nat)
    requires
        rec_inv(old),
        rec_acct(old),
        old.space_gen[sp(k)] == 0,
        nodes + bl_count(old, k) <= old.space_count[sp(k)],
        rec_step_discard(old, new, k, nodes),
    ensures
        forall|k2: PacketKind| #[trigger] bl_count(new, k2) == if sp(k2) == sp(k) {
            0nat
        } else {
            bl_count(old, k2)
        },
        forall|k2: PacketKind, q2: PathId| #[trigger] bl_bytes(new, k2, q2) == if sp(k2) == sp(k) {
            0nat
        } else {
            bl_bytes(old, k2, q2)
        },
        stale_left(new) == stale_left(old) + bl_count(old, k),
{
    let i = sp(k);
    assert forall|j: int| 0 <= j < old.backlog.len() implies (#[trigger] old.backlog[j]).space < old.space_gen.len()
        && old.backlog[j].gen <= old.space_gen[old.backlog[j].space as int] by {
        let b = old.backlog[j];
    }
    assert forall|k2: PacketKind| #[trigger] bl_count(new, k2) == if sp(k2) == i {
        0nat
    } else {
        bl_count(old, k2)
    } by {
        lemma_sums_discard(old.backlog, old.space_gen, i, sp(k2) as nat, 0);
    }
    assert forall|k2: PacketKind, q2: PathId| #[trigger] bl_bytes(new, k2, q2) == if sp(k2) == i {
        0nat
    } else {
        bl_bytes(old, k2, q2)
    } by {
        lemma_sums_discard(old.backlog, old.space_gen, i, sp(k2) as nat, q2);
    }
    lemma_sums_discard(old.backlog, old.space_gen, i, 0, 0);
    assert(stale_left(new) == stale_left(old) + bl_count(old, k));
}

/// D11: space `k` discarded: its bytes and count leave at once; its live batches turn stale; its store's nodes join
/// the teardown, which the discard count bounds.
#[verifier::spinoff_prover]
pub proof fn lemma_pres_discard(old: SpecRecovery, new: SpecRecovery, k: PacketKind, nodes: nat)
    requires
        rec_inv(old),
        rec_acct(old),
        old.space_gen[sp(k)] == 0,
        nodes + bl_count(old, k) <= old.space_count[sp(k)],
        rec_step_discard(old, new, k, nodes),
    ensures
        rec_inv(new),
        rec_acct(new),
{
    let i = sp(k);
    assert(new.cc.dom() =~= old.cc.dom());
    lemma_discard_sums(old, new, k, nodes);
    assert forall|j: int, q2: PathId| #[trigger] sb(new, j, q2) == if j == i {
        0u64
    } else {
        sb(old, j, q2)
    } by {}
    assert(disc(new) == disc(old) + 1);
    assert(old.space_count[i] <= old.records_total);
    assert forall|q2: PathId| #[trigger] new.cc.contains_key(q2) implies {
        &&& new.cc[q2].bytes_in_flight <= MAX_RECORDS * MAX_DATAGRAM
        &&& new.cc[q2].bytes_in_flight == sb(new, 0, q2) + sb(new, 1, q2) + sb(new, 2, q2)
    } by {
        assert(old.cc.contains_key(q2));
    }
    assert forall|k2: PacketKind, q2: PathId|
        sb(new, sp(k2), q2) - #[trigger] bl_bytes(new, k2, q2) <= MAX_DATAGRAM * (new.space_count[sp(k2)] - bl_count(
            new,
            k2,
        )) by {
        assert(sb(old, sp(k2), q2) - bl_bytes(old, k2, q2) <= MAX_DATAGRAM * (old.space_count[sp(k2)] - bl_count(
            old,
            k2,
        )));
    }
}

/// R7: each batch holds an unprocessed record, so the backlog is no longer than `backlog_left`.
pub proof fn lemma_len_left(s: Seq<SpecRecBatch>)
    requires
        forall|j: int| 0 <= j < s.len() ==> (#[trigger] s[j]).next < s[j].records.len(),
    ensures
        s.len() <= backlog_left(s),
    decreases s.len(),
{
    if s.len() > 0 {
        assert forall|j: int| 0 <= j < s.skip(1).len() implies (#[trigger] s.skip(1)[j]).next < s.skip(1)[j].records.len() by {
            assert(s.skip(1)[j] == s[j + 1]);
        }
        lemma_len_left(s.skip(1));
    }
}

/// R7: a push of `n > 0` counted records finds room in the FIFO: the backlog is at most its unprocessed records, the
/// live ones fewer than the spaces' counts (`n` of space `k`'s are outside it), and with the stale ones within
/// `records_total <= N`.
pub proof fn lemma_push_room(v: SpecRecovery, k: PacketKind, n: nat)
    requires
        rec_inv(v),
        rec_acct(v),
        0 < n,
        bl_count(v, k) + n <= v.space_count[sp(k)],
    ensures
        v.backlog.len() < MAX_RECORDS,
{
    lemma_len_left(v.backlog);
    lemma_left_split(v.backlog, v.space_gen);
    assert(bl_count(v, PacketKind::Initial) <= v.space_count[0]);
    assert(bl_count(v, PacketKind::Handshake) <= v.space_count[1]);
    assert(bl_count(v, PacketKind::OneRtt) <= v.space_count[2]);
    assert(bl_count(v, PacketKind::Initial) == bl_count_s(v.backlog, v.space_gen, 0));
    assert(bl_count(v, PacketKind::Handshake) == bl_count_s(v.backlog, v.space_gen, 1));
    assert(bl_count(v, PacketKind::OneRtt) == bl_count_s(v.backlog, v.space_gen, 2));
}

/// `lemma_pres_push`: what the pushed batch adds to the backlog's sums (split for the rlimit).
proof fn lemma_push_sums(old: SpecRecovery, new: SpecRecovery, k: PacketKind, lost: bool, recs: Seq<SpecRecord>, mad: u64)
    requires
        rec_inv(old),
        rec_acct(old),
        old.backlog.len() < MAX_RECORDS,
        0 < recs.len(),
        forall|j: int|
            0 <= j < recs.len() ==> old.cc.contains_key(#[trigger] recs[j].path) && recs[j].size <= MAX_DATAGRAM,
        forall|j: int| 0 <= j < recs.len() ==> (#[trigger] recs[j]).epoch <= old.cc[recs[j].path].epoch,
        bl_count(old, k) + recs.len() <= old.space_count[sp(k)],
        forall|q: PathId| bl_bytes(old, k, q) + bytes_on(recs, q) <= #[trigger] sb(old, sp(k), q),
        forall|q: PathId|
            #[trigger] sb(old, sp(k), q) - bl_bytes(old, k, q) - bytes_on(recs, q) <= MAX_DATAGRAM * (
            old.space_count[sp(k)] - bl_count(old, k) - recs.len()),
        rec_step_push(old, new, k, lost, recs, mad),
    ensures
        new.backlog == old.backlog.push(
            SpecRecBatch { lost, space: sp(k) as nat, gen: old.space_gen[sp(k)], records: recs, next: 0, floor: lot_floor(old, k, recs), est: old.rtt, mad },
        ),
        forall|k2: PacketKind| #[trigger] bl_count(new, k2) == bl_count(old, k2) + if sp(k2) == sp(k) {
            recs.len()
        } else {
            0
        },
        forall|k2: PacketKind, q2: PathId| #[trigger] bl_bytes(new, k2, q2) == bl_bytes(old, k2, q2) + if sp(k2) == sp(k) {
            bytes_on(recs, q2)
        } else {
            0
        },
        stale_left(new) == stale_left(old),
        backlog_left(new.backlog) == backlog_left(old.backlog) + recs.len(),
{
    let i = sp(k);
    let x = SpecRecBatch { lost, space: i as nat, gen: old.space_gen[i], records: recs, next: 0, floor: lot_floor(old, k, recs), est: old.rtt, mad };
    assert(new.backlog == old.backlog.push(x));
    assert(left_of(x) =~= recs);
    assert forall|k2: PacketKind| #[trigger] bl_count(new, k2) == bl_count(old, k2) + if sp(k2) == i {
        recs.len()
    } else {
        0
    } by {
        lemma_sums_push(old.backlog, x, old.space_gen, sp(k2) as nat, 0);
    }
    assert forall|k2: PacketKind, q2: PathId| #[trigger] bl_bytes(new, k2, q2) == bl_bytes(old, k2, q2) + if sp(k2)
        == i {
        bytes_on(recs, q2)
    } else {
        0
    } by {
        lemma_sums_push(old.backlog, x, old.space_gen, sp(k2) as nat, q2);
    }
    lemma_sums_push(old.backlog, x, old.space_gen, 0, 0);
    assert(stale_left(new) == stale_left(old));
}

/// `lemma_pres_push`'s `rec_inv`.
#[verifier::spinoff_prover]
proof fn lemma_push_inv(old: SpecRecovery, new: SpecRecovery, k: PacketKind, lost: bool, recs: Seq<SpecRecord>, mad: u64)
    requires
        rec_inv(old),
        rec_acct(old),
        old.backlog.len() < MAX_RECORDS,
        0 < recs.len(),
        forall|j: int|
            0 <= j < recs.len() ==> old.cc.contains_key(#[trigger] recs[j].path) && recs[j].size <= MAX_DATAGRAM,
        forall|j: int| 0 <= j < recs.len() ==> (#[trigger] recs[j]).epoch <= old.cc[recs[j].path].epoch,
        bl_count(old, k) + recs.len() <= old.space_count[sp(k)],
        forall|q: PathId| bl_bytes(old, k, q) + bytes_on(recs, q) <= #[trigger] sb(old, sp(k), q),
        forall|q: PathId|
            #[trigger] sb(old, sp(k), q) - bl_bytes(old, k, q) - bytes_on(recs, q) <= MAX_DATAGRAM * (
            old.space_count[sp(k)] - bl_count(old, k) - recs.len()),
        rec_step_push(old, new, k, lost, recs, mad),
    ensures
        rec_inv(new),
{
    lemma_push_sums(old, new, k, lost, recs, mad);
    let i = sp(k);
    assert forall|j: int| 0 <= j < new.backlog.len() implies {
        let b = #[trigger] new.backlog[j];
        &&& b.space < 3
        &&& b.gen <= new.space_gen[b.space as int]
        &&& 0 < b.records.len()
        &&& b.next < b.records.len()
        &&& forall|l: int|
            0 <= l < b.records.len() ==> new.cc.contains_key(#[trigger] b.records[l].path) && b.records[l].size
                <= MAX_DATAGRAM
    } by {
        if j < old.backlog.len() {
            assert(new.backlog[j] == old.backlog[j]);
        }
    }
    assert forall|j: int, l: int|
        0 <= j < new.backlog.len() && 0 <= l < new.backlog[j].records.len() implies (
        #[trigger] new.backlog[j].records[l]).epoch <= new.cc[new.backlog[j].records[l].path].epoch by {
        if j < old.backlog.len() {
            assert(new.backlog[j] == old.backlog[j]);
        }
    }
    assert forall|j: int| 0 <= j < new.backlog.len() implies (#[trigger] new.backlog[j]).records.len()
        <= MAX_RECORDS by {
        if j < old.backlog.len() {
            assert(new.backlog[j] == old.backlog[j]);
        }
    }
    assert(old.space_count[i] <= old.records_total);
    assert(new.backlog.len() <= MAX_RECORDS);
    assert(new.cc == old.cc && new.space_bytes == old.space_bytes);
    assert forall|q2: PathId| #[trigger] new.cc.contains_key(q2) implies {
        &&& MIN_CWND <= new.cc[q2].cwnd <= MAX_CWND
        &&& new.cc[q2].ca_acked < new.cc[q2].cwnd
        &&& new.cc[q2].bytes_in_flight <= MAX_RECORDS * MAX_DATAGRAM
        &&& new.cc[q2].bytes_in_flight == sb(new, 0, q2) + sb(new, 1, q2) + sb(new, 2, q2)
    } by {
        assert(old.cc.contains_key(q2));
        assert(sb(new, 0, q2) == sb(old, 0, q2));
    }
}

/// D6: what is in flight and not counted stays within a datagram a record (split from `lemma_pres_push` for the rlimit).
proof fn lemma_push_slack(old: SpecRecovery, new: SpecRecovery, k: PacketKind, recs: Seq<SpecRecord>)
    requires
        rec_acct(old),
        new.space_bytes == old.space_bytes,
        new.space_count == old.space_count,
        forall|q: PathId|
            #[trigger] sb(old, sp(k), q) - bl_bytes(old, k, q) - bytes_on(recs, q) <= MAX_DATAGRAM * (
            old.space_count[sp(k)] - bl_count(old, k) - recs.len()),
        forall|k2: PacketKind| #[trigger] bl_count(new, k2) == bl_count(old, k2) + if sp(k2) == sp(k) {
            recs.len()
        } else {
            0
        },
        forall|k2: PacketKind, q2: PathId| #[trigger] bl_bytes(new, k2, q2) == bl_bytes(old, k2, q2) + if sp(k2) == sp(k) {
            bytes_on(recs, q2)
        } else {
            0
        },
    ensures
        forall|k2: PacketKind, q2: PathId|
            sb(new, sp(k2), q2) - #[trigger] bl_bytes(new, k2, q2) <= MAX_DATAGRAM * (new.space_count[sp(k2)] - bl_count(
            new,
            k2,
        )),
{
    let i = sp(k);
    assert forall|k2: PacketKind, q2: PathId|
        sb(new, sp(k2), q2) - #[trigger] bl_bytes(new, k2, q2) <= MAX_DATAGRAM * (new.space_count[sp(k2)] - bl_count(
            new,
            k2,
        )) by {
        if sp(k2) == i {
            assert(sb(old, i, q2) - bl_bytes(old, k, q2) - bytes_on(recs, q2) <= MAX_DATAGRAM * (old.space_count[i]
                - bl_count(old, k) - recs.len()));
            assert(bl_count(old, k2) == bl_count(old, k));
            assert(bl_bytes(old, k2, q2) == bl_bytes(old, k, q2));
        } else {
            assert(sb(old, sp(k2), q2) - bl_bytes(old, k2, q2) <= MAX_DATAGRAM * (old.space_count[sp(k2)] - bl_count(
                old,
                k2,
            )));
        }
    }
}

/// D6, D18: a batch of counted records joins the backlog (R2's requires).
#[verifier::spinoff_prover]
pub proof fn lemma_pres_push(old: SpecRecovery, new: SpecRecovery, k: PacketKind, lost: bool, recs: Seq<SpecRecord>, mad: u64)
    requires
        rec_inv(old),
        rec_acct(old),
        old.backlog.len() < MAX_RECORDS,
        0 < recs.len(),
        forall|j: int|
            0 <= j < recs.len() ==> old.cc.contains_key(#[trigger] recs[j].path) && recs[j].size <= MAX_DATAGRAM,
        forall|j: int| 0 <= j < recs.len() ==> (#[trigger] recs[j]).epoch <= old.cc[recs[j].path].epoch,
        bl_count(old, k) + recs.len() <= old.space_count[sp(k)],
        forall|q: PathId| bl_bytes(old, k, q) + bytes_on(recs, q) <= #[trigger] sb(old, sp(k), q),
        forall|q: PathId|
            #[trigger] sb(old, sp(k), q) - bl_bytes(old, k, q) - bytes_on(recs, q) <= MAX_DATAGRAM * (
            old.space_count[sp(k)] - bl_count(old, k) - recs.len()),
        rec_step_push(old, new, k, lost, recs, mad),
    ensures
        rec_inv(new),
        rec_acct(new),
{
    lemma_push_sums(old, new, k, lost, recs, mad);
    lemma_push_inv(old, new, k, lost, recs, mad);
    let i = sp(k);
    lemma_push_slack(old, new, k, recs);
    assert forall|k2: PacketKind, q2: PathId| #[trigger] bl_bytes(new, k2, q2) <= sb(new, sp(k2), q2) by {
        if sp(k2) == i {
            assert(bl_bytes(old, k, q2) + bytes_on(recs, q2) <= sb(old, i, q2));
            assert(bl_bytes(old, k2, q2) == bl_bytes(old, k, q2));
        } else {
            assert(bl_bytes(old, k2, q2) <= sb(old, sp(k2), q2));
        }
    }
    assert forall|k2: PacketKind| #[trigger] bl_count(new, k2) <= new.space_count[sp(k2)] by {
        if sp(k2) == i {
            assert(bl_count(old, k2) == bl_count(old, k));
        } else {
            assert(bl_count(old, k2) <= old.space_count[sp(k2)]);
        }
    }
    assert forall|i: int, q2: PathId| 0 <= i < 3 && !new.cc.contains_key(q2) implies #[trigger] sb(new, i, q2) == 0 by {
        assert(!old.cc.contains_key(q2));
        assert(sb(old, i, q2) == 0);
    }
}

/// §7.6's response keeps both: it lowers windows and changes no count.
pub proof fn lemma_pres_pc(v: SpecRecovery, before: Seq<SpecRecord>, recs: Seq<SpecRecord>, floor: u64, est: Map<PathId, SpecPathRtt>, mad: u64)
    requires
        rec_inv(v),
        rec_acct(v),
    ensures
        rec_inv(pc_apply(v, before, recs, floor, est, mad)),
        rec_acct(pc_apply(v, before, recs, floor, est, mad)),
{
    let w = pc_apply(v, before, recs, floor, est, mad);
    assert(w.cc.dom() =~= v.cc.dom());
    assert(w.rtt.dom() =~= v.rtt.dom());
    assert forall|i: int, j: int|
        0 <= i < v.backlog.len() && 0 <= j < v.backlog[i].records.len() implies v.cc.contains_key(
        #[trigger] v.backlog[i].records[j].path,
    ) by {
        let b = v.backlog[i];
    }
    lemma_acct_frame(v, w);
}

/// The controller of a record's path after it is processed: its bytes leave (exactly: the path holds at least
/// them), the window stays within NewReno's bounds.
pub proof fn lemma_cc_step(c: SpecPathCc, r: SpecRecord, lost: bool, now: u64)
    requires
        MIN_CWND <= c.cwnd <= MAX_CWND,
        c.ca_acked < c.cwnd,
        r.size <= MAX_DATAGRAM,
        r.size <= c.bytes_in_flight,
    ensures
        ({
            let d = if lost {
                cc_on_lost(c, r, now)
            } else {
                cc_on_acked(c, r)
            };
            &&& MIN_CWND <= d.cwnd <= MAX_CWND
            &&& d.ca_acked < d.cwnd
            &&& d.bytes_in_flight == c.bytes_in_flight - r.size
            &&& d.epoch == c.epoch
        }),
{
}

/// D18: one backlog step keeps both invariants, and lowers the measure while there is work.
pub proof fn lemma_pres_pump(old: SpecRecovery, new: SpecRecovery, mad: u64, now: u64)
    requires
        rec_inv(old),
        rec_acct(old),
        rec_step_pump(old, new, mad, now),
    ensures
        rec_inv(new),
        rec_acct(new),
        rec_has_backlog(old) ==> rec_measure(new) < rec_measure(old),
{
    if old.teardown > 0 {
        lemma_teardown_step(old, new);
        return;
    }
    if old.backlog.len() == 0 {
        return;
    }
    let b = old.backlog[0];
    let live = b.gen == old.space_gen[b.space as int];
    let b2 = SpecRecBatch { next: b.next + 1, ..b };
    let nb = if b.next + 1 >= b.records.len() {
        old.backlog.skip(1)
    } else {
        old.backlog.update(0, b2)
    };
    let mid = pump_mid(old, b, b.records[b.next as int], now);
    let done = SpecRecovery { backlog: nb, ..mid };
    lemma_pump_done(old, b2, nb, mid, done, now);
    if b.lost && pc_takes(b) && pc_due(old, b) {
        lemma_pres_pc(done, pc_before(b), pc_upto(b), b.floor, b.est, b.mad);
    }
}

proof fn lemma_teardown_step(old: SpecRecovery, new: SpecRecovery)
    requires
        rec_inv(old),
        rec_acct(old),
        old.teardown > 0,
        new == (SpecRecovery { teardown: (old.teardown - 1) as nat, ..pump_skip(old) }),
    ensures
        rec_inv(new),
        rec_acct(new),
        rec_measure(new) < rec_measure(old),
{
    assert forall|k: PacketKind| #[trigger] bl_count(new, k) == bl_count(old, k) by {}
    assert forall|k: PacketKind, q: PathId| #[trigger] bl_bytes(new, k, q) == bl_bytes(old, k, q) by {}
    assert forall|i: int, q: PathId| #[trigger] sb(new, i, q) == sb(old, i, q) by {}
    assert(stale_left(new) == stale_left(old));
}

/// The pump step's shape: the front batch `b` advanced to `b2`, the new backlog `nb` (`b2` in front, or `b` dropped
/// when it is done), the accounted state `mid` and the result `done`.
pub open spec fn pump_shape(old: SpecRecovery, b2: SpecRecBatch, nb: Seq<SpecRecBatch>, mid: SpecRecovery, done: SpecRecovery, now: u64) -> bool {
    &&& old.backlog.len() > 0
    &&& b2 == (SpecRecBatch { next: old.backlog[0].next + 1, ..old.backlog[0] })
    &&& nb == if old.backlog[0].next + 1 >= old.backlog[0].records.len() {
        old.backlog.skip(1)
    } else {
        old.backlog.update(0, b2)
    }
    &&& mid == pump_mid(old, old.backlog[0], old.backlog[0].records[old.backlog[0].next as int], now)
    &&& done == (SpecRecovery { backlog: nb, ..mid })
}

/// The sums over the new backlog: the front record leaves its space's live sums (or the stale sum).
pub proof fn lemma_pump_sums(old: SpecRecovery, b2: SpecRecBatch, nb: Seq<SpecRecBatch>, i2: nat, q: PathId)
    requires
        rec_inv(old),
        old.backlog.len() > 0,
        b2 == (SpecRecBatch { next: old.backlog[0].next + 1, ..old.backlog[0] }),
        nb == if old.backlog[0].next + 1 >= old.backlog[0].records.len() {
            old.backlog.skip(1)
        } else {
            old.backlog.update(0, b2)
        },
    ensures
        ({
            let b = old.backlog[0];
            let r = b.records[b.next as int];
            let g = old.space_gen;
            &&& bl_count_s(nb, g, i2) + (if bl_live(b, g, i2) {
                1nat
            } else {
                0
            }) == bl_count_s(old.backlog, g, i2)
            &&& bl_bytes_s(nb, g, i2, q) + (if bl_live(b, g, i2) && r.path == q {
                r.size as nat
            } else {
                0
            }) == bl_bytes_s(old.backlog, g, i2, q)
            &&& stale_left_s(nb, g) + (if b.gen == g[b.space as int] {
                0nat
            } else {
                1nat
            }) == stale_left_s(old.backlog, g)
            &&& backlog_left(nb) + 1 == backlog_left(old.backlog)
        }),
{
    let b = old.backlog[0];
    lemma_sums_front(old.backlog, b2, old.space_gen, i2, q);
    lemma_left_step(b, q);
    if b.next + 1 >= b.records.len() {
        assert(left_of(b2) =~= Seq::<SpecRecord>::empty());
    }
}

/// The new backlog's batches are the old ones, the front advanced or dropped.
proof fn lemma_pump_batches(old: SpecRecovery, b2: SpecRecBatch, nb: Seq<SpecRecBatch>, j: int)
    requires
        rec_inv(old),
        old.backlog.len() > 0,
        b2 == (SpecRecBatch { next: old.backlog[0].next + 1, ..old.backlog[0] }),
        nb == if old.backlog[0].next + 1 >= old.backlog[0].records.len() {
            old.backlog.skip(1)
        } else {
            old.backlog.update(0, b2)
        },
        0 <= j < nb.len(),
    ensures
        ({
            let jj = if old.backlog[0].next + 1 >= old.backlog[0].records.len() {
                j + 1
            } else {
                j
            };
            &&& 0 <= jj < old.backlog.len()
            &&& nb[j].records == old.backlog[jj].records
            &&& nb[j].space == old.backlog[jj].space
            &&& nb[j].gen == old.backlog[jj].gen
            &&& nb[j].next >= old.backlog[jj].next
            &&& nb[j].next < nb[j].records.len()
        }),
{
    if old.backlog[0].next + 1 >= old.backlog[0].records.len() {
        assert(nb[j] == old.backlog[j + 1]);
    } else if j > 0 {
        assert(nb[j] == old.backlog[j]);
    }
}

/// The bytes of the spaces after the step: the record's leave its space and path when the space is live.
proof fn lemma_pump_sb(old: SpecRecovery, b2: SpecRecBatch, nb: Seq<SpecRecBatch>, mid: SpecRecovery, done: SpecRecovery, now: u64)
    requires
        rec_inv(old),
        rec_acct(old),
        pump_shape(old, b2, nb, mid, done, now),
    ensures
        ({
            let b = old.backlog[0];
            let r = b.records[b.next as int];
            let i = b.space as int;
            let live = b.gen == old.space_gen[i];
            &&& done.space_gen == old.space_gen
            &&& done.teardown == old.teardown
            &&& done.cc.dom() == old.cc.dom()
            &&& old.cc.contains_key(r.path)
            &&& r.size <= MAX_DATAGRAM
            &&& forall|j: int, q: PathId| #[trigger] sb(done, j, q) == if live && j == i && q == r.path {
                sb(old, j, q) - r.size
            } else {
                sb(old, j, q) as int
            }
            &&& live ==> sb(old, i, r.path) >= r.size && old.space_count[i] >= 1
            &&& done.space_count == if live {
                old.space_count.update(i, (old.space_count[i] - 1) as nat)
            } else {
                old.space_count
            }
            &&& done.records_total == old.records_total - 1
            &&& forall|q: PathId| #[trigger] done.cc.contains_key(q) ==> {
                &&& MIN_CWND <= done.cc[q].cwnd <= MAX_CWND
                &&& done.cc[q].ca_acked < done.cc[q].cwnd
                &&& done.cc[q].epoch == old.cc[q].epoch
                &&& done.cc[q].bytes_in_flight == if live && q == r.path {
                    old.cc[q].bytes_in_flight - r.size
                } else {
                    old.cc[q].bytes_in_flight as int
                }
            }
        }),
{
    let b = old.backlog[0];
    let r = b.records[b.next as int];
    let i = b.space as int;
    let live = b.gen == old.space_gen[i];
    let ki = kind_of(i);
    assert(sp(ki) == i);
    assert(old.cc.contains_key(r.path) && r.size <= MAX_DATAGRAM);
    assert(done.cc.dom() =~= old.cc.dom());
    if !live && b.lost {
        lemma_cc_step(old.cc[r.path], SpecRecord { size: 0, ..r }, true, now);
    }
    if !live {
        // R7: the stale record is held, so counted.
        lemma_pump_sums(old, b2, nb, 0, 0);
        assert(stale_left(old) >= 1);
    }
    if live {
        lemma_pump_sums(old, b2, nb, i as nat, r.path);
        let c = old.cc[r.path];
        assert(bl_count(old, ki) >= 1);
        assert(bl_bytes(old, ki, r.path) >= r.size);
        assert(bl_bytes(old, ki, r.path) <= sb(old, i, r.path));
        assert(c.bytes_in_flight >= sb(old, i, r.path));
        lemma_cc_step(c, r, b.lost, now);
        assert(old.space_count[i] >= 1);
        assert forall|j: int, q: PathId| #[trigger] sb(done, j, q) == if j == i && q == r.path {
            sb(old, j, q) - r.size
        } else {
            sb(old, j, q) as int
        } by {
            if j == i {
                assert(done.space_bytes[j] == old.space_bytes[j].insert(r.path, sub0(sb(old, i, r.path), r.size)));
            }
        }
    }
}

/// `lemma_pump_acct`'s batches: each keeps its records' epochs within its path's, and its bound.
proof fn lemma_pump_acct_batches(old: SpecRecovery, b2: SpecRecBatch, nb: Seq<SpecRecBatch>, mid: SpecRecovery,
    done: SpecRecovery, now: u64)
    requires
        rec_inv(old),
        rec_acct(old),
        old.teardown == 0,
        pump_shape(old, b2, nb, mid, done, now),
    ensures
        forall|j: int, l: int|
            0 <= j < done.backlog.len() && 0 <= l < done.backlog[j].records.len() ==> (
            #[trigger] done.backlog[j].records[l]).epoch <= done.cc[done.backlog[j].records[l].path].epoch,
        forall|j: int| 0 <= j < done.backlog.len() ==> (#[trigger] done.backlog[j]).records.len() <= MAX_RECORDS,
{
    let b = old.backlog[0];
    assert forall|j: int, l: int|
        0 <= j < done.backlog.len() && 0 <= l < done.backlog[j].records.len() implies (
        #[trigger] done.backlog[j].records[l]).epoch <= done.cc[done.backlog[j].records[l].path].epoch by {
        lemma_pump_batches(old, b2, nb, j);
        let jj = if b.next + 1 >= b.records.len() {
            j + 1
        } else {
            j
        };
        assert(old.backlog[jj].records[l].epoch <= old.cc[old.backlog[jj].records[l].path].epoch);
        let y = old.backlog[jj];
        assert(old.cc.contains_key(y.records[l].path));
    }
    assert forall|j: int| 0 <= j < done.backlog.len() implies (#[trigger] done.backlog[j]).records.len()
        <= MAX_RECORDS by {
        lemma_pump_batches(old, b2, nb, j);
    }
}

/// The live sums after the step: the front record leaves its space's, when that is live.
proof fn lemma_pump_live_sums(old: SpecRecovery, b2: SpecRecBatch, nb: Seq<SpecRecBatch>, mid: SpecRecovery, done: SpecRecovery, now: u64)
    requires
        rec_inv(old),
        pump_shape(old, b2, nb, mid, done, now),
        done.space_gen == old.space_gen,
    ensures
        ({
            let b = old.backlog[0];
            let r = b.records[b.next as int];
            let i = b.space as int;
            let live = b.gen == old.space_gen[i];
            &&& forall|k: PacketKind| #[trigger] bl_count(done, k) == bl_count(old, k) - (if live && sp(k) == i {
                1int
            } else {
                0
            })
            &&& forall|k: PacketKind, q: PathId| #[trigger] bl_bytes(done, k, q) == bl_bytes(old, k, q) - (if live && sp(k) == i
                && r.path == q {
                r.size as int
            } else {
                0
            })
        }),
{
    hide(pump_mid);
    let b = old.backlog[0];
    let r = b.records[b.next as int];
    let i = b.space as int;
    let live = b.gen == old.space_gen[i];
    assert(done.backlog == nb);
    assert forall|k: PacketKind| #[trigger] bl_count(done, k) == bl_count(old, k) - (if live && sp(k) == i {
        1int
    } else {
        0
    }) by {
        lemma_pump_sums(old, b2, nb, sp(k) as nat, 0);
        assert(bl_live(b, old.space_gen, sp(k) as nat) == (live && sp(k) == i));
    }
    assert forall|k: PacketKind, q: PathId| #[trigger] bl_bytes(done, k, q) == bl_bytes(old, k, q) - (if live && sp(k)
        == i && r.path == q {
        r.size as int
    } else {
        0
    }) by {
        lemma_pump_sums(old, b2, nb, sp(k) as nat, q);
        assert(bl_live(b, old.space_gen, sp(k) as nat) == (live && sp(k) == i));
    }
}

/// The live backlog stays within each space's counts and bytes: the record left both or neither.
proof fn lemma_pump_within(old: SpecRecovery, done: SpecRecovery, live: bool, i: int, r: SpecRecord)
    requires
        rec_acct(old),
        0 <= i < 3,
        r.size <= MAX_DATAGRAM,
        live ==> sb(old, i, r.path) >= r.size && old.space_count[i] >= 1,
        old.space_count.len() == 3,
        done.space_count == if live {
            old.space_count.update(i, (old.space_count[i] - 1) as nat)
        } else {
            old.space_count
        },
        forall|j: int, q: PathId| #[trigger] sb(done, j, q) == if live && j == i && q == r.path {
            sb(old, j, q) - r.size
        } else {
            sb(old, j, q) as int
        },
        forall|k: PacketKind| #[trigger] bl_count(done, k) == bl_count(old, k) - (if live && sp(k) == i {
            1int
        } else {
            0
        }),
        forall|k: PacketKind, q: PathId| #[trigger] bl_bytes(done, k, q) == bl_bytes(old, k, q) - (if live && sp(k) == i && r.path
            == q {
            r.size as int
        } else {
            0
        }),
    ensures
        forall|k: PacketKind, q: PathId|
            sb(done, sp(k), q) - #[trigger] bl_bytes(done, k, q) <= MAX_DATAGRAM * (done.space_count[sp(k)] - bl_count(done, k)),
        forall|k: PacketKind, q: PathId| #[trigger] bl_bytes(done, k, q) <= sb(done, sp(k), q),
        forall|k: PacketKind| #[trigger] bl_count(done, k) <= done.space_count[sp(k)],
{
    assert forall|k: PacketKind, q: PathId|
        sb(done, sp(k), q) - #[trigger] bl_bytes(done, k, q) <= MAX_DATAGRAM * (done.space_count[sp(k)] - bl_count(
            done,
            k,
        )) by {
        assert(sb(old, sp(k), q) - bl_bytes(old, k, q) <= MAX_DATAGRAM * (old.space_count[sp(k)] - bl_count(old, k)));
    }
    assert forall|k: PacketKind, q: PathId| #[trigger] bl_bytes(done, k, q) <= sb(done, sp(k), q) by {
        assert(bl_bytes(old, k, q) <= sb(old, sp(k), q));
    }
    assert forall|k: PacketKind| #[trigger] bl_count(done, k) <= done.space_count[sp(k)] by {
        assert(bl_count(old, k) <= old.space_count[sp(k)]);
    }
}

/// The step keeps `rec_acct`.
#[verifier::spinoff_prover]
proof fn lemma_pump_acct(old: SpecRecovery, b2: SpecRecBatch, nb: Seq<SpecRecBatch>, mid: SpecRecovery, done: SpecRecovery, now: u64)
    requires
        rec_inv(old),
        rec_acct(old),
        old.teardown == 0,
        pump_shape(old, b2, nb, mid, done, now),
    ensures
        rec_acct(done),
{
    hide(pump_mid);
    let b = old.backlog[0];
    let r = b.records[b.next as int];
    let i = b.space as int;
    let live = b.gen == old.space_gen[i];
    lemma_pump_sb(old, b2, nb, mid, done, now);
    lemma_pump_sums(old, b2, nb, 0, 0);
    lemma_pump_live_sums(old, b2, nb, mid, done, now);
    lemma_pump_within(old, done, live, i, r);
    assert forall|j: int, q: PathId| 0 <= j < 3 && !done.cc.contains_key(q) implies #[trigger] sb(done, j, q) == 0 by {
        assert(sb(old, j, q) == 0);
    }
    lemma_pump_acct_batches(old, b2, nb, mid, done, now);
}

/// The step keeps `rec_inv` and lowers the measure.
#[verifier::spinoff_prover]
proof fn lemma_pump_inv(old: SpecRecovery, b2: SpecRecBatch, nb: Seq<SpecRecBatch>, mid: SpecRecovery, done: SpecRecovery, now: u64)
    requires
        rec_inv(old),
        rec_acct(old),
        old.teardown == 0,
        pump_shape(old, b2, nb, mid, done, now),
    ensures
        rec_inv(done),
        rec_measure(done) < rec_measure(old),
{
    let b = old.backlog[0];
    lemma_pump_sb(old, b2, nb, mid, done, now);
    lemma_pump_sums(old, b2, nb, 0, 0);
    assert forall|j: int| 0 <= j < done.backlog.len() implies {
        let x = #[trigger] done.backlog[j];
        &&& x.space < 3
        &&& x.gen <= done.space_gen[x.space as int]
        &&& 0 < x.records.len()
        &&& x.next < x.records.len()
        &&& forall|l: int|
            0 <= l < x.records.len() ==> done.cc.contains_key(#[trigger] x.records[l].path) && x.records[l].size
                <= MAX_DATAGRAM
    } by {
        lemma_pump_batches(old, b2, nb, j);
        let jj = if b.next + 1 >= b.records.len() {
            j + 1
        } else {
            j
        };
        let y = old.backlog[jj];
        assert forall|l: int| 0 <= l < y.records.len() implies done.cc.contains_key(#[trigger] y.records[l].path) by {
            assert(old.cc.contains_key(y.records[l].path));
        }
    }
    assert forall|q: PathId| #[trigger] done.cc.contains_key(q) implies {
        &&& done.cc[q].bytes_in_flight <= MAX_RECORDS * MAX_DATAGRAM
        &&& done.cc[q].bytes_in_flight == sb(done, 0, q) + sb(done, 1, q) + sb(done, 2, q)
    } by {
        assert(old.cc.contains_key(q));
    }
}

/// The front batch's next record processed (accounted if its space is live), the batch advanced or retired.
proof fn lemma_pump_done(
    old: SpecRecovery,
    b2: SpecRecBatch,
    nb: Seq<SpecRecBatch>,
    mid: SpecRecovery,
    done: SpecRecovery,
    now: u64,
)
    requires
        rec_inv(old),
        rec_acct(old),
        old.teardown == 0,
        old.backlog.len() > 0,
        b2 == (SpecRecBatch { next: old.backlog[0].next + 1, ..old.backlog[0] }),
        nb == if old.backlog[0].next + 1 >= old.backlog[0].records.len() {
            old.backlog.skip(1)
        } else {
            old.backlog.update(0, b2)
        },
        mid == pump_mid(old, old.backlog[0], old.backlog[0].records[old.backlog[0].next as int], now),
        done == (SpecRecovery { backlog: nb, ..mid }),
    ensures
        rec_inv(done),
        rec_acct(done),
        rec_measure(done) < rec_measure(old),
{
    assert(pump_shape(old, b2, nb, mid, done, now));
    lemma_pump_acct(old, b2, nb, mid, done, now);
    lemma_pump_inv(old, b2, nb, mid, done, now);
}

/// The front batch's next record, when its space is live, is counted: its space and the totals hold at least it.
/// R7: a stale front record is held, so `records_total` counts it.
pub proof fn lemma_front_stale(v: SpecRecovery)
    requires
        rec_inv(v),
        v.backlog.len() > 0,
        v.backlog[0].gen != v.space_gen[v.backlog[0].space as int],
    ensures
        v.records_total >= 1,
{
    let b = v.backlog[0];
    lemma_sums_front(v.backlog, b, v.space_gen, 0, 0);
    assert(left_of(b).len() >= 1);
}

pub proof fn lemma_front_live(v: SpecRecovery)
    requires
        rec_inv(v),
        rec_acct(v),
        v.backlog.len() > 0,
        v.backlog[0].gen == v.space_gen[v.backlog[0].space as int],
    ensures
        ({
            let b = v.backlog[0];
            let r = b.records[b.next as int];
            let i = b.space as int;
            &&& v.space_count[i] >= 1
            &&& v.records_total >= 1
            &&& sb(v, i, r.path) >= r.size
            &&& v.cc.contains_key(r.path)
        }),
{
    let b = v.backlog[0];
    let r = b.records[b.next as int];
    let i = b.space as int;
    let ki = kind_of(i);
    assert(sp(ki) == i);
    lemma_sums_front(v.backlog, b, v.space_gen, i as nat, r.path);
    lemma_left_step(b, r.path);
    assert(bl_count(v, ki) >= 1);
    assert(bl_bytes(v, ki, r.path) >= r.size);
    assert(v.space_count[i] <= v.records_total);
}


// =====================================================================================================================
// `rec_weight` (QC6CUT2-R2)
// =====================================================================================================================

/// A record of space `i` leaves `space_count` (a pump step): the sum falls by one when the count is positive.
proof fn lemma_sum3_dec(sc: Seq<nat>, i: int)
    requires
        sc.len() == 3,
        0 <= i < 3,
        sc[i] > 0,
    ensures
        sc.update(i, (sc[i] - 1) as nat)[0] + sc.update(i, (sc[i] - 1) as nat)[1] + sc.update(i, (sc[i] - 1) as nat)[2] + 1
            == sc[0] + sc[1] + sc[2],
{
}

/// A pump step lowers `rec_weight` while the recovery has a backlog: a teardown node frees one, a stale record frees
/// one, a live record leaves its space's count (two).
pub proof fn lemma_weight_pump(v: SpecRecovery, w: SpecRecovery, mad: u64, now: u64)
    requires
        rec_inv(v),
        rec_acct(v),
        rec_step_pump(v, w, mad, now),
        rec_has_backlog(v),
    ensures
        rec_weight(w) < rec_weight(v),
{
    if v.teardown > 0 {
        assert(w.backlog == v.backlog);
        assert(w.space_gen == v.space_gen);
        assert(w.space_count == v.space_count);
    } else {
        let b = v.backlog[0];
        let gens = v.space_gen;
        let live = b.gen == gens[b.space as int];
        let b2 = SpecRecBatch { next: b.next + 1, ..b };
        assert(b.space < 3 && b.next < b.records.len());
        let x = if b.next + 1 >= b.records.len() { b } else { b2 };
        lemma_left_step(b, 0);
        lemma_sums_front(v.backlog, b2, gens, b.space, 0);
        assert(w.space_gen == gens);
        assert(w.teardown == v.teardown);
        assert(left_of(b).len() >= 1);
        if b.next + 1 >= b.records.len() {
            assert(w.backlog == v.backlog.skip(1));
            // the front batch leaves
            assert(stale_left(w) == stale_left_s(v.backlog.skip(1), gens));
        } else {
            assert(w.backlog == v.backlog.update(0, b2));
        }
        if live {
            // bl_count of the space includes the front batch's unprocessed records, and is at most the space's count
            lemma_sums_front(v.backlog, b, gens, b.space, 0);
            let k = kind_of(b.space as int);
            assert(sp(k) == b.space as int);
            assert(bl_count(v, k) == bl_count_s(v.backlog, gens, b.space));
            assert(bl_count(v, k) <= v.space_count[b.space as int]);
            assert(v.space_count[b.space as int] > 0);
            assert(w.space_count == v.space_count.update(b.space as int, (v.space_count[b.space as int] - 1) as nat));
            lemma_sum3_dec(v.space_count, b.space as int);
        } else {
            assert(w.space_count == v.space_count);
        }
    }
}

/// A pump step that reports a record drops its two: what the handlers of the record ask for is paid by the weight.
pub proof fn lemma_weight_report(v: SpecRecovery, w: SpecRecovery, mad: u64, now: u64)
    requires
        rec_inv(v),
        rec_acct(v),
        rec_step_pump(v, w, mad, now),
        pump_report(v) is Some,
    ensures
        rec_weight(w) + 2 <= rec_weight(v),
{
    let b = v.backlog[0];
    let gens = v.space_gen;
    let b2 = SpecRecBatch { next: b.next + 1, ..b };
    assert(v.teardown == 0 && v.backlog.len() > 0 && b.gen == gens[b.space as int]);
    assert(b.space < 3 && b.next < b.records.len());
    let x = if b.next + 1 >= b.records.len() { b } else { b2 };
    lemma_left_step(b, 0);
    lemma_sums_front(v.backlog, b2, gens, b.space, 0);
    assert(w.space_gen == gens);
    assert(w.teardown == v.teardown);
    if b.next + 1 >= b.records.len() {
        assert(w.backlog == v.backlog.skip(1));
        assert(stale_left(w) == stale_left_s(v.backlog.skip(1), gens));
    } else {
        assert(w.backlog == v.backlog.update(0, b2));
    }
    lemma_sums_front(v.backlog, b, gens, b.space, 0);
    let k = kind_of(b.space as int);
    assert(sp(k) == b.space as int);
    assert(bl_count(v, k) == bl_count_s(v.backlog, gens, b.space));
    assert(bl_count(v, k) <= v.space_count[b.space as int]);
    assert(left_of(b).len() >= 1);
    assert(v.space_count[b.space as int] > 0);
    assert(w.space_count == v.space_count.update(b.space as int, (v.space_count[b.space as int] - 1) as nat));
    lemma_sum3_dec(v.space_count, b.space as int);
}

/// The space of the record `pump_step` reports counts it.
pub proof fn lemma_live_counted(v: SpecRecovery)
    requires
        rec_inv(v),
        rec_acct(v),
        pump_report(v) is Some,
    ensures
        v.space_count[v.backlog[0].space as int] > 0,
{
    let b = v.backlog[0];
    let gens = v.space_gen;
    assert(v.teardown == 0 && v.backlog.len() > 0 && b.gen == gens[b.space as int]);
    assert(b.space < 3 && b.next < b.records.len());
    lemma_left_step(b, 0);
    lemma_sums_front(v.backlog, b, gens, b.space, 0);
    let k = kind_of(b.space as int);
    assert(sp(k) == b.space as int);
    assert(bl_count(v, k) == bl_count_s(v.backlog, gens, b.space));
    assert(bl_count(v, k) <= v.space_count[b.space as int]);
    assert(left_of(b).len() >= 1);
}

/// The weight is at most twice the FIFO's capacity: `records_total` covers what it counts.
pub proof fn lemma_weight_cap(v: SpecRecovery)
    requires
        rec_inv(v),
    ensures
        rec_weight(v) <= 2 * MAX_RECORDS,
{
}

/// Batching an ACK's or a loss's records leaves `rec_weight` as it was: they stay counted (`space_count`) and the new
/// batch is live.
pub proof fn lemma_weight_push(v: SpecRecovery, w: SpecRecovery, k: PacketKind, lost: bool, recs: Seq<SpecRecord>, mad: u64)
    requires
        rec_inv(v),
        rec_step_push(v, w, k, lost, recs, mad),
    ensures
        rec_weight(w) == rec_weight(v),
{
    let x = SpecRecBatch { lost, space: sp(k) as nat, gen: v.space_gen[sp(k)], records: recs, next: 0, floor: lot_floor(v, k, recs), est: v.rtt, mad };
    lemma_sums_push(v.backlog, x, v.space_gen, sp(k) as nat, 0);
    assert(w.backlog == v.backlog.push(x));
}

/// A discard does not raise `rec_weight`: the space's count (twice) goes, its store's records become teardown nodes
/// and its live backlog's stale ones, one each.
pub proof fn lemma_weight_discard(v: SpecRecovery, w: SpecRecovery, k: PacketKind, nodes: nat)
    requires
        rec_inv(v),
        rec_acct(v),
        v.space_gen[sp(k)] == 0,
        rec_step_discard(v, w, k, nodes),
        nodes + bl_count(v, k) <= v.space_count[sp(k)],
    ensures
        rec_weight(w) <= rec_weight(v),
        v.space_count[sp(k)] > 0 ==> rec_weight(w) < rec_weight(v),
{
    let i = sp(k);
    assert forall|j: int| 0 <= j < v.backlog.len() implies (#[trigger] v.backlog[j]).space < v.space_gen.len()
        && v.backlog[j].gen <= v.space_gen[v.backlog[j].space as int] by {
        assert(v.backlog[j].space < 3);
    }
    lemma_sums_discard(v.backlog, v.space_gen, i, i as nat, 0);
    assert(w.backlog == v.backlog);
    assert(w.space_gen == v.space_gen.update(i, (v.space_gen[i] + 1) as u32));
    assert(bl_count(v, k) == bl_count_s(v.backlog, v.space_gen, i as nat));
    assert(w.space_count == v.space_count.update(i, 0nat));
}

} // verus!

//! QC-6: the connection-side tie between a space's sent store (`sent_store`) and the recovery view (`RecoveryApi`),
//! and the lemmas that meet `push_batch`'s, `on_discard`'s and `on_ack_sample`'s requires from it (R7's catch, RCA
//! 2026-12-06-recovery-backlog-bound).
//!
//! A live space `k`'s records are either in its store (`r`: the store's records, as `recs_view`) or in the backlog's
//! live batches; `space_count[k]` and `space_bytes[k]` count exactly those two parts.
#[allow(unused_imports)]
use vstd::prelude::*;
use crate::api::recovery::*;
use crate::api::recovery_inv::*;
use crate::api_spec::conn_api::*;
use crate::datagram::{PathId, MAX_DATAGRAM};
use crate::payload::PacketKind;

verus! {

/// `r`'s records each fit `push_batch`'s per-record requires against view `v`.
pub open spec fn recs_fit(v: SpecRecovery, r: Seq<SpecRecord>) -> bool {
    forall|j: int|
        0 <= j < r.len() ==> {
            &&& v.cc.contains_key(#[trigger] r[j].path)
            &&& r[j].size <= MAX_DATAGRAM
            &&& r[j].epoch <= v.cc[r[j].path].epoch
        }
}

/// Space `k`'s store holds the records `r`: with the space's live backlog they are what `space_count[k]` and
/// `space_bytes[k]` count.
pub open spec fn store_link(v: SpecRecovery, k: PacketKind, r: Seq<SpecRecord>) -> bool {
    &&& v.space_count[sp(k)] == r.len() + bl_count(v, k)
    &&& forall|q: PathId| #[trigger] sb(v, sp(k), q) == bytes_on(r, q) + bl_bytes(v, k, q)
    &&& recs_fit(v, r)
}

/// R4's input: every record in the backlog was sent at or before `t`.
pub open spec fn backlog_by(v: SpecRecovery, t: u64) -> bool {
    forall|i: int, j: int|
        0 <= i < v.backlog.len() && 0 <= j < v.backlog[i].records.len() ==> (
        #[trigger] v.backlog[i].records[j]).time <= t
}

/// Two record sequences that count alike: same length, and per record the same path, size and epoch (a mark,
/// `acked_before`, changes none of them).
pub open spec fn same_acct(a: Seq<SpecRecord>, b: Seq<SpecRecord>) -> bool {
    &&& a.len() == b.len()
    &&& forall|j: int|
        0 <= j < a.len() ==> {
            &&& (#[trigger] a[j]).path == b[j].path
            &&& a[j].size == b[j].size
            &&& a[j].epoch == b[j].epoch
        }
}

pub proof fn lemma_bytes_on_app(a: Seq<SpecRecord>, b: Seq<SpecRecord>, q: PathId)
    ensures
        bytes_on(a + b, q) == bytes_on(a, q) + bytes_on(b, q),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        assert((a + b).skip(1) =~= a.skip(1) + b);
        assert((a + b)[0] == a[0]);
        lemma_bytes_on_app(a.skip(1), b, q);
    }
}

pub proof fn lemma_bytes_on_same(a: Seq<SpecRecord>, b: Seq<SpecRecord>, q: PathId)
    requires
        same_acct(a, b),
    ensures
        bytes_on(a, q) == bytes_on(b, q),
    decreases a.len(),
{
    if a.len() > 0 {
        assert(same_acct(a.skip(1), b.skip(1))) by {
            assert forall|j: int| 0 <= j < a.skip(1).len() implies {
                &&& (#[trigger] a.skip(1)[j]).path == b.skip(1)[j].path
                &&& a.skip(1)[j].size == b.skip(1)[j].size
                &&& a.skip(1)[j].epoch == b.skip(1)[j].epoch
            } by {
                assert(a.skip(1)[j] == a[j + 1] && b.skip(1)[j] == b[j + 1]);
            }
        }
        lemma_bytes_on_same(a.skip(1), b.skip(1), q);
    }
}

/// `push_batch`'s requires, met for the records `m` cut out of the store `a + m + c` (an ACK range's or the loss
/// prefix's): the FIFO's room is `lemma_push_room`'s (R7), inside `push_batch`.
pub proof fn lemma_push_req(v: SpecRecovery, k: PacketKind, a: Seq<SpecRecord>, m: Seq<SpecRecord>, c: Seq<SpecRecord>)
    requires
        rec_inv(v),
        store_link(v, k, a + m + c),
        0 < m.len(),
    ensures
        recs_fit(v, m),
        bl_count(v, k) + m.len() <= v.space_count[sp(k)],
        forall|q: PathId| bl_bytes(v, k, q) + bytes_on(m, q) <= #[trigger] sb(v, sp(k), q),
        forall|q: PathId|
            #[trigger] sb(v, sp(k), q) - bl_bytes(v, k, q) - bytes_on(m, q) <= MAX_DATAGRAM * (v.space_count[sp(k)]
                - bl_count(v, k) - m.len()),
{
    let r = a + m + c;
    assert forall|j: int| 0 <= j < m.len() implies {
        &&& v.cc.contains_key(#[trigger] m[j].path)
        &&& m[j].size <= MAX_DATAGRAM
        &&& m[j].epoch <= v.cc[m[j].path].epoch
    } by {
        assert(m[j] == r[a.len() + j]);
        assert(v.cc.contains_key(r[a.len() + j].path));
    }
    assert forall|q: PathId| #[trigger] sb(v, sp(k), q) - bl_bytes(v, k, q) - bytes_on(m, q) <= MAX_DATAGRAM * (
    v.space_count[sp(k)] - bl_count(v, k) - m.len()) by {
        lemma_bytes_on_app(a + m, c, q);
        lemma_bytes_on_app(a, m, q);
        lemma_bytes_on_app(a, c, q);
        let ac = a + c;
        assert forall|j: int| 0 <= j < ac.len() implies (#[trigger] ac[j]).size <= MAX_DATAGRAM by {
            if j < a.len() {
                assert(ac[j] == a[j]);
                assert(r[j] == a[j]);
                assert(v.cc.contains_key(r[j].path));
            } else {
                assert(ac[j] == c[j - a.len()]);
                assert(r[j + m.len()] == c[j - a.len()]);
                assert(v.cc.contains_key(r[j + m.len()].path));
            }
        }
        lemma_bytes_on_le(ac, q);
    }
    assert forall|q: PathId| bl_bytes(v, k, q) + bytes_on(m, q) <= #[trigger] sb(v, sp(k), q) by {
        lemma_bytes_on_app(a + m, c, q);
        lemma_bytes_on_app(a, m, q);
    }
}

/// After the push, the store holds `a + c2` (`c2` counting as `c`: its first record may be marked, D10) and the link
/// holds for `k`; every other space's link is untouched.
pub proof fn lemma_push_link(
    v: SpecRecovery,
    w: SpecRecovery,
    k: PacketKind,
    lost: bool,
    a: Seq<SpecRecord>,
    m: Seq<SpecRecord>,
    c: Seq<SpecRecord>,
    c2: Seq<SpecRecord>,
)
    requires
        rec_inv(v),
        store_link(v, k, a + m + c),
        same_acct(c, c2),
        rec_step_push(v, w, k, lost, m),
    ensures
        store_link(w, k, a + c2),
        forall|k2: PacketKind, r2: Seq<SpecRecord>| sp(k2) != sp(k) && store_link(v, k2, r2) ==> #[trigger] store_link(w, k2, r2),
        forall|t: u64| backlog_by(v, t) && (forall|j: int| 0 <= j < m.len() ==> (#[trigger] m[j]).time <= t) ==> #[trigger] backlog_by(w, t),
{
    let i = sp(k);
    let x = SpecRecBatch { lost, space: i as nat, gen: v.space_gen[i], records: m, next: 0 };
    assert(w.backlog == v.backlog.push(x));
    assert(left_of(x) =~= m);
    let r = a + m + c;
    assert forall|k2: PacketKind| #[trigger] bl_count(w, k2) == bl_count(v, k2) + if sp(k2) == i {
        m.len()
    } else {
        0
    } by {
        lemma_sums_push(v.backlog, x, v.space_gen, sp(k2) as nat, 0);
    }
    assert forall|k2: PacketKind, q: PathId| #[trigger] bl_bytes(w, k2, q) == bl_bytes(v, k2, q) + if sp(k2) == i {
        bytes_on(m, q)
    } else {
        0
    } by {
        lemma_sums_push(v.backlog, x, v.space_gen, sp(k2) as nat, q);
    }
    assert(w.space_bytes == v.space_bytes && w.space_count == v.space_count && w.cc == v.cc);
    assert forall|q: PathId| #[trigger] sb(w, i, q) == bytes_on(a + c2, q) + bl_bytes(w, k, q) by {
        assert(sb(v, sp(k), q) == bytes_on(r, q) + bl_bytes(v, k, q));
        assert(sb(w, i, q) == sb(v, i, q));
        lemma_bytes_on_app(a + m, c, q);
        lemma_bytes_on_app(a, m, q);
        lemma_bytes_on_app(a, c2, q);
        lemma_bytes_on_same(c, c2, q);
    }
    let r2 = a + c2;
    assert forall|j: int| 0 <= j < r2.len() implies {
        &&& w.cc.contains_key(#[trigger] r2[j].path)
        &&& r2[j].size <= MAX_DATAGRAM
        &&& r2[j].epoch <= w.cc[r2[j].path].epoch
    } by {
        if j < a.len() {
            assert(r2[j] == r[j]);
            assert(v.cc.contains_key(r[j].path));
        } else {
            assert(r2[j] == c2[j - a.len()]);
            assert(r[j + m.len()] == c[j - a.len()]);
            assert(v.cc.contains_key(r[j + m.len()].path));
        }
    }
    assert forall|k2: PacketKind, r3: Seq<SpecRecord>| sp(k2) != sp(k) && store_link(v, k2, r3) implies #[trigger] store_link(w, k2, r3) by {
        assert forall|q: PathId| #[trigger] sb(w, sp(k2), q) == bytes_on(r3, q) + bl_bytes(w, k2, q) by {
            assert(sb(v, sp(k2), q) == bytes_on(r3, q) + bl_bytes(v, k2, q));
        }
        assert forall|j: int| 0 <= j < r3.len() implies {
            &&& w.cc.contains_key(#[trigger] r3[j].path)
            &&& r3[j].size <= MAX_DATAGRAM
            &&& r3[j].epoch <= w.cc[r3[j].path].epoch
        } by {
            assert(v.cc.contains_key(r3[j].path));
        }
    }
    assert forall|t: u64| backlog_by(v, t) && (forall|j: int| 0 <= j < m.len() ==> (#[trigger] m[j]).time <= t)
        implies #[trigger] backlog_by(w, t) by {
        assert forall|i2: int, j: int| 0 <= i2 < w.backlog.len() && 0 <= j < w.backlog[i2].records.len()
            implies (#[trigger] w.backlog[i2].records[j]).time <= t by {
            if i2 < v.backlog.len() {
                assert(w.backlog[i2] == v.backlog[i2]);
            }
        }
    }
}

/// `on_discard`'s count requires, met by the space's link (its store is `r`).
pub proof fn lemma_discard_req(v: SpecRecovery, k: PacketKind, r: Seq<SpecRecord>)
    requires
        store_link(v, k, r),
    ensures
        r.len() + bl_count(v, k) <= v.space_count[sp(k)],
{
}

/// After the discard of `k`, every other space's link is untouched.
pub proof fn lemma_discard_link(v: SpecRecovery, w: SpecRecovery, k: PacketKind, nodes: nat)
    requires
        rec_inv(v),
        v.space_gen[sp(k)] < u32::MAX,
        rec_step_discard(v, w, k, nodes),
    ensures
        forall|k2: PacketKind, r2: Seq<SpecRecord>| sp(k2) != sp(k) && store_link(v, k2, r2) ==> #[trigger] store_link(w, k2, r2),
        forall|t: u64| backlog_by(v, t) ==> #[trigger] backlog_by(w, t),
{
    let i = sp(k);
    assert forall|j: int| 0 <= j < v.backlog.len() implies (#[trigger] v.backlog[j]).space < v.space_gen.len()
        && v.backlog[j].gen <= v.space_gen[v.backlog[j].space as int] by {}
    assert forall|k2: PacketKind, r2: Seq<SpecRecord>| sp(k2) != sp(k) && store_link(v, k2, r2) implies #[trigger] store_link(w, k2, r2) by {
        lemma_sums_discard(v.backlog, v.space_gen, i, sp(k2) as nat, 0);
        assert(w.space_bytes[sp(k2)] == v.space_bytes[sp(k2)]);
        assert(w.space_count[sp(k2)] == v.space_count[sp(k2)]);
        assert(w.space_gen == v.space_gen.update(i, (v.space_gen[i] + 1) as u32));
        assert forall|q: PathId| #[trigger] sb(w, sp(k2), q) == bytes_on(r2, q) + bl_bytes(w, k2, q) by {
            lemma_sums_discard(v.backlog, v.space_gen, i, sp(k2) as nat, q);
            assert(sb(v, sp(k2), q) == bytes_on(r2, q) + bl_bytes(v, k2, q));
        }
        assert forall|j: int| 0 <= j < r2.len() implies {
            &&& w.cc.contains_key(#[trigger] r2[j].path)
            &&& r2[j].size <= MAX_DATAGRAM
            &&& r2[j].epoch <= w.cc[r2[j].path].epoch
        } by {
            assert(v.cc.contains_key(r2[j].path));
        }
    }
}

/// The bytes on `q` of `r` with its last record replaced by `p`.
pub proof fn lemma_bytes_on_last(r: Seq<SpecRecord>, p: SpecRecord, q: PathId)
    requires
        r.len() > 0,
    ensures
        bytes_on(r.update(r.len() - 1, p), q) + (if r.last().path == q { r.last().size as nat } else { 0 })
            == bytes_on(r, q) + (if p.path == q { p.size as nat } else { 0 }),
{
    let a = r.drop_last();
    assert(r =~= a + seq![r.last()]);
    assert(r.update(r.len() - 1, p) =~= a + seq![p]);
    lemma_bytes_on_app(a, seq![r.last()], q);
    lemma_bytes_on_app(a, seq![p], q);
    assert(seq![p].skip(1) =~= Seq::<SpecRecord>::empty());
    assert(seq![r.last()].skip(1) =~= Seq::<SpecRecord>::empty());
    assert(bytes_on(Seq::<SpecRecord>::empty(), q) == 0);
}

/// bind-sent-size (P6F2-R1): space `k`'s records `r`, the last grown by `x` to `p` and still within `MAX_DATAGRAM`, meet
/// `pad_ok` on its path.
pub proof fn lemma_pad_ok(v: SpecRecovery, k: PacketKind, x: u64, r: Seq<SpecRecord>, p: SpecRecord)
    requires
        store_link(v, k, r),
        v.space_gen[sp(k)] == 0,
        r.len() > 0,
        p == (SpecRecord { size: (r.last().size + x) as u64, ..r.last() }),
        r.last().size + x <= MAX_DATAGRAM,
    ensures
        pad_ok(v, k, r.last().path, x),
{
    let q = r.last().path;
    let r2 = r.update(r.len() - 1, p);
    lemma_bytes_on_last(r, p, q);
    assert forall|j: int| 0 <= j < r2.len() implies (#[trigger] r2[j]).size <= MAX_DATAGRAM by {
        if j < r.len() - 1 {
            assert(r2[j] == r[j]);
            assert(v.cc.contains_key(r[j].path));
        }
    }
    lemma_bytes_on_le(r2, q);
    assert(v.cc.contains_key(r[r.len() - 1].path));
}

/// bind-sent-size (P6F2-R1): `on_padded` of `x` on space `k`'s last record `r.last()`, now `p`: the link holds with the
/// grown record; every other space's link and the backlog are untouched.
pub proof fn lemma_padded_link(v: SpecRecovery, w: SpecRecovery, k: PacketKind, x: u64, r: Seq<SpecRecord>, p: SpecRecord)
    requires
        store_link(v, k, r),
        r.len() > 0,
        p == (SpecRecord { size: (r.last().size + x) as u64, ..r.last() }),
        r.last().size + x <= MAX_DATAGRAM,
        sb(v, sp(k), r.last().path) + x <= u64::MAX,
        v.space_bytes.len() == 3,
        rec_step_padded(v, w, k, r.last().path, x),
    ensures
        store_link(w, k, r.update(r.len() - 1, p)),
        forall|k2: PacketKind, r2: Seq<SpecRecord>| sp(k2) != sp(k) && store_link(v, k2, r2) ==> #[trigger] store_link(w, k2, r2),
        forall|t: u64| backlog_by(v, t) ==> #[trigger] backlog_by(w, t),
{
    let i = sp(k);
    let q = r.last().path;
    let r2 = r.update(r.len() - 1, p);
    assert(w.backlog == v.backlog && w.space_gen == v.space_gen && w.space_count == v.space_count);
    assert forall|k2: PacketKind| #[trigger] bl_count(w, k2) == bl_count(v, k2) by {}
    assert forall|k2: PacketKind, q2: PathId| #[trigger] bl_bytes(w, k2, q2) == bl_bytes(v, k2, q2) by {}
    assert(w.cc.dom() =~= v.cc.dom());
    assert forall|q2: PathId| #[trigger] sb(w, i, q2) == bytes_on(r2, q2) + bl_bytes(w, k, q2) by {
        lemma_bytes_on_last(r, p, q2);
        assert(sb(v, sp(k), q2) == bytes_on(r, q2) + bl_bytes(v, k, q2));
        assert(w.space_bytes[i] == v.space_bytes[i].insert(q, (sb(v, i, q) + x) as u64));
    }
    assert forall|j: int| 0 <= j < r2.len() implies {
        &&& w.cc.contains_key(#[trigger] r2[j].path)
        &&& r2[j].size <= MAX_DATAGRAM
        &&& r2[j].epoch <= w.cc[r2[j].path].epoch
    } by {
        assert(v.cc.contains_key(r[j].path));
    }
    assert forall|k2: PacketKind, r3: Seq<SpecRecord>| sp(k2) != sp(k) && store_link(v, k2, r3) implies #[trigger] store_link(w, k2, r3) by {
        assert(w.space_bytes[sp(k2)] == v.space_bytes[sp(k2)]);
        assert forall|q2: PathId| #[trigger] sb(w, sp(k2), q2) == bytes_on(r3, q2) + bl_bytes(w, k2, q2) by {
            assert(sb(v, sp(k2), q2) == bytes_on(r3, q2) + bl_bytes(v, k2, q2));
        }
        assert forall|j: int| 0 <= j < r3.len() implies {
            &&& w.cc.contains_key(#[trigger] r3[j].path)
            &&& r3[j].size <= MAX_DATAGRAM
            &&& r3[j].epoch <= w.cc[r3[j].path].epoch
        } by {
            assert(v.cc.contains_key(r3[j].path));
        }
    }
}

/// `on_sent` of an in-flight record `p` in space `k` on a known path: the store gains `p` and the link holds; every
/// other space's link is untouched.
pub proof fn lemma_sent_link(
    v: SpecRecovery,
    w: SpecRecovery,
    k: PacketKind,
    pn: u64,
    time: u64,
    q: PathId,
    size: u64,
    probe: bool,
    r: Seq<SpecRecord>,
    p: SpecRecord,
)
    requires
        rec_inv(v),
        store_link(v, k, r),
        v.cc.contains_key(q),
        p.path == q,
        p.size == size,
        size <= MAX_DATAGRAM,
        p.epoch <= v.cc[q].epoch,
        sb(v, sp(k), q) + size <= u64::MAX,
        rec_step_sent(v, w, k, pn, time, q, size, true, probe),
    ensures
        store_link(w, k, r.push(p)),
        forall|k2: PacketKind, r2: Seq<SpecRecord>| sp(k2) != sp(k) && store_link(v, k2, r2) ==> #[trigger] store_link(w, k2, r2),
        forall|t: u64| backlog_by(v, t) ==> #[trigger] backlog_by(w, t),
{
    let i = sp(k);
    assert(w.backlog == v.backlog && w.space_gen == v.space_gen);
    assert forall|k2: PacketKind| #[trigger] bl_count(w, k2) == bl_count(v, k2) by {}
    assert forall|k2: PacketKind, q2: PathId| #[trigger] bl_bytes(w, k2, q2) == bl_bytes(v, k2, q2) by {}
    assert(w.cc.dom() =~= v.cc.dom());
    assert forall|q2: PathId| #[trigger] sb(w, i, q2) == bytes_on(r.push(p), q2) + bl_bytes(w, k, q2) by {
        lemma_bytes_on_app(r, seq![p], q2);
        assert(r.push(p) =~= r + seq![p]);
        assert(seq![p].skip(1) =~= Seq::<SpecRecord>::empty());
        assert(bytes_on(Seq::<SpecRecord>::empty(), q2) == 0);
        assert(bytes_on(seq![p], q2) == if p.path == q2 { size as nat } else { 0 });
        assert(sb(v, sp(k), q2) == bytes_on(r, q2) + bl_bytes(v, k, q2));
        assert(w.space_bytes[i] == v.space_bytes[i].insert(q, (sb(v, i, q) + size) as u64));
    }
    let r2 = r.push(p);
    assert forall|j: int| 0 <= j < r2.len() implies {
        &&& w.cc.contains_key(#[trigger] r2[j].path)
        &&& r2[j].size <= MAX_DATAGRAM
        &&& r2[j].epoch <= w.cc[r2[j].path].epoch
    } by {
        if j < r.len() {
            assert(r2[j] == r[j]);
            assert(v.cc.contains_key(r[j].path));
        }
    }
    assert forall|k2: PacketKind, r3: Seq<SpecRecord>| sp(k2) != sp(k) && store_link(v, k2, r3) implies #[trigger] store_link(w, k2, r3) by {
        assert(w.space_bytes[sp(k2)] == v.space_bytes[sp(k2)]);
        assert(w.space_count[sp(k2)] == v.space_count[sp(k2)]);
        assert forall|q2: PathId| #[trigger] sb(w, sp(k2), q2) == bytes_on(r3, q2) + bl_bytes(w, k2, q2) by {
            assert(sb(v, sp(k2), q2) == bytes_on(r3, q2) + bl_bytes(v, k2, q2));
        }
        assert forall|j: int| 0 <= j < r3.len() implies {
            &&& w.cc.contains_key(#[trigger] r3[j].path)
            &&& r3[j].size <= MAX_DATAGRAM
            &&& r3[j].epoch <= w.cc[r3[j].path].epoch
        } by {
            assert(v.cc.contains_key(r3[j].path));
        }
    }
}

/// `on_ack_sample`'s R4 requires, met when every backlog record was sent by `t` and the clock reads `now >= t`.
pub proof fn lemma_sample_req(v: SpecRecovery, q: PathId, t: u64, now: u64)
    requires
        backlog_by(v, t),
        t <= now,
    ensures
        sent_by(v.backlog, q, now),
{
    assert forall|i: int, j: int|
        0 <= i < v.backlog.len() && 0 <= j < v.backlog[i].records.len() && (#[trigger] v.backlog[i].records[j]).path == q
        implies v.backlog[i].records[j].time <= now by {}
}

/// The backlog after one `pump_step` in its main case: batch 0's next record taken, the batch dropped once done.
pub open spec fn pump_nb(v: SpecRecovery) -> Seq<SpecRecBatch> {
    let b = v.backlog[0];
    if b.next + 1 >= b.records.len() {
        v.backlog.skip(1)
    } else {
        v.backlog.update(0, SpecRecBatch { next: b.next + 1, ..b })
    }
}

/// One `pump_step`: the store is untouched, and a processed live record of space `k` leaves `space_count[k]`,
/// `space_bytes[k]` and the live backlog together, so every space's link holds.
pub proof fn lemma_pump_link(v: SpecRecovery, w: SpecRecovery, mad: u64, now: u64)
    requires
        rec_inv(v),
        rec_step_pump(v, w, mad, now),
    ensures
        forall|k: PacketKind, r: Seq<SpecRecord>| store_link(v, k, r) ==> #[trigger] store_link(w, k, r),
        forall|t: u64| backlog_by(v, t) ==> #[trigger] backlog_by(w, t),
{
    if v.teardown > 0 || v.backlog.len() == 0 {
        assert forall|k: PacketKind, r: Seq<SpecRecord>| store_link(v, k, r) implies #[trigger] store_link(w, k, r) by {
            lemma_pump_link_idle(v, w, mad, now, k, r);
        }
        return;
    }
    let b = v.backlog[0];
    assert(w.backlog == pump_nb(v));
    assert(w.space_gen == v.space_gen);
    assert(w.cc.dom() =~= v.cc.dom());
    assert forall|q: PathId| #[trigger] w.cc.contains_key(q) implies w.cc[q].epoch == v.cc[q].epoch by {}
    assert forall|k: PacketKind, r: Seq<SpecRecord>| store_link(v, k, r) implies #[trigger] store_link(w, k, r) by {
        lemma_pump_link_store(v, w, mad, now, k, r);
    }
    assert forall|t: u64| backlog_by(v, t) implies #[trigger] backlog_by(w, t) by {
        lemma_pump_link_by(v, w, t);
    }
}

/// `lemma_pump_link` with no record processed (a teardown slot, or no backlog): no count, sum or epoch moves.
#[verifier::spinoff_prover]
proof fn lemma_pump_link_idle(v: SpecRecovery, w: SpecRecovery, mad: u64, now: u64, k: PacketKind, r: Seq<SpecRecord>)
    requires
        rec_inv(v),
        rec_step_pump(v, w, mad, now),
        v.teardown > 0 || v.backlog.len() == 0,
        store_link(v, k, r),
    ensures
        store_link(w, k, r),
{
    assert forall|q: PathId| #[trigger] sb(w, sp(k), q) == bytes_on(r, q) + bl_bytes(w, k, q) by {
        assert(sb(v, sp(k), q) == bytes_on(r, q) + bl_bytes(v, k, q));
    }
    assert forall|j: int| 0 <= j < r.len() implies {
        &&& w.cc.contains_key(#[trigger] r[j].path)
        &&& r[j].size <= MAX_DATAGRAM
        &&& r[j].epoch <= w.cc[r[j].path].epoch
    } by {
        assert(v.cc.contains_key(r[j].path));
    }
}

/// `lemma_pump_link`'s store half for one space and store (split for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_pump_link_store(v: SpecRecovery, w: SpecRecovery, mad: u64, now: u64, k: PacketKind, r: Seq<SpecRecord>)
    requires
        rec_inv(v),
        rec_step_pump(v, w, mad, now),
        !(v.teardown > 0 || v.backlog.len() == 0),
        w.backlog == pump_nb(v),
        w.space_gen == v.space_gen,
        w.cc.dom() == v.cc.dom(),
        forall|q: PathId| #[trigger] w.cc.contains_key(q) ==> w.cc[q].epoch == v.cc[q].epoch,
        store_link(v, k, r),
    ensures
        store_link(w, k, r),
{
    let b = v.backlog[0];
    let rec = b.records[b.next as int];
    let i = b.space as int;
    let live = b.gen == v.space_gen[i];
    let b2 = SpecRecBatch { next: b.next + 1, ..b };
    let nb = pump_nb(v);
    assert(v.cc.contains_key(rec.path));
    let i2 = sp(k);
    let hit = live && i2 == i;
    lemma_pump_sums(v, b2, nb, i2 as nat, 0);
    assert(bl_live(b, v.space_gen, i2 as nat) == hit);
    assert(w.space_count[i2] == if hit { v.space_count[i2] - 1 } else { v.space_count[i2] as int });
    assert forall|q: PathId| #[trigger] sb(w, i2, q) == bytes_on(r, q) + bl_bytes(w, k, q) by {
        lemma_pump_sums(v, b2, nb, i2 as nat, q);
        assert(sb(v, i2, q) == bytes_on(r, q) + bl_bytes(v, k, q));
        if hit && q == rec.path {
            assert(w.space_bytes[i2] == v.space_bytes[i2].insert(rec.path, sub0(sb(v, i2, rec.path), rec.size)));
        } else {
            assert(w.space_bytes[i2] == v.space_bytes[i2] || (hit && w.space_bytes[i2] == v.space_bytes[i2].insert(
                rec.path,
                sub0(sb(v, i2, rec.path), rec.size),
            )));
        }
    }
    assert forall|j: int| 0 <= j < r.len() implies {
        &&& w.cc.contains_key(#[trigger] r[j].path)
        &&& r[j].size <= MAX_DATAGRAM
        &&& r[j].epoch <= w.cc[r[j].path].epoch
    } by {
        assert(v.cc.contains_key(r[j].path));
    }
}

/// `lemma_pump_link`'s send-time half: the backlog after is the one before less a record.
#[verifier::spinoff_prover]
proof fn lemma_pump_link_by(v: SpecRecovery, w: SpecRecovery, t: u64)
    requires
        v.backlog.len() > 0,
        w.backlog == pump_nb(v),
        backlog_by(v, t),
    ensures
        backlog_by(w, t),
{
    let b = v.backlog[0];
    assert forall|i3: int, j: int| 0 <= i3 < w.backlog.len() && 0 <= j < w.backlog[i3].records.len()
        implies (#[trigger] w.backlog[i3].records[j]).time <= t by {
        if b.next + 1 >= b.records.len() {
            assert(w.backlog[i3] == v.backlog[i3 + 1]);
        } else if i3 > 0 {
            assert(w.backlog[i3] == v.backlog[i3]);
        } else {
            assert(w.backlog[0].records == v.backlog[0].records);
        }
    }
}

} // verus!

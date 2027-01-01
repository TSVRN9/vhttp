//! QC-6a (ruling T24C-R1): the budgeted chain's recovery, `state::Recovery` with the three per-space sent stores
//! (wt-6 D1, D6, D10, D11, D18), held together by `rec_link`'s tie: every live space's records are in its store or in
//! the backlog's live batches, and `space_count`/`space_bytes` count exactly those. Each op here keeps that tie and
//! costs a constant number of tree operations (wt-6 D14): an ACK range, the loss prefix and a discard each move a whole
//! subtree in O(log n), and the per-record and per-frame work goes to `pump_step` (D18), so no op here has a term per
//! record in flight (rule 7).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::state::Recovery;
use crate::api::cost::*;
use crate::api::recovery::*;
use crate::api::recovery_inv::*;
use crate::api_spec::conn_api::*;
use crate::api::ld_timer::LdEnv;
#[cfg(verus_keep_ghost)]
use crate::api::ld_timer::*;
use crate::api_spec::ld_run::*;
use crate::datagram::{PathId, MAX_DATAGRAM};
use crate::payload::PacketKind;
use crate::rec_link::*;
use crate::sent::{RecFrame, SentRecord};
use crate::sent_store::*;
use crate::streams::PieceKey;
use vstd::multiset::Multiset;
use byteq::avl::Tree;
#[cfg(verus_keep_ghost)]
use byteq::avl::node_bytes;
#[cfg(verus_keep_ghost)]
use byteq::avl::{lemma_seq_node, seq, wf as avl_wf};
use byteq::budget::{tick, Budget};

verus! {

/// Space `k`'s store `s` is tied to the recovery view `v` (`store_link`), and its records were sent by `clock`.
pub open spec fn space_ok(v: SpecRecovery, s: SentStore, k: PacketKind, clock: u64) -> bool {
    &&& s.wf()
    &&& store_link(v, k, recs_view(s.ents()))
    &&& s.t_last_spec() <= clock
}

/// QC6CUT6-R1: the records the recovery holds, counted: the spaces' (their stores' and live batches'), the stale
/// batches' left and the teardown's nodes. `rec_inv` only bounds `records_total` below by it (a `Recovery::discard`
/// may be told fewer nodes); here every discard hands over its store's exact length, so the two are equal, and a full
/// table always has a record to free (`lemma_full_has`).
pub open spec fn rec_cnt(v: SpecRecovery) -> nat {
    v.teardown + stale_left(v) + v.space_count[0] + v.space_count[1] + v.space_count[2]
}

pub open spec fn rec_exact(v: SpecRecovery) -> bool {
    v.records_total == rec_cnt(v)
}

/// A send in flight adds one record to its space and to `records_total`.
pub proof fn lemma_cnt_sent(v: SpecRecovery, w: SpecRecovery, k: PacketKind, pn: u64, time: u64, q: PathId, size: u64, probe: bool)
    requires
        rec_inv(v),
        rec_step_sent(v, w, k, pn, time, q, size, true, probe),
    ensures
        rec_exact(v) ==> rec_exact(w),
{
    assert(w.backlog == v.backlog && w.space_gen == v.space_gen && w.teardown == v.teardown);
    assert(w.space_count == v.space_count.update(sp(k), v.space_count[sp(k)] + 1));
    match k {
        PacketKind::Initial => {},
        PacketKind::Handshake => {},
        PacketKind::OneRtt => {},
    }
}

/// A batch pushed (an ACK's or a loss's records): they stay counted, in a live batch.
pub proof fn lemma_cnt_push(v: SpecRecovery, w: SpecRecovery, k: PacketKind, lost: bool, recs: Seq<SpecRecord>, mad: u64)
    requires
        rec_inv(v),
        rec_step_push(v, w, k, lost, recs, mad),
    ensures
        rec_cnt(w) == rec_cnt(v),
        w.records_total == v.records_total,
{
    let x = SpecRecBatch { lost, space: sp(k) as nat, gen: v.space_gen[sp(k)], records: recs, next: 0, floor: lot_floor(v, k, recs), est: v.rtt, mad };
    lemma_sums_push(v.backlog, x, v.space_gen, sp(k) as nat, 0);
    assert(w.backlog == v.backlog.push(x));
}

/// A discard handing over its store's exact length (`nodes`): the space's count goes, its store's records become
/// teardown nodes and its live batches' records stale ones.
pub proof fn lemma_cnt_discard(v: SpecRecovery, w: SpecRecovery, k: PacketKind, nodes: nat)
    requires
        rec_inv(v),
        v.space_gen[sp(k)] == 0,
        rec_step_discard(v, w, k, nodes),
        nodes + bl_count(v, k) == v.space_count[sp(k)],
    ensures
        rec_cnt(w) == rec_cnt(v),
        w.records_total == v.records_total,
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
    match k {
        PacketKind::Initial => {},
        PacketKind::Handshake => {},
        PacketKind::OneRtt => {},
    }
}

/// One pump step with work frees exactly one record: a teardown node, a stale record, or a live one processed.
pub proof fn lemma_cnt_pump(v: SpecRecovery, w: SpecRecovery, mad: u64, now: u64)
    requires
        rec_inv(v),
        rec_acct(v),
        rec_step_pump(v, w, mad, now),
        rec_has_backlog(v),
    ensures
        rec_cnt(w) + 1 == rec_cnt(v),
        w.records_total + 1 == v.records_total,
{
    if v.teardown > 0 {
        assert(w.backlog == v.backlog);
        assert(w.space_gen == v.space_gen);
        assert(w.space_count == v.space_count);
        assert(v.records_total >= 1);
    } else {
        let b = v.backlog[0];
        let gens = v.space_gen;
        let live = b.gen == gens[b.space as int];
        let b2 = SpecRecBatch { next: b.next + 1, ..b };
        assert(b.space < 3 && b.next < b.records.len());
        lemma_left_step(b, 0);
        lemma_sums_front(v.backlog, b2, gens, b.space, 0);
        assert(w.space_gen == gens);
        assert(w.teardown == v.teardown);
        if b.next + 1 >= b.records.len() {
            assert(w.backlog == v.backlog.skip(1));
            assert(left_of(b).len() == 1);
        } else {
            assert(w.backlog == v.backlog.update(0, b2));
        }
        if live {
            lemma_sums_front(v.backlog, b, gens, b.space, 0);
            let k = kind_of(b.space as int);
            assert(sp(k) == b.space as int);
            assert(bl_count(v, k) == bl_count_s(v.backlog, gens, b.space));
            assert(bl_count(v, k) <= v.space_count[b.space as int]);
            assert(v.space_count[b.space as int] > 0);
            assert(w.space_count == v.space_count.update(b.space as int, (v.space_count[b.space as int] - 1) as nat));
            assert(v.records_total >= v.space_count[b.space as int]);
        } else {
            lemma_front_stale(v);
            assert(w.space_count == v.space_count);
        }
    }
}

/// A full table with nothing for the pump holds a record in some store (the exact count, with no batch and no
/// teardown node, is the stores' records).
pub proof fn lemma_full_has(v: SpecRecovery, ri: Seq<SpecRecord>, rh: Seq<SpecRecord>, ro: Seq<SpecRecord>)
    requires
        rec_inv(v),
        rec_exact(v),
        v.records_total > 0,
        !rec_has_backlog(v),
        store_link(v, PacketKind::Initial, ri),
        store_link(v, PacketKind::Handshake, rh),
        store_link(v, PacketKind::OneRtt, ro),
    ensures
        ri.len() > 0 || rh.len() > 0 || ro.len() > 0,
{
    assert(v.backlog =~= Seq::<SpecRecBatch>::empty());
    assert(stale_left(v) == 0);
    assert(bl_count(v, PacketKind::Initial) == 0);
    assert(bl_count(v, PacketKind::Handshake) == 0);
    assert(bl_count(v, PacketKind::OneRtt) == 0);
}

/// QC6CUT6-R7: every path slot of `w` is one of `v`'s, in the same epoch: what every step but `add_path` and
/// `validated` keeps (RFC 9000 §9.4's reset is the only one that starts a new epoch).
pub open spec fn epochs_kept(v: SpecRecovery, w: SpecRecovery) -> bool {
    forall|q: PathId| #[trigger] w.cc.contains_key(q) ==> v.cc.contains_key(q) && w.cc[q].epoch == v.cc[q].epoch
}

/// `rec_step_pump` keeps every slot's epoch: `pump_account` and `pc_apply` edit a slot with `..c`.
pub proof fn lemma_pump_epochs(v: SpecRecovery, w: SpecRecovery, mad: u64, now: u64)
    requires
        rec_step_pump(v, w, mad, now),
        w.cc.dom() == v.cc.dom(),
    ensures
        epochs_kept(v, w),
{
    if v.teardown == 0 && v.backlog.len() > 0 {
        let b = v.backlog[0];
        let r = b.records[b.next as int];
        let live = b.gen == v.space_gen[b.space as int];
        let mid = pump_mid(v, b, r, now);
        assert(w.cc.dom() == mid.cc.dom());
        if live || b.lost {
            assert(mid.cc.dom() == v.cc.dom().insert(r.path));
            assert(v.cc.dom().contains(r.path));
        }
        assert(epochs_kept(v, mid));
        if b.lost && pc_due(v, b) {
            let done = SpecRecovery { backlog: w.backlog, ..mid };
            assert(epochs_kept(v, done));
            assert(epochs_kept(done, pc_apply(done, b)));
        }
    }
}

/// The fields of the view `store_link` and `backlog_by` read are those of `v`, and the slots only gained: what an op
/// that touches neither the counters nor the backlog keeps.
pub open spec fn acct_kept(v: SpecRecovery, w: SpecRecovery) -> bool {
    &&& w.space_count == v.space_count
    &&& w.space_bytes == v.space_bytes
    &&& w.space_gen == v.space_gen
    &&& w.backlog == v.backlog
    &&& w.records_total == v.records_total
    &&& w.teardown == v.teardown
    &&& forall|q: PathId| #[trigger] v.cc.contains_key(q) ==> w.cc.contains_key(q) && v.cc[q].epoch <= w.cc[q].epoch
}

pub proof fn lemma_acct_kept(v: SpecRecovery, w: SpecRecovery, k: PacketKind, r: Seq<SpecRecord>, t: u64)
    requires
        acct_kept(v, w),
    ensures
        store_link(v, k, r) ==> store_link(w, k, r),
        backlog_by(v, t) ==> backlog_by(w, t),
        rec_exact(v) ==> rec_exact(w),
{
    if store_link(v, k, r) {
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
}

/// The tie carries over records that count alike (a D10 mark changes no count).
pub proof fn lemma_link_same(v: SpecRecovery, k: PacketKind, r: Seq<SpecRecord>, r2: Seq<SpecRecord>)
    requires
        store_link(v, k, r),
        same_acct(r, r2),
    ensures
        store_link(v, k, r2),
{
    assert forall|q: PathId| #[trigger] sb(v, sp(k), q) == bytes_on(r2, q) + bl_bytes(v, k, q) by {
        lemma_bytes_on_same(r, r2, q);
    }
    assert forall|j: int| 0 <= j < r2.len() implies {
        &&& v.cc.contains_key(#[trigger] r2[j].path)
        &&& r2[j].size <= MAX_DATAGRAM
        &&& r2[j].epoch <= v.cc[r2[j].path].epoch
    } by {
        assert(v.cc.contains_key(r[j].path));
    }
}

pub proof fn lemma_backlog_by_mono(v: SpecRecovery, t: u64, t2: u64)
    requires
        backlog_by(v, t),
        t <= t2,
    ensures
        backlog_by(v, t2),
{
}

/// `recs_view` distributes over concatenation and push.
pub proof fn lemma_recs_view_app(a: Seq<(u64, SentRecord)>, b: Seq<(u64, SentRecord)>)
    ensures
        recs_view(a + b) == recs_view(a) + recs_view(b),
{
    assert(recs_view(a + b) =~= recs_view(a) + recs_view(b));
}

/// Every record matches its own view (what `push_batch` requires of a batch).
pub proof fn lemma_recs_match(s: Seq<(u64, SentRecord)>)
    ensures
        recs_view(s).len() == s.len(),
        forall|i: int| 0 <= i < s.len() ==> rec_matches(#[trigger] s[i].1, recs_view(s)[i]),
{
}

/// A store's records were all sent by its last send time.
pub proof fn lemma_times_by(s: SentStore, t: u64)
    requires
        s.wf(),
        s.t_last_spec() <= t,
    ensures
        forall|j: int| 0 <= j < recs_view(s.ents()).len() ==> (#[trigger] recs_view(s.ents())[j]).time <= t,
{
    s.lemma_wf();
    assert forall|j: int| 0 <= j < recs_view(s.ents()).len() implies (#[trigger] recs_view(s.ents())[j]).time <= t by {
        assert(ent_ok(s.ents()[j], s.next_pn_spec(), s.t_last_spec()));
    }
}

/// The records in space `k`'s store are within `records_total`, so one more fits the store's cap.
pub proof fn lemma_store_room(v: SpecRecovery, k: PacketKind, s: SentStore)
    requires
        rec_inv(v),
        store_link(v, k, recs_view(s.ents())),
    ensures
        s.ents().len() <= v.records_total,
{
    assert(recs_view(s.ents()).len() == s.ents().len());
    match k {
        PacketKind::Initial => {},
        PacketKind::Handshake => {},
        PacketKind::OneRtt => {},
    }
}

/// A record's view has the number it is stored under.
pub proof fn lemma_view_pns(s: SentStore)
    requires
        s.wf(),
    ensures
        recs_view(s.ents()).len() == s.ents().len(),
        forall|i: int| 0 <= i < s.ents().len() ==> (#[trigger] recs_view(s.ents())[i]).pn == s.ents()[i].0,
        forall|i: int| 0 <= i < s.ents().len() ==> (#[trigger] recs_view(s.ents())[i]) == rec_view(s.ents()[i].1),
{
    s.lemma_wf();
    assert forall|i: int| 0 <= i < s.ents().len() implies (#[trigger] recs_view(s.ents())[i]).pn == s.ents()[i].0 by {
        assert(ent_ok(s.ents()[i], s.next_pn_spec(), s.t_last_spec()));
    }
}

/// A range's cut of the store is the run's (`acked_step`).
proof fn lemma_view_range(s: SentStore, lo: u64, hi: u64, i: int, j: int)
    requires
        s.wf(),
        range_cut(s.ents(), lo, hi, i, j),
    ensures
        in_range(recs_view(s.ents()), lo, hi, i, j),
        recs_view(s.ents().subrange(i, j)) == recs_view(s.ents()).subrange(i, j),
        recs_view(s.ents().subrange(0, i) + mark_first(s.ents().subrange(j, s.ents().len() as int))) == recs_view(s.ents()).subrange(0, i)
            + first_after_acked(recs_view(s.ents()).subrange(j, s.ents().len() as int)),
{
    lemma_view_pns(s);
    let (e, v) = (s.ents(), recs_view(s.ents()));
    assert forall|x: int| 0 <= x < i implies (#[trigger] v[x]).pn < lo by { assert(e[x].0 < lo); }
    assert forall|x: int| i <= x < j implies lo <= (#[trigger] v[x]).pn <= hi by { assert(lo <= e[x].0 <= hi); }
    assert forall|x: int| j <= x < v.len() implies (#[trigger] v[x]).pn > hi by { assert(e[x].0 > hi); }
    assert(recs_view(e.subrange(i, j)) =~= v.subrange(i, j));
    let t = e.subrange(j, e.len() as int);
    lemma_recs_view_app(e.subrange(0, i), mark_first(t));
    assert(recs_view(e.subrange(0, i)) =~= v.subrange(0, i));
    assert(recs_view(t) =~= v.subrange(j, e.len() as int));
    assert(recs_view(mark_first(t)) =~= first_after_acked(recs_view(t)));
}

/// A loss pass's cut of the store is the run's (`lost_step`).
proof fn lemma_view_lost(s: SentStore, la: u64, now: u64, delay: u64, n: int)
    requires
        s.wf(),
        lost_cut(s.ents(), la, now, delay, n),
    ensures
        first_lost(recs_view(s.ents()), la, now, delay, n),
        recs_view(s.ents().take(n)) == recs_view(s.ents()).take(n),
        recs_view(s.ents().skip(n)) == recs_view(s.ents()).skip(n),
{
    lemma_view_pns(s);
    let (e, v) = (s.ents(), recs_view(s.ents()));
    assert forall|x: int| 0 <= x < n implies rfc_lost(#[trigger] v[x], la, now, delay) by { assert(lost_rec(e[x].1, la, now, delay)); }
    assert forall|x: int| n <= x < v.len() implies !rfc_lost(#[trigger] v[x], la, now, delay) by { assert(!lost_rec(e[x].1, la, now, delay)); }
    assert(recs_view(e.take(n)) =~= v.take(n));
    assert(recs_view(e.skip(n)) =~= v.skip(n));
}

/// The marked tail counts as the unmarked one.
pub proof fn lemma_mark_same(c: Seq<(u64, SentRecord)>)
    ensures
        same_acct(recs_view(c), recs_view(mark_first(c))),
{
    if c.len() > 0 {
        assert forall|j: int| 0 <= j < recs_view(c).len() implies {
            &&& (#[trigger] recs_view(c)[j]).path == recs_view(mark_first(c))[j].path
            &&& recs_view(c)[j].size == recs_view(mark_first(c))[j].size
            &&& recs_view(c)[j].epoch == recs_view(mark_first(c))[j].epoch
        } by {
            if j == 0 {
                assert(mark_first(c)[0] == marked(c[0]));
            } else {
                assert(mark_first(c)[j] == c[j]);
            }
        }
    }
}

pub proof fn lemma_same_refl(a: Seq<SpecRecord>)
    ensures
        same_acct(a, a),
{
}

/// D6: space `k`'s loss time: its oldest record's send time plus the time threshold `delay`, when that record is
/// below the largest acknowledged (it is not yet lost, so this is when it would be, RFC 9002 §6.1.2), else none.
pub open spec fn loss_time_of(s: SentStore, delay: u64) -> Option<u64> {
    if s.ents().len() > 0 && s.largest_acked_spec() is Some && s.ents()[0].0 < s.largest_acked_spec()->0 {
        Some(crate::recovery::sat_add(s.ents()[0].1.time, delay))
    } else {
        None
    }
}

// =====================================================================================================================
// The pieces the records hold (D10 (b), D15, D19): what the connection's `pieces_ok` counts beside its old records
// =====================================================================================================================

/// A descriptor's piece: CRYPTO and STREAM descriptors with data have one, keyed by their target, as `piece_of` keys
/// the frame the descriptor was made from (`desc_spec`).
pub open spec fn desc_piece(d: RecFrame) -> Option<PieceKey> {
    match d {
        RecFrame::Crypto { off, len } => if len > 0 {
            Some((None, crate::streams::span(off, len as nat)))
        } else {
            None
        },
        RecFrame::Stream { id, off, len, .. } => if len > 0 {
            Some((Some(id), crate::streams::span(off, len as nat)))
        } else {
            None
        },
        _ => None,
    }
}

pub open spec fn desc_ms(d: RecFrame) -> Multiset<PieceKey> {
    match desc_piece(d) {
        Some(k) => Multiset::singleton(k),
        None => Multiset::empty(),
    }
}

/// The pieces of descriptors `ds`, counted.
#[verifier::opaque]
pub open spec fn desc_pieces(ds: Seq<RecFrame>) -> Multiset<PieceKey>
    decreases ds.len(),
{
    if ds.len() == 0 {
        Multiset::empty()
    } else {
        desc_pieces(ds.drop_last()).add(desc_ms(ds.last()))
    }
}

/// The pieces of records `rs`' descriptors, counted.
#[verifier::opaque]
pub open spec fn recs_pieces(rs: Seq<SpecRecord>) -> Multiset<PieceKey>
    decreases rs.len(),
{
    if rs.len() == 0 {
        Multiset::empty()
    } else {
        recs_pieces(rs.drop_last()).add(desc_pieces(rs.last().frames))
    }
}

/// The pieces of the unprocessed records of space `i`'s live batches.
#[verifier::opaque]
pub open spec fn bl_pieces_s(s: Seq<SpecRecBatch>, gens: Seq<u32>, i: nat) -> Multiset<PieceKey>
    decreases s.len(),
{
    if s.len() == 0 {
        Multiset::empty()
    } else {
        bl_pieces_s(s.drop_last(), gens, i).add(
            if bl_live(s.last(), gens, i) {
                recs_pieces(left_of(s.last()))
            } else {
                Multiset::empty()
            },
        )
    }
}

/// A frame's descriptor keys the piece the frame does (`desc_spec`, `piece_of`): the pieces the stores hold are the
/// pieces of the frames the records were made from.
pub proof fn lemma_desc_piece(f: crate::frame::SpecFrame)
    requires
        crate::rec_frames::frame_fits(f),
    ensures
        crate::rec_frames::desc_spec(f) matches Some(d) ==> desc_piece(d) == crate::streams::piece_of(f),
        crate::rec_frames::desc_spec(f) is None ==> crate::streams::piece_of(f) is None,
{
}

/// A pump step leaves every loss time (`rec_step_pump` moves counters, the backlog and the path slots only).
proof fn lemma_pump_lt(v: SpecRecovery, w: SpecRecovery, mad: u64, now: u64)
    requires
        rec_step_pump(v, w, mad, now),
    ensures
        w.loss_time == v.loss_time,
{
}

/// The pieces of a packet's descriptors are its frames' (`record_frames_b`'s record holds what the packet took).
pub proof fn lemma_descs_pieces(fs: Seq<crate::frame::SpecFrame>)
    requires
        forall|i: int| 0 <= i < fs.len() ==> crate::rec_frames::frame_fits(#[trigger] fs[i]),
    ensures
        desc_pieces(crate::rec_frames::descs(fs)) == crate::streams::frame_pieces(fs),
    decreases fs.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(desc_pieces);
    reveal(crate::streams::frame_pieces);
    if fs.len() > 0 {
        let p = fs.drop_last();
        assert forall|i: int| 0 <= i < p.len() implies crate::rec_frames::frame_fits(#[trigger] p[i]) by {
            assert(p[i] == fs[i]);
        }
        lemma_descs_pieces(p);
        lemma_desc_piece(fs.last());
        let d = crate::rec_frames::descs(p);
        match crate::rec_frames::desc_spec(fs.last()) {
            Some(x) => {
                assert(d.push(x).drop_last() =~= d);
                assert(desc_ms(x) =~= crate::streams::ms_of(crate::streams::piece_of(fs.last())));
            },
            None => {
                assert(crate::streams::ms_of(crate::streams::piece_of(fs.last())) =~= Multiset::<PieceKey>::empty());
                assert(crate::streams::frame_pieces(p).add(Multiset::<PieceKey>::empty()) =~= crate::streams::frame_pieces(p));
            },
        }
    }
}

/// Space `i`'s generation moved past every batch's (`rec_inv`: a batch's is at most its space's): none of its batches
/// is live, and every other space's live batches are those they were.
proof fn lemma_bl_pieces_gen(s: Seq<SpecRecBatch>, gens: Seq<u32>, i: int)
    requires
        0 <= i < gens.len(),
        gens[i] == 0,
        forall|j: int| 0 <= j < s.len() ==> (#[trigger] s[j]).space < gens.len() && s[j].gen <= gens[s[j].space as int],
    ensures
        bl_pieces_s(s, gens.update(i, 1), i as nat) == Multiset::<PieceKey>::empty(),
        forall|i2: nat| i2 != i && i2 < gens.len() ==> #[trigger] bl_pieces_s(s, gens.update(i, 1), i2) == bl_pieces_s(s, gens, i2),
    decreases s.len(),
{
    reveal(bl_pieces_s);
    let g2 = gens.update(i, 1);
    if s.len() > 0 {
        let t = s.drop_last();
        assert forall|j: int| 0 <= j < t.len() implies (#[trigger] t[j]).space < gens.len() && t[j].gen <= gens[t[j].space as int] by {
            assert(t[j] == s[j]);
        }
        lemma_bl_pieces_gen(t, gens, i);
        let b = s.last();
        assert(b == s[s.len() - 1]);
        assert(!bl_live(b, g2, i as nat));
        assert(Multiset::<PieceKey>::empty().add(Multiset::<PieceKey>::empty()) =~= Multiset::<PieceKey>::empty());
        assert forall|i2: nat| i2 != i && i2 < gens.len() implies #[trigger] bl_pieces_s(s, g2, i2) == bl_pieces_s(s, gens, i2) by {
            assert(bl_live(b, g2, i2) == bl_live(b, gens, i2));
            assert(bl_pieces_s(t, g2, i2) == bl_pieces_s(t, gens, i2));
        }
        assert(bl_pieces_s(t, g2, i as nat) == Multiset::<PieceKey>::empty());
    }
}

/// QC6-CUT: `recs_pieces` of one more record, and of two sequences joined.
pub proof fn lemma_recs_pieces_push(x: Seq<SpecRecord>, r: SpecRecord)
    ensures
        recs_pieces(x.push(r)) == recs_pieces(x).add(desc_pieces(r.frames)),
{
    reveal(recs_pieces);
    assert(x.push(r).drop_last() =~= x);
}

pub proof fn lemma_recs_pieces_cat(a: Seq<SpecRecord>, b: Seq<SpecRecord>)
    ensures
        recs_pieces(a + b) == recs_pieces(a).add(recs_pieces(b)),
    decreases b.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    if b.len() == 0 {
        reveal(recs_pieces);
        assert(a + b =~= a);
        assert(recs_pieces(a).add(Multiset::<PieceKey>::empty()) =~= recs_pieces(a));
    } else {
        let t = b.drop_last();
        lemma_recs_pieces_cat(a, t);
        reveal(recs_pieces);
        assert((a + b).drop_last() =~= a + t);
        assert(recs_pieces(a + b) =~= recs_pieces(a + t).add(desc_pieces(b.last().frames)));
        assert(recs_pieces(a).add(recs_pieces(t)).add(desc_pieces(b.last().frames)) =~= recs_pieces(a).add(
            recs_pieces(t).add(desc_pieces(b.last().frames)),
        ));
    }
}

/// Records with the same frames, pairwise, hold the same pieces.
pub proof fn lemma_recs_pieces_frames(a: Seq<SpecRecord>, b: Seq<SpecRecord>)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]).frames == b[i].frames,
    ensures
        recs_pieces(a) == recs_pieces(b),
    decreases a.len(),
{
    reveal(recs_pieces);
    if a.len() > 0 {
        lemma_recs_pieces_frames(a.drop_last(), b.drop_last());
        assert(a.last().frames == b.last().frames);
    }
}

/// The first record's pieces, then the rest's.
pub proof fn lemma_recs_pieces_head(x: Seq<SpecRecord>)
    requires
        x.len() > 0,
    ensures
        recs_pieces(x) == desc_pieces(x[0].frames).add(recs_pieces(x.skip(1))),
    decreases x.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    assert(x =~= seq![x[0]] + x.skip(1));
    lemma_recs_pieces_cat(seq![x[0]], x.skip(1));
    reveal(recs_pieces);
    assert(seq![x[0]].drop_last() =~= Seq::<SpecRecord>::empty());
    assert(recs_pieces(Seq::<SpecRecord>::empty()) =~= Multiset::<PieceKey>::empty());
    assert(seq![x[0]].last() == x[0]);
    assert(recs_pieces(seq![x[0]]) =~= Multiset::<PieceKey>::empty().add(desc_pieces(x[0].frames)));
    assert(Multiset::<PieceKey>::empty().add(desc_pieces(x[0].frames)) =~= desc_pieces(x[0].frames));
}

/// A batch's live, unprocessed pieces, in space `i`.
pub open spec fn bl_contrib(b: SpecRecBatch, gens: Seq<u32>, i: nat) -> Multiset<PieceKey> {
    if bl_live(b, gens, i) {
        recs_pieces(left_of(b))
    } else {
        Multiset::empty()
    }
}

/// One more batch.
pub proof fn lemma_bl_pieces_push(s: Seq<SpecRecBatch>, gens: Seq<u32>, i: nat, b: SpecRecBatch)
    ensures
        bl_pieces_s(s.push(b), gens, i) == bl_pieces_s(s, gens, i).add(bl_contrib(b, gens, i)),
{
    reveal(bl_pieces_s);
    assert(s.push(b).drop_last() =~= s);
}

/// The front batch's contribution, then the rest's.
pub proof fn lemma_bl_pieces_head(s: Seq<SpecRecBatch>, gens: Seq<u32>, i: nat)
    requires
        s.len() > 0,
    ensures
        bl_pieces_s(s, gens, i) == bl_contrib(s[0], gens, i).add(bl_pieces_s(s.skip(1), gens, i)),
    decreases s.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    reveal(bl_pieces_s);
    if s.len() == 1 {
        assert(s.drop_last() =~= Seq::<SpecRecBatch>::empty());
        assert(s.skip(1) =~= Seq::<SpecRecBatch>::empty());
        assert(bl_pieces_s(Seq::<SpecRecBatch>::empty(), gens, i) =~= Multiset::<PieceKey>::empty());
        assert(Multiset::<PieceKey>::empty().add(bl_contrib(s[0], gens, i)) =~= bl_contrib(s[0], gens, i).add(
            Multiset::<PieceKey>::empty(),
        ));
    } else {
        let t = s.drop_last();
        lemma_bl_pieces_head(t, gens, i);
        assert(s.skip(1).drop_last() =~= t.skip(1));
        assert(t[0] == s[0]);
        assert(s.last() == s[s.len() - 1]);
        assert(bl_pieces_s(s, gens, i) =~= bl_pieces_s(t, gens, i).add(bl_contrib(s.last(), gens, i)));
        assert(bl_pieces_s(s.skip(1), gens, i) =~= bl_pieces_s(t.skip(1), gens, i).add(bl_contrib(s.last(), gens, i)));
    }
}

/// One step of the pump on a live front batch: the pieces of the record it processed leave the backlog (a batch left
/// with its last record is dropped, else advanced); a stale one changes none.
pub proof fn lemma_bl_pieces_pump(s: Seq<SpecRecBatch>, gens: Seq<u32>, i: nat, s2: Seq<SpecRecBatch>)
    requires
        s.len() > 0,
        ({
            let b = s[0];
            let r = b.records[b.next as int];
            &&& b.next < b.records.len()
            &&& if b.next + 1 >= b.records.len() {
                s2 == s.skip(1)
            } else {
                s2 == s.update(0, SpecRecBatch { next: b.next + 1, ..b })
            }
        }),
    ensures
        ({
            let b = s[0];
            let r = b.records[b.next as int];
            bl_pieces_s(s, gens, i) == bl_pieces_s(s2, gens, i).add(
                if bl_live(b, gens, i) {
                    desc_pieces(r.frames)
                } else {
                    Multiset::<PieceKey>::empty()
                },
            )
        }),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let b = s[0];
    let r = b.records[b.next as int];
    lemma_bl_pieces_head(s, gens, i);
    let lb = left_of(b);
    lemma_recs_pieces_head(lb);
    assert(lb[0] == r);
    if b.next + 1 >= b.records.len() {
        assert(lb.skip(1) =~= Seq::<SpecRecord>::empty());
        reveal(recs_pieces);
        assert(bl_contrib(b, gens, i) =~= if bl_live(b, gens, i) {
            desc_pieces(r.frames)
        } else {
            Multiset::<PieceKey>::empty()
        });
        assert(bl_pieces_s(s2, gens, i) == bl_pieces_s(s.skip(1), gens, i));
    } else {
        let b2 = SpecRecBatch { next: b.next + 1, ..b };
        lemma_bl_pieces_head(s2, gens, i);
        assert(s2[0] == b2);
        assert(s2.skip(1) =~= s.skip(1));
        assert(left_of(b2) =~= lb.skip(1));
        if bl_live(b, gens, i) {
            assert(bl_live(b2, gens, i));
        }
    }
}

/// A store cut in three at `i <= j`: its records' view is the three parts'.
proof fn lemma_rv_split(s: Seq<(u64, SentRecord)>, i: int, j: int)
    requires
        0 <= i <= j <= s.len(),
    ensures
        recs_view(s) == recs_view(s.subrange(0, i)) + recs_view(s.subrange(i, j)) + recs_view(s.subrange(j, s.len() as int)),
{
    assert(recs_view(s) =~= recs_view(s.subrange(0, i)) + recs_view(s.subrange(i, j)) + recs_view(
        s.subrange(j, s.len() as int),
    ));
}

/// A D10 mark changes no frame, so no piece.
proof fn lemma_rv_mark(s: Seq<(u64, SentRecord)>)
    ensures
        recs_pieces(recs_view(mark_first(s))) == recs_pieces(recs_view(s)),
{
    if s.len() > 0 {
        lemma_recs_pieces_frames(recs_view(mark_first(s)), recs_view(s));
    } else {
        assert(mark_first(s) =~= s);
    }
}

/// `on_ack_range_b`: the records `[i, j)` leave the store for the backlog, the rest stay (the first marked).
proof fn lemma_range_pieces(s: Seq<(u64, SentRecord)>, i: int, j: int)
    requires
        0 <= i <= j <= s.len(),
    ensures
        recs_pieces(recs_view(s)) == recs_pieces(recs_view(s.subrange(0, i) + mark_first(s.subrange(j, s.len() as int))))
            .add(recs_pieces(recs_view(s.subrange(i, j)))),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let a = s.subrange(0, i);
    let b = s.subrange(i, j);
    let c = s.subrange(j, s.len() as int);
    lemma_rv_split(s, i, j);
    lemma_rv_mark(c);
    assert(recs_view(a + mark_first(c)) =~= recs_view(a) + recs_view(mark_first(c)));
    lemma_recs_pieces_cat(recs_view(a), recs_view(mark_first(c)));
    lemma_recs_pieces_cat(recs_view(a) + recs_view(b), recs_view(c));
    lemma_recs_pieces_cat(recs_view(a), recs_view(b));
    assert(recs_pieces(recs_view(s)) =~= recs_pieces(recs_view(a)).add(recs_pieces(recs_view(b))).add(
        recs_pieces(recs_view(c)),
    ));
    assert(recs_pieces(recs_view(a + mark_first(c))) =~= recs_pieces(recs_view(a)).add(recs_pieces(recs_view(c))));
}

/// `on_lost_b`: the first `n` records leave the store for the backlog.
proof fn lemma_lost_pieces(s: Seq<(u64, SentRecord)>, n: int)
    requires
        0 <= n <= s.len(),
    ensures
        recs_pieces(recs_view(s)) == recs_pieces(recs_view(s.skip(n))).add(recs_pieces(recs_view(s.take(n)))),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    assert(recs_view(s) =~= recs_view(s.take(n)) + recs_view(s.skip(n)));
    lemma_recs_pieces_cat(recs_view(s.take(n)), recs_view(s.skip(n)));
}

/// `lemma_lost_pieces` of `n` records taken out from after the first.
proof fn lemma_evicted_pieces(s: Seq<(u64, SentRecord)>, n: int)
    requires
        0 <= n,
        s.len() >= n + 2,
    ensures
        recs_pieces(recs_view(s)) == recs_pieces(recs_view(evict_ents(s, n))).add(recs_pieces(recs_view(s.subrange(1, 1 + n)))),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let (a, m, c) = (recs_view(s.take(1)), recs_view(s.subrange(1, 1 + n)), recs_view(s.skip(1 + n)));
    let c2 = if ents_marked(s, n) { mark_first(s.skip(1 + n)) } else { s.skip(1 + n) };
    assert(recs_view(s) =~= (a + m) + c);
    assert(evict_ents(s, n) =~= s.take(1) + c2);
    lemma_recs_view_app(s.take(1), c2);
    lemma_rv_mark(s.skip(1 + n));
    lemma_recs_pieces_cat(a + m, c);
    lemma_recs_pieces_cat(a, m);
    lemma_recs_pieces_cat(a, recs_view(c2));
    assert(recs_pieces(recs_view(s)) =~= recs_pieces(recs_view(evict_ents(s, n))).add(recs_pieces(recs_view(s.subrange(1, 1 + n)))));
}

/// The store's eviction is the run's (`evicted_step`).
proof fn lemma_view_evicted(s: Seq<(u64, SentRecord)>, n: int)
    requires
        0 <= n,
        s.len() >= n + 2,
    ensures
        recs_view(evict_ents(s, n)) == evict_recs(recs_view(s), n),
        recs_view(s.subrange(1, 1 + n)) == recs_view(s).subrange(1, 1 + n),
{
    reveal(crate::api_spec::ld_run::evict_recs);
    let t = s.skip(1 + n);
    let r = recs_view(s);
    assert(ents_marked(s, n) == lot_marked(r, n)) by {
        if ents_marked(s, n) {
            let x = choose|x: int| 1 <= x < 1 + n && (#[trigger] s[x]).1.acked_before;
            assert(r[x].acked_before);
        }
        if lot_marked(r, n) {
            let x = choose|x: int| 1 <= x < 1 + n && (#[trigger] r[x]).acked_before;
            assert(s[x].1.acked_before);
        }
    }
    lemma_recs_view_app(s.take(1), mark_first(t));
    lemma_recs_view_app(s.take(1), t);
    assert(recs_view(s.take(1)) =~= r.take(1));
    assert(recs_view(t) =~= r.skip(1 + n));
    assert(recs_view(mark_first(t)) =~= first_after_acked(recs_view(t)));
    assert(recs_view(s.subrange(1, 1 + n)) =~= r.subrange(1, 1 + n));
}

/// One pump step: the processed live record's pieces leave its space's, every other space's are as they were.
proof fn lemma_pump_pieces(o: RecSpaces, n: RecSpaces, mad: u64, now: u64)
    requires
        o.wf(),
        rec_step_pump(o.view(), n.view(), mad, now),
        forall|k: PacketKind| #[trigger] n.store(k) == o.store(k),
    ensures
        n.view().space_gen == o.view().space_gen,
        pump_report(o.view()) is None ==> forall|k: PacketKind| #[trigger] n.pieces(k) == o.pieces(k),
        pump_report(o.view()) matches Some((_, r)) ==> {
            let b = o.view().backlog[0];
            &&& forall|k: PacketKind|
                sp(k) == b.space ==> #[trigger] o.pieces(k) == n.pieces(k).add(desc_pieces(r.frames))
            &&& forall|k: PacketKind| sp(k) != b.space ==> #[trigger] n.pieces(k) == o.pieces(k)
        },
{
    broadcast use vstd::multiset::group_multiset_axioms;
    let v = o.view();
    let w = n.view();
    o.lemma_wf();
    if v.teardown > 0 || v.backlog.len() == 0 {
        assert(w.backlog == v.backlog);
        assert(w.space_gen == v.space_gen);
        assert forall|k: PacketKind| #[trigger] n.pieces(k) == o.pieces(k) by {}
    } else {
        let b = v.backlog[0];
        let r = b.records[b.next as int];
        assert(b.next < b.records.len());
        let live = b.gen == v.space_gen[b.space as int];
        assert(w.space_gen == v.space_gen);
        assert(w.backlog == if b.next + 1 >= b.records.len() {
            v.backlog.skip(1)
        } else {
            v.backlog.update(0, SpecRecBatch { next: b.next + 1, ..b })
        });
        assert forall|k: PacketKind| #[trigger] o.pieces(k) == n.pieces(k).add(
            if live && sp(k) == b.space {
                desc_pieces(r.frames)
            } else {
                Multiset::<PieceKey>::empty()
            },
        ) by {
            lemma_bl_pieces_pump(v.backlog, v.space_gen, sp(k) as nat, w.backlog);
            assert(n.store(k) == o.store(k));
            assert(bl_live(b, v.space_gen, sp(k) as nat) == (live && sp(k) == b.space));
        }
        assert forall|k: PacketKind| sp(k) != b.space implies #[trigger] n.pieces(k) == o.pieces(k) by {
            assert(o.pieces(k) == n.pieces(k).add(Multiset::<PieceKey>::empty()));
        }
        if !live {
            assert forall|k: PacketKind| #[trigger] n.pieces(k) == o.pieces(k) by {
                assert(o.pieces(k) == n.pieces(k).add(Multiset::<PieceKey>::empty()));
            }
        }
    }
}

/// `on_sent_b`: the new record's pieces join space `k`'s, no other space's change.
proof fn lemma_sent_pieces(r1: RecSpaces, r0: RecSpaces, k: PacketKind, e: (u64, SentRecord))
    requires
        r1.others_same(r0, k),
        r1.store(k).ents() == r0.store(k).ents().push(e),
        r1.view().backlog == r0.view().backlog,
        r1.view().space_gen == r0.view().space_gen,
    ensures
        r1.pieces(k) == r0.pieces(k).add(desc_pieces(e.1.frames@)),
        forall|k2: PacketKind| sp(k2) != sp(k) ==> #[trigger] r1.pieces(k2) == r0.pieces(k2),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    assert(recs_view(r1.store(k).ents()) =~= recs_view(r0.store(k).ents()).push(rec_view(e.1)));
    lemma_recs_pieces_push(recs_view(r0.store(k).ents()), rec_view(e.1));
    assert(r1.pieces(k) =~= r0.pieces(k).add(desc_pieces(e.1.frames@)));
    assert forall|k2: PacketKind| sp(k2) != sp(k) implies #[trigger] r1.pieces(k2) == r0.pieces(k2) by {
        assert(r1.store(k2) == r0.store(k2));
    }
}

/// `on_ack_range_b`, `on_lost_b`: the records cut from the store (`cut`, with `kept` left in it) join the backlog as a
/// batch, the store's other records' frames as they were: every space's pieces are as they were.
proof fn lemma_cut_pieces(r1: RecSpaces, r0: RecSpaces, k: PacketKind, kept: Seq<SpecRecord>, cut: Seq<SpecRecord>, lost: bool, mad: u64)
    requires
        r1.others_same(r0, k),
        recs_pieces(recs_view(r0.store(k).ents())) == recs_pieces(kept).add(recs_pieces(cut)),
        recs_pieces(recs_view(r1.store(k).ents())) == recs_pieces(kept),
        cut.len() > 0 ==> r1.view().backlog == r0.view().backlog.push(
            SpecRecBatch { lost, space: sp(k) as nat, gen: r0.view().space_gen[sp(k)], records: cut, next: 0, floor: lot_floor(r0.view(), k, cut), est: r0.view().rtt, mad },
        ),
        cut.len() == 0 ==> r1.view().backlog == r0.view().backlog,
        r1.view().space_gen == r0.view().space_gen,
        r0.view().space_gen.len() == 3,
    ensures
        forall|k2: PacketKind| #[trigger] r1.pieces(k2) == r0.pieces(k2),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    assert forall|k2: PacketKind| #[trigger] r1.pieces(k2) == r0.pieces(k2) by {
        if sp(k2) == sp(k) {
            assert(k2 == k);
            if cut.len() > 0 {
                let b = SpecRecBatch { lost, space: sp(k) as nat, gen: r0.view().space_gen[sp(k)], records: cut, next: 0, floor: lot_floor(r0.view(), k, cut), est: r0.view().rtt, mad };
                lemma_bl_pieces_push(r0.view().backlog, r0.view().space_gen, sp(k) as nat, b);
                assert(left_of(b) =~= cut);
                assert(bl_live(b, r0.view().space_gen, sp(k) as nat));
                assert(r1.pieces(k) =~= r0.pieces(k));
            } else {
                assert(recs_pieces(cut) =~= Multiset::<PieceKey>::empty()) by {
                    reveal(recs_pieces);
                }
                assert(r1.pieces(k) =~= r0.pieces(k));
            }
        } else {
            assert(r1.store(k2) == r0.store(k2));
            if cut.len() > 0 {
                let b = SpecRecBatch { lost, space: sp(k) as nat, gen: r0.view().space_gen[sp(k)], records: cut, next: 0, floor: lot_floor(r0.view(), k, cut), est: r0.view().rtt, mad };
                lemma_bl_pieces_push(r0.view().backlog, r0.view().space_gen, sp(k2) as nat, b);
                assert(!bl_live(b, r0.view().space_gen, sp(k2) as nat));
                assert(r1.pieces(k2) =~= r0.pieces(k2));
            }
        }
    }
}

/// A pump step keeps the spaces' generations and the paths' slots (the connection's `wf_pn` ties).
proof fn lemma_pump_dom(v: SpecRecovery, w: SpecRecovery, mad: u64, now: u64)
    requires
        rec_inv(v),
        rec_step_pump(v, w, mad, now),
    ensures
        w.space_gen == v.space_gen,
        w.cc.dom() == v.cc.dom(),
{
    if v.teardown > 0 {
    } else if v.backlog.len() == 0 {
    } else {
        let b = v.backlog[0];
        let r = b.records[b.next as int];
        assert(v.cc.contains_key(r.path));
        let live = b.gen == v.space_gen[b.space as int];
        if live || b.lost {
            let mid = pump_mid(v, b, r, now);
            assert(mid.cc.dom() =~= v.cc.dom());
        }
    }
}

proof fn lemma_desc_pieces_empty()
    ensures
        desc_pieces(Seq::<RecFrame>::empty()) == Multiset::<PieceKey>::empty(),
        recs_pieces(Seq::<SpecRecord>::empty()) == Multiset::<PieceKey>::empty(),
        forall|gens: Seq<u32>, i: nat| bl_pieces_s(Seq::<SpecRecBatch>::empty(), gens, i) == Multiset::<PieceKey>::empty(),
{
    reveal(desc_pieces);
    reveal(recs_pieces);
    reveal(bl_pieces_s);
}

// =====================================================================================================================
// The per-space workers: one store and the recovery state, borrowed apart
// =====================================================================================================================

/// What a worker on space `k` keeps of the other spaces' ties.
pub open spec fn others_kept(v: SpecRecovery, w: SpecRecovery, k: PacketKind) -> bool {
    forall|k2: PacketKind, r2: Seq<SpecRecord>|
        sp(k2) != sp(k) && store_link(v, k2, r2) ==> #[trigger] store_link(w, k2, r2)
}

/// D4, D10: in-flight packet `p` of space `k` sent (a probe when `probe`): it joins the store and the accounting.
fn sent_w(
    rec: &mut Recovery,
    st: &mut SentStore,
    k: PacketKind,
    p: SentRecord,
    probe: bool,
    Ghost(clock): Ghost<u64>,
    Tracked(bud): Tracked<&mut Budget>,
)
    requires
        old(rec).wf_r(),
        space_ok(old(rec).v(), *old(st), k, clock),
        backlog_by(old(rec).v(), clock),
        clock <= p.time,
        p.pn + 1 == old(st).next_pn_spec(),
        forall|i: int| 0 <= i < old(st).ents().len() ==> (#[trigger] old(st).ents()[i]).0 < p.pn,
        p.rec_ok(),
        p.size <= MAX_DATAGRAM,
        old(rec).v().cc.contains_key(p.path),
        p.epoch <= old(rec).v().cc[p.path].epoch,
        old(rec).v().records_total < MAX_RECORDS,
        old(rec).v().space_gen[sp(k)] == 0,
        !probe ==> p.size <= gate_room(old(rec).v(), p.path, cc_gated(p.path_datagram, p.frames@)),
        old(bud).n() >= c_st_sent() + x_rec(0),
    ensures
        final(rec).wf_r(),
        space_ok(final(rec).v(), *final(st), k, p.time),
        backlog_by(final(rec).v(), p.time),
        others_kept(old(rec).v(), final(rec).v(), k),
        rec_step_sent(old(rec).v(), final(rec).v(), k, p.pn, p.time, p.path, p.size, true, probe),
        final(st).ents() == old(st).ents().push((p.pn, SentRecord { acked_before: old(st).mark_next_spec(), ..p })),
        final(st).next_pn_spec() == old(st).next_pn_spec(),
        final(st).issued() == old(st).issued(),
        !final(st).mark_next_spec(),
        final(st).largest_acked_spec() == old(st).largest_acked_spec(),
        old(bud).n() - final(bud).n() <= c_st_sent() + x_rec(0),
        final(bud).asked() <= old(bud).asked() + node_bytes::<SentRecord>(),
{
    let ghost v = rec.v();
    let ghost e0 = st.ents();
    let ghost q2 = SentRecord { acked_before: st.mark_next_spec(), ..p };
    proof {
        rec.lemma_wf_r();
        lemma_store_room(v, k, *st);
        lemma_st_costs();
        assert(sb(v, sp(k), p.path) <= v.cc[p.path].bytes_in_flight);
    }
    let (pn, time, path, size) = (p.pn, p.time, p.path, p.size);
    st.on_sent_b(p, Tracked(bud));
    rec.on_sent(k, pn, time, path, size, true, probe, Tracked(bud));
    proof {
        let w = rec.v();
        assert(recs_view(st.ents()) =~= recs_view(e0).push(rec_view(q2)));
        lemma_sent_link(v, w, k, p.pn, p.time, p.path, p.size, probe, recs_view(e0), rec_view(q2));
        lemma_backlog_by_mono(v, clock, p.time);
    }
}

/// D6, D10: the records ACK range `[lo, hi]` of space `k` acknowledges move from the store to the backlog as one batch
/// in O(log n); the first record above the range is marked.
#[verifier::spinoff_prover]
fn range_w(
    rec: &mut Recovery,
    st: &mut SentStore,
    k: PacketKind,
    lo: u64,
    hi: u64,
    Ghost(clock): Ghost<u64>,
    Tracked(bud): Tracked<&mut Budget>,
) -> (moved: bool)
    requires
        old(rec).wf_r(),
        space_ok(old(rec).v(), *old(st), k, clock),
        backlog_by(old(rec).v(), clock),
        lo <= hi,
        hi < old(st).next_pn_spec(),
        old(bud).n() >= c_st_range() + x_rec(0),
    ensures
        final(rec).wf_r(),
        space_ok(final(rec).v(), *final(st), k, clock),
        backlog_by(final(rec).v(), clock),
        others_kept(old(rec).v(), final(rec).v(), k),
        final(st).next_pn_spec() == old(st).next_pn_spec(),
        final(st).issued() == old(st).issued(),
        final(st).largest_acked_spec() == old(st).largest_acked_spec(),
        exists|i: int, j: int|
            {
                &&& range_cut(old(st).ents(), lo, hi, i, j)
                &&& moved == (i < j)
                &&& final(st).mark_next_spec() == (old(st).mark_next_spec() || j == old(st).ents().len())
                &&& final(st).ents() == old(st).ents().subrange(0, i) + mark_first(
                    old(st).ents().subrange(j, old(st).ents().len() as int),
                )
                &&& if i < j {
                    rec_step_push(old(rec).v(), final(rec).v(), k, false, recs_view(old(st).ents().subrange(i, j)), 0)
                } else {
                    final(rec).v() == old(rec).v()
                }
            },
        old(bud).n() - final(bud).n() <= c_st_range() + x_rec(0),
        final(bud).asked() <= old(bud).asked() + 2 * node_bytes::<SentRecord>(),
{
    hide(mark_first);
    let ghost v = rec.v();
    let ghost e0 = st.ents();
    proof {
        rec.lemma_wf_r();
        lemma_times_by(*st, clock);
    }
    let m = st.take_range_b(lo, hi, Tracked(bud));
    let ghost (i, j) = choose|i: int, j: int|
        {
            &&& #[trigger] range_cut(e0, lo, hi, i, j)
            &&& seq(m) == e0.subrange(i, j)
            &&& st.ents() == e0.subrange(0, i) + mark_first(e0.subrange(j, e0.len() as int))
            &&& st.mark_next_spec() == (old(st).mark_next_spec() || j == e0.len())
        };
    proof {
        st.lemma_wf();
        lemma_range_req(v, k, e0, i, j, clock);
    }
    let moved = m.is_some();
    if moved {
        proof {
            lemma_seq_node(m);
            lemma_recs_match(e0.subrange(i, j));
        }
        rec.push_batch(k, false, m, 0, Ghost(recs_view(e0.subrange(i, j))), Tracked(bud));
    } else {
        proof {
            assert(e0.subrange(i, j) =~= Seq::<(u64, SentRecord)>::empty());
        }
    }
    proof {
        lemma_range_link(v, rec.v(), k, e0, i, j, clock);
    }
    moved
}

/// `range_w`'s cut `[i, j)` of `e0` meets `push_batch`'s requires (when not empty), and its records were sent by
/// `clock`.
proof fn lemma_range_req(v: SpecRecovery, k: PacketKind, e0: Seq<(u64, SentRecord)>, i: int, j: int, clock: u64)
    requires
        rec_inv(v),
        store_link(v, k, recs_view(e0)),
        0 <= i <= j <= e0.len(),
        forall|x: int| 0 <= x < recs_view(e0).len() ==> (#[trigger] recs_view(e0)[x]).time <= clock,
    ensures
        ({
            let m = recs_view(e0.subrange(i, j));
            &&& i < j ==> recs_fit(v, m)
            &&& i < j ==> bl_count(v, k) + m.len() <= v.space_count[sp(k)]
            &&& i < j ==> forall|q: PathId| bl_bytes(v, k, q) + bytes_on(m, q) <= #[trigger] sb(v, sp(k), q)
            &&& i < j ==> forall|q: PathId|
                #[trigger] sb(v, sp(k), q) - bl_bytes(v, k, q) - bytes_on(m, q) <= MAX_DATAGRAM * (v.space_count[sp(k)]
                    - bl_count(v, k) - m.len())
            &&& forall|x: int| 0 <= x < m.len() ==> (#[trigger] m[x]).time <= clock
        }),
{
    let ea = e0.subrange(0, i);
    let em = e0.subrange(i, j);
    let ec = e0.subrange(j, e0.len() as int);
    assert(e0 =~= ea + em + ec);
    lemma_recs_view_app(ea + em, ec);
    lemma_recs_view_app(ea, em);
    if i < j {
        lemma_push_req(v, k, recs_view(ea), recs_view(em), recs_view(ec));
    }
    assert forall|x: int| 0 <= x < recs_view(em).len() implies (#[trigger] recs_view(em)[x]).time <= clock by {
        assert(recs_view(em)[x] == recs_view(e0)[i + x]);
    }
}

/// After `range_w`'s push (or none, for an empty cut), the store `ea + mark_first(ec)` is tied, the other spaces'
/// ties and the clock bound kept.
proof fn lemma_range_link(v: SpecRecovery, w: SpecRecovery, k: PacketKind, e0: Seq<(u64, SentRecord)>, i: int, j: int, clock: u64)
    requires
        rec_inv(v),
        store_link(v, k, recs_view(e0)),
        backlog_by(v, clock),
        0 <= i <= j <= e0.len(),
        forall|x: int| 0 <= x < recs_view(e0.subrange(i, j)).len() ==> (#[trigger] recs_view(e0.subrange(i, j))[x]).time <= clock,
        i < j ==> rec_step_push(v, w, k, false, recs_view(e0.subrange(i, j)), 0),
        i == j ==> w == v,
    ensures
        store_link(w, k, recs_view(e0.subrange(0, i) + mark_first(e0.subrange(j, e0.len() as int)))),
        others_kept(v, w, k),
        backlog_by(w, clock),
{
    let ea = e0.subrange(0, i);
    let em = e0.subrange(i, j);
    let ec = e0.subrange(j, e0.len() as int);
    assert(e0 =~= ea + em + ec);
    lemma_recs_view_app(ea + em, ec);
    lemma_recs_view_app(ea, em);
    lemma_recs_view_app(ea, mark_first(ec));
    lemma_mark_same(ec);
    if i < j {
        lemma_push_link(v, w, k, false, recs_view(ea), recs_view(em), recs_view(ec), recs_view(mark_first(ec)), 0);
    } else {
        assert(em =~= Seq::<(u64, SentRecord)>::empty());
        assert(recs_view(ea) + recs_view(em) =~= recs_view(ea));
        lemma_bytes_on_same_app(recs_view(ea), recs_view(ec), recs_view(mark_first(ec)));
        lemma_link_same(v, k, recs_view(ea) + recs_view(ec), recs_view(ea) + recs_view(mark_first(ec)));
    }
}

/// `same_acct` is kept by a common prefix.
pub proof fn lemma_bytes_on_same_app(a: Seq<SpecRecord>, c: Seq<SpecRecord>, c2: Seq<SpecRecord>)
    requires
        same_acct(c, c2),
    ensures
        same_acct(a + c, a + c2),
{
    assert forall|j: int| 0 <= j < (a + c).len() implies {
        &&& (#[trigger] (a + c)[j]).path == (a + c2)[j].path
        &&& (a + c)[j].size == (a + c2)[j].size
        &&& (a + c)[j].epoch == (a + c2)[j].epoch
    } by {
        if j >= a.len() {
            assert((a + c)[j] == c[j - a.len()]);
            assert((a + c2)[j] == c2[j - a.len()]);
        }
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.1
//# A packet is declared lost if it meets all of the following
//# conditions:
/// D6: the records of space `k` lost at `now` (RFC 9002 §6.1, time threshold `delay`) move from the store to the
/// backlog as one batch in O(log n). They are declared lost, and their frames reported, when `pump_step` reaches them
/// (D18), not here: this call has no term per lost record.
#[verifier::spinoff_prover]
fn lost_w(
    rec: &mut Recovery,
    st: &mut SentStore,
    k: PacketKind,
    now: u64,
    delay: u64,
    mad: u64,
    Ghost(clock): Ghost<u64>,
    Tracked(bud): Tracked<&mut Budget>,
)
    requires
        old(rec).wf_r(),
        space_ok(old(rec).v(), *old(st), k, clock),
        backlog_by(old(rec).v(), clock),
        old(st).largest_acked_spec() is Some,
        old(bud).n() >= c_st_lost() + x_rec(0),
    ensures
        final(rec).wf_r(),
        space_ok(final(rec).v(), *final(st), k, clock),
        backlog_by(final(rec).v(), clock),
        others_kept(old(rec).v(), final(rec).v(), k),
        final(st).next_pn_spec() == old(st).next_pn_spec(),
        final(st).issued() == old(st).issued(),
        final(st).largest_acked_spec() == old(st).largest_acked_spec(),
        final(st).mark_next_spec() == old(st).mark_next_spec(),
        exists|n: int|
            {
                &&& #[trigger] lost_cut(old(st).ents(), old(st).largest_acked_spec()->0, now, delay, n)
                &&& final(st).ents() == old(st).ents().skip(n)
                &&& if n > 0 {
                    rec_step_push(old(rec).v(), final(rec).v(), k, true, recs_view(old(st).ents().take(n)), mad)
                } else {
                    final(rec).v() == old(rec).v()
                }
            },
        old(bud).n() - final(bud).n() <= c_st_lost() + x_rec(0),
        final(bud).asked() <= old(bud).asked() + 2 * node_bytes::<SentRecord>(),
{
    let ghost v = rec.v();
    let ghost e0 = st.ents();
    let ghost la = st.largest_acked_spec()->0;
    proof {
        rec.lemma_wf_r();
        lemma_times_by(*st, clock);
    }
    let lost = st.split_lost_b(now, delay, Tracked(bud));
    let ghost n = choose|n: int|
        {
            &&& #[trigger] lost_cut(e0, la, now, delay, n)
            &&& seq(lost) == e0.take(n)
            &&& st.ents() == e0.skip(n)
        };
    let ghost em = e0.take(n);
    let ghost ec = e0.skip(n);
    proof {
        assert(e0 =~= em + ec);
        assert(Seq::<(u64, SentRecord)>::empty() + em + ec =~= e0);
        lemma_recs_view_app(em, ec);
        assert(recs_view(Seq::<(u64, SentRecord)>::empty()) =~= Seq::<SpecRecord>::empty());
        assert(Seq::<SpecRecord>::empty() + recs_view(em) + recs_view(ec) =~= recs_view(e0));
        assert(Seq::<SpecRecord>::empty() + recs_view(ec) =~= recs_view(ec));
        st.lemma_wf();
    }
    if lost.is_some() {
        proof {
            lemma_seq_node(lost);
            lemma_push_req(v, k, Seq::<SpecRecord>::empty(), recs_view(em), recs_view(ec));
            lemma_recs_match(em);
        }
        rec.push_batch(k, true, lost, mad, Ghost(recs_view(em)), Tracked(bud));
        proof {
            let w = rec.v();
            assert forall|x: int| 0 <= x < recs_view(em).len() implies (#[trigger] recs_view(em)[x]).time <= clock by {
                assert(recs_view(em)[x] == recs_view(e0)[x]);
            }
            lemma_same_refl(recs_view(ec));
            lemma_push_link(v, w, k, true, Seq::<SpecRecord>::empty(), recs_view(em), recs_view(ec), recs_view(ec), mad);
        }
    } else {
        proof {
            assert(em =~= Seq::<(u64, SentRecord)>::empty());
            assert(ec =~= e0);
        }
    }
}

/// QC6CUT6-R2: space `k`'s records in flight after the oldest evicted to the backlog as one lost batch, one or three (a full table
/// frees slots for an owed probe: ngtcp2's bounded table and `reclaim_on_pto`). The oldest stays: the space's loss time is of it
/// (RFC 9002 A.10).
fn evict_w(rec: &mut Recovery, st: &mut SentStore, k: PacketKind, three: bool, mad: u64, Ghost(clock): Ghost<u64>, Tracked(bud): Tracked<&mut Budget>)
    requires
        old(rec).wf_r(),
        space_ok(old(rec).v(), *old(st), k, clock),
        backlog_by(old(rec).v(), clock),
        old(st).ents().len() >= 5,
        old(bud).n() >= c_st_three() + x_rec(0),
    ensures
        final(rec).wf_r(),
        space_ok(final(rec).v(), *final(st), k, clock),
        backlog_by(final(rec).v(), clock),
        others_kept(old(rec).v(), final(rec).v(), k),
        final(st).next_pn_spec() == old(st).next_pn_spec(),
        final(st).issued() == old(st).issued(),
        final(st).largest_acked_spec() == old(st).largest_acked_spec(),
        final(st).mark_next_spec() == old(st).mark_next_spec(),
        final(st).ents() == evict_ents(old(st).ents(), if three { 3int } else { 1int }),
        rec_step_push(old(rec).v(), final(rec).v(), k, true, recs_view(old(st).ents().subrange(1, if three { 4int } else { 2int })), mad),
        old(bud).n() - final(bud).n() <= c_st_three() + x_rec(0),
        final(bud).asked() <= old(bud).asked(),
{
    let ghost v = rec.v();
    let ghost e0 = st.ents();
    proof {
        rec.lemma_wf_r();
        lemma_times_by(*st, clock);
    }
    proof {
        crate::sent_store::lemma_st_costs();
    }
    let ghost n = if three { 3int } else { 1int };
    let lost = if three {
        st.pop_three_b(Tracked(bud))
    } else {
        st.pop_second_b(Tracked(bud))
    };
    let ghost ea = e0.take(1);
    let ghost em = e0.subrange(1, 1 + n);
    let ghost ec = e0.skip(1 + n);
    let ghost ec2 = if ents_marked(e0, n) { mark_first(ec) } else { ec };
    proof {
        assert(e0 =~= ea + em + ec);
                lemma_recs_view_app(ea + em, ec);
        lemma_recs_view_app(ea, em);
        lemma_recs_view_app(ea, ec2);
        st.lemma_wf();
        assert(seq(lost).len() == n);
        lemma_seq_node(lost);
        lemma_push_req(v, k, recs_view(ea), recs_view(em), recs_view(ec));
        lemma_recs_match(em);
    }
    rec.push_batch(k, true, lost, mad, Ghost(recs_view(em)), Tracked(bud));
    proof {
        let w = rec.v();
        assert forall|x: int| 0 <= x < recs_view(em).len() implies (#[trigger] recs_view(em)[x]).time <= clock by {
            assert(recs_view(em)[x] == recs_view(e0)[x + 1]);
        }
        assert(st.ents() =~= ea + ec2);
        if ents_marked(e0, n) {
            lemma_mark_same(ec);
        } else {
            lemma_same_refl(recs_view(ec));
        }
        lemma_push_link(v, w, k, true, recs_view(ea), recs_view(em), recs_view(ec), recs_view(ec2), mad);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.4
//# The sender MUST discard all recovery state
//# associated with those packets and MUST remove them from the count of
//# bytes in flight.
/// D11: space `k` discarded: its store moves whole to the recovery's teardown in O(1) (freed a node per `pump_step`,
/// D18), and its bytes leave flight at once. T24-C's R3: the old chain's `drain_inflight` copy and drop have no
/// counterpart here.
fn discard_w(rec: &mut Recovery, st: &mut SentStore, k: PacketKind, Ghost(clock): Ghost<u64>)
    requires
        old(rec).wf_r(),
        space_ok(old(rec).v(), *old(st), k, clock),
        backlog_by(old(rec).v(), clock),
        old(rec).v().space_gen[sp(k)] == 0,
    ensures
        final(rec).wf_r(),
        space_ok(final(rec).v(), *final(st), k, clock),
        backlog_by(final(rec).v(), clock),
        others_kept(old(rec).v(), final(rec).v(), k),
        rec_step_discard(old(rec).v(), final(rec).v(), k, old(st).ents().len()),
        final(st).ents().len() == 0,
        final(st).next_pn_spec() == old(st).next_pn_spec(),
        final(st).issued() == old(st).issued(),
        final(st).mark_next_spec() == old(st).mark_next_spec(),
        final(st).largest_acked_spec() == old(st).largest_acked_spec(),
{
    let ghost v = rec.v();
    let ghost e0 = st.ents();
    proof {
        rec.lemma_wf_r();
        lemma_discard_req(v, k, recs_view(e0));
        assert(recs_view(e0).len() == e0.len());
    }
    let t = st.take_all();
    rec.discard_core(k, t);
    proof {
        let w = rec.v();
        let i = sp(k);
        lemma_discard_link(v, w, k, e0.len());
        assert forall|j: int| 0 <= j < v.backlog.len() implies (#[trigger] v.backlog[j]).space < v.space_gen.len()
            && v.backlog[j].gen <= v.space_gen[v.backlog[j].space as int] by {}
        lemma_sums_discard(v.backlog, v.space_gen, i, i as nat, 0);
        assert(w.space_gen == v.space_gen.update(i, (v.space_gen[i] + 1) as u32));
        assert(recs_view(st.ents()) =~= Seq::<SpecRecord>::empty());
        assert forall|q: PathId| #[trigger] sb(w, i, q) == bytes_on(recs_view(st.ents()), q) + bl_bytes(w, k, q) by {
            lemma_sums_discard(v.backlog, v.space_gen, i, i as nat, q);
        }
        st.lemma_wf();
        lemma_wf_le(*st, clock, *old(st));
    }
}

/// `take_all` keeps the last send time.
proof fn lemma_wf_le(s: SentStore, clock: u64, o: SentStore)
    requires
        s.t_last_spec() == o.t_last_spec(),
        o.t_last_spec() <= clock,
    ensures
        s.t_last_spec() <= clock,
{
}

/// A new state ties three empty stores.
proof fn lemma_init_link(first: PathId, k: PacketKind)
    ensures
        store_link(rec_init(first), k, Seq::<SpecRecord>::empty()),
        backlog_by(rec_init(first), 0),
{
    let v = rec_init(first);
    assert(bl_count(v, k) == 0);
    assert(v.space_count[sp(k)] == 0) by {
        match k {
            PacketKind::Initial => {},
            PacketKind::Handshake => {},
            PacketKind::OneRtt => {},
        }
    }
    assert forall|q: PathId| #[trigger] sb(v, sp(k), q) == bytes_on(Seq::<SpecRecord>::empty(), q) + bl_bytes(v, k, q) by {
        assert(v.space_bytes[sp(k)] == Map::<PathId, u64>::empty()) by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
    }
}

/// A worker on space `k` keeps space `k2`'s tie.
proof fn lemma_other_ok(v: SpecRecovery, w: SpecRecovery, k: PacketKind, k2: PacketKind, s: SentStore, c: u64)
    requires
        others_kept(v, w, k),
        sp(k2) != sp(k),
        space_ok(v, s, k2, c),
    ensures
        space_ok(w, s, k2, c),
{
    assert(store_link(w, k2, recs_view(s.ents())));
}

// =====================================================================================================================
// The bundle
// =====================================================================================================================

/// The budgeted chain's recovery: the state and the three stores, tied (`space_ok`), with the clock of the latest
/// send (every record held was sent by it: `on_ack_sample`'s R4).
pub struct RecSpaces {
    rec: Recovery,
    st_i: SentStore,
    st_h: SentStore,
    st_1: SentStore,
    clock: u64,
    /// Every step so far (RFC 9002): the history its rules are about.
    ld: Ghost<LdRun>,
}

/// T7: the most a connection's recovery holds: the FIFO's slots and `MAX_RECORDS` records at their largest, the
/// stores', the batches' and the teardown's together (`rec_inv`: `records_total` counts every one).
pub open spec fn rec_spaces_mem() -> nat {
    (super::state::FIFO_CAP as nat) * super::state::fifo_slot_bytes() + super::state::rec_bytes_max() * (
    MAX_RECORDS as nat)
}

/// What dropping a store's records frees: a node each and what the record owns.
pub open spec fn ents_drop(s: Seq<(u64, SentRecord)>) -> nat {
    crate::mem::sum_of(s, |e: (u64, SentRecord)| 1 + e.1.drop_work())
}

proof fn lemma_ents_drop(s: Seq<(u64, SentRecord)>)
    ensures
        ents_drop(s) <= 2 * s.len(),
{
    crate::mem::lemma_sum_of_le(s, |e: (u64, SentRecord)| 1 + e.1.drop_work(), 2);
}

impl RecSpaces {
    /// T7: the recovery's FIFO, batches and teardown (`mem_r`) and the three stores' records.
    pub closed spec fn heap_bytes(&self) -> nat {
        self.rec.mem_r() + super::state::entries_mem(self.st_i.ents()) + super::state::entries_mem(self.st_h.ents())
            + super::state::entries_mem(self.st_1.ents())
    }

    /// What dropping the recovery visits and frees (no `..`): the FIFO's slots and its buffer, and per record held its
    /// node and what it owns (`SentRecord::drop_work`; the batches' and the teardown's are counted by `rec_measure`, at
    /// the same 2).
    pub closed spec fn drop_work(&self) -> nat {
        let RecSpaces { rec: _rec, st_i, st_h, st_1, clock: _, ld: _ } = *self;
        super::state::FIFO_CAP as nat + 1 + 2 * rec_measure(self.view()) + ents_drop(st_i.ents()) + ents_drop(st_h.ents())
            + ents_drop(st_1.ents())
    }

    pub proof fn lemma_heap(&self)
        requires
            self.wf(),
        ensures
            self.heap_bytes() <= rec_spaces_mem(),
            self.drop_work() <= super::state::FIFO_CAP as nat + 1 + 2 * (MAX_RECORDS as nat),
    {
        lemma_ents_drop(self.st_i.ents());
        lemma_ents_drop(self.st_h.ents());
        lemma_ents_drop(self.st_1.ents());
        self.lemma_wf();
        let v = self.view();
        self.rec.lemma_mem_r_fine();
        self.st_i.lemma_wf();
        self.st_h.lemma_wf();
        self.st_1.lemma_wf();
        super::state::lemma_entries_mem(self.st_i.ents());
        super::state::lemma_entries_mem(self.st_h.ents());
        super::state::lemma_entries_mem(self.st_1.ents());
        assert(self.store(PacketKind::Initial) == self.st_i);
        assert(self.store(PacketKind::Handshake) == self.st_h);
        assert(self.store(PacketKind::OneRtt) == self.st_1);
        assert(store_link(v, PacketKind::Initial, recs_view(self.st_i.ents())));
        assert(store_link(v, PacketKind::Handshake, recs_view(self.st_h.ents())));
        assert(store_link(v, PacketKind::OneRtt, recs_view(self.st_1.ents())));
        lemma_left_split(v.backlog, v.space_gen);
        let ni = self.st_i.ents().len();
        let nh = self.st_h.ents().len();
        let n1 = self.st_1.ents().len();
        let m = rec_measure(v);
        assert(ni + nh + n1 + m <= MAX_RECORDS as nat);
        let b = super::state::rec_bytes_max();
        assert(b * m + b * ni + b * nh + b * n1 <= b * (MAX_RECORDS as nat)) by (nonlinear_arith)
            requires
                ni + nh + n1 + m <= MAX_RECORDS as nat,
        ;
    }

    pub closed spec fn view(&self) -> SpecRecovery {
        self.rec.v()
    }

    /// Space `k`'s store.
    pub closed spec fn store(&self, k: PacketKind) -> SentStore {
        match k {
            PacketKind::Initial => self.st_i,
            PacketKind::Handshake => self.st_h,
            PacketKind::OneRtt => self.st_1,
        }
    }

    pub closed spec fn clock(&self) -> u64 {
        self.clock
    }

    /// The time of the latest record sent (0 before any): what the connection clamps its times to (ruling QC6A2-R4).
    pub fn clock_val(&self) -> (r: u64)
        ensures
            r == self.clock(),
    {
        self.clock
    }

    /// Every place of the table of packets sent is taken (`records_total` at `MAX_RECORDS`).
    pub fn table_full_core(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == (self.view().records_total >= MAX_RECORDS),
    {
        self.rec.table_full_core()
    }

    /// D18: the pump has work (`rec_has_backlog`), on no budget (CONN-IF: the connection's budget-free getter).
    pub fn has_backlog_core(&self) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == rec_has_backlog(self.view()),
    {
        self.rec.has_backlog_core()
    }

    /// Space `k`'s loss time, on no budget.
    pub fn loss_time_core(&self, k: PacketKind) -> (r: Option<u64>)
        requires
            self.wf(),
        ensures
            r == self.view().loss_time[sp(k)],
    {
        self.rec.loss_time_core(k)
    }

    /// How many batches of packets acknowledged or lost wait for the pump, on no budget.
    pub fn batches_core(&self) -> (r: usize)
        requires
            self.wf(),
        ensures
            r == self.view().backlog.len(),
    {
        self.rec.batches_core()
    }

    /// Every step the recovery took since its first path (RFC 9002).
    pub closed spec fn ld(&self) -> LdRun {
        self.ld@
    }

    /// The recovery and its stores as the run's state.
    pub closed spec fn ld_state(&self) -> LdState {
        LdState {
            v: self.rec.v(),
            fl: seq![recs_view(self.st_i.ents()), recs_view(self.st_h.ents()), recs_view(self.st_1.ents())],
            la: seq![self.st_i.largest_acked_spec(), self.st_h.largest_acked_spec(), self.st_1.largest_acked_spec()],
            next: seq![self.st_i.next_pn_spec(), self.st_h.next_pn_spec(), self.st_1.next_pn_spec()],
            mark: seq![self.st_i.mark_next_spec(), self.st_h.mark_next_spec(), self.st_1.mark_next_spec()],
            clock: self.clock,
        }
    }

    /// The run is one RFC 9002 allows, and led here.
    spec fn wf_ld(&self) -> bool {
        &&& ld_ok(self.ld@)
        &&& self.ld@.now_state() == self.ld_state()
    }

    /// `act` led from `o` here: it joins the run.
    #[verifier::opaque]
    pub open spec fn ld_did(&self, o: RecSpaces, act: LdAct) -> bool {
        &&& self.ld() == o.ld().then(act, self.ld_state())
        &&& self.ld().grew(o.ld())
        &&& ld_ok(self.ld())
        &&& ld_step(o.ld_state(), act, self.ld_state())
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.wf_core()
        &&& self.wf_ld()
    }

    /// The run's state counts what is in flight.
    proof fn lemma_fit(&self)
        requires
            self.wf_core(),
        ensures
            ld_fit(self.ld_state()),
    {
        reveal(ld_fit);
        self.rec.lemma_wf_r();
        self.rec.lemma_api_wf();
        let s = self.ld_state();
        assert forall|k: PacketKind| store_link(s.v, k, #[trigger] s.fl[sp(k)]) by {
            match k { PacketKind::Initial => {}, PacketKind::Handshake => {}, PacketKind::OneRtt => {} }
        }
    }

    /// `act`'s step is the run's last.
    proof fn lemma_ld_did(&self, o: RecSpaces, act: LdAct)
        requires
            o.wf_ld(),
            self.wf_core(),
            self.ld@ == o.ld@.then(act, self.ld_state()),
            ready(o.ld@.steps, act),
            ld_step(o.ld_state(), act, self.ld_state()),
        ensures
            self.wf_ld(),
            self.ld_did(o, act),
    {
        reveal(RecSpaces::ld_did);
        self.lemma_fit();
        lemma_ld_then(o.ld@, act, self.ld_state());
    }

    /// `p` with another run is `p` in all else.
    proof fn lemma_ld_frame(&self, p: RecSpaces)
        requires
            *self == (RecSpaces { ld: self.ld, ..p }),
        ensures
            self.view() == p.view(),
            self.clock() == p.clock(),
            forall|k: PacketKind| #[trigger] self.store(k) == p.store(k),
            forall|k: PacketKind| #[trigger] self.pieces(k) == p.pieces(k),
            self.wf_core() == p.wf_core(),
            self.ld_state() == p.ld_state(),
    {
        assert forall|k: PacketKind| #[trigger] self.store(k) == p.store(k) by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        assert forall|k: PacketKind| #[trigger] self.pieces(k) == p.pieces(k) by {
            assert(self.store(k) == p.store(k));
        }
    }

    #[verifier::spinoff_prover]
    proof fn lemma_did_sent(&self, o: RecSpaces, k: PacketKind, r: SentRecord, probe: bool)
        requires
            o.wf_ld(),
            self.wf_core(),
            o.store(k).wf(),
            self.ld@ == o.ld@.then(LdAct::Sent { k, r: rec_view(r), probe }, self.ld_state()),
            numbered(o.ld@.steps, k),
            self.others_same(o, k),
            self.clock() == r.time,
            r.pn + 1 == o.store(k).next_pn_spec(),
            forall|i: int| 0 <= i < o.store(k).ents().len() ==> (#[trigger] o.store(k).ents()[i]).0 < r.pn,
            o.clock() <= r.time,
            o.view().space_gen[sp(k)] == 0,
            o.view().cc.contains_key(r.path),
            r.epoch == o.view().cc[r.path].epoch,
            r.acked_before == o.store(k).mark_next_spec(),
            may_send(o.view(), k, rec_view(r), probe),
            probe == (!r.path_datagram && o.view().probes_owed[sp(k)] > 0),
            !probe ==> r.path_datagram || !probe_owed(o.view()),
            r.ack_eliciting,
            rec_step_sent(o.view(), self.view(), k, r.pn, r.time, r.path, r.size, true, probe),
            self.store(k).ents() == o.store(k).ents().push((r.pn, r)),
            self.store(k).next_pn_spec() == o.store(k).next_pn_spec(),
            self.store(k).largest_acked_spec() == o.store(k).largest_acked_spec(),
            !self.store(k).mark_next_spec(),
        ensures
            self.wf_ld(),
            self.ld_did(o, LdAct::Sent { k, r: rec_view(r), probe }),
    {
        hide(rec_step_sent);
        self.lemma_ld_one(o, k);
        self.lemma_ld_keeps(o, k);
        o.lemma_ld_state();
        lemma_view_pns(o.store(k));
        assert(o.store(k).ents() == o.store(k).ents());
        assert(recs_view(self.store(k).ents()) =~= recs_view(o.store(k).ents()).push(rec_view(r)));
        self.lemma_ld_did(o, LdAct::Sent { k, r: rec_view(r), probe });
    }

    #[verifier::spinoff_prover]
    proof fn lemma_did_acked(&self, o: RecSpaces, k: PacketKind, lo: u64, hi: u64, i: int, j: int)
        requires
            o.wf_ld(),
            self.wf_core(),
            o.store(k).wf(),
            self.ld@ == o.ld@.then(LdAct::Acked { k, lo, hi, i, j }, self.ld_state()),
            self.others_same(o, k),
            self.clock() == o.clock(),
            lo <= hi < o.store(k).next_pn_spec(),
            o.store(k).largest_acked_spec() matches Some(l) && hi <= l < o.store(k).next_pn_spec(),
            range_cut(o.store(k).ents(), lo, hi, i, j),
            self.store(k).ents() == o.store(k).ents().subrange(0, i) + mark_first(o.store(k).ents().subrange(j, o.store(k).ents().len() as int)),
            if i < j {
                rec_step_push(o.view(), self.view(), k, false, recs_view(o.store(k).ents().subrange(i, j)), 0)
            } else {
                self.view() == o.view()
            },
            self.store(k).next_pn_spec() == o.store(k).next_pn_spec(),
            self.store(k).largest_acked_spec() == o.store(k).largest_acked_spec(),
            self.store(k).mark_next_spec() == (o.store(k).mark_next_spec() || j == o.store(k).ents().len()),
        ensures
            self.wf_ld(),
            self.ld_did(o, LdAct::Acked { k, lo, hi, i, j }),
    {
        hide(rec_step_push);
        self.lemma_ld_one(o, k);
        self.lemma_ld_keeps(o, k);
        o.lemma_ld_state();
        assert(o.store(k).ents() == o.store(k).ents());
        lemma_view_range(o.store(k), lo, hi, i, j);
        self.lemma_ld_did(o, LdAct::Acked { k, lo, hi, i, j });
    }

    /// Packets left the store lost: the first `n` declared so (`Lost`), or the second given up (`Evicted`, `n` one).
    #[verifier::spinoff_prover]
    proof fn lemma_did_lost(&self, o: RecSpaces, k: PacketKind, act: LdAct, n: int, mad: u64)
        requires
            o.wf_ld(),
            self.wf_core(),
            o.store(k).wf(),
            self.ld@ == o.ld@.then(act, self.ld_state()),
            self.others_same(o, k),
            self.clock() == o.clock(),
            0 <= n <= o.store(k).ents().len(),
            ready(o.ld@.steps, act),
            match act {
                LdAct::Lost { k: k2, now, q, n: n2, mad: m } => {
                    &&& k2 == k && n2 == n && m == mad
                    &&& o.store(k).largest_acked_spec() is Some
                    &&& o.view().rtt.contains_key(q)
                    &&& lost_cut(o.store(k).ents(), o.store(k).largest_acked_spec()->0, now, loss_delay_spec(o.view().rtt[q]), n)
                },
                LdAct::Evicted { k: k2, mad: m } => k2 == k && m == mad && n == evict_n(o.ld_state(), k) && !rec_has_backlog(o.view()) && probe_owed(o.view()) && o.view().records_total + 3 > MAX_RECORDS,
                _ => false,
            },
            act is Evicted ==> o.store(k).ents().len() >= n + 2,
            self.store(k).ents() == if act is Evicted { evict_ents(o.store(k).ents(), n) } else { o.store(k).ents().skip(n) },
            if n > 0 {
                rec_step_push(o.view(), self.view(), k, true, recs_view(if act is Evicted {
                    o.store(k).ents().subrange(1, 1 + n)
                } else {
                    o.store(k).ents().take(n)
                }), mad)
            } else {
                self.view() == o.view()
            },
            self.store(k).next_pn_spec() == o.store(k).next_pn_spec(),
            self.store(k).largest_acked_spec() == o.store(k).largest_acked_spec(),
            self.store(k).mark_next_spec() == o.store(k).mark_next_spec(),
        ensures
            self.wf_ld(),
            self.ld_did(o, act),
    {
        hide(rec_step_push);
        self.lemma_ld_one(o, k);
        self.lemma_ld_keeps(o, k);
        o.lemma_ld_state();
        assert(o.store(k).ents() == o.store(k).ents());
        if act is Evicted {
            lemma_view_evicted(o.store(k).ents(), n);
        } else {
            assert(recs_view(o.store(k).ents().take(n)) =~= recs_view(o.store(k).ents()).take(n));
            assert(recs_view(o.store(k).ents().skip(n)) =~= recs_view(o.store(k).ents()).skip(n));
        }
        if let LdAct::Lost { now, q, .. } = act {
            lemma_view_lost(o.store(k), o.store(k).largest_acked_spec()->0, now, loss_delay_spec(o.view().rtt[q]), n);
        }
        self.lemma_ld_did(o, act);
    }

    #[verifier::spinoff_prover]
    proof fn lemma_did_discard(&self, o: RecSpaces, k: PacketKind)
        requires
            o.wf_ld(),
            self.wf_core(),
            self.ld@ == o.ld@.then(LdAct::Discard { k }, self.ld_state()),
            self.others_same(o, k),
            self.clock() == o.clock(),
            o.view().space_gen[sp(k)] == 0,
            rec_step_discard(o.view(), self.view(), k, o.store(k).ents().len()),
            self.store(k).ents().len() == 0,
            self.store(k).next_pn_spec() == o.store(k).next_pn_spec(),
            self.store(k).largest_acked_spec() == o.store(k).largest_acked_spec(),
            self.store(k).mark_next_spec() == o.store(k).mark_next_spec(),
        ensures
            self.wf_ld(),
            self.ld_did(o, LdAct::Discard { k }),
    {
        hide(rec_step_discard);
        self.lemma_ld_one(o, k);
        self.lemma_ld_keeps(o, k);
        o.lemma_ld_state();
        assert(o.store(k).ents() == o.store(k).ents());
        assert(recs_view(o.store(k).ents()).len() == o.store(k).ents().len());
        assert(recs_view(self.store(k).ents()) =~= Seq::<SpecRecord>::empty());
        self.lemma_ld_did(o, LdAct::Discard { k });
    }

    /// `lemma_did_lost` for a loss pass by path `q`'s time threshold.
    proof fn lemma_did_pass(&self, o: RecSpaces, k: PacketKind, now: u64, q: PathId, n: int, mad: u64)
        requires
            o.wf(),
            self.wf_core(),
            self.ld@ == o.ld@.then(LdAct::Lost { k, now, q, n, mad }, self.ld_state()),
            self.others_same(o, k),
            self.clock() == o.clock(),
            newly(o.ld().steps, k) || (o.view().loss_time[sp(k)] matches Some(x) && x <= now && x < u64::MAX),
            o.store(k).largest_acked_spec() is Some,
            o.view().rtt.contains_key(q),
            lost_cut(o.store(k).ents(), o.store(k).largest_acked_spec()->0, now, loss_delay_spec(o.view().rtt[q]), n),
            self.store(k).ents() == o.store(k).ents().skip(n),
            if n > 0 {
                rec_step_push(o.view(), self.view(), k, true, recs_view(o.store(k).ents().take(n)), mad)
            } else {
                self.view() == o.view()
            },
            self.store(k).next_pn_spec() == o.store(k).next_pn_spec(),
            self.store(k).largest_acked_spec() == o.store(k).largest_acked_spec(),
            self.store(k).mark_next_spec() == o.store(k).mark_next_spec(),
        ensures
            self.wf_ld(),
            self.ld_did(o, LdAct::Lost { k, now, q, n, mad }),
    {
        o.lemma_wf();
        o.lemma_loss_due(k, now);
        self.lemma_did_lost(o, k, LdAct::Lost { k, now, q, n, mad }, n, mad);
    }

    #[verifier::spinoff_prover]
    proof fn lemma_did_loss_time(&self, o: RecSpaces, k: PacketKind, q: PathId)
        requires
            o.wf_ld(),
            self.wf_core(),
            o.store(k).wf(),
            self.ld@ == o.ld@.then(LdAct::LossTime { k, q }, self.ld_state()),
            self.st_i == o.st_i,
            self.st_h == o.st_h,
            self.st_1 == o.st_1,
            self.clock == o.clock,
            ready(o.ld@.steps, LdAct::LossTime { k, q }),
            o.view().rtt.contains_key(q),
            rec_step_loss_time(o.view(), self.view(), k, loss_time_of(o.store(k), loss_delay_spec(o.view().rtt[q]))),
        ensures
            self.wf_ld(),
            self.ld_did(o, LdAct::LossTime { k, q }),
    {
        hide(rec_step_loss_time);
        hide(loss_delay_spec);
        o.lemma_ld_state();
        lemma_view_pns(o.store(k));
        assert(o.store(k).ents() == o.store(k).ents());
        self.lemma_did_rec(o, LdAct::LossTime { k, q });
    }

    /// `act` moved no store.
    #[verifier::spinoff_prover]
    proof fn lemma_did_rec(&self, o: RecSpaces, act: LdAct)
        requires
            o.wf_ld(),
            self.wf_core(),
            self.ld@ == o.ld@.then(act, self.ld_state()),
            self.st_i == o.st_i,
            self.st_h == o.st_h,
            self.st_1 == o.st_1,
            self.clock == o.clock,
            ready(o.ld@.steps, act),
            rec_act(o.view(), self.view(), o.ld_state(), act),
        ensures
            self.wf_ld(),
            self.ld_did(o, act),
    {
        self.lemma_ld_v(o);
        o.lemma_ld_state();
        self.lemma_ld_did(o, act);
    }

    /// How `act` moved the facts the next steps need (`ready`).
    pub proof fn lemma_did_facts(&self, o: RecSpaces, act: LdAct)
        requires
            self.ld_did(o, act),
        ensures
            forall|k: PacketKind| #[trigger] numbered(self.ld().steps, k) == numbered_by(act, k, numbered(o.ld().steps, k)),
            forall|k: PacketKind| #[trigger] newly(self.ld().steps, k) == newly_by(act, k, newly(o.ld().steps, k)),
            sents(self.ld().steps) == sents(o.ld().steps) + act_sent(act),
            !(act is Sent) ==> sents(self.ld().steps) == sents(o.ld().steps),
    {
        reveal(RecSpaces::ld_did);
        lemma_facts_then(o.ld(), act, self.ld_state());
        assert(sents(o.ld().steps) + Seq::<(PacketKind, SpecRecord)>::empty() =~= sents(o.ld().steps));
    }

    /// A step taken goes on from the run before it, as a poll's or as a call's that sends nothing.
    pub broadcast proof fn lemma_did_grew(&self, o: RecSpaces, act: LdAct)
        requires
            #[trigger] self.ld_did(o, act),
        ensures
            forall|mad: u64| send_act(act, mad) ==> #[trigger] ld_sent(o.ld(), self.ld(), mad),
            forall|mad: u64| room_act(act, mad) && (makes_room(act) ==> scarce(act, o.ld().now_state())) ==> #[trigger] ld_making(o.ld(), self.ld(), mad),
            forall|mad: u64| room_act(act, mad) && !(act is Evicted) && (makes_room(act) ==> scarce(act, o.ld().now_state())) ==> #[trigger] ld_room(o.ld(), self.ld(), mad),
            dry_act(act) ==> ld_dry(o.ld(), self.ld()),
            crate::api_spec::ld_run::mute_act(act) ==> crate::api_spec::ld_run::ld_unloaded(o.ld(), self.ld()),
            quiet_act(act) ==> ld_quiet(o.ld(), self.ld()),
            act is Limited || act is Lapse ==> ld_marked(o.ld(), self.ld()),
    {
        reveal(RecSpaces::ld_did);
        lemma_kind_then(o.ld(), act, self.ld_state());
    }

    /// The history's last state holds each store's packets in flight, and the latest send's time.
    pub proof fn lemma_fl(&self, k: PacketKind)
        requires
            self.wf(),
        ensures
            self.ld().now_state().fl[sp(k)] == recs_view(self.store(k).ents()),
            forall|x: int| 0 <= x < self.store(k).ents().len() ==> (#[trigger] self.store(k).ents()[x]).0 == self.store(k).ents()[x].1.pn,
            self.ld().now_state().clock == self.clock(),
    {
        self.lemma_wf();
        self.store(k).lemma_wf();
    }

    /// A loss time in the state is in the history's last step.
    pub proof fn lemma_loss_due(&self, k: PacketKind, now: u64)
        requires
            self.wf(),
        ensures
            self.view().loss_time[sp(k)] is Some ==> self.ld().steps.len() > 0 && self.ld().steps.last().to == self.ld().now_state(),
            self.ld().now_state().v == self.view(),
    {
        self.lemma_wf();
        self.lemma_ld_state();
    }

    /// The loss time set anew puts the old one off.
    pub proof fn lemma_put_off(&self, k: PacketKind, q: PathId)
        requires
            self.wf(),
            self.view().rtt.contains_key(q),
            self.view().loss_time[sp(k)] matches Some(was) && (loss_time_of(self.store(k), loss_delay_spec(self.view().rtt[q])) matches Some(x)
                ==> was <= x),
        ensures
            ready(self.ld().steps, LdAct::LossTime { k, q }),
    {
        self.lemma_loss_due(k, 0);
        self.lemma_wf();
        self.lemma_ld_state();
        lemma_view_pns(self.store(k));
        assert(self.store(k).ents() == self.store(k).ents());
    }

    /// `act` alone led here.
    pub proof fn lemma_did_one(&self, o: RecSpaces, act: LdAct)
        requires
            self.ld_did(o, act),
        ensures
            crate::api_spec::ld_heard::did_one(o.ld(), self.ld(), act),
    {
        reveal(RecSpaces::ld_did);
        let s = LdStep { act, to: self.ld_state() };
        assert(o.ld().steps.push(s).last() == s);
    }

    /// `act`, which `c` causes, led from `o` here.
    pub proof fn lemma_did_by(&self, o: RecSpaces, act: LdAct, a: LdRun, c: LdCause)
        requires
            self.ld_did(o, act),
            ld_by(a, o.ld(), c),
            !(act is Lost),
            caused(c, act),
        ensures
            ld_by(a, self.ld(), c),
    {
        reveal(RecSpaces::ld_did);
        lemma_by_then(a, o.ld(), act, self.ld_state(), c);
    }

    /// A loss pass, then its space's loss time: two steps of `c`.
    pub proof fn lemma_did_passed(&self, m: RecSpaces, o: RecSpaces, act: LdAct, act2: LdAct, c: LdCause)
        requires
            m.ld_did(o, act),
            self.ld_did(m, act2),
            act matches LdAct::Lost { k, q, .. } && act2 == (LdAct::LossTime { k, q }),
            caused(c, act),
            caused(c, act2),
        ensures
            ld_by(o.ld(), self.ld(), c),
    {
        reveal(RecSpaces::ld_did);
        crate::api_spec::ld_run::lemma_by_pass(o.ld(), act, m.ld_state(), act2, self.ld_state(), c);
    }

    /// The run's state, by space.
    pub proof fn lemma_ld_state(&self)
        ensures
            self.ld_state().v == self.view(),
            self.ld_state().clock == self.clock(),
            self.ld_state().fl.len() == 3,
            self.ld_state().la.len() == 3,
            self.ld_state().next.len() == 3,
            self.ld_state().mark.len() == 3,
            forall|k: PacketKind| self.ld_state().fl[sp(k)] == recs_view(#[trigger] self.store(k).ents()),
            forall|k: PacketKind| self.ld_state().la[sp(k)] == #[trigger] self.store(k).largest_acked_spec(),
            forall|k: PacketKind| self.ld_state().next[sp(k)] == #[trigger] self.store(k).next_pn_spec(),
            forall|k: PacketKind| self.ld_state().mark[sp(k)] == #[trigger] self.store(k).mark_next_spec(),
    {
        assert forall|k: PacketKind| {
            &&& self.ld_state().fl[sp(k)] == recs_view(#[trigger] self.store(k).ents())
            &&& self.ld_state().la[sp(k)] == self.store(k).largest_acked_spec()
            &&& self.ld_state().next[sp(k)] == self.store(k).next_pn_spec()
            &&& self.ld_state().mark[sp(k)] == self.store(k).mark_next_spec()
        } by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
    }

    /// Only space `k`'s store moved: the state by its parts.
    proof fn lemma_ld_one(&self, o: RecSpaces, k: PacketKind)
        requires
            self.others_same(o, k),
        ensures
            self.ld_state() == (LdState {
                v: self.view(),
                fl: o.ld_state().fl.update(sp(k), recs_view(self.store(k).ents())),
                la: o.ld_state().la.update(sp(k), self.store(k).largest_acked_spec()),
                next: o.ld_state().next.update(sp(k), self.store(k).next_pn_spec()),
                mark: o.ld_state().mark.update(sp(k), self.store(k).mark_next_spec()),
                clock: self.clock(),
            }),
    {
        let (i, h, z) = (PacketKind::Initial, PacketKind::Handshake, PacketKind::OneRtt);
        assert(sp(i) != sp(k) ==> self.store(i) == o.store(i));
        assert(sp(h) != sp(k) ==> self.store(h) == o.store(h));
        assert(sp(z) != sp(k) ==> self.store(z) == o.store(z));
        let (a, b) = (o.ld_state(), self.ld_state());
        match k {
            PacketKind::Initial => {},
            PacketKind::Handshake => {},
            PacketKind::OneRtt => {},
        }
        assert(b.fl =~= a.fl.update(sp(k), recs_view(self.store(k).ents())));
        assert(b.la =~= a.la.update(sp(k), self.store(k).largest_acked_spec()));
        assert(b.next =~= a.next.update(sp(k), self.store(k).next_pn_spec()));
        assert(b.mark =~= a.mark.update(sp(k), self.store(k).mark_next_spec()));
    }

    /// Only space `k`'s store moved, and what of its state stayed.
    proof fn lemma_ld_keeps(&self, o: RecSpaces, k: PacketKind)
        requires
            self.others_same(o, k),
        ensures
            self.store(k).ents() == o.store(k).ents() ==> self.ld_state().fl == o.ld_state().fl,
            self.store(k).largest_acked_spec() == o.store(k).largest_acked_spec() ==> self.ld_state().la == o.ld_state().la,
            self.store(k).next_pn_spec() == o.store(k).next_pn_spec() ==> self.ld_state().next == o.ld_state().next,
            self.store(k).mark_next_spec() == o.store(k).mark_next_spec() ==> self.ld_state().mark == o.ld_state().mark,
    {
        self.lemma_ld_one(o, k);
        o.lemma_ld_state();
        let a = o.ld_state();
        assert(a.fl.update(sp(k), a.fl[sp(k)]) =~= a.fl);
        assert(a.la.update(sp(k), a.la[sp(k)]) =~= a.la);
        assert(a.next.update(sp(k), a.next[sp(k)]) =~= a.next);
        assert(a.mark.update(sp(k), a.mark[sp(k)]) =~= a.mark);
        assert(o.store(k).ents() == o.store(k).ents());
    }

    /// No store moved.
    proof fn lemma_ld_v(&self, o: RecSpaces)
        requires
            self.st_i == o.st_i,
            self.st_h == o.st_h,
            self.st_1 == o.st_1,
            self.clock == o.clock,
        ensures
            self.ld_state() == (LdState { v: self.view(), ..o.ld_state() }),
    {
    }

    spec fn wf_core(&self) -> bool {
        &&& self.rec.wf_r()
        &&& rec_exact(self.rec.v())
        &&& space_ok(self.rec.v(), self.st_i, PacketKind::Initial, self.clock)
        &&& space_ok(self.rec.v(), self.st_h, PacketKind::Handshake, self.clock)
        &&& space_ok(self.rec.v(), self.st_1, PacketKind::OneRtt, self.clock)
        &&& backlog_by(self.rec.v(), self.clock)
    }

    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            rec_inv(self.view()),
            rec_acct(self.view()),
            rec_exact(self.view()),
            forall|k: PacketKind| #[trigger] self.store(k).wf(),
            forall|k: PacketKind| store_link(self.view(), k, recs_view(#[trigger] self.store(k).ents())),
            forall|k: PacketKind| (#[trigger] self.store(k)).t_last_spec() <= self.clock(),
            backlog_by(self.view(), self.clock()),
            ld_ok(self.ld()),
            self.ld().now_state() == self.ld_state(),
            self.ld().now_state().v == self.view(),
            forall|k: PacketKind| self.view().space_gen[sp(k)] > 0 ==> (#[trigger] self.store(k)).ents().len() == 0,
    {
        self.rec.lemma_wf_r();
        self.rec.lemma_api_wf();
        assert forall|k: PacketKind| #[trigger] self.store(k).wf() by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        assert forall|k: PacketKind| store_link(self.view(), k, recs_view(#[trigger] self.store(k).ents())) by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        assert forall|k: PacketKind| (#[trigger] self.store(k)).t_last_spec() <= self.clock() by {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        // N8: a discarded space counts nothing (`rec_inv`), so its store is empty.
        assert forall|k: PacketKind| self.view().space_gen[sp(k)] > 0 implies (#[trigger] self.store(k)).ents().len() == 0 by {
            assert(store_link(self.view(), k, recs_view(self.store(k).ents())));
            assert(0 <= sp(k) < 3);
        }
    }

    /// The state of a new connection: one path slot, for the handshake path, and three empty stores.
    pub fn new_b(first: PathId, Tracked(bud): Tracked<&mut Budget>) -> (r: RecSpaces)
        requires
            old(bud).n() >= x_rec_new(),
        ensures
            r.wf(),
            r.ld() == (LdRun { first, steps: Seq::empty() }),
            r.view() == rec_init(first),
            r.clock() == 0,
            forall|k: PacketKind| (#[trigger] r.store(k)).ents().len() == 0,
            forall|k: PacketKind| (#[trigger] r.store(k)).next_pn_spec() == 0,
            forall|k: PacketKind| (#[trigger] r.store(k)).largest_acked_spec() is None,
            old(bud).n() - final(bud).n() <= x_rec_new(),
            final(bud).asked() <= old(bud).asked() + rec_new_ask(),
    {
        let rec = Recovery::new(first, Tracked(bud));
        let r = RecSpaces {
            rec,
            st_i: SentStore::new(),
            st_h: SentStore::new(),
            st_1: SentStore::new(),
            clock: 0,
            ld: Ghost(LdRun { first, steps: Seq::empty() }),
        };
        proof {
            let v = r.rec.v();
            assert(recs_view(Seq::<(u64, SentRecord)>::empty()) =~= Seq::<SpecRecord>::empty());
            assert(r.st_i.ents() =~= Seq::<(u64, SentRecord)>::empty());
            assert(r.st_h.ents() =~= Seq::<(u64, SentRecord)>::empty());
            assert(r.st_1.ents() =~= Seq::<(u64, SentRecord)>::empty());
            assert forall|k: PacketKind| #[trigger] bl_count(v, k) == 0 by {}
            assert forall|k: PacketKind, q: PathId| #[trigger] bl_bytes(v, k, q) == 0 by {}
            assert forall|k: PacketKind, q: PathId| #[trigger] sb(v, sp(k), q) == 0 by {
                match k {
                    PacketKind::Initial => {},
                    PacketKind::Handshake => {},
                    PacketKind::OneRtt => {},
                }
            }
            r.st_i.lemma_wf();
            r.st_h.lemma_wf();
            r.st_1.lemma_wf();
            assert forall|k: PacketKind| (#[trigger] r.store(k)).ents().len() == 0 by {
                match k {
                    PacketKind::Initial => {},
                    PacketKind::Handshake => {},
                    PacketKind::OneRtt => {},
                }
            }
            assert forall|k: PacketKind| (#[trigger] r.store(k)).next_pn_spec() == 0 by {
                match k {
                    PacketKind::Initial => {},
                    PacketKind::Handshake => {},
                    PacketKind::OneRtt => {},
                }
            }
            assert forall|k: PacketKind| (#[trigger] r.store(k)).largest_acked_spec() is None by {
                match k {
                    PacketKind::Initial => {},
                    PacketKind::Handshake => {},
                    PacketKind::OneRtt => {},
                }
            }
            lemma_init_link(first, PacketKind::Initial);
            lemma_init_link(first, PacketKind::Handshake);
            lemma_init_link(first, PacketKind::OneRtt);
            lemma_ld_init(first);
            let (a, b) = (ld_init(first), r.ld_state());
            assert(a.fl =~= b.fl && a.la =~= b.la && a.next =~= b.next && a.mark =~= b.mark);
        }
        r
    }

    /// The stores other than `k` are those of `o`.
    pub open spec fn others_same(&self, o: RecSpaces, k: PacketKind) -> bool {
        forall|k2: PacketKind| sp(k2) != sp(k) ==> #[trigger] self.store(k2) == o.store(k2)
    }

    /// RFC 9000 §12.3: packet number `n` of space `k`, which the connection's one allocator just handed out, as the
    /// store's last taken (`SentStore::take_pn_at`, ruling QC6A1-R1).
    pub fn take_pn_at(&mut self, k: PacketKind, n: u64)
        requires
            old(self).wf(),
            old(self).store(k).next_pn_spec() <= n < crate::codes::PN_MAX,
        ensures
            rec_weight(final(self).view()) <= rec_weight(old(self).view()),
            final(self).wf(),
            final(self).ld_did(*old(self), LdAct::Number { k, n }),
            final(self).view() == old(self).view(),
            final(self).clock() == old(self).clock(),
            final(self).others_same(*old(self), k),
            final(self).store(k).next_pn_spec() == n + 1,
            forall|p: u64| #[trigger] final(self).store(k).issued().contains(p) <==> p <= n,
            forall|i: int| 0 <= i < final(self).store(k).ents().len() ==> (#[trigger] final(self).store(k).ents()[i]).0 < n,
            final(self).store(k).ents() == old(self).store(k).ents(),
            final(self).store(k).largest_acked_spec() == old(self).store(k).largest_acked_spec(),
            final(self).store(k).mark_next_spec() == old(self).store(k).mark_next_spec(),
            forall|k2: PacketKind| #[trigger] final(self).pieces(k2) == old(self).pieces(k2),
    {
        let ghost o = *self;
        proof {
            self.lemma_wf();
            self.store(k).lemma_wf();
            assert forall|i: int| 0 <= i < self.store(k).ents().len() implies (#[trigger] self.store(k).ents()[i]).0 < self.store(k).next_pn_spec() by {
                assert(ent_ok(self.store(k).ents()[i], self.store(k).next_pn_spec(), self.store(k).t_last_spec()));
            }
        }
        match k {
            PacketKind::Initial => self.st_i.take_pn_at(n),
            PacketKind::Handshake => self.st_h.take_pn_at(n),
            PacketKind::OneRtt => self.st_1.take_pn_at(n),
        }
        proof {
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
            assert forall|k2: PacketKind| #[trigger] self.pieces(k2) == old(self).pieces(k2) by {
                assert(self.store(k2).ents() == old(self).store(k2).ents()) by {
                    match k2 {
                        PacketKind::Initial => {},
                        PacketKind::Handshake => {},
                        PacketKind::OneRtt => {},
                    }
                }
            }
        }
        self.ld = Ghost(self.ld@.then(LdAct::Number { k, n }, self.ld_state()));
        proof {
            self.lemma_ld_one(o, k);
            self.lemma_ld_keeps(o, k);
            o.lemma_ld_state();
            self.lemma_ld_did(o, LdAct::Number { k, n });
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-13.1
    //# An endpoint SHOULD treat receipt of an acknowledgment for a packet it
    //# did not send as a connection error of type PROTOCOL_VIOLATION, if it
    //# is able to detect the condition.
    /// An ACK frame's Largest Acknowledged for space `k` (`SentStore::on_ack_largest`): refused with PROTOCOL_VIOLATION
    /// when never sent, else it raises the store's `largest_acked`. O(1); no record, no piece and no view moves.
    pub fn on_ack_largest(&mut self, k: PacketKind, largest: u64) -> (r: Result<(), u64>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            r is Ok ==> final(self).ld_did(*old(self), LdAct::Named { k, largest }),
            (r is Err) == (largest >= old(self).store(k).next_pn_spec()),
            r is Err ==> r == Err::<(), u64>(crate::codes::PROTOCOL_VIOLATION) && *final(self) == *old(self),
            r is Err ==> allowed_ack_largest_err(largest, old(self).store(k).next_pn_spec()),
            r is Ok ==> final(self).store(k).largest_acked_spec() == Some(
                match old(self).store(k).largest_acked_spec() {
                    Some(l) => if l > largest {
                        l
                    } else {
                        largest
                    },
                    None => largest,
                },
            ),
            final(self).view() == old(self).view(),
            final(self).clock() == old(self).clock(),
            final(self).others_same(*old(self), k),
            final(self).store(k).ents() == old(self).store(k).ents(),
            final(self).store(k).next_pn_spec() == old(self).store(k).next_pn_spec(),
            final(self).store(k).issued() == old(self).store(k).issued(),
            final(self).store(k).mark_next_spec() == old(self).store(k).mark_next_spec(),
            forall|k2: PacketKind| #[trigger] final(self).pieces(k2) == old(self).pieces(k2),
    {
        let r = match k {
            PacketKind::Initial => self.st_i.on_ack_largest(largest),
            PacketKind::Handshake => self.st_h.on_ack_largest(largest),
            PacketKind::OneRtt => self.st_1.on_ack_largest(largest),
        };
        proof {
            assert forall|k2: PacketKind| #[trigger] self.store(k2).ents() == old(self).store(k2).ents()
                && (sp(k2) != sp(k) ==> self.store(k2) == old(self).store(k2)) by {
                match k2 {
                    PacketKind::Initial => {},
                    PacketKind::Handshake => {},
                    PacketKind::OneRtt => {},
                }
            }
            assert forall|k2: PacketKind| #[trigger] self.pieces(k2) == old(self).pieces(k2) by {
                assert(self.store(k2).ents() == old(self).store(k2).ents());
            }
            match k {
                PacketKind::Initial => {},
                PacketKind::Handshake => {},
                PacketKind::OneRtt => {},
            }
        }
        if r.is_ok() {
            self.ld = Ghost(self.ld@.then(LdAct::Named { k, largest }, self.ld_state()));
            proof {
                self.lemma_ld_one(*old(self), k);
                self.lemma_ld_keeps(*old(self), k);
                old(self).lemma_ld_state();
                self.lemma_ld_did(*old(self), LdAct::Named { k, largest });
            }
        }
        r
    }

    /// The send time of space `k`'s record `pn`, if it is held (`SentStore::sent_time_b`; the RTT sample's lookup,
    /// RFC 9002 §5.1). O(log n).
    pub fn sent_time_b(&self, k: PacketKind, pn: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<(u64, u64, u32)>)
        requires
            self.wf(),
            old(bud).n() >= byteq::avl::c_get() * (crate::sent_store::h_st() + 1),
        ensures
            r matches Some((time, q, e)) ==> exists|i: int|
                0 <= i < self.store(k).ents().len() && #[trigger] self.store(k).ents()[i].0 == pn && self.store(
                    k,
                ).ents()[i].1.time == time && self.store(k).ents()[i].1.path == q && self.store(k).ents()[i].1.epoch == e,
            r matches Some((_, q, _)) ==> self.view().rtt.contains_key(q),
            r is None ==> forall|i: int| 0 <= i < self.store(k).ents().len() ==> #[trigger] self.store(k).ents()[i].0 != pn,
            old(bud).n() - final(bud).n() <= byteq::avl::c_get() * (crate::sent_store::h_st() + 1),
            final(bud).asked() <= old(bud).asked(),
    {
        proof {
            self.lemma_wf();
        }
        let st = match k {
            PacketKind::Initial => &self.st_i,
            PacketKind::Handshake => &self.st_h,
            PacketKind::OneRtt => &self.st_1,
        };
        proof {
            assert(*st == self.store(k));
        }
        let r = st.sent_time_b(pn, Tracked(bud));
        proof {
            if let Some((_, q, _)) = r {
                let e = self.store(k).ents();
                let i = choose|i: int| 0 <= i < e.len() && #[trigger] e[i].0 == pn && e[i].1.time == (r->0).0 && e[i].1.path == q;
                assert(recs_view(e)[i].path == q);
                assert(self.view().cc.contains_key(recs_view(e)[i].path));
            }
        }
        r
    }

    /// D4, D10: in-flight packet `p` of space `k` sent (`probe`: on a PTO, §7.5), with its packet number just taken.
    pub fn on_sent_b(&mut self, k: PacketKind, p: SentRecord, probe: bool, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).view().space_gen[sp(k)] == 0,
            old(self).clock() <= p.time,
            p.pn + 1 == old(self).store(k).next_pn_spec(),
            forall|i: int| 0 <= i < old(self).store(k).ents().len() ==> (#[trigger] old(self).store(k).ents()[i]).0 < p.pn,
            p.rec_ok(),
            p.size <= MAX_DATAGRAM,
            old(self).view().cc.contains_key(p.path),
            p.epoch == old(self).view().cc[p.path].epoch,
            // The number was given to this packet and no other (RFC 9000 §12.3).
            numbered(old(self).ld().steps, k),
            old(self).view().records_total < MAX_RECORDS,
            // A packet sent while its space owes a probe is that probe, unless it only validates a path (RFC 9002 §6.2.4).
            probe == (!p.path_datagram && old(self).view().probes_owed[sp(k)] > 0),
            p.ack_eliciting,
            !probe ==> p.size <= gate_room(old(self).view(), p.path, cc_gated(p.path_datagram, p.frames@)),
            // While a PTO owes a probe only its probes go out, and what validates a path.
            !probe ==> p.path_datagram || !probe_owed(old(self).view()),
            old(bud).n() >= c_st_sent() + x_rec(0),
        ensures
            final(self).wf(),
            final(self).ld_did(*old(self), LdAct::Sent { k, r: rec_view(SentRecord { acked_before: old(self).store(k).mark_next_spec(), ..p }), probe }),
            epochs_kept(old(self).view(), final(self).view()),
            final(self).clock() == p.time,
            final(self).others_same(*old(self), k),
            rec_step_sent(old(self).view(), final(self).view(), k, p.pn, p.time, p.path, p.size, true, probe),
            final(self).store(k).ents() == old(self).store(k).ents().push(
                (p.pn, SentRecord { acked_before: old(self).store(k).mark_next_spec(), ..p }),
            ),
            final(self).store(k).next_pn_spec() == old(self).store(k).next_pn_spec(),
            final(self).store(k).largest_acked_spec() == old(self).store(k).largest_acked_spec(),
            final(self).pieces(k) == old(self).pieces(k).add(desc_pieces(p.frames@)),
            forall|k2: PacketKind| sp(k2) != sp(k) ==> #[trigger] final(self).pieces(k2) == old(self).pieces(k2),
            old(bud).n() - final(bud).n() <= c_st_sent() + x_rec(0),
            final(bud).asked() <= old(bud).asked() + node_bytes::<SentRecord>(),
    {
        let ghost o = *self;
        let ghost c = self.clock;
        let t = p.time;
        let ghost e = (p.pn, SentRecord { acked_before: old(self).store(k).mark_next_spec(), ..p });
        match k {
            PacketKind::Initial => sent_w(&mut self.rec, &mut self.st_i, k, p, probe, Ghost(c), Tracked(bud)),
            PacketKind::Handshake => sent_w(&mut self.rec, &mut self.st_h, k, p, probe, Ghost(c), Tracked(bud)),
            PacketKind::OneRtt => sent_w(&mut self.rec, &mut self.st_1, k, p, probe, Ghost(c), Tracked(bud)),
        }
        self.clock = t;
        proof {
            o.lemma_wf();
            lemma_cnt_sent(o.view(), self.view(), k, p.pn, p.time, p.path, p.size, probe);
            self.lemma_after(o, k, c, t);
            lemma_sent_pieces(*self, o, k, e);
        }
        let ghost p = *self;
        self.ld = Ghost(self.ld@.then(LdAct::Sent { k, r: rec_view(e.1), probe }, self.ld_state()));
        proof {
            self.lemma_ld_frame(p);
            self.lemma_did_sent(o, k, e.1, probe);
        }
    }

    /// The bundle's tie after a worker on space `k`: the others' ties carry over (their stores are untouched, the
    /// clock only grew).
    proof fn lemma_after(&self, o: RecSpaces, k: PacketKind, c: u64, t: u64)
        requires
            o.wf(),
            o.clock@ == c,
            c <= t,
            self.clock == t,
            self.rec.wf_r(),
            rec_exact(self.rec.v()),
            space_ok(self.rec.v(), self.store(k), k, t),
            backlog_by(self.rec.v(), t),
            others_kept(o.rec.v(), self.rec.v(), k),
            forall|k2: PacketKind| sp(k2) != sp(k) ==> #[trigger] self.store(k2) == o.store(k2),
        ensures
            self.wf_core(),
            self.others_same(o, k),
    {
        assert forall|k2: PacketKind| sp(k2) != sp(k) implies space_ok(self.rec.v(), #[trigger] self.store(k2), k2, t) by {
            assert(space_ok(o.rec.v(), o.store(k2), k2, c)) by {
                match k2 {
                    PacketKind::Initial => {},
                    PacketKind::Handshake => {},
                    PacketKind::OneRtt => {},
                }
            }
            lemma_other_ok(o.rec.v(), self.rec.v(), k, k2, o.store(k2), c);
        }
        assert(space_ok(self.rec.v(), self.st_i, PacketKind::Initial, t)) by {
            assert(self.store(PacketKind::Initial) == self.st_i);
        }
        assert(space_ok(self.rec.v(), self.st_h, PacketKind::Handshake, t)) by {
            assert(self.store(PacketKind::Handshake) == self.st_h);
        }
        assert(space_ok(self.rec.v(), self.st_1, PacketKind::OneRtt, t)) by {
            assert(self.store(PacketKind::OneRtt) == self.st_1);
        }
    }

    /// D6, D10: an ACK range `[lo, hi]` of space `k` (below its next packet number): the records it acknowledges move
    /// to the backlog as one batch in O(log n), processed by `pump_b`.
    #[verifier::spinoff_prover]
    pub fn on_ack_range_b(&mut self, k: PacketKind, lo: u64, hi: u64, Tracked(bud): Tracked<&mut Budget>) -> (moved: bool)
        requires
            old(self).wf(),
            lo <= hi,
            // The frame's Largest Acknowledged, checked, is at least the range (`on_ack_largest`).
            old(self).store(k).largest_acked_spec() matches Some(l) && hi <= l < old(self).store(k).next_pn_spec(),
            old(bud).n() >= c_st_range() + x_rec(0),
        ensures
            rec_weight(final(self).view()) <= rec_weight(old(self).view()),
            final(self).wf(),
            epochs_kept(old(self).view(), final(self).view()),
            final(self).clock() == old(self).clock(),
            final(self).others_same(*old(self), k),
            final(self).store(k).next_pn_spec() == old(self).store(k).next_pn_spec(),
            final(self).store(k).issued() == old(self).store(k).issued(),
            final(self).store(k).largest_acked_spec() == old(self).store(k).largest_acked_spec(),
            exists|i: int, j: int|
                {
                    &&& range_cut(old(self).store(k).ents(), lo, hi, i, j)
                    &&& moved == (i < j)
                    &&& final(self).ld_did(*old(self), LdAct::Acked { k, lo, hi, i, j })
                    &&& final(self).store(k).ents() == old(self).store(k).ents().subrange(0, i) + mark_first(
                        old(self).store(k).ents().subrange(j, old(self).store(k).ents().len() as int),
                    )
                    &&& if i < j {
                        rec_step_push(old(self).view(), final(self).view(), k, false, recs_view(old(self).store(k).ents().subrange(i, j)), 0)
                    } else {
                        final(self).view() == old(self).view()
                    }
                },
            forall|k2: PacketKind| #[trigger] final(self).pieces(k2) == old(self).pieces(k2),
            old(bud).n() - final(bud).n() <= c_st_range() + x_rec(0),
            final(bud).asked() <= old(bud).asked() + 2 * node_bytes::<SentRecord>(),
    {
        let ghost o = *self;
        let ghost c = self.clock;
        proof {
            self.lemma_wf();
        }
        let moved = match k {
            PacketKind::Initial => range_w(&mut self.rec, &mut self.st_i, k, lo, hi, Ghost(c), Tracked(bud)),
            PacketKind::Handshake => range_w(&mut self.rec, &mut self.st_h, k, lo, hi, Ghost(c), Tracked(bud)),
            PacketKind::OneRtt => range_w(&mut self.rec, &mut self.st_1, k, lo, hi, Ghost(c), Tracked(bud)),
        };
        let ghost (i, j) = choose|i: int, j: int|
                {
                    &&& range_cut(o.store(k).ents(), lo, hi, i, j)
                    &&& moved == (i < j)
                    &&& self.store(k).mark_next_spec() == (o.store(k).mark_next_spec() || j == o.store(k).ents().len())
                    &&& self.store(k).ents() == o.store(k).ents().subrange(0, i) + mark_first(
                        o.store(k).ents().subrange(j, o.store(k).ents().len() as int),
                    )
                    &&& if i < j {
                        rec_step_push(o.view(), self.view(), k, false, recs_view(o.store(k).ents().subrange(i, j)), 0)
                    } else {
                        self.view() == o.view()
                    }
                };
        proof {
            o.lemma_wf();
            if i < j {
                lemma_cnt_push(o.view(), self.view(), k, false, recs_view(o.store(k).ents().subrange(i, j)), 0);
            }
            self.lemma_after(o, k, c, c);
            lemma_range_pieces(o.store(k).ents(), i, j);
            if i < j {
                lemma_weight_push(o.view(), self.view(), k, false, recs_view(o.store(k).ents().subrange(i, j)), 0);
            }
            let cut = recs_view(o.store(k).ents().subrange(i, j));
            lemma_cut_pieces(
                *self,
                o,
                k,
                recs_view(self.store(k).ents()),
                cut,
                false,
                0,
            );
        }
        let ghost p = *self;
        self.ld = Ghost(self.ld@.then(LdAct::Acked { k, lo, hi, i, j }, self.ld_state()));
        proof {
            self.lemma_ld_frame(p);
            self.lemma_did_acked(o, k, lo, hi, i, j);
        }
        moved
    }

    //= https://www.rfc-editor.org/rfc/rfc9002#section-6.1
    //# A packet is declared lost if it meets all of the following
    //# conditions:
    /// D6: the loss pass of space `k` at `now` with time threshold `delay` (its largest acknowledged known): the lost
    /// prefix moves to the backlog as one batch in O(log n), declared lost when `pump_b` reaches it (D18).
    pub fn on_lost_b(&mut self, k: PacketKind, now: u64, delay: u64, mad: u64, Ghost(q): Ghost<PathId>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).store(k).largest_acked_spec() is Some,
            // The time threshold is a path's (§6.1.2).
            old(self).view().rtt.contains_key(q),
            delay == loss_delay_spec(old(self).view().rtt[q]),
            // A loss pass has a cause: an ACK's news, or the space's loss time reached (A.7, A.9).
            newly(old(self).ld().steps, k) || (old(self).view().loss_time[sp(k)] matches Some(x) && x <= now && x < u64::MAX),
            old(bud).n() >= c_st_lost() + x_rec(0),
        ensures
            rec_weight(final(self).view()) <= rec_weight(old(self).view()),
            final(self).wf(),
            epochs_kept(old(self).view(), final(self).view()),
            final(self).clock() == old(self).clock(),
            final(self).others_same(*old(self), k),
            final(self).store(k).next_pn_spec() == old(self).store(k).next_pn_spec(),
            final(self).store(k).issued() == old(self).store(k).issued(),
            final(self).store(k).largest_acked_spec() == old(self).store(k).largest_acked_spec(),
            final(self).store(k).mark_next_spec() == old(self).store(k).mark_next_spec(),
            exists|n: int|
                {
                    &&& #[trigger] lost_cut(old(self).store(k).ents(), old(self).store(k).largest_acked_spec()->0, now, delay, n)
                    &&& final(self).ld_did(*old(self), LdAct::Lost { k, now, q, n, mad })
                    &&& final(self).store(k).ents() == old(self).store(k).ents().skip(n)
                    &&& if n > 0 {
                        rec_step_push(old(self).view(), final(self).view(), k, true, recs_view(old(self).store(k).ents().take(n)), mad)
                    } else {
                        final(self).view() == old(self).view()
                    }
                },
            forall|k2: PacketKind| #[trigger] final(self).pieces(k2) == old(self).pieces(k2),
            old(bud).n() - final(bud).n() <= c_st_lost() + x_rec(0),
            final(bud).asked() <= old(bud).asked() + 2 * node_bytes::<SentRecord>(),
    {
        let ghost o = *self;
        let ghost c = self.clock;
        proof {
            self.lemma_wf();
        }
        match k {
            PacketKind::Initial => lost_w(&mut self.rec, &mut self.st_i, k, now, delay, mad, Ghost(c), Tracked(bud)),
            PacketKind::Handshake => lost_w(&mut self.rec, &mut self.st_h, k, now, delay, mad, Ghost(c), Tracked(bud)),
            PacketKind::OneRtt => lost_w(&mut self.rec, &mut self.st_1, k, now, delay, mad, Ghost(c), Tracked(bud)),
        }
        let ghost n = choose|n: int|
                {
                    &&& #[trigger] lost_cut(o.store(k).ents(), o.store(k).largest_acked_spec()->0, now, delay, n)
                    &&& self.store(k).ents() == o.store(k).ents().skip(n)
                    &&& if n > 0 {
                        rec_step_push(o.view(), self.view(), k, true, recs_view(o.store(k).ents().take(n)), mad)
                    } else {
                        self.view() == o.view()
                    }
                };
        proof {
            assert(0 <= n <= o.store(k).ents().len());
            o.lemma_wf();
            if n > 0 {
                lemma_cnt_push(o.view(), self.view(), k, true, recs_view(o.store(k).ents().take(n)), mad);
            }
            self.lemma_after(o, k, c, c);
            lemma_lost_pieces(o.store(k).ents(), n);
            if n > 0 {
                lemma_weight_push(o.view(), self.view(), k, true, recs_view(o.store(k).ents().take(n)), mad);
            }
            lemma_cut_pieces(*self, o, k, recs_view(self.store(k).ents()), recs_view(o.store(k).ents().take(n)), true, mad);
        }
        let ghost p = *self;
        self.ld = Ghost(self.ld@.then(LdAct::Lost { k, now, q, n, mad }, self.ld_state()));
        proof {
            self.lemma_ld_frame(p);
            self.lemma_did_pass(o, k, now, q, n, mad);
        }
    }

    /// QC6CUT6-R2: space `k`'s records after the oldest evicted to the backlog as one lost batch (`evict_w`), in O(log n): a full
    /// table's way to free slots for an owed probe, `pump_b` declaring them lost. Three where an ACK frame of `k` came, so that
    /// one poll gives up once and the packets are one lot, else one (`evict_n`): RFC 9002 §6.1 calls no packet of an
    /// unacknowledged space lost by time.
    pub fn evict_b(&mut self, k: PacketKind, mad: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).store(k).ents().len() >= 5,
            !rec_has_backlog(old(self).view()),
            probe_owed(old(self).view()),
            old(self).view().records_total + 3 > MAX_RECORDS,
            old(bud).n() >= c_st_three() + x_rec(0),
        ensures
            rec_weight(final(self).view()) <= rec_weight(old(self).view()),
            final(self).wf(),
            final(self).ld_did(*old(self), LdAct::Evicted { k, mad }),
            epochs_kept(old(self).view(), final(self).view()),
            final(self).clock() == old(self).clock(),
            final(self).others_same(*old(self), k),
            final(self).store(k).next_pn_spec() == old(self).store(k).next_pn_spec(),
            final(self).store(k).issued() == old(self).store(k).issued(),
            final(self).store(k).largest_acked_spec() == old(self).store(k).largest_acked_spec(),
            final(self).store(k).mark_next_spec() == old(self).store(k).mark_next_spec(),
            final(self).store(k).ents() == evict_ents(old(self).store(k).ents(), evict_n(old(self).ld_state(), k)),
            rec_step_push(old(self).view(), final(self).view(), k, true, recs_view(old(self).store(k).ents().subrange(1, 1 + evict_n(old(self).ld_state(), k))), mad),
            rec_has_backlog(final(self).view()),
            final(self).view().records_total == old(self).view().records_total,
            forall|k2: PacketKind| #[trigger] final(self).pieces(k2) == old(self).pieces(k2),
            old(bud).n() - final(bud).n() <= c_st_three() + x_rec(0),
            final(bud).asked() <= old(bud).asked(),
    {
        let ghost o = *self;
        let ghost c = self.clock;
        proof {
            self.lemma_wf();
        }
        let three = match k {
            PacketKind::Initial => self.st_i.largest_acked().is_some(),
            PacketKind::Handshake => self.st_h.largest_acked().is_some(),
            PacketKind::OneRtt => self.st_1.largest_acked().is_some(),
        };
        let ghost n = evict_n(self.ld_state(), k);
        proof {
            assert(self.ld_state().la[sp(k)] == self.store(k).largest_acked_spec());
            assert(n == if three { 3int } else { 1int });
        }
        match k {
            PacketKind::Initial => evict_w(&mut self.rec, &mut self.st_i, k, three, mad, Ghost(c), Tracked(bud)),
            PacketKind::Handshake => evict_w(&mut self.rec, &mut self.st_h, k, three, mad, Ghost(c), Tracked(bud)),
            PacketKind::OneRtt => evict_w(&mut self.rec, &mut self.st_1, k, three, mad, Ghost(c), Tracked(bud)),
        }
        proof {
            let one = recs_view(o.store(k).ents().subrange(1, 1 + n));
            o.lemma_wf();
            lemma_cnt_push(o.view(), self.view(), k, true, one, mad);
            self.lemma_after(o, k, c, c);
            lemma_evicted_pieces(o.store(k).ents(), n);
            lemma_weight_push(o.view(), self.view(), k, true, one, mad);
            lemma_cut_pieces(*self, o, k, recs_view(self.store(k).ents()), one, true, mad);
            assert(self.view().backlog.len() > 0);
        }
        let ghost p = *self;
        self.ld = Ghost(self.ld@.then(LdAct::Evicted { k, mad }, self.ld_state()));
        proof {
            self.lemma_ld_frame(p);
            self.lemma_did_lost(o, k, LdAct::Evicted { k, mad }, n, mad);
        }
    }

    /// The records space `k` holds (`space_count`: its store's and its live batches'), on no budget.
    pub fn space_count_core(&self, k: PacketKind) -> (r: u64)
        requires
            self.wf(),
        ensures
            r as nat == self.view().space_count[sp(k)],
    {
        self.rec.space_count_of(k)
    }

    /// Whether space `k` was never discarded (`discard_b`'s once-only premise; the 1-RTT space's discard at Closed, N8).
    pub fn space_live(&self, k: PacketKind) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == (self.view().space_gen[sp(k)] == 0),
    {
        self.rec.space_live(k)
    }

    /// D11 (RFC 9002 §6.4): space `k`'s keys discarded, once: its store moves to the teardown in O(1), and the space
    /// holds no piece after (`pieces`: its store is empty and its batches are stale), the others the same.
    pub fn discard_b(&mut self, k: PacketKind, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
                old(self).view().space_gen[sp(k)] == 0,
            old(bud).n() >= x_rec(0),
        ensures
            rec_weight(final(self).view()) <= rec_weight(old(self).view()),
            final(self).wf(),
            final(self).ld_did(*old(self), LdAct::Discard { k }),
            epochs_kept(old(self).view(), final(self).view()),
            final(self).clock() == old(self).clock(),
            final(self).others_same(*old(self), k),
            rec_step_discard(old(self).view(), final(self).view(), k, old(self).store(k).ents().len()),
            final(self).store(k).ents().len() == 0,
            final(self).store(k).next_pn_spec() == old(self).store(k).next_pn_spec(),
            final(self).store(k).issued() == old(self).store(k).issued(),
            final(self).store(k).largest_acked_spec() == old(self).store(k).largest_acked_spec(),
            final(self).pieces(k) == Multiset::<PieceKey>::empty(),
            forall|k2: PacketKind| sp(k2) != sp(k) ==> #[trigger] final(self).pieces(k2) == old(self).pieces(k2),
            old(bud).n() - final(bud).n() <= x_rec(0),
            final(bud).asked() <= old(bud).asked(),
    {
        proof {
            lemma_rec_cost_values();
        }
        // `Recovery::on_discard`'s charge: the call and its pass over at most `MAX_PATHS` slots.
        tick(Tracked(bud), (1 + crate::path::MAX_PATHS) as u64);
        self.discard_core(k);
    }

    /// `discard_b`'s work, on no budget: for `discard_b`, which charges it, and the pre-cutover chain's discard, which
    /// charges nothing (ruling QC6A2-R2; QC-6b deletes that caller).
    pub fn discard_core(&mut self, k: PacketKind)
        requires
            old(self).wf(),
                old(self).view().space_gen[sp(k)] == 0,
        ensures
            rec_weight(final(self).view()) <= rec_weight(old(self).view()),
            final(self).wf(),
            final(self).ld_did(*old(self), LdAct::Discard { k }),
            epochs_kept(old(self).view(), final(self).view()),
            final(self).clock() == old(self).clock(),
            final(self).others_same(*old(self), k),
            rec_step_discard(old(self).view(), final(self).view(), k, old(self).store(k).ents().len()),
            final(self).store(k).ents().len() == 0,
            final(self).store(k).next_pn_spec() == old(self).store(k).next_pn_spec(),
            final(self).store(k).issued() == old(self).store(k).issued(),
            final(self).store(k).largest_acked_spec() == old(self).store(k).largest_acked_spec(),
            final(self).pieces(k) == Multiset::<PieceKey>::empty(),
            forall|k2: PacketKind| sp(k2) != sp(k) ==> #[trigger] final(self).pieces(k2) == old(self).pieces(k2),
    {
        let ghost o = *self;
        let ghost c = self.clock;
        proof {
            self.lemma_wf();
        }
        match k {
            PacketKind::Initial => discard_w(&mut self.rec, &mut self.st_i, k, Ghost(c)),
            PacketKind::Handshake => discard_w(&mut self.rec, &mut self.st_h, k, Ghost(c)),
            PacketKind::OneRtt => discard_w(&mut self.rec, &mut self.st_1, k, Ghost(c)),
        }
        proof {
            o.lemma_wf();
            assert(recs_view(o.store(k).ents()).len() == o.store(k).ents().len());
            lemma_cnt_discard(o.view(), self.view(), k, o.store(k).ents().len());
            self.lemma_after(o, k, c, c);
            self.lemma_discard_pieces(o, k);
            lemma_weight_discard(o.view(), self.view(), k, o.store(k).ents().len());
        }
        let ghost p = *self;
        self.ld = Ghost(self.ld@.then(LdAct::Discard { k }, self.ld_state()));
        proof {
            self.lemma_ld_frame(p);
            self.lemma_did_discard(o, k);
        }
    }

    /// After a discard of space `k`: its pieces none, the other spaces' as before.
    proof fn lemma_discard_pieces(&self, o: RecSpaces, k: PacketKind)
        requires
            o.wf(),
                o.view().space_gen[sp(k)] == 0,
            rec_step_discard(o.view(), self.view(), k, o.store(k).ents().len()),
            self.store(k).ents().len() == 0,
            self.others_same(o, k),
        ensures
            self.pieces(k) == Multiset::<PieceKey>::empty(),
            forall|k2: PacketKind| sp(k2) != sp(k) ==> #[trigger] self.pieces(k2) == o.pieces(k2),
    {
        let v = o.view();
        let w = self.view();
        let i = sp(k);
        o.lemma_wf();
        lemma_desc_pieces_empty();
        assert(w.backlog == v.backlog);
        assert(w.space_gen == v.space_gen.update(i, 1));
        lemma_bl_pieces_gen(v.backlog, v.space_gen, i);
        assert(recs_view(self.store(k).ents()) =~= Seq::<SpecRecord>::empty());
        assert(Multiset::<PieceKey>::empty().add(Multiset::<PieceKey>::empty()) =~= Multiset::<PieceKey>::empty());
        assert forall|k2: PacketKind| sp(k2) != sp(k) implies #[trigger] self.pieces(k2) == o.pieces(k2) by {
            assert(self.store(k2) == o.store(k2));
        }
    }

    /// D18: one step of the backlog at `now`: the record it processed (acknowledged `false`, lost `true`), whose frames
    /// the connection reports. Every store's tie holds after.
    pub fn pump_b(&mut self, mad: u64, now: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<(bool, PacketKind, SentRecord)>)
        requires
            old(self).wf(),
            // The connection pumps at the latest send's time.
            now == old(self).clock(),
            old(bud).n() >= x_rec(2),
        ensures
            final(self).wf(),
            final(self).ld_did(*old(self), LdAct::Pump { mad, now }),
            epochs_kept(old(self).view(), final(self).view()),
            final(self).clock() == old(self).clock(),
            forall|k: PacketKind| #[trigger] final(self).store(k) == old(self).store(k),
            rec_step_pump(old(self).view(), final(self).view(), mad, now),
            match (r, pump_report(old(self).view())) {
                (None, None) => true,
                (Some((l, k, p)), Some((l2, rec))) => l == l2 && rec_matches(p, rec) && p.rec_ok()
                    && sp(k) == old(self).view().backlog[0].space,
                _ => false,
            },
            rec_has_backlog(old(self).view()) ==> rec_measure(final(self).view()) < rec_measure(old(self).view()),
            match r {
                None => forall|k: PacketKind| #[trigger] final(self).pieces(k) == old(self).pieces(k),
                Some((_, k0, p)) => {
                    &&& final(self).pieces(k0).add(desc_pieces(p.frames@)) == old(self).pieces(k0)
                    &&& forall|k: PacketKind| sp(k) != sp(k0) ==> #[trigger] final(self).pieces(k) == old(self).pieces(k)
                },
            },
            final(self).view().space_gen == old(self).view().space_gen,
            final(self).view().loss_time == old(self).view().loss_time,
            final(self).view().cc.dom() == old(self).view().cc.dom(),
            rec_weight(final(self).view()) <= rec_weight(old(self).view()),
            rec_has_backlog(old(self).view()) ==> rec_weight(final(self).view()) < rec_weight(old(self).view()),
            // QC6CUT6-R1: a step with work frees exactly one record.
            rec_has_backlog(old(self).view()) ==> final(self).view().records_total + 1 == old(self).view().records_total,
            !rec_has_backlog(old(self).view()) ==> final(self).view() == old(self).view(),
            old(bud).n() - final(bud).n() <= x_rec(2),
            final(bud).asked() <= old(bud).asked(),
    {
        let ghost v = self.rec.v();
        let ghost o = *self;
        proof {
            self.lemma_wf();
        }
        let r = self.rec.pump_step_sp(mad, now, Tracked(bud));
        proof {
            lemma_pump_link(v, self.rec.v(), mad, now);
            assert(store_link(self.rec.v(), PacketKind::Initial, recs_view(self.st_i.ents())));
            assert(store_link(self.rec.v(), PacketKind::Handshake, recs_view(self.st_h.ents())));
            assert(store_link(self.rec.v(), PacketKind::OneRtt, recs_view(self.st_1.ents())));
            lemma_pump_pieces(o, *self, mad, now);
            lemma_pump_dom(o.view(), self.view(), mad, now);
            lemma_pump_epochs(o.view(), self.view(), mad, now);
            lemma_pump_lt(o.view(), self.view(), mad, now);
            if rec_has_backlog(o.view()) {
                lemma_weight_pump(o.view(), self.view(), mad, now);
                lemma_cnt_pump(o.view(), self.view(), mad, now);
            } else {
                assert(self.view() == o.view());
            }
        }
        let ghost p = *self;
        self.ld = Ghost(self.ld@.then(LdAct::Pump { mad, now }, self.ld_state()));
        proof {
            self.lemma_ld_frame(p);
            o.lemma_ld_state();
            self.lemma_did_rec(o, LdAct::Pump { mad, now });
        }
        match r {
            Some((l, i, p)) => {
                let k = if i == 0 {
                    PacketKind::Initial
                } else if i == 1 {
                    PacketKind::Handshake
                } else {
                    PacketKind::OneRtt
                };
                Some((l, k, p))
            },
            None => None,
        }
    }

    /// D5: an RTT sample of space `k` on path `q` at `now` (no earlier than every send).
    pub fn on_sample_b(
        &mut self,
        k: PacketKind,
        q: PathId,
        latest: u64,
        ack_delay: u64,
        mad: u64,
        now: u64,
        Ghost(s): Ghost<SpecRecord>,
        Tracked(bud): Tracked<&mut Budget>,
    )
        requires
            old(self).wf(),
            old(self).view().rtt.contains_key(q),
            old(self).clock() <= now,
            // `s`: the acknowledged packet the sample is of (§5.1), of its path's current epoch (RFC 9000 §9.4).
            acked_in(old(self).view(), k, s),
            s.path == q,
            s.epoch == old(self).view().cc[q].epoch,
            latest == sub0(now, s.time),
            old(bud).n() >= x_rec(0),
        ensures
            rec_weight(final(self).view()) <= rec_weight(old(self).view()),
            final(self).wf(),
            final(self).ld_did(*old(self), LdAct::Sample { k, r: s, ack_delay, mad, now }),
            epochs_kept(old(self).view(), final(self).view()),
            final(self).clock() == old(self).clock(),
            forall|k2: PacketKind| #[trigger] final(self).store(k2) == old(self).store(k2),
            rec_step_sample(old(self).view(), final(self).view(), k, q, latest, ack_delay, mad, now),
            forall|k2: PacketKind| #[trigger] final(self).pieces(k2) == old(self).pieces(k2),
            old(bud).n() - final(bud).n() <= x_rec(0),
            final(bud).asked() <= old(bud).asked(),
    {
        let ghost v = self.rec.v();
        let ghost o = *self;
        proof {
            self.lemma_wf();
            lemma_sample_req(v, q, self.clock, now);
        }
        self.rec.on_ack_sample(k, q, latest, ack_delay, mad, now, Tracked(bud));
        proof {
            let w = self.rec.v();
            assert(acct_kept(v, w));
            lemma_acct_kept(v, w, PacketKind::Initial, recs_view(self.st_i.ents()), self.clock);
            lemma_acct_kept(v, w, PacketKind::Handshake, recs_view(self.st_h.ents()), self.clock);
            lemma_acct_kept(v, w, PacketKind::OneRtt, recs_view(self.st_1.ents()), self.clock);
        }
        let ghost p = *self;
        self.ld = Ghost(self.ld@.then(LdAct::Sample { k, r: s, ack_delay, mad, now }, self.ld_state()));
        proof {
            self.lemma_ld_frame(p);
            o.lemma_ld_state();
            self.lemma_did_rec(o, LdAct::Sample { k, r: s, ack_delay, mad, now });
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
    //# The PTO backoff factor is reset when an acknowledgment is received,
    //# except in the following case.
    /// RFC 9002 A.7 (`pto_count = 0` on an ACK that newly acknowledges a packet): `Recovery::on_ack_newly` on the
    /// spaces, which keeps every store and piece.
    pub fn on_ack_newly_b(&mut self, k: PacketKind, now: u64, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            newly(old(self).ld().steps, k),
            old(bud).n() >= x_rec(0),
        ensures
            rec_weight(final(self).view()) <= rec_weight(old(self).view()),
            final(self).wf(),
            final(self).ld_did(*old(self), LdAct::Newly { k, now }),
            epochs_kept(old(self).view(), final(self).view()),
            final(self).clock() == old(self).clock(),
            forall|k2: PacketKind| #[trigger] final(self).store(k2) == old(self).store(k2),
            rec_step_newly(old(self).view(), final(self).view(), k, now),
            forall|k2: PacketKind| #[trigger] final(self).pieces(k2) == old(self).pieces(k2),
            old(bud).n() - final(bud).n() <= x_rec(0),
            final(bud).asked() <= old(bud).asked(),
    {
        let ghost v = self.rec.v();
        let ghost o = *self;
        proof {
            self.lemma_wf();
        }
        self.rec.on_ack_newly(k, now, Tracked(bud));
        proof {
            let w = self.rec.v();
            assert(acct_kept(v, w));
            lemma_acct_kept(v, w, PacketKind::Initial, recs_view(self.st_i.ents()), self.clock);
            lemma_acct_kept(v, w, PacketKind::Handshake, recs_view(self.st_h.ents()), self.clock);
            lemma_acct_kept(v, w, PacketKind::OneRtt, recs_view(self.st_1.ents()), self.clock);
        }
        let ghost p = *self;
        self.ld = Ghost(self.ld@.then(LdAct::Newly { k, now }, self.ld_state()));
        proof {
            self.lemma_ld_frame(p);
            o.lemma_ld_state();
            self.lemma_did_rec(o, LdAct::Newly { k, now });
        }
    }

    /// D13: a path slot for `q`, once `Paths` adds it (one that replaces an evicted path keeps its slot), on no budget:
    /// `Recovery::add_path`'s work, the shared admit step's (QC6A2-R2; its O(1) is `x_rec(0)`).
    pub fn add_path_core(&mut self, q: PathId)
        requires
            old(self).wf(),
            !old(self).view().cc.contains_key(q),
            old(self).view().cc.dom().len() < crate::path::MAX_PATHS,
        ensures
            rec_weight(final(self).view()) <= rec_weight(old(self).view()),
            final(self).wf(),
            final(self).ld_did(*old(self), LdAct::Path { q }),
            final(self).clock() == old(self).clock(),
            forall|k2: PacketKind| #[trigger] final(self).store(k2) == old(self).store(k2),
            rec_step_add_path(old(self).view(), final(self).view(), q),
            forall|k: PacketKind| #[trigger] final(self).pieces(k) == old(self).pieces(k),
            final(self).view().cc.dom() == old(self).view().cc.dom().insert(q),
            final(self).view().space_gen == old(self).view().space_gen,
    {
        let ghost v = self.rec.v();
        let ghost o = *self;
        proof {
            self.lemma_wf();
        }
        self.rec.add_path_core(q);
        proof {
            let w = self.rec.v();
            assert(acct_kept(v, w));
            lemma_acct_kept(v, w, PacketKind::Initial, recs_view(self.st_i.ents()), self.clock);
            lemma_acct_kept(v, w, PacketKind::Handshake, recs_view(self.st_h.ents()), self.clock);
            lemma_acct_kept(v, w, PacketKind::OneRtt, recs_view(self.st_1.ents()), self.clock);
            assert(w.cc.dom() =~= v.cc.dom().insert(q));
            assert(w.backlog == v.backlog && w.space_gen == v.space_gen);
        }
        let ghost p = *self;
        self.ld = Ghost(self.ld@.then(LdAct::Path { q }, self.ld_state()));
        proof {
            self.lemma_ld_frame(p);
            o.lemma_ld_state();
            self.lemma_did_rec(o, LdAct::Path { q });
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9000#section-9.4
    //# On confirming a peer's ownership of its new address, an endpoint MUST
    //# immediately reset the congestion controller and round-trip time
    //# estimator for the new path to initial values
    /// D13: path `q` validated: `Recovery::on_path_validated` (its RTT estimator and controller back to their initial
    /// values in a new epoch, bytes in flight kept); no record changes.
    pub fn on_path_validated_b(&mut self, q: PathId, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).view().cc.contains_key(q),
            old(self).view().cc[q].epoch < u32::MAX,
            old(bud).n() >= x_rec(0),
        ensures
            rec_weight(final(self).view()) <= rec_weight(old(self).view()),
            final(self).wf(),
            final(self).ld_did(*old(self), LdAct::Reset { q }),
            final(self).clock() == old(self).clock(),
            forall|k2: PacketKind| #[trigger] final(self).store(k2) == old(self).store(k2),
            rec_step_validated(old(self).view(), final(self).view(), q),
            forall|k2: PacketKind| #[trigger] final(self).pieces(k2) == old(self).pieces(k2),
            old(bud).n() - final(bud).n() <= x_rec(0),
            final(bud).asked() <= old(bud).asked(),
    {
        let ghost v = self.rec.v();
        let ghost o = *self;
        proof {
            self.lemma_wf();
        }
        self.rec.on_path_validated(q, Tracked(bud));
        proof {
            let w = self.rec.v();
            assert(acct_kept(v, w));
            lemma_acct_kept(v, w, PacketKind::Initial, recs_view(self.st_i.ents()), self.clock);
            lemma_acct_kept(v, w, PacketKind::Handshake, recs_view(self.st_h.ents()), self.clock);
            lemma_acct_kept(v, w, PacketKind::OneRtt, recs_view(self.st_1.ents()), self.clock);
        }
        let ghost p = *self;
        self.ld = Ghost(self.ld@.then(LdAct::Reset { q }, self.ld_state()));
        proof {
            self.lemma_ld_frame(p);
            o.lemma_ld_state();
            self.lemma_did_rec(o, LdAct::Reset { q });
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9002#section-6.2
    //# A PTO timer expiration event does not indicate packet loss and MUST
    //# NOT cause prior unacknowledged packets to be marked as lost.
    /// D7: space `k`'s PTO fired (`others[j]`: space `j` owes a probe too): the backoff doubles and probes are owed
    /// (§6.2.1, §6.2.4); no record changes, so the call has no term per record in flight.
    pub fn on_pto_fired_b(&mut self, k: PacketKind, others: [bool; 3], Ghost(e): Ghost<LdEnv>, Ghost(t): Ghost<u64>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            // Once the handshake is complete no other space is in use.
            e.live[2] ==> old(self).view().space_gen[0] > 0 && old(self).view().space_gen[1] > 0,
            // The timer's PTO is due at `t`, and no space has a loss time (§6.2.1).
            rfc_loss_time_and_space(old(self).view(), e) is None,
            rfc_pto_time_and_space(old(self).view(), e) matches Some(x) && x.0 <= t && x.1 == k,
            others@ == rfc_probe_spaces(old(self).view(), e),
            old(bud).n() >= x_rec(0),
        ensures
            rec_weight(final(self).view()) <= rec_weight(old(self).view()),
            final(self).wf(),
            final(self).ld_did(*old(self), LdAct::Pto { e, t }),
            epochs_kept(old(self).view(), final(self).view()),
            final(self).clock() == old(self).clock(),
            forall|k2: PacketKind| #[trigger] final(self).store(k2) == old(self).store(k2),
            rec_step_pto_fired(old(self).view(), final(self).view(), k, others@),
            forall|k2: PacketKind| #[trigger] final(self).pieces(k2) == old(self).pieces(k2),
            old(bud).n() - final(bud).n() <= x_rec(0),
            final(bud).asked() <= old(bud).asked(),
    {
        let ghost v = self.rec.v();
        let ghost o = *self;
        proof {
            self.lemma_wf();
        }
        self.rec.on_pto_fired(k, others, Tracked(bud));
        proof {
            let w = self.rec.v();
            assert(acct_kept(v, w));
            lemma_acct_kept(v, w, PacketKind::Initial, recs_view(self.st_i.ents()), self.clock);
            lemma_acct_kept(v, w, PacketKind::Handshake, recs_view(self.st_h.ents()), self.clock);
            lemma_acct_kept(v, w, PacketKind::OneRtt, recs_view(self.st_1.ents()), self.clock);
        }
        let ghost p = *self;
        self.ld = Ghost(self.ld@.then(LdAct::Pto { e, t }, self.ld_state()));
        proof {
            self.lemma_ld_frame(p);
            o.lemma_ld_state();
            self.lemma_did_rec(o, LdAct::Pto { e, t });
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9002#section-7.7
    //# Senders MUST either use pacing or limit such bursts.
    /// OD3: a new burst allowance (an authenticated packet processed, or the loss detection timer declared a loss or a PTO). O(1).
    pub fn burst_reset_b(&mut self, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(bud).n() >= x_rec(0),
        ensures
            rec_weight(final(self).view()) == rec_weight(old(self).view()),
            final(self).wf(),
            final(self).ld_did(*old(self), LdAct::Burst),
            epochs_kept(old(self).view(), final(self).view()),
            final(self).clock() == old(self).clock(),
            forall|k2: PacketKind| #[trigger] final(self).store(k2) == old(self).store(k2),
            rec_step_burst_reset(old(self).view(), final(self).view()),
            forall|full: bool| #[trigger] burst_ok(final(self).view(), full),
            forall|k2: PacketKind| #[trigger] final(self).pieces(k2) == old(self).pieces(k2),
            old(bud).n() - final(bud).n() <= x_rec(0),
            final(bud).asked() <= old(bud).asked(),
    {
        let ghost v = self.rec.v();
        let ghost o = *self;
        proof {
            self.lemma_wf();
        }
        self.rec.burst_reset(Tracked(bud));
        proof {
            let w = self.rec.v();
            lemma_burst_open(w);
            assert(acct_kept(v, w));
            lemma_acct_kept(v, w, PacketKind::Initial, recs_view(self.st_i.ents()), self.clock);
            lemma_acct_kept(v, w, PacketKind::Handshake, recs_view(self.st_h.ents()), self.clock);
            lemma_acct_kept(v, w, PacketKind::OneRtt, recs_view(self.st_1.ents()), self.clock);
        }
        let ghost p = *self;
        self.ld = Ghost(self.ld@.then(LdAct::Burst, self.ld_state()));
        proof {
            self.lemma_ld_frame(p);
            o.lemma_ld_state();
            self.lemma_did_rec(o, LdAct::Burst);
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9002#section-7.8
    //# When this occurs, the congestion window
    //# SHOULD NOT be increased in either slow start or congestion avoidance.
    /// Every path but `on` marked application limited: none of them is sent data, so none fills its window. O(paths).
    pub fn lapse_b(&mut self, on: PathId, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(bud).n() >= x_rec(0),
        ensures
            final(self).wf(),
            final(self).ld_did(*old(self), LdAct::Lapse { on }),
            epochs_kept(old(self).view(), final(self).view()),
            final(self).clock() == old(self).clock(),
            forall|k2: PacketKind| #[trigger] final(self).store(k2) == old(self).store(k2),
            forall|k2: PacketKind| #[trigger] final(self).pieces(k2) == old(self).pieces(k2),
            rec_step_lapse(old(self).view(), final(self).view(), on),
            old(bud).n() - final(bud).n() <= crate::path::MAX_PATHS,
            final(bud).asked() <= old(bud).asked(),
    {
        let ghost v = self.rec.v();
        let ghost o = *self;
        proof {
            self.lemma_wf();
        }
        self.rec.lapse(on, Tracked(bud));
        proof {
            let w = self.rec.v();
            assert(acct_kept(v, w));
            lemma_acct_kept(v, w, PacketKind::Initial, recs_view(self.st_i.ents()), self.clock);
            lemma_acct_kept(v, w, PacketKind::Handshake, recs_view(self.st_h.ents()), self.clock);
            lemma_acct_kept(v, w, PacketKind::OneRtt, recs_view(self.st_1.ents()), self.clock);
        }
        let ghost p = *self;
        self.ld = Ghost(self.ld@.then(LdAct::Lapse { on }, self.ld_state()));
        proof {
            self.lemma_ld_frame(p);
            o.lemma_ld_state();
            self.lemma_did_rec(o, LdAct::Lapse { on });
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9002#section-7.8
    //# When this occurs, the congestion window
    //# SHOULD NOT be increased in either slow start or congestion avoidance.
    /// Path `q` marked application limited iff its window is underutilized (`cc_on_acked` then keeps the window). O(1).
    pub fn mark_limited_b(&mut self, q: PathId, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).view().cc.contains_key(q),
            old(bud).n() >= x_rec(0) + crate::path::MAX_PATHS + 1,
        ensures
            final(self).wf(),
            final(self).ld_did(*old(self), LdAct::Limited { q }),
            epochs_kept(old(self).view(), final(self).view()),
            final(self).clock() == old(self).clock(),
            forall|k2: PacketKind| #[trigger] final(self).store(k2) == old(self).store(k2),
            forall|k2: PacketKind| #[trigger] final(self).pieces(k2) == old(self).pieces(k2),
            rec_step_app_limited(old(self).view(), final(self).view(), q, under_used(old(self).view(), q)),
            rec_limited(final(self).view(), q),
            old(bud).n() - final(bud).n() <= 2 * crate::path::MAX_PATHS + 2,
            final(bud).asked() <= old(bud).asked(),
    {
        let ghost v = self.rec.v();
        let ghost o = *self;
        proof {
            self.lemma_wf();
        }
        let limited = self.rec.under_used_b(q, Tracked(bud));
        self.rec.set_app_limited(q, limited, Tracked(bud));
        proof {
            let w = self.rec.v();
            assert(acct_kept(v, w));
            lemma_acct_kept(v, w, PacketKind::Initial, recs_view(self.st_i.ents()), self.clock);
            lemma_acct_kept(v, w, PacketKind::Handshake, recs_view(self.st_h.ents()), self.clock);
            lemma_acct_kept(v, w, PacketKind::OneRtt, recs_view(self.st_1.ents()), self.clock);
        }
        let ghost p = *self;
        self.ld = Ghost(self.ld@.then(LdAct::Limited { q }, self.ld_state()));
        proof {
            self.lemma_ld_frame(p);
            o.lemma_ld_state();
            self.lemma_did_rec(o, LdAct::Limited { q });
        }
    }

    /// A space's records in flight are the ones its store holds.
    pub proof fn lemma_flight_store(&self, k: PacketKind)
        requires
            self.wf(),
        ensures
            rec_flight(self.view(), k) == (self.store(k).ents().len() > 0),
    {
        self.lemma_wf();
        assert(store_link(self.view(), k, recs_view(self.store(k).ents())));
        assert(recs_view(self.store(k).ents()).len() == self.store(k).ents().len());
    }

    /// An op that opens no allowance and empties no store keeps the burst gate live.
    pub proof fn lemma_burst_stores(a: RecSpaces, b: RecSpaces)
        requires
            a.wf(),
            b.wf(),
            b.view().burst_sent <= a.view().burst_sent,
            forall|k: PacketKind| #[trigger] a.store(k).ents().len() > 0 ==> b.store(k).ents().len() > 0,
        ensures
            burst_kept(a.view(), b.view()),
    {
        assert forall|k: PacketKind| #[trigger] rec_flight(a.view(), k) implies rec_flight(b.view(), k) by {
            a.lemma_flight_store(k);
            b.lemma_flight_store(k);
        }
        lemma_burst_flight(a.view(), b.view());
    }

    /// `loss_time_of` space `k`'s store, read and not set.
    pub fn loss_time_peek_b(&self, k: PacketKind, delay: u64, Tracked(bud): Tracked<&mut Budget>) -> (t: Option<u64>)
        requires
            self.wf(),
            old(bud).n() >= c_st_first(),
        ensures
            t == loss_time_of(self.store(k), delay),
            old(bud).n() - final(bud).n() <= c_st_first(),
            final(bud).asked() <= old(bud).asked(),
    {
        proof {
            self.lemma_wf();
        }
        let (f, la) = match k {
            PacketKind::Initial => (self.st_i.first_b(Tracked(bud)), self.st_i.largest_acked()),
            PacketKind::Handshake => (self.st_h.first_b(Tracked(bud)), self.st_h.largest_acked()),
            PacketKind::OneRtt => (self.st_1.first_b(Tracked(bud)), self.st_1.largest_acked()),
        };
        match (f, la) {
            (Some((pn, time)), Some(l)) => if pn < l {
                Some(if time > u64::MAX - delay { u64::MAX } else { time + delay })
            } else {
                None
            },
            _ => None,
        }
    }

    //= https://www.rfc-editor.org/rfc/rfc9002#section-6.1.2
    //# If packets sent prior to the largest acknowledged packet cannot yet
    //# be declared lost, then a timer SHOULD be set for the remaining time.
    /// D6: space `k`'s loss time set from its store (after `on_lost_b`), in O(log n).
    pub fn loss_time_b(&mut self, k: PacketKind, delay: u64, Ghost(q): Ghost<PathId>, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self).view().rtt.contains_key(q),
            delay == loss_delay_spec(old(self).view().rtt[q]),
            ready(old(self).ld().steps, LdAct::LossTime { k, q }),
            old(bud).n() >= c_st_first() + x_rec(0),
        ensures
            rec_weight(final(self).view()) <= rec_weight(old(self).view()),
            final(self).wf(),
            final(self).ld_did(*old(self), LdAct::LossTime { k, q }),
            epochs_kept(old(self).view(), final(self).view()),
            final(self).clock() == old(self).clock(),
            forall|k2: PacketKind| #[trigger] final(self).store(k2) == old(self).store(k2),
            rec_step_loss_time(old(self).view(), final(self).view(), k, loss_time_of(old(self).store(k), delay)),
            forall|k2: PacketKind| #[trigger] final(self).pieces(k2) == old(self).pieces(k2),
            old(bud).n() - final(bud).n() <= c_st_first() + x_rec(0),
            final(bud).asked() <= old(bud).asked(),
    {
        let ghost v = self.rec.v();
        let ghost o = *self;
        proof {
            self.lemma_wf();
        }
        let t = self.loss_time_peek_b(k, delay, Tracked(bud));
        self.rec.set_loss_time(k, t, Tracked(bud));
        proof {
            let w = self.rec.v();
            assert(acct_kept(v, w));
            lemma_acct_kept(v, w, PacketKind::Initial, recs_view(self.st_i.ents()), self.clock);
            lemma_acct_kept(v, w, PacketKind::Handshake, recs_view(self.st_h.ents()), self.clock);
            lemma_acct_kept(v, w, PacketKind::OneRtt, recs_view(self.st_1.ents()), self.clock);
        }
        let ghost p = *self;
        self.ld = Ghost(self.ld@.then(LdAct::LossTime { k, q }, self.ld_state()));
        proof {
            self.lemma_ld_frame(p);
            o.lemma_wf();
            self.lemma_did_loss_time(o, k, q);
        }
    }

    /// Space `k`'s pieces in flight held here: its store's records' and its live batches' unprocessed records'.
    pub closed spec fn pieces(&self, k: PacketKind) -> Multiset<PieceKey> {
        recs_pieces(recs_view(self.store(k).ents())).add(bl_pieces_s(self.rec.v().backlog, self.rec.v().space_gen, sp(k) as nat))
    }

    pub proof fn lemma_pieces_def(&self, k: PacketKind)
        ensures
            self.pieces(k) == recs_pieces(recs_view(self.store(k).ents())).add(bl_pieces_s(self.view().backlog, self.view().space_gen, sp(k) as nat)),
    {
    }

    /// A fresh state (empty stores, empty backlog) holds no piece.
    pub proof fn lemma_pieces_fresh(&self)
        requires
            forall|k: PacketKind| (#[trigger] self.store(k)).ents().len() == 0,
            self.view().backlog.len() == 0,
        ensures
            forall|k: PacketKind| #[trigger] self.pieces(k) == Multiset::<PieceKey>::empty(),
    {
        lemma_desc_pieces_empty();
        assert forall|k: PacketKind| #[trigger] self.pieces(k) == Multiset::<PieceKey>::empty() by {
            assert(recs_view(self.store(k).ents()) =~= Seq::<SpecRecord>::empty());
            assert(self.rec.v().backlog =~= Seq::<SpecRecBatch>::empty());
            assert(Multiset::<PieceKey>::empty().add(Multiset::<PieceKey>::empty()) =~= Multiset::<PieceKey>::empty());
        }
    }

    /// Space `k`'s store's largest acknowledged packet number (O(1)).
    /// Space `k`'s next packet number (RFC 9000 §12.3), O(1).
    pub fn next_pn_core(&self, k: PacketKind) -> (r: u64)
        ensures
            r == self.store(k).next_pn_spec(),
    {
        match k {
            PacketKind::Initial => self.st_i.next_pn(),
            PacketKind::Handshake => self.st_h.next_pn(),
            PacketKind::OneRtt => self.st_1.next_pn(),
        }
    }

    pub fn largest_acked_core(&self, k: PacketKind) -> (r: Option<u64>)
        ensures
            r == self.store(k).largest_acked_spec(),
    {
        match k {
            PacketKind::Initial => self.st_i.largest_acked(),
            PacketKind::Handshake => self.st_h.largest_acked(),
            PacketKind::OneRtt => self.st_1.largest_acked(),
        }
    }

    /// What space `k` gives the loss detection timer (RFC 9002 A.8) on `active`, on no budget: its loss time (a saturated
    /// one is none), and its PTO deadline, None with no record of `k` in its store (the backlog's are out of flight) or a
    /// probe of `k` owed. Which of the spaces' times the one timer runs to is the caller's (`api::ld_timer`). O(1)
    /// (`Recovery::timer_core`).
    pub fn timer_core(&self, k: PacketKind, active: PathId, mad: u64) -> (r: (Option<u64>, Option<u64>))
        requires
            self.wf(),
            self.view().rtt.contains_key(active),
        ensures
            r.0 == (match self.view().loss_time[sp(k)] {
                Some(t) => if t < u64::MAX { Some(t) } else { None },
                None => None,
            }),
            r.1 == (if rec_flight(self.view(), k) && self.view().probes_owed[sp(k)] == 0 {
                Some(crate::recovery::sat_add(self.view().last_sent[sp(k)], pto_period_spec(self.view(), active, k, mad)))
            } else {
                None
            }),
    {
        proof {
            self.lemma_wf();
            self.lemma_flight_store(k);
        }
        let empty = self.store_empty_core(k);
        let (lt, ls, owed, p) = self.rec.timer_core(k, active, mad);
        let loss = match lt {
            Some(t) => if t < u64::MAX { Some(t) } else { None },
            None => None,
        };
        (loss, if empty || owed { None } else { Some(ls.saturating_add(p)) })
    }

    /// Path `q`'s slot epoch (`Recovery::epoch_core`), the one a record sent on `q` is stamped with.
    pub fn epoch_core(&self, q: PathId) -> (r: u32)
        requires
            self.wf(),
            self.view().cc.contains_key(q),
        ensures
            r == self.view().cc[q].epoch,
    {
        self.rec.epoch_core(q)
    }

    /// QC6CUT5-R4: whether any space owes a probe, and whether fewer than three records can be taken
    /// (`Recovery::room_state_core`).
    pub fn room_state_core(&self) -> (r: (bool, bool))
        requires
            self.wf(),
        ensures
            r.0 == (self.view().probes_owed[0] > 0 || self.view().probes_owed[1] > 0 || self.view().probes_owed[2] > 0),
            r.1 == (self.view().records_total + 3 > MAX_RECORDS),
    {
        self.rec.room_state_core()
    }

    /// Whether space `k`'s store holds no record, on no budget (`SentStore::is_empty`).
    pub fn store_empty_core(&self, k: PacketKind) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == (self.store(k).ents().len() == 0),
    {
        match k {
            PacketKind::Initial => self.st_i.is_empty(),
            PacketKind::Handshake => self.st_h.is_empty(),
            PacketKind::OneRtt => self.st_1.is_empty(),
        }
    }

    /// Whether space `k` counts at least five records, on no budget (`Recovery::has_five_core`).
    pub fn has_five_core(&self, k: PacketKind) -> (r: bool)
        requires
            self.wf(),
        ensures
            r == (self.view().space_count[sp(k)] >= 5),
    {
        self.rec.has_five_core(k)
    }

    /// Whether space `k` owes a probe, and whether a record can be taken once `n` more are
    /// (`Recovery::probe_state_core`).
    pub fn probe_state_core(&self, k: PacketKind, n: u64, top: bool) -> (r: (bool, bool))
        requires
            self.wf(),
            n <= 3,
        ensures
            r.0 == (self.view().probes_owed[sp(k)] > 0),
            r.1 == (self.view().records_total + n < if r.0 || top { MAX_RECORDS } else { N_DATA }),
    {
        self.rec.probe_state_core(k, n, top)
    }

    /// The recovery state, for its `&self` queries (`window_room`, `probe_ok`, `loss_delay`, `pto_period`,
    /// `has_backlog`).
    pub fn rec(&self) -> (r: &Recovery)
        ensures
            r.v() == self.view(),
            self.wf() ==> r.wf_r(),
    {
        &self.rec
    }
}

} // verus!

//! Why a packet number is refused, by the two logs alone: the packets processed (`SpecConn::rx_log`) and the datagrams sent
//! (`out_log`). A number was processed before; or it lies below a minimum that rose over `MAX_ACK_RANGES` separate runs of numbers
//! processed (RFC 9000 §12.3), then or earlier; or the record is held for an ACK (`awaits_ack`). `rec_tied` ties the record to the
//! logs over the run, and `lemma_refused_why` reads the reason off it.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::ack::ack_contains;
use crate::ack_runs::*;
use crate::ack_track::RecvPns;
use crate::api_spec::acks::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_vocab::v_count_ch;
#[cfg(verus_keep_ghost)]
use crate::cid::{local_has_cid, LocalCids, LocalEntry};
use crate::codes::*;
#[cfg(verus_keep_ghost)]
use crate::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use crate::conn::{ack_tells, acks_told, conn_counted, conn_marked, frame_moves, frame_runs, frames_run, gate_moves, has_ack, marks_from, marks_run, no_room,
    owed_ch, packet_runs, packet_settles, packet_taken, rxq_of, RxQ};
#[cfg(verus_keep_ghost)]
use crate::datagram::{PathId, SpecOutDatagram, SpecOutPacket, SpecPlain};
use crate::frame::SpecFrame;
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::payload::frames_elicit;
#[cfg(verus_keep_ghost)]
use crate::path::MAX_RESPONSES;
#[cfg(verus_keep_ghost)]
use crate::rfc_conn::{marked_pkts, packet_got, packets_got};

verus! {

// ---- What the logs say.

/// The numbers of space `k` processed.
pub open spec fn got_pns(l: Seq<RxPkt>, k: PacketKind) -> Set<u64>
    decreases l.len(),
{
    if l.len() == 0 {
        Set::empty()
    } else if l.last().p.kind == k {
        got_pns(l.drop_last(), k).insert(l.last().p.pn)
    } else {
        got_pns(l.drop_last(), k)
    }
}

/// An ACK frame of `ps`, in a packet of space `k`, names `n`.
pub open spec fn acks_pn(ps: Seq<SpecOutPacket>, k: PacketKind, n: u64) -> bool {
    exists|x: int, y: int| 0 <= x < ps.len() && 0 <= y < ps[x].frames.len() && ps[x].kind == k && ((#[trigger] ps[x].frames[y]) matches SpecFrame::Ack(a)
        && ack_contains(a, n))
}

/// Some datagram sent acknowledged packet `n` of space `k`.
pub open spec fn acked_pn(log: Seq<SpecOutDatagram>, k: PacketKind, n: u64) -> bool {
    exists|i: int| 0 <= i < log.len() && acks_pn((#[trigger] log[i]).packets, k, n)
}

/// Packet `n` of space `k` was processed, asks for an ACK, and none sent named it.
pub open spec fn owed_pn(l: Seq<RxPkt>, log: Seq<SpecOutDatagram>, k: PacketKind, n: u64) -> bool {
    (exists|j: int| 0 <= j < l.len() && (#[trigger] l[j]).p.kind == k && l[j].p.pn == n && frames_elicit(l[j].p.frames)) && !acked_pn(log, k, n)
}

/// Packet `j` of `l` is number `n` of space `k` and asks for an ACK, and no packet of that space in a datagram sent since held an ACK frame.
pub open spec fn news_from(l: Seq<RxPkt>, log: Seq<SpecOutDatagram>, k: PacketKind, n: u64, j: int) -> bool {
    &&& 0 <= j < l.len() && l[j].p.kind == k && l[j].p.pn == n && frames_elicit(l[j].p.frames)
    &&& forall|i: int, x: int| #![trigger log[i].packets[x]]
        l[j].sent <= i < log.len() && 0 <= x < log[i].packets.len() && log[i].packets[x].kind == k ==> !has_ack(log[i].packets[x].frames)
}

pub open spec fn news_pn(l: Seq<RxPkt>, log: Seq<SpecOutDatagram>, k: PacketKind, n: u64) -> bool {
    exists|j: int| #[trigger] news_from(l, log, k, n, j)
}

/// After the first `i` packets of `l` the minimum of space `k` may have risen to `m`, over `MAX_ACK_RANGES` runs.
pub open spec fn rose_at(l: Seq<RxPkt>, k: PacketKind, i: int, m: u64) -> bool {
    0 <= i <= l.len() && runs_above(got_pns(l.take(i), k), m)
}

/// Packet `n` of space `k` was processed, and then `MAX_ACK_RANGES` runs lay above it: its record may have gone, and no ACK of it is due.
pub open spec fn let_go(l: Seq<RxPkt>, k: PacketKind, n: u64) -> bool {
    exists|i: int| #[trigger] let_go_at(l, k, i, n)
}

pub open spec fn let_go_at(l: Seq<RxPkt>, k: PacketKind, i: int, n: u64) -> bool {
    0 <= i <= l.len() && got_pns(l.take(i), k).contains(n) && fell_below(got_pns(l.take(i), k), n)
}

/// `lows` begin `MAX_ACK_RANGES` separate runs of numbers processed, and the lowest holds `u`, which waits for its one ACK.
pub open spec fn awaits_ack(l: Seq<RxPkt>, log: Seq<SpecOutDatagram>, k: PacketKind, lows: Seq<u64>, u: u64) -> bool {
    &&& runs_of(got_pns(l, k), lows)
    &&& lows[0] <= u
    &&& forall|q: u64| lows[0] <= q <= u ==> #[trigger] got_pns(l, k).contains(q)
    &&& owed_pn(l, log, k, u) && !let_go(l, k, u)
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.3
//# A receiver MUST discard a newly unprotected packet unless it is
//# certain that it has not processed another packet with the same packet
//# number from the same packet number space.
/// The reasons to refuse packet `n` of space `k` when `l` was processed and `log` sent.
#[verifier::opaque]
pub open spec fn refused_for(l: Seq<RxPkt>, log: Seq<SpecOutDatagram>, k: PacketKind, n: u64) -> bool {
    ||| rx_has(l, k, n)
    ||| exists|i: int, m: u64| #[trigger] rose_at(l, k, i, m) && n < m
    // a number that lengthens or joins runs would forget none
    ||| new_run(got_pns(l, k), n) && exists|lows: Seq<u64>, u: u64| #[trigger] awaits_ack(l, log, k, lows, u)
}

// ---- The record of a connection.

/// The record `r` of space `k` is what the logs say: the numbers it ever had are those processed; its minimum, if there is one, rose
/// over runs of them; what it still owes an ACK, no ACK sent named, nor has one gone since it came; and the ACKs sent named only numbers processed.
pub open spec fn rec_of(r: RecvPns, l: Seq<RxPkt>, log: Seq<SpecOutDatagram>, k: PacketKind) -> bool {
    &&& r.received_pns() == got_pns(l, k)
    &&& r.min_kept() > 0 ==> exists|i: int| #[trigger] rose_at(l, k, i, r.min_kept())
    &&& forall|n: u64| #[trigger] r.unreported().contains(n) ==> owed_pn(l, log, k, n) && !let_go(l, k, n) && news_pn(l, log, k, n)
    &&& forall|n: u64| #[trigger] acked_pn(log, k, n) ==> got_pns(l, k).contains(n)
}

#[verifier::opaque]
pub open spec fn rec_tied(v: SpecConn) -> bool {
    forall|k: PacketKind| #[trigger] rec_of(v.v_recv(k), v.rx_log, v.out_log, k)
}

/// What the record of a space in use refuses, and why (`RecvPns::lemma_dup_why`, `lemma_held_why`).
pub open spec fn rec_plain(r: RecvPns) -> bool {
    &&& r.received_pns() == r.seen()
    // the largest is one received
    &&& r.top() matches Some(t) ==> r.seen().contains(t.0)
    &&& forall|q: u64| #[trigger] r.is_duplicate_spec(q) == (r.seen().contains(q) || q < r.min_kept() || (r.ack_blocked() && new_run(r.seen(), q)))
    &&& r.ack_blocked() ==> exists|lows: Seq<u64>, u: u64| #[trigger] held_by(r.seen(), r.unreported(), lows, u)
    // it owes an ACK only for some packet
    &&& r.eliciting_since_ack() > 0 ==> exists|n: u64| #[trigger] r.unreported().contains(n)
}

/// Every record in use of an open connection.
#[verifier::opaque]
pub open spec fn recs_plain(v: SpecConn) -> bool {
    v.v_phase_spec() is Open ==> forall|k: PacketKind| in_use(v, k) ==> rec_plain(#[trigger] v.v_recv(k))
}

pub proof fn lemma_plain(r: RecvPns)
    requires
        r.wf(),
        r.whole(),
    ensures
        rec_plain(r),
{
    r.lemma_wf();
    r.lemma_top();
    assert forall|q: u64| #[trigger] r.is_duplicate_spec(q) == (r.seen().contains(q) || q < r.min_kept() || (r.ack_blocked() && new_run(r.seen(), q))) by {
        r.lemma_dup_why(q);
    }
    if r.ack_blocked() {
        let w = r.lemma_held_why();
        assert(held_by(r.seen(), r.unreported(), w.0, w.1));
    }
    r.lemma_owed_some();
}

pub proof fn lemma_recs_plain(v: SpecConn)
    requires
        rec_plain(v.spaces.recv_i) && rec_plain(v.spaces.recv_h) && rec_plain(v.spaces.recv_1),
    ensures
        recs_plain(v),
{
    reveal(recs_plain);
    assert forall|k: PacketKind| rec_plain(#[trigger] v.v_recv(k)) by {
        crate::api_spec::conn_vocab::unfold::lemma_unfold_v_recv(v, k);
    }
}

/// The reason a record refuses `n`.
pub proof fn lemma_refused_why(r: RecvPns, l: Seq<RxPkt>, log: Seq<SpecOutDatagram>, k: PacketKind, n: u64)
    requires
        rec_of(r, l, log, k),
        rec_plain(r),
        r.is_duplicate_spec(n),
    ensures
        refused_for(l, log, k, n),
{
    reveal(refused_for);
    if r.seen().contains(n) {
        lemma_got_pns(l, k, n);
    } else if n < r.min_kept() {
        let i = choose|i: int| #[trigger] rose_at(l, k, i, r.min_kept());
        assert(rose_at(l, k, i, r.min_kept()));
    } else {
        let (lows, u) = choose|lows: Seq<u64>, u: u64| #[trigger] held_by(r.seen(), r.unreported(), lows, u);
        assert(awaits_ack(l, log, k, lows, u));
    }
}

pub proof fn lemma_got_pns(l: Seq<RxPkt>, k: PacketKind, n: u64)
    ensures
        got_pns(l, k).contains(n) <==> rx_has(l, k, n),
    decreases l.len(),
{
    if l.len() > 0 {
        let a = l.drop_last();
        lemma_got_pns(a, k, n);
        if rx_has(a, k, n) {
            let j = choose|j: int| 0 <= j < a.len() && (#[trigger] a[j]).p.kind == k && a[j].p.pn == n;
            assert(l[j] == a[j]);
        }
        if rx_has(l, k, n) {
            let j = choose|j: int| 0 <= j < l.len() && (#[trigger] l[j]).p.kind == k && l[j].p.pn == n;
            if j < a.len() {
                assert(a[j] == l[j]);
            }
        }
        if got_pns(l, k).contains(n) && !got_pns(a, k).contains(n) {
            assert(l[l.len() - 1].p.kind == k && l[l.len() - 1].p.pn == n);
        }
    }
}

// ---- How it is kept.

/// No packet received, nothing sent.
pub proof fn lemma_rec_new(v: SpecConn)
    requires
        forall|k: PacketKind| (#[trigger] v.v_recv(k)).received_pns() == Set::<u64>::empty() && v.v_recv(k).min_kept() == 0
            && v.v_recv(k).unreported() == Set::<u64>::empty(),
        v.rx_log.len() == 0,
        v.out_log.len() == 0,
    ensures
        rec_tied(v),
{
    reveal(rec_tied);
}

/// The same log, and a record that holds no more.
proof fn lemma_rec_less(a: RecvPns, b: RecvPns, l: Seq<RxPkt>, log: Seq<SpecOutDatagram>, k: PacketKind)
    requires
        rec_of(a, l, log, k),
        b.received_pns() == a.received_pns(),
        b.holds_as(a),
    ensures
        rec_of(b, l, log, k),
{
    if b.min_kept() > 0 {
        let i = choose|i: int| #[trigger] rose_at(l, k, i, a.min_kept());
        assert(rose_at(l, k, i, b.min_kept()));
    }
    assert forall|n: u64| #[trigger] b.unreported().contains(n) implies owed_pn(l, log, k, n) && !let_go(l, k, n) && news_pn(l, log, k, n) by {
        assert(a.unreported().contains(n));
    }
}

/// `v_pns_same`, of each space.
proof fn lemma_pns_each(o: SpecConn, n: SpecConn, k: PacketKind)
    requires
        n.v_phase_spec() is Open,
        n.v_pns_same(o),
    ensures
        n.v_recv(k).received_pns() == o.v_recv(k).received_pns(),
        n.v_recv(k).holds_as(o.v_recv(k)),
{
    use crate::api_spec::conn_vocab::unfold;
    unfold::lemma_unfold_v_pns_same(n, o);
    unfold::lemma_unfold_v_phase_spec(n);
    unfold::lemma_unfold_v_recv(n, k);
    unfold::lemma_unfold_v_recv(o, k);
}

/// A step that neither processes nor sends a packet.
pub proof fn lemma_rec_same(o: SpecConn, n: SpecConn)
    requires
        rec_tied(o),
        n.v_phase_spec() is Open,
        n.v_pns_same(o),
        n.rx_log == o.rx_log,
        n.out_log == o.out_log,
    ensures
        rec_tied(n),
{
    reveal(rec_tied);
    assert forall|k: PacketKind| #[trigger] rec_of(n.v_recv(k), n.rx_log, n.out_log, k) by {
        lemma_pns_each(o, n, k);
        assert(rec_of(o.v_recv(k), o.rx_log, o.out_log, k));
        lemma_rec_less(o.v_recv(k), n.v_recv(k), n.rx_log, n.out_log, k);
    }
}

/// One datagram more in the log.
proof fn lemma_acked_push(log: Seq<SpecOutDatagram>, d: SpecOutDatagram, k: PacketKind, n: u64)
    ensures
        acked_pn(log.push(d), k, n) <==> acked_pn(log, k, n) || acks_pn(d.packets, k, n),
{
    let m = log.push(d);
    assert(m[log.len() as int] == d);
    if acked_pn(log, k, n) {
        let i = choose|i: int| 0 <= i < log.len() && acks_pn((#[trigger] log[i]).packets, k, n);
        assert(m[i] == log[i]);
    }
    if acked_pn(m, k, n) {
        let i = choose|i: int| 0 <= i < m.len() && acks_pn((#[trigger] m[i]).packets, k, n);
        if i < log.len() {
            assert(m[i] == log[i]);
        }
    }
}

/// A datagram sent: its ACKs name numbers processed, and leave none owed (`acks_told`).
pub proof fn lemma_rec_sent(o: SpecConn, n: SpecConn, d: SpecOutDatagram)
    requires
        rec_tied(o),
        n.v_phase_spec() is Open,
        n.v_pns_same(o),
        n.rx_log == o.rx_log,
        n.out_log == o.out_log.push(d),
        conn_acks_told(o, n, Some(d)),
        forall|k: PacketKind| #[trigger] acks_told(o.v_recv(k), n.v_recv(k), k, d.packets),
    ensures
        rec_tied(n),
{
    reveal(rec_tied);
    let (l, log) = (o.rx_log, n.out_log);
    assert forall|k: PacketKind| #[trigger] rec_of(n.v_recv(k), l, log, k) by {
        let (a, b) = (o.v_recv(k), n.v_recv(k));
        lemma_pns_each(o, n, k);
        assert(rec_of(a, l, o.out_log, k));
        lemma_rec_less(a, b, l, o.out_log, k);
        assert forall|x: u64| #[trigger] acked_pn(log, k, x) implies got_pns(l, k).contains(x) by {
            lemma_acked_push(o.out_log, d, k, x);
            if !acked_pn(o.out_log, k, x) {
                lemma_acks_got(o, n, d, k, x);
            }
        }
        assert forall|x: u64| #[trigger] b.unreported().contains(x) implies owed_pn(l, log, k, x) && !let_go(l, k, x) && news_pn(l, log, k, x) by {
            assert(acks_told(a, b, k, d.packets));
            lemma_acked_push(o.out_log, d, k, x);
            assert(owed_pn(l, o.out_log, k, x));
            if acks_pn(d.packets, k, x) {
                reveal(crate::conn::acks_told);
                let (i, j) = choose|i: int, j: int| 0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() && d.packets[i].kind == k && ((
                #[trigger] d.packets[i].frames[j]) matches SpecFrame::Ack(f) && ack_contains(f, x));
                assert(has_ack(d.packets[i].frames));
            }
            lemma_news_sent(l, o.out_log, d, k, x, a, b);
        }
    }
}

/// What `b` still owes has had no ACK of its space since.
proof fn lemma_news_sent(l: Seq<RxPkt>, log: Seq<SpecOutDatagram>, d: SpecOutDatagram, k: PacketKind, x: u64, a: RecvPns, b: RecvPns)
    requires
        news_pn(l, log, k, x),
        acks_told(a, b, k, d.packets),
        b.unreported().contains(x),
    ensures
        news_pn(l, log.push(d), k, x),
{
    reveal(crate::conn::acks_told);
    let m = log.push(d);
    let j = choose|j: int| #[trigger] news_from(l, log, k, x, j);
    assert forall|i: int, y: int| #![trigger m[i].packets[y]]
        l[j].sent <= i < m.len() && 0 <= y < m[i].packets.len() && m[i].packets[y].kind == k implies !has_ack(m[i].packets[y].frames) by {
        if i < log.len() {
            assert(m[i] == log[i]);
            assert(!has_ack(log[i].packets[y].frames));
        }
    }
    assert(news_from(l, m, k, x, j));
}

proof fn lemma_acks_got(o: SpecConn, n: SpecConn, d: SpecOutDatagram, k: PacketKind, x: u64)
    requires
        conn_acks_told(o, n, Some(d)),
        acks_pn(d.packets, k, x),
    ensures
        got_pns(o.rx_log, k).contains(x),
{
    reveal(conn_acks_told);
    let (i, j) = choose|i: int, j: int| 0 <= i < d.packets.len() && 0 <= j < d.packets[i].frames.len() && d.packets[i].kind == k && ((
    #[trigger] d.packets[i].frames[j]) matches SpecFrame::Ack(f) && ack_contains(f, x));
    assert(frame_told(o.rx_log, k, d.packets[i].frames[j], n.v_now_spec(), o.hs.local_tp@.ack_delay_exponent));
    assert(rx_has(o.rx_log, k, x));
    lemma_got_pns(o.rx_log, k, x);
}

/// One packet more in the log, of another space or of this one.
proof fn lemma_more_got(l: Seq<RxPkt>, x: RxPkt, log: Seq<SpecOutDatagram>, k: PacketKind)
    ensures
        got_pns(l.push(x), k) == (if x.p.kind == k { got_pns(l, k).insert(x.p.pn) } else { got_pns(l, k) }),
        forall|i: int, m: u64| #[trigger] rose_at(l, k, i, m) ==> rose_at(l.push(x), k, i, m),
        forall|n: u64| #[trigger] owed_pn(l, log, k, n) ==> owed_pn(l.push(x), log, k, n),
        forall|n: u64| #[trigger] news_pn(l, log, k, n) ==> news_pn(l.push(x), log, k, n),
        forall|n: u64| #[trigger] let_go(l.push(x), k, n) ==> let_go(l, k, n) || {
            let g = got_pns(l.push(x), k);
            x.p.kind == k && g.contains(n) && fell_below(g, n)
        },
{
    let m = l.push(x);
    assert(m.drop_last() =~= l);
    assert forall|i: int, y: u64| #[trigger] rose_at(l, k, i, y) implies rose_at(m, k, i, y) by {
        assert(m.take(i) =~= l.take(i));
    }
    assert forall|n: u64| #[trigger] let_go(m, k, n) implies let_go(l, k, n) || (x.p.kind == k && got_pns(m, k).contains(n) && fell_below(got_pns(m, k), n)) by {
        let i = choose|i: int| #[trigger] let_go_at(m, k, i, n);
        if i <= l.len() {
            assert(m.take(i) =~= l.take(i));
            assert(let_go_at(l, k, i, n));
        } else {
            assert(m.take(i) =~= m);
            if x.p.kind != k {
                assert(l.take(l.len() as int) =~= l);
                assert(let_go_at(l, k, l.len() as int, n));
            }
        }
    }
    assert forall|n: u64| #[trigger] owed_pn(l, log, k, n) implies owed_pn(m, log, k, n) by {
        let j = choose|j: int| 0 <= j < l.len() && (#[trigger] l[j]).p.kind == k && l[j].p.pn == n && frames_elicit(l[j].p.frames);
        assert(m[j] == l[j]);
    }
    assert forall|n: u64| #[trigger] news_pn(l, log, k, n) implies news_pn(m, log, k, n) by {
        let j = choose|j: int| #[trigger] news_from(l, log, k, n, j);
        assert(m[j] == l[j]);
        assert(news_from(m, log, k, n, j));
    }
}

/// The record of the space of the packet processed.
proof fn lemma_rec_grew(a: RecvPns, b: RecvPns, l: Seq<RxPkt>, x: RxPkt, log: Seq<SpecOutDatagram>, now: u64)
    requires
        rec_of(a, l, log, x.p.kind),
        rec_plain(a),
        !a.is_duplicate_spec(x.p.pn),
        x.sent == log.len(),
        b.grew_by(a, x.p.pn, now),
        b.noted(a, x.p.pn, now, frames_elicit(x.p.frames)),
    ensures
        rec_of(b, l.push(x), log, x.p.kind),
        rec_plain(b),
{
    reveal(RecvPns::noted);
    let (k, pn, m) = (x.p.kind, x.p.pn, l.push(x));
    lemma_more_got(l, x, log, k);
    assert(m[l.len() as int] == x);
    assert(b.min_kept() > 0 ==> exists|i: int| #[trigger] rose_at(m, k, i, b.min_kept())) by {
        if b.min_kept() > a.min_kept() {
            assert(m.take(m.len() as int) =~= m);
            assert(rose_at(m, k, m.len() as int, b.min_kept()));
        } else if b.min_kept() > 0 {
            let i = choose|i: int| #[trigger] rose_at(l, k, i, a.min_kept());
            assert(rose_at(l, k, i, b.min_kept())) by {
                let g = got_pns(l.take(i), k);
                let lows = choose|lows: Seq<u64>| #[trigger] runs_of(g, lows) && a.min_kept() <= lows[0];
                assert(runs_of(g, lows) && b.min_kept() <= lows[0]);
            }
        }
    }
    assert forall|n: u64| #[trigger] b.unreported().contains(n) implies owed_pn(m, log, k, n) && !let_go(m, k, n) && news_pn(m, log, k, n) by {
        assert(!fell_below(b.seen(), n));
        if a.unreported().contains(n) {
            assert(owed_pn(l, log, k, n));
        } else {
            assert(m[l.len() as int].p.pn == n);
            assert(news_from(m, log, k, n, l.len() as int));
            assert(!a.seen().contains(n));
            assert(!acked_pn(log, k, n));
            assert(!let_go(l, k, n)) by {
                if let_go(l, k, n) {
                    let i = choose|i: int| #[trigger] let_go_at(l, k, i, n);
                    lemma_got_pns(l.take(i), k, n);
                    let j = choose|j: int| 0 <= j < l.take(i).len() && (#[trigger] l.take(i)[j]).p.kind == k && l.take(i)[j].p.pn == n;
                    assert(l[j] == l.take(i)[j]);
                    lemma_got_pns(l, k, n);
                }
            }
        }
    }
    assert(b.eliciting_since_ack() > 0 ==> exists|n: u64| #[trigger] b.unreported().contains(n)) by {
        if frames_elicit(x.p.frames) {
            assert(b.unreported().contains(pn));
        } else if b.eliciting_since_ack() > 0 {
            let n = choose|n: u64| #[trigger] a.unreported().contains(n);
            assert(b.unreported().contains(n));
        }
    }
}

// ---- A datagram's packets.

/// The spaces in use at `v`: their records, and that a level given up stays so.
pub open spec fn recs_run(v: SpecConn, l: Seq<RxPkt>, log: Seq<SpecOutDatagram>) -> bool {
    forall|k: PacketKind| #[trigger] rec_of(v.v_recv(k), l, log, k) && (in_use(v, k) ==> rec_plain(v.v_recv(k)))
}

/// The gate passes packets of space `k`, for all that its level says.
pub open spec fn in_use(v: SpecConn, k: PacketKind) -> bool {
    match k {
        PacketKind::Initial => v.live.live_i,
        PacketKind::Handshake => v.live.live_h,
        PacketKind::OneRtt => true,
    }
}

/// No frame brings a level back.
proof fn lemma_run_levels(q: RxQ, k: PacketKind, dcid: Seq<u8>, fs: Seq<SpecFrame>, q2: RxQ)
    requires
        frames_run(q, k, dcid, fs, q2),
    ensures
        q2.live_i == q.live_i,
        q2.live_h == q.live_h,
    decreases fs.len(),
{
    reveal(crate::conn::frames_run);
    if fs.len() > 0 {
        let m = choose|m: RxQ| frames_run(q, k, dcid, fs.drop_last(), m) && #[trigger] frame_runs(m, k, dcid, fs.last(), q2);
        lemma_run_levels(q, k, dcid, fs.drop_last(), m);
        reveal(crate::conn::frame_moves);
    }
}

/// One packet, taken or dropped.
pub proof fn lemma_rec_packet(v: SpecConn, path: PathId, len: usize, now: u64, sent: nat, first: Seq<u8>, p: SpecPlain, v2: SpecConn, l: Seq<RxPkt>, log: Seq<
    SpecOutDatagram,
>)
    requires
        recs_run(v, l, log),
        packet_runs(v, path, len, first, p, v2),
        sent == log.len(),
    ensures
        recs_run(v2, if packet_taken(v, path, len, first, p) { l.push(RxPkt { path, now, sent, p }) } else { l }, log),
{
    use crate::api_spec::conn_vocab::unfold;
    reveal(crate::conn::packet_runs);
    if packet_taken(v, path, len, first, p) {
        let x = RxPkt { path, now, sent, p };
        let m = l.push(x);
        reveal(crate::conn::gate_moves);
        unfold::lemma_unfold_v_gate_spec(v, path, len, p);
        let q = choose|q: RxQ| #[trigger] frames_run(rxq_of(v), p.kind, p.dcid, p.frames, q) && packet_settles(p.kind, q, rxq_of(v2));
        lemma_run_levels(rxq_of(v), p.kind, p.dcid, p.frames, q);
        assert forall|k: PacketKind| #[trigger] rec_of(v2.v_recv(k), m, log, k) && (in_use(v2, k) ==> rec_plain(v2.v_recv(k))) by {
            let (a, b) = (v.v_recv(k), v2.v_recv(k));
            assert(rec_of(a, l, log, k));
            if k == p.kind {
                lemma_rec_grew(a, b, l, x, log, v.v_now_spec());
            } else {
                lemma_more_got(l, x, log, k);
                lemma_rec_other(a, l, x, log, k);
                if k is Initial && p.kind is Handshake {
                    lemma_rec_less(a, b, m, log, k);
                    unfold::lemma_unfold_v_live(v2, k);
                }
            }
        }
    }
}

/// A packet of another space.
proof fn lemma_rec_other(a: RecvPns, l: Seq<RxPkt>, x: RxPkt, log: Seq<SpecOutDatagram>, k: PacketKind)
    requires
        rec_of(a, l, log, k),
        x.p.kind != k,
    ensures
        rec_of(a, l.push(x), log, k),
{
    lemma_more_got(l, x, log, k);
    if a.min_kept() > 0 {
        let i = choose|i: int| #[trigger] rose_at(l, k, i, a.min_kept());
        assert(rose_at(l.push(x), k, i, a.min_kept()));
    }
}

proof fn lemma_recs_start(old: SpecConn, v0: SpecConn, path: PathId, len: usize)
    requires
        rec_tied(old),
        recs_plain(old),
        old.v_phase_spec() is Open,
        conn_counted(old, path, len, v0),
    ensures
        recs_run(v0, old.rx_log, old.out_log),
{
    reveal(rec_tied);
    reveal(recs_plain);
    assert forall|k: PacketKind| #[trigger] rec_of(v0.v_recv(k), old.rx_log, old.out_log, k) && (in_use(v0, k) ==> rec_plain(v0.v_recv(k))) by {
        assert(v0.v_recv(k) == old.v_recv(k));
        assert(rec_of(old.v_recv(k), old.rx_log, old.out_log, k));
    }
}

/// The packets `ps`, `add` those processed.
proof fn lemma_recs_ran(l: Seq<RxPkt>, log: Seq<SpecOutDatagram>, v: SpecConn, path: PathId, len: usize, now: u64, sent: nat, first: Seq<u8>, ps: Seq<SpecPlain>,
    v2: SpecConn, add: Seq<RxPkt>)
    requires
        recs_run(v, l, log),
        packets_got(v, path, len, now, sent, first, ps, v2, add),
        sent == log.len(),
    ensures
        recs_run(v2, l + add, log),
    decreases ps.len(),
{
    reveal(packets_got);
    if ps.len() == 0 {
        assert(l + add =~= l);
    } else {
        let (m, a) = choose|m: SpecConn, a: Seq<RxPkt>|
            packets_got(v, path, len, now, sent, first, ps.drop_last(), m, a) && #[trigger] packet_got(m, path, len, now, sent, first, ps.last(), v2, a, add);
        lemma_recs_ran(l, log, v, path, len, now, sent, first, ps.drop_last(), m, a);
        lemma_rec_packet(m, path, len, now, sent, first, ps.last(), v2, l + a, log);
        assert(l + a.push(RxPkt { path, now, sent, p: ps.last() }) =~= (l + a).push(RxPkt { path, now, sent, p: ps.last() }));
    }
}

/// `on_datagram`, the connection still open.
pub proof fn lemma_rec_dgram(old: SpecConn, v0: SpecConn, v: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, sent: nat, first: Seq<u8>, ps: Seq<SpecPlain>,
    a: Seq<RxPkt>)
    requires
        rec_tied(old),
        recs_plain(old),
        old.v_phase_spec() is Open,
        conn_counted(old, path, len, v0),
        packets_got(v0, path, len, now, sent, first, ps, v, a),
        sent == old.out_log.len(),
        new.v_phase_spec() is Open,
        new.v_pns_same(v),
        new.rx_log == old.rx_log + a,
        new.out_log == old.out_log,
    ensures
        rec_tied(new),
{
    lemma_recs_start(old, v0, path, len);
    lemma_recs_ran(old.rx_log, old.out_log, v0, path, len, now, sent, first, ps, v, a);
    reveal(rec_tied);
    assert forall|k: PacketKind| #[trigger] rec_of(new.v_recv(k), new.rx_log, new.out_log, k) by {
        lemma_pns_each(v, new, k);
        assert(rec_of(v.v_recv(k), new.rx_log, new.out_log, k));
        lemma_rec_less(v.v_recv(k), new.v_recv(k), new.rx_log, new.out_log, k);
    }
}

/// The numbers on record are those of the packets processed, whatever became of the connection (the first of `rec_of`).
pub open spec fn pns_tied(v: SpecConn) -> bool {
    forall|k: PacketKind| (#[trigger] v.v_recv(k)).received_pns() == got_pns(v.rx_log, k)
}

/// An open connection's records.
pub proof fn lemma_tied_of(v: SpecConn)
    requires
        rec_tied(v),
    ensures
        pns_tied(v),
{
    reveal(rec_tied);
    assert forall|k: PacketKind| (#[trigger] v.v_recv(k)).received_pns() == got_pns(v.rx_log, k) by {
        assert(rec_of(v.v_recv(k), v.rx_log, v.out_log, k));
    }
}

/// `on_datagram` that closed for an error behind the packets processed: the records are still of them.
pub proof fn lemma_tied_dgram(old: SpecConn, v0: SpecConn, v: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, sent: nat,
    first: Seq<u8>, ps: Seq<SpecPlain>, a: Seq<RxPkt>)
    requires
        rec_tied(old),
        recs_plain(old),
        old.v_phase_spec() is Open,
        conn_counted(old, path, len, v0),
        packets_got(v0, path, len, now, sent, first, ps, v, a),
        sent == old.out_log.len(),
        new.v_pns_same(v),
        new.rx_log == old.rx_log + a,
    ensures
        pns_tied(new),
{
    lemma_recs_start(old, v0, path, len);
    lemma_recs_ran(old.rx_log, old.out_log, v0, path, len, now, sent, first, ps, v, a);
    assert forall|k: PacketKind| (#[trigger] new.v_recv(k)).received_pns() == got_pns(new.rx_log, k) by {
        use crate::api_spec::conn_vocab::unfold;
        unfold::lemma_unfold_v_pns_same(new, v);
        unfold::lemma_unfold_v_recv(new, k);
        unfold::lemma_unfold_v_recv(v, k);
        assert(rec_of(v.v_recv(k), new.rx_log, old.out_log, k));
    }
}

// ---- Why a packet that opened is dropped.

/// A packet of kind `k` was processed among the first `i`.
pub open spec fn took_kind(ps: Seq<SpecPlain>, took: Seq<bool>, i: int, k: PacketKind) -> bool {
    exists|j: int| 0 <= j < i && #[trigger] took[j] && ps[j].kind == k
}

/// The PATH_CHALLENGEs of the packets processed.
pub open spec fn took_ch(ps: Seq<SpecPlain>, took: Seq<bool>) -> int
    decreases took.len(),
{
    if took.len() == 0 {
        0
    } else {
        took_ch(ps, took.drop_last()) + if took.last() { v_count_ch(ps[took.len() - 1].frames) as int } else { 0 }
    }
}

/// A packet processed among the first `i` holds a RETIRE_CONNECTION_ID for number `s`.
pub open spec fn took_ret(ps: Seq<SpecPlain>, took: Seq<bool>, i: int, s: u64) -> bool {
    exists|j: int| 0 <= j < i && #[trigger] took[j] && ps[j].frames.contains(SpecFrame::RetireConnectionId(s))
}

/// `c` is no connection ID of ours in use: it was none when the datagram came, or a packet before in it retired it.
pub open spec fn id_out(old: SpecConn, ps: Seq<SpecPlain>, took: Seq<bool>, i: int, c: Seq<u8>) -> bool {
    let a = old.cids.local_cids.active_spec();
    !local_has_cid(a, c) || exists|e: LocalEntry| #[trigger] a.contains(e) && e.1@ == c && took_ret(ps, took, i, e.0)
}

/// What it refuses: a packet dropped as not ours for a 1-RTT packet before it that retired nothing of ours.
pub proof fn lemma_id_out_for_another_rejects(old: SpecConn, ps: Seq<SpecPlain>, took: Seq<bool>, i: int, c: Seq<u8>)
    requires
        local_has_cid(old.cids.local_cids.active_spec(), c),
        forall|j: int, f: SpecFrame| 0 <= j < i && f is RetireConnectionId ==> !(#[trigger] ps[j].frames.contains(f)),
    ensures
        !id_out(old, ps, took, i, c),
{
}

/// Every ID of `l` in use is in `l2`, but one that the packets processed retired.
#[verifier::opaque]
pub open spec fn ids_ran(l: LocalCids, ps: Seq<SpecPlain>, took: Seq<bool>, l2: LocalCids) -> bool {
    forall|e: LocalEntry| #[trigger] l.active_spec().contains(e) ==> l2.active_spec().contains(e) || took_ret(ps, took, took.len() as int, e.0)
}

/// The frames of one packet take out of use none but those they retire.
proof fn lemma_frames_ids(q: RxQ, k: PacketKind, dcid: Seq<u8>, fs: Seq<SpecFrame>, q2: RxQ, e: LocalEntry)
    requires
        crate::conn::frames_run(q, k, dcid, fs, q2),
        q.local_cids.active_spec().contains(e),
    ensures
        q2.local_cids.active_spec().contains(e) || fs.contains(SpecFrame::RetireConnectionId(e.0)),
    decreases fs.len(),
{
    reveal(crate::conn::frames_run);
    if fs.len() > 0 {
        let (a, f) = (fs.drop_last(), fs.last());
        let m = choose|m: RxQ| crate::conn::frames_run(q, k, dcid, a, m) && #[trigger] crate::conn::frame_runs(m, k, dcid, f, q2);
        lemma_frames_ids(q, k, dcid, a, m, e);
        assert(fs[fs.len() - 1] == f);
        if a.contains(SpecFrame::RetireConnectionId(e.0)) {
            let i = choose|i: int| 0 <= i < a.len() && a[i] == SpecFrame::RetireConnectionId(e.0);
            assert(fs[i] == a[i]);
        } else {
            reveal(crate::conn::frame_moves);
        }
    }
}

/// One more packet.
proof fn lemma_ids_ran(l: LocalCids, ps: Seq<SpecPlain>, took: Seq<bool>, m: LocalCids, l2: LocalCids)
    requires
        0 < took.len() <= ps.len(),
        ids_ran(l, ps, took.drop_last(), m),
        forall|e: LocalEntry| #[trigger] m.active_spec().contains(e) ==> l2.active_spec().contains(e) || took.last() && ps[took.len() - 1].frames.contains(
            SpecFrame::RetireConnectionId(e.0),
        ),
    ensures
        ids_ran(l, ps, took, l2),
{
    reveal(ids_ran);
    let (n, t) = (took.len() - 1, took.drop_last());
    assert forall|e: LocalEntry| #[trigger] l.active_spec().contains(e) implies l2.active_spec().contains(e) || took_ret(ps, took, took.len() as int, e.0) by {
        if took_ret(ps, t, n, e.0) {
            let j = choose|j: int| 0 <= j < n && #[trigger] t[j] && ps[j].frames.contains(SpecFrame::RetireConnectionId(e.0));
            assert(took[j]);
        } else {
            assert(m.active_spec().contains(e));
            assert(took[n] == took.last());
        }
    }
}

/// So an ID that is out after them was so before, or they retired it.
proof fn lemma_ids_out(old: SpecConn, ps: Seq<SpecPlain>, took: Seq<bool>, i: int, l2: LocalCids, c: Seq<u8>)
    requires
        0 <= i <= took.len(),
        ids_ran(old.cids.local_cids, ps, took.take(i), l2),
        !local_has_cid(l2.active_spec(), c),
    ensures
        id_out(old, ps, took, i, c),
{
    reveal(ids_ran);
    let (a, b, t) = (old.cids.local_cids.active_spec(), l2.active_spec(), took.take(i));
    if local_has_cid(a, c) {
        let x = choose|x: int| 0 <= x < a.len() && (#[trigger] a[x]).1@ == c;
        let e = a[x];
        assert(a.contains(e));
        if b.contains(e) {
            let y = choose|y: int| 0 <= y < b.len() && b[y] == e;
            assert(b[y].1@ == c);
        }
        let j = choose|j: int| 0 <= j < t.len() && #[trigger] t[j] && ps[j].frames.contains(SpecFrame::RetireConnectionId(e.0));
        assert(took[j]);
    }
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-12.2
//# Receivers SHOULD ignore any subsequent packets with a different
//# Destination Connection ID than the first packet in the datagram.
/// Packet `i` of the datagram is not for the connection, whatever its number: another ID than the first packet's (§12.2), an ID retired
/// or given up; an Initial in too short a datagram (§14.1) or with another Source Connection ID (§7.2); keys discarded (RFC 9001 §4.9), or not to be
/// used yet (§5.7); a handshake packet from another address (§9).
pub open spec fn not_ours(old: SpecConn, path: PathId, len: usize, ps: Seq<SpecPlain>, took: Seq<bool>, i: int) -> bool {
    let p = ps[i];
    ||| p.dcid != ps[0].dcid
    ||| match p.kind {
        PacketKind::Initial => {
            ||| len < MIN_INITIAL_DATAGRAM
            ||| !old.live.live_i || took_kind(ps, took, i, PacketKind::Handshake)
            ||| path != old.hs.hs_path
            ||| p.scid != old.hs.ids@.client_scid
            ||| p.dcid != old.hs.ids@.odcid && id_out(old, ps, took, i, p.dcid)
        },
        PacketKind::Handshake => !old.live.live_h || path != old.hs.hs_path || id_out(old, ps, took, i, p.dcid),
        PacketKind::OneRtt => !old.live.complete || id_out(old, ps, took, i, p.dcid),
    }
}

/// The connection ended with a packet before packet `i`, the last processed.
pub open spec fn ended_before(new: SpecConn, took: Seq<bool>, i: int) -> bool {
    !(new.v_phase_spec() is Open) && exists|j: int| 0 <= j < i && #[trigger] took[j] && forall|m: int| j < m < took.len() ==> !#[trigger] took[m]
}

/// Why packet `i` of the datagram `ps`, that opened, was not processed: `not_ours`; its path cannot be taken in (§9); the connection
/// ended before it; more PATH_CHALLENGEs than are kept to answer; or its number, by the logs as the packets before it left them.
#[verifier::opaque]
pub open spec fn dropped_for(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, took: Seq<bool>, i: int) -> bool {
    ||| not_ours(old, path, len, ps, took, i)
    ||| no_room(old, path)
    ||| ended_before(new, took, i)
    ||| owed_ch(old, path) + took_ch(ps, took.take(i)) + v_count_ch(ps[i].frames) > MAX_RESPONSES
    ||| refused_for(old.rx_log + marked_pkts(path, now, old.out_log.len(), ps, took.take(i)), old.out_log, ps[i].kind, ps[i].pn)
}

/// What the packets of `ps` that `took` marks left of `old`, in `v`.
#[verifier::opaque]
spec fn ran(old: SpecConn, path: PathId, now: u64, ps: Seq<SpecPlain>, took: Seq<bool>, v: SpecConn) -> bool {
    &&& v.hs == old.hs
    &&& v.live.complete == old.live.complete && v.live.live_h == old.live.live_h
    &&& !v.live.live_i ==> !old.live.live_i || took_kind(ps, took, took.len() as int, PacketKind::Handshake)
    &&& ids_ran(old.cids.local_cids, ps, took, v.cids.local_cids)
    &&& owed_ch(v, path) <= owed_ch(old, path) + took_ch(ps, took)
    &&& no_room(v, path) ==> no_room(old, path)
    &&& recs_run(v, old.rx_log + marked_pkts(path, now, old.out_log.len(), ps, took), old.out_log)
}

proof fn lemma_kind_more(ps: Seq<SpecPlain>, took: Seq<bool>, k: PacketKind)
    requires
        took.len() > 0,
        took_kind(ps, took.drop_last(), took.len() - 1, k) || took.last() && ps[took.len() - 1].kind == k,
    ensures
        took_kind(ps, took, took.len() as int, k),
{
    let n = took.len() - 1;
    if took.last() && ps[n].kind == k {
        assert(took[n]);
    } else {
        let j = choose|j: int| 0 <= j < n && #[trigger] took.drop_last()[j] && ps[j].kind == k;
        assert(took[j]);
    }
}

/// One packet.
proof fn lemma_ran_one(old: SpecConn, v0: SpecConn, path: PathId, len: usize, now: u64, first: Seq<u8>, ps: Seq<SpecPlain>, took: Seq<bool>, m: SpecConn, v: SpecConn)
    requires
        0 < took.len() <= ps.len(),
        ran(old, path, now, ps, took.drop_last(), m),
        packet_runs(m, path, len, first, ps[took.len() - 1], v),
        took.last() == packet_taken(m, path, len, first, ps[took.len() - 1]),
        crate::payload::frames_received(ps[took.len() - 1].frames, ps[took.len() - 1].kind),
    ensures
        ran(old, path, now, ps, took, v),
{
    use crate::api_spec::conn_vocab::unfold;
    reveal(ran);
    let n = took.len() - 1;
    let (p, t, sent) = (ps[n], took.drop_last(), old.out_log.len());
    let l = old.rx_log + marked_pkts(path, now, sent, ps, t);
    lemma_rec_packet(m, path, len, now, sent, first, p, v, l, old.out_log);
    assert forall|e: LocalEntry| #[trigger] m.cids.local_cids.active_spec().contains(e) implies v.cids.local_cids.active_spec().contains(e) || took.last() && p.frames.contains(
        SpecFrame::RetireConnectionId(e.0),
    ) by {
        reveal(crate::conn::packet_runs);
        if took.last() {
            let q = choose|q: RxQ| #[trigger] frames_run(rxq_of(m), p.kind, p.dcid, p.frames, q) && packet_settles(p.kind, q, rxq_of(v));
            lemma_frames_ids(rxq_of(m), p.kind, p.dcid, p.frames, q, e);
        }
    }
    assert(old.rx_log + marked_pkts(path, now, sent, ps, t).push(RxPkt { path, now, sent, p }) =~= l.push(RxPkt { path, now, sent, p }));
    if took_kind(ps, t, n, PacketKind::Handshake) {
        lemma_kind_more(ps, took, PacketKind::Handshake);
    }
    lemma_ids_ran(old.cids.local_cids, ps, took, m.cids.local_cids, v.cids.local_cids);
    if took.last() {
        lemma_kind_more(ps, took, p.kind);
        lemma_ran_took(m, path, len, first, p, v);
    } else {
        reveal(crate::conn::packet_runs);
    }
}

/// What a packet processed changes of what the gate reads.
proof fn lemma_ran_took(m: SpecConn, path: PathId, len: usize, first: Seq<u8>, p: SpecPlain, v: SpecConn)
    requires
        packet_runs(m, path, len, first, p, v),
        packet_taken(m, path, len, first, p),
        crate::payload::frames_received(p.frames, p.kind),
    ensures
        v.hs == m.hs,
        v.live.complete == m.live.complete,
        v.live.live_h == m.live.live_h,
        !(p.kind is Handshake) ==> v.live.live_i == m.live.live_i,
        v.v_has_path(path),
        owed_ch(v, path) == owed_ch(m, path) + v_count_ch(p.frames),
{
    reveal(crate::conn::packet_runs);
    reveal(crate::conn::gate_moves);
    let q = choose|q: RxQ| #[trigger] frames_run(rxq_of(m), p.kind, p.dcid, p.frames, q) && packet_settles(p.kind, q, rxq_of(v));
    lemma_run_levels(rxq_of(m), p.kind, p.dcid, p.frames, q);
    if !(p.kind is OneRtt) {
        crate::conn::lemma_run_long(rxq_of(m), p.kind, p.dcid, p.frames, q);
    }
}

proof fn lemma_walk_ran(old: SpecConn, v0: SpecConn, path: PathId, len: usize, now: u64, first: Seq<u8>, ps: Seq<SpecPlain>, n: int, took: Seq<bool>, v: SpecConn)
    requires
        rec_tied(old),
        recs_plain(old),
        old.v_phase_spec() is Open,
        conn_counted(old, path, len, v0),
        0 <= n <= ps.len(),
        marks_run(v0, path, len, first, ps.take(n), took, v),
        forall|i: int| 0 <= i < n ==> crate::payload::frames_received((#[trigger] ps[i]).frames, ps[i].kind),
    ensures
        ran(old, path, now, ps, took, v),
        took.len() == n,
    decreases n,
{
    reveal(marks_run);
    let qs = ps.take(n);
    if n == 0 {
        reveal(ran);
        reveal(ids_ran);
        lemma_recs_start(old, v0, path, len);
        assert(old.rx_log + marked_pkts(path, now, old.out_log.len(), ps, took) =~= old.rx_log);
    } else {
        let m = choose|m: SpecConn| marks_run(v0, path, len, first, qs.drop_last(), took.drop_last(), m) && #[trigger] packet_runs(m, path, len, first, qs.last(), v)
            && took.last() == packet_taken(m, path, len, first, qs.last());
        assert(qs.drop_last() =~= ps.take(n - 1));
        assert(qs.last() == ps[n - 1]);
        lemma_walk_ran(old, v0, path, len, now, first, ps, n - 1, took.drop_last(), m);
        lemma_ran_one(old, v0, path, len, now, first, ps, took, m, v);
    }
}

/// The state before packet `i` of a run, and that `took[i]` is its gate.
proof fn lemma_run_cut(v: SpecConn, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>, took: Seq<bool>, v2: SpecConn, i: int) -> (m: SpecConn)
    requires
        marks_run(v, path, len, first, ps, took, v2),
        0 <= i < ps.len(),
    ensures
        marks_run(v, path, len, first, ps.take(i), took.take(i), m),
        took[i] == packet_taken(m, path, len, first, ps[i]),
    decreases ps.len(),
{
    reveal(marks_run);
    let m = choose|m: SpecConn| marks_run(v, path, len, first, ps.drop_last(), took.drop_last(), m) && #[trigger] packet_runs(m, path, len, first, ps.last(), v2)
        && took.last() == packet_taken(m, path, len, first, ps.last());
    if i == ps.len() - 1 {
        assert(ps.take(i) =~= ps.drop_last() && took.take(i) =~= took.drop_last());
        m
    } else {
        let r = lemma_run_cut(v, path, len, first, ps.drop_last(), took.drop_last(), m, i);
        assert(ps.take(i) =~= ps.drop_last().take(i) && took.take(i) =~= took.drop_last().take(i));
        r
    }
}

/// The gate shut on packet `i`: why.
proof fn lemma_shut(old: SpecConn, new: SpecConn, v0: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, took: Seq<bool>, i: int, m: SpecConn)
    requires
        0 <= i < ps.len(),
        took.len() == ps.len(),
        ran(old, path, now, ps, took.take(i), m),
        !packet_taken(m, path, len, ps[0].dcid, ps[i]),
    ensures
        dropped_for(old, new, path, len, now, ps, took, i),
{
    use crate::api_spec::conn_vocab::unfold;
    reveal(ran);
    reveal(dropped_for);
    let (p, t) = (ps[i], took.take(i));
    unfold::lemma_unfold_v_gate_spec(m, path, len, p);
    unfold::lemma_unfold_v_has_path(m, path);
    assert forall|k: PacketKind| took_kind(ps, t, i, k) implies #[trigger] took_kind(ps, took, i, k) by {
        let j = choose|j: int| 0 <= j < i && #[trigger] t[j] && ps[j].kind == k;
        assert(took[j]);
    }
    if !local_has_cid(m.cids.local_cids.active_spec(), p.dcid) {
        lemma_ids_out(old, ps, took, i, m.cids.local_cids, p.dcid);
    }
    if !not_ours(old, path, len, ps, took, i) {
        let l = old.rx_log + marked_pkts(path, now, old.out_log.len(), ps, t);
        assert(rec_of(m.v_recv(p.kind), l, old.out_log, p.kind));
        if m.v_recv(p.kind).is_duplicate_spec(p.pn) {
            lemma_refused_why(m.v_recv(p.kind), l, old.out_log, p.kind, p.pn);
        }
    }
}

/// Every packet that opened and was not processed was dropped for a reason of the RFCs, read off the logs: `took` is the step's own
/// (`conn_took_logged`).
pub proof fn lemma_dropped_why(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>, took: Seq<bool>, i: int)
    requires
        rec_tied(old),
        recs_plain(old),
        old.v_phase_spec() is Open,
        conn_marked(old, new, path, len, ps, err, took),
        forall|i: int| 0 <= i < ps.len() ==> crate::payload::frames_received((#[trigger] ps[i]).frames, ps[i].kind),
        0 <= i < ps.len(),
        !took[i],
    ensures
        dropped_for(old, new, path, len, now, ps, took, i),
{
    reveal(conn_marked);
    let (v0, n, v) = choose|v0: SpecConn, n: int, v: SpecConn| conn_counted(old, path, len, v0) && #[trigger] marks_from(v0, path, len, ps, n, v, new, err, took);
    let first = ps[0].dcid;
    if i < n {
        let m = lemma_run_cut(v0, path, len, first, ps.take(n), took.take(n), v, i);
        assert(ps.take(n).take(i) =~= ps.take(i) && took.take(n).take(i) =~= took.take(i));
        assert(took.take(n)[i] == took[i] && ps.take(n)[i] == ps[i]);
        lemma_walk_ran(old, v0, path, len, now, first, ps, i, took.take(i), m);
        lemma_shut(old, new, v0, path, len, now, ps, took, i, m);
    } else {
        reveal(crate::conn::packet_stops);
        reveal(dropped_for);
        if new.v_phase_spec() is Open {
            lemma_walk_ran(old, v0, path, len, now, first, ps, n, took.take(n), v);
            reveal(ran);
            assert(no_room(old, path));
        } else {
            assert(took[n]);
            assert(ended_before(new, took, i));
        }
    }
}

/// A packet in error that did not close the connection was dropped for one of the same reasons, as the packet after those opened.
pub proof fn lemma_error_why(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, c: u64, h: SpecPlain, took: Seq<bool>)
    requires
        rec_tied(old),
        recs_plain(old),
        old.v_phase_spec() is Open,
        new.v_phase_spec() is Open,
        conn_marked(old, new, path, len, ps, Some((c, h)), took),
        crate::conn::conn_frames_judged(old, new, path, len, ps, Some((c, h))),
        crate::conn::conn_error_ends(new, path, len, ps, Some((c, h))),
        forall|i: int| 0 <= i < ps.len() ==> crate::payload::frames_received((#[trigger] ps[i]).frames, ps[i].kind),
    ensures
        dropped_for(old, new, path, len, now, ps.push(h), took.push(false), ps.len() as int),
{
    let (qs, tk, n) = (ps.push(h), took.push(false), ps.len() as int);
    assert(took.len() == ps.len()) by {
        reveal(conn_marked);
    }
    assert(qs.take(n) =~= ps && tk.take(n) =~= took);
    if ps.len() == 0 {
        reveal(crate::conn::conn_frames_judged);
        assert(ran(old, path, now, qs, took, old)) by {
            reveal(ids_ran);
            reveal(ran);
            reveal(rec_tied);
            reveal(recs_plain);
            assert(old.rx_log + marked_pkts(path, now, old.out_log.len(), qs, took) =~= old.rx_log);
        }
        lemma_error_shut(old, new, old, path, len, now, qs, tk, old);
    } else {
        reveal(conn_marked);
        let (v0, m, v) = choose|v0: SpecConn, m: int, v: SpecConn| conn_counted(old, path, len, v0) && #[trigger] marks_from(v0, path, len, ps, m, v, new, Some((c, h)), took);
        assert(ps.take(m) =~= qs.take(m));
        assert forall|i: int| 0 <= i < m implies crate::payload::frames_received((#[trigger] qs[i]).frames, qs[i].kind) by {
            assert(qs[i] == ps[i]);
        }
        assert(took.take(m) =~= tk.take(m));
        lemma_walk_ran(old, v0, path, len, now, ps[0].dcid, qs, m, tk.take(m), v);
        if m < n {
            reveal(crate::conn::packet_stops);
            reveal(ran);
            reveal(dropped_for);
            assert(no_room(old, path));
        } else {
            lemma_error_shut(old, new, v0, path, len, now, qs, tk, v);
        }
    }
}

/// From where the packets before it left the connection.
proof fn lemma_error_shut(old: SpecConn, new: SpecConn, v0: SpecConn, path: PathId, len: usize, now: u64, qs: Seq<SpecPlain>, tk: Seq<bool>, m: SpecConn)
    requires
        0 < qs.len() == tk.len(),
        ran(old, path, now, qs, tk.take(qs.len() - 1), m),
        no_room(v0, path) == no_room(old, path),
        crate::conn::gate_kept(m, new, path, len),
        !(qs.last().dcid == qs[0].dcid && !no_room(new, path) && new.v_gate_spec(path, len, qs.last())),
    ensures
        dropped_for(old, new, path, len, now, qs, tk, qs.len() - 1),
{
    let n = qs.len() - 1;
    if no_room(new, path) {
        reveal(ran);
        reveal(dropped_for);
    } else {
        assert(new.v_gate_spec(path, len, qs[n]) == m.v_gate_spec(path, len, qs[n]));
        lemma_shut(old, new, v0, path, len, now, qs, tk, n, m);
    }
}

/// The two fields `log_done` is said of, by their public names.
pub proof fn lemma_done_fields(v: SpecConn)
    ensures
        v.v_out_log() == v.out_log,
        v.v_live(PacketKind::OneRtt) == v.live.complete,
{
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(v);
    crate::api_spec::conn_vocab::unfold::lemma_unfold_v_live(v, PacketKind::OneRtt);
}

// ---- One pass after another (`api_spec::passes`): what was dropped stays dropped for the same reason.

/// The reasons of `dropped_for` that no packet behind can undo: all but that the connection had ended.
#[verifier::opaque]
pub open spec fn dropped_open(old: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, took: Seq<bool>, i: int) -> bool {
    ||| not_ours(old, path, len, ps, took, i)
    ||| no_room(old, path)
    ||| owed_ch(old, path) + took_ch(ps, took.take(i)) + v_count_ch(ps[i].frames) > MAX_RESPONSES
    ||| refused_for(old.rx_log + marked_pkts(path, now, old.out_log.len(), ps, took.take(i)), old.out_log, ps[i].kind, ps[i].pn)
}

pub proof fn lemma_dropped_of_open(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, took: Seq<bool>, i: int)
    requires
        dropped_open(old, path, len, now, ps, took, i),
    ensures
        dropped_for(old, new, path, len, now, ps, took, i),
{
    reveal(dropped_open);
    reveal(dropped_for);
}

/// And the other way, the connection still open.
pub proof fn lemma_open_of_dropped(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, took: Seq<bool>, i: int)
    requires
        dropped_for(old, new, path, len, now, ps, took, i),
        new.v_phase_spec() is Open,
    ensures
        dropped_open(old, path, len, now, ps, took, i),
{
    reveal(dropped_open);
    reveal(dropped_for);
}

/// A reason stays one when a packet not processed is listed behind.
pub proof fn lemma_dropped_more(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, took: Seq<bool>, h: SpecPlain, i: int)
    requires
        ps.len() == took.len(),
        0 <= i < ps.len(),
        dropped_for(old, new, path, len, now, ps, took, i),
    ensures
        dropped_for(old, new, path, len, now, ps.push(h), took.push(false), i),
{
    let (qs, tk) = (ps.push(h), took.push(false));
    reveal(dropped_for);
    if ended_before(new, took, i) {
        let j = choose|j: int| 0 <= j < i && #[trigger] took[j] && forall|m: int| j < m < took.len() ==> !#[trigger] took[m];
        assert(tk[j]);
        assert forall|m: int| j < m < tk.len() implies !#[trigger] tk[m] by {
            if m < took.len() {
                assert(!took[m]);
            }
        }
        assert(ended_before(new, tk, i));
    } else {
        lemma_dropped_of_open_part(old, new, path, len, now, ps, took, i);
        assert(tk.take(i) =~= took.take(i));
        lemma_dropped_open_keeps(old, path, len, now, ps, took, qs, tk, i);
        lemma_dropped_of_open(old, new, path, len, now, qs, tk, i);
    }
}

proof fn lemma_dropped_of_open_part(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, took: Seq<bool>, i: int)
    requires
        dropped_for(old, new, path, len, now, ps, took, i),
        !ended_before(new, took, i),
    ensures
        dropped_open(old, path, len, now, ps, took, i),
{
    reveal(dropped_open);
    reveal(dropped_for);
}

/// What the first `n` packets and marks are, two lists that agree on them read the same.
proof fn lemma_prefix_same(path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>, qs: Seq<SpecPlain>, tk: Seq<bool>)
    requires
        took.len() <= ps.len(),
        took.len() <= qs.len(),
        tk == took,
        forall|j: int| 0 <= j < took.len() ==> #[trigger] qs[j] == ps[j],
    ensures
        marked_pkts(path, now, sent, qs, tk) == marked_pkts(path, now, sent, ps, took),
        took_ch(qs, tk) == took_ch(ps, took),
        forall|k: PacketKind| #[trigger] took_kind(qs, tk, took.len() as int, k) == took_kind(ps, took, took.len() as int, k),
        forall|s: u64| #[trigger] took_ret(qs, tk, took.len() as int, s) == took_ret(ps, took, took.len() as int, s),
    decreases took.len(),
{
    if took.len() > 0 {
        lemma_prefix_same(path, now, sent, ps, took.drop_last(), qs, took.drop_last());
        assert(qs[took.len() - 1] == ps[took.len() - 1]);
    }
    let n = took.len() as int;
    assert forall|k: PacketKind| #[trigger] took_kind(qs, tk, n, k) == took_kind(ps, took, n, k) by {
        if took_kind(qs, tk, n, k) {
            let j = choose|j: int| 0 <= j < n && #[trigger] tk[j] && qs[j].kind == k;
            assert(took[j] && ps[j].kind == k);
        }
        if took_kind(ps, took, n, k) {
            let j = choose|j: int| 0 <= j < n && #[trigger] took[j] && ps[j].kind == k;
            assert(tk[j] && qs[j].kind == k);
        }
    }
    assert forall|s: u64| #[trigger] took_ret(qs, tk, n, s) == took_ret(ps, took, n, s) by {
        if took_ret(qs, tk, n, s) {
            let j = choose|j: int| 0 <= j < n && #[trigger] tk[j] && qs[j].frames.contains(SpecFrame::RetireConnectionId(s));
            assert(took[j] && ps[j].frames.contains(SpecFrame::RetireConnectionId(s)));
        }
        if took_ret(ps, took, n, s) {
            let j = choose|j: int| 0 <= j < n && #[trigger] took[j] && ps[j].frames.contains(SpecFrame::RetireConnectionId(s));
            assert(tk[j] && qs[j].frames.contains(SpecFrame::RetireConnectionId(s)));
        }
    }
}

/// A reason reads nothing behind the packet.
pub proof fn lemma_dropped_open_keeps(old: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, took: Seq<bool>, qs: Seq<SpecPlain>, tk: Seq<bool>, i: int)
    requires
        0 <= i < ps.len(),
        i < qs.len(),
        i <= took.len(),
        i <= tk.len(),
        tk.take(i) == took.take(i),
        forall|j: int| 0 <= j <= i ==> #[trigger] qs[j] == ps[j],
        dropped_open(old, path, len, now, ps, took, i),
    ensures
        dropped_open(old, path, len, now, qs, tk, i),
{
    reveal(dropped_open);
    let t = took.take(i);
    assert forall|j: int| 0 <= j < t.len() implies #[trigger] qs[j] == ps[j] by {}
    lemma_prefix_same(path, now, old.out_log.len(), ps, t, qs, t);
    assert(qs[0] == ps[0] && qs[i] == ps[i]);
    assert forall|j: int| 0 <= j < i implies tk[j] == #[trigger] took[j] by {
        assert(tk.take(i)[j] == tk[j]);
        assert(took.take(i)[j] == took[j]);
    }
    assert forall|k: PacketKind| #[trigger] took_kind(qs, tk, i, k) == took_kind(ps, took, i, k) by {
        if took_kind(qs, tk, i, k) {
            let j = choose|j: int| 0 <= j < i && #[trigger] tk[j] && qs[j].kind == k;
            assert(took[j] && ps[j].kind == k);
        }
        if took_kind(ps, took, i, k) {
            let j = choose|j: int| 0 <= j < i && #[trigger] took[j] && ps[j].kind == k;
            assert(tk[j] && qs[j].kind == k);
        }
    }
    assert forall|s: u64| #[trigger] took_ret(qs, tk, i, s) == took_ret(ps, took, i, s) by {
        if took_ret(qs, tk, i, s) {
            let j = choose|j: int| 0 <= j < i && #[trigger] tk[j] && qs[j].frames.contains(SpecFrame::RetireConnectionId(s));
            assert(took[j] && ps[j].frames.contains(SpecFrame::RetireConnectionId(s)));
        }
        if took_ret(ps, took, i, s) {
            let j = choose|j: int| 0 <= j < i && #[trigger] took[j] && ps[j].frames.contains(SpecFrame::RetireConnectionId(s));
            assert(tk[j] && qs[j].frames.contains(SpecFrame::RetireConnectionId(s)));
        }
    }
    let c = ps[i].dcid;
    assert(id_out(old, qs, tk, i, c) == id_out(old, ps, took, i, c)) by {
        let a = old.cids.local_cids.active_spec();
        if exists|e: LocalEntry| #[trigger] a.contains(e) && e.1@ == c && took_ret(ps, took, i, e.0) {
            let e = choose|e: LocalEntry| #[trigger] a.contains(e) && e.1@ == c && took_ret(ps, took, i, e.0);
            assert(took_ret(qs, tk, i, e.0));
        }
        if exists|e: LocalEntry| #[trigger] a.contains(e) && e.1@ == c && took_ret(qs, tk, i, e.0) {
            let e = choose|e: LocalEntry| #[trigger] a.contains(e) && e.1@ == c && took_ret(qs, tk, i, e.0);
            assert(took_ret(ps, took, i, e.0));
        }
    }
    assert(tk.take(i) =~= t);
}

/// `m` is what the packets of `ps` that `took` marks left of `old`, the datagram still being read: what the gate reads.
#[verifier::opaque]
pub closed spec fn so_far(old: SpecConn, path: PathId, now: u64, ps: Seq<SpecPlain>, took: Seq<bool>, m: SpecConn) -> bool {
    &&& ps.len() == took.len()
    &&& ran(old, path, now, ps, took, m)
    &&& m.rx_log == old.rx_log + marked_pkts(path, now, old.out_log.len(), ps, took)
    &&& m.out_log == old.out_log
}

pub proof fn lemma_so_far_logs(old: SpecConn, path: PathId, now: u64, ps: Seq<SpecPlain>, took: Seq<bool>, m: SpecConn)
    requires
        so_far(old, path, now, ps, took, m),
    ensures
        ps.len() == took.len(),
        m.rx_log == old.rx_log + marked_pkts(path, now, old.out_log.len(), ps, took),
        m.out_log == old.out_log,
{
    reveal(so_far);
}

/// A packet not processed listed behind changes nothing.
pub proof fn lemma_so_far_skip(old: SpecConn, path: PathId, now: u64, ps: Seq<SpecPlain>, took: Seq<bool>, m: SpecConn, h: SpecPlain)
    requires
        so_far(old, path, now, ps, took, m),
    ensures
        so_far(old, path, now, ps.push(h), took.push(false), m),
{
    let (qs, tk) = (ps.push(h), took.push(false));
    reveal(so_far);
    assert(tk.take(took.len() as int) =~= took);
    assert(tk.drop_last() =~= took);
    assert forall|j: int| took.len() <= j < tk.len() implies !#[trigger] tk[j] by {}
    lemma_ran_skipped(old, path, now, ps, took, qs, tk, m);
    lemma_prefix_same(path, now, old.out_log.len(), ps, took, qs, took);
}

/// The PATH_CHALLENGEs of the frames taken are those of the packets.
proof fn lemma_took_challenges(ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        took.len() <= ps.len(),
    ensures
        crate::conn::challenges_in(crate::conn::taken_frames(ps, took)).len() == took_ch(ps, took),
    decreases took.len(),
{
    if took.len() > 0 {
        let t = took.drop_last();
        lemma_took_challenges(ps, t);
        if took.last() {
            let a = crate::conn::taken_frames(ps, t);
            let f = ps[took.len() - 1].frames;
            lemma_challenges_split(a, f);
            crate::conn::lemma_challenges_len(f);
        }
    }
}

proof fn lemma_challenges_split(a: Seq<SpecFrame>, b: Seq<SpecFrame>)
    ensures
        crate::conn::challenges_in(a + b).len() == crate::conn::challenges_in(a).len() + crate::conn::challenges_in(b).len(),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_challenges_split(a, b.drop_last());
    }
}

/// The path owes what it did, and the PATH_CHALLENGEs of the packets taken.
proof fn lemma_owed_after(a: SpecConn, b: SpecConn, path: PathId, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        took.len() == ps.len(),
        b.v_dgram_took(a, path, ps, took),
    ensures
        owed_ch(b, path) <= owed_ch(a, path) + took_ch(ps, took),
{
    use crate::api_spec::conn_vocab::unfold;
    unfold::lemma_unfold_v_dgram_took(b, a, path, ps, took);
    unfold::lemma_unfold_v_has_path(b, path);
    unfold::lemma_unfold_v_has_path(a, path);
    lemma_took_challenges(ps, took);
    if b.v_has_path(path) {
        reveal(crate::conn::paths_took);
        let fs = crate::conn::taken_frames(ps, took);
        let o = crate::conn::known_path(a.paths.paths, path);
        let r = b.paths.paths.path(path);
        assert(b.paths.paths.has(path));
        assert(crate::conn::path_took(o, r, crate::conn::challenges_in(fs), fs, path == a.hs.hs_path));
        assert(crate::conn::data_views(r.responses).len() == r.responses.len());
        assert(crate::conn::data_views(o.responses).len() == o.responses.len());
        let both = crate::conn::data_views(o.responses) + crate::conn::challenges_in(fs);
        assert(crate::conn::owed_cap(both).len() <= both.len());
        assert(o.responses.len() == owed_ch(a, path));
        assert(crate::conn::data_views(r.responses) == crate::conn::owed_cap(both));
        assert(both.len() == o.responses.len() + took_ch(ps, took));
        assert(r.responses.len() <= both.len());
        assert(owed_ch(b, path) == r.responses.len());
    }
}

/// What the gate reads is as in `v`: so it is what the packets left.
proof fn lemma_ran_after(old: SpecConn, path: PathId, now: u64, ps: Seq<SpecPlain>, took: Seq<bool>, v: SpecConn, n: SpecConn)
    requires
        ran(old, path, now, ps, took, v),
        n.hs == v.hs,
        n.live == v.live,
        n.cids.local_cids == v.cids.local_cids,
        forall|k: PacketKind| #[trigger] n.v_recv(k) == v.v_recv(k),
        no_room(n, path) == no_room(v, path),
        owed_ch(n, path) <= owed_ch(old, path) + took_ch(ps, took),
    ensures
        ran(old, path, now, ps, took, n),
{
    reveal(ran);
    let l = old.rx_log + marked_pkts(path, now, old.out_log.len(), ps, took);
    assert forall|k: PacketKind| #[trigger] rec_of(n.v_recv(k), l, old.out_log, k) && (in_use(n, k) ==> rec_plain(n.v_recv(k))) by {
        assert(rec_of(v.v_recv(k), l, old.out_log, k));
    }
}

/// Packets not processed change nothing.
proof fn lemma_ran_skipped(old: SpecConn, path: PathId, now: u64, ps: Seq<SpecPlain>, took: Seq<bool>, qs: Seq<SpecPlain>, tk: Seq<bool>, v: SpecConn)
    requires
        took.len() <= ps.len(),
        took.len() <= tk.len() <= qs.len(),
        tk.take(took.len() as int) == took,
        forall|j: int| took.len() <= j < tk.len() ==> !#[trigger] tk[j],
        forall|j: int| 0 <= j < took.len() ==> #[trigger] qs[j] == ps[j],
        ran(old, path, now, ps, took, v),
    ensures
        ran(old, path, now, qs, tk, v),
    decreases tk.len(),
{
    let n = took.len() as int;
    if tk.len() == n {
        assert(tk =~= took);
        reveal(ran);
        reveal(ids_ran);
        lemma_prefix_same(path, now, old.out_log.len(), ps, took, qs, tk);
        assert(recs_run(v, old.rx_log + marked_pkts(path, now, old.out_log.len(), qs, tk), old.out_log));
    } else {
        let t = tk.drop_last();
        assert(t.take(n) =~= took) by {
            assert(tk.take(n) =~= t.take(n));
        }
        assert forall|j: int| n <= j < t.len() implies !#[trigger] t[j] by {
            assert(!tk[j]);
        }
        lemma_ran_skipped(old, path, now, ps, took, qs, t, v);
        assert(!tk[tk.len() - 1]);
        reveal(ran);
        reveal(ids_ran);
        assert(marked_pkts(path, now, old.out_log.len(), qs, tk) == marked_pkts(path, now, old.out_log.len(), qs, t));
        assert(took_ch(qs, tk) == took_ch(qs, t));
        assert forall|k: PacketKind| took_kind(qs, t, t.len() as int, k) implies #[trigger] took_kind(qs, tk, tk.len() as int, k) by {
            let j = choose|j: int| 0 <= j < t.len() && #[trigger] t[j] && qs[j].kind == k;
            assert(tk[j]);
        }
        assert forall|s: u64| took_ret(qs, t, t.len() as int, s) implies #[trigger] took_ret(qs, tk, tk.len() as int, s) by {
            let j = choose|j: int| 0 <= j < t.len() && #[trigger] t[j] && qs[j].frames.contains(SpecFrame::RetireConnectionId(s));
            assert(tk[j]);
        }
    }
}

/// The first pass, the connection still open: where it left the gate.
pub proof fn lemma_so_far_first(old: SpecConn, new: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>, took: Seq<bool>)
    requires
        rec_tied(old),
        recs_plain(old),
        old.v_phase_spec() is Open,
        new.v_phase_spec() is Open,
        conn_marked(old, new, path, len, ps, err, took),
        crate::conn::conn_frames_judged(old, new, path, len, ps, err),
        new.v_dgram_took(old, path, ps, took),
        new.hs == old.hs,
        new.live.complete == old.live.complete,
        new.live.live_h == old.live.live_h,
        new.out_log == old.out_log,
        new.rx_log == old.rx_log + marked_pkts(path, now, old.out_log.len(), ps, took),
        forall|i: int| 0 <= i < ps.len() ==> crate::payload::frames_received((#[trigger] ps[i]).frames, ps[i].kind),
    ensures
        so_far(old, path, now, ps, took, new),
{
    use crate::api_spec::conn_vocab::unfold;
    unfold::lemma_unfold_v_has_path(old, path);
    unfold::lemma_unfold_v_has_path(new, path);
    reveal(conn_marked);
    reveal(crate::conn::conn_frames_judged);
    lemma_owed_after(old, new, path, ps, took);
    reveal(so_far);
    if ps.len() == 0 {
        assert(ran(old, path, now, ps, took, old)) by {
            reveal(ran);
            reveal(ids_ran);
            reveal(rec_tied);
            reveal(recs_plain);
            assert(old.rx_log + marked_pkts(path, now, old.out_log.len(), ps, took) =~= old.rx_log);
        }
        lemma_gate_fields(old, new, path, len);
        lemma_ran_after(old, path, now, ps, took, old, new);
    } else {
        let (v0, k, v) = choose|v0: SpecConn, k: int, v: SpecConn| conn_counted(old, path, len, v0) && #[trigger] marks_from(v0, path, len, ps, k, v, new, err, took);
        lemma_walk_ran(old, v0, path, len, now, ps[0].dcid, ps, k, took.take(k), v);
        assert forall|j: int| took.take(k).len() <= j < took.len() implies !#[trigger] took[j] by {}
        lemma_ran_skipped(old, path, now, ps, took.take(k), ps, took, v);
        reveal(crate::conn::packet_stops);
        lemma_gate_fields(v, new, path, len);
        lemma_ran_keeps(old, path, now, ps, took, v);
        lemma_ran_after(old, path, now, ps, took, v, new);
    }
}

/// What `ran` says of the fields no pass writes.
proof fn lemma_ran_keeps(old: SpecConn, path: PathId, now: u64, ps: Seq<SpecPlain>, took: Seq<bool>, v: SpecConn)
    requires
        ran(old, path, now, ps, took, v),
    ensures
        v.hs == old.hs,
        v.live.complete == old.live.complete,
        v.live.live_h == old.live.live_h,
        no_room(v, path) ==> no_room(old, path),
{
    reveal(ran);
}

/// What the gate reads is kept where the level flags, the IDs and the records are.
proof fn lemma_gate_fields(v: SpecConn, n: SpecConn, path: PathId, len: usize)
    requires
        rxq_of(n) == rxq_of(v),
        crate::conn::gate_kept(v, n, path, len),
    ensures
        n.live.live_i == v.live.live_i,
        n.live.live_h == v.live.live_h,
        n.cids.local_cids == v.cids.local_cids,
        forall|k: PacketKind| #[trigger] n.v_recv(k) == v.v_recv(k),
        no_room(n, path) == no_room(v, path),
{
}

/// A further pass of one packet: what `so_far` says goes on, and if the packet was not processed, why.
#[verifier::spinoff_prover]
pub proof fn lemma_so_far_packet(old: SpecConn, m: SpecConn, n: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, took: Seq<bool>, p: SpecPlain,
    t: Seq<bool>)
    requires
        so_far(old, path, now, ps, took, m),
        ps.len() > 0,
        p.dcid == ps[0].dcid,
        rec_tied(m),
        recs_plain(m),
        m.v_phase_spec() is Open,
        conn_marked(m, n, path, len, seq![p], None, t),
        crate::conn::conn_frames_judged(m, n, path, len, seq![p], None),
        n.v_phase_spec() is Open ==> n.v_dgram_took(m, path, seq![p], t),
        n.hs == m.hs,
        n.live.complete == m.live.complete,
        n.live.live_h == m.live.live_h,
        n.out_log == m.out_log,
        n.rx_log == m.rx_log + marked_pkts(path, now, m.out_log.len(), seq![p], t),
        crate::payload::frames_received(p.frames, p.kind),
    ensures
        t.len() == 1,
        n.rx_log == old.rx_log + marked_pkts(path, now, old.out_log.len(), ps.push(p), took.push(t[0])),
        n.out_log == old.out_log,
        !t[0] ==> dropped_open(old, path, len, now, ps.push(p), took.push(t[0]), ps.len() as int),
        n.v_phase_spec() is Open ==> so_far(old, path, now, ps.push(p), took.push(t[0]), n),
{
    use crate::api_spec::conn_vocab::unfold;
    let one = seq![p];
    assert(t.len() == 1) by {
        reveal(conn_marked);
    }
    let (qs, tk) = (ps.push(p), took.push(t[0]));
    let sent = old.out_log.len();
    reveal(so_far);
    assert(tk.drop_last() =~= took);
    assert(qs.take(ps.len() as int) =~= ps);
    lemma_prefix_same(path, now, sent, ps, took, qs, took);
    let l = old.rx_log + marked_pkts(path, now, sent, ps, took);
    assert(marked_pkts(path, now, sent, one, t) == if t[0] { seq![RxPkt { path, now, sent, p }] } else { Seq::<RxPkt>::empty() }) by {
        assert(t.drop_last() =~= Seq::<bool>::empty());
        assert(marked_pkts(path, now, sent, one, t.drop_last()) =~= Seq::<RxPkt>::empty());
        assert(marked_pkts(path, now, sent, one, t) =~= if t[0] { seq![RxPkt { path, now, sent, p }] } else { Seq::<RxPkt>::empty() });
    }
    assert(n.rx_log =~= old.rx_log + marked_pkts(path, now, sent, qs, tk));
    if !t[0] {
        lemma_dropped_why(m, n, path, len, now, one, None, t, 0);
        assert(t =~= seq![false]);
        lemma_dropped_later(old, m, n, path, len, now, ps, took, p, t);
    }
    if n.v_phase_spec() is Open {
        lemma_owed_after(m, n, path, one, t);
        assert(took_ch(one, t) == if t[0] { v_count_ch(p.frames) as int } else { 0 }) by {
            assert(t.drop_last() =~= Seq::<bool>::empty());
            assert(took_ch(one, t.drop_last()) == 0);
        }
        assert(took_ch(qs, tk) == took_ch(ps, took) + took_ch(one, t));
        assert(owed_ch(m, path) <= owed_ch(old, path) + took_ch(ps, took)) by {
            reveal(ran);
        }
        reveal(conn_marked);
        let (v0, k, v) = choose|v0: SpecConn, k: int, v: SpecConn| conn_counted(m, path, len, v0) && #[trigger] marks_from(v0, path, len, one, k, v, n, None, t);
        lemma_ran_keeps(old, path, now, ps, took, m);
        lemma_gate_fields(m, v0, path, len);
        lemma_ran_after(old, path, now, ps, took, m, v0);
        reveal_with_fuel(marks_run, 2);
        reveal(crate::conn::packet_stops);
        if k == 0 {
            assert(v == v0 && !t[0]) by {
                assert(one.take(0) =~= Seq::<SpecPlain>::empty());
                assert(t.take(0) =~= Seq::<bool>::empty());
            }
            lemma_ran_skipped(old, path, now, ps, took, qs, tk, v0);
            lemma_gate_fields(v0, n, path, len);
            lemma_ran_keeps(old, path, now, qs, tk, v0);
            lemma_ran_after(old, path, now, qs, tk, v0, n);
        } else {
            assert(one.take(1) =~= one && t.take(1) =~= t);
            assert(one.drop_last() =~= Seq::<SpecPlain>::empty() && t.drop_last() =~= Seq::<bool>::empty());
            assert(packet_runs(v0, path, len, ps[0].dcid, p, v) && t[0] == packet_taken(v0, path, len, ps[0].dcid, p)) by {
                assert(one[0] == p);
            }
            assert(took.take(took.len() as int) =~= took);
            lemma_ran_skipped(old, path, now, ps, took, qs, took, v0);
            lemma_ran_one(old, old, path, len, now, ps[0].dcid, qs, tk, v0, v);
            lemma_gate_fields(v, n, path, len);
            lemma_ran_keeps(old, path, now, qs, tk, v);
            lemma_ran_after(old, path, now, qs, tk, v, n);
        }
    }
}

/// A further pass of an error alone, the connection still open after it.
pub proof fn lemma_so_far_error(old: SpecConn, m: SpecConn, n: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, took: Seq<bool>, c: u64, h: SpecPlain,
    t: Seq<bool>)
    requires
        so_far(old, path, now, ps, took, m),
        ps.len() > 0,
        h.dcid == ps[0].dcid,
        rec_tied(m),
        recs_plain(m),
        m.v_phase_spec() is Open,
        conn_marked(m, n, path, len, Seq::empty(), Some((c, h)), t),
        crate::conn::conn_frames_judged(m, n, path, len, Seq::empty(), Some((c, h))),
        crate::conn::conn_error_ends(n, path, len, Seq::empty(), Some((c, h))),
        n.v_phase_spec() is Open ==> n.v_dgram_took(m, path, Seq::empty(), t),
        n.hs == m.hs,
        n.live.complete == m.live.complete,
        n.live.live_h == m.live.live_h,
        n.out_log == m.out_log,
        n.rx_log == m.rx_log + marked_pkts(path, now, m.out_log.len(), Seq::empty(), t),
    ensures
        n.rx_log == old.rx_log + marked_pkts(path, now, old.out_log.len(), ps.push(h), took.push(false)),
        n.out_log == old.out_log,
        n.v_phase_spec() is Open ==> dropped_open(old, path, len, now, ps.push(h), took.push(false), ps.len() as int),
        n.v_phase_spec() is Open ==> so_far(old, path, now, ps.push(h), took.push(false), n),
{
    let none = Seq::<SpecPlain>::empty();
    let (qs, tk) = (ps.push(h), took.push(false));
    let sent = old.out_log.len();
    assert(t =~= Seq::<bool>::empty()) by {
        reveal(conn_marked);
    }
    reveal(so_far);
    assert(tk.drop_last() =~= took);
    lemma_prefix_same(path, now, sent, ps, took, qs, took);
    assert(marked_pkts(path, now, sent, none, t) =~= Seq::<RxPkt>::empty());
    assert(n.rx_log =~= old.rx_log + marked_pkts(path, now, sent, qs, tk));
    if n.v_phase_spec() is Open {
        lemma_error_why(m, n, path, len, now, none, c, h, t);
        assert(none.push(h) =~= seq![h] && t.push(false) =~= seq![false]);
        lemma_dropped_later(old, m, n, path, len, now, ps, took, h, seq![false]);
        lemma_owed_after(m, n, path, none, t);
        reveal(crate::conn::conn_frames_judged);
        assert(owed_ch(m, path) <= owed_ch(old, path) + took_ch(ps, took)) by {
            reveal(ran);
        }
        assert forall|j: int| took.len() <= j < tk.len() implies !#[trigger] tk[j] by {}
        assert(tk.take(took.len() as int) =~= took);
        lemma_ran_skipped(old, path, now, ps, took, qs, tk, m);
        lemma_gate_fields(m, n, path, len);
        lemma_ran_keeps(old, path, now, qs, tk, m);
        assert(took_ch(qs, tk) == took_ch(ps, took));
        lemma_ran_after(old, path, now, qs, tk, m, n);
    }
}

/// A packet dropped by a further pass, by that pass's own state, is dropped by the datagram's.
#[verifier::spinoff_prover]
proof fn lemma_dropped_later(old: SpecConn, m: SpecConn, n: SpecConn, path: PathId, len: usize, now: u64, ps: Seq<SpecPlain>, took: Seq<bool>, p: SpecPlain,
    t: Seq<bool>)
    requires
        so_far(old, path, now, ps, took, m),
        ps.len() > 0,
        p.dcid == ps[0].dcid,
        t == seq![false],
        n.v_phase_spec() is Open || n.v_phase_spec() !is Open,
        dropped_for(m, n, path, len, now, seq![p], t, 0),
    ensures
        dropped_open(old, path, len, now, ps.push(p), took.push(false), ps.len() as int),
{
    let one = seq![p];
    let (qs, tk, i) = (ps.push(p), took.push(false), ps.len() as int);
    let sent = old.out_log.len();
    reveal(so_far);
    reveal(ran);
    reveal(dropped_for);
    reveal(dropped_open);
    assert(tk.take(i) =~= took);
    assert(t.take(0) =~= Seq::<bool>::empty());
    assert forall|j: int| 0 <= j < took.len() implies #[trigger] qs[j] == ps[j] by {}
    lemma_prefix_same(path, now, sent, ps, took, qs, took);
    assert(!ended_before(n, t, 0));
    assert(marked_pkts(path, now, m.out_log.len(), one, t.take(0)) =~= Seq::<RxPkt>::empty());
    assert(m.rx_log + Seq::<RxPkt>::empty() =~= m.rx_log);
    assert(took_ch(one, t.take(0)) == 0);
    if not_ours(m, path, len, one, t, 0) {
        assert(!took_kind(one, t, 0, PacketKind::Handshake));
        assert(qs[0] == ps[0] && qs[i] == p);
        assert forall|k: PacketKind| took_kind(ps, took, took.len() as int, k) implies #[trigger] took_kind(qs, tk, i, k) by {
            let j = choose|j: int| 0 <= j < i && #[trigger] took[j] && ps[j].kind == k;
            assert(tk[j] && qs[j].kind == k);
        }
        if id_out(m, one, t, 0, p.dcid) {
            assert(!local_has_cid(m.cids.local_cids.active_spec(), p.dcid)) by {
                let a = m.cids.local_cids.active_spec();
                assert forall|e: LocalEntry| !(#[trigger] a.contains(e) && e.1@ == p.dcid && took_ret(one, t, 0, e.0)) by {}
            }
            assert(qs.take(took.len() as int) =~= ps);
            assert(tk.take(i) =~= took);
            assert(ids_ran(old.cids.local_cids, qs, tk.take(i), m.cids.local_cids)) by {
                reveal(ids_ran);
            }
            lemma_ids_out(old, qs, tk, i, m.cids.local_cids, p.dcid);
        }
        assert(not_ours(old, path, len, qs, tk, i));
    }
}

} // verus!

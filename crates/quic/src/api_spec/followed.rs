//! Where the connection is after a datagram, by its log of packets processed (RFC 9000 §9.3): the last one, if it is the 1-RTT packet of
//! the highest number and did more than probe, took the connection to its path, or the connection could not go there (`rx_followed`).
//! Said of the log alone, so a caller that enters the packets in a log of its own can carry it on.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::conn_paths::*;
use super::conn_view::*;
use super::acks::rx_has;
use super::refusals::*;
use crate::ack_track::*;
#[cfg(verus_keep_ghost)]
use crate::conn::*;
use crate::datagram::PathId;
use crate::payload::PacketKind;
use crate::datagram::SpecPlain;
#[cfg(verus_keep_ghost)]
use crate::rfc_conn::marked_pkts;

verus! {

/// No 1-RTT packet of `l` has a higher number than `pn`.
pub open spec fn highest(l: Seq<RxPkt>, pn: u64) -> bool {
    forall|i: int| 0 <= i < l.len() && (#[trigger] l[i]).p.kind is OneRtt ==> l[i].p.pn <= pn
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3
//# An endpoint only changes the address to which it sends packets in
//# response to the highest-numbered non-probing packet.
/// A step from `o` to `n` that processed packets of a datagram on `path`, `n` open: if the last was the 1-RTT packet of the highest number yet, the connection
/// followed it (`path_followed`).
#[verifier::opaque]
pub open spec fn rx_followed(o: SpecConn, n: SpecConn, path: PathId) -> bool {
    n.v_phase_spec() is Open && n.rx_log.len() > o.rx_log.len() && n.rx_log.last().p.kind is OneRtt && highest(n.rx_log, n.rx_log.last().p.pn)
        ==> path_followed(n.paths.paths, n.cids.peer_cids.entries(), path, n.rx_log.last().p.frames)
}

/// The 1-RTT record of `v` holds packets of `l` alone, and its largest number is one of them.
spec fn top_in(v: SpecConn, l: Seq<RxPkt>) -> bool {
    let r = v.v_recv(PacketKind::OneRtt);
    &&& forall|q: u64| #[trigger] r.received_pns().contains(q) ==> rx_has(l, PacketKind::OneRtt, q)
    &&& r.top() matches Some(t) ==> r.received_pns().contains(t.0)
}

proof fn lemma_has_push(l: Seq<RxPkt>, x: RxPkt, k: PacketKind, q: u64)
    ensures
        rx_has(l, k, q) ==> rx_has(l.push(x), k, q),
        x.p.kind == k && x.p.pn == q ==> rx_has(l.push(x), k, q),
{
    let m = l.push(x);
    assert(m[l.len() as int] == x);
    if rx_has(l, k, q) {
        let j = choose|j: int| 0 <= j < l.len() && (#[trigger] l[j]).p.kind == k && l[j].p.pn == q;
        assert(m[j] == l[j]);
    }
}

/// The packets `ps` from `v` to `v2`, `l` processed before them: the last one processed, if any.
#[verifier::spinoff_prover]
proof fn lemma_marks_followed(l: Seq<RxPkt>, now: u64, sent: nat, v: SpecConn, path: PathId, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>, took: Seq<bool>,
    v2: SpecConn)
    requires
        marks_run(v, path, len, first, ps, took, v2),
        top_in(v, l),
    ensures
        ({
            let a = marked_pkts(path, now, sent, ps, took);
            let x = (l + a).last();
            &&& top_in(v2, l + a)
            &&& a.len() > 0 && x.p.kind is OneRtt && highest(l + a, x.p.pn) ==> path_followed(v2.paths.paths, v2.cids.peer_cids.entries(), path, x.p.frames)
        }),
    decreases ps.len(),
{
    reveal(marks_run);
    let a = marked_pkts(path, now, sent, ps, took);
    if ps.len() == 0 {
        assert(l + a =~= l);
    } else {
        let p = ps.last();
        let m = choose|m: SpecConn| marks_run(v, path, len, first, ps.drop_last(), took.drop_last(), m) && #[trigger] packet_runs(m, path, len, first, p, v2)
            && took.last() == packet_taken(m, path, len, first, p);
        lemma_marks_followed(l, now, sent, v, path, len, first, ps.drop_last(), took.drop_last(), m);
        lemma_marked_less(path, now, sent, ps, took.drop_last());
        reveal(packet_runs);
        let b = marked_pkts(path, now, sent, ps, took.drop_last());
        if took.last() {
            lemma_one_followed(l + b, RxPkt { path, now, sent, p }, m, v2);
            assert(l + a =~= (l + b).push(RxPkt { path, now, sent, p }));
        }
    }
}

/// The marks of the packets but the last do not read the last.
proof fn lemma_marked_less(path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        took.len() < ps.len(),
    ensures
        marked_pkts(path, now, sent, ps, took) == marked_pkts(path, now, sent, ps.drop_last(), took),
    decreases took.len(),
{
    if took.len() > 0 {
        lemma_marked_less(path, now, sent, ps, took.drop_last());
    }
}

/// One packet processed, `x` in the log.
#[verifier::spinoff_prover]
proof fn lemma_one_followed(l: Seq<RxPkt>, x: RxPkt, m: SpecConn, v2: SpecConn)
    requires
        top_in(m, l),
        gate_moves(m, x.path, x.p, v2),
    ensures
        top_in(v2, l.push(x)),
        x.p.kind is OneRtt && highest(l.push(x), x.p.pn) ==> path_followed(v2.paths.paths, v2.cids.peer_cids.entries(), x.path, x.p.frames),
{
    reveal(gate_moves);
    let k = PacketKind::OneRtt;
    let (r, r2, g) = (m.v_recv(k), v2.v_recv(k), l.push(x));
    assert forall|q: u64| #[trigger] r2.received_pns().contains(q) implies rx_has(g, k, q) by {
        lemma_has_push(l, x, k, q);
        assert(r.received_pns().contains(q) || x.p.kind == k && q == x.p.pn);
    }
    if x.p.kind is OneRtt && highest(g, x.p.pn) {
        if r.top() is Some {
            let t = r.top()->Some_0.0;
            assert(rx_has(l, k, t));
            lemma_has_push(l, x, k, t);
        }
        r2.lemma_top();
    }
}

/// `on_datagram`.
#[verifier::spinoff_prover]
pub proof fn lemma_dgram_followed(o: SpecConn, n: SpecConn, path: PathId, len: usize, now: u64, sent: nat, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>,
    took: Seq<bool>)
    requires
        conn_marked(o, n, path, len, ps, err, took),
        n.rx_log == o.rx_log + marked_pkts(path, now, sent, ps, took),
        n.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
        o.v_phase_spec() is Open ==> rec_tied(o) && recs_plain(o),
    ensures
        rx_followed(o, n, path),
{
    reveal(rx_followed);
    reveal(conn_marked);
    let k = PacketKind::OneRtt;
    if n.v_phase_spec() is Open && n.rx_log.len() > o.rx_log.len() {
        let (v0, i, v) = choose|v0: SpecConn, i: int, v: SpecConn| conn_counted(o, path, len, v0) && #[trigger] marks_from(v0, path, len, ps, i, v, n, err, took);
        assert(top_in(v0, o.rx_log)) by {
            reveal(rec_tied);
            reveal(recs_plain);
            super::conn_vocab::unfold::lemma_unfold_v_pns_same(v0, o);
            super::conn_vocab::unfold::lemma_unfold_v_phase_spec(v0);
            super::conn_vocab::unfold::lemma_unfold_v_recv(v0, k);
            super::conn_vocab::unfold::lemma_unfold_v_recv(o, k);
            assert(rec_of(o.v_recv(k), o.rx_log, o.out_log, k));
            assert forall|q: u64| #[trigger] v0.v_recv(k).received_pns().contains(q) implies rx_has(o.rx_log, k, q) by {
                lemma_got_pns(o.rx_log, k, q);
            }
            assert(rec_plain(o.v_recv(k)));
        }
        lemma_marks_followed(o.rx_log, now, sent, v0, path, len, ps[0].dcid, ps.take(i), took.take(i), v);
        lemma_marked_prefix(path, now, sent, ps, took, i);
        assert(reaches(n.paths.paths, path) == reaches(v.paths.paths, path));
        assert(crate::conn::rxq_of(n).peer_cids == crate::conn::rxq_of(v).peer_cids) by {
            reveal(crate::conn::packet_stops);
        }
    }
}

/// A step from `o` to `n` that processed no packet left the connection on its path, also if it ended it (RFC 9000 §9.3: "An endpoint only changes
/// the address to which it sends packets in response to the highest-numbered non-probing packet").
#[verifier::opaque]
pub open spec fn rx_still(o: SpecConn, n: SpecConn) -> bool {
    &&& n.v_phase_spec() is Open ==> o.v_phase_spec() is Open
    &&& n.rx_log.len() == o.rx_log.len() ==> n.paths.paths.active_spec() == o.paths.paths.active_spec()
}

/// Packets none of which was processed.
proof fn lemma_marks_still(v: SpecConn, path: PathId, now: u64, sent: nat, len: usize, first: Seq<u8>, ps: Seq<SpecPlain>, took: Seq<bool>, v2: SpecConn)
    requires
        marks_run(v, path, len, first, ps, took, v2),
        marked_pkts(path, now, sent, ps, took).len() == 0,
    ensures
        v2 == v,
    decreases ps.len(),
{
    reveal(marks_run);
    if ps.len() > 0 {
        let m = choose|m: SpecConn| marks_run(v, path, len, first, ps.drop_last(), took.drop_last(), m) && #[trigger] packet_runs(m, path, len, first, ps.last(), v2)
            && took.last() == packet_taken(m, path, len, first, ps.last());
        lemma_marked_less(path, now, sent, ps, took.drop_last());
        lemma_marks_still(v, path, now, sent, len, first, ps.drop_last(), took.drop_last(), m);
        reveal(packet_runs);
    }
}

/// `on_datagram`.
#[verifier::spinoff_prover]
pub proof fn lemma_dgram_still(o: SpecConn, n: SpecConn, path: PathId, len: usize, now: u64, sent: nat, ps: Seq<SpecPlain>, err: Option<(u64, SpecPlain)>,
    took: Seq<bool>)
    requires
        conn_marked(o, n, path, len, ps, err, took),
        n.rx_log == o.rx_log + marked_pkts(path, now, sent, ps, took),
        n.v_phase_spec() is Open ==> o.v_phase_spec() is Open,
    ensures
        rx_still(o, n),
{
    reveal(rx_still);
    reveal(conn_marked);
    if o.v_phase_spec() is Open && n.rx_log.len() == o.rx_log.len() && ps.len() > 0 {
        let (v0, i, v) = choose|v0: SpecConn, i: int, v: SpecConn| conn_counted(o, path, len, v0) && #[trigger] marks_from(v0, path, len, ps, i, v, n, err, took);
        lemma_marked_none(path, now, sent, ps, took);
        assert(i < ps.len() ==> !took[i]);
        lemma_marked_prefix(path, now, sent, ps, took, i);
        lemma_marks_still(v0, path, now, sent, len, ps[0].dcid, ps.take(i), took.take(i), v);
    }
}

/// No packet, so none is marked.
proof fn lemma_marked_none(path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        took.len() <= ps.len(),
        marked_pkts(path, now, sent, ps, took).len() == 0,
    ensures
        forall|j: int| 0 <= j < took.len() ==> !#[trigger] took[j],
    decreases took.len(),
{
    if took.len() > 0 {
        let t = took.drop_last();
        lemma_marked_none(path, now, sent, ps, t);
        assert forall|j: int| 0 <= j < took.len() implies !#[trigger] took[j] by {
            if j < t.len() {
                assert(!t[j]);
            }
        }
    }
}

/// None is marked from the `i`th on.
proof fn lemma_marked_prefix(path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>, i: int)
    requires
        0 <= i <= took.len() <= ps.len(),
        forall|j: int| i <= j < took.len() ==> !#[trigger] took[j],
    ensures
        marked_pkts(path, now, sent, ps, took) == marked_pkts(path, now, sent, ps.take(i), took.take(i)),
    decreases took.len(),
{
    if took.len() > i {
        let t = took.drop_last();
        lemma_marked_prefix(path, now, sent, ps, t, i);
        assert(t.take(i) =~= took.take(i));
        assert(!took[took.len() - 1]);
    } else {
        assert(took.take(i) =~= took);
        lemma_marked_reads(path, now, sent, ps, took);
    }
}

/// The marks read as many packets as there are.
proof fn lemma_marked_reads(path: PathId, now: u64, sent: nat, ps: Seq<SpecPlain>, took: Seq<bool>)
    requires
        took.len() <= ps.len(),
    ensures
        marked_pkts(path, now, sent, ps, took) == marked_pkts(path, now, sent, ps.take(took.len() as int), took),
    decreases ps.len(),
{
    if took.len() < ps.len() {
        lemma_marked_less(path, now, sent, ps, took);
        lemma_marked_reads(path, now, sent, ps.drop_last(), took);
        assert(ps.drop_last().take(took.len() as int) =~= ps.take(took.len() as int));
    } else {
        assert(ps.take(took.len() as int) =~= ps);
    }
}

/// The steps that process no packet and move no path.
pub proof fn lemma_followed_quiet(a: SpecConn, b: SpecConn, c: SpecConn, path: PathId)
    requires
        rx_followed(a, b, path),
        c.v_phase_spec() is Open ==> b.v_phase_spec() is Open,
        c.rx_log == b.rx_log,
        c.paths.paths == b.paths.paths,
        c.cids.peer_cids.entries() == b.cids.peer_cids.entries(),
    ensures
        rx_followed(a, c, path),
{
    reveal(rx_followed);
}

/// A step after one that processed no 1-RTT packet.
pub proof fn lemma_followed_next(a: SpecConn, b: SpecConn, c: SpecConn, path: PathId)
    requires
        a.rx_log.len() <= b.rx_log.len() <= c.rx_log.len(),
        c.rx_log.len() == b.rx_log.len() ==> c.rx_log == b.rx_log,
        b.rx_log.len() > a.rx_log.len() ==> !(b.rx_log.last().p.kind is OneRtt),
        rx_followed(b, c, path),
    ensures
        rx_followed(a, c, path),
{
    reveal(rx_followed);
}

} // verus!

//! What the client's ACK frames of the good run decide of our packets (`fate`): one, HANDSHAKE_DONE's, is acknowledged and then
//! counted, and nothing else is left to do before the next event (`settled`).
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::alert::act_fine;
#[cfg(verus_keep_ghost)]
use crate::critic::get::calm::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::folds::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::run::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::state::*;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

verus! {

/// No ACK frame of `fs` in packets of `k` names a number past `b`.
pub open spec fn tops(fs: Seq<Fr>, k: PacketKind, b: u64) -> bool {
    forall|i: int| 0 <= i < fs.len() && (#[trigger] fs[i]).k == k ==> (fs[i].f matches SpecFrame::Ack(x) ==> x.largest <= b)
}

pub proof fn lemma_tops(fs: Seq<Fr>, k: PacketKind, b: u64)
    requires
        tops(fs, k, b),
    ensures
        top_named(fs, k) matches Some(m) ==> m <= b,
    decreases fs.len(),
{
    if fs.len() > 0 {
        assert(fs.last() == fs[fs.len() - 1]);
        assert(tops(fs.drop_last(), k, b)) by {
            assert forall|i: int| 0 <= i < fs.drop_last().len() && (#[trigger] fs.drop_last()[i]).k == k implies (fs.drop_last()[i].f matches SpecFrame::Ack(x)
                ==> x.largest <= b) by {
                assert(fs.drop_last()[i] == fs[i]);
            }
        }
        lemma_tops(fs.drop_last(), k, b);
    }
}

/// The packet that `o` opened decides nothing of `x`: no frame of it names `x`, and none is of a number past `x`'s.
pub proof fn lemma_no_fate(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, x: Pkt)
    requires
        o is Opened,
        !is_acked(q, x.k, x.pn) && !is_lost(q, x.k, x.pn),
        0 <= n <= o->Opened_p.frames.len(),
        x.k == o->Opened_p.kind ==> tops(frames_in(h, q), x.k, x.pn) && forall|i: int| 0 <= i < o->Opened_p.frames.len() ==> !names_pkt(
            #[trigger] o->Opened_p.frames[i],
            x.k,
            x,
        ) && (o->Opened_p.frames[i] matches SpecFrame::Ack(y) ==> y.largest <= x.pn),
    ensures
        fate(h, cfg, l, q, o, n, x) is None,
    decreases n,
{
    if n > 0 {
        lemma_no_fate(h, cfg, l, q, o, n - 1, x);
        let p = o->Opened_p;
        if x.k == p.kind {
            let fs = frs(p.kind, p.pn, 0, arbitrary(), p.frames.take(n));
            assert(tops(fs, x.k, x.pn)) by {
                assert forall|i: int| 0 <= i < fs.len() && (#[trigger] fs[i]).k == x.k implies (fs[i].f matches SpecFrame::Ack(y) ==> y.largest <= x.pn) by {
                    assert(fs[i].f == p.frames[i]);
                }
            }
            lemma_tops(fs, x.k, x.pn);
            lemma_tops(frames_in(h, q), x.k, x.pn);
            assert(!names_pkt(p.frames[n - 1], x.k, x));
        }
    }
}

/// Acts that open nothing leave `fated` as it was.
proof fn lemma_fated_since(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, m: int, x: Pkt)
    requires
        0 < m <= a.len(),
        a[m - 1] is Opened,
        forall|i: int| m <= i < a.len() ==> !((#[trigger] a[i]) is Opened),
    ensures
        fated(h, cfg, l, a, x) == fate(h, cfg, l, a.take(m - 1), a[m - 1], a[m - 1]->Opened_p.frames.len() as int, x),
    decreases a.len(),
{
    if m == a.len() {
        assert(a.take(m - 1) =~= a.drop_last());
    } else {
        assert(!(a[a.len() - 1] is Opened));
        let b = a.drop_last();
        assert(b.take(m - 1) =~= a.take(m - 1));
        lemma_fated_since(h, cfg, l, b, m, x);
    }
}

/// The packet the connection opened last, by act `n`.
pub open spec fn newest(n: nat) -> nat {
    if n <= 4 {
        0
    } else if n <= 8 {
        4
    } else if n <= 16 {
        8
    } else {
        16
    }
}

proof fn lemma_fated_run(r: Run, n: nat, x: Pkt)
    requires
        1 <= n,
        within(r, n),
        r.p.kind is Initial,
    ensures
        fated(hist(r), r.cfg, life(r), upto(r, n), x) == fate(
            hist(r),
            r.cfg,
            life(r),
            upto(r, newest(n)),
            act(r, newest(n) as int),
            act(r, newest(n) as int)->Opened_p.frames.len() as int,
            x,
        ),
{
    let m = newest(n);
    lemma_opened(r, n);
    lemma_take(r, m, n);
    assert(upto(r, n)[m as int] == act(r, m as int));
    lemma_fated_since(hist(r), r.cfg, life(r), upto(r, n), m as int + 1, x);
}

/// HANDSHAKE_DONE's packet is acknowledged by the client's second 1-RTT frame but one.
proof fn lemma_done_fate(r: Run)
    requires
        calm_run(r),
    ensures
        fate(hist(r), r.cfg, life(r), upto(r, 8), act(r, 8), 3, pkt_of(r.t2, r.from, o_done(r))) == Some(false),
{
    let (h, l, q, o) = (hist(r), life(r), upto(r, 8), act(r, 8));
    let x = pkt_of(r.t2, r.from, o_done(r));
    lemma_opened(r, 8);
    lemma_one(0);
    let fs = o->Opened_p.frames;
    assert(fs.len() == 3 && fs[0] is Stream && fs[1] is Stream && fs[2] == one(0));
    assert(!news(h, r.cfg, l, q, o, 0) && !news(h, r.cfg, l, q, o, 1));
    assert(fate(h, r.cfg, l, q, o, 0, x) is None);
    assert(fate(h, r.cfg, l, q, o, 1, x) is None);
    assert(fate(h, r.cfg, l, q, o, 2, x) is None);
    assert(names_pkt(fs[2], x.k, x));
}

/// Nothing the client's ACKs decided is left to do, once the one packet they name is acknowledged.
pub proof fn lemma_settled(r: Run, n: nat)
    requires
        calm_run(r),
        within(r, n),
        1 <= n <= 4 || 6 <= n <= 8 || 13 <= n <= 16,
    ensures
        settled(hist(r), r.cfg, life(r), upto(r, n)),
{
    let (h, l, a) = (hist(r), life(r), upto(r, n));
    lemma_packets(r, n);
    lemma_opened(r, n);
    lemma_discarded(r, n);
    let xs = packets(r, n);
    assert forall|i: int| 0 <= i < pkts(h, a).len() && #[trigger] pkts(h, a)[i].counts && outstanding(h, r.cfg, l, a, pkts(h, a)[i]) implies fated(
        h,
        r.cfg,
        l,
        a,
        pkts(h, a)[i],
    ) is None by {
        let x = xs[i];
        let m = newest(n);
        assert(i == 0 || i == 1 || i == 2 || i == 3);
        lemma_fated_run(r, n, x);
        lemma_opened(r, m);
        lemma_one(0);
        if n >= 13 {
            assert(a[12] == act(r, 12));
            assert(is_acked(a, PacketKind::OneRtt, 0));
            assert(i == 3);
            lemma_got(r, m);
        }
        lemma_no_fate(h, r.cfg, l, upto(r, m), act(r, m as int), act(r, m as int)->Opened_p.frames.len() as int, x);
    }
}

/// The client's ACK of HANDSHAKE_DONE is taken.
pub proof fn lemma_acked_act(r: Run)
    requires
        good_run(r),
    ensures
        act_fine(hist(r), r.cfg, life(r), upto(r, 12), act(r, 12)),
{
    let a = upto(r, 12);
    lemma_packets(r, 12);
    lemma_opened(r, 12);
    lemma_discarded(r, 12);
    let xs = packets(r, 12);
    let x = pkt_of(r.t2, r.from, o_done(r));
    assert(xs.last() == x);
    assert(find_pkt(xs, PacketKind::OneRtt, 0) == Some(x));
    assert(eliciting(o_done(r).frames)) by {
        assert(o_done(r).frames[0] is HandshakeDone);
    }
    lemma_done_fate(r);
    lemma_fated_run(r, 12, x);
    assert(a.last() == act(r, 11));
    reveal(act_fine);
}

/// The controller takes that packet; its window was not in use.
pub proof fn lemma_counted_act(r: Run)
    requires
        good_run(r),
    ensures
        act_fine(hist(r), r.cfg, life(r), upto(r, 14), act(r, 14)),
{
    let a = upto(r, 14);
    lemma_packets(r, 14);
    lemma_opened(r, 14);
    lemma_discarded(r, 14);
    let xs = packets(r, 14);
    let x = pkt_of(r.t2, r.from, o_done(r));
    assert(xs.last() == pkt_of(r.t3, r.from, o_resp(r)) && xs.drop_last().last() == x);
    assert(find_pkt(xs.drop_last(), PacketKind::OneRtt, 0) == Some(x));
    assert(find_pkt(xs, PacketKind::OneRtt, 0) == Some(x));
    assert(eliciting(o_done(r).frames)) by {
        assert(o_done(r).frames[0] is HandshakeDone);
    }
    assert(a[12] == act(r, 12));
    assert(is_acked(a, PacketKind::OneRtt, 0));
    assert(a.last() == act(r, 13));
    reveal(act_fine);
}

} // verus!

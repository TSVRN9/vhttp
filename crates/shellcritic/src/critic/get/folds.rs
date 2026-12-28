//! What the statement's folds make of the good run's acts.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::get::run::*;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::datagram::{SpecOutPacket, SpecPlain};
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

verus! {

/// The time act `n` is done at.
pub open spec fn when(r: Run, n: nat) -> u64 {
    if n == 0 {
        0
    } else if n <= 3 {
        r.t1
    } else if n <= 7 {
        r.t2
    } else if n <= 15 {
        r.t3
    } else {
        r.t4
    }
}

pub open spec fn tick_at(r: Run, n: nat) -> Option<int> {
    if n <= 3 {
        None
    } else if n <= 7 {
        Some(5 + z(r))
    } else if n <= 15 {
        Some(9 + z(r))
    } else {
        Some(13 + z(r))
    }
}

pub open spec fn fr(k: PacketKind, pn: u64, now: u64, r: Run, f: SpecFrame) -> Fr {
    Fr { k, pn, now, peer: r.from, f }
}

/// The frames received by the first `n` acts.
pub open spec fn got(r: Run, n: nat) -> Seq<Fr> {
    let g1 = Seq::empty().push(fr(PacketKind::Initial, r.p.pn, r.t1, r, r.p.frames[0]));
    let g2 = g1.push(fr(PacketKind::Handshake, 0, r.t2, r, c_fin(r).frames[0])).push(fr(PacketKind::Handshake, 0, r.t2, r, c_fin(r).frames[1]));
    let g3 = g2.push(fr(PacketKind::OneRtt, 0, r.t3, r, c_get(r).frames[0])).push(fr(PacketKind::OneRtt, 0, r.t3, r, c_get(r).frames[1])).push(fr(PacketKind::OneRtt, 0, r.t3, r, c_get(r).frames[2]));
    if n == 0 {
        Seq::empty()
    } else if n <= 4 {
        g1
    } else if n <= 8 {
        g2
    } else if n <= 16 {
        g3
    } else {
        g3.push(fr(PacketKind::OneRtt, 1, r.t4, r, c_close(r).frames[0])).push(fr(PacketKind::OneRtt, 1, r.t4, r, c_close(r).frames[1]))
    }
}

/// The frames sent by them.
pub open spec fn sent(r: Run, n: nat) -> Seq<Fr> {
    let s1 = Seq::empty().push(fr(PacketKind::Initial, 0, r.t1, r, o_hello(r).frames[0])).push(
        fr(PacketKind::Initial, 0, r.t1, r, o_hello(r).frames[1]),
    ).push(fr(PacketKind::Handshake, 0, r.t1, r, o_flight(r).frames[0]));
    let s2 = s1.push(fr(PacketKind::OneRtt, 0, r.t2, r, o_done(r).frames[0])).push(fr(PacketKind::OneRtt, 0, r.t2, r, o_done(r).frames[1])).push(
        fr(PacketKind::OneRtt, 0, r.t2, r, o_done(r).frames[2]),
    );
    if n <= 2 {
        Seq::empty()
    } else if n <= 6 {
        s1
    } else if n <= 13 {
        s2
    } else {
        s2.push(fr(PacketKind::OneRtt, 1, r.t3, r, o_resp(r).frames[0])).push(fr(PacketKind::OneRtt, 1, r.t3, r, o_resp(r).frames[1]))
    }
}

/// The packets sent by them.
pub open spec fn packets(r: Run, n: nat) -> Seq<Pkt> {
    let x1 = Seq::empty().push(pkt_of(r.t1, r.from, o_hello(r))).push(pkt_of(r.t1, r.from, o_flight(r)));
    let x2 = x1.push(pkt_of(r.t2, r.from, o_done(r)));
    if n <= 2 {
        Seq::empty()
    } else if n <= 6 {
        x1
    } else if n <= 13 {
        x2
    } else {
        x2.push(pkt_of(r.t3, r.from, o_resp(r)))
    }
}

pub proof fn lemma_event(r: Run)
    ensures
        hist(r).len() == if r.short { 13 + z(r) } else { 16 + z(r) },
        forall|i: int| 0 <= i < hist(r).len() ==> #[trigger] hist(r)[i] == event(r, i),
{
}

pub proof fn lemma_when(r: Run, n: nat)
    requires
        within(r, n),
    ensures
        time_of(hist(r), upto(r, n)) == when(r, n),
        last_tick(upto(r, n)) == tick_at(r, n),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_upto(r, m);
        lemma_when(r, m);
        lemma_event(r);
        lemma_each(m as int);
    }
}

/// An act is one of the seventeen.
pub proof fn lemma_each(i: int)
    requires
        0 <= i < 17,
    ensures
        i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7 || i == 8 || i == 9 || i == 10 || i == 11 || i == 12 || i
            == 13 || i == 14 || i == 15 || i == 16,
{
}

proof fn lemma_frs_one(k: PacketKind, pn: u64, now: u64, r: Run, fs: Seq<SpecFrame>)
    requires
        fs.len() == 1,
    ensures
        frs(k, pn, now, r.from, fs) == Seq::empty().push(fr(k, pn, now, r, fs[0])),
{
    assert(frs(k, pn, now, r.from, fs) =~= Seq::empty().push(fr(k, pn, now, r, fs[0])));
}

proof fn lemma_frs_two(k: PacketKind, pn: u64, now: u64, r: Run, fs: Seq<SpecFrame>)
    requires
        fs.len() == 2,
    ensures
        frs(k, pn, now, r.from, fs) == Seq::empty().push(fr(k, pn, now, r, fs[0])).push(fr(k, pn, now, r, fs[1])),
{
    assert(frs(k, pn, now, r.from, fs) =~= Seq::empty().push(fr(k, pn, now, r, fs[0])).push(fr(k, pn, now, r, fs[1])));
}

proof fn lemma_frs_three(k: PacketKind, pn: u64, now: u64, r: Run, fs: Seq<SpecFrame>)
    requires
        fs.len() == 3,
    ensures
        frs(k, pn, now, r.from, fs) == Seq::empty().push(fr(k, pn, now, r, fs[0])).push(fr(k, pn, now, r, fs[1])).push(fr(k, pn, now, r, fs[2])),
{
    assert(frs(k, pn, now, r.from, fs) =~= Seq::empty().push(fr(k, pn, now, r, fs[0])).push(fr(k, pn, now, r, fs[1])).push(fr(k, pn, now, r, fs[2])));
}

pub proof fn lemma_got(r: Run, n: nat)
    requires
        within(r, n),
        r.p.kind is Initial,
        r.p.frames.len() == 1,
    ensures
        frames_in(hist(r), upto(r, n)) == got(r, n),
    decreases n,
{
    if n == 0 {
        assert(frames_in(hist(r), upto(r, 0)) =~= got(r, 0));
    } else {
        let m = (n - 1) as nat;
        lemma_upto(r, m);
        lemma_got(r, m);
        lemma_when(r, n);
        lemma_event(r);
        lemma_each(m as int);
        lemma_frs_one(PacketKind::Initial, r.p.pn, r.t1, r, r.p.frames);
        lemma_frs_two(PacketKind::Handshake, 0, r.t2, r, c_fin(r).frames);
        lemma_frs_three(PacketKind::OneRtt, 0, r.t3, r, c_get(r).frames);
        lemma_frs_two(PacketKind::OneRtt, 1, r.t4, r, c_close(r).frames);
        assert(frames_in(hist(r), upto(r, n)) =~= got(r, n));
    }
}

/// `frames_of` one packet.
pub proof fn lemma_of_one(now: u64, to: Addr, p: SpecOutPacket)
    ensures
        frames_of(now, to, just(p)) == frs(p.kind, p.pn, now, to, p.frames),
{
    assert(just(p).drop_last() =~= Seq::<SpecOutPacket>::empty());
    assert(frames_of(now, to, just(p).drop_last()) =~= Seq::<Fr>::empty());
    assert(frames_of(now, to, just(p)) =~= frs(p.kind, p.pn, now, to, p.frames));
}

pub proof fn lemma_of_two(now: u64, to: Addr, p: SpecOutPacket, q: SpecOutPacket)
    ensures
        frames_of(now, to, two(p, q)) == frs(p.kind, p.pn, now, to, p.frames) + frs(q.kind, q.pn, now, to, q.frames),
{
    assert(two(p, q).drop_last() =~= just(p));
    lemma_of_one(now, to, p);
}

pub proof fn lemma_sent(r: Run, n: nat)
    requires
        inside(r, n),
    ensures
        frames_out(hist(r), upto(r, n)) == sent(r, n),
    decreases n,
{
    if n == 0 {
        assert(frames_out(hist(r), upto(r, 0)) =~= sent(r, 0));
    } else {
        let m = (n - 1) as nat;
        lemma_upto(r, m);
        lemma_sent(r, m);
        lemma_event(r);
        lemma_each(m as int);
        lemma_of_two(r.t1, r.from, o_hello(r), o_flight(r));
        lemma_of_one(r.t2, r.from, o_done(r));
        lemma_of_one(r.t3, r.from, o_resp(r));
        lemma_frs_two(PacketKind::Initial, 0, r.t1, r, o_hello(r).frames);
        lemma_frs_one(PacketKind::Handshake, 0, r.t1, r, o_flight(r).frames);
        lemma_frs_three(PacketKind::OneRtt, 0, r.t2, r, o_done(r).frames);
        lemma_frs_two(PacketKind::OneRtt, 1, r.t3, r, o_resp(r).frames);
        assert(frames_out(hist(r), upto(r, n)) =~= sent(r, n));
    }
}

pub proof fn lemma_packets(r: Run, n: nat)
    requires
        inside(r, n),
    ensures
        pkts(hist(r), upto(r, n)) == packets(r, n),
    decreases n,
{
    if n == 0 {
        assert(pkts(hist(r), upto(r, 0)) =~= packets(r, 0));
    } else {
        let m = (n - 1) as nat;
        lemma_upto(r, m);
        lemma_packets(r, m);
        lemma_event(r);
        lemma_each(m as int);
        assert(pkts(hist(r), upto(r, n)) =~= packets(r, n));
    }
}

} // verus!

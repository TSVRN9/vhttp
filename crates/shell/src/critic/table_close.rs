//! The close over a full table of packets sent (docs/areas/cl-echofull.md): `may_close` has that ground and no wider one. Witnesses that
//! some acts give it, for a PATH_RESPONSE and for a HANDSHAKE_DONE (dropped, or never sent), and that it is refused over a table with
//! room, for a HANDSHAKE_DONE that was not declared lost, and before the handshake is complete.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::closes::lemma_groundless_rejects;
#[cfg(verus_keep_ghost)]
use crate::beside::{accounts_beside, closes_beside, dgram_beside, done_at, done_beside};
#[cfg(verus_keep_ghost)]
use crate::client_reset::{acts_reset, acts_reset_beside};
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::strip::{is_rec, strip};
use crate::theorem::*;
use quic::api::recovery::MAX_RECORDS;
use quic::codes::*;
use quic::datagram::{SpecOutPacket, SpecPlain};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;

verus! {

/// A packet of padding alone: in flight, with no frame.
pub open spec fn filler() -> SpecOutPacket {
    SpecOutPacket { kind: PacketKind::OneRtt, frames: Seq::empty(), padding: 1, ..arbitrary::<SpecOutPacket>() }
}

/// A packet of one PATH_CHALLENGE.
pub open spec fn challenging() -> SpecPlain {
    SpecPlain { kind: PacketKind::OneRtt, frames: seq![SpecFrame::PathChallenge(arbitrary())], ..arbitrary::<SpecPlain>() }
}

/// A challenge received, and a table's worth of packets sent with no answer to it.
pub open spec fn brim() -> Seq<Act> {
    seq![
        Act::Opened { at: 0, off: 0, gen: 0, seen: 0, p: challenging() },
        Act::Sent { at: 0, ps: Seq::new(MAX_RECORDS as nat, |i: int| filler()), gens: Seq::empty() },
    ]
}

/// A packet of one HANDSHAKE_DONE, numbered 1.
pub open spec fn done_packet() -> SpecOutPacket {
    SpecOutPacket { kind: PacketKind::OneRtt, pn: 1, frames: seq![SpecFrame::HandshakeDone], ..arbitrary::<SpecOutPacket>() }
}

/// Padding alone, under another number.
pub open spec fn filler0() -> SpecOutPacket {
    SpecOutPacket { pn: 0, ..filler() }
}

/// A HANDSHAKE_DONE sent and declared lost, and then a table's worth of packets sent.
pub open spec fn dropped_brim() -> Seq<Act> {
    seq![
        Act::Sent { at: 0, ps: seq![done_packet()], gens: Seq::empty() },
        Act::Lost { k: PacketKind::OneRtt, pn: 1, est: arbitrary(), mad: arbitrary() },
        Act::Sent { at: 0, ps: Seq::new(MAX_RECORDS as nat, |i: int| filler0()), gens: Seq::empty() },
    ]
}

/// The frames that some of the acts sent, all of them sent, in the same places.
proof fn lemma_out_prefix(h: Seq<Ev>, a: Seq<Act>, m: int)
    requires
        0 <= m <= a.len(),
    ensures
        frames_out(h, a.take(m)).is_prefix_of(frames_out(h, a)),
    decreases a.len(),
{
    if m < a.len() {
        let b = a.drop_last();
        assert(a.take(m) =~= b.take(m));
        lemma_out_prefix(h, b, m);
    } else {
        assert(a.take(m) =~= a);
    }
}

proof fn lemma_all_kept<T>(s: Seq<T>, p: spec_fn(T) -> bool)
    requires
        forall|i: int| 0 <= i < s.len() ==> p(#[trigger] s[i]),
    ensures
        s.filter(p).len() == s.len(),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        assert(p(s.last()));
        assert forall|i: int| 0 <= i < s.drop_last().len() implies p(#[trigger] s.drop_last()[i]) by {
            assert(s.drop_last()[i] == s[i]);
        }
        lemma_all_kept(s.drop_last(), p);
    }
}

/// Packets with no frame send none.
proof fn lemma_no_frames(now: u64, to: Addr, ps: Seq<SpecOutPacket>)
    requires
        forall|i: int| 0 <= i < ps.len() ==> (#[trigger] ps[i]).frames.len() == 0,
    ensures
        frames_of(now, to, ps).len() == 0,
    decreases ps.len(),
{
    if ps.len() > 0 {
        assert(ps.last() == ps[ps.len() - 1]);
        assert forall|i: int| 0 <= i < ps.drop_last().len() implies (#[trigger] ps.drop_last()[i]).frames.len() == 0 by {
            assert(ps.drop_last()[i] == ps[i]);
        }
        lemma_no_frames(now, to, ps.drop_last());
    }
}

/// The ground is had: with every record in flight and a PATH_RESPONSE owed, whatever the history, the server may close with
/// INTERNAL_ERROR.
pub proof fn lemma_brim_close_witness(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    ensures
        full_table(h, cfg, l, brim()),
        may_close(h, cfg, l, brim(), false, INTERNAL_ERROR),
{
    let a = brim();
    let ps = a[1]->Sent_ps;
    let first = a.drop_last();
    assert(first =~= seq![a[0]]);
    assert(first.drop_last() =~= Seq::<Act>::empty());
    assert(first.last() == a[0]);
    assert(a.last() == a[1]);
    assert(a.take(a.len() as int) =~= a);
    // the records
    let sent = ps.map_values(|p: SpecOutPacket| pkt_of(ev_now(h[0]), ev_peer(h[0]), p));
    assert(pkts(h, first) =~= Seq::<Pkt>::empty()) by {
        reveal_with_fuel(pkts, 3);
    }
    assert(pkts(h, a) =~= sent) by {
        assert(pkts(h, a) =~= pkts(h, first) + sent);
    }
    let out = |x: Pkt| x.counts && outstanding(h, cfg, l, a, x);
    assert forall|i: int| 0 <= i < sent.len() implies out(#[trigger] sent[i]) by {
        assert(ps[i] == filler());
        assert(sent[i].k == PacketKind::OneRtt);
        assert(!is_acked(a, sent[i].k, sent[i].pn));
        assert(!is_lost(a, sent[i].k, sent[i].pn));
    }
    lemma_all_kept(sent, out);
    assert(tracked(h, cfg, l, a) >= MAX_RECORDS) by {
        reveal(tracked);
    }
    // the echo owed
    let x = ev_peer(h[0]);
    let got = frs(challenging().kind, challenging().pn, time_of(h, first), x, challenging().frames);
    assert(frames_in(h, a) =~= got) by {
        assert(frames_in(h, first) =~= frames_in(h, first.drop_last()) + got);
        assert(frames_in(h, a) =~= frames_in(h, first) + Seq::<Fr>::empty());
    }
    assert forall|i: int| 0 <= i < ps.len() implies (#[trigger] ps[i]).frames.len() == 0 by {
        assert(ps[i] == filler());
    }
    lemma_no_frames(ev_now(h[0]), x, ps);
    assert(frames_out(h, a) =~= Seq::<Fr>::empty()) by {
        assert(frames_out(h, first) =~= Seq::<Fr>::empty()) by {
            reveal_with_fuel(frames_out, 3);
        }
    }
    let asked = |y: Fr| y.peer == x && y.f is PathChallenge;
    assert forall|i: int| 0 <= i < got.len() implies asked(#[trigger] got[i]) by {}
    lemma_all_kept(got, asked);
    assert(frames_out(h, a).filter(|y: Fr| y.peer == x && y.f is PathResponse).len() == 0) by {
        reveal(Seq::filter);
    }
    assert(echoes_due(h, a, x) > 0);
    assert(full_at(h, cfg, l, a, a.len() as int));
}

/// The ground is had for a HANDSHAKE_DONE too: declared lost, none sent since, and every record in flight.
#[verifier::spinoff_prover]
proof fn lemma_dropped_done_close_witness(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        hs_complete(h, cfg, l, dropped_brim()),
    ensures
        full_table(h, cfg, l, dropped_brim()),
        may_close(h, cfg, l, dropped_brim(), false, INTERNAL_ERROR),
        done_at(h, cfg, l, dropped_brim(), dropped_brim().len() as int),
{
    hide(tls);
    let a = dropped_brim();
    let (first, two) = (a.drop_last().drop_last(), a.drop_last());
    let ps = a[2]->Sent_ps;
    assert(first =~= seq![a[0]]);
    assert(two =~= seq![a[0], a[1]]);
    assert(first.drop_last() =~= Seq::<Act>::empty());
    assert(first.last() == a[0] && two.last() == a[1] && a.last() == a[2]);
    assert(a.take(a.len() as int) =~= a);
    // the records
    let done = a[0]->Sent_ps.map_values(|p: SpecOutPacket| pkt_of(ev_now(h[0]), ev_peer(h[0]), p));
    let sent = ps.map_values(|p: SpecOutPacket| pkt_of(ev_now(h[0]), ev_peer(h[0]), p));
    assert(pkts(h, first) =~= done) by {
        reveal_with_fuel(pkts, 3);
    }
    assert(pkts(h, two) =~= done) by {
        assert(pkts(h, two) =~= pkts(h, first));
    }
    assert(pkts(h, a) =~= done + sent) by {
        assert(pkts(h, a) =~= pkts(h, two) + sent);
    }
    let out = |x: Pkt| x.counts && outstanding(h, cfg, l, a, x);
    assert forall|i: int| 0 <= i < sent.len() implies out(#[trigger] sent[i]) by {
        assert(ps[i] == filler0());
        assert(sent[i].k == PacketKind::OneRtt && sent[i].pn == 0);
        assert(!is_acked(a, sent[i].k, sent[i].pn));
        assert(!is_lost(a, sent[i].k, sent[i].pn));
    }
    lemma_all_kept(sent, out);
    assert(tracked(h, cfg, l, a) >= MAX_RECORDS) by {
        Seq::filter_distributes_over_add(done, sent, out);
        reveal(tracked);
    }
    // the HANDSHAKE_DONE dropped
    let fs = frs(PacketKind::OneRtt, 1, ev_now(h[0]), ev_peer(h[0]), done_packet().frames);
    assert forall|i: int| 0 <= i < ps.len() implies (#[trigger] ps[i]).frames.len() == 0 by {
        assert(ps[i] == filler0());
    }
    lemma_no_frames(ev_now(h[0]), ev_peer(h[0]), ps);
    assert(frames_of(ev_now(h[0]), ev_peer(h[0]), a[0]->Sent_ps) =~= fs) by {
        reveal_with_fuel(frames_of, 3);
    }
    assert(frames_out(h, a) =~= fs) by {
        assert(frames_out(h, first) =~= fs) by {
            reveal_with_fuel(frames_out, 3);
        }
        assert(frames_out(h, two) =~= frames_out(h, first));
        assert(frames_out(h, a) =~= frames_out(h, two) + Seq::<Fr>::empty());
    }
    assert(fs.len() == 1 && fs[0].f is HandshakeDone && fs[0].k == PacketKind::OneRtt && fs[0].pn == 1);
    assert(is_lost(a, PacketKind::OneRtt, 1)) by {
        assert(a[1] is Lost);
    }
    assert(done_dropped(h, cfg, l, a)) by {
        reveal(done_dropped);
    }
    assert(a.take(a.len() as int) =~= a);
    assert(full_at(h, cfg, l, a, a.len() as int));
}

/// A table's worth of packets sent, and no HANDSHAKE_DONE among them.
pub open spec fn unsent_brim() -> Seq<Act> {
    seq![Act::Sent { at: 0, ps: Seq::new(MAX_RECORDS as nat, |i: int| filler0()), gens: Seq::empty() }]
}

/// One never sent is owed: with the handshake complete and every record in flight, the server may close.
#[verifier::spinoff_prover]
proof fn lemma_unsent_done_close_witness(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        hs_complete(h, cfg, l, unsent_brim()),
    ensures
        full_table(h, cfg, l, unsent_brim()),
        may_close(h, cfg, l, unsent_brim(), false, INTERNAL_ERROR),
{
    hide(tls);
    let a = unsent_brim();
    let ps = a[0]->Sent_ps;
    assert(a.drop_last() =~= Seq::<Act>::empty());
    assert(a.last() == a[0]);
    assert(a.take(a.len() as int) =~= a);
    let sent = ps.map_values(|p: SpecOutPacket| pkt_of(ev_now(h[0]), ev_peer(h[0]), p));
    assert(pkts(h, a) =~= sent) by {
        reveal_with_fuel(pkts, 3);
    }
    let out = |x: Pkt| x.counts && outstanding(h, cfg, l, a, x);
    assert forall|i: int| 0 <= i < sent.len() implies out(#[trigger] sent[i]) by {
        assert(ps[i] == filler0());
        assert(!is_acked(a, sent[i].k, sent[i].pn));
        assert(!is_lost(a, sent[i].k, sent[i].pn));
    }
    lemma_all_kept(sent, out);
    assert(tracked(h, cfg, l, a) >= MAX_RECORDS) by {
        reveal(tracked);
    }
    assert forall|i: int| 0 <= i < ps.len() implies (#[trigger] ps[i]).frames.len() == 0 by {
        assert(ps[i] == filler0());
    }
    lemma_no_frames(ev_now(h[0]), ev_peer(h[0]), ps);
    assert(frames_out(h, a) =~= Seq::<Fr>::empty()) by {
        reveal_with_fuel(frames_out, 3);
    }
    assert(done_dropped(h, cfg, l, a)) by {
        reveal(done_dropped);
    }
    assert(full_at(h, cfg, l, a, a.len() as int));
}

/// Before the handshake is complete no HANDSHAKE_DONE is owed: with no response owed either, a close of INTERNAL_ERROR that nothing
/// else gives is refused, full as the table may be.
pub proof fn lemma_early_done_close_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, n: int, j: int, i: int)
    requires
        0 <= k < ls.len(),
        0 <= n < ls[k].acts.len(),
        ls[k].acts[n] matches Act::Sent { ps, .. } && 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() && (ps[j].frames[i]
            matches SpecFrame::ConnectionClose { app, error_code, .. } && !app && error_code == INTERNAL_ERROR),
        !broken(h, cfg, ls[k], ls[k].acts.take(n), false, INTERNAL_ERROR),
        !may_close_read(h, cfg, ls[k], ls[k].acts.take(n), false, INTERNAL_ERROR),
        !closed_by_them(h, ls[k].acts.take(n)),
        forall|m: int, x: Addr| 0 <= m <= n ==> #[trigger] echoes_due(h, ls[k].acts.take(n).take(m), x) <= 0,
        forall|m: int| 0 <= m <= n ==> !#[trigger] hs_complete(h, cfg, ls[k], ls[k].acts.take(n).take(m)),
    ensures
        !accounts_proved(h, cfg, ls),
{
    let a = ls[k].acts.take(n);
    assert(!full_table(h, cfg, ls[k], a)) by {
        assert forall|m: int| !#[trigger] full_at(h, cfg, ls[k], a, m) by {
            if 0 <= m <= a.len() {
                let b = a.take(m);
                assert(!hs_complete(h, cfg, ls[k], b));
                assert(!done_dropped(h, cfg, ls[k], b)) by {
                    reveal(done_dropped);
                }
                assert forall|x: Addr| !(#[trigger] echoes_due(h, b, x) > 0) by {}
            }
        }
    }
    lemma_groundless_rejects(h, cfg, ls, k, n, j, i, INTERNAL_ERROR);
}

/// The ground is had for a HANDSHAKE_DONE too, with every record in flight and the handshake complete: one never sent, and one
/// declared lost and not sent since.
#[verifier::spinoff_prover]
pub proof fn lemma_done_close_witness(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    ensures
        hs_complete(h, cfg, l, unsent_brim()) ==> may_close(h, cfg, l, unsent_brim(), false, INTERNAL_ERROR),
        hs_complete(h, cfg, l, dropped_brim()) ==> may_close(h, cfg, l, dropped_brim(), false, INTERNAL_ERROR),
{
    if hs_complete(h, cfg, l, unsent_brim()) {
        lemma_unsent_done_close_witness(h, cfg, l);
    }
    if hs_complete(h, cfg, l, dropped_brim()) {
        lemma_dropped_done_close_witness(h, cfg, l);
    }
    // and of the plain lives, by the whole acts
    let m = Life { acts: dropped_brim().push(internal_close()), ..l };
    if hs_complete(h, cfg, m, dropped_brim()) {
        lemma_beside_done_witness(h, cfg, Life { acts: seq![dropped_brim()[0], dropped_brim()[2], internal_close()], ..l }, m);
    }
}

/// With no response owed, a HANDSHAKE_DONE sent and not declared lost gives no ground: a close of INTERNAL_ERROR that nothing else
/// gives is refused, full as the table may be.
pub proof fn lemma_flying_done_close_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, n: int, j: int, i: int, d: int)
    requires
        0 <= k < ls.len(),
        0 <= n < ls[k].acts.len(),
        ls[k].acts[n] matches Act::Sent { ps, .. } && 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() && (ps[j].frames[i]
            matches SpecFrame::ConnectionClose { app, error_code, .. } && !app && error_code == INTERNAL_ERROR),
        !broken(h, cfg, ls[k], ls[k].acts.take(n), false, INTERNAL_ERROR),
        !may_close_read(h, cfg, ls[k], ls[k].acts.take(n), false, INTERNAL_ERROR),
        !closed_by_them(h, ls[k].acts.take(n)),
        forall|m: int, x: Addr| 0 <= m <= n ==> #[trigger] echoes_due(h, ls[k].acts.take(n).take(m), x) <= 0,
        // the HANDSHAKE_DONE at `d` among the frames sent, never declared lost
        0 <= d < frames_out(h, ls[k].acts.take(n)).len() && frames_out(h, ls[k].acts.take(n))[d].f is HandshakeDone,
        !is_lost(ls[k].acts.take(n), frames_out(h, ls[k].acts.take(n))[d].k, frames_out(h, ls[k].acts.take(n))[d].pn),
        // and it was out before any table filled
        forall|m: int| 0 <= m <= n && #[trigger] tracked(h, cfg, ls[k], ls[k].acts.take(n).take(m)) >= MAX_RECORDS ==> d < frames_out(
            h, ls[k].acts.take(n).take(m)).len(),
    ensures
        !accounts_proved(h, cfg, ls),
{
    let a = ls[k].acts.take(n);
    assert(!full_table(h, cfg, ls[k], a)) by {
        assert forall|m: int| !#[trigger] full_at(h, cfg, ls[k], a, m) by {
            if 0 <= m <= a.len() && tracked(h, cfg, ls[k], a.take(m)) >= MAX_RECORDS {
                let b = a.take(m);
                lemma_out_prefix(h, a, m);
                assert(frames_out(h, b)[d] == frames_out(h, a)[d]);
                let y = frames_out(h, a)[d];
                if is_lost(b, y.k, y.pn) {
                    let t = choose|t: int| 0 <= t < b.len() && ((#[trigger] b[t]) matches Act::Lost { k: k2, pn: q, .. } && k2 == y.k && q == y.pn);
                    assert(a[t] == b[t]);
                }
                assert(!done_dropped(h, cfg, ls[k], b)) by {
                    reveal(done_dropped);
                }
                assert forall|x: Addr| !(#[trigger] echoes_due(h, b, x) > 0) by {}
            }
        }
    }
    lemma_groundless_rejects(h, cfg, ls, k, n, j, i, INTERNAL_ERROR);
}

/// With room in the table after every act, a close of INTERNAL_ERROR that nothing else gives is refused.
pub proof fn lemma_room_close_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, n: int, j: int, i: int)
    requires
        0 <= k < ls.len(),
        0 <= n < ls[k].acts.len(),
        ls[k].acts[n] matches Act::Sent { ps, .. } && 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() && (ps[j].frames[i]
            matches SpecFrame::ConnectionClose { app, error_code, .. } && !app && error_code == INTERNAL_ERROR),
        !broken(h, cfg, ls[k], ls[k].acts.take(n), false, INTERNAL_ERROR),
        !may_close_read(h, cfg, ls[k], ls[k].acts.take(n), false, INTERNAL_ERROR),
        !closed_by_them(h, ls[k].acts.take(n)),
        forall|m: int| 0 <= m <= n ==> #[trigger] tracked(h, cfg, ls[k], ls[k].acts.take(n).take(m)) < MAX_RECORDS,
    ensures
        !accounts_proved(h, cfg, ls),
{
    let a = ls[k].acts.take(n);
    assert(!full_table(h, cfg, ls[k], a)) by {
        assert forall|m: int| !#[trigger] full_at(h, cfg, ls[k], a, m) by {
            if 0 <= m <= a.len() {
                assert(tracked(h, cfg, ls[k], a.take(m)) < MAX_RECORDS);
            }
        }
    }
    lemma_groundless_rejects(h, cfg, ls, k, n, j, i, INTERNAL_ERROR);
}

/// The HANDSHAKE_DONE at `d` among the frames `a` sent was not declared lost, and was out before any table filled.
pub open spec fn flying_done(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: int) -> bool {
    &&& 0 <= d < frames_out(h, a).len() && frames_out(h, a)[d].f is HandshakeDone
    &&& !is_lost(a, frames_out(h, a)[d].k, frames_out(h, a)[d].pn)
    &&& forall|n: int| 0 <= n <= a.len() && #[trigger] tracked(h, cfg, l, a.take(n)) >= MAX_RECORDS ==> d < frames_out(h, a.take(n)).len()
}

/// Where the whole acts stand for the plain ones (`closes_beside`): a HANDSHAKE_DONE still in flight gives no ground there either. A close of
/// INTERNAL_ERROR that the plain acts do not know is refused.
pub proof fn lemma_beside_flying_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, i: int, j: int, x: int)
    requires
        0 <= i < l.acts.len(),
        l.acts[i] matches Act::Sent { ps, .. } && 0 <= j < ps.len() && 0 <= x < ps[j].frames.len() && (ps[j].frames[x]
            matches SpecFrame::ConnectionClose { app, error_code, .. } && !app && error_code == INTERNAL_ERROR),
        !close_known(h, cfg, l, l.acts.take(i), l.acts[i]->Sent_ps[j].kind, false, INTERNAL_ERROR),
        // wherever that datagram is among the whole acts, a HANDSHAKE_DONE was out before any table filled and was not declared lost
        forall|t: int| 0 <= t < m.acts.len() && #[trigger] m.acts[t] == l.acts[i] && strip(m.acts.take(t)) == strip(l.acts.take(i)) ==> exists|d: int| #[trigger] flying_done(h, cfg, m, m.acts.take(t), d),
    ensures
        !closes_beside(h, cfg, l, m),
{
    let ps = l.acts[i]->Sent_ps;
    assert forall|t: int| !#[trigger] done_beside(h, cfg, l, m, i, t) by {
        if 0 <= t < m.acts.len() && m.acts[t] == l.acts[i] && strip(m.acts.take(t)) == strip(l.acts.take(i)) {
            let a = m.acts.take(t);
            let d = choose|d: int| #[trigger] flying_done(h, cfg, m, a, d);
            assert forall|n: int| !#[trigger] done_at(h, cfg, m, a, n) by {
                if 0 <= n <= a.len() && tracked(h, cfg, m, a.take(n)) >= MAX_RECORDS {
                    let b = a.take(n);
                    lemma_out_prefix(h, a, n);
                    assert(frames_out(h, b)[d] == frames_out(h, a)[d]);
                    let y = frames_out(h, a)[d];
                    if is_lost(b, y.k, y.pn) {
                        let s = choose|s: int| 0 <= s < b.len() && ((#[trigger] b[s]) matches Act::Lost { k: k2, pn: q, .. } && k2 == y.k && q == y.pn);
                        assert(a[s] == b[s]);
                    }
                    assert(!done_dropped(h, cfg, m, b)) by {
                        reveal(done_dropped);
                    }
                }
            }
        }
    }
    if closes_beside(h, cfg, l, m) {
        assert(dgram_beside(h, cfg, l, m, i, ps));
        assert(ps[j].frames[x] is ConnectionClose);
    }
}

/// No other close may be met by the whole acts: one that the plain acts do not know is refused, whatever the whole acts hold.
pub proof fn lemma_beside_other_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, i: int, j: int, x: int)
    requires
        0 <= i < l.acts.len(),
        l.acts[i] matches Act::Sent { ps, .. } && 0 <= j < ps.len() && 0 <= x < ps[j].frames.len() && (ps[j].frames[x]
            matches SpecFrame::ConnectionClose { app, error_code, .. } && (app || error_code != INTERNAL_ERROR) && !close_known(
            h, cfg, l, l.acts.take(i), ps[j].kind, app, error_code)),
    ensures
        !closes_beside(h, cfg, l, m),
{
    let ps = l.acts[i]->Sent_ps;
    if closes_beside(h, cfg, l, m) {
        assert(dgram_beside(h, cfg, l, m, i, ps));
        assert(ps[j].frames[x] is ConnectionClose);
    }
}

/// `accounts_beside` differs from `accounts_proved` in `closes_beside` for `closes_known`, in `acts_reset_beside` for `acts_reset`, and
/// nothing else: what `accounts_proved` refuses of lives whose closes and resets the plain acts justify, it refuses too.
pub proof fn lemma_beside_rest_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>)
    requires
        !accounts_proved(h, cfg, ls),
        forall|j: int| 0 <= j < ls.len() ==> closes_known(h, cfg, #[trigger] ls[j]) && acts_reset(h, cfg, ls[j]),
    ensures
        !accounts_beside(h, cfg, ls, ms),
{
}

/// And the other reset arm asks for the token the client holds, as `reset_shut_ok` does, whatever the whole acts hold.
pub proof fn lemma_beside_reset_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, i: int)
    requires
        0 <= i < l.acts.len(),
        l.acts[i] matches Act::Reset { at } && !reset_ok(h, l.acts.take(i), at) && forall|to: Addr| !#[trigger] is_held_to(
            h, l.acts.take(i), ev_data(h[at]), to),
    ensures
        !acts_reset_beside(h, cfg, l, m),
{
    reveal(acts_reset_beside);
    if acts_reset_beside(h, cfg, l, m) {
        assert(l.acts[i] is Reset);
    }
}

/// A CONNECTION_CLOSE of INTERNAL_ERROR alone.
pub open spec fn internal_close() -> Act {
    Act::Sent {
        at: 0,
        ps: seq![SpecOutPacket {
            kind: PacketKind::OneRtt,
            pn: 2,
            frames: seq![SpecFrame::ConnectionClose { app: false, error_code: INTERNAL_ERROR, frame_type: 0, reason: Seq::empty() }],
            ..arbitrary::<SpecOutPacket>()
        }],
        gens: Seq::empty(),
    }
}

/// The whole-acts case is met (`closes_beside`): the plain life `l` is `m` without the one act of loss recovery, the Lost of the
/// HANDSHAKE_DONE, and its close over the full table is taken for known by what `m` has there.
#[verifier::spinoff_prover]
pub proof fn lemma_beside_done_witness(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        hs_complete(h, cfg, m, dropped_brim()),
        m.acts == dropped_brim().push(internal_close()),
        l.acts == seq![dropped_brim()[0], dropped_brim()[2], internal_close()],
    ensures
        closes_beside(h, cfg, l, m),
{
    lemma_dropped_done_close_witness(h, cfg, m);
    let d = dropped_brim();
    let plain = seq![d[0], d[2]];
    assert(m.acts.take(3) =~= d);
    assert(l.acts.take(2) =~= plain);
    assert(strip(d) == strip(plain)) by {
        assert(d.drop_last() =~= seq![d[0], d[1]]);
        assert(d.drop_last().drop_last() =~= seq![d[0]]);
        assert(plain.drop_last() =~= seq![d[0]]);
        assert(is_rec(d[1]) && !is_rec(d[2]) && !is_rec(d[0]));
        assert(d.last() == d[2] && plain.last() == d[2]);
        assert(d.drop_last().last() == d[1]);
        reveal_with_fuel(strip, 4);
    }
    assert(done_at(h, cfg, m, m.acts.take(3), d.len() as int));
    assert(done_beside(h, cfg, l, m, 2, 3));
    assert forall|i: int| 0 <= i < l.acts.len() implies ((#[trigger] l.acts[i]) matches Act::Sent { ps, .. } ==> dgram_beside(h, cfg, l, m, i, ps)) by {
        if i == 1 {
            assert(l.acts[1] == d[2]);
            assert forall|x: int| 0 <= x < MAX_RECORDS implies (#[trigger] d[2]->Sent_ps[x]).frames.len() == 0 by {
                assert(d[2]->Sent_ps[x] == filler0());
            }
        }
    }
}

} // verus!

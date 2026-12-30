//! The glue's close over a full table of packets sent (row echo-held-records): `may_close` has that ground and no wider one. A witness that
//! some acts give it, and that the same close over a table with room, with no other ground, is refused.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::closes::lemma_groundless_rejects;
use crate::master::*;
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

} // verus!

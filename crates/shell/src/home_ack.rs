//! A packet with ACK frames in the life of a client that stays at one address (`home`): what recovery holds before it is what the acts so
//! far say is in flight, so `fated` says how its frames move both alike.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::fated::*;
use crate::home::*;
use crate::judged::{agrees, all_there, decided};
use crate::judged_run::*;
use crate::master::*;
use crate::recs::{flights, flown, recorded, tied, Flown};
use crate::strip::is_rec;
use crate::theorem::*;
use crate::woven::*;
use quic::api::recovery::AckTp;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{rtt_init, sp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::{holds, lemma_sents_grow, sent_in};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{clamped, ld_ok, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::{carries, elic, flying, in_flight};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_told::*;
use quic::datagram::{PathId, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;

verus! {

/// `f` left in flight as `y`.
pub open spec fn flew_as(f: Flown, y: Pkt) -> bool {
    y.counts && f.p.kind == y.k && f.p.pn == y.pn && f.t == y.time && f.to == y.to && elic(f.p) == y.eliciting
}

proof fn lemma_flying_at(ps: Seq<SpecOutPacket>, i: int) -> (m: int)
    requires
        0 <= i < ps.len(),
        in_flight(ps[i]),
    ensures
        0 <= m < flying(ps).len(),
        flying(ps)[m] == ps[i],
    decreases ps.len(),
{
    if i == ps.len() - 1 {
        flying(ps).len() - 1
    } else {
        assert(ps.drop_last()[i] == ps[i]);
        lemma_flying_at(ps.drop_last(), i)
    }
}

proof fn lemma_flying_from(ps: Seq<SpecOutPacket>, m: int) -> (i: int)
    requires
        0 <= m < flying(ps).len(),
    ensures
        0 <= i < ps.len(),
        ps[i] == flying(ps)[m],
        in_flight(ps[i]),
    decreases ps.len(),
{
    let d = ps.drop_last();
    if m < flying(d).len() {
        let i = lemma_flying_from(d, m);
        assert(d[i] == ps[i]);
        i
    } else {
        ps.len() - 1
    }
}

proof fn lemma_as_pkt(p: SpecOutPacket, t: u64, to: Addr)
    ensures
        pkt_of(t, to, p).counts ==> in_flight(p) && flew_as(Flown { p, t, to }, pkt_of(t, to, p)),
        elic(p) ==> pkt_of(t, to, p).counts,
{
    assert(elic(p) == eliciting(p.frames));
}

/// A packet that counts left in flight.
pub proof fn lemma_pkt_flown(h: Seq<Ev>, a: Seq<Act>, i: int) -> (m: int)
    requires
        0 <= i < pkts(h, a).len(),
        pkts(h, a)[i].counts,
    ensures
        0 <= m < flights(h, a).len(),
        flew_as(flights(h, a)[m], pkts(h, a)[i]),
    decreases a.len(),
{
    let b = a.drop_last();
    if i < pkts(h, b).len() {
        assert(pkts(h, a)[i] == pkts(h, b)[i]);
        let m = lemma_pkt_flown(h, b, i);
        assert(flights(h, a)[m] == flights(h, b)[m]);
        m
    } else {
        let ps = a.last()->Sent_ps;
        let at = a.last()->Sent_at;
        lemma_as_pkt(ps[i - pkts(h, b).len()], ev_now(h[at]), ev_peer(h[at]));
        let m = lemma_flying_at(ps, i - pkts(h, b).len());
        assert(flights(h, a)[flights(h, b).len() + m] == flown(h[at], ps)[m]);
        flights(h, b).len() + m
    }
}

/// ... and an ack-eliciting packet that left in flight counts.
pub proof fn lemma_flown_pkt(h: Seq<Ev>, a: Seq<Act>, m: int) -> (i: int)
    requires
        0 <= m < flights(h, a).len(),
        elic(flights(h, a)[m].p),
    ensures
        0 <= i < pkts(h, a).len(),
        flew_as(flights(h, a)[m], pkts(h, a)[i]),
    decreases a.len(),
{
    let b = a.drop_last();
    if m < flights(h, b).len() {
        let i = lemma_flown_pkt(h, b, m);
        assert(pkts(h, a)[i] == pkts(h, b)[i]);
        i
    } else {
        let ps = a.last()->Sent_ps;
        let at = a.last()->Sent_at;
        let i = lemma_flying_from(ps, m - flights(h, b).len());
        lemma_as_pkt(ps[i], ev_now(h[at]), ev_peer(h[at]));
        assert(pkts(h, a)[pkts(h, b).len() + i] == pkt_of(ev_now(h[at]), ev_peer(h[at]), ps[i]));
        assert(flights(h, a)[m] == flown(h[at], ps)[m - flights(h, b).len()]);
        pkts(h, b).len() + i
    }
}

/// No two packets of a space have one number.
pub open spec fn apart_all(xs: Seq<Pkt>) -> bool {
    forall|i: int, j: int| 0 <= i < j < xs.len() ==> !((#[trigger] xs[i]).k == (#[trigger] xs[j]).k && xs[i].pn == xs[j].pn)
}

/// The connection has path `p` alone, to `x`.
pub open spec fn one_addr(m: Map<PathId, Addr>, p: PathId, x: Addr) -> bool {
    m.contains_key(p) && m[p] == x && forall|q: PathId| #[trigger] m.contains_key(q) ==> q == p
}

/// The history `r` of a connection on path `p` to `x` alone, whose life sent just what `a` says, stands at step `i` where `a` does.
#[verifier::opaque]
pub open spec fn stands(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>, p: PathId, x: Addr) -> bool {
    &&& ld_ok(r)
    &&& homed(r, path_slot(p))
    &&& unreset(r)
    &&& 0 <= i <= r.steps.len()
    &&& one_addr(m, p, x)
    &&& tied(sents(r.steps), flights(h, a), m)
    &&& sents(r.steps.take(i)) == sents(r.steps)
    &&& agrees(a, r, i)
    &&& homebody(h, a, x)
    &&& a.len() > 0
    &&& a[0] is Opened || a[0] is Refused
    &&& apart_all(pkts(h, a))
}

/// The packet sent `n`th.
proof fn lemma_nth_flown(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>, p: PathId, x: Addr, n: int) -> (j: int)
    requires
        stands(h, a, r, i, m, p, x),
        0 <= n < sents(r.steps).len(),
    ensures
        n < flights(h, a).len(),
        0 <= j < pkts(h, a).len(),
        flew_as(flights(h, a)[n], pkts(h, a)[j]),
        ({
            let (s, y) = (sents(r.steps)[n], pkts(h, a)[j]);
            s.0 == y.k && s.1.pn == y.pn && s.1.time == y.time && s.1.path == path_slot(p) && y.to == x && y.eliciting
        }),
{
    reveal(stands);
    reveal(tied);
    assert(recorded(sents(r.steps)[n], flights(h, a)[n], m));
    lemma_sents_eliciting(r, i);
    assert(sents(r.steps.take(i))[n].1.ack_eliciting);
    lemma_flown_pkt(h, a, n)
}

/// All that `a` sent in flight went to `x` and asks for an ACK.
pub proof fn lemma_stands_pkts(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>, p: PathId, x: Addr)
    requires
        stands(h, a, r, i, m, p, x),
    ensures
        forall|j: int| 0 <= j < pkts(h, a).len() && (#[trigger] pkts(h, a)[j]).counts ==> pkts(h, a)[j].to == x && pkts(h, a)[j].eliciting,
{
    assert forall|j: int| 0 <= j < pkts(h, a).len() && (#[trigger] pkts(h, a)[j]).counts implies pkts(h, a)[j].to == x && pkts(h, a)[j].eliciting by {
        let n = lemma_pkt_flown(h, a, j);
        assert(n < sents(r.steps).len()) by {
            reveal(stands);
            reveal(tied);
        }
        let j2 = lemma_nth_flown(h, a, r, i, m, p, x, n);
        assert(j2 == j) by {
            reveal(stands);
        }
    }
}

/// What is in flight in a space not given up is what the acts say is.
#[verifier::spinoff_prover]
proof fn lemma_aloft_is(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>, p: PathId, x: Addr, k: PacketKind, j: int)
    requires
        stands(h, a, r, i, m, p, x),
        r.at(i).v.space_gen[sp(k)] == 0,
        0 <= j < pkts(h, a).len(),
        pkts(h, a)[j].k == k && pkts(h, a)[j].counts,
    ensures
        !decided(a, k, pkts(h, a)[j].pn) == aloft(r.at(i).fl[sp(k)], pkts(h, a)[j], path_slot(p)),
{
    let (y, fl) = (pkts(h, a)[j], r.at(i).fl[sp(k)]);
    if decided(a, k, y.pn) {
        reveal(stands);
        reveal(agrees);
        assert(!holds(fl, y.pn));
        if aloft(fl, y, path_slot(p)) {
            let w = choose|w: int| 0 <= w < fl.len() && rec_is(#[trigger] fl[w], y, path_slot(p));
            assert(fl[w].pn == y.pn);
        }
    } else {
        let n = lemma_pkt_flown(h, a, j);
        assert(n < sents(r.steps).len()) by {
            reveal(stands);
            reveal(tied);
        }
        let j2 = lemma_nth_flown(h, a, r, i, m, p, x, n);
        assert(holds(fl, y.pn) && ld_ok(r) && 0 <= i <= r.steps.len() && apart_all(pkts(h, a))) by {
            reveal(stands);
            assert(sents(r.steps.take(i))[n].0 == k && sents(r.steps.take(i))[n].1.pn == y.pn);
            assert(sent_in(r, i, k, y.pn));
            reveal(agrees);
            reveal(all_there);
        }
        let w = choose|w: int| 0 <= w < fl.len() && (#[trigger] fl[w]).pn == y.pn;
        let n3 = lemma_aloft_sent(r, i, k, w);
        let j3 = lemma_nth_flown(h, a, r, i, m, p, x, n3);
        assert(j3 == j);
        assert(rec_is(fl[w], y, path_slot(p)));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_aloft_from(h: Seq<Ev>, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>, p: PathId, x: Addr, k: PacketKind, w: int)
    requires
        stands(h, a, r, i, m, p, x),
        0 <= w < r.at(i).fl[sp(k)].len(),
    ensures
        of_pkt(pkts(h, a), k, r.at(i), path_slot(p), w),
{
    assert(ld_ok(r) && 0 <= i <= r.steps.len() && homed(r, path_slot(p)) && unreset(r)) by {
        reveal(stands);
    }
    let n = lemma_aloft_sent(r, i, k, w);
    let j = lemma_nth_flown(h, a, r, i, m, p, x, n);
    lemma_unreset(r, path_slot(p), i);
    assert(rec_is(r.at(i).fl[sp(k)][w], pkts(h, a)[j], path_slot(p)));
}

/// Where a packet with ACK frames begins, `fated::mid` holds.
#[verifier::spinoff_prover]
pub proof fn lemma_mid_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, o: Act, r: LdRun, i: int, m: Map<PathId, Addr>, p: PathId, x: Addr)
    requires
        stands(h, a, r, i, m, p, x),
        sync(h, cfg, l, a, r.at(i), path_slot(p), x),
        o is Opened,
        home_act(h, o, x),
        r.at(i).v.space_gen[sp(o->Opened_p.kind)] == 0,
    ensures
        mid(h, cfg, l, a, o, 0, r.at(i), path_slot(p), x),
        one_home(h, cfg, l, a, o, x),
{
    let (z, s, q, xs) = (path_slot(p), r.at(i), o->Opened_p, pkts(h, a));
    let k = q.kind;
    assert(ld_ok(r) && 0 <= i <= r.steps.len() && homed(r, z) && homebody(h, a, x) && a.len() > 0 && (a[0] is Opened || a[0] is Refused) && apart_all(xs)) by {
        reveal(stands);
    }
    lemma_homed(r, z, i);
    assert forall|n: int| 0 <= n <= q.frames.len() implies !#[trigger] confirms(h, a.push(cut_to(o, n)), x) by {
        assert(no_reply(q.frames.take(n))) by {
            assert forall|v: int| 0 <= v < n implies !((#[trigger] q.frames.take(n)[v]) is PathResponse) by {
                assert(q.frames.take(n)[v] == q.frames[v]);
            }
        }
        lemma_home_push(h, a, cut_to(o, n), x);
        lemma_home_confirms(h, a.push(cut_to(o, n)), x, x);
    }
    lemma_stands_pkts(h, a, r, i, m, p, x);
    lemma_home_path(h, cfg, l, a, x);
    assert forall|j: int| 0 <= j < xs.len() && (#[trigger] xs[j]).counts implies xs[j].to == x && !too_old(h, a, xs[j]) by {
        lemma_home_old(h, a, x, xs[j]);
    }
    let open = |y: Pkt| fate(h, cfg, l, a, o, 0, y) is None;
    assert forall|j: int| 0 <= j < xs.len() && (#[trigger] xs[j]).k == k && xs[j].counts implies open(xs[j]) == aloft(s.fl[sp(k)], xs[j], z) by {
        lemma_aloft_is(h, a, r, i, m, p, x, k, j);
    }
    assert forall|w: int| 0 <= w < s.fl[sp(k)].len() implies #[trigger] of_pkt(xs, k, s, z, w) by {
        lemma_aloft_from(h, a, r, i, m, p, x, k, w);
    }
    assert(alone(s, z)) by {
        assert(s.v.rtt.dom().contains(z) && s.v.cc.dom().contains(z));
        assert forall|v: PathId| #[trigger] s.v.rtt.contains_key(v) implies v == z by {
            assert(s.v.rtt.dom().contains(v));
        }
    }
    assert(s.la[sp(k)] == top_after(h, a, o, 0)) by {
        reveal(sync);
        assert(q.frames.take(0) =~= Seq::<SpecFrame>::empty());
        assert(frs(k, q.pn, 0, arbitrary(), q.frames.take(0)) =~= Seq::<Fr>::empty());
    }
    assert(s.v.rtt[z] == rtt_acked(h, cfg, l, a, o, 0, x)) by {
        reveal(sync);
        assert(!confirms(h, a.push(cut_to(o, 0)), x));
    }
    reveal(mid);
}

} // verus!

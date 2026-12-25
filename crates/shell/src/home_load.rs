//! The bytes in flight of a life's acts (`master::flight_bytes`; RFC 9002 B.2) are those of its connection's path, at every view, of a life
//! whose client stays at one address (`lemma_home_load`; master clause B8): the packets that the acts have in flight are those that count
//! in recovery's state (`ld_aloft::aboard`), each with its size.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::home::*;
use crate::home_ack::*;
use crate::home_pto::*;
use crate::decided::*;
use crate::master::*;
use crate::recs::{flights, flown, recorded, tied, Flown};
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::sp;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_aloft::{aboard, lemma_load, lemma_not_aboard, lemma_queued_ok, load, n_sent, weight};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::{holds, live, sent_in};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fold::waiting;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::given_up;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, sents};
use quic::api_spec::ld_run::{LdRun, LdState};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::{carries, elic, flying, in_flight};
use quic::datagram::{PathId, SpecOutPacket};

use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

/// The packets in flight `s` that count by `p`, and their bytes.
pub open spec fn flown_bytes(s: Seq<Flown>, p: spec_fn(PacketKind, u64) -> bool, n: int) -> nat
    decreases n,
{
    if n <= 0 {
        0
    } else {
        flown_bytes(s, p, n - 1) + if p(s[n - 1].p.kind, s[n - 1].p.pn) {
            quic::datagram::out_packet_len(s[n - 1].p)
        } else {
            0
        }
    }
}

pub open spec fn pkt_bytes(xs: Seq<Pkt>, p: spec_fn(PacketKind, u64) -> bool) -> nat
    decreases xs.len(),
{
    if xs.len() == 0 {
        0
    } else {
        pkt_bytes(xs.drop_last(), p) + if xs.last().counts && p(xs.last().k, xs.last().pn) {
            xs.last().size
        } else {
            0
        }
    }
}

proof fn lemma_pkt_cat(xs: Seq<Pkt>, ys: Seq<Pkt>, p: spec_fn(PacketKind, u64) -> bool)
    ensures
        pkt_bytes(xs + ys, p) == pkt_bytes(xs, p) + pkt_bytes(ys, p),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(xs + ys =~= xs);
    } else {
        assert((xs + ys).drop_last() =~= xs + ys.drop_last());
        lemma_pkt_cat(xs, ys.drop_last(), p);
    }
}

proof fn lemma_flown_same(s: Seq<Flown>, t: Seq<Flown>, p: spec_fn(PacketKind, u64) -> bool, n: int)
    requires
        n <= s.len() && n <= t.len(),
        forall|i: int| 0 <= i < n ==> #[trigger] s[i] == t[i],
    ensures
        flown_bytes(s, p, n) == flown_bytes(t, p, n),
    decreases n,
{
    if n > 0 {
        lemma_flown_same(s, t, p, n - 1);
        assert(s[n - 1] == t[n - 1]);
    }
}

proof fn lemma_flown_cat(s: Seq<Flown>, t: Seq<Flown>, p: spec_fn(PacketKind, u64) -> bool, n: int)
    requires
        0 <= n <= t.len(),
    ensures
        flown_bytes(s + t, p, s.len() + n) == flown_bytes(s, p, s.len() as int) + flown_bytes(t, p, n),
    decreases n,
{
    if n == 0 {
        lemma_flown_same(s + t, s, p, s.len() as int);
    } else {
        lemma_flown_cat(s, t, p, n - 1);
        assert((s + t)[s.len() + n - 1] == t[n - 1]);
    }
}

/// Of one datagram: a packet in flight that is not ack-eliciting is of PADDING frames, and none leaves (`all_elic`).
proof fn lemma_ps_bytes(ps: Seq<SpecOutPacket>, t: u64, to: Addr, p: spec_fn(PacketKind, u64) -> bool)
    requires
        forall|m: int| 0 <= m < flying(ps).len() ==> elic(#[trigger] flying(ps)[m]),
    ensures
        pkt_bytes(ps.map_values(|q: SpecOutPacket| pkt_of(t, to, q)), p) == flown_bytes(
            flying(ps).map_values(|q: SpecOutPacket| Flown { p: q, t, to }),
            p,
            flying(ps).len() as int,
        ),
    decreases ps.len(),
{
    let g = |q: SpecOutPacket| pkt_of(t, to, q);
    let f = |q: SpecOutPacket| Flown { p: q, t, to };
    if ps.len() > 0 {
        let (qs, q) = (ps.drop_last(), ps.last());
        assert forall|m: int| 0 <= m < flying(qs).len() implies elic(#[trigger] flying(qs)[m]) by {
            assert(flying(ps)[m] == flying(qs)[m]);
        }
        lemma_ps_bytes(qs, t, to, p);
        assert(ps.map_values(g).drop_last() =~= qs.map_values(g));
        assert(ps.map_values(g).last() == pkt_of(t, to, q));
        let n = flying(qs).len() as int;
        lemma_flown_same(flying(ps).map_values(f), flying(qs).map_values(f), p, n);
        assert(elic(q) == eliciting(q.frames));
        if in_flight(q) {
            assert(flying(ps)[n] == q);
        }
    }
}

proof fn lemma_acts_bytes(h: Seq<Ev>, a: Seq<Act>, p: spec_fn(PacketKind, u64) -> bool)
    requires
        forall|m: int| 0 <= m < flights(h, a).len() ==> elic((#[trigger] flights(h, a)[m]).p),
    ensures
        pkt_bytes(pkts(h, a), p) == flown_bytes(flights(h, a), p, flights(h, a).len() as int),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        assert forall|m: int| 0 <= m < flights(h, b).len() implies elic((#[trigger] flights(h, b)[m]).p) by {
            assert(flights(h, a)[m] == flights(h, b)[m]);
        }
        lemma_acts_bytes(h, b, p);
        if let Act::Sent { at, ps, .. } = a.last() {
            let (t, to) = (ev_now(h[at]), ev_peer(h[at]));
            assert forall|m: int| 0 <= m < flying(ps).len() implies elic(#[trigger] flying(ps)[m]) by {
                assert(flights(h, a)[flights(h, b).len() + m].p == flying(ps)[m]);
            }
            lemma_ps_bytes(ps, t, to, p);
            lemma_pkt_cat(pkts(h, b), ps.map_values(|q: SpecOutPacket| pkt_of(t, to, q)), p);
            lemma_flown_cat(flights(h, b), flown(h[at], ps), p, flown(h[at], ps).len() as int);
        } else {
            assert(pkts(h, a) =~= pkts(h, b));
        }
    }
}

/// The model's sum.
proof fn lemma_sum_flight(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, xs: Seq<Pkt>, x: Addr, p: spec_fn(PacketKind, u64) -> bool)
    requires
        forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).counts ==> xs[i].to == x && flies(h, cfg, l, a, xs[i]) == p(xs[i].k, xs[i].pn),
    ensures
        sum_flight(h, cfg, l, a, xs, x) == pkt_bytes(xs, p),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let ys = xs.drop_last();
        assert forall|i: int| 0 <= i < ys.len() && (#[trigger] ys[i]).counts implies ys[i].to == x && flies(h, cfg, l, a, ys[i]) == p(ys[i].k, ys[i].pn) by {
            assert(ys[i] == xs[i]);
        }
        lemma_sum_flight(h, cfg, l, a, ys, x, p);
        assert(xs[xs.len() - 1] == xs.last());
    }
}

/// What the acts have in flight counts in flight in recovery's state.
#[verifier::spinoff_prover]
proof fn lemma_flies(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, y: Pkt)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
        agrees(a, r, i),
        y.counts,
        sent_in(r, i, y.k, y.pn),
        discarded(h, cfg, l, a, y.k) == given_up(r.at(i), y.k),
        !before_drop(h, a, y),
    ensures
        flies(h, cfg, l, a, y) == aboard(r.at(i), y.k, y.pn),
{
    hide(discarded);
    let (s, k, pn) = (r.at(i), y.k, y.pn);
    let w = waiting(s.v.backlog);
    reveal(agrees);
    assert(space_kind(sp(k) as nat) == k);
    lemma_queued_ok(r, i);
    if given_up(s, k) {
        lemma_not_aboard(r, i, k);
    } else if decided(a, k, pn) {
        assert(!holds(s.fl[sp(k)], pn));
        if !is_counted(a, k, pn) {
            assert(in_queue(s, k, pn));
        }
    } else {
        assert(!is_counted(a, k, pn));
        assert(holds(s.fl[sp(k)], pn));
    }
}

/// The loads of the spaces are the bytes of what is aboard.
proof fn lemma_loads(r: LdRun, s: LdState, fs: Seq<Flown>, m: Map<PathId, Addr>, p: spec_fn(PacketKind, u64) -> bool, n: int)
    requires
        tied(sents(r.steps), fs, m),
        n <= fs.len(),
        forall|k: PacketKind, pn: u64| #[trigger] p(k, pn) == aboard(s, k, pn),
    ensures
        load(r, s, PacketKind::Initial, n) + load(r, s, PacketKind::Handshake, n) + load(r, s, PacketKind::OneRtt, n) == flown_bytes(fs, p, n),
    decreases n,
{
    if n > 0 {
        lemma_loads(r, s, fs, m, p, n - 1);
        reveal(tied);
        assert(recorded(sents(r.steps)[n - 1], fs[n - 1], m));
        assert(p(fs[n - 1].p.kind, fs[n - 1].p.pn) == aboard(s, fs[n - 1].p.kind, fs[n - 1].p.pn));
        match fs[n - 1].p.kind {
            PacketKind::Initial => {},
            PacketKind::Handshake => {},
            PacketKind::OneRtt => {},
        }
    }
}

/// Where recovery's history stands as the acts do.
#[verifier::spinoff_prover]
pub proof fn lemma_acts_load(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, m: Map<PathId, Addr>, z: PathId, x: Addr)
    requires
        stands(h, a, r, i, m, z, x),
        quic::api_spec::evict::path_slot(z) == z,
        forall|k: PacketKind| #[trigger] discarded(h, cfg, l, a, k) == given_up(r.at(i), k),
    ensures
        flight_bytes(h, cfg, l, a, x) == r.at(i).v.cc[z].bytes_in_flight,
{
    hide(discarded);
    let (s, fs, n) = (r.at(i), flights(h, a), sents(r.steps).len() as int);
    let p = |k: PacketKind, pn: u64| aboard(s, k, pn);
    assert(ld_ok(r) && quic::api_spec::ld_path::homed(r, z) && quic::api_spec::ld_path::unreset(r) && 0 <= i <= r.steps.len() && one_addr(m, z, x)
        && tied(sents(r.steps), fs, m) && sents(r.steps.take(i)) == sents(r.steps) && agrees(a, r, i) && homebody(h, a, x)) by {
        reveal(stands);
    }
    assert(n == fs.len()) by {
        reveal(tied);
    }
    lemma_load(r, i, z);
    lemma_loads(r, s, fs, m, p, n);
    assert(r.steps.take(r.steps.len() as int) =~= r.steps);
    quic::api_spec::ld_rtt::lemma_sents_eliciting(r, r.steps.len() as int);
    assert forall|j: int| 0 <= j < fs.len() implies elic((#[trigger] fs[j]).p) && fs[j].to == x && sents(r.steps)[j].0 == fs[j].p.kind
        && sents(r.steps)[j].1.pn == fs[j].p.pn by {
        reveal(tied);
        assert(recorded(sents(r.steps)[j], fs[j], m));
        assert(sents(r.steps)[j].1.ack_eliciting);
    }
    lemma_acts_bytes(h, a, p);
    let xs = pkts(h, a);
    assert forall|j: int| 0 <= j < xs.len() && (#[trigger] xs[j]).counts implies xs[j].to == x && flies(h, cfg, l, a, xs[j]) == p(xs[j].k, xs[j].pn) by {
        let f = lemma_pkt_flown(h, a, j);
        assert(fs[f].to == x);
        assert(sent_in(r, i, xs[j].k, xs[j].pn)) by {
            assert(sents(r.steps.take(i))[f].0 == xs[j].k);
        }
        assert(!before_drop(h, a, xs[j])) by {
            reveal(homebody);
        }
        assert(discarded(h, cfg, l, a, xs[j].k) == given_up(s, xs[j].k));
        lemma_flies(h, cfg, l, a, r, i, xs[j]);
    }
    lemma_sum_flight(h, cfg, l, a, xs, x, p);
}

/// At view `k`, of the life that slot `c` leads, its client at `x`.
pub proof fn lemma_home_load(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        crate::home_rtt::tps_as(crate::exact::led_of(run, units, k).0, ls),
        crate::exact::led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        crate::home_rtt::stayed(h, crate::exact::led_of(run, units, k).0, crate::exact::led_of(run, units, k).0.who[c], x),
    ensures
        ({
            let j = crate::exact::led_of(run, units, k).0.who[c];
            0 <= j < ls.len() && flight_bytes(h, cfg, ls[j], whole_of(run, units, k)[j], x) == run[k].slots[c].q.h3s.conn.ld.now_state().v.cc[0].bytes_in_flight
        }),
{
    hide(server_ok_run);
    lemma_seen_all(h, cfg, ls, run, units, k, c, x);
    let j = crate::exact::led_of(run, units, k).0.who[c];
    let r = run[k].slots[c].q.h3s.conn.ld;
    reveal(seen_all);
    lemma_acts_load(h, cfg, ls[j], whole_of(run, units, k)[j], r, r.steps.len() as int, run[k].slots[c].addrs, 0, x);
}

} // verus!

//! Every persistent congestion that the acts count of a connection with several paths was shown when it was counted, at every view of every
//! run (`paths_run::lasting_views`; RFC 9002 §7.6; row mm-rec-paths, docs/areas/cl-recpaths.md): `paths_lasting`'s step, along the woven
//! acts of each unit.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::home_ack::{apart_all, lemma_flown_pkt};
use crate::home_lasting::{all_lasting, all_said, even_act, known, lemma_counted_anew, lemma_known_more, lemma_lasting_more, lemma_linked_more,
    lemma_linked_none, lemma_linked_step, lemma_rec_even, level, linked};
use crate::judged_run::{lemma_far, lemma_flights_cat, lemma_flights_marks, lemma_flights_put, lemma_judged_weave, lemma_pkts_cat, starts_at};
use crate::master::*;
use crate::paths_calm::{batch_known, lemma_own_slot, lemma_paths_calm_range};
use crate::paths_counted::lemma_apart_prefix;
use crate::paths_lasting::{lemma_tab_step_lasting, stale};
use crate::paths_quiet::epochs_kept;
use crate::paths_run::{lemma_rtt_cong, rtt_told};
use crate::recs::{flights, tied, Flown};
use crate::slot_paths::addrs_apart;
use crate::strip::is_rec;
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_aloft::n_sent;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::lemma_sents_grow;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_floor::{floored, floors};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_order::lemma_ripe;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_persist::ordered;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, sents};
use quic::api_spec::conn_api::SpecPathRtt;
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
use quic::datagram::PathId;

verus! {

/// What the steps of a unit go by. The unit starts where recovery's history `e` of a view ends, with the acts `b` there; `big` are the
/// acts after it; `m0` is the table at the view and `m` the one after; no step from `p` on hands the controller a packet.
#[verifier::opaque]
pub open spec fn grounds(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, r: LdRun, m: Map<PathId, Addr>, m0: Map<PathId, Addr>, b: Seq<Act>,
    big: Seq<Act>, p: int, mad: u64) -> bool {
    let o = e.steps.len() as int;
    &&& ld_ok(r) && r.grew(e) && r.at(o) == e.now_state() && o <= p <= r.steps.len()
    &&& addrs_apart(m) && tied(sents(r.steps), flights(h, big), m) && apart_all(pkts(h, big)) && b.is_prefix_of(big)
    &&& forall|q: PathId| #[trigger] m0.contains_key(q) ==> m.contains_key(q) && m[q] == m0[q]
    &&& rtt_told(h, cfg, l, b, e.now_state(), m0)
    &&& their_mad(tls(h, cfg, l, b).1) == mad
    &&& floors(e) && ordered(e.now_state())
    &&& stale(h, b, r, e.now_state().v)
    &&& forall|v: int| o <= v < p ==> {
        &&& !((#[trigger] r.steps[v]).act is Named) && !(r.steps[v].act is Acked) && !(r.steps[v].act is Sample) && !(r.steps[v].act is Reset)
        &&& r.steps[v].act matches LdAct::Pump { mad: x, .. } ==> x == mad
    }
    &&& forall|v: int| o <= v < p ==> batch_known(#[trigger] r.at(v).v, m0)
    &&& forall|v: int| o <= v <= p ==> epochs_kept(e.now_state(), #[trigger] r.at(v))
}

/// No step from `p` on hands the controller a packet.
pub open spec fn unpumped(r: LdRun, p: int) -> bool {
    forall|v: int| p <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Pump)
}

/// The acts `a` are `b` with acts that open and forget nothing and hand TLS nothing, and they give each round trip as `b` does with the
/// steps' own acts from `o` to `i`.
#[verifier::opaque]
pub open spec fn calm_from(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, o: int, i: int) -> bool {
    &&& b.is_prefix_of(a)
    &&& all_said(a.skip(b.len() as int))
    &&& forall|to: Addr| #[trigger] rtt(h, cfg, l, a, to) == rtt(h, cfg, l, b + run_acts(r, m, o, i), to)
    &&& o <= i
}

/// Acts that hand TLS nothing leave it where it was.
pub proof fn lemma_tls_even(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>)
    requires
        all_said(ys),
    ensures
        tls(h, cfg, l, a + ys) == tls(h, cfg, l, a),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|n: int| 0 <= n < zs.len() implies even_act(#[trigger] zs[n]) by {
            assert(zs[n] == ys[n]);
        }
        lemma_tls_even(h, cfg, l, a, zs);
        assert(even_act(ys[ys.len() - 1]));
        assert((a + ys).drop_last() =~= a + zs);
        assert((a + ys).last() == ys.last());
    }
}

/// `b` with acts after it: the flights and the packets of the one begin those of the other.
proof fn lemma_begins(h: Seq<Ev>, a: Seq<Act>, big: Seq<Act>)
    requires
        a.is_prefix_of(big),
    ensures
        flights(h, a).is_prefix_of(flights(h, big)),
        apart_all(pkts(h, big)) ==> apart_all(pkts(h, a)),
{
    let t = big.skip(a.len() as int);
    assert(a + t =~= big);
    lemma_flights_cat(h, a, t);
    assert((flights(h, a) + flights(h, t)).take(flights(h, a).len() as int) =~= flights(h, a));
    if apart_all(pkts(h, big)) {
        lemma_apart_prefix(h, a, big);
    }
}

/// A pump of the unit's calm beginning.
#[verifier::spinoff_prover]
proof fn lemma_walk_pump(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, r: LdRun, m: Map<PathId, Addr>, m0: Map<PathId, Addr>, b: Seq<Act>,
    big: Seq<Act>, p: int, mad: u64, a: Seq<Act>, i: int)
    requires
        grounds(h, cfg, l, e, r, m, m0, b, big, p, mad),
        e.steps.len() <= i < p,
        r.steps[i].act is Pump,
        linked(a, r, i),
        all_lasting(h, cfg, l, a),
        calm_from(h, cfg, l, b, a, r, m, e.steps.len() as int, i),
        (a + pump_acts(r.at(i).v, r.at(i + 1).v, mad, m)).is_prefix_of(big),
        n_sent(r, i) <= flights(h, a).len(),
    ensures
        r.steps[i].act->Pump_mad == mad,
        all_lasting(h, cfg, l, a + pump_acts(r.at(i).v, r.at(i + 1).v, mad, m)),
{
    let o = e.steps.len() as int;
    let (s, t) = (r.at(i), r.at(i + 1).v);
    assert(r.steps[i].act->Pump_mad == mad && ld_ok(r) && 0 <= i < r.steps.len()) by {
        reveal(grounds);
    }
    let ys = pump_acts(s.v, t, mad, m);
    if ys.len() > 0 {
        let c = ys[0];
        let a1 = a.push(c);
        let x = s.v.backlog[0];
        assert(c is Counted);
        assert(a1.is_prefix_of(a + ys));
        assert(a1.is_prefix_of(big));
        assert(a1 =~= a + seq![c]);
        lemma_begins(h, a1, big);
        lemma_flights_cat(h, a, seq![c]);
        assert(flights(h, a).len() <= flights(h, a1).len());
        assert(crate::paths_lasting::abreast(h, a1, r, flights(h, big), m)) by {
            reveal(grounds);
            reveal(crate::paths_lasting::abreast);
        }
        lemma_walk_floors(h, cfg, l, e, r, m, m0, b, big, p, mad, i);
        assert(batch_known(s.v, m)) by {
            reveal(grounds);
            assert(batch_known(r.at(i).v, m0));
        }
        assert(known(a1, r, i)) by {
            reveal(linked);
            lemma_known_more(a, seq![c], r, i);
        }
        if x.lost && x.next + 1 >= x.records.len() {
            assert(quic::api_spec::ld_anew::ends_batch(r, i));
            assert(crate::home_lasting::tallied(a, r, i)) by {
                reveal(linked);
            }
            lemma_counted_anew(a, c, r, i);
            lemma_walk_ripe(h, cfg, l, e, r, m, m0, b, big, p, mad, a, i, c);
        }
    }
    lemma_tab_step_lasting(h, cfg, l, a, r, i, flights(h, big), m);
}

proof fn lemma_walk_floors(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, r: LdRun, m: Map<PathId, Addr>, m0: Map<PathId, Addr>, b: Seq<Act>,
    big: Seq<Act>, p: int, mad: u64, i: int)
    requires
        grounds(h, cfg, l, e, r, m, m0, b, big, p, mad),
        e.steps.len() <= i < p,
    ensures
        floored(r, i),
        ordered(r.at(i)),
{
    reveal(grounds);
    lemma_ripe(e, r, i);
}

/// The acts that a calm pump goes on from are ripe for its `Persist`s.
#[verifier::spinoff_prover]
proof fn lemma_walk_ripe(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, r: LdRun, m: Map<PathId, Addr>, m0: Map<PathId, Addr>, b: Seq<Act>,
    big: Seq<Act>, p: int, mad: u64, a: Seq<Act>, i: int, c: Act)
    requires
        grounds(h, cfg, l, e, r, m, m0, b, big, p, mad),
        e.steps.len() <= i < p,
        r.steps[i].act is Pump,
        r.steps[i].act->Pump_mad == mad,
        calm_from(h, cfg, l, b, a, r, m, e.steps.len() as int, i),
        c is Counted,
        a.push(c).is_prefix_of(big),
        r.at(i).v.backlog.len() > 0,
        ({
            let x = r.at(i).v.backlog[0];
            x.lost && x.next + 1 >= x.records.len() && r.at(i).v.teardown == 0 && x.gen == r.at(i).v.space_gen[x.space as int]
        }),
    ensures
        crate::paths_lasting::ripe(h, cfg, l, a.push(c), r, i, m),
{
    let o = e.steps.len() as int;
    let a1 = a.push(c);
    let (s, t) = (r.at(i), r.at(i + 1).v);
    let x = s.v.backlog[0];
    let tail = a1.skip(b.len() as int);
    assert(b.is_prefix_of(a) && all_said(a.skip(b.len() as int))) by {
        reveal(calm_from);
    }
    assert(all_said(tail) && a1 =~= b + tail) by {
        assert(b =~= a.take(b.len() as int));
        assert forall|v: int| 0 <= v < tail.len() implies even_act(#[trigger] tail[v]) by {
            if v < a.len() - b.len() {
                assert(tail[v] == a.skip(b.len() as int)[v]);
            } else {
                assert(tail[v] == c);
            }
        }
    }
    assert(stale(h, a1, r, t)) by {
        lemma_walk_stale(h, cfg, l, e, r, m, m0, b, big, p, mad, tail, i + 1);
    }
    assert forall|q: PathId| #[trigger] persists_on(t, x, mad, q) && m.contains_key(q) implies level(h, cfg, l, a1, m[q], t.rtt[q], mad) by {
        lemma_walk_level(h, cfg, l, e, r, m, m0, b, big, p, mad, a, i, c, q);
    }
}

/// Freshness is what it was at the view: a calm unit confirms nothing and starts no path again.
proof fn lemma_walk_stale(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, r: LdRun, m: Map<PathId, Addr>, m0: Map<PathId, Addr>, b: Seq<Act>,
    big: Seq<Act>, p: int, mad: u64, t: Seq<Act>, j: int)
    requires
        grounds(h, cfg, l, e, r, m, m0, b, big, p, mad),
        all_said(t),
        (b + t).is_prefix_of(big),
        e.steps.len() <= j <= p,
    ensures
        stale(h, b + t, r, r.at(j).v),
{
    reveal(grounds);
    lemma_begins(h, b + t, big);
    assert(epochs_kept(e.now_state(), r.at(j)));
    lemma_stale_grown(h, b, t, r, m, big, e.now_state(), r.at(j));
}

/// Acts that open and forget nothing, after `b`, keep what is stale in `b` stale.
#[verifier::spinoff_prover]
pub proof fn lemma_stale_grown(h: Seq<Ev>, b: Seq<Act>, t: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, big: Seq<Act>, v: LdState, w: LdState)
    requires
        ld_ok(r),
        all_said(t),
        (b + t).is_prefix_of(big),
        tied(sents(r.steps), flights(h, big), m),
        apart_all(pkts(h, b + t)),
        stale(h, b, r, v.v),
        epochs_kept(v, w),
    ensures
        stale(h, b + t, r, w.v),
{
    let a = b + t;
    assert forall|x: int, i: int| #[trigger] crate::home_lasting::placed(h, a, x, i) && x < sents(r.steps).len() && too_old(h, a, pkts(h, a)[i]) implies
        w.v.cc.contains_key(sents(r.steps)[x].1.path) && sents(r.steps)[x].1.epoch < w.v.cc[sents(r.steps)[x].1.path].epoch by {
        lemma_old_placed(h, b, t, r, m, big, x, i);
        let q = sents(r.steps)[x].1.path;
        assert(v.v.cc.contains_key(q) && sents(r.steps)[x].1.epoch < v.v.cc[q].epoch);
    }
}

/// A packet that the acts `b + t` say is too old was so in `b`.
#[verifier::spinoff_prover]
proof fn lemma_old_placed(h: Seq<Ev>, b: Seq<Act>, t: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, big: Seq<Act>, x: int, i: int)
    requires
        ld_ok(r),
        all_said(t),
        (b + t).is_prefix_of(big),
        tied(sents(r.steps), flights(h, big), m),
        apart_all(pkts(h, b + t)),
        crate::home_lasting::placed(h, b + t, x, i),
        too_old(h, b + t, pkts(h, b + t)[i]),
    ensures
        crate::home_lasting::placed(h, b, x, i),
        too_old(h, b, pkts(h, b)[i]),
{
    let a = b + t;
    let y = pkts(h, a)[i];
    lemma_pkts_cat(h, b, t);
    lemma_flights_cat(h, b, t);
    lemma_begins(h, a, big);
    let z = lemma_old_in(h, b, t, y);
    assert(pkts(h, a)[z] == pkts(h, b)[z]);
    crate::home_lasting::lemma_apart_at(pkts(h, a), z, i);
    assert(y == pkts(h, b)[i]);
    let f = crate::home_ack::lemma_pkt_flown(h, b, i);
    assert(flights(h, a)[f] == flights(h, b)[f]);
    assert(forall|n: int| 0 <= n < flights(h, a).len() ==> quic::api_spec::ld_sent::elic((#[trigger] flights(h, a)[n]).p)) by {
        lemma_elic(h, r, m, big, a);
    }
    if f < x {
        let (u, w) = crate::home_lasting::lemma_flown_two(h, a, f, x);
        crate::home_lasting::lemma_apart_at(pkts(h, a), w, i);
        crate::home_lasting::lemma_apart_at(pkts(h, a), u, i);
    } else if x < f {
        let (u, w) = crate::home_lasting::lemma_flown_two(h, a, x, f);
        crate::home_lasting::lemma_apart_at(pkts(h, a), u, i);
        crate::home_lasting::lemma_apart_at(pkts(h, a), w, i);
    }
}

/// Every flight of acts that begin `big` asks for an acknowledgement, as recovery's records do.
proof fn lemma_elic(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, big: Seq<Act>, a: Seq<Act>)
    requires
        ld_ok(r),
        a.is_prefix_of(big),
        tied(sents(r.steps), flights(h, big), m),
    ensures
        forall|n: int| 0 <= n < flights(h, a).len() ==> quic::api_spec::ld_sent::elic((#[trigger] flights(h, a)[n]).p),
{
    lemma_begins(h, a, big);
    reveal(tied);
    let k = r.steps.len() as int;
    quic::api_spec::ld_rtt::lemma_sents_eliciting(r, k);
    assert(r.steps.take(k) =~= r.steps);
    assert forall|n: int| 0 <= n < flights(h, a).len() implies quic::api_spec::ld_sent::elic((#[trigger] flights(h, a)[n]).p) by {
        assert(flights(h, a)[n] == flights(h, big)[n]);
        assert(crate::recs::recorded(sents(r.steps)[n], flights(h, big)[n], m));
        assert(sents(r.steps)[n].1.ack_eliciting);
    }
}

/// What makes a packet of `b + t` too old happened in `b`, where a packet of its number is.
#[verifier::spinoff_prover]
proof fn lemma_old_in(h: Seq<Ev>, b: Seq<Act>, t: Seq<Act>, y: Pkt) -> (z: int)
    requires
        all_said(t),
        too_old(h, b + t, y),
    ensures
        0 <= z < pkts(h, b).len() && pkts(h, b)[z].k == y.k && pkts(h, b)[z].pn == y.pn,
        too_old(h, b, y),
{
    let a = b + t;
    if before_drop(h, a, y) {
        let n = choose|n: int| 0 <= n < a.len() && #[trigger] a[n] == (Act::Dropped { to: y.to }) && find_pkt(pkts(h, a.take(n)), y.k, y.pn) is Some;
        if n >= b.len() {
            assert(a[n] == t[n - b.len()]);
            assert(even_act(t[n - b.len()]));
        }
        assert(a.take(n) =~= b.take(n));
        assert(b[n] == a[n]);
        lemma_found_in(h, b, n, y.k, y.pn)
    } else {
        let n = choose|n: int| 0 <= n <= a.len() && #[trigger] confirms(h, a.take(n), y.to) && find_pkt(pkts(h, a.take(n)), y.k, y.pn) is Some;
        if n > b.len() {
            assert(a.take(n).last() == t[n - 1 - b.len()]);
            assert(even_act(t[n - 1 - b.len()]));
        }
        assert(a.take(n) =~= b.take(n));
        assert(confirms(h, b.take(n), y.to));
        lemma_found_in(h, b, n, y.k, y.pn)
    }
}

proof fn lemma_found_in(h: Seq<Ev>, b: Seq<Act>, n: int, k: quic::payload::PacketKind, pn: u64) -> (z: int)
    requires
        0 <= n <= b.len(),
        find_pkt(pkts(h, b.take(n)), k, pn) is Some,
    ensures
        0 <= z < pkts(h, b).len() && pkts(h, b)[z].k == k && pkts(h, b)[z].pn == pn,
{
    let xs = pkts(h, b.take(n));
    let z = lemma_find_at(xs, k, pn);
    assert(b.take(n) + b.skip(n) =~= b);
    lemma_pkts_cat(h, b.take(n), b.skip(n));
    assert(pkts(h, b)[z] == xs[z]);
    z
}

proof fn lemma_find_at(xs: Seq<Pkt>, k: quic::payload::PacketKind, pn: u64) -> (z: int)
    requires
        find_pkt(xs, k, pn) is Some,
    ensures
        0 <= z < xs.len() && xs[z].k == k && xs[z].pn == pn,
    decreases xs.len(),
{
    if xs.last().k == k && xs.last().pn == pn {
        xs.len() - 1
    } else {
        let z = lemma_find_at(xs.drop_last(), k, pn);
        assert(xs.drop_last()[z] == xs[z]);
        z
    }
}

/// A declared path is that of one of the batch's records: in the table at the view.
#[verifier::spinoff_prover]
proof fn lemma_walk_declared(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, r: LdRun, m: Map<PathId, Addr>, m0: Map<PathId, Addr>, b: Seq<Act>,
    big: Seq<Act>, p: int, mad: u64, i: int, q: PathId)
    requires
        grounds(h, cfg, l, e, r, m, m0, b, big, p, mad),
        e.steps.len() <= i < p,
        r.at(i).v.backlog.len() > 0,
        persists_on(r.at(i + 1).v, r.at(i).v.backlog[0], mad, q),
    ensures
        m0.contains_key(q),
{
    let (s, t) = (r.at(i), r.at(i + 1).v);
    let x = s.v.backlog[0];
    assert(batch_known(r.at(i).v, m0)) by {
        reveal(grounds);
    }
    let (u, w) = choose|u: int, w: int| 0 <= u < w < x.records.len() && quic::api::recovery::pc_eligible(#[trigger] x.records[u], q, t.cc[q],
        quic::api::recovery::pc_rtt(t.rtt[q], x.floor)) && quic::api::recovery::pc_eligible(#[trigger] x.records[w], q, t.cc[q],
        quic::api::recovery::pc_rtt(t.rtt[q], x.floor));
    assert(x.records[u].path == q);
}

/// The acts of a pump are a `Counted` and `Persist`s.
proof fn lemma_pump_kinds(v: quic::api_spec::conn_api::SpecRecovery, w: quic::api_spec::conn_api::SpecRecovery, mad: u64, m: Map<PathId, Addr>)
    ensures
        forall|n: int| 0 <= n < pump_acts(v, w, mad, m).len() ==> (#[trigger] pump_acts(v, w, mad, m)[n]) is Counted || pump_acts(v, w, mad, m)[n] is Persist,
{
    if v.backlog.len() > 0 {
        let x = v.backlog[0];
        crate::home_cc::lemma_persist_kind(w, x, mad, m, x.records.len() as int);
        let ps = persist_acts(w, x, mad, m, x.records.len() as int);
        let ys = pump_acts(v, w, mad, m);
        assert forall|n: int| 0 <= n < ys.len() implies (#[trigger] ys[n]) is Counted || ys[n] is Persist by {
            if n > 0 {
                assert(ys[n] == ps[n - 1]);
            }
        }
    }
}

/// What a calm pump leaves of a path's round trip is what the acts had before it, but for the least.
#[verifier::spinoff_prover]
proof fn lemma_walk_value(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, r: LdRun, m: Map<PathId, Addr>, m0: Map<PathId, Addr>, b: Seq<Act>,
    big: Seq<Act>, p: int, mad: u64, i: int, q: PathId)
    requires
        grounds(h, cfg, l, e, r, m, m0, b, big, p, mad),
        e.steps.len() <= i < p,
        r.steps[i].act is Pump,
        m0.contains_key(q),
    ensures
        ({
            let t = r.at(i + 1).v.rtt[q];
            t == (SpecPathRtt { min: t.min, ..rtt(h, cfg, l, b + run_acts(r, m, e.steps.len() as int, i), m[q]) })
        }),
{
    hide(rtt);
    let o = e.steps.len() as int;
    assert(ld_ok(r) && addrs_apart(m) && r.at(o) == e.now_state() && o <= p <= r.steps.len() && m.contains_key(q) && m[q] == m0[q]) by {
        reveal(grounds);
    }
    assert(path_slot(q) == q) by {
        lemma_own_slot(m, q);
        assert(q < 16u64);
        assert(q % 16u64 == q) by (bit_vector)
            requires
                q < 16u64,
        ;
    }
    assert(e.now_state().v.cc.contains_key(q) && e.now_state().v.rtt[q] == rtt(h, cfg, l, b, m[q])) by {
        reveal(grounds);
        reveal(rtt_told);
    }
    assert forall|v: int| o <= v < i + 1 implies !((#[trigger] r.steps[v]).act is Sample) && !(r.steps[v].act is Reset) by {
        reveal(grounds);
    }
    assert forall|v: int| o <= v < i + 1 implies batch_known(#[trigger] r.at(v).v, m) by {
        reveal(grounds);
        assert(batch_known(r.at(v).v, m0));
    }
    lemma_paths_calm_range(h, cfg, l, b, r, o, i + 1, m, q);
    let ra = b + run_acts(r, m, o, i);
    let ys = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
    assert(run_acts(r, m, o, i + 1) == run_acts(r, m, o, i) + ys);
    assert(b + run_acts(r, m, o, i + 1) =~= ra + ys);
    lemma_pump_kinds(r.at(i).v, r.steps[i].to.v, r.steps[i].act->Pump_mad, m);
    lemma_rtt_but_min(h, cfg, l, ra, ys, m[q]);
}

/// The level of a declared path at a calm pump: the acts have recovery's round trip but for the least.
#[verifier::spinoff_prover]
proof fn lemma_walk_level(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, r: LdRun, m: Map<PathId, Addr>, m0: Map<PathId, Addr>, b: Seq<Act>,
    big: Seq<Act>, p: int, mad: u64, a: Seq<Act>, i: int, c: Act, q: PathId)
    requires
        grounds(h, cfg, l, e, r, m, m0, b, big, p, mad),
        e.steps.len() <= i < p,
        r.steps[i].act is Pump,
        calm_from(h, cfg, l, b, a, r, m, e.steps.len() as int, i),
        c is Counted,
        r.at(i).v.backlog.len() > 0,
        persists_on(r.at(i + 1).v, r.at(i).v.backlog[0], mad, q),
        m.contains_key(q),
    ensures
        level(h, cfg, l, a.push(c), m[q], r.at(i + 1).v.rtt[q], mad),
{
    hide(rtt);
    hide(run_acts);
    let o = e.steps.len() as int;
    lemma_walk_declared(h, cfg, l, e, r, m, m0, b, big, p, mad, i, q);
    lemma_walk_value(h, cfg, l, e, r, m, m0, b, big, p, mad, i, q);
    let ra = b + run_acts(r, m, o, i);
    assert(rtt(h, cfg, l, a, m[q]) == rtt(h, cfg, l, ra, m[q]) && all_said(a.skip(b.len() as int)) && b.is_prefix_of(a)) by {
        reveal(calm_from);
    }
    crate::home::lemma_mute_push(h, cfg, l, a, c, m[q]);
    assert(tls(h, cfg, l, a.push(c)) == tls(h, cfg, l, b)) by {
        assert(a =~= b + a.skip(b.len() as int));
        lemma_tls_even(h, cfg, l, b, a.skip(b.len() as int));
        assert(a.push(c).drop_last() =~= a);
    }
    assert(their_mad(tls(h, cfg, l, b).1) == mad) by {
        reveal(grounds);
    }
    reveal(level);
}

/// Acts that open and forget nothing move nothing of a round trip but its least.
proof fn lemma_rtt_but_min(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>, x: Addr)
    requires
        forall|n: int| 0 <= n < ys.len() ==> (#[trigger] ys[n]) is Counted || ys[n] is Persist,
    ensures
        rtt(h, cfg, l, a + ys, x) == (SpecPathRtt { min: rtt(h, cfg, l, a + ys, x).min, ..rtt(h, cfg, l, a, x) }),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let zs = ys.drop_last();
        assert forall|n: int| 0 <= n < zs.len() implies (#[trigger] zs[n]) is Counted || zs[n] is Persist by {
            assert(zs[n] == ys[n]);
        }
        lemma_rtt_but_min(h, cfg, l, a, zs, x);
        assert(ys[ys.len() - 1] is Counted || ys[ys.len() - 1] is Persist);
        assert(a + ys =~= (a + zs).push(ys.last()));
        crate::home::lemma_mute_push(h, cfg, l, a + zs, ys.last(), x);
    }
}

// =====================================================================================================================
// Along the steps
// =====================================================================================================================

/// Step `i`.
#[verifier::spinoff_prover]
proof fn lemma_walk_step(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, r: LdRun, m: Map<PathId, Addr>, m0: Map<PathId, Addr>, b: Seq<Act>,
    big: Seq<Act>, p: int, mad: u64, a: Seq<Act>, i: int)
    requires
        grounds(h, cfg, l, e, r, m, m0, b, big, p, mad),
        unpumped(r, p),
        e.steps.len() <= i < r.steps.len(),
        linked(a, r, i),
        all_lasting(h, cfg, l, a),
        i < p ==> calm_from(h, cfg, l, b, a, r, m, e.steps.len() as int, i),
        (a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m)).is_prefix_of(big),
        n_sent(r, i) <= flights(h, a).len(),
    ensures
        linked(a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), r, i + 1),
        all_lasting(h, cfg, l, a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m)),
        i < p ==> calm_from(h, cfg, l, b, a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), r, m, e.steps.len() as int, i + 1),
{
    let o = e.steps.len() as int;
    let ys = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
    assert(ld_ok(r)) by {
        reveal(grounds);
    }
    lemma_linked_step(a, r, i, m);
    if r.steps[i].act is Pump {
        assert(i < p) by {
            assert(unpumped(r, p));
        }
        assert(r.steps[i].act->Pump_mad == mad) by {
            reveal(grounds);
        }
        lemma_walk_pump(h, cfg, l, e, r, m, m0, b, big, p, mad, a, i);
    } else {
        assert forall|n: int| 0 <= n < ys.len() implies !((#[trigger] ys[n]) is Persist) by {}
        lemma_lasting_more(h, cfg, l, a, ys);
    }
    if i < p {
        lemma_calm_step(h, cfg, l, b, a, r, m, o, i);
    }
}

/// A step's acts keep `calm_from`.
#[verifier::spinoff_prover]
proof fn lemma_calm_step(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, o: int, i: int)
    requires
        calm_from(h, cfg, l, b, a, r, m, o, i),
        0 <= o <= i < r.steps.len(),
    ensures
        calm_from(h, cfg, l, b, a + step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m), r, m, o, i + 1),
{
    hide(rtt);
    hide(step_acts);
    reveal(calm_from);
    let ys = step_acts(r.at(i), r.steps[i].act, r.steps[i].to, m);
    assert(run_acts(r, m, i, i + 1) =~= ys) by {
        assert(run_acts(r, m, i, i) =~= Seq::<Act>::empty());
    }
    lemma_steps_rec(r, m, i, i + 1);
    lemma_rec_even(ys);
    let a2 = a + ys;
    assert(a2.take(b.len() as int) =~= b);
    let tail = a2.skip(b.len() as int);
    assert forall|v: int| 0 <= v < tail.len() implies even_act(#[trigger] tail[v]) by {
        if v < a.len() - b.len() {
            assert(tail[v] == a.skip(b.len() as int)[v]);
        } else {
            assert(tail[v] == ys[v - (a.len() - b.len())]);
        }
    }
    assert(run_acts(r, m, o, i + 1) == run_acts(r, m, o, i) + ys);
    assert(forall|n: int| 0 <= n < ys.len() ==> crate::paths_run::flat(#[trigger] ys[n])) by {
        assert forall|n: int| 0 <= n < ys.len() implies crate::paths_run::flat(#[trigger] ys[n]) by {
            assert(even_act(ys[n]));
        }
    }
    let ra = b + run_acts(r, m, o, i);
    assert forall|to: Addr| #[trigger] rtt(h, cfg, l, a2, to) == rtt(h, cfg, l, b + run_acts(r, m, o, i + 1), to) by {
        assert(rtt(h, cfg, l, a, to) == rtt(h, cfg, l, ra, to));
        lemma_rtt_cong(h, cfg, l, a, ra, ys, to);
        assert(ra + ys =~= b + run_acts(r, m, o, i + 1));
    }
}

/// The steps from `i` to `j`.
#[verifier::spinoff_prover]
proof fn lemma_walk_range(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, r: LdRun, m: Map<PathId, Addr>, m0: Map<PathId, Addr>, b: Seq<Act>,
    big: Seq<Act>, p: int, mad: u64, a: Seq<Act>, i: int, j: int)
    requires
        grounds(h, cfg, l, e, r, m, m0, b, big, p, mad),
        unpumped(r, p),
        e.steps.len() <= i <= j <= r.steps.len(),
        linked(a, r, i),
        all_lasting(h, cfg, l, a),
        i < p ==> calm_from(h, cfg, l, b, a, r, m, e.steps.len() as int, i),
        (a + run_acts(r, m, i, j)).is_prefix_of(big),
        n_sent(r, j) <= flights(h, a).len(),
    ensures
        linked(a + run_acts(r, m, i, j), r, j),
        all_lasting(h, cfg, l, a + run_acts(r, m, i, j)),
        j < p ==> calm_from(h, cfg, l, b, a + run_acts(r, m, i, j), r, m, e.steps.len() as int, j),
    decreases j - i,
{
    if i == j {
        assert(a + run_acts(r, m, i, j) =~= a);
    } else {
        let n = j - 1;
        assert(ld_ok(r)) by {
            reveal(grounds);
        }
        lemma_sents_grow(r.steps, n, j);
        let zs = run_acts(r, m, i, n);
        let ys = step_acts(r.at(n), r.steps[n].act, r.steps[n].to, m);
        let c = a + zs;
        assert(a + run_acts(r, m, i, j) =~= c + ys);
        assert(c.is_prefix_of(big)) by {
            assert((c + ys).take(c.len() as int) =~= c);
            assert(big.take(c.len() as int) =~= big.take((c + ys).len() as int).take(c.len() as int));
        }
        lemma_walk_range(h, cfg, l, e, r, m, m0, b, big, p, mad, a, i, n);
        lemma_flights_cat(h, a, zs);
        lemma_walk_step(h, cfg, l, e, r, m, m0, b, big, p, mad, c, n);
    }
}

// =====================================================================================================================
// The weave
// =====================================================================================================================

/// The steps from `i` to `j` join the acts `a`. A life begins with a packet, and its first unit's pumps find nothing.
#[verifier::spinoff_prover]
proof fn lemma_walk_join(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, r: LdRun, m: Map<PathId, Addr>, m0: Map<PathId, Addr>, b: Seq<Act>,
    big: Seq<Act>, p: int, mad: u64, a: Seq<Act>, i: int, j: int)
    requires
        grounds(h, cfg, l, e, r, m, m0, b, big, p, mad),
        unpumped(r, p),
        e.steps.len() <= i <= j <= r.steps.len(),
        linked(a, r, i),
        all_lasting(h, cfg, l, a),
        a.len() == 0 ==> p <= e.steps.len(),
        i < p ==> calm_from(h, cfg, l, b, a, r, m, e.steps.len() as int, i),
        join(a, run_acts(r, m, i, j)).is_prefix_of(big),
        n_sent(r, j) <= flights(h, a).len(),
    ensures
        linked(join(a, run_acts(r, m, i, j)), r, j),
        all_lasting(h, cfg, l, join(a, run_acts(r, m, i, j))),
        j < p ==> calm_from(h, cfg, l, b, join(a, run_acts(r, m, i, j)), r, m, e.steps.len() as int, j),
{
    if a.len() == 0 {
        assert(a =~= Seq::<Act>::empty());
        assert(ld_ok(r)) by {
            reveal(grounds);
        }
        assert(flights(h, a).len() == 0);
        lemma_linked_none(r, j);
    } else {
        lemma_walk_range(h, cfg, l, e, r, m, m0, b, big, p, mad, a, i, j);
    }
}

/// An act that is not recovery's joins.
#[verifier::spinoff_prover]
proof fn lemma_walk_put(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, a: Seq<Act>, y: Act, r: LdRun, m: Map<PathId, Addr>, o: int, i: int)
    requires
        linked(a, r, i),
        all_lasting(h, cfg, l, a),
    ensures
        linked(put(a, y), r, i),
        all_lasting(h, cfg, l, put(a, y)),
        even_act(y) && calm_from(h, cfg, l, b, a, r, m, o, i) ==> calm_from(h, cfg, l, b, put(a, y), r, m, o, i),
        a.is_prefix_of(put(a, y)),
{
    hide(rtt);
    hide(run_acts);
    let d = put(a, y);
    if !is_rec(y) {
        let z = moved(a, y);
        let ys = seq![z];
        assert(d =~= a + ys);
        lemma_linked_more(a, ys, r, i);
        lemma_lasting_more(h, cfg, l, a, ys);
        assert(d.take(a.len() as int) =~= a);
        if even_act(y) && calm_from(h, cfg, l, b, a, r, m, o, i) {
            assert(even_act(z));
            reveal(calm_from);
            assert(d.take(b.len() as int) =~= b);
            let tail = d.skip(b.len() as int);
            assert forall|v: int| 0 <= v < tail.len() implies even_act(#[trigger] tail[v]) by {
                if v < a.len() - b.len() {
                    assert(tail[v] == a.skip(b.len() as int)[v]);
                }
            }
            assert forall|to: Addr| #[trigger] rtt(h, cfg, l, d, to) == rtt(h, cfg, l, b + run_acts(r, m, o, i), to) by {
                crate::home::lemma_mute_push(h, cfg, l, a, z, to);
                assert(a.push(z) =~= d);
                assert(rtt(h, cfg, l, a, to) == rtt(h, cfg, l, b + run_acts(r, m, o, i), to));
            }
        }
    } else {
        assert(a.take(a.len() as int) =~= a);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_walk_weave(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, r: LdRun, m: Map<PathId, Addr>, m0: Map<PathId, Addr>, b: Seq<Act>,
    big: Seq<Act>, p: int, mad: u64, tx: bool, xs: Seq<Act>, n: int)
    requires
        grounds(h, cfg, l, e, r, m, m0, b, big, p, mad),
        starts_at(h, r, tx, e.steps.len() as int, b, xs, m),
        unpumped(r, p),
        linked(b, r, e.steps.len() as int),
        all_lasting(h, cfg, l, b),
        b.len() == 0 ==> p <= e.steps.len(),
        all_said(xs) || p <= stop(r, tx, e.steps.len() as int, xs, 0),
        0 <= n <= xs.len(),
        weave(r, m, tx, e.steps.len() as int, b, xs, n).is_prefix_of(big),
    ensures
        linked(weave(r, m, tx, e.steps.len() as int, b, xs, n), r, stop(r, tx, e.steps.len() as int, xs, n)),
        all_lasting(h, cfg, l, weave(r, m, tx, e.steps.len() as int, b, xs, n)),
        stop(r, tx, e.steps.len() as int, xs, n) < p ==> calm_from(h, cfg, l, b, weave(r, m, tx, e.steps.len() as int, b, xs, n), r, m,
            e.steps.len() as int, stop(r, tx, e.steps.len() as int, xs, n)),
        weave(r, m, tx, e.steps.len() as int, b, xs, n).len() == 0 ==> p <= e.steps.len(),
    decreases n,
{
    hide(run_acts);
    hide(nth_mark);
    let o = e.steps.len() as int;
    let j = stop(r, tx, o, xs, n);
    lemma_far(h, r, tx, o, b, xs, m, n);
    lemma_judged_weave(h, r, m, tx, o, b, xs, m, n);
    if n == 0 {
        assert(xs.take(0) =~= Seq::<Act>::empty());
        assert(flights(h, b) + flights(h, xs.take(0)) =~= flights(h, b));
        if o < p {
            assert(b.len() > 0);
            lemma_calm_start(h, cfg, l, b, r, m, o);
        }
        lemma_walk_join(h, cfg, l, e, r, m, m0, b, big, p, mad, b, o, j);
    } else {
        let (a, y) = (weave(r, m, tx, o, b, xs, n - 1), xs[n - 1]);
        let i = stop(r, tx, o, xs, n - 1);
        let d = put(a, y);
        let c = join(d, run_acts(r, m, i, j));
        assert(c == weave(r, m, tx, o, b, xs, n));
        assert(d.is_prefix_of(c)) by {
            assert(c.take(d.len() as int) =~= d);
        }
        assert(a.is_prefix_of(d)) by {
            if d != a {
                assert(d.take(a.len() as int) =~= a);
            } else {
                assert(d.take(a.len() as int) =~= a);
            }
        }
        assert(a.is_prefix_of(big)) by {
            assert(big.take(a.len() as int) =~= big.take(c.len() as int).take(d.len() as int).take(a.len() as int));
        }
        lemma_far(h, r, tx, o, b, xs, m, n - 1);
        lemma_judged_weave(h, r, m, tx, o, b, xs, m, n - 1);
        lemma_flights_marks(h, xs, n - 1);
        lemma_flights_put(h, a, y);
        assert(flights(h, d) =~= flights(h, b) + flights(h, xs.take(n)));
        lemma_walk_weave(h, cfg, l, e, r, m, m0, b, big, p, mad, tx, xs, n - 1);
        lemma_walk_put(h, cfg, l, b, a, y, r, m, o, i);
        if i < p {
            assert(stop(r, tx, o, xs, 0) <= i) by {
                lemma_stop_from(h, r, tx, o, b, xs, m, n - 1);
            }
            assert(even_act(y));
        }
        assert(d.len() == 0 ==> a.len() == 0);
        lemma_walk_join(h, cfg, l, e, r, m, m0, b, big, p, mad, d, i, j);
    }
}

/// The steps before the first act are before every later one.
proof fn lemma_stop_from(h: Seq<Ev>, r: LdRun, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        0 <= n <= xs.len(),
    ensures
        stop(r, tx, o, xs, 0) <= stop(r, tx, o, xs, n),
    decreases n,
{
    hide(nth_mark);
    if n > 0 {
        lemma_stop_from(h, r, tx, o, b, xs, m, n - 1);
        lemma_far(h, r, tx, o, b, xs, m, n);
    }
}

/// At the view itself the acts are calm.
proof fn lemma_calm_start(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, o: int)
    ensures
        calm_from(h, cfg, l, b, b, r, m, o, o),
{
    reveal(calm_from);
    assert(b.take(b.len() as int) =~= b);
    assert(b.skip(b.len() as int) =~= Seq::<Act>::empty());
    assert(run_acts(r, m, o, o) =~= Seq::<Act>::empty());
    assert(b + run_acts(r, m, o, o) =~= b);
}

/// Every persistent congestion of the acts after a unit was shown, and they and its steps decided alike.
#[verifier::spinoff_prover]
pub proof fn lemma_walk_woven(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, r: LdRun, m: Map<PathId, Addr>, m0: Map<PathId, Addr>, b: Seq<Act>,
    p: int, mad: u64, tx: bool, xs: Seq<Act>)
    requires
        grounds(h, cfg, l, e, r, m, m0, b, woven(r, m, tx, e.steps.len() as int, b, xs), p, mad),
        starts_at(h, r, tx, e.steps.len() as int, b, xs, m),
        unpumped(r, p),
        linked(b, r, e.steps.len() as int),
        all_lasting(h, cfg, l, b),
        b.len() == 0 ==> p <= e.steps.len(),
        all_said(xs) || p <= stop(r, tx, e.steps.len() as int, xs, 0),
    ensures
        linked(woven(r, m, tx, e.steps.len() as int, b, xs), r, r.steps.len() as int),
        all_lasting(h, cfg, l, woven(r, m, tx, e.steps.len() as int, b, xs)),
{
    hide(run_acts);
    hide(nth_mark);
    hide(weave);
    let o = e.steps.len() as int;
    let n = xs.len() as int;
    let k = r.steps.len() as int;
    let i = stop(r, tx, o, xs, n);
    let a = weave(r, m, tx, o, b, xs, n);
    let big = woven(r, m, tx, o, b, xs);
    assert(big == join(a, run_acts(r, m, i, k)));
    assert(a.is_prefix_of(big)) by {
        assert(big.take(a.len() as int) =~= a);
    }
    lemma_far(h, r, tx, o, b, xs, m, n);
    lemma_judged_weave(h, r, m, tx, o, b, xs, m, n);
    assert(xs.take(n) =~= xs);
    lemma_walk_weave(h, cfg, l, e, r, m, m0, b, big, p, mad, tx, xs, n);
    lemma_walk_join(h, cfg, l, e, r, m, m0, b, big, p, mad, a, i, k);
}

} // verus!

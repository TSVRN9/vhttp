//! Persistent congestion is shown when it is counted (`master::lasts_anew`; RFC 9002 §7.6), of a connection that may have several
//! paths: what `home_lasting::lemma_shown` has of a client with one address (row mm-rec-paths, docs/areas/cl-recpaths.md). quic judges
//! each path's packets by themselves; here its path `q` is the slot's table's way to the address `m[q]`.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::home_lasting::{all_lasting, found_at, known, lemma_apart_at, lemma_known_more, lemma_lasting_more, lemma_placed, level, placed};
use crate::paths_calm::{batch_known, lemma_own_slot};
use crate::home_ack::{apart_all, lemma_flown_pkt};
use crate::woven::{persist_acts, persists_on, pump_acts, slot_addr, space_kind};
use crate::master::*;
use crate::recs::*;
use crate::slot_paths::addrs_apart;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{est_dur, lemma_est_dur, pc_due, pc_duration, rec_inv, sp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_aloft::{lemma_in_sents, n_sent};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::lemma_sents_grow;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fence::{acked, acks_at};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_floor::{floored, stamped};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_order::lemma_sents_rise;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_persist::{loses_at, ordered, theorem_persistent};
use quic::api_spec::ld_run::lot_lo;
use quic::api_spec::ld_fate::lemma_fit;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::{declares, lemma_sents_eliciting};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, sents};
use quic::api_spec::conn_api::{SpecPathCc, SpecPathRtt, SpecRecBatch, SpecRecovery, SpecRecord};
use quic::api_spec::ld_run::LdRun;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::elic;
use quic::datagram::PathId;
use quic::payload::PacketKind;

verus! {

/// Where the acts `a` and the history `r` stand: `a` sent what `r` did up to step `i`, each packet on the path of the table `m` that is to
/// where it went.
#[verifier::opaque]
pub open spec fn abreast(h: Seq<Ev>, a: Seq<Act>, r: LdRun, fs: Seq<Flown>, m: Map<PathId, Addr>) -> bool {
    &&& ld_ok(r)
    &&& addrs_apart(m)
    &&& tied(sents(r.steps), fs, m)
    &&& flights(h, a).is_prefix_of(fs)
    &&& apart_all(pkts(h, a))
}

proof fn lemma_abreast_elic(h: Seq<Ev>, a: Seq<Act>, r: LdRun, fs: Seq<Flown>, m: Map<PathId, Addr>)
    requires
        abreast(h, a, r, fs, m),
    ensures
        forall|j: int| 0 <= j < flights(h, a).len() ==> elic((#[trigger] flights(h, a)[j]).p),
{
    reveal(abreast);
    reveal(tied);
    let n = r.steps.len() as int;
    lemma_sents_eliciting(r, n);
    assert(r.steps.take(n) =~= r.steps);
    assert forall|j: int| 0 <= j < flights(h, a).len() implies elic((#[trigger] flights(h, a)[j]).p) by {
        assert(flights(h, a)[j] == fs[j]);
        assert(recorded(sents(r.steps)[j], fs[j], m));
        assert(sents(r.steps)[j].1.ack_eliciting);
    }
}

/// The record that left in flight as `n` went to its path's address.
#[verifier::spinoff_prover]
proof fn lemma_to(h: Seq<Ev>, a: Seq<Act>, r: LdRun, fs: Seq<Flown>, m: Map<PathId, Addr>, n: int)
    requires
        abreast(h, a, r, fs, m),
        0 <= n < sents(r.steps).len(),
    ensures
        m.contains_key(sents(r.steps)[n].1.path),
        m[sents(r.steps)[n].1.path] == fs[n].to,
        elic(fs[n].p),
        sents(r.steps)[n].0 == fs[n].p.kind,
        sents(r.steps)[n].1.pn == fs[n].p.pn && sents(r.steps)[n].1.time == fs[n].t && sents(r.steps)[n].1.path_datagram == quic::api_spec::ld_sent::on_path(fs[n].p),
        quic::api_spec::ld_sent::path_alone(fs[n].p),
{
    reveal(abreast);
    reveal(tied);
    let s = sents(r.steps)[n];
    assert(recorded(s, fs[n], m));
    let q = choose|q: PathId| #[trigger] m.contains_key(q) && m[q] == fs[n].to && quic::api_spec::ld_sent::carries(s, fs[n].p, path_slot(q), fs[n].t);
    assert(q < 16u64);
    assert(q % 16u64 == q) by (bit_vector)
        requires
            q < 16u64,
    ;
}

/// The record `y` in flight in `k` at step `u`, among the acts': sent to the address of its path.
#[verifier::spinoff_prover]
proof fn lemma_tab_found(h: Seq<Ev>, a: Seq<Act>, r: LdRun, fs: Seq<Flown>, m: Map<PathId, Addr>, v: int, u: int, k: PacketKind, y: int) -> (o: (int, int))
    requires
        abreast(h, a, r, fs, m),
        0 <= u <= v <= r.steps.len(),
        n_sent(r, v) <= flights(h, a).len(),
        0 <= y < r.at(u).fl[sp(k)].len(),
    ensures
        m.contains_key(r.at(u).fl[sp(k)][y].path),
        found_at(h, a, r, m[r.at(u).fl[sp(k)][y].path], k, r.at(u).fl[sp(k)][y], o),
        o.0 < n_sent(r, v),
        sents(r.steps)[o.0].1.path == r.at(u).fl[sp(k)][y].path && sents(r.steps)[o.0].1.epoch == r.at(u).fl[sp(k)][y].epoch,
        sents(r.steps)[o.0].0 == k && sents(r.steps)[o.0].1.pn == r.at(u).fl[sp(k)][y].pn,
{
    lemma_abreast_elic(h, a, r, fs, m);
    assert(ld_ok(r) && flights(h, a).is_prefix_of(fs) && fs.len() == sents(r.steps).len()) by {
        reveal(abreast);
        reveal(tied);
    }
    lemma_sents_grow(r.steps, u, v);
    let n = lemma_in_sents(r, u, k, y);
    let s = sents(r.steps)[n];
    let q = r.at(u).fl[sp(k)][y];
    assert(flights(h, a)[n] == fs[n]);
    lemma_to(h, a, r, fs, m, n);
    let i = lemma_flown_pkt(h, a, n);
    crate::home_cc::lemma_probe_is(fs[n].p);
    assert(s.1.pn == quic::api_spec::ld_run::after_acked(s.1).pn && q.pn == quic::api_spec::ld_run::after_acked(q).pn);
    assert(s.1.time == quic::api_spec::ld_run::after_acked(s.1).time && q.time == quic::api_spec::ld_run::after_acked(q).time);
    assert(s.1.path_datagram == quic::api_spec::ld_run::after_acked(s.1).path_datagram && q.path_datagram == quic::api_spec::ld_run::after_acked(q).path_datagram);
    assert(s.1.path == quic::api_spec::ld_run::after_acked(s.1).path && q.path == quic::api_spec::ld_run::after_acked(q).path);
    assert(s.1.epoch == quic::api_spec::ld_run::after_acked(s.1).epoch && q.epoch == quic::api_spec::ld_run::after_acked(q).epoch);
    (n, i)
}

/// None of the packets from the one to the other was acknowledged, whatever path it took.
#[verifier::spinoff_prover]
proof fn lemma_tab_none_acked(h: Seq<Ev>, a: Seq<Act>, r: LdRun, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr, v: int, k: PacketKind, p: SpecRecord, q: SpecRecord, o: (int, int), w: (int, int), n: int)
    requires
        abreast(h, a, r, fs, m),
        0 <= v <= r.steps.len(),
        n_sent(r, v) <= flights(h, a).len(),
        known(a, r, v),
        found_at(h, a, r, x, k, p, o),
        found_at(h, a, r, x, k, q, w),
        o.0 < n_sent(r, v) && w.0 < n_sent(r, v),
        forall|pn: u64| p.pn <= pn <= q.pn ==> !#[trigger] acked(r, v, k).contains(pn),
        forall|j: PacketKind, g: int, y: int| 0 <= g < v && #[trigger] acks_at(r, g, j, y) && j != k ==> r.at(g).fl[sp(j)][y].time < p.time,
        o.1 <= n <= w.1,
    ensures
        !is_acked(a, pkts(h, a)[n].k, pkts(h, a)[n].pn),
{
    let z = pkts(h, a)[n];
    if is_acked(a, z.k, z.pn) {
        assert(acked(r, v, z.k).contains(z.pn)) by {
            reveal(known);
        }
        let (g, y) = choose|g: int, y: int| 0 <= g < v && #[trigger] acks_at(r, g, z.k, y) && r.at(g).fl[sp(z.k)][y].pn == z.pn;
        let c = lemma_tab_found(h, a, r, fs, m, v, g, z.k, y);
        assert(ld_ok(r) && apart_all(pkts(h, a))) by {
            reveal(abreast);
        }
        lemma_apart_at(pkts(h, a), c.1, n);
        lemma_placed(h, a, o.0, o.1, c.0, c.1);
        lemma_placed(h, a, c.0, c.1, w.0, w.1);
        lemma_sents_rise(r, v, o.0, c.0);
        lemma_sents_rise(r, v, c.0, w.0);
        assert(false);
    }
}

/// The records of the batch `c` up to the one taken are counted, and those of a persistent congestion judged now on path `q` were
/// not both at an earlier one of its address `x` (`home_lasting::counted_anew`, of one path).
pub open spec fn counted_at(b: Seq<Act>, c: SpecRecBatch, q: PathId, x: Addr) -> bool {
    let k = space_kind(c.space);
    &&& forall|y: int| 0 <= y <= c.next ==> is_counted(b, k, (#[trigger] c.records[y]).pn)
    &&& forall|y: int, n: int| (if c.space < 2 || q != 0 { y == c.next } else { 0 <= y < c.records.len() - 1 }) && 0 <= n < b.len() && (#[trigger] b[n]) == (Act::Persist { to: x })
        ==> !is_counted(b.take(n), k, (#[trigger] c.records[y]).pn)
}

/// Of the record `y` of space `k`: no packet sent as it says left before its address was confirmed, or its path forgotten, unless its
/// path is past `y`'s epoch in `cc` (RFC 9000 §9.4).
pub open spec fn vouched(h: Seq<Ev>, a: Seq<Act>, r: LdRun, cc: Map<PathId, SpecPathCc>, k: PacketKind, y: SpecRecord) -> bool {
    &&& cc.contains_key(y.path) && y.epoch <= cc[y.path].epoch
    &&& forall|x: int, i: int| #[trigger] placed(h, a, x, i) && x < sents(r.steps).len() && sents(r.steps)[x].0 == k && sents(r.steps)[x].1.pn == y.pn
        && sents(r.steps)[x].1.path == y.path && sents(r.steps)[x].1.epoch == y.epoch && too_old(h, a, pkts(h, a)[i]) ==> cc.contains_key(y.path) && y.epoch
        < cc[y.path].epoch
}

/// ... of each record of the batch `b`.
pub open spec fn tagged(h: Seq<Ev>, a: Seq<Act>, r: LdRun, cc: Map<PathId, SpecPathCc>, b: SpecRecBatch) -> bool {
    forall|n: int| 0 <= n < b.records.len() ==> vouched(h, a, r, cc, space_kind(b.space), #[trigger] b.records[n])
}

/// A `Persist` leaves it.
pub proof fn lemma_tagged_persist(h: Seq<Ev>, a: Seq<Act>, to: Addr, r: LdRun, cc: Map<PathId, SpecPathCc>, b: SpecRecBatch)
    requires
        tagged(h, a, r, cc, b),
    ensures
        tagged(h, a.push(Act::Persist { to }), r, cc, b),
{
    let g = a.push(Act::Persist { to });
    let k = space_kind(b.space);
    assert(g.drop_last() =~= a);
    assert(pkts(h, g) == pkts(h, a) && flights(h, g) == flights(h, a));
    assert forall|n: int| 0 <= n < b.records.len() implies vouched(h, g, r, cc, k, #[trigger] b.records[n]) by {
        let y = b.records[n];
        assert(vouched(h, a, r, cc, k, y));
        assert forall|x: int, i: int| #[trigger] placed(h, g, x, i) && x < sents(r.steps).len() && sents(r.steps)[x].0 == k && sents(r.steps)[x].1.pn
            == y.pn && sents(r.steps)[x].1.path == y.path && sents(r.steps)[x].1.epoch == y.epoch && too_old(h, g, pkts(h, g)[i]) implies cc.contains_key(
            y.path) && y.epoch < cc[y.path].epoch by {
            assert(placed(h, a, x, i));
            if !too_old(h, a, pkts(h, a)[i]) {
                lemma_young_persist(h, a, to, pkts(h, a)[i]);
            }
        }
    }
}

/// What fits recovery's state after `u` steps.
#[verifier::spinoff_prover]
proof fn lemma_fit_state(r: LdRun, u: int)
    requires
        ld_ok(r),
        0 <= u < r.steps.len(),
    ensures
        quic::api_spec::ld_run::ld_fit(r.at(u)),
{
    reveal(ld_ok);
    if u == 0 {
        quic::api_spec::ld_run::lemma_ld_init_fit(r.first);
    } else {
        assert(quic::api_spec::ld_run::ld_fit(r.steps[u - 1].to));
    }
}

/// A record in flight is on a path that recovery keeps.
#[verifier::spinoff_prover]
pub proof fn lemma_flight_path(r: LdRun, u: int, k: PacketKind, y: int)
    requires
        ld_ok(r),
        0 <= u < r.steps.len(),
        0 <= y < r.at(u).fl[sp(k)].len(),
    ensures
        r.at(u).v.rtt.contains_key(r.at(u).fl[sp(k)][y].path),
{
    lemma_fit_state(r, u);
    quic::api_spec::ld_fate::lemma_fit(r, u);
    assert(r.at(u).v.cc.contains_key(r.at(u).fl[sp(k)][y].path)) by {
        reveal(quic::api_spec::ld_run::ld_fit);
        assert(quic::rec_link::store_link(r.at(u).v, k, r.at(u).fl[sp(k)]));
        assert(quic::rec_link::recs_fit(r.at(u).v, r.at(u).fl[sp(k)]));
    }
    assert(r.at(u).v.cc.dom() == r.at(u).v.rtt.dom()) by {
        reveal(quic::api::recovery::rec_inv);
    }
}

/// A packet of the batch's path `q`, of the path's current epoch `e`, left after its address was last confirmed (RFC 9000 §9.4).
pub open spec fn fresh(h: Seq<Ev>, a: Seq<Act>, b: SpecRecBatch, e: u32, q: PathId, x: Addr) -> bool {
    forall|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).to == x && (exists|y: int| 0 <= y < b.records.len() && (#[trigger] b.records[y]).pn == pkts(h, a)[i].pn
        && b.records[y].epoch == e && b.records[y].path == q) ==> !too_old(h, a, pkts(h, a)[i])
}


/// Step `v` declares persistent congestion on path `q`: the acts `a`, which stand where that step does, show it of the address `m[q]`.
#[verifier::spinoff_prover]
pub proof fn lemma_tab_shown(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, v: int, fs: Seq<Flown>, m: Map<PathId, Addr>, q: PathId)
    requires
        abreast(h, a, r, fs, m),
        m.contains_key(q),
        0 <= v < r.steps.len(),
        n_sent(r, v) <= flights(h, a).len(),
        known(a, r, v),
        declares(r.at(v), r.steps[v].act, r.at(v + 1).v, q),
        floored(r, v),
        forall|k: PacketKind| #[trigger] stamped(r, v, k),
        ordered(r.at(v)),
        level(h, cfg, l, a, m[q], r.at(v + 1).v.rtt[q], r.steps[v].act->Pump_mad),
        counted_at(a, r.at(v).v.backlog[0], q, m[q]),
        tagged(h, a, r, r.at(v + 1).v.cc, r.at(v).v.backlog[0]),
        fresh(h, a, r.at(v).v.backlog[0], r.at(v + 1).v.cc[q].epoch, q, m[q]),
    ensures
        lasts_anew(h, cfg, l, a, m[q]),
{
    hide(declares);
    hide(est_of);
    hide(est_dur);
    let t = r.at(v + 1).v;
    let x = m[q];
    assert(ld_ok(r) && apart_all(pkts(h, a))) by {
        reveal(abreast);
    }
    let (u, k, y, z) = theorem_persistent(r, v, q, t);
    let (p1, p2) = (r.at(u).fl[sp(k)][y], r.at(u).fl[sp(k)][z]);
    let c = r.at(v).v.backlog[0];
    assert(c.next < c.records.len()) by {
        lemma_fit(r, v);
        reveal(declares);
        reveal(rec_inv);
    }
    let lo = lot_lo(r.steps[u].act);
    assert(z - lo <= c.next) by {
        reveal(declares);
    }
    assert(c.records[y - lo] == p1 && c.records[z - lo] == p2);
    assert(p1.path == q && p2.path == q && p1.epoch == t.cc[q].epoch && p2.epoch == t.cc[q].epoch);
    let o = lemma_tab_found(h, a, r, fs, m, v, u, k, y);
    let w = lemma_tab_found(h, a, r, fs, m, v, u, k, z);
    if w.0 < o.0 {
        lemma_sents_rise(r, v, w.0, o.0);
    }
    assert(o.0 < w.0);
    lemma_placed(h, a, o.0, o.1, w.0, w.1);
    let (i, j) = (o.1, w.1);
    let xs = pkts(h, a);
    assert forall|n: int| i <= n <= j implies !is_acked(a, (#[trigger] xs[n]).k, xs[n].pn) by {
        lemma_tab_none_acked(h, a, r, fs, m, x, v, k, p1, p2, o, w, n);
    }
    assert(is_lost(a, k, p1.pn) && is_lost(a, k, p2.pn) && est_of(a, k, p2.pn) == r.at(u).v.rtt[q]) by {
        reveal(known);
        assert(loses_at(r, u, k, y) && loses_at(r, u, k, z));
    }
    assert(!too_old(h, a, xs[i])) by {
        assert(placed(h, a, o.0, i));
        assert(vouched(h, a, r, t.cc, space_kind(c.space), c.records[y]));
        assert(space_kind(c.space) == k);
    }
    reveal(level);
    assert(pc_duration(est_of(a, k, p2.pn), c.mad) == est_dur(r.at(u).v.rtt, q, c.mad)) by {
        lemma_flight_path(r, u, k, z);
        assert(r.at(u).v.rtt.contains_key(q));
        lemma_est_dur(r.at(u).v.rtt, q, c.mad);
    }
    assert(mad_of(a, k, p2.pn) == c.mad) by {
        reveal(known);
    }
    assert(persistent_loss(h, cfg, l, a, x, i, j));
    assert(persist_new(h, a, x, i, j)) by {
        assert(space_kind(c.space) == k);
        let w = if c.space < 2 || q != 0 { z - lo } else { y - lo };
        assert(is_counted(a, k, c.records[y - lo].pn) && is_counted(a, k, c.records[z - lo].pn));
        assert forall|n: int| 0 <= n < a.len() && (#[trigger] a[n]) == (Act::Persist { to: x }) implies !(is_counted(a.take(n), k, c.records[y - lo].pn) && is_counted(
            a.take(n), k, c.records[z - lo].pn)) by {
            assert(!is_counted(a.take(n), k, c.records[w].pn));
        }
    }
    reveal(lasts_anew);
}

// =====================================================================================================================
// The step: one `Persist` for each path it declares
// =====================================================================================================================

/// A `Persist` confirms no address and forgets no path.
proof fn lemma_young_persist(h: Seq<Ev>, a: Seq<Act>, to: Addr, x: Pkt)
    requires
        !too_old(h, a, x),
    ensures
        !too_old(h, a.push(Act::Persist { to }), x),
{
    let b = a.push(Act::Persist { to });
    assert(!before_drop(h, b, x)) by {
        if before_drop(h, b, x) {
            let n = choose|n: int| 0 <= n < b.len() && #[trigger] b[n] == (Act::Dropped { to: x.to }) && find_pkt(pkts(h, b.take(n)), x.k, x.pn) is Some;
            assert(b.take(n) =~= a.take(n));
            assert(a[n] == b[n]);
        }
    }
    assert forall|n: int| 0 <= n <= b.len() && #[trigger] confirms(h, b.take(n), x.to) implies !(find_pkt(pkts(h, b.take(n)), x.k, x.pn) is Some) by {
        if n <= a.len() {
            assert(b.take(n) =~= a.take(n));
        } else {
            assert(b.take(n) =~= b);
            assert(b.last() == (Act::Persist { to }));
        }
    }
}

/// What the step has of the acts `a` that it goes on from, its `Counted` among them, for each path it declares.
pub open spec fn ripe(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, v: int, m: Map<PathId, Addr>) -> bool {
    let (s, t) = (r.at(v), r.at(v + 1).v);
    let (b, mad) = (s.v.backlog[0], r.steps[v].act->Pump_mad);
    &&& tagged(h, a, r, t.cc, b)
    &&& forall|q: PathId| #[trigger] persists_on(t, b, q) && m.contains_key(q) ==> {
        &&& level(h, cfg, l, a, m[q], t.rtt[q], mad)
        &&& forall|u: int| 0 <= u < v ==> (#[trigger] r.at(u)).v.rtt.contains_key(q)
        &&& counted_at(a, b, q, m[q])
        &&& fresh(h, a, b, t.cc[q].epoch, q, m[q])
    }
}

/// The acts after the first `n` records of the batch: each `Persist` shown, and the run facts that they leave alone.
#[verifier::opaque]
pub open spec fn shown_upto(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, v: int, fs: Seq<Flown>, m: Map<PathId, Addr>, n: int) -> bool {
    let (s, t) = (r.at(v), r.at(v + 1).v);
    let (b, mad) = (s.v.backlog[0], r.steps[v].act->Pump_mad);
    let g = a + persist_acts(t, b, m, n);
    &&& all_lasting(h, cfg, l, g)
    &&& abreast(h, g, r, fs, m)
    &&& pkts(h, g) == pkts(h, a) && flights(h, g) == flights(h, a) && tls(h, cfg, l, g) == tls(h, cfg, l, a)
    &&& known(g, r, v)
    &&& tagged(h, g, r, t.cc, b)
    &&& forall|y: int| 0 <= y <= b.next ==> is_counted(g, space_kind(b.space), (#[trigger] b.records[y]).pn)
    // no `Persist` since the step's own acts but to the paths of the first `n` records
    &&& forall|q: PathId| #[trigger] persists_on(t, b, q) && m.contains_key(q) && (forall|i: int| 0 <= i < n ==> (#[trigger] b.records[i]).path != q) ==> {
        &&& level(h, cfg, l, g, m[q], t.rtt[q], mad)
        &&& counted_at(g, b, q, m[q])
        &&& fresh(h, g, b, t.cc[q].epoch, q, m[q])
    }
}

/// The next record's path, the first of its records, is declared: its `Persist` is shown.
#[verifier::spinoff_prover]
proof fn lemma_shown_next(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, v: int, fs: Seq<Flown>, m: Map<PathId, Addr>, n: int)
    requires
        0 <= v < r.steps.len(),
        ld_ok(r),
        r.steps[v].act is Pump,
        n_sent(r, v) <= flights(h, a).len(),
        floored(r, v),
        ordered(r.at(v)),
        r.at(v).v.teardown == 0 && r.at(v).v.backlog.len() > 0,
        ({
            let b = r.at(v).v.backlog[0];
            b.lost && pc_due(r.at(v).v, b) && b.next < b.records.len()
        }),
        forall|k: PacketKind| #[trigger] stamped(r, v, k),
        batch_known(r.at(v).v, m),
        0 <= n <= r.at(v).v.backlog[0].next,
        ripe(h, cfg, l, a, r, v, m),
        shown_upto(h, cfg, l, a, r, v, fs, m, n),
    ensures
        shown_upto(h, cfg, l, a, r, v, fs, m, n + 1),
{
    reveal(shown_upto);
    let (s, t) = (r.at(v), r.at(v + 1).v);
    let (b, mad) = (s.v.backlog[0], r.steps[v].act->Pump_mad);
    let q = b.records[n].path;
    assert(m.contains_key(q));
    let g = a + persist_acts(t, b, m, n);
    if persists_on(t, b, q) && forall|i: int| 0 <= i < n ==> (#[trigger] b.records[i]).path != q {
        assert(addrs_apart(m)) by {
            reveal(abreast);
        }
        lemma_own_slot(m, q);
        let y = Act::Persist { to: m[q] };
        let g2 = g.push(y);
        assert(a + persist_acts(t, b, m, n + 1) =~= g2);
        lemma_shown_one(h, cfg, l, g, r, v, fs, m, q);
        assert forall|p: PathId| #[trigger] persists_on(t, b, p) && m.contains_key(p) && (forall|i: int| 0 <= i < n + 1 ==> (#[trigger] b.records[i]).path != p) implies {
            &&& level(h, cfg, l, g2, m[p], t.rtt[p], mad)
            &&& counted_at(g2, b, p, m[p])
            &&& fresh(h, g2, b, t.cc[p].epoch, p, m[p])
        } by {
            assert(b.records[n].path != p);
            assert(m[p] != m[q]);
            assert forall|i: int| 0 <= i < n implies (#[trigger] b.records[i]).path != p by {}
            lemma_other_after(h, cfg, l, g, m[q], b, t.cc[p].epoch, p, m[p], t.rtt[p], mad);
        }
    } else {
        assert(persist_acts(t, b, m, n + 1) == persist_acts(t, b, m, n));
        assert forall|p: PathId| #[trigger] persists_on(t, b, p) && m.contains_key(p) && (forall|i: int| 0 <= i < n + 1 ==> (#[trigger] b.records[i]).path != p) implies {
            &&& level(h, cfg, l, g, m[p], t.rtt[p], mad)
            &&& counted_at(g, b, p, m[p])
            &&& fresh(h, g, b, t.cc[p].epoch, p, m[p])
        } by {
            assert forall|i: int| 0 <= i < n implies (#[trigger] b.records[i]).path != p by {}
        }
    }
}

/// A `Persist` to one address leaves what another path's `Persist` needs.
#[verifier::spinoff_prover]
proof fn lemma_other_after(h: Seq<Ev>, cfg: SpecConfig, l: Life, g: Seq<Act>, to: Addr, b: SpecRecBatch, ep: u32, p: PathId, x: Addr, e: SpecPathRtt, mad: u64)
    requires
        to != x,
        level(h, cfg, l, g, x, e, mad),
        counted_at(g, b, p, x),
        fresh(h, g, b, ep, p, x),
    ensures
        level(h, cfg, l, g.push(Act::Persist { to }), x, e, mad),
        counted_at(g.push(Act::Persist { to }), b, p, x),
        fresh(h, g.push(Act::Persist { to }), b, ep, p, x),
{
    let g2 = g.push(Act::Persist { to });
    lemma_level_other(h, cfg, l, g, to, x, e, mad);
    lemma_counted_other(g, to, b, p, x);
    assert(g2.drop_last() =~= g);
    assert(pkts(h, g2) == pkts(h, g));
    assert forall|i: int| 0 <= i < pkts(h, g2).len() && (#[trigger] pkts(h, g2)[i]).to == x && (exists|j: int| 0 <= j < b.records.len() && (#[trigger] b.records[j]).pn == pkts(h, g2)[i].pn
        && b.records[j].epoch == ep && b.records[j].path == p) implies !too_old(h, g2, pkts(h, g2)[i]) by {
        assert(pkts(h, g2)[i] == pkts(h, g)[i]);
        lemma_young_persist(h, g, to, pkts(h, g)[i]);
    }
}

/// The `Persist` of a declared path `q`, after acts that are ripe for it: shown, and the run facts stay.
#[verifier::spinoff_prover]
proof fn lemma_shown_one(h: Seq<Ev>, cfg: SpecConfig, l: Life, g: Seq<Act>, r: LdRun, v: int, fs: Seq<Flown>, m: Map<PathId, Addr>, q: PathId)
    requires
        0 <= v < r.steps.len(),
        r.steps[v].act is Pump,
        n_sent(r, v) <= flights(h, g).len(),
        floored(r, v),
        ordered(r.at(v)),
        r.at(v).v.teardown == 0 && r.at(v).v.backlog.len() > 0,
        ({
            let b = r.at(v).v.backlog[0];
            b.lost && pc_due(r.at(v).v, b) && b.next < b.records.len()
        }),
        forall|k: PacketKind| #[trigger] stamped(r, v, k),
        m.contains_key(q),
        persists_on(r.at(v + 1).v, r.at(v).v.backlog[0], q),
        all_lasting(h, cfg, l, g),
        abreast(h, g, r, fs, m),
        known(g, r, v),
        forall|y: int| 0 <= y <= r.at(v).v.backlog[0].next ==> is_counted(g, space_kind(r.at(v).v.backlog[0].space), (#[trigger] r.at(v).v.backlog[0].records[y]).pn),
        level(h, cfg, l, g, m[q], r.at(v + 1).v.rtt[q], r.steps[v].act->Pump_mad),
        counted_at(g, r.at(v).v.backlog[0], q, m[q]),
        tagged(h, g, r, r.at(v + 1).v.cc, r.at(v).v.backlog[0]),
        fresh(h, g, r.at(v).v.backlog[0], r.at(v + 1).v.cc[q].epoch, q, m[q]),
    ensures
        ({
            let g2 = g.push(Act::Persist { to: m[q] });
            let b = r.at(v).v.backlog[0];
            &&& all_lasting(h, cfg, l, g2)
            &&& abreast(h, g2, r, fs, m)
            &&& pkts(h, g2) == pkts(h, g) && flights(h, g2) == flights(h, g) && tls(h, cfg, l, g2) == tls(h, cfg, l, g)
            &&& known(g2, r, v)
            &&& tagged(h, g2, r, r.at(v + 1).v.cc, b)
            &&& forall|y: int| 0 <= y <= b.next ==> is_counted(g2, space_kind(b.space), (#[trigger] b.records[y]).pn)
        }),
{
    let (s, t) = (r.at(v), r.at(v + 1).v);
    let b = s.v.backlog[0];
    let y = Act::Persist { to: m[q] };
    let g2 = g.push(y);
    assert(declares(s, r.steps[v].act, t, q));
    lemma_tab_shown(h, cfg, l, g, r, v, fs, m, q);
    lemma_lasting_push_one(h, cfg, l, g, m[q]);
    lemma_tagged_persist(h, g, m[q], r, t.cc, b);
    assert(g2.drop_last() =~= g);
    assert(pkts(h, g2) == pkts(h, g) && flights(h, g2) == flights(h, g) && tls(h, cfg, l, g2) == tls(h, cfg, l, g));
    assert(abreast(h, g2, r, fs, m)) by {
        reveal(abreast);
    }
    assert(g2 =~= g + seq![y]);
    lemma_known_more(g, seq![y], r, v);
    assert forall|j: int| 0 <= j <= b.next implies is_counted(g2, space_kind(b.space), (#[trigger] b.records[j]).pn) by {
        lemma_counted_stays(g, y, space_kind(b.space), b.records[j].pn);
    }
}

proof fn lemma_counted_stays(a: Seq<Act>, y: Act, k: PacketKind, pn: u64)
    requires
        is_counted(a, k, pn),
    ensures
        is_counted(a.push(y), k, pn),
{
    let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Counted { k: k2, pn: n, .. } && k2 == k && n == pn);
    assert(a.push(y)[i] == a[i]);
}

#[verifier::spinoff_prover]
proof fn lemma_level_other(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, x: Addr, e: SpecPathRtt, mad: u64)
    requires
        level(h, cfg, l, a, x, e, mad),
        to != x,
    ensures
        level(h, cfg, l, a.push(Act::Persist { to }), x, e, mad),
{
    reveal(level);
    let b = a.push(Act::Persist { to });
    assert(b.drop_last() =~= a);
    crate::home::lemma_mute_push(h, cfg, l, a, Act::Persist { to }, x);
    assert(tls(h, cfg, l, b) == tls(h, cfg, l, a));
}

#[verifier::spinoff_prover]
proof fn lemma_counted_other(a: Seq<Act>, to: Addr, b: SpecRecBatch, q: PathId, x: Addr)
    requires
        counted_at(a, b, q, x),
        to != x,
    ensures
        counted_at(a.push(Act::Persist { to }), b, q, x),
{
    let y = Act::Persist { to };
    let g = a.push(y);
    let k = space_kind(b.space);
    assert forall|j: int| 0 <= j <= b.next implies is_counted(g, k, (#[trigger] b.records[j]).pn) by {
        lemma_counted_stays(a, y, k, b.records[j].pn);
    }
    assert forall|j: int, n: int| (if b.space < 2 || q != 0 { j == b.next } else { 0 <= j < b.records.len() - 1 }) && 0 <= n < g.len() && (#[trigger] g[n]) == (Act::Persist { to: x }) implies !is_counted(g.take(n), k, (#[trigger] b.records[j]).pn) by {
        assert(n < a.len());
        assert(g[n] == a[n]);
        assert(g.take(n) =~= a.take(n));
    }
}

/// One shown `Persist` more.
#[verifier::spinoff_prover]
proof fn lemma_lasting_push_one(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr)
    requires
        all_lasting(h, cfg, l, a),
        lasts_anew(h, cfg, l, a, x),
    ensures
        all_lasting(h, cfg, l, a.push(Act::Persist { to: x })),
{
    reveal(all_lasting);
    let g = a.push(Act::Persist { to: x });
    assert forall|n: int| 0 <= n < g.len() implies ((#[trigger] g[n]) matches Act::Persist { to } ==> lasts_anew(h, cfg, l, g.take(n), to)) by {
        if n < a.len() {
            assert(g[n] == a[n]);
            assert(g.take(n) =~= a.take(n));
        } else {
            assert(g.take(n) =~= a);
        }
    }
}

proof fn lemma_shown_all(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, v: int, fs: Seq<Flown>, m: Map<PathId, Addr>, n: int)
    requires
        0 <= v < r.steps.len(),
        ld_ok(r),
        r.steps[v].act is Pump,
        n_sent(r, v) <= flights(h, a).len(),
        floored(r, v),
        ordered(r.at(v)),
        r.at(v).v.teardown == 0 && r.at(v).v.backlog.len() > 0,
        ({
            let b = r.at(v).v.backlog[0];
            b.lost && pc_due(r.at(v).v, b) && b.next < b.records.len()
        }),
        forall|k: PacketKind| #[trigger] stamped(r, v, k),
        batch_known(r.at(v).v, m),
        0 <= n <= r.at(v).v.backlog[0].next + 1,
        ripe(h, cfg, l, a, r, v, m),
        shown_upto(h, cfg, l, a, r, v, fs, m, 0),
    ensures
        shown_upto(h, cfg, l, a, r, v, fs, m, n),
    decreases n,
{
    if n > 0 {
        lemma_shown_all(h, cfg, l, a, r, v, fs, m, n - 1);
        lemma_shown_next(h, cfg, l, a, r, v, fs, m, n - 1);
    }
}

/// A pump step keeps every `Persist` of the acts shown: `rows mm-rec-paths` step 6, for an induction over the steps to call. `a1` are
/// the acts with the step's `Counted`.
#[verifier::spinoff_prover]
pub proof fn lemma_tab_step_lasting(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, v: int, fs: Seq<Flown>, m: Map<PathId, Addr>)
    requires
        0 <= v < r.steps.len(),
        r.steps[v].act is Pump,
        all_lasting(h, cfg, l, a),
        ({
            let s = r.at(v);
            let ys = pump_acts(s.v, r.at(v + 1).v, r.steps[v].act->Pump_mad, m);
            ys.len() > 0 ==> {
                let a1 = a.push(ys[0]);
                &&& abreast(h, a1, r, fs, m)
                &&& n_sent(r, v) <= flights(h, a1).len()
                &&& floored(r, v)
                &&& ordered(s)
                &&& batch_known(s.v, m)
                &&& known(a1, r, v)
                &&& forall|y: int| 0 <= y <= s.v.backlog[0].next ==> is_counted(a1, space_kind(s.v.backlog[0].space), (#[trigger] s.v.backlog[0].records[y]).pn)
                &&& ripe(h, cfg, l, a1, r, v, m)
                &&& forall|k: PacketKind| #[trigger] stamped(r, v, k)
                &&& s.v.backlog[0].next < s.v.backlog[0].records.len()
            }
        }),
    ensures
        all_lasting(h, cfg, l, a + pump_acts(r.at(v).v, r.at(v + 1).v, r.steps[v].act->Pump_mad, m)),
{
    let (s, t) = (r.at(v), r.at(v + 1).v);
    let mad = r.steps[v].act->Pump_mad;
    let ys = pump_acts(s.v, t, mad, m);
    if ys.len() == 0 {
        assert(a + ys =~= a);
    } else {
        let b = s.v.backlog[0];
        let c = ys[0];
        let a1 = a.push(c);
        assert(c is Counted);
        lemma_lasting_more(h, cfg, l, a, seq![c]);
        assert(a1 =~= a + seq![c]);
        if b.lost && pc_due(s.v, b) {
            let n = b.next + 1int;
            assert(a + ys =~= a1 + persist_acts(t, b, m, n));
            assert(shown_upto(h, cfg, l, a1, r, v, fs, m, 0)) by {
                reveal(shown_upto);
                assert(a1 + persist_acts(t, b, m, 0) =~= a1);
                assert(ld_ok(r)) by {
                    reveal(abreast);
                }
            }
            assert(ld_ok(r)) by {
                reveal(abreast);
            }
            lemma_shown_all(h, cfg, l, a1, r, v, fs, m, n);
            reveal(shown_upto);
        } else {
            assert(a + ys =~= a1);
        }
    }
}

} // verus!

//! Persistent congestion is shown when it is counted (`master::lasts_anew`; RFC 9002 §7.6), of a connection that may have several
//! paths: what `home_lasting::lemma_shown` has of a client with one address (row mm-rec-paths, docs/areas/cl-recpaths.md). quic judges
//! each path's packets by themselves; here its path `q` is the slot's table's way to the address `m[q]`.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::home_lasting::{counted_anew, found_at, known, lemma_apart_at, lemma_placed, level, placed};
use crate::home_ack::{apart_all, lemma_flown_pkt};
use crate::woven::space_kind;
use crate::master::*;
use crate::recs::*;
use crate::slot_paths::addrs_apart;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{est_dur, lemma_est_dur, pc_duration, sp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_aloft::{lemma_in_sents, n_sent};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::lemma_sents_grow;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fence::{acked, acks_at};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_floor::floored;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_order::lemma_sents_rise;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_persist::{loses_at, ordered, theorem_persistent};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::{declares, lemma_sents_eliciting};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, sents};
use quic::api_spec::conn_api::{SpecPathRtt, SpecRecord};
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

/// Step `v` declares persistent congestion on path `q`: the acts `a`, which stand where that step does, show it of the address `m[q]`.
/// `fresh`: a packet of the path's current epoch left after the last time the address was confirmed (RFC 9000 §9.4).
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
        ordered(r.at(v)),
        forall|u: int| 0 <= u < v ==> (#[trigger] r.at(u)).v.rtt.contains_key(q),
        level(h, cfg, l, a, m[q], r.at(v + 1).v.rtt[q], r.steps[v].act->Pump_mad),
        counted_anew(a, r.at(v).v.backlog[0]),
        forall|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).to == m[q] && (exists|y: int| 0 <= y < r.at(v).v.backlog[0].records.len() && (#[trigger] r.at(v).v.backlog[0].records[y]).pn
            == pkts(h, a)[i].pn && r.at(v).v.backlog[0].records[y].epoch == r.at(v + 1).v.cc[q].epoch && r.at(v).v.backlog[0].records[y].path == q) ==> !too_old(h, a, pkts(h, a)[i]),
    ensures
        lasts_anew(h, cfg, l, a, m[q]),
{
    hide(declares);
    hide(est_of);
    hide(est_dur);
    let t = r.at(v + 1).v;
    let mad = r.steps[v].act->Pump_mad;
    let x = m[q];
    assert(ld_ok(r) && apart_all(pkts(h, a))) by {
        reveal(abreast);
    }
    let (u, k, y, z) = theorem_persistent(r, v, q, t);
    let (p1, p2) = (r.at(u).fl[sp(k)][y], r.at(u).fl[sp(k)][z]);
    let c = r.at(v).v.backlog[0];
    assert(c.records[y] == p1 && c.records[z] == p2);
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
    assert(!too_old(h, a, xs[i]));
    reveal(level);
    assert(pc_duration(est_of(a, k, p2.pn), mad) == est_dur(r.at(u).v.rtt, q, mad)) by {
        assert(r.at(u).v.rtt.contains_key(q));
        lemma_est_dur(r.at(u).v.rtt, q, mad);
    }
    assert(persistent_loss(h, cfg, l, a, x, i, j));
    assert(persist_new(h, a, x, i, j)) by {
        assert(space_kind(c.space) == k);
    }
    reveal(lasts_anew);
}

} // verus!

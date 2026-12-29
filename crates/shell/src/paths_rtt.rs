//! What loss recovery's paths keep of a life, over the table of the slot's addresses (`paths_home::paths_told`; row mm-rec-paths,
//! docs/areas/cl-recpaths.md). An address with no path first: nothing that counts was ever sent there, so the acts say nothing of it.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::fated::lemma_eliciting_counts;
#[cfg(verus_keep_ghost)]
use crate::home_lasting::all_lasting;
use crate::home_ack::{flew_as, lemma_pkt_flown};
use crate::judged_run::{lemma_told_last, lemma_unit_at, lemma_whole_flights, unit_at};
use crate::lives::*;
use crate::master::*;
use crate::home_rtt::tps_as;
use crate::paths_home::path_unmet;
use crate::paths_load::lemma_paths_load;
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
use crate::recs::{flights, recorded, recs_told, tied};
use crate::slot_paths::{addrs_apart, lemma_slots_on_paths, slots_on_paths};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_cwnd::same_window;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::cc_init;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::carries;
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::rtt_init;
use quic::api_spec::conn_api::SpecPathRtt;
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

// =====================================================================================================================
// An address nothing went to
// =====================================================================================================================

/// No packet of the acts `a` that counts went to `to`.
pub open spec fn none_to(h: Seq<Ev>, a: Seq<Act>, to: Addr) -> bool {
    forall|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).counts ==> pkts(h, a)[i].to != to
}

proof fn lemma_found(xs: Seq<Pkt>, k: PacketKind, pn: u64)
    ensures
        find_pkt(xs, k, pn) matches Some(y) ==> exists|i: int| 0 <= i < xs.len() && #[trigger] xs[i] == y,
    decreases xs.len(),
{
    if xs.len() > 0 {
        if xs.last().k == k && xs.last().pn == pn {
            assert(xs[xs.len() - 1] == xs.last());
        } else {
            let b = xs.drop_last();
            lemma_found(b, k, pn);
            if find_pkt(b, k, pn) is Some {
                let y = find_pkt(b, k, pn)->0;
                let i = choose|i: int| 0 <= i < b.len() && #[trigger] b[i] == y;
                assert(xs[i] == y);
            }
        }
    }
}

proof fn lemma_none_to_back(h: Seq<Ev>, a: Seq<Act>, to: Addr)
    requires
        a.len() > 0,
        none_to(h, a, to),
    ensures
        none_to(h, a.drop_last(), to),
{
    let (xs, ys) = (pkts(h, a.drop_last()), pkts(h, a));
    assert forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).counts implies xs[i].to != to by {
        assert(ys[i] == xs[i]);
    }
}

/// The frames of a packet give the estimate to `to` no sample.
proof fn lemma_unmet_frames(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, n: int, to: Addr)
    requires
        none_to(h, q, to),
        rtt(h, cfg, l, q, to) == rtt_init(),
    ensures
        rtt_acked(h, cfg, l, q, o, n, to) == rtt_init(),
    decreases n,
{
    let p = o->Opened_p;
    if confirms(h, q.push(cut_to(o, n)), to) {
    } else if n <= 0 || n > p.frames.len() {
    } else {
        lemma_unmet_frames(h, cfg, l, q, o, n - 1, to);
        if let SpecFrame::Ack(x) = p.frames[n - 1] {
            lemma_found(pkts(h, q), p.kind, x.largest);
        }
    }
}

pub(crate) proof fn lemma_unmet_rtt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr)
    requires
        none_to(h, a, to),
    ensures
        rtt(h, cfg, l, a, to) == rtt_init(),
    decreases a.len(),
{
    if a.len() > 0 {
        let q = a.drop_last();
        lemma_none_to_back(h, a, to);
        lemma_unmet_rtt(h, cfg, l, q, to);
        if let Act::Opened { p, .. } = a.last() {
            lemma_unmet_frames(h, cfg, l, q, a.last(), p.frames.len() as int, to);
        }
    }
}

proof fn lemma_unmet_flight(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, xs: Seq<Pkt>, to: Addr)
    requires
        forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).counts ==> xs[i].to != to,
    ensures
        sum_flight(h, cfg, l, a, xs, to) == 0,
    decreases xs.len(),
{
    if xs.len() > 0 {
        let b = xs.drop_last();
        assert forall|i: int| 0 <= i < b.len() && (#[trigger] b[i]).counts implies b[i].to != to by {
            assert(xs[i] == b[i]);
        }
        lemma_unmet_flight(h, cfg, l, a, b, to);
        assert(xs[xs.len() - 1] == xs.last());
    }
}

/// Its window is the initial one: the controller took nothing sent there, and no persistent congestion was shown where nothing went
/// (`home_lasting::all_lasting`).
#[verifier::spinoff_prover]
proof fn lemma_unmet_cc(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr)
    requires
        none_to(h, a, to),
        all_lasting(h, cfg, l, a),
    ensures
        same_window(cc(h, a, to), cc_init(0)),
    decreases a.len(),
{
    if a.len() > 0 {
        let q = a.drop_last();
        lemma_none_to_back(h, a, to);
        assert(all_lasting(h, cfg, l, q)) by {
            reveal(all_lasting);
            assert forall|n: int| 0 <= n < q.len() implies ((#[trigger] q[n]) matches Act::Persist { to: z } ==> lasts_anew(h, cfg, l, q.take(n), z)) by {
                assert(q[n] == a[n]);
                assert(q.take(n) =~= a.take(n));
            }
        }
        lemma_unmet_cc(h, cfg, l, q, to);
        match a.last() {
            Act::Counted { k, pn, .. } => {
                lemma_found(pkts(h, q), k, pn);
            },
            Act::Persist { to: x } if x == to => {
                let n = a.len() - 1;
                assert(lasts_anew(h, cfg, l, q, to)) by {
                    reveal(all_lasting);
                    assert(a[n] == a.last());
                    assert(a.take(n) =~= q);
                }
                reveal(lasts_anew);
                let (i, j) = choose|i: int, j: int| #[trigger] persistent_loss(h, cfg, l, q, to, i, j) && persist_new(h, q, to, i, j);
                lemma_eliciting_counts(h, q);
                assert(pkts(h, q)[i].counts);
            },
            _ => {},
        }
    }
}

// =====================================================================================================================
// At a view
// =====================================================================================================================

/// At view `k`: every packet that counts, of the whole acts of the open slot `c`'s life, went to an address of its table.
#[verifier::spinoff_prover]
pub proof fn lemma_sent_known(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, to: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !run[k].slots[c].addrs.contains_value(to),
    ensures
        none_to(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], to),
{
    hide(server_ok_run);
    let (w, fs) = (led_of(run, units, k).0, whole_of(run, units, k));
    if k == 0 {
        assert(led_of(run, units, k).0.who =~= Map::<ConnId, int>::empty());
    }
    let j = w.who[c];
    lemma_unit_at(h, cfg, run, units, k - 1);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    let s = run[k];
    assert(world_ok(s, w) && recs_told(s, w) && s.hist.is_prefix_of(h)) by {
        reveal(unit_at);
    }
    lemma_told_last(h, s, w, c);
    assert(0 <= j < w.ls.len() && fs.len() == w.ls.len()) by {
        reveal(wholes);
    }
    let (a, m) = (fs[j], s.slots[c].addrs);
    lemma_whole_flights(h, w.ls, fs, j);
    let sent = quic::api_spec::ld_run::sents(s.slots[c].q.h3s.conn.ld.steps);
    assert forall|i: int| 0 <= i < pkts(h, a).len() && (#[trigger] pkts(h, a)[i]).counts implies pkts(h, a)[i].to != to by {
        let f = lemma_pkt_flown(h, a, i);
        assert(recorded(sent[f], flights(h, a)[f], m)) by {
            reveal(tied);
        }
        let q = choose|q: PathId| #[trigger] m.contains_key(q) && m[q] == flights(h, a)[f].to && carries(
            sent[f],
            flights(h, a)[f].p,
            quic::api_spec::evict::path_slot(q),
            flights(h, a)[f].t,
        );
        assert(m.contains_value(m[q]));
    }
}

/// At view `k`: an address that the open slot `c` has no path to is unmet, whatever its client did (no overflow premise). `all_lasting`
/// is what step 6 of docs/areas/cl-recpaths.md proves of the acts.
pub proof fn lemma_paths_unmet(h: Seq<Ev>, cfg: SpecConfig, l: Life, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        all_lasting(h, cfg, l, whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
    ensures
        ({
            let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
            forall|to: Addr| !run[k].slots[c].addrs.contains_value(to) ==> #[trigger] path_unmet(h, cfg, l, a, to)
        }),
{
    hide(server_ok_run);
    let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
    assert forall|to: Addr| !run[k].slots[c].addrs.contains_value(to) implies #[trigger] path_unmet(h, cfg, l, a, to) by {
        lemma_sent_known(h, cfg, run, units, k, c, to);
        lemma_unmet_rtt(h, cfg, l, a, to);
        lemma_unmet_cc(h, cfg, l, a, to);
        lemma_unmet_flight(h, cfg, l, a, pkts(h, a), to);
    }
}

/// At view `k`: no two paths of the led slot `c` are to one address.
#[verifier::spinoff_prover]
pub proof fn lemma_apart_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        addrs_apart(run[k].slots[c].addrs),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    if k == 0 {
        assert(led_of(run, units, k).0.who =~= Map::<ConnId, int>::empty());
    }
    lemma_unit_at(h, cfg, run, units, k - 1);
    assert(world_ok(run[k], w)) by {
        reveal(unit_at);
    }
    assert(run[k].slots.dom().contains(c));
    assert(run_ok(h, cfg, run, units) && run.len() == units.len() + 1) by {
        reveal(server_ok_run);
    }
    lemma_slots_on_paths(h, cfg, run, units, k);
    reveal(slots_on_paths);
}

// =====================================================================================================================
// What is told of every path
// =====================================================================================================================

/// At view `k`, of the open slot `c`'s table: recovery keeps each path, and it has in flight what the whole acts of the life have to its
/// address; an address with no path is unmet; and no two paths are to one address (three of `paths_told`'s parts).
pub proof fn lemma_paths_flights(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        all_lasting(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            let (a, v, m) = (whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn.ld.now_state().v, run[k].slots[c].addrs);
            &&& addrs_apart(m)
            &&& forall|q: PathId| #[trigger] m.contains_key(q) ==> v.rtt.contains_key(path_slot(q)) && v.cc.contains_key(path_slot(q))
                && flight_bytes(h, cfg, ls[j], a, m[q]) == v.cc[path_slot(q)].bytes_in_flight
            &&& forall|to: Addr| !m.contains_value(to) ==> #[trigger] path_unmet(h, cfg, ls[j], a, to)
        }),
{
    hide(server_ok_run);
    lemma_apart_at(h, cfg, run, units, k, c);
    lemma_paths_load(h, cfg, ls, run, units, k, c);
    lemma_paths_unmet(h, cfg, ls[led_of(run, units, k).0.who[c]], run, units, k, c);
}

} // verus!

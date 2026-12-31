//! The bytes in flight of a life's acts (`master::flight_bytes`; RFC 9002 B.2) are those of its connection's path, for each path of the
//! slot's table, at every view (`lemma_paths_load`): however often the client moved, the packets that the acts have in flight to an address
//! are those that count in recovery's state on that address's path (`ld_aloft::load_on`; row mm-rec-paths, docs/areas/cl-recpaths.md).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{amp_told, amps_told, lemma_amps_upto, no_drop, slot_amp};
use crate::decided::*;
use crate::exact::*;
use crate::home_ack::{flew_as, lemma_pkt_flown};
use crate::home_load::{flown_bytes, lemma_acts_bytes, lemma_flies, pkt_bytes};
use crate::home_rtt::{lemma_cfg_upto, tps_as};
use crate::home_tally::lemma_home_tally;
use crate::judged_run::{judged_at, lemma_judged_upto, lemma_told_last, lemma_unit_at, lemma_whole_flights, unit_at};
use crate::lives::*;
use crate::master::*;
use crate::recs::{conn_rec, flights, recorded, recs_told, tied, Flown};
use crate::slot_paths::{addrs_apart, lemma_gained, lemma_slots_on_paths, slot_on_paths, slots_on_paths};
#[cfg(verus_keep_ghost)]
use crate::units_g::qsg_needs::lemma_qsg_paths;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::{conn_paths, conn_paths_within, lemma_conn_paths};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_begun::{lemma_begun_grew, lemma_begun_keys, slot_begun};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::homed;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::*;
#[cfg(verus_keep_ghost)]
use quictls::qsg::paths::lemma_begun_receive;
#[cfg(verus_keep_ghost)]
use quictls::qsg::went::lemma_went_accept;
use crate::judged_run::lemma_unit_before;
use quic::h3s_event::AppEvent;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::sp;
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_aloft::{aboard, lemma_load_on, load_on, n_sent};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::sent_in;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::given_up;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_late::lemma_sent_apart;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, sents};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::{carries, elic};
use quic::api_spec::ld_run::{LdRun, LdState};
use quic::datagram::PathId;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

/// An open connection whose recovery the life tells has one.
proof fn lemma_rec_some(h: Seq<Ev>, a: Seq<Act>, c: quic::api_spec::conn_view::SpecConn, addrs: Map<PathId, Addr>, t: u64)
    requires
        conn_rec(h, a, c, addrs, t),
        c.v_phase_spec() is Open,
    ensures
        c.rs is Some,
{
    reveal(conn_rec);
}

/// Every path of `q`'s connection has had its recovery slot begun.
spec fn slots_begun(q: SpecQuicServer) -> bool {
    forall|p: PathId| #[trigger] q.h3s.conn.paths.paths.has(p) ==> slot_begun(q.h3s.conn.ld, path_slot(p))
}

/// The connection that slot `c` got with its first datagram.
proof fn lemma_begun_born(q: SpecQuicServer, d: Seq<u8>, now: u64, r: SpecRand, tp: quic::tp::TransportParams, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, 0, now, r, tp, Some(q), ev),
        q.h3s.conn.v_phase_spec() is Open,
    ensures
        slots_begun(q),
{
    lemma_went_accept(d, 0, now, r, tp, q, ev);
    lemma_qsg_paths(q, q, 0);
    lemma_conn_paths(q.v_conn_spec());
    assert forall|p: PathId| #[trigger] q.h3s.conn.paths.paths.has(p) implies slot_begun(q.h3s.conn.ld, path_slot(p)) by {
        assert(conn_paths(q.v_conn_spec()).contains(p));
        assert(p == 0);
        assert(path_slot(0) == 0);
        assert(q.h3s.conn.ld.first == 0) by {
            reveal(homed);
        }
    }
}

/// At view `k`, every path of the open slot `c`'s connection has had its recovery slot begun.
#[verifier::spinoff_prover]
proof fn lemma_begun_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        slots_begun(run[k].slots[c].q),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        assert(led_of(run, units, k).0.who =~= Map::<ConnId, int>::empty());
    } else {
        let (w, w2) = (led_of(run, units, k - 1).0, led_of(run, units, k).0);
        let (old, u, new) = (run[k - 1], units[k - 1], run[k]);
        lemma_unit_at(h, cfg, run, units, k - 1);
        assert(run_ok(h, cfg, run, units)) by {
            reveal(server_ok_run);
        }
        assert(unit_ok(run[k - 1], u, run[k - 1 + 1]));
        lemma_slots_on_paths(h, cfg, run, units, k - 1);
        assert(new.slots.contains_key(c) && (w.who.contains_key(c) <==> old.slots.contains_key(c))) by {
            reveal(unit_at);
            assert(new.slots.dom().contains(c) <==> w2.who.dom().contains(c));
            assert(old.slots.dom().contains(c) <==> w.who.dom().contains(c));
        }
        lemma_gained(old, u, new, c);
        let q = new.slots[c].q;
        if !old.slots.contains_key(c) {
            let (d, now, r, tp, ev) = choose|d: Seq<u8>, now: u64, r: SpecRand, tp: quic::tp::TransportParams, ev: Seq<AppEvent>|
                #[trigger] accepted_ok(d, 0, now, r, tp, Some(new.slots[c].q), ev);
            lemma_begun_born(q, d, now, r, tp, ev);
        } else {
            lemma_unit_before(h, old, u, new, w, w2, c);
            lemma_begun_upto(h, cfg, run, units, k - 1, c);
            let p0 = old.slots[c].q;
            assert(p0.h3s.conn.rs is Some) by {
                reveal(unit_at);
                assert(old.slots.dom().contains(c));
                lemma_told_last(h, old, w, c);
                lemma_rec_some(old.hist, w.ls[w.who[c]].acts, p0.h3s.conn, old.slots[c].addrs, old.last_now);
            }
            assert forall|p: PathId| #[trigger] q.h3s.conn.paths.paths.has(p) implies slot_begun(q.h3s.conn.ld, path_slot(p)) by {
                lemma_conn_paths(q.v_conn_spec());
                lemma_conn_paths(p0.v_conn_spec());
                assert(conn_paths(q.v_conn_spec()).contains(p));
                if p0.h3s.conn.paths.paths.has(p) {
                    lemma_begun_grew(p0.h3s.conn.ld, q.h3s.conn.ld, path_slot(p));
                } else {
                    assert(!conn_paths(p0.v_conn_spec()).contains(p));
                    let (d, path, now, r, ev) = choose|d: Seq<u8>, path: PathId, now: u64, r: SpecRand, ev: Seq<AppEvent>|
                        conn_paths_within(p0.v_conn_spec(), q.v_conn_spec(), path) && #[trigger] receive_step(p0, d, path, now, r, q, ev);
                    assert(q.v_conn_spec().paths.paths.has(p));
                    assert(p == path);
                    lemma_begun_receive(p0, d, path, now, r, q, ev);
                }
            }
        }
    }
}

/// Some packet numbered `pn` of `k` was sent on path `q`. (There is one such packet at most.)
spec fn on_q(r: LdRun, q: PathId, k: PacketKind, pn: u64) -> bool {
    exists|y: int| 0 <= y < sents(r.steps).len() && (#[trigger] sents(r.steps)[y]).0 == k && sents(r.steps)[y].1.pn == pn && sents(r.steps)[y].1.path == q
}

proof fn lemma_on_q(r: LdRun, q: PathId, y: int)
    requires
        ld_ok(r),
        0 <= y < sents(r.steps).len(),
    ensures
        on_q(r, q, sents(r.steps)[y].0, sents(r.steps)[y].1.pn) == (sents(r.steps)[y].1.path == q),
{
    let (k, p) = sents(r.steps)[y];
    if on_q(r, q, k, p.pn) {
        let z = choose|z: int| 0 <= z < sents(r.steps).len() && (#[trigger] sents(r.steps)[z]).0 == k && sents(r.steps)[z].1.pn == p.pn
            && sents(r.steps)[z].1.path == q;
        if z != y {
            lemma_sent_apart(r, z, y);
        }
    }
}

/// The address of the path of the `y`th packet sent is where that packet went, and no other path's.
proof fn lemma_path_to(r: LdRun, fs: Seq<Flown>, m: Map<PathId, Addr>, q: PathId, y: int)
    requires
        tied(sents(r.steps), fs, m),
        addrs_apart(m),
        m.contains_key(q),
        0 <= y < sents(r.steps).len(),
    ensures
        (sents(r.steps)[y].1.path == q) == (fs[y].to == m[q]),
        sents(r.steps)[y].0 == fs[y].p.kind,
        sents(r.steps)[y].1.pn == fs[y].p.pn,
        sents(r.steps)[y].1.size == quic::datagram::out_packet_len(fs[y].p),
{
    reveal(tied);
    assert(recorded(sents(r.steps)[y], fs[y], m));
    let p = choose|p: PathId| #[trigger] m.contains_key(p) && m[p] == fs[y].to && carries(sents(r.steps)[y], fs[y].p, path_slot(p), fs[y].t);
    vstd::arithmetic::div_mod::lemma_small_mod(p as nat, quic::path::MAX_PATHS as nat);
    assert(path_slot(p) == p);
}

/// The loads of the spaces on path `q` are the bytes of what is aboard there.
proof fn lemma_loads_on(r: LdRun, s: LdState, fs: Seq<Flown>, m: Map<PathId, Addr>, q: PathId, p: spec_fn(PacketKind, u64) -> bool, n: int)
    requires
        ld_ok(r),
        tied(sents(r.steps), fs, m),
        addrs_apart(m),
        m.contains_key(q),
        n <= fs.len(),
        forall|k: PacketKind, pn: u64| #[trigger] p(k, pn) == (aboard(s, k, pn) && on_q(r, q, k, pn)),
    ensures
        load_on(r, s, PacketKind::Initial, q, n) + load_on(r, s, PacketKind::Handshake, q, n) + load_on(r, s, PacketKind::OneRtt, q, n)
            == flown_bytes(fs, p, n),
    decreases n,
{
    if n > 0 {
        lemma_loads_on(r, s, fs, m, q, p, n - 1);
        assert(sents(r.steps).len() == fs.len()) by {
            reveal(tied);
        }
        lemma_path_to(r, fs, m, q, n - 1);
        lemma_on_q(r, q, n - 1);
        assert(p(fs[n - 1].p.kind, fs[n - 1].p.pn) == (aboard(s, fs[n - 1].p.kind, fs[n - 1].p.pn) && on_q(r, q, fs[n - 1].p.kind, fs[n - 1].p.pn)));
        match fs[n - 1].p.kind {
            PacketKind::Initial => {},
            PacketKind::Handshake => {},
            PacketKind::OneRtt => {},
        }
    }
}

/// The model's sum of the packets to `x`.
proof fn lemma_sum_to(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, xs: Seq<Pkt>, x: Addr, p: spec_fn(PacketKind, u64) -> bool)
    requires
        forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).counts ==> (xs[i].to == x && flies(h, cfg, l, a, xs[i])) == p(xs[i].k, xs[i].pn),
    ensures
        sum_flight(h, cfg, l, a, xs, x) == pkt_bytes(xs, p),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let ys = xs.drop_last();
        assert forall|i: int| 0 <= i < ys.len() && (#[trigger] ys[i]).counts implies (ys[i].to == x && flies(h, cfg, l, a, ys[i])) == p(ys[i].k, ys[i].pn) by {
            assert(ys[i] == xs[i]);
        }
        lemma_sum_to(h, cfg, l, a, ys, x, p);
        assert(xs[xs.len() - 1] == xs.last());
    }
}

/// Where recovery's history agrees with the acts, path `q`'s bytes in flight are theirs to its address.
#[verifier::spinoff_prover]
pub proof fn lemma_load_to(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, q: PathId)
    requires
        ld_ok(r),
        tied(sents(r.steps), flights(h, a), m),
        agrees(a, r, r.steps.len() as int),
        addrs_apart(m),
        no_drop(a),
        forall|k: PacketKind| #[trigger] discarded(h, cfg, l, a, k) == given_up(r.now_state(), k),
        m.contains_key(q),
        r.now_state().v.cc.contains_key(q),
    ensures
        flight_bytes(h, cfg, l, a, m[q]) == r.now_state().v.cc[q].bytes_in_flight,
{
    hide(discarded);
    let i = r.steps.len() as int;
    let (s, fs, n) = (r.at(i), flights(h, a), sents(r.steps).len() as int);
    let p = |k: PacketKind, pn: u64| aboard(s, k, pn) && on_q(r, q, k, pn);
    assert(r.steps.take(i) =~= r.steps);
    assert(n == fs.len()) by {
        reveal(tied);
    }
    lemma_load_on(r, i, q);
    lemma_loads_on(r, s, fs, m, q, p, n);
    quic::api_spec::ld_rtt::lemma_sents_eliciting(r, i);
    assert forall|j: int| 0 <= j < fs.len() implies elic((#[trigger] fs[j]).p) by {
        reveal(tied);
        assert(recorded(sents(r.steps)[j], fs[j], m));
        assert(sents(r.steps)[j].1.ack_eliciting);
    }
    lemma_acts_bytes(h, a, p);
    let xs = pkts(h, a);
    assert forall|j: int| 0 <= j < xs.len() && (#[trigger] xs[j]).counts implies (xs[j].to == m[q] && flies(h, cfg, l, a, xs[j])) == p(xs[j].k, xs[j].pn) by {
        let f = lemma_pkt_flown(h, a, j);
        lemma_path_to(r, fs, m, q, f);
        lemma_on_q(r, q, f);
        assert(sent_in(r, i, xs[j].k, xs[j].pn)) by {
            assert(sents(r.steps.take(i))[f].0 == xs[j].k);
        }
        assert(!before_drop(h, a, xs[j]));
        assert(discarded(h, cfg, l, a, xs[j].k) == given_up(s, xs[j].k));
        lemma_flies(h, cfg, l, a, r, i, xs[j]);
    }
    lemma_sum_to(h, cfg, l, a, xs, m[q], p);
}

/// Acts that are not recovery's forget no path, so none do with recovery's.
pub proof fn lemma_no_drop(a: Seq<Act>, b: Seq<Act>)
    requires
        strip(a) == strip(b),
        no_drop(b),
    ensures
        no_drop(a),
{
    assert forall|i: int| 0 <= i < a.len() implies !((#[trigger] a[i]) is Dropped) by {
        if a[i] is Dropped {
            lemma_stripped(a, i);
            let j = choose|j: int| 0 <= j < strip(b).len() && #[trigger] strip(b)[j] == a[i];
            lemma_unstripped(b, j);
        }
    }
}

proof fn lemma_stripped(a: Seq<Act>, i: int)
    requires
        0 <= i < a.len(),
        a[i] is Dropped,
    ensures
        exists|j: int| 0 <= j < strip(a).len() && #[trigger] strip(a)[j] == a[i],
    decreases a.len(),
{
    if i == a.len() - 1 {
        assert(strip(a)[strip(a).len() - 1] == a[i]);
    } else {
        let b = a.drop_last();
        assert(b[i] == a[i]);
        lemma_stripped(b, i);
        let j = choose|j: int| 0 <= j < strip(b).len() && #[trigger] strip(b)[j] == a[i];
        assert(strip(a)[j] == a[i]);
    }
}

proof fn lemma_unstripped(b: Seq<Act>, j: int)
    requires
        no_drop(b),
        0 <= j < strip(b).len(),
    ensures
        !(strip(b)[j] is Dropped),
    decreases b.len(),
{
    let c = b.drop_last();
    assert(no_drop(c)) by {
        assert forall|i: int| 0 <= i < c.len() implies !((#[trigger] c[i]) is Dropped) by {
            assert(c[i] == b[i]);
        }
    }
    assert(!(b[b.len() - 1] is Dropped));
    if j < strip(c).len() {
        lemma_unstripped(c, j);
        assert(strip(b)[j] == strip(c)[j]);
    }
}

/// At view `k`: recovery keeps each path of the open slot `c`'s table, and it has in flight what the whole acts of its life have to its
/// address (no overflow premise: an abandoned challenge changes no packet's flight).
#[verifier::spinoff_prover]
pub proof fn lemma_paths_load(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            let (a, v, m) = (whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn.ld.now_state().v, run[k].slots[c].addrs);
            forall|q: PathId| #[trigger] m.contains_key(q) ==> v.rtt.contains_key(path_slot(q)) && v.cc.contains_key(path_slot(q))
                && flight_bytes(h, cfg, ls[j], a, m[q]) == v.cc[path_slot(q)].bytes_in_flight
        }),
        forall|q: PathId| #[trigger] run[k].slots[c].addrs.contains_key(q) ==> run[k].slots[c].q.h3s.conn.ld.now_state().v.rtt.contains_key(path_slot(q))
            && run[k].slots[c].q.h3s.conn.ld.now_state().v.cc.contains_key(path_slot(q)),
{
    hide(server_ok_run);
    let (w, fs) = (led_of(run, units, k).0, whole_of(run, units, k));
    if k == 0 {
        assert(led_of(run, units, k).0.who =~= Map::<ConnId, int>::empty());
    }
    let j = w.who[c];
    let s = run[k];
    let (r, m) = (s.slots[c].q.h3s.conn.ld, s.slots[c].addrs);
    lemma_home_tally(h, cfg, ls, run, units, k, c);
    lemma_unit_at(h, cfg, run, units, k - 1);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    assert(world_ok(s, w) && recs_told(s, w) && s.hist.is_prefix_of(h)) by {
        reveal(unit_at);
    }
    lemma_told_last(h, s, w, c);
    assert(0 <= j < w.ls.len() && fs.len() == w.ls.len() && strip(fs[j]) == strip(w.ls[j].acts)) by {
        reveal(wholes);
    }
    let a = fs[j];
    lemma_whole_flights(h, w.ls, fs, j);
    lemma_judged_upto(h, cfg, run, units, k);
    assert(agrees(a, r, r.steps.len() as int)) by {
        reveal(judged_at);
    }
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_slots_on_paths(h, cfg, run, units, k);
    assert(s.slots.dom().contains(c));
    assert(addrs_apart(m)) by {
        reveal(slots_on_paths);
    }
    lemma_amps_upto(h, cfg, run, units, k);
    assert(slot_amp(h, s, w, c)) by {
        reveal(amps_told);
    }
    assert(no_drop(w.ls[j].acts)) by {
        reveal(amp_told);
    }
    lemma_no_drop(a, w.ls[j].acts);
    lemma_begun_upto(h, cfg, run, units, k, c);
    assert(slot_on_paths(s.slots[c])) by {
        reveal(slots_on_paths);
    }
    lemma_conn_paths(s.slots[c].q.v_conn_spec());
    assert forall|q: PathId| #[trigger] m.contains_key(q) implies r.now_state().v.rtt.contains_key(path_slot(q)) && r.now_state().v.cc.contains_key(
        path_slot(q)) && flight_bytes(h, cfg, ls[j], a, m[q]) == r.now_state().v.cc[path_slot(q)].bytes_in_flight by {
        assert(m.dom().contains(q));
        assert(conn_paths(s.slots[c].q.v_conn_spec()).contains(q));
        lemma_begun_keys(r, path_slot(q));
        vstd::arithmetic::div_mod::lemma_small_mod(q as nat, quic::path::MAX_PATHS as nat);
        assert(path_slot(q) == q);
        lemma_load_to(h, cfg, ls[j], a, r, m, q);
    }
}

} // verus!

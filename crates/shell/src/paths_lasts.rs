//! Every persistent congestion that the acts count of a connection with several paths was shown when it was counted, at every view of every
//! run (`paths_run::lasting_views`; RFC 9002 §7.6; row mm-rec-paths, docs/areas/cl-recpaths.md): `paths_lasting`'s step, along the woven
//! acts of each unit.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::home_ack::{apart_all, lemma_flown_pkt};
use crate::home_lasting::{all_lasting, all_said, counts, even_act, known, placed, shown_by, tallied, lemma_counted_anew, lemma_known_more, lemma_lasting_more, lemma_linked_more,
    lemma_linked_none, lemma_linked_step, lemma_rec_even, level, linked};
use crate::judged_run::{lemma_far, lemma_flights_cat, lemma_flights_marks, lemma_flights_put, lemma_judged_weave, lemma_pkts_cat, starts_at};
use crate::master::*;
use crate::paths_carry::{lemma_ledger_at, lemma_turned_old, lemma_turned_paths, lemma_turned_pkts, shut};
use crate::pathed::{lemma_turned_decided, lemma_turned_last, turned};
use crate::paths_calm::{batch_known, lemma_own_slot, lemma_paths_calm_range};
use crate::paths_counted::lemma_apart_prefix;
use crate::paths_lasting::{lemma_tab_step_lasting, tagged, vouched};
use crate::paths_quiet::{epochs_kept, from_old, lemma_since_step, mild, same_sent, since};
use crate::paths_run::{lasting_views, lemma_batch_known, lemma_rtt_cong, lemma_tps_upto, lemma_was_open, open_led, rtt_told};
use crate::paths_all::{dg_held, lemma_apart_at_view, lemma_carried_upto, lemma_held_upto, open_carried};
use crate::paths_carry::carried;
use crate::paths_q::{of_queue, queue_ok};
use crate::paths_q_quiet::queue_at;
use crate::paths_fated::{of_tab, rec_at};
use crate::paths_packet::{ledger, space_tab, view_all};
use crate::home_lasting::{lasting_slot, lemma_good_ordered, lemma_linked_on, lemma_log_good, log_good};
use quictls::api_spec::qs_floor::named_got;
use quictls::api_spec::qs_ran::log_ran;
use crate::fits_run::{lemma_open_any, roaded};
use crate::judged_run::{lemma_unit_at, unit_at};
use crate::pathed::{last_opened, lemma_last_opened, on_road, pathed};
use crate::home_unit::{hears, lemma_pumped_is, lemma_unit_quiet};
use crate::home_rtt::{lemma_accept_says, lemma_next_pathed, lemma_unit_new, tps_as};
use crate::home_lasting::{lemma_born_floors, lemma_born_len, unpumped_from};
use crate::judged_run::{lemma_judged_upto, lemma_open_starts};
use crate::woven::lemma_wholes_upto;
use crate::judged_run::lemma_unit_before;
use crate::home_lasting::{lemma_calm_floors, lemma_heard_floors, lemma_named_kept};
use crate::lives::*;
use crate::decided::{all_judged, lemma_flights_rec};
use crate::pathed::road;
use quic::api_spec::conn_api::SpecRecBatch;
use quictls::api_spec::qs_ran::ack_tp_in;
use crate::exact::{acts_next, led_next, led_of};
use crate::home_unit::acts_as;
use crate::wrote::Led;
use quic::h3s_event::AppEvent;
use quictls::api_spec::qs_step::receive_step;
use quictls::api_spec::qs_held::log_ext;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::glue::TlsCall;
#[cfg(verus_keep_ghost)]
use quictls::qsg::went::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{clamped, lemma_grew_trans};
use crate::recs::{flights, recorded, tied, Flown};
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
use quic::api_spec::ld_anew::drawn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_order::lemma_ripe;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_persist::ordered;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, sents};
use quic::api_spec::conn_api::{SpecPathCc, SpecPathRtt, SpecRecord};
use quic::api::recovery::sp;
use quic::api_spec::ld_fold::waiting;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::live;
use quic::route::ConnId;
use quic::api_spec::conn_api::SpecRecovery;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_batches::lemma_batch_sent;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_last::lemma_gone_empty;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::calm;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_late::{lossless, mads_by};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_floor::lemma_floors_on;
use quic::api_spec::ld_fold::detects;
use quic::payload::PacketKind;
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
    &&& sents(r.steps.take(o)).len() == flights(h, b).len()
    &&& forall|q: PathId| #[trigger] m0.contains_key(q) ==> m.contains_key(q) && m[q] == m0[q]
    &&& rtt_told(h, cfg, l, b, e.now_state(), m0)
    &&& their_mad(tls(h, cfg, l, b).1) == mad
    &&& floors(e) && ordered(e.now_state())
    &&& tags_at(h, b, r, e.now_state().v.cc, e.now_state())
    &&& forall|v: int| o <= v < p ==> {
        &&& !((#[trigger] r.steps[v]).act is Named) && !(r.steps[v].act is Acked) && !(r.steps[v].act is Sample) && !(r.steps[v].act is Reset)
        &&& r.steps[v].act matches LdAct::Pump { mad: x, .. } ==> x == mad
    }
    &&& forall|v: int| o <= v < p ==> batch_known(#[trigger] r.at(v).v, m0)
    &&& forall|v: int| o <= v <= p ==> #[trigger] since(r, o, v)
    &&& forall|n: int| 0 <= n < sents(r.steps).len() ==> m0.contains_key((#[trigger] sents(r.steps)[n]).1.path)
}

/// Each record of state `s` that waits for the controller, its keys kept, is tagged right.
pub open spec fn queued_tags(h: Seq<Ev>, b: Seq<Act>, r: LdRun, cc: Map<PathId, SpecPathCc>, s: LdState) -> bool {
    forall|n: int| 0 <= n < s.v.backlog.len() && (#[trigger] s.v.backlog[n]).gen == s.v.space_gen[s.v.backlog[n].space as int] ==> tagged(h, b, r, cc,
        s.v.backlog[n])
}

/// ... and each in flight.
pub open spec fn flight_tags(h: Seq<Ev>, b: Seq<Act>, r: LdRun, cc: Map<PathId, SpecPathCc>, s: LdState) -> bool {
    forall|k: PacketKind, y: int| 0 <= y < s.fl[sp(k)].len() ==> vouched(h, b, r, cc, k, #[trigger] s.fl[sp(k)][y])
}

/// Both.
#[verifier::opaque]
pub open spec fn tags_at(h: Seq<Ev>, b: Seq<Act>, r: LdRun, cc: Map<PathId, SpecPathCc>, s: LdState) -> bool {
    flight_tags(h, b, r, cc, s) && queued_tags(h, b, r, cc, s)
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
    assert(tagged(h, a1, r, t.cc, x)) by {
        lemma_walk_tagged(h, cfg, l, e, r, m, m0, b, big, p, mad, tail, i);
    }
    assert forall|q: PathId| #[trigger] persists_on(t, x, mad, q) && m.contains_key(q) implies level(h, cfg, l, a1, m[q], t.rtt[q], mad) by {
        lemma_walk_level(h, cfg, l, e, r, m, m0, b, big, p, mad, a, i, c, q);
    }
}

/// Two flights of acts that begin `big` with one kind and number are one.
#[verifier::spinoff_prover]
proof fn lemma_one_flight(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, big: Seq<Act>, x: int, n: int)
    requires
        ld_ok(r),
        tied(sents(r.steps), flights(h, big), m),
        apart_all(pkts(h, big)),
        0 <= x < sents(r.steps).len() && 0 <= n < sents(r.steps).len(),
        sents(r.steps)[x].0 == sents(r.steps)[n].0 && sents(r.steps)[x].1.pn == sents(r.steps)[n].1.pn,
    ensures
        x == n,
{
    if x != n {
        let (i, j) = if x < n { (x, n) } else { (n, x) };
        assert(flights(h, big).len() == sents(r.steps).len() && recorded(sents(r.steps)[i], flights(h, big)[i], m) && recorded(sents(r.steps)[j],
            flights(h, big)[j], m)) by {
            reveal(tied);
        }
        assert(big.take(big.len() as int) =~= big);
        lemma_elic(h, r, m, big, big);
        let (u, w) = crate::home_lasting::lemma_flown_two(h, big, i, j);
        crate::home_lasting::lemma_apart_at(pkts(h, big), u, w);
    }
}

/// A record in flight after calm steps is tagged: it was in flight at the view, or left since and no packet of `b` is it.
#[verifier::spinoff_prover]
proof fn lemma_walk_flight(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, r: LdRun, m: Map<PathId, Addr>, m0: Map<PathId, Addr>, b: Seq<Act>,
    big: Seq<Act>, p: int, mad: u64, j: int)
    requires
        grounds(h, cfg, l, e, r, m, m0, b, big, p, mad),
        e.steps.len() <= j <= p,
    ensures
        flight_tags(h, b, r, e.now_state().v.cc, r.at(j)),
{
    let o = e.steps.len() as int;
    let cc = e.now_state().v.cc;
    assert(ld_ok(r) && r.at(o) == e.now_state() && r.grew(e) && j <= r.steps.len() && b.is_prefix_of(big) && tied(sents(r.steps), flights(h, big), m)
        && apart_all(pkts(h, big)) && flight_tags(h, b, r, cc, e.now_state()) && since(r, o, j)) by {
        reveal(grounds);
        reveal(tags_at);
    }
    assert(sents(r.steps.take(o)).len() == flights(h, b).len()) by {
        reveal(grounds);
        reveal(tags_at);
    }
    assert forall|k: PacketKind, y: int| 0 <= y < r.at(j).fl[sp(k)].len() implies vouched(h, b, r, cc, k, #[trigger] r.at(j).fl[sp(k)][y]) by {
        let z = r.at(j).fl[sp(k)][y];
        assert(from_old(r, o, j, k, z)) by {
            reveal(since);
        }
        if exists|x: int| 0 <= x < r.at(o).fl[sp(k)].len() && same_sent(#[trigger] r.at(o).fl[sp(k)][x], z) {
            let x = choose|x: int| 0 <= x < r.at(o).fl[sp(k)].len() && same_sent(#[trigger] r.at(o).fl[sp(k)][x], z);
            assert(vouched(h, b, r, cc, k, r.at(o).fl[sp(k)][x]));
            lemma_vouched_same(h, b, r, cc, k, r.at(o).fl[sp(k)][x], z);
        } else {
            let n = choose|n: int| sents(r.steps.take(o)).len() <= n < sents(r.steps.take(j)).len() && (#[trigger] sents(r.steps.take(j))[n]).0 == k
                && same_sent(sents(r.steps.take(j))[n].1, z) && r.at(j).v.cc.contains_key(z.path) && z.epoch == r.at(j).v.cc[z.path].epoch && z.time
                <= r.at(j).clock;
            lemma_sents_grow(r.steps, j, r.steps.len() as int);
            assert(r.steps.take(r.steps.len() as int) =~= r.steps);
            assert(sents(r.steps.take(j))[n] == sents(r.steps)[n]);
            assert(cc.contains_key(z.path) && z.epoch == cc[z.path].epoch) by {
                reveal(grounds);
        reveal(tags_at);
                reveal(rtt_told);
                reveal(since);
                assert(m0.contains_key(sents(r.steps)[n].1.path));
                assert(z.path < 16u64 ==> z.path % 16u64 == z.path) by {
                    assert(forall|w: u64| w < 16u64 ==> #[trigger] (w % 16u64) == w);
                }
                reveal(addrs_apart);
            }
            assert forall|x: int, i: int| #[trigger] placed(h, b, x, i) && x < sents(r.steps).len() && sents(r.steps)[x].0 == k && sents(r.steps)[x].1.pn
                == z.pn implies false by {
                lemma_one_flight(h, r, m, big, x, n);
            }
        }
    }
}

proof fn lemma_vouched_same(h: Seq<Ev>, a: Seq<Act>, r: LdRun, cc: Map<PathId, SpecPathCc>, k: PacketKind, y: SpecRecord, z: SpecRecord)
    requires
        vouched(h, a, r, cc, k, y),
        same_sent(y, z),
    ensures
        vouched(h, a, r, cc, k, z),
{
}

/// A record that waits for the controller after calm steps, its keys kept, is tagged.
#[verifier::spinoff_prover]
proof fn lemma_walk_queued(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, r: LdRun, m: Map<PathId, Addr>, m0: Map<PathId, Addr>, b: Seq<Act>,
    big: Seq<Act>, p: int, mad: u64, j: int)
    requires
        grounds(h, cfg, l, e, r, m, m0, b, big, p, mad),
        e.steps.len() <= j <= p,
    ensures
        queued_tags(h, b, r, e.now_state().v.cc, r.at(j)),
    decreases j,
{
    let o = e.steps.len() as int;
    let cc = e.now_state().v.cc;
    assert(ld_ok(r) && r.at(o) == e.now_state() && j <= r.steps.len() && queued_tags(h, b, r, cc, e.now_state())) by {
        reveal(grounds);
        reveal(tags_at);
    }
    if j > o {
        let i = j - 1;
        lemma_walk_queued(h, cfg, l, e, r, m, m0, b, big, p, mad, i);
        lemma_walk_flight(h, cfg, l, e, r, m, m0, b, big, p, mad, i);
        lemma_queued_step(h, b, r, cc, i);
    }
}

/// A step keeps the queue tagged, its flight being so.
#[verifier::spinoff_prover]
proof fn lemma_queued_step(h: Seq<Ev>, b: Seq<Act>, r: LdRun, cc: Map<PathId, SpecPathCc>, i: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        flight_tags(h, b, r, cc, r.at(i)),
        queued_tags(h, b, r, cc, r.at(i)),
    ensures
        queued_tags(h, b, r, cc, r.at(i + 1)),
{
    let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
    quic::api_spec::ld_after::lemma_step_at(r, i);
    assert(r.steps[i].to == t);
    quic::api_spec::ld_anew::lemma_queue_moves(s, act, t);
    quic::api_spec::ld_fate::lemma_fit(r, i);
    quic::api_spec::ld_after::lemma_three(r, i);
    let (x, y) = (s.v.backlog, t.v.backlog);
    assert forall|n: int| 0 <= n < y.len() && (#[trigger] y[n]).gen == t.v.space_gen[y[n].space as int] implies tagged(h, b, r, cc, y[n]) by {
        quic::api_spec::ld_fate::lemma_gens(s, act, t, n);
        if y.len() > x.len() && n == x.len() {
            assert forall|z: int| 0 <= z < y[n].records.len() implies vouched(h, b, r, cc, space_kind(y[n].space), #[trigger] y[n].records[z]) by {
                assert(detects(s, act)[z].r == y[n].records[z]);
                lemma_detected_tagged(h, b, r, cc, s, act, t, z);
            }
        } else {
            let n0 = if y.len() < x.len() { n + 1 } else { n };
            assert(0 <= n0 < x.len() && y[n].records == x[n0].records && y[n].space == x[n0].space && y[n].gen == x[n0].gen);
            assert(tagged(h, b, r, cc, x[n0]));
        }
    }
}

/// What a step detects is of the flight before it.
#[verifier::spinoff_prover]
proof fn lemma_detected_tagged(h: Seq<Ev>, b: Seq<Act>, r: LdRun, cc: Map<PathId, SpecPathCc>, s: LdState, act: LdAct, t: LdState, z: int)
    requires
        flight_tags(h, b, r, cc, s),
        quic::api_spec::ld_run::ld_step(s, act, t),
        0 <= z < detects(s, act).len(),
        s.fl.len() == 3,
    ensures
        vouched(h, b, r, cc, space_kind(detects(s, act)[z].space), detects(s, act)[z].r),
{
    match act {
        LdAct::Acked { k, i, j, .. } => {
            assert(0 <= i <= j <= s.fl[sp(k)].len() && sp(k) == detects(s, act)[z].space);
            assert(detects(s, act)[z].r == s.fl[sp(k)][i + z]);
            assert(space_kind(sp(k) as nat) == k);
        },
        LdAct::Lost { k, n, .. } => {
            assert(0 <= n <= s.fl[sp(k)].len() && sp(k) == detects(s, act)[z].space);
            assert(detects(s, act)[z].r == s.fl[sp(k)][z]);
            assert(space_kind(sp(k) as nat) == k);
        },
        LdAct::Evicted { k } => {
            assert(1 <= s.fl[sp(k)].len() && sp(k) == detects(s, act)[z].space);
            assert(detects(s, act)[z].r == s.fl[sp(k)][z]);
            assert(space_kind(sp(k) as nat) == k);
        },
        _ => {},
    }
}

/// Freshness is what it was at the view: a calm unit confirms nothing and starts no path again.
#[verifier::spinoff_prover]
proof fn lemma_walk_tagged(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, r: LdRun, m: Map<PathId, Addr>, m0: Map<PathId, Addr>, b: Seq<Act>,
    big: Seq<Act>, p: int, mad: u64, t: Seq<Act>, i: int)
    requires
        grounds(h, cfg, l, e, r, m, m0, b, big, p, mad),
        all_said(t),
        (b + t).is_prefix_of(big),
        e.steps.len() <= i < p,
        r.at(i).v.backlog.len() > 0,
        r.at(i).v.backlog[0].gen == r.at(i).v.space_gen[r.at(i).v.backlog[0].space as int],
    ensures
        tagged(h, b + t, r, r.at(i + 1).v.cc, r.at(i).v.backlog[0]),
{
    let o = e.steps.len() as int;
    let cc = e.now_state().v.cc;
    let c = r.at(i).v.backlog[0];
    lemma_walk_queued(h, cfg, l, e, r, m, m0, b, big, p, mad, i);
    assert(tagged(h, b, r, cc, c));
    assert(ld_ok(r) && r.at(o) == e.now_state() && tied(sents(r.steps), flights(h, big), m) && apart_all(pkts(h, big)) && since(r, o, i + 1)) by {
        reveal(grounds);
    }
    lemma_begins(h, b + t, big);
    assert(epochs_kept(r.at(o), r.at(i + 1))) by {
        reveal(since);
    }
    let cc1 = r.at(i + 1).v.cc;
    assert forall|n: int| 0 <= n < c.records.len() implies vouched(h, b + t, r, cc1, space_kind(c.space), #[trigger] c.records[n]) by {
        let y = c.records[n];
        assert(vouched(h, b, r, cc, space_kind(c.space), y));
        lemma_vouched_grown(h, b, t, r, m, big, cc, space_kind(c.space), y);
        assert forall|x: int, j: int| #[trigger] placed(h, b + t, x, j) && x < sents(r.steps).len() && sents(r.steps)[x].0 == space_kind(c.space)
            && sents(r.steps)[x].1.pn == y.pn && sents(r.steps)[x].1.path == y.path && sents(r.steps)[x].1.epoch == y.epoch && too_old(h, b + t,
            pkts(h, b + t)[j]) implies cc1.contains_key(y.path) && y.epoch < cc1[y.path].epoch by {
            assert(cc.contains_key(y.path) && y.epoch < cc[y.path].epoch);
        }
    }
}

/// Acts that open and forget nothing, after `b`, keep what is vouched in `b` vouched.
#[verifier::spinoff_prover]
pub proof fn lemma_vouched_grown(h: Seq<Ev>, b: Seq<Act>, t: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, big: Seq<Act>, cc: Map<PathId, SpecPathCc>,
    k: PacketKind, y: SpecRecord)
    requires
        ld_ok(r),
        all_said(t),
        (b + t).is_prefix_of(big),
        tied(sents(r.steps), flights(h, big), m),
        apart_all(pkts(h, b + t)),
        vouched(h, b, r, cc, k, y),
    ensures
        vouched(h, b + t, r, cc, k, y),
{
    let a = b + t;
    assert forall|x: int, i: int| #[trigger] placed(h, a, x, i) && x < sents(r.steps).len() && sents(r.steps)[x].0 == k && sents(r.steps)[x].1.pn == y.pn
        && sents(r.steps)[x].1.path == y.path && sents(r.steps)[x].1.epoch == y.epoch && too_old(h, a, pkts(h, a)[i]) implies cc.contains_key(y.path)
        && y.epoch < cc[y.path].epoch by {
        lemma_old_placed(h, b, t, r, m, big, x, i);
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

// =====================================================================================================================
// The act that says where the connection is
// =====================================================================================================================

/// The beginnings of `turned`.
proof fn lemma_turned_take(a: Seq<Act>, i: int, to: Addr, n: int)
    requires
        0 <= i <= a.len(),
        0 <= n <= a.len() + 1,
    ensures
        n <= i ==> turned(a, i, to).take(n) == a.take(n),
        i < n ==> turned(a, i, to).take(n) == turned(a.take(n - 1), i, to),
        n < i ==> turned(a, i, to)[n] == a[n],
        n == i ==> turned(a, i, to)[n] == (Act::Path { to }),
        i < n <= a.len() ==> turned(a, i, to)[n] == a[n - 1],
{
    let b = turned(a, i, to);
    if n <= i {
        assert(b.take(n) =~= a.take(n));
    } else {
        assert(b.take(n) =~= turned(a.take(n - 1), i, to));
    }
}

/// The act opens, forgets and declares nothing.
proof fn lemma_turned_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, to: Addr)
    requires
        0 <= i <= a.len(),
    ensures
        tls(h, cfg, l, turned(a, i, to)) == tls(h, cfg, l, a),
        forall|k: PacketKind, pn: u64| #[trigger] is_lost(turned(a, i, to), k, pn) == is_lost(a, k, pn),
        forall|k: PacketKind, pn: u64| #[trigger] est_of(turned(a, i, to), k, pn) == est_of(a, k, pn),
    decreases a.len(),
{
    lemma_turned_last(a, i, to);
    let y = Act::Path { to };
    let b = turned(a, i, to);
    if i == a.len() {
        assert(b =~= a.push(y));
        assert(b.drop_last() =~= a);
        assert forall|k: PacketKind, pn: u64| #[trigger] is_lost(b, k, pn) == is_lost(a, k, pn) by {
            lemma_lost_push(a, y, k, pn);
        }
        assert forall|k: PacketKind, pn: u64| #[trigger] est_of(b, k, pn) == est_of(a, k, pn) by {
            assert(b.last() == y);
        }
    } else {
        let (d, c, x) = (a.drop_last(), turned(a.drop_last(), i, to), a.last());
        lemma_turned_told(h, cfg, l, d, i, to);
        assert(b =~= c.push(x));
        assert(c.push(x).drop_last() =~= c);
        assert(d.push(x) =~= a);
        assert forall|k: PacketKind, pn: u64| #[trigger] is_lost(b, k, pn) == is_lost(a, k, pn) by {
            lemma_lost_push(c, x, k, pn);
            lemma_lost_push(d, x, k, pn);
        }
        assert forall|k: PacketKind, pn: u64| #[trigger] est_of(b, k, pn) == est_of(a, k, pn) by {
            assert(is_lost(c, k, pn) == is_lost(d, k, pn));
            assert(est_of(c, k, pn) == est_of(d, k, pn));
        }
    }
}

proof fn lemma_lost_push(a: Seq<Act>, y: Act, k: PacketKind, pn: u64)
    ensures
        is_lost(a.push(y), k, pn) == (is_lost(a, k, pn) || (y matches Act::Lost { k: k2, pn: n, .. } && k2 == k && n == pn)),
{
    let b = a.push(y);
    if is_lost(a, k, pn) {
        let n = choose|n: int| 0 <= n < a.len() && ((#[trigger] a[n]) matches Act::Lost { k: k2, pn: m, .. } && k2 == k && m == pn);
        assert(b[n] == a[n]);
    }
    if y matches Act::Lost { k: k2, pn: n, .. } && k2 == k && n == pn {
        assert(b[a.len() as int] == y);
    }
    if is_lost(b, k, pn) {
        let n = choose|n: int| 0 <= n < b.len() && ((#[trigger] b[n]) matches Act::Lost { k: k2, pn: m, .. } && k2 == k && m == pn);
        if n < a.len() {
            assert(b[n] == a[n]);
        }
    }
}

/// What lasts anew does so still.
#[verifier::spinoff_prover]
proof fn lemma_turned_lasts(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, to: Addr, x: Addr)
    requires
        0 < i <= a.len(),
        shut(a, i),
        lasts_anew(h, cfg, l, a, x),
    ensures
        lasts_anew(h, cfg, l, turned(a, i, to), x),
{
    hide(too_old);
    hide(rtt);
    let b = turned(a, i, to);
    reveal(lasts_anew);
    let (u, v) = choose|u: int, v: int| #[trigger] persistent_loss(h, cfg, l, a, x, u, v) && persist_new(h, a, x, u, v);
    lemma_turned_pkts(h, a, i, to);
    lemma_turned_paths(h, cfg, l, a, i, to, x);
    lemma_turned_told(h, cfg, l, a, i, to);
    lemma_turned_decided(h, a, i, to);
    let xs = pkts(h, a);
    lemma_turned_old(h, a, i, to, xs[u]);
    assert(persistent_loss(h, cfg, l, b, x, u, v)) by {
        assert forall|m: int| u <= m <= v implies !is_acked(b, (#[trigger] pkts(h, b)[m]).k, pkts(h, b)[m].pn) by {
            assert(!is_acked(a, xs[m].k, xs[m].pn));
        }
    }
    assert(persist_new(h, b, x, u, v)) by {
        assert forall|n: int| 0 <= n < b.len() && (#[trigger] b[n]) == (Act::Persist { to: x }) implies !(is_counted(b.take(n), xs[u].k, xs[u].pn)
            && is_counted(b.take(n), xs[v].k, xs[v].pn)) by {
            lemma_turned_take(a, i, to, n);
            if n < i {
                assert(a[n] == b[n]);
            } else {
                assert(n != i);
                assert(a[n - 1] == (Act::Persist { to: x }));
                lemma_turned_decided(h, a.take(n - 1), i, to);
            }
        }
    }
}

proof fn lemma_turned_all_lasting(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, to: Addr)
    requires
        0 < i <= a.len(),
        shut(a, i),
        all_lasting(h, cfg, l, a),
    ensures
        all_lasting(h, cfg, l, turned(a, i, to)),
{
    hide(lasts_anew);
    reveal(all_lasting);
    let b = turned(a, i, to);
    assert forall|n: int| 0 <= n < b.len() implies ((#[trigger] b[n]) matches Act::Persist { to: x } ==> lasts_anew(h, cfg, l, b.take(n), x)) by {
        lemma_turned_take(a, i, to, n);
        if let Act::Persist { to: x } = b[n] {
            if n < i {
                assert(a[n] == b[n]);
            } else {
                assert(n != i);
                let d = a.take(n - 1);
                assert(a[n - 1] == b[n]);
                assert(shut(d, i)) by {
                    assert forall|v: int| i <= v < d.len() implies !((#[trigger] d[v]) is Opened) by {
                        assert(d[v] == a[v]);
                    }
                }
                lemma_turned_lasts(h, cfg, l, d, i, to, x);
            }
        }
    }
}

/// The acts and the steps decide alike still.
#[verifier::spinoff_prover]
proof fn lemma_turned_linked(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, to: Addr, r: LdRun, j: int)
    requires
        0 < i <= a.len(),
        linked(a, r, j),
    ensures
        linked(turned(a, i, to), r, j),
{
    let b = turned(a, i, to);
    reveal(linked);
    reveal(known);
    reveal(tallied);
    lemma_turned_told(h, cfg, l, a, i, to);
    lemma_turned_decided(h, a, i, to);
    assert(known(b, r, j));
    assert(tallied(b, r, j)) by {
        assert forall|n: int| 0 <= n < b.len() && (#[trigger] b[n]) is Persist implies exists|v: int| v < j && #[trigger] shown_by(b, r, n, v) by {
            lemma_turned_take(a, i, to, n);
            let m = if n < i { n } else { n - 1 };
            assert(n != i);
            assert(a[m] == b[n]);
            let v = choose|v: int| v < j && #[trigger] shown_by(a, r, m, v);
            assert forall|k: PacketKind, pn: u64| #[trigger] is_counted(b.take(n), k, pn) implies drawn(r, v + 1, k, pn) by {
                if n >= i {
                    lemma_turned_decided(h, a.take(m), i, to);
                }
                assert(is_counted(a.take(m), k, pn));
            }
            assert(shown_by(b, r, n, v));
        }
    }
    assert(counts(b, r, j));
}

// =====================================================================================================================
// A connection's first unit: it hands the controller nothing
// =====================================================================================================================

/// Steps none of which pumps count no persistent congestion, joined to any acts.
#[verifier::spinoff_prover]
proof fn lemma_bare_range(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, i: int, j: int)
    requires
        ld_ok(r),
        unpumped(r, 0),
        0 <= i <= j <= r.steps.len(),
        linked(a, r, i),
        all_lasting(h, cfg, l, a),
    ensures
        linked(a + run_acts(r, m, i, j), r, j),
        all_lasting(h, cfg, l, a + run_acts(r, m, i, j)),
    decreases j - i,
{
    if i == j {
        assert(a + run_acts(r, m, i, j) =~= a);
    } else {
        let n = j - 1;
        lemma_bare_range(h, cfg, l, a, r, m, i, n);
        let c = a + run_acts(r, m, i, n);
        let ys = step_acts(r.at(n), r.steps[n].act, r.steps[n].to, m);
        assert(!(r.steps[n].act is Pump));
        assert forall|v: int| 0 <= v < ys.len() implies !((#[trigger] ys[v]) is Persist) by {}
        lemma_linked_step(c, r, n, m);
        lemma_lasting_more(h, cfg, l, c, ys);
        assert(a + run_acts(r, m, i, j) =~= c + ys);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_bare_join(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, i: int, j: int)
    requires
        ld_ok(r),
        unpumped(r, 0),
        0 <= i <= j <= r.steps.len(),
        linked(a, r, i),
        all_lasting(h, cfg, l, a),
        a.len() == 0 ==> n_sent(r, j) == 0,
    ensures
        linked(join(a, run_acts(r, m, i, j)), r, j),
        all_lasting(h, cfg, l, join(a, run_acts(r, m, i, j))),
{
    if a.len() == 0 {
        assert(a =~= Seq::<Act>::empty());
        lemma_linked_none(r, j);
    } else {
        lemma_bare_range(h, cfg, l, a, r, m, i, j);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_bare_weave(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, m: Map<PathId, Addr>, tx: bool, xs: Seq<Act>, n: int)
    requires
        starts_at(h, r, tx, 0, Seq::empty(), xs, m),
        ld_ok(r),
        unpumped(r, 0),
        0 <= n <= xs.len(),
    ensures
        linked(weave(r, m, tx, 0, Seq::empty(), xs, n), r, stop(r, tx, 0, xs, n)),
        all_lasting(h, cfg, l, weave(r, m, tx, 0, Seq::empty(), xs, n)),
    decreases n,
{
    hide(run_acts);
    hide(nth_mark);
    let e = Seq::<Act>::empty();
    let j = stop(r, tx, 0, xs, n);
    lemma_far(h, r, tx, 0, e, xs, m, n);
    lemma_judged_weave(h, r, m, tx, 0, e, xs, m, n);
    assert(flights(h, e).len() == 0);
    if n == 0 {
        assert(xs.take(0) =~= e);
        assert(n_sent(r, 0) == 0) by {
            assert(r.steps.take(0) =~= Seq::<quic::api_spec::ld_run::LdStep>::empty());
            reveal_with_fuel(sents, 1);
        }
        lemma_linked_none(r, 0);
        assert(all_lasting(h, cfg, l, e)) by {
            reveal(all_lasting);
        }
        lemma_bare_join(h, cfg, l, e, r, m, 0, j);
    } else {
        let (a, y) = (weave(r, m, tx, 0, e, xs, n - 1), xs[n - 1]);
        let i = stop(r, tx, 0, xs, n - 1);
        let d = put(a, y);
        lemma_bare_weave(h, cfg, l, r, m, tx, xs, n - 1);
        lemma_far(h, r, tx, 0, e, xs, m, n - 1);
        lemma_judged_weave(h, r, m, tx, 0, e, xs, m, n - 1);
        lemma_flights_marks(h, xs, n - 1);
        lemma_flights_put(h, a, y);
        assert(flights(h, d) =~= flights(h, e) + flights(h, xs.take(n)));
        lemma_walk_put(h, cfg, l, e, a, y, r, m, 0, i);
        lemma_bare_join(h, cfg, l, d, r, m, i, j);
    }
}

/// So the acts after a connection's first unit.
#[verifier::spinoff_prover]
proof fn lemma_bare_woven(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, m: Map<PathId, Addr>, tx: bool, xs: Seq<Act>)
    requires
        starts_at(h, r, tx, 0, Seq::empty(), xs, m),
        ld_ok(r),
        unpumped(r, 0),
    ensures
        linked(woven(r, m, tx, 0, Seq::empty(), xs), r, r.steps.len() as int),
        all_lasting(h, cfg, l, woven(r, m, tx, 0, Seq::empty(), xs)),
{
    hide(run_acts);
    hide(nth_mark);
    hide(weave);
    let e = Seq::<Act>::empty();
    let n = xs.len() as int;
    let k = r.steps.len() as int;
    let a = weave(r, m, tx, 0, e, xs, n);
    let i = stop(r, tx, 0, xs, n);
    lemma_far(h, r, tx, 0, e, xs, m, n);
    lemma_judged_weave(h, r, m, tx, 0, e, xs, m, n);
    lemma_bare_weave(h, cfg, l, r, m, tx, xs, n);
    assert(xs.take(n) =~= xs);
    if a.len() == 0 {
        assert(flights(h, a).len() == 0);
        assert(flights(h, e).len() == 0);
        assert(n_sent(r, k) == 0) by {
            assert(r.steps.take(k) =~= r.steps);
            assert(sents(r.steps).len() == flights(h, e).len() + flights(h, xs).len()) by {
                reveal(starts_at);
                reveal(tied);
            }
        }
    }
    lemma_bare_join(h, cfg, l, a, r, m, i, k);
}

// =====================================================================================================================
// The views
// =====================================================================================================================

/// An address of the table stays where it was through a unit.
#[verifier::spinoff_prover]
proof fn lemma_addrs_on(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        hears(old, u, new, c) || new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        forall|q: PathId| #[trigger] old.slots[c].addrs.contains_key(q) ==> new.slots[c].addrs.contains_key(q) && new.slots[c].addrs[q]
            == old.slots[c].addrs[q],
{
    if hears(old, u, new, c) {
        reveal(hears);
        match u {
            Unit::Datagram { d, from, now, rnd } => {
                let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                    path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
                assert(path_of(old.slots[c], from, path, new.slots[c]));
            },
            Unit::Pump { .. } => {
                lemma_pumped_is(old, u, new);
            },
            _ => {},
        }
    } else {
        lemma_unit_quiet(old, u, new, c);
    }
}

/// What a unit of a slot that was there and is open starts from.
#[verifier::spinoff_prover]
proof fn lemma_unit_head(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        open_led(run, units, i + 1, c),
        ({
            let j = led_of(run, units, i).0.who[c];
            lasting_slot(h, cfg, ls[j], whole_of(run, units, i)[j], run[i].slots[c].q)
        }),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            let xs = led_of(run, units, i + 1).0.ls[j].acts.skip(led_of(run, units, i).0.ls[j].acts.len() as int);
            let (e, r) = (run[i].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].q.h3s.conn.ld);
            let m = run[i + 1].slots[c].addrs;
            let b = whole_of(run, units, i)[j];
            let tx = units[i] is Transmit;
            let o = e.steps.len() as int;
            &&& led_of(run, units, i + 1).0.who[c] == j
            &&& 0 <= j < ls.len()
            &&& open_led(run, units, i, c)
            &&& run[i].slots.contains_key(c) && run[i + 1].slots.contains_key(c)
            &&& whole_of(run, units, i + 1)[j] == roaded(run[i], run[i + 1], c, woven(r, m, tx, o, b, xs), b.len() as int)
            &&& starts_at(h, r, tx, o, b, xs, m)
            &&& linked(b, r, o)
            &&& all_lasting(h, cfg, ls[j], b)
            &&& b.len() > 0
            &&& floors(e) && ordered(e.now_state()) && r.grew(e) && r.at(o) == e.now_state()
            &&& their_mad(tls(h, cfg, ls[j], b).1) == ack_tp_in(run[i].slots[c].q.log).mad
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w.who[c];
    lemma_was_open(h, cfg, run, units, i, c);
    lemma_open_any(h, cfg, run, units, i, c);
    let (s, n) = (old.slots[c], new.slots[c]);
    let (e, r, m, m0) = (s.q.h3s.conn.ld, n.q.h3s.conn.ld, n.addrs, s.addrs);
    let o = e.steps.len() as int;
    let (b, xs) = (fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
    let tx = u is Transmit;
    let big = woven(r, m, tx, o, b, xs);
    let l = ls[j];
    lemma_unit_at(h, cfg, run, units, i);
    assert(unit_ok(old, u, new) && unit_turn(old, u) && world_ok(old, w)) by {
        reveal(unit_at);
    }
    lemma_log_good(h, cfg, ls, run, units, i, c);
    lemma_log_good(h, cfg, ls, run, units, i + 1, c);
    assert(linked(b, e, o) && all_lasting(h, cfg, l, b) && floors(e) && named_got(e.now_state(), s.q.log)) by {
        reveal(lasting_slot);
    }
    lemma_good_ordered(s.q);
    assert(r.grew(e)) by {
        lemma_unit_before(h, old, u, new, w, w2, c);
    }
    lemma_linked_on(b, e, r);
    assert(0 <= j < ls.len()) by {
        reveal(unit_at);
        reveal(world_ok);
    }
    crate::gone_paths::lemma_slot_tls(h, cfg, run, units, ls, ls, i, c, j);
    let mad = their_mad(tls(h, cfg, l, b).1);
    assert(mad == ack_tp_in(s.q.log).mad);
}

/// What holds of the views on both sides of a unit, whatever its steps.
#[verifier::opaque]
pub open spec fn pre_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, r: LdRun, m0: Map<PathId, Addr>, m: Map<PathId, Addr>, b: Seq<Act>, big: Seq<Act>,
    mad: u64, heard: bool) -> bool {
    let o = e.steps.len() as int;
    &&& ld_ok(r) && r.grew(e) && r.at(o) == e.now_state()
    &&& addrs_apart(m) && tied(sents(r.steps), flights(h, big), m) && apart_all(pkts(h, big)) && b.is_prefix_of(big)
    &&& sents(r.steps.take(o)).len() == flights(h, b).len() && sents(e.steps).len() == flights(h, b).len()
    &&& stays(m0, m)
    &&& rtt_told(h, cfg, l, b, e.now_state(), m0)
    &&& their_mad(tls(h, cfg, l, b).1) == mad
    &&& floors(e) && ordered(e.now_state())
    &&& tags_at(h, b, r, e.now_state().v.cc, e.now_state())
    &&& forall|v: int| 0 <= v <= r.steps.len() ==> batch_known(#[trigger] r.at(v).v, m0)
    &&& forall|n: int| 0 <= n < sents(r.steps).len() ==> m0.contains_key((#[trigger] sents(r.steps)[n]).1.path)
    &&& heard ==> sents(r.steps) == sents(e.steps)
}

/// The steps from `o` to `p` read no ACK frame, start no path again, and hand the controller packets by `mad`.
#[verifier::opaque]
pub open spec fn calm_kinds(r: LdRun, o: int, p: int, mad: u64) -> bool {
    forall|v: int| o <= v < p ==> {
        &&& !((#[trigger] r.steps[v]).act is Named) && !(r.steps[v].act is Acked) && !(r.steps[v].act is Sample) && !(r.steps[v].act is Reset)
        &&& r.steps[v].act matches LdAct::Pump { mad: x, .. } ==> x == mad
    }
}

/// The tables and the acts laid after a unit: what was sent went by the table it left.
#[verifier::spinoff_prover]
proof fn lemma_unit_laid(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        open_led(run, units, i + 1, c),
        carried(h, cfg, ls, run, units, i, c),
        queue_at(h, run, units, i, c),
        ({
            let j = led_of(run, units, i).0.who[c];
            &&& lasting_slot(h, cfg, ls[j], whole_of(run, units, i)[j], run[i].slots[c].q)
            &&& taken_tags(h, whole_of(run, units, i)[j], run[i].slots[c].q.h3s.conn.ld)
        }),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            let xs = led_of(run, units, i + 1).0.ls[j].acts.skip(led_of(run, units, i).0.ls[j].acts.len() as int);
            let (e, r) = (run[i].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].q.h3s.conn.ld);
            let (m0, m) = (run[i].slots[c].addrs, run[i + 1].slots[c].addrs);
            let b = whole_of(run, units, i)[j];
            let big = woven(r, m, units[i] is Transmit, e.steps.len() as int, b, xs);
            &&& 0 <= j < ls.len() && open_led(run, units, i, c)
            &&& ld_ok(r) && r.grew(e) && r.at(e.steps.len() as int) == e.now_state()
            &&& unit_ok(run[i], units[i], run[i + 1]) && run[i].slots.contains_key(c) && run[i + 1].slots.contains_key(c)
            &&& tied(sents(r.steps), flights(h, b) + flights(h, xs), m) && tied(sents(r.steps), flights(h, big), m)
            &&& starts_at(h, r, units[i] is Transmit, e.steps.len() as int, b, xs, m)
            &&& apart_table(m0) && apart_table(m)
            &&& apart_all(pkts(h, big)) && apart_all(pkts(h, b)) && b.is_prefix_of(big)
            &&& floors(e) && ordered(e.now_state())
            &&& their_mad(tls(h, cfg, ls[j], b).1) == ack_tp_in(run[i].slots[c].q.log).mad
        }),
{
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w.who[c];
    lemma_unit_head(h, cfg, ls, run, units, i, c);
    let (s, n) = (old.slots[c], new.slots[c]);
    let (e, r, m, m0) = (s.q.h3s.conn.ld, n.q.h3s.conn.ld, n.addrs, s.addrs);
    let o = e.steps.len() as int;
    let (b, xs) = (fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
    let tx = u is Transmit;
    let big = woven(r, m, tx, o, b, xs);
    let l = ls[j];
    let mad = their_mad(tls(h, cfg, l, b).1);
    assert(unit_ok(old, u, new) && unit_turn(old, u) && world_ok(old, w)) by {
        lemma_unit_at(h, cfg, run, units, i);
        reveal(unit_at);
    }
    lemma_unit_tables(h, cfg, run, units, i, c);
    assert(ld_ok(r) && tied(sents(r.steps), flights(h, b) + flights(h, xs), m) && all_judged(h, b)) by {
        reveal(starts_at);
    }
    lemma_unit_flights(h, r, m, tx, o, b, xs);
    assert(tied(sents(r.steps), flights(h, big), m));
    lemma_big_apart(h, cfg, run, units, i + 1, c, j, old, new, big, b);
    assert(b.is_prefix_of(big));
}

#[verifier::spinoff_prover]
proof fn lemma_unit_pre(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        open_led(run, units, i + 1, c),
        carried(h, cfg, ls, run, units, i, c),
        queue_at(h, run, units, i, c),
        ({
            let j = led_of(run, units, i).0.who[c];
            &&& lasting_slot(h, cfg, ls[j], whole_of(run, units, i)[j], run[i].slots[c].q)
            &&& taken_tags(h, whole_of(run, units, i)[j], run[i].slots[c].q.h3s.conn.ld)
        }),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            let xs = led_of(run, units, i + 1).0.ls[j].acts.skip(led_of(run, units, i).0.ls[j].acts.len() as int);
            let (e, r) = (run[i].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].q.h3s.conn.ld);
            let (m0, m) = (run[i].slots[c].addrs, run[i + 1].slots[c].addrs);
            let b = whole_of(run, units, i)[j];
            let big = woven(r, m, units[i] is Transmit, e.steps.len() as int, b, xs);
            pre_ok(h, cfg, ls[j], e, r, m0, m, b, big, ack_tp_in(run[i].slots[c].q.log).mad, hears(run[i], units[i], run[i + 1], c))
        }),
{
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w.who[c];
    lemma_unit_head(h, cfg, ls, run, units, i, c);
    let (s, n) = (old.slots[c], new.slots[c]);
    let (e, r, m, m0) = (s.q.h3s.conn.ld, n.q.h3s.conn.ld, n.addrs, s.addrs);
    let o = e.steps.len() as int;
    let (b, xs) = (fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
    let tx = u is Transmit;
    let big = woven(r, m, tx, o, b, xs);
    let l = ls[j];
    let mad = their_mad(tls(h, cfg, l, b).1);
    lemma_unit_laid(h, cfg, ls, run, units, i, c);
    lemma_unit_seen(h, cfg, ls, run, units, i, c, j, r);
    assert(hears(old, u, new, c) ==> flights(h, xs).len() == 0) by {
        if hears(old, u, new, c) {
            reveal(hears);
            reveal(starts_at);
        }
    }
    assert(!hears(old, u, new, c) ==> m == m0) by {
        if !hears(old, u, new, c) {
            lemma_unit_quiet(old, u, new, c);
        }
    }
    lemma_unit_sent(h, cfg, l, b, e, r, m0, m, flights(h, b), flights(h, xs), hears(old, u, new, c));
    assert(sents(r.steps.take(o)).len() == flights(h, b).len() && rtt_told(h, cfg, l, b, e.now_state(), m0) && tags_at(h, b, r, e.now_state().v.cc, e.now_state())) by {
        reveal(seen_view);
    }
    assert(tied(sents(e.steps), flights(h, b), m0)) by {
        reveal(seen_view);
    }
    lemma_unit_tables_on(old, u, new, c);
    assert(addrs_apart(m)) by {
        reveal(apart_table);
    }
    reveal(pre_ok);
}

/// What a unit of a slot that was there goes by: how far its steps may hand the controller packets, and what holds of those.
#[verifier::spinoff_prover]
proof fn lemma_unit_grounds(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> (p: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        open_led(run, units, i + 1, c),
        carried(h, cfg, ls, run, units, i, c),
        queue_at(h, run, units, i, c),
        ({
            let j = led_of(run, units, i).0.who[c];
            &&& lasting_slot(h, cfg, ls[j], whole_of(run, units, i)[j], run[i].slots[c].q)
            &&& taken_tags(h, whole_of(run, units, i)[j], run[i].slots[c].q.h3s.conn.ld)
        }),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            let xs = led_of(run, units, i + 1).0.ls[j].acts.skip(led_of(run, units, i).0.ls[j].acts.len() as int);
            let (e, r) = (run[i].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].q.h3s.conn.ld);
            let (m0, m) = (run[i].slots[c].addrs, run[i + 1].slots[c].addrs);
            let b = whole_of(run, units, i)[j];
            let tx = units[i] is Transmit;
            let o = e.steps.len() as int;
            let big = woven(r, m, tx, o, b, xs);
            &&& grounds(h, cfg, ls[j], e, r, m, m0, b, big, p, their_mad(tls(h, cfg, ls[j], b).1))
            &&& unpumped(r, p)
            &&& all_said(xs) || p <= stop(r, tx, o, xs, 0)
            &&& floors(r)
            &&& named_got(r.now_state(), run[i + 1].slots[c].q.log)
            &&& hears(run[i], units[i], run[i + 1], c) ==> sents(r.steps) == sents(e.steps)
            &&& !hears(run[i], units[i], run[i + 1], c) ==> p == r.steps.len() && all_said(xs)
            &&& sents(e.steps).len() == flights(h, b).len() && r.grew(e)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w.who[c];
    let (s, n) = (old.slots[c], new.slots[c]);
    let (e, r, m, m0) = (s.q.h3s.conn.ld, n.q.h3s.conn.ld, n.addrs, s.addrs);
    let o = e.steps.len() as int;
    let (b, xs) = (fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
    let big = woven(r, m, u is Transmit, o, b, xs);
    let l = ls[j];
    let mad = their_mad(tls(h, cfg, l, b).1);
    lemma_unit_pre(h, cfg, ls, run, units, i, c);
    lemma_pre_mad(h, cfg, l, e, r, m0, m, b, big, ack_tp_in(s.q.log).mad, hears(old, u, new, c));
    // the steps before the first packet
    let p = lemma_unit_calm(h, cfg, ls, run, units, i, c);
    lemma_assemble(h, cfg, l, e, r, m, m0, b, big, p, ack_tp_in(s.q.log).mad, hears(old, u, new, c));
    p
}

/// The acts after a unit begin with those before.
#[verifier::spinoff_prover]
proof fn lemma_weave_begins(r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    ensures
        b.is_prefix_of(weave(r, m, tx, o, b, xs, n)),
    decreases n,
{
    hide(run_acts);
    hide(nth_mark);
    if n <= 0 {
        lemma_join_begins(b, b, run_acts(r, m, o, stop(r, tx, o, xs, 0)));
        assert(b.take(b.len() as int) =~= b);
    } else {
        let a = weave(r, m, tx, o, b, xs, n - 1);
        lemma_weave_begins(r, m, tx, o, b, xs, n - 1);
        let d = put(a, xs[n - 1]);
        assert(b.is_prefix_of(d)) by {
            assert(d.take(b.len() as int) =~= a.take(b.len() as int));
        }
        lemma_join_begins(b, d, run_acts(r, m, stop(r, tx, o, xs, n - 1), stop(r, tx, o, xs, n)));
    }
}

proof fn lemma_join_begins(b: Seq<Act>, a: Seq<Act>, ys: Seq<Act>)
    requires
        b.is_prefix_of(a),
    ensures
        b.is_prefix_of(join(a, ys)),
{
    assert(join(a, ys).take(b.len() as int) =~= a.take(b.len() as int));
}

proof fn lemma_woven_begins(r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    ensures
        b.is_prefix_of(woven(r, m, tx, o, b, xs)),
{
    let n = xs.len() as int;
    lemma_weave_begins(r, m, tx, o, b, xs, n);
    lemma_join_begins(b, weave(r, m, tx, o, b, xs, n), run_acts(r, m, stop(r, tx, o, xs, n), r.steps.len() as int));
}

/// The act that says where the connection is changes no packet.
proof fn lemma_roaded_pkts(h: Seq<Ev>, old: SpecServer, new: SpecServer, c: ConnId, a: Seq<Act>, n: int)
    requires
        0 <= n,
    ensures
        pkts(h, roaded(old, new, c, a, n)) == pkts(h, a),
{
    if on_road(old, new, c) {
        reveal(pathed);
        lemma_last_opened(a, n);
        let i = last_opened(a, n);
        if i > 0 {
            lemma_turned_pkts(h, a, i, road(new, c));
        }
    }
}

/// Steps that read no ACK frame and start no path again keep what was in flight.
#[verifier::spinoff_prover]
proof fn lemma_since_calm(r: LdRun, o: int, p: int, j: int)
    requires
        ld_ok(r),
        0 <= o <= j <= p <= r.steps.len(),
        forall|v: int| o <= v < p ==> mild((#[trigger] r.steps[v]).act),
    ensures
        since(r, o, j),
    decreases j - o,
{
    if j == o {
        assert forall|k: PacketKind, x: int| 0 <= x < r.at(o).fl[sp(k)].len() implies from_old(r, o, o, k, #[trigger] r.at(o).fl[sp(k)][x]) by {
            assert(same_sent(r.at(o).fl[sp(k)][x], r.at(o).fl[sp(k)][x]));
        }
        reveal(since);
    } else {
        lemma_since_calm(r, o, p, j - 1);
        lemma_since_step(r, o, j - 1);
    }
}

/// The records of a view are tagged right: what recovery has in flight and what waits for the controller is of an epoch its path is past
/// exactly when it left before the address was confirmed (RFC 9000 §9.4).
#[verifier::spinoff_prover]
proof fn lemma_view_tags(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, r: LdRun, e: LdRun, m: Map<PathId, Addr>)
    requires
        ld_ok(r),
        ledger(h, b, e, e.steps.len() as int, m),
        r.grew(e),
        view_all(h, cfg, l, b, e.now_state(), m),
        queue_ok(h, b, e.now_state(), m),
        apart_all(pkts(h, b)),
        taken_tags(h, b, e),
    ensures
        tags_at(h, b, r, e.now_state().v.cc, e.now_state()),
{
    reveal(taken_tags);
    reveal(tags_at);
    let s = e.now_state();
    let cc = s.v.cc;
    let fs = flights(h, b);
    assert(tied(sents(e.steps), fs, m) && ld_ok(e)) by {
        reveal(ledger);
    }
    // a packet that was sent as a record says is the one the acts have for it
    let one = |k: PacketKind, y: SpecRecord, i2: int| {
        &&& 0 <= i2 < pkts(h, b).len() && pkts(h, b)[i2].k == k && rec_at(y, pkts(h, b)[i2], m)
        &&& cc.contains_key(y.path) && y.epoch <= cc[y.path].epoch
        &&& (y.epoch == cc[y.path].epoch) == !too_old(h, b, pkts(h, b)[i2])
    };
    assert forall|k: PacketKind, y: SpecRecord, i2: int| #[trigger] one(k, y, i2) implies vouched(h, b, r, cc, k, y) by {
        lemma_vouched_one(h, b, r, e, m, cc, k, y, i2);
    }
    assert forall|k: PacketKind, y: int| 0 <= y < s.fl[sp(k)].len() implies vouched(h, b, r, cc, k, #[trigger] s.fl[sp(k)][y]) by {
        let z = s.fl[sp(k)][y];
        lemma_gone_empty(e, e.steps.len() as int, k);
        assert(e.at(e.steps.len() as int) == s);
        assert(space_tab(h, b, k, s, m));
        assert(of_tab(h, b, k, s, m, y)) by {
            reveal(space_tab);
        }
        reveal(of_tab);
        let i2 = choose|i2: int| 0 <= i2 < pkts(h, b).len() && (#[trigger] pkts(h, b)[i2]).k == k && pkts(h, b)[i2].counts && rec_at(z, pkts(h, b)[i2], m)
            && (z.epoch == s.v.cc[z.path].epoch) == !too_old(h, b, pkts(h, b)[i2]);
        assert(one(k, z, i2));
    }
    assert forall|n: int| 0 <= n < s.v.backlog.len() && (#[trigger] s.v.backlog[n]).gen == s.v.space_gen[s.v.backlog[n].space as int] implies tagged(h, b, r, cc,
        s.v.backlog[n]) by {
        let bt = s.v.backlog[n];
        assert forall|z: int| 0 <= z < bt.records.len() implies vouched(h, b, r, cc, space_kind(bt.space), #[trigger] bt.records[z]) by {
            if z < bt.next {
                assert(n == 0) by {
                    lemma_only_first(e, n);
                }
                assert(taken_tags(h, b, e));
                assert(vouched(h, b, e, cc, space_kind(bt.space), bt.records[z]));
                assert(sents(e.steps).len() == flights(h, b).len()) by {
                    reveal(tied);
                }
                lemma_vouched_later(h, b, e, r, cc, space_kind(bt.space), bt.records[z]);
            } else {
                let w = lemma_waits(s.v.backlog, n, z);
                let f = waiting(s.v.backlog)[w];
                assert(live(s.v, f));
                assert(of_queue(h, b, s, m, f));
                let i2 = choose|i2: int| 0 <= i2 < pkts(h, b).len() && (#[trigger] pkts(h, b)[i2]).k == space_kind(f.space) && pkts(h, b)[i2].counts && rec_at(f.r,
                    pkts(h, b)[i2], m) && pkts(h, b)[i2].size as u64 == f.r.size && pkts(h, b)[i2].probe == f.r.path_datagram && (f.r.epoch
                    == s.v.cc[f.r.path].epoch) == !too_old(h, b, pkts(h, b)[i2]);
                assert(one(space_kind(bt.space), bt.records[z], i2));
            }
        }
    }
}

/// A record whose packet the acts have, too old exactly when its epoch is past, is vouched.
#[verifier::spinoff_prover]
proof fn lemma_vouched_one(h: Seq<Ev>, b: Seq<Act>, r: LdRun, e: LdRun, m: Map<PathId, Addr>, cc: Map<PathId, SpecPathCc>, k: PacketKind, y: SpecRecord,
    i2: int)
    requires
        r.grew(e),
        ld_ok(r),
        tied(sents(e.steps), flights(h, b), m),
        apart_all(pkts(h, b)),
        0 <= i2 < pkts(h, b).len() && pkts(h, b)[i2].k == k && pkts(h, b)[i2].pn == y.pn,
        cc.contains_key(y.path) && y.epoch <= cc[y.path].epoch,
        (y.epoch == cc[y.path].epoch) == !too_old(h, b, pkts(h, b)[i2]),
    ensures
        vouched(h, b, r, cc, k, y),
{
    let o = e.steps.len() as int;
    assert(r.steps.take(o) =~= e.steps && o <= r.steps.len()) by {
        reveal(LdRun::grew);
    }
    lemma_sents_grow(r.steps, o, r.steps.len() as int);
    assert(r.steps.take(r.steps.len() as int) =~= r.steps);
    assert forall|x: int, i: int| #[trigger] placed(h, b, x, i) && x < sents(r.steps).len() && sents(r.steps)[x].0 == k && sents(r.steps)[x].1.pn == y.pn
        && sents(r.steps)[x].1.path == y.path && sents(r.steps)[x].1.epoch == y.epoch && too_old(h, b, pkts(h, b)[i]) implies cc.contains_key(y.path)
        && y.epoch < cc[y.path].epoch by {
        assert(x < sents(e.steps).len() && recorded(sents(e.steps)[x], flights(h, b)[x], m)) by {
            reveal(tied);
        }
        assert(sents(e.steps)[x] == sents(r.steps)[x]);
        assert(pkts(h, b)[i].k == k && pkts(h, b)[i].pn == y.pn);
        crate::home_lasting::lemma_apart_at(pkts(h, b), i, i2);
    }
}

/// The records of the first batch that the controller has taken, its keys kept, are tagged right.
#[verifier::opaque]
pub open spec fn taken_tags(h: Seq<Ev>, b: Seq<Act>, r: LdRun) -> bool {
    let v = r.now_state().v;
    v.backlog.len() > 0 && v.backlog[0].gen == v.space_gen[v.backlog[0].space as int] ==> forall|z: int|
        0 <= z < v.backlog[0].next && z < v.backlog[0].records.len() ==> vouched(h, b, r, v.cc, space_kind(v.backlog[0].space), #[trigger] v.backlog[0].records[z])
}

/// Only the first batch is begun.
proof fn lemma_only_first(e: LdRun, n: int)
    requires
        ld_ok(e),
        0 <= n < e.now_state().v.backlog.len(),
        e.now_state().v.backlog[n].next > 0,
    ensures
        n == 0,
{
    let k = e.steps.len() as int;
    assert(e.at(k) == e.now_state());
    quic::api_spec::ld_anew::lemma_begun(e, k);
}

/// Waiting record `z` of batch `n` is one of `waiting`'s.
proof fn lemma_waits(bl: Seq<SpecRecBatch>, n: int, z: int) -> (w: int)
    requires
        0 <= n < bl.len(),
        bl[n].next <= z < bl[n].records.len(),
    ensures
        0 <= w < waiting(bl).len(),
        waiting(bl)[w] == (quic::api_spec::ld_fold::Fate { lost: bl[n].lost, space: bl[n].space, gen: bl[n].gen, r: bl[n].records[z] }),
    decreases bl.len(),
{
    let front = waiting(bl.drop_last());
    let last = quic::api_spec::ld_fold::fates(bl.last().lost, bl.last().space, bl.last().gen, bl.last().records.skip(bl.last().next as int));
    assert(waiting(bl) == front + last);
    if n == bl.len() - 1 {
        let w = front.len() + (z - bl[n].next);
        assert(last[z - bl[n].next] == quic::api_spec::ld_fold::Fate { lost: bl[n].lost, space: bl[n].space, gen: bl[n].gen, r: bl[n].records[z] });
        w
    } else {
        let w = lemma_waits(bl.drop_last(), n, z);
        assert(waiting(bl)[w] == front[w]);
        w
    }
}

/// What is vouched of a history is so of one that grew from it: the acts hold only what the first had sent.
proof fn lemma_vouched_later(h: Seq<Ev>, b: Seq<Act>, e: LdRun, r: LdRun, cc: Map<PathId, SpecPathCc>, k: PacketKind, y: SpecRecord)
    requires
        ld_ok(r),
        r.grew(e),
        sents(e.steps).len() == flights(h, b).len(),
        vouched(h, b, e, cc, k, y),
    ensures
        vouched(h, b, r, cc, k, y),
{
    let o = e.steps.len() as int;
    assert(r.steps.take(o) =~= e.steps && o <= r.steps.len()) by {
        reveal(LdRun::grew);
    }
    lemma_sents_grow(r.steps, o, r.steps.len() as int);
    assert(r.steps.take(r.steps.len() as int) =~= r.steps);
    assert forall|x: int, i: int| #[trigger] placed(h, b, x, i) && x < sents(r.steps).len() && sents(r.steps)[x].0 == k && sents(r.steps)[x].1.pn == y.pn
        && sents(r.steps)[x].1.path == y.path && sents(r.steps)[x].1.epoch == y.epoch && too_old(h, b, pkts(h, b)[i]) implies cc.contains_key(y.path)
        && y.epoch < cc[y.path].epoch by {
        assert(x < sents(e.steps).len());
        assert(sents(e.steps)[x] == sents(r.steps)[x]);
    }
}

/// Across a unit that hears, each path of the table starts no earlier an epoch, and a later one if the unit's acts newly confirmed its
/// address or forgot it (RFC 9000 §9.4).
pub open spec fn epochs_on(h: Seq<Ev>, b: Seq<Act>, a: Seq<Act>, v: SpecRecovery, w: SpecRecovery, m: Map<PathId, Addr>) -> bool {
    forall|q: PathId| #[trigger] m.contains_key(q) ==> {
        &&& v.cc.contains_key(q) && w.cc.contains_key(q) && v.cc[q].epoch <= w.cc[q].epoch
        &&& (exists|n: int| b.len() < n <= a.len() && #[trigger] confirms(h, a.take(n), m[q])) ==> v.cc[q].epoch < w.cc[q].epoch
        &&& (exists|n: int| b.len() <= n < a.len() && #[trigger] a[n] == (Act::Dropped { to: m[q] })) ==> v.cc[q].epoch < w.cc[q].epoch
    }
}

/// ... for every unit that hears, of every open slot.
pub open spec fn epochs_told(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|i: int, c: ConnId|
        0 <= i < units.len() && led_of(run, units, i).0.who.contains_key(c) && #[trigger] open_led(run, units, i + 1, c) && hears(run[i], units[i],
            run[i + 1], c) ==> {
            let j = led_of(run, units, i).0.who[c];
            epochs_on(h, whole_of(run, units, i)[j], whole_of(run, units, i + 1)[j], run[i].slots[c].q.h3s.conn.ld.now_state().v,
                run[i + 1].slots[c].q.h3s.conn.ld.now_state().v, run[i].slots[c].addrs)
        }
}

/// A record sent before a unit that hears is vouched after it if it was before.
#[verifier::spinoff_prover]
proof fn lemma_vouched_heard(h: Seq<Ev>, b: Seq<Act>, a: Seq<Act>, r: LdRun, m0: Map<PathId, Addr>, m: Map<PathId, Addr>, v: SpecRecovery,
    w: SpecRecovery, k: PacketKind, y: SpecRecord, x0: int)
    requires
        ld_ok(r),
        b.is_prefix_of(a),
        tied(sents(r.steps), flights(h, a), m),
        sents(r.steps).len() == flights(h, b).len(),
        apart_all(pkts(h, a)),
        addrs_apart(m),
        forall|q: PathId| #[trigger] m0.contains_key(q) ==> m.contains_key(q) && m[q] == m0[q],
        0 <= x0 < sents(r.steps).len() && m0.contains_key(sents(r.steps)[x0].1.path) && sents(r.steps)[x0].1.path == y.path,
        epochs_on(h, b, a, v, w, m0),
        vouched(h, b, r, v.cc, k, y),
    ensures
        vouched(h, a, r, w.cc, k, y),
{
    hide(too_old);
    hide(pkts);
    hide(find_pkt);
    hide(flights);
    let t = a.skip(b.len() as int);
    assert(b + t =~= a);
    lemma_begins(h, b, a);
    lemma_flights_cat(h, b, t);
    lemma_pkts_cat(h, b, t);
    assert(m0.contains_key(y.path));
    assert forall|x: int, i: int| #[trigger] placed(h, a, x, i) && x < sents(r.steps).len() && sents(r.steps)[x].0 == k && sents(r.steps)[x].1.pn == y.pn
        && sents(r.steps)[x].1.path == y.path && sents(r.steps)[x].1.epoch == y.epoch && too_old(h, a, pkts(h, a)[i]) implies w.cc.contains_key(y.path)
        && y.epoch < w.cc[y.path].epoch by {
        lemma_heard_one(h, b, a, r, m0, m, x, i);
        if !too_old(h, b, pkts(h, b)[i]) {
            lemma_newly_old(h, b, a, pkts(h, b)[i]);
            assert(v.cc[y.path].epoch < w.cc[y.path].epoch);
        } else {
            assert(y.epoch < v.cc[y.path].epoch);
        }
    }
}

/// Packet `i` of the acts after a unit that hears, sent by it as flight `x`, is one of those before, on its path's address.
#[verifier::spinoff_prover]
proof fn lemma_heard_one(h: Seq<Ev>, b: Seq<Act>, a: Seq<Act>, r: LdRun, m0: Map<PathId, Addr>, m: Map<PathId, Addr>, x: int, i: int)
    requires
        ld_ok(r),
        b.is_prefix_of(a),
        tied(sents(r.steps), flights(h, a), m),
        sents(r.steps).len() == flights(h, b).len(),
        apart_all(pkts(h, a)),
        addrs_apart(m),
        forall|q: PathId| #[trigger] m0.contains_key(q) ==> m.contains_key(q) && m[q] == m0[q],
        0 <= x < sents(r.steps).len() && m0.contains_key(sents(r.steps)[x].1.path),
        placed(h, a, x, i),
    ensures
        placed(h, b, x, i),
        pkts(h, a)[i] == pkts(h, b)[i],
        find_pkt(pkts(h, b), pkts(h, b)[i].k, pkts(h, b)[i].pn) is Some,
        !too_old(h, b, pkts(h, b)[i]) ==> pkts(h, b)[i].to == m0[sents(r.steps)[x].1.path],
{
    hide(too_old);
    hide(pkts);
    hide(find_pkt);
    let t = a.skip(b.len() as int);
    assert(b + t =~= a);
    lemma_begins(h, b, a);
    lemma_flights_cat(h, b, t);
    lemma_pkts_cat(h, b, t);
    assert(flights(h, a)[x] == flights(h, b)[x]) by {
        assert((flights(h, b) + flights(h, t))[x] == flights(h, b)[x]);
    }
    assert(recorded(sents(r.steps)[x], flights(h, a)[x], m)) by {
        reveal(tied);
    }
    lemma_elic(h, r, m, a, b);
    let i0 = crate::home_ack::lemma_flown_pkt(h, b, x);
    assert(pkts(h, a)[i0] == pkts(h, b)[i0]) by {
        assert((pkts(h, b) + pkts(h, b + t).skip(pkts(h, b).len() as int))[i0] == pkts(h, b)[i0]);
    }
    crate::home_lasting::lemma_apart_at(pkts(h, a), i0, i);
    let q2 = choose|q2: PathId| #[trigger] m.contains_key(q2) && m[q2] == flights(h, a)[x].to && quic::api_spec::ld_sent::carries(sents(r.steps)[x],
        flights(h, a)[x].p, path_slot(q2), flights(h, a)[x].t);
    lemma_own_slot(m, q2);
    lemma_found(pkts(h, b), i);
}

proof fn lemma_found(xs: Seq<Pkt>, i: int)
    requires
        0 <= i < xs.len(),
    ensures
        find_pkt(xs, xs[i].k, xs[i].pn) is Some,
    decreases xs.len(),
{
    if i < xs.len() - 1 {
        assert(xs.drop_last()[i] == xs[i]);
        lemma_found(xs.drop_last(), i);
    }
}

/// What makes a packet of `b` too old only in `a` is in the acts after `b`.
#[verifier::spinoff_prover]
proof fn lemma_newly_old(h: Seq<Ev>, b: Seq<Act>, a: Seq<Act>, z: Pkt)
    requires
        b.is_prefix_of(a),
        too_old(h, a, z),
        !too_old(h, b, z),
        find_pkt(pkts(h, b), z.k, z.pn) is Some,
    ensures
        (exists|n: int| b.len() < n <= a.len() && #[trigger] confirms(h, a.take(n), z.to)) || (exists|n: int| b.len() <= n < a.len() && #[trigger] a[n]
            == (Act::Dropped { to: z.to })),
{
    if before_drop(h, a, z) {
        let n = choose|n: int| 0 <= n < a.len() && #[trigger] a[n] == (Act::Dropped { to: z.to }) && find_pkt(pkts(h, a.take(n)), z.k, z.pn) is Some;
        if n < b.len() {
            assert(a.take(n) =~= b.take(n));
            assert(b[n] == a[n]);
            assert(before_drop(h, b, z));
        }
    } else {
        let n = choose|n: int| 0 <= n <= a.len() && #[trigger] confirms(h, a.take(n), z.to) && find_pkt(pkts(h, a.take(n)), z.k, z.pn) is Some;
        if n <= b.len() {
            assert(a.take(n) =~= b.take(n));
            assert(confirms(h, b.take(n), z.to));
        }
    }
}

/// Steps that hand the controller nothing leave the first batch begun as it was.
#[verifier::spinoff_prover]
proof fn lemma_head_back(r: LdRun, p: int, j: int)
    requires
        ld_ok(r),
        unpumped(r, p),
        0 <= p <= j <= r.steps.len(),
        r.at(j).v.backlog.len() > 0,
        r.at(j).v.backlog[0].next > 0,
        r.at(j).v.backlog[0].gen == r.at(j).v.space_gen[r.at(j).v.backlog[0].space as int],
    ensures
        r.at(p).v.backlog.len() > 0,
        r.at(p).v.backlog[0] == r.at(j).v.backlog[0],
        r.at(p).v.backlog[0].gen == r.at(p).v.space_gen[r.at(p).v.backlog[0].space as int],
    decreases j - p,
{
    if j > p {
        let i = j - 1;
        let (s, act, t) = (r.at(i), r.steps[i].act, r.at(i + 1));
        quic::api_spec::ld_after::lemma_step_at(r, i);
        assert(r.steps[i].to == t);
        assert(!(act is Pump));
        quic::api_spec::ld_anew::lemma_queue_moves(s, act, t);
        quic::api_spec::ld_fate::lemma_fit(r, i);
        let (x, y) = (s.v.backlog, t.v.backlog);
        assert(x.len() > 0 && x[0] == y[0]) by {
            if y != x {
                assert(y.drop_last() == x && y.last().next == 0);
                if x.len() == 0 {
                    assert(y.last() == y[0]);
                } else {
                    assert(y.drop_last()[0] == y[0]);
                }
            }
        }
        quic::api_spec::ld_fate::lemma_gens(s, act, t, 0);
        lemma_head_back(r, p, i);
    }
}

/// The records the controller has taken stay tagged over a unit.
#[verifier::spinoff_prover]
proof fn lemma_next_tags(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, c: ConnId, e: LdRun, r: LdRun, m: Map<PathId, Addr>,
    m0: Map<PathId, Addr>, b: Seq<Act>, big: Seq<Act>, p: int, mad: u64, tx: bool, xs: Seq<Act>)
    requires
        ld_ok(r) && e.steps.len() <= p <= r.steps.len(),
        grounds(h, cfg, l, e, r, m, m0, b, big, p, mad),
        big == woven(r, m, tx, e.steps.len() as int, b, xs),
        b.len() <= big.len(),
        unpumped(r, p),
        sents(e.steps).len() == flights(h, b).len(),
        hears(old, u, new, c) ==> sents(r.steps) == sents(e.steps) && sents(r.steps).len() == flights(h, b).len() && epochs_on(h, b, roaded(old, new, c, big, b.len() as int), e.now_state().v, r.now_state().v, m0),
        !hears(old, u, new, c) ==> p == r.steps.len() && all_said(xs),
    ensures
        taken_tags(h, roaded(old, new, c, big, b.len() as int), r),
{
    reveal(taken_tags);
    let o = e.steps.len() as int;
    let a = roaded(old, new, c, big, b.len() as int);
    let v = r.now_state().v;
    let k = r.steps.len() as int;
    assert(r.at(k) == r.now_state());
    if v.backlog.len() > 0 && v.backlog[0].gen == v.space_gen[v.backlog[0].space as int] && v.backlog[0].next > 0 {
        let bt = v.backlog[0];
        lemma_head_back(r, p, k);
        lemma_walk_queued(h, cfg, l, e, r, m, m0, b, big, p, mad, p);
        let cc0 = e.now_state().v.cc;
        assert(queued_tags(h, b, r, cc0, r.at(p)));
        assert(r.at(p).v.backlog[0] == bt);
        assert(tagged(h, b, r, cc0, bt));
        assert forall|z: int| 0 <= z < bt.next && z < bt.records.len() implies vouched(h, a, r, v.cc, space_kind(bt.space), #[trigger] bt.records[z]) by {
            let y = bt.records[z];
            let kd = space_kind(bt.space);
            assert(vouched(h, b, r, cc0, kd, y));
            let x0 = lemma_batch_sent(r, p, 0, z);
            assert(tied(sents(r.steps), flights(h, big), m) && apart_all(pkts(h, big)) && b.is_prefix_of(big)) by {
                reveal(grounds);
            }
            lemma_begins(h, b, big);
            if hears(old, u, new, c) {
                lemma_roaded_pkts(h, old, new, c, big, b.len() as int);
                lemma_roaded_begins(old, new, c, b, big);
                lemma_roaded_flights(h, old, new, c, big, b.len() as int);
                assert(epochs_on(h, b, a, e.now_state().v, v, m0));
                assert(addrs_apart(m) && m0.contains_key(sents(r.steps)[x0].1.path) && forall|q: PathId| #[trigger] m0.contains_key(q)
                    ==> m.contains_key(q) && m[q] == m0[q]) by {
                    reveal(grounds);
                }
                lemma_vouched_heard(h, b, a, r, m0, m, e.now_state().v, v, kd, y, x0);
            } else {
                lemma_woven_even(r, m, tx, o, b, xs);
                lemma_roaded_quiet(h, old, new, c, big, b.len() as int);
                let t = big.skip(b.len() as int);
                lemma_woven_even(r, m, tx, o, b, xs);
                assert(b + t =~= big);
                lemma_vouched_grown(h, b, t, r, m, big, cc0, kd, y);
                assert(since(r, o, k)) by {
                    reveal(grounds);
                }
                assert(epochs_kept(e.now_state(), r.now_state())) by {
                    reveal(since);
                    reveal(grounds);
                }
                assert forall|x: int, q: int| #[trigger] placed(h, big, x, q) && x < sents(r.steps).len() && sents(r.steps)[x].0 == kd
                    && sents(r.steps)[x].1.pn == y.pn && sents(r.steps)[x].1.path == y.path && sents(r.steps)[x].1.epoch == y.epoch && too_old(h, big,
                    pkts(h, big)[q]) implies v.cc.contains_key(y.path) && y.epoch < v.cc[y.path].epoch by {
                    assert(cc0.contains_key(y.path) && y.epoch < cc0[y.path].epoch);
                }
            }
        }
    }
}

/// Unit `i`, of a slot that was there.
#[verifier::spinoff_prover]
proof fn lemma_lasting_next(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        epochs_told(h, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        open_led(run, units, i + 1, c),
        carried(h, cfg, ls, run, units, i, c),
        queue_at(h, run, units, i, c),
        view_lasts(h, cfg, ls, run, units, i, c),
    ensures
        view_lasts(h, cfg, ls, run, units, i + 1, c),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    reveal(view_lasts);
    let p = lemma_unit_grounds(h, cfg, ls, run, units, i, c);
    lemma_unit_head(h, cfg, ls, run, units, i, c);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w.who[c];
    let (e, r, m0, m) = (old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld, old.slots[c].addrs, new.slots[c].addrs);
    let (b, xs) = (fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
    let tx = u is Transmit;
    let o = e.steps.len() as int;
    let big = woven(r, m, tx, o, b, xs);
    let l = ls[j];
    let a = roaded(old, new, c, big, b.len() as int);
    let mad = their_mad(tls(h, cfg, l, b).1);
    assert(ld_ok(r) && o <= p <= r.steps.len()) by {
        reveal(grounds);
    }
    lemma_walk_woven(h, cfg, l, e, r, m, m0, b, p, mad, tx, xs);
    assert(b.len() <= big.len()) by {
        lemma_woven_begins(r, m, tx, o, b, xs);
    }
    lemma_roaded_lasting(h, cfg, l, old, new, c, big, b.len() as int, r);
    if hears(old, u, new, c) {
        assert(open_led(run, units, i + 1, c));
        assert(whole_of(run, units, i + 1)[j] == a);
        assert(epochs_on(h, b, a, e.now_state().v, r.now_state().v, m0));
    }
    lemma_next_tags(h, cfg, l, old, u, new, c, e, r, m, m0, b, big, p, mad, tx, xs);
    assert(lasting_slot(h, cfg, ls[j], a, new.slots[c].q)) by {
        reveal(lasting_slot);
    }
}
/// A connection's view keeps the acts lasting anew, the records the controller has taken tagged.
#[verifier::opaque]
pub open spec fn view_lasts(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> bool {
    let j = led_of(run, units, i).0.who[c];
    &&& lasting_slot(h, cfg, ls[j], whole_of(run, units, i)[j], run[i].slots[c].q)
    &&& taken_tags(h, whole_of(run, units, i)[j], run[i].slots[c].q.h3s.conn.ld)
}

/// The steps of a unit before its first packet: a unit that hears, up to where the frames are heard; another, all of them.
#[verifier::spinoff_prover]
proof fn lemma_unit_calm(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> (p: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        open_led(run, units, i + 1, c),
        ld_ok(run[i + 1].slots[c].q.h3s.conn.ld),
        ({
            let j = led_of(run, units, i).0.who[c];
            lasting_slot(h, cfg, ls[j], whole_of(run, units, i)[j], run[i].slots[c].q)
        }),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            let xs = led_of(run, units, i + 1).0.ls[j].acts.skip(led_of(run, units, i).0.ls[j].acts.len() as int);
            let (e, r) = (run[i].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].q.h3s.conn.ld);
            let mad = ack_tp_in(run[i].slots[c].q.log).mad;
            let o = e.steps.len() as int;
            &&& r.grew(e)
            &&& o <= p <= r.steps.len()
            &&& calm_kinds(r, o, p, mad)
            &&& floors(r)
            &&& named_got(r.now_state(), run[i + 1].slots[c].q.log)
            &&& unpumped(r, p)
            &&& all_said(xs) || p <= stop(r, units[i] is Transmit, o, xs, 0)
            &&& !hears(run[i], units[i], run[i + 1], c) ==> p == r.steps.len() && all_said(xs)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let fs = whole_of(run, units, i);
    lemma_was_open(h, cfg, run, units, i, c);
    lemma_open_any(h, cfg, run, units, i, c);
    let (s, n) = (old.slots[c], new.slots[c]);
    let (e, r, l) = (s.q.h3s.conn.ld, n.q.h3s.conn.ld, ls[j]);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    let o = e.steps.len() as int;
    let mad = ack_tp_in(s.q.log).mad;
    lemma_unit_at(h, cfg, run, units, i);
    lemma_unit_before(h, old, u, new, w, w2, c);
    assert(unit_ok(old, u, new) && unit_turn(old, u) && world_ok(old, w)) by {
        reveal(unit_at);
    }
    lemma_log_good(h, cfg, ls, run, units, i, c);
    lemma_log_good(h, cfg, ls, run, units, i + 1, c);
    assert(floors(e) && named_got(e.now_state(), s.q.log)) by {
        reveal(lasting_slot);
    }
    lemma_good_ordered(s.q);
    if hears(old, u, new, c) {
        assert(s.q.h3s.conn.rs is Some) by {
            lemma_unit_before(h, old, u, new, w, w2, c);
            reveal(unit_at);
            reveal(crate::recs::conn_rec);
            assert(w.who.contains_key(c));
        }
        crate::home_fired::lemma_heard_ran(old, u, new, c);
        assert(!(u is Transmit)) by {
            reveal(hears);
        }
        let p = lemma_calm_heard(s, n, old.last_now);
        assert(marks_in(xs, false, 0) == 0);
        assert(calm_kinds(r, o, p, mad)) by {
            reveal(calm_kinds);
        }
        p
    } else {
        lemma_unit_quiet(old, u, new, c);
        assert(acts_as(w2, acts_next(old, u, new, w))) by {
            reveal(led_next);
        }
        crate::home_unit::lemma_more_quiet(old, u, new, w, w2, c);
        assert(all_said(xs)) by {
            assert forall|v: int| 0 <= v < xs.len() implies even_act(#[trigger] xs[v]) by {
                if !(u is Observe && u->e is Clock) {
                    assert(crate::home_run::sent_or_said(xs[v]));
                }
            }
        }
        lemma_calm_quiet(e, r, s.q.log, mad);
        assert(calm_kinds(r, o, r.steps.len() as int, mad)) by {
            reveal(calm_kinds);
        }
        assert(n.q.log == s.q.log);
        r.steps.len() as int
    }
}


/// The acts a unit that hears nothing adds open nothing and hand TLS nothing.
#[verifier::spinoff_prover]
proof fn lemma_woven_even(r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        all_said(xs),
    ensures
        b.is_prefix_of(woven(r, m, tx, o, b, xs)),
        all_said(woven(r, m, tx, o, b, xs).skip(b.len() as int)),
{
    let n = xs.len() as int;
    lemma_weave_even(r, m, tx, o, b, xs, n);
    let a = weave(r, m, tx, o, b, xs, n);
    let ys = run_acts(r, m, stop(r, tx, o, xs, n), r.steps.len() as int);
    lemma_run_even(r, m, stop(r, tx, o, xs, n), r.steps.len() as int);
    lemma_join_even(b, a, ys);
}

#[verifier::spinoff_prover]
proof fn lemma_weave_even(r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        all_said(xs),
        n <= xs.len(),
    ensures
        b.is_prefix_of(weave(r, m, tx, o, b, xs, n)),
        all_said(weave(r, m, tx, o, b, xs, n).skip(b.len() as int)),
    decreases n,
{
    hide(run_acts);
    hide(nth_mark);
    if n <= 0 {
        assert(b.take(b.len() as int) =~= b);
        assert(b.skip(b.len() as int) =~= Seq::<Act>::empty());
        lemma_run_even(r, m, o, stop(r, tx, o, xs, 0));
        lemma_join_even(b, b, run_acts(r, m, o, stop(r, tx, o, xs, 0)));
    } else {
        let a = weave(r, m, tx, o, b, xs, n - 1);
        lemma_weave_even(r, m, tx, o, b, xs, n - 1);
        let y = xs[n - 1];
        let d = put(a, y);
        assert(b.is_prefix_of(d) && all_said(d.skip(b.len() as int))) by {
            if !is_rec(y) {
                assert(even_act(y));
                assert(even_act(moved(a, y)));
                assert(d.take(b.len() as int) =~= a.take(b.len() as int));
                assert(d.skip(b.len() as int) =~= a.skip(b.len() as int).push(moved(a, y)));
            }
        }
        lemma_run_even(r, m, stop(r, tx, o, xs, n - 1), stop(r, tx, o, xs, n));
        lemma_join_even(b, d, run_acts(r, m, stop(r, tx, o, xs, n - 1), stop(r, tx, o, xs, n)));
    }
}

proof fn lemma_join_even(b: Seq<Act>, a: Seq<Act>, ys: Seq<Act>)
    requires
        b.is_prefix_of(a),
        all_said(a.skip(b.len() as int)),
        all_said(ys),
    ensures
        b.is_prefix_of(join(a, ys)),
        all_said(join(a, ys).skip(b.len() as int)),
{
    lemma_join_begins(b, a, ys);
    let c = join(a, ys);
    assert forall|v: int| 0 <= v < c.skip(b.len() as int).len() implies even_act(#[trigger] c.skip(b.len() as int)[v]) by {
        if b.len() + v < a.len() {
            assert(c.skip(b.len() as int)[v] == a.skip(b.len() as int)[v]);
        } else {
            assert(c.skip(b.len() as int)[v] == ys[b.len() + v - a.len()]);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_run_even(r: LdRun, m: Map<PathId, Addr>, i: int, j: int)
    ensures
        all_said(run_acts(r, m, i, j)),
    decreases j - i,
{
    if !(j <= i || j <= 0 || j > r.steps.len()) {
        lemma_run_even(r, m, i, j - 1);
        assert(run_acts(r, m, j - 1, j - 1) =~= Seq::<Act>::empty());
        lemma_steps_rec(r, m, j - 1, j);
        lemma_rec_even(run_acts(r, m, j - 1, j));
        assert(run_acts(r, m, j - 1, j) =~= step_acts(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, m));
        let a = run_acts(r, m, i, j - 1);
        let ys = step_acts(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, m);
        assert forall|v: int| 0 <= v < (a + ys).len() implies even_act(#[trigger] (a + ys)[v]) by {
            if v >= a.len() {
                assert((a + ys)[v] == ys[v - a.len()]);
            }
        }
    }
}

/// Where the connection is not moved, the acts are as woven.
#[verifier::spinoff_prover]
proof fn lemma_roaded_quiet(h: Seq<Ev>, old: SpecServer, new: SpecServer, c: ConnId, a: Seq<Act>, n: int)
    requires
        0 <= n <= a.len(),
        all_said(a.skip(n)),
    ensures
        roaded(old, new, c, a, n) == a,
{
    lemma_last_opened(a, n);
    let i = last_opened(a, n);
    if i > 0 {
        assert(a[i - 1] == a.skip(n)[i - 1 - n]);
        assert(even_act(a.skip(n)[i - 1 - n]));
    }
    reveal(pathed);
}

/// The act that says where the connection is changes no flight.
proof fn lemma_roaded_flights(h: Seq<Ev>, old: SpecServer, new: SpecServer, c: ConnId, a: Seq<Act>, n: int)
    requires
        0 <= n,
    ensures
        flights(h, roaded(old, new, c, a, n)) == flights(h, a),
{
    if on_road(old, new, c) {
        reveal(pathed);
        lemma_last_opened(a, n);
        let i = last_opened(a, n);
        if i > 0 {
            lemma_turned_decided(h, a, i, road(new, c));
        }
    }
}

/// ... and none of the acts before `n`.
proof fn lemma_roaded_begins(old: SpecServer, new: SpecServer, c: ConnId, b: Seq<Act>, a: Seq<Act>)
    requires
        b.is_prefix_of(a),
    ensures
        b.is_prefix_of(roaded(old, new, c, a, b.len() as int)),
{
    let n = b.len() as int;
    if on_road(old, new, c) {
        reveal(pathed);
        lemma_last_opened(a, n);
        let i = last_opened(a, n);
        if i > 0 {
            let t = turned(a, i, road(new, c));
            assert(t.take(n) =~= a.take(n));
        }
    }
}

/// So it keeps what lasts anew.
#[verifier::spinoff_prover]
proof fn lemma_roaded_lasting(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, new: SpecServer, c: ConnId, a: Seq<Act>, n: int, r: LdRun)
    requires
        0 <= n <= a.len(),
        linked(a, r, r.steps.len() as int),
        all_lasting(h, cfg, l, a),
    ensures
        linked(roaded(old, new, c, a, n), r, r.steps.len() as int),
        all_lasting(h, cfg, l, roaded(old, new, c, a, n)),
{
    if on_road(old, new, c) {
        reveal(pathed);
        lemma_last_opened(a, n);
        let i = last_opened(a, n);
        if i > 0 {
            let to = road(new, c);
            assert(shut(a, i));
            lemma_turned_all_lasting(h, cfg, l, a, i, to);
            lemma_turned_linked(h, cfg, l, a, i, to, r, r.steps.len() as int);
        }
    }
}

/// What the view before a unit gives the walk.
#[verifier::opaque]
pub open spec fn seen_view(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, e: LdRun, r: LdRun, m0: Map<PathId, Addr>) -> bool {
    &&& rtt_told(h, cfg, l, b, e.now_state(), m0)
    &&& tied(sents(e.steps), flights(h, b), m0)
    &&& tags_at(h, b, r, e.now_state().v.cc, e.now_state())
}

/// The addresses of a table are apart (`slot_paths::addrs_apart`), kept shut.
#[verifier::opaque]
pub open spec fn apart_table(m: Map<PathId, Addr>) -> bool {
    addrs_apart(m)
}

/// The tables before and after a unit: each has its paths apart, and the new one begins with the old.
#[verifier::spinoff_prover]
proof fn lemma_unit_tables(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c) && run[i + 1].slots.contains_key(c),
    ensures
        apart_table(run[i].slots[c].addrs),
        apart_table(run[i + 1].slots[c].addrs),
{
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, i);
    crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, i + 1);
    reveal(crate::slot_paths::slots_on_paths);
    reveal(apart_table);
    assert(run[i].slots.dom().contains(c));
    assert(run[i + 1].slots.dom().contains(c));
}

/// What a view says of the round trips is what the table's paths are told.
#[verifier::spinoff_prover]
proof fn lemma_view_rtt(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, s: LdState, m: Map<PathId, Addr>)
    requires
        view_all(h, cfg, l, b, s, m),
        addrs_apart(m),
    ensures
        rtt_told(h, cfg, l, b, s, m),
{
    reveal(rtt_told);
    reveal(addrs_apart);
    assert forall|q: PathId| #[trigger] m.contains_key(q) implies s.v.rtt.contains_key(path_slot(q)) && s.v.cc.contains_key(path_slot(q))
        && s.v.rtt[path_slot(q)] == rtt(h, cfg, l, b, m[q]) by {
        assert(q < 16u64);
        assert(q % 16u64 == q) by (bit_vector)
            requires
                q < 16u64,
        ;
        assert(path_slot(q) == q);
    }
}

/// What recovery has sent after a unit: a unit that hears sent nothing, and every packet left on a path of the old table.
#[verifier::spinoff_prover]
proof fn lemma_unit_sent(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, e: LdRun, r: LdRun, m0: Map<PathId, Addr>, m: Map<PathId, Addr>, fb: Seq<Flown>, fx: Seq<Flown>, heard: bool)
    requires
        ld_ok(r),
        r.grew(e),
        tied(sents(r.steps), fb + fx, m),
        seen_view(h, cfg, l, b, e, r, m0),
        fb == flights(h, b),
        heard ==> fx.len() == 0,
        !heard ==> m == m0,
        apart_table(m0),
    ensures
        sents(e.steps).len() == fb.len(),
        sents(r.steps.take(e.steps.len() as int)).len() == fb.len(),
        heard ==> sents(r.steps) == sents(e.steps),
        forall|z: int| 0 <= z < sents(r.steps).len() ==> m0.contains_key((#[trigger] sents(r.steps)[z]).1.path),
        forall|v: int| 0 <= v <= r.steps.len() ==> batch_known(#[trigger] r.at(v).v, m0),
{
    let o = e.steps.len() as int;
    reveal(apart_table);
    assert(tied(sents(e.steps), fb, m0)) by {
        reveal(seen_view);
    }
    let fs = if heard { fb } else { fb + fx };
    assert(r.steps.take(o) =~= e.steps && o <= r.steps.len()) by {
        reveal(LdRun::grew);
    }
    assert(sents(e.steps).len() == fb.len()) by {
        reveal(tied);
    }
    assert(tied(sents(r.steps), fs, m0)) by {
        reveal(tied);
        if heard {
            assert(fb + fx =~= fb);
            lemma_sents_grow(r.steps, o, r.steps.len() as int);
            assert(r.steps.take(r.steps.len() as int) =~= r.steps);
            assert(sents(r.steps) =~= sents(e.steps));
        }
    }
    if heard {
        assert(sents(r.steps) =~= sents(e.steps)) by {
            assert(fb + fx =~= fb);
            lemma_sents_grow(r.steps, o, r.steps.len() as int);
            assert(r.steps.take(r.steps.len() as int) =~= r.steps);
            reveal(tied);
        }
    }
    assert forall|z: int| 0 <= z < sents(r.steps).len() implies m0.contains_key((#[trigger] sents(r.steps)[z]).1.path) by {
        assert(recorded(sents(r.steps)[z], fs[z], m0)) by {
            reveal(tied);
        }
        let w = choose|w: PathId| #[trigger] m0.contains_key(w) && m0[w] == fs[z].to && quic::api_spec::ld_sent::carries(sents(r.steps)[z], fs[z].p, path_slot(w),
            fs[z].t);
        lemma_own_slot(m0, w);
    }
    assert forall|v: int| 0 <= v <= r.steps.len() implies batch_known(#[trigger] r.at(v).v, m0) by {
        lemma_batch_known(h, r, fs, m0, v);
    }
}

/// The steps of a unit that hears, before the first packet of the frames it heard.
#[verifier::spinoff_prover]
proof fn lemma_calm_heard(s: SpecSlot, n: SpecSlot, t: u64) -> (p: int)
    requires
        heard_on(s.q, n.q, t),
        n.q.h3s.conn.v_phase_spec() is Open,
        ld_ok(n.q.h3s.conn.ld),
        log_good(n.q),
        floors(s.q.h3s.conn.ld),
        named_got(s.q.h3s.conn.ld.now_state(), s.q.log),
    ensures
        ({
            let (e, r) = (s.q.h3s.conn.ld, n.q.h3s.conn.ld);
            let o = e.steps.len() as int;
            let mad = ack_tp_in(s.q.log).mad;
            &&& r.grew(e)
            &&& o <= p <= r.steps.len()
            &&& forall|v: int| o <= v < p ==> {
                &&& !((#[trigger] r.steps[v]).act is Named) && !(r.steps[v].act is Acked) && !(r.steps[v].act is Sample) && !(r.steps[v].act is Reset)
                &&& r.steps[v].act matches LdAct::Pump { mad: x, .. } ==> x == mad
            }
            &&& floors(r)
            &&& named_got(r.now_state(), n.q.log)
            &&& unpumped(r, p)
            &&& p <= nth_mark(r.steps, false, o, 0)
        }),
{
    let (e, r, b) = (s.q.h3s.conn.ld, n.q.h3s.conn.ld, n.q.log);
    let i = s.q.log.len();
    let now = clamped(t, s.q.h3s.conn.now);
    let mad = ack_tp_in(s.q.log).mad;
    let o = e.steps.len() as int;
    assert(log_ext(s.q.log, b));
    let m = choose|m: LdRun| #[trigger] calm(e, m) && log_ran(m, r, b, i, now) && lossless(m, e.steps.len() as int) && mads_by(m, e.steps.len() as int, mad);
    lemma_calm_floors(e, m, r, b, i, now, s.q.log);
    lemma_heard_floors(n.q, m, i, now);
    lemma_grew_trans(e, m, r);
    let p = m.steps.len() as int;
    assert(o <= p <= r.steps.len() && r.steps.take(p) == m.steps) by {
        reveal(LdRun::grew);
    }
    assert forall|v: int| o <= v < p implies {
        &&& !((#[trigger] r.steps[v]).act is Named) && !(r.steps[v].act is Acked) && !(r.steps[v].act is Sample) && !(r.steps[v].act is Reset)
        &&& r.steps[v].act matches LdAct::Pump { mad: x, .. } ==> x == mad
    } by {
        assert(r.steps[v] == r.steps.take(p)[v]);
        assert(m.steps[v] == r.steps[v]);
        assert(!(m.steps[v].act is Named) && !quic::api_spec::ld_named::by_ack(m.steps[v].act) && !(m.steps[v].act is Reset)) by {
            reveal(calm);
        }
        assert(!(r.steps[v].act is Acked) && !(r.steps[v].act is Sample));
        assert(m.steps[v].act matches LdAct::Pump { mad: x, .. } ==> x == mad) by {
            reveal(mads_by);
        }
    }
    assert(unpumped(r, p));
    crate::home_lasting::lemma_no_named(r.steps, o, p);
    p
}

/// ... and of one that hears nothing: all of them.
#[verifier::spinoff_prover]
proof fn lemma_calm_quiet(e: LdRun, r: LdRun, log: Seq<TlsCall>, mad: u64)
    requires
        ld_ok(r),
        calm(e, r),
        floors(e),
        named_got(e.now_state(), log),
        mads_by(r, e.steps.len() as int, mad),
    ensures
        r.grew(e),
        e.steps.len() <= r.steps.len(),
        forall|v: int| e.steps.len() <= v < r.steps.len() ==> {
            &&& !((#[trigger] r.steps[v]).act is Named) && !(r.steps[v].act is Acked) && !(r.steps[v].act is Sample) && !(r.steps[v].act is Reset)
            &&& r.steps[v].act matches LdAct::Pump { mad: x, .. } ==> x == mad
        },
        floors(r),
        named_got(r.now_state(), log),
        unpumped(r, r.steps.len() as int),
{
    let o = e.steps.len() as int;
    assert(r.grew(e) && forall|v: int| o <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Named) && !quic::api_spec::ld_named::by_ack(r.steps[v].act)
        && !(r.steps[v].act is Reset)) by {
        reveal(calm);
    }
    assert(e.steps.len() <= r.steps.len()) by {
        reveal(LdRun::grew);
    }
    assert forall|v: int| o <= v < r.steps.len() implies {
        &&& !((#[trigger] r.steps[v]).act is Named) && !(r.steps[v].act is Acked) && !(r.steps[v].act is Sample) && !(r.steps[v].act is Reset)
        &&& r.steps[v].act matches LdAct::Pump { mad: x, .. } ==> x == mad
    } by {
        assert(!quic::api_spec::ld_named::by_ack(r.steps[v].act));
        assert(r.steps[v].act matches LdAct::Pump { mad: x, .. } ==> x == mad) by {
            reveal(mads_by);
        }
    }
    lemma_floors_on(e, r);
    lemma_named_kept(e, r, log);
}

/// The flights of a unit's acts are those of the view and those it sent, after the view's.
#[verifier::spinoff_prover]
proof fn lemma_unit_flights(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        starts_at(h, r, tx, o, b, xs, m),
    ensures
        flights(h, woven(r, m, tx, o, b, xs)) == flights(h, b) + flights(h, xs),
        b.is_prefix_of(woven(r, m, tx, o, b, xs)),
{
    hide(nth_mark);
    hide(run_acts);
    hide(weave);
    let len = xs.len() as int;
    lemma_judged_weave(h, r, m, tx, o, b, xs, m, len);
    assert(xs.take(len) =~= xs);
    let a = weave(r, m, tx, o, b, xs, len);
    let j = stop(r, tx, o, xs, len);
    let ys = run_acts(r, m, j, r.steps.len() as int);
    lemma_steps_rec(r, m, j, r.steps.len() as int);
    lemma_flights_rec(h, a, ys);
    lemma_woven_begins(r, m, tx, o, b, xs);
    assert(woven(r, m, tx, o, b, xs) == join(a, ys));
}

/// What the view before a unit has, the tags of its records among it.
#[verifier::spinoff_prover]
proof fn lemma_unit_seen(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, j: int, r: LdRun)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        open_led(run, units, i, c),
        j == led_of(run, units, i).0.who[c],
        carried(h, cfg, ls, run, units, i, c),
        queue_at(h, run, units, i, c),
        taken_tags(h, whole_of(run, units, i)[j], run[i].slots[c].q.h3s.conn.ld),
        apart_table(run[i].slots[c].addrs),
        apart_all(pkts(h, whole_of(run, units, i)[j])),
        ld_ok(r),
        r.grew(run[i].slots[c].q.h3s.conn.ld),
    ensures
        seen_view(h, cfg, ls[j], whole_of(run, units, i)[j], run[i].slots[c].q.h3s.conn.ld, r, run[i].slots[c].addrs),
{
    let (b, e, m0) = (whole_of(run, units, i)[j], run[i].slots[c].q.h3s.conn.ld, run[i].slots[c].addrs);
    let l = ls[j];
    assert(view_all(h, cfg, l, b, e.now_state(), m0)) by {
        reveal(carried);
    }
    assert(addrs_apart(m0)) by {
        reveal(apart_table);
    }
    lemma_view_rtt(h, cfg, l, b, e.now_state(), m0);
    assert(queue_ok(h, b, e.now_state(), m0)) by {
        reveal(queue_at);
    }
    lemma_ledger_at(h, cfg, run, units, i, c);
    lemma_view_tags(h, cfg, l, b, r, e, m0);
    assert(tied(sents(e.steps), flights(h, b), m0)) by {
        reveal(ledger);
    }
    reveal(seen_view);
}

/// So the packets of the woven acts are apart, those of the view after being so.
#[verifier::spinoff_prover]
proof fn lemma_big_apart(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, j: int, old: SpecServer, new: SpecServer,
    a: Seq<Act>, b: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 < k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        j == led_of(run, units, k).0.who[c],
        whole_of(run, units, k)[j] == roaded(old, new, c, a, b.len() as int),
        b.is_prefix_of(a),
    ensures
        apart_all(pkts(h, a)),
        apart_all(pkts(h, b)),
{
    hide(server_ok_run);
    hide(roaded);
    hide(led_of);
    hide(whole_of);
    lemma_apart_at_view(h, cfg, run, units, k, c);
    lemma_roaded_pkts(h, old, new, c, a, b.len() as int);
    lemma_begins(h, b, a);
}

/// The addresses of the table stay (`lemma_addrs_on`).
proof fn lemma_unit_tables_on(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        hears(old, u, new, c) || new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        stays(old.slots[c].addrs, new.slots[c].addrs),
{
    lemma_addrs_on(old, u, new, c);
    reveal(stays);
}

/// Every address of `m0` is `m`'s still.
#[verifier::opaque]
pub open spec fn stays(m0: Map<PathId, Addr>, m: Map<PathId, Addr>) -> bool {
    forall|q: PathId| #[trigger] m0.contains_key(q) ==> m.contains_key(q) && m[q] == m0[q]
}

/// `grounds`, from its parts.
#[verifier::spinoff_prover]
proof fn lemma_assemble(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, r: LdRun, m: Map<PathId, Addr>, m0: Map<PathId, Addr>, b: Seq<Act>, big: Seq<Act>, p: int,
    mad: u64, heard: bool)
    requires
        pre_ok(h, cfg, l, e, r, m0, m, b, big, mad, heard),
        e.steps.len() <= p <= r.steps.len(),
        calm_kinds(r, e.steps.len() as int, p, mad),
    ensures
        grounds(h, cfg, l, e, r, m, m0, b, big, p, mad),
        ld_ok(r),
        r.grew(e),
        heard ==> sents(r.steps) == sents(e.steps),
        sents(e.steps).len() == flights(h, b).len(),
{
    let o = e.steps.len() as int;
    reveal(pre_ok);
    reveal(calm_kinds);
    reveal(stays);
    assert forall|v: int| o <= v <= p implies #[trigger] since(r, o, v) by {
        lemma_since_calm(r, o, p, v);
    }
    reveal(grounds);
}

proof fn lemma_pre_mad(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, r: LdRun, m0: Map<PathId, Addr>, m: Map<PathId, Addr>, b: Seq<Act>, big: Seq<Act>, mad: u64,
    heard: bool)
    requires
        pre_ok(h, cfg, l, e, r, m0, m, b, big, mad, heard),
    ensures
        their_mad(tls(h, cfg, l, b).1) == mad,
        ld_ok(r),
{
    reveal(pre_ok);
}

/// The view after a unit that made the slot: the step over no acts at all (RFC 9002 §7.6, a connection's first).
#[verifier::spinoff_prover]
proof fn lemma_lasting_born(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        !led_of(run, units, i).0.who.contains_key(c) && open_led(run, units, i + 1, c),
    ensures
        view_lasts(h, cfg, ls, run, units, i + 1, c),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    lemma_unit_at(h, cfg, run, units, i);
    lemma_judged_upto(h, cfg, run, units, i);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    assert(w2.who.contains_key(c) && new.slots[c].q.h3s.conn.v_phase_spec() is Open);
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    lemma_unit_new(h, old, u, new, w, w2, c);
    let j = w2.who[c];
    assert(j >= w.ls.len()) by {
        reveal(unit_at);
        assert(new.slots.dom().contains(c));
    }
    let q = new.slots[c].q;
    let (r, m) = (q.h3s.conn.ld, new.slots[c].addrs);
    let b = Seq::<Act>::empty();
    let tx = u is Transmit;
    let xs = w2.ls[j].acts.skip(0);
    assert(starts_at(h, r, tx, 0, b, xs, m));
    assert(ld_ok(r)) by {
        reveal(starts_at);
    }
    lemma_log_good(h, cfg, ls, run, units, i + 1, c);
    let o = lemma_accept_says(old, u, new, c);
    lemma_born_len(q.log, u->Datagram_d, u->Datagram_rnd.tls);
    lemma_born_floors(q, o, u->Datagram_now);
    assert(unpumped(r, 0)) by {
        reveal(unpumped_from);
    }
    lemma_next_pathed(h, old, u, new, w, w2, fs, c);
    assert(!on_road(old, new, c)) by {
        assert(!old.slots.dom().contains(c));
        reveal(on_road);
    }
    let a = woven(r, m, tx, 0, b, xs);
    assert(whole_of(run, units, i + 1)[j] == a) by {
        reveal(led_next);
    }
    lemma_bare_woven(h, cfg, ls[j], r, m, tx, xs);
    assert(lasting_slot(h, cfg, ls[j], a, q)) by {
        reveal(lasting_slot);
    }
    assert(taken_tags(h, a, r)) by {
        let v = r.now_state().v;
        let k = r.steps.len() as int;
        assert(r.at(k) == r.now_state());
        if v.backlog.len() > 0 && v.backlog[0].gen == v.space_gen[v.backlog[0].space as int] && v.backlog[0].next > 0 {
            lemma_head_back(r, 0, k);
            assert(r.at(0).v.backlog.len() == 0) by {
                reveal(ld_ok);
            }
        }
        reveal(taken_tags);
    }
    reveal(view_lasts);
}

/// Every open slot keeps `view_lasts` at every view: `lemma_lasting_born` where a unit made it, `lemma_lasting_next` over every other.
#[verifier::spinoff_prover]
proof fn lemma_lasts_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        dg_held(h, cfg, ls, run, units),
        open_carried(h, cfg, ls, run, units),
        epochs_told(h, run, units),
        0 <= k <= units.len(),
        open_led(run, units, k, c),
    ensures
        view_lasts(h, cfg, ls, run, units, k, c),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        assert(led_of(run, units, k).0.who =~= Map::<ConnId, int>::empty());
    } else {
        let i = k - 1;
        lemma_tps_upto(h, cfg, ls, run, units, k);
        if led_of(run, units, i).0.who.contains_key(c) {
            lemma_was_open(h, cfg, run, units, i, c);
            lemma_tps_upto(h, cfg, ls, run, units, i);
            lemma_lasts_upto(h, cfg, ls, run, units, i, c);
            lemma_held_upto(h, cfg, ls, run, units, i);
            lemma_carried_upto(h, cfg, ls, run, units, i, c);
            lemma_lasting_next(h, cfg, ls, run, units, i, c);
        } else {
            lemma_lasting_born(h, cfg, ls, run, units, i, c);
        }
    }
}

/// `lasting_views` of every run, given `epochs_told`.
#[verifier::spinoff_prover]
pub proof fn lemma_lasting_views(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        dg_held(h, cfg, ls, run, units),
        open_carried(h, cfg, ls, run, units),
        epochs_told(h, run, units),
    ensures
        lasting_views(h, cfg, ls, run, units),
{
    hide(server_ok_run);
    assert forall|k: int, c: ConnId| 0 <= k <= units.len() && #[trigger] open_led(run, units, k, c) implies all_lasting(h, cfg, ls[led_of(run, units, k).0.who[c]],
        whole_of(run, units, k)[led_of(run, units, k).0.who[c]]) by {
        lemma_lasts_upto(h, cfg, ls, run, units, k, c);
        reveal(view_lasts);
        reveal(lasting_slot);
    }
}

} // verus!

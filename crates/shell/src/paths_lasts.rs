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
use crate::paths_carry::{lemma_turned_old, lemma_turned_paths, lemma_turned_pkts, shut};
use crate::pathed::{lemma_turned_decided, lemma_turned_last, turned};
use crate::paths_calm::{batch_known, lemma_own_slot, lemma_paths_calm_range};
use crate::paths_counted::lemma_apart_prefix;
use crate::paths_lasting::{lemma_tab_step_lasting, tagged, vouched};
use crate::paths_quiet::{epochs_kept, from_old, same_sent, since};
use crate::paths_run::{lemma_rtt_cong, rtt_told};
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
    }
    assert(sents(r.steps.take(o)).len() == flights(h, b).len()) by {
        reveal(grounds);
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

} // verus!

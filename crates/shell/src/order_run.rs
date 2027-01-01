//! `order_done::done` at every view of every run: by induction over the units, as `paths_all` has `view_all` there. A unit that reads no
//! datagram sends only above every number that a frame named (RFC 9000 §12.3, RFC 9002 §A.3: `largest_acked_packet` is below what is next).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::home_ack::lemma_pkt_flown;
use crate::judged_run::lemma_flights_cat;
use crate::master::*;
use crate::order_done::*;
use crate::quits_told::{lemma_done_dead, lemma_up_back, up};
use crate::paths_fits_run::carried_views;
use crate::act_ok::is_turning;
use crate::gone_latest::lemma_late_grow;
use crate::wrote::lemma_led_step;
use crate::woven::{lemma_wholes_upto, wholes};
use crate::exact::*;
use crate::home_rtt::tps_as;
use crate::paths_all::*;
use crate::paths_born::lemma_born_done;
use crate::paths_carry::carried;
use crate::paths_cases::lemma_heard_is_dg;
use crate::paths_heard::{dg_case, dg_of, lasting_new, lemma_dg_held, lemma_dg_next, pg_queue};
#[cfg(verus_keep_ghost)]
use crate::paths_q_quiet::queue_at;
use crate::paths_lasts::lemma_lasting_views;
use crate::paths_run::{lemma_tps_upto, lemma_was_open, open_led};
use crate::paths_unit::roads_kept;
use crate::fits_run::roaded;
use crate::paths_carry::shut;
use crate::pathed::{last_opened, lemma_last_opened, on_road, pathed, road};
use crate::paths_packet::{ledger, space_tab, view_all};
use crate::paths_quiet::*;
use crate::recs::{flights, recorded, tied};
use crate::ruling::{risen, unnamed};
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::sp;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_above::{above, lemma_sent_above};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::lemma_before;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::lemma_sents_take;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::lemma_rest_range;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, ld_step, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
use quic::datagram::PathId;
use quic::route::ConnId;
use quic::payload::PacketKind;

verus! {

/// A packet sent from step `o` on is of a space that recovery still used at step `o` (RFC 9001 §4.9).
proof fn lemma_sent_in_use(r: LdRun, o: int, n: int, x: int)
    requires
        ld_ok(r),
        0 <= o <= n <= r.steps.len(),
        sents(r.steps.take(o)).len() <= x < sents(r.steps.take(n)).len(),
    ensures
        r.at(o).v.space_gen[sp(sents(r.steps.take(n))[x].0)] == 0,
    decreases n - o,
{
    if o < n {
        lemma_sents_take(r.steps, n - 1);
        let ys = sents(r.steps.take(n - 1));
        if x < ys.len() {
            assert(sents(r.steps.take(n))[x] == ys[x]);
            lemma_sent_in_use(r, o, n - 1, x);
        } else {
            let act = r.steps[n - 1].act;
            assert(act is Sent);
            let k = act->Sent_k;
            assert(ld_step(r.at(n - 1), act, r.steps[n - 1].to)) by {
                reveal(ld_ok);
            }
            assert(sents(r.steps.take(n))[x].0 == k);
            lemma_rest_range(r, o, n - 1, k);
        }
    }
}

/// What recovery has sent since step `o` is above every number that the acts before named (`home_rtt::lemma_risen` on every path).
#[verifier::spinoff_prover]
pub proof fn lemma_risen_tail(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, t: Seq<Act>, r: LdRun, o: int, m0: Map<PathId, Addr>, m: Map<PathId, Addr>)
    requires
        view_all(h, cfg, l, b, r.at(o), m0),
        ld_ok(r),
        0 <= o <= r.steps.len(),
        sents(r.steps.take(o)).len() == flights(h, b).len(),
        tied(sents(r.steps), flights(h, b + t), m),
    ensures
        risen(h, b, t),
{
    let n = r.steps.len() as int;
    let (fs, gs) = (flights(h, b), flights(h, t));
    lemma_flights_cat(h, b, t);
    assert(r.steps.take(n) =~= r.steps);
    reveal(risen);
    assert forall|j: int| 0 <= j < pkts(h, t).len() && (#[trigger] pkts(h, t)[j]).counts implies unnamed(h, b, pkts(h, t)[j]) by {
        let p = pkts(h, t)[j];
        let y = lemma_pkt_flown(h, t, j);
        let v = fs.len() + y;
        assert((fs + gs)[v] == gs[y]);
        assert(sents(r.steps).len() == fs.len() + gs.len() && recorded(sents(r.steps)[v], gs[y], m)) by {
            reveal(tied);
        }
        assert(sents(r.steps)[v].0 == p.k);
        lemma_sent_in_use(r, o, n, v);
        lemma_sent_above(r, o, n, v);
        assert(r.at(o).la[sp(p.k)] == top_named(frames_in(h, b), p.k)) by {
            reveal(crate::paths_packet::space_tab);
            assert(r.at(o).v.space_gen[sp(p.k)] == 0);
        }
    }
}

/// So of a unit that read no datagram.
proof fn lemma_risen_quiet(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, t: Seq<Act>, r: LdRun, o: int, m0: Map<PathId, Addr>, m: Map<PathId, Addr>)
    requires
        view_all(h, cfg, l, b, r.at(o), m0),
        quiet_from(h, b, t, r, o, m),
    ensures
        risen(h, b, t),
{
    assert(ld_ok(r) && 0 <= o <= r.steps.len() && sents(r.steps.take(o)).len() == flights(h, b).len() && tied(sents(r.steps), flights(h, b + t), m)) by {
        reveal(crate::paths_packet::ledger);
    }
    lemma_risen_tail(h, cfg, l, b, t, r, o, m0, m);
}

/// The connection said to be on another path (RFC 9000 §9).
pub proof fn lemma_done_roaded(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, new: SpecServer, c: ConnId, a: Seq<Act>, n: int)
    requires
        0 <= n,
        done(h, cfg, l, a),
    ensures
        done(h, cfg, l, roaded(old, new, c, a, n)),
{
    if on_road(old, new, c) {
        let (from, to) = (road(old, c), road(new, c));
        reveal(pathed);
        lemma_last_opened(a, n);
        let i = last_opened(a, n);
        if pathed(new.hist, a, n, from, to) != a {
            assert(shut(a, i));
            lemma_done_turned(h, cfg, l, a, i, to);
        }
    }
}

/// A unit that reads no datagram keeps it.
pub proof fn lemma_quiet_done(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, t: Seq<Act>, r: LdRun, o: int, m0: Map<PathId, Addr>, m: Map<PathId, Addr>)
    requires
        view_all(h, cfg, l, b, r.at(o), m0),
        quiet_from(h, b, t, r, o, m),
        done(h, cfg, l, b),
    ensures
        done(h, cfg, l, b + t),
{
    lemma_risen_quiet(h, cfg, l, b, t, r, o, m0, m);
    assert forall|v: int| 0 <= v < t.len() implies !((#[trigger] t[v]) is Opened) by {}
    lemma_done_unopened(h, cfg, l, b, t);
}

/// A unit of a slot that was there.
#[verifier::spinoff_prover]
proof fn lemma_done_next(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        dg_held_upto(h, cfg, ls, run, units, i + 1),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        open_led(run, units, i + 1, c),
        carried(h, cfg, ls, run, units, i, c),
        queue_at(h, run, units, i, c),
        done(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
    ensures
        led_of(run, units, i + 1).0.who.contains_key(c),
        done(h, cfg, ls[led_of(run, units, i + 1).0.who[c]], whole_of(run, units, i + 1)[led_of(run, units, i + 1).0.who[c]]),
{
    hide(server_ok_run);
    let j = led_of(run, units, i).0.who[c];
    let (b, e, m) = (whole_of(run, units, i)[j], run[i].slots[c].q.h3s.conn.ld, run[i].slots[c].addrs);
    assert(view_all(h, cfg, ls[j], b, e.now_state(), m)) by {
        reveal(carried);
    }
    lemma_was_open(h, cfg, run, units, i, c);
    if quiet_unit(run, units, i, c) {
        let t = lemma_quiet_start(h, cfg, run, units, i, c);
        let (r, m2) = (run[i + 1].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].addrs);
        lemma_quiet_done(h, cfg, ls[j], b, t, r, e.steps.len() as int, m, m2);
        let g = b + t;
        if whole_of(run, units, i + 1)[j] != g {
            lemma_done_flat(h, cfg, ls[j], g, Act::Path { to: road(run[i + 1], c) });
        }
    } else {
        lemma_heard_is_dg(h, cfg, run, units, i, c);
        let g = dg_of(cfg, ls, run, units, h, i, c);
        assert(roads_kept(g) && lasting_new(h, cfg, ls, run, units, i, c)) by {
            reveal(dg_held_upto);
        }
        assert(pg_queue(h, run, units, i, c)) by {
            reveal(queue_at);
        }
        lemma_dg_held(h, cfg, ls, run, units, i, c);
        let a = lemma_dg_next(h, cfg, ls, run, units, i, c);
        lemma_done_roaded(h, cfg, ls[j], run[i], run[i + 1], c, a, b.len() as int);
    }
}

/// Every open slot at every view has nothing decided left undone, now and before each earlier turning act.
#[verifier::spinoff_prover]
pub proof fn lemma_done_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        dg_held(h, cfg, ls, run, units),
        open_carried(h, cfg, ls, run, units),
        0 <= k <= units.len(),
        open_led(run, units, k, c),
    ensures
        done(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        assert(led_of(run, units, k).0.who =~= Map::<ConnId, int>::empty());
    } else {
        let i = k - 1;
        if led_of(run, units, i).0.who.contains_key(c) {
            lemma_was_open(h, cfg, run, units, i, c);
            lemma_done_upto(h, cfg, ls, run, units, i, c);
            lemma_lasting_views(h, cfg, ls, run, units);
            lemma_paths_carried(h, cfg, ls, run, units);
            lemma_tps_upto(h, cfg, ls, run, units, i);
            lemma_tps_upto(h, cfg, ls, run, units, k);
            lemma_news(h, cfg, ls, run, units, k);
            lemma_held_upto(h, cfg, ls, run, units, k);
            lemma_done_next(h, cfg, ls, run, units, i, c);
        } else {
            lemma_born_done(h, cfg, ls[led_of(run, units, k).0.who[c]], run, units, i, c);
        }
    }
}

/// Unit `i` is not one that, neither a transmit nor a timer, leaves no open connection leading life `j` where one did before it.
pub open spec fn keeps_done(run: Seq<SpecServer>, units: Seq<Unit>, j: int, i: int) -> bool {
    !(units[i] is Transmit) && !(units[i] is Timer) && up(run, units, i, j) ==> up(run, units, i + 1, j)
}

/// View `k` shows act `n` of life `j`: its slot `c` was open at view `k0`, and since then only a transmit or a timer has closed the
/// connection, if anything has.
pub open spec fn viewed_at(run: Seq<SpecServer>, units: Seq<Unit>, j: int, n: int, k0: int, k: int, c: ConnId) -> bool {
    &&& 0 <= k0 <= k <= units.len()
    &&& open_led(run, units, k0, c)
    &&& led_of(run, units, k0).0.who[c] == j
    &&& forall|i: int| k0 <= i < k ==> #[trigger] keeps_done(run, units, j, i)
    &&& 0 <= j < whole_of(run, units, k0).len()
    // the act after them too, before which they have all done
    &&& n <= whole_of(run, units, k)[j].len() && n < whole_of(run, units, units.len() as int)[j].len()
}

/// Some view of the run shows it.
pub open spec fn viewed(run: Seq<SpecServer>, units: Seq<Unit>, j: int, n: int) -> bool {
    exists|k0: int, k: int, c: ConnId| #[trigger] viewed_at(run, units, j, n, k0, k, c)
}

/// `done` at each such view.
#[verifier::spinoff_prover]
proof fn lemma_done_since(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, j: int, k0: int, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        dg_held(h, cfg, ls, run, units),
        open_carried(h, cfg, ls, run, units),
        0 <= k0 <= k <= units.len(),
        open_led(run, units, k0, c),
        led_of(run, units, k0).0.who[c] == j,
        forall|i: int| k0 <= i < k ==> #[trigger] keeps_done(run, units, j, i),
        0 <= j < whole_of(run, units, k0).len(),
    ensures
        0 <= j < whole_of(run, units, k).len(),
        done(h, cfg, ls[j], whole_of(run, units, k)[j]),
    decreases k,
{
    hide(server_ok_run);
    lemma_acts_go_on(h, cfg, run, units, k0, k, j);
    if k == k0 {
        lemma_done_upto(h, cfg, ls, run, units, k, c);
    } else {
        let i = k - 1;
        lemma_done_since(h, cfg, ls, run, units, j, k0, i, c);
        assert(keeps_done(run, units, j, i));
        lemma_lasting_views(h, cfg, ls, run, units);
        lemma_paths_carried(h, cfg, ls, run, units);
        lemma_tps_upto(h, cfg, ls, run, units, i);
        lemma_acts_go_on(h, cfg, run, units, k0, i, j);
        assert(0 <= j < led_of(run, units, i).0.ls.len() && j < led_of(run, units, k).0.ls.len()) by {
            lemma_wholes_upto(h, cfg, run, units, i, i);
            lemma_wholes_upto(h, cfg, run, units, k, k);
            reveal(wholes);
        }
        if up(run, units, k, j) {
            let d = lemma_up_back(h, cfg, run, units, i, j);
            lemma_tps_upto(h, cfg, ls, run, units, k);
            lemma_news(h, cfg, ls, run, units, k);
            lemma_held_upto(h, cfg, ls, run, units, k);
            lemma_done_next(h, cfg, ls, run, units, i, d);
        } else {
            assert(carried_views(h, cfg, ls, run, units)) by {
                reveal(carried_views);
            }
            lemma_done_dead(h, cfg, ls, run, units, i, j);
        }
    }
}

/// The acts of a life go on from view to view.
proof fn lemma_acts_go_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, m: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= m <= units.len(),
        0 <= j < whole_of(run, units, k).len(),
    ensures
        j < whole_of(run, units, m).len(),
        whole_of(run, units, k)[j].is_prefix_of(whole_of(run, units, m)[j]),
    decreases m - k,
{
    if k < m {
        lemma_acts_go_on(h, cfg, run, units, k, m - 1, j);
        let (a, b) = (whole_of(run, units, m - 1), whole_of(run, units, m));
        lemma_wholes_upto(h, cfg, run, units, m - 1, m - 1);
        lemma_wholes_upto(h, cfg, run, units, m, m);
        lemma_led_step(h, cfg, run, units, m - 1);
        assert(a.len() == led_of(run, units, m - 1).0.ls.len() && b.len() == led_of(run, units, m).0.ls.len()) by {
            reveal(wholes);
        }
        lemma_late_grow(h, cfg, run, units, m - 1, j);
    }
}

/// The acts of a view that shows act `n`: all is done after them, and the life's whole acts go on from them.
#[verifier::spinoff_prover]
proof fn lemma_viewed_done(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, j: int, n: int) -> (a: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        dg_held(h, cfg, ls, run, units),
        open_carried(h, cfg, ls, run, units),
        viewed(run, units, j, n),
        0 <= j < ls.len(),
    ensures
        done(h, cfg, ls[j], a),
        a.is_prefix_of(whole_of(run, units, units.len() as int)[j]),
        n <= a.len(),
        n < whole_of(run, units, units.len() as int)[j].len(),
{
    hide(server_ok_run);
    let (k0, k, c) = choose|k0: int, k: int, c: ConnId| #[trigger] viewed_at(run, units, j, n, k0, k, c);
    assert(viewed_at(run, units, j, n, k0, k, c));
    lemma_done_since(h, cfg, ls, run, units, j, k0, k, c);
    lemma_acts_go_on(h, cfg, run, units, k, units.len() as int, j);
    whole_of(run, units, k)[j]
}

/// `done` of the acts `a` says so of each turning act in them, and of the one after them, whatever comes after.
#[verifier::spinoff_prover]
proof fn lemma_done_prefix(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, n: int)
    requires
        done(h, cfg, l, a),
        a.is_prefix_of(b),
        0 <= n <= a.len(),
        n < b.len(),
        is_turning(b[n]),
    ensures
        settled(h, cfg, l, b.take(n)),
{
    hide(settled);
    assert(a.take(n) =~= b.take(n));
    if n < a.len() {
        assert(a[n] == b[n]);
        lemma_done_settled(h, cfg, l, a, n);
    } else {
        assert(a.take(n) =~= a);
        crate::order_done::lemma_done_end(h, cfg, l, a);
    }
}

/// So before each turning act that a view shows, everything that the last packet decided is done.
#[verifier::spinoff_prover]
pub proof fn lemma_viewed_settled(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, j: int, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        dg_held(h, cfg, ls, run, units),
        open_carried(h, cfg, ls, run, units),
        viewed(run, units, j, n),
        0 <= n,
        0 <= j < ls.len(),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        is_turning(ls[j].acts[n]),
    ensures
        settled(h, cfg, ls[j], ls[j].acts.take(n)),
{
    hide(server_ok_run);
    hide(viewed);
    hide(settled);
    let a = lemma_viewed_done(h, cfg, ls, run, units, j, n);
    let b = ls[j].acts;
    assert(a.is_prefix_of(b) && n <= a.len() && n < b.len());
    lemma_done_prefix(h, cfg, ls[j], a, b, n);
}

} // verus!

//! The round trip over a run (`lemma_home_rtt`): at every view, what the whole acts of a life give (`master::rtt`) is what its connection's
//! loss recovery has, as long as every datagram that came for the life came from one address and none brought a PATH_RESPONSE.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::acked_run::lemma_acks_count;
use crate::exact::*;
use crate::fated::*;
use crate::heard::*;
use crate::h3_told::*;
use crate::came::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::outs::*;
use crate::pathed::*;
use crate::wrote::*;
use crate::home::*;
use crate::home_ack::*;
use crate::home_full::{goes_on, lemma_on_put_all, lemma_on_woven, puts_all, steps_all};
use crate::home_log::*;
use crate::home_run::*;
use crate::home_unit::*;
use crate::home_tally::{lemma_spaces, lemma_tally_upto, spaces_told, tally_at, tally_slot};
use crate::late::{given_too, probes_waited};
use crate::probes::{evicts_between, lemma_evicts_unsent, lemma_fired_roomed, lemma_sent_evicts, lemma_woven_probing, roomed};
use crate::home_fired::{lemma_heard_ran, lemma_timer_acts, lemma_view_tls};
use crate::home_tally::lemma_born_ran;
use quic::api_spec::ld_gone::paired;
use quic::api_spec::ld_late::{lemma_unfired_none, lost_by, mads_by, unfired};
use quictls::qsg::went::timed_by;
use quic::api::ld_timer::LdEnv;
use crate::decided::{agrees, all_judged, sent_by};
use crate::judged_run::*;
use crate::master::*;
use crate::priced::*;
use crate::recs::*;
use crate::ruling::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use crate::woven::step_acts;
use crate::recs::acts_in;
use quic::api::recovery::AckTp;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{rtt_init, sp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_above::lemma_sent_above;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::lemma_sents_grow;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_named::{acks, lemma_nameds_on, nameds};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::given_up;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_gone::gone_told;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_rtt::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{clamped, ld_ok, lemma_grew_refl, lemma_grew_trans, sents};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState, LdStep};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::*;
use quic::datagram::{PathId, SpecOutPacket, SpecPlain};
use quic::codes::KEY_UPDATE_ERROR;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::{acts_ok, got_from, got_ok, may_follow, may_take};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_heard::{born_by, log_by};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_held::log_ext;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_tls::{answers, lemma_answered_at, ran_ok, tls_fold};
#[cfg(verus_keep_ghost)]
use quictls::qsg::went::*;
use quictls::glue::TlsCall;

#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::rec_at::rec_at;
use quic::route::{CidUpdate, ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quictls::api::{qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_heard::stashed;
use quic::h3s_event::AppEvent;
use quic::h3_server_api::SendError;
use quic::api_spec::conn_view::SpecConn;

verus! {

/// Life `j` stayed at `x`: each datagram that came for it is from there, and it opened no PATH_RESPONSE.
#[verifier::opaque]
pub open spec fn stayed(h: Seq<Ev>, w: World, j: int, x: Addr) -> bool {
    &&& homebody(h, w.ls[j].acts, x)
    &&& forall|at: int| #[trigger] w.owner.contains_key(at) && w.owner[at] == j && h[at] is Recv ==> ev_peer(h[at]) == x
}

/// `ls` are the lives `w` has, later.
pub open spec fn tps_as(w: World, ls: Seq<Life>) -> bool {
    w.ls.len() <= ls.len() && forall|j: int| 0 <= j < w.ls.len() ==> (#[trigger] w.ls[j]).tp == ls[j].tp
}

/// At a view: the slot of a life that stayed, its connection open, has its acts' round trip; `ls` are the lives at the end.
#[verifier::opaque]
pub open spec fn home_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, s: SpecServer, w: World, fs: Seq<Seq<Act>>, x: Addr) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) && s.slots[c].q.h3s.conn.v_phase_spec() is Open && stayed(h, w, w.who[c], x) ==> home_slot(
        h,
        cfg,
        ls[w.who[c]],
        s.slots[c],
        fs[w.who[c]],
        s.last_now,
        x,
    )
}

/// It stayed before, too.
#[verifier::spinoff_prover]
pub proof fn lemma_stayed_back(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int, x: Addr)
    requires
        world_ok(old, w),
        grows(w.ls, w2.ls),
        acts_as(w2, acts_next(old, u, new, w)),
        0 <= j < w.ls.len(),
        stayed(h, w2, j, x),
    ensures
        stayed(h, w, j, x),
{
    reveal(stayed);
    assert(life_grows(w.ls[j], w2.ls[j]));
    lemma_home_take(h, w.ls[j].acts, w2.ls[j].acts, x);
    lemma_moved(old, u, new, w);
    assert forall|at: int| #[trigger] w.owner.contains_key(at) && w.owner[at] == j && h[at] is Recv implies ev_peer(h[at]) == x by {
        reveal(moved_next);
        assert(0 <= at < old.hist.len());
        assert(w2.owner.contains_key(at) && w2.owner[at] == j);
    }
}

/// The whole life `fs[j]` of a life `j` that stayed at `x` has its connection there all along.
#[verifier::opaque]
pub open spec fn at_home(h: Seq<Ev>, w: World, fs: Seq<Seq<Act>>) -> bool {
    forall|j: int, x: Addr| 0 <= j < fs.len() && #[trigger] stayed(h, w, j, x) ==> homebody(h, fs[j], x)
}

/// What `whole_next` puts into the life of an open slot.
pub proof fn lemma_next_pathed(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let j = w2.who[c];
            let (b, n) = if j < w.ls.len() { (fs[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
            let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
            let a = woven(new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, u is Transmit, o, b, w2.ls[j].acts.skip(n));
            whole_next(old, u, new, w, w2, fs)[j] == if on_road(old, new, c) {
                pathed(new.hist, a, b.len() as int, road(old, c), road(new, c))
            } else {
                a
            }
        }),
{
    lemma_leads(old, u, new, w, w2, h, c);
    reveal(whole_next);
}

/// ... whose client stayed at `x`: its connection did too.
#[verifier::spinoff_prover]
pub proof fn lemma_next_woven(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, w2, w2.who[c], x),
    ensures
        ({
            let j = w2.who[c];
            let (b, n) = if j < w.ls.len() { (fs[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
            let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
            whole_next(old, u, new, w, w2, fs)[j] == woven(new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, u is Transmit, o, b, w2.ls[j].acts.skip(n))
        }),
{
    lemma_next_pathed(h, old, u, new, w, w2, fs, c);
    let (j, r, m) = (w2.who[c], new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    if on_road(old, new, c) {
        assert(w.who.contains_key(c)) by {
            reveal(unit_at);
            assert(old.slots.dom().contains(c));
        }
        lemma_same_who(h, old, u, new, w, w2, c);
        lemma_unit_before(h, old, u, new, w, w2, c);
        lemma_road_home(h, old, u, new, w, w2, c, x);
        let (b, n, o) = (fs[j], w.ls[j].acts.len() as int, old.slots[c].q.h3s.conn.ld.steps.len() as int);
        let xs = w2.ls[j].acts.skip(n);
        assert(homebody(h, xs, x)) by {
            reveal(stayed);
            lemma_home_skip(h, w2.ls[j].acts, n, x);
        }
        assert(0 <= o <= r.steps.len()) by {
            reveal(LdRun::grew);
        }
        lemma_woven_home(h, r, m, u is Transmit, o, b, xs, x);
        let a = woven(r, m, u is Transmit, o, b, xs);
        lemma_acts_new(h, old, u, new, w, w2, j);
        lemma_woven_in(r, m, u is Transmit, o, b, xs, new.hist);
        reveal(goes_on);
        assert forall|i: int| 0 <= i < a.len() && b.len() <= i && (#[trigger] a[i]) is Opened implies ev_peer(new.hist[a[i]->Opened_at]) == x by {
            let at = a[i]->Opened_at;
            assert(home_act(h, a[i], x));
            assert(takes(a[i], at));
            assert(new.hist.is_prefix_of(h)) by {
                reveal(unit_at);
            }
            assert(h.take(new.hist.len() as int)[at] == h[at]);
        }
        lemma_pathed_home(new.hist, a, b.len() as int, x);
    }
}

/// A slot of a life that stayed at `x` sends there, before the unit and after it.
#[verifier::spinoff_prover]
proof fn lemma_road_home(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        w.who.contains_key(c) && w2.who.contains_key(c),
        w2.who[c] == w.who[c],
        stayed(h, w2, w2.who[c], x),
        on_road(old, new, c),
    ensures
        road(old, c) == x,
        road(new, c) == x,
{
    reveal(unit_at);
    reveal(stayed);
    assert(old.slots.dom().contains(c) && new.slots.dom().contains(c));
    reveal(roads_known);
    let i = choose|at: int| #[trigger] road_came(old.hist, w, w.who[c], at, road(old, c));
    let j = choose|at: int| #[trigger] road_came(new.hist, w2, w2.who[c], at, road(new, c));
    assert(w.owner.dom().contains(i));
    assert(w2.owner.contains_key(i) && w2.owner[i] == w2.who[c]);
    assert(w2.owner.contains_key(j));
    assert(new.hist.take(old.hist.len() as int)[i] == new.hist[i]);
    assert(h.take(new.hist.len() as int)[i] == h[i] && h.take(new.hist.len() as int)[j] == h[j]);
}

/// The acts woven after `b` are at home where the unit's are.
pub proof fn lemma_woven_home(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, x: Addr)
    requires
        0 <= o <= r.steps.len(),
        homebody(h, xs, x),
    ensures
        goes_on(b, woven(r, m, tx, o, b, xs), |y: Act| home_act(h, y, x)),
{
    let q = |y: Act| home_act(h, y, x);
    lemma_steps_home(h, r, m, o, x);
    assert(puts_all(xs, q)) by {
        reveal(puts_all);
        reveal(homebody);
        assert forall|i: int, a: Seq<Act>| 0 <= i < xs.len() && !is_rec(xs[i]) implies q(#[trigger] moved(a, xs[i])) by {
            assert(home_act(h, xs[i], x));
        }
    }
    lemma_on_woven(r, m, tx, o, b, xs, q);
}

proof fn lemma_steps_home(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, o: int, x: Addr)
    ensures
        steps_all(r, m, o, |y: Act| home_act(h, y, x)),
{
    reveal(steps_all);
    let q = |y: Act| home_act(h, y, x);
    assert forall|v: int, y: Act| o <= v < r.steps.len() && #[trigger] step_acts(r.at(v), r.steps[v].act, r.steps[v].to, m).contains(y) implies q(y) by {
        let ys = step_acts(r.at(v), r.steps[v].act, r.steps[v].to, m);
        lemma_step_rec(r.at(v), r.steps[v].act, r.steps[v].to, m);
        let i = choose|i: int| 0 <= i < ys.len() && ys[i] == y;
        assert(is_rec(ys[i]) && !(ys[i] is Path));
    }
}

/// The datagrams that they take are in the history.
pub proof fn lemma_woven_in(r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, g: Seq<Ev>)
    requires
        0 <= o <= r.steps.len(),
        acts_in(g, xs),
    ensures
        goes_on(b, woven(r, m, tx, o, b, xs), |y: Act| y is Opened ==> 0 <= y->Opened_at < g.len()),
{
    let q = |y: Act| y is Opened ==> 0 <= y->Opened_at < g.len();
    assert(steps_all(r, m, o, q)) by {
        reveal(steps_all);
        assert forall|v: int, y: Act| o <= v < r.steps.len() && #[trigger] step_acts(r.at(v), r.steps[v].act, r.steps[v].to, m).contains(y) implies q(y) by {
            let ys = step_acts(r.at(v), r.steps[v].act, r.steps[v].to, m);
            lemma_step_rec(r.at(v), r.steps[v].act, r.steps[v].to, m);
            let i = choose|i: int| 0 <= i < ys.len() && ys[i] == y;
            assert(is_rec(ys[i]));
        }
    }
    assert(puts_all(xs, q)) by {
        reveal(puts_all);
        assert forall|i: int, a: Seq<Act>| 0 <= i < xs.len() && !is_rec(xs[i]) implies q(#[trigger] moved(a, xs[i])) by {
            if xs[i] is Opened {
                assert(takes(xs[i], xs[i]->Opened_at));
            }
        }
    }
    lemma_on_woven(r, m, tx, o, b, xs, q);
}

pub proof fn lemma_acts_new(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int)
    requires
        unit_at(h, old, u, new, w, w2),
        0 <= j < w.ls.len() <= w2.ls.len(),
    ensures
        acts_in(new.hist, w2.ls[j].acts.skip(w.ls[j].acts.len() as int)),
{
    reveal(unit_at);
    assert(life_grows(w.ls[j], w2.ls[j]));
    let n = w.ls[j].acts.len() as int;
    let (a, xs) = (w2.ls[j].acts, w2.ls[j].acts.skip(n));
    lemma_owned_in(new, w2, j);
    assert forall|i: int, at: int| 0 <= i < xs.len() && #[trigger] takes(xs[i], at) implies 0 <= at < new.hist.len() by {
        assert(xs[i] == a[n + i]);
        assert(takes(a[n + i], at));
    }
}

/// At every view a life that stayed has its connection at home.
pub proof fn lemma_at_home(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        at_home(h, led_of(run, units, k).0, whole_of(run, units, k)),
    decreases k,
{
    hide(server_ok_run);
    let (w2, gs) = (led_of(run, units, k).0, whole_of(run, units, k));
    if k == 0 {
        reveal(at_home);
    } else {
        let i = k - 1;
        let (old, u, new) = (run[i], units[i], run[k]);
        let (w, fs) = (led_of(run, units, i).0, whole_of(run, units, i));
        lemma_at_home(h, cfg, run, units, i);
        lemma_unit_at(h, cfg, run, units, i);
        lemma_judged_upto(h, cfg, run, units, i);
        lemma_wholes_upto(h, cfg, run, units, i, k);
        lemma_wholes_upto(h, cfg, run, units, i, i);
        assert(acts_as(w2, acts_next(old, u, new, w))) by {
            reveal(led_next);
        }
        assert forall|j: int, x: Addr| 0 <= j < gs.len() && #[trigger] stayed(h, w2, j, x) implies homebody(h, gs[j], x) by {
            assert(gs.len() == w2.ls.len() && fs.len() == w.ls.len()) by {
                reveal(wholes);
            }
            lemma_life_home(h, old, u, new, w, w2, fs, j, x);
        }
        reveal(at_home);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_life_home(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, j: int, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        judged_at(h, old, w, fs),
        wholes(w.ls, fs),
        at_home(h, w, fs),
        acts_as(w2, acts_next(old, u, new, w)),
        0 <= j < w2.ls.len(),
        stayed(h, w2, j, x),
    ensures
        homebody(h, whole_next(old, u, new, w, w2, fs)[j], x),
{
    let (b, n) = if j < w.ls.len() { (fs[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
    let xs = w2.ls[j].acts.skip(n);
    let g = whole_next(old, u, new, w, w2, fs)[j];
    let q = |y: Act| home_act(h, y, x);
    assert(world_ok(old, w) && grows(w.ls, w2.ls)) by {
        reveal(unit_at);
    }
    assert(homebody(h, b, x)) by {
        if j < w.ls.len() {
            lemma_stayed_back(h, old, u, new, w, w2, j, x);
            assert(fs.len() == w.ls.len()) by {
                reveal(wholes);
            }
            reveal(at_home);
        } else {
            reveal(homebody);
        }
    }
    assert(homebody(h, xs, x)) by {
        reveal(stayed);
        assert(n <= w2.ls[j].acts.len()) by {
            if j < w.ls.len() {
                assert(life_grows(w.ls[j], w2.ls[j]));
            }
        }
        lemma_home_skip(h, w2.ls[j].acts, n, x);
    }
    assert(goes_on(b, g, q)) by {
        if led(w2, j) && new.slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open {
            let c = leader(w2, j);
            assert(w2.who.contains_key(c) && w2.who[c] == j);
            let (r, m) = (new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
            let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
            lemma_open_starts(h, old, u, new, w, w2, fs, c);
            assert(ld_ok(r) && 0 <= o <= r.steps.len()) by {
                reveal(starts_at);
            }
            lemma_next_woven(h, old, u, new, w, w2, fs, c, x);
            lemma_woven_home(h, r, m, u is Transmit, o, b, xs, x);
        } else {
            assert(g == put_all(b, xs)) by {
                reveal(whole_next);
            }
            assert(puts_all(xs, q)) by {
                reveal(puts_all);
                reveal(homebody);
                assert forall|i: int, a: Seq<Act>| 0 <= i < xs.len() && !is_rec(xs[i]) implies q(#[trigger] moved(a, xs[i])) by {
                    assert(home_act(h, xs[i], x));
                }
            }
            lemma_on_put_all(b, xs, q);
        }
    }
    reveal(homebody);
    reveal(goes_on);
    assert forall|i: int| 0 <= i < g.len() implies home_act(h, #[trigger] g[i], x) by {
        if i < b.len() {
            assert(g.take(b.len() as int)[i] == b[i]);
        } else {
            assert(q(g[i]));
        }
    }
}

/// Where TLS's draw is, in the whole history.
pub proof fn lemma_drew_in(h: Seq<Ev>, old: SpecServer, u: Unit, rnd: SpecRand)
    requires
        old.hist.is_prefix_of(h),
        old.hist.len() > 0 && old.hist[0] is Start,
        unit_turn(old, u),
        u is Datagram && u->Datagram_rnd == rnd || u is Pump && u->Pump_rnd == rnd,
    ensures
        tls_rand(h, draw_ix(old.hist)) == rnd.tls,
{
    let at = choose|at: (int, int)| #[trigger] drew_at(old.hist, u, at);
    lemma_drew_tls(old.hist, u, at, rnd);
    lemma_turn_at(old.hist, u, at);
    lemma_draw_ix(old.hist, at.0);
    assert(old.hist[at.0] == h[at.0]);
}

/// A slot that stayed leads the life it led.
pub proof fn lemma_same_who(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        w.who.contains_key(c) && w2.who.contains_key(c),
    ensures
        w2.who[c] == w.who[c],
        0 <= w.who[c] < w.ls.len() <= w2.ls.len(),
        w.ls[w.who[c]].acts.len() <= w2.ls[w.who[c]].acts.len(),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.hist.is_prefix_of(h) && new.hist.is_prefix_of(h) && old.hist.is_prefix_of(new.hist),
        conn_rec(old.hist, w.ls[w.who[c]].acts, old.slots[c].q.h3s.conn, old.slots[c].addrs, old.last_now),
{
    reveal(unit_at);
    assert(life_grows(w.ls[w.who[c]], w2.ls[w.who[c]]));
    assert(new.slots.dom().contains(c));
    assert(old.slots.dom().contains(c));
    let (e, f) = (old.hist, new.hist);
    assert(h.take(e.len() as int) =~= f.take(e.len() as int));
}

/// Reads and answers send nothing.
proof fn lemma_starts_said(h: Seq<Ev>, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, ss: Seq<Act>, m: Map<PathId, Addr>)
    requires
        starts_at(h, r, false, o, b, xs + ss, m),
        forall|v: int| 0 <= v < ss.len() ==> is_said(#[trigger] ss[v]),
    ensures
        starts_at(h, r, false, o, b, xs, m),
    decreases ss.len(),
{
    if ss.len() == 0 {
        assert(xs + ss =~= xs);
    } else {
        let zs = ss.drop_last();
        assert((xs + ss).drop_last() =~= xs + zs);
        assert(is_said(ss[ss.len() - 1]) && (xs + ss).last() == ss[ss.len() - 1]);
        assert(flights(h, xs + ss) =~= flights(h, xs + zs));
        assert(starts_at(h, r, false, o, b, xs + zs, m)) by {
            reveal(starts_at);
        }
        assert forall|v: int| 0 <= v < zs.len() implies is_said(#[trigger] zs[v]) by {
            assert(zs[v] == ss[v]);
        }
        lemma_starts_said(h, r, o, b, xs, zs, m);
    }
}

/// The life had stayed before a unit that it stayed through.
proof fn lemma_heard_back(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        0 <= j < w.ls.len() <= w2.ls.len(),
        stayed(h, w2, j, x),
    ensures
        stayed(h, w, j, x),
{
    assert(w.owner.submap_of(w2.owner) && life_grows(w.ls[j], w2.ls[j])) by {
        reveal(unit_at);
    }
    reveal(stayed);
    lemma_home_take(h, w.ls[j].acts, w2.ls[j].acts, x);
    assert forall|at: int| #[trigger] w.owner.contains_key(at) && w.owner[at] == j && h[at] is Recv implies ev_peer(h[at]) == x by {
        lemma_sub(w.owner, w2.owner, at);
    }
}

/// All that `lemma_heard_slot` needs that does not depend on which unit heard.
#[verifier::spinoff_prover]
proof fn lemma_heard_on(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId,
    x: Addr, at: int, d: Option<Seq<u8>>, rt: Seq<u8>, ss: Seq<Act>)
    requires
        unit_at(h, old, u, new, w, w2),
        seen_at(h, cfg, old, w, fs),
        tps_as(w2, ls) && w.ls.len() <= w2.ls.len(),
        w.who.contains_key(c) && w2.who.contains_key(c),
        w2.ls[w.who[c]].tp == w.ls[w.who[c]].tp,
        stayed(h, w2, w2.who[c], x),
        given_too(h, cfg, ls[w.who[c]], fs[w.who[c]], old.slots[c].q.h3s.conn.ld.now_state()),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(u is Transmit),
        unfired(new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int),
        home_slot(h, cfg, ls[w.who[c]], old.slots[c], fs[w.who[c]], old.last_now, x),
        heard_on(old.slots[c].q, new.slots[c].q, old.last_now),
        lone(new.slots[c].q, 0),
        one_addr(new.slots[c].addrs, 0, x),
        rx_stepped(old.slots[c].q, new.slots[c].q, d, rt),
        tls_rand(h, draw_ix(old.hist)) == rt,
        w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int) == heard_more(
            w.ls[w.who[c]],
            old.slots[c].q.log,
            new.slots[c].q.log,
            at,
            draw_ix(old.hist),
        ) + ss,
        forall|v: int| 0 <= v < ss.len() ==> is_said(#[trigger] ss[v]),
    ensures
        home_slot(h, cfg, ls[w.who[c]], new.slots[c], whole_next(old, u, new, w, w2, fs)[w.who[c]], old.last_now, x),
{
    let j = w.who[c];
    let (a, l, m) = (fs[j], ls[j], w2.ls[j]);
    let xs = m.acts.skip(w.ls[j].acts.len() as int);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    assert(0 <= j < w2.ls.len() && w2.who[c] == j && w.ls[j].acts.len() <= m.acts.len()) by {
        lemma_same_who(h, old, u, new, w, w2, c);
    }
    lemma_unit_before(h, old, u, new, w, w2, c);
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    lemma_next_woven(h, old, u, new, w, w2, fs, c, x);
    assert(homebody(h, m.acts, x)) by {
        reveal(stayed);
    }
    lemma_heard_back(h, old, u, new, w, w2, j, x);
    lemma_whole_flights(h, w.ls, fs, j);
    lemma_unit_acts(h, old, u, new, w, w2, j);
    lemma_home_skip(h, m.acts, w.ls[j].acts.len() as int, x);
    assert(m.acts.take(w.ls[j].acts.len() as int) =~= w.ls[j].acts);
    assert(world_ok(old, w) && old.hist.is_prefix_of(h) && rec_at(p.h3s.conn, old.last_now)) by {
        reveal(unit_at);
        reveal(conn_rec);
        let (e, f) = (old.hist, new.hist);
        assert(h.take(e.len() as int) =~= f.take(e.len() as int));
    }
    lemma_before_unit(h, cfg, l, old, w, fs, c, x);
    let ys = heard_more(w.ls[j], p.log, q.log, at, draw_ix(old.hist));
    let o = p.h3s.conn.ld.steps.len() as int;
    lemma_starts_said(h, q.h3s.conn.ld, o, a, ys, ss, new.slots[c].addrs);
    lemma_home_skip(h, xs, ys.len() as int, x);
    assert(xs.take(ys.len() as int) =~= ys);
    lemma_heard_slot(h, cfg, l, old.slots[c], new.slots[c], a, ys, old.last_now, x, at, draw_ix(old.hist), w.ls[j].acts.len(), d, rt);
    lemma_said_slot(h, cfg, l, new.slots[c], o, a, ys, ss, old.last_now, x);
}

/// A slot that was there.
#[verifier::spinoff_prover]
proof fn lemma_next_on(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        seen_at(h, cfg, old, w, fs),
        tps_as(w2, ls) && w.ls.len() <= w2.ls.len(),
        home_at(h, cfg, ls, old, w, fs, x),
        tally_at(h, cfg, ls, old, w, fs),
        acts_as(w2, acts_next(old, u, new, w)),
        old.hist.len() > 0 && old.hist[0] is Start,
        w.who.contains_key(c) && w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, w2, w2.who[c], x),
    ensures
        !hears(old, u, new, c) ==> lost_priced(h, cfg, ls[w.who[c]], woven(new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, u is Transmit, old.slots[c].q.h3s.conn.ld.steps.len() as int,
            fs[w.who[c]], w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int)), new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int,
            new.slots[c].q.h3s.conn.ld.steps.len() as int, 0, x),
        home_slot(h, cfg, ls[w2.who[c]], new.slots[c], whole_next(old, u, new, w, w2, fs)[w2.who[c]], new.last_now, x),
{
    let j = w.who[c];
    let (a, s) = (fs[j], old.slots[c]);
    lemma_same_who(h, old, u, new, w, w2, c);
    lemma_unit_before(h, old, u, new, w, w2, c);
    assert(unit_ok(old, u, new) && unit_turn(old, u) && world_ok(old, w) && grows(w.ls, w2.ls)) by {
        reveal(unit_at);
    }
    lemma_stayed_back(h, old, u, new, w, w2, j, x);
    assert(home_slot(h, cfg, ls[j], s, a, old.last_now, x)) by {
        reveal(home_at);
    }
    assert(lone(s.q, 0) && one_addr(s.addrs, 0, x)) by {
        reveal(home_slot);
    }
    assert(old.hist.is_prefix_of(h) && w.ls[j].tp == ls[j].tp) by {
        assert(life_grows(w.ls[j], w2.ls[j]));
    }
    lemma_tally_use(h, cfg, ls, old, w, fs, c);
    if hears(old, u, new, c) {
        lemma_hears_on(h, cfg, ls, old, u, new, w, w2, fs, c, x);
    } else {
        assert(ack_tp_in(s.q.log).mad == their_mad(tls(h, cfg, ls[j], a).1)) by {
            lemma_view_tls(h, cfg, ls[j], old, w, fs, c, x);
        }
        lemma_quiets_on(h, cfg, ls, old, u, new, w, w2, fs, c, x);
    }
}

/// At a view, loss recovery gave up the spaces the acts discarded.
pub proof fn lemma_tally_use(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, s: SpecServer, w: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        seen_at(h, cfg, s, w, fs),
        world_ok(s, w),
        s.hist.is_prefix_of(h),
        tally_at(h, cfg, ls, s, w, fs),
        w.who.contains_key(c),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
        ls[w.who[c]].tp == w.ls[w.who[c]].tp,
    ensures
        given_too(h, cfg, ls[w.who[c]], fs[w.who[c]], s.slots[c].q.h3s.conn.ld.now_state()),
        spaces_told(h, cfg, ls[w.who[c]], fs[w.who[c]], s.slots[c].q.h3s.conn.ld),
{
    let l = ls[w.who[c]];
    assert(gone_told(s.slots[c].q) && !given_up(s.slots[c].q.h3s.conn.ld.now_state(), PacketKind::OneRtt)) by {
        reveal(tally_at);
        reveal(tally_slot);
    }
    lemma_spaces(h, cfg, l, s, w, fs, c);
    reveal(spaces_told);
    reveal(given_too);
}

/// A transmit lets no PTO expire, and gives a packet up only between its datagrams.
#[verifier::spinoff_prover]
proof fn lemma_quiet_sent(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, a: Seq<Act>, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        unit_ok(old, u, new),
        world_ok(old, w),
        u is Transmit,
        acts_as(w2, acts_next(old, u, new, w)),
        w.who.contains_key(c) && w2.who.contains_key(c) && w2.who[c] == w.who[c],
        0 <= w.who[c] < w.ls.len() && w.who[c] < w2.ls.len(),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        sents(old.slots[c].q.h3s.conn.ld.steps).len() == flights(h, a).len(),
    ensures
        unfired(new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int),
        evicts_between(h, new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int, a,
            w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int)),
{
    let j = w.who[c];
    let (s, n) = (old.slots[c], new.slots[c]);
    let (slot, now) = (u->Transmit_slot, u->Transmit_now);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    if slot == c {
        assert(recs_told(old, w) && now == old.last_now && old.hist.is_prefix_of(new.hist)) by {
            reveal(unit_at);
        }
        assert(conn_rec(old.hist, w.ls[w.who[c]].acts, s.q.h3s.conn, s.addrs, old.last_now));
        assert(acts_rec(old.hist, w.ls[j].acts));
        lemma_owned_in(old, w, j);
        let gs = crate::sealed::unit_gens(old, c, now, new);
        lemma_sent_evicts(h, old, c, now, new, w.ls[j].acts, a, gs);
        let ys = sent_acts(old.hist.len() as int, s.q, n.q, new.hist.len() - old.hist.len(), gs);
        assert(w2.ls[j].acts == w.ls[j].acts + ys) by {
            lemma_moved(old, u, new, w);
            reveal(moved_next);
        }
        assert(xs =~= ys);
    } else {
        let (e, o) = (s.q.h3s.conn.ld, s.q.h3s.conn.ld.steps.len() as int);
        assert(n.q.h3s.conn.ld == e);
        lemma_unfired_none(e, o);
    }
}

/// A unit that does not hear for slot `c` keeps the probes owed and gives no packet up without room.
#[verifier::spinoff_prover]
proof fn lemma_quiet_roomed(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        unit_ok(old, u, new),
        world_ok(old, w),
        !(u is Observe && u->e is Clock),
        judged_at(h, old, w, fs),
        wholes(w.ls, fs),
        !hears(old, u, new, c),
        acts_as(w2, acts_next(old, u, new, w)),
        w.who.contains_key(c) && w2.who.contains_key(c) && w2.who[c] == w.who[c],
        0 <= w.who[c] < w.ls.len(),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        fs[w.who[c]].len() > 0,
        probes_waited(h, cfg, l, fs[w.who[c]], old.slots[c].q.h3s.conn.ld.now_state()),
        given_too(h, cfg, l, fs[w.who[c]], old.slots[c].q.h3s.conn.ld.now_state()),
    ensures
        roomed(h, cfg, l, new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, u is Transmit, old.slots[c].q.h3s.conn.ld.steps.len() as int, fs[w.who[c]],
            w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int)),
{
    let j = w.who[c];
    let a = fs[j];
    let (s, n) = (old.slots[c], new.slots[c]);
    let (e, r) = (s.q.h3s.conn.ld, n.q.h3s.conn.ld);
    let o = e.steps.len() as int;
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    lemma_unit_before(h, old, u, new, w, w2, c);
    lemma_whole_flights(h, w.ls, fs, j);
    lemma_more_quiet(old, u, new, w, w2, c);
    lemma_unit_quiet(old, u, new, c);
    assert(o <= r.steps.len()) by {
        reveal(LdRun::grew);
    }
    assert(0 <= j < w2.ls.len()) by {
        lemma_same_who(h, old, u, new, w, w2, c);
    }
    assert(ld_ok(r) && all_judged(h, a) && agrees(a, r, o) && tied(sents(r.steps), flights(h, a) + flights(h, xs), n.addrs)) by {
        reveal(starts_at);
    }
    assert(r.steps.take(o) =~= e.steps && r.at(o) == e.now_state()) by {
        reveal(LdRun::grew);
    }
    assert(sents(r.steps.take(o)).len() == flights(h, a).len());
    lemma_unit_acts(h, old, u, new, w, w2, j);
    if u is Transmit {
        lemma_quiet_sent(h, old, u, new, w, w2, a, c);
        lemma_woven_probing(h, cfg, l, r, n.addrs, true, o, a, xs);
    } else if unfired(r, o) {
        lemma_evicts_unsent(h, r, o, a, xs, n.addrs);
        lemma_woven_probing(h, cfg, l, r, n.addrs, false, o, a, xs);
    } else {
        reveal(fired_right);
        let env = choose|env: LdEnv| #[trigger] timed_by(s.q, n.q, env);
        lemma_timer_acts(e, r, env, n.q.h3s.conn.now);
        let fl = flights(h, a) + flights(h, xs);
        assert(fl =~= flights(h, a));
        assert(flights(h, a).is_prefix_of(fl)) by {
            assert(fl.take(fl.len() as int) =~= fl);
        }
        assert(sent_by(h, a, r, o, fl, n.addrs));
        lemma_fired_roomed(h, cfg, l, r, n.addrs, o, a, xs, fl);
    }
}

/// A tick.
#[verifier::spinoff_prover]
proof fn lemma_quiets_tick(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, a: Seq<Act>, xs: Seq<Act>, c: ConnId, x: Addr)
    requires
        unit_ok(old, u, new),
        u is Observe && u->e is Clock,
        new.hist.is_prefix_of(h),
        old.slots.contains_key(c),
        home_slot(h, cfg, l, old.slots[c], a, old.last_now, x),
        xs == seq![Act::Tick { at: old.hist.len() as int }],
    ensures
        lost_priced(h, cfg, l, woven(new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, u is Transmit, old.slots[c].q.h3s.conn.ld.steps.len() as int, a, xs),
            new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int, new.slots[c].q.h3s.conn.ld.steps.len() as int, 0, x),
        ({
            let (s, n) = (old.slots[c], new.slots[c]);
            home_slot(h, cfg, l, n, woven(n.q.h3s.conn.ld, n.addrs, u is Transmit, s.q.h3s.conn.ld.steps.len() as int, a, xs), new.last_now, x)
        }),
{
    lemma_quiet_now(old, u, new);
    assert(h[old.hist.len() as int] == new.hist[old.hist.len() as int]);
    lemma_tick_slot(h, cfg, l, old.slots[c], a, old.hist.len() as int, old.last_now, x);
    let (s, n) = (old.slots[c], new.slots[c]);
    let o = s.q.h3s.conn.ld.steps.len() as int;
    assert(n == s);
    lemma_lost_none(h, cfg, l, woven(n.q.h3s.conn.ld, n.addrs, u is Transmit, o, a, xs), n.q.h3s.conn.ld, o, n.q.h3s.conn.ld.steps.len() as int, 0, x);
}

proof fn lemma_quiets_starts(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        judged_at(h, old, w, fs),
        wholes(w.ls, fs),
        w.who.contains_key(c) && w2.who.contains_key(c) && w2.who[c] == w.who[c],
        0 <= w.who[c] < w.ls.len(),
        old.slots.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let j = w.who[c];
            starts_at(h, new.slots[c].q.h3s.conn.ld, u is Transmit, old.slots[c].q.h3s.conn.ld.steps.len() as int, fs[j],
                w2.ls[j].acts.skip(w.ls[j].acts.len() as int), new.slots[c].addrs)
        }),
{
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
}

proof fn lemma_quiets_mads(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, m: u64)
    requires
        unit_ok(old, u, new),
        !hears(old, u, new, c),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        ack_tp_in(old.slots[c].q.log).mad == m,
    ensures
        mads_by(new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int, m),
{
    lemma_unit_quiet(old, u, new, c);
}

/// What a quiet unit leaves of the slot.
proof fn lemma_quiets_parts(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        !hears(old, u, new, c),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let (s, n) = (old.slots[c], new.slots[c]);
            let o = s.q.h3s.conn.ld.steps.len() as int;
            &&& n.q.h3s.conn.ld.grew(s.q.h3s.conn.ld)
            &&& hushed(n.q.h3s.conn.ld, o)
            &&& lost_by(n.q.h3s.conn.ld, o, n.q.h3s.conn.now)
            &&& lone(s.q, 0) ==> lone(n.q, 0)
            &&& n.addrs == s.addrs
        }),
{
    lemma_unit_quiet(old, u, new, c);
}

/// ... by steps, with no tick.
/// What the steps of a quiet unit, and its datagrams, are to the slot.
#[verifier::spinoff_prover]
proof fn lemma_quiets_facts(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        unit_ok(old, u, new),
        world_ok(old, w),
        new.hist.is_prefix_of(h),
        judged_at(h, old, w, fs),
        wholes(w.ls, fs),
        !hears(old, u, new, c),
        !(u is Observe && u->e is Clock),
        acts_as(w2, acts_next(old, u, new, w)),
        w.who.contains_key(c) && w2.who.contains_key(c) && w2.who[c] == w.who[c],
        0 <= w.who[c] < w.ls.len(),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        home_slot(h, cfg, ls[w.who[c]], old.slots[c], fs[w.who[c]], old.last_now, x),
        lone(old.slots[c].q, 0) && one_addr(old.slots[c].addrs, 0, x),
        given_too(h, cfg, ls[w.who[c]], fs[w.who[c]], old.slots[c].q.h3s.conn.ld.now_state()),
        stayed(h, w2, w2.who[c], x),
        ack_tp_in(old.slots[c].q.log).mad == their_mad(tls(h, cfg, ls[w.who[c]], fs[w.who[c]]).1),
    ensures
        ({
            let j = w.who[c];
            let (s, n) = (old.slots[c], new.slots[c]);
            let (a, l) = (fs[j], ls[j]);
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            let r = n.q.h3s.conn.ld;
            let o = s.q.h3s.conn.ld.steps.len() as int;
            &&& new.last_now == old.last_now
            &&& ld_ok(r)
            &&& all_sent_or_said(xs)
            &&& risen(h, a, xs)
            &&& tied(sents(r.steps), flights(h, a) + flights(h, xs), n.addrs)
            &&& n.q.h3s.conn.now <= old.last_now
            &&& given_too(h, cfg, l, a, s.q.h3s.conn.ld.now_state())
            &&& roomed(h, cfg, l, r, n.addrs, u is Transmit, o, a, xs)
            &&& starts_at(h, r, u is Transmit, o, a, xs, n.addrs)
        }),
{
    let j = w.who[c];
    let (a, l) = (fs[j], ls[j]);
    let (s, n) = (old.slots[c], new.slots[c]);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    lemma_quiet_now(old, u, new);
    lemma_more_quiet(old, u, new, w, w2, c);
    assert(all_sent_or_said(xs)) by {
        reveal(all_sent_or_said);
    }
    assert(ld_ok(n.q.h3s.conn.ld)) by {
        lemma_open_starts(h, old, u, new, w, w2, fs, c);
        reveal(starts_at);
    }
    assert(a.len() > 0 && probes_waited(h, cfg, l, a, s.q.h3s.conn.ld.now_state())) by {
        reveal(home_slot);
    }
    lemma_quiet_roomed(h, cfg, l, old, u, new, w, w2, fs, c);
    lemma_unit_risen(h, cfg, ls, old, u, new, w, w2, fs, c, x);
    lemma_unit_tied(h, old, u, new, w, w2, fs, c);
    lemma_quiets_starts(h, old, u, new, w, w2, fs, c);
}

#[verifier::spinoff_prover]
proof fn lemma_quiets_run(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        unit_ok(old, u, new),
        world_ok(old, w),
        new.hist.is_prefix_of(h),
        judged_at(h, old, w, fs),
        wholes(w.ls, fs),
        !hears(old, u, new, c),
        !(u is Observe && u->e is Clock),
        acts_as(w2, acts_next(old, u, new, w)),
        w.who.contains_key(c) && w2.who.contains_key(c) && w2.who[c] == w.who[c],
        0 <= w.who[c] < w.ls.len(),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        home_slot(h, cfg, ls[w.who[c]], old.slots[c], fs[w.who[c]], old.last_now, x),
        lone(old.slots[c].q, 0) && one_addr(old.slots[c].addrs, 0, x),
        given_too(h, cfg, ls[w.who[c]], fs[w.who[c]], old.slots[c].q.h3s.conn.ld.now_state()),
        stayed(h, w2, w2.who[c], x),
        ack_tp_in(old.slots[c].q.log).mad == their_mad(tls(h, cfg, ls[w.who[c]], fs[w.who[c]]).1),
    ensures
        lost_priced(h, cfg, ls[w.who[c]], woven(new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, u is Transmit, old.slots[c].q.h3s.conn.ld.steps.len() as int, fs[w.who[c]], w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int)),
            new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int, new.slots[c].q.h3s.conn.ld.steps.len() as int, 0, x),
        ({
            let j = w.who[c];
            let (s, n) = (old.slots[c], new.slots[c]);
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            home_slot(h, cfg, ls[j], n, woven(n.q.h3s.conn.ld, n.addrs, u is Transmit, s.q.h3s.conn.ld.steps.len() as int, fs[j], xs), new.last_now, x)
        }),
{
    let j = w.who[c];
    let (a, l) = (fs[j], ls[j]);
    let (s, n) = (old.slots[c], new.slots[c]);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    lemma_quiets_facts(h, cfg, ls, old, u, new, w, w2, fs, c, x);
    lemma_quiets_parts(old, u, new, c);
    lemma_quiets_mads(old, u, new, c, their_mad(tls(h, cfg, l, a).1));
    lemma_quiet_slot(h, cfg, l, s, n, a, xs, u is Transmit, old.last_now, x);
}

#[verifier::spinoff_prover]
proof fn lemma_quiets_on(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        unit_ok(old, u, new),
        world_ok(old, w),
        new.hist.is_prefix_of(h),
        judged_at(h, old, w, fs),
        wholes(w.ls, fs),
        !hears(old, u, new, c),
        acts_as(w2, acts_next(old, u, new, w)),
        w.who.contains_key(c) && w2.who.contains_key(c) && w2.who[c] == w.who[c],
        0 <= w.who[c] < w.ls.len(),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        home_slot(h, cfg, ls[w.who[c]], old.slots[c], fs[w.who[c]], old.last_now, x),
        lone(old.slots[c].q, 0) && one_addr(old.slots[c].addrs, 0, x),
        given_too(h, cfg, ls[w.who[c]], fs[w.who[c]], old.slots[c].q.h3s.conn.ld.now_state()),
        stayed(h, w2, w2.who[c], x),
        ack_tp_in(old.slots[c].q.log).mad == their_mad(tls(h, cfg, ls[w.who[c]], fs[w.who[c]]).1),
    ensures
        lost_priced(h, cfg, ls[w.who[c]], woven(new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, u is Transmit, old.slots[c].q.h3s.conn.ld.steps.len() as int, fs[w.who[c]], w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int)),
            new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int, new.slots[c].q.h3s.conn.ld.steps.len() as int, 0, x),
        home_slot(h, cfg, ls[w2.who[c]], new.slots[c], whole_next(old, u, new, w, w2, fs)[w2.who[c]], new.last_now, x),
{
    let j = w.who[c];
    let (a, l) = (fs[j], ls[j]);
    let (s, n) = (old.slots[c], new.slots[c]);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    lemma_quiet_now(old, u, new);
    lemma_next_woven(h, old, u, new, w, w2, fs, c, x);
    lemma_more_quiet(old, u, new, w, w2, c);
    if u is Observe && u->e is Clock {
        lemma_quiets_tick(h, cfg, l, old, u, new, a, xs, c, x);
    } else {
        lemma_quiets_run(h, cfg, ls, old, u, new, w, w2, fs, c, x);
    }
    assert(home_slot(h, cfg, l, n, woven(n.q.h3s.conn.ld, n.addrs, u is Transmit, s.q.h3s.conn.ld.steps.len() as int, a, xs), new.last_now, x));
}

/// What the slot has sent, and when it was last called.
#[verifier::spinoff_prover]
proof fn lemma_unit_tied(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        judged_at(h, old, w, fs),
        wholes(w.ls, fs),
        w.who.contains_key(c) && w2.who.contains_key(c) && w2.who[c] == w.who[c],
        0 <= w.who[c] < w.ls.len(),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let j = w.who[c];
            let n = new.slots[c];
            &&& tied(sents(n.q.h3s.conn.ld.steps), flights(h, fs[j]) + flights(h, w2.ls[j].acts.skip(w.ls[j].acts.len() as int)), n.addrs)
            &&& n.q.h3s.conn.now <= new.last_now
        }),
{
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    let xs = w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int);
    assert(tied(sents(new.slots[c].q.h3s.conn.ld.steps), flights(h, fs[w.who[c]]) + flights(h, xs), new.slots[c].addrs)) by {
        reveal(starts_at);
    }
    assert(recs_told(new, w2)) by {
        reveal(unit_at);
    }
    assert(conn_rec(new.hist, w2.ls[w2.who[c]].acts, new.slots[c].q.h3s.conn, new.slots[c].addrs, new.last_now));
    reveal(conn_rec);
}

/// `lemma_risen` of the unit.
proof fn lemma_unit_risen(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        judged_at(h, old, w, fs),
        wholes(w.ls, fs),
        w.who.contains_key(c) && w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        home_slot(h, cfg, ls[w.who[c]], old.slots[c], fs[w.who[c]], old.last_now, x),
    ensures
        risen(h, fs[w.who[c]], w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int)),
{
    let j = w.who[c];
    let (a, xs) = (fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
    lemma_unit_before(h, old, u, new, w, w2, c);
    lemma_whole_flights(h, w.ls, fs, j);
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    let e = old.slots[c].q.h3s.conn.ld;
    assert(sync(h, cfg, ls[j], a, e.now_state(), 0, x)) by {
        reveal(home_slot);
    }
    lemma_risen(h, cfg, ls[j], e, new.slots[c].q.h3s.conn.ld, u is Transmit, a, xs, new.slots[c].addrs, x);
}

/// What a unit sent has numbers above every one named before it.
pub proof fn lemma_risen(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, r: LdRun, tx: bool, a: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, x: Addr)
    requires
        sync(h, cfg, l, a, e.now_state(), 0, x),
        r.grew(e),
        starts_at(h, r, tx, e.steps.len() as int, a, xs, m),
        sents(e.steps).len() == flights(h, a).len(),
    ensures
        risen(h, a, xs),
{
    let (o, n) = (e.steps.len() as int, r.steps.len() as int);
    let fs = flights(h, a);
    assert(ld_ok(r) && tied(sents(r.steps), fs + flights(h, xs), m) && o <= n) by {
        reveal(starts_at);
    }
    assert(r.at(o) == e.now_state() && r.steps.take(o) =~= e.steps) by {
        reveal(LdRun::grew);
    }
    assert(r.steps.take(o) =~= e.steps);
    assert(r.steps.take(n) =~= r.steps);
    reveal(risen);
    assert forall|j: int| 0 <= j < pkts(h, xs).len() && (#[trigger] pkts(h, xs)[j]).counts implies unnamed(h, a, pkts(h, xs)[j]) by {
        let p = pkts(h, xs)[j];
        let y = lemma_pkt_flown(h, xs, j);
        let v = fs.len() + y;
        assert((fs + flights(h, xs))[v] == flights(h, xs)[y]);
        assert(sents(r.steps).len() == fs.len() + flights(h, xs).len() && recorded(sents(r.steps)[v], flights(h, xs)[y], m)) by {
            reveal(tied);
        }
        lemma_sent_above(r, o, n, v);
        assert(r.at(o).la[sp(p.k)] == top_named(frames_in(h, a), p.k)) by {
            reveal(sync);
        }
    }
}

/// Only the clock's reading moves the time.
pub proof fn lemma_quiet_now(old: SpecServer, u: Unit, new: SpecServer)
    requires
        unit_ok(old, u, new),
    ensures
        if u is Observe && u->e is Clock {
            new.last_now == ev_now(u->e) && new.hist == old.hist.push(u->e) && new.slots == old.slots
        } else {
            new.last_now == old.last_now
        },
{
}

#[verifier::spinoff_prover]
proof fn lemma_hears_on(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        unit_ok(old, u, new),
        unit_turn(old, u),
        world_ok(old, w),
        old.hist.is_prefix_of(h),
        new.hist.is_prefix_of(h),
        seen_at(h, cfg, old, w, fs),
        tps_as(w2, ls) && w.ls.len() <= w2.ls.len(),
        hears(old, u, new, c),
        acts_as(w2, acts_next(old, u, new, w)),
        old.hist.len() > 0 && old.hist[0] is Start,
        w.who.contains_key(c) && w2.who.contains_key(c) && w2.who[c] == w.who[c],
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, w2, w2.who[c], x),
        conn_rec(old.hist, w.ls[w.who[c]].acts, old.slots[c].q.h3s.conn, old.slots[c].addrs, old.last_now),
        home_slot(h, cfg, ls[w.who[c]], old.slots[c], fs[w.who[c]], old.last_now, x),
        lone(old.slots[c].q, 0) && one_addr(old.slots[c].addrs, 0, x),
        given_too(h, cfg, ls[w.who[c]], fs[w.who[c]], old.slots[c].q.h3s.conn.ld.now_state()),
    ensures
        home_slot(h, cfg, ls[w2.who[c]], new.slots[c], whole_next(old, u, new, w, w2, fs)[w2.who[c]], new.last_now, x),
{
    let j = w.who[c];
    let n = old.hist.len() as int;
    let ss = lemma_more_heard(old, u, new, w, w2, c);
    lemma_quiet_now(old, u, new);
    assert(homebody(h, w2.ls[j].acts, x)) by {
        reveal(stayed);
    }
    assert(old.slots[c].q.h3s.conn.rs is Some) by {
        reveal(conn_rec);
    }
    assert(ld_ok(new.slots[c].q.h3s.conn.ld)) by {
        lemma_open_starts(h, old, u, new, w, w2, fs, c);
        reveal(starts_at);
    }
    lemma_heard_ran(old, u, new, c);
    reveal(hears);
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            assert(from == x) by {
                reveal(stayed);
                lemma_moved(old, u, new, w);
                reveal(moved_next);
                assert(new.hist[n] == h[n]);
                assert(w2.owner.contains_key(n) && w2.owner[n] == j);
            }
            lemma_drew_in(h, old, u, rnd);
            lemma_dgram_heard(old, c, d, from, now, rnd, new);
            lemma_heard_on(h, cfg, ls, old, u, new, w, w2, fs, c, x, n, Some(d), rnd.tls, ss);
        },
        Unit::Pump { now, rnd } => {
            lemma_pumped_is(old, u, new);
            let (e, ev, prog) = pumped(old, u, new);
            lemma_drew_in(h, old, u, rnd);
            lemma_went_pump(old.slots[c].q, now, rnd, new.slots[c].q, ev, prog);
            lemma_pump_rx(old.slots[c].q, now, rnd, new.slots[c].q, ev, prog);
            lemma_heard_on(h, cfg, ls, old, u, new, w, w2, fs, c, x, stash_ix(old.hist, w.owner, j, old.slots[c]), stashed(old.slots[c].q), rnd.tls, ss);
        },
        _ => {},
    }
}

/// A slot made by the datagram.
#[verifier::spinoff_prover]
proof fn lemma_next_born(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        seen_at(h, cfg, old, w, fs),
        tps_as(w2, ls) && w.ls.len() <= w2.ls.len(),
        acts_as(w2, acts_next(old, u, new, w)),
        old.hist.len() > 0 && old.hist[0] is Start,
        !w.who.contains_key(c) && w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, w2, w2.who[c], x),
    ensures
        home_slot(h, cfg, ls[w2.who[c]], new.slots[c], whole_next(old, u, new, w, w2, fs)[w2.who[c]], new.last_now, x),
{
    hide(unit_ok);
    let j = w2.who[c];
    let q = new.slots[c].q;
    let ys = log_acts(q.log, 1, q.log.len() as int, old.hist.len() as int, draw_ix(old.hist), 0);
    let ss = lemma_born_place(h, old, u, new, w, w2, c, x);
    let o = lemma_accept_says(old, u, new, c);
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    lemma_next_woven(h, old, u, new, w, w2, fs, c, x);
    assert(w2.ls[j].acts.skip(0) =~= w2.ls[j].acts);
    assert(ls[j].tp == w2.ls[j].tp && old.cfg == cfg);
    assert(ld_ok(new.slots[c].q.h3s.conn.ld)) by {
        reveal(starts_at);
    }
    let m = lemma_born_ran(h, old, u, new, w, w2, c);
    assert(unfired(new.slots[c].q.h3s.conn.ld, 0)) by {
        reveal(paired);
        reveal(unfired);
    }
    lemma_born_said(
        h,
        cfg,
        ls[j],
        new.slots[c],
        o,
        ys,
        ss,
        old.last_now,
        x,
        old.hist.len() as int,
        draw_ix(old.hist),
        u->Datagram_d,
        u->Datagram_rnd.tls,
    );
}

/// Where and when the slot was made, and its acts.
#[verifier::spinoff_prover]
pub proof fn lemma_born_place(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, x: Addr) -> (ss: Seq<Act>)
    requires
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        old.hist.len() > 0 && old.hist[0] is Start,
        !w.who.contains_key(c) && w2.who.contains_key(c),
        stayed(h, w2, w2.who[c], x),
    ensures
        unit_ok(old, u, new),
        new.slots.contains_key(c) && !old.slots.contains_key(c),
        u is Datagram && u->Datagram_now == old.last_now && new.last_now == old.last_now,
        ({
            let (n, q, l) = (old.hist.len() as int, new.slots[c].q, w2.ls[w2.who[c]]);
            &&& w2.who[c] == w.ls.len() && w2.who[c] < w2.ls.len()
            &&& l.acts == log_acts(q.log, 1, q.log.len() as int, n, draw_ix(old.hist), 0) + ss
            &&& homebody(h, l.acts, x)
            &&& l.tp == q.tls.tp && q.tls.cfg == old.cfg.chains
            &&& ev_now(h[n]) == old.last_now
        }),
        one_addr(new.slots[c].addrs, 0, x),
        tls_rand(h, draw_ix(old.hist)) == u->Datagram_rnd.tls,
        forall|v: int| 0 <= v < ss.len() ==> is_said(#[trigger] ss[v]),
{
    let n = old.hist.len() as int;
    lemma_unit_new(h, old, u, new, w, w2, c);
    lemma_quiet_now(old, u, new);
    lemma_born_is(old, u, new, w, c);
    let (d, now, rk, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    let ss = lemma_born_acts(old, u, new, w, w2, c);
    assert(new.hist[n] == h[n]);
    reveal(stayed);
    lemma_drew_in(h, old, u, u->Datagram_rnd);
    ss
}

/// What the unit that made slot `c` says of its connection.
pub proof fn lemma_accept_says(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> (o: LdRun)
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c) && !old.slots.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        u is Datagram,
        ({
            let q = new.slots[c].q;
            &&& o.steps.len() == 0
            &&& log_ran(o, q.h3s.conn.ld, q.log, 1, u->Datagram_now)
            &&& lone(q, 0)
            &&& acts_ok(q.tls.cfg, q.tls.tp, q.log)
            &&& ran_ok(q.log, q.tls)
            &&& born_by(q.log, u->Datagram_d, u->Datagram_rnd.tls)
        }),
{
    let q = new.slots[c].q;
    let (d, now, rk, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    let o = quictls::qsg::rans::lemma_ran_accept(d, 0, now, rk, tp, q, ev);
    lemma_went_accept(d, 0, now, rk, tp, q, ev);
    lemma_accept_rx(d, 0, now, rk, tp, q, ev);
    o
}

/// What the run says of a unit that made slot `c`.
pub proof fn lemma_unit_new(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        !w.who.contains_key(c) && w2.who.contains_key(c),
    ensures
        unit_ok(old, u, new) && unit_turn(old, u),
        old.hist.is_prefix_of(h) && new.hist.is_prefix_of(h),
        new.slots.contains_key(c) && !old.slots.contains_key(c),
{
    reveal(unit_at);
    let (e, f) = (old.hist, new.hist);
    assert(h.take(e.len() as int) =~= f.take(e.len() as int));
    assert(new.slots.dom().contains(c));
    assert(!old.slots.dom().contains(c));
}

/// `lemma_born_slot`, with what HTTP/3 then read and answered.
proof fn lemma_born_said(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: SpecSlot, o: LdRun, ys: Seq<Act>, ss: Seq<Act>, t: u64, x: Addr, at: int, rd: int,
    d: Seq<u8>, rt: Seq<u8>)
    requires
        n.q.h3s.conn.v_phase_spec() is Open,
        o.steps.len() == 0,
        log_ran(o, n.q.h3s.conn.ld, n.q.log, 1, t),
        lone(n.q, 0),
        one_addr(n.addrs, 0, x),
        starts_at(h, n.q.h3s.conn.ld, false, 0, Seq::empty(), ys + ss, n.addrs),
        homebody(h, ys + ss, x),
        acts_ok(cfg.chains, l.tp, n.q.log),
        ran_ok(n.q.log, n.q.tls),
        n.q.tls.cfg == cfg.chains && n.q.tls.tp == l.tp,
        born_by(n.q.log, d, rt),
        tls_rand(h, rd) == rt,
        ev_now(h[at]) == t,
        ys == log_acts(n.q.log, 1, n.q.log.len() as int, at, rd, 0),
        forall|v: int| 0 <= v < ss.len() ==> is_said(#[trigger] ss[v]),
        unfired(n.q.h3s.conn.ld, 0),
    ensures
        home_slot(h, cfg, l, n, woven(n.q.h3s.conn.ld, n.addrs, false, 0, Seq::empty(), ys + ss), t, x),
{
    lemma_starts_said(h, n.q.h3s.conn.ld, 0, Seq::empty(), ys, ss, n.addrs);
    lemma_home_skip(h, ys + ss, ys.len() as int, x);
    assert((ys + ss).take(ys.len() as int) =~= ys);
    lemma_born_slot(h, cfg, l, n, o, ys, t, x, at, rd, d, rt);
    lemma_said_slot(h, cfg, l, n, 0, Seq::empty(), ys, ss, t, x);
}

/// The acts of that life: the log's, and what HTTP/3 read and answered.
#[verifier::spinoff_prover]
pub proof fn lemma_born_acts(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId) -> (ss: Seq<Act>)
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c) && !old.slots.contains_key(c),
        acts_as(w2, acts_next(old, u, new, w)),
    ensures
        ({
            let (n, q) = (old.hist.len() as int, new.slots[c].q);
            &&& w2.who[c] == w.ls.len() && w2.who[c] < w2.ls.len()
            &&& w2.ls[w2.who[c]].acts == log_acts(q.log, 1, q.log.len() as int, n, draw_ix(old.hist), 0) + ss
            &&& w2.ls[w2.who[c]].tp == q.tls.tp
            &&& w2.owner.contains_key(n) && w2.owner[n] == w2.who[c]
        }),
        forall|v: int| 0 <= v < ss.len() ==> is_said(#[trigger] ss[v]),
{
    let j = w.ls.len() as int;
    lemma_born_is(old, u, new, w, c);
    lemma_moved(old, u, new, w);
    let m = moved_next(old, u, new, w);
    let ss = lemma_more_said(old, u, new, w, w2, j, 0);
    assert(m.ls[j].acts.skip(0) =~= m.ls[j].acts);
    assert(w2.ls[j].acts.skip(0) =~= w2.ls[j].acts);
    ss
}

/// The slot that a datagram made, and its life.
#[verifier::spinoff_prover]
pub proof fn lemma_born_is(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId)
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c) && !old.slots.contains_key(c),
    ensures
        u is Datagram,
        ({
            let (d, from, now) = (u->Datagram_d, u->Datagram_from, u->Datagram_now);
            let v = moved_next(old, u, new, w);
            let n = old.hist.len() as int;
            &&& new.hist == old.hist.push(Ev::Recv { now, from, bytes: d })
            &&& one_addr(new.slots[c].addrs, 0, from)
            &&& new.slots[c].q.tls.cfg == old.cfg.chains
            &&& v == born_next(old, w, c, life_of(new.slots[c].q, d, n, draw_ix(old.hist)))
        }),
{
    reveal(moved_next);
    let (d, now, rk, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    let (from, rnd) = (u->Datagram_from, u->Datagram_rnd);
    match shell_route(old, d, from) {
        SpecRoute::NewInitial => {
            assert(initial_ok(old, d, from, now, rnd, new));
            assert(accepted(old, d, from, now, rnd, new));
            assert(new.slots != old.slots);
            assert(new_slot(old, new) == c);
        },
        SpecRoute::Existing(e) => {},
        SpecRoute::Reset(e) => {},
        _ => {},
    }
}

/// One unit.
proof fn lemma_home_next(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        seen_at(h, cfg, old, w, fs),
        tps_as(w2, ls) && w.ls.len() <= w2.ls.len(),
        home_at(h, cfg, ls, old, w, fs, x),
        tally_at(h, cfg, ls, old, w, fs),
        acts_as(w2, acts_next(old, u, new, w)),
        old.hist.len() > 0 && old.hist[0] is Start,
    ensures
        home_at(h, cfg, ls, new, w2, whole_next(old, u, new, w, w2, fs), x),
{
    let gs = whole_next(old, u, new, w, w2, fs);
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && new.slots[c].q.h3s.conn.v_phase_spec() is Open && stayed(h, w2, w2.who[c], x) implies home_slot(
        h,
        cfg,
        ls[w2.who[c]],
        new.slots[c],
        gs[w2.who[c]],
        new.last_now,
        x,
    ) by {
        if w.who.contains_key(c) {
            lemma_next_on(h, cfg, ls, old, u, new, w, w2, fs, c, x);
        } else {
            lemma_next_born(h, cfg, ls, old, u, new, w, w2, fs, c, x);
        }
    }
    reveal(home_at);
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// What a unit's timer declared lost, of a slot that hears nothing, is priced as the acts it leaves price it.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_lost(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i + 1).0.who[c], x),
        !hears(run[i], units[i], run[i + 1], c),
    ensures
        ({
            let (old, u, new) = (run[i], units[i], run[i + 1]);
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (e, r) = (old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld);
            let o = e.steps.len() as int;
            lost_priced(h, cfg, ls[w.who[c]], woven(r, new.slots[c].addrs, u is Transmit, o, whole_of(run, units, i)[w.who[c]], w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int)),
                r, o, r.steps.len() as int, 0, x)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    assert(grows(w.ls, w2.ls)) by {
        lemma_led_step(h, cfg, run, units, i);
    }
    assert forall|j: int| 0 <= j < w.ls.len() implies (#[trigger] w.ls[j]).tp == ls[j].tp by {
        assert(life_grows(w.ls[j], w2.ls[j]));
    }
    lemma_home_upto(h, cfg, ls, run, units, i, x);
    lemma_tally_upto(h, cfg, ls, run, units, i);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_seen_at(h, cfg, run, units, i);
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    lemma_next_on(h, cfg, ls, old, u, new, w, w2, whole_of(run, units, i), c, x);
}

/// What the run says of view `k`.
pub proof fn lemma_seen_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].cfg == cfg,
    ensures
        seen_at(h, cfg, run[k], led_of(run, units, k).0, whole_of(run, units, k)),
        run[k].hist.len() > 0 && run[k].hist[0] is Start,
{
    hide(server_ok_run);
    lemma_judged_upto(h, cfg, run, units, k);
    lemma_wholes_upto(h, cfg, run, units, k, k);
    lemma_led_heard(h, cfg, run, units, k);
    crate::numbers::lemma_rise_upto(h, cfg, run, units, k);
    lemma_at_home(h, cfg, run, units, k);
}

#[verifier::spinoff_prover]
pub proof fn lemma_home_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
    ensures
        run[k].cfg == cfg,
        home_at(h, cfg, ls, run[k], led_of(run, units, k).0, whole_of(run, units, k), x),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        assert(run[0].cfg == cfg) by {
            reveal(server_ok_run);
        }
        reveal(home_at);
    } else {
        let i = k - 1;
        assert(grows(led_of(run, units, i).0.ls, led_of(run, units, k).0.ls)) by {
            lemma_led_step(h, cfg, run, units, i);
        }
        assert forall|j: int| 0 <= j < led_of(run, units, i).0.ls.len() implies (#[trigger] led_of(run, units, i).0.ls[j]).tp == ls[j].tp by {
            assert(life_grows(led_of(run, units, i).0.ls[j], led_of(run, units, k).0.ls[j]));
        }
        lemma_home_upto(h, cfg, ls, run, units, i, x);
        lemma_tally_upto(h, cfg, ls, run, units, i);
        lemma_unit_at(h, cfg, run, units, i);
        lemma_seen_at(h, cfg, run, units, i);
        let (old, u, new) = (run[i], units[i], run[k]);
        let (w, w2) = (led_of(run, units, i).0, led_of(run, units, k).0);
        assert(acts_as(w2, acts_next(old, u, new, w))) by {
            reveal(led_next);
        }
        lemma_home_next(h, cfg, ls, old, u, new, w, w2, whole_of(run, units, i), x);
        lemma_cfg_upto(h, cfg, run, units, k);
    }
}

/// At view `k`: slot `c`'s client is at `x`, its connection open. Its loss recovery's round trip is `master::rtt` of the life's whole acts, `x` is
/// their current path, and their time is the server's.
#[verifier::spinoff_prover]
pub proof fn lemma_home_rtt(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            let (a, r) = (whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn.ld);
            &&& 0 <= j < ls.len()
            &&& r.now_state().v.rtt[0] == rtt(h, cfg, ls[j], a, x)
            &&& current_path(h, cfg, ls[j], a) == x
            &&& time_of(h, a) == run[k].last_now
            &&& homed(r, 0) && one_addr(run[k].slots[c].addrs, 0, x)
        }),
{
    hide(server_ok_run);
    lemma_home_upto(h, cfg, ls, run, units, k, x);
    lemma_seen_at(h, cfg, run, units, k);
    lemma_led_heard(h, cfg, run, units, k);
    let (w, fs) = (led_of(run, units, k).0, whole_of(run, units, k));
    let j = w.who[c];
    assert(home_slot(h, cfg, ls[j], run[k].slots[c], fs[j], run[k].last_now, x)) by {
        reveal(home_at);
    }
    assert(strip(fs[j]) == strip(w.ls[j].acts)) by {
        reveal(wholes);
    }
    assert(homebody(h, fs[j], x)) by {
        reveal(wholes);
        reveal(at_home);
    }
    reveal(home_slot);
    reveal(sync);
    lemma_slot_zero();
    lemma_home_path(h, cfg, ls[j], fs[j], x);
}

/// No unit changes the configuration.
pub proof fn lemma_cfg_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        run[k].cfg == cfg,
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        reveal(server_ok_run);
    } else {
        lemma_cfg_upto(h, cfg, run, units, k - 1);
        lemma_unit_at(h, cfg, run, units, k - 1);
        assert(unit_ok(run[k - 1], units[k - 1], run[k])) by {
            reveal(unit_at);
        }
        lemma_cfg_kept(run[k - 1], units[k - 1], run[k]);
    }
}

proof fn lemma_cfg_kept(old: SpecServer, u: Unit, new: SpecServer)
    requires
        unit_ok(old, u, new),
    ensures
        new.cfg == old.cfg,
{
}

} // verus!

//! Every datagram of data of every life fits the path it goes on (`paths_fits::lemma_path_fits`, along the run; row mm-rec-paths;
//! RFC 9002 §7), given `windows_told` of each open slot at each view.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::decided::*;
#[cfg(verus_keep_ghost)]
use crate::ending_heard::{cuts_here, lemma_cuts_shape};
#[cfg(verus_keep_ghost)]
use crate::woven::cut_ld;
use crate::exact::*;
use crate::fits_run::{lemma_open_any, lemma_open_polled, lemma_owed_upto, lemma_unit_unsent};
use crate::home::*;
use crate::home_ack::*;
use crate::home_cc::*;
use crate::home_end::*;
use crate::home_fits::*;
use crate::home_rtt::*;
use crate::home_tally::lemma_home_tally;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::lives_told;
#[cfg(verus_keep_ghost)]
use crate::pathed::{lemma_pathed_still, pathed, road};
use crate::paths_fits::*;
use crate::paths_kept::*;
#[cfg(verus_keep_ghost)]
use crate::paths_all::{dg_held, lemma_paths_carried, open_carried, quiet_unit};
#[cfg(verus_keep_ghost)]
use crate::paths_carry::carried;
#[cfg(verus_keep_ghost)]
use crate::paths_q::queue_ok;
#[cfg(verus_keep_ghost)]
use crate::paths_q_quiet::{lemma_ending_unit_o, lemma_quiet_unit_o, lemma_told_at, queue_at};
#[cfg(verus_keep_ghost)]
use crate::paths_q_weave::{lemma_weave_ok, ok_at, unit_at_o};
#[cfg(verus_keep_ghost)]
use crate::paths_run::open_led;
#[cfg(verus_keep_ghost)]
use crate::paths_win::win_all;
#[cfg(verus_keep_ghost)]
use crate::slot_paths::{lemma_slots_on_paths, slots_on_paths};
use crate::recs::{closes_from, flights, tied};
use crate::strip::{is_rec, same_lives};
use crate::recovered::{chain_of, Rec};
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fits::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::given_up;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, sents};
use quic::api_spec::ld_run::{LdRun, LdState};
use quic::datagram::PathId;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// A datagram with a packet in flight fits its path after the acts `a`.
#[verifier::opaque]
pub open spec fn data_fit(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act) -> bool {
    y matches Act::Sent { at, ps, .. } ==> weighs_any(h, at as int, ps) ==> path_fits(h, cfg, l, a, at as int, ps)
}

pub open spec fn fitting(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> spec_fn(Seq<Act>, Act) -> bool {
    |f: Seq<Act>, y: Act| data_fit(h, cfg, l, f, y)
}

pub open spec fn fit_all(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    each_act(fitting(h, cfg, l), a)
}

/// The conjunct of a life.
pub open spec fn data_fits(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Sent { at, ps, .. } ==> weighs_any(h, at as int, ps) ==> path_fits(h, cfg,
        l, l.acts.take(i), at as int, ps))
}

/// Recovery's window on each path of the open slot `c` at view `k` is the one the acts of its life have (`paths_fits::windows_told`; what
/// `paths_home::paths_told` says of the window, but the epoch).
pub open spec fn told_view(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    let j = led_of(run, units, k).0.who[c];
    windows_told(h, whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn.ld.now_state(), run[k].slots[c].addrs)
}

/// ... at every view, the one after the last unit too, of every open slot with a life.
#[verifier::opaque]
pub open spec fn told_views(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|k: int, c: ConnId|
        0 <= k <= units.len() && led_of(run, units, k).0.who.contains_key(c) && run[k].slots[c].q.h3s.conn.v_phase_spec() is Open ==> #[trigger] told_view(
            h, cfg, ls, run, units, k, c)
}

/// At every view of an open slot with a life, `paths_all::carried` and `paths_q_quiet::queue_at`: what `paths_all::lemma_paths_carried`
/// concludes.
#[verifier::opaque]
pub open spec fn carried_views(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|k: int, c: ConnId| 0 <= k <= units.len() && #[trigger] open_led(run, units, k, c) ==> carried(h, cfg, ls, run, units, k, c) && queue_at(h, run,
        units, k, c)
}

/// ... so of one open slot, and its windows.
#[verifier::spinoff_prover]
pub proof fn lemma_view(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        carried_views(h, cfg, ls, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        carried(h, cfg, ls, run, units, i, c),
        queue_at(h, run, units, i, c),
        told_view(h, cfg, ls, run, units, i, c),
{
    hide(server_ok_run);
    assert(open_led(run, units, i, c));
    reveal(carried_views);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_slots_on_paths(h, cfg, run, units, i);
    assert(crate::slot_paths::addrs_apart(run[i].slots[c].addrs)) by {
        reveal(slots_on_paths);
    }
    lemma_told_at(h, cfg, ls, run, units, i, c);
}

/// `p` says something of datagrams alone.
pub(crate) open spec fn of_sends(p: spec_fn(Seq<Act>, Act) -> bool) -> bool {
    &&& forall|f: Seq<Act>, y: Act| !(y is Sent) ==> #[trigger] p(f, y)
    &&& forall|f: Seq<Act>, y: Act| is_rec(y) ==> #[trigger] p(f, y)
}

proof fn lemma_fit_unsent(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    ensures
        of_sends(fitting(h, cfg, l)),
{
    assert forall|f: Seq<Act>, y: Act| !(y is Sent) implies #[trigger] fitting(h, cfg, l)(f, y) by {
        reveal(data_fit);
    }
}

/// A datagram that is a close weighs nothing.
proof fn lemma_fit_light(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act)
    requires
        y matches Act::Sent { ps, .. } ==> crate::recs::all_close(ps),
    ensures
        data_fit(h, cfg, l, a, y),
{
    reveal(data_fit);
    if let Act::Sent { at, ps, .. } = y {
        if weighs_any(h, at as int, ps) {
            let i = choose|i: int| 0 <= i < ps.len() && (#[trigger] pkt_of(ev_now(h[at as int]), ev_peer(h[at as int]), ps[i])).counts;
            assert(ps[i].padding == 0);
            assert(eliciting(ps[i].frames));
            assert(false);
        }
    }
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// Acts that are no datagrams keep a clause about datagrams.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_each_quiet(
    p: spec_fn(Seq<Act>, Act) -> bool, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, g: Seq<Ev>, from: Addr, to: Addr)
    requires
        of_sends(p),
        each_act(p, b),
        forall|v: int| 0 <= v < xs.len() ==> !((#[trigger] xs[v]) is Sent),
    ensures
        each_act(p, woven(r, m, tx, o, b, xs)),
        each_act(p, pathed(g, woven(r, m, tx, o, b, xs), b.len() as int, from, to)),
        each_act(p, put_all(b, xs)),
{
    assert forall|f: Seq<Act>, v: int| 0 <= v < xs.len() implies p(f, #[trigger] moved(f, xs[v])) && !(moved(f, xs[v]) is Sent) by {
        assert(!(xs[v] is Sent));
    }
    assert forall|v: int| 0 <= v < xs.len() implies p(weave(r, m, tx, o, b, xs, v), moved(weave(r, m, tx, o, b, xs, v), #[trigger] xs[v])) by {}
    lemma_each_woven(p, r, m, tx, o, b, xs);
    let a = woven(r, m, tx, o, b, xs);
    let q = |y: Act| y is Sent;
    assert forall|v: int, f: Seq<Act>| 0 <= v < xs.len() implies !q(#[trigger] moved(f, xs[v])) by {}
    lemma_woven_past(q, r, m, tx, o, b, xs);
    assert forall|v: int| b.len() <= v < a.len() implies !((#[trigger] a[v]) is Sent) by {
        assert(!q(a[v]));
    }
    lemma_each_pathed(p, g, a, b.len() as int, from, to);
    assert forall|v: int| 0 <= v < xs.len() implies p(put_all(b, xs.take(v)), moved(put_all(b, xs.take(v)), #[trigger] xs[v])) by {}
    lemma_each_puts(p, b, xs, xs.len() as int);
    assert(xs.take(xs.len() as int) =~= xs);
}

/// A transmit's datagrams keep the clause, recovery's acts at their places, and open no packet.
#[verifier::spinoff_prover]
proof fn lemma_fit_sends(
    h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, g: Seq<Ev>, from: Addr, to: Addr)
    requires
        paths_from(h, cfg, l, r, o, b, xs, m),
        unit_at_o(h, r, m, true, o, b, xs),
        b.len() > 0 && crate::strip::starts(b),
        fit_all(h, cfg, l, b),
    ensures
        fit_all(h, cfg, l, woven(r, m, true, o, b, xs)),
        fit_all(h, cfg, l, pathed(g, woven(r, m, true, o, b, xs), b.len() as int, from, to)),
{
    let p = fitting(h, cfg, l);
    lemma_fit_unsent(h, cfg, l);
    assert(forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Sent) by {
        reveal(paths_from);
    }
    assert forall|v: int| 0 <= v < xs.len() implies p(weave(r, m, true, o, b, xs, v), moved(weave(r, m, true, o, b, xs, v), #[trigger] xs[v])) by {
        let f = weave(r, m, true, o, b, xs, v);
        assert(xs[v] is Sent);
        assert(data_fit(h, cfg, l, f, xs[v])) by {
            reveal(data_fit);
            if weighs_any(h, xs[v]->Sent_at as int, xs[v]->Sent_ps) {
                lemma_weave_ok(h, r, m, true, o, b, xs, v);
                assert(win_all(h, f, r.at(stop(r, true, o, xs, v)), m)) by {
                    reveal(ok_at);
                }
                lemma_path_fits(h, cfg, l, r, o, b, xs, m, v);
            }
        }
    }
    lemma_each_woven(p, r, m, true, o, b, xs);
    let a = woven(r, m, true, o, b, xs);
    let q = |y: Act| y is Opened;
    assert forall|v: int, f: Seq<Act>| 0 <= v < xs.len() implies !q(#[trigger] moved(f, xs[v])) by {
        assert(xs[v] is Sent);
    }
    lemma_woven_past(q, r, m, true, o, b, xs);
    assert forall|v: int| b.len() <= v < a.len() implies !((#[trigger] a[v]) is Opened) by {
        assert(!q(a[v]));
    }
    lemma_pathed_still(g, a, b.len() as int, from, to);
    assert(pathed(g, a, b.len() as int, from, to) == a);
}

/// What `whole_next` makes of a life whose unit did no datagram of it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_quiet_next(
    p: spec_fn(Seq<Act>, Act) -> bool, h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, j: int, n: int)
    requires
        of_sends(p),
        unit_at(h, old, u, new, w, w2),
        !ends_here(old, u, new, w2, j),
        0 <= j < w2.ls.len(),
        each_act(p, if j < w.ls.len() { fs[j] } else { Seq::empty() }),
        n == (if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 }),
        forall|v: int| 0 <= v < w2.ls[j].acts.skip(n).len() ==> !((#[trigger] w2.ls[j].acts.skip(n)[v]) is Sent),
    ensures
        each_act(p, whole_next(old, u, new, w, w2, fs)[j]),
{
    let b = if j < w.ls.len() { fs[j] } else { Seq::empty() };
    let xs = w2.ls[j].acts.skip(n);
    if led(w2, j) && new.slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open {
        let c = leader(w2, j);
        let o = if old.slots.contains_key(c) { old.slots[c].q.h3s.conn.ld.steps.len() as int } else { 0 };
        lemma_next_pathed(h, old, u, new, w, w2, fs, c);
        lemma_each_quiet(p, new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, u is Transmit, o, b, xs, new.hist, road(old, c), road(new, c));
        lemma_each_strayed(p, old, u, new, c,
            pathed(new.hist, woven(new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, u is Transmit, o, b, xs), b.len() as int, road(old, c), road(new, c)));
    } else if cuts_here(old, u, new, w2, j) {
        let c = leader(w2, j);
        lemma_cuts_shape(h, old, u, new, w, w2, fs, j);
        lemma_each_quiet(p, cut_ld(old, u->Datagram_now, new, c), new.slots[c].addrs, false, old.slots[c].q.h3s.conn.ld.steps.len() as int, b, xs,
            arbitrary(), arbitrary(), arbitrary());
    } else {
        lemma_put_shape(old, u, new, w, w2, fs, j);
        lemma_each_quiet(p, arbitrary(), arbitrary(), false, 0, b, xs, arbitrary(), arbitrary(), arbitrary());
    }
}

/// A unit that is no transmit of the life's own slot.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_each_other(
    p: spec_fn(Seq<Act>, Act) -> bool, h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, b: Seq<Act>)
    requires
        of_sends(p),
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        !(units[i] is Transmit && led_of(run, units, i).0.who[units[i]->Transmit_slot] == j),
        b == (if j < led_of(run, units, i).0.ls.len() { whole_of(run, units, i)[j] } else { Seq::empty() }),
        each_act(p, b),
    ensures
        each_act(p, whole_of(run, units, i + 1)[j]),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let n = if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 };
    lemma_unit_unsent(h, cfg, run, units, i, j, n);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_whole_step(run, units, i);
    assert(!ends_here(run[i], units[i], run[i + 1], w2, j)) by {
        if ends_here(run[i], units[i], run[i + 1], w2, j) {
            lemma_transmit_acts(h, cfg, run, units, i, j);
            assert(w2.who[leader(w2, j)] == j);
        }
    }
    lemma_quiet_next(p, h, run[i], units[i], run[i + 1], w, w2, whole_of(run, units, i), j, n);
}

/// The acts before a transmit forget no path, and discard what recovery has given up.
#[verifier::spinoff_prover]
proof fn lemma_stands_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            let b = whole_of(run, units, i)[j];
            &&& crate::amps::no_drop(b)
            &&& forall|k: PacketKind| #[trigger] discarded(h, cfg, ls[j], b, k) == given_up(run[i].slots[c].q.h3s.conn.ld.now_state(), k)
        }),
{
    hide(server_ok_run);
    let (w, fs) = (led_of(run, units, i).0, whole_of(run, units, i));
    let j = w.who[c];
    let s = run[i];
    if i == 0 {
        assert(w.who =~= Map::<ConnId, int>::empty());
    }
    lemma_home_tally(h, cfg, ls, run, units, i, c);
    lemma_unit_at(h, cfg, run, units, i - 1);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    assert(world_ok(s, w) && s.hist.is_prefix_of(h)) by {
        reveal(unit_at);
    }
    assert(0 <= j < w.ls.len() && fs.len() == w.ls.len() && crate::strip::strip(fs[j]) == crate::strip::strip(w.ls[j].acts)) by {
        reveal(wholes);
    }
    assert(s.slots.dom().contains(c));
    crate::amps::lemma_amps_upto(h, cfg, run, units, i);
    assert(crate::amps::slot_amp(h, s, w, c)) by {
        reveal(crate::amps::amps_told);
    }
    assert(crate::amps::no_drop(w.ls[j].acts)) by {
        reveal(crate::amps::amp_told);
    }
    crate::paths_load::lemma_no_drop(fs[j], w.ls[j].acts);
}

/// What the transmit of an open connection goes from.
#[verifier::spinoff_prover]
pub proof fn lemma_fit_from(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        told_view(h, cfg, ls, run, units, i, c),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        led_of(run, units, i + 1).0.who[c] == led_of(run, units, i).0.who[c],
        0 <= led_of(run, units, i).0.who[c] < led_of(run, units, i).0.ls.len(),
        run[i].slots.contains_key(c),
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            paths_from(h, cfg, ls[j], run[i + 1].slots[c].q.h3s.conn.ld, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, whole_of(run, units, i)[j],
                w2.ls[j].acts.skip(w.ls[j].acts.len() as int), run[i + 1].slots[c].addrs)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w.who[c];
    let l = ls[j];
    lemma_open_any(h, cfg, run, units, i, c);
    lemma_open_polled(h, cfg, run, units, i, c);
    lemma_owed_upto(h, cfg, run, units, i, c);
    lemma_stands_at(h, cfg, ls, run, units, i, c);
    crate::rooms::lemma_open_rooms(h, cfg, run, units, i, c);
    let (r, m) = (new.slots[c].q.h3s.conn.ld, new.slots[c].addrs);
    let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
    let (b, xs) = (fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
    lemma_adds_datagrams(h, cfg, run, units, i, j, w.ls[j].acts, w2.ls[j].acts);
    assert(forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent) by {
        reveal(datagrams);
    }
    assert(paths_from(h, cfg, l, r, o, b, xs, m)) by {
        reveal(paths_from);
    }
}

/// The transmit of a connection that is open after it.
#[verifier::spinoff_prover]
proof fn lemma_fit_open(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        carried_views(h, cfg, ls, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        fit_all(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
    ensures
        fit_all(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i + 1)[led_of(run, units, i).0.who[c]]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_open_any(h, cfg, run, units, i, c);
    lemma_view(h, cfg, ls, run, units, i, c);
    assert(open_led(run, units, i + 1, c));
    assert(quiet_unit(run, units, i, c)) by {
        reveal(crate::home_unit::hears);
    }
    lemma_quiet_unit_o(h, cfg, ls, run, units, i, c);
    lemma_fit_from(h, cfg, ls, run, units, i, c);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_whole_step(run, units, i);
    let j = w.who[c];
    let (fs, b) = (whole_of(run, units, i), whole_of(run, units, i)[j]);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    lemma_next_pathed(h, old, u, new, w, w2, fs, c);
    lemma_fit_sends(
        h, cfg, ls[j], new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int, b, xs, new.slots[c].addrs, new.hist, road(old, c), road(new, c));
}

/// Datagrams that only close ask nothing.
proof fn lemma_fit_closes(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, xs: Seq<Act>)
    requires
        fit_all(h, cfg, l, b),
        forall|v: int| 0 <= v < xs.len() ==> ((#[trigger] xs[v]) matches Act::Sent { ps, .. } && crate::recs::all_close(ps)),
    ensures
        fit_all(h, cfg, l, put_all(b, xs)),
{
    let p = fitting(h, cfg, l);
    assert forall|v: int| 0 <= v < xs.len() implies p(put_all(b, xs.take(v)), moved(put_all(b, xs.take(v)), #[trigger] xs[v])) by {
        lemma_fit_light(h, cfg, l, put_all(b, xs.take(v)), xs[v]);
    }
    lemma_each_puts(p, b, xs, xs.len() as int);
    assert(xs.take(xs.len() as int) =~= xs);
}

/// The datagrams of a transmit that ended its connection, from before it did, start as `paths_fits::paths_from` says.
#[verifier::spinoff_prover]
pub proof fn lemma_ended_from(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, y: Rec)
    requires
        server_ok_run(h, cfg, run, units),
        told_view(h, cfg, ls, run, units, i, c),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], run[i].slots[c].q.h3s.conn);
            let (m, a) = (w.ls[j].acts.len() as int, w2.ls[j].acts);
            let chain = chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0;
            &&& 0 <= j < w.ls.len() && w.ls[j].acts.is_prefix_of(a)
            &&& forall|v: int| 0 <= v < a.skip(m).len() ==> (#[trigger] a.skip(m)[v]) is Sent
            &&& m < y.n <= a.len() && y.addrs == run[i].slots[c].addrs && ld_ok(y.r) && y.r.grew(e.ld)
            &&& tied(sents(y.r.steps), flights(run[i + 1].hist, a.take(y.n)), y.addrs)
            &&& polls_on(y.r, e.ld.steps.len() as int)
            &&& y.r == chain[y.n - m].h3s.conn.ld && crate::rooms::ran(chain, y.n - m) && y.n - m <= run[i + 1].hist.len() - run[i].hist.len()
        }),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let zs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int).take(y.n - w.ls[j].acts.len());
            paths_from(h, cfg, ls[j], y.r, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, whole_of(run, units, i)[j], zs, y.addrs)
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (a, a2, b, l) = (w.ls[j].acts, w2.ls[j].acts, whole_of(run, units, i)[j], ls[j]);
    let m = a.len() as int;
    let xs = a2.skip(m);
    let k = y.n - m;
    let zs = xs.take(k);
    let e = run[i].slots[c].q.h3s.conn.ld;
    let o = e.steps.len() as int;
    assert forall|v: int| 0 <= v < zs.len() implies (#[trigger] zs[v]) is Sent by {
        assert(zs[v] == xs[v]);
    }
    lemma_ends_start(h, cfg, run, units, i, c, y);
    lemma_owed_upto(h, cfg, run, units, i, c);
    lemma_stands_at(h, cfg, ls, run, units, i, c);
    crate::rooms::lemma_unit_rooms(h, cfg, run, units, i, c, y.r, k);
    assert(y.r.at(o) == e.now_state() && y.r.steps.take(o) == e.steps) by {
        reveal(LdRun::grew);
        assert(y.r.steps.take(o) =~= e.steps);
    }
    assert(even(h, y.r, o, b)) by {
        reveal(even);
    }
    assert(paths_from(h, cfg, l, y.r, o, b, zs, y.addrs)) by {
        reveal(paths_from);
    }
}

/// The datagrams of a transmit that ended its connection, from before it did, woven with recovery's acts.
#[verifier::spinoff_prover]
proof fn lemma_fit_ended(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, y: Rec)
    requires
        server_ok_run(h, cfg, run, units),
        carried_views(h, cfg, ls, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, e) = (w.who[c], run[i].slots[c].q.h3s.conn);
            let (m, a) = (w.ls[j].acts.len() as int, w2.ls[j].acts);
            let chain = chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0;
            &&& 0 <= j < w.ls.len() && w.ls[j].acts.is_prefix_of(a)
            &&& forall|v: int| 0 <= v < a.skip(m).len() ==> (#[trigger] a.skip(m)[v]) is Sent
            &&& m < y.n <= a.len() && y.addrs == run[i].slots[c].addrs && ld_ok(y.r) && y.r.grew(e.ld)
            &&& tied(sents(y.r.steps), flights(run[i + 1].hist, a.take(y.n)), y.addrs)
            &&& polls_on(y.r, e.ld.steps.len() as int)
            &&& y.r == chain[y.n - m].h3s.conn.ld && crate::rooms::ran(chain, y.n - m) && y.n - m <= run[i + 1].hist.len() - run[i].hist.len()
            &&& whole_of(run, units, i + 1)[j] == put_all(woven(y.r, y.addrs, true, e.ld.steps.len() as int, whole_of(run, units, i)[j], a.skip(m).take(y.n - m)),
                a.skip(m).skip(y.n - m))
        }),
        fit_all(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            let zs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int).take(y.n - w.ls[j].acts.len());
            fit_all(h, cfg, ls[j], woven(y.r, y.addrs, true, run[i].slots[c].q.h3s.conn.ld.steps.len() as int, whole_of(run, units, i)[j], zs))
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (b, l) = (whole_of(run, units, i)[j], ls[j]);
    let zs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int).take(y.n - w.ls[j].acts.len());
    let o = run[i].slots[c].q.h3s.conn.ld.steps.len() as int;
    lemma_unit_at(h, cfg, run, units, i);
    assert(run[i].slots.contains_key(c) && run[i + 1].slots.contains_key(c)) by {
        reveal(unit_at);
    }
    lemma_view(h, cfg, ls, run, units, i, c);
    assert forall|v: int| 0 <= v < w2.ls[j].acts.skip(w.ls[j].acts.len() as int).len() implies (#[trigger] w2.ls[j].acts.skip(w.ls[j].acts.len() as int)[v]) is Sent by {}
    lemma_ending_unit_o(h, cfg, ls, run, units, i, c, y);
    lemma_ended_from(h, cfg, ls, run, units, i, c, y);
    lemma_fit_sends(h, cfg, l, y.r, o, b, zs, y.addrs, arbitrary(), arbitrary(), arbitrary());
}

proof fn lemma_fit_shut(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        carried_views(h, cfg, ls, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        fit_all(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
    ensures
        fit_all(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i + 1)[led_of(run, units, i).0.who[c]]),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (b, l) = (whole_of(run, units, i)[j], ls[j]);
    let m = w.ls[j].acts.len() as int;
    let xs = w2.ls[j].acts.skip(m);
    if old.slots[c].q.h3s.conn.v_phase_spec() is Open {
        let y = crate::ending_home::lemma_ending_split(h, cfg, run, units, i, c);
        let k = if y.n <= m { 0int } else { y.n - m };
        let g = if y.n <= m { b } else { woven(y.r, y.addrs, true, old.slots[c].q.h3s.conn.ld.steps.len() as int, b, xs.take(k)) };
        if y.n > m {
            lemma_fit_ended(h, cfg, ls, run, units, i, c, y);
        }
        let us = xs.skip(k);
        assert(xs.skip(0) =~= xs);
        assert(whole_of(run, units, i + 1)[j] == put_all(g, us));
        assert forall|v: int| 0 <= v < us.len() implies ((#[trigger] us[v]) matches Act::Sent { ps, .. } && crate::recs::all_close(ps)) by {
            assert(us[v] == xs[k + v]);
            assert(crate::home_end::quit_act(xs[k + v]));
        }
        lemma_fit_closes(h, cfg, l, g, us);
    } else {
        let y = lemma_transmit_ends(h, cfg, run, units, i, c);
        assert(y.n <= m);
        lemma_transmit_acts(h, cfg, run, units, i, j);
        lemma_unit_at(h, cfg, run, units, i);
        assert(!ends_here(old, u, new, w2, j)) by {
            if ends_here(old, u, new, w2, j) {
                lemma_leads(old, u, new, w, w2, h, c);
                reveal(ending_unit);
            }
        }
        assert(!(led(w2, j) && new.slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open)) by {
            lemma_leads(old, u, new, w, w2, h, c);
        }
        lemma_put_shape(old, u, new, w, w2, whole_of(run, units, i), j);
        assert forall|v: int| 0 <= v < xs.len() implies ((#[trigger] xs[v]) matches Act::Sent { ps, .. } && crate::recs::all_close(ps)) by {
            assert(xs[v] == w2.ls[j].acts[m + v]);
            reveal(closes_from);
        }
        lemma_fit_closes(h, cfg, l, b, xs);
    }
}

/// The clause at every view, of the lives as they came to be.
#[verifier::spinoff_prover]
proof fn lemma_fit_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        carried_views(h, cfg, ls, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        0 <= j < led_of(run, units, k).0.ls.len(),
    ensures
        fit_all(h, cfg, ls[j], whole_of(run, units, k)[j]),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        assert(led_of(run, units, 0).0.ls.len() == 0);
    } else {
        let i = k - 1;
        let (u, w) = (units[i], led_of(run, units, i).0);
        let b = if j < w.ls.len() { whole_of(run, units, i)[j] } else { Seq::empty() };
        lemma_tps_back(h, cfg, ls, run, units, i);
        if j < w.ls.len() {
            lemma_fit_upto(h, cfg, ls, run, units, i, j);
        } else {
            reveal(each_act);
        }
        if u is Transmit && w.who[u->Transmit_slot] == j {
            let c = u->Transmit_slot;
            lemma_transmit_acts(h, cfg, run, units, i, j);
            if run[k].slots[c].q.h3s.conn.v_phase_spec() is Open {
                lemma_fit_open(h, cfg, ls, run, units, i, c);
            } else {
                lemma_fit_shut(h, cfg, ls, run, units, i, c);
            }
        } else {
            lemma_fit_unsent(h, cfg, ls[j]);
            lemma_each_other(fitting(h, cfg, ls[j]), h, cfg, run, units, i, j, b);
        }
    }
}

// =====================================================================================================================
// What callers use
// =====================================================================================================================

/// Every datagram of data of a whole life of a run fits its path (RFC 9002 §7). Premises: those of `paths_all::lemma_paths_carried`.
#[verifier::spinoff_prover]
pub proof fn lemma_data_fits_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        same_lives(ls, whole(run, units, ls)),
        accounts_woven(h, cfg, ls),
        accounts_woven(h, cfg, whole(run, units, ls)),
        dg_held(h, cfg, whole(run, units, ls), run, units),
        open_carried(h, cfg, whole(run, units, ls), run, units),
        0 <= j < ls.len(),
    ensures
        data_fits(h, cfg, whole(run, units, ls)[j]),
{
    hide(server_ok_run);
    let (ms, n) = (whole(run, units, ls), units.len() as int);
    assert(led_of(run, units, n).0.ls == ls) by {
        reveal(lives_are);
    }
    assert(tps_as(led_of(run, units, n).0, ms));
    assert(ms[j].acts == whole_of(run, units, n)[j]);
    crate::paths_lasts::lemma_lasting_views(h, cfg, ms, run, units);
    lemma_paths_carried(h, cfg, ms, run, units);
    assert(carried_views(h, cfg, ms, run, units)) by {
        reveal(carried_views);
    }
    lemma_fit_upto(h, cfg, ms, run, units, n, j);
    let l = ms[j];
    assert forall|i: int| 0 <= i < l.acts.len() implies ((#[trigger] l.acts[i]) matches Act::Sent { at, ps, .. } ==> weighs_any(h, at as int, ps)
        ==> path_fits(h, cfg, l, l.acts.take(i), at as int, ps)) by {
        reveal(each_act);
        reveal(data_fit);
        assert(fitting(h, cfg, l)(l.acts.take(i), l.acts[i]));
    }
}

} // verus!

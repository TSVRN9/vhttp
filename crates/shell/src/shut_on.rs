//! Where a connection that is open no more sends its close (RFC 9000 §9.3.2, §10.2.1; carryover mm-rec-paths). Its client's packets may have
//! ended it, the last of them or one before: then the close goes where it was (`master::shut_since`). Or it ended itself: then it stays on the path
//! that its acts name, but for a validation that ran out before the close went, which takes it back to an address that the client showed to be its
//! own (`master::waited_out`). `all_shut` says so of every life at every view.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{amp_told, amps_told, slot_amp};
use crate::exact::*;
use crate::heard_step::heard_ok;
use crate::home_unit::{acts_as, hears};
use crate::judged_run::*;
use crate::kept_paths::paths_kept;
use crate::lawful::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::path_told::*;
use crate::pathed::*;
use crate::plain::{all_plain, lemma_plain_upto};
use crate::proved::{lemma_cut, val, valid_told, waits_for};
use crate::proved_fed::lemma_as_path;
use crate::proved_sent::{asked_by, dg_asks, lemma_unit_vals, sent_vals};
use crate::proved_unit::{all_proved, lemma_all_proved};
use crate::roads::*;
use crate::sent_on::{lemma_tx_acts, lemma_tx_plain, on_at, tx_facts};
use crate::slot_paths::{addrs_apart, slot_on_paths, slots_on_paths};
use crate::strip::*;
use crate::theorem::*;
use crate::waited::*;
use crate::waited_run::*;
use crate::woven::*;
use quic::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_on::of_send;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::{conn_paths, lemma_conn_paths};
use quic::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{is_note, tr, tr_grew};
use quic::api_spec::path_run::*;
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quic::path::{timed, PathState};
use quic::route::{ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_link::rx_pkts;
use quictls::api_spec::qs_step::*;
#[cfg(verus_keep_ghost)]
use quictls::followed::*;
use quictls::path_still::*;
#[cfg(verus_keep_ghost)]
use quictls::qsg::feds::*;

verus! {

// =====================================================================================================================
// The acts
// =====================================================================================================================

/// An act of a connection that has ended.
pub open spec fn quiet_act(y: Act) -> bool {
    !is_rec(y) && !(y is Dropped) && (y matches Act::Sent { ps, .. } ==> only_closes(ps))
}

/// It goes on to close only.
pub proof fn lemma_shut_more(b: Seq<Act>, g: Seq<Act>)
    requires
        shut_since(b),
        b.is_prefix_of(g),
        forall|i: int| b.len() <= i < g.len() ==> quiet_act(#[trigger] g[i]),
    ensures
        shut_since(g),
{
    reveal(shut_since);
    let n = choose|n: int| 0 <= n < b.len() && quits(b, n) && ((#[trigger] b[n]) is Opened || b[n] is Refused);
    lemma_cut(b, g, n);
    assert forall|m: int| n <= m < g.len() implies match #[trigger] g[m] {
        Act::Acked { .. } | Act::Lost { .. } | Act::Counted { .. } | Act::Pto { .. } | Act::Persist { .. } => false,
        Act::Sent { ps, .. } => forall|e: int, f: int| 0 <= e < ps.len() && 0 <= f < ps[e].frames.len() ==> #[trigger] ps[e].frames[f] is ConnectionClose,
        _ => true,
    } by {
        if m < b.len() {
            lemma_cut(b, g, m);
        } else {
            assert(quiet_act(g[m]));
        }
    }
    assert(quits(g, n));
}

/// Act `n` is a datagram's, and it only closes since.
proof fn lemma_shut_at(g: Seq<Act>, n: int)
    requires
        0 <= n < g.len(),
        g[n] is Opened || g[n] is Refused,
        forall|i: int| n <= i < g.len() ==> quiet_act(#[trigger] g[i]),
    ensures
        shut_since(g),
{
    reveal(shut_since);
    assert forall|m: int| n <= m < g.len() implies match #[trigger] g[m] {
        Act::Acked { .. } | Act::Lost { .. } | Act::Counted { .. } | Act::Pto { .. } | Act::Persist { .. } => false,
        Act::Sent { ps, .. } => forall|e: int, f: int| 0 <= e < ps.len() && 0 <= f < ps[e].frames.len() ==> #[trigger] ps[e].frames[f] is ConnectionClose,
        _ => true,
    } by {
        assert(quiet_act(g[m]));
    }
    assert(quits(g, n));
}

/// Acts that open nothing leave it where it is, and all that it waits for.
pub open spec fn calm_act(y: Act) -> bool {
    !is_silent(y) && !(y is Opened) && !(y is Dropped)
}

#[verifier::spinoff_prover]
proof fn lemma_out_calm(h: Seq<Ev>, b: Seq<Act>, g: Seq<Act>, i: int, d: Seq<u8>, y: Addr)
    requires
        out_at(h, b, i, d, y),
        b.is_prefix_of(g),
        forall|n: int| b.len() <= n < g.len() ==> calm_act(#[trigger] g[n]),
    ensures
        out_at(h, g, i, d, y),
{
    hide(out_at);
    hide(asks_at);
    hide(is_silent);
    assert forall|n: int| b.len() <= n < g.len() implies !ends_wait(#[trigger] g[n], y) by {
        assert(calm_act(g[n]));
        reveal(is_silent);
    }
    assert(!(exists|n: int| b.len() <= n < g.len() && answered_by(#[trigger] g[n], d))) by {
        if exists|n: int| b.len() <= n < g.len() && answered_by(#[trigger] g[n], d) {
            let n = choose|n: int| b.len() <= n < g.len() && answered_by(#[trigger] g[n], d);
            assert(calm_act(g[n]));
        }
    }
    lemma_out_grows(h, b, g, i, d, y);
}

#[verifier::spinoff_prover]
pub proof fn lemma_out_more(h: Seq<Ev>, b: Seq<Act>, g: Seq<Act>, x: Addr)
    requires
        waited_out(h, b, x),
        b.len() > 0,
        b.is_prefix_of(g),
        forall|i: int| b.len() <= i < g.len() ==> !is_silent(#[trigger] g[i]) && !(g[i] is Opened) && !(g[i] is Dropped),
    ensures
        waited_out(h, g, x),
        on_path(h, g) == on_path(h, b),
{
    hide(proven);
    hide(out_at);
    hide(on_path);
    let y = on_path(h, b);
    assert(proven(h, b, x)) by {
        reveal(waited_out);
    }
    lemma_proven_more(h, b, g, x);
    assert(g.take(b.len() as int) == b);
    lemma_still(h, g, b.len() as int);
    let (i, d) = choose|i: int, d: Seq<u8>| #[trigger] out_at(h, b, i, d, y);
    assert(out_at(h, b, i, d, y)) by {
        reveal(waited_out);
    }
    assert forall|n: int| b.len() <= n < g.len() implies calm_act(#[trigger] g[n]) by {
        assert(!is_silent(g[n]));
    }
    lemma_out_calm(h, b, g, i, d, y);
    reveal(waited_out);
}

// =====================================================================================================================
// The statement
// =====================================================================================================================

/// The path waits for an answer.
pub open spec fn asks(v: PathVal) -> bool {
    v.challenge is Some && !v.owed
}

pub open spec fn asks_with(v: PathVal) -> Seq<u8> {
    (v.challenge->0).0@
}

/// Each challenge that the connection waits on is out by the acts.
#[verifier::opaque]
pub open spec fn waits_told(h: Seq<Ev>, k: SpecConn, m: Map<PathId, Addr>, f: Seq<Act>) -> bool {
    forall|p: PathId| #[trigger] m.contains_key(p) && asks(val(k, p)) ==> waiting(h, f, asks_with(val(k, p)), m[p])
}

/// The connection `k`, whose paths have the addresses `m`, is where the acts `f` have it, or gave up the wait for an answer from there.
pub open spec fn stays_told(h: Seq<Ev>, k: SpecConn, m: Map<PathId, Addr>, f: Seq<Act>) -> bool {
    let r = k.paths.paths.active_spec();
    &&& f.len() > 0
    &&& m.contains_key(r)
    &&& on_path(h, f) == m[r] || waited_out(h, f, m[r])
    &&& waits_told(h, k, m, f)
    &&& valid_told(h, k, m, f)
}

/// Every connection that is open no more.
#[verifier::opaque]
pub open spec fn all_shut(h: Seq<Ev>, s: SpecServer, w: World, fs: Seq<Seq<Act>>) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) && !(s.slots[c].q.h3s.conn.v_phase_spec() is Open) ==> shut_since(fs[w.who[c]]) || stays_told(
        h, s.slots[c].q.h3s.conn, s.slots[c].addrs, fs[w.who[c]])
}

/// An open connection is where its acts have it.
#[verifier::spinoff_prover]
proof fn lemma_open_stays(h: Seq<Ev>, s: SpecServer, w: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        paths_named(h, s, w, fs),
        all_waited(h, s, w, fs),
        all_proved(h, s, w, fs),
        slots_on_paths(s),
        s.slots.contains_key(c) && law_of(s.slots[c].q),
        w.who.contains_key(c),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        stays_told(h, s.slots[c].q.h3s.conn, s.slots[c].addrs, fs[w.who[c]]),
{
    let (k, m, f) = (s.slots[c].q.h3s.conn, s.slots[c].addrs, fs[w.who[c]]);
    reveal(paths_named);
    assert(valid_told(h, k, m, f)) by {
        reveal(all_proved);
    }
    assert(conn_waited(h, k, m, f)) by {
        reveal(all_waited);
    }
    assert forall|p: PathId| #[trigger] m.contains_key(p) && asks(val(k, p)) implies waiting(h, f, asks_with(val(k, p)), m[p]) by {
        assert(slot_on_paths(s.slots[c])) by {
            reveal(slots_on_paths);
        }
        lemma_conn_paths(s.slots[c].q.v_conn_spec());
        assert(m.dom().contains(p));
        let d = (val(k, p).challenge->0).0;
        lemma_as_path(k, p, d);
        assert(quic::api_spec::echoes::asked_out(k, p, d));
        reveal(conn_waited);
    }
    reveal(waits_told);
}

// =====================================================================================================================
// A path
// =====================================================================================================================

/// What sends nothing and heard nothing asks nothing, and validates nothing.
proof fn lemma_val_quiet(t: Seq<AmpEv>, u: Seq<AmpEv>)
    requires
        tr_grew(t, u),
        forall|n: int| t.len() <= n < u.len() ==> !of_send(#[trigger] u[n]) && !is_note(u[n]),
    ensures
        asks(val_run(u)) ==> asks(val_run(t)) && asks_with(val_run(u)) == asks_with(val_run(t)),
        val_run(u).state is Validated ==> val_run(t).state is Validated,
    decreases u.len(),
{
    if u.len() == t.len() {
        assert(u =~= t);
    } else {
        let v = u.drop_last();
        assert forall|n: int| t.len() <= n < v.len() implies !of_send(#[trigger] v[n]) && !is_note(v[n]) by {
            assert(v[n] == u[n]);
        }
        lemma_val_quiet(t, v);
        assert(!of_send(u[u.len() - 1]) && !is_note(u[u.len() - 1]));
    }
}

/// What it asks after sends it asked before, or with one of them.
proof fn lemma_val_sent(t: Seq<AmpEv>, u: Seq<AmpEv>)
    requires
        tr_grew(t, u),
        forall|n: int| t.len() <= n < u.len() ==> of_send(#[trigger] u[n]),
    ensures
        asks(val_run(u)) ==> asks(val_run(t)) && asks_with(val_run(u)) == asks_with(val_run(t)) || exists|n: int| t.len() <= n < u.len() && (#[trigger] u[n]) is Asked
            && u[n]->Asked_data@ == asks_with(val_run(u)),
        val_run(u).state is Validated ==> val_run(t).state is Validated,
    decreases u.len(),
{
    if u.len() == t.len() {
        assert(u =~= t);
    } else {
        let v = u.drop_last();
        assert forall|n: int| t.len() <= n < v.len() implies of_send(#[trigger] v[n]) by {
            assert(v[n] == u[n]);
        }
        lemma_val_sent(t, v);
        assert(of_send(u[u.len() - 1]));
        if asks(val_run(u)) && !(u.last() is Asked) && !(asks(val_run(t)) && asks_with(val_run(u)) == asks_with(val_run(t))) {
            let n = choose|n: int| t.len() <= n < v.len() && (#[trigger] v[n]) is Asked && v[n]->Asked_data@ == asks_with(val_run(v));
            assert(u[n] == v[n]);
        }
    }
}

/// A path of a well-formed connection is what its history made it.
proof fn lemma_val_path(k: SpecConn, p: PathId)
    requires
        k.paths.paths.wf(),
        k.paths.paths.has(p),
    ensures
        val_of(k.paths.paths.path(p)) == val(k, p),
{
    let ps = k.paths.paths;
    ps.lemma_wf();
    assert(quic::path::path_ok(ps.path(p)));
    reveal(path_ran);
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// What a unit that heard nothing and sent nothing is to a slot: its connection went from `x` to `y`, its addresses from `m` to `m2`, its life
/// from `b` to `g`.
pub struct Calm {
    pub x: SpecConn,
    pub y: SpecConn,
    pub m: Map<PathId, Addr>,
    pub m2: Map<PathId, Addr>,
    pub b: Seq<Act>,
    pub g: Seq<Act>,
}

/// The connection is where it was, or a timer took it from a path that did not answer to one that was validated.
pub open spec fn calm_road(f: Calm) -> bool {
    let (p, q) = (f.x.paths.paths.active_spec(), f.y.paths.paths.active_spec());
    &&& f.m2.contains_key(q)
    &&& q == p || asks(val(f.x, p)) && val(f.y, q).state is Validated
}

pub open spec fn calm_acts(b: Seq<Act>, g: Seq<Act>) -> bool {
    b.is_prefix_of(g) && forall|i: int| b.len() <= i < g.len() ==> calm_act(#[trigger] g[i])
}

#[verifier::opaque]
pub open spec fn calm_paths(f: Calm) -> bool {
    &&& forall|p: PathId| #[trigger] f.m.contains_key(p) ==> f.m2.contains_key(p) && f.m2[p] == f.m[p]
    &&& forall|p: PathId| !#[trigger] f.m.contains_key(p) ==> tr(f.x.paths.paths, p).len() == 0
    &&& forall|p: PathId| tr_grew(tr(f.x.paths.paths, p), #[trigger] tr(f.y.paths.paths, p))
    &&& forall|p: PathId, n: int| tr(f.x.paths.paths, p).len() <= n < tr(f.y.paths.paths, p).len() ==> !of_send(#[trigger] tr(f.y.paths.paths, p)[n])
        && !is_note(tr(f.y.paths.paths, p)[n])
}

#[verifier::spinoff_prover]
proof fn lemma_calm_paths(h: Seq<Ev>, f: Calm)
    requires
        calm_paths(f),
        calm_acts(f.b, f.g),
        waits_told(h, f.x, f.m, f.b),
        valid_told(h, f.x, f.m, f.b),
    ensures
        waits_told(h, f.y, f.m2, f.g),
        valid_told(h, f.y, f.m2, f.g),
{
    hide(proven);
    assert forall|p: PathId| #[trigger] f.m2.contains_key(p) && asks(val(f.y, p)) implies waiting(h, f.g, asks_with(val(f.y, p)), f.m2[p]) by {
        reveal(calm_paths);
        let (t, u) = (tr(f.x.paths.paths, p), tr(f.y.paths.paths, p));
        assert(tr_grew(t, u));
        lemma_val_quiet(t, u);
        if !f.m.contains_key(p) {
            assert(t.len() == 0);
        }
        assert(f.m.contains_key(p));
        assert(waiting(h, f.b, asks_with(val(f.x, p)), f.m[p])) by {
            reveal(waits_told);
        }
        assert forall|n: int| f.b.len() <= n < f.g.len() implies !ends_wait(#[trigger] f.g[n], f.m[p]) by {
            assert(calm_act(f.g[n]));
        }
        assert forall|n: int| f.b.len() <= n < f.g.len() implies !answered_by(#[trigger] f.g[n], asks_with(val(f.x, p))) by {
            assert(calm_act(f.g[n]));
        }
        lemma_waiting_more(h, f.b, f.g, asks_with(val(f.x, p)), f.m[p]);
    }
    assert forall|p: PathId| #[trigger] f.m2.contains_key(p) && val(f.y, p).state is Validated implies proven(h, f.g, f.m2[p]) by {
        reveal(calm_paths);
        let (t, u) = (tr(f.x.paths.paths, p), tr(f.y.paths.paths, p));
        assert(tr_grew(t, u));
        lemma_val_quiet(t, u);
        if !f.m.contains_key(p) {
            assert(t.len() == 0);
        }
        assert(proven(h, f.b, f.m[p])) by {
            reveal(valid_told);
        }
        lemma_proven_more(h, f.b, f.g, f.m[p]);
    }
    reveal(waits_told);
    reveal(valid_told);
}

/// It stays, or goes back.
#[verifier::spinoff_prover]
proof fn lemma_calm_stays(h: Seq<Ev>, f: Calm)
    requires
        calm_paths(f),
        calm_acts(f.b, f.g),
        calm_road(f),
        stays_told(h, f.x, f.m, f.b),
    ensures
        stays_told(h, f.y, f.m2, f.g),
{
    hide(proven);
    hide(out_at);
    let (p, q) = (f.x.paths.paths.active_spec(), f.y.paths.paths.active_spec());
    let (b, g) = (f.b, f.g);
    lemma_calm_paths(h, f);
    assert forall|i: int| b.len() <= i < g.len() implies !is_silent(#[trigger] g[i]) && !(g[i] is Opened) && !(g[i] is Dropped) by {
        assert(calm_act(g[i]));
    }
    assert(g.take(b.len() as int) == b);
    lemma_still(h, g, b.len() as int);
    assert(f.m2[p] == f.m[p]) by {
        reveal(calm_paths);
    }
    if waited_out(h, b, f.m[p]) {
        lemma_out_more(h, b, g, f.m[p]);
    }
    if q != p {
        assert(proven(h, g, f.m2[q])) by {
            reveal(valid_told);
        }
        if on_path(h, b) == f.m[p] {
            assert(waiting(h, b, asks_with(val(f.x, p)), f.m[p])) by {
                reveal(waits_told);
            }
            reveal(waiting);
            let d = asks_with(val(f.x, p));
            let i = choose|i: int| #[trigger] out_at(h, b, i, d, f.m[p]);
            lemma_out_grows(h, b, g, i, d, f.m[p]);
            assert(out_at(h, g, i, d, on_path(h, g)));
        } else {
            reveal(waited_out);
        }
        reveal(waited_out);
    }
}

/// The unit's acts of the life of slot `c`, whose connection is open no more after it and did not send in it.
#[verifier::opaque]
pub open spec fn quit_of(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId) -> bool {
    let b = if w.who.contains_key(c) { fs[w.who[c]] } else { Seq::empty() };
    let g = whole_next(old, u, new, w, w2, fs)[w2.who[c]];
    b.is_prefix_of(g) && forall|i: int| b.len() <= i < g.len() ==> quiet_act(#[trigger] g[i]) && !(g[i] is Sent)
}

#[verifier::opaque]
pub open spec fn quit_acts(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>) -> bool {
    forall|c: ConnId| #[trigger] w2.who.contains_key(c) && !(new.slots[c].q.h3s.conn.v_phase_spec() is Open) && !(u is Transmit && u->Transmit_slot == c) ==> quit_of(
        old, u, new, w, w2, fs, c)
}

/// The acts `xs` are no recovery's, no `Dropped` and no send.
#[verifier::opaque]
spec fn all_quiet(xs: Seq<Act>) -> bool {
    forall|v: int| 0 <= v < xs.len() ==> !is_rec(#[trigger] xs[v]) && !(xs[v] is Dropped) && !(xs[v] is Sent)
}

proof fn lemma_plain_skip(a: Seq<Act>, n: int)
    requires
        plain_acts(a),
        0 <= n <= a.len(),
        forall|v: int| 0 <= v < a.skip(n).len() ==> !((#[trigger] a.skip(n)[v]) is Sent),
    ensures
        all_quiet(a.skip(n)),
{
    let xs = a.skip(n);
    reveal(plain_acts);
    reveal(all_quiet);
    assert forall|v: int| 0 <= v < xs.len() implies !is_rec(#[trigger] xs[v]) && !(xs[v] is Dropped) && !(xs[v] is Sent) by {
        assert(xs[v] == a[n + v]);
    }
}

/// How many acts life `j` has.
#[verifier::opaque]
spec fn had(w: World, j: int) -> int {
    if j < w.ls.len() {
        w.ls[j].acts.len() as int
    } else {
        0
    }
}

/// What life `j` gained in a unit that is no transmit of its own.
#[verifier::spinoff_prover]
proof fn lemma_gain_quiet(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        0 <= had(led_of(run, units, i).0, j) <= led_of(run, units, i + 1).0.ls[j].acts.len(),
        !(units[i] is Transmit && led_of(run, units, i).0.who[units[i]->Transmit_slot] == j),
    ensures
        all_quiet(led_of(run, units, i + 1).0.ls[j].acts.skip(had(led_of(run, units, i).0, j))),
{
    hide(server_ok_run);
    hide(led_of);
    reveal(had);
    let n = had(led_of(run, units, i).0, j);
    crate::fits_run::lemma_unit_unsent(h, cfg, run, units, i, j, n);
    lemma_plain_upto(h, cfg, run, units, i + 1);
    let a = led_of(run, units, i + 1).0.ls[j].acts;
    assert(plain_acts(a)) by {
        reveal(all_plain);
    }
    lemma_plain_skip(a, n);
}

/// ... and how it is put in.
#[verifier::spinoff_prover]
proof fn lemma_quit_slot(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        went(h, old, u, new, w, w2),
        w2.who.contains_key(c),
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
        all_quiet(w2.ls[w2.who[c]].acts.skip(had(w, w2.who[c]))),
    ensures
        quit_of(old, u, new, w, w2, fs, c),
{
    reveal(went);
    reveal(had);
    let j = w2.who[c];
    lemma_put_one(h, old, u, new, w, w2, fs, c);
    let xs = w2.ls[j].acts.skip(had(w, j));
    lemma_quit_put(if w.who.contains_key(c) { fs[w.who[c]] } else { Seq::empty() }, xs);
    reveal(quit_of);
}

/// Acts of no recovery and no send are put in as they are.
#[verifier::spinoff_prover]
proof fn lemma_quit_put(b: Seq<Act>, xs: Seq<Act>)
    requires
        all_quiet(xs),
    ensures
        b.is_prefix_of(put_all(b, xs)),
        forall|i: int| b.len() <= i < put_all(b, xs).len() ==> quiet_act(#[trigger] put_all(b, xs)[i]) && !(put_all(b, xs)[i] is Sent),
{
    reveal(all_quiet);
    crate::home_end::lemma_put_all_at(b, xs);
    let g = put_all(b, xs);
    assert forall|v: int| b.len() <= v < g.len() implies quiet_act(#[trigger] g[v]) && !(g[v] is Sent) by {
        assert(blank(g[b.len() + (v - b.len())]) == blank(xs[v - b.len()]));
    }
}

/// The life of slot `c`, not open after the unit, has the unit's acts put after its own.
#[verifier::spinoff_prover]
pub proof fn lemma_put_one(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        w2.who.contains_key(c),
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        ({
            let j = w2.who[c];
            let b = if w.who.contains_key(c) { fs[w.who[c]] } else { Seq::empty() };
            let n = if j < w.ls.len() { w.ls[j].acts.len() as int } else { 0 };
            &&& w.who.contains_key(c) ==> w.who[c] == j && j < w.ls.len()
            &&& 0 <= j < w2.ls.len()
            &&& 0 <= n <= w2.ls[j].acts.len()
            &&& whole_next(old, u, new, w, w2, fs)[j] == put_all(b, w2.ls[j].acts.skip(n))
        }),
{
    let j = w2.who[c];
    lemma_leads(old, u, new, w, w2, h, c);
    if w.who.contains_key(c) {
        crate::home_rtt::lemma_same_who(h, old, u, new, w, w2, c);
    } else {
        lemma_new_acts(old, u, new, w, w2, h, c);
    }
    reveal(whole_next);
}

/// The unit and the lives before and after it.
#[verifier::opaque]
spec fn went(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World) -> bool {
    unit_at(h, old, u, new, w, w2) && acts_as(w2, acts_next(old, u, new, w))
}

proof fn lemma_went(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        went(h, run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0),
{
    hide(server_ok_run);
    hide(led_of);
    hide(acts_as);
    lemma_unit_at(h, cfg, run, units, i);
    crate::sent_on::lemma_led_acts(run, units, i);
    reveal(went);
}

/// The unit is no transmit of the life of slot `c`, which has all its acts still.
#[verifier::spinoff_prover]
proof fn lemma_not_own(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        went(h, old, u, new, w, w2),
        w2.who.contains_key(c),
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
        !(u is Transmit && u->Transmit_slot == c),
    ensures
        0 <= w2.who[c] < w2.ls.len(),
        0 <= had(w, w2.who[c]) <= w2.ls[w2.who[c]].acts.len(),
        !(u is Transmit && w.who[u->Transmit_slot] == w2.who[c]),
{
    reveal(went);
    reveal(had);
    let j = w2.who[c];
    lemma_put_one(h, old, u, new, w, w2, Seq::empty(), c);
    if u is Transmit && w.who[u->Transmit_slot] == j {
        lemma_tx_other(h, old, u, new, w, w2, c);
    }
}

/// What each life gained in a unit that is no transmit of its own.
#[verifier::opaque]
spec fn gains_quiet(u: Unit, w: World, w2: World) -> bool {
    forall|j: int| 0 <= j < w2.ls.len() && 0 <= had(w, j) <= w2.ls[j].acts.len() && !(u is Transmit && w.who[u->Transmit_slot] == j) ==> all_quiet(
        (#[trigger] w2.ls[j]).acts.skip(had(w, j)))
}

#[verifier::spinoff_prover]
proof fn lemma_gains_quiet(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        gains_quiet(units[i], led_of(run, units, i).0, led_of(run, units, i + 1).0),
{
    hide(server_ok_run);
    hide(led_of);
    let (u, w, w2) = (units[i], led_of(run, units, i).0, led_of(run, units, i + 1).0);
    assert forall|j: int| 0 <= j < w2.ls.len() && 0 <= had(w, j) <= w2.ls[j].acts.len() && !(u is Transmit && w.who[u->Transmit_slot] == j) implies all_quiet(
        (#[trigger] w2.ls[j]).acts.skip(had(w, j))) by {
        lemma_gain_quiet(h, cfg, run, units, i, j);
    }
    reveal(gains_quiet);
}

/// Each slot's.
#[verifier::spinoff_prover]
proof fn lemma_quit_all(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>)
    requires
        went(h, old, u, new, w, w2),
        gains_quiet(u, w, w2),
    ensures
        quit_acts(old, u, new, w, w2, fs),
{
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && !(new.slots[c].q.h3s.conn.v_phase_spec() is Open) && !(u is Transmit && u->Transmit_slot == c) implies quit_of(
        old, u, new, w, w2, fs, c) by {
        lemma_not_own(h, old, u, new, w, w2, c);
        assert(all_quiet(w2.ls[w2.who[c]].acts.skip(had(w, w2.who[c])))) by {
            reveal(gains_quiet);
        }
        lemma_quit_slot(h, old, u, new, w, w2, fs, c);
    }
    reveal(quit_acts);
}

#[verifier::spinoff_prover]
proof fn lemma_quit_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, fs: Seq<Seq<Act>>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        quit_acts(run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0, fs),
{
    hide(server_ok_run);
    hide(led_of);
    lemma_went(h, cfg, run, units, i);
    lemma_gains_quiet(h, cfg, run, units, i);
    lemma_quit_all(h, run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0, fs);
}

/// Two slots have two lives.
proof fn lemma_tx_other(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        u is Transmit,
        w2.who.contains_key(c),
        w.who[u->Transmit_slot] == w2.who[c],
    ensures
        u->Transmit_slot == c,
{
    let e = u->Transmit_slot;
    assert(world_ok(old, w) && world_ok(new, w2) && unit_ok(old, u, new)) by {
        reveal(unit_at);
    }
    assert(sent_ok(old, e, u->Transmit_now, new));
    assert(w.who.dom().contains(e) && w2.who.dom().contains(e));
    crate::home_rtt::lemma_same_who(h, old, u, new, w, w2, e);
    lemma_leads(old, u, new, w, w2, h, c);
    lemma_leads(old, u, new, w, w2, h, e);
}

/// What one unit goes by.
#[verifier::opaque]
pub open spec fn shut_facts(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>) -> bool {
    &&& wait_facts(h, old, u, new, w, w2, fs)
    &&& quit_acts(old, u, new, w, w2, fs)
    &&& paths_named(h, old, w, fs) && all_waited(h, old, w, fs) && all_proved(h, old, w, fs)
}

/// No packet more: the timer alone moves a connection.
#[verifier::spinoff_prover]
proof fn lemma_calm_road(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, b: Seq<Act>, g: Seq<Act>)
    requires
        unit_at(h, old, u, new, w, w2),
        slots_on_paths(new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        !(u is Transmit && u->Transmit_slot == c),
        old.slots[c].addrs.contains_key(road_id(old.slots[c].q)),
        new.slots[c].q.h3s.conn.rx_log.len() == old.slots[c].q.h3s.conn.rx_log.len(),
    ensures
        calm_road(Calm { x: old.slots[c].q.h3s.conn, y: new.slots[c].q.h3s.conn, m: old.slots[c].addrs, m2: new.slots[c].addrs, b, g }),
{
    hide(delivered);
    assert(unit_ok(old, u, new) && unit_turn(old, u)) by {
        reveal(unit_at);
    }
    let (s, n) = (old.slots[c], new.slots[c]);
    lemma_slot_addrs(old, u, new, c);
    reveal(hears);
    match u {
        Unit::Datagram { d, from, now, rnd } => if hears(old, u, new, c) {
            lemma_heard_road(old, u, new, c);
        } else {
            lemma_dgram_still(old, d, from, now, rnd, new, c);
        },
        Unit::Timer { .. } => lemma_timed_road(old, u, new, c),
        Unit::Pump { .. } => {
            crate::home_unit::lemma_pumped_is(old, u, new);
            if hears(old, u, new, c) {
                lemma_heard_road(old, u, new, c);
            } else {
                assert(n == s);
            }
        },
        Unit::Transmit { slot, now } => {
            assert(sent_ok(old, slot, now, new));
            assert(n == s);
        },
        Unit::Slot { c: e } => if e == c {
            lemma_calls_still(s, n);
        } else {
            assert(n == s);
        },
        Unit::Part { c: e, end, now } => if e == c {
            assert(part_step(s.q, end, now, n.q));
            lemma_calls_still(s, n);
        } else {
            assert(n == s);
        },
        _ => {
            assert(n == s);
        },
    }
}

/// A datagram of which it processed no packet, or a backlog step that processed none.
proof fn lemma_heard_road(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        hears(old, u, new, c),
        new.slots[c].q.h3s.conn.rx_log.len() == old.slots[c].q.h3s.conn.rx_log.len(),
    ensures
        road_id(new.slots[c].q) == road_id(old.slots[c].q),
{
    hide(came_along);
    let (s, n) = (old.slots[c], new.slots[c]);
    reveal(hears);
    if let Unit::Datagram { d, from, now, rnd } = u {
        assert(dispatch_ok(old, d, from, now, rnd, new));
        let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
            path_of(s, from, path, n) && #[trigger] receive_step(s.q, d, path, now, rnd, n.q, ev);
        lemma_followed_receive(s.q, d, path, now, rnd, n.q, ev);
        lemma_along_road(s.q.h3s.conn, n.q.h3s.conn, path);
    } else {
        crate::home_unit::lemma_pumped_is(old, u, new);
        let (now, rnd) = (u->Pump_now, u->Pump_rnd);
        let (e, ev, prog) = pumped(old, u, new);
        let path = match stash_path(s.q) {
            Some(p) => p,
            None => 0,
        };
        lemma_followed_pump(s.q, now, rnd, n.q, ev, prog, path);
        lemma_along_road(s.q.h3s.conn, n.q.h3s.conn, path);
    }
}

proof fn lemma_along_road(a: SpecConn, b: SpecConn, path: PathId)
    requires
        came_along(a, b, path),
        b.rx_log.len() == a.rx_log.len(),
    ensures
        b.paths.paths.active_spec() == a.paths.paths.active_spec(),
{
    reveal(quic::api_spec::followed::rx_still);
}

/// A timer.
#[verifier::spinoff_prover]
proof fn lemma_timed_road(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        u is Timer,
        slots_on_paths(new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].addrs.contains_key(road_id(old.slots[c].q)),
    ensures
        ({
            let (x, y) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
            let (p, q) = (x.paths.paths.active_spec(), y.paths.paths.active_spec());
            new.slots[c].addrs.contains_key(q) && (q == p || asks(val(x, p)) && val(y, q).state is Validated)
        }),
{
    let (now, rnd) = (u->Timer_now, u->Timer_rnd);
    let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
        old.timers.contains_key(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] timeout_step(
            old.slots[e].q, now, rnd.conn, new.slots[e].q, ev) && units_frame(old, new, Some(e)) && new.slots[e].addrs == old.slots[e].addrs;
    if e == c {
        let (a, b) = (old.slots[c].q, new.slots[c].q);
        let (x, y) = (a.h3s.conn, b.h3s.conn);
        lemma_still_timeout(a, now, rnd.conn, b, ev);
        if road_id(b) != road_id(a) {
            assert(x.paths.paths.wf()) by {
                assert(crate::dropped::slot_sound(a)) by {
                    reveal(crate::dropped::slots_sound);
                }
                reveal(crate::dropped::slot_sound);
                reveal(quic::api::conn::conn_inv);
            }
            assert(y.paths.paths.wf()) by {
                reveal(timeout_step);
                reveal(trs_lawful);
            }
            x.paths.paths.lemma_wf();
            lemma_val_path(x, road_id(a));
            lemma_val_path(y, road_id(b));
            lemma_held(new, c);
        }
    } else {
        assert(new.slots[c] == old.slots[c]);
    }
}

/// What it did to the paths, if no packet came.
#[verifier::spinoff_prover]
proof fn lemma_calm_fed(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, b: Seq<Act>, g: Seq<Act>)
    requires
        unit_ok(old, u, new),
        !(u is Transmit && u->Transmit_slot == c),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.rs is Some,
        slots_on_paths(old),
        paths_kept(old),
        new.slots[c].q.h3s.conn.rx_log.len() == old.slots[c].q.h3s.conn.rx_log.len(),
    ensures
        calm_paths(Calm { x: old.slots[c].q.h3s.conn, y: new.slots[c].q.h3s.conn, m: old.slots[c].addrs, m2: new.slots[c].addrs, b, g }),
{
    let (x, y) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    let m = old.slots[c].addrs;
    let r = lemma_unit_fed(old, u, new, c);
    lemma_slot_addrs(old, u, new, c);
    reveal(conn_fed);
    let l = y.rx_log.skip(x.rx_log.len() as int);
    assert(l.len() == 0);
    assert forall|p: PathId, n: int| tr(x.paths.paths, p).len() <= n < tr(y.paths.paths, p).len() implies !of_send(#[trigger] tr(y.paths.paths, p)[n]) && !is_note(
        tr(y.paths.paths, p)[n]) by {
        assert(backed(l, p, tr(y.paths.paths, p)[n]));
    }
    assert forall|p: PathId| !#[trigger] m.contains_key(p) implies tr(x.paths.paths, p).len() == 0 by {
        assert(slot_on_paths(old.slots[c])) by {
            reveal(slots_on_paths);
        }
        lemma_conn_paths(old.slots[c].q.v_conn_spec());
        assert(!m.dom().contains(p));
        assert(!x.paths.paths.has(p));
        reveal(paths_kept);
        assert(!x.paths.paths.ever(p));
    }
    reveal(calm_paths);
}

/// A slot that the unit did not let send.
#[verifier::spinoff_prover]
proof fn lemma_shut_calm(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        shut_facts(h, old, u, new, w, w2, fs),
        w.who.contains_key(c) && w2.who.contains_key(c),
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
        !(u is Transmit && u->Transmit_slot == c),
        shut_since(fs[w.who[c]]) || stays_told(h, old.slots[c].q.h3s.conn, old.slots[c].addrs, fs[w.who[c]]),
    ensures
        ({
            let g = whole_next(old, u, new, w, w2, fs)[w2.who[c]];
            shut_since(g) || stays_told(h, new.slots[c].q.h3s.conn, new.slots[c].addrs, g)
        }),
{
    hide(stays_told);
    let gs = whole_next(old, u, new, w, w2, fs);
    let (b, g) = (fs[w.who[c]], gs[w2.who[c]]);
    let (x, y) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    assert(wait_facts(h, old, u, new, w, w2, fs) && b.is_prefix_of(g) && forall|i: int| b.len() <= i < g.len() ==> quiet_act(#[trigger] g[i]) && !(g[i] is Sent)) by {
        reveal(shut_facts);
        reveal(quit_acts);
        reveal(quit_of);
    }
    if shut_since(b) {
        lemma_shut_more(b, g);
    } else if exists|n: int| b.len() <= n < g.len() && (#[trigger] g[n]) is Opened {
        let n = choose|n: int| b.len() <= n < g.len() && (#[trigger] g[n]) is Opened;
        lemma_shut_at(g, n);
    } else {
        assert(unit_at(h, old, u, new, w, w2) && wholes(w.ls, fs) && wholes(w2.ls, gs) && heard_ok(old, w) && heard_ok(new, w2) && amps_told(h, old, w) && amps_told(
            h, new, w2) && slots_on_paths(old) && slots_on_paths(new) && paths_kept(old)) by {
            reveal(wait_facts);
            reveal(road_facts);
        }
        crate::home_rtt::lemma_same_who(h, old, u, new, w, w2, c);
        assert(world_ok(old, w) && world_ok(new, w2) && unit_ok(old, u, new)) by {
            reveal(unit_at);
        }
        lemma_told_laws(h, old, u, new, w, w2, fs, c);
        lemma_plains_told(h, cfg, old, w, fs, c);
        lemma_plains_told(h, cfg, new, w2, gs, c);
        assert(plains(g) == plains(b)) by {
            assert(g.take(b.len() as int) == b);
            lemma_plains_none(g, b.len() as int);
        }
        assert(rx_pkts(x).len() == x.rx_log.len() && rx_pkts(y).len() == y.rx_log.len());
        let f = Calm { x, y, m: old.slots[c].addrs, m2: new.slots[c].addrs, b, g };
        assert(old.slots[c].addrs.contains_key(road_id(old.slots[c].q))) by {
            reveal(stays_told);
        }
        lemma_calm_fed(old, u, new, c, b, g);
        lemma_calm_road(h, old, u, new, w, w2, c, b, g);
        assert(calm_acts(b, g)) by {
            assert forall|i: int| b.len() <= i < g.len() implies calm_act(#[trigger] g[i]) by {
                assert(quiet_act(g[i]));
            }
        }
        lemma_calm_stays(h, f);
    }
}

/// The slot that sends: what the path `p` waits on is out.
#[verifier::spinoff_prover]
proof fn lemma_sent_waits(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, p: PathId, ps: Seq<PathId>)
    requires
        road_facts(h, old, u, new, w, w2, fs),
        u is Transmit,
        w.who.contains_key(u->Transmit_slot),
        ({
            let c = u->Transmit_slot;
            let (b, g) = (fs[w.who[c]], whole_next(old, u, new, w, w2, fs)[w.who[c]]);
            let (x, y) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
            let k = new.hist.len() - old.hist.len();
            &&& b.is_prefix_of(g)
            &&& forall|i: int| b.len() <= i < g.len() ==> (#[trigger] g[i]) is Sent
            &&& sent_vals(new.hist, old.hist.len() as int, x, y, ps, k)
            &&& forall|e: int| 0 <= e < k ==> #[trigger] crate::answered::sent_asked(old, c, new, ps, e)
            &&& waits_told(h, x, old.slots[c].addrs, b)
            &&& old.slots[c].addrs.contains_key(p)
            &&& asks(val(y, p))
        }),
    ensures
        waiting(h, whole_next(old, u, new, w, w2, fs)[w.who[u->Transmit_slot]], asks_with(val(new.slots[u->Transmit_slot].q.h3s.conn, p)), old.slots[u->Transmit_slot].addrs[p]),
{
    hide(out_at);
    let c = u->Transmit_slot;
    let (b, g) = (fs[w.who[c]], whole_next(old, u, new, w, w2, fs)[w.who[c]]);
    let (x, y) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    let m = old.slots[c].addrs;
    let (t, z) = (tr(x.paths.paths, p), tr(y.paths.paths, p));
    let d = asks_with(val(y, p));
    let k = new.hist.len() - old.hist.len();
    assert(tr_grew(t, z) && forall|n: int| t.len() <= n < z.len() ==> of_send(#[trigger] z[n])) by {
        reveal(sent_vals);
    }
    lemma_val_sent(t, z);
    if asks(val(x, p)) && asks_with(val(x, p)) == d {
        assert(waiting(h, b, d, m[p])) by {
            reveal(waits_told);
        }
        assert forall|n: int| b.len() <= n < g.len() implies !ends_wait(#[trigger] g[n], m[p]) by {
            assert(g[n] is Sent);
        }
        assert forall|n: int| b.len() <= n < g.len() implies !answered_by(#[trigger] g[n], d) by {
            assert(g[n] is Sent);
        }
        lemma_waiting_more(h, b, g, d, m[p]);
    } else {
        let n = choose|n: int| t.len() <= n < z.len() && (#[trigger] z[n]) is Asked && z[n]->Asked_data@ == d;
        let mm = x.v_out_log().len() as int;
        let e = choose|e: int| 0 <= e < k && #[trigger] ps[e] == p && asked_by(tr(y.paths.paths, p)[n], y.v_out_log()[mm + e]);
        assert(0 <= e < k && ps[e] == p && asked_by(z[n], y.v_out_log()[mm + e])) by {
            reveal(sent_vals);
        }
        assert(crate::answered::sent_asked(old, c, new, ps, e));
        let i = lemma_sent_place(h, old, u, new, w, w2, fs, e);
        let at = old.hist.len() + e;
        assert(new.hist.is_prefix_of(h)) by {
            reveal(road_facts);
            reveal(unit_at);
        }
        assert(h.take(new.hist.len() as int)[at] == h[at]);
        assert(h[at] == new.hist[at]);
        assert(asks_at(h, g, i, d, m[p]));
        assert(out_at(h, g, i, d, m[p])) by {
            reveal(out_at);
            assert forall|v: int| i < v < g.len() implies !ends_wait(#[trigger] g[v], m[p]) && !answered_by(g[v], d) by {
                assert(g[v] is Sent);
            }
        }
        reveal(waiting);
    }
}

/// ... and it stays.
#[verifier::spinoff_prover]
proof fn lemma_sent_stays(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>)
    requires
        road_facts(h, old, u, new, w, w2, fs),
        unit_ok(old, u, new),
        u is Transmit,
        w.who.contains_key(u->Transmit_slot),
        old.slots.contains_key(u->Transmit_slot) && new.slots.contains_key(u->Transmit_slot),
        ({
            let c = u->Transmit_slot;
            let (b, g) = (fs[w.who[c]], whole_next(old, u, new, w, w2, fs)[w.who[c]]);
            &&& b.is_prefix_of(g)
            &&& forall|i: int| b.len() <= i < g.len() ==> (#[trigger] g[i]) is Sent
            &&& stays_told(h, old.slots[c].q.h3s.conn, old.slots[c].addrs, b)
        }),
    ensures
        stays_told(h, new.slots[u->Transmit_slot].q.h3s.conn, new.slots[u->Transmit_slot].addrs, whole_next(old, u, new, w, w2, fs)[w.who[u->Transmit_slot]]),
{
    hide(proven);
    let c = u->Transmit_slot;
    let (b, g) = (fs[w.who[c]], whole_next(old, u, new, w, w2, fs)[w.who[c]]);
    let (x, y) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
    let m = old.slots[c].addrs;
    let now = u->Transmit_now;
    assert(sent_ok(old, c, now, new));
    let ps = lemma_unit_vals(old, c, now, new);
    lemma_sends_still(old, c, now, new);
    assert(new.slots[c].addrs == m);
    assert forall|p: PathId| #[trigger] m.contains_key(p) && asks(val(y, p)) implies waiting(h, g, asks_with(val(y, p)), m[p]) by {
        lemma_sent_waits(h, old, u, new, w, w2, fs, p, ps);
    }
    assert(waits_told(h, y, m, g)) by {
        reveal(waits_told);
    }
    assert forall|p: PathId| #[trigger] m.contains_key(p) && val(y, p).state is Validated implies proven(h, g, m[p]) by {
        let (t, z) = (tr(x.paths.paths, p), tr(y.paths.paths, p));
        assert(tr_grew(t, z) && forall|n: int| t.len() <= n < z.len() ==> of_send(#[trigger] z[n])) by {
            reveal(sent_vals);
        }
        lemma_val_sent(t, z);
        assert(proven(h, b, m[p])) by {
            reveal(valid_told);
        }
        lemma_proven_more(h, b, g, m[p]);
    }
    assert(valid_told(h, y, m, g)) by {
        reveal(valid_told);
    }
    let r = road_id(old.slots[c].q);
    assert forall|i: int| b.len() <= i < g.len() implies !is_silent(#[trigger] g[i]) && !(g[i] is Opened) && !(g[i] is Dropped) by {
        assert(g[i] is Sent);
    }
    assert(g.take(b.len() as int) == b);
    lemma_still(h, g, b.len() as int);
    if waited_out(h, b, m[r]) {
        lemma_out_more(h, b, g, m[r]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_shut_sent(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>)
    requires
        shut_facts(h, old, u, new, w, w2, fs),
        u is Transmit,
        w.who.contains_key(u->Transmit_slot) && w2.who.contains_key(u->Transmit_slot),
        !(new.slots[u->Transmit_slot].q.h3s.conn.v_phase_spec() is Open),
        ({
            let (c, b) = (u->Transmit_slot, fs[w.who[u->Transmit_slot]]);
            !(old.slots[c].q.h3s.conn.v_phase_spec() is Open) && shut_since(b) || stays_told(h, old.slots[c].q.h3s.conn, old.slots[c].addrs, b)
        }),
    ensures
        ({
            let c = u->Transmit_slot;
            let g = whole_next(old, u, new, w, w2, fs)[w2.who[c]];
            shut_since(g) || stays_told(h, new.slots[c].q.h3s.conn, new.slots[c].addrs, g)
        }),
{
    hide(stays_told);
    let c = u->Transmit_slot;
    assert(road_facts(h, old, u, new, w, w2, fs)) by {
        reveal(shut_facts);
        reveal(wait_facts);
    }
    assert(unit_at(h, old, u, new, w, w2) && acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(road_facts);
    }
    lemma_tx_acts(old, u, new, w, w2, h);
    lemma_tx_plain(h, old, u, new, w, w2, fs);
    crate::home_rtt::lemma_same_who(h, old, u, new, w, w2, c);
    assert(unit_ok(old, u, new)) by {
        reveal(unit_at);
    }
    let (b, g) = (fs[w.who[c]], whole_next(old, u, new, w, w2, fs)[w.who[c]]);
    if stays_told(h, old.slots[c].q.h3s.conn, old.slots[c].addrs, b) {
        lemma_sent_stays(h, old, u, new, w, w2, fs);
    } else {
        assert forall|i: int| b.len() <= i < g.len() implies quiet_act(#[trigger] g[i]) by {
            assert(g[i] is Sent && on_at(h, false, road(old, c), g[i]));
        }
        lemma_shut_more(b, g);
    }
}

/// A life begun in the unit that ended it.
#[verifier::spinoff_prover]
proof fn lemma_shut_new(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId)
    requires
        shut_facts(h, old, u, new, w, w2, fs),
        !w.who.contains_key(c) && w2.who.contains_key(c),
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        shut_since(whole_next(old, u, new, w, w2, fs)[w2.who[c]]),
{
    let gs = whole_next(old, u, new, w, w2, fs);
    let j = w2.who[c];
    let g = gs[j];
    assert(quit_acts(old, u, new, w, w2, fs) && road_facts(h, old, u, new, w, w2, fs)) by {
        reveal(shut_facts);
        reveal(wait_facts);
    }
    assert(unit_at(h, old, u, new, w, w2) && acts_as(w2, acts_next(old, u, new, w)) && wholes(w2.ls, gs)) by {
        reveal(road_facts);
    }
    lemma_new_acts(old, u, new, w, w2, h, c);
    assert forall|i: int| 0 <= i < g.len() implies quiet_act(#[trigger] g[i]) by {
        reveal(quit_acts);
        reveal(quit_of);
    }
    let l = w2.ls[j];
    assert(strip(g) == strip(l.acts) && starts(g) && starts(l.acts)) by {
        reveal(wholes);
    }
    lemma_strip_first(g);
    lemma_strip_first(l.acts);
    assert(ticks_ok(new.hist, l));
    assert(blank(g[0]) == blank(l.acts[0]));
    lemma_shut_at(g, 0);
}

/// One unit.
#[verifier::spinoff_prover]
proof fn lemma_shut_unit(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>)
    requires
        shut_facts(h, old, u, new, w, w2, fs),
        all_shut(h, old, w, fs),
    ensures
        all_shut(h, new, w2, whole_next(old, u, new, w, w2, fs)),
{
    hide(stays_told);
    let gs = whole_next(old, u, new, w, w2, fs);
    assert(wait_facts(h, old, u, new, w, w2, fs) && paths_named(h, old, w, fs) && all_waited(h, old, w, fs) && all_proved(h, old, w, fs)) by {
        reveal(shut_facts);
    }
    assert(road_facts(h, old, u, new, w, w2, fs) && slots_on_paths(old)) by {
        reveal(wait_facts);
    }
    assert(unit_at(h, old, u, new, w, w2)) by {
        reveal(road_facts);
    }
    assert(world_ok(old, w) && world_ok(new, w2)) by {
        reveal(unit_at);
    }
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && !(new.slots[c].q.h3s.conn.v_phase_spec() is Open) implies shut_since(gs[w2.who[c]]) || stays_told(
        h, new.slots[c].q.h3s.conn, new.slots[c].addrs, gs[w2.who[c]]) by {
        if w.who.contains_key(c) {
            assert(old.slots.dom().contains(c) && new.slots.dom().contains(c));
            if old.slots[c].q.h3s.conn.v_phase_spec() is Open {
                lemma_told_laws(h, old, u, new, w, w2, fs, c);
                lemma_open_stays(h, old, w, fs, c);
            } else {
                reveal(all_shut);
            }
            if u is Transmit && u->Transmit_slot == c {
                lemma_shut_sent(h, old, u, new, w, w2, fs);
            } else {
                lemma_shut_calm(h, cfg, old, u, new, w, w2, fs, c);
            }
        } else {
            lemma_shut_new(h, old, u, new, w, w2, fs, c);
        }
    }
    reveal(all_shut);
}

// =====================================================================================================================
// The run
// =====================================================================================================================

#[verifier::spinoff_prover]
proof fn lemma_shut_facts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        shut_facts(h, run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i)),
        whole_of(run, units, i + 1) == whole_next(run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i)),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    hide(whole_of);
    lemma_wait_facts(h, cfg, run, units, i);
    lemma_quit_acts(h, cfg, run, units, i, whole_of(run, units, i));
    lemma_paths_named(h, cfg, run, units, i);
    lemma_all_waited(h, cfg, run, units, i);
    lemma_all_proved(h, cfg, run, units, i);
    reveal(shut_facts);
}

/// At every view.
#[verifier::spinoff_prover]
pub proof fn lemma_all_shut(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        all_shut(h, run[k], led_of(run, units, k).0, whole_of(run, units, k)),
    decreases k,
{
    hide(server_ok_run);
    hide(run_ok);
    hide(whole_of);
    if k == 0 {
        reveal(all_shut);
        assert(led_of(run, units, 0).0.who == Map::<ConnId, int>::empty());
    } else {
        lemma_all_shut(h, cfg, run, units, k - 1);
        lemma_shut_facts(h, cfg, run, units, k - 1);
        lemma_shut_unit(h, cfg, run[k - 1], units[k - 1], run[k], led_of(run, units, k - 1).0, led_of(run, units, k).0, whole_of(run, units, k - 1));
    }
}

} // verus!

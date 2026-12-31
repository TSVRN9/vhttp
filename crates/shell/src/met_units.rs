//! `met_paths::met_told` over a unit that is no transmit (row mm-rec-paths): such a unit sends no challenge; the answers the
//! path takes are counted by the acts; no timed challenge is replaced, of a connection whose timers were served; and where
//! the path came to carry 1200 bytes, the acts have the Handshake packet or the answer that says so.

#[allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use quic::api_spec::path_met::started_free;

use crate::amps::{lemma_since_all, no_drop};
use crate::chal_dgram::acts_of;
use crate::chal_answered::tables_wf;
use crate::chal_still::heard_some;
use crate::roads::open_slot;
use crate::master::*;
use crate::met_paths::{asked_pairs, met_told};
use crate::met_steps::{answers_new_told, lemma_met_step};
use crate::roads::plains;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::amp::AmpEv;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_fed::{backed, conn_fed, hs_on};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_on::of_send;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{tr, tr_grew};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_run::{run_may, val_may, val_run, val_step};
use quic::codes::MIN_INITIAL_DATAGRAM;
use quic::api_spec::conn_view::SpecConn;
use quic::datagram::PathId;
use quic::path::Paths;
use quic::route::ConnId;
use quic::path::{expiry, past_push, timed, SpecPath, PAST_CAP};

verus! {

/// The newest sends the path remembers are the newest of the history's, in order.
pub proof fn lemma_ring(t: Seq<AmpEv>)
    ensures
        val_run(t).sent.len() <= PAST_CAP,
        val_run(t).sent.len() <= asked_pairs(t).len(),
        forall|j: int| 0 <= j < val_run(t).sent.len() ==> asked_pairs(t)[asked_pairs(t).len() - val_run(t).sent.len() + j] == ((
            #[trigger] val_run(t).sent[j]).0@, val_run(t).sent[j].1),
    decreases t.len(),
{
    if t.len() == 0 {
        return;
    }
    let d = t.drop_last();
    lemma_ring(d);
    let (v, v2) = (val_run(d), val_run(t));
    assert(v2 == val_step(v, t.last()));
    match t.last() {
        AmpEv::Asked { data, padded, .. } => {
            assert(v2.sent == past_push(v.sent, (data, padded)));
            assert(asked_pairs(t) =~= asked_pairs(d).push((data@, padded)));
            let n = asked_pairs(t).len() as int;
            assert forall|j: int| 0 <= j < v2.sent.len() implies asked_pairs(t)[n - v2.sent.len() + j] == ((#[trigger] v2.sent[j]).0@,
                v2.sent[j].1) by {
                if j < v2.sent.len() - 1 {
                    let j0 = if v.sent.len() < PAST_CAP { j } else { j + 1 };
                    assert(v2.sent[j] == v.sent[j0]);
                }
            }
        },
        _ => {
            assert(v2.sent == v.sent);
            assert(asked_pairs(t) =~= asked_pairs(d));
        },
    }
}

/// An event that may make the path carry 1200 bytes.
pub open spec fn widens(t2: Seq<AmpEv>, e: int) -> bool {
    t2[e] is Validated || (t2[e] is Answered && val_run(t2.take(e)).sent.contains((t2[e]->Answered_0, true)))
}

/// Where the path came to carry 1200 bytes, an event past `t` says why.
pub proof fn lemma_wide_new(t: Seq<AmpEv>, t2: Seq<AmpEv>)
    requires
        tr_grew(t, t2),
        val_run(t2).mtu_ok,
        !val_run(t).mtu_ok,
    ensures
        exists|e: int| t.len() <= e < t2.len() && #[trigger] widens(t2, e),
    decreases t2.len(),
{
    if t2.len() == t.len() {
        assert(t2 =~= t);
    }
    let d = t2.drop_last();
    assert(tr_grew(t, d));
    let last = t2.len() - 1;
    assert(t2.take(last) =~= d);
    if val_run(d).mtu_ok {
        lemma_wide_new(t, d);
        let e = choose|e: int| t.len() <= e < d.len() && #[trigger] widens(d, e);
        assert(d.take(e) =~= t2.take(e));
        assert(widens(t2, e));
    } else {
        assert(val_run(t2) == val_step(val_run(d), t2.last()));
        assert(widens(t2, last));
    }
}

/// No validation was started over a timed challenge: the new events sent none, and started at `now` at the latest, which the
/// challenge timed before them had not reached.
pub proof fn lemma_started_free(t: Seq<AmpEv>, t2: Seq<AmpEv>, now: u64)
    requires
        tr_grew(t, t2),
        run_may(t2),
        forall|e: int| t.len() <= e < t2.len() ==> !((#[trigger] t2[e]) is Asked),
        forall|e: int| t.len() <= e < t2.len() && (#[trigger] t2[e]) is Started ==> t2[e]->Started_now <= now,
        val_run(t).challenge is Some && !val_run(t).owed ==> now < (val_run(t).challenge->0).1,
    ensures
        started_free(t, t2),
{
    assert forall|e: int| t.len() <= e < t2.len() && (#[trigger] t2[e]) is Started implies val_run(t2.take(e)).owed || val_run(t2.take(e)).challenge is None by {
        lemma_untimed(t, t2, now, e);
        let u = t2.take(e + 1);
        quic::api_spec::path_run::lemma_may_before(u, t2);
        assert(u.drop_last() =~= t2.take(e) && u.last() == t2[e]);
        assert(val_may(val_run(t2.take(e)), t2[e]));
    }
}

proof fn lemma_untimed(t: Seq<AmpEv>, t2: Seq<AmpEv>, now: u64, e: int)
    requires
        tr_grew(t, t2),
        t.len() <= e <= t2.len(),
        forall|i: int| t.len() <= i < t2.len() ==> !((#[trigger] t2[i]) is Asked),
        val_run(t).challenge is Some && !val_run(t).owed ==> now < (val_run(t).challenge->0).1,
    ensures
        val_run(t2.take(e)).challenge is Some && !val_run(t2.take(e)).owed ==> now < (val_run(t2.take(e)).challenge->0).1,
    decreases e,
{
    if e == t.len() {
        assert(t2.take(e) =~= t);
    } else {
        lemma_untimed(t, t2, now, e - 1);
        let u = t2.take(e);
        assert(u.drop_last() =~= t2.take(e - 1));
        assert(u.last() == t2[e - 1]);
        assert(val_run(u) == val_step(val_run(t2.take(e - 1)), t2[e - 1]));
    }
}

/// Acts that sent nothing past `a` sent `x` what `a` did.
proof fn lemma_sends_still(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, x: Addr)
    requires
        a.is_prefix_of(b),
        forall|k: int| a.len() <= k < b.len() ==> !((#[trigger] b[k]) is Sent),
    ensures
        asks_sent_to(h, b, x) == asks_sent_to(h, a, x),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let c = b.drop_last();
        assert(a.is_prefix_of(c)) by {
            assert(c.take(a.len() as int) =~= b.take(a.len() as int));
        }
        assert forall|k: int| a.len() <= k < c.len() implies !((#[trigger] c[k]) is Sent) by {
            assert(c[k] == b[k]);
        }
        lemma_sends_still(h, a, c, x);
        assert(!(b[b.len() - 1] is Sent));
        assert(asks_sent_to(h, b, x) =~= asks_sent_to(h, c, x));
    }
}

/// ... so no act past `a` sent two challenges.
proof fn lemma_one_still(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, x: Addr)
    requires
        a.is_prefix_of(b),
        forall|k: int| a.len() <= k < b.len() ==> !((#[trigger] b[k]) is Sent),
        crate::met_paths::one_an_act(h, a, x),
    ensures
        crate::met_paths::one_an_act(h, b, x),
{
    assert forall|n: int| 0 <= n < b.len() implies #[trigger] asks_sent_to(h, b.take(n + 1), x).len() <= asks_sent_to(h, b.take(n), x).len() + 1 by {
        if n < a.len() {
            assert(b.take(n + 1) =~= a.take(n + 1) && b.take(n) =~= a.take(n));
        } else {
            lemma_still_at(h, a, b, x, n);
            lemma_still_at(h, a, b, x, n + 1);
        }
    }
}

proof fn lemma_still_at(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, x: Addr, n: int)
    requires
        a.is_prefix_of(b),
        forall|k: int| a.len() <= k < b.len() ==> !((#[trigger] b[k]) is Sent),
        a.len() <= n <= b.len(),
    ensures
        asks_sent_to(h, b.take(n), x) == asks_sent_to(h, a, x),
{
    let c = b.take(n);
    assert(a.is_prefix_of(c)) by {
        assert(c.take(a.len() as int) =~= b.take(a.len() as int));
    }
    assert forall|k: int| a.len() <= k < c.len() implies !((#[trigger] c[k]) is Sent) by {
        assert(c[k] == b[k]);
    }
    lemma_sends_still(h, a, c, x);
}

/// What the acts `a` had of a path's carrying 1200 bytes, the longer acts `b` have.
pub(crate) proof fn lemma_carried_on(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, x: Addr)
    requires
        a.is_prefix_of(b),
        no_drop(a),
        no_drop(b),
        carried_full(h, a, x),
    ensures
        carried_full(h, b, x),
{
    lemma_since_all(h, a, x);
    lemma_since_all(h, b, x);
    if exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x) {
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == x);
        assert(b.take(a.len() as int)[i] == b[i]);
        assert(b[i] == a[i]);
    } else {
        crate::counted::lemma_answered_more(h, a, b, x, true);
    }
}

/// What unit `i` says of one path of slot `c`, held before and after it.
pub open spec fn met_unit(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, p: PathId, k: int) -> bool {
    met_told(h, acts_of(run, units, i, c, k), run[k].slots[c].q.h3s.conn.paths.paths.path(p), run[i].slots[c].addrs[p])
}

/// A unit that is no transmit keeps it, of a path the table held, of an open connection that had its due timers served and
/// whose clock is at the server's.
#[verifier::spinoff_prover]
pub proof fn lemma_met_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, p: PathId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !(units[i] is Transmit),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i], c),
        open_slot(run[i + 1], c),
        crate::wake::timers_run(run[i], c, run[i].last_now),
        run[i].last_now < u64::MAX,
        run[i + 1].slots[c].q.h3s.conn.now <= run[i].last_now,
        tables_wf(run[i].slots[c].q.h3s.conn.paths.paths, run[i + 1].slots[c].q.h3s.conn.paths.paths),
        run[i].slots[c].q.h3s.conn.paths.paths.has(p),
        run[i].slots[c].addrs.contains_key(p),
        met_unit(h, run, units, i, c, p, i),
    ensures
        met_unit(h, run, units, i, c, p, i + 1),
{
    let (a, b) = (acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1));
    let (pa, pb) = (run[i].slots[c].q.h3s.conn.paths.paths, run[i + 1].slots[c].q.h3s.conn.paths.paths);
    let x = run[i].slots[c].addrs[p];
    let (y, y2) = (pa.path(p), pb.path(p));
    let served = run[i].last_now;
    lemma_unit_path(h, cfg, run, units, i, c, p);
    lemma_unit_sends(h, cfg, run, units, i, c);
    assert(asks_sent_to(h, a, x) == asked_pairs(y.amp_trace) && (val_run(y.amp_trace).mtu_ok ==> carried_full(h, a, x))) by {
        reveal(met_told);
    }
    lemma_unit_answers(h, cfg, run, units, i, c, p);
    if val_run(y2.amp_trace).mtu_ok {
        lemma_unit_carried(h, cfg, run, units, i, c, p);
    }
    lemma_met_quiet(h, a, b, y, y2, x);
}

/// The step of a unit that sent nothing: the history gained no challenge and replaced no timed one, and the acts count its
/// answers and have what it came to carry.
pub(crate) proof fn lemma_met_quiet(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, y: SpecPath, y2: SpecPath, x: Addr)
    requires
        met_told(h, a, y, x),
        a.is_prefix_of(b),
        forall|k: int| a.len() <= k < b.len() ==> !((#[trigger] b[k]) is Sent),
        tr_grew(y.amp_trace, y2.amp_trace),
        run_may(y2.amp_trace),
        started_free(y.amp_trace, y2.amp_trace),
        forall|e: int| y.amp_trace.len() <= e < y2.amp_trace.len() ==> !of_send(#[trigger] y2.amp_trace[e]),
        answers_new_told(h, b, y.amp_trace, y2.amp_trace, x),
        val_run(y2.amp_trace).mtu_ok ==> carried_full(h, b, x),
    ensures
        met_told(h, b, y2, x),
{
    hide(carried_full);
    let (t, t2) = (y.amp_trace, y2.amp_trace);
    lemma_sends_still(h, a, b, x);
    assert(crate::met_paths::one_an_act(h, a, x)) by {
        reveal(met_told);
    }
    lemma_one_still(h, a, b, x);
    lemma_no_asked(t, t2);
    assert(asks_sent_to(h, b, x) =~= asks_sent_to(h, a, x) + asked_pairs(t2.skip(t.len() as int)));
    lemma_met_step(h, a, b, y, y2, x);
}

/// What the unit did to the history of a path the table held.
proof fn lemma_unit_path(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, p: PathId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !(units[i] is Transmit),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i], c),
        open_slot(run[i + 1], c),
        crate::wake::timers_run(run[i], c, run[i].last_now),
        run[i].last_now < u64::MAX,
        run[i + 1].slots[c].q.h3s.conn.now <= run[i].last_now,
        tables_wf(run[i].slots[c].q.h3s.conn.paths.paths, run[i + 1].slots[c].q.h3s.conn.paths.paths),
        run[i].slots[c].q.h3s.conn.paths.paths.has(p),
    ensures
        ({
            let (pa, pb) = (run[i].slots[c].q.h3s.conn.paths.paths, run[i + 1].slots[c].q.h3s.conn.paths.paths);
            let (t, t2) = (pa.path(p).amp_trace, pb.path(p).amp_trace);
            &&& pb.has(p)
            &&& tr_grew(t, t2)
            &&& run_may(t2)
            &&& started_free(t, t2)
            &&& forall|e: int| t.len() <= e < t2.len() ==> !of_send(#[trigger] t2[e])
        }),
{
    let (sa, sb) = (run[i].slots[c].q.h3s.conn, run[i + 1].slots[c].q.h3s.conn);
    let (path, len) = crate::chal_still::lemma_fed_so(h, cfg, run, units, i, c);
    lemma_fed_path(sa, sb, path, len, p);
    let (t, t2) = (sa.paths.paths.path(p).amp_trace, sb.paths.paths.path(p).amp_trace);
    let served = run[i].last_now;
    assert(val_run(t).challenge is Some && !val_run(t).owed ==> served < (val_run(t).challenge->0).1) by {
        lemma_held(sa.paths.paths, sb.paths.paths, false, p);
        lemma_unexpired(run[i], c, served, p);
    }
    assert(run_may(t2)) by {
        lemma_held(sa.paths.paths, sb.paths.paths, true, p);
        reveal(quic::api_spec::path_run::path_ran);
    }
    lemma_no_asked(t, t2);
    lemma_started_free(t, t2, served);
}

/// A path held in a well-formed table, before or after the unit, has its history in the table's, and is as its history says.
proof fn lemma_held(a: Paths, b: Paths, after: bool, p: PathId)
    requires
        tables_wf(a, b),
        (if after { b } else { a }).has(p),
    ensures
        ({
            let ps = if after { b } else { a };
            tr(ps, p) == ps.path(p).amp_trace && quic::path::path_ok(ps.path(p))
        }),
{
    reveal(tables_wf);
    let ps = if after { b } else { a };
    ps.lemma_wf();
    assert(ps.ever(p));
}

/// What the connection was fed, of one path it held: the history went on, with nothing sent, and nothing later than its clock.
proof fn lemma_fed_path(sa: SpecConn, sb: SpecConn, path: Option<PathId>, len: nat, p: PathId)
    requires
        conn_fed(sa, sb, path, len),
        sa.paths.paths.has(p),
        tables_wf(sa.paths.paths, sb.paths.paths),
    ensures
        sb.paths.paths.has(p),
        tr_grew(sa.paths.paths.path(p).amp_trace, sb.paths.paths.path(p).amp_trace),
        forall|e: int| sa.paths.paths.path(p).amp_trace.len() <= e < sb.paths.paths.path(p).amp_trace.len() ==> {
            let v = #[trigger] sb.paths.paths.path(p).amp_trace[e];
            &&& !of_send(v)
            &&& v is Started ==> v->Started_now <= sb.now
        },
{
    reveal(conn_fed);
    assert(sb.paths.paths.has(p));
    lemma_held(sa.paths.paths, sb.paths.paths, false, p);
    lemma_held(sa.paths.paths, sb.paths.paths, true, p);
    assert(tr_grew(tr(sa.paths.paths, p), tr(sb.paths.paths, p)));
}

/// A path's timed challenge, after the due timers were served, is not given up yet.
proof fn lemma_unexpired(s: SpecServer, c: ConnId, now: u64, p: PathId)
    requires
        crate::wake::timers_run(s, c, now),
        now < u64::MAX,
        s.slots.contains_key(c),
        open_slot(s, c),
        s.slots[c].q.h3s.conn.paths.paths.has(p),
        quic::path::path_ok(s.slots[c].q.h3s.conn.paths.paths.path(p)),
    ensures
        ({
            let v = val_run(s.slots[c].q.h3s.conn.paths.paths.path(p).amp_trace);
            v.challenge is Some && !v.owed ==> now < (v.challenge->0).1
        }),
{
    let y = s.slots[c].q.h3s.conn.paths.paths.path(p);
    assert(val_run(y.amp_trace) == quic::api_spec::path_run::val_of(y)) by {
        reveal(quic::api_spec::path_run::path_ran);
    }
    assert(timed(y) ==> now < expiry(y)) by {
        reveal(open_slot);
        if timed(y) {
            crate::chal_time::lemma_served(s, c, p, now);
        }
    }
}

/// A history that gained nothing sent gained no challenge.
proof fn lemma_no_asked(t: Seq<AmpEv>, t2: Seq<AmpEv>)
    requires
        tr_grew(t, t2),
        forall|e: int| t.len() <= e < t2.len() ==> !of_send(#[trigger] t2[e]),
    ensures
        forall|e: int| t.len() <= e < t2.len() ==> !((#[trigger] t2[e]) is Asked),
        forall|e: int| t.len() <= e <= t2.len() ==> asked_pairs(#[trigger] t2.take(e)) == asked_pairs(t),
        asked_pairs(t2) == asked_pairs(t),
        asked_pairs(t2.skip(t.len() as int)) == Seq::<(Seq<u8>, bool)>::empty(),
{
    assert forall|e: int| t.len() <= e < t2.len() implies !((#[trigger] t2[e]) is Asked) by {
        assert(!of_send(t2[e]));
    }
    assert forall|e: int| t.len() <= e <= t2.len() implies asked_pairs(#[trigger] t2.take(e)) == asked_pairs(t) by {
        lemma_no_asked_upto(t, t2, e);
    }
    assert(t2.take(t2.len() as int) =~= t2);
    crate::met_steps::lemma_asked_split(t, t2);
    assert(asked_pairs(t2.skip(t.len() as int)) =~= Seq::<(Seq<u8>, bool)>::empty()) by {
        assert((asked_pairs(t) + asked_pairs(t2.skip(t.len() as int))).len() == asked_pairs(t).len());
    }
}

proof fn lemma_no_asked_upto(t: Seq<AmpEv>, t2: Seq<AmpEv>, e: int)
    requires
        tr_grew(t, t2),
        t.len() <= e <= t2.len(),
        forall|i: int| t.len() <= i < t2.len() ==> !((#[trigger] t2[i]) is Asked),
    ensures
        asked_pairs(t2.take(e)) == asked_pairs(t),
    decreases e,
{
    if e == t.len() {
        assert(t2.take(e) =~= t);
    } else {
        lemma_no_asked_upto(t, t2, e - 1);
        let u = t2.take(e);
        assert(u.drop_last() =~= t2.take(e - 1));
        assert(u.last() == t2[e - 1]);
        assert(asked_pairs(u) =~= asked_pairs(t2.take(e - 1)));
    }
}

/// A unit that is no transmit sends nothing, and its acts forget no path.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_unit_sends(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !(units[i] is Transmit),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i + 1], c),
    ensures
        ({
            let (a, b) = (acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1));
            &&& a.is_prefix_of(b) && no_drop(b) && no_drop(a)
            &&& forall|k: int| a.len() <= k < b.len() ==> !((#[trigger] b[k]) is Sent)
        }),
{
    crate::chal_answered::lemma_unit_heard(h, cfg, run, units, i, c);
    let (a, b) = (acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1));
    if heard_some(a, b) {
        reveal(heard_some);
        reveal(crate::roads::heard_alone);
    } else {
        crate::chal_still::lemma_unit_silent(h, cfg, run, units, i, c);
    }
}

/// Each answer the path took in the unit is one an act counts, after the sends it had then.
#[verifier::spinoff_prover]
proof fn lemma_unit_answers(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, p: PathId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !(units[i] is Transmit),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i], c),
        open_slot(run[i + 1], c),
        tables_wf(run[i].slots[c].q.h3s.conn.paths.paths, run[i + 1].slots[c].q.h3s.conn.paths.paths),
        run[i].slots[c].q.h3s.conn.paths.paths.has(p),
        run[i + 1].slots[c].q.h3s.conn.paths.paths.has(p),
        run[i].slots[c].addrs.contains_key(p),
        asks_sent_to(h, acts_of(run, units, i, c, i), run[i].slots[c].addrs[p])
            == asked_pairs(run[i].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace),
        tr_grew(run[i].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace, run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace),
        forall|e: int| run[i].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace.len() <= e
            < run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace.len() ==> !of_send(
            #[trigger] run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace[e]),
    ensures
        answers_new_told(h, acts_of(run, units, i, c, i + 1), run[i].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace,
            run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace, run[i].slots[c].addrs[p]),
{
    let (a, b) = (acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1));
    let (t, t2) = (run[i].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace, run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace);
    let x = run[i].slots[c].addrs[p];
    assert forall|e: int| t.len() <= e < t2.len() && (#[trigger] t2[e]) is Answered implies exists|z: int| #[trigger] counted_here(h, b, z, x,
        t2[e]->Answered_0@) && asks_sent_to(h, b.take(z), x).len() >= asked_pairs(t2.take(e)).len() by {
        let z = lemma_unit_answer(h, cfg, run, units, i, c, p, e);
    }
}

/// ... one of them, with the acts' sends at it the history's.
proof fn lemma_unit_answer(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, p: PathId, e: int) -> (z: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !(units[i] is Transmit),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i], c),
        open_slot(run[i + 1], c),
        tables_wf(run[i].slots[c].q.h3s.conn.paths.paths, run[i + 1].slots[c].q.h3s.conn.paths.paths),
        run[i].slots[c].q.h3s.conn.paths.paths.has(p),
        run[i + 1].slots[c].q.h3s.conn.paths.paths.has(p),
        run[i].slots[c].addrs.contains_key(p),
        asks_sent_to(h, acts_of(run, units, i, c, i), run[i].slots[c].addrs[p])
            == asked_pairs(run[i].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace),
        tr_grew(run[i].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace, run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace),
        forall|j: int| run[i].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace.len() <= j
            < run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace.len() ==> !of_send(
            #[trigger] run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace[j]),
        run[i].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace.len() <= e
            < run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace.len(),
        run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace[e] is Answered,
    ensures
        counted_here(h, acts_of(run, units, i, c, i + 1), z, run[i].slots[c].addrs[p],
            run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace[e]->Answered_0@),
        asks_sent_to(h, acts_of(run, units, i, c, i + 1).take(z), run[i].slots[c].addrs[p])
            == asked_pairs(run[i].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace),
        asked_pairs(run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace.take(e))
            == asked_pairs(run[i].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace),
{
    let (a, b) = (acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1));
    let (pa, pb) = (run[i].slots[c].q.h3s.conn.paths.paths, run[i + 1].slots[c].q.h3s.conn.paths.paths);
    let (t, t2) = (pa.path(p).amp_trace, pb.path(p).amp_trace);
    let x = run[i].slots[c].addrs[p];
    lemma_no_asked(t, t2);
    assert(asked_pairs(t2.take(e)) == asked_pairs(t));
    let d = t2[e]->Answered_0;
    let z = lemma_counted_new(h, cfg, run, units, i, c, p, e, d);
    lemma_unit_sends(h, cfg, run, units, i, c);
    lemma_still_at(h, a, b, x, z);
    z
}

/// `chal_answered::lemma_history_counted`, of the path's address before the unit.
proof fn lemma_counted_new(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, p: PathId, e: int, d: [u8; 8])
        -> (z: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !(units[i] is Transmit),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i], c),
        open_slot(run[i + 1], c),
        tables_wf(run[i].slots[c].q.h3s.conn.paths.paths, run[i + 1].slots[c].q.h3s.conn.paths.paths),
        run[i].slots[c].q.h3s.conn.paths.paths.has(p),
        run[i + 1].slots[c].q.h3s.conn.paths.paths.has(p),
        run[i].slots[c].addrs.contains_key(p),
        run[i].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace.len() <= e
            < run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace.len(),
        run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace[e] == AmpEv::Answered(d),
    ensures
        acts_of(run, units, i, c, i).len() <= z,
        z < acts_of(run, units, i, c, i + 1).len(),
        counted_here(h, acts_of(run, units, i, c, i + 1), z, run[i].slots[c].addrs[p], d@),
{
    let (pa, pb) = (run[i].slots[c].q.h3s.conn.paths.paths, run[i + 1].slots[c].q.h3s.conn.paths.paths);
    lemma_held(pa, pb, false, p);
    lemma_held(pa, pb, true, p);
    let z = crate::chal_answered::lemma_history_counted(h, cfg, run, units, i, c, p, e, d);
    let (path, len) = crate::chal_still::lemma_fed_so(h, cfg, run, units, i, c);
    assert(crate::recs::addrs_grew(run[i].slots[c].addrs, run[i + 1].slots[c].addrs));
    assert(run[i + 1].slots[c].addrs[p] == run[i].slots[c].addrs[p]);
    z
}

/// Where the path came to carry 1200 bytes in the unit, or had before it, the acts have it carry them.
#[verifier::spinoff_prover]
proof fn lemma_unit_carried(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, p: PathId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !(units[i] is Transmit),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i], c),
        open_slot(run[i + 1], c),
        tables_wf(run[i].slots[c].q.h3s.conn.paths.paths, run[i + 1].slots[c].q.h3s.conn.paths.paths),
        run[i].slots[c].q.h3s.conn.paths.paths.has(p),
        run[i + 1].slots[c].q.h3s.conn.paths.paths.has(p),
        run[i].slots[c].addrs.contains_key(p),
        asks_sent_to(h, acts_of(run, units, i, c, i), run[i].slots[c].addrs[p])
            == asked_pairs(run[i].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace),
        val_run(run[i].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace).mtu_ok ==> carried_full(h, acts_of(run, units, i, c, i),
            run[i].slots[c].addrs[p]),
        tr_grew(run[i].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace, run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace),
        forall|e: int| run[i].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace.len() <= e
            < run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace.len() ==> !of_send(
            #[trigger] run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace[e]),
        val_run(run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace).mtu_ok,
    ensures
        carried_full(h, acts_of(run, units, i, c, i + 1), run[i].slots[c].addrs[p]),
{
    let (a, b) = (acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1));
    let (t, t2) = (run[i].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace, run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace);
    let x = run[i].slots[c].addrs[p];
    if val_run(t).mtu_ok {
        lemma_unit_sends(h, cfg, run, units, i, c);
        lemma_carried_on(h, a, b, x);
    } else {
        lemma_wide_new(t, t2);
        let e = choose|e: int| t.len() <= e < t2.len() && #[trigger] widens(t2, e);
        if t2[e] is Validated {
            assert(tr(run[i].slots[c].q.h3s.conn.paths.paths, p) == t) by {
                lemma_held(run[i].slots[c].q.h3s.conn.paths.paths, run[i + 1].slots[c].q.h3s.conn.paths.paths, false, p);
            }
            lemma_unit_hs(h, cfg, run, units, i, c, p, e);
            let _ = lemma_addr_kept(h, cfg, run, units, i, c, p);
        } else {
            lemma_unit_full(h, cfg, run, units, i, c, p, e);
        }
    }
}

/// ... by an answer to a challenge among the newest that went in 1200 bytes.
proof fn lemma_unit_full(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, p: PathId, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !(units[i] is Transmit),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i], c),
        open_slot(run[i + 1], c),
        tables_wf(run[i].slots[c].q.h3s.conn.paths.paths, run[i + 1].slots[c].q.h3s.conn.paths.paths),
        run[i].slots[c].q.h3s.conn.paths.paths.has(p),
        run[i + 1].slots[c].q.h3s.conn.paths.paths.has(p),
        run[i].slots[c].addrs.contains_key(p),
        asks_sent_to(h, acts_of(run, units, i, c, i), run[i].slots[c].addrs[p])
            == asked_pairs(run[i].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace),
        tr_grew(run[i].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace, run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace),
        forall|j: int| run[i].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace.len() <= j
            < run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace.len() ==> !of_send(
            #[trigger] run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace[j]),
        run[i].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace.len() <= e,
        widens(run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace, e),
        e < run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace.len(),
        !(run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace[e] is Validated),
    ensures
        carried_full(h, acts_of(run, units, i, c, i + 1), run[i].slots[c].addrs[p]),
{
    let (a, b) = (acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1));
    let (t, t2) = (run[i].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace, run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace);
    let x = run[i].slots[c].addrs[p];
    let d = t2[e]->Answered_0;
    let z = lemma_unit_answer(h, cfg, run, units, i, c, p, e);
    lemma_unit_sends(h, cfg, run, units, i, c);
    lemma_ring(t2.take(e));
    lemma_full_answer(h, b, z, x, asked_pairs(t), val_run(t2.take(e)).sent, d);
}

/// An answer the acts count, to a challenge among the newest sends that went in 1200 bytes, has the path carry them.
proof fn lemma_full_answer(h: Seq<Ev>, b: Seq<Act>, z: int, x: Addr, s: Seq<(Seq<u8>, bool)>, ring: Seq<([u8; 8], bool)>, d: [u8; 8])
    requires
        no_drop(b),
        counted_here(h, b, z, x, d@),
        asks_sent_to(h, b.take(z), x) == s,
        ring.len() <= PAST_CAP,
        ring.len() <= s.len(),
        forall|j: int| 0 <= j < ring.len() ==> s[s.len() - ring.len() + j] == ((#[trigger] ring[j]).0@, ring[j].1),
        ring.contains((d, true)),
    ensures
        carried_full(h, b, x),
{
    let j = choose|j: int| 0 <= j < ring.len() && ring[j] == (d, true);
    let k = s.len() - ring.len() + j;
    assert(s[k] == (ring[j].0@, ring[j].1));
    let u = b.take(z);
    assert(no_drop(u)) by {
        assert forall|n: int| 0 <= n < u.len() implies !((#[trigger] u[n]) is Dropped) by {
            assert(u[n] == b[n]);
        }
    }
    lemma_since_all(h, u, x);
    lemma_since_all(h, b, x);
    assert(counted_at(h, u, x, d@, true));
    assert(answer_counts(h, u, x, d@, true));
    assert(answered_in(h, b, x, true)) by {
        reveal(answered_in);
        assert(answered_by(b[z], d@));
    }
}

/// A Handshake packet that the unit logged on the path is one an act past the acts before opened, from the path's address.
#[verifier::spinoff_prover]
proof fn lemma_unit_hs(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, p: PathId, e: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !(units[i] is Transmit),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i], c),
        open_slot(run[i + 1], c),
        tables_wf(run[i].slots[c].q.h3s.conn.paths.paths, run[i + 1].slots[c].q.h3s.conn.paths.paths),
        run[i + 1].slots[c].q.h3s.conn.paths.paths.has(p),
        tr(run[i].slots[c].q.h3s.conn.paths.paths, p).len() <= e
            < run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace.len(),
        run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace[e] is Validated,
    ensures
        carried_full(h, acts_of(run, units, i, c, i + 1), run[i + 1].slots[c].addrs[p]),
{
    let (sa, sb) = (run[i].slots[c].q.h3s.conn, run[i + 1].slots[c].q.h3s.conn);
    let (path, len) = crate::chal_still::lemma_fed_so(h, cfg, run, units, i, c);
    let v = lemma_fed_hs(sa, sb, path, len, p, e);
    lemma_unit_logged(h, cfg, run, units, i, c, p, v);
}

/// A Handshake packet logged on the path is one an act past the acts before opened, from the path's address.
proof fn lemma_unit_logged(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, p: PathId, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !(units[i] is Transmit),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i], c),
        open_slot(run[i + 1], c),
        run[i].slots[c].q.h3s.conn.rx_log.len() <= v < run[i + 1].slots[c].q.h3s.conn.rx_log.len(),
        run[i + 1].slots[c].q.h3s.conn.rx_log[v].path == p,
        run[i + 1].slots[c].q.h3s.conn.rx_log[v].p.kind is Handshake,
    ensures
        carried_full(h, acts_of(run, units, i, c, i + 1), run[i + 1].slots[c].addrs[p]),
{
    let (a, b) = (acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1));
    let (sa, sb) = (run[i].slots[c].q.h3s.conn, run[i + 1].slots[c].q.h3s.conn);
    let x = run[i + 1].slots[c].addrs[p];
    let (path, len) = crate::chal_still::lemma_fed_so(h, cfg, run, units, i, c);
    let (on, z) = lemma_opened_from(h, cfg, run, units, i, c, v);
    lemma_same_path(sa, sb, path, len, v, on, z, b);
    assert(b[z] matches Act::Opened { at, p: q, .. } && q.kind is Handshake && ev_peer(h[at]) == x);
}

/// The act that opened a packet the unit logged, and the path the unit's packets came on.
proof fn lemma_opened_from(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, v: int) -> (r: (PathId, int))
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i + 1], c),
        run[i].slots[c].q.h3s.conn.rx_log.len() <= v < run[i + 1].slots[c].q.h3s.conn.rx_log.len(),
    ensures
        ({
            let (on, z) = r;
            let (b, s2) = (acts_of(run, units, i, c, i + 1), run[i + 1].slots[c]);
            &&& 0 <= z < b.len()
            &&& b[z] is Opened
            &&& b[z]->Opened_p == s2.q.h3s.conn.rx_log[v].p
            &&& s2.addrs.contains_key(on)
            &&& ev_peer(h[b[z]->Opened_at]) == s2.addrs[on]
            &&& exists|w: int| run[i].slots[c].q.h3s.conn.rx_log.len() <= w < s2.q.h3s.conn.rx_log.len() && (#[trigger] s2.q.h3s.conn.rx_log[w]).p
                == b[z]->Opened_p && s2.q.h3s.conn.rx_log[w].path == on
        }),
{
    let (a, b) = (acts_of(run, units, i, c, i), acts_of(run, units, i, c, i + 1));
    let (sa, sb) = (run[i].slots[c].q.h3s.conn, run[i + 1].slots[c].q.h3s.conn);
    let on = crate::chal_dgram::lemma_unit_heard(h, cfg, run, units, i, c);
    crate::chal_answered::lemma_unit_plains(h, cfg, run, units, i, c);
    assert(plains(a).len() == sa.rx_log.len());
    assert(plains(b)[v] == sb.rx_log[v].p);
    let z = crate::chal_answered::lemma_plain_act(a, b, v);
    reveal(crate::roads::opened_on);
    (on, z)
}

/// A path the unit added: it sent no challenge there, and 1200 bytes its history says it carries came by a Handshake packet
/// that an act opened from its address.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_new(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, p: PathId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !(units[i] is Transmit),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i], c),
        open_slot(run[i + 1], c),
        tables_wf(run[i].slots[c].q.h3s.conn.paths.paths, run[i + 1].slots[c].q.h3s.conn.paths.paths),
        !run[i].slots[c].q.h3s.conn.paths.paths.ever(p),
        run[i + 1].slots[c].q.h3s.conn.paths.paths.has(p),
    ensures
        ({
            let t2 = run[i + 1].slots[c].q.h3s.conn.paths.paths.path(p).amp_trace;
            &&& run_may(t2)
            &&& forall|e: int| 0 <= e < t2.len() ==> !of_send(#[trigger] t2[e])
            &&& val_run(t2).mtu_ok ==> carried_full(h, acts_of(run, units, i, c, i + 1), run[i + 1].slots[c].addrs[p])
        }),
{
    let (sa, sb) = (run[i].slots[c].q.h3s.conn, run[i + 1].slots[c].q.h3s.conn);
    let (pa, pb) = (sa.paths.paths, sb.paths.paths);
    let t2 = pb.path(p).amp_trace;
    let (path, len) = crate::chal_still::lemma_fed_so(h, cfg, run, units, i, c);
    lemma_held(pa, pb, true, p);
    let t = tr(pa, p);
    assert(t =~= Seq::<AmpEv>::empty());
    assert(tr_grew(t, t2) && forall|e: int| 0 <= e < t2.len() ==> !of_send(#[trigger] t2[e])) by {
        reveal(conn_fed);
        assert(tr_grew(tr(pa, p), tr(pb, p)));
        assert forall|e: int| 0 <= e < t2.len() implies !of_send(#[trigger] t2[e]) by {
            assert(!of_send(tr(pb, p)[e]));
        }
    }
    assert(run_may(t2)) by {
        reveal(quic::api_spec::path_run::path_ran);
    }
    if val_run(t2).mtu_ok {
        assert(!val_run(t).mtu_ok) by {
            reveal_with_fuel(val_run, 1);
        }
        lemma_wide_new(t, t2);
        let e = choose|e: int| t.len() <= e < t2.len() && #[trigger] widens(t2, e);
        assert forall|j: int| 0 <= j < t2.len() implies !((#[trigger] t2[j]) is Asked) by {
            assert(!of_send(t2[j]));
        }
        crate::met_table::lemma_never_asked(t2, e);
        lemma_unit_hs(h, cfg, run, units, i, c, p, e);
    }
}

/// A path keeps its address over a unit.
proof fn lemma_addr_kept(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, p: PathId) -> (x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        !(units[i] is Transmit),
        run[i].slots.contains_key(c),
        run[i + 1].slots.contains_key(c),
        open_slot(run[i], c),
        open_slot(run[i + 1], c),
        run[i].slots[c].addrs.contains_key(p),
    ensures
        x == run[i].slots[c].addrs[p],
        run[i + 1].slots[c].addrs[p] == x,
{
    let _ = crate::chal_still::lemma_fed_so(h, cfg, run, units, i, c);
    assert(crate::recs::addrs_grew(run[i].slots[c].addrs, run[i + 1].slots[c].addrs));
    run[i].slots[c].addrs[p]
}

/// A validation the history gained is by a Handshake packet that the connection logged.
proof fn lemma_fed_hs(sa: SpecConn, sb: SpecConn, path: Option<PathId>, len: nat, p: PathId, e: int) -> (v: int)
    requires
        conn_fed(sa, sb, path, len),
        sb.paths.paths.has(p),
        tables_wf(sa.paths.paths, sb.paths.paths),
        tr(sa.paths.paths, p).len() <= e < sb.paths.paths.path(p).amp_trace.len(),
        sb.paths.paths.path(p).amp_trace[e] is Validated,
    ensures
        sa.rx_log.len() <= v < sb.rx_log.len(),
        sb.rx_log[v].path == p,
        sb.rx_log[v].p.kind is Handshake,
{
    reveal(conn_fed);
    lemma_held(sa.paths.paths, sb.paths.paths, true, p);
    assert(backed(sb.rx_log.skip(sa.rx_log.len() as int), p, tr(sb.paths.paths, p)[e]));
    let news = sb.rx_log.skip(sa.rx_log.len() as int);
    let k = choose|k: int| 0 <= k < news.len() && #[trigger] hs_on(news[k], p);
    assert(news[k] == sb.rx_log[sa.rx_log.len() + k]);
    sa.rx_log.len() + k
}

/// The packets one unit logged came on one path.
proof fn lemma_same_path(sa: SpecConn, sb: SpecConn, path: Option<PathId>, len: nat, v: int, on: PathId, z: int, b: Seq<Act>)
    requires
        conn_fed(sa, sb, path, len),
        sa.rx_log.len() <= v < sb.rx_log.len(),
        exists|w: int| sa.rx_log.len() <= w < sb.rx_log.len() && (#[trigger] sb.rx_log[w]).p == b[z]->Opened_p && sb.rx_log[w].path == on,
    ensures
        sb.rx_log[v].path == on,
{
    reveal(conn_fed);
    let w = choose|w: int| sa.rx_log.len() <= w < sb.rx_log.len() && (#[trigger] sb.rx_log[w]).p == b[z]->Opened_p && sb.rx_log[w].path == on;
    assert(path == Some(sb.rx_log[w].path));
    assert(path == Some(sb.rx_log[v].path));
}

} // verus!

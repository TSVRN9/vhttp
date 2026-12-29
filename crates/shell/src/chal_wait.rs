//! How long a challenge is waited for, as the server has it and as the statement does (row mm-path-backoff, RFC 9000 §8.2.4): three
//! times `conn_paths::conn_chal_pto` of the connection, and `master::waits_until` of the acts up to the send.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::gone_paths::{open_one, rtt_as, rtts_at};
use crate::paths_run::{flat, lemma_quiet_facts, lemma_run_flat, lemma_weave_told, open_led, quiet_at};
use crate::judged_run::{lemma_nth_mono, starts_at};
use crate::woven::{marks_in, whole_of};
use crate::strip::is_rec;
use crate::home_rtt::tps_as;
use crate::woven::{join, moved, put, run_acts, stop, weave, woven};
use quic::api_spec::ld_run::LdRun;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::SpecQuicServer;
use crate::home::lemma_mute_push;
use crate::lives::*;
use crate::master::*;
use crate::slept::*;
use crate::theorem::*;
use crate::home_unit::hears;
use quic::api::recovery::rtt_base;
use quic::api_spec::conn_paths::conn_chal_pto;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::evict::path_slot;
use quic::datagram::PathId;
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::tr;
use quic::payload::PacketKind;

verus! {

/// Acts that open no packet and forget none leave each address's smoothed round trip and its variation (RFC 9002 §5.3: only a
/// sample, from an ACK, moves them).
#[verifier::spinoff_prover]
pub proof fn lemma_base_held(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, t: Seq<Act>, x: Addr)
    requires
        forall|i: int| 0 <= i < t.len() ==> !(#[trigger] t[i] is Opened) && !(t[i] is Dropped),
    ensures
        rtt(h, cfg, l, b + t, x).smoothed == rtt(h, cfg, l, b, x).smoothed,
        rtt(h, cfg, l, b + t, x).var == rtt(h, cfg, l, b, x).var,
    decreases t.len(),
{
    if t.len() == 0 {
        assert(b + t =~= b);
    } else {
        let z = t.drop_last();
        assert forall|i: int| 0 <= i < z.len() implies !(#[trigger] z[i] is Opened) && !(z[i] is Dropped) by {
            assert(z[i] == t[i]);
        }
        lemma_base_held(h, cfg, l, b, z, x);
        assert(!(t[t.len() - 1] is Opened) && !(t[t.len() - 1] is Dropped));
        assert(b + t =~= (b + z).push(t.last()));
        lemma_mute_push(h, cfg, l, b + z, t.last(), x);
    }
}

/// `c` has the round trips of the acts `b`, its active path is where the acts `b + t` have the connection, and `t` has no sample: then a
/// challenge sent on path `p` at `now` is waited for by `c` as long as the statement says.
#[verifier::spinoff_prover]
pub proof fn lemma_wait_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, t: Seq<Act>, c: SpecConn, m: Map<PathId, Addr>, p: PathId, now: u64)
    requires
        rtt_as(h, cfg, l, b, c.ld.now_state(), m),
        c.rs == Some(c.ld.now_state().v),
        forall|i: int| 0 <= i < t.len() ==> !(#[trigger] t[i] is Opened) && !(t[i] is Dropped),
        c.v_peer_mad_spec() == their_mad(tls(h, cfg, l, b + t).1),
        m.contains_key(p),
        m.contains_key(c.paths.paths.active_spec()),
        m[c.paths.paths.active_spec()] == current_path(h, cfg, l, b + t),
    ensures
        waits_until(h, cfg, l, b + t, now, m[p]) == now + 3 * conn_chal_pto(c, p),
{
    let w = c.paths.paths.active_spec();
    let (v, mad) = (c.ld.now_state().v, c.v_peer_mad_spec());
    lemma_base_held(h, cfg, l, b, t, m[p]);
    lemma_base_held(h, cfg, l, b, t, m[w]);
    assert(v.rtt[path_slot(p)] == rtt(h, cfg, l, b, m[p]));
    assert(v.rtt[path_slot(w)] == rtt(h, cfg, l, b, m[w]));
    let (x, y) = (rtt_base(v.rtt[path_slot(p)], mad, PacketKind::OneRtt), rtt_base(v.rtt[path_slot(w)], mad, PacketKind::OneRtt));
    assert(rtt_base(rtt(h, cfg, l, b + t, m[p]), mad, PacketKind::OneRtt) == x);
    assert(rtt_base(rtt(h, cfg, l, b + t, m[w]), mad, PacketKind::OneRtt) == y);
    assert(three_ptos(h, cfg, l, b + t) == 3 * y);
    assert(conn_chal_pto(c, p) == if y < x { x } else { y });
}

/// `b` with flat acts after it: what a weave of flat acts with recovery's steps is (`paths_run::flat`: no packet opened, no space
/// given up).
spec fn flat_on(tf: bool, b: Seq<Act>, p: Seq<Act>) -> bool {
    &&& b.len() <= p.len()
    &&& p.take(b.len() as int) == b
    &&& forall|i: int| b.len() <= i < p.len() ==> flat(#[trigger] p[i]) && (tf ==> !(p[i] is Tls))
}

proof fn lemma_flat_join(tf: bool, r: LdRun, m: Map<PathId, Addr>, b: Seq<Act>, p: Seq<Act>, i: int, j: int)
    requires
        flat_on(tf, b, p),
        0 <= i <= j <= r.steps.len(),
    ensures
        flat_on(tf, b, join(p, run_acts(r, m, i, j))),
{
    let ys = run_acts(r, m, i, j);
    lemma_run_flat(r, m, i, j);
    crate::woven::lemma_steps_rec(r, m, i, j);
    reveal(crate::paths_run::all_flat);
    if p.len() > 0 {
        let q = p + ys;
        assert(q.take(b.len() as int) =~= b);
        assert forall|k: int| b.len() <= k < q.len() implies flat(#[trigger] q[k]) && (tf ==> !(q[k] is Tls)) by {
            if k < p.len() {
                assert(q[k] == p[k]);
            } else {
                assert(q[k] == ys[k - p.len()]);
                assert(is_rec(ys[k - p.len()]));
            }
        }
    }
}

proof fn lemma_flat_put(tf: bool, b: Seq<Act>, p: Seq<Act>, x: Act)
    requires
        flat_on(tf, b, p),
        flat(x),
        tf ==> !(x is Tls),
    ensures
        flat_on(tf, b, put(p, x)),
{
    let q = put(p, x);
    if q != p {
        assert(q == p.push(moved(p, x)));
        assert(flat(moved(p, x)));
        assert(tf ==> !(moved(p, x) is Tls));
        assert(q.take(b.len() as int) =~= b);
        assert forall|k: int| b.len() <= k < q.len() implies flat(#[trigger] q[k]) && (tf ==> !(q[k] is Tls)) by {
            if k < p.len() {
                assert(q[k] == p[k]);
            }
        }
    }
}

proof fn lemma_stops(r: LdRun, tx: bool, o: int, xs: Seq<Act>, n: int)
    requires
        0 <= o <= r.steps.len(),
        0 < n,
    ensures
        stop(r, tx, o, xs, n - 1) <= stop(r, tx, o, xs, n),
{
    lemma_nth_mono(r.steps, tx, o, marks_in(xs, tx, n - 1), marks_in(xs, tx, n));
}

/// The weave of flat acts with recovery's steps is `b` with flat acts after it.
#[verifier::spinoff_prover]
proof fn lemma_flat_weave(tf: bool, h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        b.len() > 0,
        0 <= n <= xs.len(),
        forall|v: int| 0 <= v < xs.len() ==> flat(#[trigger] xs[v]) && (tf ==> !(xs[v] is Tls)),
    ensures
        flat_on(tf, b, weave(r, m, tx, o, b, xs, n)),
    decreases n,
{
    hide(weave);
    assert(flat_on(tf, b, b)) by {
        assert(b.take(b.len() as int) =~= b);
    }
    // For the bounds of the steps.
    lemma_weave_told(h, cfg, l, r, m, tx, o, b, xs, n, arbitrary());
    reveal_with_fuel(weave, 1);
    if n <= 0 {
        lemma_flat_join(tf, r, m, b, b, o, stop(r, tx, o, xs, 0));
    } else {
        lemma_weave_told(h, cfg, l, r, m, tx, o, b, xs, n - 1, arbitrary());
        lemma_flat_weave(tf, h, cfg, l, r, m, tx, o, b, xs, n - 1);
        let p = weave(r, m, tx, o, b, xs, n - 1);
        assert(flat(xs[n - 1]));
        lemma_flat_put(tf, b, p, xs[n - 1]);
        assert(marks_in(xs, tx, n - 1) <= marks_in(xs, tx, n));
        lemma_stops(r, tx, o, xs, n);
        lemma_flat_join(tf, r, m, b, put(p, xs[n - 1]), stop(r, tx, o, xs, n - 1), stop(r, tx, o, xs, n));
    }
}

proof fn lemma_flat_woven(tf: bool, h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, r: LdRun, m: Map<PathId, Addr>, tx: bool, b: Seq<Act>, xs: Seq<Act>)
    requires
        quiet_at(h, e, r, m, tx, b, xs),
        tf ==> forall|v: int| 0 <= v < xs.len() ==> !(#[trigger] xs[v] is Tls),
    ensures
        flat_on(tf, b, woven(r, m, tx, e.steps.len() as int, b, xs)),
{
    reveal(quiet_at);
    let (o, n) = (e.steps.len() as int, xs.len() as int);
    lemma_flat_weave(tf, h, cfg, l, r, m, tx, o, b, xs, n);
    lemma_weave_told(h, cfg, l, r, m, tx, o, b, xs, n, arbitrary());
    lemma_flat_join(tf, r, m, b, weave(r, m, tx, o, b, xs, n), stop(r, tx, o, xs, n), r.steps.len() as int);
}

/// `lemma_wait_is` of the first `n` of the acts `w` after a unit, whose acts before it were `b` (split for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_wait_flat(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, w: Seq<Act>, q: SpecConn, m: Map<PathId, Addr>, n: int, p: PathId, now: u64)
    requires
        flat_on(false, b, w),
        rtt_as(h, cfg, l, b, q.ld.now_state(), m),
        b.len() <= n <= w.len(),
        q.rs == Some(q.ld.now_state().v),
        q.v_peer_mad_spec() == their_mad(tls(h, cfg, l, w.take(n)).1),
        m.contains_key(p),
        m.contains_key(q.paths.paths.active_spec()),
        m[q.paths.paths.active_spec()] == current_path(h, cfg, l, w.take(n)),
    ensures
        waits_until(h, cfg, l, w.take(n), now, m[p]) == now + 3 * conn_chal_pto(q, p),
{
    hide(current_path);
    hide(waits_until);
    hide(tls);
    let a = w.take(n);
    let t = a.skip(b.len() as int);
    assert(a =~= b + t) by {
        assert(a.take(b.len() as int) =~= w.take(b.len() as int));
    }
    assert forall|k: int| 0 <= k < t.len() implies !(#[trigger] t[k] is Opened) && !(t[k] is Dropped) by {
        assert(t[k] == w[b.len() + k]);
        assert(flat(w[b.len() + k]));
    }
    lemma_wait_is(h, cfg, l, b, t, q, m, p, now);
}

/// What a transmit unit adds to its slot's life is its datagrams, none of them TLS's.
#[verifier::spinoff_prover]
proof fn lemma_sent_acts_tls(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] is Transmit,
        led_of(run, units, i).0.who.contains_key(c),
        units[i]->Transmit_slot == c,
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            let xs = led_of(run, units, i + 1).0.ls[j].acts.skip(led_of(run, units, i).0.ls[j].acts.len() as int);
            forall|v: int| 0 <= v < xs.len() ==> !(#[trigger] xs[v] is Tls)
        }),
{
    hide(server_ok_run);
    crate::wrote::lemma_led_step(h, cfg, run, units, i);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    assert(old.slots.contains_key(c)) by {
        assert(led_of(run, units, i).0.who.contains_key(c));
    }
    crate::lifted::lemma_sent_step(old, u, new, place_of(run, units, i), led_of(run, units, i));
    let j = led_of(run, units, i).0.who[c];
    let (b, w) = (led_of(run, units, i).0.ls[j].acts, led_of(run, units, i + 1).0.ls[j].acts);
    let xs = w.skip(b.len() as int);
    assert forall|v: int| 0 <= v < xs.len() implies !(#[trigger] xs[v] is Tls) by {
        assert(xs[v] == w[b.len() + v]);
        assert(w[b.len() + v] is Sent);
    }
}

/// The walk's facts of such a unit: its acts are flat, and the view before it has the acts' round trips.
#[verifier::spinoff_prover]
proof fn lemma_unit_flat(tf: bool, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        open_led(run, units, i + 1, c),
        !hears(run[i], units[i], run[i + 1], c),
        rtts_at(h, cfg, ls, run, units, i, c),
        // A send's acts are its datagrams, none of them TLS's.
        tf ==> units[i] is Transmit && units[i]->Transmit_slot == c,
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            &&& flat_on(tf, whole_of(run, units, i)[j], whole_of(run, units, i + 1)[j])
            &&& rtt_as(h, cfg, ls[j], whole_of(run, units, i)[j], run[i].slots[c].q.h3s.conn.ld.now_state(), run[i].slots[c].addrs)
        }),
{
    hide(server_ok_run);
    let xs = lemma_quiet_facts(h, cfg, run, units, i, c);
    let j = led_of(run, units, i).0.who[c];
    let (e, r, m) = (run[i].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].addrs);
    let b = whole_of(run, units, i)[j];
    if tf {
        lemma_sent_acts_tls(h, cfg, run, units, i, c);
    }
    lemma_flat_woven(tf, h, cfg, ls[j], e, r, m, units[i] is Transmit, b, xs);
    reveal(rtts_at);
}

/// After a unit that hears no datagram (a send, a timer), at each place among the acts it appended: a challenge on path `p` is waited
/// for, by the statement, as long as the connection of the view before would wait for it, if it is on the path where the acts have it.
#[verifier::spinoff_prover]
pub proof fn lemma_wait_unit(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, n: int, p: PathId, now: u64)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        open_led(run, units, i + 1, c),
        !hears(run[i], units[i], run[i + 1], c),
        rtts_at(h, cfg, ls, run, units, i, c),
        ({
            let j = led_of(run, units, i).0.who[c];
            let (a, q, m) = (whole_of(run, units, i + 1)[j].take(n), run[i].slots[c].q.h3s.conn, run[i].slots[c].addrs);
            &&& whole_of(run, units, i)[j].len() <= n <= whole_of(run, units, i + 1)[j].len()
            &&& q.rs == Some(q.ld.now_state().v)
            &&& q.v_peer_mad_spec() == their_mad(tls(h, cfg, ls[j], a).1)
            &&& m.contains_key(p)
            &&& m.contains_key(q.paths.paths.active_spec())
            &&& m[q.paths.paths.active_spec()] == current_path(h, cfg, ls[j], a)
        }),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            let (a, q, m) = (whole_of(run, units, i + 1)[j].take(n), run[i].slots[c].q.h3s.conn, run[i].slots[c].addrs);
            waits_until(h, cfg, ls[j], a, now, m[p]) == now + 3 * conn_chal_pto(q, p)
        }),
{
    hide(server_ok_run);
    lemma_unit_flat(false, h, cfg, ls, run, units, i, c);
    let j = led_of(run, units, i).0.who[c];
    lemma_wait_flat(h, cfg, ls[j], whole_of(run, units, i)[j], whole_of(run, units, i + 1)[j], run[i].slots[c].q.h3s.conn, run[i].slots[c].addrs, n, p, now);
}

/// Every datagram of a turn's sends waits by the same (RFC 9000 §8.2.4): before send `m` of a transmit unit, the connection's
/// `conn_chal_pto` of a path it held is that of the slot before the unit.
pub proof fn lemma_wait_sends(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, m: int, q: PathId)
    requires
        sends_chain(old, c, now, new, chain, paths),
        0 <= m <= new.hist.len() - old.hist.len(),
        chain[m].h3s.conn.v_phase_spec() is Open,
        old.slots[c].q.h3s.conn.paths.paths.has(q),
    ensures
        chain[m].h3s.conn.paths.paths.has(q),
        conn_chal_pto(chain[m].h3s.conn, q) == conn_chal_pto(old.slots[c].q.h3s.conn, q),
    decreases m,
{
    assert(chain[0] == old.slots[c].q);
    if m > 0 {
        let p = m - 1;
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, p));
        quictls::qsg::feds::lemma_transmit_wait(chain[p], now, chain[p + 1], paths[p], ev_data(new.hist[old.hist.len() as int + p]));
        lemma_wait_sends(old, c, now, new, chain, paths, p, q);
    }
}

/// TLS reads only its own acts: more acts without one leave it (RFC 9001 §4).
pub proof fn lemma_tls_held(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, t: Seq<Act>)
    requires
        forall|i: int| 0 <= i < t.len() ==> !(#[trigger] t[i] is Tls),
    ensures
        tls(h, cfg, l, b + t) == tls(h, cfg, l, b),
    decreases t.len(),
{
    hide(tls::server::spec_on_crypto);
    if t.len() == 0 {
        assert(b + t =~= b);
    } else {
        let z = t.drop_last();
        assert forall|i: int| 0 <= i < z.len() implies !(#[trigger] z[i] is Tls) by {
            assert(z[i] == t[i]);
        }
        lemma_tls_held(h, cfg, l, b, z);
        assert(!(t[t.len() - 1] is Tls));
        assert((b + t).drop_last() =~= b + z);
        assert((b + t).last() == t.last());
    }
}

/// Each `Asked` event send `m` of a transmit unit added to its path holds the PTO of the slot before the unit.
#[verifier::spinoff_prover]
proof fn lemma_asked_sends(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, m: int, k: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        0 <= m < new.hist.len() - old.hist.len(),
        chain[m + 1].h3s.conn.v_phase_spec() is Open,
        old.slots[c].q.h3s.conn.paths.paths.has(paths[m]),
        tr(chain[m].h3s.conn.paths.paths, paths[m]).len() <= k < tr(chain[m + 1].h3s.conn.paths.paths, paths[m]).len(),
        tr(chain[m + 1].h3s.conn.paths.paths, paths[m])[k] is Asked,
    ensures
        tr(chain[m + 1].h3s.conn.paths.paths, paths[m])[k] matches quic::amp::AmpEv::Asked { pto_us, .. } && pto_us == conn_chal_pto(
            old.slots[c].q.h3s.conn, paths[m]),
{
    let p = paths[m];
    let n0 = old.hist.len() as int;
    assert(sent_at(new.hist, n0, old.slots[c], now, paths, chain, m));
    quictls::qsg::feds::lemma_transmit_wait(chain[m], now, chain[m + 1], p, ev_data(new.hist[n0 + m]));
    lemma_wait_sends(old, c, now, new, chain, paths, m, p);
    reveal(quic::api_spec::path_heard::asked_pto);
}

/// Before its first send the connection has the round trips and the `max_ack_delay` its history and log tell (RFC 9002 §6.2.1).
#[verifier::spinoff_prover]
proof fn lemma_sender_told(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>)
    requires
        sends_chain(old, c, now, new, chain, paths),
        0 < new.hist.len() - old.hist.len(),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        old.slots[c].q.h3s.conn.rs == Some(old.slots[c].q.h3s.conn.ld.now_state().v),
        old.slots[c].q.h3s.conn.v_peer_mad_spec() == quictls::api_spec::qs_ran::ack_tp_in(old.slots[c].q.log).mad,
{
    let n0 = old.hist.len() as int;
    assert(sent_at(new.hist, n0, old.slots[c], now, paths, chain, 0));
    assert(chain[0] == old.slots[c].q);
    let q = old.slots[c].q;
    assert(quictls::api_spec::qs_gone::timer_told(q)) by {
        reveal(quictls::api_spec::qs_step::transmit_step);
    }
    reveal(quictls::api_spec::qs_gone::timer_told);
}

/// So the peer's `max_ack_delay` it goes by is the one the acts tell at any place among those the unit added.
#[verifier::spinoff_prover]
proof fn lemma_sender_mad(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= i < units.len(),
        units[i] is Transmit,
        units[i]->Transmit_slot == c,
        led_of(run, units, i).0.who.contains_key(c),
        open_led(run, units, i + 1, c),
        rtts_at(h, cfg, ls, run, units, i, c),
        ({
            let j = led_of(run, units, i).0.who[c];
            whole_of(run, units, i)[j].len() <= n <= whole_of(run, units, i + 1)[j].len()
        }),
    ensures
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        ({
            let j = led_of(run, units, i).0.who[c];
            their_mad(tls(h, cfg, ls[j], whole_of(run, units, i + 1)[j].take(n)).1) == quictls::api_spec::qs_ran::ack_tp_in(run[i].slots[c].q.log).mad
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let j = led_of(run, units, i).0.who[c];
    assert(!hears(old, u, new, c)) by {
        reveal(hears);
    }
    let _ = lemma_quiet_facts(h, cfg, run, units, i, c);
    crate::resting::lemma_tps_back(h, cfg, run, units, ls, i, i + 1);
    crate::wrote::lemma_led_step(h, cfg, run, units, i);
    assert(0 <= j < ls.len());
    crate::gone_paths::lemma_slot_tls(h, cfg, run, units, ls, ls, i, c, j);
    // The unit's acts are its datagrams and recovery's: TLS stays as it was.
    lemma_unit_flat(true, h, cfg, ls, run, units, i, c);
    lemma_tls_flat_on(h, cfg, ls[j], whole_of(run, units, i)[j], whole_of(run, units, i + 1)[j], n);
}

/// `lemma_tls_held` of the first `n` of acts that add none of TLS's (split for the rlimit).
proof fn lemma_tls_flat_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, w: Seq<Act>, n: int)
    requires
        flat_on(true, b, w),
        b.len() <= n <= w.len(),
    ensures
        tls(h, cfg, l, w.take(n)) == tls(h, cfg, l, b),
{
    let a = w.take(n);
    let t = a.skip(b.len() as int);
    assert(a =~= b + t) by {
        assert(a.take(b.len() as int) =~= w.take(b.len() as int));
    }
    assert forall|v: int| 0 <= v < t.len() implies !(#[trigger] t[v] is Tls) by {
        assert(t[v] == w[b.len() + v]);
        assert(flat(w[b.len() + v]));
    }
    lemma_tls_held(h, cfg, l, b, t);
}

/// Each challenge send `m` of a transmit unit is tied to the life (RFC 9000 §8.2.4): at its place among the acts, the wait the
/// connection fixed for it, three times the PTO its `Asked` event holds, is `master::waits_until`'s, on the path the acts have the
/// connection on.
#[verifier::spinoff_prover]
pub proof fn lemma_asked_waits(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, now: u64,
    chain: Seq<SpecQuicServer>, paths: Seq<PathId>, m: int, n: int, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= i < units.len(),
        units[i] == (Unit::Transmit { slot: c, now }),
        sends_chain(run[i], c, now, run[i + 1], chain, paths),
        0 <= m < run[i + 1].hist.len() - run[i].hist.len(),
        chain[m + 1].h3s.conn.v_phase_spec() is Open,
        led_of(run, units, i).0.who.contains_key(c),
        open_led(run, units, i + 1, c),
        rtts_at(h, cfg, ls, run, units, i, c),
        ({
            let j = led_of(run, units, i).0.who[c];
            let (a, q, to) = (whole_of(run, units, i + 1)[j].take(n), run[i].slots[c].q.h3s.conn, run[i].slots[c].addrs);
            &&& whole_of(run, units, i)[j].len() <= n <= whole_of(run, units, i + 1)[j].len()
            &&& to.contains_key(q.paths.paths.active_spec())
            &&& to[q.paths.paths.active_spec()] == current_path(h, cfg, ls[j], a)
        }),
        tr(chain[m].h3s.conn.paths.paths, paths[m]).len() <= k < tr(chain[m + 1].h3s.conn.paths.paths, paths[m]).len(),
        tr(chain[m + 1].h3s.conn.paths.paths, paths[m])[k] is Asked,
        run[i].slots[c].q.h3s.conn.paths.paths.has(paths[m]),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            let (a, to) = (whole_of(run, units, i + 1)[j].take(n), run[i].slots[c].addrs);
            let e = tr(chain[m + 1].h3s.conn.paths.paths, paths[m])[k];
            e matches quic::amp::AmpEv::Asked { now: at, pto_us, .. } && waits_until(h, cfg, ls[j], a, now, to[paths[m]]) == now + 3 * pto_us
                && waits_until(h, cfg, ls[j], a, at, to[paths[m]]) == at + 3 * pto_us
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let p = paths[m];
    assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, m));
    assert(old.slots[c].addrs.contains_key(p));
    lemma_asked_sends(old, c, now, new, chain, paths, m, k);
    lemma_sender_mad(h, cfg, ls, run, units, i, c, n);
    lemma_sender_told(old, c, now, new, chain, paths);
    assert(!hears(old, u, new, c)) by {
        reveal(hears);
    }
    let e = tr(chain[m + 1].h3s.conn.paths.paths, p)[k];
    lemma_wait_unit(h, cfg, ls, run, units, i, c, n, p, now);
    lemma_wait_unit(h, cfg, ls, run, units, i, c, n, p, e->Asked_now);
}

} // verus!

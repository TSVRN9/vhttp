//! `master::gone_took` of the server's own lives whatever addresses the client used (`lemma_paths_took`), from the premises of
//! `gone_paths::lemma_paths_kept` and one more, `cuts_told`: of a connection that a packet ended, the slot has the round trip the acts
//! give with some first frames of that packet (docs/areas/cl-recpaths5.md).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind_gone::*;
use crate::critic::ended::lemma_upto_bounds;
use crate::exact::*;
use crate::fated::tp_is;
use crate::gone::*;
use crate::gone_first::{ended_first, first_ended, lemma_first_before, lemma_first_ends, lemma_first_kept, lemma_first_lasts, lemma_first_retires, lemma_run_said, lemma_first_tp,
    lemma_not_born, lemma_slot_after, lemma_told_run, lemma_unit_entry, lemma_unit_rec,
    took_or_why, closed_app, closed_whole, lasted_whole, whole_closing};
use crate::gone_kept::*;
use crate::gone_lift::*;
use crate::gone_paths::*;
use crate::gone_tied::*;
use crate::gone_told::*;
use crate::gone_waited::*;
use crate::heard::*;
use crate::heard_step::{heard_ok, slot_told};
use crate::home::*;
use crate::home_rtt::*;
use crate::home_run::*;
use crate::home_unit::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::resting::lemma_tps_back;
use crate::slept::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use quic::api::recovery::rtt_base;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::evict::path_slot;
use quic::api_spec::ld_run::clamped;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::route::{ConnId, SpecRoute};
use quictls::api_spec::qs_link::pkts_told;
use quictls::api_spec::qs_ran::ack_tp_in;
use quictls::api_spec::qs_step::receive_step;
use quictls::api_spec::qs_tls::tls_fold;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quictls::qsg::heard_one::*;
use quictls::resets::last_retires;

verus! {

// =====================================================================================================================
// What the views tell of a closing packet
// =====================================================================================================================

/// Slot `n` has a path whose round trip is the acts' for an address the connection was on, once the first `f` frames of the packet `y`
/// were taken after the acts `q`. A connection that HTTP/3 or the application closed for the packet took all of its frames, and the path
/// is the one after it.
pub open spec fn cut_seen(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, n: SpecSlot, f: int, p: PathId, z: Addr) -> bool {
    &&& 0 <= f <= y->Opened_p.frames.len()
    &&& n.addrs.contains_key(p)
    &&& n.q.h3s.conn.ld.now_state().v.rtt[path_slot(p)] == rtt(h, cfg, l, q.push(cut_to(y, f)), z)
    &&& z == current_path(h, cfg, l, q.push(y)) || q.len() > 0 && z == current_path(h, cfg, l, q)
    &&& whole_closing(n.q.h3s.conn) ==> f == y->Opened_p.frames.len() && z == current_path(h, cfg, l, q.push(y))
}

/// So it is after unit `m`, of the first packet that unit gave the life of slot `c`.
#[verifier::opaque]
pub open spec fn cut_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId) -> bool {
    let j = led_of(run, units, m).0.who[c];
    let (q, g) = (whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
    q.len() < g.len() && g[q.len() as int] is Opened ==> exists|f: int, p: PathId, z: Addr| #[trigger] cut_seen(h, cfg, ls[j], q,
        g[q.len() as int], run[m + 1].slots[c], f, p, z)
}

/// Of every datagram that ended a connection.
#[verifier::opaque]
pub open spec fn cuts_told(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>) -> bool {
    forall|m: int, c: ConnId| 0 <= m < units.len() && units[m] is Datagram && #[trigger] open_one(run, units, m, c)
        && !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open) ==> cut_at(h, cfg, ls, run, units, m, c)
}

// =====================================================================================================================
// The call
// =====================================================================================================================

/// Three times the probe timeout of such a slot.
#[verifier::spinoff_prover]
proof fn lemma_cut_pto(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, n: SpecSlot, f: int, p: PathId, z: Addr)
    requires
        y is Opened,
        cut_seen(h, cfg, l, q, y, n, f, p, z),
        quic::conn::conn_ld_ok(n.q.h3s.conn),
        crate::slot_paths::slot_on_paths(n),
        n.q.h3s.conn.v_peer_mad_spec() == their_mad(tls(h, cfg, l, q).1),
    ensures
        n.q.h3s.conn.v_pto_spec() == u64::MAX || 3 * n.q.h3s.conn.v_pto_spec() >= ended_for(h, cfg, l, q.push(y), false),
        whole_closing(n.q.h3s.conn) ==> n.q.h3s.conn.v_pto_spec() == u64::MAX || 3 * n.q.h3s.conn.v_pto_spec() >= kept_for(h, cfg, l,
            q.push(y), false),
{
    let a = q.push(y);
    let b = q.push(cut_to(y, f));
    let mad = n.q.h3s.conn.v_peer_mad_spec();
    lemma_pto_has(n, p);
    assert(b.drop_last() =~= q);
    assert(b.last() == cut_to(y, f));
    assert(tls(h, cfg, l, b) == tls(h, cfg, l, q));
    assert(a.drop_last() =~= q);
    assert(a.last() == y);
    assert(3 * rtt_base(rtt(h, cfg, l, b, z), mad, PacketKind::OneRtt) == ptos_to(h, cfg, l, b, z));
    assert(kept_cut(h, cfg, l, a, f, false) <= ptos_to(h, cfg, l, b, z)) by {
        reveal(kept_cut);
    }
    lemma_upto_bounds(h, cfg, l, a, f, y->Opened_p.frames.len());
    if whole_closing(n.q.h3s.conn) {
        assert(y->Opened_p.frames.take(f) =~= y->Opened_p.frames);
        assert(cut_to(y, f) == y);
    }
}

/// What the call logged, and the client's transport parameters by then.
proof fn lemma_call_log(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: SpecQuicServer, n: SpecQuicServer, d: Seq<u8>, path: PathId, rnd: SpecRand,
    ev: Seq<AppEvent>, now: u64, k: int)
    requires
        receive_step(o, d, path, now, rnd, n, ev),
        o.tls.cfg == cfg.chains && o.tls.tp == l.tp,
        tls(h, cfg, l, q) == tls_fold(cfg.chains, l.tp, o.log),
        one_got(o.log, n.log, k),
    ensures
        quictls::api_spec::qs_held::log_ext(o.log, n.log),
        n.log[k]->Got_seen <= k,
{
    crate::heard_step::lemma_receive_rx(o, d, path, now, rnd, n, ev);
    assert(quictls::api_spec::qs_held::log_ext(o.log, n.log)) by {
        reveal(quictls::api_spec::qs_heard::log_by);
    }
    assert(forall|i: int| o.log.len() <= i < k ==> !((#[trigger] n.log[i]) is Fed)) by {
        reveal(quictls::api_spec::tls_broke::unfed);
    }
    lemma_first_tp(h, cfg, l, q, o, n, k, Some(d), rnd.tls);
}

/// The call that took the packet, on whichever path it came.
#[verifier::spinoff_prover]
proof fn lemma_call_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, y: Act, s: SpecSlot, n: SpecSlot, d: Seq<u8>, path: PathId, rnd: SpecRand,
    ev: Seq<AppEvent>, now: u64, k: int, f: int, p: PathId, z: Addr)
    requires
        receive_step(s.q, d, path, now, rnd, n.q, ev),
        s.q.h3s.conn.v_phase_spec() is Open,
        quictls::api_spec::tls_broke::unbroken(s.q),
        !(n.q.h3s.conn.v_phase_spec() is Open),
        one_got(s.q.log, n.q.log, k),
        y is Opened && y->Opened_p == n.q.log[k]->Got_p,
        s.q.tls.cfg == cfg.chains && s.q.tls.tp == l.tp,
        tls(h, cfg, l, q) == tls_fold(cfg.chains, l.tp, s.q.log),
        their_mad(tls(h, cfg, l, q).1) == ack_tp_in(s.q.log).mad,
        pkts_told(n.q),
        crate::slot_paths::slot_on_paths(n),
        cut_seen(h, cfg, l, q, y, n, f, p, z),
    ensures
        first_ended(h, cfg, l, q, y, s, n, now),
        last_retires(s.q.h3s.conn, n.q.h3s.conn) ==> asks_retire(y),
{
    assert(forall|i: int| s.q.log.len() <= i < k ==> !((#[trigger] n.q.log[i]) is Fed)) by {
        reveal(quictls::api_spec::tls_broke::unfed);
    }
    assert(quictls::api_spec::qs_acts::acts_ok(n.q.tls.cfg, n.q.tls.tp, n.q.log)) by {
        crate::heard_step::lemma_receive_rx(s.q, d, path, now, rnd, n.q, ev);
    }
    lemma_call_log(h, cfg, l, q, s.q, n.q, d, path, rnd, ev, now, k);
    let e = lemma_one_heard(s.q, d, path, now, rnd, n.q, ev, k);
    let (a, b) = (s.q.h3s.conn, n.q.h3s.conn);
    assert(b.v_peer_mad_spec() == their_mad(tls(h, cfg, l, q).1)) by {
        lemma_unfold_v_peer_mad_spec(a);
        lemma_unfold_v_peer_mad_spec(b);
        reveal(quictls::api_spec::qs_gone::timer_told);
    }
    lemma_cut_pto(h, cfg, l, q, y, n, f, p, z);
    lemma_first_ends(s.q, n.q, d, path, rnd, ev, now);
    if last_retires(a, b) {
        lemma_first_retires(s.q, n.q, k, y);
    }
    reveal(first_ended);
}

/// The bytes for TLS that `took_last` leaves before the packet were followed by a datagram of ours, so none stands right before it.
proof fn lemma_last_far(a: Seq<Act>, s: int)
    requires
        took_last(a, s),
    ensures
        crate::gone_first::took_far(a, s),
{
    if crate::gone_fed::just_fed(a, s) {
        let t = crate::gone_fed::lemma_just_fed(a, s);
        let k = choose|k: int| t < k < s && (#[trigger] a[k]) is Sent;
        assert(crate::strip::is_rec(a[k]));
    }
}

/// The unit that ended the connection of slot `c`, of life `j`, by the life's last packet: the first act of the unit is of it
/// (`gone_first::lemma_unit_first`, without the client's address).
#[verifier::spinoff_prover]
proof fn lemma_unit_any(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, fs: Seq<Seq<Act>>, c: ConnId, j: int,
    v: int, f: int, p: PathId, z: Addr)
    requires
        went_on(h, old, u, new, w, w2),
        seen_at(h, cfg, old, w, fs),
        w.who.contains_key(c) && w2.who.contains_key(c),
        w2.who[c] == w.who[c] && w.who[c] == j,
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        quictls::api_spec::tls_broke::unbroken(old.slots[c].q),
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
        l.tp == w.ls[j].tp,
        their_mad(tls(h, cfg, l, fs[j]).1) == ack_tp_in(old.slots[c].q.log).mad,
        took_last(w2.ls[j].acts, v),
        w.ls[j].acts.len() <= v,
        pkts_told(new.slots[c].q),
        crate::slot_paths::slot_on_paths(new.slots[c]),
        u is Datagram ==> cut_seen(h, cfg, l, fs[j], moved(fs[j], w2.ls[j].acts[v]), new.slots[c], f, p, z),
    ensures
        v == w.ls[j].acts.len(),
        u is Datagram,
        forall|t: int| v <= t < w2.ls[j].acts.len() ==> !((#[trigger] w2.ls[j].acts[t]) is Sent),
        first_ended(h, cfg, l, fs[j], moved(fs[j], w2.ls[j].acts[v]), old.slots[c], new.slots[c], old.last_now),
        last_retires(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn) ==> asks_retire(w2.ls[j].acts[v]),
{
    let (s, n) = (old.slots[c], new.slots[c]);
    lemma_unit_rec(h, old, u, new, w, w2, c);
    assert(!(u is Observe));
    lemma_last_far(w2.ls[j].acts, v);
    let k = lemma_unit_entry(h, old, u, new, w, w2, c, j, v);
    let y = moved(fs[j], w2.ls[j].acts[v]);
    lemma_slot_log_any(h, cfg, l, old, w, fs, c);
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            assert(delivered(old, c, d, from, now, rnd, new)) by {
                reveal(hears);
            }
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
            lemma_call_first(h, cfg, l, fs[j], y, s, n, d, path, rnd, ev, now, k, f, p, z);
        },
        Unit::Pump { now, rnd } => {
            assert(pumped(old, u, new).0 == c) by {
                reveal(hears);
            }
            lemma_pumped_is(old, u, new);
            let (e, ev, prog) = pumped(old, u, new);
            crate::heard_step::lemma_pump_rx(s.q, now, rnd, n.q, ev, prog);
            lemma_pump_fed(s.q, now, rnd, n.q, ev, prog, k);
        },
        _ => {
            reveal(hears);
        },
    }
}

/// The round trip of the slot that unit `m` closed, if a datagram did.
#[verifier::spinoff_prover]
proof fn lemma_cut_pick(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, j: int, y: Act) -> (r: (int, PathId, Addr))
    requires
        cuts_told(h, cfg, ls, run, units),
        0 <= m < units.len(),
        open_one(run, units, m, c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who[c] == j,
        ({
            let (q, g) = (whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j]);
            q.len() < g.len() && g[q.len() as int] == y && y is Opened
        }),
    ensures
        units[m] is Datagram ==> cut_seen(h, cfg, ls[j], whole_of(run, units, m)[j], y, run[m + 1].slots[c], r.0, r.1, r.2),
{
    if units[m] is Datagram {
        assert(cut_at(h, cfg, ls, run, units, m, c)) by {
            reveal(cuts_told);
        }
        reveal(cut_at);
        choose|f: int, p: PathId, z: Addr| #[trigger] cut_seen(h, cfg, ls[j], whole_of(run, units, m)[j], y, run[m + 1].slots[c], f, p, z)
    } else {
        arbitrary()
    }
}

/// What the unit finds in the slot of a life that had not yet taken the packet.
#[verifier::spinoff_prover]
proof fn lemma_slot_ready(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c),
        tps_as(led_of(run, units, m).0, ts),
        tps_as(led_of(run, units, m).0, ls),
        0 <= j < ls.len(),
        open_one(run, units, m, c),
    ensures
        seen_at(h, cfg, run[m], led_of(run, units, m).0, whole_of(run, units, m)),
        ls[j].tp == led_of(run, units, m).0.ls[j].tp,
        their_mad(tls(h, cfg, ls[j], whole_of(run, units, m)[j]).1) == ack_tp_in(run[m].slots[c].q.log).mad,
        pkts_told(run[m + 1].slots[c].q),
        crate::slot_paths::slot_on_paths(run[m + 1].slots[c]),
{
    hide(server_ok_run);
    lemma_led_heard(h, cfg, run, units, m);
    crate::birthplace::lemma_homes(h, cfg, run, units, m);
    assert(run[m].slots[c].addrs.contains_key(0)) by {
        reveal(crate::birthplace::homes);
    }
    lemma_slot_after(h, cfg, run, units, m, c);
    lemma_seen_at(h, cfg, run, units, m);
    lemma_slot_tls(h, cfg, run, units, ts, ls, m, c, j);
}

/// The packet of the acts that stand before the last.
#[verifier::spinoff_prover]
proof fn lemma_before_last(g: Seq<Act>, s: int)
    requires
        g.len() > 0,
        took_last(g.drop_last(), s),
    ensures
        0 <= s < g.len() - 1,
        g[s] is Opened,
{
    assert(g.drop_last().len() == g.len() - 1);
    assert(g.drop_last()[s] == g[s]);
}

/// No act from `v` on is a datagram sent.
#[verifier::opaque]
pub open spec fn unsent_from(a: Seq<Act>, v: int) -> bool {
    forall|t: int| v <= t < a.len() ==> !((#[trigger] a[t]) is Sent)
}

/// What the unit did, from its first act `x` on.
#[verifier::spinoff_prover]
proof fn lemma_run_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, j: int, v: int, x: Act)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= j < led_of(run, units, m).0.ls.len() && led_of(run, units, m).0.ls[j].acts.len() > 0,
        !crate::judged_run::ends_here(run[m], units[m], run[m + 1], led_of(run, units, m + 1).0, j),
        cuts_told(h, cfg, ls, run, units),
        0 <= m < units.len(),
        open_one(run, units, m, c),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        ({
            let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
            &&& went_on(h, run[m], units[m], run[m + 1], w, w1)
            &&& w.who.contains_key(c) && w.who[c] == j && w1.who.contains_key(c) && w1.who[c] == j
            &&& 0 <= j < w.ls.len() && ls[j].tp == w.ls[j].tp
            &&& took_last(w1.ls[j].acts, v) && w.ls[j].acts.len() <= v && v < w1.ls[j].acts.len() && w1.ls[j].acts[v] == x
        }),
        seen_at(h, cfg, run[m], led_of(run, units, m).0, whole_of(run, units, m)),
        their_mad(tls(h, cfg, ls[j], whole_of(run, units, m)[j]).1) == ack_tp_in(run[m].slots[c].q.log).mad,
        pkts_told(run[m + 1].slots[c].q),
        crate::slot_paths::slot_on_paths(run[m + 1].slots[c]),
    ensures
        ({
            let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
            let q = whole_of(run, units, m)[j];
            &&& v == w.ls[j].acts.len()
            &&& !(units[m] is Observe)
            &&& unsent_from(w1.ls[j].acts, v)
            &&& first_ended(h, cfg, ls[j], q, moved(q, x), run[m].slots[c], run[m + 1].slots[c], run[m].last_now)
            &&& last_retires(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn) ==> asks_retire(x)
        }),
{
    hide(server_ok_run);
    let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    let fs = whole_of(run, units, m);
    lemma_unit_rec(h, run[m], units[m], run[m + 1], w, w1, c);
    lemma_last_far(w1.ls[j].acts, v);
    let k = lemma_unit_entry(h, run[m], units[m], run[m + 1], w, w1, c, j, v);
    let q = fs[j];
    let y = moved(q, x);
    let xs = w1.ls[j].acts.skip(w.ls[j].acts.len() as int);
    assert(xs.len() > 0 && xs[0] == x);
    assert forall|t: int| 0 <= t < xs.len() implies !((#[trigger] xs[t]) is Sent) by {
        assert(xs[t] == w1.ls[j].acts[v + t]);
    }
    assert(x is Opened);
    crate::gone_first::lemma_ender_first(h, cfg, run, units, m, c, j, v);
    assert(q.len() < whole_of(run, units, m + 1)[j].len() && whole_of(run, units, m + 1)[j][q.len() as int] == y) by {
        reveal(after_first);
        let g = whole_of(run, units, m + 1)[j];
        assert(g.take(q.len() as int + 1)[q.len() as int] == g[q.len() as int]);
    }
    let (f, p, z) = lemma_cut_pick(h, cfg, ls, run, units, m, c, j, y);
    crate::gone_first::lemma_slot_unbroken(h, cfg, run, units, m, c);
    lemma_unit_any(h, cfg, ls[j], run[m], units[m], run[m + 1], w, w1, fs, c, j, v, f, p, z);
    reveal(unsent_from);
}

/// `gone_first::lemma_took_blind`, of a last packet as `gone_took` has it.
#[verifier::spinoff_prover]
proof fn lemma_last_blind(a: Seq<Act>, g: Seq<Act>, s: int) -> (v: int)
    requires
        strip(a) == strip(g),
        starts(g),
        took_last(g, s),
    ensures
        took_last(a, v),
        strip(a.take(v)) == strip(g.take(s)),
        blank(a[v]) == blank(g[s]),
{
    let v = lemma_place(a, g, s);
    assert(v > 0) by {
        lemma_strip_len(g.take(s));
        assert(g.take(s)[0] == g[0]);
        assert(v == 0 ==> strip(a.take(v)).len() == 0);
    }
    assert(live_act(a[v]) && a[v] is Opened);
    assert forall|t: int| v < t < a.len() implies !live_act(#[trigger] a[t]) && !heard_act(a[t]) by {
        if live_act(a[t]) || heard_act(a[t]) {
            let n = lemma_place(g, a, t);
            lemma_place_order(g, a, v, t, s, n);
            assert(live_act(g[n]) || heard_act(g[n]));
        }
    }
    assert forall|t: int| 0 <= t < v && dgram_of(#[trigger] a[t]) is Some implies dgram_of(a[t]) != dgram_of(a[v]) by {
        let n = lemma_place(g, a, t);
        lemma_place_order(g, a, t, v, n, s);
        assert(dgram_of(g[n]) == dgram_of(a[t]));
    }
    assert forall|t: int| 0 <= t < v && (#[trigger] a[t]) is Tls implies exists|k: int| t < k < v && (#[trigger] a[k]) is Sent by {
        let n = lemma_place(g, a, t);
        lemma_place_order(g, a, t, v, n, s);
        assert(g[n] is Tls);
        let k = choose|k: int| n < k < s && (#[trigger] g[k]) is Sent;
        let i = lemma_place(a, g, k);
        lemma_place_order(a, g, n, k, t, i);
        lemma_place_order(a, g, k, s, i, v);
        assert(a[i] is Sent);
    }
    v
}

/// `gone_first::lemma_took_first_acts`, of a last packet as `gone_took` has it.
proof fn lemma_last_on_prefix(b: Seq<Act>, a: Seq<Act>, v: int)
    requires
        b.is_prefix_of(a),
        v < b.len(),
        took_last(a, v),
    ensures
        took_last(b, v),
{
    assert forall|i: int| 0 <= i < b.len() implies #[trigger] b[i] == a[i] by {}
    assert(b[v] == a[v]);
    if works_on(b, v + 1) {
        let i = choose|i: int| v + 1 <= i < b.len() && #[trigger] live_act(b[i]);
        assert(live_act(a[i]));
        assert(works_on(a, v + 1));
    }
    assert forall|i: int| v < i < b.len() implies !heard_act(#[trigger] b[i]) by {
        assert(b[i] == a[i]);
    }
    assert forall|i: int| 0 <= i < v && dgram_of(#[trigger] b[i]) is Some implies dgram_of(b[i]) != dgram_of(b[v]) by {
        assert(b[i] == a[i]);
    }
    assert forall|i: int| 0 <= i < v && (#[trigger] b[i]) is Tls implies exists|k: int| i < k < v && (#[trigger] b[k]) is Sent by {
        assert(b[i] == a[i]);
        let k = choose|k: int| i < k < v && (#[trigger] a[k]) is Sent;
        assert(b[k] == a[k]);
    }
}

/// What the run gives of unit `m`, before what it did.
#[verifier::spinoff_prover]
proof fn lemma_run_ends(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, m: int, i: int, c: ConnId, j: int, v: int)
    requires
        one_clock(h),
        run_told(h, cfg, run, units, ts),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who[c] == j,
        took_last(led_of(run, units, i).0.ls[j].acts, v),
        led_of(run, units, m).0.ls[j].acts.len() <= v,
    ensures
        0 <= m < units.len(),
        open_one(run, units, m, c),
        run[m + 1].slots.contains_key(c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        ({
            let (w, w1, a) = (led_of(run, units, m).0, led_of(run, units, m + 1).0, led_of(run, units, i).0.ls[j].acts);
            &&& went_on(h, run[m], units[m], run[m + 1], w, w1)
            &&& w.who.contains_key(c) && w.who[c] == j && w1.who.contains_key(c) && w1.who[c] == j
            &&& 0 <= j < w.ls.len()
            &&& v < w1.ls[j].acts.len() && w1.ls[j].acts.is_prefix_of(a) && w1.ls[j].acts[v] == a[v]
            &&& took_last(w1.ls[j].acts, v)
        }),
{
    lemma_told_run(h, cfg, run, units, ts);
    let (w1, a) = (led_of(run, units, m + 1).0, led_of(run, units, i).0.ls[j].acts);
    lemma_ender_begins(h, cfg, run, units, m, i, c, v);
    reveal(ender_life);
    lemma_last_on_prefix(w1.ls[j].acts, a, v);
}

/// The unit that took the packet did not end the life with a transmit.
#[verifier::spinoff_prover]
proof fn lemma_run_goes(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, m: int, c: ConnId, j: int, v: int)
    requires
        one_clock(h),
        run_told(h, cfg, run, units, ts),
        0 <= m < units.len(),
        0 <= j < led_of(run, units, m).0.ls.len(),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        led_of(run, units, m).0.ls[j].acts.len() <= v < led_of(run, units, m + 1).0.ls[j].acts.len(),
        took_last(led_of(run, units, m + 1).0.ls[j].acts, v),
    ensures
        !crate::judged_run::ends_here(run[m], units[m], run[m + 1], led_of(run, units, m + 1).0, j),
{
    assert(server_ok_run(h, cfg, run, units)) by {
        lemma_told_run(h, cfg, run, units, ts);
    }
    assert(!(led_of(run, units, m + 1).0.ls[j].acts[v] is Sent));
    crate::judged_run::lemma_unit_at(h, cfg, run, units, m);
    assert(j < led_of(run, units, m + 1).0.ls.len()) by {
        reveal(crate::judged_run::unit_at);
    }
    crate::gone_first::lemma_first_goes_on(h, cfg, run, units, m, j, v);
}

/// What `lemma_run_unit` asks.
#[verifier::spinoff_prover]
proof fn lemma_run_set(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, c: ConnId, j: int)
    requires
        one_clock(h),
        run_told(h, cfg, run, units, ts),
        0 <= m < units.len(),
        open_one(run, units, m, c),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        tps_as(led_of(run, units, m).0, ts),
        tps_as(led_of(run, units, m).0, ls),
        0 <= j < ls.len(),
        !crate::judged_run::ends_here(run[m], units[m], run[m + 1], led_of(run, units, m + 1).0, j),
    ensures
        seen_at(h, cfg, run[m], led_of(run, units, m).0, whole_of(run, units, m)),
        ls[j].tp == led_of(run, units, m).0.ls[j].tp,
        their_mad(tls(h, cfg, ls[j], whole_of(run, units, m)[j]).1) == ack_tp_in(run[m].slots[c].q.log).mad,
        pkts_told(run[m + 1].slots[c].q),
        crate::slot_paths::slot_on_paths(run[m + 1].slots[c]),
        whole_of(run, units, m)[j].len() > 0 && time_of(h, whole_of(run, units, m)[j]) == run[m].last_now,
        run[m + 1].last_now == run[m].last_now || units[m] is Observe,
        led_of(run, units, m).0.ls[j].acts.len() > 0,
{
    lemma_told_run(h, cfg, run, units, ts);
    lemma_slot_ready(h, cfg, run, units, ts, ls, m, c, j);
    lemma_view_time(h, cfg, run, units, m, c, j);
    lemma_ender_whole(h, cfg, run, units, m, c, j);
    lemma_run_now(h, cfg, run, units, m);
}

/// Only a clock's reading moves the time.
#[verifier::spinoff_prover]
proof fn lemma_run_now(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
    ensures
        run[m + 1].last_now == run[m].last_now || units[m] is Observe,
{
    hide(unit_ok);
    hide(unit_turn);
    lemma_unit_of(h, cfg, run, units, m);
    if !(units[m] is Observe) {
        lemma_quiet_now(run[m], units[m], run[m + 1]);
    }
}

/// `gone_first::lemma_run_first`, of a client that may have moved.
#[verifier::spinoff_prover]
proof fn lemma_run_any(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, i: int, c: ConnId, j: int, v: int)
    requires
        one_clock(h),
        run_told(h, cfg, run, units, ts),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who[c] == j,
        took_last(led_of(run, units, i).0.ls[j].acts, v),
        led_of(run, units, m).0.ls[j].acts.len() <= v,
        tps_as(led_of(run, units, m).0, ts),
        tps_as(led_of(run, units, m).0, ls),
        0 <= j < ls.len(),
        cuts_told(h, cfg, ls, run, units),
    ensures
        ended_first(h, cfg, run, units, ls[j], m, c, j, led_of(run, units, i).0.ls[j].acts[v]),
        led_of(run, units, m).0.ls[j].acts.len() == v,
        run[m + 1].slots.contains_key(c),
        led_of(run, units, m + 1).0.ls[j].acts.is_prefix_of(led_of(run, units, i).0.ls[j].acts),
        last_retires(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn) ==> asks_retire(led_of(run, units, i).0.ls[j].acts[v]),
{
    hide(server_ok_run);
    let a = led_of(run, units, i).0.ls[j].acts;
    lemma_run_ends(h, cfg, run, units, ts, m, i, c, j, v);
    lemma_run_goes(h, cfg, run, units, ts, m, c, j, v);
    lemma_run_set(h, cfg, run, units, ts, ls, m, c, j);
    lemma_told_run(h, cfg, run, units, ts);
    lemma_run_unit(h, cfg, run, units, ls, m, c, j, v, a[v]);
    assert(a[v] is Opened);
    assert forall|t: int| v <= t < led_of(run, units, m + 1).0.ls[j].acts.len() implies !((#[trigger] led_of(run, units, m + 1).0.ls[j].acts[t]) is Sent) by {
        reveal(unsent_from);
    }
    crate::judged_run::lemma_unit_at(h, cfg, run, units, m);
    assert(j < led_of(run, units, m + 1).0.ls.len()) by {
        reveal(crate::judged_run::unit_at);
    }
    lemma_run_said(h, cfg, run, units, ls[j], m, c, j, a, v);
}

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// `gone_first::took_or_why`, or the packet had us retire IDs: of a client at several addresses that may leave no path to send to.
pub open spec fn took_or_retires(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: int) -> bool {
    took_or_why(h, cfg, l, a, s) || asks_retire(a[s])
}

/// ... of the acts the run has (apart for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_any_why_ran(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, l: Life, m: int, i: int, c: ConnId, j: int, v: int,
    a: Seq<Act>)
    requires
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed ==> times_out(run[m], units[m], run[m + 1], c),
        run_told(h, cfg, run, units, ts),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        a == led_of(run, units, i).0.ls[j].acts,
        ended_first(h, cfg, run, units, l, m, c, j, a[v]),
        !last_retires(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn),
    ensures
        ({
            ||| end_of(run, m, c) <= run[i].last_now
            ||| asked_ever(h, a)
            ||| exists|k: int| #[trigger] timed_slot(run, units, k, i, c)
        }),
{
    hide(server_ok_run);
    lemma_told_run(h, cfg, run, units, ts);
    lemma_first_kept(h, cfg, run, units, l, m, i, c, j, a[v]);
    crate::gone_lift::lemma_why_state(h, cfg, run, units, m, i, c, a);
    lemma_why_told(h, cfg, run, units, ts, m, i, c, a);
}

/// ... of one its numbers closed at once.
#[verifier::spinoff_prover]
proof fn lemma_any_why_dry(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, l: Life, m: int, i: int, c: ConnId, j: int,
    a: Seq<Act>, g: Seq<Act>)
    requires
        one_clock(h),
        run_told(h, cfg, run, units, ts),
        same_life(ts[j], l),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        !times_out(run[m], units[m], run[m + 1], c),
        !last_retires(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn),
        led_of(run, units, i).0.who[c] == j,
        a == led_of(run, units, i).0.ls[j].acts,
        ts[j] == ts[led_of(run, units, i).0.who[c]],
        strip(a) == strip(g),
        starts(a) && starts(g),
    ensures
        spent(h, cfg, l, g) && exists|k: PacketKind| #[trigger] count_of(pkts(h, g), k) >= quic::api_spec::numbered::spent_count(k),
{
    crate::gone_lift::lemma_dry_why(h, cfg, run, units, ts, m, i, c, a);
    lemma_why_blind(h, a, g, run[i].hist.len() as int);
    reveal(crate::strip::same_life);
    crate::gone_pn::lemma_rest_is_spent(h, cfg, ts[j], l, a, g);
}

/// Why its state went, if the packet had us retire none.
#[verifier::spinoff_prover]
proof fn lemma_any_why(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, l: Life, m: int, i: int, c: ConnId, j: int, v: int,
    a: Seq<Act>, g: Seq<Act>)
    requires
        0 <= j < ts.len(),
        crate::blind_rest::alike(ts[j], l, a, g),
        one_clock(h),
        run_told(h, cfg, run, units, ts),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        a == led_of(run, units, i).0.ls[j].acts,
        strip(a) == strip(g),
        starts(a) && starts(g),
        ended_first(h, cfg, run, units, l, m, c, j, a[v]),
        !last_retires(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn),
    ensures
        ({
            ||| end_of(run, m, c) <= run[i].last_now
            ||| spent(h, cfg, l, g) && exists|k: PacketKind| #[trigger] count_of(pkts(h, g), k) >= quic::api_spec::numbered::spent_count(k)
            ||| asked_ever(h, g)
            ||| exists|k: int| #[trigger] timed_slot(run, units, k, i, c)
        }),
{
    lemma_told_run(h, cfg, run, units, ts);
    if run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed && !times_out(run[m], units[m], run[m + 1], c) {
        crate::gone_lift::lemma_dry_why(h, cfg, run, units, ts, m, i, c, a);
        lemma_why_blind(h, a, g, run[i].hist.len() as int);
        crate::gone_pn::lemma_rest_is_spent(h, cfg, ts[j], l, a, g);
    } else {
        crate::gone_first::lemma_ended_by(h, cfg, run, units, l, m, c, j, a[v]);
        lemma_first_kept(h, cfg, run, units, m, i, c);
        crate::gone_lift::lemma_why_state(h, cfg, run, units, m, i, c, a);
        lemma_why_told(h, cfg, run, units, ts, m, i, c, a);
        lemma_why_blind(h, a, g, run[i].hist.len() as int);
    }
}

/// It was kept as long as it had to be.
#[verifier::spinoff_prover]
proof fn lemma_any_lasts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, l: Life, m: int, i: int, c: ConnId, v: int, j: int,
    b: Seq<Act>, g: Seq<Act>, s: int)
    requires
        one_clock(h),
        run_told(h, cfg, run, units, ts),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        run[m + 1].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        b.len() > 0 && b.last() is Gone && b.drop_last() == led_of(run, units, i).0.ls[j].acts,
        g == whole_of(run, units, units.len() as int)[j],
        strip(g) == strip(b) && strip(g.drop_last()) == strip(b.drop_last()),
        starts(b.drop_last()) && starts(g.drop_last()),
        took_last(b.drop_last(), v),
        took_last(g.drop_last(), s),
        strip(b.drop_last().take(v)) == strip(g.drop_last().take(s)),
        ended_first(h, cfg, run, units, l, m, c, j, b.drop_last()[v]),
        led_of(run, units, m).0.ls[j].acts.len() == v,
        led_of(run, units, m + 1).0.ls[j].acts.is_prefix_of(b.drop_last()),
        end_of(run, m, c) <= run[i].last_now,
        0 <= j < ts.len(),
        moved_about(h, ts[j]) ==> never_held(run, units, j),
        g.len() > 0,
    ensures
        lasted_for(h, cfg, l, g.drop_last(), s + 1),
        closed_whole(h, g.drop_last()) ==> lasted_whole(h, cfg, l, g.drop_last(), s + 1),
{
    lemma_told_run(h, cfg, run, units, ts);
    lemma_first_before(h, cfg, run, units, m, i, c, j, v);
    if moved_about(h, ts[j]) {
        lemma_unheld(h, cfg, run, units, m + 1, i, c, j);
    }
    assert(b.drop_last()[v] is Opened);
    lemma_before_last(g, s);
    assert(moved_about(h, ts[j]) ==> !held_in(run, units, m + 1, i, c));
    lemma_first_lasts(h, cfg, run, units, ts, l, m, i, c, j, b, g, v, s);
    let (a, e) = (b.drop_last(), g.drop_last());
    if closed_whole(h, e) {
        lemma_blind_closed(h, a);
        lemma_blind_closed(h, e);
        assert(strip(a) == strip(e));
        if closed_app(h, e) {
            crate::gone_app::lemma_app_ended(h, cfg, run, units, m, i, c, j, a[v], l, closed_by_us(h, e)->Some_0.1);
        } else {
            crate::gone_aead::lemma_aead_ended(h, cfg, run, units, m, i, c, j, a[v], l);
        }
    }
}

// =====================================================================================================================
// A close held back after the packet
// =====================================================================================================================

/// A slot that is Closed stays so while it stays.
proof fn lemma_closed_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, p: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        0 <= m <= p <= units.len(),
        stays(run, c, m, p),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Closed,
    ensures
        run[p].slots[c].q.h3s.conn.v_phase_spec() is Closed,
    decreases p - m,
{
    if m < p {
        let k = p - 1;
        assert(stays(run, c, m, k));
        lemma_closed_on(h, cfg, run, units, m, k, c);
        assert(run[k].slots.contains_key(c) && run[p].slots.contains_key(c));
        let (old, u, new) = (run[k], units[k], run[p]);
        assert(unit_ok(old, u, new));
        assert(old.hist.is_prefix_of(new.hist)) by {
            assert(new.hist.take(old.hist.len() as int) == old.hist);
        }
        crate::drain_told::lemma_unit_as(old, u, new, c);
    }
}

/// `lemma_any_why` of a unit that did not forget the connection at once.
#[verifier::spinoff_prover]
proof fn lemma_held_why(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, l: Life, m: int, i: int, c: ConnId, j: int, v: int,
    a: Seq<Act>, g: Seq<Act>)
    requires
        one_clock(h),
        run_told(h, cfg, run, units, ts),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        a == led_of(run, units, i).0.ls[j].acts,
        strip(a) == strip(g),
        starts(a) && starts(g),
        ended_first(h, cfg, run, units, l, m, c, j, a[v]),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed),
    ensures
        ({
            ||| end_of(run, m, c) <= run[i].last_now
            ||| asked_ever(h, g)
            ||| exists|k: int| #[trigger] timed_slot(run, units, k, i, c)
        }),
{
    lemma_told_run(h, cfg, run, units, ts);
    crate::gone_first::lemma_first_kept_open(h, cfg, run, units, l, m, i, c, j, a[v]);
    crate::gone_lift::lemma_why_state(h, cfg, run, units, m, i, c, a);
    lemma_why_told(h, cfg, run, units, ts, m, i, c, a);
    lemma_why_blind(h, a, g, run[i].hist.len() as int);
}

/// `lemma_any_lasts` where nothing went out after the packet.
#[verifier::spinoff_prover]
proof fn lemma_held_lasts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, l: Life, m: int, i: int, c: ConnId, v: int, j: int,
    b: Seq<Act>, g: Seq<Act>, s: int)
    requires
        one_clock(h),
        run_told(h, cfg, run, units, ts),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        run[m + 1].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        b.len() > 0 && b.last() is Gone && b.drop_last() == led_of(run, units, i).0.ls[j].acts,
        g == whole_of(run, units, units.len() as int)[j],
        strip(g) == strip(b) && strip(g.drop_last()) == strip(b.drop_last()),
        starts(b.drop_last()) && starts(g.drop_last()),
        took_last(b.drop_last(), v),
        took_last(g.drop_last(), s),
        strip(b.drop_last().take(v)) == strip(g.drop_last().take(s)),
        ended_first(h, cfg, run, units, l, m, c, j, b.drop_last()[v]),
        led_of(run, units, m).0.ls[j].acts.len() == v,
        led_of(run, units, m + 1).0.ls[j].acts.is_prefix_of(b.drop_last()),
        end_of(run, m, c) <= run[i].last_now,
        0 <= j < ts.len(),
        forall|w: int| s < w < g.drop_last().len() ==> !((#[trigger] g.drop_last()[w]) is Sent),
        g.len() > 0,
    ensures
        lasted_for(h, cfg, l, g.drop_last(), s + 1),
        closed_whole(h, g.drop_last()) ==> lasted_whole(h, cfg, l, g.drop_last(), s + 1),
{
    lemma_told_run(h, cfg, run, units, ts);
    lemma_first_before(h, cfg, run, units, m, i, c, j, v);
    assert(b.drop_last()[v] is Opened);
    lemma_before_last(g, s);
    crate::gone_first::lemma_first_lasts_quiet(h, cfg, run, units, ts, l, m, i, c, j, b, g, v, s);
    let (a, e) = (b.drop_last(), g.drop_last());
    if closed_whole(h, e) {
        lemma_blind_closed(h, a);
        lemma_blind_closed(h, e);
        assert(strip(a) == strip(e));
        if closed_app(h, e) {
            crate::gone_app::lemma_app_ended(h, cfg, run, units, m, i, c, j, a[v], l, closed_by_us(h, e)->Some_0.1);
        } else {
            crate::gone_aead::lemma_aead_ended(h, cfg, run, units, m, i, c, j, a[v], l);
        }
    }
}

/// `lemma_any_else` of a close held back after the packet, whatever the packet asked and whatever addresses the client used: the
/// connection was not forgotten at once, and nothing went out after.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_held_any(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, p: int, i: int, c: ConnId,
    v: int, j: int, l: Seq<Act>, g: Seq<Act>, s: int)
    requires
        one_clock(h),
        run_told(h, cfg, run, units, ts),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        l.len() > 0 && l.last() is Gone && l.drop_last() == led_of(run, units, i).0.ls[j].acts,
        g == whole_of(run, units, units.len() as int)[j],
        strip(g) == strip(l) && strip(g.drop_last()) == strip(l.drop_last()),
        starts(l.drop_last()) && starts(g.drop_last()),
        took_last(l.drop_last(), v),
        took_last(g.drop_last(), s),
        strip(l.drop_last().take(v)) == strip(g.drop_last().take(s)),
        blank(l.drop_last()[v]) == blank(g.drop_last()[s]),
        led_of(run, units, m).0.ls[j].acts.len() <= v,
        tps_as(led_of(run, units, units.len() as int).0, ts),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ls.len(),
        rtts_told(h, cfg, ls, run, units),
        ends_road(h, cfg, ls, run, units),
        cuts_told(h, cfg, ls, run, units),
        g.len() > 0,
        j < ts.len(),
        // the view that found it held back, and nothing went out after the packet
        m < p < i && stays(run, c, p, i),
        run[p].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        forall|w: int| s < w < g.drop_last().len() ==> !((#[trigger] g.drop_last()[w]) is Sent),
    ensures
        took_or_why(h, cfg, ls[j], g.drop_last(), s),
{
    hide(server_ok_run);
    lemma_told_run(h, cfg, run, units, ts);
    let n = units.len() as int;
    let (a, e) = (l.drop_last(), g.drop_last());
    lemma_tps_back(h, cfg, run, units, ts, m, n);
    lemma_tps_back(h, cfg, run, units, ls, m, n);
    lemma_run_any(h, cfg, run, units, ts, ls, m, i, c, j, v);
    lemma_told_run(h, cfg, run, units, ts);
    assert(!(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed)) by {
        if run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed {
            assert(stays(run, c, m + 1, p)) by {
                assert forall|k: int| m + 1 <= k <= p implies (#[trigger] run[k]).slots.contains_key(c) by {
                    assert(stays(run, c, m + 1, i));
                }
            }
            lemma_closed_on(h, cfg, run, units, m + 1, p, c);
        }
    }
    lemma_held_why(h, cfg, run, units, ts, ls[j], m, i, c, j, v, a, e);
    if end_of(run, m, c) <= run[i].last_now {
        lemma_held_lasts(h, cfg, run, units, ts, ls[j], m, i, c, v, j, l, g, s);
    } else if exists|k: int| #[trigger] timed_slot(run, units, k, i, c) {
        let k = choose|k: int| #[trigger] timed_slot(run, units, k, i, c);
        lemma_paths_timed(h, cfg, run, units, ts, ls, k, i, c, j, l, g);
    }
}

/// ... of a packet that had us retire none (apart for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_any_else_kept(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, i: int, c: ConnId, v: int, j: int,
    l: Seq<Act>, g: Seq<Act>, s: int)
    requires
        one_clock(h),
        run_told(h, cfg, run, units, ts),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        l.len() > 0 && l.last() is Gone && l.drop_last() == led_of(run, units, i).0.ls[j].acts,
        g == whole_of(run, units, units.len() as int)[j],
        strip(g) == strip(l) && strip(g.drop_last()) == strip(l.drop_last()),
        starts(l.drop_last()) && starts(g.drop_last()),
        took_last(l.drop_last(), v),
        took_last(g.drop_last(), s),
        strip(l.drop_last().take(v)) == strip(g.drop_last().take(s)),
        blank(l.drop_last()[v]) == blank(g.drop_last()[s]),
        led_of(run, units, m).0.ls[j].acts.len() <= v,
        tps_as(led_of(run, units, units.len() as int).0, ts),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        same_life(ts[j], ls[j]),
        0 <= j < ls.len(),
        rtts_told(h, cfg, ls, run, units),
        ends_road(h, cfg, ls, run, units),
        cuts_told(h, cfg, ls, run, units),
        moved_about(h, ts[j]) ==> never_held(run, units, j),
        g.len() > 0,
        j < ts.len(),
        ended_first(h, cfg, run, units, ls[j], m, c, j, l.drop_last()[v]),
        led_of(run, units, m).0.ls[j].acts.len() == v,
        run[m + 1].slots.contains_key(c),
        led_of(run, units, m + 1).0.ls[j].acts.is_prefix_of(l.drop_last()),
        !last_retires(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn),
    ensures
        took_or_retires(h, cfg, ls[j], g.drop_last(), s),
{
    hide(server_ok_run);
    lemma_told_run(h, cfg, run, units, ts);
    let n = units.len() as int;
    let (a, e) = (l.drop_last(), g.drop_last());
    lemma_any_why(h, cfg, run, units, ts, ls[j], m, i, c, j, v, a, e);
    if spent(h, cfg, ls[j], e) && exists|k: PacketKind| #[trigger] count_of(pkts(h, e), k) >= quic::api_spec::numbered::spent_count(k) {
        return;
    }
    if end_of(run, m, c) <= run[i].last_now {
        lemma_any_lasts(h, cfg, run, units, ts, ls[j], m, i, c, v, j, l, g, s);
    } else if exists|k: int| #[trigger] timed_slot(run, units, k, i, c) {
        let k = choose|k: int| #[trigger] timed_slot(run, units, k, i, c);
        lemma_paths_timed(h, cfg, run, units, ts, ls, k, i, c, j, l, g);
    }
}

/// A life whose connection unit `m` ended for the packet.
#[verifier::spinoff_prover]
proof fn lemma_any_else(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, i: int, c: ConnId, v: int, j: int,
    l: Seq<Act>, g: Seq<Act>, s: int)
    requires
        same_life(ts[j], ls[j]),
        l == ts[j].acts && g == ls[j].acts,
        g.len() > 0 && g.last() is Gone,
        one_clock(h),
        run_told(h, cfg, run, units, ts),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        l.len() > 0 && l.last() is Gone && l.drop_last() == led_of(run, units, i).0.ls[j].acts,
        g == whole_of(run, units, units.len() as int)[j],
        strip(g) == strip(l) && strip(g.drop_last()) == strip(l.drop_last()),
        starts(l.drop_last()) && starts(g.drop_last()),
        took_last(l.drop_last(), v),
        took_last(g.drop_last(), s),
        strip(l.drop_last().take(v)) == strip(g.drop_last().take(s)),
        blank(l.drop_last()[v]) == blank(g.drop_last()[s]),
        led_of(run, units, m).0.ls[j].acts.len() <= v,
        tps_as(led_of(run, units, units.len() as int).0, ts),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        same_life(ts[j], ls[j]),
        0 <= j < ls.len(),
        rtts_told(h, cfg, ls, run, units),
        ends_road(h, cfg, ls, run, units),
        cuts_told(h, cfg, ls, run, units),
        moved_about(h, ts[j]) ==> never_held(run, units, j),
        g.len() > 0,
        j < ts.len(),
    ensures
        took_or_retires(h, cfg, ls[j], g.drop_last(), s),
{
    hide(server_ok_run);
    lemma_told_run(h, cfg, run, units, ts);
    let n = units.len() as int;
    let (a, e) = (l.drop_last(), g.drop_last());
    crate::blind_gone::lemma_rest_last(ts[j], ls[j]);
    assert(ends_unit(run, m, i, c));
    lemma_tps_back(h, cfg, run, units, ts, m, n);
    lemma_tps_back(h, cfg, run, units, ls, m, n);
    lemma_run_any(h, cfg, run, units, ts, ls, m, i, c, j, v);
    lemma_told_run(h, cfg, run, units, ts);
    if last_retires(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn) {
        assert(a[v] is Opened && a[v]->Opened_p == e[s]->Opened_p);
    } else {
        lemma_any_else_kept(h, cfg, run, units, ts, ls, m, i, c, v, j, l, g, s);
    }
}

/// ... a packet the run had seen (apart for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_any_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, i: int, c: ConnId, v: int, j: int, l: Seq<Act>,
    g: Seq<Act>, s: int)
    requires
        same_life(ts[j], ls[j]),
        one_clock(h),
        run_told(h, cfg, run, units, ts),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        l.len() > 0 && l.last() is Gone && l.drop_last() == led_of(run, units, i).0.ls[j].acts,
        g == whole_of(run, units, units.len() as int)[j],
        strip(g) == strip(l) && strip(g.drop_last()) == strip(l.drop_last()),
        starts(l.drop_last()) && starts(g.drop_last()),
        took_last(g.drop_last(), s),
        tps_as(led_of(run, units, units.len() as int).0, ts),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ls.len(),
        rtts_told(h, cfg, ls, run, units),
        ends_road(h, cfg, ls, run, units),
        cuts_told(h, cfg, ls, run, units),
        moved_about(h, ts[j]) ==> never_held(run, units, j),
        g.len() > 0,
        j < ts.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        took_last(l.drop_last(), v),
        v < led_of(run, units, m).0.ls[j].acts.len(),
        strip(l.drop_last().take(v)) == strip(g.drop_last().take(s)),
        blank(l.drop_last()[v]) == blank(g.drop_last()[s]),
    ensures
        took_or_retires(h, cfg, ls[j], g.drop_last(), s),
{
    lemma_paths_else(h, cfg, run, units, ts, ls, m, i, c, v, j, l, g);
}

/// One packet, the last.
#[verifier::spinoff_prover]
proof fn lemma_any_one(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, i: int, c: ConnId, j: int, l: Seq<Act>,
    g: Seq<Act>, s: int)
    requires
        same_life(ts[j], ls[j]),
        l == ts[j].acts && g == ls[j].acts,
        g.len() > 0 && g.last() is Gone,
        one_clock(h),
        run_told(h, cfg, run, units, ts),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        l.len() > 0 && l.last() is Gone && l.drop_last() == led_of(run, units, i).0.ls[j].acts,
        g == whole_of(run, units, units.len() as int)[j],
        strip(g) == strip(l) && strip(g.drop_last()) == strip(l.drop_last()),
        starts(l.drop_last()) && starts(g.drop_last()),
        took_last(g.drop_last(), s),
        tps_as(led_of(run, units, units.len() as int).0, ts),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ls.len(),
        rtts_told(h, cfg, ls, run, units),
        ends_road(h, cfg, ls, run, units),
        cuts_told(h, cfg, ls, run, units),
        moved_about(h, ts[j]) ==> never_held(run, units, j),
        g.len() > 0,
        j < ts.len(),
    ensures
        took_or_retires(h, cfg, ls[j], g.drop_last(), s),
{
    hide(server_ok_run);
    lemma_told_run(h, cfg, run, units, ts);
    let (a, e) = (l.drop_last(), g.drop_last());
    let v = lemma_last_blind(a, e, s);
    let m = lemma_ends_unit(h, cfg, run, units, i, c);
    assert(a[0] is Opened || a[0] is Refused) by {
        lemma_led_heard(h, cfg, run, units, i);
        assert(ticks_ok(run[i].hist, led_of(run, units, i).0.ls[j]));
    }
    lemma_last_far(a, v);
    lemma_not_born(h, cfg, run, units, m, i, c, v);
    if v < led_of(run, units, m).0.ls[j].acts.len() {
        lemma_any_view(h, cfg, run, units, ts, ls, m, i, c, v, j, l, g, s);
    } else {
        lemma_any_else(h, cfg, run, units, ts, ls, m, i, c, v, j, l, g, s);
    }
}

/// The packet of `e` that stands where `a` took one in among its first `F` acts is among those of `f`.
proof fn lemma_within(a: Seq<Act>, e: Seq<Act>, f: Seq<Act>, fa: Seq<Act>, v: int, s: int)
    requires
        fa.is_prefix_of(a),
        0 <= v < fa.len(),
        f.is_prefix_of(e),
        strip(f) == strip(fa),
        0 <= s < e.len(),
        a[v] is Opened && e[s] is Opened,
        strip(a.take(v)) == strip(e.take(s)),
    ensures
        s < f.len(),
{
    assert(fa[v] == a[v]);
    let n = crate::strip::lemma_place(f, fa, v);
    assert(fa.take(v) =~= a.take(v));
    assert(e.take(n) =~= f.take(n));
    assert(e[n] == f[n]);
    crate::gone_first::lemma_place_same(e, s, n);
}

/// So it is among the acts of the life after the unit that ended the connection.
#[verifier::spinoff_prover]
proof fn lemma_packet_in(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, m: int, i: int, c: ConnId, j: int, v: int, a: Seq<Act>,
    e: Seq<Act>, f: Seq<Act>, s: int)
    requires
        run_told(h, cfg, run, units, ts),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        a == led_of(run, units, i).0.ls[j].acts,
        0 <= v < a.len() && live_act(a[v]) && a[v] is Opened,
        v < led_of(run, units, m).0.ls[j].acts.len(),
        f == whole_of(run, units, m + 1)[j],
        f.len() <= e.len() && e.take(f.len() as int) == f,
        0 <= s < e.len() && e[s] is Opened,
        strip(a.take(v)) == strip(e.take(s)),
    ensures
        s < f.len(),
{
    hide(server_ok_run);
    lemma_told_run(h, cfg, run, units, ts);
    lemma_first_before(h, cfg, run, units, m, i, c, j, v);
    let fa = led_of(run, units, m + 1).0.ls[j].acts;
    assert(stays(run, c, m + 1, i));
    lemma_who_back(h, cfg, run, units, m + 1, i, c);
    assert(fa.is_prefix_of(a)) by {
        crate::gone_tied::lemma_shut_on(h, cfg, run, units, ts, m + 1, i, c, j);
    }
    assert(strip(f) == strip(fa)) by {
        lemma_wholes_upto(h, cfg, run, units, m + 1, m + 1);
        reveal(wholes);
    }
    lemma_within(a, e, f, fa, v, s);
}

/// `lemma_paths_else` of a close held back: whatever the addresses, nothing having gone out after the packet.
#[verifier::spinoff_prover]
proof fn lemma_held_else(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, m: int, i: int, c: ConnId, v: int,
    j: int, l: Seq<Act>, g: Seq<Act>, s: int)
    requires
        same_life(ts[j], ls[j]),
        l == ts[j].acts && g == ls[j].acts,
        g.len() > 0 && g.last() is Gone,
        one_clock(h),
        run_told(h, cfg, run, units, ts),
        i < units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        l.len() > 0 && l.last() is Gone && l.drop_last() == led_of(run, units, i).0.ls[j].acts,
        g == whole_of(run, units, units.len() as int)[j],
        strip(g) == strip(l) && strip(g.drop_last()) == strip(l.drop_last()),
        starts(l.drop_last()) && starts(g.drop_last()),
        took_last(l.drop_last(), v),
        took_last(g.drop_last(), s),
        strip(l.drop_last().take(v)) == strip(g.drop_last().take(s)),
        v < led_of(run, units, m).0.ls[j].acts.len(),
        tps_as(led_of(run, units, units.len() as int).0, ts),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ls.len(),
        j < ts.len(),
        rtts_told(h, cfg, ls, run, units),
        ends_road(h, cfg, ls, run, units),
        forall|w: int| s < w < g.drop_last().len() ==> !((#[trigger] g.drop_last()[w]) is Sent),
    ensures
        kept_or_why(h, cfg, ls[j], g.drop_last()),
{
    hide(server_ok_run);
    lemma_told_run(h, cfg, run, units, ts);
    let n = units.len() as int;
    let (a, e) = (l.drop_last(), g.drop_last());
    lemma_kept_why(h, cfg, run, units, ts, m, i, c, v, a);
    lemma_why_blind(h, a, e, run[i].hist.len() as int);
    if spent(h, cfg, ts[j], a) && crate::gone_pn::numbers_out(h, a) {
        // its numbers are used up: the clause's own ground
        crate::blind_gone::lemma_rest_last(ts[j], ls[j]);
        crate::gone_pn::lemma_rest_is_spent(h, cfg, ts[j], ls[j], a, e);
        return;
    }
    if end_of(run, m, c) <= run[i].last_now {
        lemma_ender_who(h, cfg, run, units, m, i, c, v, j);
        lemma_tps_back(h, cfg, run, units, ts, m, n);
        lemma_tps_back(h, cfg, run, units, ls, m, n);
        assert(run[m + 1].slots[c].q.h3s.conn.v_pto_spec() != u64::MAX) by {
            crate::master_proof::lemma_clock_low(h, cfg, run, units, i);
        }
        let f = whole_of(run, units, m + 1)[j];
        crate::gone_lift::lemma_drop_side_quiet(h, cfg, run, units, ts, m, i, c, j, l, g);
        lemma_packet_in(h, cfg, run, units, ts, m, i, c, j, v, a, e, f, s);
        assert forall|w: int| f.len() <= w < e.len() implies !((#[trigger] e[w]) is Sent) by {
            assert(s < w);
        }
        lemma_paths_lasts_quiet(h, cfg, run, units, ts, ls, m, i, c, v, j, l, g);
    } else if exists|k: int| #[trigger] timed_slot(run, units, k, i, c) {
        let k = choose|k: int| #[trigger] timed_slot(run, units, k, i, c);
        lemma_paths_timed(h, cfg, run, units, ts, ls, k, i, c, j, l, g);
    }
}

/// `lemma_any_one` of a close held back after the last packet: of a client at any addresses, and whatever the packet asked.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_held_one(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, p: int, i: int, c: ConnId,
    j: int, l: Seq<Act>, g: Seq<Act>, s: int)
    requires
        same_life(ts[j], ls[j]),
        l == ts[j].acts && g == ls[j].acts,
        g.len() > 0 && g.last() is Gone,
        one_clock(h),
        run_told(h, cfg, run, units, ts),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        l.len() > 0 && l.last() is Gone && l.drop_last() == led_of(run, units, i).0.ls[j].acts,
        g == whole_of(run, units, units.len() as int)[j],
        strip(g) == strip(l) && strip(g.drop_last()) == strip(l.drop_last()),
        starts(l.drop_last()) && starts(g.drop_last()),
        took_last(g.drop_last(), s),
        tps_as(led_of(run, units, units.len() as int).0, ts),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ls.len(),
        rtts_told(h, cfg, ls, run, units),
        ends_road(h, cfg, ls, run, units),
        cuts_told(h, cfg, ls, run, units),
        g.len() > 0,
        j < ts.len(),
        0 <= p < i && stays(run, c, p, i),
        run[p].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        forall|w: int| s < w < g.drop_last().len() ==> !((#[trigger] g.drop_last()[w]) is Sent),
    ensures
        took_or_why(h, cfg, ls[j], g.drop_last(), s) || kept_or_why(h, cfg, ls[j], g.drop_last()),
{
    hide(server_ok_run);
    lemma_told_run(h, cfg, run, units, ts);
    let (a, e) = (l.drop_last(), g.drop_last());
    let v = lemma_last_blind(a, e, s);
    let m = lemma_ends_unit(h, cfg, run, units, i, c);
    assert(a[0] is Opened || a[0] is Refused) by {
        lemma_led_heard(h, cfg, run, units, i);
        assert(ticks_ok(run[i].hist, led_of(run, units, i).0.ls[j]));
    }
    lemma_last_far(a, v);
    lemma_not_born(h, cfg, run, units, m, i, c, v);
    assert(m < p) by {
        if p <= m {
            assert(stays(run, c, p, m)) by {
                assert forall|k: int| p <= k <= m implies (#[trigger] run[k]).slots.contains_key(c) by {
                    assert(stays(run, c, p, i));
                }
            }
            lemma_who_back(h, cfg, run, units, p, i, c);
            crate::gone_tied::lemma_shut_on(h, cfg, run, units, ts, p, m, c, j);
        }
    }
    if v < led_of(run, units, m).0.ls[j].acts.len() {
        lemma_held_else(h, cfg, run, units, ts, ls, m, i, c, v, j, l, g, s);
    } else {
        lemma_held_any(h, cfg, run, units, ts, ls, m, p, i, c, v, j, l, g, s);
    }
}

/// `master::gone_took` of a life whatever addresses its client used: `ts` are the lives, `ls` the same whole.
#[verifier::spinoff_prover]
pub proof fn lemma_paths_took(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int)
    requires
        one_clock(h),
        run_told(h, cfg, run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ts),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ts.len() && j < ls.len(),
        same_life(ts[j], ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        rtts_told(h, cfg, ls, run, units),
        ends_road(h, cfg, ls, run, units),
        cuts_told(h, cfg, ls, run, units),
        moved_about(h, ts[j]) ==> never_held(run, units, j),
    ensures
        gone_took(h, cfg, ls[j]),
{
    hide(server_ok_run);
    let n = units.len() as int;
    let (l, z) = (ts[j], ls[j]);
    let g = z.acts.drop_last();
    if z.acts.len() > 0 && z.acts.last() is Gone {
        lemma_told_run(h, cfg, run, units, ts);
        lemma_rest_last(l, z);
        let (i, c) = lemma_gone_unit(h, cfg, run, units, n, j);
        assert(l.acts.drop_last() =~= led_of(run, units, i).0.ls[j].acts);
        assert(l == ts[j] && z == ls[j]);
        assert(strip(z.acts) == strip(l.acts)) by {
            reveal(same_life);
        }
        assert forall|s: int| #[trigger] took_last(g, s) implies took_or_retires(h, cfg, ls[j], g, s) by {
            lemma_any_one(h, cfg, run, units, ts, ls, i, c, j, l.acts, z.acts, s);
        }
    }
}

} // verus!

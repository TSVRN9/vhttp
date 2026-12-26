//! `master::gone_kept` of the server's own lives, with loss recovery's acts: a connection that ended, and not for a packet it took, was kept
//! for three probe timeouts from then on (RFC 9000 §10.2). The unit that ended it gives the period its end (quictls `ended_in`), by a probe
//! timeout that is the acts' (`undisturbed`: the unit heard nothing that would change it); gone.rs's `kept_till` carries that to the drop.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind_gone::{lemma_blind_works, lemma_moved, lemma_rest_else, lemma_rest_last};
use crate::exact::*;
use crate::gone::*;
use crate::gone_told::*;
use crate::gone_waited::*;
use crate::heard::*;
use crate::home::*;
use crate::home_ack::*;
use crate::home_fired::viewed;
use crate::home_rtt::*;
use crate::home_run::*;
use crate::home_unit::*;
use crate::idled::{idled_at, lemma_idled};
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::slept::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::ld_run::clamped;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::route::{ConnId, SpecRoute};
use quictls::api::qs_reset_step;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
use quictls::ends::*;
use quictls::glue::TlsCall;
use quictls::qsg::unheard::*;
use quictls::resets::tail_of;
use quictls::shut::{call_at, lemma_shut, still_call};

verus! {

// =====================================================================================================================
// The unit that ended the connection
// =====================================================================================================================

/// Calls at `now` took the open connection of `p` to that of `q`, which is not: they heard nothing, and the period has its end.
#[verifier::opaque]
pub open spec fn unit_ended(p: SpecQuicServer, q: SpecQuicServer, now: u64, timed: bool) -> bool {
    &&& undisturbed(p.h3s.conn, q.h3s.conn)
    &&& ended_in(p.h3s.conn, q.h3s.conn, now, timed)
}

proof fn lemma_call_ended(p: SpecQuicServer, q: SpecQuicServer, now: u64, t: Option<Seq<u8>>, timed: bool)
    requires
        p.h3s.conn.v_phase_spec() is Open,
        !(q.h3s.conn.v_phase_spec() is Open),
        deaf(p.log, q.log),
        call_at(p, q, now),
        call_over(p.h3s.conn, q.h3s.conn, t, timed),
    ensures
        unit_ended(p, q, now, timed),
{
    lemma_shut(p, q, now);
    lemma_ended_call(p.h3s.conn, q.h3s.conn, now, t, timed);
    lemma_unheard(p, q, now);
    reveal(unit_ended);
}

/// The slot's chain of transmits, `i` of them done.
#[verifier::spinoff_prover]
proof fn lemma_chain_ended(old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, i: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        old.hist.len() <= new.hist.len(),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        0 <= i < chain.len(),
    ensures
        unit_ended(old.slots[c].q, chain[i], now, false),
        chain[i].h3s.conn.rx_log == old.slots[c].q.h3s.conn.rx_log,
        chain[i].log == old.slots[c].q.log,
    decreases i,
{
    let o = old.slots[c].q;
    if i == 0 {
        lemma_undisturbed_refl(o.h3s.conn);
        lemma_ended_refl(o.h3s.conn, now);
        reveal(unit_ended);
    } else {
        lemma_chain_ended(old, c, now, new, chain, paths, i - 1);
        let (p, q) = (chain[i - 1], chain[i]);
        let k = new.hist.len() - old.hist.len();
        if i <= k {
            assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, i - 1));
            let b = new.hist[old.hist.len() + i - 1]->Sent_bytes;
            assert(transmit_step(p, now, q, Some(paths[i - 1]), b));
            lemma_send_ended(o, p, now, q, Some(paths[i - 1]), b);
        } else if !(k > 0 && chain[k + 1] == chain[k]) {
            lemma_send_ended(o, p, now, q, None, Seq::empty());
        }
    }
}

proof fn lemma_send_ended(o: SpecQuicServer, p: SpecQuicServer, now: u64, q: SpecQuicServer, to: Option<PathId>, b: Seq<u8>)
    requires
        o.h3s.conn.v_phase_spec() is Open,
        unit_ended(o, p, now, false),
        transmit_step(p, now, q, to, b),
    ensures
        unit_ended(o, q, now, false),
        q.h3s.conn.rx_log == p.h3s.conn.rx_log,
        q.log == p.log,
{
    lemma_over_transmit(p, now, q, to, b);
    assert(call_at(p, q, now));
    lemma_shut(p, q, now);
    lemma_undisturbed_transmit(p, now, q, to, b);
    reveal(unit_ended);
    lemma_ended_next(o.h3s.conn, p.h3s.conn, q.h3s.conn, now);
    lemma_undisturbed_trans(o.h3s.conn, p.h3s.conn, q.h3s.conn);
}

/// The datagram's unit.
#[verifier::spinoff_prover]
proof fn lemma_datagram_ended(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
        !(route_spec(old.route, d) is Reset) ==> deaf(old.slots[c].q.log, new.slots[c].q.log),
    ensures
        unit_ended(old.slots[c].q, new.slots[c].q, now, false),
        deaf(old.slots[c].q.log, new.slots[c].q.log),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    match route_spec(old.route, d) {
        SpecRoute::Existing(e) => {
            assert(e == c && delivered(old, c, d, from, now, rnd, new));
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(p, d, path, now, rnd, q, ev);
            lemma_over_receive(p, d, path, now, rnd, q, ev);
            assert(call_at(p, q, now));
            lemma_call_ended(p, q, now, tail_of(d), false);
        },
        SpecRoute::Reset(e) => {
            assert(e == c);
            let t = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(p, t, now, q, ev);
            lemma_over_reset(p, t, now, q, ev);
            lemma_log_reset(p, t, now, q, ev);
            assert(call_at(p, q, now));
            lemma_call_ended(p, q, now, Some(t), false);
        },
        _ => {
            assert(new.slots[c] == old.slots[c]);
        },
    }
}

/// The unit whose timer ended it.
#[verifier::spinoff_prover]
proof fn lemma_timer_ended(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        u is Timer,
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        unit_ended(old.slots[c].q, new.slots[c].q, u->Timer_now, times_out(old, u, new, c)),
        new.slots[c].q.log == old.slots[c].q.log,
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let (now, rnd) = (u->Timer_now, u->Timer_rnd);
    let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
        old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger]
        timeout_step(old.slots[e].q, now, rnd.conn, new.slots[e].q, ev) && units_frame(old, new, Some(e));
    assert(e == c);
    lemma_over_timeout(p, now, rnd.conn, q, ev);
    lemma_log_timeout(p, now, rnd.conn, q, ev);
    assert(call_at(p, q, now));
    lemma_call_ended(p, q, now, None, true);
    assert(unit_ended(p, q, now, times_out(old, u, new, c))) by {
        reveal(unit_ended);
        reveal(ended_in);
    }
}

/// A backlog step.
#[verifier::spinoff_prover]
proof fn lemma_pump_ended(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        u is Pump,
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
        deaf(old.slots[c].q.log, new.slots[c].q.log),
    ensures
        unit_ended(old.slots[c].q, new.slots[c].q, u->Pump_now, false),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let (now, rnd) = (u->Pump_now, u->Pump_rnd);
    let (e, ev, prog) = choose|e: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
        old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger]
        pump_step(old.slots[e].q, now, rnd, new.slots[e].q, ev, prog) && units_frame(old, new, Some(e));
    assert(e == c);
    lemma_over_pump(p, now, rnd, q, ev, prog);
    assert(call_at(p, q, now));
    lemma_call_ended(p, q, now, None, false);
}

/// Any unit that heard nothing for the connection it ended.
#[verifier::spinoff_prover]
proof fn lemma_unit_ended(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.hist.len() <= new.hist.len(),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
        hears(old, u, new, c) ==> deaf(old.slots[c].q.log, new.slots[c].q.log),
    ensures
        unit_ended(old.slots[c].q, new.slots[c].q, old.last_now, times_out(old, u, new, c)),
        deaf(old.slots[c].q.log, new.slots[c].q.log),
        !(u is Observe),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    reveal(hears);
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            lemma_datagram_ended(old, d, from, now, rnd, new, c);
        },
        Unit::Timer { now, rnd } => lemma_timer_ended(old, u, new, c),
        Unit::Pump { now, rnd } => {
            lemma_pumped_is(old, u, new);
            lemma_pump_ended(old, u, new, c);
        },
        Unit::Transmit { slot, now } => {
            assert(slot == c);
            let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
            lemma_chain_ended(old, c, now, new, chain, paths, chain.len() - 1);
        },
        Unit::Slot { c: e } => {
            assert(e == c && shell_moved(p, q));
            lemma_log_still(p, q, old.last_now);
            quictls::ends::lemma_over_still(p, q, old.last_now);
            assert(call_at(p, q, old.last_now));
            lemma_call_ended(p, q, old.last_now, None, false);
        },
        Unit::Part { c: e, end, now } => {
            assert(e == c && part_step(p, end, now, q));
            assert(quictls::api::qs_end_step(p, q, now) || still_call(p, q));
            lemma_log_still(p, q, now);
            quictls::ends::lemma_over_still(p, q, now);
            assert(call_at(p, q, now));
            lemma_call_ended(p, q, now, None, false);
        },
        _ => {
            assert(new.slots[c] == old.slots[c]);
        },
    }
}

// =====================================================================================================================
// Its probe timeout
// =====================================================================================================================

/// The probe timeout that such a unit left the connection of slot `n`, which was `s`: three of them are no less than the acts `f` say that a
/// connection is kept.
#[verifier::spinoff_prover]
proof fn lemma_pto_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, s: SpecSlot, n: SpecSlot, now: u64, x: Addr)
    requires
        counts_seen(h, cfg, l, f, s, now, x),
        tps_seen(h, cfg, l, f, s.q),
        quic::api::conn::conn_inv(s.q.h3s.conn),
        quic::api::conn::conn_inv(n.q.h3s.conn),
        s.q.h3s.conn.v_phase_spec() is Open,
        undisturbed(s.q.h3s.conn, n.q.h3s.conn),
        crate::slot_paths::slot_on_paths(n),
        n.addrs.contains_key(0),
    ensures
        n.q.h3s.conn.v_pto_spec() == u64::MAX || 3 * n.q.h3s.conn.v_pto_spec() >= kept_for(h, cfg, l, f, false),
{
    let (a, b) = (s.q.h3s.conn, n.q.h3s.conn);
    let (v, w) = (a.ld.now_state().v, b.ld.now_state().v);
    let c = pto_count(h, cfg, l, f);
    reveal(counts_seen);
    reveal(quic::conn::conn_ld_ok);
    assert(v.rtt[0] == rtt(h, cfg, l, f, x) && quic::api_spec::ld_path::homed(a.ld, 0)) by {
        reveal(home_slot);
        reveal(crate::home::sync);
        reveal(quictls::qsg::went::lone);
    }
    quic::api_spec::ld_path::lemma_homed(a.ld, 0, a.ld.steps.len() as int);
    lemma_undisturbed_count(a, b);
    assert(quic::api_spec::ld_rtt::rtt_like(v, w, 0) && v.pto_count <= w.pto_count) by {
        reveal(quic::api_spec::ld_run::LdRun::grew);
        assert(b.ld.at(a.ld.steps.len() as int) == a.ld.now_state());
        quic::api_spec::ld_rtt::lemma_rtt_like(b.ld, a.ld.steps.len() as int, b.ld.steps.len() as int, 0);
    }
    assert(b.v_peer_mad_spec() == a.v_peer_mad_spec()) by {
        lemma_unfold_v_peer_mad_spec(a);
        lemma_unfold_v_peer_mad_spec(b);
    }
    let mad = b.v_peer_mad_spec();
    assert(mad == their_mad(tls(h, cfg, l, f).1)) by {
        reveal(tps_seen);
    }
    lemma_unfold_v_pto_spec(b);
    let ps = b.paths.paths;
    ps.lemma_wf();
    quic::api_spec::conn_paths::lemma_conn_paths(b);
    assert(ps.has(0)) by {
        assert(n.addrs.dom().contains(0));
    }
    let i = choose|i: int| 0 <= i < ps.ids().len() && ps.ids()[i] == 0;
    let ids = quic::api_spec::evict::slots(ps.ids());
    assert(ids[i] == 0);
    quic::conn::lemma_pto_max_ge(w, ids, mad, i);
    let base = quic::api::recovery::rtt_base(rtt(h, cfg, l, f, x), mad, PacketKind::OneRtt);
    assert(quic::api::recovery::rtt_base(w.rtt[0], mad, PacketKind::OneRtt) == base);
    quic::recovery::lemma_shl_grows(base, v.pto_count as nat, w.pto_count as nat);
    lemma_shl_exact(base, c);
    lemma_three(h, cfg, l, f, x);
    lemma_thrice(base as int, vstd::arithmetic::power2::pow2(c) as int);
}

// =====================================================================================================================
// Its acts
// =====================================================================================================================

/// What HTTP/3 read and answered, and datagrams sent, leave how long a connection is kept, and the time.
#[verifier::spinoff_prover]
proof fn lemma_said_one(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, x: Addr)
    requires
        homebody(h, a, x),
        a.len() > 0,
        a[0] is Opened || a[0] is Refused,
        sent_or_said(y),
    ensures
        homebody(h, a.push(y), x),
        kept_for(h, cfg, l, a.push(y), false) == kept_for(h, cfg, l, a, false),
        time_of(h, a.push(y)) == time_of(h, a),
{
    let b = a.push(y);
    assert(b.drop_last() =~= a);
    lemma_home_push(h, a, y, x);
    lemma_home_path(h, cfg, l, a, x);
    lemma_home_path(h, cfg, l, b, x);
    assert(tls(h, cfg, l, b) == tls(h, cfg, l, a));
    assert(rtt(h, cfg, l, b, x) == rtt(h, cfg, l, a, x));
    assert forall|k: PacketKind| #[trigger] discarded(h, cfg, l, b, k) implies discarded(h, cfg, l, a, k) by {
        if k is Initial {
            let i = choose|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Opened { p, .. } && p.kind is Handshake);
            assert(a[i] == b[i]);
        }
    }
    assert(pto_count(h, cfg, l, b) == pto_count(h, cfg, l, a));
    lemma_three(h, cfg, l, a, x);
    lemma_three(h, cfg, l, b, x);
}

/// `g` says of a connection to `x` what `f` does: how long it is kept, and the time.
#[verifier::opaque]
spec fn said_like(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, g: Seq<Act>, x: Addr) -> bool {
    &&& homebody(h, g, x)
    &&& kept_for(h, cfg, l, g, false) == kept_for(h, cfg, l, f, false)
    &&& time_of(h, g) == time_of(h, f)
}

proof fn lemma_like_next(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, g: Seq<Act>, y: Act, x: Addr)
    requires
        said_like(h, cfg, l, f, g, x),
        g.len() > 0,
        g[0] is Opened || g[0] is Refused,
        sent_or_said(y),
    ensures
        said_like(h, cfg, l, f, g.push(y), x),
{
    hide(kept_for);
    hide(time_of);
    reveal(said_like);
    lemma_said_one(h, cfg, l, g, y, x);
}

/// Such acts after `f`: they are put as they are.
proof fn lemma_said_all(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, xs: Seq<Act>, x: Addr)
    requires
        homebody(h, f, x),
        f.len() > 0,
        f[0] is Opened || f[0] is Refused,
        forall|v: int| 0 <= v < xs.len() ==> sent_or_said(#[trigger] xs[v]),
    ensures
        put_all(f, xs) == f + xs,
        said_like(h, cfg, l, f, f + xs, x),
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(f + xs =~= f);
        reveal(said_like);
    } else {
        let ys = xs.drop_last();
        assert forall|v: int| 0 <= v < ys.len() implies sent_or_said(#[trigger] ys[v]) by {
            assert(ys[v] == xs[v]);
        }
        lemma_said_all(h, cfg, l, f, ys, x);
        let y = xs[xs.len() - 1];
        assert(sent_or_said(y));
        let g = f + ys;
        assert(g[0] == f[0]);
        lemma_like_next(h, cfg, l, f, g, y, x);
        assert(g.push(y) =~= f + xs);
        assert(moved(g, y) == y && !is_rec(y));
    }
}

/// A unit that ended the connection and has no act that takes something in: the connection's log has none either, and all the unit's acts are
/// datagrams sent and what HTTP/3 read and answered.
#[verifier::spinoff_prover]
proof fn lemma_unit_deaf(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        went_on(h, old, u, new, w, w2),
        w.who.contains_key(c) && w2.who.contains_key(c),
        w2.who[c] == w.who[c],
        old.slots.contains_key(c) && new.slots.contains_key(c),
        !(u is Observe),
        ({
            let (a, b) = (w.ls[w.who[c]].acts, w2.ls[w.who[c]].acts);
            forall|v: int| a.len() <= v < b.len() ==> !heard_act(#[trigger] b[v])
        }),
    ensures
        hears(old, u, new, c) ==> deaf(old.slots[c].q.log, new.slots[c].q.log),
        ({
            let (a, b) = (w.ls[w.who[c]].acts, w2.ls[w.who[c]].acts);
            &&& a.is_prefix_of(b)
            &&& forall|v: int| 0 <= v < b.skip(a.len() as int).len() ==> sent_or_said(#[trigger] b.skip(a.len() as int)[v])
        }),
{
    lemma_went_worlds(h, old, u, new, w, w2);
    lemma_went_unit(h, old, u, new, w, w2);
    lemma_went_grows(h, old, u, new, w, w2);
    let j = w.who[c];
    assert(life_grows(w.ls[j], w2.ls[j]));
    let (a, b) = (w.ls[j].acts, w2.ls[j].acts);
    let xs = b.skip(a.len() as int);
    if hears(old, u, new, c) {
        let ss = lemma_more_heard(old, u, new, w, w2, c);
        let at = if u is Datagram { old.hist.len() as int } else { stash_ix(old.hist, w.owner, j, old.slots[c]) };
        let (p, q) = (old.slots[c].q, new.slots[c].q);
        let ys = heard_more(w.ls[j], p.log, q.log, at, draw_ix(old.hist));
        assert forall|v: int| 0 <= v < ys.len() implies !heard_act(#[trigger] ys[v]) by {
            assert(xs == ys + ss);
            assert(v < xs.len() && xs[v] == ys[v]);
            assert(xs.len() == b.len() - a.len());
            assert(b[a.len() + v] == xs[v]);
        }
        lemma_log_deaf(q.log, p.log.len() as int, q.log.len() as int, at, draw_ix(old.hist), a.len());
        assert(xs =~= ss);
    } else {
        lemma_more_quiet(old, u, new, w, w2, c);
    }
}

proof fn lemma_log_deaf(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    requires
        0 <= n && k <= log.len(),
        forall|v: int| 0 <= v < log_acts(log, n, k, at, r, m).len() ==> !heard_act(#[trigger] log_acts(log, n, k, at, r, m)[v]),
    ensures
        log_acts(log, n, k, at, r, m).len() == 0,
        forall|i: int| n <= i < k ==> !((#[trigger] log[i]) is Fed) && !(log[i] is Got),
    decreases k,
{
    if !(k <= n || k <= 0) {
        let (xs, ys) = (log_acts(log, n, k - 1, at, r, m), log_acts(log, n, k, at, r, m));
        if kept(log[k - 1]) {
            assert(heard_act(ys[ys.len() - 1]));
            assert(false);
        }
        assert(ys == xs);
        lemma_log_deaf(log, n, k - 1, at, r, m);
    }
}

} // verus!

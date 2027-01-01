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
use crate::h3_told::is_said;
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
#[cfg(verus_keep_ghost)]
use crate::ending_heard::{cuts_here, lemma_cuts_shape};
#[cfg(verus_keep_ghost)]
use crate::home_full::{goes_on, puts_all, steps_all};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_by, LdAct, LdCause, LdStep};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::{ld_frame, ld_frames, ld_idle, no_frames};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_heard::{did_one, ld_ack};
#[cfg(verus_keep_ghost)]
use quic::api::recovery::AckTp;
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::of_kind;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::ack_tp_in;
#[cfg(verus_keep_ghost)]
use crate::heard_step::{heard_ok, slot_told};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_after::lemma_idle_grew;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::{cut_at, entry_ran, log_ran, none_got};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::calm;
#[cfg(verus_keep_ghost)]
use crate::judged_run::{ends_here, lemma_ends_shape, lemma_polls_woven, lemma_put_shape, lemma_unit_at, poll_added};
#[cfg(verus_keep_ghost)]
use crate::woven::end_ld;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::LdRun;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fits::polls_on;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
use quic::api_spec::conn_view::SpecConn;
use quic::api::recovery::rtt_base;
use quic::api_spec::conn_vocab::unfold::*;
use quic::api_spec::ld_run::clamped;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::route::{ConnId, SpecRoute};
use quictls::api::qs_reset_step;
use quictls::api_spec::qs_held::log_ext;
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
    &&& log_ext(p.log, q.log)
    &&& undisturbed(p.h3s.conn, q.h3s.conn)
    &&& q == p || quictls::api_spec::qs_gone::timer_told(p) && quic::conn::conn_ld_ok(p.h3s.conn) && quic::conn::conn_ld_ok(q.h3s.conn)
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
    quictls::why_known::lemma_call_ext(p, q);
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
        reveal(log_ext);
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
    crate::units_g::qsg_needs::lemma_qsg_paths(p, q, if to is Some { to->Some_0 } else { 0 });
    crate::gone::lemma_held_same(p, q);
    assert forall|r: PathId| #[trigger] p.h3s.conn.paths.paths.has(r) implies q.h3s.conn.paths.paths.has(r) by {
        assert(crate::gone::paths_held(p.h3s.conn, q.h3s.conn));
    }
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
        !(shell_route(old, d, from) is Reset) ==> deaf(old.slots[c].q.log, new.slots[c].q.log),
    ensures
        unit_ended(old.slots[c].q, new.slots[c].q, now, false),
        deaf(old.slots[c].q.log, new.slots[c].q.log),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    match shell_route(old, d, from) {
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
pub(crate) proof fn lemma_unit_ended(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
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
        Unit::Told { c: e, d, from, now } => {
            assert(e == c);
            let t = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(p, t, now, q, ev);
            lemma_over_reset(p, t, now, q, ev);
            lemma_log_reset(p, t, now, q, ev);
            assert(call_at(p, q, now));
            lemma_call_ended(p, q, now, Some(t), false);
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

/// The PTO of a slot whose path is the one, over the parts of it.
pub proof fn lemma_pto_tail(n: SpecSlot)
    requires
        quic::conn::conn_ld_ok(n.q.h3s.conn),
        crate::slot_paths::slot_on_paths(n),
        n.addrs.contains_key(0),
    ensures
        ({
            let b = n.q.h3s.conn;
            b.v_pto_spec() >= rtt_base(b.ld.now_state().v.rtt[0], b.v_peer_mad_spec(), PacketKind::OneRtt)
        }),
{
    let b = n.q.h3s.conn;
    let (w, mad) = (b.ld.now_state().v, b.v_peer_mad_spec());
    reveal(quic::conn::conn_ld_ok);
    lemma_unfold_v_pto_spec(b);
    let ps = b.paths.paths;
    quic::api_spec::conn_paths::lemma_conn_paths(b);
    assert(ps.has(0)) by {
        assert(n.addrs.dom().contains(0));
    }
    let i = choose|i: int| 0 <= i < ps.ids().len() && ps.ids()[i] == 0;
    let ids = quic::api_spec::evict::slots(ps.ids());
    assert(ids[i] == 0);
    quic::conn::lemma_pto_max_ge(w, ids, mad, i);
}

/// The probe timeout that such a unit left the connection of slot `n`, which was `s`: three of them are no less than the acts `f` say that a
/// connection is kept.
#[verifier::spinoff_prover]
proof fn lemma_pto_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, s: SpecSlot, n: SpecSlot, now: u64, x: Addr)
    requires
        counts_seen(h, cfg, l, f, s, now, x),
        quictls::api_spec::qs_gone::timer_told(s.q),
        quic::conn::conn_ld_ok(s.q.h3s.conn) && quic::conn::conn_ld_ok(n.q.h3s.conn),
        s.q.h3s.conn.v_phase_spec() is Open,
        undisturbed(s.q.h3s.conn, n.q.h3s.conn),
        crate::slot_paths::slot_on_paths(n),
        n.addrs.contains_key(0),
    ensures
        n.q.h3s.conn.v_pto_spec() == u64::MAX || 3 * n.q.h3s.conn.v_pto_spec() >= kept_for(h, cfg, l, f, false),
{
    let (a, b) = (s.q.h3s.conn, n.q.h3s.conn);
    let (v, w) = (a.ld.now_state().v, b.ld.now_state().v);
    reveal(counts_seen);
    reveal(quic::conn::conn_ld_ok);
    assert(v.rtt[0] == rtt(h, cfg, l, f, x) && quic::api_spec::ld_path::homed(a.ld, 0)) by {
        reveal(home_slot);
        reveal(crate::home::sync);
        reveal(quictls::qsg::went::lone);
    }
    quic::api_spec::ld_path::lemma_homed(a.ld, 0, a.ld.steps.len() as int);
    lemma_undisturbed_count(a, b);
    assert(quic::api_spec::ld_rtt::rtt_like(v, w, 0)) by {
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
        reveal(quictls::api_spec::qs_gone::timer_told);
    }
    lemma_pto_tail(n);
    assert(rtt_base(w.rtt[0], mad, PacketKind::OneRtt) == rtt_base(rtt(h, cfg, l, f, x), mad, PacketKind::OneRtt));
    lemma_three(h, cfg, l, f, x);
}

// =====================================================================================================================
// Its acts
// =====================================================================================================================

/// A datagram sent, what HTTP/3 read or answered, or a packet from `x` that was refused.
pub open spec fn mild(h: Seq<Ev>, y: Act, x: Addr) -> bool {
    sent_or_said(y) || (y matches Act::Refused { at, .. } && ev_peer(h[at]) == x)
}

/// Such an act, wherever the packet came from.
pub open spec fn slight(y: Act) -> bool {
    sent_or_said(y) || y is Refused
}

/// What HTTP/3 read and answered, a packet refused, and datagrams sent, leave how long a connection is kept, and the time.
#[verifier::spinoff_prover]
proof fn lemma_said_one(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, x: Addr)
    requires
        homebody(h, a, x),
        a.len() > 0,
        a[0] is Opened || a[0] is Refused,
        mild(h, y, x),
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
pub(crate) open spec fn said_like(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, g: Seq<Act>, x: Addr) -> bool {
    &&& homebody(h, g, x)
    &&& kept_for(h, cfg, l, g, false) == kept_for(h, cfg, l, f, false)
    &&& time_of(h, g) == time_of(h, f)
}

proof fn lemma_like_next(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, g: Seq<Act>, y: Act, x: Addr)
    requires
        said_like(h, cfg, l, f, g, x),
        g.len() > 0,
        g[0] is Opened || g[0] is Refused,
        mild(h, y, x),
    ensures
        said_like(h, cfg, l, f, g.push(y), x),
{
    reveal(said_like);
    lemma_said_one(h, cfg, l, g, y, x);
}

/// What recovery's polls add leaves them too: persistent congestion moves the smallest round trip alone (RFC 9002 §5.2).
#[verifier::spinoff_prover]
proof fn lemma_said_rec(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, a: Seq<Act>, y: Act, x: Addr)
    requires
        said_like(h, cfg, l, f, a, x),
        a.len() > 0,
        a[0] is Opened || a[0] is Refused,
        poll_added(y),
    ensures
        said_like(h, cfg, l, f, a.push(y), x),
{
    reveal(said_like);
    let b = a.push(y);
    assert(b.drop_last() =~= a && b.last() == y);
    assert(home_act(h, y, x));
    lemma_home_push(h, a, y, x);
    lemma_home_path(h, cfg, l, a, x);
    lemma_home_path(h, cfg, l, b, x);
    assert(tls(h, cfg, l, b) == tls(h, cfg, l, a));
    let (r, s) = (rtt(h, cfg, l, b, x), rtt(h, cfg, l, a, x));
    assert(r.smoothed == s.smoothed && r.var == s.var);
    let mad = their_mad(tls(h, cfg, l, a).1);
    assert(rtt_base(r, mad, PacketKind::OneRtt) == rtt_base(s, mad, PacketKind::OneRtt));
    assert(three_ptos(h, cfg, l, b) == three_ptos(h, cfg, l, a));
    assert(time_of(h, b) == time_of(h, a));
}

/// ... and so do recovery's acts among them.
proof fn lemma_said_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, g: Seq<Act>, x: Addr)
    requires
        homebody(h, f, x),
        f.len() > 0,
        f[0] is Opened || f[0] is Refused,
        goes_on(f, g, |y: Act| mild(h, y, x) || poll_added(y)),
    ensures
        said_like(h, cfg, l, f, g, x),
    decreases g.len(),
{
    let q = |y: Act| mild(h, y, x) || poll_added(y);
    reveal(goes_on);
    if g.len() == f.len() {
        assert(g =~= f);
        reveal(said_like);
    } else {
        let z = g.drop_last();
        assert(goes_on(f, z, q)) by {
            assert(z.take(f.len() as int) =~= g.take(f.len() as int));
            assert forall|i: int| f.len() <= i < z.len() implies q(#[trigger] z[i]) by {
                assert(z[i] == g[i]);
            }
        }
        lemma_said_on(h, cfg, l, f, z, x);
        assert(q(g[g.len() - 1]));
        assert(z[0] == f[0]) by {
            assert(g.take(f.len() as int)[0] == g[0]);
        }
        if mild(h, g.last(), x) {
            lemma_like_next(h, cfg, l, f, z, g.last(), x);
        } else {
            lemma_said_rec(h, cfg, l, f, z, g.last(), x);
        }
        assert(z.push(g.last()) =~= g);
    }
}

/// Such acts after `f`.
proof fn lemma_said_all(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, xs: Seq<Act>, x: Addr)
    requires
        homebody(h, f, x),
        f.len() > 0,
        f[0] is Opened || f[0] is Refused,
        forall|v: int| 0 <= v < xs.len() ==> mild(h, #[trigger] xs[v], x) && !is_rec(xs[v]),
    ensures
        put_all(f, xs).len() == f.len() + xs.len(),
        put_all(f, xs)[0] == f[0],
        said_like(h, cfg, l, f, put_all(f, xs), x),
    decreases xs.len(),
{
    if xs.len() == 0 {
        reveal(said_like);
    } else {
        let ys = xs.drop_last();
        assert forall|v: int| 0 <= v < ys.len() implies mild(h, #[trigger] ys[v], x) && !is_rec(ys[v]) by {
            assert(ys[v] == xs[v]);
        }
        lemma_said_all(h, cfg, l, f, ys, x);
        let y = xs[xs.len() - 1];
        assert(mild(h, y, x) && !is_rec(y));
        let g = put_all(f, ys);
        assert(mild(h, moved(g, y), x));
        lemma_like_next(h, cfg, l, f, g, moved(g, y), x);
    }
}

/// The acts that the unit gave life `j` of slot `c`: of what the slot heard, and what HTTP/3 read and answered or was sent.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_parts(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, j: int) -> (r: (Seq<Act>, Seq<Act>))
    requires
        went_on(h, old, u, new, w, w2),
        w.who.contains_key(c) && w2.who.contains_key(c),
        w2.who[c] == w.who[c] && w.who[c] == j,
        old.slots.contains_key(c) && new.slots.contains_key(c),
    ensures
        w.ls[j].acts.is_prefix_of(w2.ls[j].acts),
        w2.ls[j].acts.skip(w.ls[j].acts.len() as int) == r.0 + r.1,
        !(u is Observe) ==> forall|v: int| 0 <= v < r.1.len() ==> sent_or_said(#[trigger] r.1[v]),
        hears(old, u, new, c) ==> r.0 == log_acts(new.slots[c].q.log, old.slots[c].q.log.len() as int, new.slots[c].q.log.len() as int, heard_at(old, u, w, c),
            draw_ix(old.hist), w.ls[j].acts.len()),
        hears(old, u, new, c) ==> forall|v: int| 0 <= v < r.1.len() ==> is_said(#[trigger] r.1[v]),
        !hears(old, u, new, c) ==> r.0.len() == 0,
{
    lemma_went_worlds(h, old, u, new, w, w2);
    lemma_went_unit(h, old, u, new, w, w2);
    lemma_went_grows(h, old, u, new, w, w2);
    assert(life_grows(w.ls[j], w2.ls[j]));
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    if hears(old, u, new, c) {
        let ss = lemma_more_heard(old, u, new, w, w2, c);
        assert forall|v: int| 0 <= v < ss.len() implies sent_or_said(#[trigger] ss[v]) by {
            assert(is_said(ss[v]));
        }
        (heard_more(w.ls[j], old.slots[c].q.log, new.slots[c].q.log, heard_at(old, u, w, c), draw_ix(old.hist)), ss)
    } else {
        if !(u is Observe) {
            lemma_more_quiet(old, u, new, w, w2, c);
        }
        assert(Seq::<Act>::empty() + xs =~= xs);
        (Seq::empty(), xs)
    }
}

/// Where the datagram came in that slot `c` takes in unit `u`.
pub open spec fn heard_at(old: SpecServer, u: Unit, w: World, c: ConnId) -> int {
    if u is Datagram { old.hist.len() as int } else { stash_ix(old.hist, w.owner, w.who[c], old.slots[c]) }
}

/// A unit that ended the connection and has no act that takes something in: the connection's log has none either, and all the unit's acts are
/// datagrams sent, packets refused, and what HTTP/3 read and answered.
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
            &&& forall|v: int| 0 <= v < b.skip(a.len() as int).len() ==> slight(#[trigger] b.skip(a.len() as int)[v])
        }),
{
    let j = w.who[c];
    let (ys, ss) = lemma_unit_parts(h, old, u, new, w, w2, c, j);
    let (a, b) = (w.ls[j].acts, w2.ls[j].acts);
    let xs = b.skip(a.len() as int);
    assert forall|v: int| 0 <= v < ys.len() implies !heard_act(#[trigger] ys[v]) by {
        assert(xs =~= ys + ss && v < xs.len());
        assert(xs[v] == ys[v] && b[a.len() + v] == xs[v]);
    }
    if hears(old, u, new, c) {
        lemma_log_deaf(new.slots[c].q.log, old.slots[c].q.log.len() as int, new.slots[c].q.log.len() as int, heard_at(old, u, w, c), draw_ix(old.hist), a.len());
    }
    assert forall|v: int| 0 <= v < xs.len() implies slight(#[trigger] xs[v]) by {
        if v < ys.len() {
            assert(xs[v] == ys[v]);
        } else {
            assert(xs[v] == ss[v - ys.len()]);
        }
    }
}

pub proof fn lemma_log_deaf(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    requires
        0 <= n && k <= log.len(),
        forall|v: int| 0 <= v < log_acts(log, n, k, at, r, m).len() ==> !heard_act(#[trigger] log_acts(log, n, k, at, r, m)[v]),
    ensures
        forall|v: int| 0 <= v < log_acts(log, n, k, at, r, m).len() ==> (#[trigger] log_acts(log, n, k, at, r, m)[v]) is Refused,
        forall|i: int| n <= i < k ==> !((#[trigger] log[i]) is Fed) && !(log[i] is Got),
    decreases k,
{
    if !(k <= n || k <= 0) {
        let (xs, ys) = (log_acts(log, n, k - 1, at, r, m), log_acts(log, n, k, at, r, m));
        if kept(log[k - 1]) {
            assert(!heard_act(ys[ys.len() - 1]));
            assert forall|v: int| 0 <= v < xs.len() implies !heard_act(#[trigger] xs[v]) by {
                assert(ys[v] == xs[v]);
            }
        }
        lemma_log_deaf(log, n, k - 1, at, r, m);
    }
}

// =====================================================================================================================
// The unit that ended it, found from the one that dropped its state
// =====================================================================================================================

/// Slot `c` was not open from view `m + 1` on, up to view `i`: unit `m` ended its connection, or made it so.
pub open spec fn ends_unit(run: Seq<SpecServer>, m: int, i: int, c: ConnId) -> bool {
    &&& 0 <= m < i && stays(run, c, m + 1, i)
    &&& !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open)
    &&& run[m].slots.contains_key(c) ==> run[m].slots[c].q.h3s.conn.v_phase_spec() is Open
}

pub proof fn lemma_ends_unit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId) -> (m: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= units.len(),
        run[i].slots.contains_key(c),
        !(run[i].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        ends_unit(run, m, i, c),
    decreases i,
{
    if i == 0 {
        lemma_led_heard(h, cfg, run, units, 0);
        assert(led_of(run, units, 0).0.who.dom().contains(c));
        assert(led_of(run, units, 0).0.ls.len() == 0);
        0
    } else if run[i - 1].slots.contains_key(c) && !(run[i - 1].slots[c].q.h3s.conn.v_phase_spec() is Open) {
        lemma_ends_unit(h, cfg, run, units, i - 1, c)
    } else {
        assert(stays(run, c, i, i));
        i - 1
    }
}

/// Act `v` of `a` is the last thing an open connection did, and nothing was heard after it. It sent a datagram, or is one of the first `n`: a
/// unit that begins after them, and does nothing an open connection does later, heard nothing.
pub open spec fn last_word(a: Seq<Act>, v: int, n: nat) -> bool {
    &&& 0 <= v < a.len() && live_act(a[v]) && !works_on(a, v + 1)
    &&& a[v] is Sent || v < n
    &&& forall|i: int| v < i < a.len() ==> !heard_act(#[trigger] a[i])
}

/// The acts `b` go on from `a` in a unit; the last act that sent anything is among them, and nothing was heard after it: nothing was heard in
/// the unit.
#[verifier::spinoff_prover]
proof fn lemma_none_heard(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, s: int)
    requires
        went_on(h, old, u, new, w, w2),
        w.who.contains_key(c) && w2.who.contains_key(c),
        w2.who[c] == w.who[c],
        old.slots.contains_key(c) && new.slots.contains_key(c),
        !(u is Observe),
        ({
            let b = w2.ls[w.who[c]].acts;
            &&& 0 <= s < b.len() && (b[s] is Sent || s < w.ls[w.who[c]].acts.len())
            &&& forall|v: int| s < v < b.len() ==> !heard_act(#[trigger] b[v])
        }),
    ensures
        ({
            let (a, b) = (w.ls[w.who[c]].acts, w2.ls[w.who[c]].acts);
            forall|v: int| a.len() <= v < b.len() ==> !heard_act(#[trigger] b[v])
        }),
{
    let j = w.who[c];
    let (ys, ss) = lemma_unit_parts(h, old, u, new, w, w2, c, j);
    let (a, b) = (w.ls[j].acts, w2.ls[j].acts);
    let n = s - a.len();
    assert(a.len() <= b.len() && (ys + ss).len() == b.len() - a.len());
    assert forall|v: int| a.len() <= v < b.len() implies #[trigger] b[v] == (ys + ss)[v - a.len()] by {
        assert(b.skip(a.len() as int)[v - a.len()] == b[v]);
    }
    if n >= 0 {
        if hears(old, u, new, c) {
            lemma_log_unsent(new.slots[c].q.log, old.slots[c].q.log.len() as int, new.slots[c].q.log.len() as int, heard_at(old, u, w, c), draw_ix(old.hist),
                a.len());
            if n < ys.len() {
                assert(!(ys[n] is Sent));
            } else {
                assert(is_said(ss[n - ys.len()]));
            }
        }
        assert forall|v: int| a.len() <= v < b.len() implies !heard_act(#[trigger] b[v]) by {
            assert(sent_or_said(ss[v - a.len()]));
        }
    }
}

pub proof fn lemma_log_unsent(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    ensures
        forall|v: int| 0 <= v < log_acts(log, n, k, at, r, m).len() ==> !((#[trigger] log_acts(log, n, k, at, r, m)[v]) is Sent),
    decreases k,
{
    if !(k <= n || k <= 0) {
        lemma_log_unsent(log, n, k - 1, at, r, m);
    }
}

/// `spoke_last` is of the acts without recovery's too.
pub proof fn lemma_spoke_blind(a: Seq<Act>, g: Seq<Act>, s: int) -> (v: int)
    requires
        strip(a) == strip(g),
        spoke_last(g, s),
    ensures
        spoke_last(a, v),
{
    let v = lemma_place(a, g, s);
    assert(live_act(a[v]) && a[v] is Sent);
    assert forall|t: int| v < t < a.len() implies !live_act(#[trigger] a[t]) && !heard_act(a[t]) by {
        if live_act(a[t]) || heard_act(a[t]) {
            let n = lemma_place(g, a, t);
            assert(live_act(g[n]) || heard_act(g[n]));
            lemma_place_order(g, a, v, t, s, n);
            assert(s < n);
            assert(works_on(g, s + 1) || heard_act(g[n]));
        }
    }
    v
}

/// A slot that unit `m` made, its connection not open, and its life: what the first datagram brought, and what HTTP/3 made of it. The act `v`
/// that it has at view `i` is one of these.
#[verifier::spinoff_prover]
pub proof fn lemma_born_shut(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, v: int) -> (ss: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        i <= units.len(),
        ends_unit(run, m, i, c),
        !run[m].slots.contains_key(c),
        ({
            let a = led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts;
            0 <= v < a.len() && live_act(a[v])
        }),
    ensures
        ({
            let a = led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts;
            let log = run[m + 1].slots[c].q.log;
            let b = log_acts(log, 1, log.len() as int, run[m].hist.len() as int, draw_ix(run[m].hist), 0) + ss;
            v < b.len() && b.is_prefix_of(a)
        }),
        forall|t: int| 0 <= t < ss.len() ==> is_said(#[trigger] ss[t]),
{
    hide(server_ok_run);
    lemma_who_back(h, cfg, run, units, m + 1, i, c);
    let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    let j = w1.who[c];
    lemma_went_on(h, cfg, run, units, m);
    lemma_went_unit(h, run[m], units[m], run[m + 1], w, w1);
    lemma_went_worlds(h, run[m], units[m], run[m + 1], w, w1);
    lemma_shut_alone(run[m + 1], w1, c);
    lemma_quiet_since(h, cfg, run, units, m + 1, i, j);
    let ss = lemma_born_acts(run[m], units[m], run[m + 1], w, w1, c);
    let (b, a) = (w1.ls[j].acts, led_of(run, units, i).0.ls[j].acts);
    assert(v < b.len() && b.is_prefix_of(a)) by {
        reveal(quiet_since);
        assert(live_act(a[v]));
    }
    ss
}

/// None of those is a datagram sent.
pub(crate) proof fn lemma_mute_first(log: Seq<TlsCall>, at: int, r: int, ss: Seq<Act>, a: Seq<Act>, v: int)
    requires
        (log_acts(log, 1, log.len() as int, at, r, 0) + ss).is_prefix_of(a),
        0 <= v < (log_acts(log, 1, log.len() as int, at, r, 0) + ss).len(),
        forall|t: int| 0 <= t < ss.len() ==> is_said(#[trigger] ss[t]),
    ensures
        !(a[v] is Sent),
{
    let ys = log_acts(log, 1, log.len() as int, at, r, 0);
    lemma_log_unsent(log, 1, log.len() as int, at, r, 0);
    assert((ys + ss)[v] == a[v]);
    if v < ys.len() {
        assert(!(ys[v] is Sent));
    } else {
        assert(is_said(ss[v - ys.len()]));
    }
}

/// A life whose slot was born with its connection closed sent nothing that an open one does.
pub proof fn lemma_born_mute(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        i <= units.len(),
        ends_unit(run, m, i, c),
        !run[m].slots.contains_key(c),
        spoke_last(led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts, v),
    ensures
        false,
{
    let a = led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts;
    let ss = lemma_born_shut(h, cfg, run, units, m, i, c, v);
    lemma_mute_first(run[m + 1].slots[c].q.log, run[m].hist.len() as int, draw_ix(run[m].hist), ss, a, v);
}

/// The unit `m` that ended the connection of slot `c`, and the life it is of, whose acts at view `i` are `a`: act `v`, an open connection's, was
/// done by then.
#[verifier::spinoff_prover]
pub proof fn lemma_ender_begins(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        i <= units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        ({
            let a = led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts;
            0 <= v < a.len() && live_act(a[v])
        }),
    ensures
        run[m + 1].slots.contains_key(c),
        ender_life(h, run, units, m, i, c, led_of(run, units, i).0.who[c], v),
{
    hide(server_ok_run);
    assert(stays(run, c, m, i));
    lemma_who_back(h, cfg, run, units, m, i, c);
    lemma_who_back(h, cfg, run, units, m + 1, i, c);
    let w1 = led_of(run, units, m + 1).0;
    let j = w1.who[c];
    lemma_went_on(h, cfg, run, units, m);
    lemma_went_unit(h, run[m], units[m], run[m + 1], led_of(run, units, m).0, w1);
    lemma_went_worlds(h, run[m], units[m], run[m + 1], led_of(run, units, m).0, w1);
    lemma_shut_alone(run[m + 1], w1, c);
    lemma_quiet_since(h, cfg, run, units, m + 1, i, j);
    let (b, a) = (w1.ls[j].acts, led_of(run, units, i).0.ls[j].acts);
    assert(v < b.len() && b.is_prefix_of(a)) by {
        reveal(quiet_since);
        assert(live_act(a[v]));
    }
    reveal(ender_life);
}

/// Slot `c` holds life `j` before and after unit `m`, and act `v` at view `i` is one of those after it.
#[verifier::opaque]
pub open spec fn ender_life(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, j: int, v: int) -> bool {
    let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    &&& w.who.contains_key(c) && w.who[c] == j && w1.who.contains_key(c) && w1.who[c] == j
    &&& 0 <= j < w.ls.len()
    &&& went_on(h, run[m], units[m], run[m + 1], w, w1)
    &&& v < w1.ls[j].acts.len() && w1.ls[j].acts.is_prefix_of(led_of(run, units, i).0.ls[j].acts)
}

/// What the unit from `old` to `new` did, that ended the connection of slot `c` and heard nothing after act `v`, one of before it or a datagram
/// sent: `lemma_ender`.
#[verifier::spinoff_prover]
proof fn lemma_ender_unit(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w1: World, c: ConnId, v: int)
    requires
        went_on(h, old, u, new, w, w1),
        w.who.contains_key(c) && w1.who.contains_key(c),
        w1.who[c] == w.who[c],
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
        last_word(w1.ls[w.who[c]].acts, v, w.ls[w.who[c]].acts.len()),
    ensures
        ({
            let (a, b) = (w.ls[w.who[c]].acts, w1.ls[w.who[c]].acts);
            &&& unit_ended(old.slots[c].q, new.slots[c].q, old.last_now, times_out(old, u, new, c))
            &&& deaf(old.slots[c].q.log, new.slots[c].q.log)
            &&& !(u is Observe)
            &&& a.is_prefix_of(b)
            &&& forall|t: int| 0 <= t < b.skip(a.len() as int).len() ==> slight(#[trigger] b.skip(a.len() as int)[t])
        }),
{
    lemma_went_unit(h, old, u, new, w, w1);
    assert(old.hist.len() <= new.hist.len() && unit_turn(old, u)) by {
        reveal(went_on);
        reveal(crate::judged_run::unit_at);
    }
    assert(!(u is Observe));
    lemma_none_heard(h, old, u, new, w, w1, c, v);
    lemma_unit_deaf(h, old, u, new, w, w1, c);
    lemma_unit_ended(old, u, new, c);
}

/// The first acts have the last word too, if it is one of them.
proof fn lemma_word_first(b: Seq<Act>, a: Seq<Act>, v: int, n: nat)
    requires
        b.is_prefix_of(a),
        v < b.len(),
        last_word(a, v, n),
    ensures
        last_word(b, v, n),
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
}

/// The unit `m` that ended the connection, whose life's acts `a` at view `i` are these: it heard nothing, and the acts of the unit are such as
/// leave how long it is kept.
pub proof fn lemma_ender(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        i <= units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        last_word(led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts, v, led_of(run, units, m).0.ls[led_of(run, units, i).0.who[c]].acts.len()),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
            let (a, b) = (w.ls[j].acts, w1.ls[j].acts);
            &&& w.who.contains_key(c) && w.who[c] == j && w1.who.contains_key(c) && w1.who[c] == j
            &&& 0 <= j < w.ls.len()
            &&& unit_ended(run[m].slots[c].q, run[m + 1].slots[c].q, run[m].last_now, times_out(run[m], units[m], run[m + 1], c))
            &&& deaf(run[m].slots[c].q.log, run[m + 1].slots[c].q.log)
            &&& !(units[m] is Observe)
            &&& a.is_prefix_of(b)
            &&& forall|t: int| 0 <= t < b.skip(a.len() as int).len() ==> slight(#[trigger] b.skip(a.len() as int)[t])
        }),
{
    let j = led_of(run, units, i).0.who[c];
    let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    lemma_ender_begins(h, cfg, run, units, m, i, c, v);
    reveal(ender_life);
    lemma_word_first(w1.ls[j].acts, led_of(run, units, i).0.ls[j].acts, v, w.ls[j].acts.len());
    lemma_ender_unit(h, run[m], units[m], run[m + 1], w, w1, c, v);
}

// =====================================================================================================================
// From that unit to the drop
// =====================================================================================================================

/// How long the connection of slot `c`, that unit `m` ended, is kept: three times its PTO from then on.
pub open spec fn end_of(run: Seq<SpecServer>, m: int, c: ConnId) -> int {
    run[m].last_now + 3 * run[m + 1].slots[c].q.h3s.conn.v_pto_spec()
}

/// `since`, and what holds from the end of the connection on: it is kept until `t`, and sends no more than `n` datagrams.
pub open spec fn since_to(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, t: Option<int>, n: Option<nat>) -> Else {
    Else { till: t, mute: n, ..since(run, units, k, c) }
}

proof fn lemma_rx_told(h: Seq<Ev>, s: SpecServer, l: Life, q: SpecQuicServer)
    requires
        crate::client_reset::life_like(h, s, l, q),
    ensures
        q.h3s.conn.rx_log.len() == quictls::api_spec::qs_acts::got_pkts(q.log).len(),
{
    reveal(crate::client_reset::life_like);
    reveal(quictls::api_spec::qs_link::pkts_told);
}

/// The packets that a slot's connection took are those its log says.
pub proof fn lemma_rx_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        run[k].slots[c].q.h3s.conn.rx_log.len() == quictls::api_spec::qs_acts::got_pkts(run[k].slots[c].q.log).len(),
{
    crate::client_reset::lemma_view_told(h, cfg, run, units, k, c);
    lemma_rx_told(h, run[k], led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]], run[k].slots[c].q);
}

/// `x`, for a connection that drains since it was open.
pub open spec fn drained(x: Else) -> Else {
    Else { drains: true, ..x }
}

/// At the view after that unit.
#[verifier::spinoff_prover]
pub proof fn lemma_kept_first(run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        0 <= m < units.len(),
        unit_ok(run[m], units[m], run[m + 1]),
        !(units[m] is Observe),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        over_ok(run, units, m, c),
        over_ok(run, units, m + 1, c),
        ended_in(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn, run[m].last_now, times_out(run[m], units[m], run[m + 1], c)),
        !(quictls::resets::last_retires(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn) && quic::conn::conn_two_paths(run[m + 1].slots[c].q.h3s.conn)),
        // not one its numbers closed at once (`gone_pn::lemma_dry_ender`): that one is kept for nothing
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed ==> times_out(run[m], units[m], run[m + 1], c),
    ensures
        state_told(run[m + 1].hist, run[m + 1].last_now, since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None), run[m + 1].slots[c].q.h3s.conn),
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Draining ==> state_told(run[m + 1].hist, run[m + 1].last_now,
            drained(since_to(run, units, m + 1, c, Some(end_of(run, m, c)), None)), run[m + 1].slots[c].q.h3s.conn),
{
    let (a, b) = (run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn);
    assert(run[m + 1].last_now == run[m].last_now);
    lemma_since_next(run, units, m, c);
    reveal(state_told);
    reveal(ended_in);
    assert(a.now <= run[m].last_now);
}

proof fn lemma_drained_step(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, t: Option<int>, n: Option<nat>)
    requires
        0 <= i < units.len(),
        unit_ok(run[i], units[i], run[i + 1]) && unit_turn(run[i], units[i]),
        run[i].hist.is_prefix_of(run[i + 1].hist),
        run[i].slots.contains_key(c) && run[i + 1].slots.contains_key(c),
        state_told(run[i].hist, run[i].last_now, drained(since_to(run, units, i, c, t, n)), run[i].slots[c].q.h3s.conn),
        quictls::api_spec::qs_view::stash_on_path(run[i].slots[c].q),
    ensures
        state_told(run[i + 1].hist, run[i + 1].last_now, drained(since_to(run, units, i + 1, c, t, n)), run[i + 1].slots[c].q.h3s.conn),
{
    let y = drained(since_to(run, units, i, c, t, n));
    let z = Else { held: y.held || holds_back(run[i], units[i], c), timed: y.timed || times_out(run[i], units[i], run[i + 1], c), till: y.till, mute: y.mute, drains: y.drains };
    let x = drained(since_to(run, units, i + 1, c, t, n));
    assert(state_told(run[i + 1].hist, run[i + 1].last_now, z, run[i + 1].slots[c].q.h3s.conn)) by {
        lemma_state_unit(run[i], units[i], run[i + 1], c, y);
    }
    assert((z.held ==> x.held) && (z.timed ==> x.timed) && x.till == z.till && x.mute == z.mute && x.drains == z.drains) by {
        lemma_since_next(run, units, i, c);
    }
    lemma_more_else(run[i + 1].hist, run[i + 1].last_now, z, x, run[i + 1].slots[c].q.h3s.conn);
}

/// One unit on.
#[verifier::spinoff_prover]
proof fn lemma_kept_step(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, t: Option<int>, n: Option<nat>)
    requires
        0 <= i < units.len(),
        unit_ok(run[i], units[i], run[i + 1]) && unit_turn(run[i], units[i]),
        run[i].hist.is_prefix_of(run[i + 1].hist),
        run[i].slots.contains_key(c) && run[i + 1].slots.contains_key(c),
        state_told(run[i].hist, run[i].last_now, since_to(run, units, i, c, t, n), run[i].slots[c].q.h3s.conn),
        quictls::api_spec::qs_view::stash_on_path(run[i].slots[c].q),
    ensures
        state_told(run[i + 1].hist, run[i + 1].last_now, since_to(run, units, i + 1, c, t, n), run[i + 1].slots[c].q.h3s.conn),
        state_told(run[i].hist, run[i].last_now, drained(since_to(run, units, i, c, t, n)), run[i].slots[c].q.h3s.conn) ==> state_told(
            run[i + 1].hist, run[i + 1].last_now, drained(since_to(run, units, i + 1, c, t, n)), run[i + 1].slots[c].q.h3s.conn),
{
    if state_told(run[i].hist, run[i].last_now, drained(since_to(run, units, i, c, t, n)), run[i].slots[c].q.h3s.conn) {
        lemma_drained_step(run, units, i, c, t, n);
    }
    let y = since_to(run, units, i, c, t, n);
    let z = Else { held: y.held || holds_back(run[i], units[i], c), timed: y.timed || times_out(run[i], units[i], run[i + 1], c), till: y.till, mute: y.mute, drains: y.drains };
    let x = since_to(run, units, i + 1, c, t, n);
    assert(state_told(run[i + 1].hist, run[i + 1].last_now, z, run[i + 1].slots[c].q.h3s.conn)) by {
        lemma_state_unit(run[i], units[i], run[i + 1], c, y);
    }
    assert((z.held ==> x.held) && (z.timed ==> x.timed) && x.till == z.till && x.mute == z.mute) by {
        lemma_since_next(run, units, i, c);
    }
    lemma_more_else(run[i + 1].hist, run[i + 1].last_now, z, x, run[i + 1].slots[c].q.h3s.conn);
}

pub(crate) proof fn lemma_more_else(h: Seq<Ev>, now: u64, z: Else, x: Else, c: SpecConn)
    requires
        state_told(h, now, z, c),
        z.held ==> x.held,
        z.timed ==> x.timed,
        x.till == z.till,
        x.mute == z.mute,
        x.drains == z.drains,
    ensures
        state_told(h, now, x, c),
{
    assert(h.take(h.len() as int) =~= h);
    lemma_state_later(h, now, z, h, now, x, c);
}

/// At every view since.
#[verifier::spinoff_prover]
pub proof fn lemma_kept_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, k: int, c: ConnId, t: Option<int>, n: Option<nat>)
    requires
        run_ok(h, cfg, run, units),
        0 <= m <= k <= units.len(),
        stays(run, c, m, k),
        state_told(run[m].hist, run[m].last_now, since_to(run, units, m, c, t, n), run[m].slots[c].q.h3s.conn),
    ensures
        state_told(run[k].hist, run[k].last_now, since_to(run, units, k, c, t, n), run[k].slots[c].q.h3s.conn),
        state_told(run[m].hist, run[m].last_now, drained(since_to(run, units, m, c, t, n)), run[m].slots[c].q.h3s.conn) ==> state_told(
            run[k].hist, run[k].last_now, drained(since_to(run, units, k, c, t, n)), run[k].slots[c].q.h3s.conn),
    decreases k - m,
{
    if m < k {
        let i = k - 1;
        assert(stays(run, c, m, i));
        lemma_kept_on(h, cfg, run, units, m, i, c, t, n);
        assert(unit_ok(run[i], units[i], run[i + 1]) && unit_turn(run[i], units[i]));
        assert(run[i].hist.is_prefix_of(run[i + 1].hist)) by {
            assert(run[i + 1].hist.take(run[i].hist.len() as int) == run[i].hist && run[i].hist.len() <= run[i + 1].hist.len());
        }
        assert(run[i].slots.contains_key(c) && run[k].slots.contains_key(c));
        crate::gone::lemma_stash(h, cfg, run, units, i, c);
        lemma_kept_step(run, units, i, c, t, n);
    }
}

/// The whole acts of life `j` after unit `m`, that left the connection of slot `c` not open: those before it, then the unit's.
#[verifier::spinoff_prover]
pub proof fn lemma_ender_whole(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        run[m + 1].slots.contains_key(c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        0 <= j < led_of(run, units, m).0.ls.len(),
        led_of(run, units, m).0.ls[j].acts.len() > 0,
    ensures
        !ends_here(run[m], units[m], run[m + 1], led_of(run, units, m + 1).0, j) && !cuts_here(run[m], units[m], run[m + 1], led_of(run, units, m + 1).0, j)
            ==> whole_of(run, units, m + 1)[j] == put_all(
            whole_of(run, units, m)[j],
            led_of(run, units, m + 1).0.ls[j].acts.skip(led_of(run, units, m).0.ls[j].acts.len() as int),
        ),
        // a datagram or a pump that ended it is woven with the history before the ending packet
        cuts_here(run[m], units[m], run[m + 1], led_of(run, units, m + 1).0, j) ==> ({
            let e = run[m].slots[c].q.h3s.conn.ld;
            let z = weave_ld(run[m], units[m], run[m + 1], c);
            &&& ending_unit(run[m], run[m + 1], c)
            &&& units[m] is Datagram && cut_there(run[m], units[m]->Datagram_now, run[m + 1], c) || units[m] is Pump && crate::woven::pump_there(
                run[m], units[m]->Pump_now, run[m + 1], c)
            &&& whole_of(run, units, m + 1)[j] == woven(z, run[m + 1].slots[c].addrs, false, e.steps.len() as int, whole_of(run, units, m)[j],
                led_of(run, units, m + 1).0.ls[j].acts.skip(led_of(run, units, m).0.ls[j].acts.len() as int))
        }),
        ({
            let f = whole_of(run, units, m)[j];
            f.len() > 0 && (f[0] is Opened || f[0] is Refused)
        }),
        led_of(run, units, m).0.ls[j].acts.is_prefix_of(led_of(run, units, m + 1).0.ls[j].acts),
        j < led_of(run, units, m + 1).0.ls.len(),
{
    hide(server_ok_run);
    let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    let f = whole_of(run, units, m)[j];
    lemma_went_on(h, cfg, run, units, m);
    lemma_went_worlds(h, run[m], units[m], run[m + 1], w, w1);
    lemma_went_grows(h, run[m], units[m], run[m + 1], w, w1);
    assert(life_grows(w.ls[j], w1.ls[j]));
    assert(led(w1, j) && leader(w1, j) == c);
    if cuts_here(run[m], units[m], run[m + 1], w1, j) {
        lemma_unit_at(h, cfg, run, units, m);
        assert(j < w1.ls.len()) by {
            reveal(crate::judged_run::unit_at);
        }
        lemma_cuts_shape(h, run[m], units[m], run[m + 1], w, w1, whole_of(run, units, m), j);
        lemma_whole_next_of(run, units, m);
    } else if !ends_here(run[m], units[m], run[m + 1], w1, j) {
        lemma_put_shape(run[m], units[m], run[m + 1], w, w1, whole_of(run, units, m), j);
    }
    lemma_wholes_upto(h, cfg, run, units, m, m);
    assert(f.len() > 0 && (f[0] is Opened || f[0] is Refused)) by {
        reveal(wholes);
        assert(ticks_ok(run[m].hist, w.ls[j]));
        lemma_strip_len(w.ls[j].acts);
        lemma_strip_len(f);
    }
}

proof fn lemma_whole_next_of(run: Seq<SpecServer>, units: Seq<Unit>, m: int)
    requires
        0 <= m < units.len(),
    ensures
        whole_of(run, units, m + 1) == whole_next(run[m], units[m], run[m + 1], led_of(run, units, m).0, led_of(run, units, m + 1).0,
            whole_of(run, units, m)),
{
}

/// No packet was taken by a unit that cut its life, and left it silent: recovery did nothing that shows but what its backlog sends again.
#[verifier::spinoff_prover]
proof fn lemma_said_cut(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, l: Life, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        run[m + 1].slots.contains_key(c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        ({
            let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
            let j = w1.who[c];
            let xs = w1.ls[j].acts.skip(w.ls[j].acts.len() as int);
            &&& w1.who.contains_key(c) && 0 <= j < w.ls.len() && w.ls[j].acts.len() > 0
            &&& forall|t: int| 0 <= t < xs.len() ==> slight(#[trigger] xs[t])
            &&& forall|t: int| 0 <= t < xs.len() ==> mild(h, #[trigger] xs[t], x)
            &&& homebody(h, whole_of(run, units, m)[j], x)
            &&& cuts_here(run[m], units[m], run[m + 1], w1, j)
        }),
    ensures
        ({
            let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
            let j = w1.who[c];
            let xs = w1.ls[j].acts.skip(w.ls[j].acts.len() as int);
            let z = weave_ld(run[m], units[m], run[m + 1], c);
            let o = run[m].slots[c].q.h3s.conn.ld.steps.len() as int;
            said_like(h, cfg, l, whole_of(run, units, m)[j], woven(z, run[m + 1].slots[c].addrs, false, o, whole_of(run, units, m)[j], xs), x)
        }),
{
    hide(server_ok_run);
    let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    let j = w1.who[c];
    let xs = w1.ls[j].acts.skip(w.ls[j].acts.len() as int);
    let (old, u, new) = (run[m], units[m], run[m + 1]);
    let f = whole_of(run, units, m)[j];
    lemma_unit_at(h, cfg, run, units, m);
    assert(j < w1.ls.len()) by {
        reveal(crate::judged_run::unit_at);
    }
    lemma_went_on(h, cfg, run, units, m);
    lemma_went_worlds(h, old, u, new, w, w1);
    assert(led(w1, j) && leader(w1, j) == c);
    lemma_cuts_shape(h, old, u, new, w, w1, whole_of(run, units, m), j);
    lemma_ender_whole(h, cfg, run, units, m, c, j);
    assert forall|t: int| w.ls[j].acts.len() <= t < w1.ls[j].acts.len() implies !((#[trigger] w1.ls[j].acts[t]) is Opened) by {
        assert(w1.ls[j].acts[t] == xs[t - w.ls[j].acts.len()]);
        assert(slight(xs[t - w.ls[j].acts.len()]));
    }
    lemma_no_got(h, cfg, run, units, m, c, j);
    let e = old.slots[c].q.h3s.conn.ld;
    let z = weave_ld(old, u, new, c);
    if u is Datagram {
        lemma_cut_lead(old, u->Datagram_now, new, c);
        assert forall|v: int| e.steps.len() <= v < z.steps.len() implies still((#[trigger] z.steps[v]).act) by {
            reveal(all_still);
        }
        lemma_woven_silent(z, new.slots[c].addrs, e.steps.len() as int, f, xs, xs.len() as int);
        lemma_said_all(h, cfg, l, f, xs, x);
    } else {
        lemma_pump_lead(old, u->Pump_now, new, c);
        lemma_said_pumped(h, cfg, l, z, new.slots[c].addrs, e.steps.len() as int, f, xs, x);
    }
}

/// They leave how long it is kept.
#[verifier::spinoff_prover]
proof fn lemma_ender_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, l: Life, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        run[m + 1].slots.contains_key(c),
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        ({
            let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
            let j = w1.who[c];
            let xs = w1.ls[j].acts.skip(w.ls[j].acts.len() as int);
            &&& w1.who.contains_key(c) && 0 <= j < w.ls.len() && w.ls[j].acts.len() > 0
            &&& forall|t: int| 0 <= t < xs.len() ==> slight(#[trigger] xs[t])
            &&& homebody(h, w1.ls[j].acts, x)
            &&& homebody(h, whole_of(run, units, m)[j], x)
        }),
    ensures
        ({
            let j = led_of(run, units, m + 1).0.who[c];
            said_like(h, cfg, l, whole_of(run, units, m)[j], whole_of(run, units, m + 1)[j], x)
        }),
{
    hide(server_ok_run);
    let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    let j = w1.who[c];
    let xs = w1.ls[j].acts.skip(w.ls[j].acts.len() as int);
    lemma_ender_whole(h, cfg, run, units, m, c, j);
    lemma_home_skip(h, w1.ls[j].acts, w.ls[j].acts.len() as int, x);
    lemma_slight_mild(h, xs, x);
    let (old, u, new) = (run[m], units[m], run[m + 1]);
    let f = whole_of(run, units, m)[j];
    if ends_here(old, u, new, w1, j) {
        let d = leader(w1, j);
        lemma_unit_at(h, cfg, run, units, m);
        assert(j < w1.ls.len()) by {
            reveal(crate::judged_run::unit_at);
        }
        lemma_ends_shape(h, old, u, new, w, w1, whole_of(run, units, m), j);
        let o = old.slots[d].q.h3s.conn.ld.steps.len() as int;
        lemma_said_woven(h, cfg, l, end_ld(old, u->Transmit_now, new, d), new.slots[d].addrs, o, f, xs, x);
    } else {
        assert forall|v: int| 0 <= v < xs.len() implies mild(h, #[trigger] xs[v], x) && !is_rec(xs[v]) by {
            assert(slight(xs[v]));
        }
        if cuts_here(old, u, new, w1, j) {
            lemma_said_cut(h, cfg, run, units, m, c, l, x);
        } else {
            lemma_said_all(h, cfg, l, f, xs, x);
        }
    }
}

/// ... and so does a transmit that ended its connection, woven with its polls.
#[verifier::spinoff_prover]
proof fn lemma_said_woven(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, o: int, f: Seq<Act>, xs: Seq<Act>, x: Addr)
    requires
        homebody(h, f, x),
        f.len() > 0,
        f[0] is Opened || f[0] is Refused,
        0 <= o <= r.steps.len(),
        polls_on(r, o),
        forall|t: int| 0 <= t < xs.len() ==> mild(h, #[trigger] xs[t], x),
    ensures
        said_like(h, cfg, l, f, woven(r, addrs, true, o, f, xs), x),
{
    let q = |y: Act| mild(h, y, x) || poll_added(y);
    assert(puts_all(xs, q)) by {
        reveal(puts_all);
        assert forall|i: int, a: Seq<Act>| 0 <= i < xs.len() && !is_rec(xs[i]) implies q(#[trigger] moved(a, xs[i])) by {
            assert(mild(h, xs[i], x));
        }
    }
    lemma_polls_woven(r, addrs, o, f, xs, q);
    lemma_said_on(h, cfg, l, f, woven(r, addrs, true, o, f, xs), x);
}

/// ... and so does a pump that ended it, woven with its backlog's step.
#[verifier::spinoff_prover]
proof fn lemma_said_pumped(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, o: int, f: Seq<Act>, xs: Seq<Act>, x: Addr)
    requires
        homebody(h, f, x),
        f.len() > 0,
        f[0] is Opened || f[0] is Refused,
        0 <= o <= r.steps.len(),
        forall|v: int| o <= v < r.steps.len() ==> still((#[trigger] r.steps[v]).act) || r.steps[v].act is Pump,
        forall|t: int| 0 <= t < xs.len() ==> mild(h, #[trigger] xs[t], x),
    ensures
        said_like(h, cfg, l, f, woven(r, addrs, false, o, f, xs), x),
{
    let q = |y: Act| mild(h, y, x) || poll_added(y);
    assert(puts_all(xs, q)) by {
        reveal(puts_all);
        assert forall|i: int, a: Seq<Act>| 0 <= i < xs.len() && !is_rec(xs[i]) implies q(#[trigger] moved(a, xs[i])) by {
            assert(mild(h, xs[i], x));
        }
    }
    assert(steps_all(r, addrs, o, q)) by {
        reveal(steps_all);
        assert forall|v: int, y: Act| o <= v < r.steps.len() && #[trigger] step_acts(r.at(v), r.steps[v].act, r.steps[v].to, addrs).contains(y) implies q(y) by {
            let act = r.steps[v].act;
            let ys = step_acts(r.at(v), act, r.steps[v].to, addrs);
            let i = choose|i: int| 0 <= i < ys.len() && ys[i] == y;
            assert(still(act) || act is Pump);
            assert(act is Pump);
            crate::judged_run::lemma_step_added(r.at(v), act, r.steps[v].to, addrs);
            assert(poll_added(ys[i]));
        }
    }
    crate::home_full::lemma_on_woven(r, addrs, false, o, f, xs, q);
    lemma_said_on(h, cfg, l, f, woven(r, addrs, false, o, f, xs), x);
}

proof fn lemma_slight_mild(h: Seq<Ev>, xs: Seq<Act>, x: Addr)
    requires
        homebody(h, xs, x),
        forall|t: int| 0 <= t < xs.len() ==> slight(#[trigger] xs[t]),
    ensures
        forall|t: int| 0 <= t < xs.len() ==> mild(h, #[trigger] xs[t], x),
{
    assert forall|t: int| 0 <= t < xs.len() implies mild(h, #[trigger] xs[t], x) by {
        reveal(homebody);
        assert(slight(xs[t]) && home_act(h, xs[t], x));
    }
}

/// The unit that ended it heard nothing, so no packet of it retired the last ID.
#[verifier::spinoff_prover]
pub proof fn lemma_ender_unretired(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        i <= units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        last_word(led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts, v, led_of(run, units, m).0.ls[led_of(run, units, i).0.who[c]].acts.len()),
    ensures
        !quictls::resets::last_retires(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn),
{
    lemma_ender(h, cfg, run, units, m, i, c, v);
    lemma_rx_view(h, cfg, run, units, m, c);
    lemma_rx_view(h, cfg, run, units, m + 1, c);
    assert(run[m + 1].slots.contains_key(c));
    assert(run[m + 1].slots[c].q.h3s.conn.rx_log.len() == run[m].slots[c].q.h3s.conn.rx_log.len()) by {
        reveal(unit_ended);
        lemma_deaf_pkts(run[m].slots[c].q.log, run[m + 1].slots[c].q.log);
    }
}

/// The connection that unit `m` ended is kept as `kept_till` says, at view `i`.
#[verifier::spinoff_prover]
pub proof fn lemma_kept_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        i <= units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        last_word(led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts, v, led_of(run, units, m).0.ls[led_of(run, units, i).0.who[c]].acts.len()),
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed ==> times_out(run[m], units[m], run[m + 1], c),
    ensures
        state_told(run[i].hist, run[i].last_now, since_to(run, units, i, c, Some(end_of(run, m, c)), None), run[i].slots[c].q.h3s.conn),
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Draining ==> state_told(run[i].hist, run[i].last_now,
            drained(since_to(run, units, i, c, Some(end_of(run, m, c)), None)), run[i].slots[c].q.h3s.conn),
{
    lemma_ender(h, cfg, run, units, m, i, c, v);
    lemma_over(h, cfg, run, units, m, c);
    lemma_over(h, cfg, run, units, m + 1, c);
    lemma_rx_view(h, cfg, run, units, m, c);
    lemma_rx_view(h, cfg, run, units, m + 1, c);
    assert(run[m + 1].slots.contains_key(c));
    assert(run[m + 1].slots[c].q.h3s.conn.rx_log.len() == run[m].slots[c].q.h3s.conn.rx_log.len()) by {
        reveal(unit_ended);
        lemma_deaf_pkts(run[m].slots[c].q.log, run[m + 1].slots[c].q.log);
    }
    assert(ended_in(run[m].slots[c].q.h3s.conn, run[m + 1].slots[c].q.h3s.conn, run[m].last_now, times_out(run[m], units[m], run[m + 1], c))) by {
        reveal(unit_ended);
    }
    assert(unit_ok(run[m], units[m], run[m + 1]));
    lemma_kept_first(run, units, m, c);
    lemma_kept_on(h, cfg, run, units, m + 1, i, c, Some(end_of(run, m, c)), None);
}

// =====================================================================================================================
// A datagram that ended the connection: what recovery did in front of the first ACK frame shows in no act
// =====================================================================================================================

/// A step that no act comes of (`woven::step_acts`).
pub open spec fn still(act: LdAct) -> bool {
    !(act is Acked || act is Lost || act is Evicted || act is Pto || act is Pump)
}

/// No ACK frame was begun in the steps `i` to `v` of `s`, `v` with them.
pub open spec fn unnamed_to(s: Seq<LdStep>, i: int, v: int) -> bool {
    forall|u: int| i <= u <= v ==> !((#[trigger] s[u]).act is Named)
}

/// Of the steps since `o`, those before the first ACK frame begun show in no act.
#[verifier::opaque]
pub open spec fn lead_still(o: LdRun, n: LdRun) -> bool {
    forall|v: int| o.steps.len() <= v < n.steps.len() && unnamed_to(n.steps, o.steps.len() as int, v) ==> still((#[trigger] n.steps[v]).act)
}

/// ... and none of them does.
#[verifier::opaque]
pub open spec fn all_still(o: LdRun, n: LdRun) -> bool {
    forall|v: int| o.steps.len() <= v < n.steps.len() ==> still((#[trigger] n.steps[v]).act)
}

proof fn lemma_grew_at(o: LdRun, n: LdRun)
    requires
        n.grew(o),
    ensures
        o.steps.len() <= n.steps.len(),
        forall|v: int| 0 <= v < o.steps.len() ==> n.steps[v] == #[trigger] o.steps[v],
{
    reveal(LdRun::grew);
    assert forall|v: int| 0 <= v < o.steps.len() implies n.steps[v] == #[trigger] o.steps[v] by {
        assert(n.steps.subrange(0, o.steps.len() as int)[v] == n.steps[v]);
    }
}

proof fn lemma_grew_cat(o: LdRun, m: LdRun, n: LdRun)
    requires
        m.grew(o),
        n.grew(m),
    ensures
        n.grew(o),
{
    lemma_grew_at(o, m);
    lemma_grew_at(m, n);
    reveal(LdRun::grew);
    assert(o.steps =~= n.steps.subrange(0, o.steps.len() as int));
}

proof fn lemma_lead_cat(o: LdRun, m: LdRun, n: LdRun)
    requires
        m.grew(o),
        n.grew(m),
        lead_still(o, m),
        lead_still(m, n),
    ensures
        lead_still(o, n),
{
    reveal(lead_still);
    lemma_grew_at(o, m);
    lemma_grew_at(m, n);
    let (i, j) = (o.steps.len() as int, m.steps.len() as int);
    assert forall|v: int| i <= v < n.steps.len() && unnamed_to(n.steps, i, v) implies still((#[trigger] n.steps[v]).act) by {
        if v < j {
            assert(n.steps[v] == m.steps[v]);
            assert(unnamed_to(m.steps, i, v)) by {
                assert forall|u: int| i <= u <= v implies !((#[trigger] m.steps[u]).act is Named) by {
                    assert(n.steps[u] == m.steps[u]);
                }
            }
        } else {
            assert(unnamed_to(n.steps, j, v));
        }
    }
}

proof fn lemma_still_cat(o: LdRun, m: LdRun, n: LdRun)
    requires
        m.grew(o),
        n.grew(m),
        all_still(o, m),
        all_still(m, n),
    ensures
        all_still(o, n),
{
    reveal(all_still);
    lemma_grew_at(o, m);
    lemma_grew_at(m, n);
    assert forall|v: int| o.steps.len() <= v < n.steps.len() implies still((#[trigger] n.steps[v]).act) by {
        if v < m.steps.len() {
            assert(n.steps[v] == m.steps[v]);
        }
    }
}

proof fn lemma_still_lead(o: LdRun, n: LdRun)
    requires
        all_still(o, n),
    ensures
        lead_still(o, n),
{
    reveal(all_still);
    reveal(lead_still);
}

proof fn lemma_still_idle(o: LdRun, n: LdRun)
    requires
        ld_idle(o, n),
    ensures
        n.grew(o),
        all_still(o, n),
        lead_still(o, n),
{
    lemma_idle_grew(o, n);
    reveal(ld_idle);
    reveal(all_still);
    assert forall|v: int| o.steps.len() <= v < n.steps.len() implies still((#[trigger] n.steps[v]).act) by {
        assert(no_frames(n.steps[v].act));
    }
    lemma_still_lead(o, n);
}

/// One frame: an ACK's steps begin it, and no other frame's show.
proof fn lemma_lead_frame(o: LdRun, n: LdRun, x: (PacketKind, SpecFrame), now: u64, tp: AckTp)
    requires
        ld_frame(o, n, x, now, tp),
    ensures
        n.grew(o),
        lead_still(o, n),
{
    let i = o.steps.len() as int;
    match x.1 {
        SpecFrame::Ack(a) => {
            let t = clamped(now, o.now_state().clock);
            assert(ld_ack(o, n, x.0, a, t, tp.mad));
            reveal(ld_ack);
            let (m, q) = choose|m: LdRun, q: u64| #[trigger] ld_by(m, n, LdCause::Ack { k: x.0, a, now: t, q, mad: tp.mad })
                && did_one(o, m, LdAct::Named { k: x.0, largest: a.largest });
            assert(m.grew(o)) by {
                reveal(LdRun::grew);
                assert(o.steps =~= m.steps.subrange(0, i));
            }
            assert(n.grew(m)) by {
                reveal(ld_by);
            }
            lemma_grew_cat(o, m, n);
            lemma_grew_at(m, n);
            assert(n.steps[i] == m.steps[i]);
            assert(m.steps[i].act is Named);
            reveal(lead_still);
            assert forall|v: int| i <= v < n.steps.len() && unnamed_to(n.steps, i, v) implies still((#[trigger] n.steps[v]).act) by {
                assert(!(n.steps[i].act is Named));
            }
        },
        _ => {
            if n == o {
                reveal(LdRun::grew);
                assert(o.steps.subrange(0, i) =~= o.steps);
                reveal(lead_still);
            } else {
                let q = choose|q: u64| #[trigger] did_one(o, n, LdAct::Reset { q });
                assert(n.grew(o)) by {
                    reveal(LdRun::grew);
                    assert(o.steps =~= n.steps.subrange(0, i));
                }
                reveal(lead_still);
                assert(n.steps.len() == i + 1 && n.steps[i].act == (LdAct::Reset { q }));
            }
        },
    }
}

proof fn lemma_lead_frames(o: LdRun, n: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp)
    requires
        ld_frames(o, n, xs, now, tp),
    ensures
        n.grew(o),
        lead_still(o, n),
    decreases xs.len(),
{
    reveal_with_fuel(ld_frames, 1);
    if xs.len() == 0 {
        lemma_still_idle(o, n);
    } else {
        let (a, b) = choose|a: LdRun, b: LdRun| ld_frames(o, a, xs.drop_last(), now, tp) && #[trigger] ld_frame(a, b, xs.last(), now, tp) && ld_idle(b, n);
        lemma_lead_frames(o, a, xs.drop_last(), now, tp);
        lemma_lead_frame(a, b, xs.last(), now, tp);
        lemma_still_idle(b, n);
        lemma_grew_cat(o, a, b);
        lemma_lead_cat(o, a, b);
        lemma_grew_cat(o, b, n);
        lemma_lead_cat(o, b, n);
    }
}

/// The entries of a log: and where none of them is a packet taken, nothing shows.
proof fn lemma_lead_ran(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, now: u64)
    requires
        log_ran(o, n, b, i, now),
    ensures
        n.grew(o),
        lead_still(o, n),
        none_got(b, i as int) ==> all_still(o, n),
    decreases b.len(),
{
    reveal_with_fuel(log_ran, 1);
    if b.len() <= i {
        lemma_still_idle(o, n);
    } else {
        let c = b.drop_last();
        let m = choose|m: LdRun| log_ran(o, m, c, i, now) && #[trigger] entry_ran(m, n, c, b.last(), now);
        lemma_lead_ran(o, m, c, i, now);
        match b.last() {
            TlsCall::Got { p, seen, .. } => {
                lemma_lead_frames(m, n, of_kind(p.kind, p.frames), now, ack_tp_in(c.take(seen as int)));
                assert(b[b.len() - 1] is Got);
            },
            _ => {
                lemma_still_idle(m, n);
                if none_got(b, i as int) {
                    assert(none_got(c, i as int)) by {
                        assert forall|k: int| i <= k < c.len() implies !((#[trigger] c[k]) is Got) by {
                            assert(c[k] == b[k]);
                        }
                    }
                    lemma_still_cat(o, m, n);
                }
            },
        }
        lemma_grew_cat(o, m, n);
        lemma_lead_cat(o, m, n);
    }
}

/// Of a connection that a datagram ended, the history before the ending packet.
pub proof fn lemma_cut_lead(old: SpecServer, now: u64, new: SpecServer, c: ConnId)
    requires
        cut_there(old, now, new, c),
    ensures
        ({
            let (e, z) = (old.slots[c].q.h3s.conn.ld, cut_ld(old, now, new, c));
            &&& z.grew(e) && e.steps.len() <= z.steps.len()
            &&& lead_still(e, z)
            &&& none_got(new.slots[c].q.log, old.slots[c].q.log.len() as int) ==> all_still(e, z)
        }),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let z = cut_ld(old, now, new, c);
    assert(cut_history(old, now, new, c, z));
    let k = choose|k: int| #[trigger] cut_before(old, now, new, c, k, z);
    let t = clamped(now, p.h3s.conn.now);
    assert(cut_at(p.h3s.conn.ld, q.h3s.conn.ld, q.log, p.log.len(), t, k, z));
    lemma_lead_ran(p.h3s.conn.ld, z, q.log.take(k), p.log.len(), t);
    lemma_grew_at(p.h3s.conn.ld, z);
    if none_got(q.log, p.log.len() as int) {
        assert(none_got(q.log.take(k), p.log.len() as int)) by {
            assert forall|x: int| p.log.len() <= x < q.log.take(k).len() implies !((#[trigger] q.log.take(k)[x]) is Got) by {
                assert(q.log.take(k)[x] == q.log[x]);
            }
        }
    }
}

/// A pump's history before its packet: the backlog's step, then steps that no act comes of where no packet was heard.
pub proof fn lemma_pump_lead(old: SpecServer, now: u64, new: SpecServer, c: ConnId)
    requires
        crate::woven::pump_there(old, now, new, c),
    ensures
        ({
            let (e, z) = (old.slots[c].q.h3s.conn.ld, crate::woven::pump_ld(old, now, new, c));
            &&& e.steps.len() <= z.steps.len()
            &&& none_got(new.slots[c].q.log, old.slots[c].q.log.len() as int) ==> forall|v: int| e.steps.len() <= v < z.steps.len() ==> still(
                (#[trigger] z.steps[v]).act) || z.steps[v].act is Pump
        }),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let z = crate::woven::pump_ld(old, now, new, c);
    assert(crate::woven::pump_history(old, now, new, c, z));
    let t = clamped(now, p.h3s.conn.now);
    let (k, f, m, v) = choose|k: int, f: int, m: LdRun, v: SpecQuicServer|
        quictls::qsg::fed_one::last_got(p.log, q.log, k) && q.log[k]->Got_seen <= k && #[trigger] quictls::qsg::fed_one::fed_cut(p, q, k, f, m, z, v, t);
    let log = q.log.take(k);
    assert(quictls::qsg::fed_one::fed_cut(p, q, k, f, m, z, v, t));
    assert(k <= q.log.len() && p.log.len() <= k) by {
        reveal(quictls::qsg::fed_one::last_got);
    }
    if none_got(q.log, p.log.len() as int) {
        assert(none_got(log, p.log.len() as int)) by {
            assert forall|y: int| p.log.len() <= y < log.len() implies !((#[trigger] log[y]) is Got) by {
                assert(log[y] == q.log[y]);
            }
        }
    }
    lemma_pumps_ran(p.h3s.conn.ld, m, z, log, p.log.len(), t);
}

/// The backlog's steps, then a log's entries.
#[verifier::spinoff_prover]
proof fn lemma_pumps_ran(e: LdRun, m: LdRun, z: LdRun, log: Seq<TlsCall>, i: nat, t: u64)
    requires
        calm(e, m),
        quictls::qsg::fed_one::pumps_alone(e, m),
        log_ran(m, z, log, i, t),
    ensures
        e.steps.len() <= z.steps.len(),
        none_got(log, i as int) ==> forall|v: int| e.steps.len() <= v < z.steps.len() ==> still((#[trigger] z.steps[v]).act) || z.steps[v].act is Pump,
{
    lemma_lead_ran(m, z, log, i, t);
    assert(m.grew(e)) by {
        reveal(calm);
    }
    lemma_grew_at(m, z);
    lemma_grew_at(e, m);
    if none_got(log, i as int) {
        assert forall|u: int| e.steps.len() <= u < z.steps.len() implies still((#[trigger] z.steps[u]).act) || z.steps[u].act is Pump by {
            if u < m.steps.len() {
                assert(z.steps[u] == m.steps[u]);
                assert(m.steps[u].act is Pump);
            } else {
                reveal(all_still);
                assert(all_still(m, z));
                assert(still(z.steps[u].act));
            }
        }
    }
}

proof fn lemma_silent_steps(r: LdRun, addrs: Map<PathId, Addr>, i: int, j: int)
    requires
        forall|v: int| i <= v < j && v < r.steps.len() ==> still((#[trigger] r.steps[v]).act),
    ensures
        run_acts(r, addrs, i, j) == Seq::<Act>::empty(),
    decreases j - i,
{
    if !(j <= i || j <= 0 || j > r.steps.len()) {
        lemma_silent_steps(r, addrs, i, j - 1);
        assert(still(r.steps[j - 1].act));
        assert(step_acts(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, addrs) =~= Seq::<Act>::empty());
        assert(Seq::<Act>::empty() + Seq::<Act>::empty() =~= Seq::<Act>::empty());
    }
}

proof fn lemma_mark_from(s: Seq<LdStep>, i: int, c: nat)
    requires
        0 <= i <= s.len(),
    ensures
        i <= nth_mark(s, false, i, c) <= s.len(),
        forall|v: int| i <= v < nth_mark(s, false, i, 0) ==> !((#[trigger] s[v]).act is Named),
    decreases s.len() - i,
{
    if i < s.len() {
        if !marks(s[i].act, false) {
            lemma_mark_from(s, i + 1, c);
        } else {
            if c > 0 {
                lemma_mark_from(s, i + 1, (c - 1) as nat);
            }
        }
    }
}

/// Where nothing shows, the steps woven in are no act.
pub proof fn lemma_woven_silent(r: LdRun, addrs: Map<PathId, Addr>, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        0 <= o <= r.steps.len(),
        forall|v: int| o <= v < r.steps.len() ==> still((#[trigger] r.steps[v]).act),
        0 <= n <= xs.len(),
    ensures
        weave(r, addrs, false, o, b, xs, n) == put_all(b, xs.take(n)),
        n == xs.len() ==> woven(r, addrs, false, o, b, xs) == put_all(b, xs),
    decreases n,
{
    let at = |m: int| stop(r, false, o, xs, m);
    lemma_mark_from(r.steps, o, marks_in(xs, false, n));
    let w = weave(r, addrs, false, o, b, xs, n);
    if n == 0 {
        lemma_silent_steps(r, addrs, o, at(0));
        assert(xs.take(0) =~= Seq::<Act>::empty());
        assert(b + Seq::<Act>::empty() =~= b);
        assert(w =~= b);
    } else {
        lemma_woven_silent(r, addrs, o, b, xs, n - 1);
        lemma_mark_from(r.steps, o, marks_in(xs, false, n - 1));
        lemma_silent_steps(r, addrs, at(n - 1), at(n));
        let a = put(weave(r, addrs, false, o, b, xs, n - 1), xs[n - 1]);
        assert(a + Seq::<Act>::empty() =~= a);
        assert(xs.take(n).drop_last() =~= xs.take(n - 1));
        assert(xs.take(n).last() == xs[n - 1]);
        assert(w =~= a);
    }
    if n == xs.len() {
        lemma_silent_steps(r, addrs, at(n), r.steps.len() as int);
        assert(xs.take(n) =~= xs);
        assert(w + Seq::<Act>::empty() =~= w);
    }
}

/// `g` is `q`, then `y`, and sends no datagram after it.
#[verifier::opaque]
pub open spec fn after_first(g: Seq<Act>, q: Seq<Act>, y: Act) -> bool {
    &&& q.len() < g.len()
    &&& g.take(q.len() as int + 1) == q.push(y)
    &&& forall|t: int| q.len() < t < g.len() ==> !((#[trigger] g[t]) is Sent)
}

/// So are the acts woven with a history whose steps before the first ACK frame show in none.
pub proof fn lemma_woven_first(e: LdRun, z: LdRun, addrs: Map<PathId, Addr>, b: Seq<Act>, xs: Seq<Act>)
    requires
        e.steps.len() <= z.steps.len(),
        lead_still(e, z),
        b.len() > 0,
        xs.len() > 0,
        !is_rec(xs[0]),
        forall|t: int| 0 <= t < xs.len() ==> !((#[trigger] xs[t]) is Sent),
    ensures
        after_first(woven(z, addrs, false, e.steps.len() as int, b, xs), b, moved(b, xs[0])),
{
    let o = e.steps.len() as int;
    let g = woven(z, addrs, false, o, b, xs);
    let first = stop(z, false, o, xs, 0);
    lemma_mark_from(z.steps, o, 0);
    assert(first == nth_mark(z.steps, false, o, 0));
    assert forall|v: int| o <= v < first && v < z.steps.len() implies still((#[trigger] z.steps[v]).act) by {
        assert(unnamed_to(z.steps, o, v));
        reveal(lead_still);
    }
    lemma_silent_steps(z, addrs, o, first);
    assert(weave(z, addrs, false, o, b, xs, 0) =~= b);
    reveal(after_first);
    let y = moved(b, xs[0]);
    assert(put(b, xs[0]) == b.push(y));
    let one = weave(z, addrs, false, o, b, xs, 1);
    assert(one.len() > b.len() && one.take(b.len() as int + 1) =~= b.push(y));
    crate::fits_run::lemma_weave_first(z, addrs, false, o, b, xs, 1);
    assert(g.take(one.len() as int) == one);
    assert(g.take(b.len() as int + 1) =~= one.take(b.len() as int + 1));
    lemma_woven_unsent(z, addrs, o, b, xs);
}

/// Recovery's acts send nothing.
pub proof fn lemma_woven_unsent(z: LdRun, addrs: Map<PathId, Addr>, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        0 <= o <= z.steps.len(),
        forall|t: int| 0 <= t < xs.len() ==> !((#[trigger] xs[t]) is Sent),
    ensures
        forall|t: int| b.len() <= t < woven(z, addrs, false, o, b, xs).len() ==> !((#[trigger] woven(z, addrs, false, o, b, xs)[t]) is Sent),
{
    let g = woven(z, addrs, false, o, b, xs);
    let q = |a: Act| !(a is Sent);
    assert(steps_all(z, addrs, o, q)) by {
        reveal(steps_all);
        assert forall|v: int, a: Act| o <= v < z.steps.len() && #[trigger] step_acts(z.at(v), z.steps[v].act, z.steps[v].to, addrs).contains(a) implies q(a) by {
            let ys = step_acts(z.at(v), z.steps[v].act, z.steps[v].to, addrs);
            lemma_step_rec(z.at(v), z.steps[v].act, z.steps[v].to, addrs);
            let i = choose|i: int| 0 <= i < ys.len() && ys[i] == a;
            assert(is_rec(ys[i]));
        }
    }
    assert(puts_all(xs, q)) by {
        reveal(puts_all);
        assert forall|i: int, a: Seq<Act>| 0 <= i < xs.len() && !is_rec(xs[i]) implies q(#[trigger] moved(a, xs[i])) by {
            assert(!(xs[i] is Sent));
        }
    }
    crate::home_full::lemma_on_woven(z, addrs, false, o, b, xs, q);
    reveal(goes_on);
    assert forall|t: int| b.len() <= t < g.len() implies !((#[trigger] g[t]) is Sent) by {
        assert(q(g[t]));
    }
}

/// How many entries of `x` are packets taken.
spec fn gots(x: Seq<TlsCall>) -> nat
    decreases x.len(),
{
    if x.len() == 0 {
        0
    } else {
        gots(x.drop_last()) + if x.last() is Got {
            1nat
        } else {
            0
        }
    }
}

proof fn lemma_gots_norm(x: Seq<TlsCall>)
    ensures
        gots(norm(x)) == gots(x),
    decreases x.len(),
{
    if x.len() > 0 {
        lemma_gots_norm(x.drop_last());
        let y = norm(x.drop_last());
        if kept(x.last()) {
            let z = plain(x.last(), seen_in(x.drop_last(), x.last()));
            assert(y.push(z).drop_last() =~= y);
            assert((z is Got) == (x.last() is Got));
        }
    }
}

/// Acts with no packet opened are entries with none taken.
proof fn lemma_gots_raw(h: Seq<Ev>, g: Seq<Ev>, a: Seq<Act>, xs: Seq<Act>)
    requires
        forall|i: int| 0 <= i < xs.len() ==> !((#[trigger] xs[i]) is Opened),
    ensures
        gots(raw(h, a + xs)) == gots(raw(g, a)),
    decreases a.len() + xs.len(),
{
    let s = a + xs;
    if xs.len() > 0 {
        let ys = xs.drop_last();
        assert forall|i: int| 0 <= i < ys.len() implies !((#[trigger] ys[i]) is Opened) by {
            assert(ys[i] == xs[i]);
        }
        lemma_gots_raw(h, g, a, ys);
        assert(raw(h, s).drop_last() =~= raw(h, a + ys));
        assert(s.last() == xs[xs.len() - 1]);
        assert(raw(h, s).last() == raw1(h, s.last()));
    } else if a.len() > 0 {
        assert(s =~= a);
        lemma_gots_raw(h, g, a.drop_last(), xs);
        assert(a.drop_last() + xs =~= a.drop_last());
        assert(raw(h, a).drop_last() =~= raw(h, a.drop_last()));
        assert(raw(g, a).drop_last() =~= raw(g, a.drop_last()));
        assert(raw(h, a).last() == raw1(h, a.last()));
        assert(raw(g, a).last() == raw1(g, a.last()));
    } else {
        assert(s =~= Seq::<Act>::empty());
        assert(raw(h, s) =~= Seq::<TlsCall>::empty());
        assert(raw(g, a) =~= Seq::<TlsCall>::empty());
    }
}

/// A log that went on by none counted took no packet.
proof fn lemma_none_taken(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        log_ext(a, b),
        gots(b) == gots(a),
    ensures
        none_got(b, a.len() as int),
    decreases b.len(),
{
    reveal(log_ext);
    if b.len() == a.len() {
    } else {
        let c = b.drop_last();
        assert(log_ext(a, c)) by {
            assert forall|i: int| 0 <= i < a.len() implies c[i] == #[trigger] a[i] by {
                assert(b[i] == a[i]);
            }
        }
        lemma_gots_grow(a, c);
        lemma_none_taken(a, c);
        assert forall|k: int| a.len() <= k < b.len() implies !((#[trigger] b[k]) is Got) by {
            if k < c.len() {
                assert(c[k] == b[k]);
            }
        }
    }
}

proof fn lemma_gots_grow(a: Seq<TlsCall>, b: Seq<TlsCall>)
    requires
        log_ext(a, b),
    ensures
        gots(a) <= gots(b),
    decreases b.len(),
{
    reveal(log_ext);
    if b.len() == a.len() {
        assert(a =~= b);
    } else {
        let c = b.drop_last();
        assert(log_ext(a, c)) by {
            assert forall|i: int| 0 <= i < a.len() implies c[i] == #[trigger] a[i] by {
                assert(b[i] == a[i]);
            }
        }
        lemma_gots_grow(a, c);
    }
}

/// A datagram that gave its life no packet opened had none taken.
proof fn lemma_no_got(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        units[m] is Datagram || units[m] is Pump,
        ending_unit(run[m], run[m + 1], c),
        run[m + 1].slots.contains_key(c),
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        ({
            let (a, b) = (led_of(run, units, m).0.ls[j].acts, led_of(run, units, m + 1).0.ls[j].acts);
            &&& a.is_prefix_of(b)
            &&& forall|t: int| a.len() <= t < b.len() ==> !((#[trigger] b[t]) is Opened)
        }),
    ensures
        none_got(run[m + 1].slots[c].q.log, run[m].slots[c].q.log.len() as int),
{
    hide(server_ok_run);
    let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    let (a, b) = (w.ls[j].acts, w1.ls[j].acts);
    let xs = b.skip(a.len() as int);
    let (p, q) = (run[m].slots[c].q, run[m + 1].slots[c].q);
    lemma_led_heard(h, cfg, run, units, m);
    lemma_led_heard(h, cfg, run, units, m + 1);
    assert(slot_told(run[m].hist, run[m].cfg, w.ls[j], p) && slot_told(run[m + 1].hist, run[m + 1].cfg, w1.ls[j], q)) by {
        reveal(heard_ok);
    }
    assert(norm(raw(run[m].hist, a)) == norm(p.log) && norm(raw(run[m + 1].hist, b)) == norm(q.log)) by {
        reveal(told_by);
    }
    assert(a + xs =~= b);
    assert forall|t: int| 0 <= t < xs.len() implies !((#[trigger] xs[t]) is Opened) by {
        assert(xs[t] == b[a.len() + t]);
    }
    lemma_gots_raw(run[m + 1].hist, run[m].hist, a, xs);
    lemma_gots_norm(raw(run[m + 1].hist, b));
    lemma_gots_norm(raw(run[m].hist, a));
    lemma_gots_norm(q.log);
    lemma_gots_norm(p.log);
    lemma_unit_at(h, cfg, run, units, m);
    assert(unit_ok(run[m], units[m], run[m + 1])) by {
        reveal(crate::judged_run::unit_at);
    }
    crate::acked_run::lemma_ending_logged(run[m], units[m], run[m + 1], c);
    lemma_none_taken(p.log, q.log);
}

/// What the acts `f` of life `j` tell of the connection of slot `c`, open at view `m`.
pub(crate) proof fn lemma_ender_read(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, c: ConnId, x: Addr, j: int, f: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        led_of(run, units, m).0.who.contains_key(c),
        led_of(run, units, m).0.who[c] == j,
        whole_of(run, units, m)[j] == f,
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        tps_as(led_of(run, units, m).0, ls),
        stayed(h, led_of(run, units, m).0, j, x),
    ensures
        counts_seen(h, cfg, ls[j], f, run[m].slots[c], run[m].last_now, x),
{
    lemma_read_counts(h, cfg, run, units, ls, m, c, x);
}

pub proof fn lemma_counts_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: SpecSlot, now: u64, x: Addr)
    requires
        counts_seen(h, cfg, l, a, s, now, x),
    ensures
        homebody(h, a, x),
        time_of(h, a) == now,
        s.addrs.contains_key(0),
{
    reveal(counts_seen);
    reveal(crate::home_pto::seen_all);
    reveal(stands);
    reveal(home_slot);
}

/// Three times the PTO that the unit `m`, which ended it, left.
#[verifier::spinoff_prover]
proof fn lemma_ender_pto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, f: Seq<Act>, m: int, c: ConnId, timed: bool, x: Addr)
    requires
        run_ok(h, cfg, run, units),
        0 <= m < units.len(),
        run[m].slots.contains_key(c) && run[m + 1].slots.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        unit_ended(run[m].slots[c].q, run[m + 1].slots[c].q, run[m].last_now, timed),
        counts_seen(h, cfg, l, f, run[m].slots[c], run[m].last_now, x),
        run[m].slots[c].addrs.contains_key(0),
    ensures
        ({
            let p = run[m + 1].slots[c].q.h3s.conn.v_pto_spec();
            p == u64::MAX || 3 * p >= kept_for(h, cfg, l, f, false)
        }),
{
    let (s, n) = (run[m].slots[c], run[m + 1].slots[c]);
    assert(crate::slot_paths::slot_on_paths(n)) by {
        crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, m + 1);
        reveal(crate::slot_paths::slots_on_paths);
    }
    assert(n.addrs.contains_key(0)) by {
        assert(unit_ok(run[m], units[m], run[m + 1]));
        lemma_zero_kept(run[m], units[m], run[m + 1], c);
    }
    reveal(unit_ended);
    lemma_pto_left(h, cfg, l, f, s, n, run[m].last_now, x);
}

/// The acts of life `j`, `f` before the unit `m` that ended it and `g` after, say the same of how long it is kept.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_ender_like(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, l: Life, m: int, i: int, c: ConnId, v: int, x: Addr, j: int, f: Seq<Act>, g: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        i <= units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who[c] == j,
        last_word(led_of(run, units, i).0.ls[j].acts, v, led_of(run, units, m).0.ls[j].acts.len()),
        f == whole_of(run, units, m)[j],
        g == whole_of(run, units, m + 1)[j],
        homebody(h, f, x),
        homebody(h, led_of(run, units, m + 1).0.ls[j].acts, x),
    ensures
        said_like(h, cfg, l, f, g, x),
{
    lemma_ender(h, cfg, run, units, m, i, c, v);
    assert(run[m + 1].slots.contains_key(c));
    assert(led_of(run, units, m).0.ls[j].acts.len() > 0) by {
        lemma_idled(h, cfg, run, units, m);
        reveal(idled_at);
    }
    lemma_ender_acts(h, cfg, run, units, m, c, l, x);
}

/// Slot `c` holds life `j` before and after the unit that ended its connection.
pub proof fn lemma_ender_who(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, v: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        i <= units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who[c] == j,
        last_word(led_of(run, units, i).0.ls[j].acts, v, led_of(run, units, m).0.ls[j].acts.len()),
    ensures
        led_of(run, units, m).0.who.contains_key(c) && led_of(run, units, m).0.who[c] == j,
        led_of(run, units, m + 1).0.who.contains_key(c) && led_of(run, units, m + 1).0.who[c] == j,
        run[m + 1].slots.contains_key(c),
        unit_ended(run[m].slots[c].q, run[m + 1].slots[c].q, run[m].last_now, times_out(run[m], units[m], run[m + 1], c)),
{
    lemma_ender(h, cfg, run, units, m, i, c, v);
}

/// The end `end_of` says, over the acts.
proof fn lemma_end_sum(h: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, g: Seq<Act>, p: u64, t: u64, x: Addr)
    requires
        said_like(h, cfg, l, f, g, x),
        p == u64::MAX || 3 * p >= kept_for(h, cfg, l, f, false),
        time_of(h, f) == t,
    ensures
        p == u64::MAX || t + 3 * p >= time_of(h, g) + kept_for(h, cfg, l, g, false),
        time_of(h, g) == t,
{
    reveal(said_like);
}

/// That end is no sooner than three times the PTO that the whole acts `g` tell, from the time of the unit.
#[verifier::spinoff_prover]
pub proof fn lemma_end_late(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, i: int, c: ConnId, v: int, x: Addr, j: int, g: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        i <= units.len(),
        ends_unit(run, m, i, c),
        run[m].slots.contains_key(c),
        led_of(run, units, i).0.who[c] == j,
        last_word(led_of(run, units, i).0.ls[j].acts, v, led_of(run, units, m).0.ls[j].acts.len()),
        g == whole_of(run, units, m + 1)[j],
        tps_as(led_of(run, units, m).0, ls),
        stayed(h, led_of(run, units, m).0, j, x),
        homebody(h, led_of(run, units, m + 1).0.ls[j].acts, x),
    ensures
        run[m + 1].slots[c].q.h3s.conn.v_pto_spec() == u64::MAX || end_of(run, m, c) >= time_of(h, g) + kept_for(h, cfg, ls[j], g, false),
        time_of(h, g) == run[m].last_now,
{
    let f = whole_of(run, units, m)[j];
    let (s, p) = (run[m].slots[c], run[m + 1].slots[c].q.h3s.conn.v_pto_spec());
    lemma_ender_who(h, cfg, run, units, m, i, c, v, j);
    lemma_ender_read(h, cfg, run, units, ls, m, c, x, j, f);
    lemma_counts_told(h, cfg, ls[j], f, s, run[m].last_now, x);
    lemma_ender_like(h, cfg, run, units, ls[j], m, i, c, v, x, j, f, g);
    lemma_ender_pto(h, cfg, run, units, ls[j], f, m, c, times_out(run[m], units[m], run[m + 1], c), x);
    lemma_end_sum(h, cfg, ls[j], f, g, p, run[m].last_now, x);
}

/// A slot keeps path 0's address.
#[verifier::spinoff_prover]
pub proof fn lemma_zero_kept(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].addrs.contains_key(0),
    ensures
        new.slots[c].addrs.contains_key(0),
{
    if u is Datagram && new.slots[c].addrs != old.slots[c].addrs {
        let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
        assert(dispatch_ok(old, d, from, now, rnd, new));
        assert(route_spec(old.route, d) == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new));
        let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
            path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
    }
}

} // verus!

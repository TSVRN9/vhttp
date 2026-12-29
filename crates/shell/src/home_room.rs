//! No probe timeout expires while the amplification limit lets nothing go to the client (`master::probe_let`; RFC 9002 §6.2.2.1, RFC 9000
//! §8.1; master clause B7), of the whole lives of a run: the timer's environment has a space that is not blocked, so the active path has
//! room by its history (`quic::conn::let_out`), and that history is the acts' (`amps::amps_told`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::acked_run::lemma_acks_count;
use crate::exact::*;
use crate::fated::*;
use crate::heard::*;
use crate::came::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::outs::*;
use crate::wrote::*;
use crate::home::*;
use crate::home_ack::*;
use crate::home_log::*;
use crate::home_run::*;
use crate::home_unit::*;
use crate::decided::{agrees, all_judged, sent_by};
use crate::judged_run::*;
use crate::master::*;
use crate::recs::*;
use crate::strip::*;
#[cfg(verus_keep_ghost)]
use crate::judged_run::{ends_here, lemma_ends_shape, lemma_put_shape};
#[cfg(verus_keep_ghost)]
use crate::woven::end_ld;
use crate::theorem::*;
use crate::woven::*;
use quic::api::recovery::AckTp;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{rtt_init, sp};
#[cfg(verus_keep_ghost)]
use quic::api_spec::evict::path_slot;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::lemma_sents_grow;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_named::{acks, lemma_nameds_on, nameds};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::*;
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


use crate::home_rtt::*;
use crate::home_tally::*;
use crate::home_wait::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::rtt_base;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::given_up;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_last::{by_last, lemma_sized, past, theorem_last_sent, timed, timed_in};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_thm::{in_order, lemma_flight};
use vstd::arithmetic::power2::pow2;

use crate::home_pto::*;
use crate::woven::step_acts;
use crate::late::*;
use crate::outs::*;
use crate::recovered::*;
use crate::ruling::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fired::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_gone::{lemma_calm_count, paired};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_late::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_by, LdCause};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sane::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::rec_at::rec_at as rec_now;
use quic::api::ld_timer::LdEnv;
use quic::api_spec::h3s_view::SpecH3Server;

use crate::amps::{amp_told, amps_told, lemma_amps_upto, lemma_owner_on, lemma_path_valid, lemma_recv_more, path_counts, recv_by, slot_amp};
use crate::blind::{lemma_blind_to, lemma_blind_valid};
use crate::home_fired::*;
#[cfg(verus_keep_ghost)]
use quic::amp::{has_room, recv_sum, sent_sum, validated_in};
#[cfg(verus_keep_ghost)]
use quic::api::ld_timer::{rfc_earlier, rfc_pto_time, rfc_pto_time_and_space};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_heard::{tr, tr_grew};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_run::run_may;
#[cfg(verus_keep_ghost)]
use quic::conn::let_out;

verus! {

/// `probe_let` of a client at `x`, by the datagrams that `o` gives life `j`.
pub open spec fn roomy(h: Seq<Ev>, o: Map<int, int>, j: int, a: Seq<Act>, x: Addr) -> bool {
    validated(h, a, x) || bytes_to(h, a, x) < 3 * recv_by(h, o, j, turn_end(h, a) as int, x)
}

/// ... before every probe timeout.
#[verifier::opaque]
pub open spec fn all_roomy(h: Seq<Ev>, o: Map<int, int>, j: int, a: Seq<Act>, x: Addr) -> bool {
    forall|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Pto ==> roomy(h, o, j, a.take(i), x)
}

proof fn lemma_roomy_on(h: Seq<Ev>, o: Map<int, int>, j: int, b: Seq<Act>, g: Seq<Act>, x: Addr)
    requires
        all_roomy(h, o, j, b, x),
        still_on(b, g),
    ensures
        all_roomy(h, o, j, g, x),
{
    reveal(all_roomy);
    assert forall|i: int| 0 <= i < g.len() && (#[trigger] g[i]) is Pto implies roomy(h, o, j, g.take(i), x) by {
        assert(i < b.len());
        assert(g.take(b.len() as int)[i] == g[i]);
        assert(b[i] == g[i]);
        assert(g.take(i) =~= b.take(i));
    }
}

/// Recovery's acts change nothing of it.
proof fn lemma_roomy_strip(h: Seq<Ev>, o: Map<int, int>, j: int, a: Seq<Act>, b: Seq<Act>, x: Addr)
    requires
        strip(a) == strip(b),
        starts(a) && starts(b),
        roomy(h, o, j, a, x),
    ensures
        roomy(h, o, j, b, x),
{
    hide(validated);
    lemma_blind(h, a);
    lemma_blind(h, b);
    lemma_blind_to(h, a, x);
    lemma_blind_to(h, b, x);
    if validated(h, a, x) {
        lemma_blind_valid(h, a, b, x);
    }
}

proof fn lemma_clock_after(h: Seq<Ev>, t: int)
    ensures
        t < next_clock(h, t),
    decreases h.len() - t,
{
    if t + 1 < h.len() && !(h[t + 1] is Clock) {
        lemma_clock_after(h, t + 1);
    }
}

/// With no clock read between them, the next one is no earlier.
proof fn lemma_next_clock(h: Seq<Ev>, t: int, n: int)
    requires
        0 <= t < n <= h.len(),
        forall|b: int| t < b < n ==> !(#[trigger] h[b] is Clock),
    ensures
        n <= next_clock(h, t),
    decreases n - t,
{
    lemma_clock_after(h, t);
    if t + 1 < n {
        lemma_next_clock(h, t + 1, n);
    }
}

/// The turn that a life of a view is in has not ended.
pub proof fn lemma_turn_on(h: Seq<Ev>, s: SpecServer, w: World, j: int)
    requires
        world_ok(s, w),
        s.hist.is_prefix_of(h),
        0 <= j < w.ls.len(),
        !crate::lives::over(w.ls[j]),
    ensures
        s.hist.len() <= turn_end(h, w.ls[j].acts),
        turn_end(h, w.ls[j].acts) <= h.len(),
{
    let (l, n) = (w.ls[j], s.hist.len() as int);
    lemma_gone_here(s.hist, w.owner, l, j);
    if let Some(t) = last_tick(l.acts) {
        assert(last_read(l.acts) == t);
        assert forall|b: int| t < b < n implies !(#[trigger] h[b] is Clock) by {
            assert(h[b] == s.hist[b]);
        }
        lemma_next_clock(h, t, n);
        lemma_clock_in(h, t);
    }
}

proof fn lemma_clock_in(h: Seq<Ev>, t: int)
    requires
        0 <= t < h.len(),
    ensures
        next_clock(h, t) <= h.len(),
    decreases h.len() - t,
{
    if t + 1 < h.len() && !(h[t + 1] is Clock) {
        lemma_clock_in(h, t + 1);
    }
}

/// `amps_told` at every view.
proof fn lemma_amps_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= units.len(),
    ensures
        amps_told(h, run[i], led_of(run, units, i).0),
{
    hide(server_ok_run);
    lemma_run_is(h, cfg, run, units);
    lemma_amps_upto(h, cfg, run, units, i);
}

proof fn lemma_run_is(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
    ensures
        run_ok(h, cfg, run, units),
{
}

/// Where a path with room by its history leads, the acts have room.
proof fn lemma_path_roomy(h: Seq<Ev>, o: Map<int, int>, o2: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>, x: Addr, e: LdEnv)
    requires
        amp_told(h, o, j, n, a, q, m),
        one_addr(m, 0, x),
        o.submap_of(o2),
        0 <= n <= turn_end(h, a) <= h.len(),
        let_out(q.h3s.conn, e),
        exists|i: int| 0 <= i < 3 && !#[trigger] e.blocked[i],
    ensures
        roomy(h, o2, j, a, x),
{
    hide(validated);
    reveal(let_out);
    let ps = q.h3s.conn.paths.paths;
    assert(forall|r: PathId| #[trigger] ps.has(r) ==> m.contains_key(r) && path_counts(h, o, j, n, a, tr(ps, r), m[r])) by {
        reveal(amp_told);
        assert forall|r: PathId| #[trigger] ps.has(r) implies m.contains_key(r) by {
            assert(ps.ever(r));
        }
    }
    let p = choose|p: PathId| #[trigger] ps.has(p) && path_slot(p) == e.active && has_room(tr(ps, p)) && run_may(tr(ps, p));
    assert(m.contains_key(p));
    assert(m[p] == x);
    if validated_in(tr(ps, p)) {
        lemma_path_valid(h, o, j, n, a, q, m, p, tr(ps, p));
    } else {
        assert(path_counts(h, o, j, n, a, tr(ps, p), m[p]));
        lemma_recv_more(h, o, o2, j, n, turn_end(h, a) as int, x);
    }
}

/// A PTO has a space that is not blocked.
proof fn lemma_unblocked(r: LdRun, e: LdEnv, t: u64, i: int)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        r.steps[i].act == (LdAct::Pto { e, t }),
    ensures
        exists|k: int| 0 <= k < 3 && !#[trigger] e.blocked[k],
{
    let k = lemma_pto_some(r, r, e, t, i);
    let v = r.at(i).v;
    if rfc_pto_time(v, e, PacketKind::Initial) is Some {
        assert(!e.blocked[sp(PacketKind::Initial)]);
    } else if rfc_pto_time(v, e, PacketKind::Handshake) is Some {
        assert(!e.blocked[sp(PacketKind::Handshake)]);
    } else {
        assert(rfc_pto_time(v, e, PacketKind::OneRtt) is Some);
        assert(!e.blocked[sp(PacketKind::OneRtt)]);
    }
}

/// The timer's steps, by the slot before them.
#[verifier::spinoff_prover]
proof fn lemma_timer_roomy(h: Seq<Ev>, o: Map<int, int>, j: int, s: SpecQuicServer, n: SpecSlot, a: Seq<Act>, b: Seq<Act>, xs: Seq<Act>, tx: bool, x: Addr, e: LdEnv)
    requires
        all_roomy(h, o, j, a, x),
        a.len() > 0 && starts(a) && starts(b),
        strip(a) == strip(b),
        timed_by(s, n.q, e),
        ld_ok(n.q.h3s.conn.ld),
        (exists|i: int| 0 <= i < 3 && !#[trigger] e.blocked[i]) ==> roomy(h, o, j, b, x),
    ensures
        all_roomy(h, o, j, woven(n.q.h3s.conn.ld, n.addrs, tx, s.h3s.conn.ld.steps.len() as int, a, xs), x),
{
    hide(validated);
    let (p, r) = (s.h3s.conn.ld, n.q.h3s.conn.ld);
    let (i0, z, t) = (p.steps.len() as int, r.steps.len() as int, n.q.h3s.conn.now);
    let ys = run_acts(r, n.addrs, i0, z);
    let g = a + ys;
    lemma_timer_acts(p, r, e, t);
    lemma_woven_timed(r, n.addrs, tx, i0, a, xs);
    crate::woven::lemma_steps_rec(r, n.addrs, i0, z);
    assert(all_roomy(h, o, j, g, x)) by {
        reveal(all_roomy);
        assert forall|v: int| 0 <= v < g.len() && (#[trigger] g[v]) is Pto implies roomy(h, o, j, g.take(v), x) by {
            if v < a.len() {
                assert(a[v] == g[v]);
                assert(g.take(v) =~= a.take(v));
            } else {
                let w = v - a.len();
                assert(ys[w] == g[v]);
                let i = lemma_run_pto(r, n.addrs, i0, z, w);
                assert(r.steps[i].act == (LdAct::Pto { e, t })) by {
                    reveal(ld_by);
                    assert(quic::api_spec::ld_run::caused(LdCause::Timer { e, t }, r.steps[i].act));
                }
                lemma_unblocked(r, e, t, i);
                let us = ys.take(w);
                assert(g.take(v) =~= a + us);
                assert forall|m: int| 0 <= m < us.len() implies is_rec(#[trigger] us[m]) by {
                    assert(us[m] == ys[m]);
                }
                crate::woven::lemma_strip_add(a, us);
                assert(join(a, us) == a + us);
                lemma_roomy_strip(h, o, j, b, a + us, x);
            }
        }
    }
    lemma_put_all_still(g, xs);
    lemma_roomy_on(h, o, j, g, put_all(g, xs), x);
}

/// What the timer of a unit went by.
proof fn lemma_slot_roomy(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr, o: Map<int, int>, e: LdEnv)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i).0.owner.submap_of(o),
        one_addr(run[i].slots[c].addrs, 0, x),
        let_out(run[i].slots[c].q.h3s.conn, e),
        exists|k: int| 0 <= k < 3 && !#[trigger] e.blocked[k],
    ensures
        ({
            let w = led_of(run, units, i).0;
            roomy(h, o, w.who[c], w.ls[w.who[c]].acts, x)
        }),
{
    hide(server_ok_run);
    let (s, w) = (run[i], led_of(run, units, i).0);
    let j = w.who[c];
    lemma_amps_at(h, cfg, run, units, i);
    lemma_viewed_seen(h, cfg, run, units, i);
    assert(world_ok(s, w) && s.hist.is_prefix_of(h)) by {
        reveal(view_good);
    }
    lemma_turn_on(h, s, w, j);
    assert(slot_amp(h, s, w, c)) by {
        reveal(amps_told);
    }
    lemma_path_roomy(h, w.owner, o, j, s.hist.len() as int, w.ls[j].acts, s.slots[c].q, s.slots[c].addrs, x, e);
}

pub proof fn lemma_has_rs(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= units.len(),
        led_of(run, units, i).0.who.contains_key(c),
    ensures
        run[i].slots[c].q.h3s.conn.rs is Some,
{
    hide(server_ok_run);
    lemma_amps_at(h, cfg, run, units, i);
    lemma_told_rs(h, run[i], led_of(run, units, i).0, c);
}

proof fn lemma_told_rs(h: Seq<Ev>, s: SpecServer, w: World, c: ConnId)
    requires
        amps_told(h, s, w),
        w.who.contains_key(c),
    ensures
        s.slots[c].q.h3s.conn.rs is Some,
{
    assert(slot_amp(h, s, w, c)) by {
        reveal(amps_told);
    }
    reveal(amp_told);
}

/// What the timer's steps start from.
proof fn lemma_before_roomy(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr, o: Map<int, int>, e: LdEnv)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        led_of(run, units, i).0.owner.submap_of(o),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        let_out(run[i].slots[c].q.h3s.conn, e),
    ensures
        ({
            let (w, j) = (led_of(run, units, i).0, led_of(run, units, i).0.who[c]);
            let (a, b) = (whole_of(run, units, i)[j], w.ls[j].acts);
            &&& strip(a) == strip(b) && starts(a) && starts(b) && a.len() > 0
            &&& (exists|k: int| 0 <= k < 3 && !#[trigger] e.blocked[k]) ==> roomy(h, o, j, b, x)
        }),
{
    hide(server_ok_run);
    lemma_whole_at(h, cfg, run, units, i, c, x);
    if exists|k: int| 0 <= k < 3 && !#[trigger] e.blocked[k] {
        lemma_slot_roomy(h, cfg, run, units, i, c, x, o, e);
    }
}

proof fn lemma_sub_trans(a: Map<int, int>, b: Map<int, int>, c: Map<int, int>)
    requires
        a.submap_of(b),
        b.submap_of(c),
    ensures
        a.submap_of(c),
{
    assert forall|k: int| #[trigger] a.dom().contains(k) implies c.dom().contains(k) && a[k] == c[k] by {
        assert(b.dom().contains(k));
    }
}

/// What a life's owner has it keeps.
pub proof fn lemma_owner_up(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        led_of(run, units, i).0.owner.submap_of(led_of(run, units, i + 1).0.owner),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_unit_at(h, cfg, run, units, i);
    assert(world_ok(old, w)) by {
        reveal(unit_at);
    }
    assert(crate::amps::acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    lemma_owner_on(old, u, new, w);
}

/// Any unit, of a slot that was there and is open.
#[verifier::spinoff_prover]
proof fn lemma_unit_roomy(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr, o: Map<int, int>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i + 1).0.who[c], x),
        led_of(run, units, i).0.owner.submap_of(o),
        all_roomy(h, o, led_of(run, units, i).0.who[c], whole_of(run, units, i)[led_of(run, units, i).0.who[c]], x),
    ensures
        ({
            let j = led_of(run, units, i + 1).0.who[c];
            all_roomy(h, o, j, whole_of(run, units, i + 1)[j], x)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w.who[c];
    let (a, s, n) = (fs[j], old.slots[c], new.slots[c]);
    let (e, r) = (s.q.h3s.conn.ld, n.q.h3s.conn.ld);
    let z = e.steps.len() as int;
    lemma_unit_at(h, cfg, run, units, i);
    lemma_cfg_upto(h, cfg, run, units, i);
    lemma_seen_at(h, cfg, run, units, i);
    lemma_same_who(h, old, u, new, w, w2, c);
    lemma_unit_before(h, old, u, new, w, w2, c);
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    lemma_next_woven(h, old, u, new, w, w2, fs, c, x);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    assert(whole_of(run, units, i + 1)[j] == woven(r, n.addrs, u is Transmit, z, a, xs));
    assert(ld_ok(r) && 0 <= z <= r.steps.len()) by {
        reveal(starts_at);
    }
    assert(unit_ok(old, u, new) && unit_turn(old, u) && world_ok(old, w) && grows(w.ls, w2.ls)) by {
        reveal(unit_at);
    }
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    if hears(old, u, new, c) {
        lemma_has_rs(h, cfg, run, units, i, c);
        lemma_heard_ran(old, u, new, c);
        lemma_woven_still(r, n.addrs, u is Transmit, z, a, xs);
        lemma_roomy_on(h, o, j, a, woven(r, n.addrs, u is Transmit, z, a, xs), x);
    } else {
        lemma_unit_quiet(old, u, new, c);
        reveal(fired_right);
        if unfired(r, z) {
            lemma_woven_still(r, n.addrs, u is Transmit, z, a, xs);
            lemma_roomy_on(h, o, j, a, woven(r, n.addrs, u is Transmit, z, a, xs), x);
        } else {
            let env = choose|env: LdEnv| #[trigger] timed_by(s.q, n.q, env);
            lemma_stayed_back(h, old, u, new, w, w2, j, x);
            lemma_before_roomy(h, cfg, run, units, i, c, x, o, env);
            lemma_timer_roomy(h, o, j, s.q, n, a, w.ls[j].acts, xs, u is Transmit, x, env);
        }
    }
}

/// The whole life of a slot that is open, whose client stayed.
#[verifier::spinoff_prover]
proof fn lemma_whole_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
    ensures
        ({
            let (w, j) = (led_of(run, units, i).0, led_of(run, units, i).0.who[c]);
            let a = whole_of(run, units, i)[j];
            strip(a) == strip(w.ls[j].acts) && starts(a) && starts(w.ls[j].acts) && a.len() > 0
        }),
        one_addr(run[i].slots[c].addrs, 0, x),
{
    hide(server_ok_run);
    let w = led_of(run, units, i).0;
    lemma_viewed(h, cfg, w.ls, run, units, i, c, x);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    lemma_viewed_seen(h, cfg, run, units, i);
    assert(world_ok(run[i], w)) by {
        reveal(view_good);
    }
    reveal(home_slot);
    reveal(wholes);
}

/// At every view, of a life whose client stayed.
#[verifier::spinoff_prover]
pub proof fn lemma_roomy_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, x: Addr, o: Map<int, int>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        0 <= j < led_of(run, units, k).0.ls.len(),
        stayed(h, led_of(run, units, k).0, j, x),
        led_of(run, units, k).0.owner.submap_of(o),
    ensures
        all_roomy(h, o, j, whole_of(run, units, k)[j], x),
    decreases k,
{
    hide(server_ok_run);
    let w2 = led_of(run, units, k).0;
    if k == 0 {
        assert(false);
    } else {
        let i = k - 1;
        let (old, u, new) = (run[i], units[i], run[k]);
        let (w, fs) = (led_of(run, units, i).0, whole_of(run, units, i));
        lemma_unit_at(h, cfg, run, units, i);
        assert(world_ok(old, w) && world_ok(new, w2) && grows(w.ls, w2.ls)) by {
            reveal(unit_at);
        }
        assert(acts_as(w2, acts_next(old, u, new, w))) by {
            reveal(led_next);
        }
        lemma_owner_up(h, cfg, run, units, i);
        lemma_sub_trans(w.owner, w2.owner, o);
        if j < w.ls.len() {
            lemma_stayed_back(h, old, u, new, w, w2, j, x);
            lemma_roomy_upto(h, cfg, run, units, i, j, x, o);
        }
        if ends_here(old, u, new, w2, j) {
            let c = leader(w2, j);
            lemma_ends_shape(h, old, u, new, w, w2, fs, j);
            let z = old.slots[c].q.h3s.conn.ld.steps.len() as int;
            let r = end_ld(old, u->Transmit_now, new, c);
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            assert(all_roomy(h, o, j, fs[j], x));
            lemma_woven_still(r, new.slots[c].addrs, true, z, fs[j], xs);
            lemma_roomy_on(h, o, j, fs[j], woven(r, new.slots[c].addrs, true, z, fs[j], xs), x);
        } else if crate::ending_heard::cuts_here(old, u, new, w2, j) {
            let c = leader(w2, j);
            crate::ending_heard::lemma_cuts_shape(h, old, u, new, w, w2, fs, j);
            let z = old.slots[c].q.h3s.conn.ld.steps.len() as int;
            let r = cut_ld(old, u->Datagram_now, new, c);
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            assert(all_roomy(h, o, j, fs[j], x));
            crate::home_fired::lemma_cut_rx(h, old, u, new, w, w2, j, x);
            lemma_woven_still(r, new.slots[c].addrs, false, z, fs[j], xs);
            lemma_roomy_on(h, o, j, fs[j], woven(r, new.slots[c].addrs, false, z, fs[j], xs), x);
        } else if led(w2, j) && new.slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open {
            let c = leader(w2, j);
            if w.who.contains_key(c) {
                lemma_same_who(h, old, u, new, w, w2, c);
                lemma_unit_roomy(h, cfg, run, units, i, c, x, o);
            } else {
                lemma_born_roomy(h, cfg, run, units, i, c, x, o);
            }
        } else {
            let (b, n) = if j < w.ls.len() { (fs[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
            let xs = w2.ls[j].acts.skip(n);
            lemma_put_shape(old, u, new, w, w2, fs, j);
            assert(whole_of(run, units, k)[j] == put_all(b, xs));
            assert(all_roomy(h, o, j, b, x)) by {
                if j >= w.ls.len() {
                    reveal(all_roomy);
                }
            }
            lemma_put_all_still(b, xs);
            lemma_roomy_on(h, o, j, b, put_all(b, xs), x);
        }
    }
}

/// A slot that the datagram made.
#[verifier::spinoff_prover]
proof fn lemma_born_roomy(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr, o: Map<int, int>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        !led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i + 1).0.who[c], x),
    ensures
        ({
            let j = led_of(run, units, i + 1).0.who[c];
            all_roomy(h, o, j, whole_of(run, units, i + 1)[j], x)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w2.who[c];
    let (n, e) = (new.slots[c], Seq::<Act>::empty());
    let r = n.q.h3s.conn.ld;
    lemma_unit_at(h, cfg, run, units, i);
    lemma_cfg_upto(h, cfg, run, units, i);
    lemma_seen_at(h, cfg, run, units, i);
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    let ss = lemma_born_place(h, old, u, new, w, w2, c, x);
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    lemma_next_woven(h, old, u, new, w, w2, fs, c, x);
    assert(ld_ok(r)) by {
        reveal(starts_at);
    }
    let m = lemma_born_ran(h, old, u, new, w, w2, c);
    assert(unfired(r, 0)) by {
        reveal(paired);
        reveal(unfired);
    }
    let xs = w2.ls[j].acts.skip(0);
    lemma_woven_still(r, n.addrs, u is Transmit, 0, e, xs);
    assert(all_roomy(h, o, j, e, x)) by {
        reveal(all_roomy);
    }
    lemma_roomy_on(h, o, j, e, woven(r, n.addrs, u is Transmit, 0, e, xs), x);
}

/// What `o` gives the life is what came for it.
proof fn lemma_recv_came(h: Seq<Ev>, o: Map<int, int>, l: Life, j: int, n: int, x: Addr)
    requires
        forall|at: int| #[trigger] o.contains_key(at) && o[at] == j && 0 <= at < h.len() && h[at] is Recv ==> came_for(h, l, at),
    ensures
        recv_by(h, o, j, n, x) <= bytes_for(h, l, n as nat, x),
    decreases n,
{
    if 0 < n <= h.len() {
        lemma_recv_came(h, o, l, j, n - 1, x);
    }
}

/// `probes_let` of a life whose acts are these.
pub proof fn lemma_probes_let(h: Seq<Ev>, cfg: SpecConfig, l: Life, o: Map<int, int>, j: int, x: Addr)
    requires
        all_roomy(h, o, j, l.acts, x),
        homebody(h, l.acts, x),
        l.acts.len() > 0 ==> l.acts[0] is Opened || l.acts[0] is Refused,
        forall|at: int| #[trigger] o.contains_key(at) && o[at] == j && 0 <= at < h.len() && h[at] is Recv ==> came_for(h, l, at),
    ensures
        probes_let(h, cfg, l),
{
    hide(validated);
    reveal(probes_let);
    reveal(all_roomy);
    assert forall|i: int| 0 <= i < l.acts.len() && (#[trigger] l.acts[i]) is Pto implies probe_let(h, cfg, l, l.acts.take(i)) by {
        let a = l.acts.take(i);
        assert(i > 0);
        assert(a[0] == l.acts[0]);
        assert(a.is_prefix_of(l.acts)) by {
            assert(l.acts.take(a.len() as int) =~= a);
        }
        lemma_home_take(h, a, l.acts, x);
        lemma_home_path(h, cfg, l, a, x);
        lemma_recv_came(h, o, l, j, turn_end(h, a) as int, x);
    }
}

} // verus!

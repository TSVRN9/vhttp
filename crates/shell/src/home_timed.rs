//! When the steps of a unit declare a loss or take the news of an ACK frame: at the clock's last reading (`on_time`; RFC 9002 A.7, A.9), of a run
//! whose client stays.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::home_near::*;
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
use quic::api_spec::rec_at::rec_at;
use quic::route::{CidUpdate, ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quictls::api::{qs_count_step, qs_end_step, qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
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
use quic::api_spec::ld_marks::unmarked;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_by, LdCause};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sane::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::rec_at::rec_at as rec_now;
use quic::api::ld_timer::LdEnv;
use quic::api_spec::h3s_view::SpecH3Server;

use crate::home_fired::*;
use crate::home_lots::on_time;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_heard::did_one;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_heard::ld_ack;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_late::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::caused;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_heard::lemma_heard_one_grew;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_floor::lemma_did_len;

verus! {

/// Each loss pass and each reset of the backoff from step `i` on is at `t`.
#[verifier::opaque]
pub open spec fn timed_from(r: LdRun, i: int, t: u64) -> bool {
    forall|v: int| i <= v < r.steps.len() ==> on_time((#[trigger] r.steps[v]).act, t)
}

proof fn lemma_timed_cat(o: LdRun, m: LdRun, n: LdRun, i: int, t: u64)
    requires
        0 <= i,
        m.grew(o),
        n.grew(m),
        timed_from(m, i, t),
        timed_from(n, m.steps.len() as int, t),
    ensures
        n.grew(o),
        timed_from(n, i, t),
{
    lemma_grew_trans(o, m, n);
    lemma_steps_kept(o, m, n);
    reveal(timed_from);
    assert forall|v: int| i <= v < n.steps.len() implies on_time((#[trigger] n.steps[v]).act, t) by {
        if v < m.steps.len() {
            if v >= 0 {
                lemma_same_step_of(m, n, v);
            }
        }
    }
}

proof fn lemma_same_step_of(m: LdRun, n: LdRun, v: int)
    requires
        n.grew(m),
        0 <= v < m.steps.len(),
    ensures
        n.steps[v] == m.steps[v],
{
    reveal(LdRun::grew);
    let o = m.steps.len() as int;
    assert(n.steps.subrange(0, o) == m.steps);
    assert(n.steps.subrange(0, o)[v] == n.steps[v]);
}

proof fn lemma_idle_timed(o: LdRun, n: LdRun, t: u64)
    requires
        ld_idle(o, n),
    ensures
        n.grew(o),
        timed_from(n, o.steps.len() as int, t),
{
    lemma_idle_grew(o, n);
    reveal(ld_idle);
    reveal(timed_from);
    assert forall|v: int| o.steps.len() <= v < n.steps.len() implies on_time((#[trigger] n.steps[v]).act, t) by {
        assert(no_frames(n.steps[v].act));
    }
}

/// An ACK frame's steps.
proof fn lemma_ack_timed(o: LdRun, n: LdRun, k: PacketKind, a: quic::ack::SpecAck, t: u64, mad: u64)
    requires
        ld_ack(o, n, k, a, t, mad),
    ensures
        n.grew(o),
        timed_from(n, o.steps.len() as int, t),
{
    reveal(ld_ack);
    reveal(ld_by);
    let (m, q) = choose|m: LdRun, q: u64| #[trigger] ld_by(m, n, LdCause::Ack { k, a, now: t, q, mad }) && did_one(o, m, LdAct::Named { k, largest: a.largest });
    let c = LdCause::Ack { k, a, now: t, q, mad };
    lemma_heard_one_grew(o, m, LdAct::Named { k, largest: a.largest });
    lemma_did_len(o, m, LdAct::Named { k, largest: a.largest });
    reveal(timed_from);
    assert forall|v: int| m.steps.len() <= v < n.steps.len() implies on_time((#[trigger] n.steps[v]).act, t) by {
        assert(caused(c, n.steps[v].act));
    }
    lemma_timed_cat(o, m, n, o.steps.len() as int, t);
}

proof fn lemma_frames_timed(o: LdRun, n: LdRun, xs: Seq<(PacketKind, SpecFrame)>, now: u64, tp: AckTp)
    requires
        ld_ok(n),
        ld_frames(o, n, xs, now, tp),
        forall|i: int| 0 <= i < xs.len() ==> !((#[trigger] xs[i]).1 is PathResponse),
        n.now_state().clock <= now,
    ensures
        n.grew(o),
        timed_from(n, o.steps.len() as int, now),
    decreases xs.len(),
{
    reveal_with_fuel(ld_frames, 1);
    let i = o.steps.len() as int;
    if xs.len() == 0 {
        lemma_idle_timed(o, n, now);
    } else {
        let ys = xs.drop_last();
        let (a, b) = choose|a: LdRun, b: LdRun| ld_frames(o, a, ys, now, tp) && #[trigger] ld_frame(a, b, xs.last(), now, tp) && ld_idle(b, n);
        lemma_frames_grew(o, a, ys, now, tp);
        lemma_frame_grew(a, b, xs.last(), now, tp);
        lemma_idle_timed(b, n, now);
        lemma_prefix_ok(b, n);
        lemma_prefix_ok(a, b);
        assert forall|i: int| 0 <= i < ys.len() implies !((#[trigger] ys[i]).1 is PathResponse) by {
            assert(ys[i] == xs[i]);
        }
        lemma_frames_timed(o, a, ys, now, tp);
        assert(!(xs[xs.len() - 1].1 is PathResponse));
        if let SpecFrame::Ack(f) = xs.last().1 {
            lemma_ack_timed(a, b, xs.last().0, f, clamped(now, a.now_state().clock), tp.mad);
        } else {
            assert(b == a);
            reveal(timed_from);
        }
        lemma_timed_cat(o, a, b, i, now);
        lemma_timed_cat(o, b, n, i, now);
    }
}

/// The packets heard.
pub proof fn lemma_ran_timed(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, now: u64)
    requires
        ld_ok(n),
        log_ran(o, n, b, i, now),
        forall|k: int| i <= k < b.len() && (#[trigger] b[k]) is Got ==> no_reply(b[k]->Got_p.frames),
        n.now_state().clock <= now,
    ensures
        n.grew(o),
        timed_from(n, o.steps.len() as int, now),
    decreases b.len(),
{
    reveal_with_fuel(log_ran, 1);
    if b.len() <= i {
        lemma_idle_timed(o, n, now);
    } else {
        let a = b.drop_last();
        let m = choose|m: LdRun| log_ran(o, m, a, i, now) && #[trigger] entry_ran(m, n, a, b.last(), now);
        assert forall|k: int| i <= k < a.len() && (#[trigger] a[k]) is Got implies no_reply(a[k]->Got_p.frames) by {
            assert(a[k] == b[k]);
        }
        let e = b[b.len() - 1];
        if e is Got {
            let p = e->Got_p;
            let xs = of_kind(p.kind, p.frames);
            assert forall|v: int| 0 <= v < xs.len() implies !((#[trigger] xs[v]).1 is PathResponse) by {
                assert(!(p.frames[v] is PathResponse));
            }
            lemma_frames_timed(m, n, xs, now, ack_tp_in(a.take(e->Got_seen as int)));
        } else {
            lemma_idle_timed(m, n, now);
        }
        lemma_prefix_ok(m, n);
        lemma_ran_timed(o, m, a, i, now);
        lemma_timed_cat(o, m, n, o.steps.len() as int, now);
    }
}

/// A slot that took no packet: a loss is the timer's, by its reading of the clock.
#[verifier::spinoff_prover]
proof fn lemma_quiet_timed(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, t: u64)
    requires
        unit_ok(old, u, new),
        !hears(old, u, new, c),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        u matches Unit::Timer { now, .. } ==> t == clamped(now, old.slots[c].q.h3s.conn.now),
    ensures
        lost_right(new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int, t),
{
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    let o = a.h3s.conn.ld.steps.len() as int;
    lemma_late_none(a.h3s.conn.ld, o, t);
    reveal(hears);
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            assert(dispatch_ok(old, d, from, now, rnd, new));
            match shell_route(old, d, from) {
                SpecRoute::Reset(e) if e == c => {
                    let tail = d.subrange(d.len() - 16, d.len() as int);
                    let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(a, tail, now, b, ev);
                    lemma_went_reset(a, tail, now, b, ev);
                },
                SpecRoute::NewInitial => {
                    assert(initial_ok(old, d, from, now, rnd, new));
                    assert(new.slots[c] == old.slots[c]);
                },
                _ => {
                    assert(new.slots[c] == old.slots[c]);
                },
            }
        },
        Unit::Told { c: e, d, from, now } => if e == c {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(a, tail, now, b, ev);
            lemma_went_reset(a, tail, now, b, ev);
        } else {
            assert(new.slots[c] == old.slots[c]);
        },
        Unit::Timer { now, rnd } => {
            let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
                old.timers.contains_key(e) && old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger] timeout_step(
                    old.slots[e].q, now, rnd.conn, new.slots[e].q, ev) && units_frame(old, new, Some(e)) && new.slots[e].addrs == old.slots[e].addrs;
            if e == c {
                lemma_went_timeout(a, now, rnd.conn, b, ev);
            } else {
                assert(new.slots[c] == old.slots[c]);
            }
        },
        Unit::Pump { .. } => {
            lemma_pumped_is(old, u, new);
            assert(new.slots[c] == old.slots[c]);
        },
        Unit::Transmit { slot, now } => {
            assert(sent_ok(old, slot, now, new));
            if slot == c {
                lemma_sent_timed(old, c, now, new, t);
            } else {
                assert(new.slots[c] == old.slots[c]);
            }
        },
        Unit::Slot { c: e } => if e == c {
            lemma_call_timed(a, b, t);
        } else {
            assert(new.slots[c] == old.slots[c]);
        },
        Unit::Part { c: e, end, now } => if e == c {
            if exists|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(a, b, ev) {
                let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_goaway_step(a, b, ev);
                lemma_went_goaway(a, b, ev, now);
            } else {
                lemma_went_end(a, b, now);
            }
        } else {
            assert(new.slots[c] == old.slots[c]);
        },
        _ => {},
    }
}

/// The shell's own calls declare nothing lost: all take no step but the count of a record, one `Pump`.
proof fn lemma_call_timed(p: SpecQuicServer, q: SpecQuicServer, t: u64)
    requires
        shell_moved(p, q),
        q.h3s.conn.v_phase_spec() is Open,
    ensures
        lost_right(q.h3s.conn.ld, p.h3s.conn.ld.steps.len() as int, t),
{
    if qs_count_step(p, q) {
        lemma_went_count(p, q, t);
    } else {
        if exists|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(p, q, out) {
            let out = choose|out: Seq<CidUpdate>| #[trigger] qs_poll_cids_step(p, q, out);
            lemma_went_cids(p, q, out, 0);
        } else if qs_retire_step(p, q) {
            lemma_went_retire(p, q, 0);
        } else {
            let (id, resp, fin, ev, r) = choose|id: u64, resp: h3::message::SpecResponse, fin: bool, ev: Seq<AppEvent>, r: Result<(), SendError>|
                #[trigger] respond_step(p, id, resp, fin, q, ev, r);
            lemma_went_respond(p, id, resp, fin, q, ev, r, 0);
        }
        lemma_late_none(p.h3s.conn.ld, p.h3s.conn.ld.steps.len() as int, t);
    }
}

/// Datagrams sent declare nothing lost.
proof fn lemma_sent_timed(old: SpecServer, c: ConnId, now: u64, new: SpecServer, t: u64)
    requires
        sent_ok(old, c, now, new),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        lost_right(new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int, t),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    lemma_chain_quiet(old, c, now, new, chain, paths, k, t);
    if chain[k + 1] != chain[k] {
        lemma_went_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
        assert(old.slots[c].q.h3s.conn.ld.steps.len() >= 0);
        assert(chain[k].h3s.conn.ld.grew(old.slots[c].q.h3s.conn.ld) && chain[k + 1].h3s.conn.ld.grew(chain[k].h3s.conn.ld)) by {
            reveal(calm);
        }
        lemma_late_trans(old.slots[c].q.h3s.conn.ld, chain[k].h3s.conn.ld, chain[k + 1].h3s.conn.ld, t);
    }
}

/// The steps of a unit, of a slot that was there and stays open.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_timed(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        w.who.contains_key(c) && w2.who.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        ld_ok(new.slots[c].q.h3s.conn.ld),
        hears(old, u, new, c) ==> heard_on(old.slots[c].q, new.slots[c].q, old.last_now) && forall|k: int|
            old.slots[c].q.log.len() <= k < new.slots[c].q.log.len() && (#[trigger] new.slots[c].q.log[k]) is Got ==> no_reply(new.slots[c].q.log[k]->Got_p.frames),
    ensures
        timed_from(new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int, old.last_now),
{
    let (p, q, t) = (old.slots[c].q, new.slots[c].q, old.last_now);
    let (e, r) = (p.h3s.conn.ld, q.h3s.conn.ld);
    let o = e.steps.len() as int;
    assert(unit_ok(old, u, new) && unit_turn(old, u) && world_ok(old, w) && world_ok(new, w2)) by {
        reveal(unit_at);
    }
    lemma_unit_before(h, old, u, new, w, w2, c);
    lemma_view_clock(h, old, u, new, w, w2, c);
    if hears(old, u, new, c) {
        lemma_quiet_now(old, u, new);
        assert(!(u is Observe)) by {
            reveal(hears);
        }
        let now = clamped(t, p.h3s.conn.now);
        let m = choose|m: LdRun| #[trigger] calm(e, m) && log_ran(m, r, q.log, p.log.len(), now) && lossless(m, o) && mads_by(m, o, ack_tp_in(p.log).mad);
        lemma_ran_timed(m, r, q.log, p.log.len(), now);
        assert(m.grew(e) && timed_from(m, o, t)) by {
            reveal(calm);
            reveal(lossless);
            reveal(timed_from);
        }
        lemma_timed_cat(e, m, r, o, t);
    } else {
        lemma_unit_quiet(old, u, new, c);
        lemma_quiet_timed(old, u, new, c, t);
        reveal(timed_from);
        reveal(lost_by);
        reveal(calm);
        assert forall|v: int| o <= v < r.steps.len() implies on_time((#[trigger] r.steps[v]).act, t) by {
            assert(!quic::api_spec::ld_named::by_ack(r.steps[v].act));
        }
    }
}

} // verus!

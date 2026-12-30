//! The window grows only if the connection used it (`master::grows_met`; RFC 9002 §7.8; master clause B8), of the whole lives of a run: what
//! one unit does of it (`home_full`), taken over the units. A unit but a transmit finds its slot as a poll that sent nothing left it, since a
//! run leaves no poll off (`flushed::polls_end`).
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
use crate::decided::{agrees, all_judged, judged, sent_by};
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

use crate::home_cc::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_marks::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_marks::sent_bytes;
#[cfg(verus_keep_ghost)]
use quic::datagram::out_packet_len;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::{elic, flying, in_flight};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_cwnd::same_window;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{burst_spent, rec_limited, under_used, BURST};
use quic::datagram::MAX_DATAGRAM;
use quic::api_spec::conn_api::SpecRecord;

use crate::home_full::*;
use crate::home_load::lemma_home_load;
use crate::home_room::lemma_has_rs;
use crate::flushed::{poll_goes_on, polls_end, spent_at};
#[cfg(verus_keep_ghost)]
use quictls::qsg::went::lemma_went_spent;

verus! {

// =====================================================================================================================
// The packets opened
// =====================================================================================================================

/// How many packets the log `x` took.
spec fn gots(x: Seq<TlsCall>) -> nat
    decreases x.len(),
{
    if x.len() == 0 {
        0
    } else {
        gots(x.drop_last()) + if x.last() is Got { 1nat } else { 0 }
    }
}

proof fn lemma_gots_norm(x: Seq<TlsCall>)
    ensures
        gots(norm(x)) == gots(x),
    decreases x.len(),
{
    if x.len() > 0 {
        lemma_gots_norm(x.drop_last());
        if kept(x.last()) {
            let y = plain(x.last(), seen_in(x.drop_last(), x.last()));
            assert(norm(x).drop_last() =~= norm(x.drop_last()));
            assert(norm(x).last() == y);
        }
    }
}

proof fn lemma_gots_cat(x: Seq<TlsCall>, y: Seq<TlsCall>)
    ensures
        gots(x + y) >= gots(x),
        (forall|i: int| 0 <= i < y.len() ==> !((#[trigger] y[i]) is Got)) ==> gots(x + y) == gots(x),
        (exists|i: int| 0 <= i < y.len() && (#[trigger] y[i]) is Got) ==> gots(x + y) > gots(x),
    decreases y.len(),
{
    if y.len() == 0 {
        assert(x + y =~= x);
    } else {
        let z = y.drop_last();
        lemma_gots_cat(x, z);
        assert((x + y).drop_last() =~= x + z);
        assert((x + y).last() == y.last());
        assert(y[y.len() - 1] == y.last());
        if forall|i: int| 0 <= i < y.len() ==> !((#[trigger] y[i]) is Got) {
            assert forall|i: int| 0 <= i < z.len() implies !((#[trigger] z[i]) is Got) by {
                assert(y[i] == z[i]);
            }
        }
        if exists|i: int| 0 <= i < y.len() && (#[trigger] y[i]) is Got {
            let i = choose|i: int| 0 <= i < y.len() && (#[trigger] y[i]) is Got;
            if i < z.len() {
                assert(z[i] == y[i]);
            }
        }
    }
}

proof fn lemma_gots_raw(h: Seq<Ev>, h2: Seq<Ev>, a: Seq<Act>)
    ensures
        gots(raw(h, a)) == gots(raw(h2, a)),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        lemma_gots_raw(h, h2, b);
        assert(raw(h, a).drop_last() =~= raw(h, b));
        assert(raw(h2, a).drop_last() =~= raw(h2, b));
    }
}

proof fn lemma_told_gots(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer)
    requires
        slot_told(h, cfg, l, q),
    ensures
        gots(raw(h, l.acts)) == gots(q.log),
{
    reveal(told_by);
    lemma_gots_norm(raw(h, l.acts));
    lemma_gots_norm(q.log);
}

/// A unit in which the connection's log took no packet has no act that opened one.
proof fn lemma_no_opened(h: Seq<Ev>, h2: Seq<Ev>, cfg: SpecConfig, l: Life, l2: Life, q: SpecQuicServer, q2: SpecQuicServer)
    requires
        slot_told(h, cfg, l, q),
        slot_told(h2, cfg, l2, q2),
        log_ext(q.log, q2.log),
        !got_new(q.log, q2.log),
        l.acts.is_prefix_of(l2.acts),
    ensures
        forall|i: int| 0 <= i < l2.acts.skip(l.acts.len() as int).len() ==> !((#[trigger] l2.acts.skip(l.acts.len() as int)[i]) is Opened),
{
    let (a, xs) = (l.acts, l2.acts.skip(l.acts.len() as int));
    lemma_told_gots(h, cfg, l, q);
    lemma_told_gots(h2, cfg, l2, q2);
    lemma_gots_raw(h, h2, a);
    let (o, ys) = (q.log, q2.log.skip(q.log.len() as int));
    assert(o + ys =~= q2.log) by {
        reveal(log_ext);
        assert forall|i: int| 0 <= i < q2.log.len() implies (o + ys)[i] == q2.log[i] by {
            if i < o.len() {
                assert(o[i] == q2.log[i]);
            }
        }
    }
    assert forall|i: int| 0 <= i < ys.len() implies !((#[trigger] ys[i]) is Got) by {
        reveal(got_new);
        assert(ys[i] == q2.log[o.len() + i]);
    }
    lemma_gots_cat(o, ys);
    assert(l2.acts =~= a + xs);
    assert(raw(h2, l2.acts) =~= raw(h2, a) + raw(h2, xs));
    lemma_gots_cat(raw(h2, a), raw(h2, xs));
    assert forall|i: int| 0 <= i < xs.len() implies !((#[trigger] xs[i]) is Opened) by {
        if xs[i] is Opened {
            assert(raw(h2, xs)[i] is Got);
        }
    }
}

/// ... and one in which it took some has one.
#[verifier::spinoff_prover]
pub proof fn lemma_some_opened(h: Seq<Ev>, h2: Seq<Ev>, cfg: SpecConfig, l: Life, l2: Life, q: SpecQuicServer, q2: SpecQuicServer)
    requires
        slot_told(h, cfg, l, q),
        slot_told(h2, cfg, l2, q2),
        log_ext(q.log, q2.log),
        got_new(q.log, q2.log),
        l.acts.is_prefix_of(l2.acts),
    ensures
        exists|i: int| 0 <= i < l2.acts.skip(l.acts.len() as int).len() && (#[trigger] l2.acts.skip(l.acts.len() as int)[i]) is Opened,
{
    let (a, xs) = (l.acts, l2.acts.skip(l.acts.len() as int));
    lemma_told_gots(h, cfg, l, q);
    lemma_told_gots(h2, cfg, l2, q2);
    lemma_gots_raw(h, h2, a);
    let (o, ys) = (q.log, q2.log.skip(q.log.len() as int));
    assert(o + ys =~= q2.log) by {
        reveal(log_ext);
        assert forall|i: int| 0 <= i < q2.log.len() implies (o + ys)[i] == q2.log[i] by {
            if i < o.len() {
                assert(o[i] == q2.log[i]);
            }
        }
    }
    assert(exists|i: int| 0 <= i < ys.len() && (#[trigger] ys[i]) is Got) by {
        reveal(got_new);
        let i = choose|i: int| o.len() <= i < q2.log.len() && (#[trigger] q2.log[i]) is Got;
        assert(ys[i - o.len()] == q2.log[i]);
    }
    lemma_gots_cat(o, ys);
    assert(l2.acts =~= a + xs);
    assert(raw(h2, l2.acts) =~= raw(h2, a) + raw(h2, xs));
    lemma_gots_cat(raw(h2, a), raw(h2, xs));
    let i = choose|i: int| 0 <= i < xs.len() && (#[trigger] raw(h2, xs)[i]) is Got;
    assert(xs[i] is Opened);
}

// =====================================================================================================================
// A unit
// =====================================================================================================================

/// A transmit's poll of slot `c` may go on after view `k`.
pub open spec fn midst(units: Seq<Unit>, k: int, c: ConnId) -> bool {
    k < units.len() && (units[k] matches Unit::Transmit { slot, .. } && slot == c)
}

/// What a slot that is open has of it at view `k`.
#[verifier::opaque]
pub open spec fn slot_met(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr) -> bool {
    let j = led_of(run, units, k).0.who[c];
    stands_met(h, cfg, ls[j], whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn.ld, x, !midst(units, k, c))
}

/// How the burst count goes from `a` to `b`, by any unit.
#[verifier::spinoff_prover]
pub proof fn lemma_burst_of(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, b: Seq<Act>)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        heard_ok(old, w),
        heard_ok(new, w2),
        new.cfg == old.cfg,
        w.who.contains_key(c) && w2.who.contains_key(c) && w2.who[c] == w.who[c],
        w.ls[w.who[c]].acts.is_prefix_of(w2.ls[w.who[c]].acts),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.rs is Some,
        new.slots[c].q.h3s.conn.rs is Some,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        ld_ok(new.slots[c].q.h3s.conn.ld),
        old.slots[c].q.h3s.conn.ld.now_state().v.burst_sent <= burst_most(h, b),
        new.slots[c].q.h3s.conn.ld.at(old.slots[c].q.h3s.conn.ld.steps.len() as int) == old.slots[c].q.h3s.conn.ld.now_state(),
    ensures
        ({
            let (o, r) = (old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld);
            let j = w.who[c];
            &&& marks_last(r, o.steps.len() as int)
            &&& burst_how(h, u is Transmit, b, w2.ls[j].acts.skip(w.ls[j].acts.len() as int), r, o.steps.len() as int)
            &&& u is Transmit ==> hushed(r, o.steps.len() as int) && !hears(old, u, new, c)
        }),
{
    reveal(burst_how);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let (l, l2) = (w.ls[w.who[c]], w2.ls[w.who[c]]);
    let n = p.h3s.conn.ld.steps.len() as int;
    assert(slot_told(old.hist, old.cfg, l, p) && slot_told(new.hist, new.cfg, l2, q)) by {
        reveal(heard_ok);
    }
    if hears(old, u, new, c) {
        assert(!(u is Transmit)) by {
            reveal(hears);
        }
        lemma_heard_ran(old, u, new, c);
        lemma_unmarked_last(q.h3s.conn.ld, n);
        if !got_new(p.log, q.log) {
            lemma_no_opened(old.hist, new.hist, old.cfg, l, l2, p, q);
        }
    } else {
        lemma_unit_quiet(old, u, new, c);
        assert(!got_new(p.log, q.log) && log_ext(p.log, q.log)) by {
            reveal(got_new);
            reveal(log_ext);
        }
        lemma_no_opened(old.hist, new.hist, old.cfg, l, l2, p, q);
        reveal(fired_right);
        if !unfired(q.h3s.conn.ld, n) {
            let e = choose|e: LdEnv| #[trigger] timed_by(p, q, e);
            assert(quic::api_spec::ld_out::ran_out(q.h3s.conn.ld, n)) by {
                reveal(unfired);
                reveal(quic::api_spec::ld_out::ran_out);
                let v = choose|v: int| n <= v < q.h3s.conn.ld.steps.len() && (#[trigger] q.h3s.conn.ld.steps[v]).act is Pto;
                assert(quic::api_spec::ld_out::runs_out(q.h3s.conn.ld.steps[v].act));
            }
        }
    }
}

/// The whole acts of a slot, once a unit is in: what is there of them at view `i + 1`.
#[verifier::spinoff_prover]
pub proof fn lemma_view_weighs(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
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
            let (r, g) = (run[k].slots[c].q.h3s.conn.ld, whole_of(run, units, k)[j]);
            &&& ld_ok(r) && homed(r, 0)
            &&& flight_bytes(h, cfg, ls[j], g, x) == r.now_state().v.cc[0].bytes_in_flight
            &&& same_window(cc(h, g, x), r.now_state().v.cc[0])
            &&& all_to(h, g, x)
            &&& sents(r.steps).len() == flights(h, g).len()
        }),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    let (s, r, g) = (run[k], run[k].slots[c].q.h3s.conn.ld, whole_of(run, units, k)[j]);
    lemma_home_load(h, cfg, ls, run, units, k, c, x);
    lemma_home_cc(h, cfg, ls, run, units, k, c, x);
    lemma_view_stayed(h, cfg, ls, run, units, k, c, x);
    assert(homed(r, 0) && one_addr(s.slots[c].addrs, 0, x)) by {
        reveal(stayed_by);
    }
    lemma_cfg_upto(h, cfg, run, units, k);
    lemma_seen_at(h, cfg, run, units, k);
    lemma_view_recs(h, cfg, run, units, k);
    assert(world_ok(s, w)) by {
        lemma_led_heard(h, cfg, run, units, k);
    }
    lemma_told_last(h, s, w, c);
    assert(0 <= j < w.ls.len());
    lemma_whole_flights(h, w.ls, whole_of(run, units, k), j);
    assert(all_to(h, g, x)) by {
        reveal(all_to);
        reveal(tied);
        let xs = sents(r.steps);
        assert forall|m: int| 0 <= m < flights(h, g).len() implies (#[trigger] flights(h, g)[m]).to == x by {
            assert(recorded(xs[m], flights(h, g)[m], s.slots[c].addrs));
        }
    }
}

proof fn lemma_view_recs(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        0 < units.len(),
    ensures
        recs_told(run[k], led_of(run, units, k).0),
        run[k].hist.is_prefix_of(h),
{
    hide(server_ok_run);
    if k < units.len() {
        lemma_led_recs(h, cfg, run, units, k);
    } else {
        lemma_led_recs(h, cfg, run, units, k - 1);
    }
    lemma_viewed_seen(h, cfg, run, units, k);
    reveal(view_good);
}

/// A poll that sent nothing leaves the mark right.
proof fn lemma_spent_right(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        0 <= i < units.len(),
        polls_end(run, units, 0, units.len() as int),
        midst(units, i, c),
        !midst(units, i + 1, c),
        lone(run[i].slots[c].q, 0),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        ld_ok(run[i + 1].slots[c].q.h3s.conn.ld),
    ensures
        rec_limited(run[i + 1].slots[c].q.h3s.conn.ld.now_state().v, 0),
{
    assert(poll_goes_on(run, units, i, units.len() as int)) by {
        reveal(polls_end);
    }
    assert(spent_at(run, units, i, c));
    lemma_went_spent(run[i].slots[c].q, run[i].last_now, run[i + 1].slots[c].q);
}

/// What the unit's acts sent, whole or not.
pub proof fn lemma_unit_flights(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (b, n) = if j < w.ls.len() { (whole_of(run, units, i)[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
            flights(h, whole_of(run, units, i + 1)[j]) == flights(h, b) + flights(h, w2.ls[j].acts.skip(n))
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_wholes_upto(h, cfg, run, units, i, i);
    lemma_wholes_upto(h, cfg, run, units, i + 1, i + 1);
    lemma_unit_acts(h, run[i], units[i], run[i + 1], w, w2, j);
    lemma_whole_flights(h, w2.ls, whole_of(run, units, i + 1), j);
    if j < w.ls.len() {
        lemma_whole_flights(h, w.ls, whole_of(run, units, i), j);
    }
}

/// A transmit of another slot leaves this one.
proof fn lemma_other_quiet(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        !(u matches Unit::Transmit { slot, .. } && slot == c),
    ensures
        u is Transmit ==> new.slots[c] == old.slots[c],
{
    if let Unit::Transmit { slot, now } = u {
        assert(sent_ok(old, slot, now, new));
    }
}

/// The unit's acts and steps of slot `c`, as `starts_at` has them.
#[verifier::opaque]
spec fn unit_wove(h: Seq<Ev>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, c: ConnId, b: Seq<Act>, xs: Seq<Act>, g: Seq<Act>) -> bool {
    let (e, n) = (run[i].slots[c].q.h3s.conn.ld, run[i + 1].slots[c]);
    &&& led_of(run, units, i).0.who[c] == j && led_of(run, units, i + 1).0.who[c] == j
    &&& b == whole_of(run, units, i)[j] && g == whole_of(run, units, i + 1)[j]
    &&& xs == led_of(run, units, i + 1).0.ls[j].acts.skip(led_of(run, units, i).0.ls[j].acts.len() as int)
    &&& starts_at(h, n.q.h3s.conn.ld, units[i] is Transmit, e.steps.len() as int, b, xs, n.addrs)
    &&& g == woven(n.q.h3s.conn.ld, n.addrs, units[i] is Transmit, e.steps.len() as int, b, xs)
    &&& flights(h, g) == flights(h, b) + flights(h, xs)
}

#[verifier::spinoff_prover]
proof fn lemma_unit_wove(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, c: ConnId, b: Seq<Act>, xs: Seq<Act>, g: Seq<Act>, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i + 1).0.who[c], x),
        j == led_of(run, units, i).0.who[c],
        b == whole_of(run, units, i)[j] && g == whole_of(run, units, i + 1)[j],
        xs == led_of(run, units, i + 1).0.ls[j].acts.skip(led_of(run, units, i).0.ls[j].acts.len() as int),
    ensures
        unit_wove(h, run, units, i, j, c, b, xs, g),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    lemma_unit_at(h, cfg, run, units, i);
    lemma_cfg_upto(h, cfg, run, units, i);
    lemma_seen_at(h, cfg, run, units, i);
    lemma_same_who(h, old, u, new, w, w2, c);
    lemma_unit_before(h, old, u, new, w, w2, c);
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    lemma_next_woven(h, old, u, new, w, w2, fs, c, x);
    lemma_unit_flights(h, cfg, run, units, i, j);
    reveal(unit_wove);
}

/// How its steps go on: what `home_full::lemma_unit_met` asks of them.
#[verifier::opaque]
spec fn unit_ran(h: Seq<Ev>, tx: bool, mid: bool, e: LdRun, r: LdRun, b: Seq<Act>, xs: Seq<Act>) -> bool {
    let z = e.steps.len() as int;
    &&& 0 <= z <= r.steps.len() && ld_ok(r)
    &&& r.at(z) == e.now_state() && r.steps.take(z) == e.steps
    &&& marks_last(r, z)
    &&& burst_how(h, tx, b, xs, r, z)
    &&& if mid {
        forall|v: int| z <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Acked)
    } else {
        flights(h, xs).len() == 0
    }
}

/// The two views as `lemma_burst_of` takes them.
#[verifier::spinoff_prover]
proof fn lemma_unit_burst_of(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, c: ConnId, b: Seq<Act>, xs: Seq<Act>, g: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        unit_wove(h, run, units, i, j, c, b, xs, g),
        run[i].slots[c].q.h3s.conn.ld.now_state().v.burst_sent <= burst_most(h, b),
    ensures
        ({
            let (e, r) = (run[i].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].q.h3s.conn.ld);
            let z = e.steps.len() as int;
            &&& 0 <= z <= r.steps.len() && ld_ok(r)
            &&& r.at(z) == e.now_state() && r.steps.take(z) == e.steps
            &&& marks_last(r, z)
            &&& burst_how(h, units[i] is Transmit, b, xs, r, z)
            &&& units[i] is Transmit ==> hushed(r, z)
            &&& unit_ok(run[i], units[i], run[i + 1])
            &&& run[i].slots.contains_key(c) && run[i + 1].slots.contains_key(c)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let (e, r) = (old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld);
    let z = e.steps.len() as int;
    lemma_unit_at(h, cfg, run, units, i);
    lemma_cfg_upto(h, cfg, run, units, i);
    lemma_cfg_upto(h, cfg, run, units, i + 1);
    lemma_led_heard(h, cfg, run, units, i);
    lemma_led_heard(h, cfg, run, units, i + 1);
    reveal(unit_wove);
    lemma_unit_before(h, old, u, new, w, w2, c);
    assert(unit_ok(old, u, new) && unit_turn(old, u) && grows(w.ls, w2.ls)) by {
        reveal(unit_at);
    }
    assert(w.ls[j].acts.is_prefix_of(w2.ls[j].acts)) by {
        assert(life_grows(w.ls[j], w2.ls[j]));
    }
    assert(ld_ok(r)) by {
        reveal(starts_at);
    }
    lemma_has_rs(h, cfg, run, units, i, c);
    lemma_has_rs(h, cfg, run, units, i + 1, c);
    assert(r.at(z) == e.now_state() && r.steps.take(z) =~= e.steps && z <= r.steps.len()) by {
        reveal(LdRun::grew);
    }
    lemma_burst_of(h, old, u, new, w, w2, c, b);
}

pub proof fn lemma_hushed_deaf(r: LdRun, z: int)
    requires
        hushed(r, z),
    ensures
        forall|v: int| z <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Acked),
{
    reveal(hushed);
}

/// A unit that is no transmit of the slot sent nothing.
proof fn lemma_none_sent(h: Seq<Ev>, r: LdRun, tx: bool, z: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>)
    requires
        starts_at(h, r, tx, z, b, xs, m),
        tx ==> sents(r.steps).len() == flights(h, b).len(),
    ensures
        flights(h, xs).len() == 0,
{
    reveal(starts_at);
    if tx {
        reveal(tied);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_unit_ran(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, c: ConnId, b: Seq<Act>, xs: Seq<Act>, g: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        unit_wove(h, run, units, i, j, c, b, xs, g),
        run[i].slots[c].q.h3s.conn.ld.now_state().v.burst_sent <= burst_most(h, b),
        sents(run[i].slots[c].q.h3s.conn.ld.steps).len() == flights(h, b).len(),
    ensures
        unit_ran(h, units[i] is Transmit, midst(units, i, c), run[i].slots[c].q.h3s.conn.ld, run[i + 1].slots[c].q.h3s.conn.ld, b, xs),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (e, r) = (old.slots[c].q.h3s.conn.ld, new.slots[c].q.h3s.conn.ld);
    let z = e.steps.len() as int;
    lemma_unit_burst_of(h, cfg, run, units, i, j, c, b, xs, g);
    if midst(units, i, c) {
        lemma_hushed_deaf(r, z);
    } else {
        lemma_other_quiet(old, u, new, c);
        assert(starts_at(h, r, u is Transmit, z, b, xs, new.slots[c].addrs)) by {
            reveal(unit_wove);
        }
        lemma_none_sent(h, r, u is Transmit, z, b, xs, new.slots[c].addrs);
    }
    reveal(unit_ran);
}

/// Any unit, of a slot that was there and is open.
#[verifier::spinoff_prover]
proof fn lemma_slot_met(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        polls_end(run, units, 0, units.len() as int),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i + 1).0.who[c], x),
        ({
            let j = led_of(run, units, i).0.who[c];
            all_met(h, cfg, ls[j], whole_of(run, units, i)[j], x)
        }),
        slot_met(h, cfg, ls, run, units, i, c, x),
    ensures
        ({
            let j = led_of(run, units, i + 1).0.who[c];
            all_met(h, cfg, ls[j], whole_of(run, units, i + 1)[j], x)
        }),
        slot_met(h, cfg, ls, run, units, i + 1, c, x),
{
    hide(server_ok_run);
    let j = led_of(run, units, i).0.who[c];
    let (b, g) = (whole_of(run, units, i)[j], whole_of(run, units, i + 1)[j]);
    let xs = led_of(run, units, i + 1).0.ls[j].acts.skip(led_of(run, units, i).0.ls[j].acts.len() as int);
    let (s, n) = (run[i].slots[c], run[i + 1].slots[c]);
    let (e, r) = (s.q.h3s.conn.ld, n.q.h3s.conn.ld);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_view_back(h, cfg, ls, run, units, i, c, x);
    lemma_view_weighs(h, cfg, ls, run, units, i, c, x);
    lemma_view_weighs(h, cfg, ls, run, units, i + 1, c, x);
    let (calm, spent) = (midst(units, i, c), !midst(units, i + 1, c));
    lemma_unit_wove(h, cfg, run, units, i, j, c, b, xs, g, x);
    assert(e.now_state().v.burst_sent <= burst_most(h, b)) by {
        reveal(slot_met);
        reveal(stands_met);
    }
    lemma_unit_ran(h, cfg, run, units, i, j, c, b, xs, g);
    if calm && spent {
        lemma_spent_there(h, cfg, ls, run, units, i, c, x);
    }
    assert(starts_at(h, r, units[i] is Transmit, e.steps.len() as int, b, xs, n.addrs) && g == woven(r, n.addrs, units[i] is Transmit, e.steps.len() as int, b, xs)
        && flights(h, g) == flights(h, b) + flights(h, xs)) by {
        reveal(unit_wove);
    }
    assert(stands_met(h, cfg, ls[j], b, e, x, !calm)) by {
        reveal(slot_met);
    }
    lemma_ran_met(h, cfg, ls[j], e, r, n.addrs, units[i] is Transmit, b, xs, g, x, calm, spent);
    reveal(slot_met);
}

proof fn lemma_spent_there(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        polls_end(run, units, 0, units.len() as int),
        0 <= i < units.len(),
        midst(units, i, c),
        !midst(units, i + 1, c),
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        ld_ok(run[i + 1].slots[c].q.h3s.conn.ld),
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
    ensures
        rec_limited(run[i + 1].slots[c].q.h3s.conn.ld.now_state().v, 0),
{
    hide(server_ok_run);
    assert(lone(run[i].slots[c].q, 0)) by {
        lemma_viewed(h, cfg, ls, run, units, i, c, x);
        reveal(home_slot);
    }
    lemma_spent_right(h, cfg, run, units, i, c);
}

/// ... of the one slot's histories alone.
proof fn lemma_ran_met(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, b: Seq<Act>, xs: Seq<Act>, g: Seq<Act>, x: Addr, calm: bool, spent: bool)
    requires
        unit_ran(h, tx, calm, e, r, b, xs),
        starts_at(h, r, tx, e.steps.len() as int, b, xs, addrs),
        g == woven(r, addrs, tx, e.steps.len() as int, b, xs),
        flights(h, g) == flights(h, b) + flights(h, xs),
        homed(r, 0),
        sents(e.steps).len() == flights(h, b).len(),
        all_to(h, g, x),
        all_met(h, cfg, l, b, x),
        stands_met(h, cfg, l, b, e, x, !calm),
        flight_bytes(h, cfg, l, g, x) == r.now_state().v.cc[0].bytes_in_flight,
        same_window(cc(h, g, x), r.now_state().v.cc[0]),
        calm && spent ==> rec_limited(r.now_state().v, 0),
    ensures
        all_met(h, cfg, l, g, x),
        stands_met(h, cfg, l, g, r, x, spent),
{
    let z = e.steps.len() as int;
    reveal(unit_ran);
    assert(lets(e.now_state()) ==> met(h, cfg, l, b, x) && (!calm ==> just_met(h, cfg, l, b, x))) by {
        reveal(stands_met);
    }
    lemma_unit_burst(h, r, addrs, tx, z, b, xs);
    lemma_unit_met(h, cfg, l, r, addrs, tx, z, b, xs, x, calm, spent);
}

/// A slot that the datagram made: its connection starts with the window not used.
#[verifier::spinoff_prover]
proof fn lemma_born_met(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        !led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i + 1).0.who[c], x),
    ensures
        ({
            let j = led_of(run, units, i + 1).0.who[c];
            all_met(h, cfg, ls[j], whole_of(run, units, i + 1)[j], x)
        }),
        slot_met(h, cfg, ls, run, units, i + 1, c, x),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w2.who[c];
    let (n, b) = (new.slots[c], Seq::<Act>::empty());
    let r = n.q.h3s.conn.ld;
    let xs = w2.ls[j].acts.skip(0);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_cfg_upto(h, cfg, run, units, i);
    lemma_seen_at(h, cfg, run, units, i);
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    let ss = lemma_born_place(h, old, u, new, w, w2, c, x);
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    lemma_next_woven(h, old, u, new, w, w2, fs, c, x);
    lemma_view_weighs(h, cfg, ls, run, units, i + 1, c, x);
    let g = woven(r, n.addrs, u is Transmit, 0, b, xs);
    assert(whole_of(run, units, i + 1)[j] == g);
    lemma_unit_flights(h, cfg, run, units, i, j);
    let o = lemma_born_ran(h, old, u, new, w, w2, c);
    assert(unmarked(r, 0)) by {
        reveal(paired);
        reveal(unmarked);
    }
    lemma_unmarked_last(r, 0);
    lemma_first_state(r);
    lemma_born_unsent(h, old, u, new, w, w2, c, xs);
    assert(flights(h, b) =~= Seq::<Flown>::empty());
    reveal(starts_at);
    assert(r.steps.take(0) =~= Seq::<LdStep>::empty());
    reveal(sents);
    lemma_unit_sent(r, 0, flights(h, b), flights(h, xs), n.addrs);
    lemma_burst_sum(r, 0, r.steps.len() as int);
    assert(all_met(h, cfg, ls[j], b, x)) by {
        reveal(all_met);
    }
    lemma_unit_met(h, cfg, ls[j], r, n.addrs, u is Transmit, 0, b, xs, x, false, !midst(units, i + 1, c));
    reveal(slot_met);
}

proof fn lemma_first_state(r: LdRun)
    requires
        homed(r, 0),
    ensures
        !lets(r.at(0)),
        r.at(0).v.burst_sent == 0,
{
    reveal(homed);
}

/// Only a datagram makes a slot, and it sends nothing.
proof fn lemma_born_unsent(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, xs: Seq<Act>)
    requires
        unit_at(h, old, u, new, w, w2),
        !w.who.contains_key(c) && w2.who.contains_key(c),
        0 <= w2.who[c] < w2.ls.len(),
        w2.who[c] >= w.ls.len(),
        xs == w2.ls[w2.who[c]].acts.skip(0),
    ensures
        u is Datagram,
        flights(h, xs).len() == 0,
{
    assert(unit_ok(old, u, new) && new.slots.contains_key(c) && !old.slots.contains_key(c)) by {
        reveal(unit_at);
        assert(new.slots.dom().contains(c));
        assert(!old.slots.dom().contains(c));
    }
    let t = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    lemma_unit_acts(h, old, u, new, w, w2, w2.who[c]);
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// A life that no open connection leads: nothing of recovery's more, but for the transmit that ended it.
#[verifier::spinoff_prover]
proof fn lemma_shut_met(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        j < led_of(run, units, i).0.ls.len() ==> view_met(h, cfg, ls, run, units, i, j, x),
        ({
            let w2 = led_of(run, units, i + 1).0;
            !(led(w2, j) && run[i + 1].slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open)
        }),
    ensures
        all_met(h, cfg, ls[j], whole_of(run, units, i + 1)[j], x),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let (b, n) = if j < w.ls.len() { (fs[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
    let xs = w2.ls[j].acts.skip(n);
    crate::judged_run::lemma_unit_at(h, cfg, run, units, i);
    assert(all_met(h, cfg, ls[j], b, x)) by {
        if j >= w.ls.len() {
            reveal(all_met);
        } else {
            reveal(view_met);
        }
    }
    if crate::judged_run::ends_here(old, u, new, w2, j) {
        let c = leader(w2, j);
        crate::judged_run::lemma_ends_shape(h, old, u, new, w, w2, fs, j);
        lemma_life_back(h, cfg, ls, run, units, i, j, x);
        assert(slot_met(h, cfg, ls, run, units, i, c, x)) by {
            reveal(view_met);
        }
        lemma_ended_met(h, cfg, ls, run, units, i, c, x);
    } else if crate::ending_heard::cuts_here(old, u, new, w2, j) {
        lemma_cut_met(h, cfg, ls, run, units, i, j, x);
    } else {
        crate::judged_run::lemma_put_shape(old, u, new, w, w2, fs, j);
        lemma_put_met(h, cfg, ls[j], b, xs, x);
    }
}

/// ... or by a datagram: the window grew, up to the ending packet, only by a mark there was before it.
#[verifier::spinoff_prover]
proof fn lemma_cut_met(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        j < led_of(run, units, i).0.ls.len() ==> view_met(h, cfg, ls, run, units, i, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
    ensures
        all_met(h, cfg, ls[j], whole_of(run, units, i + 1)[j], x),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let c = leader(w2, j);
    crate::home_fired::lemma_cut_view(h, cfg, ls, run, units, i, j, x);
    crate::judged_run::lemma_unit_at(h, cfg, run, units, i);
    let (e, z) = (old.slots[c].q.h3s.conn.ld, cut_ld(old, u->Datagram_now, new, c));
    let b = fs[j];
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    let addrs = new.slots[c].addrs;
    crate::ending_heard::lemma_cuts_shape(h, old, u, new, w, w2, fs, j);
    crate::judged_run::lemma_judged_upto(h, cfg, run, units, i);
    crate::woven::lemma_wholes_upto(h, cfg, run, units, i, i);
    crate::ending_heard::lemma_cut_starts(h, old, u, new, w, w2, fs, j);
    assert(all_met(h, cfg, ls[j], b, x) && slot_met(h, cfg, ls, run, units, i, c, x)) by {
        reveal(view_met);
    }
    assert(lets(e.now_state()) ==> just_met(h, cfg, ls[j], b, x)) by {
        reveal(slot_met);
        reveal(stands_met);
    }
    lemma_view_weighs(h, cfg, ls, run, units, i, c, x);
    lemma_cut_woven_met(h, cfg, ls[j], e, z, addrs, b, xs, x);
}

/// ... of the two histories alone.
#[verifier::spinoff_prover]
proof fn lemma_cut_woven_met(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: LdRun, z: LdRun, addrs: Map<PathId, Addr>, b: Seq<Act>, xs: Seq<Act>, x: Addr)
    requires
        starts_at(h, z, false, e.steps.len() as int, b, xs, addrs),
        ld_ok(z),
        homed(z, 0),
        0 <= e.steps.len() <= z.steps.len(),
        z.at(e.steps.len() as int) == e.now_state(),
        marks_last(z, e.steps.len() as int),
        all_met(h, cfg, l, b, x),
        lets(e.now_state()) ==> just_met(h, cfg, l, b, x),
        all_to(h, b, x),
    ensures
        all_met(h, cfg, l, woven(z, addrs, false, e.steps.len() as int, b, xs), x),
{
    let o = e.steps.len() as int;
    let g = woven(z, addrs, false, o, b, xs);
    let down = lets(e.now_state());
    lemma_judged_woven(h, z, addrs, false, o, b, xs, addrs);
    lemma_none_sent(h, z, false, o, b, xs, addrs);
    lemma_woven_strip(z, addrs, false, o, b, xs);
    lemma_strip_cat(b, xs);
    lemma_flights_strip(h, g);
    lemma_flights_strip(h, b + xs);
    lemma_flights_cat(h, b, xs);
    assert(flights(h, b) + flights(h, xs) =~= flights(h, b));
    assert(flights(h, g) == flights(h, b));
    assert(all_to(h, g, x)) by {
        reveal(all_to);
    }
    lemma_steps_may(z, addrs, o, down, false);
    lemma_puts_may(xs, down, false);
    lemma_on_woven(z, addrs, false, o, b, xs, |a: Act| may_be(down, false, a));
    assert(all_judged(h, g));
    lemma_all_on(h, cfg, l, b, g, x, down, false);
}

/// ... which polled while the connection was open.
#[verifier::spinoff_prover]
proof fn lemma_ended_met(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i).0, ls),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i).0.who[c], x),
        slot_met(h, cfg, ls, run, units, i, c, x),
        ({
            let j = led_of(run, units, i).0.who[c];
            all_met(h, cfg, ls[j], whole_of(run, units, i)[j], x)
        }),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            all_met(h, cfg, ls[j], whole_of(run, units, i + 1)[j], x)
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (l, b, m, s) = (ls[j], whole_of(run, units, i)[j], w.ls[j].acts.len() as int, run[i].slots[c]);
    let xs = w2.ls[j].acts.skip(m);
    let y = crate::ending_home::lemma_ending_split(h, cfg, run, units, i, c);
    if y.n <= m {
        lemma_put_met(h, cfg, l, b, xs, x);
    } else {
        let k = y.n - m;
        let (zs, us) = (xs.take(k), xs.skip(k));
        let (e, r) = (s.q.h3s.conn.ld, y.r);
        let o = e.steps.len() as int;
        let g = woven(r, y.addrs, true, o, b, zs);
        crate::ending_home::lemma_ending_stays(h, cfg, ls, run, units, i, c, x, y);
        crate::home_lasting::lemma_lasting_upto(h, cfg, ls, run, units, i, j, x);
        crate::home_end::lemma_ends_start(h, cfg, run, units, i, c, y);
        lemma_ended_to(h, b, zs, r, y.addrs, o, x);
        crate::ending_home::lemma_ending_quiet(h, cfg, ls, run, units, i, c, x, y);
        let down = lets(e.now_state());
        assert(r.at(o) == e.now_state() && o <= r.steps.len()) by {
            reveal(LdRun::grew);
        }
        assert forall|v: int| o <= v < r.steps.len() implies !((#[trigger] r.steps[v]).act is Acked) by {
            reveal(quic::api_spec::ld_fits::polls_on);
        }
        lemma_steps_may(r, y.addrs, o, down, down);
        lemma_puts_may(zs, down, down);
        lemma_on_woven(r, y.addrs, true, o, b, zs, |a: Act| may_be(down, down, a));
        assert(down ==> met(h, cfg, l, b, x)) by {
            reveal(slot_met);
            reveal(stands_met);
        }
        lemma_all_on(h, cfg, l, b, g, x, down, true);
        lemma_put_met(h, cfg, l, g, us, x);
    }
}

/// ... and every packet it sent went to the one address.
proof fn lemma_ended_to(h: Seq<Ev>, b: Seq<Act>, zs: Seq<Act>, r: LdRun, m: Map<PathId, Addr>, o: int, x: Addr)
    requires
        starts_at(h, r, true, o, b, zs, m),
        crate::home_cc::stayed_by(h, woven(r, m, true, o, b, zs), r, m, x),
    ensures
        all_to(h, woven(r, m, true, o, b, zs), x),
{
    let g = woven(r, m, true, o, b, zs);
    lemma_woven_strip(r, m, true, o, b, zs);
    lemma_strip_cat(b, zs);
    lemma_flights_strip(h, g);
    lemma_flights_strip(h, b + zs);
    lemma_flights_cat(h, b, zs);
    assert(flights(h, g) == flights(h, b) + flights(h, zs));
    reveal(starts_at);
    reveal(crate::home_cc::stayed_by);
    reveal(all_to);
    reveal(tied);
    lemma_homed(r, 0, r.steps.len() as int);
    let ss = sents(r.steps);
    assert forall|v: int| 0 <= v < flights(h, g).len() implies (#[trigger] flights(h, g)[v]).to == x by {
        assert(recorded(ss[v], flights(h, g)[v], m));
    }
}

/// The life was there and its client had stayed.
pub proof fn lemma_life_back(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
    ensures
        tps_as(led_of(run, units, i).0, ls),
        stayed(h, led_of(run, units, i).0, j, x),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_unit_at(h, cfg, run, units, i);
    assert(world_ok(old, w) && grows(w.ls, w2.ls)) by {
        reveal(unit_at);
    }
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    lemma_stayed_back(h, old, u, new, w, w2, j, x);
    assert forall|m: int| 0 <= m < w.ls.len() implies (#[trigger] w.ls[m]).tp == ls[m].tp by {
        assert(life_grows(w.ls[m], w2.ls[m]));
    }
}

/// The slot was there, open, and led the same life.
proof fn lemma_led_back(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        led_of(run, units, i).0.who[c] == led_of(run, units, i + 1).0.who[c],
        0 <= led_of(run, units, i).0.who[c] < led_of(run, units, i).0.ls.len(),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
{
    hide(server_ok_run);
    lemma_unit_at(h, cfg, run, units, i);
    lemma_same_who(h, run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0, c);
    lemma_unit_before(h, run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0, c);
}

proof fn lemma_none_yet(run: Seq<SpecServer>, units: Seq<Unit>)
    ensures
        led_of(run, units, 0).0.ls.len() == 0,
{
}

proof fn lemma_leader_who(w: World, j: int)
    requires
        led(w, j),
    ensures
        w.who.contains_key(leader(w, j)) && w.who[leader(w, j)] == j,
{
}

/// At view `k`, of life `j`: its growths, and what the slot that leads it has.
#[verifier::opaque]
pub open spec fn view_met(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, x: Addr) -> bool {
    &&& all_met(h, cfg, ls[j], whole_of(run, units, k)[j], x)
    &&& forall|c: ConnId| #[trigger] led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j && run[k].slots[c].q.h3s.conn.v_phase_spec() is Open
        ==> slot_met(h, cfg, ls, run, units, k, c, x)
}

/// A slot at view `i + 1` that leads the life and is open.
proof fn lemma_led_met(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        polls_end(run, units, 0, units.len() as int),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        led_of(run, units, i + 1).0.who.contains_key(c) && led_of(run, units, i + 1).0.who[c] == j,
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        0 <= j < led_of(run, units, i).0.ls.len() ==> view_met(h, cfg, ls, run, units, i, j, x),
    ensures
        all_met(h, cfg, ls[j], whole_of(run, units, i + 1)[j], x),
        slot_met(h, cfg, ls, run, units, i + 1, c, x),
{
    hide(server_ok_run);
    if led_of(run, units, i).0.who.contains_key(c) {
        lemma_led_back(h, cfg, run, units, i, c);
        reveal(view_met);
        lemma_slot_met(h, cfg, ls, run, units, i, c, x);
    } else {
        lemma_born_met(h, cfg, ls, run, units, i, c, x);
    }
}

/// At every view, of a life whose client stayed.
#[verifier::spinoff_prover]
pub proof fn lemma_met_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        polls_end(run, units, 0, units.len() as int),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        0 <= j < led_of(run, units, k).0.ls.len(),
        stayed(h, led_of(run, units, k).0, j, x),
    ensures
        view_met(h, cfg, ls, run, units, k, j, x),
    decreases k,
{
    hide(server_ok_run);
    let w2 = led_of(run, units, k).0;
    if k == 0 {
        lemma_none_yet(run, units);
    } else {
        let i = k - 1;
        if j < led_of(run, units, i).0.ls.len() {
            lemma_life_back(h, cfg, ls, run, units, i, j, x);
            lemma_met_upto(h, cfg, ls, run, units, i, j, x);
        }
        assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j && run[k].slots[c].q.h3s.conn.v_phase_spec() is Open implies slot_met(
            h, cfg, ls, run, units, k, c, x) by {
            lemma_led_met(h, cfg, ls, run, units, i, j, c, x);
        }
        if led(w2, j) && run[k].slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open {
            lemma_leader_who(w2, j);
            lemma_led_met(h, cfg, ls, run, units, i, j, leader(w2, j), x);
        } else {
            lemma_shut_met(h, cfg, ls, run, units, i, j, x);
        }
        reveal(view_met);
    }
}

} // verus!

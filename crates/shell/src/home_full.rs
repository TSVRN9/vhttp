//! The window grows only if the connection used it (`master::window_met`; RFC 9002 §7.8; master clause B8), of one unit's acts and steps: the
//! mark that lets it grow goes up only as a poll that sent nothing finds the window full or the burst spent, and goes down at the next such
//! poll that finds neither. `home_used` takes it over a run.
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

verus! {

// =====================================================================================================================
// What the steps' acts are, woven
// =====================================================================================================================

/// The acts `g` go on from `b` by acts of which `q` holds.
#[verifier::opaque]
pub open spec fn goes_on(b: Seq<Act>, g: Seq<Act>, q: spec_fn(Act) -> bool) -> bool {
    &&& b.len() <= g.len() && g.take(b.len() as int) == b
    &&& forall|i: int| b.len() <= i < g.len() ==> q(#[trigger] g[i])
}

proof fn lemma_on_refl(b: Seq<Act>, q: spec_fn(Act) -> bool)
    ensures
        goes_on(b, b, q),
{
    reveal(goes_on);
    assert(b.take(b.len() as int) =~= b);
}

proof fn lemma_on_add(b: Seq<Act>, a: Seq<Act>, ys: Seq<Act>, q: spec_fn(Act) -> bool)
    requires
        goes_on(b, a, q),
        forall|i: int| 0 <= i < ys.len() ==> q(#[trigger] ys[i]),
    ensures
        goes_on(b, a + ys, q),
{
    reveal(goes_on);
    let g = a + ys;
    assert(g.take(b.len() as int) =~= a.take(b.len() as int));
    assert forall|i: int| b.len() <= i < g.len() implies q(#[trigger] g[i]) by {
        if i < a.len() {
            assert(g[i] == a[i]);
        } else {
            assert(g[i] == ys[i - a.len()]);
        }
    }
}

/// `q` holds of every act of the steps from the `o`th on.
#[verifier::opaque]
pub open spec fn steps_all(r: LdRun, addrs: Map<PathId, Addr>, o: int, q: spec_fn(Act) -> bool) -> bool {
    forall|v: int, y: Act| o <= v < r.steps.len() && #[trigger] step_acts(r.at(v), r.steps[v].act, r.steps[v].to, addrs).contains(y) ==> q(y)
}

/// ... and of the acts `xs`, wherever they stand.
#[verifier::opaque]
pub open spec fn puts_all(xs: Seq<Act>, q: spec_fn(Act) -> bool) -> bool {
    forall|i: int, a: Seq<Act>| 0 <= i < xs.len() && !is_rec(xs[i]) ==> q(#[trigger] moved(a, xs[i]))
}

proof fn lemma_run_all(r: LdRun, addrs: Map<PathId, Addr>, o: int, i: int, j: int, q: spec_fn(Act) -> bool)
    requires
        steps_all(r, addrs, o, q),
        0 <= o <= i,
    ensures
        forall|x: int| 0 <= x < run_acts(r, addrs, i, j).len() ==> q(#[trigger] run_acts(r, addrs, i, j)[x]),
    decreases j - i,
{
    if !(j <= i || j <= 0 || j > r.steps.len()) {
        lemma_run_all(r, addrs, o, i, j - 1, q);
        let xs = run_acts(r, addrs, i, j - 1);
        let ys = step_acts(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, addrs);
        assert forall|x: int| 0 <= x < (xs + ys).len() implies q(#[trigger] (xs + ys)[x]) by {
            if x >= xs.len() {
                reveal(steps_all);
                assert((xs + ys)[x] == ys[x - xs.len()]);
                assert(ys.contains(ys[x - xs.len()]));
            } else {
                assert((xs + ys)[x] == xs[x]);
            }
        }
    }
}

proof fn lemma_on_join(b: Seq<Act>, a: Seq<Act>, r: LdRun, addrs: Map<PathId, Addr>, o: int, i: int, j: int, q: spec_fn(Act) -> bool)
    requires
        goes_on(b, a, q),
        steps_all(r, addrs, o, q),
        0 <= o <= i,
    ensures
        goes_on(b, join(a, run_acts(r, addrs, i, j)), q),
{
    lemma_run_all(r, addrs, o, i, j, q);
    lemma_on_add(b, a, run_acts(r, addrs, i, j), q);
}

proof fn lemma_stop_from(r: LdRun, tx: bool, o: int, xs: Seq<Act>, n: int)
    requires
        0 <= o <= r.steps.len(),
    ensures
        o <= stop(r, tx, o, xs, n),
{
    lemma_nth_mono(r.steps, tx, o, marks_in(xs, tx, n), marks_in(xs, tx, n));
}

#[verifier::spinoff_prover]
proof fn lemma_on_weave(r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int, q: spec_fn(Act) -> bool)
    requires
        0 <= o <= r.steps.len(),
        0 <= n <= xs.len(),
        steps_all(r, addrs, o, q),
        puts_all(xs, q),
    ensures
        goes_on(b, weave(r, addrs, tx, o, b, xs, n), q),
    decreases n,
{
    if n <= 0 {
        lemma_on_refl(b, q);
        lemma_on_join(b, b, r, addrs, o, o, stop(r, tx, o, xs, 0), q);
    } else {
        let a = weave(r, addrs, tx, o, b, xs, n - 1);
        let x = xs[n - 1];
        lemma_on_weave(r, addrs, tx, o, b, xs, n - 1, q);
        assert(goes_on(b, put(a, x), q)) by {
            if !is_rec(x) {
                let ys = seq![moved(a, x)];
                assert(q(moved(a, x))) by {
                    reveal(puts_all);
                }
                lemma_on_add(b, a, ys, q);
                assert(put(a, x) =~= a + ys);
            }
        }
        lemma_stop_from(r, tx, o, xs, n - 1);
        lemma_on_join(b, put(a, x), r, addrs, o, stop(r, tx, o, xs, n - 1), stop(r, tx, o, xs, n), q);
    }
}

pub proof fn lemma_on_woven(r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, q: spec_fn(Act) -> bool)
    requires
        0 <= o <= r.steps.len(),
        steps_all(r, addrs, o, q),
        puts_all(xs, q),
    ensures
        goes_on(b, woven(r, addrs, tx, o, b, xs), q),
{
    let n = xs.len() as int;
    lemma_on_weave(r, addrs, tx, o, b, xs, n, q);
    lemma_stop_from(r, tx, o, xs, n);
    lemma_on_join(b, weave(r, addrs, tx, o, b, xs, n), r, addrs, o, stop(r, tx, o, xs, n), r.steps.len() as int, q);
}

pub proof fn lemma_on_put_all(b: Seq<Act>, xs: Seq<Act>, q: spec_fn(Act) -> bool)
    requires
        puts_all(xs, q),
    ensures
        goes_on(b, put_all(b, xs), q),
    decreases xs.len(),
{
    if xs.len() == 0 {
        lemma_on_refl(b, q);
    } else {
        let ys = xs.drop_last();
        assert(puts_all(ys, q)) by {
            reveal(puts_all);
            assert forall|i: int, a: Seq<Act>| 0 <= i < ys.len() && !is_rec(ys[i]) implies q(#[trigger] moved(a, ys[i])) by {
                assert(ys[i] == xs[i]);
            }
        }
        lemma_on_put_all(b, ys, q);
        let (a, x) = (put_all(b, ys), xs.last());
        if !is_rec(x) {
            assert(q(moved(a, xs[xs.len() - 1]))) by {
                reveal(puts_all);
            }
            lemma_on_add(b, a, seq![moved(a, x)], q);
            assert(put(a, x) =~= a + seq![moved(a, x)]);
        }
    }
}

// =====================================================================================================================
// The mark
// =====================================================================================================================

/// The connection's mark lets the window grow.
pub open spec fn lets(s: LdState) -> bool {
    !s.v.cc[0].app_limited
}

/// Packet `pn` of `k` left in the acts `a`, to `x`.
pub open spec fn left(h: Seq<Ev>, a: Seq<Act>, k: PacketKind, pn: u64, x: Addr) -> bool {
    exists|m: int| 0 <= m < flights(h, a).len() && (#[trigger] flights(h, a)[m]).p.kind == k && flights(h, a)[m].p.pn == pn && elic(flights(h, a)[m].p)
        && flights(h, a)[m].to == x
}

/// Every packet that the acts `a` say acknowledged left before the window was found full.
#[verifier::opaque]
pub open spec fn met(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr) -> bool {
    exists|n: int| 0 <= n <= a.len() && window_full(h, cfg, l, #[trigger] a.take(n), x) && forall|k: PacketKind, pn: u64| #[trigger] is_acked(a, k, pn) ==> left(
        h, a.take(n), k, pn, x)
}

/// ... and so did every packet at all.
#[verifier::opaque]
pub open spec fn just_met(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr) -> bool {
    exists|n: int| 0 <= n <= a.len() && window_full(h, cfg, l, #[trigger] a.take(n), x) && flights(h, a.take(n)) == flights(h, a)
}

/// The window grew for no other packet.
#[verifier::opaque]
pub open spec fn all_met(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr) -> bool {
    forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Counted { k, pn, grow } ==> grow ==> is_acked(a.take(i), k, pn) && met_by(h, cfg, l, a, i, k, pn, x))
}

pub open spec fn met_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, k: PacketKind, pn: u64, x: Addr) -> bool {
    exists|n: int| 0 <= n <= i && window_full(h, cfg, l, #[trigger] a.take(n), x) && left(h, a.take(n), k, pn, x)
}

/// Every packet that the acts sent went to `x`.
#[verifier::opaque]
pub open spec fn all_to(h: Seq<Ev>, a: Seq<Act>, x: Addr) -> bool {
    forall|m: int| 0 <= m < flights(h, a).len() ==> (#[trigger] flights(h, a)[m]).to == x
}

proof fn lemma_flights_first(h: Seq<Ev>, g: Seq<Act>, i: int)
    requires
        0 <= i <= g.len(),
    ensures
        flights(h, g.take(i)).is_prefix_of(flights(h, g)),
{
    lemma_flights_cat(h, g.take(i), g.skip(i));
    assert(g.take(i) + g.skip(i) =~= g);
    let (p, q) = (flights(h, g.take(i)), flights(h, g));
    assert(q.take(p.len() as int) =~= p);
}

/// A packet acknowledged in `g` left in it.
proof fn lemma_acked_left(h: Seq<Ev>, g: Seq<Act>, k: PacketKind, pn: u64, x: Addr)
    requires
        all_judged(h, g),
        all_to(h, g, x),
        is_acked(g, k, pn),
    ensures
        left(h, g, k, pn, x),
{
    let i = choose|i: int| 0 <= i < g.len() && ((#[trigger] g[i]) matches Act::Acked { k: k2, pn: n, .. } && k2 == k && n == pn);
    assert(judged(h, g.take(i), g[i])) by {
        reveal(all_judged);
    }
    let b = g.take(i);
    lemma_flights_first(h, g, i);
    let m = choose|m: int| 0 <= m < flights(h, b).len() && (#[trigger] flights(h, b)[m]).p.kind == k && flights(h, b)[m].p.pn == pn && elic(flights(h, b)[m].p);
    assert(flights(h, g)[m] == flights(h, b)[m]);
    reveal(all_to);
}

proof fn lemma_just(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr)
    requires
        just_met(h, cfg, l, a, x),
        all_judged(h, a),
        all_to(h, a, x),
    ensures
        met(h, cfg, l, a, x),
{
    reveal(just_met);
    reveal(met);
    let n = choose|n: int| 0 <= n <= a.len() && window_full(h, cfg, l, #[trigger] a.take(n), x) && flights(h, a.take(n)) == flights(h, a);
    assert forall|k: PacketKind, pn: u64| #[trigger] is_acked(a, k, pn) implies left(h, a.take(n), k, pn, x) by {
        lemma_acked_left(h, a, k, pn, x);
        let m = choose|m: int| 0 <= m < flights(h, a).len() && (#[trigger] flights(h, a)[m]).p.kind == k && flights(h, a)[m].p.pn == pn && elic(flights(h, a)[m].p)
            && flights(h, a)[m].to == x;
        assert(flights(h, a.take(n))[m].p.kind == k);
    }
}

proof fn lemma_full_now(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr)
    requires
        window_full(h, cfg, l, a, x),
    ensures
        just_met(h, cfg, l, a, x),
{
    reveal(just_met);
    assert(a.take(a.len() as int) =~= a);
    let n = a.len() as int;
    assert(window_full(h, cfg, l, a.take(n), x) && flights(h, a.take(n)) == flights(h, a));
}

/// What `y` may be in the unit: the window grows only by a mark there was when it began; and `calm`, no packet is acknowledged.
pub open spec fn may_be(down: bool, calm: bool, y: Act) -> bool {
    (y matches Act::Counted { grow, .. } ==> grow ==> down) && (calm ==> !(y is Acked))
}

/// How a unit found its slot: with nothing sent since the window was full, and it sends nothing; or it hears nothing.
pub open spec fn met_before(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, g: Seq<Act>, x: Addr, calm: bool) -> bool {
    if calm { met(h, cfg, l, b, x) } else { just_met(h, cfg, l, b, x) && flights(h, g) == flights(h, b) }
}

/// ... so what it acknowledged, by any moment of it, left before that.
#[verifier::spinoff_prover]
proof fn lemma_met_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, g: Seq<Act>, x: Addr, calm: bool) -> (n: int)
    requires
        met_before(h, cfg, l, b, g, x, calm),
        goes_on(b, g, |y: Act| may_be(true, calm, y)),
        all_judged(h, g),
        all_to(h, g, x),
    ensures
        0 <= n <= b.len() <= g.len(),
        g.take(n) == b.take(n),
        window_full(h, cfg, l, g.take(n), x),
        forall|k: PacketKind, pn: u64| #[trigger] is_acked(g, k, pn) ==> left(h, g.take(n), k, pn, x),
        !calm ==> flights(h, g.take(n)) == flights(h, g),
{
    reveal(goes_on);
    reveal(met);
    reveal(just_met);
    let n = if calm {
        choose|n: int| 0 <= n <= b.len() && window_full(h, cfg, l, #[trigger] b.take(n), x) && forall|k: PacketKind, pn: u64| #[trigger] is_acked(b, k, pn) ==> left(
            h, b.take(n), k, pn, x)
    } else {
        choose|n: int| 0 <= n <= b.len() && window_full(h, cfg, l, #[trigger] b.take(n), x) && flights(h, b.take(n)) == flights(h, b)
    };
    assert(g.take(n) =~= g.take(b.len() as int).take(n));
    assert forall|k: PacketKind, pn: u64| #[trigger] is_acked(g, k, pn) implies left(h, g.take(n), k, pn, x) by {
        if calm {
            let i = choose|i: int| 0 <= i < g.len() && ((#[trigger] g[i]) matches Act::Acked { k: k2, pn: n, .. } && k2 == k && n == pn);
            if i >= b.len() {
                assert(may_be(true, calm, g[i]));
            }
            assert(g.take(b.len() as int)[i] == g[i]);
            assert(b[i] == g[i]);
            assert(is_acked(b, k, pn));
        } else {
            lemma_acked_left(h, g, k, pn, x);
            let m = choose|m: int| 0 <= m < flights(h, g).len() && (#[trigger] flights(h, g)[m]).p.kind == k && flights(h, g)[m].p.pn == pn && elic(
                flights(h, g)[m].p) && flights(h, g)[m].to == x;
            assert(flights(h, g.take(n))[m].p.kind == k);
        }
    }
    n
}

/// The unit's growths.
#[verifier::spinoff_prover]
pub proof fn lemma_all_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, g: Seq<Act>, x: Addr, down: bool, calm: bool)
    requires
        all_met(h, cfg, l, b, x),
        down ==> met_before(h, cfg, l, b, g, x, calm),
        goes_on(b, g, |y: Act| may_be(down, calm && down, y)),
        all_judged(h, g),
        all_to(h, g, x),
    ensures
        all_met(h, cfg, l, g, x),
{
    let q = |y: Act| may_be(down, calm && down, y);
    let n = if down {
        assert(goes_on(b, g, |y: Act| may_be(true, calm, y))) by {
            reveal(goes_on);
            assert forall|i: int| b.len() <= i < g.len() implies may_be(true, calm, #[trigger] g[i]) by {
                assert(q(g[i]));
            }
        }
        lemma_met_on(h, cfg, l, b, g, x, calm)
    } else {
        0
    };
    reveal(all_met);
    reveal(goes_on);
    assert forall|i: int| 0 <= i < g.len() implies ((#[trigger] g[i]) matches Act::Counted { k, pn, grow } ==> grow ==> is_acked(g.take(i), k, pn) && met_by(h, cfg, l, g, i, k, pn, x)) by {
        if let Act::Counted { k, pn, grow } = g[i] {
            if grow {
                if i < b.len() {
                    assert(g.take(b.len() as int)[i] == g[i]);
                    assert(b[i] == g[i]);
                    let e = choose|n: int| 0 <= n <= i && window_full(h, cfg, l, #[trigger] b.take(n), x) && left(h, b.take(n), k, pn, x);
                    assert(g.take(e) =~= g.take(b.len() as int).take(e));
                    assert(g.take(i) =~= g.take(b.len() as int).take(i));
                } else {
                    assert(q(g[i]));
                    assert(judged(h, g.take(i), g[i])) by {
                        reveal(all_judged);
                    }
                    assert(is_acked(g, k, pn)) by {
                        let c = g.take(i);
                        let t = choose|t: int| 0 <= t < c.len() && ((#[trigger] c[t]) matches Act::Acked { k: k2, pn: n, .. } && k2 == k && n == pn);
                        assert(g[t] == c[t]);
                    }
                    assert(window_full(h, cfg, l, g.take(n), x) && left(h, g.take(n), k, pn, x));
                }
            }
        }
    }
}

/// ... and what it leaves, if nothing marked the window.
pub proof fn lemma_still_met(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, g: Seq<Act>, x: Addr, calm: bool)
    requires
        met_before(h, cfg, l, b, g, x, calm),
        goes_on(b, g, |y: Act| may_be(true, calm, y)),
        all_judged(h, g),
        all_to(h, g, x),
    ensures
        met(h, cfg, l, g, x),
        !calm ==> just_met(h, cfg, l, g, x),
{
    let n = lemma_met_on(h, cfg, l, b, g, x, calm);
    reveal(met);
    reveal(just_met);
    assert(window_full(h, cfg, l, g.take(n), x));
}

/// The step that lets the window grow takes a packet, by the mark it finds.
proof fn lemma_grow_step(a: LdState, act: LdAct, b: LdState, addrs: Map<PathId, Addr>, y: Act)
    requires
        step_acts(a, act, b, addrs).contains(y),
        y is Counted,
        y->Counted_grow,
        a.v.cc.dom() == set![0u64],
    ensures
        act is Pump,
        lets(a),
{
    let ys = step_acts(a, act, b, addrs);
    let i = choose|i: int| 0 <= i < ys.len() && ys[i] == y;
    if act is Pump && i > 0 {
        let e = a.v.backlog[0];
        crate::home_cc::lemma_persist_kind(b.v, e, act->Pump_mad, addrs, e.records.len() as int);
        assert(false);
    }
}

/// The steps from the `o`th on, of which the last alone may mark the window.
#[verifier::spinoff_prover]
pub proof fn lemma_steps_may(r: LdRun, addrs: Map<PathId, Addr>, o: int, down: bool, calm: bool)
    requires
        ld_ok(r),
        homed(r, 0),
        0 <= o <= r.steps.len(),
        marks_last(r, o),
        lets(r.at(o)) ==> down,
        calm ==> forall|v: int| o <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Acked),
    ensures
        steps_all(r, addrs, o, |y: Act| may_be(down, calm, y)),
{
    reveal(steps_all);
    assert forall|v: int, y: Act| o <= v < r.steps.len() && #[trigger] step_acts(r.at(v), r.steps[v].act, r.steps[v].to, addrs).contains(y) implies may_be(
        down, calm, y) by {
        let ys = step_acts(r.at(v), r.steps[v].act, r.steps[v].to, addrs);
        let i = choose|i: int| 0 <= i < ys.len() && ys[i] == y;
        lemma_homed(r, 0, v);
        if y is Counted && y->Counted_grow {
            lemma_grow_step(r.at(v), r.steps[v].act, r.steps[v].to, addrs, y);
            assert forall|w: int| o <= w < v implies !((#[trigger] r.steps[w]).act is Limited) by {
                reveal(marks_last);
            }
            lemma_flag_back(r, o, v, 0);
        }
        if y is Acked {
            if r.steps[v].act is Pump && i > 0 {
                let e = r.at(v).v.backlog[0];
                crate::home_cc::lemma_persist_kind(r.steps[v].to.v, e, r.steps[v].act->Pump_mad, addrs, e.records.len() as int);
            }
            assert(r.steps[v].act is Acked);
        }
    }
}

/// A unit's own acts are none of recovery's.
pub proof fn lemma_puts_may(xs: Seq<Act>, down: bool, calm: bool)
    ensures
        puts_all(xs, |y: Act| may_be(down, calm, y)),
{
    reveal(puts_all);
}

// =====================================================================================================================
// The burst
// =====================================================================================================================

/// The bytes of the packets `fs`.
pub open spec fn flown_len(fs: Seq<Flown>) -> nat
    decreases fs.len(),
{
    if fs.len() == 0 { 0 } else { flown_len(fs.drop_last()) + out_packet_len(fs.last().p) }
}

#[verifier::spinoff_prover]
pub proof fn lemma_len_cat(s: Seq<Flown>, t: Seq<Flown>)
    ensures
        flown_len(s + t) == flown_len(s) + flown_len(t),
    decreases t.len(),
{
    let a = s + t;
    if t.len() == 0 {
        assert(a =~= s);
    } else {
        let u = t.drop_last();
        lemma_len_cat(s, u);
        assert(a.drop_last() =~= s + u);
        assert(a.last() == t.last());
        lemma_len_one(a);
        lemma_len_one(t);
    }
}

proof fn lemma_len_one(a: Seq<Flown>)
    requires
        a.len() > 0,
    ensures
        flown_len(a) == flown_len(a.drop_last()) + out_packet_len(a.last().p),
{
}

pub proof fn lemma_ps_len(e: Ev, ps: Seq<SpecOutPacket>)
    requires
        forall|m: int| 0 <= m < flying(ps).len() ==> elic(#[trigger] flying(ps)[m]),
    ensures
        ps_flight(ps) == flown_len(flown(e, ps)),
    decreases ps.len(),
{
    if ps.len() > 0 {
        let (qs, p) = (ps.drop_last(), ps.last());
        assert forall|m: int| 0 <= m < flying(qs).len() implies elic(#[trigger] flying(qs)[m]) by {
            assert(flying(ps)[m] == flying(qs)[m]);
        }
        lemma_ps_len(e, qs);
        assert(elic(p) == eliciting(p.frames));
        if in_flight(p) {
            assert(flying(ps) =~= flying(qs).push(p));
            assert(flying(ps)[flying(qs).len() as int] == p);
            assert(flown(e, ps) =~= flown(e, qs).push(Flown { p, t: ev_now(e), to: ev_peer(e) }));
            assert(flown(e, ps).drop_last() =~= flown(e, qs));
        } else {
            assert(flying(ps) =~= flying(qs));
        }
    }
}

/// `y` starts no burst.
pub open spec fn no_start(y: Act) -> bool {
    !(y is Opened) && !(y is Pto)
}

/// Acts none of which starts a burst add what they send.
pub proof fn lemma_burst_on(h: Seq<Ev>, b: Seq<Act>, g: Seq<Act>)
    requires
        goes_on(b, g, |y: Act| no_start(y)),
        forall|m: int| 0 <= m < flights(h, g).len() ==> elic((#[trigger] flights(h, g)[m]).p),
    ensures
        burst_most(h, g) + flown_len(flights(h, b)) == burst_most(h, b) + flown_len(flights(h, g)),
    decreases g.len(),
{
    reveal(goes_on);
    let q = |y: Act| no_start(y);
    if g.len() == b.len() {
        assert(g.take(b.len() as int) =~= g);
    } else {
        let c = g.drop_last();
        assert(goes_on(b, c, q)) by {
            assert(c.take(b.len() as int) =~= g.take(b.len() as int));
            assert forall|i: int| b.len() <= i < c.len() implies q(#[trigger] c[i]) by {
                assert(c[i] == g[i]);
            }
        }
        assert forall|m: int| 0 <= m < flights(h, c).len() implies elic((#[trigger] flights(h, c)[m]).p) by {
            assert(flights(h, g)[m] == flights(h, c)[m]);
        }
        lemma_burst_on(h, b, c);
        assert(q(g[g.len() - 1]));
        if let Act::Sent { at, ps, .. } = g.last() {
            assert forall|m: int| 0 <= m < flying(ps).len() implies elic(#[trigger] flying(ps)[m]) by {
                assert(flights(h, g)[flights(h, c).len() + m].p == flying(ps)[m]);
            }
            lemma_ps_len(h[at], ps);
            lemma_len_cat(flights(h, c), flown(h[at], ps));
        }
    }
}

/// Loss recovery's packets weigh what the acts' do.
pub proof fn lemma_tied_len(xs: Seq<(PacketKind, SpecRecord)>, fs: Seq<Flown>, m: Map<PathId, Addr>)
    requires
        tied(xs, fs, m),
    ensures
        rec_bytes(xs) == flown_len(fs),
    decreases xs.len(),
{
    reveal(tied);
    if xs.len() > 0 {
        let (ys, gs) = (xs.drop_last(), fs.drop_last());
        assert(tied(ys, gs, m)) by {
            assert forall|i: int| 0 <= i < ys.len() implies recorded(#[trigger] ys[i], gs[i], m) by {
                assert(recorded(xs[i], fs[i], m));
            }
        }
        lemma_tied_len(ys, gs, m);
        assert(recorded(xs[xs.len() - 1], fs[xs.len() - 1], m));
    }
}

/// The steps of a unit sent what its acts did.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_sent(r: LdRun, o: int, fs: Seq<Flown>, gs: Seq<Flown>, m: Map<PathId, Addr>)
    requires
        0 <= o <= r.steps.len(),
        tied(sents(r.steps), fs + gs, m),
        sents(r.steps.take(o)).len() == fs.len(),
    ensures
        flown_len(gs) == sent_bytes(r, o, r.steps.len() as int),
{
    let z = r.steps.len() as int;
    let (xs, all) = (sents(r.steps.take(o)), sents(r.steps));
    assert(r.steps.take(z) =~= r.steps);
    lemma_sent_rec(r, o, z);
    lemma_tied_len(all, fs + gs, m);
    lemma_len_cat(fs, gs);
    lemma_sents_grow(r.steps, o, z);
    assert(xs =~= all.take(xs.len() as int));
    assert(tied(xs, fs, m)) by {
        reveal(tied);
        assert forall|i: int| 0 <= i < xs.len() implies recorded(#[trigger] xs[i], fs[i], m) by {
            assert(recorded(all[i], (fs + gs)[i], m));
        }
    }
    lemma_tied_len(xs, fs, m);
}

/// What the unit starts the burst count by.
#[verifier::opaque]
pub open spec fn burst_how(h: Seq<Ev>, tx: bool, b: Seq<Act>, xs: Seq<Act>, r: LdRun, o: int) -> bool {
    ||| renewed(r, o) && !tx
    ||| r.now_state().v.burst_sent == 0
    ||| r.at(o).v.burst_sent <= burst_most(h, b) && unfired(r, o) && forall|i: int| 0 <= i < xs.len() ==> !((#[trigger] xs[i]) is Opened)
}

/// The connection counts no more of a burst than the acts do.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_burst(h: Seq<Ev>, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        starts_at(h, r, tx, o, b, xs, addrs),
        sents(r.steps.take(o)).len() == flights(h, b).len(),
        burst_how(h, tx, b, xs, r, o),
        flights(h, woven(r, addrs, tx, o, b, xs)) == flights(h, b) + flights(h, xs),
    ensures
        r.now_state().v.burst_sent <= burst_most(h, woven(r, addrs, tx, o, b, xs)),
{
    let (g, z) = (woven(r, addrs, tx, o, b, xs), r.steps.len() as int);
    let gs = flights(h, xs);
    reveal(starts_at);
    reveal(burst_how);
    lemma_unit_sent(r, o, flights(h, b), gs, addrs);
    if renewed(r, o) && !tx {
        lemma_renewed_sent(r, o);
        assert(gs =~= Seq::<Flown>::empty());
    } else if r.now_state().v.burst_sent != 0 {
        lemma_burst_sum(r, o, z);
        let q = |y: Act| no_start(y);
        assert(steps_all(r, addrs, o, q)) by {
            reveal(steps_all);
            reveal(unfired);
            assert forall|v: int, y: Act| o <= v < r.steps.len() && #[trigger] step_acts(r.at(v), r.steps[v].act, r.steps[v].to, addrs).contains(y) implies q(y) by {
                let ys = step_acts(r.at(v), r.steps[v].act, r.steps[v].to, addrs);
                let i = choose|i: int| 0 <= i < ys.len() && ys[i] == y;
                if r.steps[v].act is Pump && i > 0 {
                    let e = r.at(v).v.backlog[0];
                    crate::home_cc::lemma_persist_kind(r.steps[v].to.v, e, r.steps[v].act->Pump_mad, addrs, e.records.len() as int);
                }
            }
        }
        assert(puts_all(xs, q)) by {
            reveal(puts_all);
        }
        lemma_on_woven(r, addrs, tx, o, b, xs, q);
        assert forall|m: int| 0 <= m < flights(h, g).len() implies elic((#[trigger] flights(h, g)[m]).p) by {
            lemma_sents_eliciting(r, z);
            assert(r.steps.take(z) =~= r.steps);
            reveal(tied);
            assert(recorded(sents(r.steps)[m], flights(h, g)[m], addrs));
        }
        lemma_burst_on(h, b, g);
        lemma_len_cat(flights(h, b), gs);
    }
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// The acts `a` have what the connection counts.
pub open spec fn weighs(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, x: Addr) -> bool {
    let c = r.now_state().v.cc[0];
    &&& flight_bytes(h, cfg, l, a, x) == c.bytes_in_flight
    &&& same_window(cc(h, a, x), c)
    &&& r.now_state().v.burst_sent <= burst_most(h, a)
}

proof fn lemma_found_full(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, x: Addr)
    requires
        weighs(h, cfg, l, a, r, x),
        rec_limited(r.now_state().v, 0),
        lets(r.now_state()),
    ensures
        just_met(h, cfg, l, a, x),
{
    lemma_full_now(h, cfg, l, a, x);
}

/// A last step that marks the window leaves the mark right.
proof fn lemma_marked_right(r: LdRun, o: int)
    requires
        ld_ok(r),
        homed(r, 0),
        0 <= o <= r.steps.len(),
        marks_last(r, o),
        !unmarked(r, o),
    ensures
        rec_limited(r.now_state().v, 0),
{
    reveal(unmarked);
    reveal(marks_last);
    let z = r.steps.len() as int;
    let v = choose|v: int| o <= v < z && (#[trigger] r.steps[v]).act is Limited;
    assert(v == z - 1);
    lemma_step_at(r, v);
    lemma_homed(r, 0, v);
    lemma_homed(r, 0, z);
}

/// What the slot of a unit leaves: `spent` if it is not in the midst of a poll.
#[verifier::opaque]
pub open spec fn stands_met(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, x: Addr, spent: bool) -> bool {
    &&& r.now_state().v.burst_sent <= burst_most(h, a)
    &&& lets(r.now_state()) ==> met(h, cfg, l, a, x)
    &&& lets(r.now_state()) && spent ==> just_met(h, cfg, l, a, x)
}

#[verifier::spinoff_prover]
pub proof fn lemma_unit_met(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, x: Addr, calm: bool, spent: bool)
    requires
        starts_at(h, r, tx, o, b, xs, addrs),
        homed(r, 0),
        marks_last(r, o),
        flights(h, woven(r, addrs, tx, o, b, xs)) == flights(h, b) + flights(h, xs),
        all_to(h, woven(r, addrs, tx, o, b, xs), x),
        all_met(h, cfg, l, b, x),
        weighs(h, cfg, l, woven(r, addrs, tx, o, b, xs), r, x),
        lets(r.at(o)) ==> if calm {
            met(h, cfg, l, b, x) && forall|v: int| o <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Acked)
        } else {
            just_met(h, cfg, l, b, x) && flights(h, xs).len() == 0
        },
        spent ==> !calm || rec_limited(r.now_state().v, 0),
    ensures
        all_met(h, cfg, l, woven(r, addrs, tx, o, b, xs), x),
        stands_met(h, cfg, l, woven(r, addrs, tx, o, b, xs), r, x, spent),
{
    let g = woven(r, addrs, tx, o, b, xs);
    let (down, z) = (lets(r.at(o)), r.steps.len() as int);
    assert(ld_ok(r) && 0 <= o <= z) by {
        reveal(starts_at);
    }
    lemma_judged_woven(h, r, addrs, tx, o, b, xs, addrs);
    lemma_steps_may(r, addrs, o, down, calm && down);
    lemma_puts_may(xs, down, calm && down);
    lemma_on_woven(r, addrs, tx, o, b, xs, |y: Act| may_be(down, calm && down, y));
    if down && !calm {
        assert(flights(h, b) + flights(h, xs) =~= flights(h, b));
    }
    lemma_all_on(h, cfg, l, b, g, x, down, calm);
    if lets(r.now_state()) {
        if rec_limited(r.now_state().v, 0) {
            lemma_found_full(h, cfg, l, g, r, x);
            lemma_just(h, cfg, l, g, x);
        } else {
            if !unmarked(r, o) {
                lemma_marked_right(r, o);
            }
            lemma_homed(r, 0, z);
            assert forall|w: int| o <= w < z implies !((#[trigger] r.steps[w]).act is Limited) by {
                reveal(unmarked);
            }
            lemma_flag_back(r, o, z, 0);
            assert(down);
            assert((|y: Act| may_be(down, calm && down, y)) =~= (|y: Act| may_be(true, calm, y)));
            lemma_still_met(h, cfg, l, b, g, x, calm);
        }
    }
    reveal(stands_met);
}

/// Of a life that is over, or whose connection is: nothing of recovery's more.
pub proof fn lemma_put_met(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, xs: Seq<Act>, x: Addr)
    requires
        all_met(h, cfg, l, b, x),
    ensures
        all_met(h, cfg, l, put_all(b, xs), x),
{
    let g = put_all(b, xs);
    let q = |y: Act| may_be(false, false, y);
    lemma_puts_may(xs, false, false);
    lemma_on_put_all(b, xs, q);
    reveal(all_met);
    reveal(goes_on);
    assert forall|i: int| 0 <= i < g.len() implies ((#[trigger] g[i]) matches Act::Counted { k, pn, grow } ==> grow ==> is_acked(g.take(i), k, pn) && met_by(h, cfg, l, g, i, k, pn, x)) by {
        if i < b.len() {
            assert(g.take(b.len() as int)[i] == g[i]);
            assert(b[i] == g[i]);
            if let Act::Counted { k, pn, grow } = g[i] {
                if grow {
                    let e = choose|n: int| 0 <= n <= i && window_full(h, cfg, l, #[trigger] b.take(n), x) && left(h, b.take(n), k, pn, x);
                    assert(g.take(e) =~= g.take(b.len() as int).take(e));
                    assert(g.take(i) =~= g.take(b.len() as int).take(i));
                }
            }
        } else {
            assert(q(g[i]));
        }
    }
}

/// `grows_met`, of the first acts alone.
#[verifier::opaque]
pub open spec fn grows_upto(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Counted { k, pn, grow } ==> grow ==> is_acked(a.take(i), k, pn) && window_met(h, cfg, l, a.take(i), k, pn))
}

#[verifier::spinoff_prover]
pub proof fn lemma_grows_upto(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr)
    requires
        all_met(h, cfg, l, a, x),
        apart_all(pkts(h, a)),
    ensures
        grows_upto(h, cfg, l, a),
{
    reveal(grows_upto);
    reveal(all_met);
    assert forall|i: int| 0 <= i < a.len() implies ((#[trigger] a[i]) matches Act::Counted { k, pn, grow } ==> grow ==> is_acked(a.take(i), k, pn) && window_met(h, cfg, l, a.take(i), k, pn)) by {
        if let Act::Counted { k, pn, grow } = a[i] {
            if grow {
                let n = choose|n: int| 0 <= n <= i && window_full(h, cfg, l, #[trigger] a.take(n), x) && left(h, a.take(n), k, pn, x);
                let c = a.take(i);
                assert(c.take(n) =~= a.take(n));
                lemma_left_found(h, a, n, i, k, pn, x);
            }
        }
    }
}

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// `grows_met` of a life whose acts are these.
#[verifier::spinoff_prover]
pub proof fn lemma_grows_met(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr)
    requires
        all_met(h, cfg, l, l.acts, x),
        apart_all(pkts(h, l.acts)),
    ensures
        grows_met(h, cfg, l),
{
    lemma_grows_upto(h, cfg, l, l.acts, x);
    reveal(grows_met);
    reveal(grows_upto);
}

pub proof fn lemma_apart_first(xs: Seq<Pkt>, ys: Seq<Pkt>)
    requires
        xs.is_prefix_of(ys),
        apart_all(ys),
    ensures
        apart_all(xs),
{
    assert forall|p: int, q: int| 0 <= p < q < xs.len() implies !((#[trigger] xs[p]).k == (#[trigger] xs[q]).k && xs[p].pn == xs[q].pn) by {
        assert(xs[p] == ys[p] && xs[q] == ys[q]);
    }
}

proof fn lemma_pkts_first(h: Seq<Ev>, a: Seq<Act>, n: int, i: int)
    requires
        0 <= n <= i <= a.len(),
    ensures
        pkts(h, a.take(n)).is_prefix_of(pkts(h, a.take(i))),
{
    lemma_pkts_cat(h, a.take(n), a.subrange(n, i));
    assert(a.take(n) + a.subrange(n, i) =~= a.take(i));
}

/// What left is among the packets.
proof fn lemma_left_pkt(h: Seq<Ev>, b: Seq<Act>, k: PacketKind, pn: u64, x: Addr) -> (e: int)
    requires
        left(h, b, k, pn, x),
    ensures
        0 <= e < pkts(h, b).len(),
        pkts(h, b)[e].k == k && pkts(h, b)[e].pn == pn && pkts(h, b)[e].to == x,
{
    let m = choose|m: int| 0 <= m < flights(h, b).len() && (#[trigger] flights(h, b)[m]).p.kind == k && flights(h, b)[m].p.pn == pn && elic(flights(h, b)[m].p)
        && flights(h, b)[m].to == x;
    lemma_flown_pkt(h, b, m)
}

proof fn lemma_left_found(h: Seq<Ev>, a: Seq<Act>, n: int, i: int, k: PacketKind, pn: u64, x: Addr)
    requires
        0 <= n <= i <= a.len(),
        left(h, a.take(n), k, pn, x),
        apart_all(pkts(h, a)),
    ensures
        find_pkt(pkts(h, a.take(n)), k, pn) is Some,
        find_pkt(pkts(h, a.take(i)), k, pn) matches Some(y) && y.to == x,
{
    hide(apart_all);
    hide(find_pkt);
    let (b, c) = (a.take(n), a.take(i));
    let e = lemma_left_pkt(h, b, k, pn, x);
    lemma_find(pkts(h, b), k, pn);
    lemma_pkts_first(h, a, n, i);
    lemma_pkts_first(h, a, i, a.len() as int);
    assert(a.take(a.len() as int) =~= a);
    lemma_apart_first(pkts(h, c), pkts(h, a));
    assert(pkts(h, c)[e] == pkts(h, b)[e]);
    crate::settling::lemma_found(pkts(h, c), e);
}

/// Numbers that rise are apart.
pub proof fn lemma_rise_apart(h: Seq<Ev>, l: Life)
    requires
        numbers_rise(h, l),
    ensures
        apart_all(pkts(h, l.acts)),
{
}

} // verus!

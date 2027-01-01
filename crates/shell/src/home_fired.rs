//! A probe timeout expires when it is due (`master::pto_due`; RFC 9002 §6.2.1, A.9; master clause B7), of the whole lives of a run: only the
//! loss detection timer's steps let one expire (`went::fired_right`), and the acts before such a step give the time it waited for
//! (`home_pto::lemma_pto_is`, `ld_fired::theorem_fired`).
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
#[cfg(verus_keep_ghost)]
use crate::judged_run::{ends_here, lemma_ends_shape, lemma_put_shape};
#[cfg(verus_keep_ghost)]
use crate::woven::end_ld;
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quictls::qsg::fed_one::{fed_cut, last_got, pumps_alone};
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
#[cfg(verus_keep_ghost)]
use crate::ending_heard::cuts_here;
#[cfg(verus_keep_ghost)]
use crate::ending_heard::lemma_cuts_shape;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_step::conn_step_on_reset_candidate;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::{h3s_conn_only, h3s_step_pump};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_marks::marks_last;
#[cfg(verus_keep_ghost)]
use crate::home_room::lemma_has_rs;
#[cfg(verus_keep_ghost)]
use crate::h3_told::lemma_moved;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::{lemma_frames_led, no_answer, rx_step};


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

verus! {

/// Every probe timeout among the acts was due.
#[verifier::opaque]
pub open spec fn all_due(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Pto { k } ==> pto_due(h, cfg, l, a.take(i), k))
}

/// The acts `g` went on from `b` by no probe timeout.
pub open spec fn still_on(b: Seq<Act>, g: Seq<Act>) -> bool {
    &&& b.len() <= g.len() && g.take(b.len() as int) == b
    &&& forall|i: int| b.len() <= i < g.len() ==> !((#[trigger] g[i]) is Pto)
}

pub proof fn lemma_due_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, g: Seq<Act>)
    requires
        all_due(h, cfg, l, b),
        still_on(b, g),
    ensures
        all_due(h, cfg, l, g),
{
    reveal(all_due);
    assert forall|i: int| 0 <= i < g.len() implies ((#[trigger] g[i]) matches Act::Pto { k } ==> pto_due(h, cfg, l, g.take(i), k)) by {
        if i < b.len() {
            assert(g.take(b.len() as int)[i] == g[i]);
            assert(b[i] == g[i]);
            assert(g.take(i) =~= b.take(i));
        }
    }
}

proof fn lemma_still_trans(a: Seq<Act>, b: Seq<Act>, c: Seq<Act>)
    requires
        still_on(a, b),
        still_on(b, c),
    ensures
        still_on(a, c),
{
    let (n, m) = (a.len() as int, b.len() as int);
    assert(c.take(n) =~= b.take(n)) by {
        assert forall|i: int| 0 <= i < n implies c[i] == b[i] by {
            assert(c.take(m)[i] == c[i]);
        }
    }
    assert forall|i: int| n <= i < c.len() implies !((#[trigger] c[i]) is Pto) by {
        if i < m {
            assert(c.take(m)[i] == c[i]);
            assert(!(b[i] is Pto));
        }
    }
}

// =====================================================================================================================
// Steps
// =====================================================================================================================

proof fn lemma_persist_none(v: quic::api_spec::conn_api::SpecRecovery, b: quic::api_spec::conn_api::SpecRecBatch, mad: u64, addrs: Map<PathId, Addr>, n: int)
    ensures
        forall|i: int| 0 <= i < persist_acts(v, b, mad, addrs, n).len() ==> !((#[trigger] persist_acts(v, b, mad, addrs, n)[i]) is Pto),
    decreases n,
{
    if n > 0 {
        lemma_persist_none(v, b, mad, addrs, n - 1);
    }
}

/// Only a PTO's step is one of the acts.
proof fn lemma_step_pto(a: LdState, act: LdAct, b: LdState, addrs: Map<PathId, Addr>, v: int)
    requires
        0 <= v < step_acts(a, act, b, addrs).len(),
        step_acts(a, act, b, addrs)[v] is Pto,
    ensures
        act is Pto,
        v == 0,
        step_acts(a, act, b, addrs).len() == 1,
{
    if act is Pump {
        lemma_persist_none(b.v, a.v.backlog[0], act->Pump_mad, addrs, a.v.backlog[0].records.len() as int);
    }
}

/// A probe timeout among the acts of the steps `i` to `j` is a step's, after those of the steps before it.
pub proof fn lemma_run_pto(r: LdRun, addrs: Map<PathId, Addr>, i: int, j: int, v: int) -> (n: int)
    requires
        0 <= i <= j <= r.steps.len(),
        0 <= v < run_acts(r, addrs, i, j).len(),
        run_acts(r, addrs, i, j)[v] is Pto,
    ensures
        i <= n < j,
        r.steps[n].act is Pto,
        run_acts(r, addrs, i, j).take(v) == run_acts(r, addrs, i, n),
        step_acts(r.at(n), r.steps[n].act, r.steps[n].to, addrs) == seq![run_acts(r, addrs, i, j)[v]],
    decreases j - i,
{
    let xs = run_acts(r, addrs, i, j - 1);
    let ys = step_acts(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, addrs);
    let zs = run_acts(r, addrs, i, j);
    assert(zs == xs + ys);
    if v < xs.len() {
        assert(xs[v] == zs[v]);
        let n = lemma_run_pto(r, addrs, i, j - 1, v);
        assert(zs.take(v) =~= xs.take(v));
        n
    } else {
        assert(ys[v - xs.len()] == zs[v]);
        lemma_step_pto(r.at(j - 1), r.steps[j - 1].act, r.steps[j - 1].to, addrs, v - xs.len());
        assert(zs.take(v) =~= xs);
        assert(ys =~= seq![zs[v]]);
        j - 1
    }
}

/// The steps up to `j` are the cut history's.
proof fn lemma_run_cut(r: LdRun, addrs: Map<PathId, Addr>, i: int, j: int, n: int)
    requires
        0 <= i <= j <= n <= r.steps.len(),
    ensures
        run_acts(cut(r, n), addrs, i, j) == run_acts(r, addrs, i, j),
    decreases j - i,
{
    if i < j {
        lemma_run_cut(r, addrs, i, j - 1, n);
        assert(cut(r, n).steps[j - 1] == r.steps[j - 1]);
        assert(cut(r, n).at(j - 1) == r.at(j - 1));
    }
}

proof fn lemma_run_still(r: LdRun, addrs: Map<PathId, Addr>, a: Seq<Act>, i: int, j: int)
    requires
        unfired(r, i),
        0 <= i,
        a.len() > 0,
    ensures
        still_on(a, join(a, run_acts(r, addrs, i, j))),
{
    let ys = run_acts(r, addrs, i, j);
    let g = a + ys;
    assert(g.take(a.len() as int) =~= a);
    assert forall|v: int| a.len() <= v < g.len() implies !((#[trigger] g[v]) is Pto) by {
        if g[v] is Pto {
            assert(ys[v - a.len()] == g[v]);
            let n = lemma_run_pto(r, addrs, i, j, v - a.len());
            reveal(unfired);
        }
    }
}

// =====================================================================================================================
// Acts woven
// =====================================================================================================================

proof fn lemma_put_still(a: Seq<Act>, x: Act)
    ensures
        still_on(a, put(a, x)),
{
    assert(put(a, x).take(a.len() as int) =~= a);
}

pub proof fn lemma_put_all_still(b: Seq<Act>, xs: Seq<Act>)
    ensures
        still_on(b, put_all(b, xs)),
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(b.take(b.len() as int) =~= b);
    } else {
        lemma_put_all_still(b, xs.drop_last());
        lemma_put_still(put_all(b, xs.drop_last()), xs.last());
        lemma_still_trans(b, put_all(b, xs.drop_last()), put_all(b, xs));
    }
}

/// Steps none of which is a PTO, before acts and after them.
proof fn lemma_weave_still(r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        0 <= o <= r.steps.len(),
        unfired(r, o),
    ensures
        still_on(b, weave(r, addrs, tx, o, b, xs, n)),
    decreases n,
{
    if n <= 0 {
        lemma_join_still(r, addrs, tx, o, b, xs, 0, o);
    } else {
        let a = weave(r, addrs, tx, o, b, xs, n - 1);
        let c = put(a, xs[n - 1]);
        lemma_weave_still(r, addrs, tx, o, b, xs, n - 1);
        lemma_put_still(a, xs[n - 1]);
        lemma_still_trans(b, a, c);
        lemma_join_still(r, addrs, tx, o, c, xs, n, stop(r, tx, o, xs, n - 1));
        lemma_still_trans(b, c, weave(r, addrs, tx, o, b, xs, n));
    }
}

proof fn lemma_join_still(r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, c: Seq<Act>, xs: Seq<Act>, n: int, i: int)
    requires
        0 <= o <= r.steps.len(),
        unfired(r, o),
        i == o || (exists|m: int| i == stop(r, tx, o, xs, m)),
    ensures
        still_on(c, join(c, run_acts(r, addrs, i, stop(r, tx, o, xs, n)))),
        still_on(c, join(c, run_acts(r, addrs, i, r.steps.len() as int))),
{
    if i != o {
        let m = choose|m: int| i == stop(r, tx, o, xs, m);
        lemma_nth_mono(r.steps, tx, o, marks_in(xs, tx, m), marks_in(xs, tx, m));
    }
    assert(unfired(r, i)) by {
        reveal(unfired);
    }
    if c.len() == 0 {
        assert(c.take(0) =~= c);
    } else {
        lemma_run_still(r, addrs, c, i, stop(r, tx, o, xs, n));
        lemma_run_still(r, addrs, c, i, r.steps.len() as int);
    }
}

pub proof fn lemma_woven_still(r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        0 <= o <= r.steps.len(),
        unfired(r, o),
    ensures
        still_on(b, woven(r, addrs, tx, o, b, xs)),
{
    let n = xs.len() as int;
    let a = weave(r, addrs, tx, o, b, xs, n);
    lemma_weave_still(r, addrs, tx, o, b, xs, n);
    lemma_join_still(r, addrs, tx, o, a, xs, n, stop(r, tx, o, xs, n));
    lemma_still_trans(b, a, woven(r, addrs, tx, o, b, xs));
}

/// Steps that mark nothing all stand before the acts.
#[verifier::spinoff_prover]
proof fn lemma_weave_timed(r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        0 <= o <= r.steps.len(),
        0 <= n <= xs.len(),
        b.len() > 0,
        forall|v: int| o <= v < r.steps.len() ==> !marks((#[trigger] r.steps[v]).act, tx),
    ensures
        weave(r, addrs, tx, o, b, xs, n) == put_all(b + run_acts(r, addrs, o, r.steps.len() as int), xs.take(n)),
        stop(r, tx, o, xs, n) == r.steps.len(),
        weave(r, addrs, tx, o, b, xs, n).len() > 0,
    decreases n,
{
    lemma_no_mark(r.steps, tx, o, marks_in(xs, tx, n));
    let c = b + run_acts(r, addrs, o, r.steps.len() as int);
    if n == 0 {
        assert(xs.take(0) =~= Seq::<Act>::empty());
    } else {
        lemma_weave_timed(r, addrs, tx, o, b, xs, n - 1);
        assert(xs.take(n).drop_last() =~= xs.take(n - 1));
        assert(xs.take(n).last() == xs[n - 1]);
        let g = put(put_all(c, xs.take(n - 1)), xs[n - 1]);
        assert(run_acts(r, addrs, r.steps.len() as int, r.steps.len() as int) =~= Seq::<Act>::empty());
        assert(g + Seq::<Act>::empty() =~= g);
    }
}

proof fn lemma_no_mark(s: Seq<LdStep>, tx: bool, i: int, c: nat)
    requires
        0 <= i <= s.len(),
        forall|v: int| i <= v < s.len() ==> !marks((#[trigger] s[v]).act, tx),
    ensures
        nth_mark(s, tx, i, c) == s.len(),
    decreases s.len() - i,
{
    if i < s.len() {
        lemma_no_mark(s, tx, i + 1, c);
    }
}

pub proof fn lemma_woven_timed(r: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        0 <= o <= r.steps.len(),
        b.len() > 0,
        forall|v: int| o <= v < r.steps.len() ==> !marks((#[trigger] r.steps[v]).act, tx),
    ensures
        woven(r, addrs, tx, o, b, xs) == put_all(b + run_acts(r, addrs, o, r.steps.len() as int), xs),
{
    let n = xs.len() as int;
    lemma_weave_timed(r, addrs, tx, o, b, xs, n);
    assert(xs.take(n) =~= xs);
    let g = weave(r, addrs, tx, o, b, xs, n);
    assert(run_acts(r, addrs, r.steps.len() as int, r.steps.len() as int) =~= Seq::<Act>::empty());
    assert(g + Seq::<Act>::empty() =~= g);
}

// =====================================================================================================================
// One step of the timer
// =====================================================================================================================

/// The slot as it stood when step `i` of the timer's was next.
pub open spec fn paused(n: SpecSlot, i: int) -> SpecSlot {
    let q = n.q;
    let c = SpecConn { ld: cut(q.h3s.conn.ld, i), ..q.h3s.conn };
    SpecSlot { q: SpecQuicServer { h3s: SpecH3Server { conn: c, ..q.h3s }, ..q }, ..n }
}

/// What the unit's timer went by, of a client at `x`: `a` the acts before it, `s` the slot before and `n` after.
#[verifier::opaque]
pub open spec fn timer_unit(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, n: SpecSlot, a: Seq<Act>, t: u64, x: Addr, e: LdEnv) -> bool {
    let (o, r) = (s.q.h3s.conn.ld, n.q.h3s.conn.ld);
    &&& home_slot(h, cfg, l, s, a, t, x)
    &&& seen_all(h, cfg, l, a, o, s.addrs, x)
    &&& spaces_told(h, cfg, l, a, o)
    &&& given_too(h, cfg, l, a, o.now_state())
    &&& ld_ok(r) && n.q.h3s.conn.v_phase_spec() is Open
    &&& timed_by(s.q, n.q, e)
    &&& n.addrs == s.addrs
    &&& lone(n.q, 0)
    &&& n.q.h3s.conn.now <= t && r.now_state().clock <= t
    &&& sampled_by(r, t)
    &&& pto_count(h, cfg, l, a) <= 64
    &&& hs_complete(h, cfg, l, a) == (n.q.tls.hs.phase is Complete)
    &&& e.mad == their_mad(tls(h, cfg, l, a).1)
}

/// None sent among steps: the packets sent are those before.
proof fn lemma_unsent_steps(r: LdRun, i: int, j: int)
    requires
        0 <= i <= j <= r.steps.len(),
        forall|v: int| i <= v < j ==> !((#[trigger] r.steps[v]).act is Sent),
    ensures
        sents(r.steps.take(j)) == sents(r.steps.take(i)),
    decreases j - i,
{
    if i < j {
        lemma_unsent_steps(r, i, j - 1);
        assert(r.steps.take(j).drop_last() =~= r.steps.take(j - 1));
        assert(r.steps.take(j).last() == r.steps[j - 1]);
        assert(!(r.steps[j - 1].act is Sent));
        reveal_with_fuel(sents, 1);
        assert(sents(r.steps.take(j)) =~= sents(r.steps.take(j - 1)));
    }
}

/// The timer's steps.
pub proof fn lemma_timer_acts(o: LdRun, r: LdRun, e: LdEnv, t: u64)
    requires
        ld_by(o, r, LdCause::Timer { e, t }),
    ensures
        r.grew(o),
        o.steps.len() <= r.steps.len(),
        calm(o, r),
        hushed(r, o.steps.len() as int),
        lost_by(r, o.steps.len() as int, t),
        forall|v: int| o.steps.len() <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Sent) && !(r.steps[v].act is Named)
            && !(r.steps[v].act is Evicted),
{
    lemma_calm_timed(o, r, e, t);
    lemma_late_timed(o, r, e, t);
    reveal(ld_by);
    reveal(LdRun::grew);
    reveal(hushed);
    assert forall|v: int| o.steps.len() <= v < r.steps.len() implies !((#[trigger] r.steps[v]).act is Sent) && !(r.steps[v].act is Named) && !(
    r.steps[v].act is Evicted) && !(r.steps[v].act is Sample) && !(r.steps[v].act is Reset) && !(r.steps[v].act is Acked) by {
        assert(quic::api_spec::ld_run::caused(LdCause::Timer { e, t }, r.steps[v].act));
    }
}

/// The acts of the steps before step `i` say what recovery had there.
#[verifier::spinoff_prover]
proof fn lemma_paused_stands(h: Seq<Ev>, a: Seq<Act>, o: LdRun, r: LdRun, m: Map<PathId, Addr>, x: Addr, i: int)
    requires
        ld_ok(r),
        homed(r, 0),
        r.grew(o),
        stands(h, a, o, o.steps.len() as int, m, 0, x),
        hushed(r, o.steps.len() as int),
        o.steps.len() <= i <= r.steps.len(),
        forall|v: int| o.steps.len() <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Sent),
        all_judged(h, a),
    ensures
        stands(h, a + run_acts(r, m, o.steps.len() as int, i), cut(r, i), i, m, 0, x),
{
    let n = o.steps.len() as int;
    let p = cut(r, i);
    let ys = run_acts(r, m, n, i);
    lemma_cut(o, r, i);
    lemma_slot_zero();
    assert(ld_ok(o) && unreset(o) && one_addr(m, 0, x) && tied(sents(o.steps), flights(h, a), m) && agrees(a, o, n) && homebody(h, a, x) && a.len() > 0
        && (a[0] is Opened || a[0] is Refused) && apart_all(pkts(h, a))) by {
        reveal(stands);
        assert(o.steps.take(n) =~= o.steps);
    }
    assert(p.steps.take(n) =~= o.steps && p.steps.take(i) =~= p.steps) by {
        reveal(LdRun::grew);
        assert(p.steps.subrange(0, n) == o.steps);
    }
    assert(sents(p.steps) == sents(o.steps)) by {
        lemma_unsent_steps(p, n, i);
    }
    lemma_agrees_grew(a, o, p);
    let fs = flights(h, a);
    assert(fs.is_prefix_of(fs)) by {
        assert(fs.take(fs.len() as int) =~= fs);
    }
    assert(sents(p.steps).len() == fs.len()) by {
        reveal(tied);
    }
    assert(sent_by(h, a, p, i, fs, m));
    lemma_judged_range(h, a, p, m, n, i, fs, m);
    lemma_run_cut(r, m, n, i, i);
    lemma_steps_rec(r, m, n, i);
    lemma_rec_idle(h, a, ys);
    assert(unreset(p)) by {
        reveal(hushed);
        lemma_unreset_on(o, p);
    }
    lemma_rec_home(h, a, ys, x);
    lemma_rec_pkts(h, a, ys);
    assert((a + ys)[0] == a[0]);
    lemma_stand(h, a + ys, p, m, x);
}

/// Recovery's acts send nothing, and are at home anywhere.
proof fn lemma_rec_pkts(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>)
    requires
        starts(a) && a.len() > 0,
        forall|v: int| 0 <= v < ys.len() ==> is_rec(#[trigger] ys[v]),
    ensures
        starts(a + ys),
        strip(a + ys) == strip(a),
        pkts(h, a + ys) == pkts(h, a),
        time_of(h, a + ys) == time_of(h, a),
        frames_in(h, a + ys) == frames_in(h, a),
{
    crate::woven::lemma_strip_add(a, ys);
    assert(join(a, ys) == a + ys);
    lemma_blind(h, a);
    lemma_blind(h, a + ys);
}

proof fn lemma_rec_home(h: Seq<Ev>, a: Seq<Act>, ys: Seq<Act>, x: Addr)
    requires
        homebody(h, a, x),
        starts(a) && a.len() > 0,
        forall|v: int| 0 <= v < ys.len() ==> is_rec(#[trigger] ys[v]) && !(ys[v] is Path),
    ensures
        homebody(h, a + ys, x),
{
    reveal(homebody);
    assert forall|i: int| 0 <= i < (a + ys).len() implies home_act(h, #[trigger] (a + ys)[i], x) by {
        if i < a.len() {
            assert((a + ys)[i] == a[i]);
        } else {
            assert((a + ys)[i] == ys[i - a.len()]);
        }
    }
}

/// The acts of the slot as it stood there.
proof fn lemma_paused_woven(r: LdRun, m: Map<PathId, Addr>, j: int, i: int, a: Seq<Act>)
    requires
        ld_ok(r),
        0 <= j <= i <= r.steps.len(),
        a.len() > 0,
        forall|v: int| j <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Named),
    ensures
        woven(cut(r, i), m, false, j, a, Seq::empty()) == a + run_acts(r, m, j, i),
{
    let p = cut(r, i);
    assert forall|v: int| j <= v < p.steps.len() implies !marks((#[trigger] p.steps[v]).act, false) by {
        assert(p.steps[v] == r.steps[v]);
    }
    lemma_woven_timed(p, m, false, j, a, Seq::empty());
    lemma_run_cut(r, m, j, i, i);
}

/// The round trip and the rest that `sync` says.
#[verifier::spinoff_prover]
proof fn lemma_paused_slot(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, n: SpecSlot, a: Seq<Act>, t: u64, x: Addr, e: LdEnv, i: int)
    requires
        timer_unit(h, cfg, l, s, n, a, t, x, e),
        a.len() > 0,
        s.q.h3s.conn.ld.steps.len() <= i <= n.q.h3s.conn.ld.steps.len(),
        tied(sents(s.q.h3s.conn.ld.steps), flights(h, a), n.addrs),
        one_addr(n.addrs, 0, x),
    ensures
        ({
            let b = a + run_acts(n.q.h3s.conn.ld, n.addrs, s.q.h3s.conn.ld.steps.len() as int, i);
            let v = n.q.h3s.conn.ld.at(i);
            &&& sync(h, cfg, l, b, v, 0, x)
            &&& s.q.h3s.conn.ld.now_state().la[sp(PacketKind::OneRtt)] == top_named(frames_in(h, a), PacketKind::OneRtt)
            &&& v.la[sp(PacketKind::OneRtt)] == top_named(frames_in(h, b), PacketKind::OneRtt)
        }),
{
    let (o, r) = (s.q.h3s.conn.ld, n.q.h3s.conn.ld);
    let (j, m, v) = (o.steps.len() as int, n.addrs, n.q.h3s.conn.now);
    let p = cut(r, i);
    let c = paused(n, i);
    let xs = Seq::<Act>::empty();
    reveal(timer_unit);
    lemma_timer_acts(o, r, e, v);
    lemma_cut(o, r, i);
    lemma_slot_zero();
    lemma_unfold_v_phase_spec(n.q.h3s.conn);
    lemma_unfold_v_phase_spec(c.q.h3s.conn);
    assert(hushed(p, j)) by {
        reveal(hushed);
        assert forall|w: int| j <= w < p.steps.len() implies !((#[trigger] p.steps[w]).act is Named) && !(p.steps[w].act is Sample) && !(p.steps[w].act is Reset)
            && !(p.steps[w].act is Acked) by {
            assert(p.steps[w] == r.steps[w]);
        }
    }
    assert(p.steps.take(j) =~= o.steps && p.steps.take(i) =~= p.steps) by {
        reveal(LdRun::grew);
        assert(p.steps.subrange(0, j) == o.steps);
    }
    lemma_unsent_steps(p, j, i);
    assert(risen(h, a, xs)) by {
        reveal(risen);
        assert(pkts(h, xs).len() == 0);
    }
    assert(flights(h, a) + flights(h, xs) =~= flights(h, a));
    assert forall|w: int| j <= w < p.steps.len() implies !((#[trigger] p.steps[w]).act is Evicted) by {
        assert(p.steps[w] == r.steps[w]);
    }
    crate::probe_owed::lemma_made_none(h, cfg, l, p, c.addrs, false, j, a, xs);
    lemma_quiet_slot(h, cfg, l, s, c, a, xs, false, t, x);
    lemma_paused_woven(r, m, j, i, a);
    reveal(home_slot);
    reveal(sync);
}

/// The spaces given up and the backoff.
#[verifier::spinoff_prover]
proof fn lemma_paused_tally(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, n: SpecSlot, a: Seq<Act>, t: u64, x: Addr, e: LdEnv, i: int)
    requires
        timer_unit(h, cfg, l, s, n, a, t, x, e),
        a.len() > 0 && starts(a),
        s.q.h3s.conn.ld.steps.len() <= i <= n.q.h3s.conn.ld.steps.len(),
        pto_count(h, cfg, l, a) == s.q.h3s.conn.ld.now_state().v.pto_count,
        timed(s.q.h3s.conn.ld.now_state()),
    ensures
        ({
            let b = a + run_acts(n.q.h3s.conn.ld, n.addrs, s.q.h3s.conn.ld.steps.len() as int, i);
            let p = cut(n.q.h3s.conn.ld, i);
            &&& tls(h, cfg, l, b) == tls(h, cfg, l, a)
            &&& spaces_told(h, cfg, l, b, p)
            &&& pto_count(h, cfg, l, b) == p.now_state().v.pto_count
            &&& timed(p.now_state())
        }),
{
    hide(tls::server::spec_on_crypto);
    let (o, r) = (s.q.h3s.conn.ld, n.q.h3s.conn.ld);
    let (j, m) = (o.steps.len() as int, n.addrs);
    let p = cut(r, i);
    let ys = run_acts(r, m, j, i);
    let b = a + ys;
    reveal(timer_unit);
    lemma_timer_acts(o, r, e, n.q.h3s.conn.now);
    lemma_cut(o, r, i);
    lemma_steps_rec(r, m, j, i);
    lemma_rec_pkts(h, a, ys);
    lemma_blind_tls(h, cfg, l, l, a);
    lemma_blind_tls(h, cfg, l, l, b);
    lemma_calm_count(o, p);
    lemma_paused_woven(r, m, j, i, a);
    assert(spaces_told(h, cfg, l, b, p)) by {
        reveal(spaces_told);
        assert forall|k: PacketKind| #[trigger] discarded(h, cfg, l, b, k) == given_up(p.now_state(), k) by {
            assert(given_up(p.now_state(), k) == given_up(o.now_state(), k));
            assert(discarded(h, cfg, l, a, k) == given_up(o.now_state(), k));
            lemma_rec_discards(h, cfg, l, a, ys, k);
        }
    }
    assert(a.is_prefix_of(b)) by {
        assert(b.take(a.len() as int) =~= a);
    }
    lemma_tally_weave(h, cfg, l, a, Seq::empty(), o, p, m, false, b);
}

/// Recovery's acts discard nothing.
proof fn lemma_rec_discards(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ys: Seq<Act>, k: PacketKind)
    requires
        tls(h, cfg, l, a + ys) == tls(h, cfg, l, a),
        forall|v: int| 0 <= v < ys.len() ==> is_rec(#[trigger] ys[v]),
    ensures
        discarded(h, cfg, l, a + ys, k) == discarded(h, cfg, l, a, k),
{
    let b = a + ys;
    if k is Initial {
        if discarded(h, cfg, l, a, k) {
            let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind is Handshake);
            assert(b[i] == a[i]);
        }
        if discarded(h, cfg, l, b, k) {
            let i = choose|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Opened { p, .. } && p.kind is Handshake);
            if i >= a.len() {
                assert(is_rec(ys[i - a.len()]));
            }
            assert(b[i] == a[i]);
        }
    }
}

/// Before step `i` of the timer's: what its time is read off.
#[verifier::spinoff_prover]
proof fn lemma_paused_seen(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, n: SpecSlot, a: Seq<Act>, t: u64, x: Addr, e: LdEnv, i: int)
    requires
        timer_unit(h, cfg, l, s, n, a, t, x, e),
        all_judged(h, a),
        s.q.h3s.conn.ld.steps.len() <= i <= n.q.h3s.conn.ld.steps.len(),
    ensures
        ({
            let b = a + run_acts(n.q.h3s.conn.ld, n.addrs, s.q.h3s.conn.ld.steps.len() as int, i);
            &&& seen_all(h, cfg, l, b, cut(n.q.h3s.conn.ld, i), n.addrs, x)
            &&& time_of(h, b) == t
            &&& tls(h, cfg, l, b) == tls(h, cfg, l, a)
        }),
{
    hide(tls::server::spec_on_crypto);
    let (o, r) = (s.q.h3s.conn.ld, n.q.h3s.conn.ld);
    let (j, m, v) = (o.steps.len() as int, n.addrs, n.q.h3s.conn.now);
    let ys = run_acts(r, m, j, i);
    let b = a + ys;
    let p = cut(r, i);
    let c = paused(n, i);
    reveal(timer_unit);
    lemma_timer_acts(o, r, e, v);
    lemma_cut(o, r, i);
    lemma_slot_zero();
    lemma_steps_rec(r, m, j, i);
    assert(stands(h, a, o, j, m, 0, x) && numbers_rise(h, Life { acts: a, ..l }) && pto_count(h, cfg, l, a) == o.now_state().v.pto_count && timed(
        o.now_state(),
    )) by {
        reveal(seen_all);
    }
    assert(a.len() > 0 && starts(a) && (a[0] is Opened || a[0] is Refused) && tied(sents(o.steps), flights(h, a), m) && homebody(h, a, x) && one_addr(
        m,
        0,
        x,
    )) by {
        reveal(stands);
    }
    lemma_paused_stands(h, a, o, r, m, x, i);
    lemma_rec_pkts(h, a, ys);
    lemma_blind_tls(h, cfg, l, l, a);
    lemma_blind_tls(h, cfg, l, l, b);
    lemma_paused_slot(h, cfg, l, s, n, a, t, x, e, i);
    lemma_paused_tally(h, cfg, l, s, n, a, t, x, e, i);
    assert(numbers_rise(h, Life { acts: b, ..l })) by {
        lemma_blind(h, a);
    }
    assert(homebody(h, b, x)) by {
        reveal(stands);
    }
    assert(b[0] == a[0]);
    assert(o.now_state().la[sp(PacketKind::OneRtt)] is Some ==> hs_complete(h, cfg, l, a)) by {
        reveal(seen_all);
    }
    assert(time_of(h, a) == t) by {
        reveal(home_slot);
    }
    lemma_home_path(h, cfg, l, b, x);
    assert(waits(h, cfg, l, b, p.now_state()) && nears(h, cfg, l, b, p.now_state(), x) && p.now_state().v.rtt[0] == rtt(h, cfg, l, b, x)) by {
        reveal(sync);
    }
    reveal(spaces_told);
    reveal(seen_all);
}

/// A probe timeout of the timer's step `i` was due by the acts before it.
#[verifier::spinoff_prover]
proof fn lemma_step_due(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, n: SpecSlot, a: Seq<Act>, t: u64, x: Addr, e: LdEnv, i: int) -> (k: PacketKind)
    requires
        timer_unit(h, cfg, l, s, n, a, t, x, e),
        t < crate::io::CLOCK_END,
        all_judged(h, a),
        s.q.h3s.conn.ld.steps.len() <= i < n.q.h3s.conn.ld.steps.len(),
        n.q.h3s.conn.ld.steps[i].act is Pto,
    ensures
        step_acts(n.q.h3s.conn.ld.at(i), n.q.h3s.conn.ld.steps[i].act, n.q.h3s.conn.ld.steps[i].to, n.addrs) == seq![Act::Pto { k }],
        pto_due(h, cfg, l, a + run_acts(n.q.h3s.conn.ld, n.addrs, s.q.h3s.conn.ld.steps.len() as int, i), k),
{
    hide(tls::server::spec_on_crypto);
    let (o, r) = (s.q.h3s.conn.ld, n.q.h3s.conn.ld);
    let b = a + run_acts(r, n.addrs, o.steps.len() as int, i);
    let full = hs_complete(h, cfg, l, a);
    lemma_paused_seen(h, cfg, l, s, n, a, t, x, e, i);
    reveal(timer_unit);
    reveal(pto_due);
    lemma_slot_zero();
    lemma_timer_acts(o, r, e, n.q.h3s.conn.now);
    lemma_cut(o, r, i);
    assert(r.steps[i].act == (LdAct::Pto { e, t: n.q.h3s.conn.now })) by {
        reveal(ld_by);
        assert(quic::api_spec::ld_run::caused(LdCause::Timer { e, t: n.q.h3s.conn.now }, r.steps[i].act));
    }
    assert(t < long_time());
    lemma_homed(r, 0, r.steps.len() as int);
    assert(e.active == 0);
    assert(o.now_state().v.pto_count <= quic::api::recovery::MAX_PTO_SHIFT) by {
        reveal(seen_all);
    }
    let k = theorem_fired(o, r, e, n.q.h3s.conn.now, i, full, t);
    lemma_pto_is(h, cfg, l, b, cut(r, i), n.addrs, x, k);
    k
}

/// A PTO's step names a space.
pub proof fn lemma_pto_some(o: LdRun, r: LdRun, e: LdEnv, t: u64, i: int) -> (k: PacketKind)
    requires
        ld_ok(r),
        0 <= i < r.steps.len(),
        r.steps[i].act == (LdAct::Pto { e, t }),
    ensures
        quic::api::ld_timer::rfc_pto_time_and_space(r.at(i).v, e) matches Some(y) && y.1 == k,
        e.live[sp(k)],
{
    quic::api_spec::ld_thm::lemma_at(r, i);
    let y = quic::api::ld_timer::rfc_pto_time_and_space(r.at(i).v, e)->0;
    y.1
}

/// The whole unit.
#[verifier::spinoff_prover]
proof fn lemma_timer_due(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, n: SpecSlot, a: Seq<Act>, xs: Seq<Act>, tx: bool, t: u64, x: Addr, e: LdEnv)
    requires
        timer_unit(h, cfg, l, s, n, a, t, x, e),
        t < crate::io::CLOCK_END,
        all_judged(h, a),
        a.len() > 0,
        all_due(h, cfg, l, a),
    ensures
        all_due(h, cfg, l, woven(n.q.h3s.conn.ld, n.addrs, tx, s.q.h3s.conn.ld.steps.len() as int, a, xs)),
{
    let (o, r) = (s.q.h3s.conn.ld, n.q.h3s.conn.ld);
    let (j, z) = (o.steps.len() as int, r.steps.len() as int);
    let ys = run_acts(r, n.addrs, j, z);
    let b = a + ys;
    assert(ld_by(o, r, LdCause::Timer { e, t: n.q.h3s.conn.now })) by {
        reveal(timer_unit);
    }
    lemma_timer_acts(o, r, e, n.q.h3s.conn.now);
    lemma_woven_timed(r, n.addrs, tx, j, a, xs);
    assert(all_due(h, cfg, l, b)) by {
        reveal(all_due);
        assert forall|v: int| 0 <= v < b.len() implies ((#[trigger] b[v]) matches Act::Pto { k } ==> pto_due(h, cfg, l, b.take(v), k)) by {
            if v < a.len() {
                assert(b[v] == a[v]);
                assert(b.take(v) =~= a.take(v));
            } else if b[v] is Pto {
                let w = v - a.len();
                assert(ys[w] == b[v]);
                let i = lemma_run_pto(r, n.addrs, j, z, w);
                let k = lemma_step_due(h, cfg, l, s, n, a, t, x, e, i);
                assert(b.take(v) =~= a + ys.take(w));
                assert(seq![ys[w]][0] == seq![Act::Pto { k }][0]);
            }
        }
    }
    lemma_put_all_still(b, xs);
    lemma_due_on(h, cfg, l, b, put_all(b, xs));
}

// =====================================================================================================================
// A unit
// =====================================================================================================================

/// The packets heard measure by the clock.
proof fn lemma_ran_sampled(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, now: u64, t: u64)
    requires
        ld_ok(n),
        log_ran(o, n, b, i, now),
        forall|k: int| i <= k < b.len() && (#[trigger] b[k]) is Got ==> no_reply(b[k]->Got_p.frames),
        sampled_by(o, t),
        now <= t && n.now_state().clock <= t,
    ensures
        n.grew(o),
        sampled_by(n, t),
    decreases b.len(),
{
    reveal_with_fuel(log_ran, 1);
    if b.len() <= i {
        lemma_idle_grew(o, n);
        lemma_sampled_idle(o, n, t);
    } else {
        let m = choose|m: LdRun| log_ran(o, m, b.drop_last(), i, now) && #[trigger] entry_ran(m, n, b.drop_last(), b.last(), now);
        assert forall|k: int| i <= k < b.drop_last().len() && (#[trigger] b.drop_last()[k]) is Got implies no_reply(b.drop_last()[k]->Got_p.frames) by {
            assert(b.drop_last()[k] == b[k]);
        }
        let e = b[b.len() - 1];
        if e is Got {
            let p = e->Got_p;
            let xs = of_kind(p.kind, p.frames);
            assert forall|v: int| 0 <= v < xs.len() implies !((#[trigger] xs[v]).1 is PathResponse) by {
                assert(!(p.frames[v] is PathResponse));
            }
            let tp = ack_tp_in(b.drop_last().take(e->Got_seen as int));
            lemma_frames_grew(m, n, xs, now, tp);
            lemma_prefix_ok(m, n);
            lemma_ran_sampled(o, m, b.drop_last(), i, now, t);
            lemma_sampled_frames(m, n, xs, now, tp, t);
        } else {
            lemma_idle_grew(m, n);
            lemma_prefix_ok(m, n);
            lemma_ran_sampled(o, m, b.drop_last(), i, now, t);
            lemma_sampled_idle(m, n, t);
        }
        lemma_grew_trans(o, m, n);
    }
}

/// The history that one went on from is allowed too, and its clock is no later.
pub proof fn lemma_prefix_ok(m: LdRun, n: LdRun)
    requires
        ld_ok(n),
        n.grew(m),
    ensures
        ld_ok(m),
        m.now_state().clock <= n.now_state().clock,
{
    let j = m.steps.len() as int;
    assert(j <= n.steps.len() && n.first == m.first && n.steps.take(j) =~= m.steps) by {
        reveal(LdRun::grew);
    }
    lemma_cut(m, n, j);
    assert(cut(n, j) == m);
    lemma_clock_range(n, j, n.steps.len() as int);
}

/// A unit in which the slot heard: no probe timeout expired, and what it measured it measured by the clock.
#[verifier::spinoff_prover]
proof fn lemma_heard_due(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        w.who.contains_key(c) && w2.who.contains_key(c),
        hears(old, u, new, c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, w2, w2.who[c], x),
        sampled_by(old.slots[c].q.h3s.conn.ld, old.last_now),
        ld_ok(new.slots[c].q.h3s.conn.ld),
        new.slots[c].q.h3s.conn.ld.now_state().clock <= old.last_now,
        old.slots[c].q.h3s.conn.now <= old.last_now,
    ensures
        unfired(new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int),
        sampled_by(new.slots[c].q.h3s.conn.ld, old.last_now),
{
    hide(delivered);
    let j = w.who[c];
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let t = old.last_now;
    lemma_same_who(h, old, u, new, w, w2, c);
    assert(unit_ok(old, u, new) && unit_turn(old, u) && world_ok(old, w)) by {
        reveal(unit_at);
    }
    assert(p.h3s.conn.rs is Some) by {
        reveal(conn_rec);
    }
    let ss = lemma_more_heard(old, u, new, w, w2, c);
    let at = if u is Datagram { old.hist.len() as int } else { stash_ix(old.hist, w.owner, j, old.slots[c]) };
    let ys = heard_more(w.ls[j], p.log, q.log, at, draw_ix(old.hist));
    assert(homebody(h, w2.ls[j].acts, x)) by {
        reveal(stayed);
    }
    let n = w.ls[j].acts.len() as int;
    lemma_home_skip(h, w2.ls[j].acts, n, x);
    lemma_home_skip(h, w2.ls[j].acts.skip(n), ys.len() as int, x);
    assert(w2.ls[j].acts.skip(n).take(ys.len() as int) =~= ys);
    lemma_heard_ran(old, u, new, c);
    let now = clamped(t, p.h3s.conn.now);
    let (e, r) = (p.h3s.conn.ld, q.h3s.conn.ld);
    let m = choose|m: LdRun| #[trigger] calm(e, m) && log_ran(m, r, q.log, p.log.len(), now) && lossless(m, e.steps.len() as int);
    assert(m.grew(e) && forall|v: int| e.steps.len() <= v < m.steps.len() ==> !((#[trigger] m.steps[v]).act is Sample)) by {
        reveal(calm);
    }
    lemma_sampled_on(e, m, t);
    assert forall|k: int| p.log.len() <= k < q.log.len() && (#[trigger] q.log[k]) is Got implies no_reply(q.log[k]->Got_p.frames) by {
        lemma_heard_home(h, q.log, p.log.len() as int, at, draw_ix(old.hist), w.ls[j].acts.len(), x, k);
    }
    lemma_ran_sampled(m, r, q.log, p.log.len(), now, t);
}

/// What the call that heard says of loss recovery.
#[verifier::spinoff_prover]
pub proof fn lemma_heard_ran(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        hears(old, u, new, c),
        old.slots[c].q.h3s.conn.rs is Some,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        ld_ok(new.slots[c].q.h3s.conn.ld),
    ensures
        heard_on(old.slots[c].q, new.slots[c].q, old.last_now),
        unfired(new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int),
        unmarked(new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    reveal(hears);
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(p, d, path, now, rnd, q, ev);
            lemma_went_receive(p, d, path, now, rnd, q, ev);
        },
        Unit::Pump { now, rnd } => {
            lemma_pumped_is(old, u, new);
            let (e, ev, prog) = pumped(old, u, new);
            lemma_went_pump(p, now, rnd, q, ev, prog);
        },
        _ => {},
    }
    reveal(paired);
    reveal(unfired);
    reveal(unmarked);
}

/// Any unit, of a slot that was there and is open.
#[verifier::spinoff_prover]
proof fn lemma_unit_due(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i + 1).0.who[c], x),
        all_due(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]]),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open ==> sampled_by(run[i].slots[c].q.h3s.conn.ld, run[i].last_now),
    ensures
        ({
            let j = led_of(run, units, i + 1).0.who[c];
            &&& all_due(h, cfg, ls[j], whole_of(run, units, i + 1)[j])
            &&& sampled_by(run[i + 1].slots[c].q.h3s.conn.ld, run[i + 1].last_now)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w.who[c];
    let (a, s, n) = (fs[j], old.slots[c], new.slots[c]);
    let (e, r) = (s.q.h3s.conn.ld, n.q.h3s.conn.ld);
    let o = e.steps.len() as int;
    lemma_unit_at(h, cfg, run, units, i);
    lemma_cfg_upto(h, cfg, run, units, i);
    lemma_seen_at(h, cfg, run, units, i);
    lemma_same_who(h, old, u, new, w, w2, c);
    lemma_unit_before(h, old, u, new, w, w2, c);
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    lemma_next_woven(h, old, u, new, w, w2, fs, c, x);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    assert(whole_of(run, units, i + 1)[j] == woven(r, n.addrs, u is Transmit, o, a, xs));
    assert(ld_ok(r) && all_judged(h, a) && 0 <= o <= r.steps.len()) by {
        reveal(starts_at);
    }
    assert(unit_ok(old, u, new) && unit_turn(old, u) && world_ok(old, w) && grows(w.ls, w2.ls)) by {
        reveal(unit_at);
    }
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    lemma_quiet_now(old, u, new);
    lemma_view_clock(h, old, u, new, w, w2, c);
    if hears(old, u, new, c) {
        lemma_heard_due(h, old, u, new, w, w2, c, x);
        assert(!(u is Observe)) by {
            reveal(hears);
        }
        lemma_woven_still(r, n.addrs, u is Transmit, o, a, xs);
        lemma_due_on(h, cfg, ls[j], a, woven(r, n.addrs, u is Transmit, o, a, xs));
    } else {
        lemma_unit_quiet(old, u, new, c);
        assert(forall|v: int| e.steps.len() <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Sample)) by {
            reveal(hushed);
        }
        if u is Observe && u->e is Clock {
            lemma_clock_later(old, u, new);
            lemma_sampled_later(e, old.last_now, new.last_now);
            lemma_unfired_none(r, o);
        } else {
            lemma_sampled_on(e, r, new.last_now);
        }
        reveal(fired_right);
        if unfired(r, o) {
            lemma_woven_still(r, n.addrs, u is Transmit, o, a, xs);
            lemma_due_on(h, cfg, ls[j], a, woven(r, n.addrs, u is Transmit, o, a, xs));
        } else {
            let env = choose|env: LdEnv| #[trigger] timed_by(s.q, n.q, env);
            lemma_timer_here(h, cfg, ls, run, units, i, c, x, env);
            lemma_clock_held(h, cfg, run, units, i);
            lemma_timer_due(h, cfg, ls[j], s, n, a, xs, u is Transmit, old.last_now, x, env);
        }
    }
}

/// At every view the last clock reading is before `CLOCK_END`.
#[verifier::spinoff_prover]
proof fn lemma_clock_held(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        run[k].last_now < crate::io::CLOCK_END,
    decreases k,
{
    if k > 0 {
        lemma_clock_held(h, cfg, run, units, k - 1);
        assert(unit_ok(run[k - 1], units[k - 1], run[k]));
        lemma_quiet_now(run[k - 1], units[k - 1], run[k]);
    }
}

/// The clock's readings do not go back.
proof fn lemma_clock_later(old: SpecServer, u: Unit, new: SpecServer)
    requires
        unit_ok(old, u, new),
        u is Observe && u->e is Clock,
    ensures
        old.last_now <= new.last_now,
        new.slots == old.slots,
{
}

proof fn lemma_view_clock(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        w.who.contains_key(c) && w2.who.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        rec_now(old.slots[c].q.h3s.conn, old.last_now),
        rec_now(new.slots[c].q.h3s.conn, new.last_now),
{
    assert(recs_told(new, w2) && recs_told(old, w)) by {
        reveal(unit_at);
    }
    assert(conn_rec(new.hist, w2.ls[w2.who[c]].acts, new.slots[c].q.h3s.conn, new.slots[c].addrs, new.last_now));
    assert(conn_rec(old.hist, w.ls[w.who[c]].acts, old.slots[c].q.h3s.conn, old.slots[c].addrs, old.last_now));
    reveal(conn_rec);
}

/// What the acts say of TLS is what the slot has.
proof fn lemma_view_tls(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecServer, w: World, fs: Seq<Seq<Act>>, c: ConnId, x: Addr)
    requires
        seen_at(h, cfg, s, w, fs),
        world_ok(s, w),
        s.hist.is_prefix_of(h),
        w.who.contains_key(c),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
        l.tp == w.ls[w.who[c]].tp,
        stayed(h, w, w.who[c], x),
        spaces_told(h, cfg, l, fs[w.who[c]], s.slots[c].q.h3s.conn.ld),
    ensures
        hs_complete(h, cfg, l, fs[w.who[c]]) == (s.slots[c].q.tls.hs.phase is Complete),
        ack_tp_in(s.slots[c].q.log).mad == their_mad(tls(h, cfg, l, fs[w.who[c]]).1),
{
    hide(tls::server::spec_on_crypto);
    let (a, j, q) = (fs[w.who[c]], w.who[c], s.slots[c].q);
    lemma_app_told(h, cfg, l, s, w, fs, c);
    lemma_before_unit(h, cfg, l, s, w, fs, c, x);
    lemma_tp_same(q.log);
    assert(tls_fold(cfg.chains, l.tp, q.log).1 == answers(q.log)) by {
        assert(slot_told(s.hist, s.cfg, w.ls[j], q)) by {
            reveal(heard_ok);
        }
        reveal(ran_ok);
    }
}

/// What the acts at view `i` say of the slot.
pub open spec fn viewed(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, a: Seq<Act>, t: u64, x: Addr) -> bool {
    &&& home_slot(h, cfg, l, s, a, t, x)
    &&& seen_all(h, cfg, l, a, s.q.h3s.conn.ld, s.addrs, x)
    &&& spaces_told(h, cfg, l, a, s.q.h3s.conn.ld)
    &&& given_too(h, cfg, l, a, s.q.h3s.conn.ld.now_state())
    &&& pto_count(h, cfg, l, a) <= 64
    &&& hs_complete(h, cfg, l, a) == (s.q.tls.hs.phase is Complete)
    &&& ack_tp_in(s.q.log).mad == their_mad(tls(h, cfg, l, a).1)
}

#[verifier::spinoff_prover]
pub proof fn lemma_viewed(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= units.len(),
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            let (a, l, s) = (whole_of(run, units, i)[j], ls[j], run[i].slots[c]);
            viewed(h, cfg, l, s, a, run[i].last_now, x)
        }),
{
    hide(server_ok_run);
    lemma_viewed_home(h, cfg, ls, run, units, i, c, x);
    lemma_viewed_count(h, cfg, ls, run, units, i, c);
    lemma_viewed_told(h, cfg, ls, run, units, i, c);
    lemma_viewed_tls(h, cfg, ls, run, units, i, c, x);
}

proof fn lemma_viewed_home(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= units.len(),
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            let (a, l, s) = (whole_of(run, units, i)[j], ls[j], run[i].slots[c]);
            &&& home_slot(h, cfg, l, s, a, run[i].last_now, x)
            &&& seen_all(h, cfg, l, a, s.q.h3s.conn.ld, s.addrs, x)
        }),
{
    hide(server_ok_run);
    lemma_seen_all(h, cfg, ls, run, units, i, c, x);
    lemma_home_upto(h, cfg, ls, run, units, i, x);
    reveal(home_at);
}

/// A view's facts on the slots.
#[verifier::opaque]
pub open spec fn view_good(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World, fs: Seq<Seq<Act>>) -> bool {
    &&& seen_at(h, cfg, s, w, fs)
    &&& world_ok(s, w)
    &&& s.hist.is_prefix_of(h)
}

pub proof fn lemma_viewed_seen(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= units.len(),
    ensures
        view_good(h, cfg, run[i], led_of(run, units, i).0, whole_of(run, units, i)),
{
    hide(server_ok_run);
    lemma_home_upto(h, cfg, led_of(run, units, i).0.ls, run, units, i, arbitrary());
    lemma_seen_at(h, cfg, run, units, i);
    lemma_view_in(h, cfg, run, units, i);
    reveal(view_good);
}

proof fn lemma_viewed_tls(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= units.len(),
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            let (a, l, s) = (whole_of(run, units, i)[j], ls[j], run[i].slots[c]);
            &&& hs_complete(h, cfg, l, a) == (s.q.tls.hs.phase is Complete)
            &&& ack_tp_in(s.q.log).mad == their_mad(tls(h, cfg, l, a).1)
        }),
{
    hide(server_ok_run);
    lemma_viewed_told(h, cfg, ls, run, units, i, c);
    lemma_viewed_seen(h, cfg, run, units, i);
    lemma_good_tls(h, cfg, ls, run[i], led_of(run, units, i).0, whole_of(run, units, i), c, x);
}

proof fn lemma_good_tls(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, s: SpecServer, w: World, fs: Seq<Seq<Act>>, c: ConnId, x: Addr)
    requires
        view_good(h, cfg, s, w, fs),
        tps_as(w, ls),
        w.who.contains_key(c),
        s.slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, w, w.who[c], x),
        spaces_told(h, cfg, ls[w.who[c]], fs[w.who[c]], s.slots[c].q.h3s.conn.ld),
    ensures
        hs_complete(h, cfg, ls[w.who[c]], fs[w.who[c]]) == (s.slots[c].q.tls.hs.phase is Complete),
        ack_tp_in(s.slots[c].q.log).mad == their_mad(tls(h, cfg, ls[w.who[c]], fs[w.who[c]]).1),
{
    hide(tls::server::spec_on_crypto);
    reveal(view_good);
    let j = w.who[c];
    assert(0 <= j < w.ls.len() && w.ls[j].tp == ls[j].tp) by {
        assert(w.ls[j].tp == ls[j].tp);
    }
    lemma_view_tls(h, cfg, ls[j], s, w, fs, c, x);
}

pub(crate) proof fn lemma_viewed_told(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= units.len(),
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            let (a, l, s) = (whole_of(run, units, i)[j], ls[j], run[i].slots[c]);
            &&& spaces_told(h, cfg, l, a, s.q.h3s.conn.ld)
            &&& given_too(h, cfg, l, a, s.q.h3s.conn.ld.now_state())
        }),
{
    hide(server_ok_run);
    let j = led_of(run, units, i).0.who[c];
    lemma_home_tally(h, cfg, ls, run, units, i, c);
    lemma_told_of(h, cfg, ls[j], whole_of(run, units, i)[j], run[i].slots[c].q.h3s.conn.ld);
}

proof fn lemma_told_of(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun)
    requires
        forall|k: PacketKind| #[trigger] discarded(h, cfg, l, a, k) == given_up(r.now_state(), k),
        !(tls(h, cfg, l, a).0.phase is Failed),
    ensures
        spaces_told(h, cfg, l, a, r),
        given_too(h, cfg, l, a, r.now_state()),
{
    reveal(spaces_told);
    reveal(given_too);
}

pub(crate) proof fn lemma_viewed_count(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= units.len(),
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            let (a, l, s) = (whole_of(run, units, i)[j], ls[j], run[i].slots[c]);
            pto_count(h, cfg, l, a) <= 64
        }),
{
    hide(server_ok_run);
    let j = led_of(run, units, i).0.who[c];
    lemma_tally_upto(h, cfg, ls, run, units, i);
    assert(tally_slot(h, cfg, ls[j], whole_of(run, units, i)[j], run[i].slots[c].q)) by {
        reveal(tally_at);
    }
    reveal(tally_slot);
}

/// What `lemma_timer_due` goes by, of the run.
#[verifier::spinoff_prover]
proof fn lemma_timer_here(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr, e: LdEnv)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i + 1).0.who[c], x),
        quiet_on(run[i].slots[c], run[i + 1].slots[c]),
        timed_by(run[i].slots[c].q, run[i + 1].slots[c].q, e),
        ld_ok(run[i + 1].slots[c].q.h3s.conn.ld),
        run[i + 1].last_now == run[i].last_now,
        rec_now(run[i + 1].slots[c].q.h3s.conn, run[i + 1].last_now),
        sampled_by(run[i + 1].slots[c].q.h3s.conn.ld, run[i].last_now),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            timer_unit(h, cfg, ls[j], run[i].slots[c], run[i + 1].slots[c], whole_of(run, units, i)[j], run[i].last_now, x, e)
        }),
        whole_of(run, units, i)[led_of(run, units, i).0.who[c]].len() > 0,
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w.who[c];
    lemma_unit_at(h, cfg, run, units, i);
    lemma_same_who(h, old, u, new, w, w2, c);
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
    lemma_viewed(h, cfg, ls, run, units, i, c, x);
    lemma_timer_of(h, cfg, ls[j], old.slots[c], new.slots[c], fs[j], old.last_now, x, e);
}

proof fn lemma_timer_of(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, n: SpecSlot, a: Seq<Act>, t: u64, x: Addr, e: LdEnv)
    requires
        viewed(h, cfg, l, s, a, t, x),
        s.q.h3s.conn.v_phase_spec() is Open && n.q.h3s.conn.v_phase_spec() is Open,
        quiet_on(s, n),
        timed_by(s.q, n.q, e),
        ld_ok(n.q.h3s.conn.ld),
        rec_now(n.q.h3s.conn, t),
        sampled_by(n.q.h3s.conn.ld, t),
    ensures
        timer_unit(h, cfg, l, s, n, a, t, x, e),
        a.len() > 0,
{
    assert(a.len() > 0 && lone(s.q, 0)) by {
        reveal(home_slot);
    }
    reveal(timer_unit);
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// At every view the probe timeouts of a life whose client stayed were due.
#[verifier::spinoff_prover]
pub proof fn lemma_due_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        0 <= j < led_of(run, units, k).0.ls.len(),
        stayed(h, led_of(run, units, k).0, j, x),
    ensures
        all_due(h, cfg, ls[j], whole_of(run, units, k)[j]),
        forall|c: ConnId| #[trigger] led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j && run[k].slots[c].q.h3s.conn.v_phase_spec() is Open
            ==> sampled_by(run[k].slots[c].q.h3s.conn.ld, run[k].last_now),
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
        if j < w.ls.len() {
            lemma_stayed_back(h, old, u, new, w, w2, j, x);
            assert forall|m: int| 0 <= m < w.ls.len() implies (#[trigger] w.ls[m]).tp == ls[m].tp by {
                assert(life_grows(w.ls[m], w2.ls[m]));
            }
            lemma_due_upto(h, cfg, ls, run, units, i, j, x);
        }
        assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j && new.slots[c].q.h3s.conn.v_phase_spec() is Open implies all_due(
            h,
            cfg,
            ls[j],
            whole_of(run, units, k)[j],
        ) && sampled_by(new.slots[c].q.h3s.conn.ld, new.last_now) by {
            if w.who.contains_key(c) {
                lemma_same_who(h, old, u, new, w, w2, c);
                lemma_unit_due(h, cfg, ls, run, units, i, c, x);
            } else {
                lemma_born_due(h, cfg, ls, run, units, i, c, x);
            }
        }
        if ends_here(old, u, new, w2, j) {
            let c = leader(w2, j);
            lemma_ends_shape(h, old, u, new, w, w2, fs, j);
            let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
            let r = end_ld(old, u->Transmit_now, new, c);
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            assert(all_due(h, cfg, ls[j], fs[j]));
            lemma_woven_still(r, new.slots[c].addrs, true, o, fs[j], xs);
            lemma_due_on(h, cfg, ls[j], fs[j], woven(r, new.slots[c].addrs, true, o, fs[j], xs));
        } else if crate::ending_heard::cuts_here(old, u, new, w2, j) {
            let c = leader(w2, j);
            crate::ending_heard::lemma_cuts_shape(h, old, u, new, w, w2, fs, j);
            let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
            let r = weave_ld(old, u, new, c);
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            assert(all_due(h, cfg, ls[j], fs[j]));
            lemma_cut_rx(h, old, u, new, w, w2, j, x);
            lemma_woven_still(r, new.slots[c].addrs, false, o, fs[j], xs);
            lemma_due_on(h, cfg, ls[j], fs[j], woven(r, new.slots[c].addrs, false, o, fs[j], xs));
        } else if !(led(w2, j) && new.slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open) {
            let (b, n) = if j < w.ls.len() { (fs[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
            let xs = w2.ls[j].acts.skip(n);
            lemma_put_shape(old, u, new, w, w2, fs, j);
            assert(whole_of(run, units, k)[j] == put_all(b, xs));
            assert(all_due(h, cfg, ls[j], b)) by {
                if j >= w.ls.len() {
                    reveal(all_due);
                }
            }
            lemma_put_all_still(b, xs);
            lemma_due_on(h, cfg, ls[j], b, put_all(b, xs));
        }
    }
}

/// A slot that the datagram made.
#[verifier::spinoff_prover]
proof fn lemma_born_due(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        !led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i + 1).0.who[c], x),
    ensures
        ({
            let j = led_of(run, units, i + 1).0.who[c];
            &&& all_due(h, cfg, ls[j], whole_of(run, units, i + 1)[j])
            &&& sampled_by(run[i + 1].slots[c].q.h3s.conn.ld, run[i + 1].last_now)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w2.who[c];
    let (n, q) = (new.slots[c], new.slots[c].q);
    let r = q.h3s.conn.ld;
    let e = Seq::<Act>::empty();
    lemma_unit_at(h, cfg, run, units, i);
    lemma_cfg_upto(h, cfg, run, units, i);
    lemma_seen_at(h, cfg, run, units, i);
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    let ss = lemma_born_place(h, old, u, new, w, w2, c, x);
    let o = lemma_accept_says(old, u, new, c);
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
    assert(all_due(h, cfg, ls[j], e)) by {
        reveal(all_due);
    }
    lemma_due_on(h, cfg, ls[j], e, woven(r, n.addrs, u is Transmit, 0, e, xs));
    assert(rec_now(q.h3s.conn, new.last_now)) by {
        assert(recs_told(new, w2)) by {
            reveal(unit_at);
        }
        assert(conn_rec(new.hist, w2.ls[j].acts, q.h3s.conn, n.addrs, new.last_now));
        reveal(conn_rec);
    }
    let ys = log_acts(q.log, 1, q.log.len() as int, old.hist.len() as int, draw_ix(old.hist), 0);
    lemma_home_skip(h, w2.ls[j].acts, ys.len() as int, x);
    assert(w2.ls[j].acts.take(ys.len() as int) =~= ys);
    assert forall|k: int| 1 <= k < q.log.len() && (#[trigger] q.log[k]) is Got implies no_reply(q.log[k]->Got_p.frames) by {
        lemma_heard_home(h, q.log, 1, old.hist.len() as int, draw_ix(old.hist), 0, x, k);
    }
    lemma_sampled_new(o, new.last_now);
    lemma_ran_sampled(o, r, q.log, 1, u->Datagram_now, new.last_now);
}

// =====================================================================================================================
// A datagram that ended the connection: the history before the ending packet
// =====================================================================================================================

/// The entries of a log that answer no path's challenge take only steps of packets received: no probe timeout among them.
pub proof fn lemma_ran_rx(o: LdRun, n: LdRun, b: Seq<TlsCall>, i: nat, now: u64)
    requires
        log_ran(o, n, b, i, now),
        forall|k: int| i <= k < b.len() && (#[trigger] b[k]) is Got ==> no_reply(b[k]->Got_p.frames),
    ensures
        n.grew(o),
        forall|v: int| o.steps.len() <= v < n.steps.len() ==> rx_step((#[trigger] n.steps[v]).act),
    decreases b.len(),
{
    reveal_with_fuel(log_ran, 1);
    if b.len() <= i {
        lemma_idle_rx(o, n);
    } else {
        let m = choose|m: LdRun| log_ran(o, m, b.drop_last(), i, now) && #[trigger] entry_ran(m, n, b.drop_last(), b.last(), now);
        assert forall|k: int| i <= k < b.drop_last().len() && (#[trigger] b.drop_last()[k]) is Got implies no_reply(b.drop_last()[k]->Got_p.frames) by {
            assert(b.drop_last()[k] == b[k]);
        }
        lemma_ran_rx(o, m, b.drop_last(), i, now);
        let e = b[b.len() - 1];
        if e is Got {
            let p = e->Got_p;
            let xs = of_kind(p.kind, p.frames);
            assert(no_answer(xs)) by {
                assert forall|v: int| 0 <= v < xs.len() implies !((#[trigger] xs[v]).1 is PathResponse) by {
                    assert(!(p.frames[v] is PathResponse));
                }
            }
            lemma_frames_led(m, n, xs, now, ack_tp_in(b.drop_last().take(e->Got_seen as int)));
        } else {
            lemma_idle_rx(m, n);
        }
        lemma_grew_trans(o, m, n);
        lemma_rx_cat(o, m, n);
    }
}

proof fn lemma_idle_rx(o: LdRun, n: LdRun)
    requires
        ld_idle(o, n),
    ensures
        n.grew(o),
        forall|v: int| o.steps.len() <= v < n.steps.len() ==> rx_step((#[trigger] n.steps[v]).act),
{
    lemma_idle_grew(o, n);
    reveal(ld_idle);
}

proof fn lemma_rx_cat(o: LdRun, m: LdRun, n: LdRun)
    requires
        m.grew(o),
        n.grew(m),
        forall|v: int| o.steps.len() <= v < m.steps.len() ==> rx_step((#[trigger] m.steps[v]).act),
        forall|v: int| m.steps.len() <= v < n.steps.len() ==> rx_step((#[trigger] n.steps[v]).act),
    ensures
        forall|v: int| o.steps.len() <= v < n.steps.len() ==> rx_step((#[trigger] n.steps[v]).act),
{
    lemma_steps_kept(o, m, n);
    assert forall|v: int| o.steps.len() <= v < n.steps.len() implies rx_step((#[trigger] n.steps[v]).act) by {
        if v < m.steps.len() {
            assert(n.steps[v] == m.steps[v]);
        }
    }
}

/// The history before the ending packet of a life whose client stayed took only the steps of packets received.
#[verifier::spinoff_prover]
pub proof fn lemma_cut_rx(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        0 <= j < w2.ls.len(),
        cuts_here(old, u, new, w2, j),
        stayed(h, w2, j, x),
    ensures
        ({
            let c = leader(w2, j);
            let e = old.slots[c].q.h3s.conn.ld;
            let z = weave_ld(old, u, new, c);
            &&& z.grew(e)
            &&& unfired(z, e.steps.len() as int)
            &&& u is Datagram ==> forall|v: int| e.steps.len() <= v < z.steps.len() ==> rx_step((#[trigger] z.steps[v]).act)
            &&& forall|v: int| e.steps.len() <= v < z.steps.len() ==> rx_step((#[trigger] z.steps[v]).act) || z.steps[v].act is Pump
        }),
{
    if u is Pump {
        lemma_pump_cut_rx(old, u->Pump_now, new, leader(w2, j));
        return;
    }
    let c = leader(w2, j);
    let now = u->Datagram_now;
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let z = cut_ld(old, now, new, c);
    let e = p.h3s.conn.ld;
    assert(cut_history(old, now, new, c, z));
    let k = choose|k: int| #[trigger] cut_before(old, now, new, c, k, z);
    let t = clamped(now, p.h3s.conn.now);
    let b = q.log.take(k);
    assert forall|v: int| p.log.len() <= v < b.len() && (#[trigger] b[v]) is Got implies no_reply(b[v]->Got_p.frames) by {
        assert(b[v] == q.log[v]);
        lemma_cut_entry_quiet(h, old, u, new, w, w2, j, x, v);
    }
    lemma_ran_rx(e, z, b, p.log.len(), t);
    assert(unfired(z, e.steps.len() as int)) by {
        reveal(unfired);
    }
}

/// So of a pump: a step of the backlog, then what the calls of TLS left before the packet, in which no packet was heard.
#[verifier::spinoff_prover]
proof fn lemma_pump_cut_rx(old: SpecServer, now: u64, new: SpecServer, c: ConnId)
    requires
        pump_there(old, now, new, c),
    ensures
        ({
            let e = old.slots[c].q.h3s.conn.ld;
            let z = pump_ld(old, now, new, c);
            &&& z.grew(e)
            &&& unfired(z, e.steps.len() as int)
            &&& forall|v: int| e.steps.len() <= v < z.steps.len() ==> rx_step((#[trigger] z.steps[v]).act) || z.steps[v].act is Pump
        }),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let t = clamped(now, p.h3s.conn.now);
    let z = pump_ld(old, now, new, c);
    assert(pump_history(old, now, new, c, z));
    let (k, f, m, v) = choose|k: int, f: int, m: LdRun, v: SpecQuicServer|
        last_got(p.log, q.log, k) && q.log[k]->Got_seen <= k && #[trigger] fed_cut(p, q, k, f, m, z, v, t);
    let e = p.h3s.conn.ld;
    let b = q.log.take(k);
    assert(calm(e, m) && pumps_alone(e, m) && log_ran(m, z, b, p.log.len(), t));
    assert forall|x: int| p.log.len() <= x < b.len() implies !((#[trigger] b[x]) is Got) by {
        reveal(last_got);
        assert(b[x] == q.log[x]);
    }
    lemma_ran_rx(m, z, b, p.log.len(), t);
    assert(m.grew(e)) by {
        reveal(calm);
    }
    lemma_grew_trans(e, m, z);
    assert forall|x: int| e.steps.len() <= x < z.steps.len() implies (rx_step((#[trigger] z.steps[x]).act) || z.steps[x].act is Pump) && !(
    z.steps[x].act is Pto) by {
        if x < m.steps.len() {
            reveal(LdRun::grew);
            assert(z.steps.take(m.steps.len() as int)[x] == m.steps[x]);
        }
    }
    assert(unfired(z, e.steps.len() as int)) by {
        reveal(unfired);
    }
}

/// The datagram was the slot's own, or it reset it, and then recovery's history and the log stayed.
#[verifier::spinoff_prover]
pub proof fn lemma_cut_route(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int)
    requires
        unit_at(h, old, u, new, w, w2),
        0 <= j < w2.ls.len(),
        cuts_here(old, u, new, w2, j),
        u is Datagram,
    ensures
        ({
            let c = leader(w2, j);
            let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
            let (p, q) = (old.slots[c].q, new.slots[c].q);
            ||| shell_route(old, d, from) == SpecRoute::Existing(c) && route_spec(old.route, d) == SpecRoute::Existing(c)
                && delivered(old, c, d, from, now, rnd, new)
            ||| q.log == p.log && q.h3s.conn.ld == p.h3s.conn.ld && new.slots[c].addrs == old.slots[c].addrs
        }),
{
    let c = leader(w2, j);
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    assert(unit_ok(old, u, new)) by {
        reveal(unit_at);
    }
    assert(dispatch_ok(old, d, from, now, rnd, new));
    match shell_route(old, d, from) {
        SpecRoute::Reset(e) if e == c => {
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(p, tail, now, q, ev);
            lemma_reset_kept(p, tail, now, q, ev);
        },
        SpecRoute::NewInitial => {
            assert(initial_ok(old, d, from, now, rnd, new));
            assert(new.slots[c] == old.slots[c]);
        },
        SpecRoute::Existing(e) => {
            assert(e == c && delivered(old, c, d, from, now, rnd, new)) by {
                if e != c {
                    assert(new.slots[c] == old.slots[c]);
                }
            }
        },
        _ => {
            assert(new.slots[c] == old.slots[c]);
        },
    }
}

/// A reset takes no step of recovery and logs nothing.
#[verifier::spinoff_prover]
proof fn lemma_reset_kept(p: SpecQuicServer, tail: Seq<u8>, now: u64, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        qs_reset_step(p, tail, now, q, ev),
    ensures
        q.log == p.log,
        q.h3s.conn.ld == p.h3s.conn.ld,
{
    reveal(qs_reset_step);
    let m = choose|m: SpecH3Server| #[trigger] conn_step_on_reset_candidate(p.h3s.conn, m.conn, tail, now)
        && h3s_conn_only(p.h3s, m) && h3s_step_pump(m, q.h3s, Seq::empty(), ev);
    reveal(h3s_step_pump);
}

/// An entry that such a unit added to the log answers no challenge.
#[verifier::spinoff_prover]
pub proof fn lemma_cut_entry_quiet(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int, x: Addr, k: int)
    requires
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        0 <= j < w2.ls.len(),
        cuts_here(old, u, new, w2, j),
        u is Datagram,
        stayed(h, w2, j, x),
        old.slots[leader(w2, j)].q.log.len() <= k < new.slots[leader(w2, j)].q.log.len(),
        new.slots[leader(w2, j)].q.log[k] is Got,
    ensures
        no_reply(new.slots[leader(w2, j)].q.log[k]->Got_p.frames),
{
    let c = leader(w2, j);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    assert(w2.who.contains_key(c) && w2.who[c] == j);
    lemma_cut_route(h, old, u, new, w, w2, j);
    assert(unit_ok(old, u, new) && world_ok(old, w) && grows(w.ls, w2.ls)) by {
        reveal(unit_at);
    }
    assert(w.who.contains_key(c) && w.who[c] == j) by {
        reveal(unit_at);
        if !w.who.contains_key(c) {
            assert(!old.slots.dom().contains(c));
        }
    }
    assert(hears(old, u, new, c)) by {
        reveal(hears);
    }
    let ss = lemma_more_heard(old, u, new, w, w2, c);
    let at = old.hist.len() as int;
    let ys = heard_more(w.ls[j], p.log, q.log, at, draw_ix(old.hist));
    let n = w.ls[j].acts.len() as int;
    assert(homebody(h, w2.ls[j].acts, x)) by {
        reveal(stayed);
    }
    assert(n <= w2.ls[j].acts.len()) by {
        assert(life_grows(w.ls[j], w2.ls[j]));
    }
    lemma_home_skip(h, w2.ls[j].acts, n, x);
    lemma_home_skip(h, w2.ls[j].acts.skip(n), ys.len() as int, x);
    assert(w2.ls[j].acts.skip(n).take(ys.len() as int) =~= ys);
    lemma_heard_home(h, q.log, p.log.len() as int, at, draw_ix(old.hist), w.ls[j].acts.len(), x, k);
}

/// What a unit of a run that ended such a life left of the history before the ending packet.
#[verifier::spinoff_prover]
pub proof fn lemma_cut_view(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let c = leader(w2, j);
            let e = run[i].slots[c].q.h3s.conn.ld;
            let z = weave_ld(run[i], units[i], run[i + 1], c);
            let o = e.steps.len() as int;
            &&& units[i] is Datagram || units[i] is Pump
            &&& j < w.ls.len() && w.who.contains_key(c) && w.who[c] == j
            &&& run[i].slots[c].q.h3s.conn.v_phase_spec() is Open
            &&& tps_as(w, ls) && stayed(h, w, j, x)
            &&& ld_ok(z) && homed(z, 0) && z.grew(e) && o <= z.steps.len()
            &&& unreset(z)
            &&& one_addr(run[i + 1].slots[c].addrs, 0, x)
            &&& z.at(o) == e.now_state()
            &&& marks_last(z, o)
            &&& unfired(z, o)
            &&& units[i] is Datagram ==> forall|v: int| o <= v < z.steps.len() ==> rx_step((#[trigger] z.steps[v]).act)
            &&& forall|v: int| o <= v < z.steps.len() ==> rx_step((#[trigger] z.steps[v]).act) || z.steps[v].act is Pump
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let c = leader(w2, j);
    lemma_unit_at(h, cfg, run, units, i);
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    lemma_cuts_shape(h, old, u, new, w, w2, fs, j);
    crate::home_used::lemma_life_back(h, cfg, ls, run, units, i, j, x);
    lemma_cut_rx(h, old, u, new, w, w2, j, x);
    lemma_cut_homed(h, cfg, ls, run, units, i, j, x);
    let e = old.slots[c].q.h3s.conn.ld;
    let z = weave_ld(old, u, new, c);
    let o = e.steps.len() as int;
    assert(z.at(o) == e.now_state()) by {
        reveal(LdRun::grew);
        assert(o > 0 ==> z.steps.subrange(0, o)[o - 1] == z.steps[o - 1]);
    }
    assert(unreset(z)) by {
        assert forall|v: int| o <= v < z.steps.len() implies !((#[trigger] z.steps[v]).act is Reset) by {
            assert(rx_step(z.steps[v].act) || z.steps[v].act is Pump);
        }
        lemma_unreset_on(e, z);
    }
    assert(marks_last(z, o)) by {
        reveal(marks_last);
        assert forall|v: int| o <= v < z.steps.len() - 1 implies !((#[trigger] z.steps[v]).act is Limited) by {
            assert(rx_step(z.steps[v].act) || z.steps[v].act is Pump);
        }
    }
}

/// ... on the one path.
#[verifier::spinoff_prover]
proof fn lemma_cut_homed(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
    ensures
        ({
            let c = leader(led_of(run, units, i + 1).0, j);
            &&& homed(weave_ld(run[i], units[i], run[i + 1], c), 0)
            &&& unreset(run[i].slots[c].q.h3s.conn.ld)
            &&& one_addr(run[i + 1].slots[c].addrs, 0, x)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let c = leader(w2, j);
    lemma_unit_at(h, cfg, run, units, i);
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    lemma_cuts_shape(h, old, u, new, w, w2, fs, j);
    crate::home_used::lemma_life_back(h, cfg, ls, run, units, i, j, x);
    assert(w2.who.contains_key(c) && w2.who[c] == j);
    assert(unit_ok(old, u, new) && unit_turn(old, u)) by {
        reveal(unit_at);
    }
    lemma_has_rs(h, cfg, run, units, i, c);
    lemma_home_upto(h, cfg, ls, run, units, i, x);
    assert(lone(old.slots[c].q, 0) && one_addr(old.slots[c].addrs, 0, x) && unreset(old.slots[c].q.h3s.conn.ld)) by {
        reveal(home_at);
        reveal(home_slot);
    }
    if u is Pump {
        crate::ending_heard::lemma_pump_cut_there(old, u, new, c);
        return;
    }
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    lemma_cut_route(h, old, u, new, w, w2, j);
    if shell_route(old, d, from) == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new) {
        lemma_cut_from(h, old, u, new, w, w2, j, x);
        crate::ending_heard::lemma_cut_there(old, c, d, from, now, rnd, new);
        crate::home_unit::lemma_dgram_heard(old, c, d, from, now, rnd, new);
    } else {
        lemma_cuts_shape(h, old, u, new, w, w2, fs, j);
        lemma_still_homed(old, now, new, c);
    }
}

/// With no step of its own, the history before the ending packet is the connection's, on its path.
#[verifier::spinoff_prover]
proof fn lemma_still_homed(old: SpecServer, now: u64, new: SpecServer, c: ConnId)
    requires
        cut_there(old, now, new, c),
        lone(old.slots[c].q, 0),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        new.slots[c].q.h3s.conn.ld == old.slots[c].q.h3s.conn.ld,
    ensures
        homed(cut_ld(old, now, new, c), 0),
{
    let e = old.slots[c].q.h3s.conn.ld;
    let z = cut_ld(old, now, new, c);
    assert(cut_history(old, now, new, c, z));
    let k = choose|k: int| #[trigger] cut_before(old, now, new, c, k, z);
    crate::ending_heard::lemma_cut_grew(e, e, new.slots[c].q.log, old.slots[c].q.log.len(), clamped(now, old.slots[c].q.h3s.conn.now), k, z);
    assert(z.steps =~= e.steps && z.first == e.first) by {
        reveal(LdRun::grew);
    }
    crate::home_run::lemma_slot_zero();
    assert(homed(e, 0));
    reveal(homed);
}

/// ... a datagram from the client's address.
#[verifier::spinoff_prover]
proof fn lemma_cut_from(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        0 <= j < w2.ls.len(),
        cuts_here(old, u, new, w2, j),
        u is Datagram,
        stayed(h, w2, j, x),
        ({
            let c = leader(w2, j);
            let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
            shell_route(old, d, from) == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new)
        }),
    ensures
        u->Datagram_from == x,
{
    let c = leader(w2, j);
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    let n = old.hist.len() as int;
    assert(w2.who.contains_key(c) && w2.who[c] == j);
    assert(unit_ok(old, u, new) && world_ok(old, w) && grows(w.ls, w2.ls) && new.hist.is_prefix_of(h)) by {
        reveal(unit_at);
    }
    assert(old.slots.dom().contains(c));
    assert(w.who.contains_key(c) && w.who[c] == j) by {
        reveal(unit_at);
        if !w.who.contains_key(c) {
            assert(!old.slots.dom().contains(c));
        }
    }
    assert(dispatch_ok(old, d, from, now, rnd, new));
    assert(new.hist == old.hist.push(Ev::Recv { now, from, bytes: d }));
    reveal(stayed);
    lemma_moved(old, u, new, w);
    reveal(moved_next);
    assert(new.hist[n] == h[n]);
    assert(w2.owner.contains_key(n) && w2.owner[n] == j);
}

} // verus!

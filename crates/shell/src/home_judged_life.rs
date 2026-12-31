//! `home_judged::lemma_judged_step` over a whole life: a range of the steps, a unit's woven acts, and every view of a connection, as
//! `home_lasting.rs` lifts its step. So at every view of a life whose client stayed `judged_all` holds (`lemma_judged_upto`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::home::*;
use crate::home_ack::*;
use crate::acked_run::{begins_at, lemma_placed_heard, lemma_placed_less, lemma_unit_begins, lemma_view_begins, lemma_weave_placed, placed};
use crate::exact::*;
use crate::flags::flags_early;
use crate::decided::*;
use crate::home_cc::*;
use crate::home_fired::*;
use crate::home_judged::*;
use crate::home_judged::{excepted, fated, judged_at, judged_in_run, lemma_judged_step, told_front};
use crate::home_told::{lemma_told_carried, lemma_told_grown, lemma_told_none, lemma_told_upto, told_by_acks};
use crate::home_judged::{heard_to, lemma_heard_to, lemma_heard_to_on};
use crate::home_lots::on_time;
use crate::woven::step_acts;
use crate::home_lasting::*;
use crate::home_lots::*;
use crate::home_log::*;
use crate::home_rtt::*;
use crate::home_run::lemma_time_rec;
use crate::home_tally::*;
use crate::home_timed::*;
use crate::home_unit::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::judged_run::*;
use crate::lives::*;
use crate::outs::*;
use crate::wrote::*;
use crate::master::*;
use crate::recs::{flights, flown, recorded, recs_told, tied, Flown};
use crate::strip::is_rec;
use crate::theorem::*;
use crate::woven::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_aloft::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fate::{lemma_fit, lemma_sents_grow};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fence::{lemma_queue_from, pushed, same_batch};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_floor::{floors, lemma_floors_on, lemma_newly_at};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_fold::takes;
#[cfg(verus_keep_ghost)]
use crate::home_lots::takes_judged;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::{homed, lemma_homed_new, lemma_unreset_new, unreset};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::calm;
#[cfg(verus_keep_ghost)]
use crate::recovered::{chain_of, Rec};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_judged::names_at;
#[cfg(verus_keep_ghost)]
use crate::home_told::heard_ack;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_late::{lost_by, lost_right};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::{ld_ok, newly, paid, sents, timed_anew};
use quic::api_spec::ld_run::{LdAct, LdRun, LdState};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_thm::lemma_at;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_path::{no_answer, rx_step};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::of_kind;
#[cfg(verus_keep_ghost)]
use quic::route::SpecRoute;
use quic::api_spec::conn_api::{SpecPathRtt, SpecRecovery};
use quic::datagram::PathId;
use quic::payload::PacketKind;
use quic::route::ConnId;
use quictls::glue::TlsCall;
#[cfg(verus_keep_ghost)]
use quictls::qsg::went::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_ran::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_persist::*;

verus! {

// =====================================================================================================================
// One act that is not recovery's, and steps before the first packet
// =====================================================================================================================

/// No ACK frame's news waits for its loss pass.
pub open spec fn settled(r: LdRun, i: int) -> bool {
    forall|k: PacketKind| !#[trigger] newly(r.steps.take(i), k)
}

/// Act `y`, no recovery's, joins: it moves the clock only where no news waits.
#[verifier::spinoff_prover]
proof fn lemma_judged_put(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Act, r: LdRun, i: int, x: Addr)
    requires
        ld_ok(r),
        homed(r, 0),
        unreset(r),
        0 <= i <= r.steps.len(),
        judged_at(h, cfg, l, a, r, i, x),
        a.len() > 0 && y is Tick ==> settled(r, i),
    ensures
        judged_at(h, cfg, l, put(a, y), r, i, x),
{
    if !is_rec(y) {
        let z = moved(a, y);
        let ys = seq![z];
        assert(put(a, y) =~= a + ys);
        assert(!(z is Acked) && !(z is Lost) && !(z is Counted) && !(z is Persist) && (z is Tick <==> y is Tick));
        lemma_linked_more(a, ys, r, i);
        lemma_lotted_more(h, a, ys, r, i);
        if a.len() == 0 {
            assert(settled(r, i)) by {
                reveal(stamps);
            }
        } else if !(y is Tick) {
            assert((a + ys).drop_last() =~= a);
            assert((a + ys).last() == z);
            assert(time_of(h, a + ys) == time_of(h, a));
        }
        lemma_stamps_more(h, a, ys, r, i);
        lemma_judged_more(h, cfg, l, a, ys, r, i, i, x);
    }
}

proof fn lemma_judged_put_all(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, xs: Seq<Act>, r: LdRun, i: int, x: Addr)
    requires
        ld_ok(r),
        homed(r, 0),
        unreset(r),
        0 <= i <= r.steps.len(),
        judged_at(h, cfg, l, b, r, i, x),
        settled(r, i),
    ensures
        judged_at(h, cfg, l, put_all(b, xs), r, i, x),
    decreases xs.len(),
{
    if xs.len() > 0 {
        lemma_judged_put_all(h, cfg, l, b, xs.drop_last(), r, i, x);
        lemma_judged_put(h, cfg, l, put_all(b, xs.drop_last()), xs.last(), r, i, x);
    }
}

/// While nothing was sent, the recovery has no packet, no news of one and no batch of one.
spec fn blank_at(r: LdRun, v: int) -> bool {
    &&& forall|k: PacketKind| (#[trigger] r.at(v).fl[sp(k)]).len() == 0
    &&& forall|k: PacketKind| !#[trigger] newly(r.steps.take(v), k)
    &&& forall|k: PacketKind| (#[trigger] r.at(v).v.acked_at[sp(k)]) == 0
    &&& forall|c: int| 0 <= c < r.at(v).v.backlog.len() ==> (#[trigger] r.at(v).v.backlog[c]).records.len() == 0
}

proof fn lemma_no_flight(r: LdRun, v: int, i: int)
    requires
        ld_ok(r),
        0 <= v <= i <= r.steps.len(),
        n_sent(r, i) == 0,
    ensures
        forall|k: PacketKind| (#[trigger] r.at(v).fl[sp(k)]).len() == 0,
{
    assert forall|k: PacketKind| (#[trigger] r.at(v).fl[sp(k)]).len() == 0 by {
        if r.at(v).fl[sp(k)].len() > 0 {
            lemma_sents_grow(r.steps, v, i);
            let n = lemma_in_sents(r, v, k, 0);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_blank(r: LdRun, v: int, i: int)
    requires
        ld_ok(r),
        0 <= v <= i <= r.steps.len(),
        n_sent(r, i) == 0,
    ensures
        blank_at(r, v),
    decreases v,
{
    lemma_no_flight(r, v, i);
    if v == 0 {
        assert(r.steps.take(0) =~= Seq::empty());
        assert forall|k: PacketKind| !#[trigger] newly(r.steps.take(0), k) by {
            reveal_with_fuel(newly, 1);
        }
    } else {
        let n = v - 1;
        lemma_blank(r, n, i);
        lemma_at(r, n);
        lemma_fit(r, n);
        let (s, act, z) = (r.at(n), r.steps[n].act, r.at(v));
        assert forall|k: PacketKind| !#[trigger] newly(r.steps.take(v), k) by {
            lemma_newly_at(r, n, k);
            assert(!newly(r.steps.take(n), k));
            if act is Acked {
                assert(s.fl[sp(act->Acked_k)].len() == 0);
                assert(act->Acked_i >= act->Acked_j);
            }
        }
        assert forall|k: PacketKind| (#[trigger] z.v.acked_at[sp(k)]) == 0 by {
            lemma_acked_at_step(s, act, z, k);
            assert(s.v.acked_at[sp(k)] == 0);
            if act is Newly {
                assert(!newly(r.steps.take(n), act->Newly_k));
            }
        }
        lemma_queue_from(s, act, z);
        assert forall|c: int| 0 <= c < z.v.backlog.len() implies (#[trigger] z.v.backlog[c]).records.len() == 0 by {
            let d = z.v.backlog[c];
            if exists|j: int| 0 <= j < s.v.backlog.len() && same_batch(#[trigger] s.v.backlog[j], d) {
                let j = choose|j: int| 0 <= j < s.v.backlog.len() && same_batch(#[trigger] s.v.backlog[j], d);
                assert(s.v.backlog[j].records.len() == 0);
            } else {
                assert(pushed(s, act, d));
                match act {
                    LdAct::Acked { k, .. } => { assert(s.fl[sp(k)].len() == 0); },
                    LdAct::Lost { k, .. } => { assert(s.fl[sp(k)].len() == 0); },
                    LdAct::Evicted { k, .. } => { assert(s.fl[sp(k)].len() == 0); },
                    _ => {},
                }
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_judged_none(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, i: int, x: Addr)
    requires
        ld_ok(r),
        0 <= i <= r.steps.len(),
        n_sent(r, i) == 0,
    ensures
        judged_at(h, cfg, l, Seq::empty(), r, i, x),
        settled(r, i),
{
    let a = Seq::<Act>::empty();
    lemma_linked_none(r, i);
    lemma_blank(r, i, i);
    assert(lotted(h, a, r, i)) by {
        reveal(lotted);
    }
    assert(stamps(h, a, r, i)) by {
        reveal(stamps);
        assert forall|c: int| 0 <= c < r.at(i).v.backlog.len() implies flags_early(a, #[trigger] r.at(i).v.backlog[c]) by {
            assert(r.at(i).v.backlog[c].records.len() == 0);
        }
        assert forall|c: int| 0 <= c < r.at(i).v.backlog.len() implies floor_shown(h, a, #[trigger] r.at(i).v.backlog[c]) by {
            assert(r.at(i).v.backlog[c].records.len() == 0);
        }
    }
    assert(told_front(a, r, i, x)) by {
        reveal(told_front);
        if r.at(i).v.backlog.len() > 0 {
            let c = r.at(i).v.backlog[0];
            assert(c.records.len() == 0);
            if i > 0 {
                lemma_fit(r, i - 1);
            } else {
                lemma_blank(r, 0, 0);
                reveal(ld_ok);
            }
            assert(c.next == 0) by {
                reveal(quic::api::recovery::rec_inv);
            }
            assert(quic::api::recovery::pc_before(c, 0) =~= Seq::empty());
        }
    }
    assert(judged_all(h, cfg, l, a, r, i, x)) by {
        reveal(judged_all);
    }
}

// =====================================================================================================================
// Along the steps
// =====================================================================================================================

/// The steps from `i` to `j`; from `p` on none is the controller's, and each loss pass is at the acts' time.
#[verifier::spinoff_prover]
proof fn lemma_judged_range(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, j: int, p: int, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr,
    e: SpecPathRtt, mad: u64, o: int, t: u64)
    requires
        beside(h, a, r, fs, m, x),
        0 <= o <= i <= j <= r.steps.len(),
        n_sent(r, j) <= flights(h, a).len(),
        judged_at(h, cfg, l, a, r, i, x),
        slot_addr(m, 0) == x,
        unpumped_from(r, p),
        p > i ==> level(h, cfg, l, a, x, e, mad) && ripe_in(r, i, j, e, mad) && heard_to(a, r, p),
        timed_anew(r, 0),
        paid(r, 0),
        p > i ==> floors(r),
        timed_from(r, o, t),
        a.len() > 0,
        placed(a, r, j),
        time_of(h, a) == t,
    ensures
        judged_at(h, cfg, l, a + run_acts(r, m, i, j), r, j, x),
        time_of(h, a + run_acts(r, m, i, j)) == t,
        p > i ==> level(h, cfg, l, a + run_acts(r, m, i, j), x, e, mad),
    decreases j - i,
{
    if i == j {
        assert(a + run_acts(r, m, i, j) =~= a);
    } else {
        let n = j - 1;
        lemma_sents_grow(r.steps, n, j);
        assert(p > i ==> ripe_in(r, i, n, e, mad) && ripe_in(r, n, n + 1, e, mad)) by {
            reveal(ripe_in);
        }
        lemma_placed_less(a, r, n, j);
        lemma_judged_range(h, cfg, l, a, r, i, n, p, fs, m, x, e, mad, o, t);
        let zs = run_acts(r, m, i, n);
        let b = a + zs;
        lemma_steps_rec(r, m, i, n);
        lemma_not_dropped(r, m, i, n);
        lemma_beside_rec(h, a, zs, r, fs, m, x);
        assert(on_time(r.steps[n].act, t)) by {
            reveal(timed_from);
        }
        assert(takes_judged(r.at(n), r.steps[n].act) ==> p > n) by {
            reveal(unpumped_from);
        }
        assert(r.steps[n].act is Pump ==> p > n) by {
            reveal(unpumped_from);
        }
        assert(ld_ok(r)) by {
            reveal(beside);
        }
        lemma_placed_heard(a, r, n, j);
        lemma_heard_to_on(a, zs, r, n, n);
        lemma_judged_step(h, cfg, l, b, r, n, fs, m, x, e, mad);
        assert(a + run_acts(r, m, i, j) =~= b + step_acts(r.at(n), r.steps[n].act, r.steps[n].to, m));
        lemma_steps_rec(r, m, i, j);
        lemma_rec_even(run_acts(r, m, i, j));
        lemma_time_rec(h, a, run_acts(r, m, i, j));
        if p > i {
            lemma_level_add(h, cfg, l, a, run_acts(r, m, i, j), x, e, mad);
        }
    }
}

/// ... joined to the acts `a`.
#[verifier::spinoff_prover]
proof fn lemma_judged_join(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, i: int, j: int, p: int, fs: Seq<Flown>, m: Map<PathId, Addr>, x: Addr,
    e: SpecPathRtt, mad: u64, o: int, t: u64)
    requires
        ld_ok(r),
        stayed_by(h, join(a, run_acts(r, m, i, j)), r, m, x),
        tied(sents(r.steps), fs, m),
        flights(h, a).is_prefix_of(fs),
        0 <= o <= i <= j <= r.steps.len(),
        n_sent(r, j) <= flights(h, a).len(),
        judged_at(h, cfg, l, a, r, i, x),
        unpumped_from(r, p),
        a.len() > 0 && p > i ==> level(h, cfg, l, a, x, e, mad) && ripe_in(r, i, j, e, mad),
        p > i ==> heard_to(a, r, p),
        timed_anew(r, 0),
        paid(r, 0),
        p > i ==> floors(r),
        timed_from(r, o, t),
        a.len() > 0 ==> time_of(h, a) == t,
        a.len() > 0 ==> placed(a, r, j),
    ensures
        judged_at(h, cfg, l, join(a, run_acts(r, m, i, j)), r, j, x),
        a.len() > 0 ==> join(a, run_acts(r, m, i, j)).len() > 0 && time_of(h, join(a, run_acts(r, m, i, j))) == t,
        a.len() == 0 ==> join(a, run_acts(r, m, i, j)) == a,
{
    let ys = run_acts(r, m, i, j);
    if a.len() == 0 {
        assert(a =~= Seq::<Act>::empty());
        assert(flights(h, a).len() == 0) by {
            reveal_with_fuel(flights, 1);
        }
        lemma_judged_none(h, cfg, l, r, j, x);
    } else {
        lemma_stayed_first(h, a, ys, a + ys, r, m, x);
        reveal(stayed_by);
        assert(beside(h, a, r, fs, m, x)) by {
            reveal(beside);
        }
        lemma_judged_range(h, cfg, l, a, r, i, j, p, fs, m, x, e, mad, o, t);
    }
}

// =====================================================================================================================
// A unit
// =====================================================================================================================

/// No act of `xs` moves the clock.
pub open spec fn tickless(xs: Seq<Act>) -> bool {
    forall|v: int| 0 <= v < xs.len() ==> !((#[trigger] xs[v]) is Tick)
}

/// What the woven acts of a unit go by, past what `lasting_from` says: the acts `b` carry `judged_at` at step `o`, the steps from `o` on are at the
/// time `t` of the acts, and a life that begins here begins at that time.
#[verifier::opaque]
pub open spec fn judged_from(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, o: int, b: Seq<Act>, xs: Seq<Act>, x: Addr, t: u64) -> bool {
    &&& judged_at(h, cfg, l, b, r, o, x)
    &&& timed_anew(r, 0)
    &&& paid(r, 0)
    &&& timed_from(r, o, t)
    &&& tickless(xs)
    &&& b.len() > 0 ==> time_of(h, b) == t
    &&& b.len() == 0 && xs.len() > 0 ==> !is_rec(xs[0]) && time_of(h, seq![moved(Seq::empty(), xs[0])]) == t
}

/// The woven acts hold what `b` held, so they name what it named; and so with one more act.
proof fn lemma_heard_weave(r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int, p: int)
    requires
        0 <= n <= xs.len(),
        p > o ==> heard_to(b, r, p),
        p > stop(r, tx, o, xs, n),
        p > o,
    ensures
        heard_to(weave(r, m, tx, o, b, xs, n), r, p),
        n < xs.len() ==> heard_to(put(weave(r, m, tx, o, b, xs, n), xs[n]), r, p),
{
    let a = weave(r, m, tx, o, b, xs, n);
    lemma_weave_extends(r, m, tx, o, b, xs, n);
    assert(a =~= b + a.skip(b.len() as int));
    lemma_heard_to_on(b, a.skip(b.len() as int), r, p, p);
    if n < xs.len() {
        let d = put(a, xs[n]);
        assert(d =~= a + d.skip(a.len() as int));
        lemma_heard_to_on(a, d.skip(a.len() as int), r, p, p);
    }
}

proof fn lemma_weave_extends(r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        0 <= n <= xs.len(),
    ensures
        b.is_prefix_of(weave(r, m, tx, o, b, xs, n)),
    decreases n,
{
    if n > 0 {
        lemma_weave_extends(r, m, tx, o, b, xs, n - 1);
        let a = weave(r, m, tx, o, b, xs, n - 1);
        let d = put(a, xs[n - 1]);
        assert(a.is_prefix_of(d));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_judged_weave_acts(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int, x: Addr,
    p: int, e: SpecPathRtt, mad: u64, t: u64)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        begins_at(h, r, tx, o, b, xs),
        lasting_from(h, cfg, l, r, tx, o, b, xs, x, p, e, mad),
        judged_from(h, cfg, l, r, o, b, xs, x, t),
        homed(r, 0),
        unreset(r),
        0 <= n <= xs.len(),
        stayed_by(h, weave(r, m, tx, o, b, xs, n), r, m, x),
        p > o ==> heard_to(b, r, p),
        p > o ==> floors(r),
    ensures
        judged_at(h, cfg, l, weave(r, m, tx, o, b, xs, n), r, stop(r, tx, o, xs, n), x),
        b.len() > 0 || n > 0 ==> weave(r, m, tx, o, b, xs, n).len() > 0 && time_of(h, weave(r, m, tx, o, b, xs, n)) == t,
        b.len() == 0 && n == 0 ==> weave(r, m, tx, o, b, xs, n).len() == 0,
    decreases n,
{
    hide(judged_at);
    let fs = flights(h, b) + flights(h, xs);
    let j = stop(r, tx, o, xs, n);
    let k = r.steps.len() as int;
    lemma_starts_flights(h, r, tx, o, b, xs, m, n);
    lemma_far(h, r, tx, o, b, xs, m, n);
    reveal(lasting_from);
    reveal(judged_from);
    lemma_weave_placed(h, r, m, tx, o, b, xs, n);
    if n == 0 {
        assert(xs.take(0) =~= Seq::<Act>::empty());
        assert(flights(h, b) + flights(h, xs.take(0)) =~= flights(h, b));
        if p > o {
            lemma_ripe_part(r, o, k, o, j, e, mad);
        }
        lemma_judged_join(h, cfg, l, b, r, o, j, p, fs, m, x, e, mad, o, t);
    } else {
        let (a, y) = (weave(r, m, tx, o, b, xs, n - 1), xs[n - 1]);
        let i = stop(r, tx, o, xs, n - 1);
        let d = put(a, y);
        let ys = run_acts(r, m, i, j);
        let c = join(d, ys);
        crate::judged_run::lemma_judged_weave(h, r, m, tx, o, b, xs, m, n - 1);
        lemma_far(h, r, tx, o, b, xs, m, n - 1);
        lemma_flights_marks(h, xs, n - 1);
        lemma_flights_put(h, a, y);
        assert(flights(h, d) =~= flights(h, b) + flights(h, xs.take(n)));
        let zs = if d.len() == 0 { Seq::<Act>::empty() } else { ys };
        assert(d + zs =~= c);
        assert(c =~= weave(r, m, tx, o, b, xs, n));
        lemma_stayed_first(h, d, zs, c, r, m, x);
        assert(a + d.skip(a.len() as int) =~= d);
        lemma_stayed_first(h, a, d.skip(a.len() as int), d, r, m, x);
        lemma_judged_weave_acts(h, cfg, l, r, tx, o, b, xs, m, n - 1, x, p, e, mad, t);
        if p > i {
            lemma_stops(h, r, tx, o, b, xs, m, n - 1);
            lemma_heard_weave(r, m, tx, o, b, xs, n - 1, p);
        }
        assert(!(y is Tick));
        lemma_judged_put(h, cfg, l, a, y, r, i, x);
        if a.len() > 0 {
            if !is_rec(y) {
                assert(d.drop_last() =~= a);
                assert(d.last() == moved(a, y));
                assert(time_of(h, d) == time_of(h, a));
            }
        } else {
            assert(b.len() == 0 && n == 1);
            assert(a =~= Seq::<Act>::empty());
            assert(d =~= seq![moved(Seq::empty(), xs[0])]);
        }
        assert(d.len() > 0 && time_of(h, d) == t);
        if p > i {
            lemma_stops(h, r, tx, o, b, xs, m, n - 1);
            assert(all_said(xs) && p > o);
            lemma_lasting_weave(h, cfg, l, r, tx, o, b, xs, m, n - 1, x, p, e, mad);
            assert(even_act(y));
            lemma_lasting_put(h, cfg, l, a, y, r, i, x, e, mad);
            lemma_ripe_part(r, o, k, i, j, e, mad);
        }
        lemma_judged_join(h, cfg, l, d, r, i, j, p, fs, m, x, e, mad, o, t);
    }
}

/// The woven acts in front of an act stay as they are under what follows.
proof fn lemma_weave_grows(r: LdRun, m: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, n: int, k: int)
    requires
        0 <= n <= k <= xs.len(),
    ensures
        weave(r, m, tx, o, b, xs, n).is_prefix_of(weave(r, m, tx, o, b, xs, k)),
    decreases k - n,
{
    if n < k {
        lemma_weave_grows(r, m, tx, o, b, xs, n, k - 1);
        let a = weave(r, m, tx, o, b, xs, k - 1);
        assert(a.is_prefix_of(put(a, xs[k - 1])));
    }
}

/// `judged_at` in front of each act of a unit (item 3 of docs/areas/cl-lotfloor.md): the acts before the unit's `n`th carry it at the step
/// where recovery stood.
#[verifier::spinoff_prover]
proof fn lemma_judged_weaves(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, x: Addr, p: int,
    e: SpecPathRtt, mad: u64, t: u64)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        begins_at(h, r, tx, o, b, xs),
        lasting_from(h, cfg, l, r, tx, o, b, xs, x, p, e, mad),
        judged_from(h, cfg, l, r, o, b, xs, x, t),
        homed(r, 0),
        unreset(r),
        stayed_by(h, woven(r, m, tx, o, b, xs), r, m, x),
        p > o ==> heard_to(b, r, p),
        p > o ==> floors(r),
    ensures
        forall|n: int| 0 <= n <= xs.len() ==> judged_at(h, cfg, l, #[trigger] weave(r, m, tx, o, b, xs, n), r, stop(r, tx, o, xs, n), x),
{
    hide(judged_at);
    let k = xs.len() as int;
    assert forall|n: int| 0 <= n <= xs.len() implies judged_at(h, cfg, l, #[trigger] weave(r, m, tx, o, b, xs, n), r, stop(r, tx, o, xs, n), x) by {
        let a = weave(r, m, tx, o, b, xs, n);
        let z = weave(r, m, tx, o, b, xs, k);
        let g = woven(r, m, tx, o, b, xs);
        lemma_weave_grows(r, m, tx, o, b, xs, n, k);
        assert(z.is_prefix_of(g));
        assert(a + g.skip(a.len() as int) =~= g);
        lemma_stayed_first(h, a, g.skip(a.len() as int), g, r, m, x);
        lemma_judged_weave_acts(h, cfg, l, r, tx, o, b, xs, m, n, x, p, e, mad, t);
    }
}

/// After a unit, too.
#[verifier::spinoff_prover]
proof fn lemma_judged_woven(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, x: Addr, p: int,
    e: SpecPathRtt, mad: u64, t: u64)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        begins_at(h, r, tx, o, b, xs),
        lasting_from(h, cfg, l, r, tx, o, b, xs, x, p, e, mad),
        judged_from(h, cfg, l, r, o, b, xs, x, t),
        homed(r, 0),
        unreset(r),
        stayed_by(h, woven(r, m, tx, o, b, xs), r, m, x),
        p > o ==> heard_to(b, r, p),
        p > o ==> floors(r),
    ensures
        judged_at(h, cfg, l, woven(r, m, tx, o, b, xs), r, r.steps.len() as int, x),
{
    hide(judged_at);
    let n = xs.len() as int;
    lemma_weave_placed(h, r, m, tx, o, b, xs, n);
    let k = r.steps.len() as int;
    let fs = flights(h, b) + flights(h, xs);
    let i = stop(r, tx, o, xs, n);
    let a = weave(r, m, tx, o, b, xs, n);
    let ys = run_acts(r, m, i, k);
    lemma_starts_flights(h, r, tx, o, b, xs, m, n);
    lemma_far(h, r, tx, o, b, xs, m, n);
    crate::judged_run::lemma_judged_weave(h, r, m, tx, o, b, xs, m, n);
    assert(xs.take(n) =~= xs);
    let zs = if a.len() == 0 { Seq::<Act>::empty() } else { ys };
    assert(a + zs =~= join(a, ys));
    lemma_stayed_first(h, a, zs, join(a, ys), r, m, x);
    lemma_judged_weave_acts(h, cfg, l, r, tx, o, b, xs, m, n, x, p, e, mad, t);
    assert(unpumped_from(r, p) && (p > o ==> ripe_in(r, o, k, e, mad)) && (all_said(xs) || p <= stop(r, tx, o, xs, 0))) by {
        reveal(lasting_from);
    }
    assert(timed_anew(r, 0) && paid(r, 0) && timed_from(r, o, t)) by {
        reveal(judged_from);
    }
    if a.len() > 0 && p > i {
        assert(all_said(xs) && p > o) by {
            if n > 0 {
                lemma_stops(h, r, tx, o, b, xs, m, n);
            }
        }
        lemma_lasting_weave(h, cfg, l, r, tx, o, b, xs, m, n, x, p, e, mad);
        lemma_ripe_part(r, o, k, i, k, e, mad);
    }
    assert(fs.take(fs.len() as int) =~= fs);
    if p > i {
        lemma_stops(h, r, tx, o, b, xs, m, n);
        lemma_heard_weave(r, m, tx, o, b, xs, n, p);
    }
    lemma_judged_join(h, cfg, l, a, r, i, k, p, fs, m, x, e, mad, o, t);
}

/// The stops only go up.
proof fn lemma_stops(h: Seq<Ev>, r: LdRun, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>, m: Map<PathId, Addr>, n: int)
    requires
        starts_at(h, r, tx, o, b, xs, m),
        0 <= n <= xs.len(),
    ensures
        o <= stop(r, tx, o, xs, 0) <= stop(r, tx, o, xs, n),
    decreases n,
{
    lemma_far(h, r, tx, o, b, xs, m, 0);
    if n > 0 {
        lemma_stops(h, r, tx, o, b, xs, m, n - 1);
        lemma_far(h, r, tx, o, b, xs, m, n);
    }
}

// =====================================================================================================================
// The acts a unit gives
// =====================================================================================================================

/// Each packet a log names, its datagram `h[at]`; and no act of it is the clock's or recovery's.
proof fn lemma_log_plain(log: Seq<TlsCall>, n: int, k: int, at: int, rd: int, m: nat)
    requires
        k <= log.len(),
    ensures
        forall|v: int| 0 <= v < log_acts(log, n, k, at, rd, m).len() ==> {
            let y = #[trigger] log_acts(log, n, k, at, rd, m)[v];
            &&& !(y is Tick) && !is_rec(y)
            &&& (y matches Act::Opened { at: g, .. } ==> g == at)
            &&& (y matches Act::Refused { at: g, .. } ==> g == at)
        },
    decreases k,
{
    if k > n && k > 0 {
        lemma_log_plain(log, n, k - 1, at, rd, m);
    }
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// What a life's acts `a` carry, beside the history `r` of its connection, at its end.
pub open spec fn judged_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, x: Addr) -> bool {
    &&& ld_ok(r)
    &&& homed(r, 0)
    &&& unreset(r)
    &&& settled(r, r.steps.len() as int)
    &&& judged_at(h, cfg, l, a, r, r.steps.len() as int, x)
}

/// A history whose floors are in order owes nothing.
proof fn lemma_owes_nothing(r: LdRun)
    requires
        floors(r),
    ensures
        timed_anew(r, 0),
        paid(r, 0),
        floors(r),
        settled(r, r.steps.len() as int),
{
    reveal(floors);
    reveal(quic::api_spec::ld_floor::kept_up);
    assert(r.steps.take(r.steps.len() as int) =~= r.steps);
}

/// The acts of an open slot are some, and at its time.
proof fn lemma_slot_time(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: SpecSlot, a: Seq<Act>, t: u64, x: Addr)
    requires
        viewed(h, cfg, l, s, a, t, x),
    ensures
        a.len() > 0,
        a[0] is Opened || a[0] is Refused,
        time_of(h, a) == t,
{
    reveal(crate::home_run::home_slot);
}

/// ... from what that frame says: the unit's steps and acts.
#[verifier::spinoff_prover]
proof fn lemma_unit_core(h: Seq<Ev>, cfg: SpecConfig, l: Life, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, a: Seq<Act>, c: ConnId, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        w.who.contains_key(c) && w2.who.contains_key(c),
        w2.who[c] == w.who[c],
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, w2, w.who[c], x),
        viewed(h, cfg, l, old.slots[c], a, old.last_now, x),
        log_good(old.slots[c].q) && log_good(new.slots[c].q),
        lasting_slot(h, cfg, l, a, old.slots[c].q),
        judged_by(h, cfg, l, a, old.slots[c].q.h3s.conn.ld, x),
        told_by_acks(a, old.slots[c].q.h3s.conn.ld),
        floors(new.slots[c].q.h3s.conn.ld),
        ld_ok(new.slots[c].q.h3s.conn.ld),
        homed(new.slots[c].q.h3s.conn.ld, 0),
        unreset(new.slots[c].q.h3s.conn.ld),
        starts_at(h, new.slots[c].q.h3s.conn.ld, u is Transmit, old.slots[c].q.h3s.conn.ld.steps.len() as int, a,
            w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int), new.slots[c].addrs),
        crate::acked_run::begins_at(h, new.slots[c].q.h3s.conn.ld, u is Transmit, old.slots[c].q.h3s.conn.ld.steps.len() as int, a,
            w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int)),
        stayed_by(h, woven(new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, u is Transmit, old.slots[c].q.h3s.conn.ld.steps.len() as int, a,
            w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int)), new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, x),
    ensures
        judged_by(h, cfg, l, woven(new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, u is Transmit, old.slots[c].q.h3s.conn.ld.steps.len() as int, a,
            w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int)), new.slots[c].q.h3s.conn.ld, x),
        u is Transmit ==> forall|n: int| 0 <= n <= w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int).len() ==> judged_at(h, cfg, l,
            #[trigger] weave(new.slots[c].q.h3s.conn.ld, new.slots[c].addrs, u is Transmit, old.slots[c].q.h3s.conn.ld.steps.len() as int, a,
                w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int), n), new.slots[c].q.h3s.conn.ld,
            stop(new.slots[c].q.h3s.conn.ld, u is Transmit, old.slots[c].q.h3s.conn.ld.steps.len() as int,
                w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int), n), x),
{
    hide(judged_at);
    let j = w.who[c];
    let (s, n) = (old.slots[c], new.slots[c]);
    let (e, r) = (s.q.h3s.conn.ld, n.q.h3s.conn.ld);
    let o = e.steps.len() as int;
    let t = old.last_now;
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    lemma_owes_nothing(r);
    lemma_slot_time(h, cfg, l, s, a, t, x);
    assert(judged_at(h, cfg, l, a, e, o, x));
    if u is Observe && u->e is Clock {
        assert(world_ok(old, w) && unit_ok(old, u, new)) by {
            reveal(unit_at);
        }
        lemma_unit_clock(old, u, new, w, w2, c);
        lemma_judged_clock(h, cfg, l, a, r, x, u is Transmit, xs, n.addrs);
    } else {
        let (e0, m0) = (e.now_state().v.rtt[0], ack_tp_in(s.q.log).mad);
        let p = lemma_lasting_on(h, cfg, old, u, new, w, w2, l, a, old.last_now, c, x);
        assert(unit_ok(old, u, new)) by {
            reveal(unit_at);
        }
        lemma_unit_times(h, old, u, new, w, w2, c, x);
        assert(judged_from(h, cfg, l, r, o, a, xs, x, t)) by {
            reveal(judged_from);
            lemma_judged_on(h, cfg, l, a, e, r, x);
        }
        lemma_heard_to(a, e, r, p);
        lemma_judged_woven(h, cfg, l, r, u is Transmit, o, a, xs, n.addrs, x, p, e0, m0, t);
        if u is Transmit {
            lemma_judged_weaves(h, cfg, l, r, true, o, a, xs, n.addrs, x, p, e0, m0, t);
        }
    }
}

/// What `lemma_unit_core` asks of where a slot's steps start.
#[verifier::spinoff_prover]
proof fn lemma_core_begins(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who[c] == led_of(run, units, i).0.who[c],
        0 <= led_of(run, units, i).0.who[c] < led_of(run, units, i).0.ls.len(),
        run[i].slots.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        ({
            let (old, u, new) = (run[i], units[i], run[i + 1]);
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let j = w.who[c];
            crate::acked_run::begins_at(h, new.slots[c].q.h3s.conn.ld, u is Transmit, old.slots[c].q.h3s.conn.ld.steps.len() as int,
                whole_of(run, units, i)[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int))
        }),
{
    hide(server_ok_run);
    lemma_unit_begins(h, cfg, run, units, i, c);
}

/// A slot that was there takes its unit.
#[verifier::spinoff_prover]
proof fn lemma_unit_judged(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i + 1).0.who[c], x),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open ==> lasting_slot(
            h,
            cfg,
            ls[led_of(run, units, i).0.who[c]],
            whole_of(run, units, i)[led_of(run, units, i).0.who[c]],
            run[i].slots[c].q,
        ),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open ==> judged_by(
            h,
            cfg,
            ls[led_of(run, units, i).0.who[c]],
            whole_of(run, units, i)[led_of(run, units, i).0.who[c]],
            run[i].slots[c].q.h3s.conn.ld,
            x,
        ),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open ==> told_by_acks(
            whole_of(run, units, i)[led_of(run, units, i).0.who[c]],
            run[i].slots[c].q.h3s.conn.ld,
        ),
        lasting_slot(h, cfg, ls[led_of(run, units, i + 1).0.who[c]], whole_of(run, units, i + 1)[led_of(run, units, i + 1).0.who[c]], run[i + 1].slots[c].q),
    ensures
        ({
            let j = led_of(run, units, i + 1).0.who[c];
            judged_by(h, cfg, ls[j], whole_of(run, units, i + 1)[j], run[i + 1].slots[c].q.h3s.conn.ld, x)
        }),
        units[i] is Transmit ==> ({
            let j = led_of(run, units, i + 1).0.who[c];
            let (b, xs) = (whole_of(run, units, i)[j], led_of(run, units, i + 1).0.ls[j].acts.skip(led_of(run, units, i).0.ls[j].acts.len() as int));
            let (r, o) = (run[i + 1].slots[c].q.h3s.conn.ld, run[i].slots[c].q.h3s.conn.ld.steps.len() as int);
            forall|n: int| 0 <= n <= xs.len() ==> judged_at(h, cfg, ls[j], #[trigger] weave(r, run[i + 1].slots[c].addrs, true, o, b, xs, n), r, stop(r, true, o, xs, n), x)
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
    lemma_view_back(h, cfg, ls, run, units, i, c, x);
    lemma_view_stayed(h, cfg, ls, run, units, i + 1, c, x);
    lemma_viewed(h, cfg, ls, run, units, i, c, x);
    lemma_log_good(h, cfg, ls, run, units, i, c);
    lemma_log_good(h, cfg, ls, run, units, i + 1, c);
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    lemma_next_woven(h, old, u, new, w, w2, fs, c, x);
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    lemma_same_who(h, old, u, new, w, w2, c);
    assert(whole_of(run, units, i + 1)[j] == woven(r, n.addrs, u is Transmit, o, a, xs));
    assert(ld_ok(r) && homed(r, 0) && unreset(r)) by {
        reveal(stayed_by);
    }
    lemma_unit_before(h, old, u, new, w, w2, c);
    lemma_view_clock(h, old, u, new, w, w2, c);
    assert(ld_ok(r)) by {
        reveal(quic::api_spec::rec_at::rec_at);
    }
    assert(homed(r, 0) && unreset(r)) by {
        reveal(stayed_by);
    }
    assert(floors(r)) by {
        reveal(lasting_slot);
    }
    lemma_core_begins(h, cfg, run, units, i, c);
    lemma_unit_core(h, cfg, ls[j], old, u, new, w, w2, a, c, x);
}

/// A unit's steps are at the clock's last reading, and its acts read it no more; of one that is no clock's.
#[verifier::spinoff_prover]
proof fn lemma_unit_times(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, x: Addr)
    requires
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        w.who.contains_key(c) && w2.who.contains_key(c),
        w2.who[c] == w.who[c],
        old.slots.contains_key(c) && new.slots.contains_key(c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, w2, w.who[c], x),
        ld_ok(new.slots[c].q.h3s.conn.ld),
        !(u is Observe && u->e is Clock),
    ensures
        new.slots[c].q.h3s.conn.ld.grew(old.slots[c].q.h3s.conn.ld),
        timed_from(new.slots[c].q.h3s.conn.ld, old.slots[c].q.h3s.conn.ld.steps.len() as int, old.last_now),
        tickless(w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int)),
{
    assert(world_ok(old, w) && unit_ok(old, u, new)) by {
        reveal(unit_at);
    }
    if hears(old, u, new, c) {
        lemma_heard_tickless(old, u, new, w, w2, c);
        lemma_heard_plain(h, old, u, new, w, w2, c, x);
        lemma_heard_grew(old.slots[c].q, new.slots[c].q, old.last_now);
    } else {
        lemma_quiet_tickless(old, u, new, w, w2, c);
        lemma_unit_quiet(old, u, new, c);
    }
    lemma_unit_timed(h, old, u, new, w, w2, c);
}

/// A unit that reads the clock takes no step of a connection.
proof fn lemma_unit_clock(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        world_ok(old, w),
        w.who.contains_key(c) && w2.who.contains_key(c),
        w2.who[c] == w.who[c],
        acts_as(w2, acts_next(old, u, new, w)),
        unit_ok(old, u, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        u is Observe && u->e is Clock,
    ensures
        new.slots[c] == old.slots[c],
        w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int) == seq![Act::Tick { at: old.hist.len() as int }],
{
    assert(!hears(old, u, new, c)) by {
        reveal(hears);
    }
    lemma_more_quiet(old, u, new, w, w2, c);
    assert(new.slots[c] == old.slots[c]) by {
        reveal(crate::theorem::unit_step);
    }
}

/// The clock's tick joins, where no news waits.
#[verifier::spinoff_prover]
proof fn lemma_judged_clock(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, r: LdRun, x: Addr, tx: bool, xs: Seq<Act>, m: Map<PathId, Addr>)
    requires
        judged_by(h, cfg, l, a, r, x),
        a.len() > 0,
        xs.len() == 1,
        xs[0] is Tick,
        starts_at(h, r, tx, r.steps.len() as int, a, xs, m),
    ensures
        judged_at(h, cfg, l, woven(r, m, tx, r.steps.len() as int, a, xs), r, r.steps.len() as int, x),
{
    hide(judged_at);
    let o = r.steps.len() as int;
    let y = xs[0];
    lemma_judged_put(h, cfg, l, a, y, r, o, x);
    lemma_far(h, r, tx, o, a, xs, m, 1);
    lemma_stops(h, r, tx, o, a, xs, m, 1);
    assert(run_acts(r, m, o, o) =~= Seq::empty());
    assert(put(a, y) + Seq::<Act>::empty() =~= put(a, y));
    assert(a + Seq::<Act>::empty() =~= a);
    assert(woven(r, m, tx, o, a, xs) =~= put(a, y)) by {
        reveal_with_fuel(weave, 2);
    }
}

proof fn lemma_heard_tickless(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        world_ok(old, w),
        w.who.contains_key(c) && w2.who.contains_key(c),
        w2.who[c] == w.who[c],
        acts_as(w2, acts_next(old, u, new, w)),
        unit_ok(old, u, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        hears(old, u, new, c),
    ensures
        tickless(w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int)),
{
    let j = w.who[c];
    let (s, n) = (old.slots[c], new.slots[c]);
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    let ss = lemma_more_heard(old, u, new, w, w2, c);
    let at = if u is Datagram { old.hist.len() as int } else { stash_ix(old.hist, w.owner, j, old.slots[c]) };
    let ys = heard_more(w.ls[j], s.q.log, n.q.log, at, draw_ix(old.hist));
    lemma_log_plain(n.q.log, s.q.log.len() as int, n.q.log.len() as int, at, draw_ix(old.hist), w.ls[j].acts.len());
    assert(xs == ys + ss);
    assert forall|v: int| 0 <= v < xs.len() implies !((#[trigger] xs[v]) is Tick) by {
        if v < ys.len() {
            assert(xs[v] == ys[v]);
        } else {
            assert(xs[v] == ss[v - ys.len()]);
        }
    }
}

proof fn lemma_quiet_tickless(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        world_ok(old, w),
        w.who.contains_key(c) && w2.who.contains_key(c),
        w2.who[c] == w.who[c],
        acts_as(w2, acts_next(old, u, new, w)),
        unit_ok(old, u, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        !hears(old, u, new, c),
        !(u is Observe && u->e is Clock),
    ensures
        tickless(w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int)),
{
    let xs = w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int);
    lemma_more_quiet(old, u, new, w, w2, c);
    assert forall|v: int| 0 <= v < xs.len() implies !((#[trigger] xs[v]) is Tick) by {
        assert(crate::home_run::sent_or_said(xs[v]));
    }
}

/// What the first steps carry, the longer history carries at them.
#[verifier::spinoff_prover]
proof fn lemma_judged_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: LdRun, r: LdRun, x: Addr)
    requires
        judged_at(h, cfg, l, a, e, e.steps.len() as int, x),
        r.grew(e),
    ensures
        judged_at(h, cfg, l, a, r, e.steps.len() as int, x),
{
    let o = e.steps.len() as int;
    reveal(LdRun::grew);
    assert(r.steps.take(o) =~= e.steps);
    assert(e.steps.take(o) =~= e.steps);
    assert(r.at(o) == e.at(o)) by {
        if o > 0 {
            lemma_same_step(e, r, o - 1);
        }
    }
    assert forall|u: int| 0 <= u < o implies #[trigger] r.at(u) == e.at(u) && r.steps[u] == e.steps[u] by {
        lemma_same_step(e, r, u);
    }
    lemma_linked_on(a, e, r);
    assert(lotted(h, a, r, o)) by {
        lemma_lotted_on(h, a, e, r);
    }
    assert(stamps(h, a, r, o)) by {
        reveal(stamps);
    }
    assert(judged_all(h, cfg, l, a, r, o, x)) by {
        lemma_judged_all_on(h, cfg, l, a, e, r, x);
    }
}

proof fn lemma_lotted_on(h: Seq<Ev>, a: Seq<Act>, e: LdRun, r: LdRun)
    requires
        lotted(h, a, e, e.steps.len() as int),
        r.grew(e),
    ensures
        lotted(h, a, r, e.steps.len() as int),
{
    let o = e.steps.len() as int;
    reveal(lotted);
    assert forall|u: int| 0 <= u < o implies #[trigger] r.at(u) == e.at(u) && r.steps[u] == e.steps[u] by {
        lemma_same_step(e, r, u);
    }
    assert forall|u: int, k: PacketKind, pn: u64| 0 <= u < o implies #[trigger] lost_by_step(r, u, k, pn) == lost_by_step(e, u, k, pn) by {
        lemma_same_step(e, r, u);
        assert forall|y: int| #[trigger] quic::api_spec::ld_persist::loses_at(r, u, k, y) == quic::api_spec::ld_persist::loses_at(e, u, k, y) by {}
        if lost_by_step(r, u, k, pn) {
            let y = choose|y: int| #[trigger] quic::api_spec::ld_persist::loses_at(r, u, k, y) && r.at(u).fl[sp(k)][y].pn == pn;
            assert(quic::api_spec::ld_persist::loses_at(e, u, k, y));
        }
        if lost_by_step(e, u, k, pn) {
            let y = choose|y: int| #[trigger] quic::api_spec::ld_persist::loses_at(e, u, k, y) && e.at(u).fl[sp(k)][y].pn == pn;
            assert(quic::api_spec::ld_persist::loses_at(r, u, k, y));
        }
    }
    assert forall|u: int, t: u64| 0 <= u < o && #[trigger] still_from(e, u, o, t) implies still_from(r, u, o, t) by {
        assert forall|v: int| u < v < o implies !#[trigger] quic::api_spec::ld_lots::speaks(r, v) by {
            lemma_same_step(e, r, v);
            assert(!quic::api_spec::ld_lots::speaks(e, v));
        }
        assert forall|v: int| u <= v < o implies ((#[trigger] r.steps[v]).act matches LdAct::Lost { now, .. } ==> now == t) by {
            lemma_same_step(e, r, v);
            assert(r.steps[v] == e.steps[v]);
        }
    }
    assert(trails(h, a, r, o)) by {
        assert forall|m: int| 0 <= m < a.len() && (#[trigger] a[m]) is Lost && all_lost(a, m, a.len() as int) implies exists|u: int| 0 <= u < o
            && #[trigger] lost_by_step(r, u, a[m]->Lost_k, a[m]->Lost_pn) && still_from(r, u, o, time_of(h, a)) by {
            let u = choose|u: int| 0 <= u < o && #[trigger] lost_by_step(e, u, a[m]->Lost_k, a[m]->Lost_pn) && still_from(e, u, o, time_of(h, a));
            assert(lost_by_step(r, u, a[m]->Lost_k, a[m]->Lost_pn));
        }
    }
    assert(lots(a, r, o)) by {
        assert forall|m: int, n: int| 0 <= m <= n < a.len() && (#[trigger] a[m]) is Lost && (#[trigger] a[n]) is Lost && all_lost(a, m, n + 1) && a[m]->Lost_k
            == a[n]->Lost_k implies exists|u: int| 0 <= u < o && #[trigger] lost_by_step(r, u, a[m]->Lost_k, a[m]->Lost_pn) && lost_by_step(
            r,
            u,
            a[n]->Lost_k,
            a[n]->Lost_pn,
        ) by {
            let u = choose|u: int| 0 <= u < o && #[trigger] lost_by_step(e, u, a[m]->Lost_k, a[m]->Lost_pn) && lost_by_step(e, u, a[n]->Lost_k, a[n]->Lost_pn);
            assert(lost_by_step(r, u, a[m]->Lost_k, a[m]->Lost_pn) && lost_by_step(r, u, a[n]->Lost_k, a[n]->Lost_pn));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_judged_all_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: LdRun, r: LdRun, x: Addr)
    requires
        judged_all(h, cfg, l, a, e, e.steps.len() as int, x),
        r.grew(e),
        r.at(e.steps.len() as int) == e.at(e.steps.len() as int),
        r.steps.take(e.steps.len() as int) == e.steps,
    ensures
        judged_all(h, cfg, l, a, r, e.steps.len() as int, x),
{
    hide(judged_in_run);
    hide(persisted);
    hide(tls);
    hide(their_mad);
    let o = e.steps.len() as int;
    reveal(judged_all);
    assert(told_front(a, r, o, x)) by {
        reveal(told_front);
    }
    assert(e.steps.take(o) =~= e.steps);
    assert forall|n: int, to: Addr, p: int, q: int| 0 < n <= a.len() && #[trigger] judged_in_run(h, cfg, l, a.take(n), to, p, q) implies fated(h, cfg, l, a, r, o, n, to, p, q, x) by {
        assert(fated(h, cfg, l, a, e, o, n, to, p, q, x));
        assert(excepted(h, cfg, l, a, r, o, n, p, q) == excepted(h, cfg, l, a, e, o, n, p, q));
    }
}

proof fn lemma_born_tickless(log: Seq<TlsCall>, at: int, rd: int, ss: Seq<Act>)
    requires
        forall|v: int| 0 <= v < ss.len() ==> crate::h3_told::is_said(#[trigger] ss[v]),
    ensures
        tickless(log_acts(log, 1, log.len() as int, at, rd, 0) + ss),
{
    let ys = log_acts(log, 1, log.len() as int, at, rd, 0);
    let xs = ys + ss;
    lemma_log_plain(log, 1, log.len() as int, at, rd, 0);
    assert forall|v: int| 0 <= v < xs.len() implies !((#[trigger] xs[v]) is Tick) by {
        if v < ys.len() {
            assert(xs[v] == ys[v]);
        } else {
            assert(xs[v] == ss[v - ys.len()]);
        }
    }
}

/// A life that begins here begins at the datagram's time: its first act says so.
proof fn lemma_born_first(h: Seq<Ev>, r: LdRun, m: Map<PathId, Addr>, tx: bool, log: Seq<TlsCall>, at: int, rd: int, ss: Seq<Act>, t: u64)
    requires
        forall|v: int| 0 <= v < ss.len() ==> crate::h3_told::is_said(#[trigger] ss[v]),
        (log_acts(log, 1, log.len() as int, at, rd, 0) + ss).len() > 0,
        ev_now(h[at]) == t,
        ({
            let whole = woven(r, m, tx, 0, Seq::empty(), log_acts(log, 1, log.len() as int, at, rd, 0) + ss);
            whole.len() > 0 && (whole[0] is Opened || whole[0] is Refused)
        }),
    ensures
        ({
            let y = (log_acts(log, 1, log.len() as int, at, rd, 0) + ss)[0];
            !is_rec(y) && time_of(h, seq![moved(Seq::empty(), y)]) == t
        }),
{
    let ys = log_acts(log, 1, log.len() as int, at, rd, 0);
    let xs = ys + ss;
    let y = xs[0];
    let b = Seq::<Act>::empty();
    lemma_log_plain(log, 1, log.len() as int, at, rd, 0);
    if ys.len() > 0 {
        assert(y == ys[0]);
    } else {
        assert(y == ss[0]);
    }
    assert(!is_rec(y));
    lemma_woven_first(r, m, tx, b, xs);
    assert(y is Opened || y is Refused);
    assert(ys.len() > 0);
    let z = seq![moved(b, y)];
    assert(z.len() == 1 && z.last() == moved(b, y));
}

/// What `lemma_born_tail` asks for, of the datagram that makes a slot.
#[verifier::spinoff_prover]
proof fn lemma_born_facts(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr) -> (ss: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        !led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i + 1).0.who[c], x),
        lasting_slot(h, cfg, ls[led_of(run, units, i + 1).0.who[c]], whole_of(run, units, i + 1)[led_of(run, units, i + 1).0.who[c]], run[i + 1].slots[c].q),
    ensures
        ({
            let (old, u, new) = (run[i], units[i], run[i + 1]);
            let j = led_of(run, units, i + 1).0.who[c];
            let (n, q) = (new.slots[c], new.slots[c].q);
            let r = q.h3s.conn.ld;
            let at = old.hist.len() as int;
            let xs = led_of(run, units, i + 1).0.ls[j].acts;
            let b = Seq::<Act>::empty();
            &&& whole_of(run, units, i + 1)[j] == woven(r, n.addrs, u is Transmit, 0, b, xs)
            &&& ld_ok(r) && unpumped_from(r, 0) && homed(r, 0) && unreset(r)
            &&& timed_anew(r, 0) && paid(r, 0) && floors(r) && timed_from(r, 0, old.last_now) && settled(r, r.steps.len() as int)
            &&& starts_at(h, r, u is Transmit, 0, b, xs, n.addrs)
            &&& stayed_by(h, woven(r, n.addrs, u is Transmit, 0, b, xs), r, n.addrs, x)
            &&& xs == log_acts(q.log, 1, q.log.len() as int, at, draw_ix(old.hist), 0) + ss
            &&& forall|v: int| 0 <= v < ss.len() ==> crate::h3_told::is_said(#[trigger] ss[v])
            &&& ev_now(h[at]) == old.last_now
            &&& xs.len() > 0 ==> ({
                let whole = woven(r, n.addrs, u is Transmit, 0, b, xs);
                whole.len() > 0 && (whole[0] is Opened || whole[0] is Refused) && time_of(h, whole) == old.last_now
            })
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let j = w2.who[c];
    let (n, q) = (new.slots[c], new.slots[c].q);
    let r = q.h3s.conn.ld;
    let b = Seq::<Act>::empty();
    let t = old.last_now;
    lemma_unit_at(h, cfg, run, units, i);
    lemma_cfg_upto(h, cfg, run, units, i);
    lemma_seen_at(h, cfg, run, units, i);
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    lemma_view_stayed(h, cfg, ls, run, units, i + 1, c, x);
    lemma_viewed(h, cfg, ls, run, units, i + 1, c, x);
    lemma_log_good(h, cfg, ls, run, units, i + 1, c);
    assert(old.hist.len() > 0 && old.hist[0] is Start && recs_told(new, w2)) by {
        reveal(unit_at);
    }
    assert(rec_at_now(q.h3s.conn, new.last_now)) by {
        assert(crate::recs::conn_rec(new.hist, w2.ls[j].acts, q.h3s.conn, n.addrs, new.last_now));
        reveal(crate::recs::conn_rec);
    }
    lemma_born_given(h, old, u, new, w, w2, c, x);
    lemma_born_plain(h, old, u, new, w, w2, c, x);
    let ss = lemma_born_place(h, old, u, new, w, w2, c, x);
    lemma_unit_new(h, old, u, new, w, w2, c);
    lemma_open_starts(h, old, u, new, w, w2, fs, c);
    lemma_next_woven(h, old, u, new, w, w2, fs, c, x);
    let xs = w2.ls[j].acts.skip(0);
    assert(xs =~= w2.ls[j].acts);
    let at = old.hist.len() as int;
    let ys = log_acts(q.log, 1, q.log.len() as int, at, draw_ix(old.hist), 0);
    assert(xs == ys + ss);
    assert(whole_of(run, units, i + 1)[j] == woven(r, n.addrs, u is Transmit, 0, b, xs));
    assert(ld_ok(r)) by {
        reveal(quic::api_spec::rec_at::rec_at);
    }
    assert(homed(r, 0) && unreset(r)) by {
        reveal(stayed_by);
    }
    lemma_owes_nothing(r);
    let born = lemma_accept_says(old, u, new, c);
    lemma_ran_timed(born, r, q.log, 1, t);
    if xs.len() > 0 {
        let whole = woven(r, n.addrs, u is Transmit, 0, b, xs);
        assert(whole.len() > 0 && (whole[0] is Opened || whole[0] is Refused) && time_of(h, whole) == t) by {
            reveal(crate::home_run::home_slot);
        }
    }
    ss
}

/// The datagram that makes a slot.
/// What `lemma_born_tail` asks of where a newborn's steps start.
#[verifier::spinoff_prover]
proof fn lemma_born_begins(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        !led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        crate::acked_run::begins_at(h, run[i + 1].slots[c].q.h3s.conn.ld, units[i] is Transmit, 0, Seq::empty(),
            led_of(run, units, i + 1).0.ls[led_of(run, units, i + 1).0.who[c]].acts),
{
    hide(server_ok_run);
    lemma_unit_begins(h, cfg, run, units, i, c);
    let acts = led_of(run, units, i + 1).0.ls[led_of(run, units, i + 1).0.who[c]].acts;
    assert(acts.skip(0) =~= acts);
}

#[verifier::spinoff_prover]
proof fn lemma_born_judged(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        !led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i + 1).0.who[c], x),
        lasting_slot(h, cfg, ls[led_of(run, units, i + 1).0.who[c]], whole_of(run, units, i + 1)[led_of(run, units, i + 1).0.who[c]], run[i + 1].slots[c].q),
    ensures
        ({
            let j = led_of(run, units, i + 1).0.who[c];
            judged_by(h, cfg, ls[j], whole_of(run, units, i + 1)[j], run[i + 1].slots[c].q.h3s.conn.ld, x)
        }),
{
    let ss = lemma_born_facts(h, cfg, ls, run, units, i, c, x);
    let j = led_of(run, units, i + 1).0.who[c];
    let (old, u, n) = (run[i], units[i], run[i + 1].slots[c]);
    lemma_born_begins(h, cfg, run, units, i, c);
    lemma_born_tail(h, cfg, ls[j], n.q.h3s.conn.ld, u is Transmit, led_of(run, units, i + 1).0.ls[j].acts, n.addrs, x, old.last_now, n.q.log,
        old.hist.len() as int, draw_ix(old.hist), ss);
}

/// The last half of `lemma_born_judged`: the unit's weave from the history it starts with.
#[verifier::spinoff_prover]
proof fn lemma_born_tail(h: Seq<Ev>, cfg: SpecConfig, l: Life, r: LdRun, tx: bool, xs: Seq<Act>, m: Map<PathId, Addr>, x: Addr, t: u64, log: Seq<TlsCall>,
    at: int, rd: int, ss: Seq<Act>)
    requires
        ld_ok(r),
        unpumped_from(r, 0),
        timed_anew(r, 0),
        paid(r, 0),
        floors(r),
        timed_from(r, 0, t),
        settled(r, r.steps.len() as int),
        homed(r, 0),
        unreset(r),
        starts_at(h, r, tx, 0, Seq::empty(), xs, m),
        begins_at(h, r, tx, 0, Seq::empty(), xs),
        stayed_by(h, woven(r, m, tx, 0, Seq::empty(), xs), r, m, x),
        xs == log_acts(log, 1, log.len() as int, at, rd, 0) + ss,
        forall|v: int| 0 <= v < ss.len() ==> crate::h3_told::is_said(#[trigger] ss[v]),
        ev_now(h[at]) == t,
        xs.len() > 0 ==> ({
            let whole = woven(r, m, tx, 0, Seq::empty(), xs);
            whole.len() > 0 && (whole[0] is Opened || whole[0] is Refused) && time_of(h, whole) == t
        }),
    ensures
        judged_at(h, cfg, l, woven(r, m, tx, 0, Seq::empty(), xs), r, r.steps.len() as int, x),
{
    let b = Seq::<Act>::empty();
    lemma_born_tickless(log, at, rd, ss);
    lemma_born_from(h, cfg, l, r, tx, xs, x);
    let whole = woven(r, m, tx, 0, b, xs);
    assert(n_sent(r, 0) == 0) by {
        assert(r.steps.take(0) =~= Seq::<quic::api_spec::ld_run::LdStep>::empty());
        reveal_with_fuel(sents, 1);
    }
    lemma_judged_none(h, cfg, l, r, 0, x);
    if xs.len() > 0 {
        assert(whole.len() > 0 && (whole[0] is Opened || whole[0] is Refused) && time_of(h, whole) == t) by {
            reveal(crate::home_run::home_slot);
        }
        lemma_born_first(h, r, m, tx, log, at, rd, ss, t);
    }
    assert(judged_from(h, cfg, l, r, 0, b, xs, x, t)) by {
        reveal(judged_from);
    }
    lemma_judged_woven(h, cfg, l, r, tx, 0, b, xs, m, x, 0, r.at(0).v.rtt[0], 0, t);
}

pub open spec fn rec_at_now(c: quic::api_spec::conn_view::SpecConn, t: u64) -> bool {
    quic::api_spec::rec_at::rec_at(c, t)
}

/// A life woven from nothing begins with its first act.
proof fn lemma_woven_first(r: LdRun, m: Map<PathId, Addr>, tx: bool, b: Seq<Act>, xs: Seq<Act>)
    requires
        b.len() == 0,
        xs.len() > 0,
        !is_rec(xs[0]),
    ensures
        woven(r, m, tx, 0, b, xs).len() > 0,
        woven(r, m, tx, 0, b, xs)[0] == moved(b, xs[0]),
{
    lemma_weave_first_act(r, m, tx, b, xs, xs.len() as int);
}

proof fn lemma_weave_first_act(r: LdRun, m: Map<PathId, Addr>, tx: bool, b: Seq<Act>, xs: Seq<Act>, n: int)
    requires
        b.len() == 0,
        0 < n <= xs.len(),
        !is_rec(xs[0]),
    ensures
        weave(r, m, tx, 0, b, xs, n).len() > 0,
        weave(r, m, tx, 0, b, xs, n)[0] == moved(b, xs[0]),
    decreases n,
{
    let a = weave(r, m, tx, 0, b, xs, n - 1);
    if n == 1 {
        assert(a == b);
        assert(a =~= Seq::<Act>::empty());
        assert(b =~= Seq::<Act>::empty());
    } else {
        lemma_weave_first_act(r, m, tx, b, xs, n - 1);
    }
}

/// At every view the acts of a life whose client stayed carry `judged_all`, beside its connection's history.
#[verifier::spinoff_prover]
pub proof fn lemma_judged_upto(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        0 <= j < led_of(run, units, k).0.ls.len(),
        stayed(h, led_of(run, units, k).0, j, x),
    ensures
        exists|r: LdRun| #[trigger] judged_by(h, cfg, ls[j], whole_of(run, units, k)[j], r, x) && told_by_acks(whole_of(run, units, k)[j], r),
        // ... and what its connection's history read as acknowledged, ACK frames of those acts name (`home_told.rs`).
        forall|c: ConnId| #[trigger] led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j && run[k].slots[c].q.h3s.conn.v_phase_spec() is Open
            ==> told_by_acks(whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn.ld),
        forall|c: ConnId| #[trigger] led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j && run[k].slots[c].q.h3s.conn.v_phase_spec() is Open
            ==> judged_by(h, cfg, ls[j], whole_of(run, units, k)[j], run[k].slots[c].q.h3s.conn.ld, x),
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
        assert forall|m: int| 0 <= m < w.ls.len() implies (#[trigger] w.ls[m]).tp == ls[m].tp by {
            assert(life_grows(w.ls[m], w2.ls[m]));
        }
        if j < w.ls.len() {
            lemma_stayed_back(h, old, u, new, w, w2, j, x);
            lemma_judged_upto(h, cfg, ls, run, units, i, j, x);
        }
        lemma_lasting_upto(h, cfg, ls, run, units, k, j, x);
        assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j && new.slots[c].q.h3s.conn.v_phase_spec() is Open implies judged_by(
            h,
            cfg,
            ls[j],
            whole_of(run, units, k)[j],
            new.slots[c].q.h3s.conn.ld,
            x,
        ) by {
            assert(lasting_slot(h, cfg, ls[j], whole_of(run, units, k)[j], new.slots[c].q));
            if w.who.contains_key(c) {
                lemma_same_who(h, old, u, new, w, w2, c);
                if old.slots[c].q.h3s.conn.v_phase_spec() is Open {
                    lemma_lasting_upto(h, cfg, ls, run, units, i, j, x);
                }
                lemma_unit_judged(h, cfg, ls, run, units, i, c, x);
            } else {
                lemma_born_judged(h, cfg, ls, run, units, i, c, x);
            }
        }
        assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j && new.slots[c].q.h3s.conn.v_phase_spec() is Open implies told_by_acks(
            whole_of(run, units, k)[j],
            new.slots[c].q.h3s.conn.ld,
        ) by {
            assert(new.slots.dom().contains(c)) by {
                assert(w2.who.dom().contains(c));
            }
            lemma_told_upto(h, cfg, run, units, k, c);
        }
        if led(w2, j) && new.slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open {
            let c = leader(w2, j);
            assert(w2.who.contains_key(c) && w2.who[c] == j);
            assert(judged_by(h, cfg, ls[j], whole_of(run, units, k)[j], new.slots[c].q.h3s.conn.ld, x));
            assert(told_by_acks(whole_of(run, units, k)[j], new.slots[c].q.h3s.conn.ld));
        } else {
            lemma_judged_closed(h, cfg, ls, run, units, i, j, x);
        }
    }
}

/// `lemma_judged_upto`'s case of a life with no open slot leading it: the last history it had serves.
#[verifier::spinoff_prover]
proof fn lemma_judged_unled(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        j < led_of(run, units, i).0.ls.len() ==> exists|r: LdRun| #[trigger] judged_by(h, cfg, ls[j], whole_of(run, units, i)[j], r, x) && told_by_acks(
            whole_of(run, units, i)[j], r),
        ({
            let w2 = led_of(run, units, i + 1).0;
            !(led(w2, j) && run[i + 1].slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open)
        }),
        !crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
        ({
            let (w, u) = (led_of(run, units, i).0, units[i]);
            !(u is Transmit && w.who.contains_key(u->Transmit_slot) && w.who[u->Transmit_slot] == j
                && run[i].slots[u->Transmit_slot].q.h3s.conn.v_phase_spec() is Open
                && !(run[i + 1].slots[u->Transmit_slot].q.h3s.conn.v_phase_spec() is Open))
        }),
    ensures
        exists|r: LdRun| #[trigger] judged_by(h, cfg, ls[j], whole_of(run, units, i + 1)[j], r, x) && told_by_acks(whole_of(run, units, i + 1)[j], r),
{
    hide(server_ok_run);
    let k = i + 1;
    let (old, u, new) = (run[i], units[i], run[k]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, k).0, whole_of(run, units, i));
    lemma_unit_at(h, cfg, run, units, i);
    assert(world_ok(old, w) && world_ok(new, w2) && grows(w.ls, w2.ls)) by {
        reveal(unit_at);
    }
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
        let (b, n) = if j < w.ls.len() { (fs[j], w.ls[j].acts.len() as int) } else { (Seq::empty(), 0) };
        let xs = w2.ls[j].acts.skip(n);
        if led(w2, j) {
            let c = leader(w2, j);
            assert(w2.who.contains_key(c) && w2.who[c] == j);
            if u matches Unit::Transmit { slot, now } && slot == c && ending_unit(old, new, c) {
                assert(w.who.contains_key(c)) by {
                    assert(old.slots.dom().contains(c));
                }
                lemma_same_who(h, old, u, new, w, w2, c);
                assert(false);
            }
        }
        assert(whole_of(run, units, k)[j] == put_all(b, xs)) by {
            reveal(whole_next);
        }
        let r = if j < w.ls.len() {
            choose|r: LdRun| #[trigger] judged_by(h, cfg, ls[j], b, r, x) && told_by_acks(b, r)
        } else {
            LdRun { first: 0, steps: Seq::empty() }
        };
        if j >= w.ls.len() {
            lemma_homed_new(0);
            lemma_unreset_new(r);
            assert(ld_ok(r)) by {
                reveal(ld_ok);
            }
            assert(n_sent(r, 0) == 0) by {
                assert(r.steps.take(0) =~= Seq::<quic::api_spec::ld_run::LdStep>::empty());
                reveal_with_fuel(sents, 1);
            }
            assert(b =~= Seq::<Act>::empty());
            lemma_judged_none(h, cfg, ls[j], r, 0, x);
        }
        assert(judged_by(h, cfg, ls[j], b, r, x));
        if j < w.ls.len() {
            lemma_told_carried(h, cfg, run, units, i, j, r);
        } else {
            lemma_told_none(whole_of(run, units, k)[j], r);
        }
        lemma_judged_put_all(h, cfg, ls[j], b, xs, r, r.steps.len() as int, x);
        assert(judged_by(h, cfg, ls[j], whole_of(run, units, k)[j], r, x));
}

/// The acts woven over a history name what it read.
#[verifier::spinoff_prover]
proof fn lemma_woven_told(h: Seq<Ev>, z: LdRun, addrs: Map<PathId, Addr>, tx: bool, o: int, b: Seq<Act>, xs: Seq<Act>)
    requires
        begins_at(h, z, tx, o, b, xs),
        ld_ok(z),
        b.len() > 0,
    ensures
        told_by_acks(woven(z, addrs, tx, o, b, xs), z),
{
    let n = xs.len() as int;
    let a = weave(z, addrs, tx, o, b, xs, n);
    let g = woven(z, addrs, tx, o, b, xs);
    let len = z.steps.len() as int;
    lemma_weave_placed(h, z, addrs, tx, o, b, xs, n);
    lemma_placed_heard(a, z, len, len);
    lemma_weave_extends(z, addrs, tx, o, b, xs, n);
    assert(a.len() >= b.len());
    assert(g =~= a + g.skip(a.len() as int));
    lemma_heard_to_on(a, g.skip(a.len() as int), z, len, len);
    assert(told_by_acks(g, z)) by {
        assert forall|v: int, k: PacketKind, pn: u64| #[trigger] names_at(z, v, k, pn) implies heard_ack(g, k, pn) by {
            assert(0 <= v < len) by {
                reveal(names_at);
            }
            reveal(heard_to);
        }
        reveal(told_by_acks);
    }
}

/// ... said of the histories alone.
#[verifier::spinoff_prover]
proof fn lemma_cut_heard(e: LdRun, z: LdRun, lg: Seq<quictls::glue::TlsCall>, n0: nat, t: u64)
    requires
        ld_ok(z),
        z.grew(e),
        log_ran(e, z, lg, n0, t),
        e.now_state().clock <= t,
        forall|v: int| e.steps.len() <= v < z.steps.len() ==> rx_step((#[trigger] z.steps[v]).act),
        forall|k: int| n0 <= k < lg.len() && (#[trigger] lg[k]) is Got ==> no_reply(lg[k]->Got_p.frames),
        quic::api_spec::ld_floor::kept_up(e),
    ensures
        timed_from(z, e.steps.len() as int, t),
        quic::api_spec::ld_floor::kept_up(z),
{
    let o = e.steps.len() as int;
    assert(o <= z.steps.len() && z.at(o) == e.now_state()) by {
        reveal(LdRun::grew);
        assert(o > 0 ==> z.steps.subrange(0, o)[o - 1] == z.steps[o - 1]);
    }
    assert forall|v: int| o <= v < z.steps.len() implies !((#[trigger] z.steps[v]).act is Sent) by {
        assert(rx_step(z.steps[v].act));
    }
    quic::api_spec::ld_sane::lemma_clock_range(z, o, z.steps.len() as int);
    assert(z.now_state() == z.at(z.steps.len() as int));
    lemma_ran_timed(e, z, lg, n0, t);
    assert forall|k: int| n0 <= k < lg.len() && (#[trigger] lg[k]) is Got implies no_answer(of_kind(lg[k]->Got_p.kind, lg[k]->Got_p.frames)) by {
        let ys = lg[k]->Got_p.frames;
        assert(no_reply(ys));
        assert forall|v: int| 0 <= v < ys.len() implies !((#[trigger] of_kind(lg[k]->Got_p.kind, ys)[v]).1 is PathResponse) by {
            assert(!(ys[v] is PathResponse));
        }
    }
    quictls::api_spec::qs_floor::lemma_ran_owed(e, z, lg, n0, t);
}

proof fn lemma_slot_floors(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, q: quictls::api_spec::qs_view::SpecQuicServer)
    requires
        lasting_slot(h, cfg, l, b, q),
    ensures
        floors(q.h3s.conn.ld),
{
    reveal(lasting_slot);
}

/// The history up to the packet that ended the connection owes nothing, and lost what it lost at the datagram's time.
#[verifier::spinoff_prover]
proof fn lemma_cut_hist(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
        ({
            let c = leader(led_of(run, units, i + 1).0, j);
            &&& lasting_slot(h, cfg, ls[j], whole_of(run, units, i)[j], run[i].slots[c].q)
            &&& exists|z: LdRun, addrs: Map<PathId, Addr>, xs: Seq<Act>| #[trigger] cut_said(h, run[i].slots[c].q.h3s.conn.ld, z, addrs, whole_of(run, units, i)[j], xs, x, run[i].last_now)
        }),
    ensures
        ({
            let c = leader(led_of(run, units, i + 1).0, j);
            let e = run[i].slots[c].q.h3s.conn.ld;
            let z = cut_ld(run[i], units[i]->Datagram_now, run[i + 1], c);
            &&& timed_from(z, e.steps.len() as int, run[i].last_now)
            &&& timed_anew(z, 0) && paid(z, 0)
            &&& settled(z, z.steps.len() as int)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let c = leader(w2, j);
    lemma_slot_floors(h, cfg, ls[j], whole_of(run, units, i)[j], run[i].slots[leader(led_of(run, units, i + 1).0, j)].q);
    assert(time_of(h, whole_of(run, units, i)[j]) == run[i].last_now) by {
        reveal(cut_said);
    }
    lemma_cut_view(h, cfg, ls, run, units, i, j, x);
    let (e, z) = (old.slots[c].q.h3s.conn.ld, cut_ld(old, u->Datagram_now, new, c));
    let (o, t) = (e.steps.len() as int, old.last_now);
    let b = fs[j];
    assert(quic::api_spec::ld_floor::kept_up(e)) by {
        reveal(floors);
    }
    // the history up to the ending packet owes nothing, and lost what it lost at the datagram's time
    assert(timed_from(z, o, t) && quic::api_spec::ld_floor::kept_up(z)) by {
        let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
        if shell_route(old, d, from) == SpecRoute::Existing(c) && delivered(old, c, d, from, now, rnd, new) {
            let (gx, jc) = crate::home_end::lemma_cut_facts(h, cfg, ls, run, units, i, j, x);
            let (n0, lg) = (gx.n0, new.slots[c].q.log.take(jc));
            assert(log_ran(e, z, lg, n0, t) && e.now_state().clock <= t) by {
                assert(gx.now == t) by {
                    assert(time_of(h, b) == gx.now);
                }
            }
            assert forall|k: int| n0 <= k < lg.len() && (#[trigger] lg[k]) is Got implies no_reply(lg[k]->Got_p.frames) by {
                assert(lg[k] == new.slots[c].q.log[k]);
            }
            lemma_cut_heard(e, z, lg, n0, t);
        } else {
            crate::home_end::lemma_cut_other(h, cfg, ls, run, units, i, j, x);
            assert(z == e) by {
                reveal(LdRun::grew);
                assert(z.steps =~= e.steps);
            }
            reveal(timed_from);
        }
    }
    assert(settled(z, z.steps.len() as int) && timed_anew(z, 0) && paid(z, 0)) by {
        reveal(quic::api_spec::ld_floor::kept_up);
        assert(z.steps.take(z.steps.len() as int) =~= z.steps);
    }
}

/// ... and the acts woven over it, which took no packet of the controller's: said of the histories alone.
#[verifier::spinoff_prover]
proof fn lemma_cut_judged(h: Seq<Ev>, cfg: SpecConfig, l: Life, z: LdRun, addrs: Map<PathId, Addr>, b: Seq<Act>, xs: Seq<Act>, x: Addr, t: u64, q: quictls::api_spec::qs_view::SpecQuicServer)
    requires
        judged_by(h, cfg, l, b, q.h3s.conn.ld, x),
        lasting_slot(h, cfg, l, b, q),
        cut_shape(h, q.h3s.conn.ld, z, addrs, b, xs, x),
        cut_said(h, q.h3s.conn.ld, z, addrs, b, xs, x, t),
        timed_from(z, q.h3s.conn.ld.steps.len() as int, t),
        timed_anew(z, 0),
        paid(z, 0),
        settled(z, z.steps.len() as int),
    ensures
        judged_by(h, cfg, l, woven(z, addrs, false, q.h3s.conn.ld.steps.len() as int, b, xs), z, x),
        told_by_acks(woven(z, addrs, false, q.h3s.conn.ld.steps.len() as int, b, xs), z),
{
    hide(judged_at);
    reveal(cut_shape);
    reveal(cut_said);
    let e = q.h3s.conn.ld;
    let o = e.steps.len() as int;
    let g = woven(z, addrs, false, o, b, xs);
    let rtt = e.now_state().v.rtt[0];
    assert(linked(b, e, o)) by {
        reveal(lasting_slot);
    }
    lemma_linked_on(b, e, z);
    lemma_judged_on(h, cfg, l, b, e, z, x);
    crate::home_lasting::lemma_cut_woven_lasting(h, cfg, l, e, z, addrs, b, xs, x, q);
    assert(judged_from(h, cfg, l, z, o, b, xs, x, t)) by {
        reveal(judged_from);
    }
    lemma_judged_woven(h, cfg, l, z, false, o, b, xs, addrs, x, o, rtt, 0, t);
    lemma_woven_told(h, z, addrs, false, o, b, xs);
}

/// Where the acts of the datagram that ended the connection stand: over the history before the ending packet, from recovery's history `e`.
#[verifier::opaque]
pub open spec fn cut_shape(h: Seq<Ev>, e: LdRun, z: LdRun, addrs: Map<PathId, Addr>, b: Seq<Act>, xs: Seq<Act>, x: Addr) -> bool {
    let o = e.steps.len() as int;
    &&& starts_at(h, z, false, o, b, xs, addrs)
    &&& begins_at(h, z, false, o, b, xs)
    &&& ld_ok(z) && homed(z, 0) && unreset(z) && z.grew(e) && o <= z.steps.len()
    &&& forall|v: int| o <= v < z.steps.len() ==> rx_step((#[trigger] z.steps[v]).act)
    &&& one_addr(addrs, 0, x)
}

/// ... and what the acts before and the datagram's own say.
#[verifier::opaque]
pub open spec fn cut_said(h: Seq<Ev>, e: LdRun, z: LdRun, addrs: Map<PathId, Addr>, b: Seq<Act>, xs: Seq<Act>, x: Addr, t: u64) -> bool {
    &&& homebody(h, b, x) && homebody(h, xs, x)
    &&& apart_all(pkts(h, woven(z, addrs, false, e.steps.len() as int, b, xs)))
    &&& tickless(xs)
    &&& b.len() > 0 && time_of(h, b) == t
}

/// The history before the ending packet, and where the unit's acts stand in it.
#[verifier::spinoff_prover]
proof fn lemma_cut_ready(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let c = leader(w2, j);
            let e = run[i].slots[c].q.h3s.conn.ld;
            let z = cut_ld(run[i], units[i]->Datagram_now, run[i + 1], c);
            let addrs = run[i + 1].slots[c].addrs;
            let b = whole_of(run, units, i)[j];
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            &&& j < w.ls.len() && w.who.contains_key(c) && w.who[c] == j && run[i].slots[c].q.h3s.conn.v_phase_spec() is Open
            &&& cut_shape(h, e, z, addrs, b, xs, x)
            &&& whole_of(run, units, i + 1)[j] == woven(z, addrs, false, e.steps.len() as int, b, xs)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let c = leader(w2, j);
    lemma_cut_view(h, cfg, ls, run, units, i, j, x);
    lemma_unit_at(h, cfg, run, units, i);
    assert(world_ok(old, w) && world_ok(new, w2) && unit_ok(old, u, new) && grows(w.ls, w2.ls)) by {
        reveal(unit_at);
    }
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    crate::ending_heard::lemma_cuts_shape(h, old, u, new, w, w2, fs, j);
    crate::judged_run::lemma_judged_upto(h, cfg, run, units, i);
    crate::woven::lemma_wholes_upto(h, cfg, run, units, i, i);
    crate::ending_heard::lemma_cut_starts(h, old, u, new, w, w2, fs, j);
    crate::acked_run::lemma_cut_unit_begins(h, cfg, run, units, i, j);
    let (z, addrs) = (cut_ld(old, u->Datagram_now, new, c), new.slots[c].addrs);
    let o = old.slots[c].q.h3s.conn.ld.steps.len() as int;
    let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
    assert(whole_of(run, units, i + 1)[j] == woven(z, addrs, false, o, fs[j], xs)) by {
        reveal(whole_next);
    }
    assert(cut_shape(h, old.slots[c].q.h3s.conn.ld, z, addrs, fs[j], xs, x)) by {
        reveal(cut_shape);
    }
}

/// The acts before the datagram that ends the connection stayed, and stand at its view's time.
#[verifier::spinoff_prover]
proof fn lemma_cut_before(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
    ensures
        ({
            let b = whole_of(run, units, i)[j];
            homebody(h, b, x) && b.len() > 0 && time_of(h, b) == run[i].last_now
        }),
{
    hide(server_ok_run);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let c = leader(w2, j);
    lemma_cut_view(h, cfg, ls, run, units, i, j, x);
    let (b, l) = (fs[j], ls[j]);
    crate::judged_run::lemma_judged_upto(h, cfg, run, units, i);
    crate::home_cc::lemma_view_stayed(h, cfg, ls, run, units, i, c, x);
    assert(homebody(h, b, x)) by {
        reveal(crate::home_cc::stayed_by);
    }
    lemma_viewed(h, cfg, ls, run, units, i, c, x);
    lemma_slot_time(h, cfg, l, run[i].slots[c], b, run[i].last_now, x);
}

/// The whole acts of a life cut here are its unit's, woven with recovery's steps in front of the packet that ended it.
#[verifier::spinoff_prover]
proof fn lemma_cut_woven(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let c = leader(w2, j);
            whole_of(run, units, i + 1)[j] == woven(cut_ld(run[i], units[i]->Datagram_now, run[i + 1], c), run[i + 1].slots[c].addrs, false,
                run[i].slots[c].q.h3s.conn.ld.steps.len() as int, whole_of(run, units, i)[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int))
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let c = leader(w2, j);
    lemma_unit_at(h, cfg, run, units, i);
    assert(world_ok(old, w) && world_ok(new, w2) && unit_ok(old, u, new) && grows(w.ls, w2.ls)) by {
        reveal(unit_at);
    }
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    crate::ending_heard::lemma_cuts_shape(h, old, u, new, w, w2, fs, j);
    crate::judged_run::lemma_judged_upto(h, cfg, run, units, i);
    assert(whole_of(run, units, i + 1)[j] == woven(cut_ld(old, u->Datagram_now, new, c), new.slots[c].addrs, false, old.slots[c].q.h3s.conn.ld.steps.len() as int, fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int))) by {
        reveal(whole_next);
    }
}

/// ... and what the acts before and the unit's own say.
#[verifier::spinoff_prover]
proof fn lemma_cut_body(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let c = leader(w2, j);
            let e = run[i].slots[c].q.h3s.conn.ld;
            let z = cut_ld(run[i], units[i]->Datagram_now, run[i + 1], c);
            let addrs = run[i + 1].slots[c].addrs;
            let b = whole_of(run, units, i)[j];
            let xs = w2.ls[j].acts.skip(w.ls[j].acts.len() as int);
            cut_said(h, e, z, addrs, b, xs, x, run[i].last_now)
        }),
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let c = leader(w2, j);
    lemma_cut_view(h, cfg, ls, run, units, i, j, x);
    lemma_cut_apart(h, cfg, ls, run, units, i, j, x);
    lemma_unit_at(h, cfg, run, units, i);
    assert(world_ok(old, w) && world_ok(new, w2) && unit_ok(old, u, new) && grows(w.ls, w2.ls)) by {
        reveal(unit_at);
    }
    assert(acts_as(w2, acts_next(old, u, new, w))) by {
        reveal(led_next);
    }
    lemma_cut_before(h, cfg, ls, run, units, i, j, x);
    let b = fs[j];
    lemma_cut_homebody(h, old, u, new, w, w2, j, x);
    if hears(old, u, new, c) {
        lemma_heard_tickless(old, u, new, w, w2, c);
    } else {
        lemma_quiet_tickless(old, u, new, w, w2, c);
    }
    lemma_cut_woven(h, cfg, run, units, i, j);
    assert(cut_said(h, old.slots[c].q.h3s.conn.ld, cut_ld(old, u->Datagram_now, new, c), new.slots[c].addrs, b, w2.ls[j].acts.skip(w.ls[j].acts.len() as int), x, old.last_now)) by {
        reveal(cut_said);
    }
}

/// `lemma_judged_upto`'s case of the datagram that ends the life's connection: recovery's steps are acts as far as the packets in front of the
/// one that did (`woven::cut_ld`), and the history there serves. The controller took no packet in it.
#[verifier::spinoff_prover]
proof fn lemma_judged_cut(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        crate::ending_heard::cuts_here(run[i], units[i], run[i + 1], led_of(run, units, i + 1).0, j),
        ({
            let (w, fs) = (led_of(run, units, i).0, whole_of(run, units, i));
            let c = leader(led_of(run, units, i + 1).0, j);
            j < w.ls.len() && run[i].slots[c].q.h3s.conn.v_phase_spec() is Open && w.who.contains_key(c) && w.who[c] == j ==> {
                &&& judged_by(h, cfg, ls[j], fs[j], run[i].slots[c].q.h3s.conn.ld, x)
                &&& lasting_slot(h, cfg, ls[j], fs[j], run[i].slots[c].q)
            }
        }),
    ensures
        ({
            let c = leader(led_of(run, units, i + 1).0, j);
            let z = cut_ld(run[i], units[i]->Datagram_now, run[i + 1], c);
            &&& judged_by(h, cfg, ls[j], whole_of(run, units, i + 1)[j], z, x)
            &&& told_by_acks(whole_of(run, units, i + 1)[j], z)
        }),
{
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2, fs) = (led_of(run, units, i).0, led_of(run, units, i + 1).0, whole_of(run, units, i));
    let c = leader(w2, j);
    let (e, z, addrs) = (old.slots[c].q.h3s.conn.ld, cut_ld(old, u->Datagram_now, new, c), new.slots[c].addrs);
    let (b, xs) = (fs[j], w2.ls[j].acts.skip(w.ls[j].acts.len() as int));
    assert(cut_said(h, e, z, addrs, b, xs, x, old.last_now)) by {
        lemma_cut_body(h, cfg, ls, run, units, i, j, x);
    }
    assert({
        &&& j < w.ls.len() && w.who.contains_key(c) && w.who[c] == j && old.slots[c].q.h3s.conn.v_phase_spec() is Open
        &&& cut_shape(h, e, z, addrs, b, xs, x)
        &&& whole_of(run, units, i + 1)[j] == woven(z, addrs, false, e.steps.len() as int, b, xs)
    }) by {
        lemma_cut_ready(h, cfg, ls, run, units, i, j, x);
    }
    assert(judged_by(h, cfg, ls[j], b, e, x) && lasting_slot(h, cfg, ls[j], b, old.slots[c].q));
    assert(timed_from(z, e.steps.len() as int, old.last_now) && timed_anew(z, 0) && paid(z, 0) && settled(z, z.steps.len() as int)) by {
        lemma_cut_hist(h, cfg, ls, run, units, i, j, x);
    }
    lemma_cut_judged(h, cfg, ls[j], z, addrs, b, xs, x, old.last_now, old.slots[c].q);
}

/// What `lemma_judged_woven` asks of the history at which a transmit's recovery stopped, and of the acts before.
#[verifier::spinoff_prover]
proof fn lemma_ending_history(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>, zs: Seq<Act>, e: LdRun, r: LdRun, t: u64, x: Addr)
    requires
        judged_by(h, cfg, l, b, e, x),
        floors(e),
        ld_ok(r),
        calm(e, r),
        lost_right(r, e.steps.len() as int, t),
        forall|v: int| 0 <= v < zs.len() ==> (#[trigger] zs[v]) is Sent,
        b.len() > 0 && time_of(h, b) == t,
    ensures
        floors(r),
        judged_from(h, cfg, l, r, e.steps.len() as int, b, zs, x, t),
{
    let o = e.steps.len() as int;
    assert(r.grew(e) && forall|v: int| o <= v < r.steps.len() ==> !((#[trigger] r.steps[v]).act is Named) && !(r.steps[v].act is Acked)) by {
        reveal(calm);
    }
    lemma_floors_on(e, r);
    assert(timed_anew(r, 0) && paid(r, 0)) by {
        reveal(floors);
    }
    assert(timed_from(r, o, t)) by {
        reveal(timed_from);
        reveal(lost_by);
        reveal(calm);
        assert forall|v: int| o <= v < r.steps.len() implies on_time((#[trigger] r.steps[v]).act, t) by {
            assert(!quic::api_spec::ld_named::by_ack(r.steps[v].act));
        }
    }
    lemma_judged_on(h, cfg, l, b, e, r, x);
    assert(tickless(zs));
    reveal(judged_from);
}

/// A history that only went on calmly read no more, so acts that hold `b`'s name what it read.
#[verifier::spinoff_prover]
proof fn lemma_heard_told(b: Seq<Act>, g: Seq<Act>, e: LdRun, r: LdRun)
    requires
        told_by_acks(b, e),
        calm(e, r),
        g.len() >= b.len() && g.take(b.len() as int) == b,
    ensures
        told_by_acks(g, r),
{
    lemma_told_grown(b, g, e);
    reveal(told_by_acks);
    reveal(calm);
    assert forall|v: int, k: PacketKind, pn: u64| #[trigger] names_at(r, v, k, pn) implies heard_ack(g, k, pn) by {
        if v < e.steps.len() {
            lemma_same_step(e, r, v);
            assert(names_at(e, v, k, pn));
        } else {
            assert(!(r.steps[v].act is Named) && !quic::api_spec::ld_named::by_ack(r.steps[v].act));
        }
    }
}

/// `lemma_judged_upto`'s case of a life with no open slot leading it.
#[verifier::spinoff_prover]
proof fn lemma_judged_closed(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        tps_as(led_of(run, units, i + 1).0, ls),
        0 <= j < led_of(run, units, i + 1).0.ls.len(),
        stayed(h, led_of(run, units, i + 1).0, j, x),
        j < led_of(run, units, i).0.ls.len() ==> tps_as(led_of(run, units, i).0, ls) && stayed(h, led_of(run, units, i).0, j, x),
        j < led_of(run, units, i).0.ls.len() ==> exists|r: LdRun| #[trigger] judged_by(h, cfg, ls[j], whole_of(run, units, i)[j], r, x) && told_by_acks(
            whole_of(run, units, i)[j], r),
        forall|c: ConnId| #[trigger] led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j && j < led_of(run, units, i).0.ls.len()
            && run[i].slots[c].q.h3s.conn.v_phase_spec() is Open ==> judged_by(h, cfg, ls[j], whole_of(run, units, i)[j], run[i].slots[c].q.h3s.conn.ld, x)
            && told_by_acks(whole_of(run, units, i)[j], run[i].slots[c].q.h3s.conn.ld),
        ({
            let w2 = led_of(run, units, i + 1).0;
            !(led(w2, j) && run[i + 1].slots[leader(w2, j)].q.h3s.conn.v_phase_spec() is Open)
        }),
    ensures
        exists|r: LdRun| #[trigger] judged_by(h, cfg, ls[j], whole_of(run, units, i + 1)[j], r, x) && told_by_acks(whole_of(run, units, i + 1)[j], r),
{
    hide(server_ok_run);
    let (old, u, new, w) = (run[i], units[i], run[i + 1], led_of(run, units, i).0);
    if u is Transmit && w.who.contains_key(u->Transmit_slot) && w.who[u->Transmit_slot] == j
        && old.slots[u->Transmit_slot].q.h3s.conn.v_phase_spec() is Open && !(new.slots[u->Transmit_slot].q.h3s.conn.v_phase_spec() is Open) {
        let c = u->Transmit_slot;
        lemma_unit_at(h, cfg, run, units, i);
        assert(old.slots.contains_key(c) && j < w.ls.len()) by {
            reveal(unit_at);
            assert(world_ok(old, w));
            assert(w.who.dom().contains(c));
        }
        lemma_lasting_upto(h, cfg, ls, run, units, i, j, x);
        assert(lasting_slot(h, cfg, ls[j], whole_of(run, units, i)[j], old.slots[c].q));
        lemma_judged_ending(h, cfg, ls, run, units, i, c, x);
    } else if crate::ending_heard::cuts_here(old, u, new, led_of(run, units, i + 1).0, j) {
        let c = leader(led_of(run, units, i + 1).0, j);
        if j < w.ls.len() && old.slots[c].q.h3s.conn.v_phase_spec() is Open && w.who.contains_key(c) && w.who[c] == j {
            lemma_lasting_upto(h, cfg, ls, run, units, i, j, x);
        }
        lemma_judged_cut(h, cfg, ls, run, units, i, j, x);
    } else {
        lemma_judged_unled(h, cfg, ls, run, units, i, j, x);
    }
}

/// What the history at which a transmit's recovery stopped serves, and what the unit's acts are over it.
#[verifier::spinoff_prover]
proof fn lemma_stopped(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr) -> (y: Rec)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i + 1).0, ls),
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i).0.who[c], x),
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        lasting_slot(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]], run[i].slots[c].q),
        judged_by(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]], run[i].slots[c].q.h3s.conn.ld, x),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, s) = (w.who[c], run[i].slots[c]);
            let (l, b, e, m) = (ls[j], whole_of(run, units, i)[j], s.q.h3s.conn.ld, w.ls[j].acts.len() as int);
            let xs = w2.ls[j].acts.skip(m);
            let zs = xs.take(y.n - m);
            let (o, r, t) = (e.steps.len() as int, y.r, run[i].last_now);
            let g = woven(r, y.addrs, true, o, b, zs);
            &&& 0 <= j < w.ls.len()
            &&& forall|v: int| 0 <= v < xs.len() && y.n <= m + v ==> crate::home_end::quit_act(#[trigger] xs[v])
            &&& w.ls[j].acts.is_prefix_of(w2.ls[j].acts)
            &&& y.n > m ==> y.r == chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0[y.n - m].h3s.conn.ld
                && crate::rooms::ran(chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0, y.n - m) && y.n - m <= run[i + 1].hist.len() - run[i].hist.len()
                && y.n - m <= xs.len()
            &&& y.n > m ==> y.n <= w2.ls[j].acts.len() && y.addrs == s.addrs && y.r.grew(e) && quic::api_spec::ld_fits::polls_on(y.r, o)
                && crate::recs::tied(quic::api_spec::ld_run::sents(y.r.steps), crate::recs::flights(run[i + 1].hist, w2.ls[j].acts.take(y.n)), y.addrs)
            &&& y.n <= m ==> whole_of(run, units, i + 1)[j] == put_all(b, xs)
            &&& y.n > m ==> {
                &&& whole_of(run, units, i + 1)[j] == put_all(g, xs.skip(y.n - m))
                &&& starts_at(h, r, true, o, b, zs, y.addrs)
                &&& begins_at(h, r, true, o, b, zs)
                &&& lasting_from(h, cfg, l, r, true, o, b, zs, x, r.steps.len() as int, e.now_state().v.rtt[0], ack_tp_in(s.q.log).mad)
                &&& judged_from(h, cfg, l, r, o, b, zs, x, t)
                &&& ld_ok(r) && homed(r, 0) && unreset(r) && floors(r) && calm(e, r)
                &&& stayed_by(h, g, r, y.addrs, x)
                &&& g.len() >= b.len() && g.take(b.len() as int) == b
            }
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let (j, s) = (w.who[c], run[i].slots[c]);
    let (l, b, e) = (ls[j], whole_of(run, units, i)[j], s.q.h3s.conn.ld);
    let y = crate::ending_home::lemma_ending_split(h, cfg, run, units, i, c);
    let m = w.ls[j].acts.len() as int;
    let xs = w2.ls[j].acts.skip(m);
    if y.n > m {
        let zs = xs.take(y.n - m);
        let (o, r, t) = (e.steps.len() as int, y.r, run[i].last_now);
        lemma_log_good(h, cfg, ls, run, units, i, c);
        crate::ending_home::lemma_ending_stays(h, cfg, ls, run, units, i, c, x, y);
        crate::ending_home::lemma_ending_from(h, cfg, ls, run, units, i, c, x, y);
        crate::ending_home::lemma_ending_quiet(h, cfg, ls, run, units, i, c, x, y);
        assert(viewed(h, cfg, l, s, b, t, x)) by {
            lemma_viewed(h, cfg, ls, run, units, i, c, x);
        }
        lemma_slot_time(h, cfg, l, s, b, t, x);
        assert(floors(e)) by {
            reveal(lasting_slot);
        }
        crate::ending_home::lemma_ending_chain(h, cfg, run, units, i, c);
        let now = units[i]->Transmit_now;
        let (chain, paths) = chain_of(run[i], c, now, run[i + 1]);
        lemma_chain_quiet(run[i], c, now, run[i + 1], chain, paths, y.n - m, t);
        assert(chain[y.n - m].h3s.conn.ld == r && chain[y.n - m].h3s.conn.v_phase_spec() is Open);
        assert(calm(e, r) && lost_right(r, o, t));
        assert forall|v: int| 0 <= v < zs.len() implies (#[trigger] zs[v]) is Sent by {
            assert(zs[v] == xs[v]);
        }
        lemma_ending_history(h, cfg, l, b, zs, e, r, t, x);
        assert(r.grew(e)) by {
            reveal(calm);
        }
        lemma_view_begins(h, cfg, run, units, i, c, r, zs);
        assert(unreset(r)) by {
            reveal(stayed_by);
        }
    }
    y
}

/// `lemma_judged_upto`'s case of the transmit that ends the life's connection: recovery's steps are acts as far as the connection was
/// open (`woven::end_ld`), and the history there serves.
#[verifier::spinoff_prover]
proof fn lemma_judged_ending(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i + 1).0, ls),
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i).0.who[c], x),
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        lasting_slot(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]], run[i].slots[c].q),
        judged_by(h, cfg, ls[led_of(run, units, i).0.who[c]], whole_of(run, units, i)[led_of(run, units, i).0.who[c]], run[i].slots[c].q.h3s.conn.ld, x),
        told_by_acks(whole_of(run, units, i)[led_of(run, units, i).0.who[c]], run[i].slots[c].q.h3s.conn.ld),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            exists|r: LdRun| #[trigger] judged_by(h, cfg, ls[j], whole_of(run, units, i + 1)[j], r, x) && told_by_acks(whole_of(run, units, i + 1)[j], r)
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let (j, s) = (w.who[c], run[i].slots[c]);
    let (l, b, e) = (ls[j], whole_of(run, units, i)[j], s.q.h3s.conn.ld);
    let o = e.steps.len() as int;
    let y = lemma_stopped(h, cfg, ls, run, units, i, c, x);
    let m = w.ls[j].acts.len() as int;
    let xs = w2.ls[j].acts.skip(m);
    lemma_told_carried(h, cfg, run, units, i, j, e);
    if y.n <= m {
        lemma_judged_put_all(h, cfg, l, b, xs, e, o, x);
        assert(judged_by(h, cfg, l, whole_of(run, units, i + 1)[j], e, x));
        assert(told_by_acks(whole_of(run, units, i + 1)[j], e));
    } else {
        let zs = xs.take(y.n - m);
        let r = y.r;
        let g = woven(r, y.addrs, true, o, b, zs);
        let p = r.steps.len() as int;
        assert(steps_no_ack(r, o, p)) by {
            lemma_calm_no_ack(e, r);
        }
        assert(r.grew(e)) by {
            reveal(calm);
        }
        lemma_heard_to(b, e, r, p);
        lemma_owes_nothing(r);
        lemma_judged_woven(h, cfg, l, r, true, o, b, zs, y.addrs, x, p, e.now_state().v.rtt[0], ack_tp_in(s.q.log).mad, run[i].last_now);
        assert(judged_by(h, cfg, l, g, r, x)) by {
            lemma_owes_nothing(r);
        }
        assert(told_by_acks(g, r)) by {
            lemma_heard_told(b, g, e, r);
        }
        lemma_judged_put_all(h, cfg, l, g, xs.skip(y.n - m), r, p, x);
        lemma_put_all_strip(g, xs.skip(y.n - m));
        lemma_told_grown(g, whole_of(run, units, i + 1)[j], r);
        assert(whole_of(run, units, i + 1)[j] == put_all(g, xs.skip(y.n - m)));
        assert(judged_by(h, cfg, l, whole_of(run, units, i + 1)[j], r, x));
        assert(told_by_acks(whole_of(run, units, i + 1)[j], r));
    }
}

// =====================================================================================================================
// In front of each datagram of a transmit
// =====================================================================================================================

/// A transmit of an open connection that stays open.
#[verifier::spinoff_prover]
pub proof fn lemma_open_weaves_judged(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i + 1).0, ls),
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who[c] == led_of(run, units, i).0.who[c],
        0 <= led_of(run, units, i).0.who[c] < led_of(run, units, i).0.ls.len(),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i).0.who[c], x),
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
        0 <= n <= led_of(run, units, i + 1).0.ls[led_of(run, units, i).0.who[c]].acts.skip(led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts.len() as int).len(),
    ensures
        ({
            let j = led_of(run, units, i).0.who[c];
            let (b, xs) = (whole_of(run, units, i)[j], led_of(run, units, i + 1).0.ls[j].acts.skip(led_of(run, units, i).0.ls[j].acts.len() as int));
            let (r, o) = (run[i + 1].slots[c].q.h3s.conn.ld, run[i].slots[c].q.h3s.conn.ld.steps.len() as int);
            &&& homed(r, 0)
            &&& judged_at(h, cfg, ls[j], weave(r, run[i + 1].slots[c].addrs, true, o, b, xs, n), r, stop(r, true, o, xs, n), x)
        }),
{
    hide(server_ok_run);
    let j = led_of(run, units, i).0.who[c];
    lemma_unit_at(h, cfg, run, units, i);
    assert(grows(led_of(run, units, i).0.ls, led_of(run, units, i + 1).0.ls)) by {
        reveal(unit_at);
    }
    lemma_judged_upto(h, cfg, ls, run, units, i, j, x);
    lemma_judged_upto(h, cfg, ls, run, units, i + 1, j, x);
    lemma_lasting_upto(h, cfg, ls, run, units, i, j, x);
    lemma_lasting_upto(h, cfg, ls, run, units, i + 1, j, x);
    lemma_unit_judged(h, cfg, ls, run, units, i, c, x);
}

/// The transmit that ends the connection: up to the history at which recovery stopped, `y.r`, and after it only what says so.
#[verifier::spinoff_prover]
pub proof fn lemma_ending_weaves_judged(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, x: Addr) -> (y: Rec)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        units[i] matches Unit::Transmit { slot, .. } && slot == c,
        tps_as(led_of(run, units, i + 1).0, ls),
        tps_as(led_of(run, units, i).0, ls),
        led_of(run, units, i).0.who.contains_key(c),
        0 <= led_of(run, units, i).0.who[c] < led_of(run, units, i).0.ls.len(),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        stayed(h, led_of(run, units, i + 1).0, led_of(run, units, i).0.who[c], x),
        stayed(h, led_of(run, units, i).0, led_of(run, units, i).0.who[c], x),
    ensures
        ({
            let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
            let (j, s) = (w.who[c], run[i].slots[c]);
            let (b, e, m) = (whole_of(run, units, i)[j], s.q.h3s.conn.ld, w.ls[j].acts.len() as int);
            let xs = w2.ls[j].acts.skip(m);
            let zs = xs.take(y.n - m);
            let (o, r) = (e.steps.len() as int, y.r);
            &&& forall|v: int| 0 <= v < xs.len() && y.n <= m + v ==> crate::home_end::quit_act(#[trigger] xs[v])
            &&& w.ls[j].acts.is_prefix_of(w2.ls[j].acts)
            &&& y.n <= m ==> whole_of(run, units, i + 1)[j] == put_all(b, xs)
            &&& y.n > m ==> {
                &&& y.n <= w2.ls[j].acts.len() && y.addrs == s.addrs && y.r.grew(e) && quic::api_spec::ld_fits::polls_on(y.r, o)
                &&& crate::recs::tied(quic::api_spec::ld_run::sents(y.r.steps), crate::recs::flights(run[i + 1].hist, w2.ls[j].acts.take(y.n)), y.addrs)
                &&& y.r == chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0[y.n - m].h3s.conn.ld
                &&& crate::rooms::ran(chain_of(run[i], c, units[i]->Transmit_now, run[i + 1]).0, y.n - m)
                &&& y.n - m <= run[i + 1].hist.len() - run[i].hist.len() && y.n - m <= xs.len()
                &&& whole_of(run, units, i + 1)[j] == put_all(woven(r, y.addrs, true, o, b, zs), xs.skip(y.n - m))
                &&& starts_at(h, r, true, o, b, zs, y.addrs)
                &&& ld_ok(r) && homed(r, 0)
                &&& forall|n: int| 0 <= n <= zs.len() ==> judged_at(h, cfg, ls[j], #[trigger] weave(r, y.addrs, true, o, b, zs, n), r, stop(r, true, o, zs, n), x)
            }
        }),
{
    hide(server_ok_run);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let (j, s) = (w.who[c], run[i].slots[c]);
    let (l, b, e) = (ls[j], whole_of(run, units, i)[j], s.q.h3s.conn.ld);
    let o = e.steps.len() as int;
    lemma_judged_upto(h, cfg, ls, run, units, i, j, x);
    lemma_lasting_upto(h, cfg, ls, run, units, i, j, x);
    let y = lemma_stopped(h, cfg, ls, run, units, i, c, x);
    let m = w.ls[j].acts.len() as int;
    let xs = w2.ls[j].acts.skip(m);
    if y.n > m {
        let zs = xs.take(y.n - m);
        let r = y.r;
        let p = r.steps.len() as int;
        assert(steps_no_ack(r, o, p)) by {
            lemma_calm_no_ack(e, r);
        }
        assert(r.grew(e)) by {
            reveal(calm);
        }
        lemma_heard_to(b, e, r, p);
        lemma_owes_nothing(r);
        lemma_judged_weaves(h, cfg, l, r, true, o, b, zs, y.addrs, x, p, e.now_state().v.rtt[0], ack_tp_in(s.q.log).mad, run[i].last_now);
    }
    y
}

} // verus!

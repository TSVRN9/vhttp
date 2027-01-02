//! A connection that was over, by a reason that the acts with loss recovery's too have (docs/areas/cl-echofull.md). A life without those acts counts
//! every packet sent as outstanding, so its table of packets may be "full" where the whole life's is not (`master::errors::full_table`): then a
//! reason that exists of the one says nothing of the other. `shut_silent::lemma_over_still` reads it off the run, for both; here it is in the
//! master's own predicates, and carried.
use quic::frame::SpecFrame;
use crate::exact::*;
use vstd::prelude::*;

use crate::blind_gone::{lemma_blind_works, lemma_starts_take, lemma_up};
use crate::blind_rest::{alike, lemma_cut};
use crate::lives::*;
use crate::master::*;
use crate::outs::lives_told;
use crate::over_why::read_ground;
use crate::shut_silent::{full_moves, lemma_known_moved, lemma_over_still, over_moves, over_still, told_why};
use crate::gone_told::told_logs;
use crate::still::{still, still_act};
use crate::strip::*;
use crate::theorem::*;
use crate::woven::{whole, whole_of};
use quic::codes::INTERNAL_ERROR;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

/// The first `n` of the acts `a` of `l` gave a reason to be over (`end_shown`), which, where only a full table gave it, acts of `m` have too.
pub open spec fn shown_moves(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, n: int) -> bool {
    end_shown(h, cfg, l, a, n) && over_moves(h, cfg, l, m, a, n)
}

/// `end_known` of the acts `a`, with a reason that `m` has too.
#[verifier::opaque]
pub open spec fn end_moves(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, at: int) -> bool {
    end_told(h, a, at) || exists|n: int| #[trigger] shown_moves(h, cfg, l, m, a, n)
}

/// `was_over`, with a reason that `m`, the life `l` with loss recovery's acts, has too.
pub open spec fn over_moved(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, e: int, at: int) -> bool {
    was_over(h, cfg, l, e, at) && end_moves(h, cfg, l, m, l.acts.take(e), at)
}

/// `failed_shut`, the same.
#[verifier::opaque]
pub open spec fn failed_moved(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>) -> bool {
    asked_ever(h, a) && exists|n: int| #[trigger] shown_moves(h, cfg, l, m, a, n)
}

/// A CONNECTION_CLOSE of ours after the acts `x` of `l` would carry a reason, which `m` has too.
pub open spec fn reason_moves(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, x: Seq<Act>) -> bool {
    exists|k: PacketKind, app: bool, c: u64| #[trigger] close_known(h, cfg, l, x, k, app, c) && (!app && c == INTERNAL_ERROR && !read_ground(
        h, cfg, l, x) ==> exists|wa: Seq<Act>| #[trigger] full_moves(h, cfg, m, wa, x))
}

/// `shut_from`, the same.
pub open spec fn said_from(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, n: int) -> bool {
    shut_from(h, cfg, l, a, n) && reason_moves(h, cfg, l, m, a.take(n))
}

/// `gone_told::shut_said`, the same.
#[verifier::opaque]
pub open spec fn said_moved(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>) -> bool {
    exists|n: int| #[trigger] said_from(h, cfg, l, m, a, n)
}

/// `gone_told::gone_else_said`, the same.
pub open spec fn else_said_moved(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, at: int) -> bool {
    end_told(h, a, at) || unproved(a) && said_moved(h, cfg, l, m, a)
}

// =====================================================================================================================
// Carried
// =====================================================================================================================

/// The reason after the first `n` acts of `a`, in `b`.
#[verifier::spinoff_prover]
pub proof fn lemma_reason_carried(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, n: int) -> (k: int)
    requires
        same_life(l, m) && life_timed(h, l) && life_timed(h, m),
        alike(l, m, a, b),
        b.is_prefix_of(m.acts),
        l.acts.len() > 0,
        0 <= n <= a.len(),
        reason_moves(h, cfg, l, m, a.take(n)),
    ensures
        0 <= k <= b.len(),
        strip(b.take(k)) == strip(a.take(n)),
        !works_on(a, n) ==> !works_on(b, k),
        exists|s: PacketKind, app: bool, c: u64| #[trigger] close_known(h, cfg, m, b.take(k), s, app, c),
{
    let k = lemma_cut(a, b, n);
    if works_on(b, k) {
        lemma_blind_works(a, b, n, k);
    }
    lemma_starts_take(a, n);
    lemma_starts_take(b, k);
    let x = a.take(n);
    let y = b.take(k);
    assert(alike(l, m, x, y));
    assert(y.is_prefix_of(m.acts));
    let (s, app, c) = choose|s: PacketKind, app: bool, c: u64| #[trigger] close_known(h, cfg, l, x, s, app, c) && (!app && c == INTERNAL_ERROR
        && !read_ground(h, cfg, l, x) ==> exists|wa: Seq<Act>| #[trigger] full_moves(h, cfg, m, wa, x));
    lemma_known_moved(h, cfg, l, m, x, y, s, app, c);
    k
}

pub proof fn lemma_shown_carried(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, n: int)
    requires
        same_life(l, m) && life_timed(h, l) && life_timed(h, m),
        alike(l, m, a, b),
        b.is_prefix_of(m.acts),
        l.acts.len() > 0,
        shown_moves(h, cfg, l, m, a, n),
    ensures
        exists|k: int| #[trigger] end_shown(h, cfg, m, b, k),
{
    if times_up(h, cfg, l, a.take(n)) {
        let k = lemma_cut(a, b, n);
        if works_on(b, k) {
            lemma_blind_works(a, b, n, k);
        }
        lemma_starts_take(a, n);
        lemma_starts_take(b, k);
        lemma_up(h, cfg, l, m, a.take(n), b.take(k));
        assert(end_shown(h, cfg, m, b, k));
    } else {
        assert(reason_moves(h, cfg, l, m, a.take(n)));
        let k = lemma_reason_carried(h, cfg, l, m, a, b, n);
        assert(end_shown(h, cfg, m, b, k));
    }
}

/// From a time the life was still on, it does no more of an open connection.
proof fn lemma_still_idle(a: Seq<Act>, n: int)
    requires
        still(a, n),
    ensures
        !works_on(a, n),
{
    if works_on(a, n) {
        let i = choose|i: int| n <= i < a.len() && #[trigger] live_act(a[i]);
        assert(still_act(a[i]));
    }
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// A close of ours said is an end.
proof fn lemma_closed_end(h: Seq<Ev>, a: Seq<Act>, at: int)
    requires
        closed_by_us(h, a) is Some,
    ensures
        end_told(h, a, at),
{
    hide(closed_by_us);
    hide(last_close);
    hide(frames_in);
    hide(count_of);
    hide(pkts);
    hide(quic::api_spec::numbered::spent_count);
    hide(told_retire);
    hide(asked_path);
    hide(token_came);
    reveal(end_told);
}

/// So is one of the client's.
proof fn lemma_heard_end(h: Seq<Ev>, a: Seq<Act>, at: int)
    requires
        last_close(frames_in(h, a)) is Some,
    ensures
        end_told(h, a, at),
{
    hide(closed_by_us);
    hide(last_close);
    hide(frames_in);
    hide(count_of);
    hide(pkts);
    hide(quic::api_spec::numbered::spent_count);
    hide(told_retire);
    hide(asked_path);
    hide(token_came);
    reveal(end_told);
}

/// So is a retiring.
proof fn lemma_retired_end(h: Seq<Ev>, a: Seq<Act>, at: int)
    requires
        told_retire(a),
    ensures
        end_told(h, a, at),
{
    hide(closed_by_us);
    hide(last_close);
    hide(frames_in);
    hide(count_of);
    hide(pkts);
    hide(quic::api_spec::numbered::spent_count);
    hide(told_retire);
    hide(asked_path);
    hide(token_came);
    reveal(end_told);
}

/// So are numbers used up.
proof fn lemma_spent_end(h: Seq<Ev>, a: Seq<Act>, at: int)
    requires
        exists|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= quic::api_spec::numbered::spent_count(k),
    ensures
        end_told(h, a, at),
{
    hide(closed_by_us);
    hide(last_close);
    hide(frames_in);
    hide(count_of);
    hide(pkts);
    hide(quic::api_spec::numbered::spent_count);
    hide(told_retire);
    hide(asked_path);
    hide(token_came);
    reveal(end_told);
}

/// So is a challenge unanswered.
proof fn lemma_asked_end(h: Seq<Ev>, a: Seq<Act>, at: int)
    requires
        asked_path(h, a),
    ensures
        end_told(h, a, at),
{
    hide(closed_by_us);
    hide(last_close);
    hide(frames_in);
    hide(count_of);
    hide(pkts);
    hide(quic::api_spec::numbered::spent_count);
    hide(told_retire);
    hide(asked_path);
    hide(token_came);
    reveal(end_told);
}

/// What the acts tell by themselves is told at any time (each disjunct on its own: together they pass the rlimit).
proof fn lemma_told_why_end(h: Seq<Ev>, a: Seq<Act>, at: int)
    requires
        told_why(h, a),
    ensures
        end_told(h, a, at),
{
    hide(closed_by_us);
    hide(last_close);
    hide(frames_in);
    hide(count_of);
    hide(pkts);
    hide(quic::api_spec::numbered::spent_count);
    hide(told_retire);
    hide(asked_path);
    hide(told_why);
    hide(told_logs);
    assert(asked_path(h, a) || closed_by_us(h, a) is Some || last_close(frames_in(h, a)) is Some || told_retire(a)
        || exists|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= quic::api_spec::numbered::spent_count(k)) by {
        reveal(told_why);
        reveal(told_logs);
    }
    if asked_path(h, a) {
        lemma_asked_end(h, a, at);
    } else {
        if closed_by_us(h, a) is Some {
            lemma_closed_end(h, a, at);
        } else if last_close(frames_in(h, a)) is Some {
            lemma_heard_end(h, a, at);
        } else if told_retire(a) {
            lemma_retired_end(h, a, at);
        } else {
            lemma_spent_end(h, a, at);
        }
    }
}

/// A token that came ends it.
proof fn lemma_token_end(h: Seq<Ev>, a: Seq<Act>, at: int)
    requires
        token_came(h, a, at),
    ensures
        end_told(h, a, at),
{
    hide(token_came);
    hide(closed_by_us);
    hide(last_close);
    hide(frames_in);
    hide(count_of);
    hide(pkts);
    hide(told_retire);
    hide(asked_path);
    reveal(end_told);
}

/// A reset that the acts hold is an end that they tell.
#[verifier::spinoff_prover]
proof fn lemma_reset_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        crate::gone_told::run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        ({
            let w = led_of(run, units, k).0;
            was_reset(w.ls[w.who[c]].acts)
        }),
    ensures
        ({
            let w = led_of(run, units, k).0;
            end_told(h, w.ls[w.who[c]].acts, run[k].hist.len() as int)
        }),
{
    hide(server_ok_run);
    hide(token_came);
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    let (l, a) = (ls[j], w.ls[j].acts);
    let at = run[k].hist.len() as int;
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls) && lives_told(h, cfg, ls)) by {
        reveal(crate::gone_told::run_told);
    }
    crate::shut_silent::lemma_acts_in(h, cfg, run, units, k, c);
    crate::client_reset::lemma_lift_resets(h, cfg, run, units, ls);
    crate::tabled::lemma_life_here(h, cfg, run, units, ls, k, c);
    assert(l.acts[0] == ls[j].acts[0]);
    assert(crate::client_reset::reset_after(ls[j].acts));
    lemma_reset_told(h, cfg, l, whole(run, units, ls)[j], a, at);
    lemma_token_end(h, a, at);
}

/// `lemma_over_still`'s reasons that are not waits are ends that the acts tell (split for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_why_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        crate::gone_told::run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        ({
            let w = led_of(run, units, k).0;
            let a = w.ls[w.who[c]].acts;
            told_why(h, a) || was_reset(a) ==> end_told(h, a, run[k].hist.len() as int)
        }),
{
    hide(told_why);
    hide(told_logs);
    hide(asked_path);
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    let (l, a) = (ls[j], w.ls[j].acts);
    let at = run[k].hist.len() as int;
    if told_why(h, a) {
        lemma_told_why_end(h, a, at);
    } else if was_reset(a) {
        lemma_reset_end(h, cfg, run, units, ls, k, c);
    }
}

/// Slot `c`'s connection is not open at view `k`: its life's acts until then, `b`, say why, with a reason that the whole life has.
#[verifier::spinoff_prover]
pub proof fn lemma_end_moves(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        crate::gone_told::run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        !(run[k].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        ({
            let w = led_of(run, units, k).0;
            let j = w.who[c];
            end_moves(h, cfg, ls[j], whole(run, units, ls)[j], w.ls[j].acts, run[k].hist.len() as int)
        }),
{
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    let (l, m, a) = (ls[j], whole(run, units, ls)[j], w.ls[j].acts);
    lemma_over_still(h, cfg, run, units, ls, k, c);
    reveal(end_moves);
    let at = run[k].hist.len() as int;
    lemma_why_told(h, cfg, run, units, ls, k, c);
    if !end_told(h, a, run[k].hist.len() as int) {
        let n = choose|n: int| #[trigger] over_still(h, cfg, l, a, n) && over_moves(h, cfg, l, m, a, n);
        lemma_still_idle(a, n);
        assert(end_shown(h, cfg, l, a, n));
        assert(shown_moves(h, cfg, l, m, a, n));
    }
}

/// A Reset that the acts hold came of a token of a NEW_CONNECTION_ID that they hold, in a datagram that had come.
proof fn lemma_reset_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, at: int)
    requires
        crate::client_reset::acts_reset_beside(h, cfg, l, m),
        a.is_prefix_of(l.acts),
        was_reset(a),
        crate::still::all_within(a, at),
        crate::client_reset::reset_after(l.acts),
    ensures
        token_came(h, a, at),
{
    let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Reset;
    let t = a[i]->Reset_at;
    assert(crate::still::within(a[i], at));
    assert(l.acts[i] == a[i]);
    let b = a.take(i);
    assert(l.acts.take(i) =~= b);
    lemma_reset_of(h, cfg, l, m, i);
    assert(b.is_prefix_of(a));
    assert(crate::still::all_within(b, t + 1));
    lemma_token_frame(h, b, a, t, at);
}

/// A frame of the acts is in a packet that one of them opened.
proof fn lemma_frame_src(h: Seq<Ev>, a: Seq<Act>, q: int) -> (r: (int, int))
    requires
        0 <= q < frames_in(h, a).len(),
    ensures
        0 <= r.0 < a.len() && a[r.0] is Opened,
        0 <= r.1 < a[r.0]->Opened_p.frames.len(),
        frames_in(h, a)[q].f == a[r.0]->Opened_p.frames[r.1],
    decreases a.len(),
{
    let p = a.drop_last();
    if q < frames_in(h, p).len() {
        let r = lemma_frame_src(h, p, q);
        assert(a[r.0] == p[r.0]);
        r
    } else {
        (a.len() - 1, q - frames_in(h, p).len())
    }
}

/// The datagram of a `Reset` was one for a token that the acts before it gave.
proof fn lemma_reset_of(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, i: int)
    requires
        crate::client_reset::acts_reset_beside(h, cfg, l, m),
        0 <= i < l.acts.len(),
        l.acts[i] is Reset,
    ensures
        ({
            let (t, b) = (l.acts[i]->Reset_at, l.acts.take(i));
            &&& 0 <= t < h.len() && h[t] is Recv
            &&& (exists|to: Addr| #[trigger] is_reset_to(h, b, ev_data(h[t]), to)) || (exists|to: Addr| #[trigger] is_held_to(h, b, ev_data(h[t]), to))
        }),
{
    hide(is_reset_to);
    hide(is_held_to);
    hide(shut_from);
    hide(this_turns);
    hide(reset_ok);
    hide(crate::client_reset::reset_shut_beside);
    let (t, b) = (l.acts[i]->Reset_at, l.acts.take(i));
    assert(reset_ok(h, b, t) || crate::client_reset::reset_shut_beside(h, cfg, l, m, l.acts, i, t)) by {
        reveal(crate::client_reset::acts_reset_beside);
        assert(l.acts[i] is Reset);
    }
    if reset_ok(h, b, t) {
        reveal(reset_ok);
    } else {
        reveal(crate::client_reset::reset_shut_beside);
    }
}

/// Such a token is in one of the frames of the acts.
proof fn lemma_token_frame(h: Seq<Ev>, b: Seq<Act>, a: Seq<Act>, t: int, at: int)
    requires
        0 <= t < h.len() && h[t] is Recv,
        t < at,
        b.is_prefix_of(a),
        crate::still::all_within(b, t + 1),
        (exists|to: Addr| #[trigger] is_reset_to(h, b, ev_data(h[t]), to)) || (exists|to: Addr| #[trigger] is_held_to(h, b, ev_data(h[t]), to)),
    ensures
        token_came(h, a, at),
{
    let d = ev_data(h[t]);
    let q = if exists|to: Addr| #[trigger] is_reset_to(h, b, ev_data(h[t]), to) {
        let to = choose|to: Addr| #[trigger] is_reset_to(h, b, ev_data(h[t]), to);
        assert(d.len() >= 21);
        choose|q: int| 0 <= q < frames_in(h, b).len() && ((#[trigger] frames_in(h, b)[q]).f matches SpecFrame::NewConnectionId { seq, cid, reset_token, .. }
            && reset_token == d.skip(d.len() - 16))
    } else {
        let to = choose|to: Addr| #[trigger] is_held_to(h, b, ev_data(h[t]), to);
        assert(d.len() >= 21);
        choose|q: int| 0 <= q < frames_in(h, b).len() && ((#[trigger] frames_in(h, b)[q]).f matches SpecFrame::NewConnectionId { seq, cid, reset_token, .. }
            && reset_token == d.skip(d.len() - 16))
    };
    assert(d.skip(d.len() - 16) =~= d.subrange(d.len() - 16, d.len() as int));
    let (m, f) = lemma_frame_src(h, b, q);
    assert(a[m] == b[m]);
    assert(crate::still::within(b[m], t + 1));
    assert(a[m]->Opened_p.frames[f] is NewConnectionId);
    assert(crate::master::token_given_by(h, a, m, t));
}

/// The frames of a prefix of the acts are the first of theirs.
proof fn lemma_frames_first(h: Seq<Ev>, a: Seq<Act>, n: int)
    requires
        0 <= n <= a.len(),
    ensures
        frames_in(h, a.take(n)).is_prefix_of(frames_in(h, a)),
    decreases a.len() - n,
{
    if n < a.len() {
        lemma_frames_first(h, a, n + 1);
        assert(a.take(n + 1).drop_last() =~= a.take(n));
    } else {
        assert(a.take(n) =~= a);
    }
}

/// So its life was over, with that reason.
#[verifier::spinoff_prover]
pub proof fn lemma_over_moved(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int)
    requires
        crate::gone_told::run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, k).0.who[c] == j,
        !(run[k].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        0 <= j < ls.len() && j < led_of(run, units, k).0.ls.len(),
        over_moved(h, cfg, ls[j], whole(run, units, ls)[j], led_of(run, units, k).0.ls[j].acts.len() as int, run[k].hist.len() as int),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    crate::over_why::lemma_was_over(h, cfg, run, units, ls, k, c, j);
    assert(server_ok_run(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(crate::gone_told::run_told);
    }
    crate::wrote::lemma_led_heard(h, cfg, run, units, k);
    assert(run[k].slots.contains_key(c)) by {
        assert(w.who.dom().contains(c));
        assert(run[k].slots.dom().contains(c));
    }
    lemma_end_moves(h, cfg, run, units, ls, k, c);
    crate::received::lemma_lives_then(h, cfg, run, units, ls, k, j);
    assert(ls[j].acts.take(w.ls[j].acts.len() as int) =~= w.ls[j].acts);
}

} // verus!

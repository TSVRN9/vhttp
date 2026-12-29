//! A connection that was over, by a reason that the acts with loss recovery's too have (row echo-held-records). A life without those acts counts
//! every packet sent as outstanding, so its table of packets may be "full" where the whole life's is not (`master::errors::full_table`): then a
//! reason that exists of the one says nothing of the other. `shut_silent::lemma_over_still` reads it off the run, for both; here it is in the
//! master's own predicates, and carried.
use crate::exact::*;
use vstd::prelude::*;

use crate::blind_gone::{lemma_blind_works, lemma_starts_take, lemma_up};
use crate::blind_rest::{alike, lemma_cut};
use crate::lives::*;
use crate::master::*;
use crate::outs::lives_told;
use crate::over_why::read_ground;
use crate::shut_silent::{full_moves, lemma_known_moved, lemma_over_still, over_moves, over_still};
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
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    let (l, m, a) = (ls[j], whole(run, units, ls)[j], w.ls[j].acts);
    lemma_over_still(h, cfg, run, units, ls, k, c);
    reveal(end_moves);
    if !end_told(h, a, run[k].hist.len() as int) {
        let n = choose|n: int| #[trigger] over_still(h, cfg, l, a, n) && over_moves(h, cfg, l, m, a, n);
        lemma_still_idle(a, n);
        assert(end_shown(h, cfg, l, a, n));
        assert(shown_moves(h, cfg, l, m, a, n));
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

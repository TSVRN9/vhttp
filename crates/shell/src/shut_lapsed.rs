//! A connection that a timer closed while it was open, and whose client had stayed: it lapsed (`master::lapsed`). It had been idle for three probe
//! timeouts when the timer ran out (`gone_waited::lemma_waited_then`), and nothing it did since moves that end.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind::lemma_flip;
use crate::blind_gone::{lemma_blind_closed, lemma_rest_told, lemma_up};
use crate::blind_rest::{alike, lemma_act_in, lemma_cut, lemma_folds, lemma_known};
use crate::blind_timely::{lemma_behind, lemma_must_shut};
use crate::exact::*;
use crate::gone::*;
use crate::gone_told::*;
use crate::heard::{is_rx, told_by};
#[cfg(verus_keep_ghost)]
use crate::outs::lives_told;
#[cfg(verus_keep_ghost)]
use crate::closing_frame::took;
#[cfg(verus_keep_ghost)]
use crate::phases::keys_ok;
use crate::heard_step::{heard_ok, life_told};
use crate::lives::*;
use crate::master::*;
use crate::over_why::*;
use crate::shut_owes::{end_shown, lemma_close_at, lemma_last_close_same, lemma_same_until};
use crate::slept::{lemma_went_on, went_on};
use crate::still::*;
use crate::strip::*;
use crate::theorem::*;
use crate::home_rtt::{stayed, tps_as};
use crate::woven::{whole, whole_of, wholes};
use crate::turn_lives::{lemma_slot_ticks, leads, ticks_all};
use crate::wrote::{lemma_led_heard, lemma_led_step, leader};
use quic::api_spec::numbered::spent_count;
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log;
use quic::api_spec::conn_api::route_spec;
use quic::api_spec::p10a::hs_deadline;
use quic::payload::PacketKind;
use quic::route::{ConnId, SpecRoute};
use quictls::api_spec::qs_view::SpecQuicServer;

use crate::shut_silent::{lemma_acts_in, lemma_still_timer, lemma_time_up, lemma_within_alike, ticks_in};

verus! {

/// Unit `i` begins with the first of the whole acts at `k`.
#[verifier::spinoff_prover]
proof fn lemma_timed_prefix(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, k: int, c: ConnId, j: int, f: Seq<Act>, b: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        timed_at(run, units, i, k, c, j),
        f == whole_of(run, units, i)[j],
        b == whole_of(run, units, k)[j],
    ensures
        begins(f, b),
{
    hide(server_ok_run);
    hide(led_of);
    hide(whole_of);
    reveal(timed_at);
    lemma_who_back(h, cfg, run, units, i, k, c);
    crate::woven::lemma_wholes_upto(h, cfg, run, units, i, i);
    crate::woven::lemma_wholes_upto(h, cfg, run, units, i, k);
    lemma_whole_at(led_of(run, units, i).0.ls, whole_of(run, units, i), j);
    assert(begins(f, b)) by {
        reveal(begins);
    }
}

/// Nothing since unit `i` moves the end.
#[verifier::spinoff_prover]
proof fn lemma_timed_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, k: int, c: ConnId, j: int, a0: Seq<Act>, a: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        timed_at(run, units, i, k, c, j),
        a0 == led_of(run, units, i).0.ls[j].acts,
        a == led_of(run, units, k).0.ls[j].acts,
    ensures
        goes_on(a0, a),
{
    hide(server_ok_run);
    hide(led_of);
    lemma_stays_part(run, c, i, k, i, i + 1);
    reveal(timed_at);
    lemma_who_back(h, cfg, run, units, i, k, c);
    lemma_still_timer(h, cfg, run, units, ls, i, k, c);
    assert(goes_on(a0, a)) by {
        reveal(goes_on);
    }
}

/// What `side` says where unit `i` begins, or at view `k`, by the history of view `k`.
#[verifier::spinoff_prover]
proof fn lemma_timed_side(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, k: int, c: ConnId, j: int, m: int, f: Seq<Act>, a: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        timed_at(run, units, i, k, c, j),
        m == i || m == k,
        f == whole_of(run, units, m)[j],
        a == led_of(run, units, m).0.ls[j].acts,
    ensures
        side(h, f, a, run[k].hist.len() as int),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    hide(whole_of);
    assert(0 <= m <= k <= units.len() && stays(run, c, m, k) && stays(run, c, m, m) && led_of(run, units, m).0.who.contains_key(c)
        && led_of(run, units, m).0.who[c] == j) by {
        reveal(timed_at);
        lemma_stays_part(run, c, i, k, m, k);
        lemma_stays_part(run, c, i, k, m, m);
        lemma_who_back(h, cfg, run, units, m, k, c);
    }
    lemma_view_whole(h, cfg, run, units, m, c, j, f, a);
    lemma_view_acts(h, cfg, run, units, m, c, j, a);
    assert(run[m].hist.len() <= run[k].hist.len()) by {
        assert(run.len() == units.len() + 1) by {
            reveal(run_ok);
        }
        crate::over_why::lemma_hist_on(h, cfg, run, units, m, k);
    }
    assert(side(h, f, a, run[k].hist.len() as int)) by {
        reveal(side);
        lemma_within_later(a, run[m].hist.len() as int, run[k].hist.len() as int);
    }
}

/// Of two lists that are others' but for loss recovery's acts: the later goes on as quietly as those do.
#[verifier::spinoff_prover]
proof fn lemma_timed_tail(h: Seq<Ev>, a0: Seq<Act>, a: Seq<Act>, f: Seq<Act>, b: Seq<Act>, n: int)
    requires
        one_clock(h),
        side(h, f, a0, n) && side(h, b, a, n),
        begins(f, b),
        goes_on(a0, a),
    ensures
        0 < f.len() <= b.len() && b.take(f.len() as int) == f,
        (b[0] is Opened || b[0] is Refused) && f[0] == b[0],
        all_within(f, n) && all_within(b, n),
        forall|v: int| f.len() <= v < b.len() ==> still_act(#[trigger] b[v]),
        time_of(h, f) <= time_of(h, b),
{
    reveal(side);
    reveal(bare);
    reveal(begins);
    reveal(goes_on);
    assert(a.take(a0.len() as int) == a0);
    assert(b.take(f.len() as int) == f);
    assert forall|v: int| f.len() <= v < b.len() implies still_act(#[trigger] b[v]) by {
        if !is_rec(b[v]) {
            let p = lemma_behind(a, b, a0.len() as int, f.len() as int, v);
            assert(still_act(a[p]));
        }
    }
    assert(all_within(b, n)) by {
        lemma_within_alike(a, b, n);
    }
    lemma_begins_alike(a0, f, n);
    assert(f[0] == b[0]) by {
        assert(b.take(f.len() as int)[0] == b[0]);
    }
    assert(time_of(h, f) <= time_of(h, b)) by {
        lemma_time_up(h, a, a0.len() as int);
        lemma_blind(h, f);
        lemma_blind(h, a0);
        lemma_blind(h, a);
        lemma_blind(h, b);
    }
}

/// The acts of that connection where unit `i` begins and where `k` does: the later go on with none but the closed's.
#[verifier::spinoff_prover]
proof fn lemma_timed_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, i: int, k: int, c: ConnId, j: int, f: Seq<Act>, b: Seq<Act>)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        timed_at(run, units, i, k, c, j),
        f == whole_of(run, units, i)[j],
        b == whole_of(run, units, k)[j],
    ensures
        0 < f.len() <= b.len() && b.take(f.len() as int) == f,
        (b[0] is Opened || b[0] is Refused) && f[0] == b[0],
        all_within(f, run[k].hist.len() as int) && all_within(b, run[k].hist.len() as int),
        forall|v: int| f.len() <= v < b.len() ==> still_act(#[trigger] b[v]),
        time_of(h, f) <= time_of(h, b),
{
    hide(server_ok_run);
    hide(lives_told);
    hide(run_ok);
    hide(led_of);
    hide(whole_of);
    let n = run[k].hist.len() as int;
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    let a = led_of(run, units, k).0.ls[j].acts;
    let a0 = led_of(run, units, i).0.ls[j].acts;
    lemma_timed_side(h, cfg, run, units, i, k, c, j, i, f, a0);
    lemma_timed_side(h, cfg, run, units, i, k, c, j, k, b, a);
    lemma_timed_prefix(h, cfg, run, units, i, k, c, j, f, b);
    lemma_timed_on(h, cfg, run, units, ls, i, k, c, j, a0, a);
    lemma_timed_tail(h, a0, a, f, b, n);
}

/// What view `k` has of the acts of slot `c`'s life.
#[verifier::spinoff_prover]
proof fn lemma_view_acts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, j: int, a: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        a == led_of(run, units, k).0.ls[j].acts,
    ensures
        ticks_in(h, a) && all_within(a, run[k].hist.len() as int),
        0 < a.len() && starts(a),
        a[0] is Opened || a[0] is Refused,
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    lemma_acts_in(h, cfg, run, units, k, c);
}

proof fn lemma_within_later(a: Seq<Act>, m: int, n: int)
    requires
        all_within(a, m),
        m <= n,
    ensures
        all_within(a, n),
{
    assert forall|v: int| 0 <= v < a.len() implies within(#[trigger] a[v], n) by {
        assert(within(a[v], m));
    }
}

/// `f` is `a` but for loss recovery's acts. Opaque: two of these loose in one proof run it out.
#[verifier::opaque]
spec fn bare(f: Seq<Act>, a: Seq<Act>) -> bool {
    strip(f) == strip(a) && starts(f)
}

/// The timer of unit `i` closed the open connection of slot `c`, and no path's; the slot stayed to view `k`, where it is life `j`'s.
/// Opaque: in sight, the slot's phase and the slot's stay cost the budget of every proof that carries them.
#[verifier::opaque]
spec fn timed_at(run: Seq<SpecServer>, units: Seq<Unit>, i: int, k: int, c: ConnId, j: int) -> bool {
    &&& 0 <= i < k <= units.len() && stays(run, c, i, k) && times_out(run[i], units[i], run[i + 1], c)
    &&& run[i].slots[c].q.h3s.conn.v_phase_spec() is Open && !path_out(run[i], units[i], c)
    &&& led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j
}

/// Slot `c`'s connection is over at view `k`. Opaque, as `timer_closed` is.
#[verifier::opaque]
spec fn over_at(run: Seq<SpecServer>, k: int, c: ConnId) -> bool {
    !(run[k].slots[c].q.h3s.conn.v_phase_spec() is Open)
}

/// `f` is the first of `b`. Opaque, as `bare` is.
#[verifier::opaque]
spec fn begins(f: Seq<Act>, b: Seq<Act>) -> bool {
    f.is_prefix_of(b)
}

/// `a` goes on from `a0` with none but the closed's.
#[verifier::opaque]
spec fn goes_on(a0: Seq<Act>, a: Seq<Act>) -> bool {
    a0.is_prefix_of(a) && still(a, a0.len() as int)
}

/// What a view within `n` events has of a life's acts `a`, and of `f`, the same whole.
#[verifier::opaque]
spec fn side(h: Seq<Ev>, f: Seq<Act>, a: Seq<Act>, n: int) -> bool {
    &&& bare(f, a)
    &&& ticks_in(h, a) && all_within(a, n)
    &&& 0 < a.len() && starts(a) && (a[0] is Opened || a[0] is Refused)
}

/// One life's whole acts, beside its own.
proof fn lemma_whole_at(ls: Seq<Life>, fs: Seq<Seq<Act>>, j: int)
    requires
        wholes(ls, fs),
        0 <= j < ls.len(),
    ensures
        j < fs.len(),
        strip(fs[j]) == strip(ls[j].acts),
        starts(fs[j]),
{
    reveal(wholes);
}

proof fn lemma_stays_part(run: Seq<SpecServer>, c: ConnId, i: int, k: int, m: int, n: int)
    requires
        stays(run, c, i, k),
        i <= m <= n <= k,
    ensures
        stays(run, c, m, n),
{
    assert forall|v: int| m <= v <= n implies (#[trigger] run[v]).slots.contains_key(c) by {}
}

/// Acts that are another's but for loss recovery's begin as those do, within the same history.
proof fn lemma_begins_alike(a: Seq<Act>, f: Seq<Act>, n: int)
    requires
        strip(f) == strip(a),
        starts(a) && starts(f),
        0 < a.len() && (a[0] is Opened || a[0] is Refused),
        all_within(a, n),
    ensures
        all_within(f, n),
        0 < f.len() && (f[0] is Opened || f[0] is Refused),
{
    crate::gone_held::lemma_strip_first(a);
    lemma_strip_len(f);
    assert(f.len() > 0);
    crate::gone_held::lemma_strip_first(f);
    assert(blank(f[0]) == blank(a[0]));
    lemma_within_alike(a, f, n);
}

/// The whole acts of slot `c`'s connection at view `k`, beside the life's own.
#[verifier::spinoff_prover]
proof fn lemma_view_whole(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, j: int, f: Seq<Act>, a: Seq<Act>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        stays(run, c, k, k),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        f == whole_of(run, units, k)[j],
        a == led_of(run, units, k).0.ls[j].acts,
    ensures
        bare(f, a),
{
    hide(server_ok_run);
    hide(led_of);
    hide(whole_of);
    assert(0 <= j < led_of(run, units, k).0.ls.len()) by {
        lemma_who_back(h, cfg, run, units, k, k, c);
    }
    crate::woven::lemma_wholes_upto(h, cfg, run, units, 0, k);
    lemma_whole_at(led_of(run, units, k).0.ls, whole_of(run, units, k), j);
    assert(bare(f, a)) by {
        reveal(bare);
    }
}

/// A timer closed it at unit `i`, and its client had stayed: it had then been idle for three probe timeouts too, and nothing it did since
/// moves that end. So its connection lapsed.
#[verifier::spinoff_prover]
proof fn lemma_lapsed_in(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, k: int, c: ConnId, j: int, x: Addr)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        same_lives(ls, ms),
        ms == whole(run, units, ls),
        ticks_all(h, ls),
        0 <= j < ms.len(),
        life_timed(h, ls[j]),
        life_timed(h, ms[j]),
        crate::turn_lives::clock_next(run, units, k),
        leads(run, units, k, c, j),
        run[k].hist.len() < h.len(),
        h[run[k].hist.len() as int] is Clock,
        over_at(run, k, c),
        timed_at(run, units, i, k, c, j),
        stayed_till(h, ms[j], until_tick(ms[j], run[k].hist.len() as int)->0, run[k].hist.len() as int, x),
    ensures
        ({
            let n = run[k].hist.len() as int;
            lapsed(h.take(n), cfg, ms[j], until_tick(ms[j], n)->0)
        }),
{
    hide(server_ok_run);
    hide(lives_told);
    hide(run_ok);
    hide(led_of);
    hide(whole_of);
    hide(all_within);
    hide(still_act);
    hide(stayed_till);
    let n = run[k].hist.len() as int;
    let g = h.take(n);
    assert(server_ok_run(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    lemma_slot_ticks(h, cfg, run, units, ls, k, c);
    crate::uses_rest::lemma_acts_now(h, cfg, run, units, ls, ms, k, c, j);
    crate::uses_rest::lemma_stayed_here(h, cfg, run, units, ls, ms, k, j, x);
    crate::uses_rest::lemma_view_lives(h, cfg, run, units, ls, ms, k);
    let m = ms[j];
    let (f, b) = (whole_of(run, units, i)[j], whole_of(run, units, k)[j]);
    lemma_timed_acts(h, cfg, run, units, ls, i, k, c, j, f, b);
    assert(b[0] == m.acts[0]) by {
        assert(until_tick(m, n) == Some(b));
        reveal(stayed_till);
    }
    crate::gone_waited::lemma_waited_then(h, cfg, run, units, ls, ms, k, i, c, x);
    assert(waited_at(g, cfg, m, f, f.len() as int));
    assert forall|v: int| f.len() <= v < b.len() implies !live_act(#[trigger] b[v]) && !(b[v] is Tls) && b[v] != (Act::Dropped { to: x }) by {
        reveal(still_act);
        assert(still_act(b[v]));
        assert(stayed_till(h, m, b, n, x));
    }
    assert(b.take(b.len() as int) =~= b);
    crate::uses_held::lemma_at_home(h, cfg, m, b, n, x);
    assert(current_path(g, cfg, m, f) == x) by {
        assert(stayed_till(h, m, f, n, x)) by {
            assert forall|v: int| 0 <= v < f.len() implies #[trigger] f[v] == b[v] by {
                assert(b.take(f.len() as int)[v] == b[v]);
            }
        }
        assert(all_within(f, n));
        assert(f[0] == b[0]) by {
            assert(b.take(f.len() as int)[0] == b[0]);
        }
        crate::uses_held::lemma_at_home(h, cfg, m, f, n, x);
    }
    lemma_folds_then(h, g, cfg, m, f);
    lemma_folds_then(h, g, cfg, m, b);
    lemma_lapsed_on(g, cfg, m, f, b, x);
}

/// Waited for at `f`, lapsed at `b`: the acts since are none of an open connection's, and time goes on.
#[verifier::spinoff_prover]
proof fn lemma_lapsed_on(g: Seq<Ev>, cfg: SpecConfig, l: Life, f: Seq<Act>, b: Seq<Act>, x: Addr)
    requires
        0 < f.len() <= b.len() && b.take(f.len() as int) == f,
        waited_at(g, cfg, l, f, f.len() as int),
        forall|v: int| f.len() <= v < b.len() ==> !live_act(#[trigger] b[v]) && !(b[v] is Tls) && b[v] != (Act::Dropped { to: x }),
        current_path(g, cfg, l, f) == x && current_path(g, cfg, l, b) == x,
        time_of(g, f) <= time_of(g, b),
    ensures
        lapsed(g, cfg, l, b),
{
    let n = f.len() as int;
    assert(f.take(n) =~= f);
    crate::gone_moved::lemma_moved_still(g, cfg, l, b, n, b.len() as int, x);
    assert(b.take(b.len() as int) =~= b);
    assert(f.take(1) =~= b.take(1));
    crate::gone_waited::lemma_three(g, cfg, l, b, x);
    crate::gone_waited::lemma_three(g, cfg, l, f, x);
    assert(idle_at(g, cfg, l, b, false) == idle_end(g, cfg, l, f));
    assert(hs_complete(g, cfg, l, b) == hs_complete(g, cfg, l, f));
    reveal(lapsed);
}


/// `lemma_shut_why`'s part for them.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_timed_lapsed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, i: int, k: int, c: ConnId, j: int, x: Addr)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        same_lives(ls, ms),
        ms == whole(run, units, ls),
        ticks_all(h, ls),
        0 <= j < ms.len(),
        life_timed(h, ls[j]),
        life_timed(h, ms[j]),
        crate::turn_lives::clock_next(run, units, k),
        leads(run, units, k, c, j),
        run[k].hist.len() < h.len(),
        h[run[k].hist.len() as int] is Clock,
        !(run[k].slots[c].q.h3s.conn.v_phase_spec() is Open),
        0 <= i < k && stays(run, c, i, k) && times_out(run[i], units[i], run[i + 1], c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Open && !path_out(run[i], units[i], c),
        stayed_till(h, ms[j], until_tick(ms[j], run[k].hist.len() as int)->0, run[k].hist.len() as int, x),
    ensures
        ({
            let n = run[k].hist.len() as int;
            lapsed(h.take(n), cfg, ms[j], until_tick(ms[j], n)->0)
        }),
{
    hide(server_ok_run);
    hide(lives_told);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    assert(over_at(run, k, c)) by {
        reveal(over_at);
    }
    assert(timed_at(run, units, i, k, c, j)) by {
        reveal(timed_at);
        lemma_who_back(h, cfg, run, units, i, k, c);
    }
    lemma_lapsed_in(h, cfg, run, units, ls, ms, i, k, c, j, x);
}

} // verus!

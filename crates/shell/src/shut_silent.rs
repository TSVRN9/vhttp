//! A connection that is no longer open and shows no end (`shut_owes::end_shown`): why it is over, by the acts of its life until a clock read, those of
//! loss recovery among them or not. From the act that ended it on it took nothing in and read nothing (`lemma_over_still`). So it is `master::lapsed` if
//! its handshake had taken too long, and `master::ending` if what it received has to close it, the close sent or not; what is left is `unshown`.
#![allow(unused_imports)]
use crate::tabled_chain::{echo_at, echo_table};
use vstd::prelude::*;

use crate::blind::lemma_flip;
use crate::blind_gone::{lemma_blind_closed, lemma_rest_told, lemma_up};
use crate::gone_lift::lemma_strip_reset;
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
use crate::outs::lives_told;
use crate::woven::{whole, whole_of};
use quic::codes::INTERNAL_ERROR;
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

verus! {

/// The connection was idle longer than an endpoint advertised (RFC 9000 §10.1), three probe timeouts or not (`master::idle_at` asks those too).
pub open spec fn idle_up(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>) -> bool {
    let x = cfg.params@.max_idle_timeout;
    let y = their_tp(tls(h, cfg, l, b).1).max_idle_timeout;
    let m = if x == 0 { y } else if y == 0 || x < y { x } else { y };
    m > 0 && last_active(h, b) + m * 1000 <= time_of(h, b)
}

/// It has a reason to close that an RFC gives (`close_known`), and nothing that has to close it: it may go on.
pub open spec fn closes_free(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>) -> bool {
    !must_close(h, cfg, l, b) && exists|k: PacketKind, app: bool, c: u64| #[trigger] close_known(h, cfg, l, b, k, app, c)
}

/// From act `n` on it is over, idle longer than an endpoint advertised once it had done those before.
pub open spec fn idle_still(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int) -> bool {
    still(a, n) && idle_up(h, cfg, l, a.take(n))
}

/// From act `n` on it is over, for a close that no RFC demands, once it had done those before.
pub open spec fn free_still(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int) -> bool {
    still(a, n) && closes_free(h, cfg, l, a.take(n))
}

/// What the acts say of an end by themselves, but for the numbers and the IDs: a close of ours or of the client's, or a PATH_CHALLENGE of ours
/// that no answer came to.
pub open spec fn told_said(h: Seq<Ev>, a: Seq<Act>) -> bool {
    closed_by_us(h, a) is Some || last_close(frames_in(h, a)) is Some || asked_path(h, a)
}

/// Why a connection may be over at `h[at]`, its life having done `a`, though its acts neither end it (`master::ending`) nor let it lapse:
/// its last packet retired the IDs it had to send with and gave none that was new; a space has no packet number, or
/// its key no use, left; a challenge has no answer; or it went `still`, for a close that no RFC demands or, its client having moved, for the
/// idle timeout: one that stayed had been kept three probe timeouts (`lemma_timed_lapsed`), and so its connection `lapsed`.
/// Retiring IDs ends a connection only where it has two paths (`gone::retire_end`), so never one of a client that had stayed.
///
/// Of the packet counts only those that do not make it `master::spent` (which is `ending`): quic ends a connection once a number needs more
/// than four bytes (RFC 9000 §17.1), and `spent_count` says no more of 1-RTT than that 2^31 packets went, not that none of them was
/// acknowledged; nor of Initial and Handshake that their keys were still there. A client that stayed is not excused for them: there quic ran out of
/// numbers as `spent` says, or the connection was closing already (`gone_pn::lemma_count_why`).
#[verifier::opaque]
pub open spec fn unshown(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    ||| told_retire_again(a) && !(exists|x: Addr| #[trigger] stayed_till(h, l, a, at, x))
    ||| (exists|k: PacketKind| #[trigger] count_of(pkts(h, a), k) >= spent_count(k)) && !spent(h.take(at), cfg, l, a) && !(exists|x: Addr| #[trigger] stayed_till(
        h,
        l,
        a,
        at,
        x,
    ))
    ||| asked_path(h, a)
    ||| exists|n: int| #[trigger] free_still(h, cfg, l, a, n)
    ||| (exists|n: int| #[trigger] idle_still(h, cfg, l, a, n)) && !(exists|x: Addr| #[trigger] stayed_till(h, l, a, at, x))
}

/// The first `n` acts of `a` gave a reason to close, and what follows is still.
pub open spec fn over_still(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int) -> bool {
    &&& 0 < n && still(a, n) && time_of(h, a.take(n)) <= time_of(h, a)
    &&& exists|k: PacketKind, app: bool, c: u64| #[trigger] close_known(h, cfg, l, a.take(n), k, app, c)
}

/// The time of the first `n` acts of `a` was up, and what follows is still.
pub open spec fn timed_still(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int) -> bool {
    &&& 0 < n && still(a, n) && time_of(h, a.take(n)) <= time_of(h, a)
    &&& times_up(h, cfg, l, a.take(n))
}

/// Before view `k` a timer closed slot `c`'s open connection, its path not given up.
pub open spec fn timed_open(run: Seq<SpecServer>, units: Seq<Unit>, c: ConnId, k: int) -> bool {
    exists|m: int| 0 <= m < k && stays(run, c, m, k) && #[trigger] times_out(run[m], units[m], run[m + 1], c)
        && run[m].slots[c].q.h3s.conn.v_phase_spec() is Open && !path_out(run[m], units[m], c)
}

/// And, where only a full table of packets sent gave the reason, the acts `m` has of them have it full too.
pub open spec fn over_moves(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, n: int) -> bool {
    times_up(h, cfg, l, a.take(n)) || exists|k: PacketKind, app: bool, c: u64| #[trigger] close_known(h, cfg, l, a.take(n), k, app, c) && (
        !app && c == INTERNAL_ERROR && !read_ground(h, cfg, l, a.take(n)) ==> exists|wa: Seq<Act>| #[trigger] full_moves(h, cfg, m, wa, a.take(n)))
}

/// `wa`, a full table, begins the life `m` and is `x` but for loss recovery.
pub open spec fn full_moves(h: Seq<Ev>, cfg: SpecConfig, m: Life, wa: Seq<Act>, x: Seq<Act>) -> bool {
    echo_table(h, cfg, m, wa) && wa.is_prefix_of(m.acts) && strip(wa) == strip(x) && starts(wa)
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// `b` are the acts `a` and more, none a read of a stream.
#[verifier::opaque]
pub open spec fn readless(a: Seq<Act>, b: Seq<Act>) -> bool {
    a.is_prefix_of(b) && forall|i: int| a.len() <= i < b.len() ==> !((#[trigger] b[i]) is Read)
}

/// A unit on a connection that is over, or the timer that ends it, reads no stream.
#[verifier::spinoff_prover]
proof fn lemma_unit_readless(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        w.who.contains_key(c),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        !(new.slots[c].q.h3s.conn.v_phase_spec() is Open),
        u is Timer && new.slots[c].q.h3s.conn.v_phase_spec() is Closed || !(old.slots[c].q.h3s.conn.v_phase_spec() is Open) && new.slots[c].q.log
            == old.slots[c].q.log,
    ensures
        w.who[c] < acts_next(old, u, new, w).ls.len(),
        readless(w.ls[w.who[c]].acts, acts_next(old, u, new, w).ls[w.who[c]].acts),
{
    let j = w.who[c];
    let v = moved_next(old, u, new, w);
    let a = w.ls[j].acts;
    reveal(readless);
    assert(j < v.ls.len() && v.who.contains_key(c) && v.who[c] == j && readless(a, v.ls[j].acts) && forall|d: ConnId| #[trigger]
        v.who.contains_key(d) && v.who[d] == j ==> d == c) by {
        lemma_moved_readless(old, u, new, w, c);
    }
    reveal(acts_next);
    if !(u is Transmit || u is Observe) {
        assert(led(v, j));
        assert(leader(v, j) == c);
        let xs = said_acts(conn_in(old, c), new.slots[c].q, v.ls[j].acts, taken_up(old, u, new));
        assert(forall|i: int| 0 <= i < xs.len() ==> !(#[trigger] xs[i] is Read));
        let b = said_next(old, u, new, v).ls[j].acts;
        assert(b == v.ls[j].acts + xs);
        assert forall|i: int| a.len() <= i < b.len() implies !((#[trigger] b[i]) is Read) by {
            if i < v.ls[j].acts.len() {
                assert(b[i] == v.ls[j].acts[i]);
            } else {
                assert(b[i] == xs[i - v.ls[j].acts.len()]);
            }
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_dgram_readless(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        u is Datagram,
        w.who.contains_key(c),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        new.slots[c].q.log == old.slots[c].q.log,
    ensures
        ({
            let v = moved_next(old, u, new, w);
            &&& w.who[c] < v.ls.len() && v.who.contains_key(c) && v.who[c] == w.who[c]
            &&& readless(w.ls[w.who[c]].acts, v.ls[w.who[c]].acts)
            &&& forall|d: ConnId| #[trigger] v.who.contains_key(d) && v.who[d] == w.who[c] ==> d == c
        }),
{
    reveal(moved_next);
    reveal(readless);
    let j = w.who[c];
    match shell_route(old, u->Datagram_d, u->Datagram_from) {
        SpecRoute::NewInitial if new.slots != old.slots => {
            let e = new_slot(old, new);
            assert(new.slots.contains_key(e) && !old.slots.contains_key(e));
            assert(!w.who.dom().contains(new_slot(old, new)));
        },
        SpecRoute::Existing(d) if old.slots.contains_key(d) => {
            assert(w.who.dom().contains(d));
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_moved_readless(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        w.who.contains_key(c),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        u is Timer || new.slots[c].q.log == old.slots[c].q.log,
    ensures
        ({
            let v = moved_next(old, u, new, w);
            &&& w.who[c] < v.ls.len() && v.who.contains_key(c) && v.who[c] == w.who[c]
            &&& readless(w.ls[w.who[c]].acts, v.ls[w.who[c]].acts)
            &&& forall|d: ConnId| #[trigger] v.who.contains_key(d) && v.who[d] == w.who[c] ==> d == c
        }),
{
    reveal(moved_next);
    reveal(readless);
    let j = w.who[c];
    if u is Datagram {
        lemma_dgram_readless(old, u, new, w, c);
    } else if u is Pump {
        let d = pumped(old, u, new).0;
        crate::fed_once::lemma_pumped(old, u, new);
        assert(old.slots.dom().contains(d));
        assert(w.who.dom().contains(d));
    } else if let Unit::Transmit { slot, .. } = u {
        assert(old.slots.dom().contains(slot));
        assert(w.who.dom().contains(slot));
    } else if let Unit::Slot { c: d } = u {
        if !new.slots.contains_key(d) {
            assert(old.slots.dom().contains(d));
            assert(w.who.dom().contains(d));
        }
    }
}

/// One step of a connection that is over.
#[verifier::spinoff_prover]
proof fn lemma_readless_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c) && run[i + 1].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c),
        !(run[i].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        !(run[i + 1].slots[c].q.h3s.conn.v_phase_spec() is Open),
        ({
            let j = led_of(run, units, i).0.who[c];
            readless(led_of(run, units, i).0.ls[j].acts, led_of(run, units, i + 1).0.ls[j].acts)
        }),
{
    hide(server_ok_run);
    crate::over::lemma_unit_ended(h, cfg, run, units, i);
    reveal(crate::over::unit_ended);
    lemma_led_step(h, cfg, run, units, i);
    lemma_unit_readless(run[i], units[i], run[i + 1], led_of(run, units, i).0, c);
    lemma_went_on(h, cfg, run, units, i);
    reveal(went_on);
}

/// From a view where the connection is over, none is read.
pub(crate) proof fn lemma_readless_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m <= k <= units.len(),
        stays(run, c, m, k),
        !(run[m].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        !(run[k].slots[c].q.h3s.conn.v_phase_spec() is Open),
        ({
            let j = led_of(run, units, m).0.who[c];
            readless(led_of(run, units, m).0.ls[j].acts, led_of(run, units, k).0.ls[j].acts)
        }),
    decreases k - m,
{
    hide(server_ok_run);
    let j = led_of(run, units, m).0.who[c];
    let a = led_of(run, units, m).0.ls[j].acts;
    reveal(readless);
    if m == k {
        assert(a.take(a.len() as int) =~= a);
    } else {
        let i = k - 1;
        assert(stays(run, c, m, i));
        lemma_readless_upto(h, cfg, run, units, m, i, c);
        lemma_who_back(h, cfg, run, units, m, i, c);
        lemma_readless_step(h, cfg, run, units, i, c);
        let (b, d) = (led_of(run, units, i).0.ls[j].acts, led_of(run, units, k).0.ls[j].acts);
        assert(d.take(a.len() as int) =~= b.take(a.len() as int));
        assert forall|x: int| a.len() <= x < d.len() implies !((#[trigger] d[x]) is Read) by {
            if x < b.len() {
                assert(d[x] == b[x]);
            }
        }
    }
}

/// ... nor is anything taken in or sent, but closes.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_still_since(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= m <= k <= units.len(),
        stays(run, c, m, k),
        !(run[m].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        ({
            let j = led_of(run, units, m).0.who[c];
            let (a, b) = (led_of(run, units, m).0.ls[j].acts, led_of(run, units, k).0.ls[j].acts);
            a.is_prefix_of(b) && still(b, a.len() as int)
        }),
{
    hide(server_ok_run);
    let j = led_of(run, units, m).0.who[c];
    let (a, b) = (led_of(run, units, m).0.ls[j].acts, led_of(run, units, k).0.ls[j].acts);
    lemma_who_back(h, cfg, run, units, m, k, c);
    lemma_readless_upto(h, cfg, run, units, m, k, c);
    crate::over::lemma_over(h, cfg, run, units, ls, m, c, j);
    lemma_life_later(h, cfg, run, units, m, k, j);
    crate::received::lemma_lives_then(h, cfg, run, units, ls, k, j);
    let z = ls[j].acts;
    reveal(readless);
    assert forall|i: int| a.len() <= i < b.len() implies still_act(#[trigger] b[i]) by {
        assert(z.take(b.len() as int)[i] == z[i]);
        assert(b[i] == z[i]);
    }
}

/// The unit whose timer ended the connection, and all that follow.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_still_timer(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= m < k <= units.len(),
        stays(run, c, m, k),
        times_out(run[m], units[m], run[m + 1], c),
    ensures
        ({
            let j = led_of(run, units, m).0.who[c];
            let (a, b) = (led_of(run, units, m).0.ls[j].acts, led_of(run, units, k).0.ls[j].acts);
            a.is_prefix_of(b) && still(b, a.len() as int)
        }),
{
    hide(server_ok_run);
    let (w, w1) = (led_of(run, units, m).0, led_of(run, units, m + 1).0);
    let j = w.who[c];
    let (a, a1, b) = (w.ls[j].acts, w1.ls[j].acts, led_of(run, units, k).0.ls[j].acts);
    assert(stays(run, c, m, m + 1) && stays(run, c, m + 1, k));
    lemma_who_back(h, cfg, run, units, m, m + 1, c);
    lemma_still_since(h, cfg, run, units, ls, m + 1, k, c);
    lemma_timer_after(h, cfg, run, units, m, k, c);
    lemma_led_step(h, cfg, run, units, m);
    let r = led_of(run, units, m);
    lemma_unit_readless(run[m], units[m], run[m + 1], w, c);
    lemma_went_on(h, cfg, run, units, m);
    assert(a1 == acts_next(run[m], units[m], run[m + 1], w).ls[j].acts) by {
        reveal(went_on);
    }
    crate::calm::lemma_unit_deaf(run[m], units[m], run[m + 1], w);
    crate::h3_told::lemma_moved(run[m], units[m], run[m + 1], w);
    let v = moved_next(run[m], units[m], run[m + 1], w).ls[j];
    assert(crate::calm::deaf_on(w.ls[j], v));
    assert(crate::h3_told::said_on(v, acts_next(run[m], units[m], run[m + 1], w).ls[j]));
    lemma_still_joined(w.ls[j], v, acts_next(run[m], units[m], run[m + 1], w).ls[j], b);
}

/// The acts `v` more than `w`'s are deaf, those of `x` more than `v`'s HTTP/3's, none is a read, and `b` goes on still from there.
proof fn lemma_still_joined(w: Life, v: Life, x: Life, b: Seq<Act>)
    requires
        crate::calm::deaf_on(w, v),
        crate::h3_told::said_on(v, x),
        readless(w.acts, x.acts),
        x.acts.is_prefix_of(b),
        still(b, x.acts.len() as int),
        forall|i: int| w.acts.len() <= i < b.len() ==> !live_act(#[trigger] b[i]),
    ensures
        w.acts.is_prefix_of(b),
        still(b, w.acts.len() as int),
{
    let (a, a1) = (w.acts, x.acts);
    reveal(readless);
    assert(b.take(a1.len() as int) == a1);
    assert(a.is_prefix_of(b)) by {
        assert(b.take(a.len() as int) =~= a1.take(a.len() as int));
    }
    assert forall|i: int| a.len() <= i < b.len() implies still_act(#[trigger] b[i]) by {
        if i < a1.len() {
            assert(a1[i] == b[i]);
            assert(!live_act(b[i]));
            if i < v.acts.len() {
                assert(a1[i] == v.acts[i]);
            } else {
                assert(crate::h3_told::is_said(a1[i]));
            }
        }
    }
}

// =====================================================================================================================
// The time
// =====================================================================================================================

proof fn lemma_tick_low(h: Seq<Ev>, at: int)
    requires
        0 <= at,
    ensures
        0 <= tick_of(h, at) <= at,
    decreases at,
{
    if at > 0 && !(h[at] is Clock) {
        lemma_tick_low(h, at - 1);
    }
}

/// The clock reads of `a`, whose first act takes a datagram, are of `h`, in order and after it.
pub open spec fn ticks_in(h: Seq<Ev>, a: Seq<Act>) -> bool {
    &&& a.len() > 0 && (a[0] is Opened || a[0] is Refused)
    &&& 0 <= dgram_of(a[0])->0 < h.len() && h[dgram_of(a[0])->0] is Recv
    &&& forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Tick { at } ==> dgram_of(a[0])->0 < at < h.len() && h[at] is Clock)
    &&& forall|i: int, j: int|
        0 <= i < j < a.len() ==> ((#[trigger] a[i]) matches Act::Tick { at } ==> ((#[trigger] a[j]) matches Act::Tick { at: b } ==> at < b))
}

/// The time does not go back over the acts.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_time_up(h: Seq<Ev>, a: Seq<Act>, n: int)
    requires
        one_clock(h),
        ticks_in(h, a),
        0 < n <= a.len(),
    ensures
        time_of(h, a.take(n)) <= time_of(h, a),
    decreases a.len(),
{
    if n == a.len() {
        assert(a.take(n) =~= a);
    } else {
        let b = a.drop_last();
        assert(ticks_in(h, b)) by {
            assert(b[0] == a[0]);
            assert forall|i: int| 0 <= i < b.len() implies ((#[trigger] b[i]) matches Act::Tick { at } ==> dgram_of(b[0])->0 < at < h.len() && h[at] is Clock) by {
                assert(a[i] == b[i]);
            }
            assert forall|i: int, j: int| 0 <= i < j < b.len() implies ((#[trigger] b[i]) matches Act::Tick { at } ==> ((#[trigger] b[j]) matches Act::Tick {
                at: x,
            } ==> at < x)) by {
                assert(a[i] == b[i] && a[j] == b[j]);
            }
        }
        assert(b.take(n) =~= a.take(n));
        lemma_time_up(h, b, n);
        if let Act::Tick { at } = a[a.len() - 1] {
            crate::gens::lemma_time_is(h, b);
            crate::came::lemma_tick_last(b);
            if let Some(t) = last_tick(b) {
                let i = choose|i: int| 0 <= i < b.len() && #[trigger] b[i] == (Act::Tick { at: t }) && forall|m: int| i < m < b.len() ==> !(
                #[trigger] b[m] is Tick);
                assert(a[i] == b[i]);
                assert(t < at);
                crate::gens::lemma_clock_rises(h, t, at);
            } else {
                let p = dgram_of(a[0])->0;
                assert(clock_ok(h, p));
                lemma_tick_low(h, p);
                crate::gens::lemma_clock_rises(h, tick_of(h, p), at);
            }
        }
    }
}

// =====================================================================================================================
// Why it is over, at a view
// =====================================================================================================================

/// The acts begin with the datagram that the connection was opened or refused by. Opaque: the two cases are dear where many facts are in sight.
#[verifier::opaque]
pub(crate) open spec fn begun(a: Seq<Act>) -> bool {
    0 < a.len() && (a[0] is Opened || a[0] is Refused)
}

/// What a view has of the acts of slot `c`'s life.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_acts_in(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        ({
            let a = led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts;
            &&& ticks_in(h, a) && all_within(a, run[k].hist.len() as int)
            &&& begun(a)
        }),
{
    hide(server_ok_run);
    let (s, w) = (run[k], led_of(run, units, k).0);
    let j = w.who[c];
    let l = w.ls[j];
    let a = l.acts;
    lemma_led_heard(h, cfg, run, units, k);
    crate::taken::lemma_prefix(h, cfg, run, units, k);
    assert(life_told(s.hist, s.cfg, l)) by {
        reveal(heard_ok);
    }
    reveal(crate::came::all_came);
    assert(ticks_ok(s.hist, l) && owns(s.hist, w.owner, l, j));
    assert forall|i: int| 0 <= i < a.len() implies within(#[trigger] a[i], s.hist.len() as int) by {
        assert(crate::came::came(s.hist, s.cfg, l, a.take(i), a[i]));
        match a[i] {
            Act::Opened { at, .. } | Act::Refused { at, .. } | Act::Reset { at } | Act::Sent { at, .. } => {
                assert(takes(a[i], at));
            },
            _ => {},
        }
    }
    assert(crate::came::came(s.hist, s.cfg, l, a.take(0), a[0]));
    assert forall|x: int| 0 <= x < s.hist.len() implies h[x] == s.hist[x] by {}
    assert(begun(a)) by {
        reveal(begun);
    }
}

/// `lemma_over_still`'s conclusion, as the lemmas under it hand it up (opaque for the rlimit).
#[verifier::opaque]
spec fn why_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId) -> bool {
    let w = led_of(run, units, k).0;
    let (l, a) = (ls[w.who[c]], w.ls[w.who[c]].acts);
    told_why(h, a) || was_reset(a) || exists|n: int| #[trigger] over_still(h, cfg, l, a, n) && over_moves(h, cfg, l, whole(run, units, ls)[w.who[c]], a, n)
}

/// An end that the life waited for is `why_at`.
proof fn lemma_why_still(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        ({
            let w = led_of(run, units, k).0;
            exists|n: int| #[trigger] over_still(h, cfg, ls[w.who[c]], w.ls[w.who[c]].acts, n)
                && over_moves(h, cfg, ls[w.who[c]], whole(run, units, ls)[w.who[c]], w.ls[w.who[c]].acts, n)
        }),
    ensures
        why_at(h, cfg, run, units, ls, k, c),
{
    hide(over_still);
    hide(over_moves);
    hide(told_why);
    hide(was_reset);
    let w = led_of(run, units, k).0;
    let (l, a) = (ls[w.who[c]], w.ls[w.who[c]].acts);
    let m = whole(run, units, ls)[w.who[c]];
    let n = choose|n: int| #[trigger] over_still(h, cfg, l, a, n) && over_moves(h, cfg, l, m, a, n);
    assert(over_still(h, cfg, l, a, n) && over_moves(h, cfg, l, m, a, n));
    reveal(why_at);
}

/// What the logs said of it is `why_at`.
proof fn lemma_why_logs(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        ({
            let w = led_of(run, units, k).0;
            told_logs(h, w.ls[w.who[c]].acts)
        }),
    ensures
        why_at(h, cfg, run, units, ls, k, c),
{
    hide(told_why);
    hide(told_logs);
    hide(was_reset);
    hide(over_still);
    hide(over_moves);
    let w = led_of(run, units, k).0;
    let a = w.ls[w.who[c]].acts;
    assert(told_why(h, a)) by {
        reveal(told_why);
    }
    reveal(why_at);
}

/// `why_at` in the open.
proof fn lemma_why_open(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        why_at(h, cfg, run, units, ls, k, c),
    ensures
        ({
            let w = led_of(run, units, k).0;
            let (l, a) = (ls[w.who[c]], w.ls[w.who[c]].acts);
            told_why(h, a) || was_reset(a) || exists|n: int| #[trigger] over_still(h, cfg, l, a, n) && over_moves(h, cfg, l, whole(run, units, ls)[w.who[c]], a, n)
        }),
{
    hide(told_why);
    hide(was_reset);
    hide(over_still);
    hide(over_moves);
    reveal(why_at);
}

/// One closed by its timer, in step `m`.
#[verifier::spinoff_prover]
proof fn lemma_timed_since(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= m < k <= units.len(),
        stays(run, c, m, k),
        times_out(run[m], units[m], run[m + 1], c),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        why_at(h, cfg, run, units, ls, k, c),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    let (l, a) = (ls[w.who[c]], w.ls[w.who[c]].acts);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    lemma_who_back(h, cfg, run, units, m, k, c);
    let p = run[m].slots[c].q.h3s.conn.v_phase_spec();
    lemma_state(h, cfg, run, units, ls, m, c);
    if p is Closing {
        lemma_closing_why(h, cfg, run, units, ls, m, k, c);
    } else if !(p is Open) {
        lemma_timer_after(h, cfg, run, units, m, k, c);
        lemma_drain_told(h, cfg, run, units, ls, m, k, c, a);
        if !peer_end(run[m].slots[c].q.h3s.conn) {
            lemma_drained_on(h, cfg, run, units, m, k, c);
        }
        assert(why_at(h, cfg, run, units, ls, k, c)) by {
            reveal(why_at);
        }
    } else if path_out(run[m], units[m], c) {
        lemma_asked_told(h, cfg, run, units, ls, m, k, c);
        assert(why_at(h, cfg, run, units, ls, k, c)) by {
            reveal(why_at);
        }
    } else {
        lemma_timed_open(h, cfg, run, units, ls, m, k, c);
        assert(why_at(h, cfg, run, units, ls, k, c)) by {
            reveal(why_at);
        }
    }
}

/// ... that was open until then, its path not given up.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_timed_open(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= m < k <= units.len(),
        stays(run, c, m, k),
        times_out(run[m], units[m], run[m + 1], c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        !path_out(run[m], units[m], c),
    ensures
        ({
            let w = led_of(run, units, k).0;
            exists|n: int| #[trigger] over_still(h, cfg, ls[w.who[c]], w.ls[w.who[c]].acts, n)
                && over_moves(h, cfg, ls[w.who[c]], whole(run, units, ls)[w.who[c]], w.ls[w.who[c]].acts, n)
        }),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    lemma_who_back(h, cfg, run, units, m, k, c);
    let j = led_of(run, units, k).0.who[c];
    assert(stays(run, c, m, m + 1));
    assert(timed_slot(run, units, m, m + 1, c));
    lemma_timer_view(h, cfg, run, units, ls, m, c);
    lemma_still_timer(h, cfg, run, units, ls, m, k, c);
    lemma_acts_in(h, cfg, run, units, m, c);
    lemma_acts_in(h, cfg, run, units, k, c);
    let (a, b) = (led_of(run, units, k).0.ls[j].acts, led_of(run, units, m).0.ls[j].acts);
    assert(a.take(b.len() as int) == b);
    lemma_time_up(h, a, b.len() as int);
    assert(over_still(h, cfg, ls[j], a, b.len() as int));
    assert(over_moves(h, cfg, ls[j], whole(run, units, ls)[j], a, b.len() as int));
}

/// Why slot `c`'s connection is no longer open at view `k`, and that nothing it does since is an open connection's.
#[verifier::spinoff_prover]
pub proof fn lemma_over_still(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        !(run[k].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        ({
            let w = led_of(run, units, k).0;
            let (l, a) = (ls[w.who[c]], w.ls[w.who[c]].acts);
            told_why(h, a) || was_reset(a) || exists|n: int| #[trigger] over_still(h, cfg, l, a, n) && over_moves(h, cfg, l, whole(run, units, ls)[w.who[c]], a, n)
        }),
{
    lemma_over_why(h, cfg, run, units, ls, k, c);
    lemma_why_open(h, cfg, run, units, ls, k, c);
}

/// One closing now, with no close sent.
#[verifier::spinoff_prover]
proof fn lemma_closing_here(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        !closed_sent(run[k].slots[c].q.h3s.conn),
    ensures
        why_at(h, cfg, run, units, ls, k, c),
{
    hide(server_ok_run);
    let v = run[k].slots[c].q.h3s.conn;
    let w = led_of(run, units, k).0;
    let (l, a) = (ls[w.who[c]], w.ls[w.who[c]].acts);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    lemma_state(h, cfg, run, units, ls, k, c);
    lemma_acts_in(h, cfg, run, units, k, c);
    lemma_closing_end(h, cfg, run, units, ls, k, c);
    assert(a.take(a.len() as int) =~= a);
    assert(lives_told(h, cfg, ls)) by {
        reveal(run_told);
    }
    lemma_moves_from(h, cfg, run, units, ls, k, c, a, a.len() as int);
    assert(over_still(h, cfg, l, a, a.len() as int));
    lemma_why_still(h, cfg, run, units, ls, k, c);
}

/// `lemma_over_still` by cases (split for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_over_why(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        !(run[k].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        why_at(h, cfg, run, units, ls, k, c),
{
    hide(server_ok_run);
    let v = run[k].slots[c].q.h3s.conn;
    let w = led_of(run, units, k).0;
    let (l, a) = (ls[w.who[c]], w.ls[w.who[c]].acts);
    let x = since(run, units, k, c);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    lemma_state(h, cfg, run, units, ls, k, c);
    lemma_acts_in(h, cfg, run, units, k, c);
    if v.v_phase_spec() is Closing && !crate::gone::closed_sent(v) {
        lemma_closing_here(h, cfg, run, units, ls, k, c);
    } else if closed_sent(v) || peer_end(v) || retire_end(v) || quic::api_spec::numbered::spent_all(v.out_log) {
        lemma_logs_told(h, cfg, run, units, k, c);
        lemma_why_logs(h, cfg, run, units, ls, k, c);
    } else if v.v_phase_spec() is Draining {
        lemma_drained_on(h, cfg, run, units, k, k, c);
        assert(why_at(h, cfg, run, units, ls, k, c)) by {
            reveal(why_at);
        }
    } else if x.held {
        let m = choose|m: int| 0 <= m < k && stays(run, c, m, k) && #[trigger] holds_back(run[m], units[m], c);
        lemma_who_back(h, cfg, run, units, m, k, c);
        lemma_closing_since(h, cfg, run, units, ls, m, k, c);
        lemma_why_still(h, cfg, run, units, ls, k, c);
    } else if x.timed {
        let m = choose|m: int| 0 <= m < k && stays(run, c, m, k) && #[trigger] times_out(run[m], units[m], run[m + 1], c);
        lemma_who_back(h, cfg, run, units, m, k, c);
        lemma_timed_since(h, cfg, run, units, ls, m, k, c);
    } else if quic::api_spec::numbered::spent_all(v.out_log) {
        lemma_numbers_spent(h, cfg, run, units, ls, k, c);
    } else {
        // Closed, and nothing in its logs says why: an earlier view does
        lemma_clock_short(h, cfg, run, units, ls, k);
        lemma_by_why(h, cfg, run, units, ls, k, c);
    }
}

/// One that sent as many packets as there are numbers for.
#[verifier::spinoff_prover]
proof fn lemma_numbers_spent(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        !retire_end(run[k].slots[c].q.h3s.conn),
        !since(run, units, k, c).timed,
        quic::api_spec::numbered::spent_all(run[k].slots[c].q.h3s.conn.out_log),
    ensures
        ({
            let w = led_of(run, units, k).0;
            let (l, a) = (ls[w.who[c]], w.ls[w.who[c]].acts);
            told_said(h, a) || was_reset(a) || told_retire_again(a) && !crate::gone_pn::unretired(run, c, k)
                || (exists|n: int| #[trigger] over_still(h, cfg, l, a, n)) || spent(h, cfg, l, a) || crate::gone_pn::numbers_out(h, a)
                && !crate::gone_pn::unretired(run, c, k) || timed_open(run, units, c, k)
        }),
{
    let q = run[k].slots[c].q.h3s.conn;
    let w = led_of(run, units, k).0;
    let (l, a) = (ls[w.who[c]], w.ls[w.who[c]].acts);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    if crate::gone_pn::unretired(run, c, k) {
        lemma_by_why(h, cfg, run, units, ls, k, c);
    } else {
        let s = run[k];
        crate::taken::lemma_prefix(h, cfg, run, units, k);
        crate::client_reset::lemma_view_told(h, cfg, run, units, k, c);
        lemma_logs_as(h, s, w.ls[w.who[c]], s.slots[c].q);
        lemma_unfold_v_out_log(q);
        assert(crate::outs::sents(a) == q.out_log.map_values(|d: quic::datagram::SpecOutDatagram| d.packets)) by {
            reveal(logs_as);
        }
        crate::gone_told::lemma_spent_acts(h, a, q.out_log);
    }
}

/// One that was closing at view `m`.
#[verifier::spinoff_prover]
proof fn lemma_closing_since(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= m <= k <= units.len(),
        stays(run, c, m, k),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Closing,
    ensures
        ({
            let w = led_of(run, units, k).0;
            exists|n: int| #[trigger] over_still(h, cfg, ls[w.who[c]], w.ls[w.who[c]].acts, n)
        }),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    lemma_who_back(h, cfg, run, units, m, k, c);
    lemma_closing_end(h, cfg, run, units, ls, m, c);
    lemma_still_since(h, cfg, run, units, ls, m, k, c);
    lemma_acts_in(h, cfg, run, units, m, c);
    lemma_acts_in(h, cfg, run, units, k, c);
    let j = led_of(run, units, m).0.who[c];
    let (a, b) = (led_of(run, units, k).0.ls[j].acts, led_of(run, units, m).0.ls[j].acts);
    assert(a.take(b.len() as int) == b);
    lemma_time_up(h, a, b.len() as int);
    assert(over_still(h, cfg, ls[j], a, b.len() as int));
}

/// Each life of a run came as `all_came` says.
proof fn lemma_told_came(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int)
    requires
        lives_told(h, cfg, ls),
        0 <= j < ls.len(),
    ensures
        crate::came::all_came(h, cfg, ls[j]),
{
    assert(crate::wrote::said_all(ls[j]));
}

/// The packets of each connection of a view of a server's run are as `rest_ok` says.
proof fn lemma_view_rested(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < run.len(),
        run[k].slots.contains_key(c),
    ensures
        quictls::api_spec::qs_rest::rest_ok(run[k].slots[c].q),
{
    assert(keys_ok(run)) by {
        reveal(server_ok_run);
    }
    crate::phases::lemma_rested_at(run, k);
    assert(crate::phases::kp_rested(run[k].slots[c].q));
}

/// One left with nothing to send with, `l` being the life `m` so far: the frame that did it gave nothing new, unless a reason that needs no
/// second path stands.
#[verifier::spinoff_prover]
proof fn lemma_again_here(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, l: Life, m: Life, q: SpecQuicServer, at: int)
    requires
        here_ok(h, cfg, s, l, m, q),
        retire_end(q.h3s.conn),
        0 <= at <= h.len(),
    ensures
        again_or_kept(h, l.acts, at),
{
    reveal(again_or_kept);
    reveal(here_ok);
    lemma_logs_as(h, s, l, q);
    assert(took(h, l.acts, q.h3s.conn.rx_log)) by {
        reveal(logs_as);
    }
    let z = lemma_last_took(h, l.acts, q.h3s.conn.rx_log);
    assert(told_by(h, cfg.chains, l, q.log)) by {
        reveal(crate::client_reset::life_like);
    }
    crate::rested::lemma_first_scid(h, cfg, m, l, q);
    lemma_logs_gone(h, l.acts, at, q.h3s.conn);
}

/// What a view says of one of its connections, `q`, and of the connection's life: `l` so far, `m` in the end.
#[verifier::opaque]
spec fn here_ok(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, l: Life, m: Life, q: SpecQuicServer) -> bool {
    &&& crate::client_reset::life_like(h, s, l, q)
    &&& crate::came::all_came(h, cfg, m)
    &&& crate::master::life_grows(l, m)
    &&& quictls::api_spec::qs_rest::rest_ok(q)
    &&& s.cfg == cfg
}

/// The life was told that its IDs are spent by a frame that repeats, or its connection is kept for another reason.
#[verifier::opaque]
spec fn again_or_kept(h: Seq<Ev>, a: Seq<Act>, at: int) -> bool {
    told_retire_again(a) || told_said(h, a)
}

/// What the run says of a view's connection and its life, for `lemma_again_here`.
#[verifier::spinoff_prover]
proof fn lemma_view_facts(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_told(h, cfg, ls),
        lives_are(run, units, ls),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        ({
            let w = led_of(run, units, k).0;
            let j = w.who[c];
            &&& here_ok(h, cfg, run[k], w.ls[j], ls[j], run[k].slots[c].q)
            &&& run[k].hist.len() <= h.len()
        }),
{
    hide(server_ok_run);
    hide(lives_told);
    hide(run_ok);
    reveal(here_ok);
    lemma_run_len(h, cfg, run, units);
    let j = led_of(run, units, k).0.who[c];
    crate::taken::lemma_prefix(h, cfg, run, units, k);
    crate::client_reset::lemma_view_told(h, cfg, run, units, k, c);
    crate::compose::lemma_run_cfg(h, cfg, run, units, k);
    lemma_view_rested(h, cfg, run, units, k, c);
    lemma_who_in(h, cfg, run, units, k, c);
    crate::stand::lemma_grown(h, cfg, run, units, ls, k, j);
    lemma_told_came(h, cfg, ls, j);
}

proof fn lemma_run_len(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        run_ok(h, cfg, run, units),
    ensures
        run.len() == units.len() + 1,
{
}

proof fn lemma_who_in(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
    ensures
        0 <= led_of(run, units, k).0.who[c] < led_of(run, units, k).0.ls.len(),
{
    hide(server_ok_run);
    lemma_led_heard(h, cfg, run, units, k);
}

/// One left with nothing to send with: the frame that did it gave nothing new, unless a reason that needs no second path stands.
#[verifier::spinoff_prover]
proof fn lemma_logs_again(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_told(h, cfg, ls),
        lives_are(run, units, ls),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        retire_end(run[k].slots[c].q.h3s.conn),
    ensures
        why_at(h, cfg, run, units, ls, k, c),
{
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    lemma_stays_cut(run, c, m, k);
    lemma_who_back(h, cfg, run, units, m + 1, k, c);
    crate::drained::lemma_unit_has(h, cfg, run, units, m);
    assert(run[m].hist.is_prefix_of(run[m + 1].hist)) by {
        reveal(run_ok);
        assert(run_ok(h, cfg, run, units));
        assert(run[m + 1].hist.take(run[m].hist.len() as int) == run[m].hist);
    }
    crate::drain_told::lemma_unit_as(run[m], units[m], run[m + 1], c);
    if times_out(run[m], units[m], run[m + 1], c) {
        lemma_who_back(h, cfg, run, units, m, k, c);
        lemma_timed_since(h, cfg, run, units, ls, m, k, c);
    } else {
        lemma_logs_told(h, cfg, run, units, m + 1, c);
        lemma_told_on(h, cfg, run, units, ls, m + 1, k, c);
        assert(why_at(h, cfg, run, units, ls, k, c)) by {
            reveal(why_at);
        }
    }
}

/// One closed by the client, reset, closed with a close sent, or left with nothing to send with.
proof fn lemma_logs_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= m <= k <= units.len(),
        stays(run, c, m, k),
        led_of(run, units, k).0.who.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Closing,
    ensures
        why_at(h, cfg, run, units, ls, k, c),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    lemma_who_back(h, cfg, run, units, m, k, c);
    if !closed_sent(run[m].slots[c].q.h3s.conn) {
        lemma_state(h, cfg, run, units, ls, m, c);
        lemma_closing_since(h, cfg, run, units, ls, m, k, c);
        lemma_why_still(h, cfg, run, units, ls, k, c);
    } else {
        lemma_logs_told(h, cfg, run, units, m, c);
        lemma_told_on(h, cfg, run, units, ls, m, k, c);
        lemma_why_logs(h, cfg, run, units, ls, k, c);
    }
}

/// What `again_or_kept` found at a view, the life says from then on.
#[verifier::spinoff_prover]
proof fn lemma_again_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= m <= k <= units.len(),
        stays(run, c, m, k),
        !(run[m].slots[c].q.h3s.conn.v_phase_spec() is Open),
        led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, m).0.who.contains_key(c),
        again_or_kept(h, led_of(run, units, m).0.ls[led_of(run, units, m).0.who[c]].acts, run[m].hist.len() as int),
    ensures
        why_at(h, cfg, run, units, ls, k, c),
{
    hide(server_ok_run);
    lemma_who_back(h, cfg, run, units, m, k, c);
    lemma_still_since(h, cfg, run, units, ls, m, k, c);
    let j = led_of(run, units, m).0.who[c];
    let (a, b) = (led_of(run, units, m).0.ls[j].acts, led_of(run, units, k).0.ls[j].acts);
    reveal(again_or_kept);
    lemma_said_on(h, a, b);
}

/// Acts that take nothing in and send only closes keep what was said of an end.
#[verifier::spinoff_prover]
proof fn lemma_said_on(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
        still(b, a.len() as int),
        told_retire_again(a) || told_said(h, a),
    ensures
        told_retire_again(b) || told_said(h, b),
{
    assert(!works_on(b, a.len() as int)) by {
        assert forall|i: int| a.len() <= i < b.len() implies !#[trigger] live_act(b[i]) by {
            assert(still_act(b[i]));
        }
    }
    lemma_in_quiet(h, a, b);
    crate::gone_pn::lemma_kept_on(h, a, b);
    if asked_path(h, a) {
        crate::gone_told::lemma_asked_later(h, a, b);
    }
    if told_retire_again(a) {
        let (n, j) = choose|n: int, j: int| #[trigger] repeats_at(a, n, j) && forall|m: int| n < m < a.len() ==> !((#[trigger] a[m]) is Opened);
        assert(b[n] == a[n]);
        assert(b[0] == a[0]);
        let f = a[n]->Opened_p.frames[j];
        let (seq, cid, r) = (f->NewConnectionId_seq, f->NewConnectionId_cid, f->NewConnectionId_retire_prior_to);
        assert(none_asked(b, n, j, r)) by {
            assert forall|m: int, i: int| 0 <= m && (m < n || m == n && i < j) implies !#[trigger] asked_below(b, m, i, r) by {
                assert(b[m] == a[m]);
                assert(!asked_below(a, m, i, r));
            }
        }
        if !(seq == 0 || cid == first_scid(a)) {
            let (m, i) = choose|m: int, i: int| #[trigger] given_at(a, m, i, seq, cid) && 0 <= m && (m < n || m == n && i < j);
            assert(b[m] == a[m]);
            assert(given_at(b, m, i, seq, cid));
        }
        assert(repeats_at(b, n, j));
        assert forall|m: int| n < m < b.len() implies !((#[trigger] b[m]) is Opened) by {
            if m < a.len() {
                assert(b[m] == a[m]);
            } else {
                assert(still_act(b[m]));
            }
        }
    }
}

/// One that drains at view `m` without the client's CONNECTION_CLOSE was reset by it (`drain_told`), and its life says so from then on.
#[verifier::spinoff_prover]
proof fn lemma_drained_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= m <= k <= units.len(),
        stays(run, c, m, k),
        led_of(run, units, k).0.who.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Draining,
        !peer_end(run[m].slots[c].q.h3s.conn),
    ensures
        was_reset(led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts),
{
    hide(server_ok_run);
    lemma_who_back(h, cfg, run, units, m, k, c);
    let y = run[m].slots[c].q.h3s.conn;
    if m < k && !crate::sent_shut::no_more(run[m].slots[c].q) && times_out(run[m], units[m], run[m + 1], c) {
        lemma_timed_since(h, cfg, run, units, ls, m, k, c);
    } else if m < k && y.v_phase_spec() is Closing {
        lemma_closing_why(h, cfg, run, units, ls, m, k, c);
    } else if crate::shut_why::drained_unsaid(run[m].hist, y) {
        lemma_drained_on(h, cfg, run, units, m, k, c);
        assert(why_at(h, cfg, run, units, ls, k, c)) by {
            reveal(why_at);
        }
    } else if retire_end(y) && !(y.v_phase_spec() is Open) {
        lemma_logs_told(h, cfg, run, units, m, c);
        lemma_told_on(h, cfg, run, units, ls, m, k, c);
        assert(why_at(h, cfg, run, units, ls, k, c)) by {
            reveal(why_at);
        }
    } else {
        lemma_by_unit(h, cfg, run, units, ls, m, k, c);
    }
    let j = w.who[c];
    let (a0, a) = (w.ls[j].acts, led_of(run, units, k).0.ls[j].acts);
    lemma_life_later(h, cfg, run, units, m, k, j);
    let i = choose|i: int| 0 <= i < a0.len() && (#[trigger] a0[i]) is Reset;
    assert(a[i] == a0[i]);
}

/// A connection that is no longer open: why, by the view that ended it (`shut_why::lemma_gone_why`).
#[verifier::spinoff_prover]
proof fn lemma_by_why(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        !retire_end(run[k].slots[c].q.h3s.conn),
    ensures
        why_at(h, cfg, run, units, ls, k, c),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    let a = w.ls[w.who[c]].acts;
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    let v = run[k].slots[c].q.h3s.conn;
    crate::shut_why::lemma_gone_why(h, cfg, run, units, k, c);
    reveal(crate::shut_why::gone_for);
    if peer_end(v) || closed_sent(v) {
        lemma_logs_told(h, cfg, run, units, k, c);
        assert(why_at(h, cfg, run, units, ls, k, c)) by {
            reveal(why_at);
        }
        return;
    }
    if was_reset(a) {
        assert(why_at(h, cfg, run, units, ls, k, c)) by {
            reveal(why_at);
        }
        return;
    }
    let m = choose|m: int| 0 <= m <= k && #[trigger] crate::shut_why::went_at(run, units, m, k, c);
    reveal(crate::shut_why::went_at);
    lemma_who_back(h, cfg, run, units, m, k, c);
    let y = run[m].slots[c].q.h3s.conn;
    if m < k && !crate::sent_shut::no_more(run[m].slots[c].q) && times_out(run[m], units[m], run[m + 1], c) {
        lemma_timed_since(h, cfg, run, units, ls, m, k, c);
    } else if m < k && y.v_phase_spec() is Closing {
        lemma_closing_since(h, cfg, run, units, ls, m, k, c);
    } else if crate::shut_why::drained_unsaid(run[m].hist, y) {
        lemma_drained_on(h, cfg, run, units, m, k, c);
    } else if retire_end(y) && !(y.v_phase_spec() is Open) {
        lemma_by_retired(h, cfg, run, units, ls, m, k, c);
    } else {
        // open at `m`, Closed after its unit, no close sent
        lemma_by_unit(h, cfg, run, units, ls, m, k, c);
    }
}

/// ... the view `m` having had us retire IDs.
#[verifier::spinoff_prover]
proof fn lemma_by_retired(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: int, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        0 <= m <= k <= units.len(),
        stays(run, c, m, k),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Closing,
        run[m].slots[c].q.h3s.conn.v_closes() == 0,
    ensures
        ({
            let w = led_of(run, units, k).0;
            exists|n: int| #[trigger] over_still(h, cfg, ls[w.who[c]], w.ls[w.who[c]].acts, n)
                && over_moves(h, cfg, ls[w.who[c]], whole(run, units, ls)[w.who[c]], w.ls[w.who[c]].acts, n)
        }),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls) && lives_told(h, cfg, ls)) by {
        reveal(run_told);
    }
    lemma_who_back(h, cfg, run, units, m, k, c);
    lemma_closing_end(h, cfg, run, units, ls, m, c);
    lemma_still_since(h, cfg, run, units, ls, m, k, c);
    lemma_acts_in(h, cfg, run, units, m, c);
    lemma_acts_in(h, cfg, run, units, k, c);
    let j = led_of(run, units, m).0.who[c];
    let (a, b) = (led_of(run, units, k).0.ls[j].acts, led_of(run, units, m).0.ls[j].acts);
    assert(a.take(b.len() as int) == b);
    lemma_time_up(h, a, b.len() as int);
    assert(lives_told(h, cfg, ls)) by {
        reveal(run_told);
    }
    lemma_moves_from(h, cfg, run, units, ls, m, c, a, b.len() as int);
    assert(over_still(h, cfg, ls[j], a, b.len() as int));
}

/// The close a connection closing at view `k` had then, over what its life has done since.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_moves_from(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, a: Seq<Act>, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        a.take(n) == led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts,
        ({
            let w = led_of(run, units, k).0;
            let j = w.who[c];
            exists|s: PacketKind, app: bool, x: u64| #[trigger] close_moves(h, cfg, ls[j], w.ls[j].acts, whole(run, units, ls)[j], whole_of(run, units, k)[j],
                s, app, x)
        }),
    ensures
        ({
            let j = led_of(run, units, k).0.who[c];
            &&& over_moves(h, cfg, ls[j], whole(run, units, ls)[j], a, n)
            &&& crate::moved_over::reason_moves(h, cfg, ls[j], whole(run, units, ls)[j], a.take(n))
        }),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    let j = w.who[c];
    let (l, m, b, wa) = (ls[j], whole(run, units, ls)[j], w.ls[j].acts, whole_of(run, units, k)[j]);
    crate::tabled::lemma_life_here(h, cfg, run, units, ls, k, c);
    let (s, app, x) = choose|s: PacketKind, app: bool, x: u64| #[trigger] close_moves(h, cfg, l, b, m, wa, s, app, x);
    assert(close_known(h, cfg, l, a.take(n), s, app, x));
    if !app && x == INTERNAL_ERROR && !read_ground(h, cfg, l, a.take(n)) {
        assert(full_moves(h, cfg, m, wa, a.take(n)));
    }
}

/// One closed by the client, reset, closed with a close sent, or left with nothing to send with.
proof fn lemma_logs_told(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        0 <= m < k <= units.len(),
        stays(run, c, m, k),
        led_of(run, units, k).0.who.contains_key(c),
        run[m].slots[c].q.h3s.conn.v_phase_spec() is Open,
        run[m + 1].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        !closed_sent(run[m + 1].slots[c].q.h3s.conn),
    ensures
        ({
            let w = led_of(run, units, k).0;
            let (l, a) = (ls[w.who[c]], w.ls[w.who[c]].acts);
            told_said(h, a) || was_reset(a) || told_retire_again(a) && !crate::gone_pn::unretired(run, c, k)
                || (exists|n: int| #[trigger] over_still(h, cfg, l, a, n)) || spent(h, cfg, l, a) || timed_open(run, units, c, k)
        }),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    if times_out(run[m], units[m], run[m + 1], c) {
        lemma_timed_since(h, cfg, run, units, ls, m, k, c);
        return;
    }
    assert(stays(run, c, m, m + 1)) by {
        assert forall|x: int| m <= x <= m + 1 implies (#[trigger] run[x]).slots.contains_key(c) by {}
    }
    assert(stays(run, c, m + 1, k)) by {
        assert forall|x: int| m + 1 <= x <= k implies (#[trigger] run[x]).slots.contains_key(c) by {}
    }
    if retire_end(run[m + 1].slots[c].q.h3s.conn) {
        lemma_by_retired(h, cfg, run, units, ls, m + 1, k, c);
        return;
    }
    crate::gone_pn::lemma_dry_open(h, cfg, run, units, ls, m, c);
    lemma_who_back(h, cfg, run, units, m + 1, k, c);
    lemma_still_since(h, cfg, run, units, ls, m + 1, k, c);
    let j = led_of(run, units, m + 1).0.who[c];
    let (a, b) = (led_of(run, units, m + 1).0.ls[j].acts, led_of(run, units, k).0.ls[j].acts);
    assert(!works_on(b, a.len() as int)) by {
        assert forall|i: int| a.len() <= i < b.len() implies !#[trigger] live_act(b[i]) by {
            assert(still_act(b[i]));
        }
    }
    assert forall|i: int| a.len() <= i < b.len() implies !is_rx(#[trigger] b[i]) by {
        assert(still_act(b[i]));
    }
    crate::gone_pn::lemma_dry_on(h, cfg, ls[j], a, b, 0, 0);
}

// =====================================================================================================================
// The whole life
// =====================================================================================================================

/// A close the plain acts know, the others know.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_known_moved(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, x: Seq<Act>, y: Seq<Act>, s: PacketKind, app: bool, c: u64)
    requires
        same_life(l, m) && life_timed(h, l) && life_timed(h, m),
        l.acts.len() > 0,
        alike(l, m, x, y),
        y.is_prefix_of(m.acts),
        close_known(h, cfg, l, x, s, app, c),
        !app && c == INTERNAL_ERROR && !read_ground(h, cfg, l, x) ==> exists|wa: Seq<Act>| #[trigger] full_moves(h, cfg, m, wa, x),
    ensures
        close_known(h, cfg, m, y, s, app, c),
{
    if !app && c == INTERNAL_ERROR {
        if broken(h, cfg, l, x, false, c) {
            crate::blind_rest::lemma_broken(h, cfg, l, m, x, y, false, c);
        } else if may_close_read(h, cfg, l, x, false, c) {
            crate::blind_rest::lemma_may(h, cfg, l, m, x, y, false, c);
        } else {
            let wa = choose|wa: Seq<Act>| #[trigger] full_moves(h, cfg, m, wa, x);
            crate::tabled_chain::lemma_full_moved(h, cfg, m, wa, y);
        }
    } else {
        lemma_known(h, cfg, l, m, x, y, s, app, c);
    }
}

/// The same of a life that differs in loss recovery's acts.
#[verifier::spinoff_prover]
proof fn lemma_still_alike(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, n: int) -> (k: int)
    requires
        same_life(l, m) && life_timed(h, l) && life_timed(h, m),
        alike(l, m, a, b),
        over_still(h, cfg, l, a, n),
        over_moves(h, cfg, l, m, a, n),
        b.is_prefix_of(m.acts),
    ensures
        over_still(h, cfg, m, b, k),
{
    let k = lemma_cut(a, b, n);
    let (x, y) = (a.take(n), b.take(k));
    lemma_folds(h, cfg, l, m, a, b);
    assert(alike(l, m, x, y));
    lemma_folds(h, cfg, l, m, x, y);
    assert forall|i: int| k <= i < b.len() implies still_act(#[trigger] b[i]) by {
        if !is_rec(b[i]) {
            let p = lemma_behind(a, b, n, k, i);
            assert(still_act(a[p]));
        }
    }
    if times_up(h, cfg, l, x) {
        lemma_up(h, cfg, l, m, x, y);
    } else {
        let (s, app, c) = choose|s: PacketKind, app: bool, c: u64| #[trigger] close_known(h, cfg, l, x, s, app, c) && (
            !app && c == INTERNAL_ERROR && !read_ground(h, cfg, l, x) ==> exists|wa: Seq<Act>| #[trigger] full_moves(h, cfg, m, wa, x));
        lemma_known_moved(h, cfg, l, m, x, y, s, app, c);
    }
    lemma_up(h, cfg, l, m, x, y);
    k
}

pub(crate) proof fn lemma_within_alike(a: Seq<Act>, b: Seq<Act>, n: int)
    requires
        strip(a) == strip(b),
        all_within(a, n),
    ensures
        all_within(b, n),
{
    assert forall|i: int| 0 <= i < b.len() implies within(#[trigger] b[i], n) by {
        if !is_rec(b[i]) {
            let p = lemma_place(a, b, i);
            assert(within(a[p], n));
        }
    }
}

/// A handshake that had taken too long by act `n` has still.
#[verifier::spinoff_prover]
proof fn lemma_late_still(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
        0 < n && still(a, n) && time_of(h, a.take(n)) <= time_of(h, a),
        !hs_complete(h, cfg, l, a.take(n)) && hs_deadline(time_of(h, a.take(n).take(1))) <= time_of(h, a.take(n)),
    ensures
        lapsed(g, cfg, l, a),
{
    lemma_tls_still(h, cfg, l, a, n);
    lemma_folds_then(h, g, cfg, l, a);
    let f = a.take(1);
    assert(a.take(n).take(1) =~= f);
    assert(all_within(f, g.len() as int)) by {
        assert(f[0] == a[0]);
    }
    lemma_folds_then(h, g, cfg, l, f);
    reveal(lapsed);
}

/// What the time says of it.
proof fn lemma_up_which(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>)
    requires
        times_up(h, cfg, l, b),
    ensures
        idle_up(h, cfg, l, b) || !hs_complete(h, cfg, l, b) && hs_deadline(time_of(h, b.take(1))) <= time_of(h, b),
{
}

/// What the reason to close makes of the connection, by the history `g` until the clock read: it ends, or its close is one that no RFC demands.
#[verifier::spinoff_prover]
proof fn lemma_still_so(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
        over_still(h, cfg, l, a, n),
        closed_by_us(h, a) is None,
    ensures
        must_close(g, cfg, l, a) || free_still(h, cfg, l, a, n),
{
    if must_close(h, cfg, l, a.take(n)) {
        lemma_must_still(h, cfg, l, a, n);
        lemma_must_then(h, g, cfg, l, a);
    }
}

/// What a time that was up makes of it: a handshake late has lapsed, and the rest was idle.
#[verifier::spinoff_prover]
proof fn lemma_timed_so(h: Seq<Ev>, g: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
        timed_still(h, cfg, l, a, n),
    ensures
        lapsed(g, cfg, l, a) || idle_still(h, cfg, l, a, n),
{
    let b = a.take(n);
    lemma_up_which(h, cfg, l, b);
    if !idle_up(h, cfg, l, b) {
        lemma_late_still(h, g, cfg, l, a, n);
    }
}

/// The same of what the acts `a` of life `l` say, and `b` of life `m`, which differ in loss recovery's.
#[verifier::spinoff_prover]
proof fn lemma_shut_so(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, n: int)
    requires
        0 <= n <= h.len(),
        same_life(l, m) && life_timed(h, l) && life_timed(h, m),
        alike(l, m, a, b),
        all_within(b, n),
        told_why(h, a) || was_reset(a) || exists|p: int| #[trigger] over_still(h, cfg, l, a, p) && over_moves(h, cfg, l, m, a, p),
        b.is_prefix_of(m.acts),
    ensures
        ending(h.take(n), cfg, m, b) || lapsed(h.take(n), cfg, m, b) || unshown(h, cfg, m, b, n),
{
    let g = h.take(n);
    lemma_close_at(h, g, b);
    lemma_folds_then(h, g, cfg, m, b);
    let stayed = exists|x: Addr| #[trigger] stayed_till(h, m, b, n, x);
    let told = told_said(h, a) || told_retire_again(a) && !stayed;
    assert(was_reset(a) == was_reset(b)) by {
        lemma_strip_reset(a);
        lemma_strip_reset(b);
        reveal(crate::strip::same_life);
    }
    if closed_by_us(h, b) is Some || last_close(frames_in(h, b)) is Some || was_reset(b) {
    } else if spent(h, cfg, l, a) {
        crate::gone_pn::lemma_rest_is_spent(h, cfg, l, m, a, b);
        lemma_spent_then(h, g, cfg, m, b);
    } else if spent(g, cfg, m, b) {
    } else if told {
        lemma_blind(h, a);
        lemma_blind(h, b);
        lemma_blind_closed(h, a);
        lemma_blind_closed(h, b);
        if asked_path(h, a) {
            crate::blind_gone::lemma_asked_blind(h, a, b);
        }
        if told_retire_again(a) {
            crate::blind_gone::lemma_again_blind(a, b);
        }
        assert(unshown(h, cfg, m, b, n)) by {
            reveal(unshown);
        }
    } else if crate::gone_pn::numbers_out(h, a) && !stayed {
        lemma_blind(h, a);
        lemma_blind(h, b);
        assert(crate::gone_pn::numbers_out(h, b)) by {
            let q = choose|q: PacketKind| #[trigger] count_of(pkts(h, a), q) >= spent_count(q);
            assert(count_of(pkts(h, b), q) >= spent_count(q));
        }
        assert(unshown(h, cfg, m, b, n)) by {
            reveal(unshown);
        }
    } else if exists|p: int| #[trigger] over_still(h, cfg, l, a, p) {
        let p = choose|p: int| #[trigger] over_still(h, cfg, l, a, p);
        let q = lemma_still_alike(h, cfg, l, m, a, b, p);
        lemma_still_so(h, g, cfg, m, b, q);
        if free_still(h, cfg, m, b, q) {
            assert(unshown(h, cfg, m, b, n)) by {
                reveal(unshown);
            }
        }
    } else {
        let p = choose|p: int| #[trigger] over_still(h, cfg, l, a, p) && over_moves(h, cfg, l, m, a, p);
        let q = lemma_still_alike(h, cfg, l, m, a, b, p);
        lemma_still_so(h, g, cfg, m, b, q);
        if went_still(h, cfg, m, b, q) {
            assert(unshown(h, cfg, m, b, n)) by {
                reveal(unshown);
            }
        }
    }
}

/// The acts of the whole life `m` until the clock read next after view `k` are those that life `j` has at the view, but for loss recovery's.
#[verifier::spinoff_prover]
proof fn lemma_ticked_alike(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, m: Life, k: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        ticks_all(h, ls),
        same_life(ls[j], m),
        life_timed(h, m),
        crate::turn_lives::clock_next(run, units, k),
        leads(run, units, k, c, j),
        run[k].hist.len() < h.len(),
        h[run[k].hist.len() as int] is Clock,
    ensures
        ({
            let n = run[k].hist.len() as int;
            let b = until_tick(m, n)->0;
            &&& alike(ls[j], m, led_of(run, units, k).0.ls[j].acts, b)
            &&& all_within(b, n)
            &&& b.is_prefix_of(m.acts)
        }),
{
    hide(server_ok_run);
    let n = run[k].hist.len() as int;
    lemma_slot_ticks(h, cfg, run, units, ls, k, c);
    let a = led_of(run, units, k).0.ls[j].acts;
    let b = lemma_same_until(h, cfg, ls[j], m, a, n);
    lemma_acts_in(h, cfg, run, units, k, c);
    assert(alike(ls[j], m, a, b)) by {
        reveal(same_life);
        if b.len() > 0 {
            assert(b[0] == m.acts[0]);
        }
    }
    lemma_within_alike(a, b, n);
}

/// What `told_why` says of the acts, it says of those that differ in loss recovery's.
proof fn lemma_why_blind(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
        spent(h, cfg, l, a),
    ensures
        spent(g, cfg, l, a),
{
    lemma_folds_then(h, g, cfg, l, a);
    lemma_pkts_then(h, g, a);
    assert forall|k: PacketKind| #[trigger] space_done(g, cfg, l, a, k) == space_done(h, cfg, l, a, k) by {}
    assert forall|k: PacketKind| #[trigger] untold(g, a, k) == untold(h, a, k) by {
        assert(sent_since_ack(g, a, k) == sent_since_ack(h, a, k));
    }
    if exists|k: PacketKind| !#[trigger] space_done(h, cfg, l, a, k) && untold(h, a, k) {
        let k = choose|k: PacketKind| !#[trigger] space_done(h, cfg, l, a, k) && untold(h, a, k);
        assert(!space_done(g, cfg, l, a, k) && untold(g, a, k));
    }
}

proof fn lemma_pkts_then(h: Seq<Ev>, g: Seq<Ev>, a: Seq<Act>)
    requires
        g == h.take(g.len() as int),
        g.len() <= h.len(),
        all_within(a, g.len() as int),
    ensures
        pkts(g, a) == pkts(h, a),
    decreases a.len(),
{
    if a.len() > 0 {
        let b = a.drop_last();
        assert forall|i: int| 0 <= i < b.len() implies within(#[trigger] b[i], g.len() as int) by {
            assert(a[i] == b[i]);
        }
        lemma_pkts_then(h, g, b);
        assert(within(a[a.len() - 1], g.len() as int));
        if let Act::Sent { at, .. } = a.last() {
            assert(g[at] == h[at]);
        }
    }
}

/// A client that had stayed gave the connection one path.
#[verifier::spinoff_prover]
proof fn lemma_shut_one_path(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, k: int, c: ConnId, j: int, m: Life, b: Seq<Act>)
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
        m == ms[j],
        b == until_tick(m, run[k].hist.len() as int)->0,
    ensures
        forall|x: Addr| #[trigger] stayed_till(h, m, b, run[k].hist.len() as int, x) ==> !retire_end(run[k].slots[c].q.h3s.conn) && crate::gone_pn::unretired(run, c, k),
{
    hide(server_ok_run);
    let n = run[k].hist.len() as int;
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    assert forall|x: Addr| #[trigger] stayed_till(h, m, b, n, x) implies !retire_end(run[k].slots[c].q.h3s.conn) && crate::gone_pn::unretired(run, c, k) by {
        crate::uses_rest::lemma_acts_now(h, cfg, run, units, ls, ms, k, c, j);
        crate::uses_rest::lemma_stayed_here(h, cfg, run, units, ls, ms, k, j, x);
        crate::gone_home::lemma_one_path(h, cfg, run, units, k, c, x);
        crate::gone_home::lemma_stayed_unretired(h, cfg, run, units, k, c, x);
    }
}

/// Slot `c`, at view `k` where the clock is read next, has a connection that is no longer open: life `j` is ending by its acts until then, or it lapsed,
/// or it is `unshown`.
#[verifier::spinoff_prover]
pub proof fn lemma_shut_why(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, k: int, c: ConnId, j: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        ms == whole(run, units, ls),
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
    ensures
        ({
            let n = run[k].hist.len() as int;
            let b = until_tick(ms[j], n)->0;
            ending(h.take(n), cfg, ms[j], b) || lapsed(h.take(n), cfg, ms[j], b) || unshown(h, cfg, ms[j], b, n)
        }),
{
    hide(server_ok_run);
    let n = run[k].hist.len() as int;
    let w = led_of(run, units, k).0;
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ls)) by {
        reveal(run_told);
    }
    let a = w.ls[j].acts;
    let (l, m) = (ls[j], ms[j]);
    assert(same_life(l, m)) by {
        reveal(same_lives);
    }
    lemma_ticked_alike(h, cfg, run, units, ls, m, k, c, j);
    lemma_over_still(h, cfg, run, units, ls, k, c);
    lemma_shut_so(h, cfg, l, m, a, until_tick(m, n)->0, n);
}

/// What is ending, lapsed, or without a path, has nothing left to do but close, and wake for it.
#[verifier::spinoff_prover]
pub proof fn lemma_over_owes_none(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty)
    requires
        ending(h, cfg, l, a) || lapsed(h, cfg, l, a) || no_path(h, cfg, l, a),
        !(d is Wake || d is Close),
    ensures
        !owes(h, cfg, l, a, until, d),
{
}

/// **So a connection that is over, and not `unshown`, owes nothing but its close, and to wake**, at any clock read.
#[verifier::spinoff_prover]
pub proof fn lemma_shut_none(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, k: int, c: ConnId, j: int, until: Option<u64>, d: Duty)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        crate::outs::lives_told(h, cfg, ls),
        ms == whole(run, units, ls),
        same_lives(ls, ms),
        ms == whole(run, units, ls),
        ticks_all(h, ls),
        0 <= j < ms.len(),
        life_timed(h, ls[j]),
        life_timed(h, ms[j]),
        one_clock(h),
        crate::turn_lives::clock_next(run, units, k),
        leads(run, units, k, c, j),
        run[k].hist.len() < h.len(),
        h[run[k].hist.len() as int] is Clock,
        !(run[k].slots[c].q.h3s.conn.v_phase_spec() is Open),
        !unshown(h, cfg, ms[j], until_tick(ms[j], run[k].hist.len() as int)->0, run[k].hist.len() as int),
        !(d is Wake || d is Close),
    ensures
        ({
            let n = run[k].hist.len() as int;
            !owes(h.take(n), cfg, ms[j], until_tick(ms[j], n)->0, until, d)
        }),
{
    assert(run_told(h, cfg, run, units, ls)) by {
        reveal(run_told);
        reveal(server_ok_run);
    }
    lemma_shut_why(h, cfg, run, units, ls, ms, k, c, j);
    let n = run[k].hist.len() as int;
    lemma_over_owes_none(h.take(n), cfg, ms[j], until_tick(ms[j], n)->0, until, d);
}

} // verus!

//! A violation is not passed over for a milder code (`master::closes_timely`; RFC 9000 §11): the server closes in the unit that took in what had
//! to end the connection. While a connection is open nothing its life took in must end it, and once it has ended it takes in nothing (quictls
//! `ended_still`); so what the life took in after the last moment with nothing to end it came with one datagram. By induction over the run.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::credit::*;
use crate::ends_on::lemma_end_log;
use crate::exact::*;
use crate::grounds::{lemma_opens_quiet, opens_quiet};
use crate::h3_run::h3_told;
use crate::h3_told::*;
use crate::heard::*;
use crate::heard_fold::*;
use crate::heard_step::*;
use crate::heeds::*;
use crate::lives::*;
use crate::master::*;
use crate::numbers::lemma_unit_silent;
use crate::outs::*;
use crate::parted::wrote_on;
use crate::theorem::*;
use crate::tls_judged::lemma_scid_first;
use crate::tp_ids::ids_told;
use crate::why_run::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_refused::rfc_h3_close;
use quic::api_spec::conn_api::route_spec;
use quic::codes::KEY_UPDATE_ERROR;
use quic::datagram::{PathId, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
use quic::route::{ConnId, SpecRoute};
use quictls::api_spec::qs_link::{ends_told, pkts_told};
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::api_spec::tls_broke::*;
use quictls::ended_still::*;
use quictls::glue::TlsCall;

verus! {

// =====================================================================================================================
// While the connection is open
// =====================================================================================================================

/// Our transport parameters `tp` name the client's first ID and our own.
pub open spec fn tp_known(h: Seq<Ev>, cfg: SpecConfig, tp: Seq<u8>) -> bool {
    exists|od: Seq<u8>, at: int| #[trigger] ids_told(h, cfg, tp, od, at)
}

/// Nothing by the acts `a` must end the connection, for any life that `l` grows to.
#[verifier::opaque]
pub open spec fn no_end(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    forall|m: Life| m.tp == l.tp && m.odcid == l.odcid && wrote_on(l, m) && tp_known(h, cfg, l.tp) ==> !#[trigger] must_close(h, cfg, m, a)
}

/// Before the first act nothing must.
#[verifier::spinoff_prover]
pub proof fn lemma_empty_end(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    ensures
        no_end(h, cfg, l, Seq::empty()),
{
    reveal(no_end);
    let a = Seq::<Act>::empty();
    assert forall|m: Life| !#[trigger] must_close(h, cfg, m, a) by {
        assert(frames_in(h, a) =~= Seq::empty());
        assert(tls(h, cfg, m, a).1 =~= Seq::empty());
        assert(forall|id: u64| h3_read(a, id) == (0nat, false));
        assert(!critical_ends(h, a));
        assert(!left_behind(h, cfg, m, a));
    }
}

/// Every stream whose bytes must end the connection is a unidirectional one or a request's.
#[verifier::spinoff_prover]
pub proof fn lemma_must_split(h: Seq<Ev>, cfg: SpecConfig, m: Life, a: Seq<Act>)
    requires
        !must_end(h, cfg, m, a),
        forall|x: u64| x % 2 == 1 ==> #[trigger] h3_read(a, x) == (0nat, false),
    ensures
        !must_close(h, cfg, m, a),
{
    hide(rfc_h3_close);
    assert(!uni_ends(h, m, a) && !req_ends(h, m, a) && !critical_ends(h, a));
    assert forall|c: u64| !#[trigger] app_ends(h, cfg, m, a, c) by {
        if app_ends(h, cfg, m, a, c) {
            let id = choose|id: u64| h3_read(a, id).0 > 0 && #[trigger] rfc_h3_close(h3_seen(h, m, a), id, h3_read(a, id).1, c) && (id % 4 == 0
                ==> request_ends(h, m, a, id));
            assert(id % 2 != 1);
            assert(id % 4 == 0 || id % 4 == 2);
        }
    }
}

/// The record of the open connection `q`, and the life `l` that took in what it did, by the history `h`.
#[verifier::opaque]
pub open spec fn open_view(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer) -> bool {
    &&& first_rx(q.log)
    &&& pkts_told(q)
    &&& ends_told(q)
    &&& clean(q)
    &&& placed(l.acts, q.h3s.conn.rx_log)
    &&& q.tls.cfg == cfg.chains && q.tls.tp == l.tp
    &&& norm(raw(h, l.acts)) == norm(q.log)
    &&& sents(l.acts) == sent_log(q)
    &&& crate::quiet_h3::quiet(q.log, l.acts)
    &&& heeds(h, l, l.acts)
    &&& l.acts.len() > 0 && (l.acts[0] is Opened || l.acts[0] is Refused)
    &&& forall|i: int| 0 <= i < l.acts.len() ==> !(#[trigger] l.acts[i] matches Act::Refused { code, .. } && code == KEY_UPDATE_ERROR)
    &&& forall|x: u64| x % 2 == 1 ==> #[trigger] h3_read(l.acts, x) == (0nat, false)
}

pub proof fn lemma_view_scid(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer)
    requires
        open_view(h, cfg, l, q),
    ensures
        first_scid(l.acts) == quictls::api_spec::qs_acts::scid_of(q.log),
        q.h3s.conn.v_client_scid_spec() == quictls::api_spec::qs_acts::scid_of(q.log),
{
    reveal(open_view);
    reveal(first_rx);
    lemma_scid_first(h, l.acts, q.log);
    reveal(ends_told);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_client_scid_spec(q.h3s.conn);
}

/// No frame it took in must end it.
proof fn lemma_view_frames(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, n: int)
    requires
        open_view(h, cfg, l, q),
        tp_known(h, cfg, l.tp),
    ensures
        !act_ends(h, cfg, l.acts, n),
{
    hide(act_ends);
    lemma_view_scid(h, cfg, l, q);
    reveal(open_view);
    let (a, v) = (l.acts, q.h3s.conn);
    assert(crate::closing_frame::took(h, a, v.rx_log)) by {
        reveal(pkts_told);
        lemma_pkts_norm(raw(h, a));
        lemma_pkts_norm(q.log);
    }
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(v);
    reveal(ends_told);
    reveal(ids_told);
    reveal(clean);
    crate::frame_ends::lemma_none_ends(h, cfg, a, quic::rfc_conn::ends_of(v), v.rx_log, v.out_log, n);
}

proof fn lemma_view_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, m: Life)
    requires
        open_view(h, cfg, l, q),
        tp_known(h, cfg, l.tp),
        m.tp == l.tp && m.odcid == l.odcid && wrote_on(l, m),
    ensures
        !must_end(h, cfg, m, l.acts),
{
    lemma_view_scid(h, cfg, l, q);
    let a = l.acts;
    assert forall|n: int| !#[trigger] act_ends(h, cfg, a, n) by {
        lemma_view_frames(h, cfg, l, q, n);
    }
    reveal(open_view);
    crate::quiet_h3::lemma_quiet_judged(h, m, a, q.log);
    assert(!req_ends(h, m, a)) by {
        reveal(heeds);
    }
    if must_end(h, cfg, m, a) {
        let e = lemma_end_log(h, cfg, m, a, q.log);
        reveal(clean);
        assert(!tls_broke(q.tls.cfg, q.tls.tp, q.log, q.h3s.conn.v_client_scid_spec(), e));
    }
}

proof fn lemma_view_open(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer)
    requires
        open_view(h, cfg, l, q),
    ensures
        no_end(h, cfg, l, l.acts),
{
    reveal(no_end);
    assert forall|m: Life| m.tp == l.tp && m.odcid == l.odcid && wrote_on(l, m) && tp_known(h, cfg, l.tp) implies !#[trigger] must_close(h, cfg, m, l.acts) by {
        lemma_view_fine(h, cfg, l, q, m);
        assert(forall|x: u64| x % 2 == 1 ==> #[trigger] h3_read(l.acts, x) == (0nat, false)) by { reveal(open_view) }
        lemma_must_split(h, cfg, m, l.acts);
    }
}

/// The client had not closed it.
#[verifier::spinoff_prover]
proof fn lemma_view_unclosed(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer)
    requires
        open_view(h, cfg, l, q),
    ensures
        last_close(frames_in(h, l.acts)) is None,
{
    reveal(open_view);
    let (a, v) = (l.acts, q.h3s.conn);
    if last_close(frames_in(h, a)) is Some {
        assert(crate::closing_frame::took(h, a, v.rx_log)) by {
            reveal(pkts_told);
            lemma_pkts_norm(raw(h, a));
            lemma_pkts_norm(q.log);
        }
        crate::theirs::lemma_took_close(h, a, v.rx_log);
        reveal(clean);
    }
}

/// The lives that the open connections of a view lead have nothing that must end them, and the client had not closed them.
#[verifier::opaque]
pub open spec fn opens_fine(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) && s.slots[c].q.v_conn_spec().v_phase_spec() is Open ==> no_end(h, cfg, w.ls[w.who[c]], w.ls[w.who[c]].acts)
        && last_close(frames_in(h, w.ls[w.who[c]].acts)) is None
}

#[verifier::spinoff_prover]
proof fn lemma_slot_view(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World, c: ConnId)
    requires
        world_ok(s, w),
        logs_ok(s, w),
        heard_ok(s, w),
        all_led(s, w),
        h3_told(s, w),
        opens_quiet(s, w),
        opens_heed(h, s, w),
        s.hist.is_prefix_of(h),
        s.cfg == cfg,
        w.who.contains_key(c),
        s.slots[c].q.v_conn_spec().v_phase_spec() is Open,
    ensures
        open_view(h, cfg, w.ls[w.who[c]], s.slots[c].q),
{
    let (l, q) = (w.ls[w.who[c]], s.slots[c].q);
    assert(led_ok(l, q)) by { reveal(all_led) }
    assert(slot_told(s.hist, cfg, l, q)) by { reveal(heard_ok) }
    lemma_told_idle(s.hist, h, cfg.chains, l, l, q.log);
    assert(norm(raw(h, l.acts)) == norm(q.log)) by { reveal(told_by) }
    assert forall|i: int| 0 <= i < l.acts.len() implies !(#[trigger] l.acts[i] matches Act::Refused { code, .. } && code == KEY_UPDATE_ERROR) by {
        reveal(told_by);
        reveal(acts_in);
    }
    assert forall|x: u64| x % 2 == 1 implies #[trigger] h3_read(l.acts, x) == (0nat, false) by {
        crate::closed_h3::lemma_odd_unread(s, w, w.who[c], x);
    }
    assert(ticks_ok(s.hist, l));
    assert(crate::quiet_h3::quiet(q.log, l.acts)) by { reveal(opens_quiet) }
    assert(heeds(h, l, l.acts)) by { reveal(opens_heed) }
    assert(ends_told(q)) by { reveal(quictls::why_known::why_told) }
    reveal(open_view);
}

/// Of one view.
proof fn lemma_slots_fine(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World)
    requires
        world_ok(s, w),
        logs_ok(s, w),
        heard_ok(s, w),
        all_led(s, w),
        h3_told(s, w),
        opens_quiet(s, w),
        opens_heed(h, s, w),
        s.hist.is_prefix_of(h),
        s.cfg == cfg,
    ensures
        opens_fine(h, cfg, s, w),
{
    assert forall|c: ConnId| #[trigger] w.who.contains_key(c) && s.slots[c].q.v_conn_spec().v_phase_spec() is Open implies no_end(
        h, cfg, w.ls[w.who[c]], w.ls[w.who[c]].acts) && last_close(frames_in(h, w.ls[w.who[c]].acts)) is None by {
        lemma_slot_view(h, cfg, s, w, c);
        lemma_view_open(h, cfg, w.ls[w.who[c]], s.slots[c].q);
        lemma_view_unclosed(h, cfg, w.ls[w.who[c]], s.slots[c].q);
    }
    reveal(opens_fine);
}

/// The logs of a view of the run, and its history.
pub proof fn lemma_view_logs(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        logs_ok(run[k], led_of(run, units, k).0),
        run[k].hist.is_prefix_of(h),
{
    if k < units.len() {
        lemma_run_led(h, cfg, run, units, k);
        crate::taken::lemma_prefix(h, cfg, run, units, k);
    } else {
        lemma_view_end(h, cfg, run, units);
    }
}

/// At every view of a run.
pub proof fn lemma_opens_fine(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        opens_fine(h, cfg, run[k], led_of(run, units, k).0),
{
    hide(server_ok_run);
    crate::h3_run::lemma_h3_upto(h, cfg, run, units, k);
    lemma_led_heard(h, cfg, run, units, k);
    lemma_led_known(h, cfg, run, units, k);
    lemma_opens_quiet(h, cfg, run, units, k);
    lemma_opens_heed(h, cfg, run, units, k);
    crate::compose::lemma_run_cfg(h, cfg, run, units, k);
    lemma_view_logs(h, cfg, run, units, k);
    lemma_slots_fine(h, cfg, run[k], led_of(run, units, k).0);
}

/// Of one open connection of a view: nothing its life took in must end it, and the life has its first datagram.
#[verifier::spinoff_prover]
pub proof fn lemma_open_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.v_conn_spec().v_phase_spec() is Open,
    ensures
        ({
            let l = led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]];
            &&& no_end(h, cfg, l, l.acts)
            &&& l.acts.len() > 0 && (l.acts[0] is Opened || l.acts[0] is Refused)
        }),
{
    hide(server_ok_run);
    lemma_opens_fine(h, cfg, run, units, k);
    let w = led_of(run, units, k).0;
    reveal(opens_fine);
    crate::h3_run::lemma_h3_upto(h, cfg, run, units, k);
    lemma_led_heard(h, cfg, run, units, k);
    lemma_led_known(h, cfg, run, units, k);
    lemma_opens_quiet(h, cfg, run, units, k);
    lemma_opens_heed(h, cfg, run, units, k);
    crate::compose::lemma_run_cfg(h, cfg, run, units, k);
    lemma_view_logs(h, cfg, run, units, k);
    lemma_slot_view(h, cfg, run[k], w, c);
    reveal(open_view);
}

/// The last view.
proof fn lemma_view_end(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
    ensures
        run[units.len() as int].hist == h,
        logs_ok(run[units.len() as int], led_of(run, units, units.len() as int).0),
{
    if units.len() > 0 {
        lemma_led_grown(h, cfg, run, units, units.len() - 1);
    } else {
        assert(led_of(run, units, 0).0.who =~= Map::<ConnId, int>::empty());
    }
}

// =====================================================================================================================
// What a unit adds
// =====================================================================================================================

/// The acts `b` go on from the first `n` with what one unit takes in, and with nothing if the connection had `ended`.
pub open spec fn one_unit(b: Seq<Act>, n: int, ended: bool) -> bool {
    &&& at_once(b, n)
    &&& ended ==> forall|i: int| n <= i < b.len() ==> !takes_in(#[trigger] b[i])
}

/// From act `n` on there is no reading of the clock, and all packets are of the datagram `at`.
pub open spec fn all_of(b: Seq<Act>, n: int, at: int) -> bool {
    forall|i: int| n <= i < b.len() ==> !(#[trigger] b[i] is Tick) && (dgram_of(b[i]) matches Some(x) ==> x == at)
}

proof fn lemma_log_of(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    ensures
        all_of(log_acts(log, n, k, at, r, m), 0, at),
    decreases k,
{
    if k > n && k > 0 {
        lemma_log_of(log, n, k - 1, at, r, m);
        let (xs, ys) = (log_acts(log, n, k - 1, at, r, m), log_acts(log, n, k, at, r, m));
        assert forall|i: int| 0 <= i < ys.len() implies !(#[trigger] ys[i] is Tick) && (dgram_of(ys[i]) matches Some(x) ==> x == at) by {
            if i < xs.len() {
                assert(ys[i] == xs[i]);
            }
        }
    }
}

/// What a unit does to life `j` before HTTP/3 reads: `m`.
pub open spec fn moved_so(u: Unit, a: Seq<Act>, m: Seq<Act>, ended: bool) -> bool {
    &&& a.is_prefix_of(m)
    &&& u is Observe ==> forall|i: int| a.len() <= i < m.len() ==> !takes_in(#[trigger] m[i])
    &&& u is Transmit ==> forall|i: int| a.len() <= i < m.len() ==> #[trigger] m[i] is Sent
    &&& !(u is Observe) && !(u is Transmit) ==> (exists|at: int| #[trigger] all_of(m, a.len() as int, at)) && (ended ==> forall|i: int|
        a.len() <= i < m.len() ==> !takes_in(#[trigger] m[i]))
}

proof fn lemma_so_same(u: Unit, a: Seq<Act>, ended: bool)
    ensures
        moved_so(u, a, a, ended),
{
    assert(all_of(a, a.len() as int, 0));
}

/// A connection took up a datagram, or what was kept of one.
proof fn lemma_heard_so(u: Unit, l: Life, x: Seq<TlsCall>, y: Seq<TlsCall>, at: int, r: int, ended: bool)
    requires
        !(u is Observe) && !(u is Transmit),
        ended ==> y == x,
    ensures
        moved_so(u, l.acts, more(l, heard_more(l, x, y, at, r)).acts, ended),
{
    let (a, xs) = (l.acts, heard_more(l, x, y, at, r));
    let m = a + xs;
    lemma_log_of(y, x.len() as int, y.len() as int, at, r, a.len());
    assert(m.take(a.len() as int) =~= a);
    assert(all_of(m, a.len() as int, at)) by {
        assert forall|i: int| a.len() <= i < m.len() implies !(#[trigger] m[i] is Tick) && (dgram_of(m[i]) matches Some(z) ==> z == at) by {
            assert(m[i] == xs[i - a.len()]);
        }
    }
    if ended {
        assert(xs =~= Seq::empty());
    }
}

/// The connection of slot `c` of `s` has ended.
pub open spec fn gone_quiet(s: SpecServer, c: ConnId) -> bool {
    !(s.slots[c].q.h3s.conn.v_phase_spec() is Open)
}

/// A datagram.
#[verifier::spinoff_prover]
proof fn lemma_dgram_so(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        u is Datagram,
        moved_next(old, u, new, w).who.contains_key(c),
    ensures
        ({
            let (w2, j) = (moved_next(old, u, new, w), moved_next(old, u, new, w).who[c]);
            0 <= j < w2.ls.len() ==> moved_so(u, crate::h3_run::acts_before(w, j), w2.ls[j].acts, old.slots.contains_key(c) && gone_quiet(old, c))
        }),
{
    reveal(moved_next);
    let (n, r) = (old.hist.len() as int, draw_ix(old.hist));
    let w2 = moved_next(old, u, new, w);
    let j = w2.who[c];
    let ended = old.slots.contains_key(c) && gone_quiet(old, c);
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    assert(w.who.dom().contains(c) == old.slots.dom().contains(c));
    if 0 <= j < w.ls.len() {
        lemma_so_same(u, w.ls[j].acts, ended);
    }
    match shell_route(old, d, from) {
        SpecRoute::Existing(c1) => if old.slots.contains_key(c1) && delivered(old, c1, d, from, now, rnd, new) {
            assert(w.who.dom().contains(c1));
            if w.who[c1] == j {
                assert(c1 == c);
                let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>| path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(
                    old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
                lemma_receive_still(old.slots[c].q, d, path, now, rnd, new.slots[c].q, ev);
                lemma_heard_so(u, w.ls[j], old.slots[c].q.log, new.slots[c].q.log, n, r, ended);
            }
        },
        SpecRoute::NewInitial => if new.slots != old.slots {
            let q = new.slots[new_slot(old, new)].q;
            lemma_log_of(q.log, 1, q.log.len() as int, n, r, 0);
            let b = log_acts(q.log, 1, q.log.len() as int, n, r, 0);
            assert(b.take(0) =~= Seq::<Act>::empty());
            if j == w.ls.len() {
                assert(w2.ls[j].acts == b);
                if old.slots.contains_key(c) && c != new_slot(old, new) {
                    assert(w.who[c] < w.ls.len());
                }
                lemma_born_slot(old, u, new);
                assert(!ended);
                assert(all_of(b, 0, n));
            }
        },
        _ => {},
    }
}

/// The slot that a datagram made is a new one.
proof fn lemma_born_slot(old: SpecServer, u: Unit, new: SpecServer)
    requires
        unit_ok(old, u, new),
        u is Datagram,
        shell_route(old, u->Datagram_d, u->Datagram_from) is NewInitial,
        new.slots != old.slots,
    ensures
        new.slots.contains_key(new_slot(old, new)) && !old.slots.contains_key(new_slot(old, new)),
{
    assert(dispatch_ok(old, u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd, new));
}

/// Any other unit.
#[verifier::spinoff_prover]
proof fn lemma_moved_so(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        !(u is Datagram),
        moved_next(old, u, new, w).who.contains_key(c),
    ensures
        ({
            let (w2, j) = (moved_next(old, u, new, w), moved_next(old, u, new, w).who[c]);
            0 <= j < w2.ls.len() ==> moved_so(u, crate::h3_run::acts_before(w, j), w2.ls[j].acts, old.slots.contains_key(c) && gone_quiet(old, c))
        }),
{
    reveal(moved_next);
    let w2 = moved_next(old, u, new, w);
    let j = w2.who[c];
    let ended = old.slots.contains_key(c) && gone_quiet(old, c);
    assert(w.who.dom().contains(c) == old.slots.dom().contains(c));
    if !(0 <= j < w.ls.len()) {
        return;
    }
    let a = w.ls[j].acts;
    lemma_so_same(u, a, ended);
    match u {
        Unit::Observe { e } => if e is Clock {
            assert(w2.ls[j].acts.take(a.len() as int) =~= a);
        },
        Unit::Pump { now, rnd } => {
            let x = pumped(old, u, new);
            crate::fed_once::lemma_pumped(old, u, new);
            lemma_pumped_step(old, u, new);
            assert(w.who.dom().contains(x.0));
            if w.who[x.0] == j {
                assert(x.0 == c);
                lemma_pump_still(old.slots[c].q, now, rnd, new.slots[c].q, x.1, x.2);
                lemma_heard_so(u, w.ls[j], old.slots[c].q.log, new.slots[c].q.log, stash_ix(old.hist, w.owner, j, old.slots[c]), draw_ix(old.hist), ended);
            }
        },
        Unit::Transmit { slot, now } => {
            if w.who[slot] == j {
                let xs = sent_acts(old.hist.len() as int, old.slots[slot].q, new.slots[slot].q, new.hist.len() - old.hist.len(), crate::sealed::unit_gens(old, slot, now, new));
                assert(w2.ls[j].acts == a + xs);
                assert((a + xs).take(a.len() as int) =~= a);
            }
        },
        Unit::Slot { c: d } => if !new.slots.contains_key(d) {
            if w.who[d] == j {
                assert(w2.ls[j].acts.take(a.len() as int) =~= a);
                assert(all_of(w2.ls[j].acts, a.len() as int, 0));
            }
        },
        _ => {},
    }
}

/// The step of the slot a pump served.
proof fn lemma_pumped_step(old: SpecServer, u: Unit, new: SpecServer)
    requires
        u is Pump,
        unit_ok(old, u, new),
    ensures
        ({
            let x = pumped(old, u, new);
            pump_step(old.slots[x.0].q, u->Pump_now, u->Pump_rnd, new.slots[x.0].q, x.1, x.2)
        }),
{
    let (now, rnd) = (u->Pump_now, u->Pump_rnd);
    let (c0, ev0, prog0) = choose|c: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
        old.backlog.contains(c) && old.slots.contains_key(c) && new.slots.contains_key(c) && #[trigger] pump_step(
            old.slots[c].q, now, rnd, new.slots[c].q, ev, prog) && units_frame(old, new, Some(c)) && new.hist == old.hist;
    let x0 = (c0, ev0, prog0);
    assert(pump_step(old.slots[x0.0].q, now, rnd, new.slots[x0.0].q, x0.1, x0.2));
}

/// HTTP/3 of a connection that had ended reads and answers nothing: the unit adds at most the client's Stateless Reset.
proof fn lemma_said_none(p: SpecQuicServer, q: SpecQuicServer, m: Seq<Act>, at: Option<(int, Seq<u8>)>)
    requires
        !(p.h3s.conn.v_phase_spec() is Open),
        !(q.h3s.conn.v_phase_spec() is Open),
    ensures
        forall|i: int| 0 <= i < said_acts(Some(p), q, m, at).len() ==> !takes_in(#[trigger] said_acts(Some(p), q, m, at)[i]),
{
}

/// With what HTTP/3 read.
proof fn lemma_then_said(u: Unit, a: Seq<Act>, m: Seq<Act>, xs: Seq<Act>, ended: bool)
    requires
        moved_so(u, a, m, ended),
        forall|i: int| 0 <= i < xs.len() ==> is_said(#[trigger] xs[i]),
        u is Transmit || u is Observe ==> xs == Seq::<Act>::empty(),
        ended ==> forall|i: int| 0 <= i < xs.len() ==> !takes_in(#[trigger] xs[i]),
    ensures
        a.is_prefix_of(m + xs),
        one_unit(m + xs, a.len() as int, ended),
        u is Transmit || u is Observe ==> forall|i: int| a.len() <= i < (m + xs).len() ==> !takes_in(#[trigger] (m + xs)[i]),
{
    let b = m + xs;
    let n = a.len() as int;
    assert(b.take(n) =~= m.take(n));
    if u is Transmit || u is Observe {
        assert(b =~= m);
        assert forall|i: int| n <= i < b.len() implies !takes_in(#[trigger] b[i]) by {
            assert(m[i] == b[i]);
        }
    } else {
        let at = choose|at: int| #[trigger] all_of(m, n, at);
        assert forall|i: int| n <= i < b.len() implies !(#[trigger] b[i] is Tick) && (dgram_of(b[i]) matches Some(x) ==> x == at) by {
            if i < m.len() {
                assert(b[i] == m[i]);
            } else {
                assert(is_said(xs[i - m.len()]));
            }
        }
        if ended {
            assert forall|i: int| n <= i < b.len() implies !takes_in(#[trigger] b[i]) by {
                if i < m.len() {
                    assert(b[i] == m[i]);
                } else {
                    assert(b[i] == xs[i - m.len()]);
                }
            }
        }
    }
}

/// What a unit adds to the life that slot `c` leads after it.
#[verifier::spinoff_prover]
pub proof fn lemma_slot_unit(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        crate::h3_run::stepped(old, u, new),
        crate::h3_run::worlds_on(old, u, new, w, w2),
        crate::h3_run::conns_on(old, u, new),
        w2.who.contains_key(c),
    ensures
        0 <= w2.who[c] < w2.ls.len(),
        ({
            let (a, b) = (crate::h3_run::acts_before(w, w2.who[c]), w2.ls[w2.who[c]].acts);
            &&& a.is_prefix_of(b)
            &&& one_unit(b, a.len() as int, old.slots.contains_key(c) && gone_quiet(old, c))
            &&& u is Transmit ==> forall|i: int| a.len() <= i < b.len() ==> !takes_in(#[trigger] b[i])
        }),
{
    reveal(crate::h3_run::stepped);
    assert(world_ok(old, w) && world_ok(new, w2) && w2 == acts_next(old, u, new, w)) by { reveal(crate::h3_run::worlds_on) }
    let (j, m) = (w2.who[c], moved_next(old, u, new, w));
    crate::h3_told::lemma_moved(old, u, new, w);
    crate::h3_run::lemma_who_in(new, w2, c);
    if u is Datagram {
        lemma_dgram_so(old, u, new, w, c);
    } else {
        lemma_moved_so(old, u, new, w, c);
    }
    let ended = old.slots.contains_key(c) && gone_quiet(old, c);
    let b = m.ls[j].acts;
    crate::h3_run::lemma_slot_after(old, u, new, w, w2, c, b);
    let xs = if u is Transmit || u is Observe { Seq::empty() } else { said_acts(conn_in(old, c), new.slots[c].q, b, taken_up(old, u, new)) };
    lemma_said_kind(conn_in(old, c), new.slots[c].q, b, taken_up(old, u, new));
    if ended && !(u is Transmit || u is Observe) {
        crate::h3_run::lemma_conns_at(old, u, new, c);
        assert(!(new.slots[c].q.h3s.conn.v_phase_spec() is Open)) by {
            reveal(crate::h3_run::went_on);
            crate::h3_run::lemma_open_before(old.slots[c].q, new.slots[c].q);
        }
        lemma_said_none(old.slots[c].q, new.slots[c].q, b, taken_up(old, u, new));
    }
    assert(b + Seq::<Act>::empty() =~= b);
    lemma_then_said(u, crate::h3_run::acts_before(w, j), b, xs, ended);
}

// =====================================================================================================================
// Along the run
// =====================================================================================================================

/// By the acts `a` of `l`, all it took in after a moment with nothing to end it came at once.
#[verifier::opaque]
pub open spec fn due(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    exists|n: int| 0 <= n <= a.len() && no_end(h, cfg, l, #[trigger] a.take(n)) && at_once(a, n)
}

proof fn lemma_due_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int)
    requires
        0 <= n <= a.len(),
        no_end(h, cfg, l, a.take(n)),
        at_once(a, n),
    ensures
        due(h, cfg, l, a),
{
    reveal(due);
}

/// It holds of a life that `l` grew to.
pub proof fn lemma_no_end_grows(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>)
    requires
        no_end(h, cfg, l, a),
        life_grows(l, m),
    ensures
        no_end(h, cfg, m, a),
{
    reveal(no_end);
    assert forall|x: Life| x.tp == m.tp && x.odcid == m.odcid && wrote_on(m, x) && tp_known(h, cfg, m.tp) implies !#[trigger] must_close(h, cfg, x, a) by {
        assert(l.out.contains_key(3) ==> m.out.contains_key(3) && l.out[3].is_prefix_of(m.out[3]));
        lemma_wrote_trans(l, m, x);
    }
}

/// More acts that take nothing in.
proof fn lemma_due_more(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        due(h, cfg, l, a),
        life_grows(l, m),
        a.is_prefix_of(b),
        forall|i: int| a.len() <= i < b.len() ==> !takes_in(#[trigger] b[i]),
    ensures
        due(h, cfg, m, b),
{
    reveal(due);
    let n = choose|n: int| 0 <= n <= a.len() && no_end(h, cfg, l, #[trigger] a.take(n)) && at_once(a, n);
    assert(b.take(n) =~= a.take(n)) by {
        assert(a =~= b.take(a.len() as int));
    }
    lemma_no_end_grows(h, cfg, l, m, a.take(n));
    assert(forall|i: int| 0 <= i < a.len() ==> #[trigger] b[i] == a[i]) by {
        assert(a =~= b.take(a.len() as int));
    }
    assert(at_once(b, n));
    lemma_due_at(h, cfg, m, b, n);
}

/// Each life that a slot leads.
#[verifier::opaque]
pub open spec fn all_due(h: Seq<Ev>, cfg: SpecConfig, w: World) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> due(h, cfg, w.ls[w.who[c]], w.ls[w.who[c]].acts)
}

/// Before each datagram that `l` sent, and each packet in error that it took.
pub open spec fn sent_due(h: Seq<Ev>, cfg: SpecConfig, l: Life, i: int) -> bool {
    l.acts[i] is Sent || l.acts[i] is Refused ==> due(h, cfg, l, l.acts.take(i))
}

#[verifier::opaque]
pub open spec fn lives_due(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|j: int, i: int| 0 <= j < ls.len() && 0 <= i < ls[j].acts.len() ==> #[trigger] sent_due(h, cfg, ls[j], i)
}

/// What a unit does, for the lives before and after.
#[verifier::opaque]
pub open spec fn unit_adds(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World) -> bool {
    &&& forall|c: ConnId| #[trigger] w2.who.contains_key(c) ==> {
        let (j, a, b) = (w2.who[c], crate::h3_run::acts_before(w, w2.who[c]), w2.ls[w2.who[c]].acts);
        &&& 0 <= j < w2.ls.len()
        &&& a.is_prefix_of(b) && one_unit(b, a.len() as int, old.slots.contains_key(c) && gone_quiet(old, c))
        &&& u is Transmit ==> forall|i: int| a.len() <= i < b.len() ==> !takes_in(#[trigger] b[i])
        &&& if old.slots.contains_key(c) { w.who.contains_key(c) && w.who[c] == j && 0 <= j < w.ls.len() } else { j >= w.ls.len() }
    }
    &&& grows(w.ls, w2.ls)
    // only a slot's life sends, and in a transmit
    &&& forall|j: int, i: int| 0 <= j < w2.ls.len() && crate::h3_run::acts_before(w, j).len() <= i < w2.ls[j].acts.len() && #[trigger] w2.ls[j].acts[i] is Sent
        ==> u is Transmit && j < w.ls.len() && exists|c: ConnId| #[trigger] w.who.contains_key(c) && w2.who.contains_key(c) && w.who[c] == j && w2.who[c] == j
    // and only a slot's life refuses a packet
    &&& forall|j: int, i: int| 0 <= j < w2.ls.len() && crate::h3_run::acts_before(w, j).len() <= i < w2.ls[j].acts.len() && #[trigger] w2.ls[j].acts[i] is Refused
        ==> exists|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j
}

/// The life of slot `c`, one unit on.
proof fn lemma_due_step(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_adds(old, u, new, w, w2),
        all_due(h, cfg, w),
        opens_fine(h, cfg, old, w),
        w2.who.contains_key(c),
    ensures
        due(h, cfg, w2.ls[w2.who[c]], w2.ls[w2.who[c]].acts),
{
    reveal(unit_adds);
    let j = w2.who[c];
    let (a, m) = (crate::h3_run::acts_before(w, j), w2.ls[j]);
    let n = a.len() as int;
    if !old.slots.contains_key(c) {
        assert(m.acts.take(0) =~= Seq::<Act>::empty());
        lemma_empty_end(h, cfg, m);
        lemma_due_at(h, cfg, m, m.acts, 0);
    } else {
        let l = w.ls[j];
        assert(life_grows(l, m));
        if gone_quiet(old, c) {
            assert(due(h, cfg, l, a)) by { reveal(all_due) }
            lemma_due_more(h, cfg, l, m, a, m.acts);
        } else {
            assert(no_end(h, cfg, l, a)) by { reveal(opens_fine) }
            lemma_no_end_grows(h, cfg, l, m, a);
            assert(m.acts.take(n) =~= a);
            lemma_due_at(h, cfg, m, m.acts, n);
        }
    }
}

/// Act `i` of life `j`, a datagram.
#[verifier::spinoff_prover]
proof fn lemma_sent_step(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int, i: int)
    requires
        unit_adds(old, u, new, w, w2),
        all_due(h, cfg, w),
        lives_due(h, cfg, w.ls),
        0 <= j < w2.ls.len(),
        0 <= i < w2.ls[j].acts.len(),
        w2.ls[j].acts[i] is Sent,
    ensures
        due(h, cfg, w2.ls[j], w2.ls[j].acts.take(i)),
{
    reveal(unit_adds);
    let (a, m) = (crate::h3_run::acts_before(w, j), w2.ls[j]);
    if j < w.ls.len() {
        assert(life_grows(w.ls[j], m));
        assert(a =~= m.acts.take(a.len() as int));
    }
    let b = m.acts.take(i);
    if i < a.len() {
        let l = w.ls[j];
        assert(l.acts[i] == m.acts[i]);
        assert(l.acts.take(i) =~= b);
        assert(sent_due(h, cfg, l, i)) by { reveal(lives_due) }
        lemma_due_more(h, cfg, l, m, b, b);
    } else {
        let l = w.ls[j];
        let c = choose|c: ConnId| #[trigger] w.who.contains_key(c) && w2.who.contains_key(c) && w.who[c] == j && w2.who[c] == j;
        assert(due(h, cfg, l, a)) by { reveal(all_due) }
        assert(b.take(a.len() as int) =~= a);
        assert forall|x: int| a.len() <= x < b.len() implies !takes_in(#[trigger] b[x]) by {
            assert(b[x] == m.acts[x]);
        }
        lemma_due_more(h, cfg, l, m, a, b);
    }
}

/// Act `i` of life `j`, a packet in error.
#[verifier::spinoff_prover]
proof fn lemma_refused_step(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int, i: int)
    requires
        unit_adds(old, u, new, w, w2),
        all_due(h, cfg, w),
        lives_due(h, cfg, w.ls),
        opens_fine(h, cfg, old, w),
        0 <= j < w2.ls.len(),
        0 <= i < w2.ls[j].acts.len(),
        w2.ls[j].acts[i] is Refused,
    ensures
        due(h, cfg, w2.ls[j], w2.ls[j].acts.take(i)),
{
    reveal(unit_adds);
    let (a, m) = (crate::h3_run::acts_before(w, j), w2.ls[j]);
    if j < w.ls.len() {
        assert(life_grows(w.ls[j], m));
        assert(a =~= m.acts.take(a.len() as int));
    }
    let b = m.acts.take(i);
    if i < a.len() {
        let l = w.ls[j];
        assert(l.acts[i] == m.acts[i]);
        assert(l.acts.take(i) =~= b);
        assert(sent_due(h, cfg, l, i)) by { reveal(lives_due) }
        lemma_due_more(h, cfg, l, m, b, b);
    } else {
        let c = choose|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j;
        let n = a.len() as int;
        assert(at_once(m.acts, n));
        assert(at_once(b, n));
        assert(b.take(n) =~= m.acts.take(n));
        if !old.slots.contains_key(c) {
            assert(a =~= Seq::<Act>::empty());
            assert(b.take(0) =~= Seq::<Act>::empty());
            lemma_empty_end(h, cfg, m);
            lemma_due_at(h, cfg, m, b, 0);
        } else {
            assert(takes_in(m.acts[i]));
            let l = w.ls[j];
            assert(no_end(h, cfg, l, a)) by { reveal(opens_fine) }
            lemma_no_end_grows(h, cfg, l, m, a);
            assert(b.take(n) =~= a);
            lemma_due_at(h, cfg, m, b, n);
        }
    }
}

/// The lives one unit on have the acts that the unit gave them.
pub proof fn lemma_filled_acts(run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        0 <= i < units.len(),
    ensures
        ({
            let (w1, w2) = (acts_next(run[i], units[i], run[i + 1], led_of(run, units, i).0), led_of(run, units, i + 1).0);
            w2.who == w1.who && w2.ls.len() == w1.ls.len() && forall|j: int| 0 <= j < w2.ls.len() ==> (#[trigger] w2.ls[j]).acts == w1.ls[j].acts
        }),
{
    reveal(led_next);
}

/// What a step of a run adds.
pub proof fn lemma_adds(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        unit_adds(run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0),
{
    hide(server_ok_run);
    let (old, u, new, w) = (run[i], units[i], run[i + 1], led_of(run, units, i).0);
    let w1 = acts_next(old, u, new, w);
    let w2 = led_of(run, units, i + 1).0;
    crate::h3_run::lemma_step_facts(h, cfg, run, units, i);
    lemma_step_of(h, cfg, run, units, i);
    lemma_filled_acts(run, units, i);
    lemma_adds_unit(h, cfg, old, u, new, led_of(run, units, i), led_of(run, units, i + 1), w1);
}

proof fn lemma_adds_unit(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, r: Led, r2: Led, w1: World)
    requires
        crate::h3_run::stepped(old, u, new),
        crate::h3_run::worlds_on(old, u, new, r.0, w1),
        crate::h3_run::conns_on(old, u, new),
        step_of(h, cfg, old, u, new, r, r2),
        r2.0.who == w1.who && r2.0.ls.len() == w1.ls.len() && forall|j: int| 0 <= j < r2.0.ls.len() ==> (#[trigger] r2.0.ls[j]).acts == w1.ls[j].acts,
    ensures
        unit_adds(old, u, new, r.0, r2.0),
{
    let (w, w2) = (r.0, r2.0);
    assert(grows(w.ls, w2.ls) && world_ok(old, w)) by { reveal(step_of) }
    assert(carried(w, w1) && w1 == acts_next(old, u, new, w)) by { reveal(crate::h3_run::worlds_on) }
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies ({
        let (j, a, b) = (w2.who[c], crate::h3_run::acts_before(w, w2.who[c]), w2.ls[w2.who[c]].acts);
        &&& 0 <= j < w2.ls.len()
        &&& a.is_prefix_of(b) && one_unit(b, a.len() as int, old.slots.contains_key(c) && gone_quiet(old, c))
        &&& u is Transmit ==> forall|i: int| a.len() <= i < b.len() ==> !takes_in(#[trigger] b[i])
        &&& if old.slots.contains_key(c) { w.who.contains_key(c) && w.who[c] == j && 0 <= j < w.ls.len() } else { j >= w.ls.len() }
    }) by {
        assert(w1.who.contains_key(c));
        lemma_slot_unit(old, u, new, w, w1, c);
        assert(w2.ls[w2.who[c]].acts == w1.ls[w2.who[c]].acts);
        crate::h3_run::lemma_who_in(old, w, c);
    }
    assert forall|j: int, i: int| 0 <= j < w2.ls.len() && crate::h3_run::acts_before(w, j).len() <= i < w2.ls[j].acts.len() && #[trigger] w2.ls[j].acts[i] is Sent
        implies u is Transmit && j < w.ls.len() && exists|c: ConnId| #[trigger] w.who.contains_key(c) && w2.who.contains_key(c) && w.who[c] == j && w2.who[c] == j by {
        lemma_sender(old, u, new, w, w1, j, i);
    }
    assert forall|j: int, i: int| 0 <= j < w2.ls.len() && crate::h3_run::acts_before(w, j).len() <= i < w2.ls[j].acts.len() && #[trigger] w2.ls[j].acts[i] is Refused
        implies exists|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j by {
        assert(w2.ls[j].acts == w1.ls[j].acts);
        lemma_refuser(old, u, new, w, w1, j, i);
        let c = choose|c: ConnId| #[trigger] w1.who.contains_key(c) && w1.who[c] == j;
        assert(w2.who.contains_key(c));
    }
    reveal(unit_adds);
}

/// Who sends.
#[verifier::spinoff_prover]
proof fn lemma_sender(old: SpecServer, u: Unit, new: SpecServer, w: World, w1: World, j: int, i: int)
    requires
        crate::h3_run::stepped(old, u, new),
        crate::h3_run::worlds_on(old, u, new, w, w1),
        0 <= j < w1.ls.len(),
        crate::h3_run::acts_before(w, j).len() <= i < w1.ls[j].acts.len(),
        w1.ls[j].acts[i] is Sent,
    ensures
        u is Transmit && j < w.ls.len() && exists|c: ConnId| #[trigger] w.who.contains_key(c) && w1.who.contains_key(c) && w.who[c] == j && w1.who[c] == j,
{
    reveal(crate::h3_run::stepped);
    reveal(crate::h3_run::worlds_on);
    let a = crate::h3_run::acts_before(w, j);
    if !(u is Transmit) {
        lemma_unit_silent(old, u, new, w);
        lemma_kept_acts(old, u, new, w, j);
        lemma_none_sent(a, w1.ls[j].acts, i);
    } else {
        lemma_moved(old, u, new, w);
        reveal(moved_next);
        let c = u->Transmit_slot;
        assert(old.slots.dom().contains(c));
        assert(w.who.dom().contains(c));
        assert(w.who.contains_key(c));
        if w.who[c] != j {
            assert(w1.ls[j].acts == w.ls[j].acts);
        }
        assert(w1.who.contains_key(c));
    }
}

/// Who refuses.
#[verifier::spinoff_prover]
proof fn lemma_refuser(old: SpecServer, u: Unit, new: SpecServer, w: World, w1: World, j: int, i: int)
    requires
        crate::h3_run::stepped(old, u, new),
        crate::h3_run::worlds_on(old, u, new, w, w1),
        0 <= j < w1.ls.len(),
        crate::h3_run::acts_before(w, j).len() <= i < w1.ls[j].acts.len(),
        w1.ls[j].acts[i] is Refused,
    ensures
        exists|c: ConnId| #[trigger] w1.who.contains_key(c) && w1.who[c] == j,
{
    reveal(crate::h3_run::stepped);
    reveal(crate::h3_run::worlds_on);
    let m = moved_next(old, u, new, w);
    lemma_moved(old, u, new, w);
    assert(said_on(m.ls[j], w1.ls[j]));
    assert(i < m.ls[j].acts.len() && m.ls[j].acts[i] == w1.ls[j].acts[i]);
    reveal(moved_next);
    assert forall|c: ConnId| old.slots.contains_key(c) implies w.who.contains_key(c) && 0 <= w.who[c] < w.ls.len() by {
        assert(old.slots.dom().contains(c));
        assert(w.who.dom().contains(c));
    }
    match u {
        Unit::Observe { e } => {
            assert(e is Clock ==> m.ls[j].acts.len() > 0 && crate::h3_run::acts_before(w, j) =~= m.ls[j].acts.take(crate::h3_run::acts_before(w, j).len() as int));
        },
        Unit::Datagram { .. } => {
            lemma_refuser_dgram(old, u, new, w, w1, j);
        },
        Unit::Pump { now, rnd } => {
            let c = pumped(old, u, new).0;
            lemma_pumped_step(old, u, new);
            crate::fed_once::lemma_pumped(old, u, new);
            assert(w.who.contains_key(c));
            assert(w.who[c] == j);
            assert(w1.who.contains_key(c));
        },
        Unit::Transmit { slot, now } => {
            lemma_sender_not(old, u, new, w, w1, j, i);
        },
        Unit::Slot { c } => {
            if !new.slots.contains_key(c) && w.who.contains_key(c) && w.who[c] == j {
                assert(m.ls[j].acts.take(crate::h3_run::acts_before(w, j).len() as int) =~= crate::h3_run::acts_before(w, j));
            }
        },
        _ => {},
    }
}

/// Of a datagram.
#[verifier::spinoff_prover]
proof fn lemma_refuser_dgram(old: SpecServer, u: Unit, new: SpecServer, w: World, w1: World, j: int)
    requires
        u is Datagram,
        world_ok(old, w),
        unit_ok(old, u, new),
        w1.who == moved_next(old, u, new, w).who,
        0 <= j < moved_next(old, u, new, w).ls.len(),
        crate::h3_run::acts_before(w, j) != moved_next(old, u, new, w).ls[j].acts,
    ensures
        exists|c: ConnId| #[trigger] w1.who.contains_key(c) && w1.who[c] == j,
{
    reveal(moved_next);
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    match shell_route(old, d, from) {
        SpecRoute::Existing(c) => {
            if old.slots.contains_key(c) && delivered(old, c, d, from, now, rnd, new) {
                assert(old.slots.dom().contains(c));
                assert(w.who.dom().contains(c));
                assert(w.who[c] == j);
                assert(w1.who.contains_key(c));
            }
        },
        SpecRoute::NewInitial => {
            if new.slots != old.slots {
                lemma_born_slot(old, u, new);
                assert(j == w.ls.len());
                assert(w1.who.contains_key(new_slot(old, new)));
            }
        },
        _ => {},
    }
}

/// A transmit adds only datagrams.
proof fn lemma_sender_not(old: SpecServer, u: Unit, new: SpecServer, w: World, w1: World, j: int, i: int)
    requires
        u is Transmit,
        w1 == acts_next(old, u, new, w),
        world_ok(old, w),
        unit_ok(old, u, new),
        0 <= j < w1.ls.len(),
        crate::h3_run::acts_before(w, j).len() <= i < w1.ls[j].acts.len(),
    ensures
        !(w1.ls[j].acts[i] is Refused),
{
    lemma_moved(old, u, new, w);
    reveal(moved_next);
    let c = u->Transmit_slot;
    assert(old.slots.dom().contains(c));
    assert(w.who.dom().contains(c));
    let a = crate::h3_run::acts_before(w, j);
    if w.who[c] != j {
        assert(w1.ls[j].acts == w.ls[j].acts);
    } else {
        let xs = sent_acts(old.hist.len() as int, old.slots[c].q, new.slots[c].q, new.hist.len() - old.hist.len(), crate::sealed::unit_gens(old, c, u->Transmit_now, new));
        assert(w1.ls[j].acts == a + xs);
        assert(w1.ls[j].acts[i] == xs[i - a.len()]);
    }
}

/// The acts before a unit begin those after it.
#[verifier::spinoff_prover]
pub proof fn lemma_kept_acts(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        0 <= j < acts_next(old, u, new, w).ls.len(),
    ensures
        crate::h3_run::acts_before(w, j).is_prefix_of(acts_next(old, u, new, w).ls[j].acts),
{
    let (m, b) = (moved_next(old, u, new, w), acts_next(old, u, new, w));
    lemma_moved(old, u, new, w);
    crate::h3_run::lemma_moved_unsaid(old, u, new, w);
    assert(said_on(m.ls[j], b.ls[j]));
}

/// At every view of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_due_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        all_due(h, cfg, led_of(run, units, k).0),
        lives_due(h, cfg, led_of(run, units, k).0.ls),
    decreases k,
{
    hide(server_ok_run);
    reveal(all_due);
    reveal(lives_due);
    if k > 0 {
        let i = k - 1;
        lemma_due_upto(h, cfg, run, units, i);
        lemma_opens_fine(h, cfg, run, units, i);
        lemma_adds(h, cfg, run, units, i);
        lemma_due_unit(h, cfg, run[i], units[i], run[k], led_of(run, units, i).0, led_of(run, units, k).0);
    }
}

proof fn lemma_due_unit(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        unit_adds(old, u, new, w, w2),
        all_due(h, cfg, w),
        opens_fine(h, cfg, old, w),
        lives_due(h, cfg, w.ls),
    ensures
        all_due(h, cfg, w2),
        lives_due(h, cfg, w2.ls),
{
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies due(h, cfg, w2.ls[w2.who[c]], w2.ls[w2.who[c]].acts) by {
        lemma_due_step(h, cfg, old, u, new, w, w2, c);
    }
    assert(all_due(h, cfg, w2)) by { reveal(all_due) }
    assert forall|j: int, i: int| 0 <= j < w2.ls.len() && 0 <= i < w2.ls[j].acts.len() implies #[trigger] sent_due(h, cfg, w2.ls[j], i) by {
        if w2.ls[j].acts[i] is Sent {
            lemma_sent_step(h, cfg, old, u, new, w, w2, j, i);
        }
        if w2.ls[j].acts[i] is Refused {
            lemma_refused_step(h, cfg, old, u, new, w, w2, j, i);
        }
    }
    reveal(lives_due);
}

// =====================================================================================================================
// The clause
// =====================================================================================================================

pub proof fn lemma_due_timely(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        due(h, cfg, l, a),
        wrote_on(l, l),
        tp_known(h, cfg, l.tp),
    ensures
        closed_promptly(h, cfg, l, a),
{
    hide(must_close);
    reveal(due);
    let n = choose|n: int| 0 <= n <= a.len() && no_end(h, cfg, l, #[trigger] a.take(n)) && at_once(a, n);
    reveal(no_end);
    assert(!must_close(h, cfg, l, a.take(n)));
}

/// `closes_timely` of a life each of whose datagrams is due.
proof fn lemma_life_timely(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        forall|i: int| 0 <= i < l.acts.len() ==> #[trigger] sent_due(h, cfg, l, i),
        wrote_on(l, l),
        tp_known(h, cfg, l.tp),
    ensures
        closes_timely(h, cfg, l),
        all_prompt(h, cfg, l),
{
    hide(closed_promptly);
    assert(all_prompt(h, cfg, l)) by {
        reveal(all_prompt);
        assert forall|n: int| 0 <= n < l.acts.len() && (#[trigger] l.acts[n]) is Sent implies closed_promptly(h, cfg, l, l.acts.take(n)) by {
            assert(sent_due(h, cfg, l, n));
            lemma_due_timely(h, cfg, l, l.acts.take(n));
        }
    }
    assert forall|n: int| 0 <= n < l.acts.len() implies ((#[trigger] l.acts[n]) matches Act::Sent { ps, .. } ==> dgram_timely(h, cfg, l, l.acts.take(n), ps)) by {
        if l.acts[n] is Sent {
            assert(sent_due(h, cfg, l, n));
            lemma_due_timely(h, cfg, l, l.acts.take(n));
        }
    }
}

/// Every datagram of the life went out at once with what it took in since a moment with nothing to end the connection.
#[verifier::opaque]
pub open spec fn all_prompt(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|n: int| 0 <= n < l.acts.len() && (#[trigger] l.acts[n]) is Sent ==> closed_promptly(h, cfg, l, l.acts.take(n))
}

/// `closes_timely` of every life of a run.
pub proof fn lemma_lift_timely(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= j < ls.len(),
    ensures
        closes_timely(h, cfg, ls[j]),
        all_prompt(h, cfg, ls[j]),
{
    hide(server_ok_run);
    lemma_due_upto(h, cfg, run, units, units.len() as int);
    assert(lives_due(h, cfg, ls)) by { reveal(lives_are) }
    crate::reasons::lemma_began(h, cfg, ls, j);
    crate::parted::lemma_lift_goaways(h, cfg, run, units, ls, j);
    assert(forall|i: int| 0 <= i < ls[j].acts.len() ==> #[trigger] sent_due(h, cfg, ls[j], i)) by { reveal(lives_due) }
    lemma_life_timely(h, cfg, ls[j]);
}

} // verus!

//! `master::rests` of `Duty::Echo`: at a wait of a client that stayed at one address, its one path has no PATH_CHALLENGE queued while a
//! PATH_RESPONSE may go (quic's `paths_out`), and each challenge opened and not answered is queued (`echo_from::echoes_named`). That is
//! said of the acts recovery's are woven into, so of those without them first (`open_echo`, which `strip` does not change).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::cut_run::*;
use crate::decided::*;
use crate::echo_from::{echoes_by, echoes_named, queued_at};
use crate::exact::*;
use crate::flushed::polls_end;
use crate::rest_held::lemma_cut_polls;
use crate::heard::*;
use crate::home::*;
use crate::home_ack::*;
use crate::home_pto::{lemma_seen_all, lemma_view_in, seen_all};
use crate::home_room::*;
use crate::home_rtt::*;
use crate::home_run::lemma_slot_zero;
use crate::slept::*;
use crate::used::*;
use crate::home_used::*;
use crate::master::*;
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use quic::api::recovery::MAX_RECORDS;
#[cfg(verus_keep_ghost)]
use quic::api_spec::echoes::to_echo;
use quictls::api_spec::qs_view::SpecQuicServer;
use quic::frame::SpecFrame;
use quic::route::ConnId;

verus! {

/// Some challenge with the data `y`, that the acts opened from `to`, has no PATH_RESPONSE sent there after it.
pub open spec fn open_echo(h: Seq<Ev>, a: Seq<Act>, to: Addr, y: Seq<u8>) -> bool
    decreases a.len(),
{
    a.len() > 0 && {
        ||| a.last() matches Act::Opened { at, p, .. } && ev_peer(h[at]) == to && p.frames.contains(SpecFrame::PathChallenge(y))
        ||| open_echo(h, a.drop_last(), to, y) && !(a.last() matches Act::Sent { at, ps, .. } && ev_peer(h[at]) == to && times_in(
            frames_of(0, ev_peer(h[at]), ps),
            SpecFrame::PathResponse(y),
        ) != 0)
    }
}

/// `master::owes_echo` of some act is one of these.
proof fn lemma_owes_open(h: Seq<Ev>, a: Seq<Act>, n: int, y: Seq<u8>)
    requires
        owes_echo(h, a, n, y),
    ensures
        open_echo(h, a, ev_peer(h[a[n]->Opened_at]), y),
    decreases a.len(),
{
    let q = a.drop_last();
    if n < q.len() {
        assert(q[n] == a[n]);
        assert(owes_echo(h, q, n, y)) by {
            assert forall|m: int| n < m < q.len() implies ((#[trigger] q[m]) matches Act::Sent { at, ps, .. } ==> ev_peer(h[at]) != ev_peer(
                h[q[n]->Opened_at]) || times_in(frames_of(0, ev_peer(h[at]), ps), SpecFrame::PathResponse(y)) == 0) by {
                assert(q[m] == a[m]);
            }
        }
        lemma_owes_open(h, q, n, y);
        assert(a.last() == a[a.len() - 1]);
    }
}

/// And each of these is `master::owes_echo` of some act.
proof fn lemma_open_owes(h: Seq<Ev>, a: Seq<Act>, to: Addr, y: Seq<u8>) -> (n: int)
    requires
        open_echo(h, a, to, y),
    ensures
        owes_echo(h, a, n, y),
        ev_peer(h[a[n]->Opened_at]) == to,
    decreases a.len(),
{
    let q = a.drop_last();
    if a.last() matches Act::Opened { at, p, .. } && ev_peer(h[at]) == to && p.frames.contains(SpecFrame::PathChallenge(y)) {
        a.len() - 1
    } else {
        let n = lemma_open_owes(h, q, to, y);
        assert(q[n] == a[n]);
        assert forall|m: int| n < m < a.len() implies ((#[trigger] a[m]) matches Act::Sent { at, ps, .. } ==> ev_peer(h[at]) != ev_peer(
            h[a[n]->Opened_at]) || times_in(frames_of(0, ev_peer(h[at]), ps), SpecFrame::PathResponse(y)) == 0) by {
            if m < q.len() {
                assert(q[m] == a[m]);
            }
        }
        n
    }
}

/// Recovery's acts neither open a challenge nor answer one.
proof fn lemma_open_strip(h: Seq<Ev>, a: Seq<Act>, to: Addr, y: Seq<u8>)
    ensures
        open_echo(h, a, to, y) == open_echo(h, strip(a), to, y),
    decreases a.len(),
{
    if a.len() > 0 {
        let q = a.drop_last();
        lemma_open_strip(h, q, to, y);
        if !is_rec(a.last()) {
            assert(strip(a).drop_last() =~= strip(q));
            assert(strip(a).last() == blank(a.last()));
        }
    }
}

/// While the handshake is complete and a packet number is left: no PATH_RESPONSE is owed where a full datagram may go. (Over a full table of
/// packets sent the glue closed instead: row echo-held-records.)
#[verifier::opaque]
pub open spec fn echoes_quiet(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    hs_complete(h, cfg, l, a) && !spent(h, cfg, l, a) ==> forall|n: int, y: Seq<u8>|
        #[trigger] owes_echo(h, a, n, y) ==> !may_reach(h, cfg, l, a, ev_peer(h[a[n]->Opened_at]))
}

/// The handshake is complete and a full datagram may go to `x`.
#[verifier::opaque]
pub open spec fn may_answer(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr) -> bool {
    &&& hs_complete(h, cfg, l, a)
    &&& room_on(h, cfg, l, a, x)
}

/// At the wait of unit `k`, by the history as it was then: a challenge of the acts `a` not answered is one of the slot's, on the path of
/// its address.
#[verifier::spinoff_prover]
proof fn lemma_queued_at_wait(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, n: int, y: Seq<u8>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        owes_echo(run[k].hist, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], n, y),
    ensures
        ({
            let a = whole_of(run, units, k)[led_of(run, units, k).0.who[c]];
            queued_at(run[k].slots[c].q.h3s.conn, run[k].slots[c].addrs, ev_peer(run[k].hist[a[n]->Opened_at]), y)
        }),
{
    hide(server_ok_run);
    let (w, s, g) = (led_of(run, units, k).0, run[k], run[k].hist);
    let j = w.who[c];
    let (a, b) = (whole_of(run, units, k)[j], w.ls[j].acts);
    let (r2, u2) = cut(run, units, k);
    crate::resting::lemma_cut_home(h, cfg, run, units, k, c, x);
    crate::resting::lemma_run_len(h, cfg, run, units);
    assert(run_ok(g, cfg, r2, u2)) by {
        reveal(server_ok_run);
    }
    crate::amps::lemma_amps_upto(g, cfg, r2, u2, k);
    assert(echoes_by(g, b, s.slots[c].q.h3s.conn, s.slots[c].addrs)) by {
        reveal(crate::amps::amps_told);
        assert(crate::amps::slot_amp(g, s, w, c));
        reveal(crate::amps::amp_told);
    }
    assert(0 <= j < w.ls.len()) by {
        lemma_view_in(h, cfg, run, units, k);
    }
    lemma_wholes_upto(h, cfg, run, units, k, k);
    assert(strip(a) == strip(b)) by {
        reveal(wholes);
    }
    let to = ev_peer(g[a[n]->Opened_at]);
    lemma_owes_open(g, a, n, y);
    lemma_open_strip(g, a, to, y);
    lemma_open_strip(g, b, to, y);
    let m = lemma_open_owes(g, b, to, y);
    reveal(echoes_by);
    reveal(echoes_named);
}

/// What the waiting slot's poll left, of the server's run.
#[verifier::spinoff_prover]
proof fn lemma_echo_wait(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        crate::settled::slot_counted(run[k], c),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        ({
            let q = run[k].slots[c].q;
            &&& q.h3s.conn.v_paths_out()
            &&& q.h3s.conn.rs == Some(q.h3s.conn.ld.now_state().v)
            &&& !quic::api::recovery::rec_has_backlog(q.h3s.conn.ld.now_state().v)
            &&& crate::dropped::slot_sound(q)
            &&& crate::slot_paths::slot_on_paths(run[k].slots[c])
        }),
{
    hide(server_ok_run);
    let q = run[k].slots[c].q;
    crate::resting::lemma_cut_home(h, cfg, run, units, k, c, x);
    crate::resting::lemma_queue_empty(h, cfg, run, units, k, c);
    assert(run[k].slots.contains_key(c) && crate::dropped::slot_sound(run[k].slots[c].q)) by {
        reveal(crate::settled::slot_counted);
        reveal(crate::settled::slot_sent);
    }
    crate::slept::lemma_view_slot(h, cfg, run, units, k, c);
    crate::rest_held::lemma_done_at(q, run[k], c);
    assert(crate::dropped::slot_sound(q)) by {
        reveal(crate::settled::slot_counted);
        reveal(crate::settled::slot_sent);
    }
    assert(q.h3s.conn.v_paths_out()) by {
        reveal(crate::settled::slot_counted);
        reveal(crate::settled::slot_sent);
        reveal(crate::settled::owes_none);
        assert(crate::settled::owes_none(q));
    }
}

/// A client that stayed at one address: its challenges came from there, and it has no other path.
#[verifier::spinoff_prover]
proof fn lemma_echo_path(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr, n: int, y: Seq<u8>)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        owes_echo(h, whole_of(run, units, k)[led_of(run, units, k).0.who[c]], n, y),
    ensures
        ev_peer(h[whole_of(run, units, k)[led_of(run, units, k).0.who[c]][n]->Opened_at]) == x,
        one_addr(run[k].slots[c].addrs, 0, x),
{
    hide(server_ok_run);
    let j = led_of(run, units, k).0.who[c];
    let (l, a, s) = (ls[j], whole_of(run, units, k)[j], run[k].slots[c]);
    lemma_seen_all(h, cfg, ls, run, units, k, c, x);
    assert(one_addr(s.addrs, 0, x) && homebody(h, a, x)) by {
        reveal(seen_all);
        reveal(stands);
    }
    assert(home_act(h, a[n], x)) by {
        reveal(homebody);
    }
}

/// Duty::Echo at a wait.
#[verifier::spinoff_prover]
pub proof fn lemma_echo_quiet_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        polls_end(run, units, 0, units.len() as int),
        0 <= k < units.len(),
        crate::settled::slot_counted(run[k], c),
        units[k] is Observe,
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
    ensures
        echoes_quiet(run[k].hist, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]]),
{
    hide(server_ok_run);
    let (g, j) = (run[k].hist, led_of(run, units, k).0.who[c]);
    let (l, a) = (ls[j], whole_of(run, units, k)[j]);
    reveal(echoes_quiet);
    if hs_complete(g, cfg, l, a) && !spent(g, cfg, l, a) {
        assert forall|n: int, y: Seq<u8>| #[trigger] owes_echo(g, a, n, y) implies !may_reach(g, cfg, l, a, ev_peer(g[a[n]->Opened_at])) by {
            if may_reach(g, cfg, l, a, ev_peer(g[a[n]->Opened_at])) {
                assert(room_on(g, cfg, l, a, ev_peer(g[a[n]->Opened_at])));
                lemma_echo_owed_not(h, cfg, run, units, ls, k, c, x, n, y);
            }
        }
    }
}

/// At the wait the client's one path has nothing queued.
#[verifier::spinoff_prover]
proof fn lemma_echo_gone_wait(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        polls_end(run, units, 0, units.len() as int),
        0 <= k < units.len(),
        crate::settled::slot_counted(run[k], c),
        units[k] is Observe,
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        ({
            let j = led_of(run, units, k).0.who[c];
            let (g, a) = (run[k].hist, whole_of(run, units, k)[j]);
            &&& may_answer(g, cfg, ls[j], a, x)
        }),
        ({
            let v = run[k].slots[c].q.h3s.conn.ld.now_state().v;
            v.space_count[0] + v.space_count[1] + v.space_count[2] < MAX_RECORDS
        }),
    ensures
        run[k].slots[c].q.h3s.conn.paths.paths.path(0).responses.len() == 0,
{
    hide(server_ok_run);
    let (r2, u2) = cut(run, units, k);
    crate::resting::lemma_cut_home(h, cfg, run, units, k, c, x);
    crate::resting::lemma_run_len(h, cfg, run, units);
    lemma_cut_polls(run, units, k);
    lemma_echo_wait(h, cfg, run, units, k, c, x);
    lemma_echoes_gone_at(run[k].hist, cfg, ls, r2, u2, k, c, x);
}

/// A PATH_RESPONSE queued at a wait leaves a record free: over a full table the glue had closed (row echo-held-records).
#[verifier::spinoff_prover]
proof fn lemma_echo_records(q: SpecQuicServer, p: quic::datagram::PathId, y: Seq<u8>)
    requires
        crate::settled::owes_none(q),
        crate::dropped::slot_sound(q),
        q.h3s.conn.v_phase_spec() is Open,
        !quic::api::recovery::rec_has_backlog(q.h3s.conn.ld.now_state().v),
        to_echo(q.h3s.conn, p, y),
    ensures
        ({
            let v = q.h3s.conn.ld.now_state().v;
            v.space_count[0] + v.space_count[1] + v.space_count[2] < MAX_RECORDS
        }),
{
    let c = q.h3s.conn;
    crate::home_road::lemma_slot_inv(q);
    reveal(crate::settled::owes_none);
    reveal(quic::api_spec::road::road_ok);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(c, p);
    assert(quic::conn::owed_ch(c, p) > 0);
    assert(quic::conn::table_counted(c));
}

#[verifier::spinoff_prover]
proof fn lemma_echo_owed_not(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, x: Addr, n: int, y: Seq<u8>)
    requires
        server_ok_run(h, cfg, run, units),
        polls_end(run, units, 0, units.len() as int),
        0 <= k < units.len(),
        crate::settled::slot_counted(run[k], c),
        units[k] is Observe,
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        ({
            let j = led_of(run, units, k).0.who[c];
            let (g, a) = (run[k].hist, whole_of(run, units, k)[j]);
            &&& hs_complete(g, cfg, ls[j], a)
            &&& owes_echo(g, a, n, y)
            &&& room_on(g, cfg, ls[j], a, ev_peer(g[a[n]->Opened_at]))
        }),
    ensures
        false,
{
    hide(server_ok_run);
    let s = run[k].slots[c];
    let (r2, u2) = cut(run, units, k);
    crate::resting::lemma_cut_home(h, cfg, run, units, k, c, x);
    assert(crate::dropped::slot_sound(run[k].slots[c].q) && run[k].slots.contains_key(c)) by {
        reveal(crate::settled::slot_counted);
        reveal(crate::settled::slot_sent);
    }
    crate::slept::lemma_view_slot(h, cfg, run, units, k, c);
    lemma_echo_path(run[k].hist, cfg, ls, r2, u2, k, c, x, n, y);
    assert(may_answer(run[k].hist, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]], x)) by {
        reveal(may_answer);
    }
    lemma_queued_at_wait(h, cfg, run, units, k, c, x, n, y);
    let p = choose|p: quic::datagram::PathId| #[trigger] s.addrs.contains_key(p) && s.addrs[p] == x && to_echo(s.q.h3s.conn, p, y);
    lemma_echo_wait(h, cfg, run, units, k, c, x);
    assert(crate::settled::owes_none(s.q)) by {
        reveal(crate::settled::slot_counted);
        reveal(crate::settled::slot_sent);
    }
    lemma_echo_records(s.q, p, y);
    lemma_echo_gone_wait(h, cfg, run, units, ls, k, c, x);
    assert(p == 0);
}

/// What room the acts leave is room loss recovery has.
#[verifier::spinoff_prover]
proof fn lemma_echo_room(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        polls_end(run, units, 0, units.len() as int),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        !quic::api::recovery::rec_has_backlog(run[k].slots[c].q.h3s.conn.ld.now_state().v),
        ({
            let j = led_of(run, units, k).0.who[c];
            let a = whole_of(run, units, k)[j];
            &&& may_answer(h, cfg, ls[j], a, x)
        }),
    ensures
        ({
            let v = run[k].slots[c].q.h3s.conn.ld.now_state().v;
            &&& v.cc[0].bytes_in_flight + quic::datagram::MAX_DATAGRAM <= v.cc[0].cwnd
            &&& v.burst_sent + quic::datagram::MAX_DATAGRAM <= quic::api::recovery::BURST
        }),
{
    hide(server_ok_run);
    let (w, fs, s) = (led_of(run, units, k).0, whole_of(run, units, k), run[k].slots[c]);
    let j = w.who[c];
    let (l, a, r) = (ls[j], fs[j], s.q.h3s.conn.ld);
    reveal(may_answer);
    lemma_view_weighs(h, cfg, ls, run, units, k, c, x);
    lemma_view_in(h, cfg, run, units, k);
    lemma_met_upto(h, cfg, ls, run, units, k, j, x);
    assert(r.now_state().v.burst_sent <= burst_most(h, a)) by {
        reveal(view_met);
        reveal(slot_met);
        reveal(crate::home_full::stands_met);
    }
}

/// The queue of the client's one path is empty, where a full datagram may go there.
#[verifier::spinoff_prover]
proof fn lemma_echoes_gone_at(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        polls_end(run, units, 0, units.len() as int),
        0 <= k <= units.len(),
        tps_as(led_of(run, units, k).0, ls),
        led_of(run, units, k).0.who.contains_key(c),
        run[k].slots[c].q.h3s.conn.v_phase_spec() is Open,
        stayed(h, led_of(run, units, k).0, led_of(run, units, k).0.who[c], x),
        run[k].slots[c].q.h3s.conn.v_paths_out(),
        run[k].slots[c].q.h3s.conn.rs == Some(run[k].slots[c].q.h3s.conn.ld.now_state().v),
        !quic::api::recovery::rec_has_backlog(run[k].slots[c].q.h3s.conn.ld.now_state().v),
        crate::dropped::slot_sound(run[k].slots[c].q),
        crate::slot_paths::slot_on_paths(run[k].slots[c]),
        ({
            let j = led_of(run, units, k).0.who[c];
            let a = whole_of(run, units, k)[j];
            &&& may_answer(h, cfg, ls[j], a, x)
        }),
        ({
            let v = run[k].slots[c].q.h3s.conn.ld.now_state().v;
            v.space_count[0] + v.space_count[1] + v.space_count[2] < MAX_RECORDS
        }),
    ensures
        run[k].slots[c].q.h3s.conn.paths.paths.path(0).responses.len() == 0,
{
    hide(server_ok_run);
    let q = run[k].slots[c].q;
    assert(hs_complete(h, cfg, ls[led_of(run, units, k).0.who[c]], whole_of(run, units, k)[led_of(run, units, k).0.who[c]])) by {
        reveal(may_answer);
    }
    crate::home_road::lemma_view_phase(h, cfg, ls, run, units, k, c, x);
    crate::home_road::lemma_view_road(h, cfg, ls, run, units, k, c, x);
    crate::home_road::lemma_slot_inv(q);
    lemma_echo_room(h, cfg, ls, run, units, k, c, x);
    lemma_slot_zero();
    quic::api_spec::road::lemma_echoes_gone(q.h3s.conn);
}

} // verus!

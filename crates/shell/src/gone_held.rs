//! `master::gone_ok` of a connection whose close was held back: the client had yet to prove its address, a packet brought a reason to close that the
//! server need not act on (`may_close`), and the limit of RFC 9000 §8.1 had no room for the CONNECTION_CLOSE (`shut_unsaid`). What the statement
//! asks of the close is that it did not fit (`!close_fits`); what is said here of the history (`closed_held`) says nothing of the limit: the close
//! never went, the address was never proved, and the client sent nothing after the datagram with that packet. That the bytes did not allow it is
//! proved (carryover e5-deadlines): the clock read that found the close held back (`gone::holds_back`) found the path short of room, the path counted as sent what the acts
//! sent (`amps`), and as received no less than what the statement counts (`amps_named`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{amp_told, amps_told, path_counts, lemma_amps_upto, slot_amp};
use crate::amps_low::home_recv;
use crate::amps_named::{counted_le, counted_within, home_is, lemma_from_counted, lemma_named_counted, lemma_slot_home, lemma_view_hist};
use crate::exact::*;
use crate::gone::*;
use crate::gone_closed::lemma_home_stays;
use crate::gone_told::*;
#[cfg(verus_keep_ghost)]
use crate::gone_lift::lift_from;
use crate::heard::*;
use crate::heard_step::*;
use crate::idled::lemma_idled;
use crate::home::*;
use crate::home_rtt::*;
use crate::home_run::*;
use crate::lives::*;
use crate::master::handshake::*;
use crate::master::opened::*;
use crate::master::*;
use crate::slept::lemma_stayed_at;
use crate::slot_paths::{lemma_slots_on_paths, slot_on_paths, slots_on_paths};
use crate::strip::*;
use crate::theorem::*;
use crate::woven::*;
use crate::wrote::*;
use quic::amp::{lacks_room, recv_sum, sent_sum, validated_in};
use quic::api_spec::conn_paths::conn_paths;
use quic::api_spec::conn_view::SpecConn;
use quic::api_spec::path_heard::tr;
use quic::conn::CLOSE_DATAGRAM_MAX;
use quic::datagram::PathId;
use quictls::api_spec::qs_view::SpecQuicServer;
use quic::payload::PacketKind;
use quic::route::ConnId;

verus! {

// =====================================================================================================================
// The statement
// =====================================================================================================================

/// From the address `x`, no datagram of the client's came after the one with the packet of act `s`, as of the last clock read; and they are not
/// more than a counter holds.
pub open spec fn silent_after(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: int, x: Addr) -> bool {
    a[s] matches Act::Opened { at, .. } && (last_tick(a) matches Some(t) && bytes_from(h, cfg, l, t as nat, x) <= bytes_from(h, cfg, l, (at + 1) as nat, x)
        && bytes_from(h, cfg, l, (at + 1) as nat, x) <= u64::MAX / 4)
}

/// Act `s` of `a`, the last thing an open connection did, opened a packet with a reason that the server may close for, the first of its datagram
/// (`took_last`). No datagram went since, the close none at all; nothing else had ended the connection; the client never proved the address the
/// connection is on (`current_path`, the one address of a client that stayed) and sent nothing more from there. The packet's frames give no shorter period than the whole packet (`ended_for`).
pub open spec fn held_close_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, s: int) -> bool {
    &&& took_last(a, s)
    &&& exists|app: bool, c: u64| #[trigger] may_close(h, cfg, l, a.take(s + 1), app, c)
    &&& forall|i: int| s < i < a.len() ==> !((#[trigger] a[i]) is Sent)
    &&& !end_told(h, a, at) && !asked_ever(h, a)
    &&& ended_for(h, cfg, l, a.take(s + 1), false) >= kept_for(h, cfg, l, a.take(s + 1), false)
    &&& time_of(h, a) < u64::MAX
    &&& !validated(h, a, current_path(h, cfg, l, a))
    &&& silent_after(h, cfg, l, a, s, current_path(h, cfg, l, a))
}

/// A close of ours that the limit of §8.1 held back from a client that had yet to prove its address, and no other ground of a drop
/// (carryover e5-deadlines).
pub open spec fn closed_held(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int) -> bool {
    exists|s: int| #[trigger] held_close_at(h, cfg, l, a, at, s)
}

// =====================================================================================================================
// The two lives: with loss recovery's acts and without
// =====================================================================================================================

pub(crate) proof fn lemma_same_born(t: Life, z: Life)
    requires
        same_life(t, z),
        t.acts.len() > 0,
    ensures
        born(z) == born(t),
{
    reveal(same_life);
    lemma_strip_first(t.acts);
    lemma_strip_first(z.acts);
}

proof fn lemma_strip_first(a: Seq<Act>)
    requires
        starts(a),
        a.len() > 0,
    ensures
        strip(a).len() > 0,
        strip(a)[0] == blank(a[0]),
    decreases a.len(),
{
    reveal_with_fuel(strip, 2);
    if a.len() > 1 {
        lemma_strip_first(a.drop_last());
    }
}

/// What the statement counts for the whole life is counted for the same life without loss recovery's acts.
proof fn lemma_bytes_blind(h: Seq<Ev>, cfg: SpecConfig, t: Life, z: Life, n: nat, x: Addr)
    requires
        same_life(t, z),
        life_timed(h, t),
        life_timed(h, z),
        born(t) == born(z),
    ensures
        bytes_from(h, cfg, z, n, x) <= bytes_from(h, cfg, t, n, x),
    decreases n,
{
    if n > 0 && n <= h.len() {
        lemma_bytes_blind(h, cfg, t, z, (n - 1) as nat, x);
        if let Ev::Recv { bytes, .. } = h[n - 1] {
            if let Some(c) = dcid_of(bytes) {
                if names(h, cfg, z, n - 1, c) {
                    if names_first(h, cfg, z, n - 1, c) {
                        crate::blind::lemma_blind_names_first(h, cfg, t, z, n - 1, c);
                    } else {
                        crate::blind::lemma_blind_names(h, t, z, n - 1, c);
                    }
                }
            }
        }
    }
}

proof fn lemma_sent_blind(h: Seq<Ev>, a: Seq<Act>, x: Addr)
    ensures
        bytes_to(h, strip(a), x) == bytes_to(h, a, x),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_sent_blind(h, a.drop_last(), x);
        if !is_rec(a.last()) {
            assert(strip(a).drop_last() =~= strip(a.drop_last()));
            assert(strip(a).last() == blank(a.last()));
        } else {
            assert(strip(a) =~= strip(a.drop_last()));
        }
    }
}

proof fn lemma_sent_mono(h: Seq<Ev>, f: Seq<Act>, z: Seq<Act>, x: Addr)
    requires
        f.is_prefix_of(z),
    ensures
        bytes_to(h, f, x) <= bytes_to(h, z, x),
    decreases z.len(),
{
    if f.len() < z.len() {
        assert(f.is_prefix_of(z.drop_last()));
        lemma_sent_mono(h, f, z.drop_last(), x);
    } else {
        assert(f =~= z);
    }
}

// =====================================================================================================================
// The view that found the close held back
// =====================================================================================================================

/// The addresses of the slot's paths are of datagrams of the life's.
proof fn lemma_all_at(h: Seq<Ev>, s: SpecServer, w: World, c: ConnId, j: int, x: Addr)
    requires
        crate::gone_told::addrs_came(h, s, w),
        w.who.contains_key(c) && w.who[c] == j,
        stayed(h, w, j, x),
    ensures
        forall|q: PathId| #[trigger] s.slots[c].addrs.contains_key(q) ==> s.slots[c].addrs[q] == x,
{
    reveal(stayed);
    let m = s.slots[c].addrs;
    assert forall|q: PathId| #[trigger] m.contains_key(q) implies m[q] == x by {
        assert(crate::gone_told::came_from(h, w.owner, j, m[q])) by {
            reveal(crate::gone_told::addrs_came);
        }
        let at = choose|at: int| #[trigger] w.owner.contains_key(at) && w.owner[at] == j && 0 <= at < h.len() && h[at] is Recv && ev_peer(h[at]) == m[q];
    }
}

/// A connection whose paths all go to `x`, with no room for a CONNECTION_CLOSE on the one it sends on.
proof fn lemma_only_path(v: SpecConn, m: Map<PathId, Addr>, x: Addr)
    requires
        quic::api::conn::conn_inv(v),
        m.dom() == conn_paths(v),
        crate::slot_paths::addrs_apart(m),
        forall|q: PathId| #[trigger] m.contains_key(q) ==> m[q] == x,
        v.v_budget_at(v.paths.paths.active_spec()) < CLOSE_DATAGRAM_MAX,
    ensures
        m.contains_key(0) && m[0] == x,
        lacks_room(tr(v.paths.paths, 0), CLOSE_DATAGRAM_MAX as nat),
        v.paths.paths.has(0),
{
    let g = v.paths.paths;
    quic::api_spec::conn_paths::lemma_conn_paths(v);
    assert(g.wf());
    g.lemma_wf();
    let e = g.active_spec();
    assert(m.dom().contains(e));
    assert(e == 0);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_budget_at(v, v.paths.paths.active_spec());
    g.lemma_lacks_room(0, CLOSE_DATAGRAM_MAX as nat);
    assert(g.ever(0));
}

/// Every path of the slot goes to where the life stayed: so there is but one, the first, and the server sends on it.
#[verifier::spinoff_prover]
proof fn lemma_one_path(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, p: int, c: ConnId, j: int, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= p < units.len(),
        run[p].slots.contains_key(c),
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        0 <= j < led_of(run, units, p).0.ls.len(),
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        holds_back(run[p], units[p], c),
    ensures
        ({
            let v = run[p].slots[c].q.h3s.conn;
            &&& run[p].slots[c].addrs.contains_key(0) && run[p].slots[c].addrs[0] == x
            &&& lacks_room(tr(v.paths.paths, 0), CLOSE_DATAGRAM_MAX as nat)
            &&& v.paths.paths.has(0)
        }),
{
    hide(server_ok_run);
    lemma_run_len(h, cfg, run, units);
    let (s, w) = (run[p], led_of(run, units, p).0);
    let v = s.slots[c].q.h3s.conn;
    assert(unit_ok(s, units[p], run[p + 1]));
    assert(quic::api::conn::conn_inv(v)) by {
        reveal(crate::settled::clocked_ok);
        reveal(crate::dropped::slots_sound);
        reveal(crate::dropped::slot_sound);
    }
    lemma_apart(h, cfg, run, units, p, c);
    let m = s.slots[c].addrs;
    lemma_slots_on_paths(h, cfg, run, units, p);
    assert(slot_on_paths(s.slots[c])) by {
        reveal(slots_on_paths);
    }
    lemma_stayed_at(h, cfg, run, units, ls, p, units.len() as int, j, x);
    lemma_addrs_upto(h, cfg, run, units, p);
    lemma_all_at(h, s, w, c, j, x);
    lemma_only_path(v, m, x);
}

proof fn lemma_amp_gives(h: Seq<Ev>, o: Map<int, int>, j: int, n: int, a: Seq<Act>, q: SpecQuicServer, m: Map<PathId, Addr>)
    requires
        amp_told(h, o, j, n, a, q, m),
        m.contains_key(0),
    ensures
        bytes_to(h, a, m[0]) == sent_sum(tr(q.h3s.conn.paths.paths, 0)),
{
    reveal(amp_told);
    assert(path_counts(h, o, j, n, a, tr(q.h3s.conn.paths.paths, 0), m[0]));
}

/// The slot's paths at a view: their addresses apart, and what the first counted as sent.
#[verifier::spinoff_prover]
proof fn lemma_apart(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, p: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= p < units.len(),
        led_of(run, units, p).0.who.contains_key(c),
        run[p].slots.contains_key(c),
    ensures
        crate::slot_paths::addrs_apart(run[p].slots[c].addrs),
        run[p].slots[c].addrs.contains_key(0),
        bytes_to(h, led_of(run, units, p).0.ls[led_of(run, units, p).0.who[c]].acts, run[p].slots[c].addrs[0])
            == sent_sum(tr(run[p].slots[c].q.h3s.conn.paths.paths, 0)),
{
    hide(server_ok_run);
    lemma_run_len(h, cfg, run, units);
    lemma_amps_upto(h, cfg, run, units, p);
    let w = led_of(run, units, p).0;
    assert(slot_amp(h, run[p], w, c)) by {
        reveal(amps_told);
    }
    lemma_slots_on_paths(h, cfg, run, units, p);
    assert(slot_on_paths(run[p].slots[c]) && crate::slot_paths::addrs_apart(run[p].slots[c].addrs)) by {
        reveal(slots_on_paths);
    }
    lemma_amp_gives(h, w.owner, w.who[c], run[p].hist.len() as int, w.ls[w.who[c]].acts, run[p].slots[c].q, run[p].slots[c].addrs);
}

proof fn lemma_run_len(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>)
    requires
        server_ok_run(h, cfg, run, units),
    ensures
        run.len() == units.len() + 1,
{
}

/// The life began with a datagram of the history.
#[verifier::spinoff_prover]
proof fn lemma_born_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        ts == led_of(run, units, units.len() as int).0.ls,
        0 <= j < ts.len(),
    ensures
        ts[j].acts.len() > 0,
        0 <= born(ts[j]) < h.len() && h[born(ts[j])] is Recv,
{
    hide(server_ok_run);
    let n = units.len() as int;
    lemma_run_len(h, cfg, run, units);
    let (s, w) = (run[n], led_of(run, units, n).0);
    lemma_led_heard(h, cfg, run, units, n);
    assert(life_told(s.hist, s.cfg, ts[j])) by {
        reveal(heard_ok);
    }
    crate::once::lemma_born_of(s.hist, s.cfg, ts[j]);
    crate::taken::lemma_prefix(h, cfg, run, units, n);
    assert(s.hist[born(ts[j])] == h[born(ts[j])]);
}

/// The path counted as received at least what the statement counts for the life through event `n`.
#[verifier::spinoff_prover]
proof fn lemma_view_recv(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, p: int, c: ConnId, j: int, x: Addr, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        0 <= p <= units.len(),
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        0 <= j < ts.len(),
        ticks_ok(h, ts[j]),
        born(ts[j]) < run[p].hist.len(),
        crate::amps_low::counting(run[p].slots[c].q),
        run[p].slots[c].addrs.contains_key(0) && run[p].slots[c].addrs[0] == x,
        0 <= n <= run[p].hist.len(),
    ensures
        bytes_from(h, cfg, ts[j], n as nat, x) <= recv_sum(tr(run[p].slots[c].q.h3s.conn.paths.paths, 0)),
        ev_peer(h[born(ts[j])]) == x,
{
    hide(server_ok_run);
    lemma_run_len(h, cfg, run, units);
    let w = led_of(run, units, p).0;
    let len = run[p].hist.len() as int;
    lemma_born_at(h, cfg, run, units, ts, j);
    lemma_slot_home(h, cfg, run, units, ts, p, j, c);
    let home = ev_peer(h[born(ts[j])]);
    assert(home == x) by {
        reveal(home_is);
    }
    lemma_named_counted(h, cfg, run, units, ts, p, j, w.owner, len, x, n);
    lemma_from_counted(h, cfg, run, units, p, c, ts[j], j, w, len, x, n);
    reveal(counted_within);
}

// =====================================================================================================================
// The limit had no room
// =====================================================================================================================

/// The acts at the view hold the packet of act `s` of the later `a`.
#[verifier::spinoff_prover]
proof fn lemma_in_view(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, p: int, i: int, c: ConnId, j: int, a: Seq<Act>, s: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= p < i <= units.len(),
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        holds_back(run[p], units[p], c),
        strip(a) == strip(led_of(run, units, i).0.ls[j].acts),
        0 <= s < a.len() && a[s] is Opened,
    ensures
        0 <= a[s]->Opened_at < run[p].hist.len(),
        exists|v: int| 0 <= v < led_of(run, units, p).0.ls[j].acts.len() && (#[trigger] led_of(run, units, p).0.ls[j].acts[v]) is Opened
            && led_of(run, units, p).0.ls[j].acts[v]->Opened_at == a[s]->Opened_at,
{
    hide(server_ok_run);
    let (b, f) = (led_of(run, units, p).0.ls[j].acts, led_of(run, units, i).0.ls[j].acts);
    lemma_held_after(h, cfg, run, units, p, i, c);
    lemma_led_heard(h, cfg, run, units, p);
    crate::recs::lemma_owned_in(run[p], led_of(run, units, p).0, j);
    lemma_quiet_holds(h, run[p].hist, b, f, a, s);
}

proof fn lemma_quiet_holds(h: Seq<Ev>, hp: Seq<Ev>, b: Seq<Act>, f: Seq<Act>, a: Seq<Act>, s: int)
    requires
        quiet_since(b, f),
        crate::recs::acts_in(hp, b),
        strip(a) == strip(f),
        0 <= s < a.len() && a[s] is Opened,
    ensures
        0 <= a[s]->Opened_at < hp.len(),
        exists|v: int| 0 <= v < b.len() && (#[trigger] b[v]) is Opened && b[v]->Opened_at == a[s]->Opened_at,
{
    reveal(quiet_since);
    let v = lemma_place(f, a, s);
    assert(blank(f[v]) == blank(a[s]));
    assert(f[v] is Opened && f[v]->Opened_at == a[s]->Opened_at);
    assert(live_act(f[v]));
    assert(v < b.len());
    assert(b[v] == f[v]) by {
        assert(b.is_prefix_of(f));
    }
    assert(takes(b[v], a[s]->Opened_at));
}

/// Three times what came is less than what went and a CONNECTION_CLOSE more.
proof fn lemma_no_room(t: Seq<quic::amp::AmpEv>, to: nat, from: nat)
    requires
        lacks_room(t, CLOSE_DATAGRAM_MAX as nat),
        sent_sum(t) <= to,
        from <= recv_sum(t),
        from <= u64::MAX / 4,
    ensures
        !(to + CLOSE_DATAGRAM_MAX <= 3 * from),
{
}

/// The close did not fit: the slot was found held back at view `p`, on its first path, however the client moved; `ts` are the lives, `z` the
/// whole one.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_unfit(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, p: int, i: int, c: ConnId,
    j: int, x: Addr, s: int, pa: PathId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ts.len(),
        ticks_ok(h, ts[j]),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        0 <= p < i < units.len(),
        stays(run, c, p, i),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        holds_back(run[p], units[p], c),
        // the server holds the close back on a path of the connection's, which goes to `x`
        run[p].slots[c].addrs.contains_key(pa) && run[p].slots[c].addrs[pa] == x,
        lacks_room(tr(run[p].slots[c].q.h3s.conn.paths.paths, pa), CLOSE_DATAGRAM_MAX as nat),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        strip(ls[j].acts.drop_last()) == strip(led_of(run, units, i).0.ls[j].acts),
        0 <= s < ls[j].acts.drop_last().len(),
        ls[j].acts.drop_last()[s] is Opened,
        !validated(h, ls[j].acts.drop_last(), x),
        silent_after(h, cfg, ls[j], ls[j].acts.drop_last(), s, x),
    ensures
        last_tick(ls[j].acts.drop_last()) matches Some(t) && !close_fits(h, cfg, ls[j], ls[j].acts.drop_last(), t as nat, x),
{
    hide(server_ok_run);
    lemma_run_len(h, cfg, run, units);
    let (z, a) = (ls[j], ls[j].acts.drop_last());
    let o = a[s]->Opened_at;
    let t = last_tick(a)->0;
    lemma_who_back(h, cfg, run, units, p, i, c);
    assert(run[p].slots.contains_key(c));
    assert(j < led_of(run, units, p).0.ls.len()) by {
        lemma_led_heard(h, cfg, run, units, p);
        reveal(world_ok);
    }
    lemma_in_view(h, cfg, run, units, p, i, c, j, a, s);
    lemma_born_at(h, cfg, run, units, ts, j);
    assert(born(ts[j]) < run[p].hist.len()) by {
        lemma_born_before(h, cfg, run, units, ts, p, i, c, j);
    }
    assert(bytes_from(h, cfg, z, t as nat, x) <= bytes_from(h, cfg, z, (o + 1) as nat, x) && bytes_from(h, cfg, z, (o + 1) as nat, x) <= u64::MAX / 4);
    lemma_slot_home(h, cfg, run, units, ts, p, j, c);
    let home = ev_peer(h[born(ts[j])]);
    crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, p);
    let slot = run[p].slots[c];
    assert(crate::slot_paths::slot_on_paths(slot) && crate::slot_paths::addrs_apart(slot.addrs)) by {
        reveal(crate::slot_paths::slots_on_paths);
    }
    assert(slot.addrs.contains_key(0) && slot.addrs[0] == home) by {
        reveal(home_is);
    }
    assert(slot.q.h3s.conn.paths.paths.has(pa)) by {
        quic::api_spec::conn_paths::lemma_conn_paths(slot.q.h3s.conn);
        assert(slot.addrs.dom().contains(pa));
    }
    if x == home {
        assert(pa == 0);
        lemma_unfit_count(h, cfg, run, units, ts, z, p, c, j, x, a, t as nat, o);
    } else {
        lemma_unfit_later(h, cfg, run, units, ts, z, p, i, c, j, x, a, t as nat, o, pa);
    }
}

/// `lemma_unfit_count` at an address other than the one the life began at.
#[verifier::spinoff_prover]
proof fn lemma_unfit_later(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, z: Life, p: int, i: int, c: ConnId, j: int,
    x: Addr, a: Seq<Act>, t: nat, o: int, pa: PathId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        0 <= j < ts.len(),
        ticks_ok(h, ts[j]),
        ts[j].acts.len() > 0,
        same_life(ts[j], z),
        life_timed(h, ts[j]),
        life_timed(h, z),
        born(ts[j]) == born(z),
        0 <= born(ts[j]) < h.len() && h[born(ts[j])] is Recv,
        ev_peer(h[born(ts[j])]) != x,
        z.acts == whole_of(run, units, units.len() as int)[j],
        z.acts.len() > 0 && z.acts.last() is Gone,
        a == z.acts.drop_last(),
        0 <= p < i <= units.len(),
        p < units.len(),
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        j < led_of(run, units, p).0.ls.len(),
        run[p].slots.contains_key(c),
        holds_back(run[p], units[p], c),
        crate::amps_low::counting(run[p].slots[c].q),
        born(ts[j]) < run[p].hist.len(),
        strip(a) == strip(led_of(run, units, i).0.ls[j].acts),
        0 <= o < run[p].hist.len(),
        run[p].slots[c].addrs.contains_key(pa) && run[p].slots[c].addrs[pa] == x,
        run[p].slots[c].q.h3s.conn.paths.paths.has(pa),
        lacks_room(tr(run[p].slots[c].q.h3s.conn.paths.paths, pa), CLOSE_DATAGRAM_MAX as nat),
        !validated(h, a, x),
        bytes_from(h, cfg, z, t, x) <= bytes_from(h, cfg, z, (o + 1) as nat, x),
        bytes_from(h, cfg, z, (o + 1) as nat, x) <= u64::MAX / 4,
    ensures
        !close_fits(h, cfg, z, a, t, x),
{
    hide(server_ok_run);
    hide(bytes_from);
    let tr0 = tr(run[p].slots[c].q.h3s.conn.paths.paths, pa);
    let b = led_of(run, units, p).0.ls[j].acts;
    lemma_view_hist(h, cfg, run, units, p);
    let f = crate::later_room::lemma_path_has(h, cfg, run, units, p, c, j, pa);
    assert(crate::later_room::came_since(h, a, x, o, f)) by {
      reveal(crate::later_room::came_since);
      assert forall|v: int| 0 <= v < a.len() implies ((#[trigger] a[v]) matches Act::Opened { at, .. } ==> ev_peer(h[at]) == x && at <= o ==> f <= at) by {
        if a[v] is Opened {
            lemma_in_view(h, cfg, run, units, p, i, c, j, a, v);
            let y = choose|y: int| 0 <= y < b.len() && (#[trigger] b[y]) is Opened && b[y]->Opened_at == a[v]->Opened_at;
            assert(b[y] is Opened);
        }
      }
    }
    let q = crate::later_room::lemma_close_from(h, cfg, z, a, t, x);
    crate::later_room::lemma_later_from(h, cfg, run, units, ts, z, p, c, j, pa, x, a, t, o, f, q);
    crate::later_room::lemma_close_bounded(h, cfg, z, a, t, x, q, recv_sum(tr0), bytes_from(h, cfg, z, (o + 1) as nat, x));
    lemma_sent_upto(h, cfg, run, units, p, j, z, x);
    lemma_unfit_room(h, cfg, z, a, t, x, tr0, bytes_from(h, cfg, z, (o + 1) as nat, x));
}

/// A path with no room for the close, which counted as received what the statement counts and as sent no more, leaves the statement's
/// count none.
#[verifier::spinoff_prover]
proof fn lemma_unfit_room(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat, x: Addr, t: Seq<quic::amp::AmpEv>, m: nat)
    requires
        !validated(h, a, x),
        lacks_room(t, CLOSE_DATAGRAM_MAX as nat),
        sent_sum(t) <= bytes_to(h, a, x),
        crate::later_room::close_within(h, cfg, l, a, n, x, recv_sum(t), m),
        m <= u64::MAX / 4,
    ensures
        !close_fits(h, cfg, l, a, n, x),
{
    reveal(crate::later_room::close_within);
    lemma_no_room(t, bytes_to(h, a, x), bytes_close(h, cfg, l, a, n, x));
}

/// The counts of `lemma_unfit`, at the view: what came by the last clock read is no more than what came through the packet's datagram,
/// which the path counted.
#[verifier::spinoff_prover]
proof fn lemma_unfit_count(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, z: Life, p: int, c: ConnId, j: int, x: Addr,
    a: Seq<Act>, t: nat, o: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        0 <= j < ts.len(),
        ticks_ok(h, ts[j]),
        ts[j].acts.len() > 0,
        same_life(ts[j], z),
        life_timed(h, ts[j]),
        life_timed(h, z),
        z.acts == whole_of(run, units, units.len() as int)[j],
        z.acts.len() > 0 && z.acts.last() is Gone,
        a == z.acts.drop_last(),
        0 <= p < units.len(),
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        j < led_of(run, units, p).0.ls.len(),
        run[p].slots.contains_key(c),
        crate::amps_low::counting(run[p].slots[c].q),
        born(ts[j]) < run[p].hist.len(),
        0 <= o < run[p].hist.len(),
        run[p].slots[c].addrs.contains_key(0) && run[p].slots[c].addrs[0] == x,
        lacks_room(tr(run[p].slots[c].q.h3s.conn.paths.paths, 0), CLOSE_DATAGRAM_MAX as nat),
        !validated(h, a, x),
        bytes_from(h, cfg, z, t, x) <= bytes_from(h, cfg, z, (o + 1) as nat, x),
        bytes_from(h, cfg, z, (o + 1) as nat, x) <= u64::MAX / 4,
    ensures
        !close_fits(h, cfg, z, a, t, x),
{
    hide(server_ok_run);
    lemma_apart(h, cfg, run, units, p, c);
    let tr0 = tr(run[p].slots[c].q.h3s.conn.paths.paths, 0);
    assert(born(ts[j]) == born(z)) by {
        lemma_same_born(ts[j], z);
    }
    lemma_view_recv(h, cfg, run, units, ts, p, c, j, x, o + 1);
    lemma_bytes_blind(h, cfg, ts[j], z, (o + 1) as nat, x);
    lemma_sent_upto(h, cfg, run, units, p, j, z, x);
    lemma_unfit_home(h, cfg, z, a, t, x, tr0);
}

/// At the address the life began at, a path with no room for the close leaves the statement's count none.
#[verifier::spinoff_prover]
proof fn lemma_unfit_home(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat, x: Addr, t: Seq<quic::amp::AmpEv>)
    requires
        x == ev_peer(h[born(l)]),
        !validated(h, a, x),
        lacks_room(t, CLOSE_DATAGRAM_MAX as nat),
        sent_sum(t) <= bytes_to(h, a, x),
        bytes_from(h, cfg, l, n, x) <= recv_sum(t),
        bytes_from(h, cfg, l, n, x) <= u64::MAX / 4,
    ensures
        !close_fits(h, cfg, l, a, n, x),
{
    assert(bytes_close(h, cfg, l, a, n, x) == bytes_since(h, cfg, l, a, n, x));
    assert(bytes_since(h, cfg, l, a, n, x) <= bytes_from(h, cfg, l, n, x));
    lemma_no_room(t, bytes_to(h, a, x), bytes_from(h, cfg, l, n, x));
}

/// The life was born by the view.
proof fn lemma_born_before(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, p: int, i: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ts),
        0 <= p <= units.len(),
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        0 <= j < led_of(run, units, p).0.ls.len(),
    ensures
        born(ts[j]) < run[p].hist.len(),
{
    hide(server_ok_run);
    let w = led_of(run, units, p).0;
    lemma_led_heard(h, cfg, run, units, p);
    crate::named::lemma_later(h, cfg, run, units, p, units.len() as int);
    reveal(lives_are);
    assert(ticks_ok(run[p].hist, w.ls[j])) by {
        reveal(world_ok);
    }
    assert(life_grows(w.ls[j], ts[j])) by {
        reveal(crate::named::later);
    }
    assert(ts[j].acts.take(w.ls[j].acts.len() as int)[0] == w.ls[j].acts[0]);
}

/// What the acts of the view sent there, the whole life's acts sent too.
#[verifier::spinoff_prover]
proof fn lemma_sent_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, p: int, j: int, z: Life, x: Addr)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= p <= units.len(),
        0 <= j < led_of(run, units, p).0.ls.len(),
        z.acts == whole_of(run, units, units.len() as int)[j],
        z.acts.len() > 0 && z.acts.last() is Gone,
    ensures
        bytes_to(h, led_of(run, units, p).0.ls[j].acts, x) <= bytes_to(h, z.acts.drop_last(), x),
{
    hide(server_ok_run);
    let n = units.len() as int;
    let fs = whole_of(run, units, p);
    lemma_wholes_upto(h, cfg, run, units, p, p);
    assert(0 <= j < fs.len() && strip(fs[j]) == strip(led_of(run, units, p).0.ls[j].acts)) by {
        reveal(wholes);
    }
    lemma_wholes_upto(h, cfg, run, units, p, n);
    assert(fs[j].is_prefix_of(z.acts));
    lemma_sent_blind(h, fs[j], x);
    lemma_sent_blind(h, led_of(run, units, p).0.ls[j].acts, x);
    lemma_sent_mono(h, fs[j], z.acts, x);
    assert(z.acts.drop_last().is_prefix_of(z.acts));
    assert(bytes_to(h, z.acts, x) == bytes_to(h, z.acts.drop_last(), x));
}

// =====================================================================================================================
// Why the slot was Closed
// =====================================================================================================================

/// What `end_told` says of the acts without loss recovery's it says of the whole ones, and so of what was asked and of the time.
proof fn lemma_acts_as(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, at: int)
    requires
        starts(a) && starts(b),
        strip(a) == strip(b),
    ensures
        end_told(h, b, at) ==> end_told(h, a, at),
        asked_ever(h, b) ==> asked_ever(h, a),
        time_of(h, a) == time_of(h, b),
{
    if end_told(h, b, at) {
        crate::blind_gone::lemma_rest_told(h, b, a, at);
    }
    lemma_blind(h, a);
    lemma_blind(h, b);
}

/// The slot that was dropped at view `i` was either found held back before, or its timer ran out by itself from an open connection.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_why_closed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, i: int, c: ConnId, j: int, a: Seq<Act>)
    requires
        run_told(h, cfg, run, units, ts),
        one_clock(h),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        run[i].slots[c].q.h3s.conn.v_phase_spec() is Closed,
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        0 <= j < led_of(run, units, i).0.ls.len(),
        starts(a) && starts(led_of(run, units, i).0.ls[j].acts),
        strip(a) == strip(led_of(run, units, i).0.ls[j].acts),
        !end_told(h, a, run[i].hist.len() as int),
        !asked_ever(h, a),
        time_of(h, a) < u64::MAX,
    ensures
        held_since(run, units, i, c) || exists|m: int| #[trigger] timed_slot(run, units, m, i, c),
{
    hide(server_ok_run);
    let (s, w) = (run[i], led_of(run, units, i).0);
    let q = s.slots[c].q;
    let at = s.hist.len() as int;
    let b = w.ls[j].acts;
    assert(run_ok(h, cfg, run, units) && server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    lemma_run_len(h, cfg, run, units);
    lemma_over(h, cfg, run, units, i, c);
    let y = since(run, units, i, c);
    assert(over_told(s.hist, s.last_now, y, q.h3s.conn)) by {
        reveal(state_told);
    }
    lemma_acts_as(h, a, b, at);
    if y.held {
    } else if y.timed {
        lemma_why_timed(h, cfg, run, units, ts, i, c);
    } else {
        lemma_now(h, cfg, run, units, i, c, j);
        assert(logged_end(s.hist, q)) by {
            reveal(logged_end);
        }
        lemma_why_logs(h, cfg, run, units, i, c, j);
    }
}

proof fn lemma_now(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= units.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
    ensures
        time_of(h, led_of(run, units, i).0.ls[j].acts) == run[i].last_now,
{
    hide(server_ok_run);
    lemma_idled(h, cfg, run, units, i);
    reveal(crate::idled::idled_at);
}

/// The connection `q` logged what ended it, the history being `t`.
#[verifier::opaque]
pub open spec fn logged_end(t: Seq<Ev>, q: SpecQuicServer) -> bool {
    let c = q.h3s.conn;
    closed_sent(c) || peer_end(c) || token_end(t, c) || retire_end(c) || quic::api_spec::numbered::spent_all(c.out_log)
}

/// Of a connection whose logs are the acts, and have an end, the acts have it.
#[verifier::spinoff_prover]
proof fn lemma_life_end(h: Seq<Ev>, s: SpecServer, l: Life, q: SpecQuicServer, at: int)
    requires
        crate::client_reset::life_like(h, s, l, q),
        0 <= at <= h.len(),
        logged_end(h.take(at), q),
    ensures
        end_told(h, l.acts, at),
{
    reveal(logged_end);
    lemma_logs_as(h, s, l, q);
    lemma_logs_gone(h, l.acts, at, q.h3s.conn);
}

/// Without a close held back or a timer, the connection's logs have the end.
#[verifier::spinoff_prover]
proof fn lemma_why_logs(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        run[i].slots.contains_key(c),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        logged_end(run[i].hist, run[i].slots[c].q),
    ensures
        end_told(h, led_of(run, units, i).0.ls[j].acts, run[i].hist.len() as int),
{
    hide(server_ok_run);
    lemma_run_len(h, cfg, run, units);
    lemma_hist(h, cfg, run, units, i);
    crate::client_reset::lemma_view_told(h, cfg, run, units, i, c);
    lemma_life_end(h, run[i], led_of(run, units, i).0.ls[j], run[i].slots[c].q, run[i].hist.len() as int);
}

proof fn lemma_hist(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < run.len(),
    ensures
        run[i].hist.len() <= h.len(),
        run[i].hist == h.take(run[i].hist.len() as int),
{
    crate::taken::lemma_prefix(h, cfg, run, units, i);
}
/// A timer that closed it: by a path that failed, which the acts show was asked; or by itself, from an open connection.
#[verifier::spinoff_prover]
proof fn lemma_why_timed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, i: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ts),
        0 <= i < units.len(),
        timed_since(run, units, i, c),
    ensures
        asked_ever(h, led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts) || exists|m: int| #[trigger] timed_slot(run, units, m, i, c),
{
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    lemma_run_len(h, cfg, run, units);
    let m = choose|m: int| 0 <= m < i && stays(run, c, m, i) && #[trigger] times_out(run[m], units[m], run[m + 1], c);
    if path_out(run[m], units[m], c) {
        lemma_ever_told(h, cfg, run, units, ts, m, i, c);
    } else {
        assert(timed_slot(run, units, m, i, c));
    }
}

// =====================================================================================================================
// The clause
// =====================================================================================================================

/// What `gone_took` leaves of such a packet: the wait for the client ran out, or a closing period, from no later than the packet.
proof fn lemma_held_took(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: int)
    requires
        l.acts.len() > 0 && l.acts.last() is Gone,
        crate::gone_first::took_whole(h, cfg, l),
        held_close_at(h, cfg, l, l.acts.drop_last(), l.acts.last()->Gone_at, s),
    ensures
        ({
            let a = l.acts.drop_last();
            ||| time_of(h, a.take(s + 1)) + ended_for(h, cfg, l, a.take(s + 1), false) <= time_of(h, a)
            ||| exists|n: int| #[trigger] waited_at(h, cfg, l, a, n)
            ||| exists|n: int| #[trigger] lasted_at(h, cfg, l, a, n)
        }),
{
    let (a, at) = (l.acts.drop_last(), l.acts.last()->Gone_at);
    assert(took_last(a, s));
    assert(crate::gone_first::took_far(a, s));
    reveal(end_told);
}

/// A period as long as the whole packet's, from the packet on, was over.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_held_time(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: int, n: int)
    requires
        one_clock(h),
        crate::gone_idle::clocked(h, l),
        l.acts.len() > 1,
        crate::gone_closed::stays(h, cfg, l, l.acts.drop_last(), s + 1),
        0 <= s < n <= l.acts.len() - 1,
        forall|v: int| s + 1 <= v < l.acts.len() - 1 ==> !live_act(#[trigger] l.acts.drop_last()[v]) && !(l.acts.drop_last()[v] is Tls),
        lasted_at(h, cfg, l, l.acts.drop_last(), n),
    ensures
        time_of(h, l.acts.drop_last().take(s + 1)) + kept_for(h, cfg, l, l.acts.drop_last().take(s + 1), false) <= time_of(h, l.acts.drop_last()),
{
    let a = l.acts.drop_last();
    crate::gone_closed::lemma_kept_stays(h, cfg, l, a, s + 1, n);
    crate::gone_idle::lemma_time_on(h, l, s + 1, n);
    assert(a.take(s + 1) =~= l.acts.take(s + 1));
    assert(a.take(n) =~= l.acts.take(n));
}

/// What `took_last` leaves after the packet.
pub(crate) proof fn lemma_quiet_after(a: Seq<Act>, s: int)
    requires
        took_last(a, s),
        forall|i: int| s < i < a.len() ==> !((#[trigger] a[i]) is Sent),
    ensures
        forall|v: int| s + 1 <= v < a.len() ==> !live_act(#[trigger] a[v]) && !(a[v] is Tls),
        forall|v: int| s + 1 <= v < a.len() ==> !((#[trigger] a[v]) is Opened) && !(a[v] is Sent),
        forall|n: int| 0 <= n <= a.len() && !#[trigger] works_on(a, n) ==> s < n,
{
    assert forall|v: int| s + 1 <= v < a.len() implies !live_act(#[trigger] a[v]) && !(a[v] is Tls) && !(a[v] is Opened) && !(a[v] is Sent) by {
        assert(!heard_act(a[v]));
        if live_act(a[v]) {
            assert(works_on(a, s + 1));
        }
    }
    assert(live_act(a[s]));
    assert forall|n: int| 0 <= n <= a.len() && !#[trigger] works_on(a, n) implies s < n by {
        if n <= s {
            assert(works_on(a, n));
        }
    }
}

/// With the close found not to fit where the connection is, and the road from the packet on, the three ways `gone_took` leaves it give the
/// clause.
#[verifier::spinoff_prover]
proof fn lemma_held_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: int)
    requires
        one_clock(h),
        crate::gone_idle::clocked(h, l),
        crate::gone_closed::stays(h, cfg, l, l.acts.drop_last(), s + 1),
        l.acts.len() > 0 && l.acts.last() is Gone,
        crate::gone_first::took_whole(h, cfg, l),
        held_close_at(h, cfg, l, l.acts.drop_last(), l.acts.last()->Gone_at, s),
        last_tick(l.acts.drop_last()) matches Some(t) && !close_fits(h, cfg, l, l.acts.drop_last(), t as nat, current_path(h, cfg, l, l.acts.drop_last())),
    ensures
        gone_ok(h, cfg, l, l.acts.drop_last()),
{
    let a = l.acts.drop_last();
    if exists|n: int| #[trigger] waited_at(h, cfg, l, a, n) {
        let n = choose|n: int| #[trigger] waited_at(h, cfg, l, a, n);
        lemma_held_waited(h, cfg, l, s, n);
    } else {
        lemma_held_over(h, cfg, l, s);
        lemma_held_unsaid(h, cfg, l, s);
    }
}

/// Where the client was not waited out, a period as long as the whole packet's was over, from the packet on.
#[verifier::spinoff_prover]
proof fn lemma_held_over(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: int)
    requires
        one_clock(h),
        crate::gone_idle::clocked(h, l),
        crate::gone_closed::stays(h, cfg, l, l.acts.drop_last(), s + 1),
        l.acts.len() > 0 && l.acts.last() is Gone,
        crate::gone_first::took_whole(h, cfg, l),
        held_close_at(h, cfg, l, l.acts.drop_last(), l.acts.last()->Gone_at, s),
        !exists|n: int| #[trigger] waited_at(h, cfg, l, l.acts.drop_last(), n),
    ensures
        l.acts.len() > 1,
        0 < s < l.acts.drop_last().len(),
        exists|app: bool, c: u64| #[trigger] may_close(h, cfg, l, l.acts.drop_last().take(s + 1), app, c),
        forall|v: int| s + 1 <= v < l.acts.len() - 1 ==> !((#[trigger] l.acts.drop_last()[v]) is Opened) && !(l.acts.drop_last()[v] is Sent),
        time_of(h, l.acts.drop_last().take(s + 1)) + kept_for(h, cfg, l, l.acts.drop_last().take(s + 1), false) <= time_of(h, l.acts.drop_last()),
{
    hide(kept_for);
    let a = l.acts.drop_last();
    lemma_held_took(h, cfg, l, s);
    assert(took_last(a, s) && 0 < s < a.len());
    lemma_quiet_after(a, s);
    if exists|n: int| #[trigger] lasted_at(h, cfg, l, a, n) {
        let n = choose|n: int| #[trigger] lasted_at(h, cfg, l, a, n);
        assert(0 <= n <= a.len() && !works_on(a, n));
        assert(s < n);
        assert(forall|v: int| s + 1 <= v < l.acts.len() - 1 ==> !live_act(#[trigger] a[v]) && !(a[v] is Tls));
        lemma_held_time(h, cfg, l, s, n);
    }
}

/// The wait for the client ran out, after the packet.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_held_waited(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: int, n: int)
    requires
        one_clock(h),
        crate::gone_idle::clocked(h, l),
        crate::gone_closed::stays(h, cfg, l, l.acts.drop_last(), s + 1),
        l.acts.len() > 0 && l.acts.last() is Gone,
        took_last(l.acts.drop_last(), s),
        forall|i: int| s < i < l.acts.drop_last().len() ==> !((#[trigger] l.acts.drop_last()[i]) is Sent),
        waited_at(h, cfg, l, l.acts.drop_last(), n),
    ensures
        gone_ok(h, cfg, l, l.acts.drop_last()),
{
    let a = l.acts.drop_last();
    lemma_quiet_after(a, s);
    assert(0 <= n <= a.len() && !works_on(a, n));
    assert(s < n);
    crate::gone_closed::lemma_waited_stays(h, cfg, l, s, n);
}

pub(crate) proof fn lemma_held_unsaid(h: Seq<Ev>, cfg: SpecConfig, l: Life, s: int)
    requires
        l.acts.len() > 1,
        0 < s < l.acts.drop_last().len(),
        exists|app: bool, c: u64| #[trigger] may_close(h, cfg, l, l.acts.drop_last().take(s + 1), app, c),
        forall|v: int| s + 1 <= v < l.acts.len() - 1 ==> !((#[trigger] l.acts.drop_last()[v]) is Opened) && !(l.acts.drop_last()[v] is Sent),
        time_of(h, l.acts.drop_last().take(s + 1)) + kept_for(h, cfg, l, l.acts.drop_last().take(s + 1), false) <= time_of(h, l.acts.drop_last()),
        last_tick(l.acts.drop_last()) matches Some(t) && !close_fits(h, cfg, l, l.acts.drop_last(), t as nat, current_path(h, cfg, l, l.acts.drop_last())),
    ensures
        gone_ok(h, cfg, l, l.acts.drop_last()),
{
    let a = l.acts.drop_last();
    assert(shut_unsaid(h, cfg, l, a, s + 1)) by {
        reveal(shut_unsaid);
    }
}

/// A connection that may have moved, its close held back: the premises are the road from that packet on, and that the close did not fit
/// where the connection is by the last clock read (at one address the run shows it, `lemma_unfit`). `took_whole` has no excuse for a packet
/// that has us retire IDs, which `gone_took` of several addresses has (`gone_paths_took`): that packet with a close held back is open.
#[verifier::spinoff_prover]
pub proof fn lemma_moved_held(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        one_clock(h),
        crate::gone_idle::clocked(h, l),
        l.acts.len() > 0 && l.acts.last() is Gone,
        crate::gone_first::took_whole(h, cfg, l),
        closed_held(h, cfg, l, l.acts.drop_last(), l.acts.last()->Gone_at),
        forall|s: int| #[trigger] held_close_at(h, cfg, l, l.acts.drop_last(), l.acts.last()->Gone_at, s) ==> crate::gone_closed::stays(h, cfg, l, l.acts.drop_last(), s + 1),
        last_tick(l.acts.drop_last()) matches Some(t) && !close_fits(h, cfg, l, l.acts.drop_last(), t as nat, current_path(h, cfg, l, l.acts.drop_last())),
    ensures
        gone_ok(h, cfg, l, l.acts.drop_last()),
{
    let (a, at) = (l.acts.drop_last(), l.acts.last()->Gone_at);
    let s = choose|s: int| #[trigger] held_close_at(h, cfg, l, a, at, s);
    lemma_held_ok(h, cfg, l, s);
}

/// The slot was found holding the close back.
#[verifier::spinoff_prover]
proof fn lemma_held_back(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int,
    c: ConnId, s: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        0 <= j < ts.len(),
        ticks_ok(h, ts[j]),
        same_life(ts[j], ls[j]),
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        crate::gone_first::took_whole(h, cfg, ls[j]),
        held_close_at(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at, s),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i).0.who[c] == j,
        strip(ls[j].acts.drop_last()) == strip(led_of(run, units, i).0.ls[j].acts),
        held_since(run, units, i, c),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    hide(server_ok_run);
    let l = ls[j];
    let a = l.acts.drop_last();
    assert(took_last(a, s));
    crate::gone_closed::lemma_before(h, l, x);
    assert(current_path(h, cfg, l, a) == x) by {
        crate::home::lemma_home_path(h, cfg, l, a, x);
    }
    let p = choose|p: int| 0 <= p < i && stays(run, c, p, i) && #[trigger] holds_back(run[p], units[p], c);
    assert(run[p].slots.contains_key(c) && led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j
        && j < led_of(run, units, p).0.ls.len()) by {
        lemma_who_back(h, cfg, run, units, p, i, c);
        lemma_led_heard(h, cfg, run, units, p);
        reveal(world_ok);
    }
    lemma_one_path(h, cfg, run, units, ls, p, c, j, x);
    lemma_unfit(h, cfg, run, units, ts, ls, p, i, c, j, x, s, 0);
    lemma_home_stays(h, cfg, l, a, s + 1, x);
    lemma_held_ok(h, cfg, l, s);
}

/// Of the whole life of a connection to `x` whose close was held back: `ts` are the lives, `ls` the same whole.
#[verifier::spinoff_prover]
pub proof fn lemma_gone_held(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr)
    requires
        run_told(h, cfg, run, units, ts),
        ts == led_of(run, units, units.len() as int).0.ls,
        tps_as(led_of(run, units, units.len() as int).0, ls),
        0 <= j < ts.len(),
        same_life(ts[j], ls[j]),
        ls[j].acts == whole_of(run, units, units.len() as int)[j],
        life_timed(h, ts[j]),
        life_timed(h, ls[j]),
        ticks_ok(h, ts[j]),
        stayed(h, led_of(run, units, units.len() as int).0, j, x),
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        ls[j].acts.len() > 0 && ls[j].acts.last() is Gone,
        crate::gone_first::took_whole(h, cfg, ls[j]),
        closed_held(h, cfg, ls[j], ls[j].acts.drop_last(), ls[j].acts.last()->Gone_at),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    hide(server_ok_run);
    assert(server_ok_run(h, cfg, run, units)) by {
        reveal(run_told);
    }
    lemma_run_len(h, cfg, run, units);
    let l = ls[j];
    let (a, at) = (l.acts.drop_last(), l.acts.last()->Gone_at);
    let s = choose|s: int| #[trigger] held_close_at(h, cfg, l, a, at, s);
    let (i, c) = crate::gone_lift::lemma_lift_from(h, cfg, run, units, ts, ls, j, x);
    assert(server_ok_run(h, cfg, run, units) && run_ok(h, cfg, run, units) && lives_are(run, units, ts)) by {
        reveal(run_told);
    }
    reveal(crate::gone_lift::lift_from);
    let a0 = led_of(run, units, i).0.ls[j].acts;
    assert(at == run[i].hist.len() as int);
    assert(strip(a) == strip(a0) && starts(a) && starts(a0));
    assert(took_last(a, s) && !end_told(h, a, at) && !asked_ever(h, a) && time_of(h, a) < u64::MAX);
    assert(j < led_of(run, units, i).0.ls.len()) by {
        lemma_led_heard(h, cfg, run, units, i);
        reveal(world_ok);
    }
    lemma_why_closed(h, cfg, run, units, ts, i, c, j, a);
    if held_since(run, units, i, c) {
        lemma_held_back(h, cfg, run, units, ts, ls, j, x, i, c, s);
    } else {
        let m = choose|m: int| #[trigger] timed_slot(run, units, m, i, c);
        lemma_held_timed(h, cfg, run, units, ts, ls, j, x, i, c, m, s);
    }
}

/// An open connection whose timer ran out had waited in full.
#[verifier::spinoff_prover]
proof fn lemma_held_timed(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, ls: Seq<Life>, j: int, x: Addr, i: int,
    c: ConnId, m: int, s: int)
    requires
        lift_from(h, cfg, run, units, ts, ls, j, x, i, c),
        timed_slot(run, units, m, i, c),
        one_address(h, ls[j], x),
        one_clock(h),
        crate::gone_idle::clocked(h, ls[j]),
        took_last(ls[j].acts.drop_last(), s),
        forall|v: int| s < v < ls[j].acts.drop_last().len() ==> !((#[trigger] ls[j].acts.drop_last()[v]) is Sent),
    ensures
        gone_ok(h, cfg, ls[j], ls[j].acts.drop_last()),
{
    reveal(crate::gone_lift::lift_from);
    let l = ls[j];
    let a = l.acts.drop_last();
    assert(tps_as(led_of(run, units, units.len() as int).0, ts)) by {
        reveal(run_told);
    }
    crate::gone_waited::lemma_timed_waited(h, cfg, run, units, ts, ls, m, i, c, x, ts[j].acts, l.acts);
    let n = whole_of(run, units, m)[j].len() as int;
    assert(waited_at(h, cfg, l, a, n));
    assert(0 <= n <= a.len() && !works_on(a, n));
    lemma_quiet_after(a, s);
    crate::gone_closed::lemma_before(h, l, x);
    crate::gone_closed::lemma_by_waited(h, cfg, l, s, n, x);
}

} // verus!

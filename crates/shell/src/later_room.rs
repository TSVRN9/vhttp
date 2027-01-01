//! A close held back on a path other than the one the life began on (`master::close_fits` at an address of a client that moved).
//! That path's history counts every datagram the connection was given from its address since the datagram that added it
//! (`room_told::path_room`), and every packet opened from that address came since. `master::bytes_close` counts from such a
//! datagram on, and those that name the life and came from the address are all the connection's (`amps_named::lemma_held_owned`).
//! So the statement's count is within the path's, and a path with no room for the close leaves the statement's count none.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps_low::counting;
use crate::amps_named::{home_is, lemma_slot_home, lemma_view_hist};
use crate::gone::*;
use crate::gone_held::{lemma_born_at, lemma_born_before, lemma_in_view, lemma_no_room, lemma_run_len, lemma_same_born, lemma_sent_upto, lemma_unfit_count, silent_after};
use crate::gone_told::lemma_who_back;
use crate::home_rtt::tps_as;
use crate::wrote::lemma_led_heard;
use crate::woven::*;
use quic::conn::CLOSE_DATAGRAM_MAX;
use crate::amps_named::{lemma_bytes_step, lemma_held_owned, names_at};
use crate::exact::*;
use crate::heard::*;
use crate::lives::*;
use crate::master::*;
use crate::master::opened::*;
use crate::room_told::{has_room_at, kept_on, path_room, room_told, rooms_told, slot_room, sum_from};
use crate::strip::*;
use crate::theorem::*;
use quic::amp::{lacks_room, recv_sum, sent_sum};
use quic::api_spec::path_heard::tr;
use quic::datagram::PathId;
use quic::route::ConnId;

verus! {

/// `bytes_from` only grows with the events.
proof fn lemma_bytes_more(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: nat, m: nat, from: Addr)
    requires
        n <= m <= h.len(),
    ensures
        bytes_from(h, cfg, l, n, from) <= bytes_from(h, cfg, l, m, from),
    decreases m,
{
    if n < m {
        lemma_bytes_more(h, cfg, l, n, (m - 1) as nat, from);
    }
}

/// A sum from earlier on, and further, is no smaller.
proof fn lemma_sum_wider(h: Seq<Ev>, o: Map<int, int>, j: int, f: int, q: int, n: int, m: int, from: Addr)
    requires
        0 <= f <= q <= n <= m <= h.len(),
    ensures
        sum_from(h, o, j, q, n, from) <= sum_from(h, o, j, f, m, from),
    decreases m - n, n - q,
{
    if n < m {
        lemma_sum_wider(h, o, j, f, q, n, m - 1, from);
    } else if q < n {
        lemma_sum_wider(h, o, j, f, q, n - 1, n - 1, from);
        assert(sum_from(h, o, j, f, m, from) >= sum_from(h, o, j, f, n - 1, from));
    } else {
        assert(sum_from(h, o, j, q, n, from) == 0);
    }
}

/// What `first_opened` finds, from `k` on.
pub(crate) proof fn lemma_first_found(h: Seq<Ev>, a: Seq<Act>, from: Addr, k: nat, n: nat)
    requires
        k <= n,
    ensures
        k <= first_opened(h, a, from, k, n) <= n,
        first_opened(h, a, from, k, n) < n ==> opened_from(h, a, from, first_opened(h, a, from, k, n) as int),
    decreases n - k,
{
    if k < n && !opened_from(h, a, from, k as int) {
        lemma_first_found(h, a, from, k + 1, n);
    }
}

/// From `q` to `n`, what the statement counts from an address that the slot has a path for, and that is not where the life began,
/// is within what the life was given from there.
#[verifier::spinoff_prover]
proof fn lemma_later_recv(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, z: Life, k: int, c: ConnId, j: int,
    p: PathId, x: Addr, q: nat, n: nat)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ts),
        0 <= k < units.len(),
        0 <= j < ts.len(),
        ticks_ok(h, ts[j]),
        ts[j].acts.len() > 0,
        born(ts[j]) < run[k].hist.len(),
        h[born(ts[j])] is Recv,
        ev_peer(h[born(ts[j])]) != x,
        same_life(ts[j], z),
        life_timed(h, ts[j]),
        life_timed(h, z),
        born(ts[j]) == born(z),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        run[k].slots[c].addrs.contains_key(p) && run[k].slots[c].addrs[p] == x,
        q <= n <= run[k].hist.len(),
        run[k].hist.len() <= h.len(),
    ensures
        bytes_from(h, cfg, z, n, x) <= bytes_from(h, cfg, z, q, x) + sum_from(h, led_of(run, units, k).0.owner, j, q as int, n as int, x),
    decreases n,
{
    hide(server_ok_run);
    if n > q {
        lemma_later_recv(h, cfg, run, units, ts, z, k, c, j, p, x, q, (n - 1) as nat);
        let at = n - 1;
        if let Ev::Recv { from, bytes, .. } = h[at] {
            if from == x {
                if let Some(d) = dcid_of(bytes) {
                    if names(h, cfg, z, at, d) {
                        assert(names_at(h, cfg, ts[j], at)) by {
                            lemma_names_whole(h, cfg, ts[j], z, at, d);
                        }
                        lemma_held_owned(h, cfg, run, units, ts, k, j, c, p, at);
                    }
                }
            }
        }
    }
}

/// What names the whole life names the life: its IDs are the same.
proof fn lemma_names_whole(h: Seq<Ev>, cfg: SpecConfig, t: Life, z: Life, at: int, d: Seq<u8>)
    requires
        same_life(t, z),
        life_timed(h, t),
        life_timed(h, z),
        born(t) == born(z),
        0 <= at < h.len() && h[at] is Recv,
        dcid_of(ev_data(h[at])) == Some(d),
        names(h, cfg, z, at, d),
    ensures
        names_at(h, cfg, t, at),
{
    reveal(names_at);
    if names_first(h, cfg, z, at, d) {
        crate::blind::lemma_blind_names_first(h, cfg, t, z, at, d);
    } else {
        crate::blind::lemma_blind_names(h, t, z, at, d);
    }
}

/// The first datagram counted from, over more events: the same if there was one, else the first of those after.
proof fn lemma_first_on(h: Seq<Ev>, a: Seq<Act>, from: Addr, k: nat, n: nat, m: nat)
    requires
        k <= n <= m,
    ensures
        first_opened(h, a, from, k, m) == if first_opened(h, a, from, k, n) < n {
            first_opened(h, a, from, k, n)
        } else {
            first_opened(h, a, from, n, m)
        },
    decreases n - k,
{
    if k < n && !opened_from(h, a, from, k as int) {
        lemma_first_on(h, a, from, k + 1, n, m);
    }
}

/// `close_fits` counts no more at a clock read before which no more came.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_close_no_more(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: nat, n: nat, x: Addr)
    requires
        n <= h.len(),
        bytes_from(h, cfg, l, t, x) <= bytes_from(h, cfg, l, n, x),
    ensures
        bytes_close(h, cfg, l, a, t, x) <= bytes_close(h, cfg, l, a, n, x),
{
    if t <= h.len() {
        let k = forgot_at(a, x);
        let (kt, kn) = (if k < t { k } else { t }, if k < n { k } else { n });
        if t <= n {
            crate::late_room::lemma_from_mono(h, cfg, l, t, n, x);
            lemma_first_found(h, a, x, kt, t);
            if k <= t {
                lemma_first_on(h, a, x, k, t, n);
                lemma_first_found(h, a, x, t, n);
                lemma_first_found(h, a, x, k, n);
            }
        } else {
            crate::late_room::lemma_from_mono(h, cfg, l, n, t, x);
            crate::late_room::lemma_from_mono(h, cfg, l, kn, kt, x);
            lemma_first_found(h, a, x, kt, t);
            lemma_first_found(h, a, x, kn, n);
            if k <= n {
                lemma_first_on(h, a, x, k, n, t);
                lemma_first_found(h, a, x, n, t);
            }
            let (qt, qn) = (first_opened(h, a, x, kt, t), first_opened(h, a, x, kn, n));
            crate::late_room::lemma_from_mono(h, cfg, l, qn, qt, x);
        }
    }
}

/// A close that does not fit at a clock read does not fit at one before which no more came.
pub(crate) proof fn lemma_unfit_before(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: nat, n: nat, x: Addr)
    requires
        n <= h.len(),
        bytes_from(h, cfg, l, t, x) <= bytes_from(h, cfg, l, n, x),
        !close_fits(h, cfg, l, a, n, x),
    ensures
        !close_fits(h, cfg, l, a, t, x),
{
    hide(validated);
    lemma_close_no_more(h, cfg, l, a, t, n, x);
}

/// What `bytes_close` is at an address other than the life's first: from the datagram `q` on.
pub(crate) proof fn lemma_close_from(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat, x: Addr) -> (q: nat)
    requires
        x != ev_peer(h[born(l)]),
    ensures
        q <= n,
        q < n ==> opened_from(h, a, x, q as int),
        bytes_close(h, cfg, l, a, n, x) == if bytes_from(h, cfg, l, q, x) <= bytes_from(h, cfg, l, n, x) {
            (bytes_from(h, cfg, l, n, x) - bytes_from(h, cfg, l, q, x)) as nat
        } else {
            0nat
        },
{
    let k = forgot_at(a, x);
    let lo = if k < n {
        k
    } else {
        n
    };
    lemma_first_found(h, a, x, lo, n);
    first_opened(h, a, x, lo, n)
}

/// Every packet opened from `x` by the acts `a`, of a datagram up to `h[o]`, is of one at `f` or later. Opaque: told on.
#[verifier::opaque]
pub open spec fn came_since(h: Seq<Ev>, a: Seq<Act>, x: Addr, o: int, f: int) -> bool {
    forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { at, .. } ==> ev_peer(h[at]) == x && at <= o ==> f <= at)
}

/// So the count is within both.
pub(crate) proof fn lemma_close_bounded(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat, x: Addr, q: nat, r: nat, m: nat)
    requires
        bytes_close(h, cfg, l, a, n, x) == if bytes_from(h, cfg, l, q, x) <= bytes_from(h, cfg, l, n, x) {
            (bytes_from(h, cfg, l, n, x) - bytes_from(h, cfg, l, q, x)) as nat
        } else {
            0nat
        },
        bytes_from(h, cfg, l, n, x) <= bytes_from(h, cfg, l, q, x) + r,
        bytes_from(h, cfg, l, n, x) <= bytes_from(h, cfg, l, q, x) + m,
    ensures
        close_within(h, cfg, l, a, n, x, r, m),
{
    reveal(close_within);
}

/// The first datagram counted came since the path began.
proof fn lemma_since_path(h: Seq<Ev>, a: Seq<Act>, x: Addr, q: int, o: int, f: int)
    requires
        opened_from(h, a, x, q),
        q <= o,
        came_since(h, a, x, o, f),
    ensures
        f <= q,
{
    reveal(came_since);
    let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, .. } && at == q);
    assert(a[i] is Opened && a[i]->Opened_at == q);
}

/// A datagram counted from that came after the packet's leaves nothing counted: none came after it by `t`.
proof fn lemma_past_packet(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: Addr, t: nat, q: nat, n: nat)
    requires
        n <= q < t,
        n <= h.len(),
        bytes_from(h, cfg, l, t, x) <= bytes_from(h, cfg, l, n, x),
    ensures
        bytes_from(h, cfg, l, t, x) <= bytes_from(h, cfg, l, q, x),
{
    if q <= h.len() {
        lemma_bytes_more(h, cfg, l, n, q, x);
    } else {
        assert(bytes_from(h, cfg, l, t, x) == 0);
    }
}

/// The count `close_fits` takes of `x` is at most `r` and `m`. Opaque: the count's unfolding costs a caller dearly.
#[verifier::opaque]
pub open spec fn close_within(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat, x: Addr, r: nat, m: nat) -> bool {
    bytes_close(h, cfg, l, a, n, x) <= r && bytes_close(h, cfg, l, a, n, x) <= m
}

/// What came from an address that is not the life's first, from the first datagram opened there on, is within what the path to it
/// received, at a view that holds the packets opened from there.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_later_from(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, z: Life, k: int, c: ConnId,
    j: int, p: PathId, x: Addr, a: Seq<Act>, t: nat, o: int, f: int, q: nat)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ts),
        0 <= k < units.len(),
        0 <= j < ts.len(),
        ticks_ok(h, ts[j]),
        ts[j].acts.len() > 0,
        born(ts[j]) < run[k].hist.len(),
        h[born(ts[j])] is Recv,
        ev_peer(h[born(ts[j])]) != x,
        same_life(ts[j], z),
        life_timed(h, ts[j]),
        life_timed(h, z),
        born(ts[j]) == born(z),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        run[k].slots[c].addrs.contains_key(p) && run[k].slots[c].addrs[p] == x,
        run[k].hist.len() <= h.len(),
        0 <= o < run[k].hist.len(),
        q <= t,
        q < t ==> opened_from(h, a, x, q as int),
        bytes_from(h, cfg, z, t, x) <= bytes_from(h, cfg, z, (o + 1) as nat, x),
        // the path's history, from where it began
        0 <= f <= run[k].hist.len(),
        sum_from(h, led_of(run, units, k).0.owner, j, f, run[k].hist.len() as int, x) <= recv_sum(tr(run[k].slots[c].q.h3s.conn.paths.paths, p)),
        // every packet opened from the address by the acts `a`, up to the last, came since
        came_since(h, a, x, o, f),
    ensures
        bytes_from(h, cfg, z, t, x) <= bytes_from(h, cfg, z, q, x) + recv_sum(tr(run[k].slots[c].q.h3s.conn.paths.paths, p)),
        bytes_from(h, cfg, z, t, x) <= bytes_from(h, cfg, z, q, x) + bytes_from(h, cfg, z, (o + 1) as nat, x),
{
    hide(server_ok_run);
    if q < t && q <= o {
        lemma_since_path(h, a, x, q as int, o, f);
        lemma_later_recv(h, cfg, run, units, ts, z, k, c, j, p, x, q, (o + 1) as nat);
        lemma_sum_wider(h, led_of(run, units, k).0.owner, j, f, q as int, o + 1, run[k].hist.len() as int, x);
    } else if q < t {
        lemma_past_packet(h, cfg, z, x, t, q, (o + 1) as nat);
    }
}

/// What the path of a slot at a view says of the address it goes to (`room_told`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_path_has(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, j: int, p: PathId) -> (f: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        led_of(run, units, k).0.who.contains_key(c) && led_of(run, units, k).0.who[c] == j,
        run[k].slots.contains_key(c),
        counting(run[k].slots[c].q),
        run[k].slots[c].q.h3s.conn.paths.paths.has(p),
    ensures
        run[k].slots[c].addrs.contains_key(p),
        0 <= f <= run[k].hist.len(),
        ({
            let (w, t, x) = (led_of(run, units, k).0, tr(run[k].slots[c].q.h3s.conn.paths.paths, p), run[k].slots[c].addrs[p]);
            &&& sum_from(h, w.owner, j, f, run[k].hist.len() as int, x) <= recv_sum(t)
            &&& sent_sum(t) == bytes_to(h, w.ls[j].acts, x)
            &&& forall|i: int| 0 <= i < w.ls[j].acts.len() ==> ((#[trigger] w.ls[j].acts[i]) matches Act::Opened { at, .. } ==> ev_peer(h[at]) == x
                ==> f <= at)
        }),
{
    hide(server_ok_run);
    crate::room_told::lemma_room_upto(h, cfg, run, units, k);
    let (s, w) = (run[k], led_of(run, units, k).0);
    assert(slot_room(h, s, w, c)) by {
        reveal(rooms_told);
    }
    let q = s.slots[c].q;
    assert(has_room_at(h, w.owner, j, s.hist.len() as int, w.ls[j].acts, q, s.slots[c].addrs, p)) by {
        reveal(room_told);
    }
    let f = choose|f: int| #[trigger] path_room(h, w.owner, j, s.hist.len() as int, w.ls[j].acts, tr(q.h3s.conn.paths.paths, p), s.slots[c].addrs[p],
        kept_on(q, p), f);
    f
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
    lemma_same_born(ts[j], z);
    assert(born(ts[j]) < run[p].hist.len()) by {
        lemma_born_before(h, cfg, run, units, ts, p, i, c, j);
    }
    assert(bytes_from(h, cfg, z, t as nat, x) <= bytes_from(h, cfg, z, (o + 1) as nat, x) && bytes_from(h, cfg, z, (o + 1) as nat, x) <= u64::MAX / 4);
    lemma_unfit_either(h, cfg, run, units, ts, z, p, i, c, j, x, a, t as nat, o, pa);
}

/// Of the slot found at view `p`: it counts from the address the life began at, and `pa` is a path of its connection's.
#[verifier::spinoff_prover]
proof fn lemma_unfit_slot(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, p: int, c: ConnId, j: int, pa: PathId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ts),
        0 <= p < units.len(),
        0 <= j < ts.len(),
        led_of(run, units, p).0.who.contains_key(c) && led_of(run, units, p).0.who[c] == j,
        j < led_of(run, units, p).0.ls.len(),
        run[p].slots.contains_key(c),
        0 <= born(ts[j]) < h.len(),
        born(ts[j]) < run[p].hist.len(),
        run[p].slots[c].addrs.contains_key(pa),
    ensures
        run[p].slots[c].addrs.contains_key(0) && run[p].slots[c].addrs[0] == ev_peer(h[born(ts[j])]),
        run[p].slots[c].q.h3s.conn.paths.paths.has(pa),
        crate::slot_paths::addrs_apart(run[p].slots[c].addrs),
{
    hide(server_ok_run);
    lemma_slot_home(h, cfg, run, units, ts, p, j, c);
    crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, p);
    let slot = run[p].slots[c];
    assert(crate::slot_paths::slot_on_paths(slot) && crate::slot_paths::addrs_apart(slot.addrs)) by {
        reveal(crate::slot_paths::slots_on_paths);
    }
    assert(slot.addrs.contains_key(0) && slot.addrs[0] == ev_peer(h[born(ts[j])])) by {
        reveal(home_is);
    }
    assert(slot.q.h3s.conn.paths.paths.has(pa)) by {
        quic::api_spec::conn_paths::lemma_conn_paths(slot.q.h3s.conn);
        assert(slot.addrs.dom().contains(pa));
    }
}

/// `lemma_unfit`'s counts, at whichever address the path goes to: the one the life began at is the first path's (`lemma_unfit_count`).
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_unfit_either(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, z: Life, p: int, i: int, c: ConnId, j: int,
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
        lacks_room(tr(run[p].slots[c].q.h3s.conn.paths.paths, pa), CLOSE_DATAGRAM_MAX as nat),
        !validated(h, a, x),
        bytes_from(h, cfg, z, t, x) <= bytes_from(h, cfg, z, (o + 1) as nat, x),
        bytes_from(h, cfg, z, (o + 1) as nat, x) <= u64::MAX / 4,
    ensures
        !close_fits(h, cfg, z, a, t, x),
{
    if x == ev_peer(h[born(ts[j])]) {
        lemma_unfit_home(h, cfg, run, units, ts, z, p, i, c, j, x, a, t, o, pa);
    } else {
        lemma_unfit_away(h, cfg, run, units, ts, z, p, i, c, j, x, a, t, o, pa);
    }
}

/// `lemma_unfit_either` at the address the life began at.
proof fn lemma_unfit_home(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, z: Life, p: int, i: int, c: ConnId, j: int,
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
        lacks_room(tr(run[p].slots[c].q.h3s.conn.paths.paths, pa), CLOSE_DATAGRAM_MAX as nat),
        !validated(h, a, x),
        bytes_from(h, cfg, z, t, x) <= bytes_from(h, cfg, z, (o + 1) as nat, x),
        bytes_from(h, cfg, z, (o + 1) as nat, x) <= u64::MAX / 4,
        x == ev_peer(h[born(ts[j])]),
    ensures
        !close_fits(h, cfg, z, a, t, x),
{
    let home = ev_peer(h[born(ts[j])]);
    lemma_unfit_slot(h, cfg, run, units, ts, p, c, j, pa);
    assert(pa == 0);
    lemma_unfit_count(h, cfg, run, units, ts, z, p, c, j, x, a, t as nat, o);
}

/// `lemma_unfit_either` at another address.
proof fn lemma_unfit_away(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, z: Life, p: int, i: int, c: ConnId, j: int,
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
        lacks_room(tr(run[p].slots[c].q.h3s.conn.paths.paths, pa), CLOSE_DATAGRAM_MAX as nat),
        !validated(h, a, x),
        bytes_from(h, cfg, z, t, x) <= bytes_from(h, cfg, z, (o + 1) as nat, x),
        bytes_from(h, cfg, z, (o + 1) as nat, x) <= u64::MAX / 4,
        x != ev_peer(h[born(ts[j])]),
    ensures
        !close_fits(h, cfg, z, a, t, x),
{
    lemma_unfit_slot(h, cfg, run, units, ts, p, c, j, pa);
    lemma_unfit_later(h, cfg, run, units, ts, z, p, i, c, j, x, a, t as nat, o, pa);
}

/// `lemma_unfit_count` at an address other than the one the life began at.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_unfit_later(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ts: Seq<Life>, z: Life, p: int, i: int, c: ConnId, j: int,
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
    let tr0 = tr(run[p].slots[c].q.h3s.conn.paths.paths, pa);
    let b = led_of(run, units, p).0.ls[j].acts;
    lemma_view_hist(h, cfg, run, units, p);
    let f = lemma_path_has(h, cfg, run, units, p, c, j, pa);
    assert(came_since(h, a, x, o, f)) by {
      reveal(came_since);
      assert forall|v: int| 0 <= v < a.len() implies ((#[trigger] a[v]) matches Act::Opened { at, .. } ==> ev_peer(h[at]) == x && at <= o ==> f <= at) by {
        if a[v] is Opened {
            lemma_in_view(h, cfg, run, units, p, i, c, j, a, v);
            let y = choose|y: int| 0 <= y < b.len() && (#[trigger] b[y]) is Opened && b[y]->Opened_at == a[v]->Opened_at;
            assert(b[y] is Opened);
        }
      }
    }
    let q = lemma_close_from(h, cfg, z, a, t, x);
    assert(run[p].hist.len() <= h.len());
    assert(q <= t);
    assert(q < t ==> opened_from(h, a, x, q as int));
    assert(0 <= f <= run[p].hist.len());
    assert(sum_from(h, led_of(run, units, p).0.owner, j, f, run[p].hist.len() as int, x) <= recv_sum(tr(run[p].slots[c].q.h3s.conn.paths.paths, pa)));
    assert(came_since(h, a, x, o, f));
    assert(0 <= p < units.len());
    lemma_later_from(h, cfg, run, units, ts, z, p, c, j, pa, x, a, t, o, f, q);
    lemma_close_bounded(h, cfg, z, a, t, x, q, recv_sum(tr0), bytes_from(h, cfg, z, (o + 1) as nat, x));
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

} // verus!

//! A close held back on a path other than the one the life began on (`master::close_fits` at an address of a client that moved).
//! That path's history counts every datagram the connection was given from its address since the datagram that added it
//! (`room_told::path_room`), and every packet opened from that address came since. `master::bytes_close` counts from such a
//! datagram on, and those that name the life and came from the address are all the connection's (`amps_named::lemma_held_owned`).
//! So the statement's count is within the path's, and a path with no room for the close leaves the statement's count none.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps_low::counting;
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
proof fn lemma_first_found(h: Seq<Ev>, a: Seq<Act>, from: Addr, k: nat, n: nat)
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

} // verus!

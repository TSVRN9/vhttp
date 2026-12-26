//! Once a connection is not Open, its life takes in no packet more, gives TLS nothing, and sends nothing but its close (`over_since`; RFC 9000
//! §10.2): so a packet that comes then, or that lay behind the one that ended it, is in no act.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::calm::*;
use crate::closes::close_kept;
use crate::compose::lemma_run_cfg;
use crate::exact::*;
use crate::heard::is_rx;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::shut::*;
use crate::theorem::*;
use crate::why_run::*;
use crate::wrote::*;
use quic::api_spec::conn_api::route_spec;
use quic::datagram::{PathId, SpecOutPacket};
use quic::route::{ConnId, SpecRoute};
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::closing_read::lemma_ended_mute;
use quictls::why_known::one_call;

verus! {

/// From act `n` on nothing is taken in, and from datagram `m` on nothing is sent but closes.
pub open spec fn quiet_from(a: Seq<Act>, n: int, m: int) -> bool {
    &&& 0 <= n <= a.len() && 0 <= m <= sents(a).len()
    &&& forall|i: int| n <= i < a.len() ==> !is_rx(#[trigger] a[i])
    &&& forall|x: int| m <= x < sents(a).len() ==> only_closes(#[trigger] sents(a)[x])
}

/// Life `j` is so, and the connection that leads it, if one does yet, has ended.
#[verifier::opaque]
pub open spec fn ended_from(s: SpecServer, w: World, j: int, n: int, m: int) -> bool {
    &&& 0 <= j < w.ls.len() && quiet_from(w.ls[j].acts, n, m)
    &&& forall|c: ConnId| #[trigger] w.who.contains_key(c) && w.who[c] == j ==> s.slots.contains_key(c) && !(s.slots[c].q.h3s.conn.v_phase_spec() is Open)
}

/// A connection that logged nothing gives its life no act, and another connection's acts are not this life's.
proof fn lemma_heard_none(old: SpecServer, new: SpecServer, w: World, c: ConnId, at: int, r: int, j: int)
    requires
        world_ok(old, w),
        w.who.contains_key(c),
        0 <= j < w.ls.len(),
        w.who[c] == j ==> new.slots[c].q.log == old.slots[c].q.log,
    ensures
        heard_next(old, new, w, c, at, r).ls.len() == w.ls.len(),
        deaf_on(w.ls[j], heard_next(old, new, w, c, at, r).ls[j]),
{
}

proof fn lemma_who_has(s: SpecServer, w: World, c: ConnId)
    requires
        world_ok(s, w),
        s.slots.contains_key(c),
    ensures
        w.who.contains_key(c),
{
    assert(s.slots.dom().contains(c));
    assert(w.who.dom().contains(c));
}

/// A datagram or a backlog step leaves a life deaf whose connection logged nothing.
#[verifier::spinoff_prover]
proof fn lemma_dgram_deaf(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int)
    requires
        world_ok(old, w),
        u is Datagram,
        0 <= j < w.ls.len(),
        forall|c: ConnId| #[trigger] w.who.contains_key(c) && w.who[c] == j ==> new.slots[c].q.log == old.slots[c].q.log,
    ensures
        j < dgram_next(old, u, new, w).ls.len(),
        deaf_on(w.ls[j], dgram_next(old, u, new, w).ls[j]),
{
    match route_spec(old.route, u->Datagram_d) {
        SpecRoute::Existing(c) => if old.slots.contains_key(c) {
            lemma_who_has(old, w, c);
            lemma_heard_none(old, new, w, c, old.hist.len() as int, draw_ix(old.hist), j);
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_work_deaf(old: SpecServer, u: Unit, new: SpecServer, w: World, j: int)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        u is Datagram || u is Pump,
        0 <= j < w.ls.len(),
        forall|c: ConnId| #[trigger] w.who.contains_key(c) && w.who[c] == j ==> new.slots[c].q.log == old.slots[c].q.log,
    ensures
        j < moved_next(old, u, new, w).ls.len(),
        deaf_on(w.ls[j], moved_next(old, u, new, w).ls[j]),
{
    reveal(moved_next);
    if u is Pump {
        let c = pumped(old, u, new).0;
        crate::fed_once::lemma_pumped(old, u, new);
        lemma_who_has(old, w, c);
        lemma_heard_none(old, new, w, c, stash_ix(old.hist, w.owner, w.who[c], old.slots[c]), draw_ix(old.hist), j);
    } else {
        lemma_dgram_deaf(old, u, new, w, j);
    }
}

/// The states a transmit unit passes through, from one that has ended.
proof fn lemma_chain_closes(old: SpecServer, slot: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, j: int)
    requires
        sends_chain(old, slot, now, new, chain, paths),
        !(chain[0].h3s.conn.v_phase_spec() is Open),
        0 <= j <= paths.len(),
    ensures
        !(chain[j].h3s.conn.v_phase_spec() is Open),
        sent_log(chain[0]).len() <= sent_log(chain[j]).len(),
        forall|x: int| 0 <= x < sent_log(chain[0]).len() ==> sent_log(chain[j])[x] == sent_log(chain[0])[x],
        forall|x: int| sent_log(chain[0]).len() <= x < sent_log(chain[j]).len() ==> only_closes(#[trigger] sent_log(chain[j])[x]),
    decreases j,
{
    if j > 0 {
        let i = j - 1;
        lemma_chain_closes(old, slot, now, new, chain, paths, i);
        let n0 = old.hist.len() as int;
        assert(sent_at(new.hist, n0, old.slots[slot], now, paths, chain, i));
        let d = lemma_one_sent(chain[i], now, chain[i + 1], Some(paths[i]), new.hist[n0 + i]->Sent_bytes);
        assert(only_closes(d.packets)) by {
            assert forall|m: int, x: int| 0 <= m < d.packets.len() && 0 <= x < d.packets[m].frames.len() implies #[trigger] d.packets[m].frames[x] is ConnectionClose by {}
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_transmit_closes(old: SpecServer, slot: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, slot, now, new),
        !(old.slots[slot].q.h3s.conn.v_phase_spec() is Open),
    ensures
        sent_log(old.slots[slot].q).len() <= sent_log(new.slots[slot].q).len(),
        forall|x: int| 0 <= x < sent_log(old.slots[slot].q).len() ==> sent_log(new.slots[slot].q)[x] == sent_log(old.slots[slot].q)[x],
        forall|x: int| sent_log(old.slots[slot].q).len() <= x < sent_log(new.slots[slot].q).len() ==> only_closes(#[trigger] sent_log(new.slots[slot].q)[x]),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
    let k = paths.len() as int;
    lemma_chain_closes(old, slot, now, new, chain, paths, k);
    assert(chain.last() == chain[k + 1]);
    if !(k > 0 && chain[k + 1] == chain[k]) {
        let _ = lemma_one_sent(chain[k], now, chain[k + 1], None, Seq::empty());
    }
}

/// What one unit gives the life `l`, now `m`: nothing heard, and among the datagrams sent only closes.
pub open spec fn goes_quiet(l: Life, m: Life) -> bool {
    let (s, t) = (sents(l.acts), sents(m.acts));
    &&& deaf_on(l, m)
    &&& s.len() <= t.len()
    &&& forall|x: int| 0 <= x < s.len() ==> t[x] == s[x]
    &&& forall|x: int| s.len() <= x < t.len() ==> only_closes(#[trigger] t[x])
}

proof fn lemma_quiet_on(l: Life, m: Life, n: int, z: int)
    requires
        quiet_from(l.acts, n, z),
        goes_quiet(l, m),
    ensures
        quiet_from(m.acts, n, z),
{
    assert forall|i: int| n <= i < m.acts.len() implies !is_rx(#[trigger] m.acts[i]) by {
        if i < l.acts.len() {
            assert(m.acts[i] == l.acts[i]);
        }
    }
    assert forall|x: int| z <= x < sents(m.acts).len() implies only_closes(#[trigger] sents(m.acts)[x]) by {
        if x < sents(l.acts).len() {
            assert(sents(m.acts)[x] == sents(l.acts)[x]);
        }
    }
}

/// The deaf half of a unit.
#[verifier::spinoff_prover]
proof fn lemma_unit_quiet_rx(old: SpecServer, u: Unit, new: SpecServer, at: (int, int), r: Led, j: int)
    requires
        world_ok(old, r.0),
        unit_ok(old, u, new),
        0 <= j < r.0.ls.len(),
        forall|c: ConnId| #[trigger] r.0.who.contains_key(c) && r.0.who[c] == j ==> new.slots.contains_key(c) ==> new.slots[c].q.log == old.slots[c].q.log,
        u is Datagram || u is Pump ==> forall|c: ConnId| #[trigger] r.0.who.contains_key(c) ==> new.slots.contains_key(c),
    ensures
        j < led_next(old, u, new, at, r).0.ls.len(),
        deaf_on(r.0.ls[j], led_next(old, u, new, at, r).0.ls[j]),
{
    if u is Datagram || u is Pump {
        lemma_work_deaf(old, u, new, r.0, j);
    } else {
        lemma_unit_deaf(old, u, new, r.0);
    }
    lemma_led_deaf(old, u, new, at, r);
    let (a, b, c) = (r.0.ls[j], moved_next(old, u, new, r.0).ls[j], led_next(old, u, new, at, r).0.ls[j]);
    assert(deaf_on(b, c));
    assert forall|i: int| a.acts.len() <= i < c.acts.len() implies !is_rx(#[trigger] c.acts[i]) by {
        if i < b.acts.len() {
            assert(c.acts[i] == b.acts[i]);
        }
    }
}

/// A unit keeps slots and their lives, but for the one it drops or makes.
proof fn lemma_leads(old: SpecServer, u: Unit, new: SpecServer, at: (int, int), r: Led, c: ConnId)
    requires
        world_ok(old, r.0),
        unit_ok(old, u, new),
        led_next(old, u, new, at, r).0.who.contains_key(c),
        led_next(old, u, new, at, r).0.who[c] < r.0.ls.len(),
    ensures
        r.0.who.contains_key(c) && led_next(old, u, new, at, r).0.who[c] == r.0.who[c],
{
    crate::h3_told::lemma_moved(old, u, new, r.0);
    reveal(led_next);
    reveal(moved_next);
}

/// What the run says of one unit and the connections it left (cut for the rlimit).
#[verifier::opaque]
pub open spec fn unit_ended(old: SpecServer, u: Unit, new: SpecServer, w: World) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) && new.slots.contains_key(c) ==> old.slots.contains_key(c) && (!(
    old.slots[c].q.h3s.conn.v_phase_spec() is Open) ==> !(new.slots[c].q.h3s.conn.v_phase_spec() is Open) && new.slots[c].q.log == old.slots[c].q.log)
}

proof fn lemma_call_ended(names: Seq<Seq<u8>>, a: SpecQuicServer, b: SpecQuicServer)
    requires
        conn_moved(names, a, b),
        quictls::why_known::why_told(a),
        !(a.h3s.conn.v_phase_spec() is Open),
    ensures
        !(b.h3s.conn.v_phase_spec() is Open),
        b.log == a.log,
{
    if a != b {
        assert(one_call(a, b));
        lemma_ended_mute(a, b);
        quictls::closing::lemma_close_kept(a, b);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_unit_ended(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        unit_ended(run[k], units[k], run[k + 1], led_of(run, units, k).0),
{
    lemma_led_known(h, cfg, run, units, k);
    lemma_run_moved(h, cfg, run, units, k);
    lemma_run_led(h, cfg, run, units, k);
    let (old, new, w) = (run[k], run[k + 1], led_of(run, units, k).0);
    reveal(unit_ended);
    assert forall|c: ConnId| #[trigger] w.who.contains_key(c) && new.slots.contains_key(c) implies old.slots.contains_key(c) && (!(
    old.slots[c].q.h3s.conn.v_phase_spec() is Open) ==> !(new.slots[c].q.h3s.conn.v_phase_spec() is Open) && new.slots[c].q.log == old.slots[c].q.log) by {
        assert(w.who.dom().contains(c));
        assert(old.slots.dom().contains(c));
        assert(led_ok(w.ls[w.who[c]], old.slots[c].q)) by {
            reveal(all_led);
        }
        if !(old.slots[c].q.h3s.conn.v_phase_spec() is Open) {
            assert(conn_moved(cert_names(old.cfg), old.slots[c].q, new.slots[c].q));
            lemma_call_ended(cert_names(old.cfg), old.slots[c].q, new.slots[c].q);
        }
    }
}

/// What the unit sent of life `j`: nothing, or closes.
#[verifier::spinoff_prover]
proof fn lemma_unit_quiet_tx(old: SpecServer, u: Unit, new: SpecServer, at: (int, int), r: Led, j: int)
    requires
        world_ok(old, r.0),
        unit_ok(old, u, new),
        logs_ok(old, r.0),
        logs_ok(new, acts_next(old, u, new, r.0)),
        0 <= j < r.0.ls.len(),
        forall|c: ConnId| #[trigger] r.0.who.contains_key(c) && r.0.who[c] == j ==> !(old.slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        ({
            let (s, t) = (sents(r.0.ls[j].acts), sents(led_next(old, u, new, at, r).0.ls[j].acts));
            &&& s.len() <= t.len()
            &&& forall|x: int| 0 <= x < s.len() ==> t[x] == s[x]
            &&& forall|x: int| s.len() <= x < t.len() ==> only_closes(#[trigger] t[x])
        }),
{
    let w = r.0;
    let w2 = acts_next(old, u, new, w);
    crate::h3_told::lemma_moved(old, u, new, w);
    assert(j < w2.ls.len() && led_next(old, u, new, at, r).0.ls[j].acts == w2.ls[j].acts) by {
        reveal(led_next);
        reveal(moved_next);
    }
    if let Unit::Transmit { slot, now } = u {
        assert(old.slots.dom().contains(slot));
        assert(w.who.dom().contains(slot));
        assert(w.who.contains_key(slot));
        reveal(moved_next);
        assert(w2.who == w.who);
        if w.who[slot] == j {
            lemma_transmit_closes(old, slot, now, new);
            assert(sents(w2.ls[w2.who[slot]].acts) == sent_log(new.slots[slot].q));
        } else {
            assert(w2.ls[j] == w.ls[j]);
        }
    } else {
        crate::numbers::lemma_unit_silent(old, u, new, w);
    }
}

/// One unit more.
#[verifier::spinoff_prover]
proof fn lemma_ended_next(old: SpecServer, u: Unit, new: SpecServer, at: (int, int), r: Led, j: int, n: int, m: int)
    requires
        ended_from(old, r.0, j, n, m),
        unit_ended(old, u, new, r.0),
        world_ok(old, r.0),
        world_ok(new, led_next(old, u, new, at, r).0),
        unit_ok(old, u, new),
        logs_ok(old, r.0),
        logs_ok(new, acts_next(old, u, new, r.0)),
    ensures
        ended_from(new, led_next(old, u, new, at, r).0, j, n, m),
{
    let (w, z) = (r.0, led_next(old, u, new, at, r).0);
    reveal(ended_from);
    assert(u is Datagram || u is Pump ==> forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> new.slots.contains_key(c)) by {
        if u is Datagram || u is Pump {
            lemma_kept_slots(old, u, new, w);
        }
    }
    assert(forall|c: ConnId| #[trigger] w.who.contains_key(c) && w.who[c] == j ==> new.slots.contains_key(c) ==> new.slots[c].q.log == old.slots[c].q.log) by {
        reveal(unit_ended);
    }
    lemma_unit_quiet_rx(old, u, new, at, r, j);
    lemma_unit_quiet_tx(old, u, new, at, r, j);
    lemma_quiet_on(w.ls[j], z.ls[j], n, m);
    assert forall|c: ConnId| #[trigger] z.who.contains_key(c) && z.who[c] == j implies new.slots.contains_key(c) && !(
    new.slots[c].q.h3s.conn.v_phase_spec() is Open) by {
        lemma_leads(old, u, new, at, r, c);
        assert(z.who.dom().contains(c));
        assert(new.slots.dom().contains(c));
        reveal(unit_ended);
    }
}

proof fn lemma_kept_slots(old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        world_ok(old, w),
        unit_ok(old, u, new),
        u is Datagram || u is Pump,
    ensures
        forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> new.slots.contains_key(c),
{
    assert forall|c: ConnId| #[trigger] w.who.contains_key(c) implies new.slots.contains_key(c) by {
        assert(w.who.dom().contains(c));
        assert(old.slots.dom().contains(c));
    }
}

/// From view `k`, where the connection that leads life `j` has ended, to any later one.
#[verifier::spinoff_prover]
pub proof fn lemma_ended_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, z: int, j: int, n: int, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= z <= units.len(),
        ended_from(run[k], led_of(run, units, k).0, j, n, m),
    ensures
        ended_from(run[z], led_of(run, units, z).0, j, n, m),
    decreases z - k,
{
    hide(server_ok_run);
    if k < z {
        let i = z - 1;
        lemma_ended_upto(h, cfg, run, units, k, i, j, n, m);
        lemma_led_told(h, cfg, run, units, i);
        lemma_led_step(h, cfg, run, units, i);
        lemma_run_led(h, cfg, run, units, i);
        lemma_unit_ended(h, cfg, run, units, i);
        lemma_ended_next(run[i], units[i], run[z], place_of(run, units, i), led_of(run, units, i), j, n, m);
    }
}

/// The life `l` from act `n` on: nothing taken in, nothing given to TLS, and no datagram sent but its close (RFC 9000 §10.2).
pub open spec fn over_since(l: Life, n: int) -> bool {
    &&& 0 <= n <= l.acts.len()
    &&& forall|i: int| n <= i < l.acts.len() ==> !is_rx(#[trigger] l.acts[i]) && (l.acts[i] matches Act::Sent { ps, .. } ==> only_closes(ps))
}

proof fn lemma_quiet_over(l: Life, n: int)
    requires
        0 <= n <= l.acts.len(),
        quiet_from(l.acts, n, sents(l.acts.take(n)).len() as int),
    ensures
        over_since(l, n),
{
    let a = l.acts;
    assert forall|i: int| n <= i < a.len() implies !is_rx(#[trigger] a[i]) && (a[i] matches Act::Sent { ps, .. } ==> only_closes(ps)) by {
        if a[i] is Sent {
            lemma_sent_place(a, i);
            let (x, y) = (a.take(n), a.subrange(n, i));
            assert(a.take(i) =~= x + y);
            lemma_sents_more(x, y);
            assert(only_closes(sents(a)[sents(a.take(i)).len() as int]));
        }
    }
}

/// A connection that has ended at view `k`: from the acts its life had then, the life is over.
#[verifier::spinoff_prover]
pub proof fn lemma_over(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k <= units.len(),
        led_of(run, units, k).0.who.contains_key(c),
        led_of(run, units, k).0.who[c] == j,
        !(run[k].slots[c].q.h3s.conn.v_phase_spec() is Open),
    ensures
        0 <= j < ls.len() && j < led_of(run, units, k).0.ls.len(),
        over_since(ls[j], led_of(run, units, k).0.ls[j].acts.len() as int),
{
    hide(server_ok_run);
    let w = led_of(run, units, k).0;
    let a = w.ls[j].acts;
    let (n, m) = (a.len() as int, sents(a).len() as int);
    lemma_led_heard(h, cfg, run, units, k);
    assert(ended_from(run[k], w, j, n, m)) by {
        reveal(ended_from);
        assert(w.who.dom().contains(c));
        assert(run[k].slots.dom().contains(c));
    }
    lemma_ended_upto(h, cfg, run, units, k, units.len() as int, j, n, m);
    crate::received::lemma_lives_then(h, cfg, run, units, ls, k, j);
    assert(ls[j].acts.take(n) =~= a);
    assert(ls == led_of(run, units, units.len() as int).0.ls) by {
        reveal(lives_are);
    }
    reveal(ended_from);
    lemma_quiet_over(ls[j], n);
}

} // verus!

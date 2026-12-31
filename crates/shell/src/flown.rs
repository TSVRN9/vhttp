//! A connection that sent what may carry the ServerHello, once TLS had answered with its flight, had written that
//! flight: its Handshake keys had shown, and stay so (`quictls`'s `flight_shown`, `closes::shown_kept`). So a
//! connection whose keys never showed offered the client none (`master::hs_offered`), whatever TLS answered.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::closes::shown_kept;
use crate::exact::led_of;
use crate::lives::*;
use crate::master::handshake::*;
use crate::master::*;
use crate::master::opened::*;
use crate::outs::{begun_as, logged_since, sent_log, sents};
use crate::owed::known;
use crate::still::{all_within, within};
use crate::theorem::*;
use crate::wrote::*;
use quic::conn::keys_shown;
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::route::ConnId;
use quictls::api_spec::qs_ate::{carries_hello, flight_shown};
use quictls::api_spec::qs_step::{lemma_step_flight, transmit_step};
use quictls::api_spec::qs_tls::{answers, tls_sent};
use quictls::api_spec::qs_view::SpecQuicServer;
use tls::flight::{Level, SpecTlsEvent};

verus! {

/// `sent_ok`, closed: its chain's quantifiers stay out of the induction's contexts.
#[verifier::opaque]
pub closed spec fn sent_by(old: SpecServer, c: ConnId, now: u64, new: SpecServer) -> bool {
    sent_ok(old, c, now, new)
}

/// The unit from `old` to `new` sent, as datagram `m` of `c`, what act `n` of `l` records, TLS having its flight.
#[verifier::opaque]
pub closed spec fn shown_due(old: SpecServer, new: SpecServer, cfg: SpecConfig, c: ConnId, l: Life, m: int, n: int) -> bool {
    &&& hello_sent(new.hist, cfg, l, n)
    &&& old.slots[c].q.h3s.conn.v_out_log().len() <= m < new.slots[c].q.h3s.conn.v_out_log().len()
    &&& new.slots[c].q.h3s.conn.v_out_log()[m].packets == l.acts[n]->Sent_ps
    &&& tls_sent(answers(new.slots[c].q.log), PacketKind::Handshake).len() > 0
}

proof fn lemma_due_grew(old: SpecServer, new: SpecServer, cfg: SpecConfig, c: ConnId, l: Life, m: int, n: int)
    requires
        shown_due(old, new, cfg, c, l, m, n),
    ensures
        old.slots[c].q.h3s.conn.v_out_log().len() < new.slots[c].q.h3s.conn.v_out_log().len(),
{
    reveal(shown_due);
}

/// The keys of slot `c` have shown.
#[verifier::opaque]
pub closed spec fn slot_shown(s: SpecServer, c: ConnId) -> bool {
    keys_shown(s.slots[c].q.h3s.conn)
}

/// The life slot `c` leads at view `k`.
#[verifier::opaque]
pub closed spec fn life_at(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> Life {
    led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]]
}

/// Act `n` sent what may carry the ServerHello, once TLS had answered with its flight.
#[verifier::opaque]
pub open spec fn hello_sent(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int) -> bool {
    &&& 0 <= n < l.acts.len()
    &&& l.acts[n] is Sent
    &&& exists|j: int, m: int| 0 <= j < l.acts[n]->Sent_ps.len() && l.acts[n]->Sent_ps[j].kind is Initial && 0 <= m
        < l.acts[n]->Sent_ps[j].frames.len() && #[trigger] l.acts[n]->Sent_ps[j].frames[m] is Crypto
    &&& tls_messages(tls(h, cfg, l, l.acts.take(n)).1, Level::Handshake).len() > 0
}

/// Of each connection in the table, its life having sent such a packet, the keys have shown.
#[verifier::opaque]
pub open spec fn flown_ok(s: SpecServer, cfg: SpecConfig, w: World) -> bool {
    forall|c: ConnId, n: int| #![trigger hello_sent(s.hist, cfg, w.ls[w.who[c]], n)]
        s.slots.contains_key(c) && hello_sent(s.hist, cfg, w.ls[w.who[c]], n) ==> keys_shown(s.slots[c].q.h3s.conn)
}

/// A chain of transmits: each datagram stays in the log, TLS is left alone, and keys that showed stay shown.
proof fn lemma_chain_kept(h: Seq<Ev>, n0: int, s0: SpecSlot, now: u64, paths: Seq<PathId>, chain: Seq<SpecQuicServer>, k: int, i: int, e: int)
    requires
        0 <= i <= e <= k,
        forall|j: int| 0 <= j < k ==> #[trigger] sent_at(h, n0, s0, now, paths, chain, j),
    ensures
        chain[i].h3s.conn.v_out_log().is_prefix_of(chain[e].h3s.conn.v_out_log()),
        chain[e].log == chain[i].log,
        keys_shown(chain[i].h3s.conn) ==> keys_shown(chain[e].h3s.conn),
    decreases e - i,
{
    if i < e {
        lemma_chain_kept(h, n0, s0, now, paths, chain, k, i, e - 1);
        assert(sent_at(h, n0, s0, now, paths, chain, e - 1));
        let (a, b) = (chain[e - 1], chain[e]);
        let bytes = h[n0 + e - 1]->Sent_bytes;
        lemma_step_kept(a, now, b, Some(paths[e - 1]), bytes);
        let (x, y, z) = (chain[i].h3s.conn.v_out_log(), a.h3s.conn.v_out_log(), b.h3s.conn.v_out_log());
        assert(x =~= z.take(x.len() as int)) by {
            assert forall|j: int| 0 <= j < x.len() implies x[j] == z[j] by {
                assert(x[j] == y.take(x.len() as int)[j]);
                assert(z[j] == y[j]);
            }
        }
    } else {
        assert(chain[i].h3s.conn.v_out_log() =~= chain[e].h3s.conn.v_out_log().take(chain[i].h3s.conn.v_out_log().len() as int));
    }
}

/// The same of one transmit.
#[verifier::spinoff_prover]
proof fn lemma_step_kept(a: SpecQuicServer, now: u64, b: SpecQuicServer, p: Option<PathId>, o: Seq<u8>)
    requires
        transmit_step(a, now, b, p, o),
    ensures
        p is Some ==> b.h3s.conn.v_out_log() == a.h3s.conn.v_out_log().push(b.h3s.conn.v_out_log().last()),
        p is None ==> b.h3s.conn.v_out_log() == a.h3s.conn.v_out_log(),
        b.log == a.log,
        keys_shown(a.h3s.conn) ==> keys_shown(b.h3s.conn),
{
    quictls::qsg::sends::lemma_sent_transmit(a, now, b, p, o);
    quictls::keys_run::lemma_tx_log(a, now, b, p, o);
    quictls::closing::lemma_close_kept(a, b);
}

/// A datagram a transmit unit sent that may carry the ServerHello, TLS having its flight: the keys show after the unit.
#[verifier::spinoff_prover]
proof fn lemma_unit_shown(old: SpecServer, c: ConnId, now: u64, new: SpecServer, m: int)
    requires
        sent_by(old, c, now, new),
        old.slots[c].q.h3s.conn.v_out_log().len() <= m < new.slots[c].q.h3s.conn.v_out_log().len(),
        carries_hello(new.slots[c].q.h3s.conn.v_out_log()[m]),
        tls_sent(answers(new.slots[c].q.log), PacketKind::Handshake).len() > 0,
    ensures
        keys_shown(new.slots[c].q.h3s.conn),
{
    reveal(sent_by);
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let n0 = old.hist.len() as int;
    let k = new.hist.len() - n0;
    let (q, q2) = (old.slots[c].q, new.slots[c].q);
    assert forall|j: int| 0 <= j < k implies #[trigger] sent_at(new.hist, n0, old.slots[c], now, paths, chain, j) by {}
    lemma_chain_kept(new.hist, n0, old.slots[c], now, paths, chain, k, 0, k);
    crate::outs::lemma_chain_log(new.hist, n0, old.slots[c], now, paths, chain, k, k);
    if chain[k + 1] != chain[k] {
        lemma_step_kept(chain[k], now, chain[k + 1], None, Seq::empty());
    }
    let i = m - q.h3s.conn.v_out_log().len();
    assert(0 <= i < k);
    assert(sent_at(new.hist, n0, old.slots[c], now, paths, chain, i));
    let (a, b) = (chain[i], chain[i + 1]);
    let bytes = new.hist[n0 + i]->Sent_bytes;
    lemma_step_kept(a, now, b, Some(paths[i]), bytes);
    crate::outs::lemma_chain_log(new.hist, n0, old.slots[c], now, paths, chain, k, i);
    lemma_chain_kept(new.hist, n0, old.slots[c], now, paths, chain, k, i + 1, k);
    lemma_chain_kept(new.hist, n0, old.slots[c], now, paths, chain, k, 0, i);
    lemma_chain_kept(new.hist, n0, old.slots[c], now, paths, chain, k, i, k);
    assert(b.h3s.conn.v_out_log()[m] == q2.h3s.conn.v_out_log()[m]) by {
        assert(b.h3s.conn.v_out_log() =~= q2.h3s.conn.v_out_log().take(b.h3s.conn.v_out_log().len() as int));
    }
    assert(b.h3s.conn.v_out_log().last() == q2.h3s.conn.v_out_log()[m]);
    lemma_step_flight(a, now, b, Some(paths[i]), bytes);
    assert(a.log == q2.log);
    reveal(flight_shown);
    assert(keys_shown(a.h3s.conn));
}

/// What a unit says of the life that slot `c` leads after it: the one it led before, grown.
#[verifier::spinoff_prover]
proof fn lemma_step_life(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        run[k + 1].slots.contains_key(c),
        run[k].slots.contains_key(c),
    ensures
        run[k].hist.is_prefix_of(run[k + 1].hist),
        led_of(run, units, k).0.who.contains_key(c),
        life_grows(led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]], led_of(run, units, k + 1).0.ls[led_of(run, units, k + 1).0.who[c]]),
{
    hide(server_ok_run);
    let (s, t, w, w2) = (run[k], run[k + 1], led_of(run, units, k).0, led_of(run, units, k + 1).0);
    lemma_led_step(h, cfg, run, units, k);
    assert(w2.who.contains_key(c) && w.who.contains_key(c)) by {
        assert(t.slots.dom().contains(c) && s.slots.dom().contains(c));
    }
    let j = w.who[c];
    assert(w2.who[c] == j && 0 <= j < w.ls.len());
    assert(life_grows(w.ls[j], w2.ls[j])) by {
        reveal(grows);
    }
}

/// ... and a `Sent` act it added is a datagram of `c`'s own.
#[verifier::spinoff_prover]
proof fn lemma_step_sent(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, n: int) -> (m: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        run[k + 1].slots.contains_key(c),
        run[k].slots.contains_key(c),
        led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]].acts.len() <= n,
        n < led_of(run, units, k + 1).0.ls[led_of(run, units, k + 1).0.who[c]].acts.len(),
        led_of(run, units, k + 1).0.ls[led_of(run, units, k + 1).0.who[c]].acts[n] is Sent,
    ensures
        ({
            let a = led_of(run, units, k + 1).0.ls[led_of(run, units, k + 1).0.who[c]].acts[n];
            let (x, y) = (run[k].slots[c].q.h3s.conn.v_out_log(), run[k + 1].slots[c].q.h3s.conn.v_out_log());
            x.len() <= m < y.len() && y[m].packets == a->Sent_ps
        }),
{
    hide(server_ok_run);
    let (s, t, w, w2) = (run[k], run[k + 1], led_of(run, units, k).0, led_of(run, units, k + 1).0);
    lemma_led_step(h, cfg, run, units, k);
    assert(w2.who.contains_key(c) && w.who.contains_key(c)) by {
        assert(t.slots.dom().contains(c) && s.slots.dom().contains(c));
    }
    let j = w.who[c];
    assert(w2.who[c] == j && 0 <= j < w.ls.len());
    lemma_sent_of(s, t, w, w2, j, n, c);
    let a = w2.ls[j].acts[n];
    let m = choose|m: int| #[trigger] logged_since(s, t, c, m, a->Sent_at, a->Sent_ps);
    assert(sent_log(s.slots[c].q).len() == s.slots[c].q.h3s.conn.v_out_log().len());
    assert(sent_log(t.slots[c].q)[m] == t.slots[c].q.h3s.conn.v_out_log()[m].packets);
    m
}

/// A connection the unit made sent nothing yet.
#[verifier::spinoff_prover]
proof fn lemma_step_born(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        run[k + 1].slots.contains_key(c),
        !run[k].slots.contains_key(c),
        0 <= n < led_of(run, units, k + 1).0.ls[led_of(run, units, k + 1).0.who[c]].acts.len(),
    ensures
        !(led_of(run, units, k + 1).0.ls[led_of(run, units, k + 1).0.who[c]].acts[n] is Sent),
{
    hide(server_ok_run);
    let (s, t, w, w2) = (run[k], run[k + 1], led_of(run, units, k).0, led_of(run, units, k + 1).0);
    lemma_led_step(h, cfg, run, units, k);
    assert(w2.who.contains_key(c)) by {
        assert(t.slots.dom().contains(c));
    }
    let j = w2.who[c];
    let l2 = w2.ls[j];
    assert(0 <= j < w2.ls.len());
    assert(!w.who.contains_key(c)) by {
        assert(!s.slots.dom().contains(c));
    }
    assert(begun_as(s, l2));
    if j < w.ls.len() {
        assert(ticks_ok(s.hist, w.ls[j]));
        assert(life_grows(w.ls[j], l2)) by {
            reveal(grows);
        }
        assert(l2.acts[0] == w.ls[j].acts[0]) by {
            assert(w.ls[j].acts[0] == l2.acts.take(w.ls[j].acts.len() as int)[0]);
        }
        assert(false);
    }
    if l2.acts[n] is Sent {
        let d = lemma_sent_from(s, t, w, w2, j, n);
        assert(d == c);
    }
}

/// A new `Sent` act of life `j` is a datagram of a connection that leads it.
proof fn lemma_sent_from(s: SpecServer, t: SpecServer, w: World, w2: World, j: int, n: int) -> (d: ConnId)
    requires
        crate::outs::sends_new(s, t, w, w2),
        0 <= j < w2.ls.len(),
        (if j < w.ls.len() { w.ls[j].acts.len() } else { 0 }) <= n < w2.ls[j].acts.len(),
        w2.ls[j].acts[n] is Sent,
    ensures
        s.slots.contains_key(d) && w2.who.contains_key(d) && w2.who[d] == j,
{
    let a = w2.ls[j].acts[n];
    let (d, m) = choose|d: ConnId, m: int| #[trigger] logged_since(s, t, d, m, a->Sent_at, a->Sent_ps) && w2.who.contains_key(d)
        && w2.who[d] == j;
    d
}

/// ... and of no other than `c`, which leads it.
proof fn lemma_sent_of(s: SpecServer, t: SpecServer, w: World, w2: World, j: int, n: int, c: ConnId)
    requires
        crate::outs::sends_new(s, t, w, w2),
        world_ok(t, w2),
        0 <= j < w.ls.len() <= w2.ls.len(),
        w2.who.contains_key(c) && w2.who[c] == j,
        w.ls[j].acts.len() <= n < w2.ls[j].acts.len(),
        w2.ls[j].acts[n] is Sent,
    ensures
        exists|m: int| #[trigger] logged_since(s, t, c, m, w2.ls[j].acts[n]->Sent_at, w2.ls[j].acts[n]->Sent_ps),
{
    let a = w2.ls[j].acts[n];
    let (d, m) = choose|d: ConnId, m: int| #[trigger] logged_since(s, t, d, m, a->Sent_at, a->Sent_ps) && w2.who.contains_key(d)
        && w2.who[d] == j;
    assert(d == c);
    assert(logged_since(s, t, c, m, a->Sent_at, a->Sent_ps));
}

/// One unit keeps `flown_ok`.
#[verifier::spinoff_prover]
proof fn lemma_flown_next(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        flown_ok(run[k], cfg, led_of(run, units, k).0),
    ensures
        flown_ok(run[k + 1], cfg, led_of(run, units, k + 1).0),
{
    hide(server_ok_run);
    hide(run_ok);
    let (t, w2) = (run[k + 1], led_of(run, units, k + 1).0);
    assert forall|c: ConnId, n: int| #![trigger hello_sent(t.hist, cfg, w2.ls[w2.who[c]], n)] t.slots.contains_key(c) && hello_sent(
        t.hist, cfg, w2.ls[w2.who[c]], n) implies keys_shown(t.slots[c].q.h3s.conn) by {
        lemma_flown_each(h, cfg, run, units, k, c, n);
    }
    reveal(flown_ok);
}

#[verifier::spinoff_prover]
proof fn lemma_flown_each(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        flown_ok(run[k], cfg, led_of(run, units, k).0),
        run[k + 1].slots.contains_key(c),
        hello_sent(run[k + 1].hist, cfg, led_of(run, units, k + 1).0.ls[led_of(run, units, k + 1).0.who[c]], n),
    ensures
        keys_shown(run[k + 1].slots[c].q.h3s.conn),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    assert(hello_sent(run[k + 1].hist, cfg, life_at(run, units, k + 1, c), n)) by {
        reveal(life_at);
    }
    lemma_flown_one(h, cfg, run, units, k, c, n);
    reveal(slot_shown);
}

/// The induction's hypothesis at one connection and act.
proof fn lemma_flown_at(s: SpecServer, cfg: SpecConfig, w: World, c: ConnId, n: int)
    requires
        flown_ok(s, cfg, w),
        s.slots.contains_key(c),
        hello_sent(s.hist, cfg, w.ls[w.who[c]], n),
    ensures
        keys_shown(s.slots[c].q.h3s.conn),
{
    reveal(flown_ok);
}

/// An act the life already had is judged the same by the longer history.
#[verifier::spinoff_prover]
proof fn lemma_hello_back(g: Seq<Ev>, g2: Seq<Ev>, cfg: SpecConfig, l: Life, l2: Life, n: int)
    requires
        g.is_prefix_of(g2),
        life_grows(l, l2),
        all_within(l.acts, g.len() as int),
        0 <= n < l.acts.len(),
        hello_sent(g2, cfg, l2, n),
    ensures
        hello_sent(g, cfg, l, n),
{
    hide(tls);
    reveal(hello_sent);
    assert(l2.acts.take(n) =~= l.acts.take(n) && l2.acts[n] == l.acts[n]) by {
        assert forall|x: int| 0 <= x <= n implies l2.acts[x] == l.acts[x] by {
            assert(l.acts[x] == l2.acts.take(l.acts.len() as int)[x]);
        }
    }
    let a = l.acts.take(n);
    assert forall|x: int| 0 <= x < a.len() implies ((#[trigger] a[x]) matches Act::Tls { rand, .. } ==> 0 <= rand < g.len()) by {
        assert(within(l.acts[x], g.len() as int));
    }
    crate::came::lemma_tls_same(g, g2, cfg, l, l2, a);
}

#[verifier::spinoff_prover]
proof fn lemma_flown_one(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k + 1].slots.contains_key(c),
        flown_ok(run[k], cfg, led_of(run, units, k).0),
        hello_sent(run[k + 1].hist, cfg, life_at(run, units, k + 1, c), n),
    ensures
        slot_shown(run[k + 1], c),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    if !run[k].slots.contains_key(c) {
        lemma_new_conn(h, cfg, run, units, k, c, n);
    } else {
        lemma_flown_had(h, cfg, run, units, k, c, n);
    }
}

/// `lemma_flown_one` of a connection that was there before the unit.
#[verifier::spinoff_prover]
proof fn lemma_flown_had(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k + 1].slots.contains_key(c),
        flown_ok(run[k], cfg, led_of(run, units, k).0),
        hello_sent(run[k + 1].hist, cfg, life_at(run, units, k + 1, c), n),
        run[k].slots.contains_key(c),
    ensures
        slot_shown(run[k + 1], c),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    if n < life_at(run, units, k, c).acts.len() {
        lemma_old_act(h, cfg, run, units, k, c, n);
    } else {
        lemma_new_act(h, cfg, run, units, k, c, n);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_new_conn(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k + 1].slots.contains_key(c),
        !run[k].slots.contains_key(c),
        hello_sent(run[k + 1].hist, cfg, life_at(run, units, k + 1, c), n),
    ensures
        false,
{
    hide(server_ok_run);
    hide(run_ok);
    let l2 = life_at(run, units, k + 1, c);
    lemma_hello_is_sent(run[k + 1].hist, cfg, l2, n);
    reveal(life_at);
    lemma_step_born(h, cfg, run, units, k, c, n);
}

#[verifier::spinoff_prover]
proof fn lemma_old_act(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k + 1].slots.contains_key(c),
        run[k].slots.contains_key(c),
        flown_ok(run[k], cfg, led_of(run, units, k).0),
        hello_sent(run[k + 1].hist, cfg, life_at(run, units, k + 1, c), n),
        n < life_at(run, units, k, c).acts.len(),
    ensures
        slot_shown(run[k + 1], c),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(led_of);
    lemma_old_hello(h, cfg, run, units, k, c, n);
    lemma_old_shown(h, cfg, run, units, k, c, n);
}

#[verifier::spinoff_prover]
proof fn lemma_old_shown(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        run[k + 1].slots.contains_key(c),
        run[k].slots.contains_key(c),
        flown_ok(run[k], cfg, led_of(run, units, k).0),
        hello_sent(run[k].hist, cfg, life_at(run, units, k, c), n),
    ensures
        slot_shown(run[k + 1], c),
{
    hide(server_ok_run);
    lemma_flown_at_life(run, units, cfg, k, c, n);
    lemma_stays_shown(h, cfg, run, units, k, c);
}

#[verifier::spinoff_prover]
proof fn lemma_old_hello(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k + 1].slots.contains_key(c),
        run[k].slots.contains_key(c),
        hello_sent(run[k + 1].hist, cfg, life_at(run, units, k + 1, c), n),
        n < life_at(run, units, k, c).acts.len(),
    ensures
        hello_sent(run[k].hist, cfg, life_at(run, units, k, c), n),
{
    hide(server_ok_run);
    hide(run_ok);
    let l2 = life_at(run, units, k + 1, c);
    let l = life_at(run, units, k, c);
    lemma_hello_is_sent(run[k + 1].hist, cfg, l2, n);
    lemma_step_life_at(h, cfg, run, units, k, c);
    lemma_acts_at(h, cfg, run, units, k, c);
    lemma_hello_back(run[k].hist, run[k + 1].hist, cfg, l, l2, n);
}

proof fn lemma_step_life_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        run[k + 1].slots.contains_key(c),
        run[k].slots.contains_key(c),
    ensures
        run[k].hist.is_prefix_of(run[k + 1].hist),
        life_grows(life_at(run, units, k, c), life_at(run, units, k + 1, c)),
{
    hide(server_ok_run);
    lemma_step_life(h, cfg, run, units, k, c);
    reveal(life_at);
}

#[verifier::spinoff_prover]
proof fn lemma_acts_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c),
        run[k + 1].slots.contains_key(c),
    ensures
        all_within(life_at(run, units, k, c).acts, run[k].hist.len() as int),
{
    hide(server_ok_run);
    hide(run_ok);
    lemma_step_life(h, cfg, run, units, k, c);
    crate::shut_silent::lemma_acts_in(h, cfg, run, units, k, c);
    reveal(life_at);
}

proof fn lemma_flown_at_life(run: Seq<SpecServer>, units: Seq<Unit>, cfg: SpecConfig, k: int, c: ConnId, n: int)
    requires
        flown_ok(run[k], cfg, led_of(run, units, k).0),
        run[k].slots.contains_key(c),
        hello_sent(run[k].hist, cfg, life_at(run, units, k, c), n),
    ensures
        keys_shown(run[k].slots[c].q.h3s.conn),
{
    reveal(life_at);
    lemma_flown_at(run[k], cfg, led_of(run, units, k).0, c, n);
}

proof fn lemma_stays_shown(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        run[k + 1].slots.contains_key(c),
        run[k].slots.contains_key(c),
        keys_shown(run[k].slots[c].q.h3s.conn),
    ensures
        slot_shown(run[k + 1], c),
{
    hide(server_ok_run);
    lemma_shown_step(h, cfg, run, units, k, c);
    reveal(slot_shown);
}

#[verifier::spinoff_prover]
proof fn lemma_new_act(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k + 1].slots.contains_key(c),
        run[k].slots.contains_key(c),
        hello_sent(run[k + 1].hist, cfg, life_at(run, units, k + 1, c), n),
        life_at(run, units, k, c).acts.len() <= n,
    ensures
        slot_shown(run[k + 1], c),
{
    hide(server_ok_run);
    hide(run_ok);
    let l2 = life_at(run, units, k + 1, c);
    lemma_hello_is_sent(run[k + 1].hist, cfg, l2, n);
    let m = lemma_step_sent_at(h, cfg, run, units, k, c, n);
    lemma_answered_at(h, cfg, run, units, k + 1, c, n);
    assert(shown_due(run[k], run[k + 1], cfg, c, l2, m, n)) by {
        reveal(shown_due);
    }
    lemma_new_sent(h, cfg, run, units, k, c, l2, n, m);
}

proof fn lemma_step_sent_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, n: int) -> (m: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        run[k + 1].slots.contains_key(c),
        run[k].slots.contains_key(c),
        life_at(run, units, k, c).acts.len() <= n,
        n < life_at(run, units, k + 1, c).acts.len(),
        life_at(run, units, k + 1, c).acts[n] is Sent,
    ensures
        run[k].slots[c].q.h3s.conn.v_out_log().len() <= m < run[k + 1].slots[c].q.h3s.conn.v_out_log().len(),
        run[k + 1].slots[c].q.h3s.conn.v_out_log()[m].packets == life_at(run, units, k + 1, c).acts[n]->Sent_ps,
{
    hide(server_ok_run);
    reveal(life_at);
    lemma_step_sent(h, cfg, run, units, k, c, n)
}

proof fn lemma_answered_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        hello_sent(run[k].hist, cfg, life_at(run, units, k, c), n),
    ensures
        tls_sent(answers(run[k].slots[c].q.log), PacketKind::Handshake).len() > 0,
{
    hide(server_ok_run);
    reveal(life_at);
    lemma_answered(h, cfg, run, units, k, c, n);
}

proof fn lemma_hello_is_sent(g: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        hello_sent(g, cfg, l, n),
    ensures
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
{
    hide(tls);
    reveal(hello_sent);
}

/// What a connection that was there sends now: a datagram of its own `transmit`.
#[verifier::spinoff_prover]
proof fn lemma_new_sent(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, l: Life, n: int, m: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c),
        run[k + 1].slots.contains_key(c),
        shown_due(run[k], run[k + 1], cfg, c, l, m, n),
    ensures
        slot_shown(run[k + 1], c),
{
    hide(server_ok_run);
    hide(run_ok);
    if units[k] is Transmit && units[k]->slot == c {
        lemma_sent_there(h, cfg, run, units, k, c);
        lemma_dgram_shown(run[k], c, units[k]->Transmit_now, run[k + 1], cfg, l, m, n);
        assert(slot_shown(run[k + 1], c)) by {
            reveal(slot_shown);
        }
    } else {
        lemma_due_grew(run[k], run[k + 1], cfg, c, l, m, n);
        lemma_quiet_len(h, cfg, run, units, k, c);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_dgram_shown(old: SpecServer, c: ConnId, now: u64, new: SpecServer, cfg: SpecConfig, l: Life, m: int, n: int)
    requires
        sent_by(old, c, now, new),
        shown_due(old, new, cfg, c, l, m, n),
    ensures
        keys_shown(new.slots[c].q.h3s.conn),
{
    hide(answers);
    hide(tls_sent);
    reveal(shown_due);
    lemma_hello_dgram(new.slots[c].q, new.hist, cfg, l, m, n);
    lemma_unit_shown(old, c, now, new, m);
}

#[verifier::spinoff_prover]
proof fn lemma_sent_there(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Transmit && units[k]->slot == c,
    ensures
        sent_by(run[k], c, units[k]->Transmit_now, run[k + 1]),
{
    hide(server_ok_run);
    hide(unit_ok);
    hide(unit_turn);
    hide(unit_step);
    hide(admitted_ok);
    lemma_led_heard(h, cfg, run, units, k);
    lemma_run_unit(h, cfg, run, units, k);
    assert(unit_step(run[k], units[k], run[k + 1])) by {
        reveal(unit_ok);
    }
    assert(sent_by(run[k], c, units[k]->Transmit_now, run[k + 1])) by {
        reveal(unit_step);
        reveal(sent_by);
    }
}

proof fn lemma_same_len(p: SpecQuicServer, q: SpecQuicServer)
    requires
        sent_log(q) == sent_log(p),
    ensures
        q.h3s.conn.v_out_log().len() == p.h3s.conn.v_out_log().len(),
{
    assert(sent_log(p).len() == p.h3s.conn.v_out_log().len());
    assert(sent_log(q).len() == q.h3s.conn.v_out_log().len());
}

/// Any other unit leaves the log as it was.
#[verifier::spinoff_prover]
proof fn lemma_quiet_len(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c),
        !(units[k] is Transmit && units[k]->slot == c),
    ensures
        run[k + 1].slots[c].q.h3s.conn.v_out_log().len() == run[k].slots[c].q.h3s.conn.v_out_log().len(),
{
    hide(server_ok_run);
    hide(run_ok);
    crate::gone_late::lemma_quiet_sent(h, cfg, run, units, k, c);
    lemma_same_len(run[k].slots[c].q, run[k + 1].slots[c].q);
}

/// The datagram of the act is one that may carry the ServerHello.
proof fn lemma_hello_dgram(q: SpecQuicServer, g: Seq<Ev>, cfg: SpecConfig, l: Life, m: int, n: int)
    requires
        hello_sent(g, cfg, l, n),
        0 <= m < q.h3s.conn.v_out_log().len(),
        q.h3s.conn.v_out_log()[m].packets == l.acts[n]->Sent_ps,
    ensures
        carries_hello(q.h3s.conn.v_out_log()[m]),
{
    hide(tls);
    reveal(hello_sent);
    let ps = l.acts[n]->Sent_ps;
    let dg = q.h3s.conn.v_out_log()[m];
    assert(dg.packets == ps);
    let (a, b) = choose|a: int, b: int| 0 <= a < ps.len() && ps[a].kind is Initial && 0 <= b < ps[a].frames.len()
        && #[trigger] ps[a].frames[b] is Crypto;
    assert(dg.packets[a].frames[b] is Crypto);
}

/// What is known of a slot tells its TLS.
proof fn lemma_known_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer)
    requires
        known(h, cfg, l, q),
    ensures
        crate::heard_step::slot_told(h, cfg, l, q),
{
    reveal(known);
}

proof fn lemma_hello_flight(g: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        hello_sent(g, cfg, l, n),
    ensures
        0 <= n < l.acts.len(),
        tls_messages(tls(g, cfg, l, l.acts.take(n)).1, Level::Handshake).len() > 0,
{
    hide(tls);
    reveal(hello_sent);
}

proof fn lemma_flight_sent(ev: Seq<SpecTlsEvent>)
    requires
        tls_messages(ev, Level::Handshake).len() > 0,
    ensures
        tls_sent(ev, PacketKind::Handshake).len() > 0,
{
    crate::spoken::lemma_messages(ev, PacketKind::Handshake);
}

/// What TLS had answered before an act is within what it has answered at the view.
#[verifier::spinoff_prover]
proof fn lemma_answered(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, n: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        hello_sent(run[k].hist, cfg, led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]], n),
    ensures
        tls_sent(answers(run[k].slots[c].q.log), PacketKind::Handshake).len() > 0,
{
    hide(server_ok_run);
    hide(tls);
    let (s, w) = (run[k], led_of(run, units, k).0);
    let (l, q) = (w.ls[w.who[c]], s.slots[c].q);
    crate::owed::lemma_slot_known(h, cfg, run, units, k, c);
    lemma_known_told(s.hist, s.cfg, l, q);
    crate::home_rtt::lemma_cfg_upto(h, cfg, run, units, k);
    crate::uses_held::lemma_tls_is(s.hist, cfg, l, q, l, l.acts);
    let ev = tls(s.hist, cfg, l, l.acts).1;
    assert(tls_messages(ev, Level::Handshake).len() > 0) by {
        lemma_hello_flight(s.hist, cfg, l, n);
        crate::uses_held::lemma_tls_grows(s.hist, cfg, l, l.acts, n, Level::Handshake);
    }
    assert(ev == answers(q.log));
    lemma_flight_sent(answers(q.log));
}

/// No unit unwrites what TLS wrote.
proof fn lemma_shown_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        shown_kept(run[k], run[k + 1], c),
{
    reveal(crate::closes::closes_ok);
}

/// `flown_ok` at every view of a run.
pub(crate) proof fn lemma_flown(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        flown_ok(run[k], cfg, led_of(run, units, k).0),
    decreases k,
{
    hide(run_ok);
    if k == 0 {
        reveal(flown_ok);
        assert(run[0].slots =~= Map::empty()) by {
            reveal(server_ok_run);
            reveal(run_ok);
        }
    } else {
        lemma_flown(h, cfg, run, units, k - 1);
        lemma_flown_next(h, cfg, run, units, k - 1);
    }
}

/// An act with a CRYPTO frame in an Initial packet, TLS having answered with a flight before it.
pub(crate) proof fn lemma_is_hello(g: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, j: int, m: int)
    requires
        0 <= n < l.acts.len() && l.acts[n] is Sent && 0 <= j < l.acts[n]->Sent_ps.len() && l.acts[n]->Sent_ps[j].kind is Initial,
        0 <= m < l.acts[n]->Sent_ps[j].frames.len() && l.acts[n]->Sent_ps[j].frames[m] is Crypto,
        tls_messages(tls(g, cfg, l, l.acts.take(n)).1, Level::Handshake).len() > 0,
    ensures
        hello_sent(g, cfg, l, n),
{
    hide(tls);
    reveal(hello_sent);
}

/// A connection whose keys never showed sent no such packet.
pub(crate) proof fn lemma_unshown_no_hello(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].slots.contains_key(c),
        !keys_shown(run[k].slots[c].q.h3s.conn),
    ensures
        forall|n: int| !(#[trigger] hello_sent(run[k].hist, cfg, led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]], n)),
{
    hide(server_ok_run);
    hide(run_ok);
    lemma_flown(h, cfg, run, units, k);
    let w = led_of(run, units, k).0;
    assert forall|n: int| !(#[trigger] hello_sent(run[k].hist, cfg, w.ls[w.who[c]], n)) by {
        reveal(flown_ok);
    }
}

} // verus!

//! What the server's run says, at every view, of each connection it has, for D1 (docs/master-theorem.md): its record gives the reason if
//! it closed (`why_told`), the packets it processed are those its log has (`pkts_told`), and each came when the life its slot leads had
//! sent the datagrams that the connection was judged by (`placed`). quictls says the first two of each call; here they are composed.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::credit::*;
use crate::exact::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::numbers::*;
use crate::outs::*;
use crate::theorem::*;
use crate::wrote::*;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log;
use quic::conn::rx_between;
use quic::datagram::{PathId, SpecOutDatagram};
use quic::route::ConnId;
use quictls::api_spec::qs_acts::{got_pkts, lemma_got_push};
use quictls::api_spec::qs_link::{pkts_told, rx_pkts};
use quictls::api_spec::qs_held::log_ext;
use quictls::api_spec::qs_step::transmit_step;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::glue::TlsCall;
use quictls::pkts_run::{lemma_accept_pkts, lemma_pkts_step};
use quictls::qsg::sends::lemma_sent_accept;
use quictls::api_spec::tls_broke::{clean, unbroken};
use quictls::unbroken::{lemma_clean_sent, lemma_unbroken_accept, lemma_unbroken_step};
use quictls::why_known::{lemma_accept_known, lemma_close_reasoned, lemma_known_step, one_call, reasoned, why_told};

verus! {

/// The packet that act `n` of `a` took in is `rx`'s next, and came when what the acts before had sent was sent.
pub open spec fn placed_at(a: Seq<Act>, rx: Seq<RxPkt>, n: int) -> bool {
    let q = a.take(n);
    a[n] is Opened ==> packets_opened(q) < rx.len() && rx[packets_opened(q) as int].sent == sents(q).len()
}

/// `a` took in the packets `rx`, each when it had sent what `rx` says.
#[verifier::opaque]
pub open spec fn placed(a: Seq<Act>, rx: Seq<RxPkt>) -> bool {
    &&& packets_opened(a) == rx.len()
    &&& forall|n: int| 0 <= n < a.len() ==> #[trigger] placed_at(a, rx, n)
}

/// More acts took in no fewer packets, and sent no fewer datagrams.
pub proof fn lemma_counts(a: Seq<Act>, n: int)
    requires
        0 <= n <= a.len(),
    ensures
        packets_opened(a.take(n)) <= packets_opened(a),
        sents(a.take(n)).len() <= sents(a).len(),
        n < a.len() && a[n] is Opened ==> packets_opened(a.take(n)) < packets_opened(a),
    decreases a.len(),
{
    if n == a.len() {
        assert(a.take(n) =~= a);
    } else {
        let q = a.drop_last();
        lemma_counts(q, n);
        assert(q.take(n) =~= a.take(n));
        if n < q.len() {
            assert(q[n] == a[n]);
        }
    }
}

/// Acts that took in packets sent nothing, or the other way round.
#[verifier::spinoff_prover]
proof fn lemma_placed_on(a: Seq<Act>, x: Seq<RxPkt>, b: Seq<Act>, y: Seq<RxPkt>)
    requires
        placed(a, x),
        a.is_prefix_of(b),
        packets_opened(b) == y.len(),
        x.len() <= y.len(),
        forall|j: int| 0 <= j < y.len() ==> if j < x.len() {
            #[trigger] y[j] == x[j]
        } else {
            y[j].sent == sents(a).len()
        },
        x.len() == y.len() || sents(a).len() == sents(b).len(),
    ensures
        placed(b, y),
{
    reveal(placed);
    let m = a.len() as int;
    assert(b.take(m) =~= a);
    assert forall|n: int| 0 <= n < b.len() implies #[trigger] placed_at(b, y, n) by {
        if b[n] is Opened {
            let q = b.take(n);
            lemma_counts(b, n);
            if n < m {
                assert(a.take(n) =~= q);
                assert(placed_at(a, x, n));
            } else {
                assert(q.take(m) =~= a);
                lemma_counts(q, m);
            }
        }
    }
}

/// The acts took in as many packets as the log they are told by.
pub proof fn lemma_opened_count(h: Seq<Ev>, a: Seq<Act>)
    ensures
        packets_opened(a) == got_pkts(raw(h, a)).len(),
    decreases a.len(),
{
    if a.len() > 0 {
        let q = a.drop_last();
        lemma_opened_count(h, q);
        assert(raw(h, a) =~= raw(h, q).push(raw1(h, a.last())));
        lemma_got_push(raw(h, q), raw1(h, a.last()));
    } else {
        assert(got_pkts(raw(h, a)).len() == 0);
    }
}

/// The log's first entry after the birth is a packet that the life has an act for.
#[verifier::opaque]
pub open spec fn first_rx(log: Seq<TlsCall>) -> bool {
    log.len() > 1 && log[0] is Born && (log[1] is Got || log[1] is Bad) && kept(log[1])
}

/// Once `q` sent a CONNECTION_CLOSE, its record gives the reason, whatever became of `q` since.
#[verifier::opaque]
pub open spec fn close_told(q: SpecQuicServer) -> bool {
    (exists|i: int| 0 <= i < sent_log(q).len() && has_close(#[trigger] sent_log(q)[i])) ==> reasoned(q)
}

/// A connection and the life that its slot leads.
pub open spec fn led_ok(l: Life, q: SpecQuicServer) -> bool {
    &&& first_rx(q.log)
    &&& why_told(q)
    &&& close_told(q)
    &&& pkts_told(q)
    &&& unbroken(q)
    &&& placed(l.acts, q.h3s.conn.rx_log)
}

#[verifier::opaque]
pub open spec fn all_led(s: SpecServer, w: World) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> led_ok(w.ls[w.who[c]], s.slots[c].q)
}

proof fn lemma_rx_len(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer)
    requires
        slot_told(h, cfg, l, q),
        pkts_told(q),
    ensures
        packets_opened(l.acts) == q.h3s.conn.rx_log.len(),
{
    reveal(told_by);
    reveal(pkts_told);
    lemma_opened_count(h, l.acts);
    lemma_pkts_norm(raw(h, l.acts));
    lemma_pkts_norm(q.log);
}

/// What a step of the shell's on a connection keeps.
#[verifier::spinoff_prover]
proof fn lemma_moved_known(names: Seq<Seq<u8>>, a: SpecQuicServer, b: SpecQuicServer)
    requires
        conn_moved(names, a, b),
        why_told(a),
        pkts_told(a),
        unbroken(a),
    ensures
        why_told(b),
        pkts_told(b),
        unbroken(b),
        first_rx(a.log) ==> first_rx(b.log),
        reasoned(a) ==> reasoned(b),
        rx_between(a.h3s.conn, b.h3s.conn),
{
    if a != b {
        assert(one_call(a, b));
        lemma_known_step(a, b);
        lemma_pkts_step(a, b);
        lemma_unbroken_step(a, b);
        reveal(log_ext);
        reveal(first_rx);
    }
}

/// A connection the unit found, whose life went on from `l` to `m`.
#[verifier::spinoff_prover]
proof fn lemma_slot_on(names: Seq<Seq<u8>>, h: Seq<Ev>, cfg: SpecConfig, l: Life, a: SpecQuicServer, m: Life, b: SpecQuicServer)
    requires
        led_ok(l, a),
        conn_moved(names, a, b),
        l.acts.is_prefix_of(m.acts),
        slot_told(h, cfg, m, b),
        sents(l.acts) == sent_log(a),
        sents(m.acts) == sent_log(b),
        a.log == b.log || sent_log(a) == sent_log(b),
        sent_log(a) == sent_log(b) || close_told(b),
    ensures
        led_ok(m, b),
{
    reveal(close_told);
    lemma_moved_known(names, a, b);
    lemma_rx_len(h, cfg, m, b);
    lemma_unfold_v_out_log(a.h3s.conn);
    lemma_unfold_v_out_log(b.h3s.conn);
    let (x, y) = (a.h3s.conn.rx_log, b.h3s.conn.rx_log);
    assert(sents(l.acts).len() == a.h3s.conn.out_log.len() && sents(m.acts).len() == b.h3s.conn.out_log.len());
    if a.log == b.log {
        assert(x.len() == y.len()) by {
            reveal(pkts_told);
            assert(rx_pkts(a.h3s.conn).len() == rx_pkts(b.h3s.conn).len());
        }
    }
    lemma_placed_on(l.acts, x, m.acts, y);
}

proof fn lemma_first_born(d: Seq<u8>, now: u64, r: quictls::api_spec::qs_view::SpecRand, tp: quic::tp::TransportParams, q: SpecQuicServer,
    ev: Seq<quic::h3s_event::AppEvent>)
    requires
        quictls::api_spec::qs_step::accepted_ok(d, 0, now, r, tp, Some(q), ev),
    ensures
        first_rx(q.log),
{
    reveal(quictls::api_spec::qs_step::accepted_ok);
    reveal(quictls::api_spec::qs_heard::born_by);
    reveal(quictls::api_spec::qs_heard::log_by);
    reveal(log_ext);
    reveal(quictls::api_spec::qs_taken::first_entry);
    reveal(first_rx);
    let od = quictls::cids::initial_od(d)->0;
    assert(quictls::api_spec::qs_taken::first_entry(q.log, od));
    assert(q.log.len() > 1);
    assert(q.log[1] is Got || q.log[1] is Bad);
    assert(kept(q.log[1]));
    let z = seq![TlsCall::Born { odcid: od }];
    assert(log_ext(z, q.log));
    assert(q.log[0] == z[0]);
}

/// A connection the unit made.
#[verifier::spinoff_prover]
proof fn lemma_slot_born(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, m: Life)
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c),
        !old.slots.contains_key(c),
        slot_told(new.hist, new.cfg, m, new.slots[c].q),
        sents(m.acts) == sent_log(new.slots[c].q),
    ensures
        led_ok(m, new.slots[c].q),
{
    let (d, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    let q = new.slots[c].q;
    lemma_accept_known(d, 0, now, r, tp, q, ev);
    lemma_unbroken_accept(d, 0, now, r, tp, q, ev);
    lemma_first_born(d, now, r, tp, q, ev);
    lemma_accept_pkts(d, 0, now, r, tp, q, ev);
    quictls::cids::lemma_accept_state(d, 0, now, r, tp, q, ev);
    lemma_sent_accept(d, 0, now, r, tp, q, ev);
    lemma_rx_len(new.hist, new.cfg, m, q);
    lemma_unfold_v_out_log(q.h3s.conn);
    assert(close_told(q)) by {
        reveal(close_told);
    }
    let none = Seq::<Act>::empty();
    assert(placed(none, Seq::empty())) by {
        reveal(placed);
    }
    lemma_placed_on(none, Seq::empty(), m.acts, q.h3s.conn.rx_log);
}

/// A slot leads the life it led.
pub open spec fn led_carried(w: World, w2: World) -> bool {
    forall|c: ConnId| #[trigger] w2.who.contains_key(c) && w.who.contains_key(c) ==> w2.who[c] == w.who[c]
}

/// Each connection that stayed made its move.
pub open spec fn slots_moved(names: Seq<Seq<u8>>, old: SpecServer, new: SpecServer) -> bool {
    forall|c: ConnId| old.slots.contains_key(c) && #[trigger] new.slots.contains_key(c) ==> conn_moved(names, old.slots[c].q, new.slots[c].q)
}

/// One unit.
#[verifier::spinoff_prover]
proof fn lemma_unit_led(names: Seq<Seq<u8>>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        unit_ok(old, u, new),
        world_ok(old, w),
        logs_ok(old, w),
        sends_told(new, w2),
        led_carried(w, w2),
        grows(w.ls, w2.ls),
        u is Transmit ==> logs_kept(old, new),
        u is Transmit ==> closes_told(old, new),
        !(u is Transmit) ==> logs_same(old, new),
        slots_moved(names, old, new),
        all_led(old, w),
    ensures
        all_led(new, w2),
{
    hide(unit_ok);
    reveal(all_led);
    reveal(heard_ok);
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies led_ok(w2.ls[w2.who[c]], new.slots[c].q) by {
        assert(new.slots.dom().contains(c));
        let m = w2.ls[w2.who[c]];
        if w.who.contains_key(c) {
            assert(old.slots.dom().contains(c));
            assert(old.slots.contains_key(c) && new.slots.contains_key(c));
            let l = w.ls[w.who[c]];
            assert(life_grows(l, m));
            assert(sents(l.acts) == sent_log(old.slots[c].q));
            lemma_slot_on(names, new.hist, new.cfg, l, old.slots[c].q, m, new.slots[c].q);
        } else {
            assert(!old.slots.contains_key(c)) by {
                assert(!w.who.dom().contains(c));
                assert(!old.slots.dom().contains(c));
            }
            lemma_slot_born(old, u, new, c, m);
        }
    }
}

/// The unit moved no connection's log.
pub open spec fn logs_kept(old: SpecServer, new: SpecServer) -> bool {
    forall|c: ConnId| old.slots.contains_key(c) && #[trigger] new.slots.contains_key(c) ==> new.slots[c].q.log == old.slots[c].q.log
}

/// A transmit logs nothing for TLS.
#[verifier::spinoff_prover]
proof fn lemma_sent_logs(old: SpecServer, slot: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, slot, now, new),
    ensures
        logs_kept(old, new),
{
    lemma_chain_ends(old, slot, now, new);
}

/// Each connection the unit left sent what it had, or its close has a reason.
pub open spec fn closes_told(old: SpecServer, new: SpecServer) -> bool {
    forall|c: ConnId| old.slots.contains_key(c) && #[trigger] new.slots.contains_key(c) ==> sent_log(old.slots[c].q) == sent_log(new.slots[c].q)
        || close_told(new.slots[c].q)
}

/// One `transmit`.
#[verifier::spinoff_prover]
proof fn lemma_one_told(a: SpecQuicServer, now: u64, b: SpecQuicServer, r: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(a, now, b, r, out),
        why_told(a),
        close_told(a),
    ensures
        why_told(b),
        close_told(b),
{
    assert(one_call(a, b));
    lemma_known_step(a, b);
    let d = crate::shut::lemma_one_sent(a, now, b, r, out);
    reveal(close_told);
    if r is Some && has_close(d.packets) {
        let l = b.h3s.conn.v_out_log().last();
        assert(sent_log(b).last() == l.packets);
        assert(sent_log(b).last() == d.packets);
        lemma_close_reasoned(a, now, b, r, out);
    } else {
        assert forall|i: int| 0 <= i < sent_log(b).len() && has_close(#[trigger] sent_log(b)[i]) implies reasoned(b) by {
            assert(i < sent_log(a).len() && sent_log(a)[i] == sent_log(b)[i]);
        }
    }
}

proof fn lemma_chain_told(old: SpecServer, slot: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, j: int)
    requires
        sends_chain(old, slot, now, new, chain, paths),
        why_told(chain[0]),
        close_told(chain[0]),
        0 <= j <= paths.len(),
    ensures
        why_told(chain[j]),
        close_told(chain[j]),
    decreases j,
{
    if j > 0 {
        let i = j - 1;
        lemma_chain_told(old, slot, now, new, chain, paths, i);
        let n0 = old.hist.len() as int;
        assert(sent_at(new.hist, n0, old.slots[slot], now, paths, chain, i));
        lemma_one_told(chain[i], now, chain[i + 1], Some(paths[i]), new.hist[n0 + i]->Sent_bytes);
    }
}

/// A transmit's closes have their reasons.
#[verifier::spinoff_prover]
proof fn lemma_sent_told(old: SpecServer, slot: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, slot, now, new),
        why_told(old.slots[slot].q),
        close_told(old.slots[slot].q),
    ensures
        closes_told(old, new),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
    let k = paths.len() as int;
    lemma_chain_told(old, slot, now, new, chain, paths, k);
    assert(chain.last() == chain[k + 1]);
    if !(k > 0 && chain[k + 1] == chain[k]) {
        lemma_one_told(chain[k], now, chain[k + 1], None, Seq::empty());
    }
}

/// What a transmit unit moves of its connection.
#[verifier::spinoff_prover]
proof fn lemma_transmit_led(old: SpecServer, c: ConnId, now: u64, new: SpecServer, w: World)
    requires
        sent_ok(old, c, now, new),
        world_ok(old, w),
        all_led(old, w),
    ensures
        logs_kept(old, new),
        closes_told(old, new),
{
    lemma_sent_logs(old, c, now, new);
    assert(old.slots.dom().contains(c));
    assert(w.who.dom().contains(c));
    assert(led_ok(w.ls[w.who[c]], old.slots[c].q)) by {
        reveal(all_led);
        assert(w.who.contains_key(c));
    }
    lemma_sent_told(old, c, now, new);
}

/// What a unit of a run moves of the lives that its slots lead (split from `lemma_led_known` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_run_carried(run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        0 <= i < units.len(),
        carried(led_of(run, units, i).0, acts_next(run[i], units[i], run[i + 1], led_of(run, units, i).0)),
    ensures
        led_carried(led_of(run, units, i).0, led_of(run, units, i + 1).0),
{
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let w1 = acts_next(run[i], units[i], run[i + 1], w);
    assert(w2.who == w1.who && w2.ls.len() == w1.ls.len()) by {
        reveal(led_next);
    }
}

/// A unit that transmits is a `sent_ok` (split for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_unit_sends(old: SpecServer, slot: ConnId, now: u64, new: SpecServer)
    requires
        unit_ok(old, Unit::Transmit { slot, now }, new),
    ensures
        sent_ok(old, slot, now, new),
{
    hide(sent_ok);
    hide(admitted_ok);
}

/// What a unit that transmits moves of its connection.
#[verifier::spinoff_prover]
proof fn lemma_unit_sent(old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        unit_ok(old, u, new),
        world_ok(old, w),
        all_led(old, w),
    ensures
        u is Transmit ==> logs_kept(old, new) && closes_told(old, new),
{
    hide(world_ok);
    hide(logs_kept);
    hide(closes_told);
    hide(sent_ok);
    hide(unit_ok);
    if u is Transmit {
        lemma_unit_sends(old, u->Transmit_slot, u->Transmit_now, new);
        lemma_transmit_led(old, u->Transmit_slot, u->Transmit_now, new, w);
    }
}

/// One unit of a run (split from `lemma_led_known` for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_led_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        all_led(run[i], led_of(run, units, i).0),
    ensures
        all_led(run[i + 1], led_of(run, units, i + 1).0),
{
    hide(server_ok_run);
    hide(led_of);
    hide(unit_ok);
    hide(world_ok);
    hide(logs_ok);
    hide(sends_told);
    hide(slots_said);
    hide(logs_same);
    hide(logs_kept);
    hide(closes_told);
    hide(led_carried);
    hide(grows);
    hide(carried);
    hide(slots_moved);
    let (old, u, new, w, w2) = (run[i], units[i], run[i + 1], led_of(run, units, i).0, led_of(run, units, i + 1).0);
    lemma_led_told(h, cfg, run, units, i);
    lemma_led_grown(h, cfg, run, units, i);
    lemma_run_led(h, cfg, run, units, i);
    lemma_run_moved(h, cfg, run, units, i);
    lemma_unit_sent(old, u, new, w);
    lemma_run_carried(run, units, i);
    // Each for itself: asked all at once by the call they are past the rlimit.
    assert(unit_ok(old, u, new));
    assert(world_ok(old, w));
    assert(logs_ok(old, w));
    assert(sends_told(new, w2));
    assert(led_carried(w, w2));
    assert(grows(w.ls, w2.ls));
    assert(u is Transmit ==> logs_kept(old, new));
    assert(u is Transmit ==> closes_told(old, new));
    assert(!(u is Transmit) ==> logs_same(old, new));
    assert(slots_moved(cert_names(old.cfg), old, new));
    assert(all_led(old, w));
    lemma_unit_led(cert_names(old.cfg), old, u, new, w, w2);
}

/// At every view of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_led_known(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        all_led(run[k], led_of(run, units, k).0),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        lemma_led_known(h, cfg, run, units, k - 1);
        lemma_led_on(h, cfg, run, units, k - 1);
    } else {
        reveal(all_led);
    }
}

pub proof fn lemma_run_led(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        world_ok(run[i], led_of(run, units, i).0),
        logs_ok(run[i], led_of(run, units, i).0),
{
    hide(server_ok_run);
    if i > 0 {
        lemma_led_grown(h, cfg, run, units, i - 1);
    } else {
        lemma_led_heard(h, cfg, run, units, 0);
        assert(led_of(run, units, 0).0.who =~= Map::<ConnId, int>::empty());
    }
}

proof fn lemma_run_moved(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        slots_moved(cert_names(run[i].cfg), run[i], run[i + 1]),
{
    assert(run.len() == units.len() + 1);
    assert forall|c: ConnId| run[i].slots.contains_key(c) && #[trigger] run[i + 1].slots.contains_key(c) implies conn_moved(
        cert_names(run[i].cfg), run[i].slots[c].q, run[i + 1].slots[c].q) by {
        assert(conn_ok(run, c));
        reveal(conn_ok);
        assert(run[i].slots.contains_key(c));
    }
}

} // verus!

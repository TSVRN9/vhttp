//! When a life's packets came (`lemma_dated`): at every view, the packet that an act opened is in its connection's log as of the act's time.
//! And an ACK that the connection's log has sent is a frame the life sent (`lemma_ack_out`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::home_rtt::*;
use crate::home_rtt::lemma_same_who;
use crate::home_unit::*;
use crate::idled::*;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::recs::*;
use crate::strip::*;
use crate::theorem::*;
use crate::why_run::*;
use crate::woven::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::ack::ack_contains;
use quic::api_spec::conn_view::{RxPkt, SpecConn};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::clamped;
#[cfg(verus_keep_ghost)]
use quic::api_spec::owed::{acked_since, acks_at};
use quic::datagram::{SpecOutDatagram, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::h3s_event::AppEvent;
use quic::payload::PacketKind;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::{got_pkts, lemma_got_push};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_link::{pkts_told, rx_pkts};
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::glue::TlsCall;

verus! {

/// Act `n` of `a`, if it opened a packet, did so when `rx`'s next came.
pub open spec fn dated_as(h: Seq<Ev>, a: Seq<Act>, rx: Seq<RxPkt>, n: int) -> bool {
    a[n] is Opened ==> packets_opened(a.take(n)) < rx.len() && rx[packets_opened(a.take(n)) as int].now == time_of(h, a.take(n + 1))
}

/// So did all of them.
#[verifier::opaque]
pub open spec fn dated(h: Seq<Ev>, a: Seq<Act>, rx: Seq<RxPkt>) -> bool {
    forall|n: int| 0 <= n < a.len() ==> #[trigger] dated_as(h, a, rx, n)
}

/// At a view: of every life whose connection is open.
#[verifier::opaque]
pub open spec fn dated_at(h: Seq<Ev>, s: SpecServer, w: World) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) && s.slots[c].q.h3s.conn.v_phase_spec() is Open ==> dated(h, w.ls[w.who[c]].acts, s.slots[c].q.h3s.conn.rx_log)
}

/// More acts: those that opened a packet did so at `t`, as `y`'s new ones came.
#[verifier::spinoff_prover]
proof fn lemma_dated_on(h: Seq<Ev>, a: Seq<Act>, x: Seq<RxPkt>, b: Seq<Act>, y: Seq<RxPkt>, t: u64)
    requires
        dated(h, a, x),
        a.is_prefix_of(b),
        x.len() <= y.len(),
        packets_opened(a) == x.len() && packets_opened(b) == y.len(),
        forall|i: int| 0 <= i < x.len() ==> #[trigger] y[i] == x[i],
        x.len() < y.len() ==> {
            &&& forall|i: int| x.len() <= i < y.len() ==> (#[trigger] y[i]).now == t
            &&& forall|n: int| a.len() <= n < b.len() ==> time_of(h, #[trigger] b.take(n + 1)) == t
        },
    ensures
        dated(h, b, y),
{
    reveal(dated);
    let m = a.len() as int;
    assert(b.take(m) =~= a);
    assert forall|n: int| 0 <= n < b.len() implies #[trigger] dated_as(h, b, y, n) by {
        if b[n] is Opened {
            let q = b.take(n);
            lemma_counts(b, n);
            if n < m {
                assert(a.take(n) =~= q);
                assert(a.take(n + 1) =~= b.take(n + 1));
                assert(a[n] == b[n]);
                assert(dated_as(h, a, x, n));
            } else {
                assert(q.take(m) =~= a);
                lemma_counts(q, m);
                assert(time_of(h, b.take(n + 1)) == t);
            }
        }
    }
}

/// While no clock is read the time stays.
proof fn lemma_time_stays(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>, n: int)
    requires
        a.len() > 0,
        a.is_prefix_of(b),
        unmoved(b.skip(a.len() as int)),
        a.len() <= n < b.len(),
    ensures
        time_of(h, b.take(n + 1)) == time_of(h, a),
{
    let zs = b.subrange(a.len() as int, n + 1);
    assert forall|v: int| 0 <= v < zs.len() implies !(#[trigger] zs[v] is Tick) && !(zs[v] is Sent) by {
        assert(zs[v] == b.skip(a.len() as int)[v]);
    }
    assert(a + zs =~= b.take(n + 1));
    lemma_active_more(h, a, zs);
}

/// A slot that was there.
#[verifier::spinoff_prover]
proof fn lemma_dated_kept(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        heard_ok(old, w) && heard_ok(new, w2),
        all_led(old, w) && all_led(new, w2),
        slots_moved(cert_names(old.cfg), old, new),
        w.who.contains_key(c) && w2.who.contains_key(c),
        idled_at(h, old, w),
        dated_at(h, old, w),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        dated(h, w2.ls[w2.who[c]].acts, new.slots[c].q.h3s.conn.rx_log),
{
    lemma_same_who(h, old, u, new, w, w2, c);
    assert(unit_ok(old, u, new) && unit_turn(old, u) && world_ok(old, w) && world_ok(new, w2)) by {
        reveal(unit_at);
    }
    let j = w.who[c];
    let (a, b) = (w.ls[j].acts, w2.ls[j].acts);
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let (x, y) = (p.h3s.conn.rx_log, q.h3s.conn.rx_log);
    lemma_unit_acts(h, old, u, new, w, w2, j);
    assert(a.len() > 0 && time_of(h, a) == old.last_now) by {
        reveal(idled_at);
    }
    assert(led_ok(w.ls[j], p) && led_ok(w2.ls[j], q)) by {
        reveal(all_led);
    }
    reveal(heard_ok);
    lemma_rx_len(old.hist, old.cfg, w.ls[j], p);
    lemma_rx_len(new.hist, new.cfg, w2.ls[j], q);
    assert(conn_moved(cert_names(old.cfg), p, q));
    lemma_moved_known(cert_names(old.cfg), p, q);
    assert(p.h3s.conn.v_phase_spec() is Open) by {
        lemma_was_open(cert_names(old.cfg), w.ls[j], p, q);
    }
    assert(dated(h, a, x)) by {
        reveal(dated_at);
    }
    if x.len() < y.len() {
        lemma_new_heard(h, old, u, new, w, w2, c);
        lemma_unit_unmoved(h, old, u, new, w, w2, c);
        lemma_hears_timed(old, u, new, c);
        assert(p.h3s.conn.now <= old.last_now) by {
            reveal(conn_rec);
        }
        assert forall|n: int| a.len() <= n < b.len() implies time_of(h, #[trigger] b.take(n + 1)) == old.last_now by {
            lemma_time_stays(h, a, b, n);
        }
    }
    lemma_dated_on(h, a, x, b, y, old.last_now);
}

/// A connection that is open was.
proof fn lemma_was_open(names: Seq<Seq<u8>>, l: Life, a: SpecQuicServer, b: SpecQuicServer)
    requires
        conn_moved(names, a, b),
        led_ok(l, a),
        b.h3s.conn.v_phase_spec() is Open,
    ensures
        a.h3s.conn.v_phase_spec() is Open,
{
    if a != b {
        assert(quictls::why_known::one_call(a, b));
        quictls::why_known::lemma_known_step(a, b);
    }
}

/// Only a unit in which the slot hears opens packets.
#[verifier::spinoff_prover]
proof fn lemma_new_heard(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        w.who.contains_key(c) && w2.who.contains_key(c),
        packets_opened(w.ls[w.who[c]].acts) < packets_opened(w2.ls[w.who[c]].acts),
    ensures
        hears(old, u, new, c),
        !(u is Transmit),
        !(u is Observe && u->e is Clock),
{
    assert(u is Transmit || u is Observe ==> !hears(old, u, new, c)) by {
        reveal(hears);
    }
    if !hears(old, u, new, c) {
        lemma_same_who(h, old, u, new, w, w2, c);
        assert(world_ok(old, w) && unit_ok(old, u, new) && sends_new(old, new, w, w2)) by {
            reveal(unit_at);
        }
        lemma_unit_acts(h, old, u, new, w, w2, w.who[c]);
        lemma_more_quiet(old, u, new, w, w2, c);
        let (a, b) = (w.ls[w.who[c]].acts, w2.ls[w.who[c]].acts);
        let xs = b.skip(a.len() as int);
        assert(b =~= a + xs);
        assert forall|v: int| 0 <= v < xs.len() implies !(#[trigger] xs[v] is Opened) by {
            assert(xs[v] == b[a.len() + v]);
        }
        lemma_none_opened(a, xs);
    }
}

/// A slot that the datagram made.
#[verifier::spinoff_prover]
proof fn lemma_dated_born(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        heard_ok(new, w2),
        all_led(new, w2),
        !w.who.contains_key(c) && w2.who.contains_key(c),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        dated(h, w2.ls[w2.who[c]].acts, new.slots[c].q.h3s.conn.rx_log),
{
    let q = new.slots[c].q;
    let l = w2.ls[w2.who[c]];
    let b = l.acts;
    let (now, xs) = lemma_born_unmoved(h, old, u, new, w, w2, c);
    assert(led_ok(l, q)) by {
        reveal(all_led);
    }
    reveal(heard_ok);
    lemma_rx_len(new.hist, new.cfg, l, q);
    let none = Seq::<Act>::empty();
    assert(dated(h, none, Seq::empty())) by {
        reveal(dated);
    }
    let one = b.take(1);
    assert forall|n: int| 0 <= n < b.len() implies time_of(h, #[trigger] b.take(n + 1)) == now by {
        if n > 0 {
            lemma_time_stays(h, one, b, n);
        }
    }
    lemma_dated_on(h, none, Seq::empty(), b, q.h3s.conn.rx_log, now);
}

/// At every view of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_dated(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        dated_at(h, run[k], led_of(run, units, k).0),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let i = k - 1;
        lemma_dated(h, cfg, run, units, i);
        lemma_idled(h, cfg, run, units, i);
        lemma_unit_at(h, cfg, run, units, i);
        lemma_led_heard(h, cfg, run, units, i);
        lemma_led_heard(h, cfg, run, units, k);
        lemma_led_known(h, cfg, run, units, i);
        lemma_led_known(h, cfg, run, units, k);
        lemma_run_moved(h, cfg, run, units, i);
        let (old, u, new) = (run[i], units[i], run[k]);
        let (w, w2) = (led_of(run, units, i).0, led_of(run, units, k).0);
        assert(acts_as(w2, acts_next(old, u, new, w))) by {
            reveal(led_next);
        }
        assert(dated_at(h, new, w2)) by {
            reveal(dated_at);
            assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && new.slots[c].q.h3s.conn.v_phase_spec() is Open implies dated(
                h, w2.ls[w2.who[c]].acts, new.slots[c].q.h3s.conn.rx_log) by {
                if w.who.contains_key(c) {
                    lemma_dated_kept(h, old, u, new, w, w2, c);
                } else {
                    lemma_dated_born(h, old, u, new, w, w2, c);
                }
            }
        }
    } else {
        reveal(dated_at);
        assert(led_of(run, units, 0).0.who =~= Map::<ConnId, int>::empty());
    }
}

// =====================================================================================================================
// Which packet
// =====================================================================================================================

/// The packet that act `n` opened is in the log's order.
proof fn lemma_nth_opened(h: Seq<Ev>, a: Seq<Act>, n: int)
    requires
        0 <= n < a.len(),
        a[n] is Opened,
    ensures
        packets_opened(a.take(n)) < got_pkts(raw(h, a)).len(),
        got_pkts(raw(h, a))[packets_opened(a.take(n)) as int] == a[n]->Opened_p,
    decreases a.len(),
{
    let q = a.drop_last();
    lemma_opened_count(h, a);
    lemma_opened_count(h, q);
    assert(raw(h, a) =~= raw(h, q).push(raw1(h, a.last())));
    lemma_got_push(raw(h, q), raw1(h, a.last()));
    if n < q.len() {
        assert(q.take(n) =~= a.take(n));
        assert(q[n] == a[n]);
        lemma_nth_opened(h, q, n);
    } else {
        assert(a.take(n) =~= q);
    }
}

/// The packet that act `n` of a life opened is in the log of its connection, as of when it came.
#[verifier::spinoff_prover]
pub proof fn lemma_in_rx(h: Seq<Ev>, s: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, n: int) -> (m: int)
    requires
        slot_told(s, cfg, l, q),
        pkts_told(q),
        dated(h, l.acts, q.h3s.conn.rx_log),
        0 <= n < l.acts.len(),
        l.acts[n] is Opened,
    ensures
        0 <= m < q.h3s.conn.rx_log.len(),
        q.h3s.conn.rx_log[m].p == l.acts[n]->Opened_p,
        q.h3s.conn.rx_log[m].now == time_of(h, l.acts.take(n + 1)),
{
    let a = l.acts;
    reveal(told_by);
    lemma_nth_opened(s, a, n);
    crate::credit::lemma_pkts_norm(raw(s, a));
    crate::credit::lemma_pkts_norm(q.log);
    assert(rx_pkts(q.h3s.conn) == got_pkts(q.log)) by {
        reveal(pkts_told);
    }
    assert(dated_as(h, a, q.h3s.conn.rx_log, n)) by {
        reveal(dated);
    }
    let m = packets_opened(a.take(n)) as int;
    assert(rx_pkts(q.h3s.conn)[m] == q.h3s.conn.rx_log[m].p);
    m
}

// =====================================================================================================================
// The ACKs sent
// =====================================================================================================================

proof fn lemma_in_dgram(now: u64, to: Addr, ps: Seq<SpecOutPacket>, x: int, y: int) -> (i: int)
    requires
        0 <= x < ps.len(),
        0 <= y < ps[x].frames.len(),
    ensures
        0 <= i < frames_of(now, to, ps).len(),
        frames_of(now, to, ps)[i].k == ps[x].kind,
        frames_of(now, to, ps)[i].f == ps[x].frames[y],
    decreases ps.len(),
{
    let p = ps.drop_last();
    if x < p.len() {
        lemma_in_dgram(now, to, p, x, y)
    } else {
        frames_of(now, to, p).len() + y
    }
}

/// Frame `y` of packet `x` of datagram `d` the acts sent is among the frames sent.
pub proof fn lemma_in_out(h: Seq<Ev>, a: Seq<Act>, d: int, x: int, y: int) -> (i: int)
    requires
        0 <= d < sents(a).len(),
        0 <= x < sents(a)[d].len(),
        0 <= y < sents(a)[d][x].frames.len(),
    ensures
        0 <= i < frames_out(h, a).len(),
        frames_out(h, a)[i].k == sents(a)[d][x].kind,
        frames_out(h, a)[i].f == sents(a)[d][x].frames[y],
    decreases a.len(),
{
    let q = a.drop_last();
    if d < sents(q).len() {
        lemma_in_out(h, q, d, x, y)
    } else {
        let at = a.last()->Sent_at;
        frames_out(h, q).len() + lemma_in_dgram(ev_now(h[at]), ev_peer(h[at]), a.last()->Sent_ps, x, y)
    }
}

/// What the connection's datagrams acknowledge, a frame the life sent does.
#[verifier::spinoff_prover]
pub proof fn lemma_ack_out(h: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer, from: nat, k: PacketKind, pn: u64)
    requires
        sents(a) == sent_log(q),
        acked_since(q.h3s.conn.out_log, from, k, pn),
    ensures
        exists|j: int|
            0 <= j < frames_out(h, a).len() && (#[trigger] frames_out(h, a)[j]).k == k && (frames_out(h, a)[j].f matches SpecFrame::Ack(x) && ack_contains(x, pn)),
{
    let log = q.h3s.conn.out_log;
    let (d, x, y) = choose|d: int, x: int, y: int| from <= d < log.len() && #[trigger] acks_at(log[d].packets, x, y, k, pn);
    lemma_unfold_v_out_log(q.h3s.conn);
    assert(sent_log(q)[d] == log[d].packets);
    let j = lemma_in_out(h, a, d, x, y);
    assert(frames_out(h, a)[j].f is Ack);
}

} // verus!

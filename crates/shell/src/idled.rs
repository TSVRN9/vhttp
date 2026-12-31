//! The idle timer over a run (`lemma_idled`): at every view, each open connection has been idle since when its life's acts say
//! (`master::last_active`), and has sent an ack-eliciting packet since if they do (`eliciting_since`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::h3_told::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::home_rtt::*;
use crate::home_run::*;
use crate::home_unit::*;
use crate::judged_run::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::recs::*;
use crate::strip::*;
use crate::theorem::*;
use crate::why_run::{all_led, led_ok, lemma_led_known, lemma_run_moved, lemma_rx_len, slots_moved};
use crate::woven::*;
use crate::wrote::*;
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::clamped;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_sent::elic;
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::*;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::tls_broke::{clean, unbroken};
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::glue::TlsCall;
#[cfg(verus_keep_ghost)]
use quictls::qsg::idled::{elicits, lemma_idle_pump, lemma_idle_receive, lemma_idle_transmit};
#[cfg(verus_keep_ghost)]
use quictls::qsg::sends::*;
#[cfg(verus_keep_ghost)]
use quictls::why_known::{lemma_known_step, one_call};

verus! {

/// The connection `q`, if it is open, is idle since when the acts `a` say.
pub open spec fn idles(h: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer) -> bool {
    q.h3s.conn.v_phase_spec() is Open ==> {
        &&& q.h3s.conn.lc.idle.last == last_active(h, a)
        &&& q.h3s.conn.lc.idle.eliciting_since_rx == eliciting_since(a)
    }
}

/// At a view: every slot's connection idles so, and the time of its life's acts is the server's.
#[verifier::opaque]
pub open spec fn idled_at(h: Seq<Ev>, s: SpecServer, w: World) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> {
        let a = w.ls[w.who[c]].acts;
        &&& a.len() > 0
        &&& time_of(h, a) == s.last_now
        &&& idles(h, a, s.slots[c].q)
    }
}

// =====================================================================================================================
// The acts
// =====================================================================================================================

/// No clock read among `xs`, and nothing sent.
pub open spec fn unmoved(xs: Seq<Act>) -> bool {
    forall|v: int| 0 <= v < xs.len() ==> !(#[trigger] xs[v] is Tick) && !(xs[v] is Sent)
}

/// After such acts it is the time it was, and the client was last heard now if one of them opened a packet.
pub proof fn lemma_active_more(h: Seq<Ev>, a: Seq<Act>, xs: Seq<Act>)
    requires
        a.len() > 0,
        unmoved(xs),
    ensures
        time_of(h, a + xs) == time_of(h, a),
        packets_opened(a) <= packets_opened(a + xs),
        if packets_opened(a + xs) == packets_opened(a) {
            last_active(h, a + xs) == last_active(h, a) && eliciting_since(a + xs) == eliciting_since(a)
        } else {
            last_active(h, a + xs) == time_of(h, a) && !eliciting_since(a + xs)
        },
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(a + xs =~= a);
    } else {
        let ys = xs.drop_last();
        assert forall|v: int| 0 <= v < ys.len() implies !(#[trigger] ys[v] is Tick) && !(ys[v] is Sent) by {
            assert(ys[v] == xs[v]);
        }
        lemma_active_more(h, a, ys);
        assert((a + xs).drop_last() =~= a + ys);
        assert((a + xs).last() == xs[xs.len() - 1]);
    }
}

/// A clock read.
proof fn lemma_active_tick(h: Seq<Ev>, a: Seq<Act>, at: int)
    ensures
        time_of(h, a.push(Act::Tick { at })) == ev_now(h[at]),
        last_active(h, a.push(Act::Tick { at })) == last_active(h, a),
        eliciting_since(a.push(Act::Tick { at })) == eliciting_since(a),
{
    assert(a.push(Act::Tick { at }).drop_last() =~= a);
}

/// The acts of a log's entries: packets, and calls of TLS.
pub proof fn lemma_log_unmoved(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    ensures
        unmoved(log_acts(log, n, k, at, r, m)),
    decreases k,
{
    if !(k <= n || k <= 0) {
        lemma_log_unmoved(log, n, k - 1, at, r, m);
        let (xs, ys) = (log_acts(log, n, k - 1, at, r, m), log_acts(log, n, k, at, r, m));
        assert forall|v: int| 0 <= v < ys.len() implies !(#[trigger] ys[v] is Tick) && !(ys[v] is Sent) by {
            if v < xs.len() {
                assert(ys[v] == xs[v]);
            }
        }
    }
}

proof fn lemma_unmoved_said(xs: Seq<Act>, ss: Seq<Act>)
    requires
        unmoved(xs),
        forall|v: int| 0 <= v < ss.len() ==> is_said(#[trigger] ss[v]),
    ensures
        unmoved(xs + ss),
{
    assert forall|v: int| 0 <= v < (xs + ss).len() implies !(#[trigger] (xs + ss)[v] is Tick) && !((xs + ss)[v] is Sent) by {
        if v < xs.len() {
            assert((xs + ss)[v] == xs[v]);
        } else {
            assert((xs + ss)[v] == ss[v - xs.len()]);
        }
    }
}

// =====================================================================================================================
// A transmit
// =====================================================================================================================

/// The slot's chain of transmits, `i` of them done.
#[verifier::spinoff_prover]
proof fn lemma_chain_idles(h: Seq<Ev>, old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, a: Seq<Act>,
    xs: Seq<Act>, i: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        new.hist.is_prefix_of(h),
        old.hist.len() <= new.hist.len(),
        a.len() > 0,
        idles(h, a, chain[0]),
        chain[0].h3s.conn.v_phase_spec() is Open ==> chain[0].h3s.conn.now <= now,
        time_of(h, a) == now,
        0 <= i <= xs.len(),
        xs.len() == new.hist.len() - old.hist.len(),
        forall|v: int| 0 <= v < xs.len() ==> (#[trigger] xs[v]) is Sent && xs[v]->Sent_at == old.hist.len() + v && xs[v]->Sent_ps
            == chain[v + 1].h3s.conn.v_out_log().last().packets,
    ensures
        idles(h, a + xs.take(i), chain[i]),
        chain[i].h3s.conn.v_phase_spec() is Open ==> chain[i].h3s.conn.now <= now,
        time_of(h, a + xs.take(i)) == now,
    decreases i,
{
    if i == 0 {
        assert(a + xs.take(0) =~= a);
    } else {
        let v = i - 1;
        lemma_chain_idles(h, old, c, now, new, chain, paths, a, xs, v);
        let n = old.hist.len() as int;
        let b = a + xs.take(i);
        assert(b.drop_last() =~= a + xs.take(v));
        assert(b.last() == xs[v]);
        assert(sent_at(new.hist, n, old.slots[c], now, paths, chain, v));
        assert(new.hist[n + v] == h[n + v]);
        let (p, q) = (chain[v], chain[v + 1]);
        if q.h3s.conn.v_phase_spec() is Open {
            lemma_idle_transmit(p, now, q, Some(paths[v]), new.hist[n + v]->Sent_bytes);
            lemma_elicits(xs[v]->Sent_ps);
        }
    }
}

/// The two crates' ways to say that a datagram elicits an acknowledgement.
proof fn lemma_elicits(ps: Seq<quic::datagram::SpecOutPacket>)
    ensures
        elicits(ps) <==> exists|i: int| 0 <= i < ps.len() && eliciting((#[trigger] ps[i]).frames),
{
    assert forall|i: int| 0 <= i < ps.len() implies elic(#[trigger] ps[i]) == eliciting(ps[i].frames) by {
    }
}

/// A transmit unit on slot `c`.
#[verifier::spinoff_prover]
proof fn lemma_sent_idles(h: Seq<Ev>, old: SpecServer, c: ConnId, now: u64, new: SpecServer, a: Seq<Act>, xs: Seq<Act>, gs: Seq<Seq<nat>>)
    requires
        sent_ok(old, c, now, new),
        old.hist.is_prefix_of(new.hist),
        new.hist.is_prefix_of(h),
        a.len() > 0,
        time_of(h, a) == now,
        idles(h, a, old.slots[c].q),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open ==> old.slots[c].q.h3s.conn.now <= now,
        xs == sent_acts(old.hist.len() as int, old.slots[c].q, new.slots[c].q, new.hist.len() - old.hist.len(), gs),
    ensures
        idles(h, a + xs, new.slots[c].q),
        time_of(h, a + xs) == now,
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, c, now, new, chain, paths);
    let (n, k) = (old.hist.len() as int, new.hist.len() - old.hist.len());
    let m = old.slots[c].q.h3s.conn.v_out_log().len() as int;
    let last = new.slots[c].q;
    assert(chain[k + 1] == last);
    assert(chain[k].h3s.conn.v_out_log() == last.h3s.conn.v_out_log()) by {
        if !(k > 0 && chain[k + 1] == chain[k]) {
            lemma_sent_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
        }
    }
    lemma_chain_log(new.hist, n, old.slots[c], now, paths, chain, k, k);
    assert forall|v: int| 0 <= v < xs.len() implies (#[trigger] xs[v]) is Sent && xs[v]->Sent_at == n + v && xs[v]->Sent_ps
        == chain[v + 1].h3s.conn.v_out_log().last().packets by {
        lemma_chain_log(new.hist, n, old.slots[c], now, paths, chain, k, v + 1);
        lemma_chain_later(new.hist, n, old.slots[c], now, paths, chain, k, v + 1, k);
        let (x, y) = (chain[v + 1].h3s.conn.v_out_log(), last.h3s.conn.v_out_log());
        assert(x[m + v] == y.take(x.len() as int)[m + v]);
    }
    lemma_chain_idles(h, old, c, now, new, chain, paths, a, xs, k);
    assert(xs.take(k) =~= xs);
    if last.h3s.conn.v_phase_spec() is Open && !(k > 0 && chain[k + 1] == chain[k]) {
        lemma_idle_transmit(chain[k], now, last, None, Seq::empty());
    }
}

/// The log only grows along the chain.
pub(crate) proof fn lemma_chain_later(h: Seq<Ev>, n0: int, s0: SpecSlot, now: u64, paths: Seq<PathId>, chain: Seq<SpecQuicServer>, k: int, i: int, j: int)
    requires
        0 <= i <= j <= k,
        forall|v: int| 0 <= v < k ==> #[trigger] sent_at(h, n0, s0, now, paths, chain, v),
    ensures
        chain[i].h3s.conn.v_out_log().is_prefix_of(chain[j].h3s.conn.v_out_log()),
    decreases j - i,
{
    let x = chain[i].h3s.conn.v_out_log();
    if i == j {
        assert(x =~= x.take(x.len() as int));
    } else {
        lemma_chain_later(h, n0, s0, now, paths, chain, k, i, j - 1);
        assert(sent_at(h, n0, s0, now, paths, chain, j - 1));
        lemma_sent_transmit(chain[j - 1], now, chain[j], Some(paths[j - 1]), ev_data(h[n0 + j - 1]));
        let (y, z) = (chain[j - 1].h3s.conn.v_out_log(), chain[j].h3s.conn.v_out_log());
        assert(x =~= z.take(x.len() as int)) by {
            assert forall|v: int| 0 <= v < x.len() implies x[v] == z[v] by {
                assert(x[v] == y.take(x.len() as int)[v]);
            }
        }
    }
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// The unit in which the slot hears: the packets it processed came now.
#[verifier::spinoff_prover]
pub proof fn lemma_hears_timed(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        hears(old, u, new, c),
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        quic::rfc_conn::rx_timed(old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn, clamped(old.last_now, old.slots[c].q.h3s.conn.now)),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    reveal(hears);
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(p, d, path, now, rnd, q, ev);
            lemma_idle_receive(p, d, path, now, rnd, q, ev);
        },
        Unit::Pump { now, rnd } => {
            lemma_pumped_is(old, u, new);
            let (e, ev, prog) = pumped(old, u, new);
            lemma_idle_pump(p, now, rnd, q, ev, prog);
        },
        _ => {},
    }
}

/// The new acts of a unit in which the slot heard.
#[verifier::spinoff_prover]
proof fn lemma_heard_unmoved(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        world_ok(old, w),
        w.who.contains_key(c) && w2.who.contains_key(c),
        w2.who[c] == w.who[c],
        acts_as(w2, acts_next(old, u, new, w)),
        unit_ok(old, u, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        hears(old, u, new, c),
    ensures
        unmoved(w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int)),
{
    let ss = lemma_more_heard(old, u, new, w, w2, c);
    let j = w.who[c];
    let at = if u is Datagram { old.hist.len() as int } else { stash_ix(old.hist, w.owner, j, old.slots[c]) };
    let q = new.slots[c].q;
    lemma_log_unmoved(q.log, old.slots[c].q.log.len() as int, q.log.len() as int, at, draw_ix(old.hist), w.ls[j].acts.len());
    lemma_unmoved_said(heard_more(w.ls[j], old.slots[c].q.log, q.log, at, draw_ix(old.hist)), ss);
}

/// ... and of one in which it did not, that reads no clock.
#[verifier::spinoff_prover]
proof fn lemma_quiet_unmoved(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        world_ok(old, w),
        w.who.contains_key(c) && w2.who.contains_key(c),
        w2.who[c] == w.who[c],
        acts_as(w2, acts_next(old, u, new, w)),
        unit_ok(old, u, new),
        old.slots.contains_key(c) && new.slots.contains_key(c),
        !hears(old, u, new, c),
        !(u is Transmit),
        !(u is Observe && u->e is Clock),
        logs_same(old, new),
        sends_new(old, new, w, w2),
        w.ls[w.who[c]].acts.len() <= w2.ls[w.who[c]].acts.len(),
        0 <= w.who[c] < w.ls.len() <= w2.ls.len(),
    ensures
        ({
            let a = w.ls[w.who[c]].acts;
            let xs = w2.ls[w.who[c]].acts.skip(a.len() as int);
            &&& unmoved(xs)
            &&& packets_opened(a + xs) == packets_opened(a)
        }),
{
    let j = w.who[c];
    let (a, b) = (w.ls[j].acts, w2.ls[j].acts);
    let xs = b.skip(a.len() as int);
    lemma_more_quiet(old, u, new, w, w2, c);
    assert forall|v: int| 0 <= v < xs.len() implies !(#[trigger] xs[v] is Tick) && !(xs[v] is Sent) by {
        assert(sent_or_said(xs[v]));
        assert(xs[v] == b[a.len() + v]);
    }
    lemma_none_opened(a, xs);
}

/// The new acts of a unit that sends nothing and reads no clock.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_unmoved(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        w.who.contains_key(c) && w2.who.contains_key(c),
        !(u is Transmit),
        !(u is Observe && u->e is Clock),
    ensures
        ({
            let xs = w2.ls[w.who[c]].acts.skip(w.ls[w.who[c]].acts.len() as int);
            &&& unmoved(xs)
            &&& hears(old, u, new, c) || packets_opened(w.ls[w.who[c]].acts + xs) == packets_opened(w.ls[w.who[c]].acts)
        }),
{
    lemma_same_who(h, old, u, new, w, w2, c);
    assert(unit_ok(old, u, new) && world_ok(old, w) && sends_new(old, new, w, w2) && logs_same(old, new)) by {
        reveal(unit_at);
    }
    if hears(old, u, new, c) {
        lemma_heard_unmoved(old, u, new, w, w2, c);
    } else {
        lemma_quiet_unmoved(old, u, new, w, w2, c);
    }
}

pub proof fn lemma_none_opened(a: Seq<Act>, xs: Seq<Act>)
    requires
        forall|v: int| 0 <= v < xs.len() ==> !(#[trigger] xs[v] is Opened),
    ensures
        packets_opened(a + xs) == packets_opened(a),
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(a + xs =~= a);
    } else {
        let ys = xs.drop_last();
        assert forall|v: int| 0 <= v < ys.len() implies !(#[trigger] ys[v] is Opened) by {
            assert(ys[v] == xs[v]);
        }
        lemma_none_opened(a, ys);
        assert((a + xs).drop_last() =~= a + ys);
        assert((a + xs).last() == xs[xs.len() - 1]);
    }
}

/// How the connection's timer went in a unit that sends nothing.
#[verifier::spinoff_prover]
proof fn lemma_unit_idle(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        heard_ok(old, w) && heard_ok(new, w2),
        all_led(old, w) && all_led(new, w2),
        slots_moved(cert_names(old.cfg), old, new),
        w.who.contains_key(c) && w2.who.contains_key(c),
        !(u is Transmit),
        new.slots[c].q.h3s.conn.v_phase_spec() is Open,
    ensures
        old.slots[c].q.h3s.conn.v_phase_spec() is Open,
        ({
            let (p, q) = (old.slots[c].q.h3s.conn, new.slots[c].q.h3s.conn);
            let (m, n) = (packets_opened(w.ls[w.who[c]].acts), packets_opened(w2.ls[w.who[c]].acts));
            &&& m <= n
            &&& n == m ==> q.lc.idle == p.lc.idle
            &&& n > m && hears(old, u, new, c) ==> q.lc.idle == (quic::lifecycle::IdleTimer { last: old.last_now, eliciting_since_rx: false })
        }),
{
    lemma_same_who(h, old, u, new, w, w2, c);
    assert(unit_ok(old, u, new) && unit_turn(old, u) && logs_same(old, new)) by {
        reveal(unit_at);
    }
    let j = w.who[c];
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    assert(led_ok(w.ls[j], p) && led_ok(w2.ls[j], q)) by {
        reveal(all_led);
    }
    reveal(heard_ok);
    lemma_rx_len(old.hist, old.cfg, w.ls[j], p);
    lemma_rx_len(new.hist, new.cfg, w2.ls[j], q);
    assert(conn_moved(cert_names(old.cfg), p, q));
    if p != q {
        assert(one_call(p, q));
        lemma_known_step(p, q);
    }
    assert(sent_log(q) == sent_log(p));
    lemma_unfold_v_out_log(p.h3s.conn);
    lemma_unfold_v_out_log(q.h3s.conn);
    assert(sent_log(q).len() == q.h3s.conn.out_log.len() && sent_log(p).len() == p.h3s.conn.out_log.len());
    if hears(old, u, new, c) {
        lemma_hears_timed(old, u, new, c);
        assert(p.h3s.conn.now <= old.last_now) by {
            reveal(conn_rec);
        }
    }
}

/// A slot that was there.
#[verifier::spinoff_prover]
proof fn lemma_idled_on(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        heard_ok(old, w) && heard_ok(new, w2),
        all_led(old, w) && all_led(new, w2),
        slots_moved(cert_names(old.cfg), old, new),
        w.who.contains_key(c) && w2.who.contains_key(c),
        idled_at(h, old, w),
    ensures
        ({
            let a = w2.ls[w2.who[c]].acts;
            &&& a.len() > 0
            &&& time_of(h, a) == new.last_now
            &&& idles(h, a, new.slots[c].q)
        }),
{
    lemma_same_who(h, old, u, new, w, w2, c);
    assert(unit_ok(old, u, new) && unit_turn(old, u) && world_ok(old, w)) by {
        reveal(unit_at);
    }
    let j = w.who[c];
    let (a, b) = (w.ls[j].acts, w2.ls[j].acts);
    let xs = b.skip(a.len() as int);
    lemma_unit_acts(h, old, u, new, w, w2, j);
    lemma_quiet_now(old, u, new);
    assert(a.len() > 0 && time_of(h, a) == old.last_now && idles(h, a, old.slots[c].q)) by {
        reveal(idled_at);
    }
    if u is Observe && u->e is Clock {
        assert(!hears(old, u, new, c)) by {
            reveal(hears);
        }
        lemma_more_quiet(old, u, new, w, w2, c);
        let at = old.hist.len() as int;
        assert(a + xs =~= a.push(Act::Tick { at }));
        assert(h[at] == new.hist[at]);
        lemma_active_tick(h, a, at);
    } else if u is Transmit {
        let (slot, now) = (u->Transmit_slot, u->Transmit_now);
        assert(sent_ok(old, slot, now, new));
        assert(old.slots[c].q.h3s.conn.v_phase_spec() is Open ==> old.slots[c].q.h3s.conn.now <= now) by {
            reveal(conn_rec);
        }
        let gs = crate::sealed::unit_gens(old, slot, now, new);
        let zs = sent_acts(old.hist.len() as int, old.slots[slot].q, new.slots[slot].q, new.hist.len() - old.hist.len(), gs);
        assert(b == if slot == c { a + zs } else { a }) by {
            reveal(acts_next);
            reveal(moved_next);
            assert(old.slots.dom().contains(slot));
            assert(w.who.dom().contains(slot));
            assert(w.who.contains_key(slot));
        }
        if slot == c {
            lemma_sent_idles(h, old, c, now, new, a, zs, gs);
        } else {
            assert(new.slots[c] == old.slots[c]);
        }
    } else {
        lemma_unit_unmoved(h, old, u, new, w, w2, c);
        lemma_active_more(h, a, xs);
        if new.slots[c].q.h3s.conn.v_phase_spec() is Open {
            lemma_unit_idle(h, old, u, new, w, w2, c);
        }
    }
}

/// Datagrams sent leave the time.
proof fn lemma_sends_time(h: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
        a.len() > 0,
        forall|v: int| a.len() <= v < b.len() ==> (#[trigger] b[v]) is Sent,
    ensures
        time_of(h, b) == time_of(h, a),
    decreases b.len(),
{
    if b.len() > a.len() {
        let c = b.drop_last();
        assert(a =~= c.take(a.len() as int)) by {
            assert(a == b.take(a.len() as int));
        }
        assert forall|v: int| a.len() <= v < c.len() implies (#[trigger] c[v]) is Sent by {
            assert(c[v] == b[v]);
        }
        lemma_sends_time(h, a, c);
        assert(b[b.len() - 1] is Sent);
    } else {
        assert(a =~= b);
    }
}

/// A datagram is sent in a unit at the time of the last clock read.
#[verifier::spinoff_prover]
pub proof fn lemma_sent_now(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId, v: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        led_of(run, units, i).0.who.contains_key(c) && led_of(run, units, i + 1).0.who.contains_key(c),
        led_of(run, units, i + 1).0.who[c] == led_of(run, units, i).0.who[c],
        led_of(run, units, i).0.ls[led_of(run, units, i).0.who[c]].acts.len() <= v < led_of(run, units, i + 1).0.ls[led_of(run, units, i).0.who[c]].acts.len(),
        led_of(run, units, i + 1).0.ls[led_of(run, units, i).0.who[c]].acts[v] is Sent,
    ensures
        time_of(h, led_of(run, units, i + 1).0.ls[led_of(run, units, i).0.who[c]].acts.take(v)) == run[i].last_now,
{
    hide(server_ok_run);
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (w, w2) = (led_of(run, units, i).0, led_of(run, units, i + 1).0);
    let j = w.who[c];
    let (a, b) = (w.ls[j].acts, w2.ls[j].acts);
    lemma_idled(h, cfg, run, units, i);
    lemma_led_heard(h, cfg, run, units, i);
    crate::slept::lemma_went_on(h, cfg, run, units, i);
    crate::slept::lemma_went_grows(h, old, u, new, w, w2);
    crate::slept::lemma_went_unit(h, old, u, new, w, w2);
    crate::slept::lemma_went_worlds(h, old, u, new, w, w2);
    assert(a.len() > 0 && time_of(h, a) == old.last_now) by {
        reveal(idled_at);
    }
    assert(b.take(a.len() as int) =~= a);
    if !(u is Transmit) {
        lemma_unit_sentless(h, old, u, new, w, w2, j, v);
    }
    lemma_transmit_sends(old, u, new, w, w2, c, v);
    assert(a =~= b.take(v).take(a.len() as int));
    lemma_sends_time(h, a, b.take(v));
}

/// Only a transmit sends.
proof fn lemma_unit_sentless(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int, v: int)
    requires
        crate::slept::went_on(h, old, u, new, w, w2),
        !(u is Transmit),
        0 <= j < w.ls.len() <= w2.ls.len(),
        w.ls[j].acts.len() <= v < w2.ls[j].acts.len(),
        w2.ls[j].acts[v] is Sent,
    ensures
        false,
{
    assert(sends_new(old, new, w, w2) && logs_same(old, new)) by {
        reveal(crate::slept::went_on);
        reveal(unit_at);
    }
    let x = w2.ls[j].acts[v];
    let (d, m) = choose|d: ConnId, m: int| #[trigger] logged_since(old, new, d, m, x->Sent_at, x->Sent_ps) && w2.who.contains_key(d) && w2.who[d] == j;
}

/// All that a transmit does is to send.
#[verifier::spinoff_prover]
proof fn lemma_transmit_sends(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, v: int)
    requires
        world_ok(old, w),
        u is Transmit,
        unit_ok(old, u, new),
        acts_as(w2, acts_next(old, u, new, w)),
        w.who.contains_key(c),
        w.ls[w.who[c]].acts.len() <= v < w2.ls[w.who[c]].acts.len(),
    ensures
        forall|t: int| w.ls[w.who[c]].acts.len() <= t < v ==> (#[trigger] w2.ls[w.who[c]].acts.take(v)[t]) is Sent,
{
    let (slot, now) = (u->Transmit_slot, u->Transmit_now);
    let zs = sent_acts(old.hist.len() as int, old.slots[slot].q, new.slots[slot].q, new.hist.len() - old.hist.len(), crate::sealed::unit_gens(old, slot, now, new));
    let j = w.who[c];
    assert(w.who.contains_key(slot)) by {
        assert(old.slots.dom().contains(slot));
        assert(w.who.dom().contains(slot));
    }
    assert(acts_next(old, u, new, w) == touched(old, new, w, slot, zs)) by {
        lemma_transmit_is(old, u, new, w);
    }
    assert(w2.ls[j].acts == w.ls[j].acts + zs || w2.ls[j].acts == w.ls[j].acts);
}

proof fn lemma_transmit_is(old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        u is Transmit,
    ensures
        acts_next(old, u, new, w) == sent_next(old, new, w, u->Transmit_slot, u->Transmit_now),
{
    reveal(acts_next);
    reveal(moved_next);
}

/// The acts of a slot that the datagram made: they read no clock after the first, all of one time; the packets it processed came then.
#[verifier::spinoff_prover]
pub proof fn lemma_born_unmoved(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId) -> (r: (u64, Seq<Act>))
    requires
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        !w.who.contains_key(c) && w2.who.contains_key(c),
    ensures
        ({
            let (a, q) = (w2.ls[w2.who[c]].acts, new.slots[c].q);
            &&& a.len() > 0 && r.1 == a.skip(1) && unmoved(r.1)
            &&& a[0] is Refused ==> exists|i: int| 0 <= i < q.log.len() && #[trigger] q.log[i] is Bad && kept(q.log[i])
            &&& a[0] is Opened || a[0] is Refused
            &&& r.0 == old.last_now && time_of(h, a.take(1)) == r.0
            &&& q.h3s.conn.v_phase_spec() is Open ==> forall|i: int| 0 <= i < q.h3s.conn.rx_log.len() ==> (#[trigger] q.h3s.conn.rx_log[i]).now == r.0
        }),
{
    hide(log_acts);
    let n = old.hist.len() as int;
    let q = new.slots[c].q;
    let l = w2.ls[w2.who[c]];
    lemma_unit_new(h, old, u, new, w, w2, c);
    lemma_born_is(old, u, new, w, c);
    let ss = lemma_born_acts(old, u, new, w, w2, c);
    let (d, now, rk, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    assert(new.hist[n] == h[n]);
    let (a, y) = (l.acts, l.acts[0]);
    assert(world_ok(new, w2)) by {
        reveal(unit_at);
    }
    assert(ticks_ok(new.hist, l) && a.len() > 0 && (y is Opened || y is Refused));
    let ys = log_acts(q.log, 1, q.log.len() as int, n, draw_ix(old.hist), 0);
    lemma_log_unmoved(q.log, 1, q.log.len() as int, n, draw_ix(old.hist), 0);
    lemma_unmoved_said(ys, ss);
    let one = a.take(1);
    let xs = a.skip(1);
    assert(unmoved(xs)) by {
        assert forall|v: int| 0 <= v < xs.len() implies !(#[trigger] xs[v] is Tick) && !(xs[v] is Sent) by {
            assert(xs[v] == (ys + ss)[v + 1]);
        }
    }
    lemma_first_at(q.log, 1, q.log.len() as int, n, draw_ix(old.hist), 0);
    assert(ys.len() > 0 && y == ys[0]) by {
        if ys.len() == 0 {
            assert(is_said(ss[0]));
        }
    }
    assert(one.drop_last() =~= Seq::<Act>::empty());
    assert(one.last() == y);
    assert(time_of(h, one) == old.last_now);
    let o = quictls::qsg::rans::lemma_ran_accept(d, 0, now, rk, tp, q, ev);
    (old.last_now, xs)
}

/// A slot that the datagram made.
#[verifier::spinoff_prover]
proof fn lemma_idled_born(h: Seq<Ev>, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_at(h, old, u, new, w, w2),
        acts_as(w2, acts_next(old, u, new, w)),
        heard_ok(new, w2),
        all_led(new, w2),
        !w.who.contains_key(c) && w2.who.contains_key(c),
    ensures
        ({
            let a = w2.ls[w2.who[c]].acts;
            &&& a.len() > 0
            &&& time_of(h, a) == new.last_now
            &&& idles(h, a, new.slots[c].q)
        }),
{
    let q = new.slots[c].q;
    let l = w2.ls[w2.who[c]];
    lemma_unit_new(h, old, u, new, w, w2, c);
    lemma_quiet_now(old, u, new);
    let (d, now, rk, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    let (t, xs) = lemma_born_unmoved(h, old, u, new, w, w2, c);
    let (a, y) = (l.acts, l.acts[0]);
    let one = a.take(1);
    assert(a =~= one + xs);
    assert(one.drop_last() =~= Seq::<Act>::empty() && one.last() == y);
    lemma_active_more(h, one, xs);
    if q.h3s.conn.v_phase_spec() is Open {
        assert(led_ok(l, q)) by {
            reveal(all_led);
        }
        reveal(heard_ok);
        lemma_rx_len(new.hist, new.cfg, l, q);
        lemma_accept_idle(d, now, rk, tp, q, ev);
        assert(packets_opened(a) > 0) by {
            lemma_open_opened(q);
            assert(y is Opened);
        }
        reveal_with_fuel(packets_opened, 2);
    }
}

/// Every act of the log's entries is of the datagram `h[at]`.
proof fn lemma_first_at(log: Seq<TlsCall>, n: int, k: int, at: int, r: int, m: nat)
    ensures
        forall|v: int| 0 <= v < log_acts(log, n, k, at, r, m).len() ==> {
            let x = #[trigger] log_acts(log, n, k, at, r, m)[v];
            &&& x matches Act::Opened { at: b, .. } ==> b == at
            &&& x matches Act::Refused { at: b, .. } ==> b == at
            &&& x is Refused ==> exists|i: int| n <= i < k && 0 <= i && #[trigger] log[i] is Bad && kept(log[i])
        },
    decreases k,
{
    if !(k <= n || k <= 0) {
        lemma_first_at(log, n, k - 1, at, r, m);
        assert forall|v: int| 0 <= v < log_acts(log, n, k, at, r, m).len() implies {
            let x = #[trigger] log_acts(log, n, k, at, r, m)[v];
            &&& x matches Act::Opened { at: b, .. } ==> b == at
            &&& x matches Act::Refused { at: b, .. } ==> b == at
            &&& x is Refused ==> exists|i: int| n <= i < k && 0 <= i && #[trigger] log[i] is Bad && kept(log[i])
        } by {
            if v < log_acts(log, n, k - 1, at, r, m).len() {
                assert(log_acts(log, n, k, at, r, m)[v] == log_acts(log, n, k - 1, at, r, m)[v]);
            } else if log[k - 1] is Bad {
                assert(kept(log[k - 1]));
            }
        }
    }
}

/// The connection that `accept` made is idle since the datagram.
proof fn lemma_accept_idle(d: Seq<u8>, now: u64, r: quictls::api_spec::qs_view::SpecRand, tp: quic::tp::TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        accepted_ok(d, 0, now, r, tp, Some(q), ev),
        q.h3s.conn.v_phase_spec() is Open,
    ensures
        q.h3s.conn.lc.idle == (quic::lifecycle::IdleTimer { last: now, eliciting_since_rx: false }),
{
    lemma_unfold_v_out_log(q.h3s.conn);
    quictls::qsg::sends::lemma_sent_accept(d, 0, now, r, tp, q, ev);
    assert(sent_log(q).len() == q.h3s.conn.out_log.len());
    quictls::cids::lemma_accept_state(d, 0, now, r, tp, q, ev);
    let o = quictls::qsg::rans::lemma_ran_accept(d, 0, now, r, tp, q, ev);
}

/// An open connection refused no packet.
proof fn lemma_open_opened(q: SpecQuicServer)
    requires
        q.h3s.conn.v_phase_spec() is Open,
        unbroken(q),
    ensures
        forall|i: int| 0 <= i < q.log.len() ==> !(#[trigger] q.log[i] is Bad && kept(q.log[i])),
{
    reveal(clean);
    reveal(quictls::api_spec::qs_link::none_refused);
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// At every view of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_idled(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        idled_at(h, run[k], led_of(run, units, k).0),
    decreases k,
{
    hide(server_ok_run);
    reveal(idled_at);
    if k > 0 {
        let i = k - 1;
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
        assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies {
            let a = w2.ls[w2.who[c]].acts;
            &&& a.len() > 0
            &&& time_of(h, a) == new.last_now
            &&& idles(h, a, new.slots[c].q)
        } by {
            if w.who.contains_key(c) {
                lemma_idled_on(h, old, u, new, w, w2, c);
            } else {
                lemma_idled_born(h, old, u, new, w, w2, c);
            }
        }
    } else {
        assert(led_of(run, units, 0).0.who =~= Map::<ConnId, int>::empty());
    }
}

} // verus!

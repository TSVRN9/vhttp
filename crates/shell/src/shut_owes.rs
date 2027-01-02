//! A connection that sent a CONNECTION_CLOSE, took the client's, or was reset by it (`drain_told`) is `master::ending` by the acts of its life
//! until any later clock read, those of loss recovery among them or not: so it owes nothing of what it received (`moves::lives_asleep` need not say it).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind::lemma_same_at;
use crate::blind_rest::lemma_act_in;
use crate::drain_told::{all_told, lemma_told_upto};
use crate::blind_timely::lemma_strip_shut;
use crate::client_reset::lemma_view_told;
use crate::exact::{led_of, lives_are};
use crate::gone::{closed_sent, peer_end};
use crate::gone_told::{lemma_closed_told, lemma_logs_as, lemma_peer_told};
use crate::master::*;
use crate::strip::*;
use crate::theorem::*;
use crate::turn_lives::{lemma_slot_ticks, leads, ticks_all};
use crate::moves::lemma_run_len;
use quic::api_spec::conn_view::SpecConn;
use quic::datagram::SpecOutDatagram;
use quic::payload::PacketKind;
use crate::outs::sents;
use quic::route::ConnId;
use quictls::resets::quiet;

verus! {

/// The connection shows its end: a CONNECTION_CLOSE that it sent, a packet it took with the client's, or that it drains with no close of
/// its own (RFC 9000 §10.3.1).
pub open spec fn end_shown(c: SpecConn) -> bool {
    closed_sent(c) || peer_end(c) || c.v_phase_spec() is Draining
}

pub proof fn lemma_close_at(h: Seq<Ev>, g: Seq<Ev>, a: Seq<Act>)
    ensures
        closed_by_us(h, a) == closed_by_us(g, a),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_close_at(h, g, a.drop_last());
    }
}

/// It logged a CONNECTION_CLOSE in a packet of kind `k`.
pub open spec fn closed_in(c: SpecConn, k: PacketKind) -> bool {
    exists|n: int, j: int, m: int| #![trigger c.v_out_log()[n].packets[j].frames[m]]
        0 <= n < c.v_out_log().len() && 0 <= j < c.v_out_log()[n].packets.len() && c.v_out_log()[n].packets[j].kind == k && 0 <= m
            < c.v_out_log()[n].packets[j].frames.len() && c.v_out_log()[n].packets[j].frames[m] is ConnectionClose
}

/// Each of `sents` is the packets of one of the acts.
proof fn lemma_sent_act(a: Seq<Act>, n: int) -> (i: int)
    requires
        0 <= n < sents(a).len(),
    ensures
        0 <= i < a.len() && a[i] is Sent && a[i]->Sent_ps == sents(a)[n],
    decreases a.len(),
{
    if a.last() is Sent && n == sents(a).len() - 1 {
        a.len() - 1
    } else {
        lemma_sent_act(a.drop_last(), n)
    }
}

/// The close that a connection's log has is in acts that log as it does, and in those that differ from them in recovery's alone.
#[verifier::spinoff_prover]
proof fn lemma_close_in_acts(h: Seq<Ev>, v: SpecConn, a: Seq<Act>, b: Seq<Act>, pk: PacketKind)
    requires
        closed_in(v, pk),
        crate::gone_told::logs_as(h, a, v),
        strip(b) == strip(a),
    ensures
        close_in(b, pk),
{
    let log = v.v_out_log();
    let (e, x, y) = choose|e: int, x: int, y: int| #![trigger log[e].packets[x].frames[y]]
        0 <= e < log.len() && 0 <= x < log[e].packets.len() && log[e].packets[x].kind == pk && 0 <= y < log[e].packets[x].frames.len()
            && log[e].packets[x].frames[y] is ConnectionClose;
    assert(sents(a) == log.map_values(|l: SpecOutDatagram| l.packets)) by {
        reveal(crate::gone_told::logs_as);
    }
    assert(sents(a)[e] == log[e].packets);
    let i = lemma_sent_act(a, e);
    let p = lemma_act_in(a, b, i);
    assert(b[p] is Sent && b[p]->Sent_ps == log[e].packets);
    assert(b[p]->Sent_ps[x].frames[y] is ConnectionClose);
}

/// Slot `c`, at view `k` where the clock is read next, logged a close in a space: by the acts of life `j` until then one went out there.
#[verifier::spinoff_prover]
pub proof fn lemma_close_sent_in(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, k: int, c: ConnId, j: int, pk: PacketKind)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        same_lives(ls, ms),
        ticks_all(h, ls),
        0 <= j < ms.len(),
        life_timed(h, ms[j]),
        crate::turn_lives::clock_next(run, units, k),
        leads(run, units, k, c, j),
        run[k].hist.len() < h.len(),
        h[run[k].hist.len() as int] is Clock,
        closed_in(run[k].slots[c].q.h3s.conn, pk),
    ensures
        ({
            let n = run[k].hist.len() as int;
            until_tick(ms[j], n) is Some && close_in(until_tick(ms[j], n)->0, pk)
        }),
{
    hide(server_ok_run);
    let n = run[k].hist.len() as int;
    let w = led_of(run, units, k).0;
    lemma_slot_ticks(h, cfg, run, units, ls, k, c);
    let a = w.ls[j].acts;
    assert(same_life(ls[j], ms[j])) by {
        reveal(same_lives);
    }
    let b = lemma_same_until(h, cfg, ls[j], ms[j], a, n);
    lemma_run_len(h, cfg, run, units);
    lemma_view_told(h, cfg, run, units, k, c);
    let q = run[k].slots[c].q;
    lemma_logs_as(h, run[k], w.ls[j], q);
    lemma_close_in_acts(h, q.h3s.conn, a, b, pk);
}

/// `last_close` reads the frames alone.
pub proof fn lemma_last_close_same(fs: Seq<Fr>, gs: Seq<Fr>)
    requires
        fs.len() == gs.len(),
        forall|i: int| 0 <= i < fs.len() ==> (#[trigger] fs[i]).f == gs[i].f,
    ensures
        last_close(fs) == last_close(gs),
    decreases fs.len(),
{
    if fs.len() > 0 {
        assert(fs.last().f == gs.last().f);
        assert forall|i: int| 0 <= i < fs.len() - 1 implies (#[trigger] fs.drop_last()[i]).f == gs.drop_last()[i].f by {
            assert(fs[i].f == gs[i].f);
        }
        lemma_last_close_same(fs.drop_last(), gs.drop_last());
    }
}

/// The acts `a` of the life `l` until the clock read `n`, and `b` of the same life with other acts of loss recovery among them.
#[verifier::spinoff_prover]
pub proof fn lemma_same_until(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, n: int) -> (b: Seq<Act>)
    requires
        same_life(l, m),
        life_timed(h, m),
        until_tick(l, n) == Some(a),
    ensures
        until_tick(m, n) == Some(b),
        strip(b) == strip(a),
        frames_in(h, b) == frames_in(h, a),
{
    let q = choose|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at: n });
    assert(0 <= q < l.acts.len() && l.acts[q] == (Act::Tick { at: n }) && a == l.acts.take(q));
    crate::blind::lemma_flip(l, m);
    let p = lemma_same_at(h, cfg, m, l, q);
    assert(m.acts[p] == (Act::Tick { at: n }));
    let e = choose|i: int| 0 <= i < m.acts.len() && m.acts[i] == (Act::Tick { at: n });
    assert(m.acts[e] == (Act::Tick { at: n }));
    assert(e == p);
    m.acts.take(p)
}

/// Slot `c`, at view `k` where the clock is read next, shows its connection's end: life `j` is `ending` by its acts until then.
#[verifier::spinoff_prover]
pub proof fn lemma_shut_ending(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, k: int, c: ConnId, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        same_lives(ls, ms),
        ticks_all(h, ls),
        0 <= j < ms.len(),
        life_timed(h, ms[j]),
        crate::turn_lives::clock_next(run, units, k),
        leads(run, units, k, c, j),
        run[k].hist.len() < h.len(),
        h[run[k].hist.len() as int] is Clock,
        end_shown(run[k].slots[c].q.h3s.conn),
    ensures
        ({
            let n = run[k].hist.len() as int;
            &&& until_tick(ms[j], n) is Some && ending(h.take(n), cfg, ms[j], until_tick(ms[j], n)->0)
            // RFC 9000 §10.3.1: one that drains without the client's CONNECTION_CLOSE was reset by the client
            &&& peer_end(run[k].slots[c].q.h3s.conn) || run[k].slots[c].q.h3s.conn.v_phase_spec() is Draining ==> closed_by_them(h.take(n), until_tick(ms[j], n)->0)
        }),
{
    hide(server_ok_run);
    let n = run[k].hist.len() as int;
    let w = led_of(run, units, k).0;
    lemma_slot_ticks(h, cfg, run, units, ls, k, c);
    let a = w.ls[j].acts;
    assert(same_life(ls[j], ms[j])) by {
        reveal(same_lives);
    }
    let b = lemma_same_until(h, cfg, ls[j], ms[j], a, n);
    lemma_run_len(h, cfg, run, units);
    lemma_view_told(h, cfg, run, units, k, c);
    let q = run[k].slots[c].q;
    lemma_logs_as(h, run[k], w.ls[j], q);
    let g = h.take(n);
    if peer_end(q.h3s.conn) {
        lemma_peer_told(h, a, q.h3s.conn);
        crate::blind::lemma_came_in(h, b);
        crate::blind::lemma_came_in(g, b);
        lemma_last_close_same(frames_in(g, b), frames_in(h, b));
    } else if !(q.h3s.conn.v_phase_spec() is Draining) {
        lemma_closed_told(h, a, q.h3s.conn);
        lemma_strip_shut(h, a);
        lemma_strip_shut(h, b);
        lemma_close_at(h, g, b);
    } else {
        lemma_told_upto(h, cfg, run, units, k);
        assert(w.who.contains_key(c) && w.who[c] == j);
        assert(was_reset(a)) by {
            reveal(all_told);
        }
        let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Reset;
        let p = lemma_act_in(a, b, i);
        assert(b[p] is Reset);
    }
}

} // verus!

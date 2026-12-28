//! After a CONNECTION_CLOSE a connection sends nothing but that close (master clause D3, `master::close_last`; RFC 9000 §10.2.1). quic says
//! that no datagram polled from an open connection has one (`v_transmit_ok`), and that one polled from a closing connection is the close it
//! recorded (`close_carries`); no step reopens a connection or changes that close (`close_kept`). So by induction over the run it is so of
//! every life, over or not.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::closes::*;
use crate::exact::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::theorem::*;
use crate::wrote::*;
use quic::api_spec::conn_step::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_transmit_ok;
#[cfg(verus_keep_ghost)]
use quic::api_spec::h3s_compose::h3s_step_transmit;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p9c::{close_carries, close_frame_spec};
#[cfg(verus_keep_ghost)]
use quic::conn::{conn_close_kept, no_close};
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_kp::{qs_poll_close, qs_tx_kp, qs_updated};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::transmit_step;
use quictls::api_spec::qs_view::SpecQuicServer;

verus! {

/// Every CONNECTION_CLOSE among `ps` is the one the ended connection `v` recorded.
pub open spec fn recorded(ps: Seq<SpecOutPacket>, v: SpecConn) -> bool {
    forall|m: int, x: int| 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() && #[trigger] ps[m].frames[x] is ConnectionClose ==> !(
    v.v_phase_spec() is Open) && (v.v_close_spec() matches Some(c) && ps[m].frames[x] == close_frame_spec(c.0, c.1, c.2, ps[m].kind))
}

/// Of the datagrams `s`, those after a close are that close again.
#[verifier::opaque]
pub open spec fn shut(s: Seq<Seq<SpecOutPacket>>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() && has_close(#[trigger] s[i]) ==> close_again(s[i], #[trigger] s[j])
}

/// The same with the connection `v` that sent them.
#[verifier::opaque]
pub open spec fn shut_by(s: Seq<Seq<SpecOutPacket>>, v: SpecConn) -> bool {
    forall|i: int| 0 <= i < s.len() ==> recorded(#[trigger] s[i], v)
}

proof fn lemma_shut_none(v: SpecConn)
    ensures
        shut(Seq::empty()),
        shut_by(Seq::empty(), v),
{
    reveal(shut);
    reveal(shut_by);
}

/// A step that keeps the close.
proof fn lemma_shut_kept(s: Seq<Seq<SpecOutPacket>>, a: SpecConn, b: SpecConn)
    requires
        shut_by(s, a),
        conn_close_kept(a, b),
    ensures
        shut_by(s, b),
{
    reveal(shut_by);
    assert forall|i: int| 0 <= i < s.len() implies recorded(#[trigger] s[i], b) by {
        assert(recorded(s[i], a));
    }
}

/// The datagram `d` of `a`, now `b`: no close, `a` open; or nothing but the close that `b` has recorded.
pub open spec fn one_sent(a: SpecConn, b: SpecConn, d: SpecOutDatagram) -> bool {
    ||| a.v_phase_spec() is Open && no_close(d)
    ||| !(b.v_phase_spec() is Open) && (b.v_close_spec() matches Some(c) && forall|m: int, x: int|
        0 <= m < d.packets.len() && 0 <= x < d.packets[m].frames.len() ==> #[trigger] d.packets[m].frames[x] == close_frame_spec(
            c.0, c.1, c.2, d.packets[m].kind))
}

/// One more datagram.
proof fn lemma_shut_push(s: Seq<Seq<SpecOutPacket>>, a: SpecConn, b: SpecConn, d: SpecOutDatagram)
    requires
        shut(s),
        shut_by(s, a),
        conn_close_kept(a, b),
        one_sent(a, b, d),
    ensures
        shut(s.push(d.packets)),
        shut_by(s.push(d.packets), b),
{
    lemma_shut_kept(s, a, b);
    reveal(shut);
    reveal(shut_by);
    let t = s.push(d.packets);
    let p = d.packets;
    assert(recorded(p, b)) by {
        assert forall|m: int, x: int| 0 <= m < p.len() && 0 <= x < p[m].frames.len() && #[trigger] p[m].frames[x] is ConnectionClose implies !(
        b.v_phase_spec() is Open) && (b.v_close_spec() matches Some(c) && p[m].frames[x] == close_frame_spec(c.0, c.1, c.2, p[m].kind)) by {
            assert(d.packets[m].frames[x] is ConnectionClose);
        }
    }
    assert forall|i: int| 0 <= i < t.len() implies recorded(#[trigger] t[i], b) by {
        if i < s.len() {
            assert(t[i] == s[i]);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < t.len() && has_close(#[trigger] t[i]) implies close_again(t[i], #[trigger] t[j]) by {
        assert(t[i] == s[i]);
        if j < s.len() {
            assert(t[j] == s[j]);
        } else {
            let (m, x) = choose|m: int, x: int| 0 <= m < s[i].len() && 0 <= x < s[i][m].frames.len() && #[trigger] s[i][m].frames[x] is ConnectionClose;
            assert(recorded(s[i], a) && recorded(s[i], b));
            assert(!(a.v_phase_spec() is Open));
            assert forall|n: int, y: int| 0 <= n < p.len() && 0 <= y < p[n].frames.len() implies #[trigger] p[n].frames[y] is ConnectionClose by {
                assert(d.packets[n].frames[y] is ConnectionClose);
            }
            assert forall|m: int, x: int, n: int, y: int| 0 <= m < s[i].len() && 0 <= x < s[i][m].frames.len() && 0 <= n < p.len() && 0 <= y
                < p[n].frames.len() && #[trigger] s[i][m].frames[x] is ConnectionClose implies same_close(
                s[i][m].kind, s[i][m].frames[x], p[n].kind, #[trigger] p[n].frames[y]) by {
                assert(d.packets[n].frames[y] is ConnectionClose);
            }
        }
    }
}

/// The step opened: the state `m` that the poll starts from, and the datagram polled.
#[verifier::spinoff_prover]
pub proof fn lemma_step_opened(old: SpecQuicServer, now: u64, new: SpecQuicServer, r: Option<PathId>, out: Seq<u8>) -> (z: (SpecQuicServer, Option<SpecOutDatagram>))
    requires
        transmit_step(old, now, new, r, out),
    ensures
        h3s_step_transmit(z.0.h3s, new.h3s, now, z.1),
        r is Some <==> z.1 is Some,
        z.0.h3s.conn.v_out_log() == old.h3s.conn.v_out_log(),
        z.0.h3s.conn.v_phase_spec() is Open ==> old.h3s.conn.v_phase_spec() is Open,
{
    reveal(transmit_step);
    let i = qs_updated(old, now, r is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, r, out);
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg) && (r is Some <==> dg is Some) && (
    dg matches Some(x) ==> r == Some(x.path));
    (m, dg)
}

/// The poll from `m`: the datagram is logged, and is `one_sent`.
proof fn lemma_polled_out(m: SpecQuicServer, now: u64, new: SpecQuicServer, dg: Option<SpecOutDatagram>)
    requires
        h3s_step_transmit(m.h3s, new.h3s, now, dg),
    ensures
        dg is None ==> new.h3s.conn.v_out_log() == m.h3s.conn.v_out_log(),
        dg matches Some(d) ==> new.h3s.conn.v_out_log() == m.h3s.conn.v_out_log().push(d) && one_sent(m.h3s.conn, new.h3s.conn, d),
{
    reveal(h3s_step_transmit);
    let (c, n) = (m.h3s.conn, new.h3s.conn);
    if let Some(d) = dg {
        lemma_unfold_v_transmit_ok(c, n, d);
        if !(c.v_phase_spec() is Open) {
            assert(c.v_phase_spec() is Closing);
            assert(close_carries(c, d));
            assert(conn_close_kept(c, n));
        }
    }
}

/// A connection closed, or one that the glue finds with its table stuck, is closed after a `transmit`, and what it sends is only closes.
pub proof fn lemma_shut_sends(old: SpecQuicServer, now: u64, new: SpecQuicServer, r: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(old, now, new, r, out),
        !(old.h3s.conn.v_phase_spec() is Open) || quic::conn::conn_table_stuck(old.h3s.conn),
    ensures
        !(new.h3s.conn.v_phase_spec() is Open),
        r is Some ==> crate::master::only_closes(new.h3s.conn.v_out_log().last().packets),
{
    let d = lemma_one_sent(old, now, new, r, out);
    reveal(transmit_step);
    let i = qs_updated(old, now, r is Some);
    let m = choose|m: SpecQuicServer| #[trigger] qs_poll_close(i, m, now) && qs_tx_kp(m, now, new, r, out);
    assert(i.h3s == old.h3s);
    assert(!(m.h3s.conn.v_phase_spec() is Open));
    reveal(qs_tx_kp);
    let dg = choose|dg: Option<SpecOutDatagram>| #[trigger] h3s_step_transmit(m.h3s, new.h3s, now, dg) && (r is Some <==> dg is Some) && (
    dg matches Some(x) ==> r == Some(x.path));
    lemma_polled_out(m, now, new, dg);
    if let Some(x) = dg {
        assert(new.h3s.conn.v_out_log().last() == x);
        assert(one_sent(m.h3s.conn, new.h3s.conn, x));
        assert forall|mm: int, y: int| 0 <= mm < x.packets.len() && 0 <= y < x.packets[mm].frames.len() implies #[trigger] x.packets[mm].frames[y] is ConnectionClose by {
            let c = new.h3s.conn.v_close_spec()->0;
            assert(x.packets[mm].frames[y] == close_frame_spec(c.0, c.1, c.2, x.packets[mm].kind));
        }
    } else {
        reveal(h3s_step_transmit);
    }
}

/// One `transmit`.
pub proof fn lemma_one_sent(old: SpecQuicServer, now: u64, new: SpecQuicServer, r: Option<PathId>, out: Seq<u8>) -> (d: SpecOutDatagram)
    requires
        transmit_step(old, now, new, r, out),
    ensures
        conn_close_kept(old.v_conn_spec(), new.v_conn_spec()),
        r is None ==> sent_log(new) == sent_log(old),
        r is Some ==> sent_log(new) == sent_log(old).push(d.packets) && one_sent(old.v_conn_spec(), new.v_conn_spec(), d),
{
    assert(conn_close_kept(old.v_conn_spec(), new.v_conn_spec())) by { quictls::closing::lemma_close_kept(old, new); }
    let (m, dg) = lemma_step_opened(old, now, new, r, out);
    lemma_polled_out(m, now, new, dg);
    if let Some(d) = dg {
        assert(sent_log(new) =~= sent_log(old).push(d.packets));
        d
    } else {
        assert(sent_log(new) =~= sent_log(old)) by {
            reveal(h3s_step_transmit);
        }
        arbitrary()
    }
}

/// The states a transmit unit passes through.
proof fn lemma_chain_shut(old: SpecServer, slot: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, j: int)
    requires
        sends_chain(old, slot, now, new, chain, paths),
        shut(sent_log(chain[0])),
        shut_by(sent_log(chain[0]), chain[0].v_conn_spec()),
        0 <= j <= paths.len(),
    ensures
        shut(sent_log(chain[j])),
        shut_by(sent_log(chain[j]), chain[j].v_conn_spec()),
    decreases j,
{
    if j > 0 {
        let i = j - 1;
        lemma_chain_shut(old, slot, now, new, chain, paths, i);
        let n0 = old.hist.len() as int;
        assert(sent_at(new.hist, n0, old.slots[slot], now, paths, chain, i));
        let d = lemma_one_sent(chain[i], now, chain[i + 1], Some(paths[i]), new.hist[n0 + i]->Sent_bytes);
        lemma_shut_push(sent_log(chain[i]), chain[i].v_conn_spec(), chain[i + 1].v_conn_spec(), d);
    }
}

/// A transmit unit.
proof fn lemma_transmit_shut(old: SpecServer, slot: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, slot, now, new),
        shut(sent_log(old.slots[slot].q)),
        shut_by(sent_log(old.slots[slot].q), old.slots[slot].q.v_conn_spec()),
    ensures
        shut(sent_log(new.slots[slot].q)),
        shut_by(sent_log(new.slots[slot].q), new.slots[slot].q.v_conn_spec()),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
    let k = paths.len() as int;
    lemma_chain_shut(old, slot, now, new, chain, paths, k);
    assert(chain.last() == chain[k + 1]);
    if !(k > 0 && chain[k + 1] == chain[k]) {
        let _ = lemma_one_sent(chain[k], now, chain[k + 1], None, Seq::empty());
        lemma_shut_kept(sent_log(chain[k]), chain[k].v_conn_spec(), chain[k + 1].v_conn_spec());
    }
}

// =====================================================================================================================
// Over the run
// =====================================================================================================================

/// What the life of each connection sent is what the connection has logged, and is shut.
#[verifier::opaque]
pub open spec fn lives_shut(s: SpecServer, w: World) -> bool {
    &&& logs_ok(s, w)
    &&& forall|j: int| 0 <= j < w.ls.len() ==> shut(sents((#[trigger] w.ls[j]).acts))
    &&& forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> 0 <= w.who[c] < w.ls.len() && s.slots.contains_key(c) && shut_by(
        sents(w.ls[w.who[c]].acts), s.slots[c].q.v_conn_spec())
}

/// Every connection a unit leaves leads the life it led, or a new one.
pub proof fn lemma_who(old: SpecServer, u: Unit, new: SpecServer, w: World, c: ConnId)
    requires
        world_ok(old, w),
        acts_next(old, u, new, w).who.contains_key(c),
    ensures
        ({
            let w2 = acts_next(old, u, new, w);
            w.who.contains_key(c) && w2.who[c] == w.who[c] || w2.who[c] == w.ls.len() && w2.ls.len() == w.ls.len() + 1 && !(u is Transmit)
        }),
{
    crate::h3_told::lemma_moved(old, u, new, w);
    reveal(moved_next);
}

/// A unit that is no transmit.
#[verifier::spinoff_prover]
proof fn lemma_silent_shut(old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        !(u is Transmit),
        world_ok(old, w),
        unit_ok(old, u, new),
        lives_shut(old, w),
        forall|c: ConnId| #[trigger] close_kept(old, new, c),
        logs_ok(new, acts_next(old, u, new, w)),
        acts_next(old, u, new, w).who.dom() == new.slots.dom(),
    ensures
        lives_shut(new, acts_next(old, u, new, w)),
{
    hide(unit_ok);
    let w2 = acts_next(old, u, new, w);
    crate::numbers::lemma_unit_silent(old, u, new, w);
    reveal(lives_shut);
    assert forall|j: int| 0 <= j < w2.ls.len() implies shut(sents((#[trigger] w2.ls[j]).acts)) by {
        lemma_shut_none(arbitrary());
        if j < w.ls.len() {
            assert(shut(sents(w.ls[j].acts)));
        }
    }
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies 0 <= w2.who[c] < w2.ls.len() && new.slots.contains_key(c) && shut_by(
        sents(w2.ls[w2.who[c]].acts), new.slots[c].q.v_conn_spec()) by {
        lemma_who(old, u, new, w, c);
        assert(new.slots.dom().contains(c));
        if w.who.contains_key(c) && w2.who[c] == w.who[c] {
            assert(close_kept(old, new, c));
            let s = sents(w.ls[w.who[c]].acts);
            assert(sents(w2.ls[w2.who[c]].acts) == s);
            lemma_shut_kept(s, old.slots[c].q.v_conn_spec(), new.slots[c].q.v_conn_spec());
        } else {
            lemma_shut_none(new.slots[c].q.v_conn_spec());
        }
    }
}

/// A transmit.
#[verifier::spinoff_prover]
proof fn lemma_sent_shut(old: SpecServer, u: Unit, new: SpecServer, w: World)
    requires
        u is Transmit,
        world_ok(old, w),
        unit_ok(old, u, new),
        lives_shut(old, w),
        forall|c: ConnId| #[trigger] close_kept(old, new, c),
        logs_ok(new, acts_next(old, u, new, w)),
        acts_next(old, u, new, w).who.dom() == new.slots.dom(),
    ensures
        lives_shut(new, acts_next(old, u, new, w)),
{
    let (slot, now) = (u->Transmit_slot, u->Transmit_now);
    assert(sent_ok(old, slot, now, new));
    let w2 = acts_next(old, u, new, w);
    assert(w.who.contains_key(slot)) by {
        assert(old.slots.dom().contains(slot));
        assert(w.who.dom().contains(slot));
    }
    let j0 = w.who[slot];
    assert(w2.who == w.who && w2.ls.len() == w.ls.len() && forall|j: int| 0 <= j < w.ls.len() && j != j0 ==> #[trigger] w2.ls[j] == w.ls[j]) by {
        crate::h3_told::lemma_moved(old, u, new, w);
        reveal(moved_next);
    }
    reveal(lives_shut);
    lemma_transmit_shut(old, slot, now, new);
    assert(sents(w2.ls[j0].acts) == sent_log(new.slots[slot].q));
    assert forall|j: int| 0 <= j < w2.ls.len() implies shut(sents((#[trigger] w2.ls[j]).acts)) by {
        if j != j0 {
            assert(w2.ls[j] == w.ls[j]);
        }
    }
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies 0 <= w2.who[c] < w2.ls.len() && new.slots.contains_key(c) && shut_by(
        sents(w2.ls[w2.who[c]].acts), new.slots[c].q.v_conn_spec()) by {
        assert(new.slots.dom().contains(c));
        if c != slot {
            assert(w.who.contains_key(c) && w.who[c] != j0);
            assert(close_kept(old, new, c));
            lemma_shut_kept(sents(w.ls[w.who[c]].acts), old.slots[c].q.v_conn_spec(), new.slots[c].q.v_conn_spec());
        }
    }
}

pub proof fn lemma_run_closes(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        forall|c: ConnId| #[trigger] close_kept(run[i], run[i + 1], c),
{
    reveal(closes_ok);
}

/// What a life is given beside its acts is no matter here.
proof fn lemma_shut_filled(s: SpecServer, w2: World, w3: World)
    requires
        lives_shut(s, w2),
        w3.who == w2.who && w3.ls.len() == w2.ls.len(),
        forall|j: int| 0 <= j < w3.ls.len() ==> (#[trigger] w3.ls[j]).acts == w2.ls[j].acts,
    ensures
        lives_shut(s, w3),
{
    reveal(lives_shut);
}

/// At every view of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_shut_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        lives_shut(run[k], led_of(run, units, k).0),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let i = k - 1;
        lemma_shut_upto(h, cfg, run, units, i);
        let (old, u, new, w) = (run[i], units[i], run[k], led_of(run, units, i).0);
        lemma_led_told(h, cfg, run, units, i);
        lemma_led_heard(h, cfg, run, units, k);
        lemma_run_closes(h, cfg, run, units, i);
        let w2 = acts_next(old, u, new, w);
        let w3 = led_of(run, units, k).0;
        assert(w3.who == w2.who && w3.ls.len() == w2.ls.len() && forall|j: int| 0 <= j < w3.ls.len() ==> (#[trigger] w3.ls[j]).acts == w2.ls[j].acts) by {
            reveal(led_next);
        }
        if u is Transmit {
            lemma_sent_shut(old, u, new, w);
        } else {
            lemma_silent_shut(old, u, new, w);
        }
        lemma_shut_filled(new, w2, w3);
    } else {
        reveal(lives_shut);
    }
}

/// Where the datagram of act `i` is among those sent.
pub proof fn lemma_sent_place(a: Seq<Act>, i: int)
    requires
        0 <= i < a.len(),
        a[i] is Sent,
    ensures
        sents(a.take(i)).len() < sents(a).len(),
        sents(a)[sents(a.take(i)).len() as int] == a[i]->Sent_ps,
{
    let (x, y) = (a.take(i + 1), a.skip(i + 1));
    assert(x.drop_last() =~= a.take(i));
    assert(x.last() == a[i]);
    assert(a =~= x + y);
    lemma_sents_more(x, y);
}

pub proof fn lemma_close_last(s: SpecServer, w: World, j: int)
    requires
        lives_shut(s, w),
        0 <= j < w.ls.len(),
    ensures
        close_last(w.ls[j]),
{
    let a = w.ls[j].acts;
    assert(shut(sents(a))) by {
        reveal(lives_shut);
    }
    assert forall|i: int, k: int| #![trigger a[i], a[k]] 0 <= i < k < a.len() && a[i] is Sent && a[k] is Sent && has_close(a[i]->Sent_ps) implies close_again(
        a[i]->Sent_ps, a[k]->Sent_ps) by {
        lemma_sent_place(a, i);
        lemma_sent_place(a, k);
        let b = a.take(k);
        lemma_sent_place(b, i);
        assert(b.take(i) =~= a.take(i));
        reveal(shut);
        assert(has_close(sents(a)[sents(a.take(i)).len() as int]));
    }
}

} // verus!

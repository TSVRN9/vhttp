//! Why a connection was forgotten (docs/master-theorem.md E5), over the server's run and in its connections' own state: at every view a
//! connection that is Closed sent a CONNECTION_CLOSE, or took the client's, or a datagram that ends in the client's reset token, or a
//! packet that has us retire connection IDs, or ran out of packet numbers, or its timer said so, or its close was held back by the
//! limit on what an address not validated is sent (`over_ok`). master/gone.rs says the same in the life's acts.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::settled::{clocked_ok, owes_none};
#[cfg(verus_keep_ghost)]
use crate::units_g::qsg_needs::{lemma_qsg_part, lemma_qsg_paths};
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_paths::{conn_paths, lemma_conn_paths};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_view::{qs_paths_same, stash_on_path};
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
use quic::api_spec::conn_view::SpecConn;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_vocab::unfold::{lemma_unfold_v_close_out, lemma_unfold_v_deadline_passed};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::clamped;
#[cfg(verus_keep_ghost)]
use quic::api_spec::numbered::spent_all;
#[cfg(verus_keep_ghost)]
use quic::conn::{conn_stranded, conn_two_paths};
use quic::datagram::PathId;
use quic::h3s_event::AppEvent;
#[cfg(verus_keep_ghost)]
use quic::path::expired;
#[cfg(verus_keep_ghost)]
use quic::rfc_conn::{pkt_closes, pkt_retires, pkt_retires_again};
#[cfg(verus_keep_ghost)]
use quic::rfc_tokens::token_told;
use quic::route::{CidUpdate, ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quictls::api::{qs_goaway_step, qs_poll_cids_step, qs_reset_step, qs_retire_step};
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_view::{SpecQuicServer, SpecRand};
#[cfg(verus_keep_ghost)]
use quictls::ends::*;
#[cfg(verus_keep_ghost)]
use quictls::resets::{last_retires, peer_closed, tail_of};
#[cfg(verus_keep_ghost)]
use quictls::shut::{call_at, close_logged, closes_it, conn_shut, lemma_shut, still_call};

verus! {

// =====================================================================================================================
// One connection's state
// =====================================================================================================================

/// It sent a CONNECTION_CLOSE.
pub open spec fn closed_sent(c: SpecConn) -> bool {
    exists|n: int| 0 <= n < c.v_out_log().len() && closes_it(#[trigger] c.v_out_log()[n])
}

/// It took a packet with the client's CONNECTION_CLOSE.
pub open spec fn peer_end(c: SpecConn) -> bool {
    exists|n: int| 0 <= n < c.rx_log.len() && pkt_closes(#[trigger] c.rx_log[n])
}

/// The last packet it took has us retire connection IDs of the client's, and it has a second path, which the one ID that was left
/// us may have gone to (`conn_stranded`).
pub open spec fn retire_end(c: SpecConn) -> bool {
    c.rx_log.len() > 0 && pkt_retires(c.rx_log.last()) && pkt_retires_again(c.hs.ids@.client_scid, c.rx_log) && conn_two_paths(c)
}

/// No path was forgotten.
pub open spec fn paths_held(a: SpecConn, b: SpecConn) -> bool {
    forall|p: PathId| #[trigger] a.paths.paths.has(p) ==> b.paths.paths.has(p)
}

/// Event `e` is a datagram that ends in `x`.
pub open spec fn ends_with(e: Ev, x: Seq<u8>) -> bool {
    e matches Ev::Recv { bytes, .. } && bytes.len() >= 16 && bytes.subrange(bytes.len() - 16, bytes.len() as int) == x
}

/// A datagram of `h` ends in a reset token that the client gave it.
pub open spec fn token_end(h: Seq<Ev>, c: SpecConn) -> bool {
    exists|n: int, x: Seq<u8>| 0 <= n < h.len() && #[trigger] ends_with(h[n], x) && #[trigger] token_told(c.rx_log, x)
}

/// What closes a connection for good though none of the packets and datagrams say so: `held`, its close was held back by the
/// limit of RFC 9000 §8.1, or because a space can number no packet more (§12.3), which the logs say (`spent_all`); `timed`, its idle timeout, its handshake's deadline or a failed path; or the clock is at its end. With `till`
/// the connection ended before, and is kept until then (RFC 9000 §10.2). With `mute` it drained, or was over, before, with so many datagrams
/// sent, and sends no more (§10.2.2), or was
/// closing and could number no packet in some space (§12.3). With `drains` it has been draining since it was open, so what it is kept until no datagram moves.
/// With `tok` a datagram ended in a reset token that the connection had then been given (`tok_unit`).
pub struct Else {
    pub held: bool,
    pub timed: bool,
    pub till: Option<int>,
    pub mute: Option<nat>,
    pub drains: bool,
    pub tok: bool,
}

/// The connection `c`, that is not open, is kept until `d` at least, unless it can send no more or its path failed (`x.timed`). A reset token of
/// the client's does not cut the period (§10.3.1; `quic::lifecycle::shut_went`).
pub open spec fn kept_till(h: Seq<Ev>, now: u64, x: Else, c: SpecConn, d: int) -> bool {
    let ph = c.v_phase_spec();
    &&& !(ph is Open)
    &&& x.drains ==> !(ph is Closing)
    &&& ph is Closing || ph is Draining ==> (c.lc.lc.deadline_spec() matches Some(t) && (d <= t || t == u64::MAX))
    &&& ph is Closed ==> d <= now || x.timed || now == u64::MAX
}

/// The connection's state is one that `h` and `x` tell the reasons for, at the time `now`.
#[verifier::opaque]
pub open spec fn state_told(h: Seq<Ev>, now: u64, x: Else, c: SpecConn) -> bool {
    let ph = c.v_phase_spec();
    &&& close_logged(c)
    &&& !(ph is Closed) ==> c.now <= now
    &&& ph is Closing && !closed_sent(c) ==> x.held || spent_all(c.out_log) || (c.lc.lc.deadline_spec() matches Some(t) && (now < t || t == u64::MAX))
    &&& ph is Draining ==> peer_end(c) || x.tok
    &&& ph is Closed ==> over_told(h, now, x, c)
    &&& x.till matches Some(d) ==> kept_till(h, now, x, c, d)
    &&& x.mute matches Some(n) ==> !(ph is Open) && (ph is Closing ==> c.v_pn_dry()) && c.out_log.len() == n
}

/// The reasons a Closed connection has.
pub open spec fn over_told(h: Seq<Ev>, now: u64, x: Else, c: SpecConn) -> bool {
    ||| closed_sent(c)
    ||| peer_end(c)
    ||| x.tok
    ||| retire_end(c)
    ||| spent_all(c.out_log)
    ||| x.held
    ||| x.timed
    ||| now == u64::MAX
}

/// A timer at `now` that closes `a` for good by itself: the idle timeout or the handshake's deadline, or the path it sends on failed.
pub open spec fn timer_alone(a: SpecConn, now: u64) -> bool {
    ||| a.v_phase_spec() is Open && a.v_deadline_passed(clamped(now, a.now))
    ||| !(a.v_phase_spec() is Closed) && expired(a.paths.paths.path(a.paths.paths.active_spec()), clamped(now, a.now))
}

pub(crate) proof fn lemma_held_same(a: SpecQuicServer, b: SpecQuicServer)
    requires
        qs_paths_same(a, b),
    ensures
        paths_held(a.h3s.conn, b.h3s.conn),
{
    lemma_conn_paths(a.h3s.conn);
    lemma_conn_paths(b.h3s.conn);
    assert(a.v_conn_spec() == a.h3s.conn && b.v_conn_spec() == b.h3s.conn);
    assert forall|p: PathId| #[trigger] a.h3s.conn.paths.paths.has(p) implies b.h3s.conn.paths.paths.has(p) by {
        assert(conn_paths(a.h3s.conn).contains(p));
        assert(conn_paths(b.h3s.conn).contains(p));
    }
}

/// The call was given the last 16 bytes of its datagram, `t`, and they are a reset token the connection has been given.
pub open spec fn tok_taken(t: Option<Seq<u8>>, b: SpecConn) -> bool {
    t matches Some(y) && token_told(b.rx_log, y)
}

/// Unit `u` took up, or told slot `c` of (`Unit::Told`), a datagram that ends in a reset token that slot `c`'s connection has been given by
/// its end.
#[verifier::opaque]
pub open spec fn tok_unit(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> bool {
    &&& new.slots.contains_key(c)
    // The datagram is all the unit added to the history, or what the history ends in.
    &&& (u is Datagram && new.hist.len() == old.hist.len() + 1) || (u is Told && u->Told_c == c && new.hist == old.hist && old.hist.len() > 0)
    &&& exists|x: Seq<u8>| #[trigger] ends_with(new.hist[new.hist.len() - 1], x) && token_told(new.slots[c].q.h3s.conn.rx_log, x)
}

/// What `tok_unit` says of the history's end and the log, whichever unit it was (apart for the rlimit).
pub(crate) proof fn lemma_tok_end(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> (x: Seq<u8>)
    requires
        tok_unit(old, u, new, c),
    ensures
        new.hist.len() > 0,
        ends_with(new.hist[new.hist.len() - 1], x),
        token_told(new.slots[c].q.h3s.conn.rx_log, x),
{
    reveal(tok_unit);
    choose|x: Seq<u8>| #[trigger] ends_with(new.hist[new.hist.len() - 1], x) && token_told(new.slots[c].q.h3s.conn.rx_log, x)
}

/// The call's token is the unit's.
proof fn lemma_tok_unit(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, t: Option<Seq<u8>>)
    requires
        u is Datagram,
        new.slots.contains_key(c),
        new.hist.len() == old.hist.len() + 1,
        t matches Some(y) ==> ends_with(new.hist[old.hist.len() as int], y),
    ensures
        tok_taken(t, new.slots[c].q.h3s.conn) ==> tok_unit(old, u, new, c),
{
    reveal(tok_unit);
    if tok_taken(t, new.slots[c].q.h3s.conn) {
        assert(ends_with(new.hist[new.hist.len() - 1], t->Some_0));
    }
}

/// Over one call.
pub proof fn lemma_state_call(h: Seq<Ev>, now: u64, x: Else, a: SpecConn, b: SpecConn, t: Option<Seq<u8>>, at: int, timer: bool)
    requires
        state_told(h, now, x, a),
        call_over(a, b, t, timer),
        conn_shut(a, b, now),
        t matches Some(y) ==> 0 <= at < h.len() && ends_with(h[at], y),
        timer && b.v_phase_spec() is Closed && !(a.v_phase_spec() is Closed) ==> timer_over(a, now),
        a.v_phase_spec() is Closed ==> paths_held(a, b),
    ensures
        state_told(h, now, Else {
            timed: x.timed || timer && timer_alone(a, now) && b.v_phase_spec() is Closed,
            tok: x.tok || tok_taken(t, b),
            ..x
        }, b),
{
    reveal(state_told);
    reveal(call_over);
    reveal(conn_shut);
    quic::api_spec::numbered::lemma_spent_grown(a.out_log, b.out_log);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(a);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log(b);
    lemma_unfold_v_deadline_passed(a, clamped(now, a.now));
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(a);
    quic::api_spec::conn_vocab::unfold::lemma_unfold_v_phase_spec(b);
    if closed_sent(a) {
        let n = choose|n: int| 0 <= n < a.v_out_log().len() && closes_it(#[trigger] a.v_out_log()[n]);
        assert(closes_it(b.v_out_log()[n]));
    }
    if let Some(d) = x.till {
        assert(b.rx_log == a.rx_log);
        assert(!peer_closed(a, b) && !last_retires(a, b));
    }
    if a.v_phase_spec() is Closed && retire_end(a) {
        let (p, q) = choose|p: PathId, q: PathId| #[trigger] a.paths.paths.has(p) && #[trigger] a.paths.paths.has(q) && p != q;
        assert(b.paths.paths.has(p) && b.paths.paths.has(q));
        assert(b.rx_log == a.rx_log);
        assert(retire_end(b));
    }
    if peer_closed(a, b) {
        assert(pkt_closes(b.rx_log[b.rx_log.len() - 1]));
    }
    if last_retires(a, b) && conn_stranded(b) {
        assert(pkt_retires(b.rx_log[b.rx_log.len() - 1]));
        assert(retire_end(b));
    }
}

/// The history grows, the clock goes on, and what `x` says is said still; a closing period that ends in between has its close held back.
pub proof fn lemma_state_later(h: Seq<Ev>, now: u64, x: Else, h2: Seq<Ev>, now2: u64, x2: Else, c: SpecConn)
    requires
        state_told(h, now, x, c),
        h.is_prefix_of(h2),
        now <= now2,
        x.held ==> x2.held,
        x.timed ==> x2.timed,
        now < now2 && c.v_phase_spec() is Closing && !closed_sent(c) ==> x2.held || spent_all(c.out_log),
        x2.till == x.till || x2.till is None,
        x2.mute == x.mute || x2.mute is None,
        x2.drains == x.drains || x2.till is None,
        x.tok ==> x2.tok,
    ensures
        state_told(h2, now2, x2, c),
{
    reveal(state_told);
}

/// `accept`: `c0`, open and new, tells its state.
proof fn lemma_state_new(h: Seq<Ev>, now: u64, x: Else, c0: SpecConn)
    requires
        c0.v_phase_spec() is Open,
        c0.v_closes() == 0,
        c0.now <= now,
        x.till is None,
        x.mute is None,
    ensures
        state_told(h, now, x, c0),
{
    reveal(state_told);
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// The timer of slot `c` at unit `u` closed its connection by itself.
pub open spec fn times_out(old: SpecServer, u: Unit, new: SpecServer, c: ConnId) -> bool {
    &&& u matches Unit::Timer { now, .. } && old.slots.contains_key(c) && timer_alone(old.slots[c].q.h3s.conn, now)
    &&& new.slots.contains_key(c) && new.slots[c].q.h3s.conn.v_phase_spec() is Closed
}

/// At the clock read `u` slot `c` has a CONNECTION_CLOSE to send, and none sent: what the path may be sent is too little for one.
pub open spec fn holds_back(old: SpecServer, u: Unit, c: ConnId) -> bool {
    let q = old.slots[c].q.h3s.conn;
    &&& u matches Unit::Observe { e } && e is Clock
    &&& old.slots.contains_key(c)
    &&& q.v_phase_spec() is Closing && q.v_closes() == 0
    &&& q.v_budget_at(q.paths.paths.active_spec()) < quic::conn::CLOSE_DATAGRAM_MAX
    // once the handshake is complete a close with no reason is shorter
    &&& q.live.complete && (q.v_close_spec() matches Some(x) && x.2.len() == 0) ==> q.v_budget_at(q.paths.paths.active_spec()) < quic::conn::CLOSE_BARE_MAX
}

/// The clock read finds a closing connection with no close sent only where it is held back, or can number none (`owes_none`).
pub proof fn lemma_clock_holds(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        old.slots.contains_key(c),
        u matches Unit::Observe { e } && e is Clock,
        old.slots[c].q.h3s.conn.v_phase_spec() is Closing,
        old.slots[c].q.h3s.conn.v_closes() == 0,
    ensures
        holds_back(old, u, c) || spent_all(old.slots[c].q.h3s.conn.out_log) && old.slots[c].q.h3s.conn.v_pn_dry(),
{
    reveal(clocked_ok);
    reveal(owes_none);
    let q = old.slots[c].q;
    assert(owes_none(q));
    lemma_unfold_v_close_out(q.h3s.conn);
    quic::api_spec::conn_vocab::trans::lemma_pn_dry_out(q.h3s.conn);
    if q.h3s.conn.v_pn_dry() {
        assert(old.slots.contains_key(c) && crate::dropped::slot_sound(q)) by {
            reveal(clocked_ok);
            reveal(crate::dropped::slots_sound);
        }
        assert(quic::api::conn::conn_inv(q.h3s.conn)) by {
            reveal(crate::dropped::slot_sound);
        }
        let k = choose|k: quic::payload::PacketKind| #[trigger] q.h3s.conn.v_tx_live(k) && q.h3s.conn.v_no_pn(k);
        quic::api_spec::numbered::lemma_no_pn_count(q.h3s.conn, k);
    }
}

/// The slot's chain of transmits, `i` of them done.
proof fn lemma_state_chain(h: Seq<Ev>, x: Else, old: SpecServer, c: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, i: int)
    requires
        sends_chain(old, c, now, new, chain, paths),
        old.hist.len() <= new.hist.len(),
        state_told(h, now, x, chain[0].h3s.conn),
        0 <= i < chain.len(),
    ensures
        state_told(h, now, x, chain[i].h3s.conn),
    decreases i,
{
    if i > 0 {
        lemma_state_chain(h, x, old, c, now, new, chain, paths, i - 1);
        let (p, q) = (chain[i - 1], chain[i]);
        let k = new.hist.len() - old.hist.len();
        if i <= k {
            assert(sent_at(new.hist, old.hist.len() as int, old.slots[c], now, paths, chain, i - 1));
            let b = new.hist[old.hist.len() + i - 1]->Sent_bytes;
            assert(transmit_step(p, now, q, Some(paths[i - 1]), b));
            lemma_state_send(h, x, p, now, q, Some(paths[i - 1]), b);
        } else if !(k > 0 && chain[k + 1] == chain[k]) {
            lemma_state_send(h, x, p, now, q, None, Seq::empty());
        }
    }
}

pub(crate) proof fn lemma_state_send(h: Seq<Ev>, x: Else, p: SpecQuicServer, now: u64, q: SpecQuicServer, to: Option<PathId>, b: Seq<u8>)
    requires
        state_told(h, now, x, p.h3s.conn),
        transmit_step(p, now, q, to, b),
    ensures
        state_told(h, now, x, q.h3s.conn),
{
    lemma_over_transmit(p, now, q, to, b);
    lemma_qsg_paths(p, q, if to is Some { to->Some_0 } else { 0 });
    lemma_held_same(p, q);
    assert(call_at(p, q, now));
    lemma_shut(p, q, now);
    lemma_state_call(h, now, x, p.h3s.conn, q.h3s.conn, None, 0, false);
}

/// The calls the shell makes for the application and on its own account.
proof fn lemma_state_still(h: Seq<Ev>, now: u64, x: Else, p: SpecQuicServer, q: SpecQuicServer)
    requires
        state_told(h, now, x, p.h3s.conn),
        shell_moved(p, q) || exists|end: bool| #[trigger] part_step(p, end, now, q),
    ensures
        state_told(h, now, x, q.h3s.conn),
{
    assert(quictls::api::qs_end_step(p, q, now) || still_call(p, q));
    assert(call_at(p, q, now));
    lemma_over_still(p, q, now);
    lemma_shut(p, q, now);
    if shell_moved(p, q) {
        lemma_qsg_paths(p, q, 0);
    } else {
        let end = choose|end: bool| #[trigger] part_step(p, end, now, q);
        lemma_qsg_part(p, q, end, now);
    }
    lemma_held_same(p, q);
    lemma_state_call(h, now, x, p.h3s.conn, q.h3s.conn, None, 0, false);
}

/// A datagram for slot `c`.
#[verifier::spinoff_prover]
proof fn lemma_state_taken(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId, x: Else)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        now == old.last_now,
        old.slots.contains_key(c),
        state_told(old.hist, now, x, old.slots[c].q.h3s.conn),
        old.hist.is_prefix_of(new.hist),
    ensures
        new.slots.contains_key(c),
        new.slots[c].q == old.slots[c].q ==> state_told(new.hist, now, x, new.slots[c].q.h3s.conn),
        new.slots[c].q != old.slots[c].q ==> state_told(new.hist, now, Else { tok: x.tok || tok_taken(tail_of(d), new.slots[c].q.h3s.conn), ..x },
            new.slots[c].q.h3s.conn) && new.hist.len() == old.hist.len() + 1,
        new.hist.len() == old.hist.len() + 1 ==> (tail_of(d) matches Some(y) ==> ends_with(new.hist[old.hist.len() as int], y)),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    lemma_state_later(old.hist, now, x, new.hist, now, x, p.h3s.conn);
    let n = old.hist.len() as int;
    match shell_route(old, d, from) {
        SpecRoute::Existing(e) => {
            assert(new.hist[n] == Ev::Recv { now, from, bytes: d });
            if e == c && delivered(old, c, d, from, now, rnd, new) {
                let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                    path_of(old.slots[c], from, path, new.slots[c]) && #[trigger] receive_step(p, d, path, now, rnd, q, ev);
                lemma_over_receive(p, d, path, now, rnd, q, ev);
                lemma_qsg_paths(p, q, path);
                assert(paths_held(p.h3s.conn, q.h3s.conn)) by {
                    assert(p.v_conn_spec() == p.h3s.conn && q.v_conn_spec() == q.h3s.conn);
                }
                assert(call_at(p, q, now));
                lemma_shut(p, q, now);
                if let Some(y) = tail_of(d) {
                    assert(ends_with(new.hist[n], y));
                }
                lemma_state_call(new.hist, now, x, p.h3s.conn, q.h3s.conn, tail_of(d), n, false);
            }
        },
        SpecRoute::Reset(e) => {
            assert(new.hist[n] == Ev::Recv { now, from, bytes: d });
            if e == c {
                let t = d.subrange(d.len() - 16, d.len() as int);
                let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(p, t, now, q, ev);
                lemma_over_reset(p, t, now, q, ev);
                lemma_qsg_paths(p, q, 0);
                lemma_held_same(p, q);
                assert(call_at(p, q, now));
                lemma_shut(p, q, now);
                assert(d.len() >= 16);
                assert(ends_with(new.hist[n], t));
                lemma_state_call(new.hist, now, x, p.h3s.conn, q.h3s.conn, Some(t), n, false);
            }
        },
        SpecRoute::NewInitial => {
            assert(new.slots.contains_key(c) && new.slots[c] == old.slots[c]);
        },
        _ => {},
    }
    if new.slots[c].q == p {
        lemma_state_later(old.hist, now, x, new.hist, now, x, p.h3s.conn);
    }
}

/// A datagram for slot `c`.
#[verifier::spinoff_prover]
proof fn lemma_state_datagram(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: SpecRand, new: SpecServer, c: ConnId, x: Else)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        now == old.last_now,
        old.slots.contains_key(c),
        state_told(old.hist, now, x, old.slots[c].q.h3s.conn),
        old.hist.is_prefix_of(new.hist),
    ensures
        new.slots.contains_key(c),
        state_told(new.hist, now, Else { tok: x.tok || tok_unit(old, Unit::Datagram { d, from, now, rnd }, new, c), ..x }, new.slots[c].q.h3s.conn),
{
    let u = Unit::Datagram { d, from, now, rnd };
    let z = Else { tok: x.tok || tok_unit(old, u, new, c), ..x };
    lemma_state_taken(old, d, from, now, rnd, new, c, x);
    let q = new.slots[c].q.h3s.conn;
    if new.slots[c].q == old.slots[c].q {
        lemma_state_later(new.hist, now, x, new.hist, now, z, q);
    } else {
        lemma_tok_unit(old, u, new, c, tail_of(d));
        lemma_state_later(new.hist, now, Else { tok: x.tok || tok_taken(tail_of(d), q), ..x }, new.hist, now, z, q);
    }
}

/// A slot that this unit made.
proof fn lemma_state_born(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, x: Else)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        !old.slots.contains_key(c),
        new.slots.contains_key(c),
        new.last_now == old.last_now,
        x.till is None,
        x.mute is None,
    ensures
        state_told(new.hist, new.last_now, x, new.slots[c].q.h3s.conn),
{
    let (d, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    lemma_state_accepted(new.hist, d, now, r, tp, new.slots[c].q, ev, x);
}

/// An accepted connection.
proof fn lemma_state_accepted(h: Seq<Ev>, d: Seq<u8>, now: u64, r: SpecRand, tp: quic::tp::TransportParams, q: SpecQuicServer, ev: Seq<AppEvent>, x: Else)
    requires
        accepted_ok(d, 0, now, r, tp, Some(q), ev),
        x.till is None,
        x.mute is None,
    ensures
        state_told(h, now, x, q.h3s.conn),
{
    let c0 = lemma_over_accept(d, 0, now, r, tp, q, ev);
    lemma_state_new(h, now, x, c0);
    lemma_state_call(h, now, x, c0, q.h3s.conn, None, 0, false);
}

/// Any unit, of a slot there before and after.
#[verifier::spinoff_prover]
pub proof fn lemma_state_unit(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, x: Else)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.hist.is_prefix_of(new.hist),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        state_told(old.hist, old.last_now, x, old.slots[c].q.h3s.conn),
        stash_on_path(old.slots[c].q),
    ensures
        state_told(new.hist, new.last_now, Else { held: x.held || holds_back(old, u, c), timed: x.timed || times_out(old, u, new, c), till: x.till, mute: x.mute, drains: x.drains, tok: x.tok || tok_unit(old, u, new, c) }, new.slots[c].q.h3s.conn),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let y = Else { held: x.held || holds_back(old, u, c), timed: x.timed || times_out(old, u, new, c), till: x.till, mute: x.mute, drains: x.drains,
        tok: x.tok || tok_unit(old, u, new, c) };
    let now = old.last_now;
    match u {
        Unit::Observe { e } => {
            if e is Clock && p.h3s.conn.v_phase_spec() is Closing && !closed_sent(p.h3s.conn) {
                reveal(state_told);
                lemma_clock_holds(old, u, new, c);
            }
            lemma_state_later(old.hist, now, x, new.hist, new.last_now, y, p.h3s.conn);
        },
        Unit::Datagram { .. } => lemma_state_unit_datagram(old, u, new, c, x),
        Unit::Told { .. } => {
            let z = Else { tok: x.tok, ..y };
            lemma_state_later(old.hist, now, x, old.hist, now, z, p.h3s.conn);
            lemma_state_told_unit(old, u, new, c, z);
        },
        _ => {
            assert(!tok_unit(old, u, new, c)) by {
                reveal(tok_unit);
            }
            lemma_state_later(old.hist, now, x, old.hist, now, y, p.h3s.conn);
            lemma_state_other(old, u, new, c, x, y);
        },
    }
}

/// The unit of a datagram.
#[verifier::spinoff_prover]
proof fn lemma_state_unit_datagram(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, x: Else)
    requires
        u is Datagram,
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.hist.is_prefix_of(new.hist),
        old.slots.contains_key(c),
        state_told(old.hist, old.last_now, x, old.slots[c].q.h3s.conn),
    ensures
        new.slots.contains_key(c),
        state_told(new.hist, new.last_now, Else { held: x.held || holds_back(old, u, c), timed: x.timed || times_out(old, u, new, c), till: x.till, mute: x.mute, drains: x.drains, tok: x.tok || tok_unit(old, u, new, c) }, new.slots[c].q.h3s.conn),
{
    match u {
        Unit::Datagram { d, from, now, rnd } => {
            assert(dispatch_ok(old, d, from, now, rnd, new) && now == old.last_now && new.last_now == old.last_now);
            lemma_state_datagram(old, d, from, now, rnd, new, c, x);
            lemma_state_later(new.hist, now, Else { tok: x.tok || tok_unit(old, u, new, c), ..x }, new.hist, new.last_now, Else {
                held: x.held || holds_back(old, u, c),
                timed: x.timed || times_out(old, u, new, c),
                till: x.till,
                mute: x.mute,
                drains: x.drains,
                tok: x.tok || tok_unit(old, u, new, c),
            }, new.slots[c].q.h3s.conn);
        },
        _ => {},
    }
}

/// The unit of a timer.
#[verifier::spinoff_prover]
proof fn lemma_state_timer(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, x: Else, y: Else)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        u is Timer,
        old.hist.is_prefix_of(new.hist),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        state_told(old.hist, old.last_now, x, old.slots[c].q.h3s.conn),
        state_told(new.hist, old.last_now, y, old.slots[c].q.h3s.conn),
        y == (Else { held: x.held, timed: x.timed || times_out(old, u, new, c), till: x.till, mute: x.mute, drains: x.drains, tok: x.tok }),
    ensures
        state_told(new.hist, new.last_now, y, new.slots[c].q.h3s.conn),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let (now, rnd) = (u->Timer_now, u->Timer_rnd);
    lemma_state_later(old.hist, old.last_now, x, new.hist, old.last_now, x, p.h3s.conn);
    let (e, ev) = choose|e: ConnId, ev: Seq<AppEvent>|
        old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger]
        timeout_step(old.slots[e].q, now, rnd.conn, new.slots[e].q, ev) && units_frame(old, new, Some(e));
    if e == c {
        lemma_over_timeout(p, now, rnd.conn, q, ev);
        lemma_qsg_paths(p, q, 0);
        lemma_held_same(p, q);
        assert(call_at(p, q, now));
        lemma_shut(p, q, now);
        lemma_state_call(new.hist, now, x, p.h3s.conn, q.h3s.conn, None, 0, true);
    }
}

/// A backlog step.
#[verifier::spinoff_prover]
proof fn lemma_state_pump(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, y: Else)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        u is Pump,
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        state_told(new.hist, old.last_now, y, old.slots[c].q.h3s.conn),
        stash_on_path(old.slots[c].q),
    ensures
        state_told(new.hist, new.last_now, y, new.slots[c].q.h3s.conn),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let (now, rnd) = (u->Pump_now, u->Pump_rnd);
    let (e, ev, prog) = choose|e: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
        old.slots.contains_key(e) && new.slots.contains_key(e) && #[trigger]
        pump_step(old.slots[e].q, now, rnd, new.slots[e].q, ev, prog) && units_frame(old, new, Some(e));
    if e == c {
        lemma_over_pump(p, now, rnd, q, ev, prog);
        lemma_qsg_paths(p, q, 0);
        lemma_held_same(p, q);
        assert(call_at(p, q, now));
        lemma_shut(p, q, now);
        lemma_state_call(new.hist, now, y, p.h3s.conn, q.h3s.conn, None, 0, false);
    }
}

/// A connection told of a reset behind another's ID.
#[verifier::spinoff_prover]
proof fn lemma_state_told_unit(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, x: Else)
    requires
        u is Told,
        unit_ok(old, u, new),
        unit_turn(old, u),
        old.hist.is_prefix_of(new.hist),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        state_told(old.hist, old.last_now, x, old.slots[c].q.h3s.conn),
    ensures
        state_told(new.hist, new.last_now, Else { tok: x.tok || tok_unit(old, u, new, c), ..x }, new.slots[c].q.h3s.conn),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    let z = Else { tok: x.tok || tok_unit(old, u, new, c), ..x };
    lemma_state_later(old.hist, old.last_now, x, new.hist, old.last_now, x, p.h3s.conn);
    if u->Told_c != c {
        assert(new.slots[c] == old.slots[c]);
        lemma_state_later(new.hist, old.last_now, x, new.hist, new.last_now, z, q.h3s.conn);
    }
    if let Unit::Told { c: e, d, from, now } = u {
        if e == c {
            let n = old.hist.len() as int - 1;
            assert(new.hist[n] == Ev::Recv { now, from, bytes: d });
            let t = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(p, t, now, q, ev);
            lemma_over_reset(p, t, now, q, ev);
            lemma_qsg_paths(p, q, 0);
            lemma_held_same(p, q);
            assert(call_at(p, q, now));
            lemma_shut(p, q, now);
            assert(ends_with(new.hist[n], t));
            lemma_state_call(new.hist, now, x, p.h3s.conn, q.h3s.conn, Some(t), n, false);
            assert(tok_taken(Some(t), q.h3s.conn) ==> tok_unit(old, u, new, c)) by {
                reveal(tok_unit);
            }
            lemma_state_later(new.hist, now, Else { tok: x.tok || tok_taken(Some(t), q.h3s.conn), ..x }, new.hist, new.last_now, z, q.h3s.conn);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_state_other(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, x: Else, y: Else)
    requires
        unit_ok(old, u, new),
        unit_turn(old, u),
        !(u is Observe),
        !(u is Datagram),
        !(u is Told),
        old.hist.is_prefix_of(new.hist),
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        state_told(old.hist, old.last_now, x, old.slots[c].q.h3s.conn),
        state_told(old.hist, old.last_now, y, old.slots[c].q.h3s.conn),
        y == (Else { held: x.held, timed: x.timed || times_out(old, u, new, c), till: x.till, mute: x.mute, drains: x.drains, tok: x.tok }),
        stash_on_path(old.slots[c].q),
    ensures
        state_told(new.hist, new.last_now, y, new.slots[c].q.h3s.conn),
{
    let (p, q) = (old.slots[c].q, new.slots[c].q);
    lemma_state_later(old.hist, old.last_now, y, new.hist, old.last_now, y, p.h3s.conn);
    match u {
        Unit::Timer { now, rnd } => {
            lemma_state_timer(old, u, new, c, x, y);
        },
        Unit::Pump { now, rnd } => {
            lemma_state_pump(old, u, new, c, y);
        },
        Unit::Transmit { slot, now } => {
            if slot == c {
                let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger]
                    sends_chain(old, slot, now, new, chain, paths);
                lemma_state_chain(new.hist, y, old, c, now, new, chain, paths, chain.len() - 1);
            }
        },
        Unit::Slot { c: e } => {
            if e == c {
                lemma_state_still(new.hist, old.last_now, y, p, q);
            }
        },
        Unit::Part { c: e, end, now } => {
            if e == c {
                assert(part_step(p, end, now, q));
                lemma_state_still(new.hist, now, y, p, q);
            }
        },
        _ => {},
    }
}

// =====================================================================================================================
// The run
// =====================================================================================================================

/// Slot `c` is there from view `i` to view `k`.
pub open spec fn stays(run: Seq<SpecServer>, c: ConnId, i: int, k: int) -> bool {
    forall|m: int| i <= m <= k ==> (#[trigger] run[m]).slots.contains_key(c)
}

/// Since slot `c` was given to the connection it has at view `k`, a clock read found its close held back.
pub open spec fn held_since(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    exists|i: int| 0 <= i < k && stays(run, c, i, k) && #[trigger] holds_back(run[i], units[i], c)
}

/// Or a timer ran out that closes it by itself.
pub open spec fn timed_since(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    exists|i: int| 0 <= i < k && stays(run, c, i, k) && #[trigger] times_out(run[i], units[i], run[i + 1], c)
}

/// Or a datagram it took up ended in a token it had been given.
#[verifier::opaque]
pub open spec fn tok_since(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    exists|i: int| 0 <= i < k && stays(run, c, i, k) && #[trigger] tok_unit(run[i], units[i], run[i + 1], c)
}

pub open spec fn since(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> Else {
    Else { held: held_since(run, units, k, c), timed: timed_since(run, units, k, c), till: None, mute: None, drains: false, tok: tok_since(run, units, k, c) }
}

/// At view `k` slot `c`'s connection has the reasons for its state.
pub open spec fn over_ok(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId) -> bool {
    run[k].slots.contains_key(c) ==> state_told(run[k].hist, run[k].last_now, since(run, units, k, c), run[k].slots[c].q.h3s.conn)
}

/// One more view keeps what was found.
pub proof fn lemma_since_next(run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        0 <= k < units.len(),
        run[k].slots.contains_key(c),
        run[k + 1].slots.contains_key(c),
    ensures
        held_since(run, units, k, c) || holds_back(run[k], units[k], c) ==> held_since(run, units, k + 1, c),
        timed_since(run, units, k, c) || times_out(run[k], units[k], run[k + 1], c) ==> timed_since(run, units, k + 1, c),
        tok_since(run, units, k, c) || tok_unit(run[k], units[k], run[k + 1], c) ==> tok_since(run, units, k + 1, c),
{
    reveal(tok_since);
    if tok_since(run, units, k, c) {
        let i = choose|i: int| 0 <= i < k && stays(run, c, i, k) && #[trigger] tok_unit(run[i], units[i], run[i + 1], c);
        assert(stays(run, c, i, k + 1));
    }
    if held_since(run, units, k, c) {
        let i = choose|i: int| 0 <= i < k && stays(run, c, i, k) && #[trigger] holds_back(run[i], units[i], c);
        assert(stays(run, c, i, k + 1));
    }
    if timed_since(run, units, k, c) {
        let i = choose|i: int| 0 <= i < k && stays(run, c, i, k) && #[trigger] times_out(run[i], units[i], run[i + 1], c);
        assert(stays(run, c, i, k + 1));
    }
    assert(stays(run, c, k, k + 1));
}

/// A datagram kept for its keys came on a path of the connection's (`slot_on_paths`).
pub proof fn lemma_stash(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        0 <= i < run.len(),
        run[i].slots.contains_key(c),
    ensures
        stash_on_path(run[i].slots[c].q),
{
    crate::slot_paths::lemma_slots_on_paths(h, cfg, run, units, i);
    reveal(crate::slot_paths::slots_on_paths);
}

/// Of a slot that was there, over one unit.
#[verifier::spinoff_prover]
proof fn lemma_over_next(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        0 <= i < units.len(),
        unit_ok(run[i], units[i], run[i + 1]) && unit_turn(run[i], units[i]),
        run[i].hist.is_prefix_of(run[i + 1].hist),
        run[i].slots.contains_key(c) && run[i + 1].slots.contains_key(c),
        over_ok(run, units, i, c),
        stash_on_path(run[i].slots[c].q),
    ensures
        over_ok(run, units, i + 1, c),
{
    let (old, u, new) = (run[i], units[i], run[i + 1]);
    let (y, x) = (since(run, units, i, c), since(run, units, i + 1, c));
    lemma_state_unit(old, u, new, c, y);
    lemma_since_next(run, units, i, c);
    lemma_state_later(new.hist, new.last_now, Else { held: y.held || holds_back(old, u, c), timed: y.timed || times_out(old, u, new, c), till: None, mute: None, drains: false,
        tok: y.tok || tok_unit(old, u, new, c) },
        new.hist, new.last_now, x, new.slots[c].q.h3s.conn);
}

/// What a run says of its unit `i`.
#[verifier::spinoff_prover]
pub proof fn lemma_unit_of(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        unit_ok(run[i], units[i], run[i + 1]),
        unit_turn(run[i], units[i]),
        run[i].hist.is_prefix_of(run[i + 1].hist),
{
    hide(unit_ok);
    hide(unit_turn);
    assert(run[i + 1].hist.take(run[i].hist.len() as int) == run[i].hist && run[i].hist.len() <= run[i + 1].hist.len());
}

/// Of a slot that the unit made.
#[verifier::spinoff_prover]
proof fn lemma_over_born(run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        0 <= i < units.len(),
        unit_ok(run[i], units[i], run[i + 1]) && unit_turn(run[i], units[i]),
        !run[i].slots.contains_key(c),
    ensures
        over_ok(run, units, i + 1, c),
{
    if run[i + 1].slots.contains_key(c) {
        assert(run[i + 1].last_now == run[i].last_now);
        lemma_state_born(run[i], units[i], run[i + 1], c, since(run, units, i + 1, c));
    }
}

/// Over one unit of the run.
#[verifier::spinoff_prover]
proof fn lemma_over_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
        over_ok(run, units, i, c),
    ensures
        over_ok(run, units, i + 1, c),
{
    hide(unit_ok);
    hide(unit_turn);
    hide(over_ok);
    assert(run.len() == units.len() + 1) by {
        reveal(run_ok);
    }
    lemma_unit_of(h, cfg, run, units, i);
    if !run[i].slots.contains_key(c) {
        lemma_over_born(run, units, i, c);
    } else if run[i + 1].slots.contains_key(c) {
        lemma_stash(h, cfg, run, units, i, c);
        lemma_over_next(run, units, i, c);
    } else {
        assert(over_ok(run, units, i + 1, c)) by {
            reveal(over_ok);
        }
    }
}

/// At every view.
#[verifier::spinoff_prover]
pub proof fn lemma_over(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < run.len(),
    ensures
        over_ok(run, units, k, c),
    decreases k,
{
    hide(run_ok);
    hide(over_ok);
    if k == 0 {
        reveal(over_ok);
        assert(run[0].slots =~= Map::empty()) by {
            reveal(run_ok);
        }
    } else {
        assert(run.len() == units.len() + 1) by {
            reveal(run_ok);
        }
        lemma_over(h, cfg, run, units, k - 1, c);
        lemma_over_step(h, cfg, run, units, k - 1, c);
    }
}

// ---- What the statement refuses.

/// A connection that was forgotten for no reason.
pub proof fn lemma_over_untold_rejects(h: Seq<Ev>, now: u64, c: SpecConn)
    requires
        c.v_phase_spec() is Closed,
        c.v_out_log().len() == 0,
        c.out_log.len() == 0,
        c.rx_log.len() == 0,
        h.len() == 0,
        now < u64::MAX,
    ensures
        !state_told(h, now, Else { held: false, timed: false, till: None, mute: None, drains: false, tok: false }, c),
{
    reveal(state_told);
}

} // verus!

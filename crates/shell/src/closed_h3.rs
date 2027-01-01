//! D1 for HTTP/3's reasons, over the server's own lives: the CONNECTION_CLOSE that a life sends for HTTP/3 carries the code of an error
//! in what its `Read` acts say HTTP/3 had read by then, in the packets its `Opened` acts took in (`h3_ends`), or HTTP/3 could not start,
//! or the server stopped. The unit that closed a connection says so of it (quictls `closing_read`), with the reads that `exact::said_acts`
//! gives the life in that unit; after it the life takes in nothing and reads nothing (`lemma_slot_ended`), so it is still so when the
//! close goes out.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::came::{all_came, came, lemma_tick_last};
use crate::closed_why::is_closing;
use crate::credit::sends_from;
use crate::exact::*;
use crate::h3_run::*;
use crate::h3_run::{acts_before, bare};
use crate::h3_told::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::shut::*;
use crate::theorem::*;
use crate::why_run::*;
use crate::wrote::*;
use h3::api_spec::h3_refused::{rfc_h3_close, rfc_opened, rfc_seen};
use h3::conn::spec_control::{ctrl_preamble, goaway_frames};
use h3::frame::{spec_varint, VARINT_MAX};
use h3::codes::{H3_GENERAL_PROTOCOL_ERROR, H3_NO_ERROR};
use h3::uni::{kind_of_bytes, UniKind};
use quic::api_spec::conn_vocab::unfold::lemma_unfold_v_out_log;
use quic::api_spec::h3s_closes::{heard_opened, heard_seen};
use quic::reassembly::{rfc_contiguous, rfc_prefix, rfc_received};
use quic::streams::chunks_in;
use quictls::glue::TlsCall;
use h3::frame::rfc_varint_decode;
use quictls::qsg::sends::lemma_sent_accept;
use quic::api_spec::conn_api::route_spec;
use quic::api_spec::p9c::close_frame_spec;
use quic::api_spec::p10a::tp_for;
use quic::codes::APPLICATION_ERROR;
use quic::datagram::{PathId, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::h3s_cut::*;
use quic::h3s_event::AppEvent;
use quic::h3s_rxall::{h3s_read, lemma_highest_read};
use quic::payload::PacketKind;
use quic::route::{ConnId, SpecRoute};
use quictls::api::{qs_end_step, qs_reset_step, qs_told};
use quictls::api_spec::qs_credit::log_done;
use quictls::api_spec::qs_step::*;
use quictls::api_spec::qs_taken::*;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::closing::lemma_close_kept;
use quictls::closing_read::*;
use quictls::closing_why::{lemma_end_why, lemma_no_close, no_close};
use quictls::why_known::{one_call, why_told};

verus! {

// =====================================================================================================================
// The reason, over the acts
// =====================================================================================================================

/// How far the acts `a` say HTTP/3 has read.
pub open spec fn read_by(a: Seq<Act>) -> ReadTo {
    |id: u64| h3_read(a, id)
}

/// The acts `a` of the life of connection `q` give a reason for an application close with `c`: what they say HTTP/3 has read
/// in the frames taken in ends the connection with it, and our control stream was open; or the server stopped, and had said so (`bye`).
pub open spec fn app_so(h: Seq<Ev>, q: SpecQuicServer, a: Seq<Act>, c: u64) -> bool {
    h3_ended(none_read(), got_frames(q.log, 0), read_by(a), c) && (q.h3s.emitted)(3).len() > 0 || c == H3_NO_ERROR && stop_ticked(h, a) && bye(q, a)
}

/// If its handshake was complete, `q` wrote a GOAWAY on our control stream, or its acts `a` read of the last request there can be.
pub open spec fn bye(q: SpecQuicServer, a: Seq<Act>) -> bool {
    log_done(q.tls.cfg, q.tls.tp, q.log) ==> (q.h3s.emitted)(3).len() > ctrl_preamble().len() || last_used(a)
}

/// `q` has the log, the configuration and what our control stream held of `p`, and maybe more on that.
pub open spec fn says_still(p: SpecQuicServer, q: SpecQuicServer) -> bool {
    &&& q.log == p.log && q.tls.cfg == p.tls.cfg && q.tls.tp == p.tls.tp
    &&& (p.h3s.emitted)(3).len() <= (q.h3s.emitted)(3).len()
}

/// The acts `a` of `q`'s life give a reason for an application close with `c` (`app_so`), or the client allows HTTP/3 too few streams.
pub open spec fn app_why(h: Seq<Ev>, q: SpecQuicServer, a: Seq<Act>, c: u64) -> bool {
    app_so(h, q, a, c) || c == H3_GENERAL_PROTOCOL_ERROR && too_few_uni(q)
}

/// A clock read of the life came after the request to stop.
pub open spec fn stop_ticked(h: Seq<Ev>, a: Seq<Act>) -> bool {
    exists|i: int| 0 <= i < a.len() && (#[trigger] a[i] matches Act::Tick { at } && 0 <= at <= h.len() && stopped(h, at))
}

/// It stays so as the history and the life go on, and of a part of the life that has all its clock reads.
pub proof fn lemma_stop_kept(h: Seq<Ev>, h2: Seq<Ev>, a: Seq<Act>, b: Seq<Act>)
    requires
        stop_ticked(h, a),
        h.is_prefix_of(h2),
        forall|i: int| 0 <= i < a.len() && #[trigger] a[i] is Tick ==> i < b.len() && b[i] == a[i],
    ensures
        stop_ticked(h2, b),
{
    let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i] matches Act::Tick { at } && 0 <= at <= h.len() && stopped(h, at));
    let at = a[i]->Tick_at;
    let k = choose|k: int| 0 <= k < at && k < h.len() && #[trigger] h[k] is Stop;
    assert(h2.take(h.len() as int)[k] == h2[k]);
    assert(h =~= h2.take(h.len() as int));
    assert(h2[k] is Stop);
    assert(b[i] == a[i]);
}

/// The last clock read is no earlier than any, so it came after the request too.
pub proof fn lemma_stop_last(h: Seq<Ev>, a: Seq<Act>)
    requires
        stop_ticked(h, a),
        ticks_rise(a),
    ensures
        last_tick(a) matches Some(t) && stopped(h, t),
{
    let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i] matches Act::Tick { at } && 0 <= at <= h.len() && stopped(h, at));
    lemma_tick_last(a);
    let t = last_tick(a)->0;
    let k = choose|k: int| 0 <= k < a.len() && #[trigger] a[k] == (Act::Tick { at: t }) && forall|m: int| k < m < a.len() ==> !(#[trigger] a[m] is Tick);
    assert(i <= k);
    assert(a[i]->Tick_at <= t);
}

/// The clock reads of a life are in order (`life_timed`).
pub open spec fn ticks_rise(a: Seq<Act>) -> bool {
    forall|i: int, j: int| 0 <= i < j < a.len() ==> ((#[trigger] a[i]) matches Act::Tick { at } ==> ((#[trigger] a[j]) matches Act::Tick { at: b } ==> at < b))
}

/// A life began with a datagram.
proof fn lemma_born_recv(s: SpecServer, w: World, j: int)
    requires
        world_ok(s, w),
        heard_ok(s, w),
        0 <= j < w.ls.len(),
    ensures
        s.hist[born(w.ls[j])] is Recv,
{
    crate::heard_step::lemma_lives_heard(s, w);
    let l = w.ls[j];
    assert(ticks_ok(s.hist, l) && all_came(s.hist, s.cfg, l));
    reveal(all_came);
    assert(came(s.hist, s.cfg, l, l.acts.take(0), l.acts[0]));
}

/// A stopping server's step on the connection of `w`'s life `j`: that life has ticked at the turn's clock.
pub proof fn lemma_part_ticked(s: SpecServer, w: World, j: int)
    requires
        world_ok(s, w),
        heard_ok(s, w),
        0 <= j < w.ls.len(),
        !over(w.ls[j]),
        stop_read(s.hist),
    ensures
        stop_ticked(s.hist, w.ls[j].acts),
{
    let (h, l) = (s.hist, w.ls[j]);
    let n = h.len() - 2;
    assert(ticks_ok(h, l));
    lemma_born_recv(s, w, j);
    assert(born(l) < n);
    assert(ticked(l, n));
    let i = choose|i: int| 0 <= i < l.acts.len() && #[trigger] l.acts[i] == (Act::Tick { at: n });
    let k = choose|k: int| 0 <= k < n && #[trigger] h[k] is Stop;
    assert(stopped(h, n));
    assert(l.acts[i] matches Act::Tick { at } && 0 <= at <= h.len() && stopped(h, at));
}

pub open spec fn none_read() -> ReadTo {
    |id: u64| (0nat, false)
}

/// `q` is closing, or has sent a CONNECTION_CLOSE.
pub open spec fn has_shut(q: SpecQuicServer) -> bool {
    is_closing(q) || exists|i: int| 0 <= i < sent_log(q).len() && has_close(#[trigger] sent_log(q)[i])
}

/// The close of `q` is an application error's.
pub open spec fn app_shut(q: SpecQuicServer) -> bool {
    has_shut(q) && (q.h3s.conn.v_close_spec() matches Some((app, _, _)) && app)
}

/// The code of the close of `q`.
pub open spec fn shut_code(q: SpecQuicServer) -> u64 {
    match q.h3s.conn.v_close_spec() {
        Some((_, c, _)) => c,
        None => 0,
    }
}

/// If `q` has closed with an application error, the acts `a` give the reason.
#[verifier::opaque]
pub open spec fn ended_so(h: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer) -> bool {
    app_shut(q) ==> app_why(h, q, a, shut_code(q))
}

/// Only the client's streams are read, so what is read of the others does not count.
proof fn lemma_ends_even(fs: Seq<SpecFrame>, r: ReadTo, r2: ReadTo, c: u64)
    requires
        ends_with(fs, r, c),
        forall|x: u64| x % 2 == 0 ==> #[trigger] r2(x) == r(x),
    ensures
        ends_with(fs, r2, c),
{
    if exists|x: u64| #[trigger] bytes_end(fs, r, x, c) {
        let x = choose|x: u64| #[trigger] bytes_end(fs, r, x, c);
        lemma_bytes_even(fs, r, r2, x, c);
    } else if c == h3::codes::H3_CLOSED_CRITICAL_STREAM && exists|x: u64| #[trigger] reset_ends(fs, r, x) {
        let x = choose|x: u64| #[trigger] reset_ends(fs, r, x);
        assert(read_of(fs, r2)(x) == read_of(fs, r)(x)) by { assert(r2(x) == r(x)) }
        assert(reset_ends(fs, r2, x));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_bytes_even(fs: Seq<SpecFrame>, r: ReadTo, r2: ReadTo, x: u64, c: u64)
    requires
        bytes_end(fs, r, x, c),
        forall|x: u64| x % 2 == 0 ==> #[trigger] r2(x) == r(x),
    ensures
        bytes_end(fs, r2, x, c),
{
    let (hd, hd2) = (read_of(fs, r), read_of(fs, r2));
    assert(r2(x) == r(x));
    assert(hd2(x) == hd(x));
    assert forall|y: u64| y % 2 == 0 implies #[trigger] hd2(y) == hd(y) by {
        assert(r2(y) == r(y));
    }
    lemma_seen_even(hd, hd2, x);
}

pub proof fn lemma_seen_even(hd: spec_fn(u64) -> Seq<u8>, hd2: spec_fn(u64) -> Seq<u8>, x: u64)
    requires
        forall|y: u64| y % 2 == 0 ==> #[trigger] hd2(y) == hd(y),
    ensures
        heard_seen(hd2, x) == heard_seen(hd, x),
{
    lemma_opened_even(hd, hd2, x, UniKind::Control);
    lemma_opened_even(hd, hd2, x, UniKind::QpackEncoder);
    lemma_opened_even(hd, hd2, x, UniKind::QpackDecoder);
}

proof fn lemma_opened_even(hd: spec_fn(u64) -> Seq<u8>, hd2: spec_fn(u64) -> Seq<u8>, x: u64, k: UniKind)
    requires
        forall|y: u64| y % 2 == 0 ==> #[trigger] hd2(y) == hd(y),
    ensures
        heard_opened(hd2, x, k) == heard_opened(hd, x, k),
{
    if heard_opened(hd, x, k) {
        let y = choose|y: u64| y != x && y % 4 == 2 && kind_of_bytes(#[trigger] hd(y)) == k;
        assert(hd2(y) == hd(y));
    }
    if heard_opened(hd2, x, k) {
        let y = choose|y: u64| y != x && y % 4 == 2 && kind_of_bytes(#[trigger] hd2(y)) == k;
        assert(hd2(y) == hd(y));
    }
}

/// The last request stream was read, by any acts that read as far.
proof fn lemma_used_same(a: Seq<Act>, b: Seq<Act>)
    requires
        last_used(a),
        forall|x: u64| #[trigger] h3_read(b, x) == h3_read(a, x),
    ensures
        last_used(b),
{
    let id = choose|id: u64| id % 4 == 0 && id + 4 > VARINT_MAX && #[trigger] h3_read(a, id) != (0nat, false);
    assert(h3_read(b, id) == h3_read(a, id));
}

/// A reason stays while what was taken in and read does.
pub proof fn lemma_so_kept(h: Seq<Ev>, h2: Seq<Ev>, p: SpecQuicServer, q: SpecQuicServer, a: Seq<Act>, b: Seq<Act>, c: u64)
    requires
        app_so(h, p, a, c),
        says_still(p, q),
        stop_ticked(h, a) ==> stop_ticked(h2, b),
        forall|x: u64| #[trigger] h3_read(b, x) == h3_read(a, x),
    ensures
        app_so(h2, q, b, c),
{
    if last_used(a) {
        lemma_used_same(a, b);
    }
    let fs = got_frames(p.log, 0);
    if h3_ended(none_read(), fs, read_by(a), c) {
        assert forall|x: u64| #[trigger] read_upto(none_read()(x), fs, read_by(b), x) by {
            assert(h3_read(b, x) == h3_read(a, x));
            assert(read_upto(none_read()(x), fs, read_by(a), x));
        }
        assert forall|x: u64| x % 2 == 0 implies #[trigger] read_by(b)(x) == read_by(a)(x) by {
            assert(h3_read(b, x) == h3_read(a, x));
        }
        lemma_ends_even(fs, read_by(a), read_by(b), c);
    }
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// Why the unit `u` from `p` left `q` closing with the application error `c`: `closing_read`'s reasons, or the server stopped.
pub open spec fn unit_app(u: Unit, p: Option<SpecQuicServer>, q: SpecQuicServer, c: u64) -> bool {
    closed_for(p, q, c) || c == H3_NO_ERROR && u is Part && (p matches Some(o) && parted_with(o, q))
}

/// `q`, which a stopping server made of `p`, wrote a GOAWAY if its handshake was complete, or HTTP/3 of `p` had read of the last request
/// there can be.
pub open spec fn parted_with(p: SpecQuicServer, q: SpecQuicServer) -> bool {
    log_done(q.tls.cfg, q.tls.tp, q.log) ==> (q.h3s.emitted)(3).len() > ctrl_preamble().len() || exists|x: u64|
        x % 4 == 0 && x + 4 > VARINT_MAX && #[trigger] h3s_read(p.h3s, x) != (0nat, false)
}

/// Our control stream holds what h3 says it wrote there, and once HTTP/3 started that is something.
#[verifier::opaque]
pub open spec fn owned(q: SpecQuicServer) -> bool {
    quic::api_spec::h3s_ensures::h3s_own_ok(q.h3s)
}

/// A GOAWAY makes our control stream longer than its preamble.
proof fn lemma_goaway_longer(q: SpecQuicServer)
    requires
        owned(q),
        held(q),
        q.h3s.started,
        q.h3s.h3.v_goaways().len() > 0,
    ensures
        (q.h3s.emitted)(3).len() > ctrl_preamble().len(),
{
    reveal(owned);
    reveal(held);
    reveal(quic::api_spec::h3s_ensures::h3s_own_at);
    reveal(h3::api::h3_ctrl_ok);
    let g = q.h3s.h3.v_goaways();
    assert(goaway_frames(g).len() > 0) by { reveal(spec_varint) }
}

/// A stopping server ends an open connection after it said so.
proof fn lemma_parted_with(p: SpecQuicServer, q: SpecQuicServer, now: u64)
    requires
        part_step(p, true, now, q) || !p.h3s.started,
        qs_end_step(p, q, now),
        conn_open(p),
        held(p),
        owned(p),
    ensures
        parted_with(p, q),
{
    if log_done(q.tls.cfg, q.tls.tp, q.log) {
        assert(p.h3s.started);
        assert(qs_told(p));
        assert(!p.h3s.h3.v_closed()) by { reveal(held) }
        if p.h3s.h3.v_goaways().len() > 0 {
            lemma_goaway_longer(p);
            assert(q.h3s.emitted == p.h3s.emitted);
        } else {
            let x = p.h3s.h3.v_highest_accepted()->0;
            reveal(held);
            // it wrote on our control stream, so the connection has streams
            assert(p.h3s.conn.streams.streams is Some) by {
                reveal(quic::h3_server_api::h3s_bytes_ok);
                assert(quic::h3_server_api::h3s_bytes_on(p.h3s, 3));
                reveal(owned);
                reveal(quic::api_spec::h3s_ensures::h3s_own_at);
            }
            assert(x % 4 == 0) by { reveal(h3::api::h3_ctrl_ok) }
            lemma_highest_read(p.h3s, x);
            assert(x + 4 > VARINT_MAX && h3s_read(p.h3s, x) != (0nat, false));
        }
    }
}

/// A datagram.
#[verifier::spinoff_prover]
proof fn lemma_dgram_app(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: quictls::api_spec::qs_view::SpecRand, new: SpecServer, c: ConnId)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        new.slots.contains_key(c),
        old.slots.contains_key(c) ==> conn_open(old.slots[c].q) && new.slots[c].q != old.slots[c].q && streams_took_log(
            old.slots[c].q.h3s.conn, old.slots[c].q.log) && held(old.slots[c].q),
    ensures
        app_closed(conn_in(old, c), new.slots[c].q),
{
    reveal(held);
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    match shell_route(old, d, from) {
        SpecRoute::Existing(r) => {
            assert(old.slots.contains_key(r) && delivered(old, r, d, from, now, rnd, new));
            let (path, ev) = choose|path: PathId, ev: Seq<AppEvent>|
                path_of(old.slots[r], from, path, new.slots[r]) && #[trigger]
                receive_step(old.slots[r].q, d, path, now, rnd, new.slots[r].q, ev);
            assert(r == c);
            lemma_receive_closed(a, d, path, now, rnd, b, ev);
        },
        SpecRoute::NewInitial => {
            assert(accepted(old, d, from, now, rnd, new));
            let (k, tp, ev) = choose|k: ConnId, tp: quic::tp::TransportParams, ev: Seq<AppEvent>|
                new.slots.contains_key(k) && !old.slots.contains_key(k) && tp_for(tp, old.cfg.params, token_od(old, d, from, now))
                    && #[trigger] accepted_ok(d, 0, now, rand_keyed(rnd, old.cfg.reset_key), tp, Some(new.slots[k].q), ev) && units_frame(old, new, Some(k));
            assert(c == k);
            lemma_accept_closed(d, 0, now, rand_keyed(rnd, old.cfg.reset_key), tp, b, ev);
        },
        SpecRoute::Reset(r) => {
            assert(r == c);
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(a, tail, now, b, ev);
            lemma_reset_closed(a, tail, now, b, ev);
        },
        _ => {},
    }
}

/// Any unit but a transmit, on a connection that it made, or that was open.
#[verifier::spinoff_prover]
proof fn lemma_unit_app(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, x: u64)
    requires
        unit_ok(old, u, new),
        !(u is Transmit),
        new.slots.contains_key(c),
        old.slots.contains_key(c) ==> conn_open(old.slots[c].q) && streams_took_log(old.slots[c].q.h3s.conn, old.slots[c].q.log) && held(
            old.slots[c].q),
        is_closing(new.slots[c].q),
        new.slots[c].q.h3s.conn.v_close_spec() matches Some((app, y, _)) && app && x == y,
        old.slots.contains_key(c) ==> owned(old.slots[c].q),
    ensures
        unit_app(u, conn_in(old, c), new.slots[c].q, x),
{
    let (a, b) = (old.slots[c].q, new.slots[c].q);
    reveal(app_closed);
    lemma_no_close(a, b);
    match u {
        Unit::Datagram { d, from, now, rnd } => lemma_dgram_app(old, d, from, now, rnd, new, c),
        Unit::Told { c: e, d, from, now } => {
            assert(c == e);
            reveal(held);
            let tail = d.subrange(d.len() - 16, d.len() as int);
            let ev = choose|ev: Seq<AppEvent>| #[trigger] qs_reset_step(a, tail, now, b, ev);
            lemma_reset_closed(a, tail, now, b, ev);
        },
        Unit::Timer { now, rnd } => {
            let (k, ev) = choose|k: ConnId, ev: Seq<AppEvent>|
                old.slots.contains_key(k) && new.slots.contains_key(k) && #[trigger]
                timeout_step(old.slots[k].q, now, rnd.conn, new.slots[k].q, ev) && units_frame(old, new, Some(k));
            assert(k == c);
            reveal(held);
            lemma_timeout_closed(a, now, rnd.conn, b, ev);
        },
        Unit::Pump { now, rnd } => {
            let (k, ev, prog) = choose|k: ConnId, ev: Seq<AppEvent>, prog: (nat, nat, nat)|
                old.slots.contains_key(k) && new.slots.contains_key(k) && #[trigger]
                pump_step(old.slots[k].q, now, rnd, new.slots[k].q, ev, prog) && units_frame(old, new, Some(k));
            assert(k == c);
            reveal(held);
            lemma_backlog_closed(a, now, rnd, b, ev, prog);
        },
        Unit::Part { c: p, end, now } => {
            assert(c == p);
            assert(part_step(a, end, now, b));
            if !end && a.h3s.started && exists|ev: Seq<AppEvent>| #[trigger] quictls::api::qs_goaway_step(a, b, ev) {
                assert(no_close(a, b));
            } else {
                lemma_end_why(a, b, now);
                lemma_parted_with(a, b, now);
            }
        },
        _ => {},
    }
}

/// Acts that read on from where HTTP/3 of `p` was read of the last request if it had.
#[verifier::spinoff_prover]
proof fn lemma_parted_bye(a: Seq<Act>, b: Seq<Act>, p: SpecQuicServer, q: SpecQuicServer, at: Option<(int, Seq<u8>)>)
    requires
        parted_with(p, q),
        a == b + said_acts(Some(p), q, b, at),
        forall|x: u64| x % 2 == 0 ==> #[trigger] h3_read(b, x) == h3s_read(p.h3s, x),
        !(q.h3s.conn.v_phase_spec() is Open),
    ensures
        bye(q, a),
{
    if exists|x: u64| x % 4 == 0 && x + 4 > VARINT_MAX && #[trigger] h3s_read(p.h3s, x) != (0nat, false) {
        let x = choose|x: u64| x % 4 == 0 && x + 4 > VARINT_MAX && #[trigger] h3s_read(p.h3s, x) != (0nat, false);
        assert(h3_read(b, x) == h3s_read(p.h3s, x));
        if exists|r: ReadTo| #[trigger] read_ended(Some(p), q, r) {
            let r = read_last(Some(p), q);
            assert(read_ended(Some(p), q, r));
            assert(read_upto(read_before(Some(p))(x), got_frames(q.log, 0), r, x));
            lemma_reads_to(r, b, all_ids(), x);
        } else if at is Some && reset_now(Some(p), q, at->Some_0.1) {
            assert(a =~= b.push(Act::Reset { at: at->Some_0.0 }));
            assert(a.drop_last() =~= b);
        } else {
            assert(a =~= b);
        }
        assert(h3_read(a, x) != (0nat, false));
    }
}

/// The connection that made the close says so of the life, which did `b` and then read what it had not said yet.
proof fn lemma_app_now(h: Seq<Ev>, u: Unit, a: Seq<Act>, b: Seq<Act>, p: Option<SpecQuicServer>, q: SpecQuicServer, c: u64, at: Option<(int, Seq<u8>)>)
    requires
        unit_app(u, p, q, c),
        u is Part ==> stop_ticked(h, a),
        // what HTTP/3 of the connection had read, the life says
        p matches Some(o) ==> forall|x: u64| x % 2 == 0 ==> #[trigger] h3_read(b, x) == h3s_read(o.h3s, x),
        q.h3s.started ==> (q.h3s.emitted)(3).len() > 0,
        is_closing(q),
        p matches Some(o) ==> o.h3s.conn.v_phase_spec() is Open,
        q.h3s.conn.v_close_spec() matches Some((app, y, _)) && app && c == y,
        a == b + said_acts(p, q, b, at),
        forall|x: u64| x % 2 == 1 ==> #[trigger] h3_read(b, x) == (0nat, false),
    ensures
        app_why(h, q, a, c),
{
    let fs = got_frames(q.log, 0);
    if !closed_for(p, q, c) {
        lemma_parted_bye(a, b, p->0, q, at);
    } else if exists|r: ReadTo| #[trigger] h3_ended(read_before(p), fs, r, c) {
        let r0 = choose|r: ReadTo| #[trigger] h3_ended(read_before(p), fs, r, c);
        assert(read_ended(p, q, r0));
        let r = read_last(p, q);
        assert(read_ended(p, q, r));
        assert forall|x: u64| x % 2 == 0 implies #[trigger] read_by(a)(x) == r(x) by {
            lemma_reads_to(r, b, all_ids(), x);
        }
        assert forall|x: u64| #[trigger] read_upto(none_read()(x), fs, read_by(a), x) by {
            lemma_reads_to(r, b, all_ids(), x);
            if x % 2 == 0 {
                assert(read_upto(read_before(p)(x), fs, r, x));
            } else {
                assert(h3_read(b, x) == (0nat, false));
            }
        }
        lemma_ends_even(fs, r, read_by(a), c);
    }
}

/// A connection that had ended: its life took in nothing and read nothing in the unit.
#[verifier::spinoff_prover]
proof fn lemma_slot_ended(h: Seq<Ev>, h2: Seq<Ev>, a: Seq<Act>, m: Seq<Act>, b: Seq<Act>, p: SpecQuicServer, q: SpecQuicServer, at: Option<(int, Seq<u8>)>)
    requires
        ended_so(h, a, p),
        h.is_prefix_of(h2),
        !conn_open(p),
        p == q || one_call(p, q),
        (p.h3s.emitted)(3).len() <= (q.h3s.emitted)(3).len(),
        why_told(p),
        unsaid(a, b),
        m == b || m == b + said_acts(Some(p), q, b, at),
        app_shut(q) ==> app_shut(p),
    ensures
        ended_so(h2, m, q),
{
    reveal(ended_so);
    if p != q {
        lemma_ended_mute(p, q);
        lemma_close_kept(p, q);
    }
    if app_shut(q) {
        // HTTP/3 reads nothing more; at most the client's Stateless Reset is recorded (`exact::reset_now`)
        assert(m == b || at is Some && m =~= b.push(Act::Reset { at: at->Some_0.0 })) by {
            assert(!conn_open(q));
        }
        assert forall|x: u64| #[trigger] h3_read(m, x) == h3_read(a, x) by {
            lemma_unsaid_read(a, b, x);
            if m != b {
                assert(m.drop_last() =~= b);
            }
        }
        if stop_ticked(h, a) {
            lemma_stop_kept(h, h2, a, m);
        }
        if app_so(h, p, a, shut_code(q)) {
            lemma_so_kept(h, h2, p, q, a, m, shut_code(q));
        }
    }
}

/// What is known of the lives at a view: each connection that closed with an application error has its reason in its life.
#[verifier::opaque]
pub open spec fn apps_told(s: SpecServer, w: World) -> bool {
    forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> ended_so(s.hist, w.ls[w.who[c]].acts, s.slots[c].q)
}

/// The step of a run, as the lemmas here take it.
#[verifier::opaque]
pub open spec fn app_step(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World) -> bool {
    &&& stepped(old, u, new)
    &&& worlds_on(old, u, new, w, w2)
    &&& h3_told(old, w)
    &&& heard_ok(old, w)
    &&& all_led(old, w)
    &&& conns_on(old, u, new)
    &&& !(u is Transmit) ==> logs_same(old, new)
    &&& slots_moved(cert_names(old.cfg), old, new)
    &&& old.hist.is_prefix_of(new.hist)
    &&& u is Part ==> stop_read(old.hist)
    &&& slots_owned(old) && slots_owned(new)
}

#[verifier::opaque]
pub open spec fn slots_owned(s: SpecServer) -> bool {
    forall|c: ConnId| #[trigger] s.slots.contains_key(c) ==> owned(s.slots[c].q)
}

/// At each view of a run.
proof fn lemma_slots_owned(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i <= units.len(),
    ensures
        slots_owned(run[i]),
{
    assert(slots_answered(run[i])) by { reveal(answers_ok) }
    reveal(slots_owned);
    reveal(owned);
    reveal(conn_replied);
}

/// The life of the connection that a stopping server parts with.
proof fn lemma_part_was(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        app_step(old, u, new, w, w2),
        w2.who.contains_key(c),
        old.slots.contains_key(c),
        u is Part,
    ensures
        0 <= w2.who[c] < w.ls.len(),
        stop_ticked(old.hist, w.ls[w2.who[c]].acts),
{
    reveal(app_step);
    lemma_slot_was(old, u, new, w, w2, c);
    reveal(worlds_on);
    lemma_part_ticked(old, w, w.who[c]);
}

/// What `slots_owned` says of slot `c`.
proof fn lemma_own_at(old: SpecServer, new: SpecServer, c: ConnId)
    requires
        slots_owned(old),
        slots_owned(new),
        new.slots.contains_key(c),
    ensures
        old.slots.contains_key(c) ==> owned(old.slots[c].q),
        new.slots[c].q.h3s.started ==> (new.slots[c].q.h3s.emitted)(3).len() > 0,
{
    reveal(slots_owned);
    assert(owned(new.slots[c].q));
    reveal(owned);
    reveal(quic::api_spec::h3s_ensures::h3s_own_at);
}

/// The life of an open connection had read what its HTTP/3 had.
proof fn lemma_read_was(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, y: u64)
    requires
        app_step(old, u, new, w, w2),
        w2.who.contains_key(c),
        old.slots.contains_key(c) && conn_open(old.slots[c].q),
        y % 2 == 0,
    ensures
        h3_read(acts_before(w, w2.who[c]), y) == h3s_read(old.slots[c].q.h3s, y),
{
    reveal(app_step);
    lemma_slot_was(old, u, new, w, w2, c);
    reveal(h3_told);
    reveal(h3_at);
    assert(says_of(w.ls[w.who[c]].acts, old.slots[c].q, y));
}

/// A slot whose connection was open, or that the unit made, and that closed in the unit with an application error.
#[verifier::spinoff_prover]
proof fn lemma_app_fresh(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        app_step(old, u, new, w, w2),
        w2.who.contains_key(c),
        old.slots.contains_key(c) ==> conn_open(old.slots[c].q),
        app_shut(new.slots[c].q),
        old.slots.contains_key(c) ==> close_told(old.slots[c].q) && why_told(old.slots[c].q),
        !old.slots.contains_key(c) ==> sent_log(new.slots[c].q).len() == 0,
    ensures
        app_why(new.hist, new.slots[c].q, w2.ls[w2.who[c]].acts, shut_code(new.slots[c].q)),
{
    reveal(app_step);
    lemma_slot_before(old, u, new, w, w2, c);
    lemma_conns_at(old, u, new, c);
    let (j, q) = (w2.who[c], new.slots[c].q);
    let b = lemma_life_moved(old, u, new, w, w2, j);
    lemma_slot_after(old, u, new, w, w2, c, b);
    let p = conn_in(old, c);
    reveal(stepped);
    if old.slots.contains_key(c) {
        assert(streams_took_log(old.slots[c].q.h3s.conn, old.slots[c].q.log)) by {
            reveal(h3_told);
            lemma_logged_at(old, c);
        }
        if u is Transmit || u is Observe {
            lemma_quiet_app(old, u, new, c);
        }
        reveal(close_told);
        assert(sent_log(q) == sent_log(old.slots[c].q));
    }
    let x = shut_code(q);
    lemma_own_at(old, new, c);
    lemma_unit_app(old, u, new, c, x);
    if old.slots.contains_key(c) {
        assert forall|y: u64| y % 2 == 0 implies #[trigger] h3_read(b, y) == h3s_read(old.slots[c].q.h3s, y) by {
            lemma_unsaid_read(acts_before(w, j), b, y);
            lemma_read_was(old, u, new, w, w2, c, y);
        }
    }
    assert forall|y: u64| y % 2 == 1 implies #[trigger] h3_read(b, y) == (0nat, false) by {
        lemma_unsaid_read(acts_before(w, j), b, y);
        lemma_odd_unread(old, w, j, y);
    }
    if u is Part {
        assert(old.slots.contains_key(c));
        lemma_part_was(old, u, new, w, w2, c);
        assert(acts_before(w, j) == w.ls[j].acts);
        assert forall|i: int| 0 <= i < w.ls[j].acts.len() implies w2.ls[j].acts[i] == #[trigger] w.ls[j].acts[i] by {
            assert(b[i] == acts_before(w, j)[i]);
        }
        lemma_stop_kept(old.hist, new.hist, w.ls[j].acts, w2.ls[j].acts);
    }
    lemma_app_now(new.hist, u, w2.ls[j].acts, b, p, q, x, taken_up(old, u, new));
}

/// HTTP/3's bytes close with a code that says what broke: never that there is no error.
proof fn lemma_no_error_end(fs: Seq<SpecFrame>, r: ReadTo)
    ensures
        !ends_with(fs, r, H3_NO_ERROR),
{
    let hd = quic::h3s_cut::read_of(fs, r);
    assert forall|x: u64| !#[trigger] bytes_end(fs, r, x, H3_NO_ERROR) by {
        h3::api_spec::h3_codes::lemma_req_code(hd(x), h3::request::Phase::AwaitHeaders, Seq::empty(), r(x).1);
        h3::api_spec::h3_codes::lemma_uni_code(hd(x), r(x).1, heard_seen(hd, x));
        reveal(h3::request::rfc_request_stream);
    }
}

/// `lemma_shut_part` of one step.
#[verifier::spinoff_prover]
proof fn lemma_part_step(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        app_step(old, u, new, w, w2),
        w2.who.contains_key(c),
        new.slots.contains_key(c),
        old.slots.contains_key(c) ==> conn_open(old.slots[c].q),
        app_shut(new.slots[c].q),
        shut_code(new.slots[c].q) == H3_NO_ERROR,
    ensures
        u is Part,
        old.slots.contains_key(c),
{
    reveal(app_step);
    lemma_conns_at(old, u, new, c);
    let q = new.slots[c].q;
    reveal(stepped);
    if old.slots.contains_key(c) {
        assert(close_told(old.slots[c].q) && why_told(old.slots[c].q)) by {
            lemma_slot_was(old, u, new, w, w2, c);
        }
        assert(streams_took_log(old.slots[c].q.h3s.conn, old.slots[c].q.log)) by {
            lemma_slot_was(old, u, new, w, w2, c);
            reveal(h3_told);
            lemma_logged_at(old, c);
        }
        if u is Transmit || u is Observe {
            lemma_quiet_app(old, u, new, c);
        }
        reveal(close_told);
        assert(sent_log(q) == sent_log(old.slots[c].q));
    } else {
        assert(sent_log(q).len() == 0) by {
            lemma_new_unsent(old, u, new, c);
        }
    }
    lemma_own_at(old, new, c);
    lemma_unit_app(old, u, new, c, H3_NO_ERROR);
    if closed_for(conn_in(old, c), q, H3_NO_ERROR) {
        let p = conn_in(old, c);
        assert forall|r: ReadTo| !#[trigger] h3_ended(read_before(p), got_frames(q.log, 0), r, H3_NO_ERROR) by {
            lemma_no_error_end(got_frames(q.log, 0), r);
        }
    }
}

/// A connection that a unit closed with H3_NO_ERROR was parted with by a stopping server: the unit was its `Part`.
#[verifier::spinoff_prover]
pub proof fn lemma_shut_part(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        run[m + 1].slots.contains_key(c),
        run[m].slots.contains_key(c) ==> conn_open(run[m].slots[c].q),
        shows_app(run, c, m + 1, H3_NO_ERROR),
    ensures
        units[m] is Part,
        run[m].slots.contains_key(c),
{
    hide(server_ok_run);
    hide(unit_ok);
    hide(led_of);
    hide(app_shut);
    hide(shut_code);
    hide(conn_open);
    reveal(shows_app);
    lemma_who_next(h, cfg, run, units, m, c);
    lemma_app_step(h, cfg, run, units, m);
    lemma_part_step(run[m], units[m], run[m + 1], led_of(run, units, m).0, acts_next(run[m], units[m], run[m + 1], led_of(run, units, m).0), c);
}

/// The slot after a step of a run has its life.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_who_next(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < units.len(),
        run[m + 1].slots.contains_key(c),
    ensures
        acts_next(run[m], units[m], run[m + 1], led_of(run, units, m).0).who.contains_key(c),
{
    lemma_led_heard(h, cfg, run, units, m + 1);
    assert(led_of(run, units, m + 1).0.who.dom().contains(c));
    lemma_led_same(run, units, m);
}

/// An application close stays one over a step of a connection that was not open, and no step begins it.
#[verifier::spinoff_prover]
proof fn lemma_since_step(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        app_step(old, u, new, w, w2),
        w2.who.contains_key(c),
        new.slots.contains_key(c),
        old.slots.contains_key(c) && !conn_open(old.slots[c].q),
        app_shut(new.slots[c].q),
    ensures
        app_shut(old.slots[c].q),
        shut_code(old.slots[c].q) == shut_code(new.slots[c].q),
{
    reveal(app_step);
    lemma_conns_at(old, u, new, c);
    let (o, q) = (old.slots[c].q, new.slots[c].q);
    lemma_close_kept(o, q);
    assert(q.h3s.conn.v_close_spec() == o.h3s.conn.v_close_spec());
    if u is Transmit && u->Transmit_slot == c {
        reveal(stepped);
        lemma_slot_was(old, u, new, w, w2, c);
        lemma_transmit_app(old, c, u->Transmit_now, new);
    } else {
        assert(sent_log(q) == sent_log(o)) by {
            if u is Transmit {
                reveal(stepped);
                assert(q == o);
            }
        }
    }
}

/// Slot `c` holds a connection that is not open from view `m + 1` to view `i`.
#[verifier::opaque]
pub open spec fn over_from(run: Seq<SpecServer>, c: ConnId, m: int, i: int) -> bool {
    &&& forall|k: int| m < k <= i ==> (#[trigger] run[k]).slots.contains_key(c)
    &&& forall|k: int| m < k < i ==> !conn_open((#[trigger] run[k]).slots[c].q)
}

/// `lemma_since_step` of a step of a run.
#[verifier::spinoff_prover]
proof fn lemma_shut_back(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c),
        !conn_open(run[k].slots[c].q),
        app_shut(run[k + 1].slots[c].q),
    ensures
        app_shut(run[k].slots[c].q),
        shut_code(run[k].slots[c].q) == shut_code(run[k + 1].slots[c].q),
{
    hide(server_ok_run);
    hide(unit_ok);
    hide(led_of);
    hide(app_shut);
    hide(shut_code);
    hide(conn_open);
    lemma_who_next(h, cfg, run, units, k, c);
    lemma_app_step(h, cfg, run, units, k);
    lemma_since_step(run[k], units[k], run[k + 1], led_of(run, units, k).0, acts_next(run[k], units[k], run[k + 1], led_of(run, units, k).0), c);
}

/// What holds at `i`, and before wherever it holds after, holds at `j`.
pub(crate) proof fn lemma_down(p: spec_fn(int) -> bool, j: int, i: int)
    requires
        j <= i,
        p(i),
        forall|k: int| j <= k < i && p(k + 1) ==> #[trigger] p(k),
    ensures
        p(j),
    decreases i - j,
{
    if j < i {
        lemma_down(p, j + 1, i);
    }
}

/// Slot `c` of view `k` shows an application close with `x`.
#[verifier::opaque]
pub open spec fn shows_app(run: Seq<SpecServer>, c: ConnId, k: int, x: u64) -> bool {
    app_shut(run[k].slots[c].q) && shut_code(run[k].slots[c].q) == x
}

/// ... one view before too, if the connection was not open then.
#[verifier::spinoff_prover]
proof fn lemma_shows_back(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int, c: ConnId, x: u64)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k < units.len(),
        over_from(run, c, k - 1, k + 1),
        shows_app(run, c, k + 1, x),
    ensures
        shows_app(run, c, k, x),
{
    hide(server_ok_run);
    assert(run[k].slots.contains_key(c) && run[k + 1].slots.contains_key(c) && !conn_open(run[k].slots[c].q)) by {
        reveal(over_from);
    }
    reveal(shows_app);
    lemma_shut_back(h, cfg, run, units, k, c);
}

/// An application close that a connection shows once it is over, it showed as it left Open.
#[verifier::spinoff_prover]
pub proof fn lemma_shut_since(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, m: int, i: int, c: ConnId, x: u64)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= m < i <= units.len(),
        over_from(run, c, m, i),
        shows_app(run, c, i, x),
    ensures
        shows_app(run, c, m + 1, x),
{
    hide(server_ok_run);
    let p = |k: int| shows_app(run, c, k, x);
    assert forall|k: int| m + 1 <= k < i && p(k + 1) implies #[trigger] p(k) by {
        assert(over_from(run, c, k - 1, k + 1)) by {
            reveal(over_from);
        }
        lemma_shows_back(h, cfg, run, units, k, c, x);
    }
    lemma_down(p, m + 1, i);
}

/// Slot `c` over a unit.
proof fn lemma_app_slot(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        app_step(old, u, new, w, w2),
        apps_told(old, w),
        w2.who.contains_key(c),
        !old.slots.contains_key(c) ==> sent_log(new.slots[c].q).len() == 0,
    ensures
        ended_so(new.hist, w2.ls[w2.who[c]].acts, new.slots[c].q),
{
    if old.slots.contains_key(c) && !conn_open(old.slots[c].q) {
        lemma_app_stale(old, u, new, w, w2, c);
    } else {
        reveal(ended_so);
        if app_shut(new.slots[c].q) {
            if old.slots.contains_key(c) {
                assert(close_told(old.slots[c].q) && why_told(old.slots[c].q)) by {
                    reveal(app_step);
                    lemma_slot_was(old, u, new, w, w2, c);
                }
            }
            lemma_app_fresh(old, u, new, w, w2, c);
        }
    }
}

/// A slot whose connection had ended.
#[verifier::spinoff_prover]
proof fn lemma_app_stale(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        app_step(old, u, new, w, w2),
        apps_told(old, w),
        w2.who.contains_key(c),
        old.slots.contains_key(c) && !conn_open(old.slots[c].q),
    ensures
        ended_so(new.hist, w2.ls[w2.who[c]].acts, new.slots[c].q),
{
    reveal(app_step);
    lemma_slot_before(old, u, new, w, w2, c);
    lemma_conns_at(old, u, new, c);
    let (j, o, q) = (w2.who[c], old.slots[c].q, new.slots[c].q);
    let b = lemma_life_moved(old, u, new, w, w2, j);
    lemma_slot_after(old, u, new, w, w2, c, b);
    lemma_slot_was(old, u, new, w, w2, c);
    assert(ended_so(old.hist, w.ls[j].acts, o)) by { reveal(apps_told) }
    if app_shut(q) {
        lemma_close_kept(o, q);
        assert(!conn_open(q) && q.h3s.conn.v_close_spec() == o.h3s.conn.v_close_spec());
        if let Unit::Transmit { slot, now } = u {
            if slot == c {
                reveal(stepped);
                lemma_transmit_app(old, slot, now, new);
            }
        } else {
            assert(sent_log(q) == sent_log(o));
        }
        if !(u is Transmit && u->Transmit_slot == c) {
            assert(sent_log(q) == sent_log(o)) by {
                if u is Transmit {
                    reveal(stepped);
                    assert(q == o);
                }
            }
            assert(has_shut(o));
        }
        assert(app_shut(o));
    }
    assert((o.h3s.emitted)(3).len() <= (q.h3s.emitted)(3).len()) by {
        reveal(went_on);
        assert((o.h3s.emitted)(3).is_prefix_of((q.h3s.emitted)(3)));
    }
    lemma_slot_ended(old.hist, new.hist, w.ls[j].acts, w2.ls[j].acts, b, o, q, taken_up(old, u, new));
}

/// Every slot over a unit.
proof fn lemma_apps_unit(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        app_step(old, u, new, w, w2),
        apps_told(old, w),
        forall|c: ConnId| #[trigger] w2.who.contains_key(c) && !old.slots.contains_key(c) ==> sent_log(new.slots[c].q).len() == 0,
    ensures
        apps_told(new, w2),
{
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies ended_so(new.hist, w2.ls[w2.who[c]].acts, new.slots[c].q) by {
        lemma_app_slot(old, u, new, w, w2, c);
    }
    reveal(apps_told);
}

/// At every view of a run.
pub proof fn lemma_apps_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        apps_told(run[k], led_of(run, units, k).0),
    decreases k,
{
    if k > 0 {
        lemma_apps_upto(h, cfg, run, units, k - 1);
        lemma_apps_on(h, cfg, run, units, k - 1);
    } else {
        reveal(apps_told);
    }
}

/// A step of a run adds to the history, and a stopping server's comes after the request to stop.
proof fn lemma_part_read(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        run[i].hist.is_prefix_of(run[i + 1].hist),
        units[i] is Part ==> stop_read(run[i].hist),
{
    assert(unit_turn(run[i], units[i]));
    assert(run[i + 1].hist.take(run[i].hist.len() as int) == run[i].hist);
}

/// The step of a run is one.
pub(crate) proof fn lemma_app_step(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        app_step(run[i], units[i], run[i + 1], led_of(run, units, i).0, acts_next(run[i], units[i], run[i + 1], led_of(run, units, i).0)),
{
    hide(server_ok_run);
    hide(unit_ok);
    hide(slots_moved);
    hide(logs_same);
    hide(world_ok);
    hide(sends_told);
    hide(carried);
    hide(led_of);
    lemma_step_facts(h, cfg, run, units, i);
    lemma_h3_upto(h, cfg, run, units, i);
    lemma_led_known(h, cfg, run, units, i);
    lemma_led_told(h, cfg, run, units, i);
    lemma_led_heard(h, cfg, run, units, i);
    lemma_run_moved(h, cfg, run, units, i);
    lemma_part_read(h, cfg, run, units, i);
    lemma_slots_owned(h, cfg, run, units, i);
    lemma_slots_owned(h, cfg, run, units, i + 1);
    reveal(app_step);
}

/// The lives after a unit have the acts it gave them.
proof fn lemma_led_same(run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        0 <= i < units.len(),
    ensures
        ({
            let (f, w2) = (led_of(run, units, i + 1).0, acts_next(run[i], units[i], run[i + 1], led_of(run, units, i).0));
            f.who == w2.who && f.ls.len() == w2.ls.len() && forall|j: int| 0 <= j < f.ls.len() ==> (#[trigger] f.ls[j]).acts == w2.ls[j].acts
        }),
{
    reveal(led_next);
}

/// Lives with the same acts.
proof fn lemma_apps_filled(s: SpecServer, w: World, f: World)
    requires
        apps_told(s, w),
        world_ok(s, w),
        f.who == w.who,
        f.ls.len() == w.ls.len(),
        forall|j: int| 0 <= j < f.ls.len() ==> (#[trigger] f.ls[j]).acts == w.ls[j].acts,
    ensures
        apps_told(s, f),
{
    reveal(apps_told);
}

proof fn lemma_apps_on(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= i < units.len(),
        apps_told(run[i], led_of(run, units, i).0),
    ensures
        apps_told(run[i + 1], led_of(run, units, i + 1).0),
{
    hide(server_ok_run);
    hide(unit_ok);
    hide(led_of);
    let (old, u, new, w) = (run[i], units[i], run[i + 1], led_of(run, units, i).0);
    let w2 = acts_next(old, u, new, w);
    lemma_app_step(h, cfg, run, units, i);
    lemma_apps_next(old, u, new, w, w2);
    lemma_led_same(run, units, i);
    lemma_apps_filled(new, w2, led_of(run, units, i + 1).0);
}

proof fn lemma_apps_next(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        app_step(old, u, new, w, w2),
        apps_told(old, w),
    ensures
        apps_told(new, w2),
        world_ok(new, w2),
{
    hide(unit_ok);
    assert(unit_ok(old, u, new) && world_ok(new, w2)) by {
        reveal(app_step);
        reveal(stepped);
        reveal(worlds_on);
    }
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) && !old.slots.contains_key(c) implies sent_log(new.slots[c].q).len() == 0 by {
        assert(new.slots.dom().contains(c));
        lemma_new_unsent(old, u, new, c);
    }
    lemma_apps_unit(old, u, new, w, w2);
}

/// The slot was there and led the same life.
pub(crate) proof fn lemma_slot_was(old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        worlds_on(old, u, new, w, w2),
        heard_ok(old, w),
        all_led(old, w),
        w2.who.contains_key(c),
        old.slots.contains_key(c),
    ensures
        w.who.contains_key(c) && w2.who[c] == w.who[c] && 0 <= w.who[c] < w.ls.len(),
        acts_before(w, w2.who[c]) == w.ls[w.who[c]].acts,
        led_ok(w.ls[w.who[c]], old.slots[c].q),
{
    reveal(worlds_on);
    lemma_who_in(old, w, c);
    lemma_who_on(w, w2, c);
    reveal(heard_ok);
    reveal(all_led);
}

/// A transmit, or an event of the shell's own, closes no open connection with an application error.
#[verifier::spinoff_prover]
proof fn lemma_quiet_app(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        u is Transmit || u is Observe,
        old.slots.contains_key(c),
        new.slots.contains_key(c),
        conn_open(old.slots[c].q),
        close_told(old.slots[c].q),
        why_told(old.slots[c].q),
    ensures
        !app_shut(new.slots[c].q),
{
    reveal(close_told);
    if let Unit::Transmit { slot, now } = u {
        if slot == c {
            lemma_transmit_app(old, slot, now, new);
        }
    }
}

/// A connection that a transmit unit leaves closed with an application error was so before.
proof fn lemma_transmit_app(old: SpecServer, slot: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, slot, now, new),
        why_told(old.slots[slot].q),
        close_told(old.slots[slot].q),
    ensures
        app_shut(new.slots[slot].q) ==> app_shut(old.slots[slot].q),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
    let k = paths.len() as int;
    lemma_chain_app(old, slot, now, new, chain, paths, k);
    assert(chain.last() == chain[k + 1]);
    if !(k > 0 && chain[k + 1] == chain[k]) {
        lemma_chain_told(old, slot, now, new, chain, paths, k);
        lemma_one_app(chain[k], now, chain[k + 1], None, Seq::empty());
    }
}

/// One call.
proof fn lemma_one_app(a: SpecQuicServer, now: u64, b: SpecQuicServer, r: Option<PathId>, out: Seq<u8>)
    requires
        transmit_step(a, now, b, r, out),
        close_told(a),
    ensures
        app_shut(b) ==> app_shut(a),
{
    if app_shut(b) {
        let d = lemma_one_sent(a, now, b, r, out);
        lemma_unfold_v_out_log(b.h3s.conn);
        if is_closing(b) || r is Some && has_close(sent_log(b).last()) {
            lemma_app_sent(a, now, b, r, out);
        } else {
            let i = choose|i: int| 0 <= i < sent_log(b).len() && has_close(#[trigger] sent_log(b)[i]);
            assert(sent_log(a)[i] == sent_log(b)[i]);
            reveal(close_told);
            lemma_close_kept(a, b);
        }
    }
}

proof fn lemma_chain_app(old: SpecServer, slot: ConnId, now: u64, new: SpecServer, chain: Seq<SpecQuicServer>, paths: Seq<PathId>, j: int)
    requires
        sends_chain(old, slot, now, new, chain, paths),
        why_told(chain[0]),
        close_told(chain[0]),
        0 <= j <= paths.len(),
    ensures
        app_shut(chain[j]) ==> app_shut(chain[0]),
    decreases j,
{
    if j > 0 {
        let i = j - 1;
        lemma_chain_app(old, slot, now, new, chain, paths, i);
        lemma_chain_told(old, slot, now, new, chain, paths, i);
        let n0 = old.hist.len() as int;
        assert(sent_at(new.hist, n0, old.slots[slot], now, paths, chain, i));
        lemma_one_app(chain[i], now, chain[i + 1], Some(paths[i]), new.hist[n0 + i]->Sent_bytes);
    }
}

/// A connection just made has sent nothing.
#[verifier::spinoff_prover]
proof fn lemma_new_unsent(old: SpecServer, u: Unit, new: SpecServer, c: ConnId)
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c),
        !old.slots.contains_key(c),
    ensures
        sent_log(new.slots[c].q).len() == 0,
{
    let (d, now, r, tp, ev) = crate::compose::lemma_new_slot_accepted(old, u, new, c);
    lemma_sent_accept(d, 0, now, r, tp, new.slots[c].q, ev);
    lemma_unfold_v_out_log(new.slots[c].q.h3s.conn);
}

/// Only the client's streams are read.
pub proof fn lemma_odd_unread(s: SpecServer, w: World, j: int, x: u64)
    requires
        h3_told(s, w),
        x % 2 == 1,
        j >= 0,
    ensures
        h3_read(acts_before(w, j), x) == (0nat, false),
{
    reveal(h3_told);
    let a = acts_before(w, j);
    if j < w.ls.len() {
        assert(reads_well(s.hist, w.ls[j].acts));
        reveal(reads_well);
        lemma_odd_acts(s.hist, a, a.len() as int, x);
        assert(a.take(a.len() as int) =~= a);
    }
}

proof fn lemma_odd_acts(h: Seq<Ev>, a: Seq<Act>, n: int, x: u64)
    requires
        forall|i: int| 0 <= i < a.len() ==> #[trigger] read_well(h, a, i),
        x % 2 == 1,
        0 <= n <= a.len(),
    ensures
        h3_read(a.take(n), x) == (0nat, false),
    decreases n,
{
    if n > 0 {
        lemma_odd_acts(h, a, n - 1, x);
        assert(read_well(h, a, n - 1));
        assert(a.take(n).drop_last() =~= a.take(n - 1));
        assert(a.take(n).last() == a[n - 1]);
    }
}

// =====================================================================================================================
// `broken` over the acts
// =====================================================================================================================

/// The bytes read of stream `x`.
pub proof fn lemma_read_same(h: Seq<Ev>, a: Seq<Act>, fs: Seq<SpecFrame>, x: u64)
    requires
        fs == bare(frames_in(h, a)),
        read_upto((0nat, false), fs, read_by(a), x),
    ensures
        read_of(fs, read_by(a))(x) == read_bytes(h, a, x),
{
    lemma_bare_chunks(frames_in(h, a), x);
    let m = rfc_received(chunks_in(fs, x));
    let n = h3_read(a, x).0;
    assert(rfc_prefix(m, rfc_contiguous(m)).take(n as int) =~= rfc_prefix(m, n));
}

/// The client's critical streams are the same ones.
pub proof fn lemma_opened_same(h: Seq<Ev>, l: Life, a: Seq<Act>, hd: spec_fn(u64) -> Seq<u8>, x: u64, k: UniKind)
    requires
        forall|y: u64| #[trigger] hd(y) == read_bytes(h, a, y),
        k != UniKind::Undetermined,
    ensures
        heard_opened(hd, x, k) == rfc_opened(h3_seen(h, l, a), x, k),
{
    let t = h3_seen(h, l, a);
    if heard_opened(hd, x, k) {
        let y = choose|y: u64| y != x && y % 4 == 2 && kind_of_bytes(#[trigger] hd(y)) == k;
        lemma_read_id(a, y);
        assert(hd(y) == read_bytes(h, a, y));
        if !read_ids(a).contains(y) {
            assert(read_bytes(h, a, y).len() == 0);
        }
        assert(t.uni.contains_key(y) && t.uni[y] == hd(y));
    }
    if rfc_opened(t, x, k) {
        let y = choose|y: u64| y != x && #[trigger] t.uni.contains_key(y) && kind_of_bytes(t.uni[y]) == k;
        assert(hd(y) == read_bytes(h, a, y));
    }
}

/// Bytes read that end the connection are `rfc_h3_close`'s, and are some.
proof fn lemma_bytes_judged(h: Seq<Ev>, l: Life, a: Seq<Act>, fs: Seq<SpecFrame>, x: u64, c: u64)
    requires
        fs == bare(frames_in(h, a)),
        forall|y: u64| #[trigger] read_upto((0nat, false), fs, read_by(a), y),
        bytes_end(fs, read_by(a), x, c),
    ensures
        h3_read(a, x).0 > 0,
        rfc_h3_close(h3_seen(h, l, a), x, h3_read(a, x).1, c),
{
    let hd = read_of(fs, read_by(a));
    assert forall|y: u64| #[trigger] hd(y) == read_bytes(h, a, y) by {
        assert(read_upto((0nat, false), fs, read_by(a), y));
        lemma_read_same(h, a, fs, y);
    }
    let b = hd(x);
    assert(b == read_bytes(h, a, x));
    if h3_read(a, x).0 == 0 {
        assert(read_upto((0nat, false), fs, read_by(a), x));
        assert(b.len() == 0);
        assert(quic_none(b));
    }
    lemma_read_id(a, x);
    lemma_opened_same(h, l, a, hd, x, UniKind::Control);
    lemma_opened_same(h, l, a, hd, x, UniKind::QpackEncoder);
    lemma_opened_same(h, l, a, hd, x, UniKind::QpackDecoder);
    assert(heard_seen(hd, x) == rfc_seen(h3_seen(h, l, a), x));
}

/// No bytes hold no integer.
pub open spec fn quic_none(b: Seq<u8>) -> bool {
    rfc_varint_decode(b) is None && h3::frame::rfc_frame_header(b) is None
}

/// Up to act `i` the life gives the reason too, if it only sent since act `n`.
#[verifier::spinoff_prover]
pub proof fn lemma_ended_till(h: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer, n: int, i: int)
    requires
        ended_so(h, a, q),
        0 <= n <= i <= a.len(),
        sends_from(a, n),
    ensures
        ended_so(h, a.take(i), q),
{
    reveal(ended_so);
    let b = a.take(i);
    if app_shut(q) {
        assert forall|x: u64| #[trigger] h3_read(b, x) == h3_read(a, x) by {
            assert(unsaid(b, a)) by {
                assert forall|m: int| b.len() <= m < a.len() implies !is_said(#[trigger] a[m]) by {
                    assert(a[m] is Sent);
                }
            }
            lemma_unsaid_read(b, a, x);
        }
        if stop_ticked(h, a) {
            assert forall|k: int| 0 <= k < a.len() && #[trigger] a[k] is Tick implies k < b.len() && b[k] == a[k] by {
                if k >= i {
                    assert(a[k] is Sent);
                }
            }
            lemma_stop_kept(h, h, a, b);
        }
        if app_so(h, q, a, shut_code(q)) {
            lemma_so_kept(h, h, q, q, a, b, shut_code(q));
        }
    }
}

/// It stays the reason as the history goes on.
pub proof fn lemma_ended_later(h: Seq<Ev>, h2: Seq<Ev>, a: Seq<Act>, q: SpecQuicServer)
    requires
        ended_so(h, a, q),
        h.is_prefix_of(h2),
    ensures
        ended_so(h2, a, q),
{
    reveal(ended_so);
    if stop_ticked(h, a) {
        lemma_stop_kept(h, h2, a, a);
    }
}

/// The streams that the client allows us by the log are those that it does by the acts.
proof fn lemma_few_judged(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q: SpecQuicServer)
    requires
        too_few_uni(q),
        q.tls.cfg == cfg.chains && q.tls.tp == l.tp,
        norm(raw(h, a)) == norm(q.log),
    ensures
        max_streams(frames_in(h, a), false, their_tp(tls(h, cfg, l, a).1).initial_max_streams_uni) < 3,
        hs_complete(h, cfg, l, a),
{
    hide(quictls::api_spec::qs_tls::tls_fold);
    reveal(quictls::api_spec::qs_credit::log_done);
    reveal(quictls::api_spec::qs_credit::log_few);
    crate::heard_fold::lemma_tls_raw(h, cfg, l, a);
    crate::heard_fold::lemma_fold_same(cfg.chains, l.tp, raw(h, a), q.log);
    let ev = tls(h, cfg, l, a).1;
    crate::credit::lemma_params_same(ev);
    crate::credit::lemma_in_raw(h, a);
    crate::credit::lemma_pkts_norm(raw(h, a));
    crate::credit::lemma_pkts_norm(q.log);
    crate::credit::lemma_limits(frames_in(h, a), 0, false, their_tp(ev).initial_max_streams_uni);
}

/// What `q` wrote on our control stream is in what its life `l` did.
pub open spec fn out_in(q: SpecQuicServer, l: Life) -> bool {
    (q.h3s.emitted)(3).len() > 0 ==> l.out.contains_key(3) && (q.h3s.emitted)(3).len() <= l.out[3].len()
}

/// The handshake is complete by the acts if it is by the log.
proof fn lemma_done_judged(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q: SpecQuicServer)
    requires
        q.tls.cfg == cfg.chains && q.tls.tp == l.tp,
        norm(raw(h, a)) == norm(q.log),
    ensures
        hs_complete(h, cfg, l, a) == log_done(q.tls.cfg, q.tls.tp, q.log),
{
    hide(quictls::api_spec::qs_tls::tls_fold);
    reveal(log_done);
    crate::heard_fold::lemma_tls_raw(h, cfg, l, a);
    crate::heard_fold::lemma_fold_same(cfg.chains, l.tp, raw(h, a), q.log);
}

/// The reason that the acts `a` give is one of those that `app_known` names.
#[verifier::spinoff_prover]
pub proof fn lemma_app_judged(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q: SpecQuicServer, c: u64)
    requires
        app_why(h, q, a, c),
        ticks_rise(a),
        q.tls.cfg == cfg.chains && q.tls.tp == l.tp,
        norm(raw(h, a)) == norm(q.log),
        out_in(q, l),
    ensures
        app_known(h, cfg, l, a, c),
{
    let log = q.log;
    lemma_done_judged(h, cfg, l, a, q);
    if !app_so(h, q, a, c) {
        lemma_few_judged(h, cfg, l, a, q);
    }
    let fs = got_frames(log, 0);
    let g = frames_in(h, a);
    if stop_ticked(h, a) {
        lemma_stop_last(h, a);
    }
    lemma_bare_frames(h, a);
    lemma_norm_frames(raw(h, a));
    lemma_norm_frames(log);
    assert(fs == bare(g));
    if h3_ended(none_read(), fs, read_by(a), c) {
        assert forall|y: u64| #[trigger] read_upto((0nat, false), fs, read_by(a), y) by {
            assert(read_upto(none_read()(y), fs, read_by(a), y));
        }
        if exists|x: u64| #[trigger] bytes_end(fs, read_by(a), x, c) {
            let x = choose|x: u64| #[trigger] bytes_end(fs, read_by(a), x, c);
            lemma_bytes_judged(h, l, a, fs, x, c);
        } else if exists|x: u64| #[trigger] reset_ends(fs, read_by(a), x) {
            let x = choose|x: u64| #[trigger] reset_ends(fs, read_by(a), x);
            assert(read_upto((0nat, false), fs, read_by(a), x));
            lemma_read_same(h, a, fs, x);
            let i = choose|i: int| 0 <= i < fs.len() && (#[trigger] fs[i] matches SpecFrame::ResetStream { stream_id, .. } && stream_id == x);
            assert(g[i].f == fs[i]);
            assert(reset_by(g, x));
        } else {
            let e = choose|e: u64| #[trigger] fs.contains(SpecFrame::StopSending { stream_id: 3, error_code: e });
            let i = choose|i: int| 0 <= i < fs.len() && fs[i] == SpecFrame::StopSending { stream_id: 3, error_code: e };
            assert(g[i].f == fs[i]);
            assert(stopped_by(g, 3));
        }
    }
}

} // verus!

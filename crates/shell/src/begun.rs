//! A datagram that opens a connection got one, or a Retry, or the server had a reason not to (`master::begun_ok`, docs/areas/cl-recv.md):
//! the reasons `taken::took` gives of the server's views, read off the lives: the slots taken and the handshakes in progress are no more than
//! the connections there, and a request to stop is in the history.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::answers::{lemma_given, lemma_named_slot, lemma_slot_alive};
#[cfg(verus_keep_ghost)]
use crate::credit::bare;
#[cfg(verus_keep_ghost)]
use crate::dropped::{slot_sound, slots_sound};
use crate::exact::*;
use crate::id_table::*;
#[cfg(verus_keep_ghost)]
use crate::lifted::answered;
use crate::lives::*;
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::refusal::refusal_of;
use crate::named::*;
use crate::outs::*;
#[cfg(verus_keep_ghost)]
use crate::taken::{has_room, lemma_added, lemma_prefix, opens_first, took};
#[cfg(verus_keep_ghost)]
use crate::gone_told::run_told;
use crate::theorem::*;
use crate::token_table::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::initial_of;
use quic::api_spec::p10a::Token;
#[cfg(verus_keep_ghost)]
use quic::api_spec::pipe_step::{allowed_accept_err, lemma_accept_first};
#[cfg(verus_keep_ghost)]
use quic::datagram::{SpecOutDatagram, SpecOutPacket, SpecPlain};
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::header::{rfc_header, rfc_long_header, LongType, SpecHeader};
#[cfg(verus_keep_ghost)]
use quic::protect::{rfc_open_datagram, rfc_unprotect};
#[cfg(verus_keep_ghost)]
use quic::codes::MIN_INITIAL_DATAGRAM;
use quic::route::{ConnId, SpecRoute};
#[cfg(verus_keep_ghost)]
use quic::route::{find_key, reset_of, table_room, MAX_CONNS};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::{accept_keys, accepted_ok};
#[cfg(verus_keep_ghost)]
use quictls::keys::rfc_initial_keys;

verus! {

// =====================================================================================================================
// Counting
// =====================================================================================================================

/// A set that goes into another, no two to one, is no larger.
pub proof fn lemma_into(a: Set<ConnId>, b: Set<int>, f: spec_fn(ConnId) -> int)
    requires
        forall|c: ConnId| #[trigger] a.contains(c) ==> b.contains(f(c)),
        forall|c: ConnId, d: ConnId| #[trigger] a.contains(c) && #[trigger] a.contains(d) && c != d ==> f(c) != f(d),
    ensures
        a.len() <= b.len(),
    decreases a.len(),
{
    if a.len() > 0 {
        let c = a.choose();
        assert(a.contains(c));
        lemma_into(a.remove(c), b.remove(f(c)), f);
    }
}

/// The slots are no more than the connections there.
proof fn lemma_slots_alive(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
    ensures
        run[k].slots.dom().len() <= alive(h, ls, run[k].hist.len() as int).len(),
        forall|c: ConnId| #[trigger] run[k].slots.dom().contains(c) ==> alive(h, ls, run[k].hist.len() as int).contains(led_of(run, units, k).0.who[c]),
{
    hide(server_ok_run);
    let (s, w) = (run[k], led_of(run, units, k).0);
    let f = |c: ConnId| w.who[c];
    lemma_led_heard(h, cfg, run, units, k);
    assert forall|c: ConnId| #[trigger] s.slots.dom().contains(c) implies alive(h, ls, s.hist.len() as int).contains(f(c)) && w.who.contains_key(c) by {
        lemma_slot_alive(h, cfg, run, units, ls, k, c);
    }
    lemma_into(s.slots.dom(), alive(h, ls, s.hist.len() as int), f);
}

/// Nor are the handshakes the server counts more than the master does.
#[verifier::spinoff_prover]
proof fn lemma_handshakes_alive(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        0 <= k < units.len(),
        units[k] is Datagram,
        slots_sound(run[k]),
        run[k].hist.is_prefix_of(h),
        run[k].hist.len() < h.len(),
        !(h[run[k].hist.len() as int] is Clock),
    ensures
        handshakes(run[k]).len() <= unfinished(h, ls, run[k].hist.len() as int).len(),
        forall|c: ConnId| #[trigger] handshakes(run[k]).contains(c) ==> unfinished(h, ls, run[k].hist.len() as int).contains(led_of(run, units, k).0.who[c]),
{
    hide(server_ok_run);
    let (s, w) = (run[k], led_of(run, units, k).0);
    let n = s.hist.len() as int;
    let f = |c: ConnId| w.who[c];
    lemma_led_heard(h, cfg, run, units, k);
    lemma_tick_before(h, n);
    let t = tick_of(h, n);
    assert(logs_ok(s, w)) by {
        lemma_sends_at(h, cfg, run, units, k);
    }
    assert forall|c: ConnId| #[trigger] handshakes(s).contains(c) implies unfinished(h, ls, n).contains(f(c)) && w.who.contains_key(c) by {
        assert(s.slots.contains_key(c) && in_handshake(s.slots[c].q));
        lemma_slot_alive(h, cfg, run, units, ls, k, c);
        let j = w.who[c];
        if let Some(a) = until_tick(ls[j], t) {
            assert(ticks_ok(s.hist, w.ls[j]));
            lemma_until_led(h, s.hist, w.ls[j], ls[j], t);
            assert(slot_sound(s.slots[c].q)) by {
                reveal(slots_sound);
            }
            if told_done(h, a) {
                lemma_done_ended(h, w.ls[j].acts, a, s.slots[c].q);
            }
        }
    }
    lemma_into(handshakes(s), unfinished(h, ls, n), f);
}

pub proof fn lemma_sends_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        logs_ok(run[k], led_of(run, units, k).0),
{
    hide(server_ok_run);
    if k > 0 {
        lemma_led_grown(h, cfg, run, units, k - 1);
    } else {
        assert(led_of(run, units, 0) == led_none());
    }
}

/// The acts of a life before a clock read of a view's history are among those it had in that view.
proof fn lemma_until_led(h: Seq<Ev>, s: Seq<Ev>, l: Life, m: Life, t: int)
    requires
        s.is_prefix_of(h),
        life_grows(l, m),
        ticks_ok(s, l),
        ticks_ok(h, m),
        !over(l),
        t < s.len(),
        until_tick(m, t) is Some,
    ensures
        until_tick(m, t)->0.is_prefix_of(l.acts),
{
    let a = until_tick(m, t)->0;
    let e = choose|i: int| 0 <= i < m.acts.len() && m.acts[i] == (Act::Tick { at: t });
    assert(a == m.acts.take(e));
    assert(m.acts.take(l.acts.len() as int)[0] == l.acts[0]);
    assert(s[t] == h[t]);
    assert(ticked(l, t));
    let e2 = choose|i: int| 0 <= i < l.acts.len() && #[trigger] l.acts[i] == (Act::Tick { at: t });
    assert(m.acts.take(l.acts.len() as int)[e2] == l.acts[e2]);
    assert(e == e2);
    assert(a =~= l.acts.take(e));
}

/// A connection whose client was told that the handshake is complete is past it.
proof fn lemma_done_ended(h: Seq<Ev>, acts: Seq<Act>, a: Seq<Act>, q: quictls::api_spec::qs_view::SpecQuicServer)
    requires
        a.is_prefix_of(acts),
        sents(acts) == sent_log(q),
        slot_sound(q),
        told_done(h, a),
    ensures
        !in_handshake(q),
{
    let i = choose|i: int| 0 <= i < frames_out(h, a).len() && (#[trigger] frames_out(h, a)[i]).f is HandshakeDone;
    let (m, b, j) = lemma_frame_sent(h, a, i);
    assert(acts =~= a + acts.skip(a.len() as int));
    lemma_sents_more(a, acts.skip(a.len() as int));
    let log = q.h3s.conn.v_out_log();
    assert(sents(acts)[m] == sents(a)[m]);
    assert(sent_log(q).len() == log.len());
    assert(sent_log(q)[m] == log[m].packets);
    reveal(slot_sound);
    quic::api::conn::lemma_done_live(q.v_conn_spec(), m, b, j);
}

/// A frame sent is in a packet of a datagram sent.
proof fn lemma_frame_sent(h: Seq<Ev>, a: Seq<Act>, i: int) -> (x: (int, int, int))
    requires
        0 <= i < frames_out(h, a).len(),
    ensures
        0 <= x.0 < sents(a).len(),
        0 <= x.1 < sents(a)[x.0].len(),
        0 <= x.2 < sents(a)[x.0][x.1].frames.len(),
        sents(a)[x.0][x.1].frames[x.2] == frames_out(h, a)[i].f,
    decreases a.len(),
{
    let b = a.drop_last();
    let n = frames_out(h, b).len() as int;
    if i < n {
        let x = lemma_frame_sent(h, b, i);
        assert(sents(a)[x.0] == sents(b)[x.0]);
        x
    } else {
        assert(a.last() is Sent);
        let (at, ps) = (a.last()->Sent_at, a.last()->Sent_ps);
        let y = lemma_frame_in(ev_now(h[at]), ev_peer(h[at]), ps, i - n);
        (sents(b).len() as int, y.0, y.1)
    }
}

proof fn lemma_frame_in(now: u64, peer: Addr, ps: Seq<SpecOutPacket>, i: int) -> (x: (int, int))
    requires
        0 <= i < frames_of(now, peer, ps).len(),
    ensures
        0 <= x.0 < ps.len(),
        0 <= x.1 < ps[x.0].frames.len(),
        ps[x.0].frames[x.1] == frames_of(now, peer, ps)[i].f,
    decreases ps.len(),
{
    let b = ps.drop_last();
    let n = frames_of(now, peer, b).len() as int;
    if i < n {
        let x = lemma_frame_in(now, peer, b, i);
        assert(ps[x.0] == b[x.0]);
        x
    } else {
        (ps.len() - 1, i - n)
    }
}

/// The table has no more connections than the server has slots.
proof fn lemma_admitted(s: SpecServer, w: World)
    requires
        ids_tied(s, w),
    ensures
        s.route.conns.len() <= s.slots.dom().len(),
{
    reveal(ids_tied);
    reveal(ids_led);
    let v = s.route.conns;
    v.unique_seq_to_set();
    assert forall|c: ConnId| v.to_set().contains(c) implies s.slots.dom().contains(c) by {
        lemma_member_in(v, c);
        assert(quic::route::member(v, c));
    }
    vstd::set_lib::lemma_len_subset(v.to_set(), s.slots.dom());
}

// =====================================================================================================================
// The request to stop
// =====================================================================================================================

/// The server stops because it was asked to.
#[verifier::spinoff_prover]
proof fn lemma_stop_asked(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < run.len(),
    ensures
        run[k].stop ==> stopped(run[k].hist, run[k].hist.len() as int),
    decreases k,
{
    if k > 0 && run[k].stop {
        let (old, u, new) = (run[k - 1], units[k - 1], run[k]);
        assert(unit_ok(old, u, run[k - 1 + 1]));
        crate::compose::lemma_units_frame(old, u, new);
        lemma_stop_asked(h, cfg, run, units, k - 1);
        if old.stop {
            assert(run[k - 1 + 1].hist.take(old.hist.len() as int) == old.hist);
            let i = choose|i: int| 0 <= i < old.hist.len() && #[trigger] old.hist[i] is Stop;
            assert(new.hist.take(old.hist.len() as int)[i] == new.hist[i]);
            assert(new.hist[i] is Stop);
        } else {
            assert(new.hist[old.hist.len() as int] is Stop);
        }
    }
}

// =====================================================================================================================
// The datagram
// =====================================================================================================================

/// A datagram that opens a connection for the master gives `accept` no reason to refuse it.
#[verifier::spinoff_prover]
proof fn lemma_opens_first(d: Seq<u8>, c: Seq<u8>)
    requires
        d.len() >= MIN_INITIAL_DATAGRAM,
        dcid_of(d) == Some(c) && c.len() >= 8,
        rfc_unprotect(d, seq![Some(rfc_initial_keys(c)), None, None], seq![None, None, None]) matches Ok((Some(p), _)) && p.kind is Initial,
    ensures
        opens_first(d),
        initial_of(d) is Some,
        initial_of(d)->Some_0.0 == c,
{
    hide(rfc_initial_keys);
    hide(rfc_unprotect);
    let ks = seq![Some(rfc_initial_keys(c)), None, None];
    quic::protect::lemma_unprotect_first(d, ks, seq![None, None, None]);
    lemma_first_accepted(d, c, ks, rfc_unprotect(d, ks, seq![None, None, None])->Ok_0.0->0);
}

/// From what its first packet is.
#[verifier::spinoff_prover]
proof fn lemma_first_accepted(d: Seq<u8>, c: Seq<u8>, ks: Seq<Option<quic::aead::SpecKeyPair>>, p: SpecPlain)
    requires
        MIN_INITIAL_DATAGRAM <= d.len() <= quic::aead::MAX_UDP_PAYLOAD,
        dcid_of(d) == Some(c) && c.len() >= 8,
        ks.len() == 3 && ks[0] == Some(rfc_initial_keys(c)) && ks[1] is None && ks[2] is None,
        rfc_header(d, quic::cid::LOCAL_CID_LEN as nat) == rfc_long_header(d),
        rfc_long_header(d) matches Some(SpecHeader::Long { ty: LongType::Initial, dcid, .. }) && dcid == p.dcid,
        rfc_open_datagram(d, ks, seq![None, None, None]).packets.len() > 0,
        rfc_open_datagram(d, ks, seq![None, None, None]).packets[0] == p,
        p.kind is Initial && p.dcid.len() <= quic::codes::MAX_CID_LEN && p.scid.len() <= quic::codes::MAX_CID_LEN,
    ensures
        opens_first(d),
        initial_of(d) is Some,
        initial_of(d)->Some_0.0 == c,
{
    hide(rfc_open_datagram);
    hide(rfc_long_header);
    hide(rfc_header);
    hide(rfc_initial_keys);
    assert(rfc_header(d, quic::cid::LOCAL_CID_LEN as nat)->Some_0->Long_dcid == c);
    assert(accept_keys(d) =~= ks) by {
        reveal(accept_keys);
    }
    assert forall|tp: quic::tp::TransportParams| quic::handshake::local_tp_ok(tp@) implies !#[trigger] allowed_accept_err(d, tp, accept_keys(d)) by {
        lemma_accept_first(d, tp, ks, p);
    }
}

/// The same, of `opens_conn`.
proof fn lemma_opens_is(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int, d: Seq<u8>) -> (x: Seq<u8>)
    requires
        opens_conn(h, cfg, ls, at),
        d == ev_data(h[at]),
    ensures
        d.len() >= MIN_INITIAL_DATAGRAM && x.len() >= 8,
        dcid_of(d) == Some(x),
        opens_first(d),
        initial_of(d) is Some,
        initial_of(d)->Some_0.0 == x,
        forall|j: int| 0 <= j < ls.len() ==> !names(h, cfg, #[trigger] ls[j], at, x),
        forall|j: int| #![trigger ls[j]] alive(h, ls, at).contains(j) ==> !issued_id(h, ls[j], x),
{
    let c = dcid_of(d)->0;
    lemma_opens_first(d, c);
    c
}

/// Where the datagram goes: nowhere but to a new connection, or the table is full.
proof fn lemma_begun_route(t: quic::route::SpecTable, d: Seq<u8>, x: Seq<u8>)
    requires
        initial_of(d) is Some,
        initial_of(d)->Some_0.0 == x,
        dcid_of(d) == Some(x),
        x.len() >= 8,
        d.len() >= MIN_INITIAL_DATAGRAM,
    ensures
        find_key(t.cids, x) matches Some(c) ==> route_spec(t, d) == SpecRoute::Existing(c),
        find_key(t.cids, x) is None ==> route_spec(t, d) is Reset || route_spec(t, d) is NewInitial || !table_room(t),
{
}

/// A connection made is a life that begins with the datagram.
#[verifier::spinoff_prover]
proof fn lemma_begun_born(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        route_spec(run[k].route, units[k]->Datagram_d) is NewInitial,
        run[k + 1].slots != run[k].slots,
    ensures
        begins_at(ls, run[k].hist.len() as int),
{
    hide(server_ok_run);
    let (old, u, new, r) = (run[k], units[k], run[k + 1], led_of(run, units, k));
    let (w, w2) = (r.0, led_of(run, units, k + 1).0);
    lemma_led_step(h, cfg, run, units, k);
    lemma_later(h, cfg, run, units, k + 1, units.len() as int);
    let j = w.ls.len() as int;
    assert(w2.ls.len() > j) by {
        crate::h3_told::lemma_moved(old, u, new, w);
        reveal(led_next);
        reveal(moved_next);
    }
    lemma_new_born(old, u, new, place_of(run, units, k), r, j);
    reveal(lives_are);
    reveal(later);
    assert(life_grows(w2.ls[j], ls[j]));
    assert(ls[j].acts.take(w2.ls[j].acts.len() as int)[0] == w2.ls[j].acts[0]);
    assert(born(ls[j]) == old.hist.len());
}

/// `begun_ok`, from the unit that took the datagram up.
pub proof fn lemma_lift_begun(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, at: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        1 <= at < h.len(),
        h[at] is Recv,
    ensures
        begun_ok(h, cfg, ls, at),
{
    hide(server_ok_run);
    let k = lemma_added(h, cfg, run, units, at);
    lemma_begun_at(h, cfg, run, units, ls, k, at);
}

/// The same, the unit in hand.
#[verifier::spinoff_prover]
proof fn lemma_begun_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        1 <= at < h.len(),
        h[at] is Recv,
        0 <= k < units.len(),
        run[k].hist == h.take(run[k].hist.len() as int),
        at == run[k].hist.len(),
        took(run[k], units[k], run[k + 1], ev_data(h[at]), ev_peer(h[at]), ev_now(h[at])),
    ensures
        begun_ok(h, cfg, ls, at),
{
    hide(server_ok_run);
    lemma_prefix(h, cfg, run, units, k + 1);
    assert(run[k].hist.is_prefix_of(h));
    if opens_conn(h, cfg, ls, at) && !ends_in_given(h, cfg, ls, at) {
        if units[k] is Dropped {
            let r = crate::unlucky::lemma_dropped_unlucky(h, cfg, run, units, ls, k, at);
            lemma_begun_is(h, cfg, ls, at);
        } else {
            lemma_begun_taken(h, cfg, run, units, ls, k, at);
            lemma_begun_is(h, cfg, ls, at);
        }
    } else {
        lemma_begun_is(h, cfg, ls, at);
    }
}

proof fn lemma_begun_is(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        opens_conn(h, cfg, ls, at) && !ends_in_given(h, cfg, ls, at) ==> unlucky_turn(h, ls, at) || client_met(h, cfg, ls, at),
    ensures
        begun_ok(h, cfg, ls, at),
{
    reveal(begun_ok);
}

/// The unit was the datagram's.
#[verifier::spinoff_prover]
proof fn lemma_begun_taken(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        0 <= k < units.len(),
        run[k].hist.is_prefix_of(h),
        run[k + 1].hist == h.take(run[k + 1].hist.len() as int),
        run[k + 1].hist.len() <= h.len(),
        at == run[k].hist.len(),
        at < h.len(),
        h[at] is Recv,
        took(run[k], units[k], run[k + 1], ev_data(h[at]), ev_peer(h[at]), ev_now(h[at])),
        units[k] is Datagram,
        opens_conn(h, cfg, ls, at),
        !ends_in_given(h, cfg, ls, at),
    ensures
        client_met(h, cfg, ls, at),
{
    hide(server_ok_run);
    let old = run[k];
    let (now, from, d) = (ev_now(h[at]), ev_peer(h[at]), ev_data(h[at]));
    let x = lemma_opens_is(h, cfg, ls, at, d);
    lemma_begun_route(old.route, d, x);
    lemma_sound_at(h, cfg, run, units, k);
    if let Some(c) = find_key(old.route.cids, x) {
        lemma_named_slot(h, cfg, run, units, ls, k, c, x);
        let j = led_of(run, units, k).0.who[c];
        assert(alive(h, ls, at).contains(j));
        assert(remembered(h, ls, at));
    } else if let SpecRoute::Reset(c) = route_spec(old.route, d) {
        lemma_begun_reset(h, cfg, run, units, ls, k, at, c);
    } else {
        crate::compose::lemma_run_cfg(h, cfg, run, units, k);
        assert(token_in(h, cfg, at) == token_of(old, d, from, now));
        lemma_begun_new(h, cfg, run, units, ls, k, at, x);
    }
}

/// Each connection keeps its own invariants when a datagram comes.
proof fn lemma_sound_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        units[k] is Datagram,
    ensures
        slots_sound(run[k]),
{
    assert(unit_turn(run[k], units[k]));
}

/// A reset token of a slot's.
#[verifier::spinoff_prover]
proof fn lemma_begun_reset(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int, c: ConnId)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= k < units.len(),
        units[k] is Datagram,
        slots_sound(run[k]),
        at == run[k].hist.len(),
        run[k].hist.is_prefix_of(h),
        at < h.len(),
        h[at] is Recv,
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        route_spec(run[k].route, ev_data(h[at])) == SpecRoute::Reset(c),
    ensures
        ends_in_given(h, cfg, ls, at),
{
    hide(server_ok_run);
    let d = ev_data(h[at]);
    lemma_tokens_tied(h, cfg, run, units, k);
    lemma_reset_held(run[k], d, c);
    assert(d.subrange(d.len() - 16, d.len() as int) =~= d.skip(d.len() - 16));
    lemma_given(h, cfg, run, units, ls, k, c, d.skip(d.len() - 16));
}

/// The server has no room, or was asked to stop, and the history shows it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_no_room(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        0 <= k < units.len(),
        run[k].hist.is_prefix_of(h),
        run[k].hist.len() < h.len(),
        h[run[k].hist.len() as int] is Recv,
        units[k] is Datagram,
        slots_sound(run[k]),
        !table_room(run[k].route) || !has_room(run[k]),
    ensures
        stopped(h, run[k].hist.len() as int) || crowded(h, cfg, ls, run[k].hist.len() as int),
{
    hide(server_ok_run);
    let old = run[k];
    lemma_ids_tied(h, cfg, run, units, k);
    lemma_slots_alive(h, cfg, run, units, ls, k);
    lemma_admitted(old, led_of(run, units, k).0);
    lemma_stop_asked(h, cfg, run, units, k);
    lemma_handshakes_alive(h, cfg, run, units, ls, k);
    if old.stop {
        let i = choose|i: int| 0 <= i < old.hist.len() && #[trigger] old.hist[i] is Stop;
        assert(h[i] == old.hist[i]);
    }
    lemma_crowded_met(h, cfg, run, units, ls, k);
}

/// Of those there, all but a few were `shown`.
#[verifier::spinoff_prover]
proof fn lemma_crowded_met(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        0 <= k < units.len(),
        run[k].hist.is_prefix_of(h),
        run[k].hist.len() < h.len(),
        h[run[k].hist.len() as int] is Recv,
        units[k] is Datagram,
        slots_sound(run[k]),
    ensures
        ({
            let n = run[k].hist.len() as int;
            let met = alive(h, ls, n).filter(|j: int| shown(h, cfg, ls[j], n));
            &&& run[k].slots.dom().len() <= met.len() + quic::api_spec::p10a::retry_hs_at()
            &&& handshakes(run[k]).len() <= unfinished(h, ls, n).intersect(met).len() + quic::api_spec::p10a::retry_hs_at()
        }),
{
    hide(server_ok_run);
    let n = run[k].hist.len() as int;
    let (a, b) = (alive(h, ls, n), unfinished(h, ls, n));
    lemma_slots_alive(h, cfg, run, units, ls, k);
    lemma_handshakes_alive(h, cfg, run, units, ls, k);
    crate::crowd::lemma_shown_count(h, cfg, run, units, ls, k, run[k].slots.dom(), a);
    crate::crowd::lemma_shown_count(h, cfg, run, units, ls, k, handshakes(run[k]), b);
    assert(b.filter(|j: int| shown(h, cfg, ls[j], n)) =~= b.intersect(a.filter(|j: int| shown(h, cfg, ls[j], n))));
}

/// It got its connection, a Retry or a close.
#[verifier::spinoff_prover]
proof fn lemma_begun_new(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int, x: Seq<u8>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        0 <= k < units.len(),
        run[k].cfg == cfg,
        run[k].hist.is_prefix_of(h),
        run[k + 1].hist == h.take(run[k + 1].hist.len() as int),
        run[k + 1].hist.len() <= h.len(),
        at == run[k].hist.len(),
        at < h.len(),
        h[at] is Recv,
        took(run[k], units[k], run[k + 1], ev_data(h[at]), ev_peer(h[at]), ev_now(h[at])),
        units[k] is Datagram,
        slots_sound(run[k]),
        route_spec(run[k].route, ev_data(h[at])) is NewInitial,
        opens_first(ev_data(h[at])),
        initial_of(ev_data(h[at])) is Some,
        initial_of(ev_data(h[at]))->Some_0.0 == x,
        forall|j: int| 0 <= j < ls.len() ==> !names(h, cfg, #[trigger] ls[j], at, x),
    ensures
        client_met(h, cfg, ls, at),
{
    hide(server_ok_run);
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    lemma_met_how(old, u, new, d, from, now);
    assert(token_in(h, cfg, at) == token_of(old, d, from, now));
    if new.slots != old.slots {
        lemma_begun_born(h, cfg, run, units, ls, k);
    } else if refused_sent(old, d, from, now, new) {
        lemma_begun_refused(h, cfg, run, units, ls, k, at);
    } else {
        assert(unit_turn(old, u));
        lemma_led_heard(h, cfg, run, units, k);
        lemma_begun_retry(h, cfg, old, u, new, at);
    }
}

/// The bytes behind the datagram are the close, apart from the run.
#[verifier::spinoff_prover]
proof fn lemma_refused_bytes(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: quictls::api_spec::qs_view::SpecRand,
    new: SpecServer, at: int)
    requires
        old.cfg == cfg,
        old.hist.len() > 0 && old.hist[0] is Start,
        new.hist == h.take(new.hist.len() as int),
        new.hist.len() <= h.len(),
        at == old.hist.len(),
        old.hist.is_prefix_of(h),
        h[at] == (Ev::Recv { now, from, bytes: d }),
        route_spec(old.route, d) is NewInitial,
        refused_sent(old, d, from, now, new),
    ensures
        at + 1 < h.len() && h[at + 1] is Sent && close_bytes(h, cfg, at + 1),
{
    hide(route_spec);
    hide(token_of);
    hide(refused_sent);
    hide(unissued);
    hide(answered);
    lemma_refused_next(h, old, d, from, now, new, at);
    crate::lifted::lemma_lift_refusal(h, cfg, old, d, from, now, rnd, at + 1);
}

/// Where the close is in the history: right behind the datagram.
#[verifier::spinoff_prover]
proof fn lemma_refused_next(h: Seq<Ev>, old: SpecServer, d: Seq<u8>, from: Addr, now: u64, new: SpecServer, at: int)
    requires
        new.hist == h.take(new.hist.len() as int),
        new.hist.len() <= h.len(),
        at == old.hist.len(),
        old.hist.is_prefix_of(h),
        h[at] == (Ev::Recv { now, from, bytes: d }),
        refused_sent(old, d, from, now, new),
    ensures
        at + 1 < h.len() && h[at + 1] is Sent && ev_peer(h[at + 1]) == from,
        answered(h, old, d, from, now, at + 1),
        ev_data(h[at + 1]) == refusal_of(d, token_of(old, d, from, now) is Stale),
        ev_data(h[at + 1]).len() <= d.len(),
        unissued(old, initial_of(d)->Some_0.0),
{
    hide(unissued);
    hide(refusal_of);
    hide(token_of);
    reveal(refused_close);
    assert(new.hist.len() == at + 2);
    assert(new.hist.last() == h[at + 1]);
}

/// A close.
#[verifier::spinoff_prover]
proof fn lemma_begun_refused(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        0 <= k < units.len(),
        run[k].cfg == cfg,
        run[k].hist.is_prefix_of(h),
        run[k + 1].hist == h.take(run[k + 1].hist.len() as int),
        run[k + 1].hist.len() <= h.len(),
        at == run[k].hist.len(),
        at < h.len(),
        h[at] is Recv,
        units[k] is Datagram,
        slots_sound(run[k]),
        h[at] == (Ev::Recv { now: units[k]->Datagram_now, from: units[k]->Datagram_from, bytes: units[k]->Datagram_d }),
        route_spec(run[k].route, units[k]->Datagram_d) is NewInitial,
        refused_sent(run[k], units[k]->Datagram_d, units[k]->Datagram_from, units[k]->Datagram_now, run[k + 1]),
        !has_room(run[k]) || token_of(run[k], units[k]->Datagram_d, units[k]->Datagram_from, units[k]->Datagram_now) is Stale,
    ensures
        at + 1 < h.len() && h[at + 1] is Sent && close_made(h, cfg, ls, at + 1),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(route_spec);
    hide(refused_sent);
    hide(slots_sound);
    hide(ticks_ok);
    hide(token_of);
    hide(has_room);
    let (old, new) = (run[k], run[k + 1]);
    let (d, from, now) = (units[k]->Datagram_d, units[k]->Datagram_from, units[k]->Datagram_now);
    lemma_led_heard(h, cfg, run, units, k);
    lemma_refused_bytes(h, cfg, old, d, from, now, units[k]->Datagram_rnd, new, at);
    lemma_refused_reason(h, cfg, run, units, ls, k, at);
}

/// Why it was refused, as `close_made` names it.
#[verifier::spinoff_prover]
proof fn lemma_refused_reason(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        0 <= k < units.len(),
        run[k].hist.is_prefix_of(h),
        at == run[k].hist.len(),
        at < h.len(),
        h[at] is Recv,
        units[k] is Datagram,
        slots_sound(run[k]),
        close_bytes(h, cfg, at + 1),
        token_in(h, cfg, at) == token_of(run[k], units[k]->Datagram_d, units[k]->Datagram_from, units[k]->Datagram_now),
        !has_room(run[k]) || token_of(run[k], units[k]->Datagram_d, units[k]->Datagram_from, units[k]->Datagram_now) is Stale,
    ensures
        close_made(h, cfg, ls, at + 1),
{
    hide(server_ok_run);
    hide(run_ok);
    hide(token_of);
    hide(token_in);
    hide(close_bytes);
    hide(crowded);
    hide(stopped);
    if !(token_in(h, cfg, at) is Stale) {
        assert(!has_room(run[k]));
        lemma_no_room(h, cfg, run, units, ls, k);
        assert(stopped(h, at) || crowded(h, cfg, ls, at));
    }
    lemma_close_is_made(h, cfg, ls, at);
}

#[verifier::spinoff_prover]
proof fn lemma_close_is_made(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        close_bytes(h, cfg, at + 1),
        token_in(h, cfg, at) is Stale || stopped(h, at) || crowded(h, cfg, ls, at),
    ensures
        close_made(h, cfg, ls, at + 1),
{
    hide(token_in);
    hide(stopped);
    hide(crowded);
    reveal(close_made);
}

/// What the unit did.
#[verifier::spinoff_prover]
proof fn lemma_met_how(old: SpecServer, u: Unit, new: SpecServer, d: Seq<u8>, from: Addr, now: u64)
    requires
        took(old, u, new, d, from, now),
        u is Datagram,
        route_spec(old.route, d) is NewInitial,
        opens_first(d),
    ensures
        d == u->Datagram_d && from == u->Datagram_from && now == u->Datagram_now,
        new.slots != old.slots && !(token_of(old, d, from, now) is Stale) || new.slots == old.slots && refused_sent(old, d, from, now, new) && (
        !has_room(old) || token_of(old, d, from, now) is Stale) || new.slots == old.slots && retry_sent(old, d, from, now, u->Datagram_rnd, new)
            && !refused_sent(old, d, from, now, new) && token_of(old, d, from, now) is NotOurs,
{
    let rnd = u->Datagram_rnd;
    assert(dispatch_ok(old, d, from, now, rnd, new));
    lemma_initial_met(old, d, from, now, rnd, new);
}

/// A datagram that opens a connection is not refused by the connection.
#[verifier::spinoff_prover]
proof fn lemma_never_refused(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: quictls::api_spec::qs_view::SpecRand)
    requires
        opens_first(d),
    ensures
        !accept_refused(old, d, from, now, rnd),
{
    if accept_refused(old, d, from, now, rnd) {
        reveal(accepted_ok);
        assert(false);
    }
}

/// `lemma_met_how`, from the step's clause.
#[verifier::spinoff_prover]
proof fn lemma_initial_met(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: quictls::api_spec::qs_view::SpecRand, new: SpecServer)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        route_spec(old.route, d) is NewInitial,
        opens_first(d),
    ensures
        new.slots != old.slots && !(token_of(old, d, from, now) is Stale) || new.slots == old.slots && refused_sent(old, d, from, now, new) && (
        !has_room(old) || token_of(old, d, from, now) is Stale) || new.slots == old.slots && retry_sent(old, d, from, now, rnd, new)
            && !refused_sent(old, d, from, now, new) && token_of(old, d, from, now) is NotOurs,
{
    hide(route_spec);
    hide(accept_refused);
    hide(retry_sent);
    hide(refused_sent);
    hide(token_of);
    hide(initial_ok);
    lemma_never_refused(old, d, from, now, rnd);
    lemma_dispatch_initial(old, d, from, now, rnd, new);
    crate::theorem::lemma_initial_answered(old, d, from, now, rnd, new);
    if accepted(old, d, from, now, rnd, new) && !(token_of(old, d, from, now) is Stale) {
        lemma_accepted_moves(old, d, from, now, rnd, new);
        assert(new.slots != old.slots && !(token_of(old, d, from, now) is Stale));
    } else if !refused_sent(old, d, from, now, new) {
        lemma_not_ours(old, d, from, now, rnd, new);
        lemma_retry_still(old, d, from, now, rnd, new);
        assert(token_of(old, d, from, now) is NotOurs);
        assert(new.slots == old.slots);
    } else {
        if retry_sent(old, d, from, now, rnd, new) {
            crate::theorem::lemma_retry_not_refused(old, d, from, now, rnd, new);
        }
        lemma_refused_still(old, d, from, now, new);
        assert(new.slots == old.slots);
        assert(!has_room(old) || token_of(old, d, from, now) is Stale);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_dispatch_initial(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: quictls::api_spec::qs_view::SpecRand, new: SpecServer)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        route_spec(old.route, d) is NewInitial,
    ensures
        initial_ok(old, d, from, now, rnd, new),
{
    hide(initial_ok);
    hide(route_spec);
    hide(unmatched_ok);
    hide(delivered);
    hide(units_frame);
}

#[verifier::spinoff_prover]
proof fn lemma_accepted_moves(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: quictls::api_spec::qs_view::SpecRand, new: SpecServer)
    requires
        accepted(old, d, from, now, rnd, new),
    ensures
        new.slots != old.slots,
{
}

#[verifier::spinoff_prover]
proof fn lemma_retry_still(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: quictls::api_spec::qs_view::SpecRand, new: SpecServer)
    requires
        retry_sent(old, d, from, now, rnd, new),
    ensures
        new.slots == old.slots,
{
}

#[verifier::spinoff_prover]
proof fn lemma_refused_still(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, new: SpecServer)
    requires
        refused_sent(old, d, from, now, new),
    ensures
        new.slots == old.slots,
{
}

/// A Retry.
#[verifier::spinoff_prover]
proof fn lemma_begun_retry(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, at: int)
    requires
        u is Datagram,
        unit_turn(old, u),
        old.cfg == cfg,
        old.hist.len() > 0 && old.hist[0] is Start,
        old.hist.is_prefix_of(h),
        new.hist == h.take(new.hist.len() as int),
        new.hist.len() <= h.len(),
        at == old.hist.len(),
        h[at] == (Ev::Recv { now: u->Datagram_now, from: u->Datagram_from, bytes: u->Datagram_d }),
        route_spec(old.route, u->Datagram_d) is NewInitial,
        token_of(old, u->Datagram_d, u->Datagram_from, u->Datagram_now) is NotOurs,
        retry_sent(old, u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd, new),
    ensures
        at + 1 < h.len() && h[at + 1] is Sent && retry_made(h, cfg, at + 1),
        dcid_retried(h, at + 1) == initial_of(u->Datagram_d)->Some_0.0,
{
    hide(route_spec);
    hide(retry_made);
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    lemma_retry_next(h, old, d, from, now, rnd, new, at);
    assert(answered(h, old, d, from, now, at + 1));
    crate::lifted::lemma_lift_retry(h, cfg, old, d, from, now, rnd, new, at + 1);
}

/// Where the Retry is in the history: right behind the datagram.
proof fn lemma_retry_next(h: Seq<Ev>, old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: quictls::api_spec::qs_view::SpecRand, new: SpecServer,
    at: int)
    requires
        new.hist == h.take(new.hist.len() as int),
        new.hist.len() <= h.len(),
        at == old.hist.len(),
        retry_sent(old, d, from, now, rnd, new),
    ensures
        new.hist.len() == at + 2,
        new.hist[at + 1] == h[at + 1],
        h[at + 1] is Sent && ev_peer(h[at + 1]) == from,
{
    hide(unissued);
    assert(new.hist.len() == at + 2);
    assert(new.hist.last() == h[at + 1]);
}

/// A Retry goes to an Initial without a token of ours.
#[verifier::spinoff_prover]
proof fn lemma_not_ours(old: SpecServer, d: Seq<u8>, from: Addr, now: u64, rnd: quictls::api_spec::qs_view::SpecRand, new: SpecServer)
    requires
        dispatch_ok(old, d, from, now, rnd, new),
        route_spec(old.route, d) is NewInitial,
        retry_sent(old, d, from, now, rnd, new),
    ensures
        token_of(old, d, from, now) is NotOurs,
{
    hide(initial_ok);
    hide(route_spec);
    hide(retry_sent);
    crate::theorem::lemma_retry_not_refused(old, d, from, now, rnd, new);
    crate::theorem::lemma_retry_token(old, d, from, now, rnd, new);
}

} // verus!

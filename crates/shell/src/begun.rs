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
use quictls::api_spec::qs_step::accept_keys;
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
        shell_route(run[k], units[k]->Datagram_d, units[k]->Datagram_from) is NewInitial,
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
            if let SpecRoute::Reset(c) = route_spec(run[k].route, ev_data(h[at])) {
                lemma_sound_at(h, cfg, run, units, k);
                lemma_begun_reset(h, cfg, run, units, ls, k, at, c);
            } else if shell_route(run[k], ev_data(h[at]), ev_peer(h[at])) is Reset {
                let _ = crate::answers::lemma_owner_taken(h, cfg, run, units, ls, k, at);
            }
            lemma_begun_taken(h, cfg, run, units, ls, k, at);
            lemma_begun_is(h, cfg, ls, at);
        }
    } else {
        lemma_begun_is(h, cfg, ls, at);
    }
}

/// The same of each datagram that opens a connection and that no token ends by the whole lives `ms` (`blind_recv::recv_moved`).
#[verifier::spinoff_prover]
pub proof fn lemma_begun_moved(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, at: int)
    requires
        run_told(h, cfg, run, units, ls),
        one_clock(h),
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        forall|j: int| 0 <= j < ls.len() ==> ticks_ok(h, #[trigger] ls[j]),
        ms == crate::woven::whole(run, units, ls),
        crate::blind_recv::both_timed(h, ls, ms),
        1 <= at < h.len(),
        h[at] is Recv,
    ensures
        opens_conn(h, cfg, ls, at) && !ends_in_given(h, cfg, ms, at) && !unlucky_turn(h, ls, at) ==> client_met(h, cfg, ls, at),
{
    hide(server_ok_run);
    let k = lemma_added(h, cfg, run, units, at);
    lemma_prefix(h, cfg, run, units, k + 1);
    assert(run[k].hist.is_prefix_of(h));
    if opens_conn(h, cfg, ls, at) && !ends_in_given(h, cfg, ms, at) && !unlucky_turn(h, ls, at) {
        if units[k] is Dropped {
            let r = crate::unlucky::lemma_dropped_unlucky(h, cfg, run, units, ls, k, at);
        } else {
            if let SpecRoute::Reset(c) = route_spec(run[k].route, ev_data(h[at])) {
                lemma_sound_at(h, cfg, run, units, k);
                lemma_begun_moved_reset(h, cfg, run, units, ls, ms, k, at, c);
                assert(false);
            } else if shell_route(run[k], ev_data(h[at]), ev_peer(h[at])) is Reset {
                let (j, e) = crate::answers::lemma_owner_taken(h, cfg, run, units, ls, k, at);
                crate::blind_recv::lemma_moved_token(h, cfg, ls, ms, at, j, e);
                assert(false);
            }
            lemma_begun_taken(h, cfg, run, units, ls, k, at);
        }
    }
}

/// `token_table::lemma_reset_held` of the datagram's last 16 bytes (split off for the rlimit).
#[verifier::spinoff_prover]
proof fn lemma_reset_tail(s: SpecServer, d: Seq<u8>, c: ConnId)
    requires
        tokens_tied(s),
        route_spec(s.route, d) == SpecRoute::Reset(c),
    ensures
        d.len() >= 21,
        s.slots.contains_key(c),
        held_token(s.slots[c].q, d.skip(d.len() - 16)),
{
    lemma_reset_held(s, d, c);
    assert(d.subrange(d.len() - 16, d.len() as int) =~= d.skip(d.len() - 16));
}

#[verifier::spinoff_prover]
proof fn lemma_begun_moved_reset(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, ms: Seq<Life>, k: int, at: int, c: ConnId)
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
        ms == crate::woven::whole(run, units, ls),
        crate::blind_recv::both_timed(h, ls, ms),
    ensures
        ends_in_given(h, cfg, ms, at),
{
    hide(server_ok_run);
    let d = ev_data(h[at]);
    lemma_tokens_tied(h, cfg, run, units, k);
    lemma_reset_tail(run[k], d, c);
    let (j, e) = lemma_given(h, cfg, run, units, ls, k, c, d.skip(d.len() - 16));
    crate::blind_recv::lemma_moved_token(h, cfg, ls, ms, at, j, e);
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
        !(route_spec(run[k].route, ev_data(h[at])) is Reset),
        !(shell_route(run[k], ev_data(h[at]), ev_peer(h[at])) is Reset),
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
    } else {
        crate::compose::lemma_run_cfg(h, cfg, run, units, k);
        assert(token_in(h, cfg, at) == token_of(old, d, from, now));
        if !table_room(old.route) || !has_room(old) {
            lemma_no_room(h, cfg, run, units, ls, k);
        } else if !(token_of(old, d, from, now) is Stale) {
            lemma_begun_new(h, cfg, run, units, ls, k, at, x);
        }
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
    let _ = lemma_given(h, cfg, run, units, ls, k, c, d.skip(d.len() - 16));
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
    lemma_handshakes_alive(h, cfg, run, units, ls, k);
    if old.stop {
        lemma_stop_said_at(h, cfg, run, units, k);
    }
    lemma_crowded_met(h, cfg, run, units, ls, k);
}

/// A server that was asked to stop: the history has the request.
#[verifier::spinoff_prover]
proof fn lemma_stop_said_at(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
        run[k].hist.is_prefix_of(h),
        run[k].stop,
    ensures
        stopped(h, run[k].hist.len() as int),
{
    hide(server_ok_run);
    let old = run[k];
    lemma_stop_asked(h, cfg, run, units, k);
    let i = choose|i: int| 0 <= i < old.hist.len() && #[trigger] old.hist[i] is Stop;
    assert(h[i] == old.hist[i]);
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

/// With room, it got its connection or a Retry.
#[verifier::spinoff_prover]
proof fn lemma_begun_new(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, k: int, at: int, x: Seq<u8>)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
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
        shell_route(run[k], ev_data(h[at]), ev_peer(h[at])) is NewInitial,
        opens_first(ev_data(h[at])),
        has_room(run[k]),
        !(token_of(run[k], ev_data(h[at]), ev_peer(h[at]), ev_now(h[at])) is Stale),
        initial_of(ev_data(h[at])) is Some,
        initial_of(ev_data(h[at]))->Some_0.0 == x,
        forall|j: int| 0 <= j < ls.len() ==> !names(h, cfg, #[trigger] ls[j], at, x),
    ensures
        begins_at(ls, at) || (at + 1 < h.len() && h[at + 1] is Sent && retry_ok(h, cfg, ls, at + 1)),
{
    hide(server_ok_run);
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let (d, from, now, rnd) = (u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd);
    lemma_met_how(old, u, new, d, from, now);
    if new.slots != old.slots {
        lemma_begun_born(h, cfg, run, units, ls, k);
    } else {
        assert(unit_turn(old, u));
        lemma_led_heard(h, cfg, run, units, k);
        lemma_begun_retry(h, cfg, old, u, new, at);
    }
}

/// What the unit did.
proof fn lemma_met_how(old: SpecServer, u: Unit, new: SpecServer, d: Seq<u8>, from: Addr, now: u64)
    requires
        took(old, u, new, d, from, now),
        u is Datagram,
        shell_route(old, d, from) is NewInitial,
        opens_first(d),
        has_room(old),
        !(token_of(old, d, from, now) is Stale),
    ensures
        d == u->Datagram_d && from == u->Datagram_from && now == u->Datagram_now,
        new.slots != old.slots || retry_sent(old, d, from, now, u->Datagram_rnd, new) && token_of(old, d, from, now) is NotOurs,
{
    let rnd = u->Datagram_rnd;
    if accepted(old, d, from, now, rnd, new) {
        assert(new.slots != old.slots);
    } else {
        lemma_not_ours(old, d, from, now, rnd, new);
    }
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
        shell_route(old, u->Datagram_d, u->Datagram_from) is NewInitial,
        token_of(old, u->Datagram_d, u->Datagram_from, u->Datagram_now) is NotOurs,
        retry_sent(old, u->Datagram_d, u->Datagram_from, u->Datagram_now, u->Datagram_rnd, new),
    ensures
        at + 1 < h.len() && h[at + 1] is Sent && retry_made(h, cfg, at + 1),
        dcid_retried(h, at + 1) == initial_of(u->Datagram_d)->Some_0.0,
{
    hide(retry_sent);  // handed to `lemma_retry_next` as it is, as are the next three (rlimit)
    hide(token_of);
    hide(shell_route);
    hide(unit_turn);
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
        shell_route(old, d, from) is NewInitial,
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
